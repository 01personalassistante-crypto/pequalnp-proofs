import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_109338__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffff0aaaaaaa0) 64) 0xfffffff0aaa8a880
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [3, 3, 3, 4, 5, 5, 5, 5, 5, 6, 6, 8, 9, 9, 9, 9, 9, 10, 10, 12, 12, 14, 14, 16, 17, 17, 17, 17, 17, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 65, 65, 65, 67, 67, 67, 68, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 84, 84, 86, 86, 88, 88, 90, 90, 92, 92, 94, 94, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 7, 11, 19, 36, 7, 13, 21, 37, 69, 7, 38, 40, 11, 13, 25, 41, 73, 11, 42, 13, 44, 15, 46, 48, 19, 21, 25, 49, 81, 19, 50, 21, 52, 23, 54, 25, 56, 27, 58, 29, 60, 31, 62, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51, 69, 73, 81, 71, 75, 83, 69, 100, 71, 102, 73, 104, 75, 106, 77, 108, 79, 110, 81, 112, 83, 114, 85, 116, 87, 118, 89, 120, 91, 122, 93, 124, 95, 126, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x38e, 0x15555557fe385557, 0xe57e7efc70000000, 0x1ff1c0001f01f1f7], fw [0x3f0, 0x333333338fc0cccc, 0x2cc2c2ff81999999, 0x9c7e066660660607], fw [0x92, 0x7c3c3c3c9249f0f0, 0x4f04ff2001e1e1e1, 0xe0000787807807f8], fw [0x124, 0xbfc03fc12492ff00, 0x8fff044001fe01fe, 0x7f8007ff800], fw [0x249, 0x3fffc0024924ffff, 0xf008088001fffe00, 0x7ffff800000], fw [0x3ff, 0xeaaaaaa80fffaaa9, 0x1a91911ffe000000, 0x7ff80000000000], fw [0x3ff, 0xfffffffff0000002, 0x20201fffffffff, 0xff80000000000000]]
def NN : ℕ → ℕ
  | 3 => 22
  | 4 => 486
  | 5 => 2478
  | 6 => 3469
  | 7 => 1372
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfee5f360fcb3e0e2, 0xd935dda8c59542bf, 0xc241b9babe72ece6, 0x9dd415599dd2ff4a, 0x9893501a9757fbd3, 0x87ad3e44811fb867, 0x7c5753377ac66444, 0x768e4dfa663c7105, 0x602a8b6f5b7106bf, 0x57b0c59c3fd14266, 0x243693bc00b89082]]
def HTl4 : List ℕ := [fw [0x19e89fcd19dc6311, 0x19a2994619947977, 0x192dd9c118be26a0, 0x1881a06117b62674, 0x179d024e171ee3b0, 0x16e049771641ed41, 0x163be77c15887c8f, 0x155be61514fc1593, 0x1403fde1138d0664, 0x132795cf128f77c3, 0x12848b5d1268ead9, 0x12469eb61180b591, 0x115215bd111ef49e, 0x1095c8731088da21, 0x1047b7501001f30c, 0xf643c860ef6edd6, 0xec44d780e4c4125, 0xe25bcdd0d76dd98, 0xd24e8390cc2db19, 0xc786cca0c69fbad, 0xc11507e0bcbca68, 0xb72aa4b0a2ed47c, 0xa25580a0a21f2ca, 0x9c81e4408b62929, 0x85e0697080a8970, 0x7dd719c0757c66a, 0x6ae03a405638aaf, 0x4f921d704cbfc50, 0x4002e9d03f0a993, 0x3ecce55035cd0cc, 0x3180abc021bf77c, 0x134a8c1011127f2], fw [0x3ce72f383bd1f7b5, 0x3b9989d23b0fb939, 0x3a4286e239f0fbbb, 0x38456cf0382d8c3e, 0x37c4111037b9c678, 0x3797e487372848c6, 0x3702a1a536e6ef5b, 0x3653ae4d35cef3fa, 0x35830b71356ea920, 0x34bb8ee832f48592, 0x32c47796323f6d2f, 0x3190fc6330eac2e0, 0x304220922ff3c686, 0x2fc903472f893a46, 0x2f34e6f02e641134, 0x2e4d12352dceecbf, 0x2d8e12a02d537de0, 0x2c4eaf252c4d704d, 0x2be64a062ae5fb43, 0x2a9abd912a383f47, 0x2a1b2a5829c0a385, 0x29a6d62528975276, 0x285eda03251019da, 0x250b4c732460b93f, 0x234cf21d22fe7cd2, 0x2247b08d20ae3003, 0x20ae27611f6a7f39, 0x1effecfc1e95cde2, 0x1e0825961df2580c, 0x1de15bb91d9f6793, 0x1cdf5a8d1c3cda99, 0x1b8cfe1e1af15bfd], fw [0x5c48339e5a718c0f, 0x59ff6b7459ae7cd4, 0x59870786576813f2, 0x574bb61c56b799c5, 0x56aa435556a0aad5, 0x55cfc50a55c2aa9d, 0x55849a2d5581f716, 0x556f71f255197758, 0x550577a4546f90e2, 0x5439895d5368fcdb, 0x52af5cd952365f93, 0x51c31c4f50c1b766, 0x50590b0850570d7e, 0x5018b2a94fca7637, 0x4f711e194f4d035a, 0x4e44f2e54e21c0a0, 0x4c691ee44c5e3428, 0x4baab324494da537, 0x4911085648712048, 0x480086cb47debc79, 0x468787874640de0b, 0x45f23bf745c5b3c7, 0x4588671444e82eaa, 0x4363379942f5d276, 0x42e8827342cb7262, 0x42a0664d427ad9e7, 0x42740ed241929f08, 0x416b095a4164dcbb, 0x411eb29d40ed29b0, 0x3fbc44bb3f037736, 0x3eac64dc3e1ba728, 0x3e1153b63d3ecda7], fw [0x7fcfb8ce7fb34754, 0x7f8cdb767e235daa, 0x7e1c11f97d591a13, 0x7d455d727cf1bd0c, 0x7cd5c9277c5b8ceb, 0x7c1435b27b9c6107, 0x7ab58d5c7a1fc109, 0x79e8447279c52331, 0x78e8976378837ade, 0x786cf7b37857ddd0, 0x7785c26e76e63181, 0x763866b3753a307d, 0x74845df27421b7f2, 0x735fccf1734ba8ab, 0x7322c6aa72604a89, 0x7244fd2f72022be1, 0x70853a8d706749e1, 0x6fcd3f876f8339a0, 0x6f6a12346eac32ba, 0x6e89efc76e350145, 0x6d2aa6826c8f0b90, 0x6c6ae17f6b869b06, 0x6b0d5a9f6af12d22, 0x6ae5ea6e6a68a016, 0x6a1cadf369aa1665, 0x695072c3673ef790, 0x669c37f0660a5748, 0x64e2f282639d28ee, 0x638babdf62c2eb8b, 0x608686fc603053ae, 0x5f74890c5dd66122, 0x5ccb4ce85c75b450], fw [0xa1300976a10bdc02, 0xa0e6924da0db91a3, 0xa0c2987ca0b83ad2, 0xa0a94af7a06b4a38, 0x9f7150b29f09b4c2, 0x9f08ee9f9ef6faf6, 0x9ed660c99de56728, 0x9beafaed9b0a0400, 0x9967c04398bd770e, 0x97ad3b559773d238, 0x9717f0be96fdaa45, 0x96012014958024b3, 0x94641d199461f2e0, 0x942bb01d93c1bf51, 0x933d9e9d92dd1140, 0x91dabd8f91ca38da, 0x90d95afc90b44fab, 0x9044b6df90386389, 0x8fb1c3678f8623d9, 0x8d635c2c8d1201e3, 0x8cfa597c8cf9d530, 0x8c07bd348ba1fe1a, 0x8b8fdd968a70fe28, 0x8a2561ff89948f58, 0x88014f8b87733aa2, 0x86d36b658649e362, 0x860c70b285f72f3d, 0x85c4235984f40c93, 0x84ac48f48493037b, 0x8292f057824fb7d7, 0x80ec1a5080536b9c, 0x7ffac1e57fe2e560], fw [0xc461c175c36aa7a8, 0xc1e56b2cbecb2c4c, 0xbe3599cabd7eb13c, 0xbd52bb3fbd3119f5, 0xbd2f4dcebc093483, 0xbc00bd6dbbae62f2, 0xbba0dc5dbb3b8184, 0xba7bad7fb973581c, 0xb90064b5b87d2889, 0xb8167752b7cf3dfb, 0xb69d80dbb66fb72c, 0xb58b067cb54da516, 0xb4585102b4238152, 0xb3a4463fb3567d05, 0xb30770aab23ab45c, 0xb2345d75b19d6375, 0xb1762407b1695598, 0xb15df3f4b0b8884d, 0xaf178bc3af0de0d0, 0xada3e6a4ac79752b, 0xac6eaa9dab82edde, 0xab556701aaeef6cd, 0xaaba4730aa747270, 0xa93c5e4fa93c2665, 0xa8ff18bfa8fce262, 0xa8eb216aa8bd5ea4, 0xa803eb2ea7ee90b3, 0xa7d981d0a765ed93, 0xa70f8e4ba6e66964, 0xa65f2cfba5fcd0b7, 0xa44fa216a3e43a67, 0xa2ef6deea2dba12e], fw [0xe9681e01e95c6a99, 0xe915d750e89ad97e, 0xe60ef1c5e5efd785, 0xe5a6e4e8e50f7f4c, 0xe4fe425ae4b1e985, 0xe463be8ee3d09241, 0xe3633f7fe1ab1914, 0xe083178adf94ef79, 0xdf36ef18defe40f9, 0xde3524addc3b32e0, 0xdbfa2566dba63427, 0xdb4f72d3db26f914, 0xdb0ff158dab626a7, 0xda9d0354d87c73cf, 0xd858c0f2d7ab3c73, 0xd7a4c113d7a07cb9, 0xd6e19b4bd657527b, 0xd648334dd5810689, 0xd5102584d49ea48f, 0xd3b43ac9d31249c8, 0xd305a0b3d2354a6f, 0xd0bed93ad0944de5, 0xd005b618cfc1325e, 0xce9827b1ce94f2da, 0xcdb485becd1b61e8, 0xccf48530cce4513c, 0xcc7d1bf9cbc2febb, 0xcbc2c85dca087b66, 0xc9c08b0bc9b8fcd7, 0xc9542d9bc779949a, 0xc7357beec6f40387, 0xc6a38ad0c68ba174], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdb73c7ff9c6fba, 0xff61a575ff232f8e, 0xfd2f6905fcef525e, 0xfcb12046fb5f1320, 0xf9a81b8ef99c0365, 0xf8ff09c3f8b43267, 0xf81648c8f80732bb, 0xf7131b08f695fe3b, 0xf61cb4b9f57bb2ac, 0xf56e0ca5f54157f9, 0xf519fe86f44cdd39, 0xf40bba68f320a9f5, 0xf2bb490af2577938, 0xf22f112ff14f663e, 0xf095851aef0c17fa, 0xeefec7a5ee82c846, 0xee263da5eddf28a7, 0xeae637ffead0efbd, 0xeaa1b37dea6e109a]]
def HTl5 : List ℕ := [fw [0x7477e59073a8b0f, 0x72df67806e71367, 0x6c8edb5067170c4, 0x659dfed065203bb, 0x62ff867061ce964, 0x5f4fbfb05e5144f, 0x5c85368059030e4, 0x583c297057106d0, 0x50a969e04f58300, 0x49c6bfd048b256d, 0x466f97904606195, 0x42b404c0406dacb, 0x404b58003d37ed7, 0x3bd5143039debff, 0x393f95d03875cd0, 0x385d252037957f3, 0x36472ea034152e9, 0x306333002fa1992, 0x2c7419e02a5be5e, 0x299a4550273fd6f, 0x26f2aa402559f57, 0x219b9a40212379a, 0x1efcf6001dc0aae, 0x1c6c93901a77090, 0x19ceba80193bd55, 0x1545c420130ab85, 0x1284a3701172531, 0xe110e000dbf440, 0xbea74c00a03aa3, 0x5d4895004a1695, 0x442d7900371229, 0x358bcc0005039d], fw [0xd372cb50d1046c3, 0xd0808be0cf8edf4, 0xcedae470cde75bd, 0xcd82c610ccb5496, 0xcc9d5ae0cc49326, 0xcc0cd710cbd7de6, 0xcbcae7e0cb53413, 0xca936ae0c998f73, 0xc78e3d70c2c5993, 0xc215dbb0c1873b6, 0xc1450db0be99137, 0xbc6d0e30baf6567, 0xbad9b680b9b32cc, 0xb9a7c390b7bd2e3, 0xb5013920b3f0ff0, 0xb1abed50b108679, 0xb0436160af73e11, 0xad9c7000aaac1f2, 0xa976a060a816cae, 0xa36c6ff0a35ad2f, 0xa1a3fab09fec44f, 0x9b5c3c909aec6d7, 0x99f4939098e3e13, 0x978b95b095eca51, 0x8faaac308f83200, 0x8ec99d008c700c2, 0x8a53829089729e3, 0x8735d5008596375, 0x8352fb208351d3c, 0x81caa8b081a0cbd, 0x7f4a4bc07a3a6e9, 0x78c3360074bb1c9], fw [0x131a4e4b130ae49f, 0x130803a312e78aba, 0x12e718f712db71be, 0x12c98f1412c920bb, 0x12bebdef12be6b36, 0x12b72f401284f0a5, 0x124f41151228c78c, 0x12282f0f12163618, 0x11f075b911ce6667, 0x11ba511011b7f526, 0x1196fb0511967d95, 0x11470bca1135e194, 0x112edfe8112b203a, 0x110d0b7b10d8b0ac, 0x10a5d424103d1cf7, 0x1033b71510318cdc, 0xffb4a190fe2846e, 0xfd82f450fd2f38f, 0xfb55db50fb3d66a, 0xfab51c10f8868ab, 0xf882e2f0f857fd2, 0xf75caa50f720cf2, 0xf6d648a0f57bbf1, 0xf4c7b600f48fdcf, 0xf15e8450f10c442, 0xef494d60ea6cd9f, 0xea19c790ea106b3, 0xe73ffdf0e4c4125, 0xe1b7de10e12db89, 0xdfb17a60dd078e1, 0xdc438840daa578b, 0xd99d2d60d8b099d], fw [0x191751131916e04e, 0x18f9553918ecc5be, 0x18db1e6018d30543, 0x18cf368218c4f3a9, 0x18c354c9189af983, 0x188ff8d9186523e2, 0x181fb16e17efb6d3, 0x17de0fe417c9c1e2, 0x17c1f7bd17c1c75c, 0x17ac837f179d024e, 0x1740b675173c84de, 0x172c6e6a170baecb, 0x170760171700172c, 0x16be1bf8168ef2a4, 0x168c93e71680db62, 0x166c335c16315c7d, 0x16243c671616ccac, 0x1608808015f5d3ef, 0x15e52be815e329f8, 0x15e0909815de3535, 0x15c4646e153356fd, 0x152aa02b1517f40a, 0x14c60cc914b169c1, 0x14ab5a04147d5190, 0x1471eb4514687772, 0x14654ceb14600cb9, 0x1434a17e1430171b, 0x141faa5113bfbec9, 0x13a17c551391f963, 0x138d0664138a773a, 0x137cd551135b853f, 0x1331d959132c72b0], fw [0x1fc980261facf0ab, 0x1f76a0621f61764d, 0x1f4fa9bc1f4ecda8, 0x1f3a13241f0e97a6, 0x1f08c7211eeb510b, 0x1ee9df291ec3f581, 0x1eaffa521e8d6283, 0x1e8b441f1e4839a1, 0x1e0505071de74271, 0x1dcda7d51dc75e9c, 0x1dc5cbf61db137ed, 0x1db077741d67922e, 0x1d660bdd1d3aedad, 0x1d286fde1d1ed523, 0x1d07a0d91cef16a8, 0x1ce3f4101cba82f7, 0x1ca82dd21c8b4085, 0x1c61a81a1c55ae6b, 0x1c05dcef1c03255e, 0x1bb035511ba0861d, 0x1b7edfcc1b6a5ad4, 0x1b5e188c1b40eaae, 0x1b2292dd1aecff61, 0x1aec0df51ad8889b, 0x1ad346201ac9156a, 0x1ac600321ab5e4b5, 0x1aa5fac51a8bc123, 0x1a84b3af1a369e2c, 0x1a237e381a1b1ce1, 0x1a01c16c19dc6311, 0x19a6122a19947977, 0x198ee37b1977b690], fw [0x267f55ce2669e5ec, 0x2655a83b2623807c, 0x26158068260fa779, 0x25e80cc825a1b003, 0x25994cc425922ce1, 0x258be5b4255cf3b9, 0x2557048025154fc6, 0x250bc061250b4c73, 0x24e1350c2493aab9, 0x23feac0023d8e263, 0x23d106cc23be2aaf, 0x23b29cba23a14727, 0x238b4a1723839c89, 0x237f70ed23573c3a, 0x234cf21d232f495f, 0x22f57b2d22f4efce, 0x22f04cd222d830e6, 0x22c8619122b8705f, 0x22ad6da722a38648, 0x228af1f8228a8db8, 0x227bb2ec226eae66, 0x226819ac22447b41, 0x222ec6f7221fcea0, 0x221283c621d94ec5, 0x21cc89f321c8cae7, 0x21b9bcef21763096, 0x216a93d720f4a96c, 0x20f3598320ecac16, 0x20d9484320b24f9e, 0x20756e59200a64b1, 0x2003b44c1ffc3bfe, 0x1fed867e1fdc256d], fw [0x2cbc36672ca7b131, 0x2c73374d2c5ca6b8, 0x2c5b9fb52c43e60a, 0x2c3089fe2c1f1ed2, 0x2c142c282c0cb838, 0x2bffcc0b2bf8239a, 0x2bddc4e72b920cb3, 0x2b800fd12b7e05cd, 0x2b793ccc2b429751, 0x2b2bf62c2b11f69e, 0x2ab1a2622a6a0781, 0x2a5629f12a522d7d, 0x2a2a45fa2a0c5d1e, 0x29e6896e29e101db, 0x29aae4a229a6d625, 0x29a448f3297380a0, 0x295ea8f22950429d, 0x2947224a293b7484, 0x293806ee28db8f63, 0x286f3be6284b6345, 0x283172e728201aa4, 0x28130bb327f26109, 0x27dda27027dda128, 0x27d33b9927aca208, 0x279b04942765fb62, 0x275287da273cbc72, 0x272d467d272500fd, 0x270c6f00270a6d4f, 0x27066c0a270320cb, 0x26e920ff26d1ab73, 0x26cbf2f9269d0cfa, 0x268baed6268b925b], fw [0x33caf32533bec05f, 0x339ed7f733905f0d, 0x3362ca28333cc3f4, 0x33304e3d330639ed, 0x32efe8ba329ed72e, 0x325c79d5324671ee, 0x321d75c831e6db64, 0x31c095da31a6aeb5, 0x317de0fd315aa078, 0x3155bd2f312a31f7, 0x311ad99031077f09, 0x30fd633130f8c4e6, 0x30dca8aa30d30052, 0x30c56a7230ab927c, 0x3096ac103085eee1, 0x3080f2633034acc9, 0x300cb6502ff3c686, 0x2ff31b4e2fc90347, 0x2fb1c6f82fb06f13, 0x2f73e03b2f73502a, 0x2f646d0a2f261701, 0x2efa8c6f2ee9ea7b, 0x2ee5516c2eaefd8f, 0x2e8aa1322e7d618f, 0x2e6d988f2e629456, 0x2e242aa92e241e62, 0x2e0a4e582dead6c7, 0x2de8e6152dd65528, 0x2daef23c2d512cfd, 0x2d38ef942d12e3b9, 0x2d0a615e2d00a0f8, 0x2ced67472ce05f35], fw [0x3b3967923b14ae4b, 0x3acda2053ab261df, 0x3aaff1113a93790f, 0x3a81e0ad3a7eaa10, 0x39eed8dc39e5e90a, 0x39df0fa23976ed72, 0x3972e79e395ad206, 0x3956b2c43923b1aa, 0x3922553b3900b3f1, 0x38fed0ac38f40f8b, 0x388fbe50382d8c3e, 0x37fb92ca37f24537, 0x37dccbfa37d05769, 0x37a0ca70378e545c, 0x376537433764f6c7, 0x37559cdb36b59273, 0x36b06400367eb57e, 0x3671af9c361ed253, 0x36111396360aba0f, 0x35e20f0d35c9acc5, 0x35be20c935a770b2, 0x359812a9354ece8a, 0x3533187234e3b504, 0x34cffeb134c9e83d, 0x34c0887534bfab52, 0x34b4eef934b0b07f, 0x349cfd8534953e5a, 0x346f525534659fe3, 0x34612892345ba0d8, 0x344179a0344030bb, 0x340f7e0734076be4, 0x33f9f8fb33f80ae4], fw [0x4098e83c408c0fac, 0x4078de5b4051e957, 0x402b8f574024eded, 0x4009ead13fd754d5, 0x3fa5ee423f8bb925, 0x3f756dad3f44aa92, 0x3f43e1223f3a6bda, 0x3f3a41a43f2f9e1b, 0x3f2e879e3eeb01b6, 0x3ee5ce0f3ec4213d, 0x3ec2116e3ec0dada, 0x3eb7afcf3eaf016f, 0x3ea86abd3e7fdf8a, 0x3e6fdeb93e6bad56, 0x3e6b029b3e610081, 0x3e5dc7833e4008aa, 0x3e3b329f3e37d678, 0x3e18e8cf3e139a52, 0x3dfe3c5c3dfb5d08, 0x3dd90d0b3db50528, 0x3d7cf6353d54a813, 0x3d4f9ef23d47bc99, 0x3d3389103ceb644a, 0x3cd754da3cd2fa1c, 0x3ccd242d3cad5300, 0x3cac52073ca63503, 0x3ca2f8d33c51564a, 0x3c39597c3c076d9c, 0x3bf9f8893bd0db28, 0x3bc4ddf43ba42563, 0x3ba2ae363b4b1605, 0x3b48bc283b3ce2fe], fw [0x47dcec1e47998123, 0x478d24f74785e6e4, 0x4763169e4753fb42, 0x47503d0447501722, 0x471a1fcb46d75aed, 0x46b88bf646b65d73, 0x46a5710c46a4605f, 0x469984e74685b00b, 0x465262f0464d3ef0, 0x4612ce9d4611e23e, 0x45fba83645f30405, 0x45a3bdb345902507, 0x458896d34564e7f4, 0x4562445d455ca58b, 0x45424916451ceb17, 0x44e84cdd44e68b58, 0x44d7bf3e44c23827, 0x4479a87844730bb0, 0x444bafac43f5a855, 0x43f2a35843e45aef, 0x43d16d6243d03e89, 0x43999b32437765f1, 0x437148b54307b800, 0x428d043b427346f1, 0x427324cc426b7d7c, 0x424ff6ef423df69f, 0x4238978a422985a0, 0x420167fe41dc9fa3, 0x41847441414bb086, 0x41479050412c3bab, 0x411106c240b37475, 0x40a68e43409cbe4e], fw [0x4d786da64d761092, 0x4d4eb9e14d1625ef, 0x4d14dfb64d0856f5, 0x4cf7b5ee4ce2a530, 0x4c9f043e4c931e5f, 0x4c8fc8cd4c4f3a1d, 0x4c4e42bc4c471745, 0x4c4079824c29dd9c, 0x4c132eb74bfbb814, 0x4baedfca4bac32dc, 0x4b8e42304b6a2ffd, 0x4b58213e4b4d7f57, 0x4b3bfded4b39f43c, 0x4b22e2dd4b009ddc, 0x4aba07e94a9d6aca, 0x4a6a4a964a30e6a5, 0x4a2d48764a26391d, 0x4a18847d4a06de1b, 0x49d38fe8499fe9b9, 0x4987c2a7497a3ba0, 0x495ee9ee4929642a, 0x49233f6a491ced13, 0x48eafbe448ce4d7f, 0x48b1d27a489e3acf, 0x489d9f26488f99c0, 0x487fe2ed487a4e11, 0x487418a448734070, 0x4869bc7e485eb3a5, 0x4848b51b48487d3f, 0x4833eba0482a03db, 0x4815008d4805a400, 0x47e86f9c47e7275a], fw [0x53d28a4f53935757, 0x53926521537c097f, 0x53745b0f537016b5, 0x5364ed6e535f4ca6, 0x535a9b5d5301cc70, 0x52ebd3b652db604a, 0x52d54b6f52d21639, 0x52d0e34d52bfd49b, 0x52ad0e565287e506, 0x5260765652516a8a, 0x5242f6135225e195, 0x5218f2ee5217cd49, 0x520dd37e51f37cba, 0x51dee18351d8df36, 0x51cb50a051a74bd7, 0x51809b4c5175ac0b, 0x5167cacd512a94ff, 0x510ea0fd50ef9e3b, 0x50c85e2250c10989, 0x50b01b2250844058, 0x50520b585021b3fd, 0x4ff6d7e24fc3fcfc, 0x4fc3a3534fc2c57c, 0x4fbfd6844fb03e3e, 0x4fab4ea74f9016cb, 0x4f8585114f83d4c5, 0x4f5fa3a94f5d4557, 0x4f56168d4f54cb94, 0x4e9602814e86c540, 0x4e64ee0b4e632e77, 0x4e2add904e26e0e5, 0x4dddcf304da4807b], fw [0x5b4a51135b2efbe3, 0x5b1029225ac162ad, 0x5aa4d53d5a928871, 0x5a8f18185a8d10bb, 0x5a3a393f5a1bc3c8, 0x5a0ca1015a08ecab, 0x5a002b0059c1a7f0, 0x59ab43aa59771cb7, 0x5961def3594f31ad, 0x59332b2c592c357e, 0x591bb36659015cf2, 0x58f4d92558de3b7b, 0x58a059465877be35, 0x58760f6658377ec0, 0x5813419457bbcff1, 0x57b3fa9b57ae2733, 0x57a3485c576f7b5f, 0x576316de575e1405, 0x56ca69ff56b57862, 0x56837613565d9cd8, 0x5651a530560af818, 0x55beb2b455a913fd, 0x55a296055598de12, 0x558a3faa55697c88, 0x5560263d555601ce, 0x5528889b550f6519, 0x54dafe8954a09d89, 0x549e43a654851be3, 0x5480e2b15478bb99, 0x546f90e25444cfe0, 0x54285aee54079709, 0x53ef9a1653e978b6], fw [0x62d55f9662c2bc0a, 0x62b1a9e76282898c, 0x622e27bb6225fc38, 0x62015ce561f7797b, 0x61bb155561a854e8, 0x61a59aee619373f1, 0x61909d1a616d4269, 0x616cc8d36125fd89, 0x611c85376104d0bc, 0x6100f95d60f23077, 0x60bd82d860a18c75, 0x608bd9ac6082bc18, 0x607d4dd8601d4159, 0x600db5125ffb651c, 0x5fe982c65fc1f936, 0x5fb9fbca5f91ff02, 0x5f7afe7e5f7a3876, 0x5f5f169b5f4a9951, 0x5ef043f35ed212f6, 0x5eb7e1f65e3a2996, 0x5ddf1afa5ddcedcc, 0x5dd400c15db9e8a6, 0x5d8af5005d8aef96, 0x5d7e81075d7ab310, 0x5d50d8435d391d4f, 0x5d0a96635d093cae, 0x5ce83b305cde753f, 0x5cbb46575c9ed944, 0x5c8cbce15c73493e, 0x5c6650bb5c1825c4, 0x5bf3e08a5b962653, 0x5b8a1eb95b6b9afe], fw [0x6746888a672f3e9b, 0x672ae343671ab768, 0x6719f87667047f33, 0x6703f30266fbb1ed, 0x66ee45b666e12bd5, 0x66d967ad66bd1eaf, 0x66b5d1fb66adeffe, 0x667d814066714d79, 0x6660fd6c66548160, 0x6630cb1f6622601c, 0x661c378f6611d649, 0x66106657660b0775, 0x65fe462d65f7df67, 0x65daa4db65c5397e, 0x65b4400f6575d610, 0x6574506d65495fca, 0x6543e5e7652c0495, 0x6511e9f664d251c7, 0x64c513bc64a355a8, 0x64847a22647bed5f, 0x64727d1c6454202e, 0x643ecdf2643cc722, 0x643c51186428e7d8, 0x64252e396423c287, 0x64141d9964032edd, 0x63ff579c63f4eb34, 0x63c4647f63b00aba, 0x638209c6636e5e98, 0x6364b327635fe0d5, 0x635e3d6a632847da, 0x6309bc5f6306aa67, 0x62ffea6162d91308], fw [0x6e0f17416df0563b, 0x6dcff1c56dc86a29, 0x6d9495136d600816, 0x6d529abb6d3fe219, 0x6d1f003a6d0dfd76, 0x6ce7c37a6c961708, 0x6c7a6c3b6c6c9071, 0x6c5cf45b6c590ef5, 0x6c27a6266c055421, 0x6c03178a6bf67fc0, 0x6ba5bf256b9fb285, 0x6b961c0e6b8ab0a0, 0x6b75da6b6b5a64a3, 0x6b5420376ae136f5, 0x6ad9c2c56ac672f9, 0x6ab60db56aac717d, 0x6a8c0bc36a36d50c, 0x6a3596696a302910, 0x6a0be06e69f2982d, 0x69f10a0069ee3051, 0x69c27f1169aec2a3, 0x69ac87c069a94ecf, 0x699669566986a9d3, 0x6975b553695109aa, 0x694aba7b69460e1d, 0x69330128692a8a49, 0x690a3ca968d45bc2, 0x6869ecf96850bd1c, 0x684aee5a68445410, 0x6838fa326838e336, 0x6833db1d682151cb, 0x681e9add681862a1], fw [0x73c32c5773881f6c, 0x736580157337d5fc, 0x73309af5731bcc4d, 0x72efb19672e7d30d, 0x72e2b50472d0322c, 0x72c74fc072a595b2, 0x729aca87726f885c, 0x7251c40c72516bee, 0x725116517225e8c3, 0x721aeb9271ec4eb5, 0x71eb4def71d4fb31, 0x71cbe28b71b83fb9, 0x71b3997a7194dc6d, 0x71847d3f717fbb25, 0x7178ac40716c12dc, 0x715642bd714b4ca8, 0x71348ec8710379b5, 0x70e21d1c70d233a9, 0x70c84e9b70c8390c, 0x708b24d9707e2aba, 0x707709077068999d, 0x706584ce6ff628dc, 0x6fd7fd796fd27a0c, 0x6fcd3f876fbb99f1, 0x6fb5ccc16f9633ea, 0x6f89369e6f70ee4f, 0x6f704eb96f65036d, 0x6f3a8bc96f03b344, 0x6ef810a26ef525e6, 0x6ed229b66eac32ba, 0x6e9d33ab6e6496ec, 0x6e340a756e330ecb], fw [0x79fa0b4979d440a0, 0x79ccc52a79b7239a, 0x79b223f9798eecc6, 0x795efc587936417e, 0x790f30b47905617c, 0x78fec11478fd8abe, 0x78dad62778b45c81, 0x787e59727846b9d0, 0x783740f477d227e6, 0x77c07d7b77b7cbca, 0x779f64067791b604, 0x778fdafd777e8de1, 0x7775e414777023b2, 0x775ee5157747eeff, 0x7738341d7722fc7d, 0x771a7ed377112598, 0x76fd990876e64285, 0x76d796c476c83152, 0x769553e576755407, 0x766550c07657c0ab, 0x761819e476097436, 0x75fda4d375da8673, 0x75cbea187577b58a, 0x7569887c753a307d, 0x7533c044752d57c5, 0x7527bba57500edcb, 0x74fb172574f81ce6, 0x74e894ab74d16cb6, 0x74a726f97498b2c0, 0x747ced9b743f6b1a, 0x743bef66740986fd, 0x73e5e2c473d22ace], fw [0x803a27c27ff52f25, 0x7ff1c4b57fe2e560, 0x7fd5d4b27fd2edbc, 0x7fbc74647fad37c9, 0x7fa56ea27f65812d, 0x7f43e1207f3f672f, 0x7f3e82c67f2c6ac3, 0x7f1e8e237f0c2d9b, 0x7eeda9567eecb0ac, 0x7ee806a47ee7a4b3, 0x7e9e67a47e927ffd, 0x7e2bb92d7e276bce, 0x7dd658bd7d9adf42, 0x7d93f32f7d91ef9c, 0x7d6db32b7d6d5e0d, 0x7d6d21bb7d5588fe, 0x7d3d32367d2ec651, 0x7d09fd6f7d0442b8, 0x7cf956d97cdae7fd, 0x7ccb16437c91a22d, 0x7c8f74867c884fd9, 0x7c8285cd7c6629bf, 0x7c50697b7c4dc95b, 0x7c48253d7c023268, 0x7be990cb7be6d1f8, 0x7bd804577bd35937, 0x7b89cb557b7ecfab, 0x7b6958887b58f4a3, 0x7b4c28f57af7034d, 0x7af3ded97ac546c3, 0x7a79d18c7a62cbd7, 0x7a5fc2827a1efa01], fw [0x87f6118087f077fb, 0x87dfb26987c1e802, 0x87b418e3879b645f, 0x879879128787613e, 0x877e14b8875d1c65, 0x8748877987424442, 0x874058e3872d7a08, 0x87060572870371b8, 0x86fcd347868dcb10, 0x8650a08785fe6e73, 0x85f0e6478597b83b, 0x85888ba4857aed01, 0x853aad3c85161fea, 0x84e6723b84e3ca95, 0x84e31402846b576d, 0x8463569e8462b61a, 0x8426110e83ecbc69, 0x83e37f1d83e001cf, 0x83bdc55c838b62f5, 0x83736f33836d8156, 0x8368310d8301b190, 0x83007a1f82e38b96, 0x82bf9dc18266f348, 0x8244e608823fb6db, 0x8239d05a82069941, 0x8203ef7381e96c0b, 0x81d82c59818a431b, 0x817e89df80d77d94, 0x80b5de0180a2c6a9, 0x809b96478083ffff, 0x8074f997806a905a, 0x8057e24b80536b9c], fw [0x8dfa018a8d97f884, 0x8d6c119e8d5b55c4, 0x8d1bf6568cf871c7, 0x8cefdfc68cee8e95, 0x8cb07cc48c750a79, 0x8c65626a8c5cbf9c, 0x8c36240a8c1fcbef, 0x8c19c0dc8bf6d7a1, 0x8be897c38bd606ed, 0x8bd18d038bcdf85f, 0x8bca49ae8bc6a406, 0x8baceb328ba0bfc7, 0x8b8260148b70c6d8, 0x8b382d388b33d67d, 0x8b2a40f48ae7204d, 0x8acc86a68ac687cd, 0x8ab2c0e08a7e795d, 0x8a5f0cad8a2bcd9c, 0x8a26d4f48a214875, 0x8a1d520a8a1bdb1c, 0x8a00d65489f556d4, 0x89eb97dc89b30775, 0x898ae8eb897c4ede, 0x897a2c50894b0352, 0x89413d2a893ca52f, 0x8920c70e890060d9, 0x88ecbbf188d0c5f8, 0x88ce179b88c99fcc, 0x889c93008869a939, 0x8866aa9e884806c1, 0x88443720880e8c81, 0x880c939d87fa60bf], fw [0x9528fee994faa447, 0x94bb9d3f948fbee2, 0x948dc097947880c9, 0x94641d1994513a58, 0x9418c9dd93fec927, 0x93e83bf193c22251, 0x93abff6a938806f6, 0x9383ea51937b32b8, 0x936c9c459350f7a5, 0x935081659333e2bf, 0x9330f214932b625d, 0x930cb81592cc1a20, 0x92c6b2c192c4405b, 0x92b150ea925d914f, 0x9255525f923bf178, 0x923b5d209234e7db, 0x9223b62992118738, 0x9207e6fb91f58f15, 0x91aea643915d8d54, 0x911259ab9100c2ae, 0x90e1850690d95afc, 0x909fd61e908725b2, 0x9076d8fe903de193, 0x9013b5079003f790, 0x8ff4e5d28fd397d8, 0x8fca9a4d8fc706e5, 0x8fa402028f5ca05b, 0x8f578b1d8f4e9215, 0x8f117a798edc5677, 0x8ed2c1258e70dece, 0x8e5bee2b8e352857, 0x8e32e9a28e2e68f9], fw [0x9be3831f9bc174af, 0x9bbc79939b94bcc2, 0x9b8d130a9b6a5573, 0x9b3a19309b20d93c, 0x9b01594e9ae9f09d, 0x9aa031699a9e7f22, 0x9a9e017a9a714e5c, 0x9a1b94239a19e686, 0x99f2249b99e9418b, 0x99d1b67d99cd20a9, 0x99be062299ba0410, 0x99b0f5b09957ae06, 0x9943464398fb5f15, 0x98aef48498629734, 0x984ca722984aebe1, 0x982bb95f980c7490, 0x97faf0d597f799d3, 0x97d83c5a9763f88b, 0x975d3c56974e2fe4, 0x97443cf497163f9e, 0x970b465896f93310, 0x96df8d2c96cf1b83, 0x96c18bcc96c0f5f4, 0x96a20749969fa90c, 0x969e5293966cc5e7, 0x965d1267964a3513, 0x96208d8f95cf6e74, 0x95b839c495abfd08, 0x95aac6e195a3ebfd, 0x959e463495648d1c, 0x9553cec495490cd6, 0x9548f179953ad8ba], fw [0xa2a740bba2a08ce9, 0xa298da66a28b3d4a, 0xa261a4faa24f24c2, 0xa24b2e59a2417c04, 0xa1e72ea2a1e1ad23, 0xa1cb8667a1b6e9e4, 0xa183ce6fa17cbe1e, 0xa1485afca142d3a5, 0xa0fabaa9a0ed862f, 0xa0dfb3d1a0dae66a, 0xa0d49d0ba0a1d812, 0xa09ef10da0923c2f, 0xa085543ba0619e7b, 0xa04bb894a0464bad, 0xa0305336a02f1ec2, 0xa011e5f6a003c5a7, 0x9fd278f59fc08bc6, 0x9fb27db59fa42df0, 0x9f8a6d759f101199, 0x9f0a224f9ed47d7d, 0x9e9e8e659e792f8e, 0x9e578adb9e248b25, 0x9dd2f1619dc71d74, 0x9d9eb1909d904078, 0x9d8e60a89d71ef2c, 0x9d4037ed9d385f12, 0x9d338fc99d239b8e, 0x9ceda4fd9cd54c61, 0x9cc808b69cb536a7, 0x9ca961bf9c97f53e, 0x9c8ef5239c7dc158, 0x9bf74c299be72a3f], fw [0xa8ae049ca8ad04d3, 0xa876b4a7a8425a37, 0xa821fc09a81d0a44, 0xa80b498ba7f687c3, 0xa7ee3ac3a7d09335, 0xa7d00a94a7ce16bf, 0xa7b5e3fda7ac355b, 0xa7a41448a7824143, 0xa769b7d0a7467eaa, 0xa74533bca6dc4b30, 0xa6ceec8aa6a4bf02, 0xa688b09fa681875d, 0xa63745e1a62ed8f6, 0xa625829ba6116e64, 0xa6100371a609634e, 0xa60635daa5dcb515, 0xa5c794daa58c7dd3, 0xa58ba64ea5874f46, 0xa55cc3f1a52a9f0d, 0xa524e43fa4dff526, 0xa4ae7cb4a481cdd5, 0xa47b4d0ea47ad1ac, 0xa467dfa6a44dc918, 0xa44dbff8a44b9a22, 0xa40e9f52a40863ce, 0xa4031656a3facf53, 0xa3e67899a3bf090b, 0xa3bcb709a371eb29, 0xa3578192a352c9a1, 0xa33fd225a330ba73, 0xa30b30a8a2de51d0, 0xa2dba778a2d458f7], fw [0xafef6f20afdd39fb, 0xaf976f64af657960, 0xaf12448eae9ee803, 0xae9b568cae937f02, 0xae65660aae591fd2, 0xae0f0726ae0d3b32, 0xadfd86c2adc47dfc, 0xad9d3516ad9b26bc, 0xad8eccf5ad88c884, 0xad835b2bad7f3675, 0xad6420fbad5a4a10, 0xad49d171ad1d81e9, 0xad06da38acf84acb, 0xacd7a211aca8bd39, 0xaca1e663aca0c712, 0xac8bbce7ac73b27f, 0xac723719ac49bb8b, 0xac155a12ac055583, 0xabb4fb14abaa1157, 0xab989d3eab58d43d, 0xab48ac6eab0480e7, 0xaaba4730aa1cac2c, 0xaa1b72dbaa19a6c5, 0xaa142e92aa0aeb14, 0xa9fd80c2a9f8d8f4, 0xa9f18d83a99e86b6, 0xa9831127a96d1af6, 0xa968d035a95d0e49, 0xa95aec21a92bdffd, 0xa92420fea92317d7, 0xa90266e5a8ff18bf, 0xa8db7e0da8bc7804], fw [0xb725fc39b6a32c46, 0xb6766b22b662fee0, 0xb647707ab5e87c95, 0xb5a9afb2b58f4671, 0xb54b8d96b53cfbbb, 0xb534c9c1b5092149, 0xb4e79840b4dae7a5, 0xb4c33b70b4a45147, 0xb4935f96b4857ac7, 0xb469a2d1b4378f3c, 0xb425e486b408952f, 0xb4074a88b3ecb6e0, 0xb3e48156b3dc10d8, 0xb3a4463fb393ab07, 0xb38863a7b3677e7e, 0xb3522ed3b34df103, 0xb348d6f8b318a897, 0xb30a6764b2f7e2bd, 0xb2df1fe7b2da4f76, 0xb2d3ebb7b2c91823, 0xb2c4206ab2c351e9, 0xb2bb7f67b2ae3192, 0xb2a536f7b27bb6a1, 0xb2234844b207f234, 0xb20202b1b1ee41d6, 0xb1b5feb8b1a8ea97, 0xb1a3fb4ab19d6375, 0xb1695598b15a5de8, 0xb146284fb13fe0b8, 0xb13c7dbbb0ca0ff3, 0xb08b28dfb06eaa33, 0xb0514f7fb047533c], fw [0xbe9b0c59be8b02e9, 0xbe8a37cebe89e4a0, 0xbe7aa0e2be74a84d, 0xbe6e6ac9be624001, 0xbe50f9debe30940d, 0xbdf6d499bdcdfd0f, 0xbd9d59e5bd8b261b, 0xbd522149bd3aa351, 0xbd3614febd310c50, 0xbd267cf8bd0f6465, 0xbc9d9b5ebc504fc9, 0xbc2f394abbddf959, 0xbbd21215bbb45f7a, 0xbba95e71bb8bdeb2, 0xbb89ec1cbb7c7b1c, 0xbb721d69bb5f28dd, 0xbb1a0d95bae50877, 0xbad3112dbab8f600, 0xbaaf7316ba7bfed3, 0xba638115ba48af5b, 0xba42f9acba2f4118, 0xba287603ba0551d1, 0xb9e8263bb9e70c6b, 0xb9bd5205b9b6e356, 0xb99f456cb98533a0, 0xb97a5f91b9745bf5, 0xb964b3a5b95fdcd7, 0xb954716eb92623c3, 0xb8e0352ab8caf206, 0xb8b6c92fb899f6d0, 0xb894ec15b7dbb174, 0xb798c88fb746d425], fw [0xc544edc3c53747bc, 0xc51d3f2ec4fd3c0a, 0xc4e98be8c4a6b48a, 0xc4a0b907c41aa813, 0xc41372f5c3d020c2, 0xc3c3b1d4c3be3e26, 0xc3ae5670c371d2ea, 0xc35a6105c349f179, 0xc34222f2c30066b0, 0xc2eeb3b1c293da45, 0xc293c8e8c292f2c7, 0xc288435ac24bcc4e, 0xc2341edec2107802, 0xc1fa6a43c1e6d298, 0xc1d8e4ecc1d83189, 0xc1c87ab6c1be3c6f, 0xc1911508c1808333, 0xc177f1d0c165ccec, 0xc158010bc116a84c, 0xc1031a4bc0cddd37, 0xc0b7c8a1c0a6410e, 0xc0723377c04d9fea, 0xc0337686c0253aa9, 0xbffef53cbfe4d4a9, 0xbfcba31cbf82b88b, 0xbf618659bf508080, 0xbf32d190bf2ffdbc, 0xbf235e5fbf1d38ef, 0xbf0848b2bef43124, 0xbeecac40bedf290b, 0xbede9258bed1cdfb, 0xbebafdbebeb81c6a], fw [0xcb6fd1aecb6ad915, 0xcb62d210cb618ab7, 0xcb4e971dcb40b810, 0xcb396fcbcb259d77, 0xcb1d640ccb1c9d51, 0xcb0dc0f2cac9b67b, 0xcab7b708ca593e80, 0xca42e229ca328675, 0xca313182c9f15a97, 0xc9dd152bc9c5cdf4, 0xc9a5864cc981b1fd, 0xc9778380c96a4bc6, 0xc95b8983c92b0df9, 0xc922d620c90c94c5, 0xc8f4b840c8c75b48, 0xc8b869aac8a5dd20, 0xc89eae56c838b8db, 0xc8066c89c80318b8, 0xc800a4b9c7f84fcb, 0xc7cd19dac7b9827c, 0xc7993c17c7833c93, 0xc75d931ac71fef44, 0xc6fbd556c6f4c376, 0xc6ed1844c6dc561f, 0xc6d4c4f4c68066e7, 0xc67bd57ec65d777f, 0xc62f6371c61786ec, 0xc5e7064dc5e60dee, 0xc5e5efd0c5e43edf, 0xc5c17d02c59dd546, 0xc59d3641c5973be0, 0xc58faf0ec57effd9], fw [0xd271dd8dd27044cc, 0xd225f340d1cea130, 0xd1924494d15c4257, 0xd154d2fcd151910d, 0xd13fde32d13f0be9, 0xd11fa53ad1197ac1, 0xd0d33c75d0b69b10, 0xd0a59fb4d056bdfc, 0xd03f2ad9cfe45525, 0xcfd4426bcfd30e9f, 0xcf9d7090cf862a43, 0xcf550758cf538fe1, 0xcf53460acf5201a5, 0xcf220967cf1c7b23, 0xcf161bd7cf001d4d, 0xcef1abc6cee94838, 0xcec9317fce807420, 0xce6c00f6ce0b6374, 0xce05f98acde87e04, 0xcd842c3bcd7c80c1, 0xcd56097ecd4b5be6, 0xcd2c091ecd04a722, 0xccf6cbbfcccdde89, 0xccad5c45cc7d1bf9, 0xcc7bcd39cc77c147, 0xcc7577aecc6b9b0a, 0xcc5b25e5cc4a6439, 0xcc2e5eb3cc23f813, 0xcc140dbdcbf9b148, 0xcbc60740cbbb7a6f, 0xcbb657ddcb9bf5c0, 0xcb9a102ecb973166], fw [0xd9f9d986d9de620f, 0xd9bf21a4d99fc2b8, 0xd98d7aadd988f5e6, 0xd9881e9ad984b586, 0xd97bf053d915cfd9, 0xd8dd49c7d8c39647, 0xd8c18d32d8bf3090, 0xd8bed392d8b92895, 0xd8a08557d8951468, 0xd891b469d87b2ea1, 0xd8566154d8362812, 0xd828c441d8272606, 0xd7e14cd8d7767474, 0xd7731124d76c802e, 0xd74828eed67a5ed1, 0xd66703e7d6654070, 0xd66170fcd6416c9c, 0xd60ba810d5e71b58, 0xd5e664f3d5e057b5, 0xd5c7942dd59bd9ba, 0xd58ac853d556a17d, 0xd547c763d501a5c6, 0xd4b4e05ad4a9371e, 0xd4a3e9d3d4953762, 0xd44f4ecfd42e2325, 0xd41a48a2d4128542, 0xd40b4556d40a1101, 0xd3e753cdd3d92a78, 0xd3c64a9cd3b42df7, 0xd3880858d38457ec, 0xd382d108d31816c6, 0xd2f2d4ded2e145ce], fw [0xe1f60681e1e66415, 0xe1bb2624e18ee6d9, 0xe160fa6ae133c8a2, 0xe104d9f4e0d6b09b, 0xe0ab0477e0ab0045, 0xe09a1957e062e7ff, 0xe05f0385e029c39e, 0xdf59afe1df568baf, 0xdf46ddf6df2d7798, 0xdf1b7c46df17a1dd, 0xdefdbe44def35ec1, 0xdeefb0a6de98f38b, 0xde928582de91f793, 0xde77811cde4049ef, 0xde299303de1ae990, 0xde157c37de08e859, 0xddcd11ebdda6dbf5, 0xdd9f44e0dd717fa1, 0xdd6c5a50dd4c924a, 0xdd3d82fddd3ade45, 0xdd11f946dc9a6963, 0xdc8cfab0dc6579d6, 0xdc41a7dcdc20e4ba, 0xdc1b3925dbffeda5, 0xdbb4c63fdbb2035d, 0xdb929549db8a27fe, 0xdb774a9ddb442303, 0xdb3be55ddb39f9fe, 0xdb26f914dadc9ef9, 0xdacc111fdab79759, 0xda99bf96da6051a9, 0xda383703da2332ea], fw [0xe7cb91aae78fb4b5, 0xe789806de7622c96, 0xe744295ce74341de, 0xe737a0d1e73160e0, 0xe728171ae6f2c2b2, 0xe69b3284e659adb2, 0xe63a8184e62929fa, 0xe60db5bee60b2853, 0xe5fa72d6e5ec47ea, 0xe5b9accfe5a7ac25, 0xe5a5f23ee59b1bfd, 0xe590ff99e5897b28, 0xe56d9277e56647a1, 0xe5403b62e528bda5, 0xe52683d4e4ee56ee, 0xe497748fe4871682, 0xe46b6ec9e463be8e, 0xe44c8652e431fa25, 0xe41f48b0e3f92009, 0xe3eebdf1e3e0120f, 0xe3d4a38ce3cd38f3, 0xe384ce20e378c0d9, 0xe3564176e34f9b07, 0xe341893fe3392539, 0xe2d65c4fe2cb3303, 0xe2bb4976e29a519f, 0xe289be9de2830787, 0xe25d9078e242cc50, 0xe23f6106e22d3b81, 0xe227c0ace2230330, 0xe221e735e21d0747, 0xe207ddf3e1ffd6f8], fw [0xeee18099ee9cfbc1, 0xee75c6deee5777c9, 0xee32ce9fee2fe480, 0xee0a2515edad2db5, 0xed90cfdfed28a72a, 0xed06614cecfcb388, 0xecc93e7becc386f0, 0xeca8959fec9c45a4, 0xec36e3d8ec29675f, 0xec0894a4eb91dc47, 0xeb8a367ceb7f0d72, 0xeb7c0332eb60a6d1, 0xeb47d0ffeb31f65d, 0xeb28eb56eb23298f, 0xeaba970feab4aaa5, 0xea9c2c44ea7bccb1, 0xea2fc458ea1de620, 0xea15a59ce9f58953, 0xe9eb45c2e9c48b9a, 0xe9b69312e9b1dadf, 0xe9ae169ee9ac5b13, 0xe955fdd2e93f0a21, 0xe92ab598e902fe26, 0xe8fa4079e8c3c20c, 0xe8b98618e8adae36, 0xe8ad507ae887c3be, 0xe8832392e86c44b1, 0xe85fbd1ae83f87f2, 0xe835c2fde8312390, 0xe825c259e81ac17f, 0xe80edbb8e8083612, 0xe7e9d363e7e6d9fe], fw [0xf5aa4461f59211e2, 0xf58b2721f54aca31, 0xf54157f9f52292d7, 0xf51b34ddf50f3ad3, 0xf50be46ff4f9c4a3, 0xf4b8315af4a6243d, 0xf494c0bef48759f7, 0xf46701f7f427bfd7, 0xf41b7ae5f415fcfc, 0xf39fe003f388fe23, 0xf3841fd4f37bd0a1, 0xf35e43e9f3569be4, 0xf330c337f3196c45, 0xf2f07d8ff2ed8bea, 0xf2e2c951f2d149f2, 0xf2bcbc53f26ad7e4, 0xf267dd9af24df945, 0xf242d5a9f2415239, 0xf220f26ff21644a4, 0xf1fcf44af1eaad8b, 0xf1d4e9d7f1d0cbfd, 0xf1b78f6af1988781, 0xf164ef5cf1011cdb, 0xf0ecfe9bf0c90f65, 0xf09abbd8f088963e, 0xf0776273f0711029, 0xf050dbdaf0257cf6, 0xeffd764feff151e9, 0xefe34d48ef70c7f1, 0xef68061fef231e3c, 0xef1fc2f6ef1b42a2, 0xef14a18feef260a1], fw [0xfc79c245fc08358a, 0xfbe41f25fbca5bdc, 0xfbaf8518fb9ffcdd, 0xfb98698ffb719b5d, 0xfb695acbfb5c756d, 0xfb589ddcfb48fd71, 0xfb1bfbbefb1752fe, 0xfa9e81effa82f531, 0xfa77e344fa743b78, 0xfa60c2bffa5cb381, 0xfa5a86b4fa5822de, 0xfa56bb32fa3303a3, 0xfa16de88fa09a48c, 0xf9fcdefaf9fbdf72, 0xf9ebabf0f9d8e7cb, 0xf9b4e6f8f9997535, 0xf9789835f969b7c3, 0xf91d58b9f91a9685, 0xf8ae48c0f8a5631e, 0xf88c6363f85f3ae6, 0xf82cc80ff82b26e2, 0xf8156824f7f6c869, 0xf7b8588ff7a449b0, 0xf79448bdf79323e0, 0xf7926e13f7700397, 0xf75e801ef70ad46c, 0xf6dc8af8f6b5b984, 0xf6adc970f68f65ab, 0xf685c9fff67bf00f, 0xf663879ff5f59b45, 0xf5da39f6f5d7c4db, 0xf5bb1b76f5ac8e18], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe4e226ffae9c2f, 0xff958c86ff923e59, 0xff80cc44ff655745, 0xff5921d0ff50d19c, 0xff4e5ce4ff3ad50c, 0xff350641fefe2202, 0xfef49de8fee5892b, 0xfecf21d1fe990f4d, 0xfe911b0bfe628a4e, 0xfe4b18defe25751c, 0xfe1f51cefe164d47, 0xfe03df87fdc41f71, 0xfdbd893afda59d3d, 0xfd9827d1fd8dd1de, 0xfd84c789fd841153, 0xfd6ea8d7fd694a58, 0xfd658feefd651e36, 0xfd5f8af6fd355432, 0xfd33382bfd2c16e6, 0xfd1cb8f2fcbbb447, 0xfcb6191ffcb0c8d6, 0xfc9c6dc8fc93309b, 0xfc8a9f38fc7bc68a]]
def HTl6 : List ℕ := [fw [0x50c996f04cffad5, 0x4bfa47a04b74a12, 0x47b65650470fbc2, 0x450ff5a04353a04, 0x421c30c04179607, 0x4150b8d0413d11c, 0x410f1f6040b10c1, 0x409937d03d9aedb, 0x3d1fb7603d0a6fb, 0x3cd897e03c011f7, 0x3ad1bd1039c8ce5, 0x392c2ad039181fe, 0x39025400368e9b9, 0x32cb661031f3e2b, 0x318217503049abf, 0x2f798f802b89fb5, 0x28e833b028dbcc0, 0x26c988f0269ea32, 0x22d645902271278, 0x210194e01f2080f, 0x1e2d3c701dc2fcb, 0x1db59c501d307b3, 0x1c08043019939ff, 0x193ca6e0190de3b, 0x170ac0e013c78b7, 0x12e9386011453b2, 0x10f05170108eec2, 0xe794de00dbafc4, 0xb2de030091a967, 0x83ec08007d1c42, 0x5f046f005e44f1, 0x334a1900001b9e], fw [0xa1f0cbb0a0c49bb, 0xa0b11c60a08461f, 0xa06b4830a04c253, 0x9f77a8209b5de80, 0x9898ca50970fe47, 0x970cce9094b22f8, 0x94b226c093a0a1a, 0x921b03009154bf4, 0x8d5ea8b08d5c387, 0x8c8774508c8357c, 0x8c79458085aac89, 0x82c599808279947, 0x81775cc08060409, 0x7f8c44907f8b342, 0x7e95ad807d66397, 0x7bced2c079cd5ce, 0x799e3aa07985803, 0x7963e020795d421, 0x78c027a077b6e1b, 0x73f4be20724efe1, 0x704bd3606e24e90, 0x6bab7da06b6ba49, 0x68a0474065a2493, 0x63797e3061ce964, 0x61735560610dd10, 0x60a0aa005f68aac, 0x5aa99220589b44e, 0x57ad6820577aa2e, 0x55eca1c055a82e7, 0x53ede470528d2b5, 0x51d3055051c9a13, 0x5107899050dbba8], fw [0xf882e2f0f85bc00, 0xf857fd20f716b85, 0xf424af90f205d16, 0xf201b610f1f0333, 0xf1182300f03a6f1, 0xefafc590edc5211, 0xed729f50ed6953a, 0xe93da570e783c86, 0xe4821090e41909c, 0xe3f98470e2fda51, 0xe2d2b4b0e108cdb, 0xde468e70dc52911, 0xdbdce5e0db8876f, 0xd6f2ecc0d58345c, 0xd52495f0d389d67, 0xd18da090cef3ff0, 0xce2d9bd0ccfa9a8, 0xccda7040c8f5cc0, 0xc8be81c0c7cb57e, 0xc6f701a0c6af674, 0xc6a4a820c2e7758, 0xc2dad4f0bdeb54b, 0xbcd31130bbf88c0, 0xba4c5ac0b9a7c39, 0xb6050dc0b5529b1, 0xb495de90b3d137b, 0xb1abed50afb5bbd, 0xadc9b710adb561b, 0xad767620aae2c42, 0xa8326b40a79d8ef, 0xa7760f00a4f3d11, 0xa47e5270a4078ca], fw [0x13a7d656139aa879, 0x1395b7a11393648b, 0x136d2f7b136a0574, 0x1359d8b9133948b3, 0x132c72b013228b19, 0x1320f7e4131755ff, 0x1303c44912e5d99a, 0x12ce11e012c8cd0c, 0x12b06eca12b00ea6, 0x12af27281297f4a7, 0x12934cf8128f6b80, 0x128ed2ce128bef16, 0x1282849f127c1eab, 0x1268c1a312633c56, 0x1252e6581234b893, 0x1234324f1231a147, 0x12282f0f119f7aa6, 0x119f08701198a7eb, 0x1196fb05118f4e24, 0x118338ae1175c90c, 0x11715a6b1146cc01, 0x1131b25e110c153c, 0x10c15ddf10bd7725, 0x10b554c810b21235, 0x10afc64b10afb532, 0x1067163010481ac5, 0x1033b71510204aee, 0xfff53170ff77d54, 0xfe780c40fe6a3a1, 0xfe697d90fd19021, 0xfccd2920fbc36a9, 0xf964aa40f9201e2], fw [0x1884155b187ce691, 0x18769741187107c3, 0x1870501418678f3a, 0x184dc04c182f82b9, 0x18125c9917f41c7c, 0x17c9c1e217c6e625, 0x17abbde317a6a8d0, 0x179afdcd1796d950, 0x1721a95817187a9d, 0x17010d9616d5f61a, 0x16cb507f16c0607d, 0x16a956dd169c69f3, 0x1695b4ac168f0ed9, 0x168c93e7167972b4, 0x166fcb651663db4d, 0x164cea4d16167a07, 0x161369c21608c679, 0x15e329f815db1d55, 0x15be7cf515a8d8fc, 0x158da01e155b1346, 0x155318c61528e5a1, 0x151a5f63150ce159, 0x15089237150607f1, 0x14da147114c5ab0d, 0x14b187f414b169c1, 0x14aaef6b147cabfa, 0x14610ea314606a02, 0x145905a214517969, 0x142fa756141c411e, 0x1417c778140f0d29, 0x140d209e13fb535b, 0x13d9eaaa13c9d29c], fw [0x1c6e8b091c4a80d1, 0x1c1875341c09b499, 0x1c05f9041c02304e, 0x1bf4dec41be08031, 0x1bcb87101bb307fb, 0x1b4be63c1b281b97, 0x1b16ba6e1b098474, 0x1b023fa01afe4d24, 0x1aed2f291aec1df4, 0x1ae4b7b01ad3eb69, 0x1ab2b1741aaa5ea6, 0x1aa461fd1a9e53fe, 0x1a900eae1a8fe1c6, 0x1a6e28611a6ad971, 0x1a68d6d91a6890b9, 0x1a557fed1a4d65e3, 0x1a4bf54c1a160c30, 0x1a0fe2ab19faec2d, 0x19fa21bc19e909bd, 0x19e7d32919d635f8, 0x19c9733a19b40d1e, 0x19ade41519a6d7d9, 0x19a28b5d199ccaff, 0x197fb031197ecd4a, 0x19622aee19579e72, 0x194e504c19312554, 0x1925b4d4192534ab, 0x190efd1718f4d78a, 0x18e8f1a918db1e60, 0x18dad01018b60f09, 0x18acd0fb18a4e65d, 0x1897a2b21884d0a3], fw [0x2117a869210a336a, 0x20e821df20af8f22, 0x2091993920893cac, 0x2084e40920756e59, 0x204a6ba82043e366, 0x2030366f20216466, 0x201d59f4201b341e, 0x1fd196201fd0a091, 0x1fc377871fbf4618, 0x1fad93231fa8843a, 0x1fa0a0c71fa0693a, 0x1f8363961f818989, 0x1f533f811f4f3a3c, 0x1f4449531f3f9e5a, 0x1f31c81c1f07ed1f, 0x1ef126331ef016f6, 0x1eeeaf291ec09381, 0x1ebf18041eadebcc, 0x1ea480df1e9ca881, 0x1e7d07fe1e7829eb, 0x1e5ad7461e590247, 0x1e5038b31e1b48a7, 0x1dcebffc1dcda7d5, 0x1da7b2b51d9b2063, 0x1d7aa7e51d507def, 0x1d4729b81d44cbde, 0x1d4490ae1d17f4f8, 0x1d126da11d0397f2, 0x1cfc50581cfb6cd2, 0x1ce835941cd81d81, 0x1cbd202b1c9ef542, 0x1c760e2d1c717712], fw [0x25922ce1258be5b4, 0x258a3d9125862239, 0x257d6e772575cc3b, 0x256ea7e7255440c5, 0x253b43b12535e2f3, 0x252d0c0a24cd951c, 0x24c3dbb724b79569, 0x24acb20124a7d9b4, 0x248c12002488c994, 0x24781f9a24721a2c, 0x2466136f2451f379, 0x2443e56224336d8b, 0x2411f43323e7d6db, 0x23dd2f4623d8cac9, 0x23d2ac2e23d0d220, 0x23cce4f623a02d31, 0x237f70ed233bf8dc, 0x231dc2ed231618a6, 0x2314cdb823010b4b, 0x22f361f122dbe8e1, 0x22c8256f22c07972, 0x229decbb228c122d, 0x22773553227458fe, 0x226f1ea1226eae66, 0x2259321922584a9b, 0x22578b48224fdab6, 0x2248d76a22447b41, 0x2241181a22179d56, 0x21e41e0a21dd55c2, 0x21dd2d5f21d4682c, 0x21cc695b216c4833, 0x21592d382131302e], fw [0x2adad73b2ab70f1a, 0x2a90e33e2a8b1185, 0x2a7d0edc2a7bc3e3, 0x2a75ba6a2a71e0ae, 0x2a63c2562a5de3a5, 0x2a3500062a2dc19a, 0x2a28b9ce29f68956, 0x29e8838029dfc505, 0x29cd20be29b4a9be, 0x29aeb31f29586280, 0x2957df5b29414be3, 0x293b748b293806ee, 0x291a36b2290e958f, 0x2904c77f28fc6643, 0x28bb5fd828ae1725, 0x28958014288e4936, 0x286a41f3283a5b89, 0x282aa81228248841, 0x281cae20280406dd, 0x27d4ef7f27c5fc8d, 0x27995959278a44a3, 0x27850b08274614bc, 0x27249b1b27233abd, 0x2722b063270b522c, 0x2706457726865d43, 0x268338482680cd9f, 0x267f198d2669e5ec, 0x265e43372659ee3f, 0x26342715262d16df, 0x262473932610f6ab, 0x260c20ad25e3c88e, 0x25c8669b25beac25], fw [0x2f2516312f23fba0, 0x2effdea22ef9829e, 0x2ed261782ecc573c, 0x2ea385b32ea301ce, 0x2e662d972e65c521, 0x2e5b14e92e4fed3b, 0x2e45cbf42e3856b9, 0x2e214d5e2df90e88, 0x2dea60d92de38838, 0x2dd1ff472dd19cad, 0x2dcb0b4e2db2f491, 0x2d77e36f2d38ef94, 0x2d32ae0f2d31c2b2, 0x2d20e2182d15c24b, 0x2d1006a62d0c17b7, 0x2d0af2ee2cf9664d, 0x2cc7b94d2cbc3667, 0x2caed4b72ca8d9ca, 0x2c9d59b82c5751fe, 0x2c540b372c3c8455, 0x2c35ed062c20e97b, 0x2c20e47d2c0f893b, 0x2c018c322be801d8, 0x2bcdc4382bab38a7, 0x2b95e2522b95d4a3, 0x2b920f6b2b88738a, 0x2b816a6b2b60ea88, 0x2b5b25652b3c91bf, 0x2b333f642b15b99c, 0x2b07d9662af75be8, 0x2aeaf54b2ae6ced3, 0x2ade69f52adce8da], fw [0x346486113442abb5, 0x344030bb342becf6, 0x33d6538c33a91506, 0x33a10281339d07b5, 0x335d48bb335bff27, 0x333a39e3332cb23e, 0x32daf2ea32dae57c, 0x32cc02f9329673ae, 0x328a0f2d32850c54, 0x326e1d75326a55f4, 0x3267d0b732340100, 0x31da27de31d75c27, 0x31c3701d31c0b492, 0x31be66c831b3af03, 0x31aa6e62315ee06d, 0x3142f675313c3f5b, 0x3131098830f8c4e6, 0x30f3eee830e9f08d, 0x30e398ea30b137f9, 0x3092d56c308f3937, 0x308e862c3081c83a, 0x306fcc5e305514c3, 0x305294c530515f6b, 0x303409522ffab163, 0x2fecf4ca2febed06, 0x2fe414002fc53bf5, 0x2faff7cc2fac1432, 0x2fabaad42f8a9f63, 0x2f79d5ae2f73e03b, 0x2f72c0102f716a3b, 0x2f646d0a2f4863b6, 0x2f438adb2f4078dd], fw [0x3a145de239f2a187, 0x39f0ff5a39d48194, 0x39c66e9539bf315a, 0x399ac7d3398b3d75, 0x397549313972e79e, 0x3920c1403915c898, 0x3905aefa38f616f4, 0x38f15de438e3408f, 0x38ca3cc1388be09c, 0x388828133877d092, 0x3861709b385382c1, 0x38332810383034fd, 0x380d8f2737d3d672, 0x37cb6bfc37c7f22e, 0x37c5d19337c1d7e6, 0x378b1ce337839967, 0x3713f0ea3712bcae, 0x36d9b70536d24579, 0x36c9d2f136b59273, 0x36ab96ce36a9e909, 0x36484fb936460f03, 0x363a7a0f362c5bbb, 0x3625354e36184957, 0x3616a737360e6bf3, 0x35dab9f035c9acc5, 0x35911020358cec01, 0x356edf683561318e, 0x354847a73506887f, 0x34f5bdbf34b4eef9, 0x34afcf263490e057, 0x3481df383480d969, 0x347629fc346990cc], fw [0x3e81777b3e637441, 0x3e628cc33e490c87, 0x3e47284a3e3c8b9e, 0x3e30b4ae3e2d07c2, 0x3e1436ca3e11deb5, 0x3dfc57e53df65836, 0x3de797ea3d9321af, 0x3d4f9ef23d4c1e73, 0x3d1bcf3b3cfbcfe6, 0x3ce3130f3cdfd1d0, 0x3cd45d8f3cd2b447, 0x3cbaf2d13cb1b2e8, 0x3ca635033c92d640, 0x3c5f521f3c5efd30, 0x3c54ac5c3c527a85, 0x3c3e53393c27f1ac, 0x3bf62ca73bcf0f49, 0x3bce8f383bc884c4, 0x3bc236d83bb6e5ad, 0x3ba9b4673b963cda, 0x3b8f1ea33b8c1163, 0x3b8594bb3b740420, 0x3b4fd66e3b4603c3, 0x3b3ce2fe3b3315c1, 0x3b29c1cb3aecd2eb, 0x3ae29ee23ab860a5, 0x3aaf63cf3aa1f6cd, 0x3a93790f3a92e2e0, 0x3a860eea3a7deb83, 0x3a7b32063a75d78f, 0x3a5a9ce53a54e019, 0x3a4ba9713a34a764], fw [0x42b293d542a45ef0, 0x429867d1429853af, 0x42895bb5426b67a2, 0x425d0b1f4241afb7, 0x4240f0c5423b9adb, 0x423a80ed422d117b, 0x422b77824222aa3c, 0x4208242441c01ba5, 0x41bf491a41bddce7, 0x41b5a7ea41afe785, 0x419e3648419116fe, 0x4185b4b1415eacb9, 0x4149d2304144fb86, 0x4142edfa4142b46b, 0x4141e757413a20d7, 0x4104027940c92d11, 0x40b34b2c40917423, 0x4078de5b40764e86, 0x4070581940705303, 0x4054782740461074, 0x401c96433ff94a16, 0x3fe30cf13fcfc5b7, 0x3f9ebaca3f989fc9, 0x3f5517ac3f3989d0, 0x3f2b81a53f2a272c, 0x3f1be3833f015677, 0x3ef28dc43ee2ea51, 0x3ed876963ed70309, 0x3ed000ac3ecabb9a, 0x3ec104f43ec025d6, 0x3eb6a65d3eae9c6f, 0x3ea902153e98a631], fw [0x4806cb7847fdf8af, 0x47f410ef47f3920f, 0x479a92f947998123, 0x4798a83847887cb4, 0x47503d04473a7311, 0x471e3119471d780f, 0x4707ad4046f53773, 0x46e2927a46c9fdd1, 0x46bd145d46b65d73, 0x46a5af8b46a10940, 0x469dcc2e469cd2ba, 0x4687510446831e04, 0x467d98b5467c0f86, 0x4664023a464598b1, 0x461c974a4618b8b8, 0x4600cb7e45f7a668, 0x45bfcaaa45a3bdb3, 0x45a063a5457483d6, 0x45669651456073d1, 0x455dcd5b4517f6a7, 0x45154f3a4506f1b5, 0x44deb2cb44d0471e, 0x44cf2c7044ada222, 0x44833658447e7500, 0x447801f944730bb0, 0x4472f8f9445ab78f, 0x4458ab03440c7c8b, 0x43d9245743d03eb5, 0x43b73efa43a1754a, 0x435ad36c434a25f4, 0x42f55d6242e50764, 0x42c3a93042bf40c9], fw [0x4d14dfb64d138c6d, 0x4d05b9b84cf2dada, 0x4cef3f364ce0a564, 0x4cbbd4bc4ca6b374, 0x4c94515a4c791b40, 0x4c5b87174c471745, 0x4c313fca4c2657f8, 0x4c1704724bf663d3, 0x4bc4d2704bc16a27, 0x4bb3ef214baf09be, 0x4b9e01564b6f9991, 0x4b58213e4b55b050, 0x4b3c6f8e4b3590b5, 0x4b222fba4b14e60b, 0x4b0f05844b0e7424, 0x4af46e474ad10d89, 0x4abd2c394aade419, 0x4aa82d3c4aa5f869, 0x4a95c94d4a953595, 0x4a6184184a5925c9, 0x4a500e1c4a4de94a, 0x4a427e654a33927e, 0x4a2dbd8e49f92205, 0x49c3466049abe187, 0x499ac71249991476, 0x495a071a494c1abd, 0x49398d1a492b9684, 0x49142b2848ef6278, 0x48d4411e48b1d27a, 0x48a7629e488f99c0, 0x488ba263484511aa, 0x48296e62480ebbc9], fw [0x5138d7a25134c498, 0x51306c85512d0cfe, 0x511b5e3a510fefe1, 0x510e688c50bb0c76, 0x50b1db4950a6ab0e, 0x509f72f4507397c6, 0x505e682a503df555, 0x501f1535501ee8cb, 0x5015f356500362d9, 0x4fff8ffe4ff2948d, 0x4fd9aafd4fc7478f, 0x4fc4ebb04fa734d9, 0x4fa35c0b4f95e498, 0x4f95bc4f4f898bd6, 0x4f88a6e24f8343a4, 0x4f794e584f6a9145, 0x4f5d45574f56168d, 0x4f488ef44f28c4e7, 0x4f0bd9124f04537b, 0x4efc90244eeb5632, 0x4ed9d9b54ed65d4c, 0x4ea203c44e8f4e7c, 0x4e64ea1f4e64b80e, 0x4e6160724e417789, 0x4e2fef084e2ced09, 0x4e29a0ba4e297f7e, 0x4e1e68f54e0ecb5c, 0x4dd696db4dae3edd, 0x4da4807b4d9fa6e8, 0x4d9ce7554d9a6f1b, 0x4d8a53594d4ce112, 0x4d2bdc534d2a5e5a], fw [0x55cf50c655be8af9, 0x55bd0a3755b52a08, 0x55a38d5c55a0c9db, 0x558bb4235589c426, 0x557b758455784263, 0x556f5cb45545f250, 0x554428185516f0f1, 0x5501ae8254ea1c82, 0x54d91c4854c6607c, 0x54bf6e4854a759c9, 0x54a0d863548cbf48, 0x5480e2b1545d39cd, 0x544774a8543d5e92, 0x542c59cb5406f8d2, 0x5401ce7653f169df, 0x53eb99e053db54d0, 0x53d44ab753d013bb, 0x53c9782f53973b11, 0x538ac458536db21f, 0x53392ae35317c8e8, 0x52fbc9bd52dec419, 0x52db604a52a58630, 0x529cef18529cdc63, 0x52765294527636a1, 0x527259eb524d1542, 0x5241772252369de3, 0x5211069851f06fd0, 0x51e49b7451e23cf4, 0x51d1312f51d0afc5, 0x51a16770519c4c56, 0x51972e29518c490f, 0x5189cd2a51391cbc], fw [0x5a7aa6185a688d87, 0x5a4da3bc5a458672, 0x5a2a93235a1ede5b, 0x5a1e90b85a0efef3, 0x59ea838c59d93f3e, 0x59c1a7f059a07e98, 0x598ce0b859771cb7, 0x5952b17c593bf44c, 0x592da276591c2c46, 0x5914e3c05900600b, 0x58f4574e58e2b08d, 0x58c1748a5896342e, 0x58840014587646a3, 0x58756219586912d1, 0x58281bac58174f35, 0x580c4e3e57ead321, 0x57d9e88657b6bc27, 0x57b66cd5577761ca, 0x575e14055746e499, 0x5741ad075726577c, 0x57196521570dca47, 0x57082ce756fa5186, 0x56e5221156d95594, 0x56d876fa56d595eb, 0x56d0894c56afffd5, 0x569bc3e756732144, 0x5666742656473756, 0x5633a2c3562feba5, 0x561725fa560af818, 0x5608aa53560695e6, 0x5604a29255fac179, 0x55f0489d55eab914], fw [0x5f13b4b85f041e96, 0x5f03d80e5ec11f1c, 0x5eb7e1f65eb25b44, 0x5e9479a55e8a2985, 0x5e76f0945e6155d5, 0x5e5f55715e42a25c, 0x5e3c730b5e2d5a9d, 0x5e133ec45e1312bc, 0x5e0a83e55df69949, 0x5ddd53145dd777ef, 0x5dd555d15dd36c93, 0x5dd2ceac5dc5a07d, 0x5dc21cf45dc09884, 0x5d8deb975d68f685, 0x5d60c8a95d5fd97f, 0x5d4050575d2c7b1f, 0x5d2ae7c25d240862, 0x5d03d1d85cb0ed25, 0x5ca87db15ca64a97, 0x5ca291475c9ed944, 0x5c7a9e735c69b353, 0x5c678f775c488def, 0x5c37e70d5c1daafa, 0x5c1825c45bef672d, 0x5bdeb44a5baaf84e, 0x5b74b10b5b5f41b7, 0x5b360d705b2625ab, 0x5b21351e5b18bd04, 0x5b1735c35b1677f2, 0x5b0d60005afccd01, 0x5adf96f65abbf038, 0x5ab3443d5a8c797c], fw [0x63805bf8637b0ab1, 0x635f4eb16346707b, 0x633eafc26313944c, 0x6306aab862ecd34f, 0x62c25cae62bf7161, 0x629ee77b629649a6, 0x628d7b7262827ac8, 0x62791b1462368a5d, 0x622947ae621f1e4e, 0x621ef62962065874, 0x61eb5cf161ea9ac3, 0x61e1096261ca0cd2, 0x61b6941661b29ef6, 0x61a854e86189d936, 0x617d1e44617798d6, 0x61758c3a6135e19d, 0x6130fc24612b71c7, 0x6112d45061007363, 0x60fe679860f9e206, 0x60f61dd060ea8641, 0x60d3ca9d60cfd79f, 0x60b09de760840c5a, 0x606a419b6064b624, 0x60557bbd6045e937, 0x6037051b603662f8, 0x601d81ab60139d97, 0x600ac2e45fc8ba05, 0x5fc7861d5fc344bd, 0x5f9089dd5f8fb9b6, 0x5f8e6cbe5f73db4c, 0x5f61653e5f54681c, 0x5f28b73a5f1f3503], fw [0x672c24986710f379, 0x670ba51166f88552, 0x66ed9c5566dd7697, 0x66a8c843668e4584, 0x668444a1666bc640, 0x66513943662ae6d3, 0x661bd656660e8c17, 0x660bdeff660773d5, 0x65ff5e5465fe462d, 0x65ed801c65e0c047, 0x659ff0f66598a98b, 0x65985fd2658604fc, 0x65737afa6552c5eb, 0x652c9cfe6527b079, 0x652597ce652165d6, 0x6512902b650e4b47, 0x650b6dfb6509c8c3, 0x64fa965c64d9ffc4, 0x64d251c764ce5b52, 0x64b87ab664aeaf64, 0x648f7cf1647cea76, 0x6478540c6474e84a, 0x645c029f64597598, 0x64507d3c6429ad8c, 0x6423c287640f21ee, 0x6400bd8c63fa1214, 0x63f50fea63f4eb34, 0x63f0981b63ddce95, 0x63c7b79563c161f3, 0x63be31fe63ab8b71, 0x639b635d63967da9, 0x638da2ed638209c6], fw [0x6ce5d90f6cd59e92, 0x6ca602426ca1fb66, 0x6c6130556c46d2be, 0x6c3e707a6c3bc12d, 0x6c3951fa6c1f59ba, 0x6c16fde56bf78b2e, 0x6bf4ecef6bf1b162, 0x6be9cbdc6bc6ce6d, 0x6bbf40876bb55928, 0x6ba5bf256b4061ed, 0x6b3a35186b31a180, 0x6b21d7c86b15d698, 0x6af409696af1929c, 0x6ad184846aa1f320, 0x6a85b1286a7a4a05, 0x6a6b88a86a6127f1, 0x6a60e93f6a5dd203, 0x6a034ec669ef74a3, 0x69cd22206983cd86, 0x6982e67a69606ffd, 0x6960106e6959e1f1, 0x6944f25068e13fe9, 0x68d827d468c04755, 0x68bef0d3689309ed, 0x68741bda686bdfa0, 0x6854702c6853d2ea, 0x68507d026842eea5, 0x681f6a16681862a1, 0x680ecfa267dc4153, 0x67d865a467b70a55, 0x67a3b9dc678c83ac, 0x6755362a673040cd], fw [0x70ec08a470eaeed0, 0x70e502d770e35139, 0x70cae44c70be74e8, 0x70bd087370785d8f, 0x7072af97706fe9c8, 0x7061baf2704132b7, 0x70369bf37031e0ae, 0x702d68f270219c96, 0x701935f5700c109e, 0x700433e96fe58dbd, 0x6fd2c3036fcee032, 0x6fc9cf4e6fb1df46, 0x6f781aea6f760c8d, 0x6f70a9906f6f79ff, 0x6f69ea2d6f66f52e, 0x6f3c23ce6f3a8bc9, 0x6f2edfb86f2d05de, 0x6f2586af6f1153df, 0x6f044a586ee90641, 0x6ed2f7b96ed229b6, 0x6ea3ffc16e8e80b9, 0x6e67c97c6e5adb0e, 0x6e43e58c6e309355, 0x6e2322de6de14394, 0x6dd849396dce61da, 0x6dcbbffa6dc3d521, 0x6dbbdc346dac821e, 0x6da483d36d9d6bba, 0x6d8729666d6d4d43, 0x6d5be02a6d529abb, 0x6d4aaa326d499a74, 0x6d3489586d2eef25], fw [0x7650d0c57645342a, 0x7627bcda7608b3b0, 0x76029d9f75ff3a27, 0x75fda4d375da8673, 0x75c7f5f675c5128c, 0x75c4f9c975b13eae, 0x75a881c775a40821, 0x759846ab757886a7, 0x756b5b8d754923af, 0x7546720a75423914, 0x751e8c0774f8aecc, 0x74ecf2b574e4fe71, 0x74a316507498310d, 0x747796a6744a05c4, 0x7449edef74124c55, 0x7403667773ae2106, 0x739fd0e5737e8cbe, 0x735c55747352bd3f, 0x732208d372fd64a7, 0x72d7f0a572d77d9a, 0x72d62f1572ad8520, 0x728af0da72885c02, 0x727d636c724b8a0b, 0x722cc5267216944b, 0x72111ab771c8ff98, 0x71bc969071b4a0bd, 0x719c82d17193be36, 0x718024fb716c12dc, 0x714dcfd87148cc0d, 0x713dd1c0711fa0c3, 0x7116a1a87110e1b8, 0x710aac7470f07809], fw [0x7b27de217b1df6e0, 0x7b1c23837b08b5cb, 0x7b07e1927b04a03d, 0x7af3ded97ad97604, 0x7ab4f1a97ab165c4, 0x7a9ebbcd7a8d2238, 0x7a3c0d707a311a9e, 0x7a14c60d7a0b17a2, 0x79fb75cc79e2e1dc, 0x79d37983798d2336, 0x7964b55a793529ea, 0x792502df79195509, 0x79163f247910504a, 0x7905617c78ee15c3, 0x78e1f5d778de7e4c, 0x78dad62778bb6314, 0x7885b31b7864c90c, 0x785a8818785a3934, 0x784b0d9d781842d9, 0x7816a051780ad001, 0x7800c7a077f71727, 0x77a41d8477a367b3, 0x7799ce4c776b0374, 0x774c1fd37736c83d, 0x7722ff2c770fb9c1, 0x770e228e770b373d, 0x7700b47876da229a, 0x76d126c976c8c9c1, 0x76b12c3776a801c7, 0x76a6a41676914dc2, 0x7670837f766e1beb, 0x76528f2d7651ebb6], fw [0x800dcaa680034fa3, 0x7ffada437ff1c4b5, 0x7fdcdc277fbdaf17, 0x7f8ed7f57f5ea710, 0x7f56f6c77f48f1ea, 0x7f3f63197f337238, 0x7f3247767f2f5c1d, 0x7ecb31eb7e7cbe1d, 0x7e693e4c7e65c81e, 0x7e5b99c57e4e2e24, 0x7e225ae97e10820d, 0x7dc4d9037dc47175, 0x7db2e5057db1ce7d, 0x7dac9a407da8970b, 0x7d93f32f7d8862d6, 0x7d6874537d64ffa7, 0x7d3d32367d193ec4, 0x7d1670b67d0e26f1, 0x7cf4accf7ce42cf2, 0x7ce26aa97cdac74a, 0x7cd5980f7c91a22d, 0x7c7a86427c6fd49a, 0x7c52cf867c502e50, 0x7c344c8b7c1c0067, 0x7c1711967c0ac91d, 0x7c06ac207c023268, 0x7bfb955a7bd71b04, 0x7bd714497bce909a, 0x7bc87d2d7bb53058, 0x7bae0a2c7b88c611, 0x7b5253307b4c28f5, 0x7b38de457b2abdf6], fw [0x845d9ddf8448828b, 0x8442f7478429ac3e, 0x84295f348426110e, 0x841615ac83ecbc69, 0x83e9a6b483df74e5, 0x83cbbe7d839b52eb, 0x83907cf0838cfa90, 0x8384e1a28384407e, 0x837340e0836d8156, 0x8348f45883303a14, 0x831ec18483171850, 0x83014da182f45876, 0x82e38b9682dad68f, 0x82d32daa82bf9dc1, 0x82abefff82a93992, 0x82a606fe82a2a94f, 0x829887ac8290b01f, 0x826e81278237bc16, 0x82219db281f5e4d9, 0x81f5a59981ceba58, 0x81cb3dc881b4ae46, 0x817614cc8173666f, 0x815fcadb815b0b36, 0x814737758140a0c7, 0x812d208c812ba7fe, 0x811901b18114f942, 0x8105b8d280e83624, 0x80b34b9c80ad7a02, 0x809f073d806c05f4, 0x805abf648052c689, 0x804e2195803c586d, 0x803693708026f8b8], fw [0x88bd483e88ae0fb4, 0x88aa612b88a97041, 0x88a7c65888a01f08, 0x889b6c8a88906768, 0x888d17dd888c4875, 0x888b194a887a7a84, 0x884c3eba8824e1dd, 0x87fe9a6087fbf38a, 0x87f00d4d87e80dad, 0x87e3fed187d11095, 0x87cae90287c0d44f, 0x879d2266877d355f, 0x8776a79487683d9b, 0x8745aab387256d32, 0x86f3d83786df3fe9, 0x86d3d00d86a960f7, 0x869f505e869ae128, 0x86845cbc866171d2, 0x865106a586356205, 0x862d47f2862b7186, 0x86204a8a860b3f49, 0x85ef7e8485ccafa7, 0x85c742ba85b807e3, 0x85a985a285850eec, 0x856f0d66856ee330, 0x85588188855392fc, 0x855204698548eacb, 0x85247911851fd143, 0x851a594d8505cad4, 0x84f716d784ec6136, 0x84e3a2fb84a8e8a5, 0x849310a3845f6f49], fw [0x8cf871c78ce993a6, 0x8ce4a8158ce34042, 0x8cdca5728cd901eb, 0x8cce9d888cb8ee58, 0x8cadf2de8ca9b1f5, 0x8ca4d7678c82f1e5, 0x8c81e07c8c698fad, 0x8c4683ca8c3cd2c3, 0x8c31b8c18c184a0a, 0x8c131de08bdee7b3, 0x8bc7c3828bc523da, 0x8bb8eb378bb21e65, 0x8b7d505c8b7aebb8, 0x8b6e4b8b8b6a2010, 0x8b674a618b2eff21, 0x8b2863f48b1cee69, 0x8b188d638b1740af, 0x8ae327688acc73bf, 0x8ac904fd8aac818a, 0x8aa8137a8a94479d, 0x8a910f5e8a90a943, 0x8a7325208a6b0d57, 0x8a65476c8a060eee, 0x89dcec1589d9dd01, 0x89c5e05289b7a87f, 0x89970d9389871c1c, 0x8953678289513047, 0x894ab641893fe606, 0x8932a5b289215967, 0x891663ba8911d3a2, 0x88ef5eda88dfe0ba, 0x88d0c5f888c99fcc], fw [0x9163c4ac915d99ee, 0x913cbdd0912ec922, 0x912c778b9120598f, 0x90fa3a2290be1cb5, 0x909fd61e909644f2, 0x908d088a907ad79a, 0x90658831901e6676, 0x901bbc959013286f, 0x900e908f90095f2e, 0x900805ee9005a975, 0x8ff1724c8fcb4996, 0x8fbb8e728fba57e5, 0x8fac73168f5f11d0, 0x8f5e878b8f5e05b6, 0x8f5bb5808f4e9215, 0x8f4cdcd58f389b1d, 0x8f23b51e8f117a79, 0x8f0cbfd48efc48f4, 0x8ef04f348ec60533, 0x8e7bb37e8e753913, 0x8e74555e8e543e00, 0x8e4bba3f8e1edb0c, 0x8e0fb8e58dff6856, 0x8dfae4068dfa1fbd, 0x8de5c3ae8ddbdde3, 0x8dd529e18dcc2f46, 0x8dcb33dd8dc91ff6, 0x8dc00fb08d9e005e, 0x8d96590e8d826bda, 0x8d6bf2ef8d16a5c1, 0x8d153a258d0049f2, 0x8cfd5caa8cfaba31], fw [0x953d7094950f1e8a, 0x950e04ba94cf2f28, 0x94c2f38694af8f0a, 0x94a70241949ed079, 0x9493dde09491e744, 0x9479cd3e94789c51, 0x94789317946fefa1, 0x94627390945f5237, 0x945c950394543fbc, 0x9450066f9434b5bd, 0x943261de94202686, 0x9418c06894093939, 0x93bf50ca93979008, 0x939191b4937c1d76, 0x936c9c459350f7a5, 0x9342b9859330b089, 0x932ab60d92f04b47, 0x92ef710292e562c8, 0x92d6fa0e92c76513, 0x9288c61b927eb0f1, 0x92751b0e926dcc74, 0x926354f6925e8c9b, 0x925c2dde925a2afb, 0x92449d29923b370a, 0x921a9755920fcd3a, 0x920e92b6920c7da6, 0x9207eaef91f2a6b3, 0x91e03a7b91d81a77, 0x91d3797e91cf3bf1, 0x91ca249591b2c3ef, 0x91aea643918e1739, 0x918220e391781a82], fw [0x9a56f60b9a4e2230, 0x9a4d2c3b9a3c3895, 0x9a32c9a69a2f4101, 0x9a2a3fad9a2839f0, 0x99e305c299e1f60d, 0x99da310299b6dc68, 0x99b40adc999ba09c, 0x998e4df799522598, 0x993c87ab9935a5d4, 0x993386dd992029d5, 0x98e9097998b38e07, 0x98aaefe2989757f1, 0x98900029988c0d7e, 0x988a855e98888470, 0x986b98ab9857cc89, 0x984d754798314211, 0x97ed18a897d576e6, 0x97d2bf5597a36f0f, 0x978083c29779cc51, 0x97784f53976b5514, 0x975d3c5697159393, 0x96fcffae96f695e5, 0x96ed933696b830a9, 0x96b0e46b96a3736b, 0x969e000b969915b8, 0x96857eac96785ae9, 0x966cc5e796531ff7, 0x9644049b95d66b65, 0x95d15b6395abfd08, 0x956fa7aa956d578a, 0x95610cfd955e7d72, 0x955bc23795524c62], fw [0x9fa87c5a9f9ce998, 0x9f99cbb89f89dd62, 0x9f5336809f26d631, 0x9f24c69e9ee53675, 0x9ee005c99edcd581, 0x9ec590569ec29846, 0x9e9e7d389e98cb39, 0x9e792f8e9e73203f, 0x9e691b419e344162, 0x9e30c4f99e0364f3, 0x9dff41e79df0717d, 0x9def68979de21c05, 0x9d960b039d72c49d, 0x9d45ca8d9d239b8e, 0x9d2162929cfaf286, 0x9ccde2399cc808b6, 0x9ca989c59ca77b82, 0x9c6c52309c43ec79, 0x9c3433e09c1c6a90, 0x9c0815d29bf339b4, 0x9bd387bd9babbf64, 0x9ba1c9e29ba0e264, 0x9b970d479b898944, 0x9b7249369b34142c, 0x9b3110449b2cb5d3, 0x9b25ed8b9b17d234, 0x9b106dd49b066669, 0x9b01594e9adc3395, 0x9aade80d9aa97348, 0x9aa1c5019a9e017a, 0x9a8b237e9a867814, 0x9a63e7f89a5cfc7a], fw [0xa41bb08fa41889e6, 0xa3ee5397a3e2a5aa, 0xa3e2968da3d38603, 0xa3c5a6a5a3c1fb00, 0xa3bf090ba391a78b, 0xa38f85b3a3541b64, 0xa33f211fa31f481a, 0xa30ad4bca2fce074, 0xa2ee5071a2e6ab83, 0xa2dc08f7a2d3d980, 0xa2c03466a2aa34e2, 0xa2a41962a2a33bc3, 0xa28b3d4aa286770e, 0xa27a1e75a26ca6f1, 0xa25b48cda244fe0c, 0xa23126dba20419cb, 0xa2034e6ea1f31bcc, 0xa1cde297a1c0eca6, 0xa1a75f36a1a00d6e, 0xa183ff29a1709e78, 0xa161c6d8a15253a7, 0xa1330a7da10d063d, 0xa10ce81fa0e8e051, 0xa0dae66aa0cda2d1, 0xa0c773ada0c5200a, 0xa09e5362a06be612, 0xa05e400ba0478f57, 0xa0464bada0243459, 0xa0130c3ea0108437, 0xa004b855a0007a88, 0x9fd494f49fc7b156, 0x9fbdd31e9faad4db], fw [0xa8dfda01a8d0dba1, 0xa8bc7804a8b8b321, 0xa8a37910a885556f, 0xa871db5ca854479c, 0xa8507e64a842d144, 0xa834767ca82c1b07, 0xa824f891a821fc09, 0xa8204da0a81dc40e, 0xa8111805a7cf6602, 0xa7b9d291a7b80522, 0xa7b79362a7ad5ede, 0xa7a41448a79e24d0, 0xa78e63bda7846573, 0xa769b7d0a73c4c3b, 0xa6ecff8fa6be29b5, 0xa6a2d596a69fb958, 0xa688b09fa661ae49, 0xa658d2aaa62e1758, 0xa61d914ca60aa7b3, 0xa60635daa5f9dff1, 0xa5f953dba5f8f02d, 0xa5d45a20a5cbe25e, 0xa59bdcf3a58036cf, 0xa573e2eaa5597ec4, 0xa54d81afa5347030, 0xa52e3f59a507a0e5, 0xa5040d7aa4c74aea, 0xa4b47d4ba4acc81d, 0xa48c0f99a47143f6, 0xa46b64efa462c56f, 0xa4520648a4338d14, 0xa421fc02a41bbc16], fw [0xae0cd100ae083e1d, 0xaddfdf91ada795c1, 0xad93dd76ad8af7be, 0xad87a69cad2ac99b, 0xad22550dacf5997f, 0xacea7387acc85edd, 0xacc0d4aeaca7f4a4, 0xaca63074ac815fac, 0xac71a838ac407310, 0xac3829a3ac1a0714, 0xac158fc3ac04957b, 0xac0446c0abfa34c4, 0xabf497ecabefd3ef, 0xabe6041aabe4743c, 0xabe0dedcabdd5753, 0xabb6b53eab60ce3b, 0xab42fd8aab42ea21, 0xab3e5fa5ab24e67c, 0xab094c5baaebb808, 0xaae4b56eaaab4c74, 0xaa7e9786aa6f4522, 0xaa6d5cbdaa6ca65a, 0xaa59d4b9aa4901b6, 0xaa328856aa15798f, 0xaa10e106aa104087, 0xaa0a6ac6aa003701, 0xa9f2a87fa9f1476a, 0xa9935113a98f2786, 0xa94dfa27a916bb82, 0xa9136b49a912cd85, 0xa906a300a903d7b2, 0xa8f4c815a8ec3b33], fw [0xb239f5adb22f28b0, 0xb2000b82b1e0ad8d, 0xb1d1190ab1ca27f3, 0xb1bf4198b19455e9, 0xb188694bb1770aa9, 0xb167aca0b157ad59, 0xb15626f0b1403233, 0xb12d229cb12a84f5, 0xb0d16c83b0a69281, 0xb09febb2b072f983, 0xb0442581b03c2bbf, 0xb0289e15b01a7f5e, 0xaffaf025afef6f20, 0xafdf17feafd705db, 0xafc992f2afbc2fb1, 0xaf836ba4af7f449e, 0xaf74f384af5faa9d, 0xaf40c2a8af3d858f, 0xaf3a02d0af397d91, 0xaf323da5af310950, 0xaf2dca12af199e74, 0xaf159683aeee369e, 0xaee53aeeaed5d3e4, 0xaed583caaed41652, 0xaebf60a1aeb04b2c, 0xaea9c957ae9e8e85, 0xae941ba0ae78f59c, 0xae71bdf9ae7135aa, 0xae66f526ae66839b, 0xae62ccaaae622ea2, 0xae566243ae4d2b92, 0xae3f0f15ae227c6d], fw [0xb7020ebab6fb1c72, 0xb6f911c3b6f66be6, 0xb6e44842b6d8fbac, 0xb6b078f3b6a75d9e, 0xb6827efdb662ddac, 0xb660f24db65963c6, 0xb64e4407b63ecb65, 0xb6386bebb6313de0, 0xb62f3d17b6286999, 0xb5f7273fb5ed0ce7, 0xb5c0b7e5b5bae9b2, 0xb5a7e9e8b5a4f045, 0xb5801651b5775d27, 0xb55cf30ab53e20c8, 0xb534c9c1b52b5e0b, 0xb4f34ba1b4efbeeb, 0xb4e619f3b4afee35, 0xb4a88a74b461ba31, 0xb408952fb406ae92, 0xb3fe625db3ecebba, 0xb3ea8e96b3c489a3, 0xb3c25b20b3bc0cb7, 0xb3ac980bb3a4463f, 0xb36f2fa2b35d2061, 0xb35013c5b34fbc90, 0xb34e1e55b3430a41, 0xb32536d2b32458f7, 0xb3084527b307c923, 0xb2f90705b2cab894, 0xb29d6cc3b2852c6a, 0xb266c4f8b24e46c3, 0xb24d3cd5b246a825], fw [0xbae7b0a7bae78318, 0xbae6ce11bad62bca, 0xbaaf7316baa1a813, 0xba9fb917ba9a3685, 0xba8a7f20ba89d6c0, 0xba7d805dba771789, 0xba546fe7ba3bc3f5, 0xba0c114eba0359d0, 0xb9f9ff2eb9ecfebb, 0xb9e41a70b9de9d13, 0xb9da0becb9d9ca50, 0xb9c0c07fb9bd5205, 0xb9b8efe2b9b819d8, 0xb9ae1be0b98767c0, 0xb9693a39b9506dd9, 0xb93e23a1b93c7486, 0xb938db72b9202067, 0xb91f38e9b9175690, 0xb90fc5b8b8d11ba2, 0xb8ca5a30b8bb5798, 0xb8a44410b881a0a1, 0xb878102fb8768b91, 0xb875cefab8682fac, 0xb8647b4cb861d694, 0xb84d6592b820f041, 0xb8065088b8026752, 0xb8017c95b7fa5ea7, 0xb7ea30cdb7c7b462, 0xb7c0f29ab7ad4dcc, 0xb7ab248cb791a450, 0xb773a407b768a02b, 0xb762bce6b71aaffc], fw [0xbf0aeaf3bf086273, 0xbeeadf30bede1ba8, 0xbed51280beaf2e1a, 0xbea90b9abea90a97, 0xbe7d39c5be7ae1d6, 0xbe700bc9be6fb427, 0xbe6aa580be699dcc, 0xbe5d54e9be46a7df, 0xbe3b1773be34fde2, 0xbe0d9096be079b51, 0xbdfd549ebdeb8969, 0xbde125babdb00f67, 0xbd919b5dbd6f2a43, 0xbd4eb8fbbd4607db, 0xbd3614febd33c6e9, 0xbd1b4a7dbd172a47, 0xbcf1e241bcc3d9cd, 0xbcb411b5bca3c07f, 0xbca387d2bc9b1464, 0xbc9821ddbc92bdbd, 0xbc81dc5dbc76283a, 0xbc5ac0f1bc5783d5, 0xbc4d182cbc487852, 0xbc43a09ebc3df52b, 0xbc2d9f2dbc1ba42b, 0xbc02b987bbeb9e2d, 0xbbd922a0bbab0598, 0xbb98c220bb85fbd4, 0xbb6f2c24bb50bbed, 0xbb42045ebb28aa00, 0xbb143bffbb0b6236, 0xbb0a05d1bb05462c], fw [0xc4bcf781c46ac783, 0xc455d565c451ade7, 0xc449e808c425c8e6, 0xc402b7dcc3e49a84, 0xc3aa1be1c3691b1a, 0xc3670b64c35a6105, 0xc357fd7cc33a5540, 0xc3239539c31e404c, 0xc31042efc30bde29, 0xc2ffb7cfc292f2c7, 0xc288435ac28224e3, 0xc2643895c2502920, 0xc24e6bebc24ba056, 0xc24686d5c23c8457, 0xc23971b8c21cd8e7, 0xc20bbb50c1fa8637, 0xc1e17c35c1daa04e, 0xc18d962fc16ac38e, 0xc15db06bc143fd2a, 0xc13220a2c111e30d, 0xc10fda5ec0fcd489, 0xc0f57663c0f1dd6b, 0xc0bd77a4c0b60c6a, 0xc0aed08dc0ac4351, 0xc0a86bf5c0985f9c, 0xc0948ac6c04fb5f4, 0xc03a8a05c02eacd5, 0xc0135066bff7d163, 0xbfe91182bfbe6cde, 0xbfa10759bf926718, 0xbf58f274bf3f9045, 0xbf19d12bbf177dcf], fw [0xc93e067fc91e53d8, 0xc908a631c8feaf8a, 0xc8f4b840c8ddd471, 0xc8b5856dc8a19398, 0xc88f3e4ec86306d8, 0xc85f62c4c83836fb, 0xc833edfbc82d599b, 0xc81ed414c81614eb, 0xc8101379c80318b8, 0xc7f86ca4c7f5f1d5, 0xc7d2d45ac7c33df3, 0xc7b601f6c799bffe, 0xc7893722c784a014, 0xc781b44bc779a1c2, 0xc75ddc27c73d1d4b, 0xc72d59f4c71d194e, 0xc70be059c7098e33, 0xc6f27cd4c6ed640f, 0xc6dc561fc6d037d3, 0xc6a2fb81c69c0fa8, 0xc683d035c67a4c5d, 0xc66ec94ec660181f, 0xc64e1e6fc600809c, 0xc5e93df6c5e5efd0, 0xc5e18f5ec5dce923, 0xc5cc65c0c5c5b02e, 0xc5a329dfc59d3641, 0xc5877968c56cd1cc, 0xc524e6dbc521ab02, 0xc51742cec50cba42, 0xc500b43ac4f76094, 0xc4d8d32ec4c946e7], fw [0xcf550758cf161bd7, 0xced4d813cebba803, 0xceac9bd5cea1b030, 0xce8f6e92ce8cbfe1, 0xce6bb257ce59518d, 0xce577efdce51fb2b, 0xce0b6374ce060c61, 0xcdfb277dcdeeaff1, 0xcdcd989fcdaa5106, 0xcd76e5cecd74f194, 0xcd7488facd4f909b, 0xcd496177cd454602, 0xcd3764c4cd23ec99, 0xcd0fe49ecd04a722, 0xcd0307ebccf34a09, 0xcccbcc47cc5bc155, 0xcc5b25e5cc53da4f, 0xcc28152acc23f813, 0xcbf9b148cbc671d9, 0xcbc1b427cbbbc684, 0xcbaf8e8dcba22f47, 0xcb933d4acb77d429, 0xcb2c710bcb29366b, 0xcb225840cb101335, 0xca9757a6ca854a7e, 0xca7bf6deca5d1249, 0xca1bf7a6ca03d5cc, 0xc9c74404c9c3f410, 0xc97da99cc9756800, 0xc966b06bc95ef109, 0xc959c6eec94fd003, 0xc94bfaa2c94b267e], fw [0xd4cace75d4c06d84, 0xd4a032ced49af751, 0xd4953762d490b012, 0xd46ff33dd46c18bc, 0xd465a70fd464392c, 0xd447f810d4418ed4, 0xd3963b85d372e253, 0xd36cfb19d3544a44, 0xd34f4ad9d33e85ea, 0xd33448b9d31db2e8, 0xd30bddcad2f26cc3, 0xd2e145ced2cbd902, 0xd2bb410cd2ba1c2f, 0xd2b96662d29a03f6, 0xd28c957dd287f7f7, 0xd2565e76d253100a, 0xd23a63b2d22b4856, 0xd211e1f8d1e14a6c, 0xd1d2a424d1ce6f51, 0xd1a18c81d19abe3b, 0xd18b2858d187eb0c, 0xd1687809d15546cc, 0xd12fc034d0f9e697, 0xd0f82292d0bb92a6, 0xd0b21f70d09b2577, 0xd09b01fcd0670455, 0xd0507ca8d03f2ad9, 0xd0363322d01f48a5, 0xd011737dcfd73100, 0xcfbbb90dcf8d91ac, 0xcf7c31eacf75deb6, 0xcf628db2cf5b2f11], fw [0xd8cc958cd8ac4fd1, 0xd88c1685d88a6957, 0xd87db14dd8666206, 0xd8609282d85dbb1e, 0xd85c4c81d843b141, 0xd842e335d81f7eb9, 0xd80cac57d7ec2cca, 0xd7e5c072d7de1c5e, 0xd7dd116ed7c98e04, 0xd7ba28ead791e35e, 0xd788736fd77d6422, 0xd75e1340d7549ca8, 0xd74fbdcbd741c8c6, 0xd7392b30d7373e19, 0xd710b96bd6fe95da, 0xd6ee46d4d6d67d67, 0xd6c03864d6a2feb3, 0xd697031ad69675e1, 0xd6746f34d65eb20f, 0xd64c69a1d6400f14, 0xd63aabd6d63749a9, 0xd62f8ba0d611a924, 0xd5e2d1d1d5d8879b, 0xd5ae4f61d59141e7, 0xd58dc57ed589c455, 0xd587f342d57d4297, 0xd56ff063d56c2b83, 0xd5596bf6d5568e61, 0xd546b6aed5309cdb, 0xd522d7c1d502c523, 0xd4fd8631d4eb4d5d, 0xd4d4b57ad4cc4600], fw [0xdcde77b9dcc3e3f2, 0xdcc1ca6edca7b0cf, 0xdc86b8f8dc72938c, 0xdc7141b1dc71266c, 0xdc5e93d5dc4f4281, 0xdc4e8cb3dc35f538, 0xdc20e4badc08092a, 0xdc041000dc02ec8a, 0xdbfdfaeadbf353aa, 0xdbecdb50dbe1aec8, 0xdbdd4f09dbd6133b, 0xdb76d67adb710edf, 0xdb6198f9db6177f3, 0xdb5c8416db44277a, 0xdb26f914db1a3348, 0xdb0a14abdb0354a9, 0xdaf36aeddaf1df57, 0xdad5947edacd7128, 0xdab936a8dab73c73, 0xdaa30212da8c4f94, 0xda877bedda801a1f, 0xda2974b2da251a51, 0xda1b9637da19fb23, 0xda111442da0ce588, 0xda03f8e6da009347, 0xd9c0079cd9bf9225, 0xd9b5c416d9ab1160, 0xd98ad15ad989829d, 0xd95a8ef7d93d4596, 0xd928c04cd8f995c1, 0xd8f8e1e7d8e415b9, 0xd8dd49c7d8d8d6a5], fw [0xe183da06e171acb5, 0xe15edb09e153d6e9, 0xe143e1aee1287266, 0xe1276c9ae0fa4a06, 0xe0de287be0d6468d, 0xe0c01053e09dcdf3, 0xe097ff1ae06b52e0, 0xe04448eae0421713, 0xe030c88ae00fd2fe, 0xdff1600cdfe3b790, 0xdfd6dd4ddfabbf80, 0xdf8df1c3df47f61d, 0xdf46ddf6df408158, 0xdf3e72dbdf2d7798, 0xdf23c515dee1b935, 0xdee14154dedf4a74, 0xde96997cde925601, 0xde7db678de78927b, 0xde7185e0de4eae62, 0xde412f62de2c2545, 0xde247c8fde22b4a2, 0xde157c37de0f7762, 0xddef1bedddc71372, 0xdd9f016fdd991505, 0xdd93a5c2dd7c97a1, 0xdd745608dd603711, 0xdd443961dd40b1ee, 0xdd3c62cadd3ade45, 0xdd392fe4dd21d97c, 0xdd14cfdcdd142eb8, 0xdd0db268dcf59780, 0xdce55be4dce3fb26], fw [0xe75755abe6ff5836, 0xe6eca0cae6d4e9dd, 0xe6c22b16e67786ee, 0xe66afa05e6616bcd, 0xe6491cd1e645d4f0, 0xe6326503e62e24af, 0xe61e365be61dcb6f, 0xe60f6d3ce6066f03, 0xe5d9442ee5c9dd01, 0xe5c37e72e5c0a3f7, 0xe5acd869e5a9c81e, 0xe5a7ac25e598d114, 0xe5897b28e58458f6, 0xe578e8c6e566034d, 0xe548fc44e53a492b, 0xe5136d29e5055ba5, 0xe4f3db3de4e60cb5, 0xe4d32ff1e4b6445a, 0xe47dd8ede47c4c71, 0xe43986f0e43120dc, 0xe413ee07e403f015, 0xe359f979e3564176, 0xe353d97de34796b9, 0xe3162281e3088768, 0xe2f82e18e2f6f6f6, 0xe2e1e0afe2deb741, 0xe286d70ee2551923, 0xe23fbdf1e20e0bb1, 0xe20a68bee208df1e, 0xe201af9de1ebd186, 0xe1e66415e1a29782, 0xe1a14e64e1a11dae], fw [0xebca8d71eb86abbc, 0xeb779388eb70cdc3, 0xeb6dab7ceb661796, 0xeb4f58f0eb3fe8b0, 0xeb341f4ceb2bbf7c, 0xeaf34819eadc55ff, 0xeac8bcc4eabc65c5, 0xeaba970feab4aaa5, 0xeaac781ceaa9905d, 0xea945cd4ea84995d, 0xea7f1fc7ea7eb43b, 0xea7bccb1ea7af4ba, 0xea69e874ea59fce3, 0xea3ce08fea390fd2, 0xea2fc458ea19ce98, 0xe9e6e5aae9d535f2, 0xe9cafc7ee9c894c3, 0xe9c7fefde9bb4760, 0xe99390a7e98ccda8, 0xe96800abe9220ff0, 0xe915fd10e90aa9ee, 0xe8f7712be8e40204, 0xe8bfdcaae8b94159, 0xe8987194e8904fc3, 0xe865b0ffe85fbd1a, 0xe849a921e82f0108, 0xe804a180e7f0cdf8, 0xe7eb8b70e7ea1d6d, 0xe7d14470e7b5cfca, 0xe79629c9e78b32cf, 0xe7873fd1e78733f6, 0xe777aa5de757fcdb], fw [0xefeb08e4efd8620b, 0xefa99edbef9a837f, 0xef8f35cfef8b10ca, 0xef81d9ccef670df2, 0xef50e3b5ef4b3568, 0xef0034eceeffa760, 0xeefe93d0eefbbc42, 0xeef11990eeeb6644, 0xeebecf20eeb2b5b3, 0xeeaaa101ee93ef78, 0xee7f88caee536afa, 0xee423073ee414695, 0xee35dd1aee31dce9, 0xee0534c1edfd8125, 0xedf0875eedf01905, 0xedea8589ede10e83, 0xedd640ebeda49528, 0xed7b2036ed5e3a4d, 0xed541736ed4fbfd6, 0xed484637ed3d2e62, 0xed3a0f92ed2d99e9, 0xed299d94ed176e03, 0xecf294f6eceebf64, 0xecee0eececeb6d13, 0xecd8a9f9ecbdf34f, 0xecbd522becb7854e, 0xecb1034aecad2f22, 0xeca640ecec97d303, 0xec55d832ec44a4fd, 0xec2ae32cec0ec5c2, 0xebf34330ebe895b6, 0xebdf18abebcf1801], fw [0xf51c628af5172863, 0xf51114f6f4f8ea7f, 0xf4d17233f4ce5b0b, 0xf4c819eaf4c57d65, 0xf4b103eff4ad845e, 0xf48dc15ef453573f, 0xf44df369f43dd898, 0xf40a80eff3f9fd8d, 0xf3e75396f3ae8837, 0xf3a1c1ddf36efdfd, 0xf32b79a5f31788f6, 0xf315d934f2fb6ec7, 0xf2f0ba2cf2e0bf8f, 0xf293068ff276a8b9, 0xf2715a3cf26cc15a, 0xf267aebff239f70f, 0xf1e99ca0f1e909b2, 0xf1e7bac3f1e28c62, 0xf1dfab52f1cf387c, 0xf1ce4ae4f1cd3eca, 0xf1b38c31f1b103c5, 0xf1946bc3f13f6ba8, 0xf13adf03f1392273, 0xf1185171f109ba8b, 0xf0fab7a7f0ebff7c, 0xf0eac259f0e26615, 0xf0b58311f0a6dcd5, 0xf0a151adf07b18f3, 0xf07a8c4df058518a, 0xf0536c25f04e4851, 0xf02d3b38f00b895d, 0xeffd764feffc587a], fw [0xf9d8e7cbf9cd61a8, 0xf98c7c56f97cdb5f, 0xf96a7939f953cf86, 0xf90153bff8ecc440, 0xf8d76fbef8d5c819, 0xf8b2e61bf8a73ed9, 0xf89ab03af88e8a78, 0xf88c6363f88b3d09, 0xf881ccf3f87e3cf3, 0xf877b29bf86be227, 0xf86a4532f857e9d0, 0xf84f6828f84676a8, 0xf8442ae5f836a43d, 0xf81d6352f8156824, 0xf7c849eaf77e4213, 0xf7711f47f7303115, 0xf7288e9af7192324, 0xf6f9748cf6dfd6a6, 0xf6d72d9bf6d2125f, 0xf6c77e67f6c378d0, 0xf6a5d816f685c396, 0xf68284b2f6363755, 0xf62f5c79f62cc4bb, 0xf62b6d4bf614ef95, 0xf610b017f609ce84, 0xf5daa306f5c9a540, 0xf5a93d65f5919b22, 0xf57ce018f57459ea, 0xf56cca62f56252cd, 0xf55d9676f55b67f3, 0xf55117d3f5448257, 0xf541e954f525ed8b], fw [0xfefe2202fef5a153, 0xfee65864fed99504, 0xfecf21d1fece1632, 0xfec83f71feaa12db, 0xfea50302fea11951, 0xfe9a796bfe7ee694, 0xfe4dd219fe164d47, 0xfe034701fdb1ea42, 0xfdb1cc80fda7c650, 0xfda77f40fd9b853d, 0xfd82d6abfd59dd12, 0xfd5533d2fd4e23d6, 0xfd2fa78cfd2cde43, 0xfd0ff53dfd0838f7, 0xfd023872fcf3d8dd, 0xfcc95d2cfcb6191f, 0xfc918c21fc8ae68e, 0xfc7260a0fc67594d, 0xfc5a56a9fc54e9dd, 0xfc4e8b12fc1ba1b6, 0xfc1a51cdfbe85424, 0xfbc4c91cfbaf8518, 0xfb9c66a3fb315cfb, 0xfb176b8afb147ec8, 0xfb13d591faf489c7, 0xfaee281afad0b15f, 0xfabeac95fab78669, 0xfa868462fa6e019b, 0xfa658938fa5d910b, 0xfa4e509bfa341c32, 0xfa3303a3fa10d773, 0xfa09a48cfa02e4c1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffde7db, 0xffed272cffeb5473, 0xffdc6b11ffd181a8, 0xffccf485ffae9c2f, 0xff923e59ff5eafe0, 0xff41740dff14d6b6, 0xfeffdaadfefe70ad]]
def HTl7 : List ℕ := [fw [0xb13ed190ad6f01b, 0xacbe2f00a47e527, 0xa06b48309ca7e02, 0x976e58a0965f30a, 0x95f4f0808fae467, 0x8f2039d08bf87b5, 0x88be6ad0858bb01, 0x8517a780831eb3d, 0x8205e9c08161dc6, 0x7dd26fb07cfd219, 0x7637ca40747dccc, 0x719e2a806bab7da, 0x6af6bd906a862ba, 0x67f12d9065dd643, 0x63cb1eb0634e168, 0x62ed1b5061e5437, 0x605624405d5a8ea, 0x51922f3050f7bcf, 0x4d5ab6e047ed7aa, 0x46fb90404684432, 0x4626cda044a1480, 0x4412f0104235e92, 0x3d0a6fb03bc7863, 0x3a0aa91038b6403, 0x2ac0357028e833b, 0x24a330c01e81151, 0x1df58ee0190de3b, 0x1791f9e015b1f64, 0x13ea76200b2de03, 0xb135e00095a036, 0x623c0000540459, 0x4224a20036b3bf], fw [0x15d65c1e157d6c55, 0x155fbd4f155c7c16, 0x15411b3c143cc0e7, 0x141d0f4313aed348, 0x139aa879135a205f, 0x133eac93133aef10, 0x133948b313348776, 0x1320f7e412f2644b, 0x12aa91b612551d93, 0x1247f4e51234b893, 0x12139e971161725e, 0x113f41a6112b5c33, 0x1127b9c81101b23f, 0x10bd7725109da53d, 0xfdfd7320fb7d8a6, 0xf03a6f10eee1ef9, 0xed00d550ebbc8db, 0xe73323e0e62dc40, 0xe44b50a0e01ddcb, 0xdfb24ce0dd08854, 0xd914e430d52495f, 0xd51badf0d47b47e, 0xd21face0d18da09, 0xd0c783a0d0c57cc, 0xd05b8d60d01202d, 0xcfe54760cea686c, 0xce7ace10cde8c1c, 0xcbfbc330c81355f, 0xc6f701a0c69eec4, 0xc6337aa0c35222d, 0xc0535f60ba8c089, 0xb7c0d120b6050dc], fw [0x2259321922584a9b, 0x22375bbd21dd55c2, 0x21cca7da21c4c47d, 0x216c9100209b7c25, 0x1f99f1481f3374da, 0x1e7d07fe1e5ad746, 0x1e1c55b11e0bffb3, 0x1deaa17f1dd98c24, 0x1dd25ade1d925ff1, 0x1cfb6cd21ce713f4, 0x1ce641691ce4d536, 0x1cdca0391cc52e97, 0x1c70ca7f1c68dfa6, 0x1c09b4991be0d0a3, 0x1bb86c721b974b52, 0x1b5929441b16ba6e, 0x1af6be061aec1df4, 0x1a93a44e1a878d9a, 0x1a7c0ffb1a60821f, 0x19fa21bc19ea8477, 0x19d594be199ccaff, 0x19947f9d197ecd4a, 0x19540011193b2f19, 0x1897a2b2185e7a40, 0x18441879182f82b9, 0x1812263617fb55de, 0x17f88e5517d8ab37, 0x17864a6e177ba4ab, 0x177972d416f58787, 0x16a004961663db4d, 0x165a0e1016167a07, 0x160bd29115db1d55], fw [0x2e9a52902e45cbf4, 0x2dfddb1d2d9d2ef0, 0x2d758fd52d17681f, 0x2cf32cce2cc85fbf, 0x2bea195a2b198cdc, 0x2b0d1f8b2b00a34c, 0x2af1f9872aebe3ff, 0x2ace2d282ab08425, 0x2a90395a2a7d0edc, 0x2a6e28812a63b59c, 0x2a488f982a32d161, 0x2a2b4bca29f68956, 0x29e8454929c8fc13, 0x295077cd28fd8f2a, 0x28fc664328f1ef09, 0x28d5372c28c69f37, 0x28c1676a28b14ba8, 0x283a84bc28079db3, 0x27e2297c27bb49a9, 0x2706f61427061a17, 0x26dda58d267f198d, 0x2649280926356c73, 0x25bcc19c25b041c2, 0x256ad0cb24ea3eaf, 0x24c1bf6124a51ef2, 0x2473130c243b2377, 0x23fbb50323d8cac9, 0x23ce5aed23ad283a, 0x237f70ed236dbecc, 0x23671566231b093e, 0x22c0797222af7503, 0x228dd25422773553], fw [0x3b8bae733b4479fa, 0x3b3a95e63a555f29, 0x3a2697d93a1641db, 0x3998615e39884e24, 0x39636b5a393a3713, 0x3905aefa38fc4e20, 0x38f9c6fb388feed4, 0x387321ce384b00b1, 0x380d8f2737dd68e1, 0x37d7e57437c5d193, 0x37165f7c365bcdb5, 0x362c5bbb36068f45, 0x35e2e88735d9c7c2, 0x35cce14835c971c4, 0x358cec01355701bc, 0x3545d6aa35305dd3, 0x35233353352007d5, 0x34c1ffa834a5bdb0, 0x3482a0a8342651b7, 0x341b4f9d33908c96, 0x33900b20337ce7c8, 0x3375de8332850c54, 0x324d4fcb32405d70, 0x32269d1f31c2bc36, 0x31c27a1b31c0b492, 0x31748a41315a9b12, 0x3146f72331167e67, 0x3111b16330e9f08d, 0x30ca85ab30a26dd3, 0x2fe666972f73e03b, 0x2f43bc7f2f3ec99e, 0x2f18622e2f12922f], fw [0x45bfcaaa4584ca52, 0x45725fb845669651, 0x451ac07a44caa252, 0x44b6f4a34443265d, 0x440387f743c58bd1, 0x4392d7ef434a25f4, 0x4317a328430339a2, 0x42ff5df342f55d62, 0x42e5076442cab22b, 0x428d8e9d42536a31, 0x4237ebc841cfc092, 0x419e36484141e757, 0x412e6c2440f480d7, 0x40c6f88b40c6e945, 0x40bfa1da409a7349, 0x409174234032664a, 0x3ff553a13fdc1065, 0x3f9be0993f98932f, 0x3f806de73f78bbba, 0x3f1be3833eeeafe4, 0x3eeb508b3ee85a42, 0x3ed283c03ecf51cb, 0x3ea902153e628cc3, 0x3e3a8c9b3e069a1a, 0x3db473c13d5d302b, 0x3d46169d3d2d50c3, 0x3d1d712f3d0801b1, 0x3cb0d1853ca7b0c0, 0x3c5f521f3c57f473, 0x3c276bb23c20da55, 0x3c1df77a3bfe46d1, 0x3bfac2ec3bd79636], fw [0x533d98a052db604a, 0x52c42d2f52c0c69b, 0x527318225236b210, 0x52322f8c5199a622, 0x51977bce51884a23, 0x5178e40551263276, 0x50701bfe4fb07ba5, 0x4f70e63e4f3944a4, 0x4f2a5ec64eeb5632, 0x4ea5850d4e959771, 0x4e7daa674e79b58e, 0x4e749f9a4e5791f3, 0x4dfee8f44dd6ac99, 0x4db608e94d64bd1c, 0x4d50469c4d4912a4, 0x4c94515a4c90e8b4, 0x4c838dae4c6fc45c, 0x4c11e71f4c0a4988, 0x4be56d374b988b50, 0x4b4d2d144b222fba, 0x4b0c860c4af9bb52, 0x4a9f13394a618418, 0x4a384c2e4a2dd72e, 0x49caf81049c34660, 0x498ec1cb496adddb, 0x49398d1a48d2a1e7, 0x487092c3478828a4, 0x476568c9474c6576, 0x47475298473df634, 0x4718e33a46dc5177, 0x465899cf46538db1, 0x4648d01745f87cd3], fw [0x601e0f2660135985, 0x5fedc47d5f459ab5, 0x5f13b4b85eb7753f, 0x5eb3f2df5e9479a5, 0x5e56710a5e18c9ce, 0x5e0a83e55dda02ba, 0x5dccff4d5dc9a19e, 0x5db004225cf70696, 0x5cf236175cc9e402, 0x5c8203855c6e2fc4, 0x5c6d06695c679916, 0x5c2cb1215bb8e320, 0x5b79bed85b7519e4, 0x5b6350bc5b5d8bbf, 0x5b4df1075b18bd04, 0x5a9849e05a865836, 0x59f0f6ef59d212dc, 0x59beb5e959a3b66c, 0x598d32a359791971, 0x5975267359495338, 0x58eb69c458e3c8b4, 0x58e2b08d587d13eb, 0x5840371358281bac, 0x580962f857fc905e, 0x57d3a9fc573e09e5, 0x5731c16c56f588e9, 0x56e1c1df56732144, 0x55b41a875509da2b, 0x54a2277b549331a8, 0x54404d5854374899, 0x542c59cb5427451d, 0x5401ce7653acab6a], fw [0x6bbd3d416b6a1d7b, 0x6ac0b38c6a860a1f, 0x6a7e38ac6a4aad6d, 0x6a33b8236a174783, 0x69f4242169d4cebd, 0x69a2abcd697b364f, 0x6972b28e694aba32, 0x693656166921180c, 0x68e707ff6892eb3e, 0x688cec27684bb715, 0x68274241681f6a16, 0x68108bf5680ba064, 0x680a389167cbcfb6, 0x67494e9566b1e908, 0x66a8c84366a448ab, 0x6695a7106691185f, 0x668e45846655f770, 0x664f5c436618632d, 0x65ff5e5465fe462d, 0x65e1bcd465bb3fec, 0x65b7a1926598a98b, 0x652165d664ae146b, 0x645aa7fc64507d3c, 0x644851b664267d00, 0x6416572963f0981b, 0x63d068906391c148, 0x637337096317059c, 0x62e7cc9e626ca302, 0x621ad08662063838, 0x61886a2160df0032, 0x60ac073b60a2c9ed, 0x607f79d7607a8b4b], fw [0x770fb9c176be0596, 0x765b0c7b7651ebb6, 0x763eca8376032be4, 0x76029d9f75c4f9c9, 0x75be8d9875a881c7, 0x7599a2d3758ae047, 0x755137fc750d0c2d, 0x7504c1f675012951, 0x74afa82874a751cb, 0x7498002774791de7, 0x7430ed8e74063e39, 0x73ea233273b17dad, 0x73af7cbf735157d2, 0x7340b94372ffcb11, 0x723c8be271c4f85a, 0x7193be3671887c8f, 0x716c12dc7131ecc9, 0x707944b1705d5b5a, 0x6fb6ed926f96e7f0, 0x6f864a866f70a990, 0x6f3fb8b76f0d5a8f, 0x6ee757726ecb08c3, 0x6eb2fafa6ea3ffc1, 0x6e69b1d46e61a3a2, 0x6e40f4386e174396, 0x6e1669516e09910b, 0x6df3928b6dafbe6a, 0x6d83262d6d6b9578, 0x6d622f596d2eef25, 0x6d199f026cd59e92, 0x6c6130556c536fda, 0x6bf1b1626bc6ce6d], fw [0x82d4572d82ab5dc2, 0x8263448a82265d10, 0x81cb3dc88188a698, 0x817fcaf98138a860, 0x8131a00281191e4b, 0x8105b8d280f18d8e, 0x80e5e857808f3e71, 0x807479fe806d93c7, 0x805537a880209951, 0x7fdb759a7fdaaab8, 0x7fb307e87f925d3e, 0x7f89bdbe7f402ffc, 0x7f06c0a67eb67e02, 0x7e81c6b97e5d56b7, 0x7d3d16747d1a141b, 0x7cf4dae67cc705bd, 0x7c35cbc47c1dc08e, 0x7c0fd8a07bf49b20, 0x7bee6bfc7bec1859, 0x7bce909a7bc87d2d, 0x7b8ddaa17b2bb0a4, 0x7b1431ae7afb8d43, 0x7ae470b27acf74a9, 0x7a9ebbcd7a643209, 0x7a03cdd079ec88a5, 0x7939aafc79263a36, 0x790914547908cc9a, 0x78fc783f7885b31b, 0x783cebe87836f349, 0x77f4da8877d08214, 0x7799ce4c77753e46, 0x776ae4c877624918], fw [0x8ce639e78cda0491, 0x8cce9d888cbb4e38, 0x8cadf2de8c7d1f3f, 0x8bfaacd68be80859, 0x8bc6e4018bc523da, 0x8ba12a188b8ab19c, 0x8b63240e8b21e874, 0x8aaa63f38a60fb1f, 0x8a54c2618a152eed, 0x8a0c333d898d6855, 0x898926f189826a6b, 0x897d5a928933c94f, 0x88b1f00d88a97041, 0x880460a487f5710d, 0x87e7ccfd87ceecf3, 0x87c903f287545a01, 0x870b6c8b86aaf012, 0x86831b088634c780, 0x863044aa85b8cea8, 0x85888f1685857877, 0x855881888542c646, 0x8540983e85316315, 0x85272f508519a0ce, 0x84f14a2784b61fd5, 0x84972e4f8474f276, 0x843db3d184229f30, 0x84133382840d0b43, 0x837b3feb83783383, 0x836d81568358e7fa, 0x8348f458834745ef, 0x83381054831ec184, 0x82e0cae082d5dcac], fw [0x99a1da2598ef1213, 0x98e9097998962292, 0x987eb9ae9845a824, 0x981a1ac89818da90, 0x976a98ed9764ed7a, 0x9754977c969e000b, 0x9673f0139644049b, 0x963b344e962c3e7b, 0x960ea8f695d66b65, 0x95ca862495c8a062, 0x95b1776f95b0cf0f, 0x9520f77d94d5142f, 0x94b1720f94a55706, 0x946fefa1944718b6, 0x9446313893ff1cb0, 0x93f54d27938f27fb, 0x93745de1932156f6, 0x92d4644892654ea3, 0x925c2dde92490cab, 0x9229070991b2c3ef, 0x912ec92290cee237, 0x90be1cb59032b05d, 0x9016b73a8ff1724c, 0x8fb24c998f255aac, 0x8f13e4098f08e2aa, 0x8ee9536f8ee6eff6, 0x8e74555e8e6a0290, 0x8e543e008e1fff54, 0x8e187e8c8dfc3c94, 0x8df79b368d6f149d, 0x8d5620ff8d52d2a5, 0x8d2703d18d04a10b], fw [0xa6a6c580a620d6ee, 0xa60aa7b3a5fd5b91, 0xa5840a98a5347030, 0xa52ace1ba507a0e5, 0xa4a4a1eba4a3abf8, 0xa48da8baa425a7d9, 0xa3fa4209a3e8757c, 0xa3d5d09ea3b6369d, 0xa3ae9b2fa38f85b3, 0xa389ff27a3845612, 0xa35f2f4aa315aeb3, 0xa2daec23a2145c5e, 0xa2034e6ea1c0eca6, 0xa1a144aca161c6d8, 0xa14d086ea1103645, 0xa10ce81fa103e172, 0xa0d740d2a09d2f13, 0xa033b291a01e58e3, 0x9fe37beb9f91bfd2, 0x9f29b02b9f0b92d3, 0x9ec8de9c9e901369, 0x9e614d8f9e32d678, 0x9e1f74ad9dcdecd6, 0x9d7298a59d5e9272, 0x9d3be22a9d09591c, 0x9ccde2399c84a8ba, 0x9be46ff39bdd04b9, 0x9bd33ba09b537b18, 0x9b34142c9b17d234, 0x9b106dd49aea4ce0, 0x9ac336259ac0c02a, 0x99fc0acf99d002e6], fw [0xb276b61ab24d3cd5, 0xb237b1bab23680a3, 0xb2153f23b1c9f702, 0xb1bf4198b12d229c, 0xb0d547b0b0a43ae6, 0xb09febb2b0806445, 0xb071b019b0507360, 0xb01245acafef6f20, 0xafbc2fb1afa4657e, 0xaf8c9f5eaf6ef05f, 0xaf6908ccaf2b991e, 0xae4d38bcadf2d151, 0xade9b08cad7d56c5, 0xad7a0859ad40469d, 0xad2893f0ad0842bb, 0xacf567a0acc884d0, 0xacb220a7ac7834c2, 0xac541b69ac20f962, 0xac03a349abe4743c, 0xabe28af5abc2a40a, 0xabc1fa4bab5a395a, 0xab29945caaf39597, 0xaadec907aa822760, 0xaa355f18a9fb75c4, 0xa9c8a87fa992aaa6, 0xa98049dca915a840, 0xa8f490eea8f07c0f, 0xa89b8149a8919268, 0xa81a4258a7f2c496, 0xa7d4294ba7d12629, 0xa77ad29ea72abf5c, 0xa6f4ab56a6e2bed3], fw [0xbbb12cfdbb2773b7, 0xbb18585bbb05462c, 0xbad2b7cfba9a5591, 0xba656b2aba546fe7, 0xba4abd64ba3f2175, 0xba08b184ba0839a3, 0xb9e41a70b9a4aec7, 0xb99f8acab949acf1, 0xb93c7486b91f38e9, 0xb89b4e57b875cefa, 0xb86941efb861d694, 0xb834aab7b7fa5ea7, 0xb7cea91eb7adb147, 0xb7a8b808b7981ebb, 0xb708a717b6fd0b8a, 0xb69dcec9b64d857a, 0xb6313de0b6310cfa, 0xb5fcf4a3b5f46977, 0xb5c9fa61b5a41b8b, 0xb597a010b548d15a, 0xb5380c91b52af135, 0xb5278b96b4efbeeb, 0xb4e343ffb4d2ee01, 0xb4b1c9a9b4a4a5e5, 0xb4208e10b4164670, 0xb3ffcef4b3d34820, 0xb3c25b20b38c1ce5, 0xb3880d33b3878ad1, 0xb37cea29b32fcdf4, 0xb30907abb2a45c71, 0xb29fa038b2852c6a, 0xb27f5ac0b27b94f7], fw [0xcb2350c9cad0972a, 0xcac17bcecab20919, 0xca4beb0eca269faf, 0xc9e5c76fc9d9ae02, 0xc95cd569c95a7699, 0xc9247974c90806d2, 0xc885329cc83dd656, 0xc833edfbc8126562, 0xc7d42771c7946c67, 0xc77690eec751db7b, 0xc74a116fc735be11, 0xc70be059c6a0a780, 0xc694a3cbc652b7cb, 0xc5e18f5ec5a61816, 0xc5384449c4f1f4cd, 0xc4c946e7c4ba88f6, 0xc4b3c5f7c3bf69e3, 0xc3b74812c3691b1a, 0xc32b99cfc2b22b1e, 0xc2b106b7c29ea2ac, 0xc27ef52ac27e4dfa, 0xc24686d5c1fbe22c, 0xc1701520c1595d52, 0xc1551cfec144c3be, 0xc136658bc12d6752, 0xc0d93ccfc09fe115, 0xc02ed8cbc01ad38c, 0xbfdd3ca9be8edac0, 0xbe8237f7be7d39c5, 0xbdea9636bd101657, 0xbd0d032cbcda8b1c, 0xbbfd3edcbbf8edcf], fw [0xd6dcf9f7d6d67d67, 0xd6400f14d63e63d9, 0xd63acde0d6152069, 0xd5f7a9aed5ed3d96, 0xd5c5b9fed57548ea, 0xd55c7aafd5596bf6, 0xd5309cdbd529dd10, 0xd4f459f7d4ea6332, 0xd46d711bd465a70f, 0xd3bab0edd3a53542, 0xd39eaaead31146fe, 0xd2a810f1d2a53a62, 0xd29029e0d1e6bff1, 0xd1d43c89d19b7a9e, 0xd15d2fa4d13be7e4, 0xd0b89371d09b5239, 0xd0826042d03e20b2, 0xd01fe2cecfd7fc3e, 0xcf8c1b2fcf6b2358, 0xcf4e7bd2ce5b40da, 0xce5271f4ce51fb2b, 0xce41f3e2ce1edb16, 0xce1caf39cddb8ebe, 0xcdb1d6ebcd93b9a9, 0xcd876c72cd100201, 0xcd087199ccf54333, 0xccdf89d8ccde0283, 0xccd7fc14cc8aa66d, 0xcc095e64cbdc7b60, 0xcba21142cba1849c, 0xcb96e186cb7f49d9, 0xcb543387cb4ea009], fw [0xe158f22ce143e1ae, 0xe13102eae0fc36f5, 0xe0d6468de04448ea, 0xdfde425cdfc9ac0b, 0xdfabbf80df97f40c, 0xdf48bb56df308bc7, 0xdf187d50df0f4d8c, 0xdef79f45debc6d46, 0xde65e39dde4f16f2, 0xde463675dddf97ff, 0xddb28d6add638a27, 0xdd190059dd09cc11, 0xdcba2038dcaf66de, 0xdca7b0cfdc86b8f8, 0xdc8348d9dc72f2db, 0xdc2515b4dc05fcef, 0xdc02a80edba4148c, 0xdb85fcb9db7cdbf4, 0xdb76d67adad7bda7, 0xdad5947edad37205, 0xdacfd2cedab936a8, 0xdaa30212da817bc8, 0xda6f9d2fda251a51, 0xda061ecdd9f50e81, 0xd9c63340d98e61b2, 0xd933ef3dd92a3f50, 0xd906a951d896aee0, 0xd87c2c21d8078104, 0xd7ed44f1d7ec2cca, 0xd7dd116ed7d8459d, 0xd7869028d77be22c, 0xd72edbaed70f4c73], fw [0xed5bb0ddecbdf34f, 0xecb6466eec8ca26a, 0xec3403f1ec2ae32c, 0xebe85629ebdf18ab, 0xebd6ad7ceb81793d, 0xeab8fa2ceaacb44a, 0xeaac781cea7f1fc7, 0xea7399b8ea6db684, 0xea694343ea2a9f3b, 0xe9fd8d84e9cafc7e, 0xe99f34d0e99dfbd1, 0xe987b4e9e96888e6, 0xe9669091e9378525, 0xe8fda05ee8df7fb9, 0xe8987194e83fd253, 0xe7b6550ae7b5cfca, 0xe7966864e78b32cf, 0xe7878970e7873fd1, 0xe6cbbdf6e6948f45, 0xe645d4f0e6223cd1, 0xe60393bbe577f693, 0xe56edd71e5512bba, 0xe51e72cce4f3db3d, 0xe4b9ab6be4b01b31, 0xe4a7c1cbe4721ab6, 0xe4240a23e3fcbbd1, 0xe3de6999e35c1da3, 0xe359f979e35131d7, 0xe32cfc53e2fd5be1, 0xe2c3ce18e2bd364c, 0xe20946dae1b05a3e, 0xe1944edee15e902d], fw [0xfac76184fa9756de, 0xfa7a37cbfa763286, 0xfa658938f9de4bab, 0xf9d8e7cbf99f2235, 0xf86e2202f86bc428, 0xf86b88f8f82960e1, 0xf80f2ddef7ff15cb, 0xf7c849eaf7c5ed8c, 0xf7466825f730ace3, 0xf72cf14ef7192324, 0xf6b51156f63db2b8, 0xf62937eaf613163e, 0xf60ba767f5cb5a47, 0xf585f3cff572ed96, 0xf55b67f3f5211a06, 0xf4f06b84f4c3c349, 0xf435f561f40fe9f3, 0xf3e75396f3b92465, 0xf3a3dedbf398000d, 0xf2f39f6ff2f0ba2c, 0xf2c1f617f280c62e, 0xf26cc15af23f72e7, 0xf1e758c7f1b38c31, 0xf13d7251f1185171, 0xf102159ff0e5753f, 0xf0b49868f0a75098, 0xf02f8a81efeca357, 0xefd8803eefa3a444, 0xef9a837fef87624c, 0xeef11990eec1a0c3, 0xee90fdbeedbc7737, 0xedb663caeda97ce9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffd4464ff991276, 0xff53da75ff269502, 0xff0ecf25fef7ca6a, 0xfef3dd40fecf21d1, 0xfeaa7086fe8b5e0f, 0xfe44bb37fdb30a77, 0xfd9616ebfd3e95a0, 0xfd3e8969fd2c4f82, 0xfd0838f7fcb6191f, 0xfc82e593fbd2e99a, 0xfbb89183fbabdc53, 0xfb9c66a3fb572eb9, 0xfb1bbdbcfb01e16d, 0xfaf798dbfaea6fd1]]
def HTl8 : List ℕ := [fw [0xea2a9f3be83fd253, 0xe7966864e56edd71, 0xdef79f45d7dd116e, 0xd46d711bd0826042, 0xcd93b9a9c751db7b, 0xc5a61816c4f1f4cd, 0xc3bf69e3c2b22b1e, 0xc01ad38cbbfd3edc, 0xbad2b7cfb69dcec9, 0xb5c9fa61b0806445, 0xaf8c9f5e9e901369, 0x962c3e7b932156f6, 0x9016b73a8ee9536f, 0x8ce639e78bc6e401, 0x870b6c8b8542c646, 0x836d81568131a002, 0x7eb67e027a9ebbcd, 0x77f4da88765b0c7b, 0x7651ebb6763eca83, 0x75a881c76f96e7f0, 0x6d83262d697b364f, 0x63d068905e9479a5, 0x5cf236175c2cb121, 0x56f588e953acab6a, 0x52c0c69b5236b210, 0x5178e4054eeb5632, 0x41cfc09240bfa1da, 0x27bb49a926492809, 0x24ea3eaf1e1c55b1, 0x1e0bffb31cfb6cd2, 0x1c68dfa617864a6e, 0x133487760ce7ace1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf730ace3f63db2b8, 0xf55b67f3f5211a06, 0xf13d7251f102159f, 0xeec1a0c3ed5bb0dd]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 8
  | 5 => 39
  | 6 => 55
  | 7 => 22
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0xb89082
  | 4 => fw [0xea6e109ac68ba174, 0xa2dba12e7fe2e560, 0x5c75b4503d3ecda7, 0x1af15bfd011127f2]
  | 5 => fw [0xfc7bc68a, 0xf5ac8e18eef260a1, 0xe7e6d9fee1ffd6f8, 0xda2332ead2e145ce, 0xcb973166c57effd9, 0xbeb81c6ab746d425, 0xb047533ca8bc7804, 0xa2d458f79be72a3f, 0x953ad8ba8e2e68f9, 0x87fa60bf80536b9c, 0x7a1efa0173d22ace, 0x6e330ecb681862a1, 0x62d913085b6b9afe, 0x53e978b64da4807b, 0x47e7275a409cbe4e, 0x3b3ce2fe33f80ae4, 0x2ce05f35268b925b, 0x1fdc256d1977b690, 0x132c72b00d8b099d, 0x74bb1c90005039d]
  | 6 => fw [0xfefe70ad, 0xfa02e4c1f525ed8b, 0xeffc587aebcf1801, 0xe757fcdbe1a11dae, 0xdce3fb26d8d8d6a5, 0xd4cc4600cf5b2f11, 0xc94b267ec4c946e7, 0xbf177dcfbb05462c, 0xb71aaffcb246a825, 0xae227c6da8ec3b33, 0xa41bbc169faad4db, 0x9a5cfc7a95524c62, 0x91781a828cfaba31, 0x88c99fcc845f6f49, 0x8026f8b87b2abdf6, 0x7651ebb670f07809, 0x6d2eef25673040cd, 0x638209c65f1f3503, 0x5a8c797c55eab914, 0x51391cbc4d2a5e5a, 0x480ebbc942bf40c9, 0x3e98a6313a34a764, 0x346990cc2f4078dd, 0x2adce8da25beac25, 0x2131302e1c717712, 0x1884d0a313c9d29c, 0xf9201e20a4078ca, 0x50dbba800001b9e]
  | 7 => fw [0xfaea6fd1eda97ce9, 0xe15e902dd70f4c73, 0xcb4ea009bbf8edcf, 0xb27b94f7a6e2bed3, 0x99d002e68d04a10b, 0x82d5dcac77624918, 0x6bc6ce6d607a8b4b, 0x53acab6a45f87cd3, 0x3bd796362f12922f, 0x2277355315db1d55, 0xb6050dc0036b3bf]
  | 8 => 0xed5bb0dd0ce7ace1
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl3 : List ℕ := [fw [0x89323006, 0x3343004a31400123, 0x300453400043321, 0x32331003d31300, 0x23331002d3230048, 0x321002f33200d821, 0x20020313001c3320, 0x12e332014531400e, 0xc33200d821400aa3, 0x3000b83320044332]]
def PTl4 : List ℕ := [fw [0x3a6334005a32100, 0x6b304006f3020137, 0x340009e201007933, 0x2020b33100723010, 0x2da3210538342038, 0x635203d530401b62, 0x2502bf321047f220, 0x58e334003a30106, 0x8c32100ff3430396, 0x34002de35001e222, 0x32d30300183500, 0x194334005f30400f, 0xc350018322503013, 0x32035231401b3343, 0x3f8343000c30100, 0x2d301015f3500179, 0x3020273313032f30, 0x2013b352059a3230, 0x3ce324005f305052, 0xc332002531201233, 0x5100c13030298221, 0x822304062832304, 0x4322103b93300268, 0x2320472350010e34, 0x202e430407433500, 0x21d3230640341019, 0x433502f034101b23, 0x1404dc32303d1332], fw [0x22132400e833102, 0xab30401c122005e5, 0x32100d4353042233, 0x2000032002213250, 0x19635100a331400b, 0x3353034032100713, 0x402ac3050190220, 0x1a350024735001, 0x8b3040087354030f, 0x33206b5332079932, 0x104ef30400f43020, 0x613530076332004, 0xa334005d35202a12, 0x3204a5342068c334, 0x133350047e30204, 0x763400630313046d, 0x314057f343063a35, 0x1051132401db3210, 0x94c304009532001f, 0xf330002135300023, 0x53002c3210285343, 0xd5221071231302, 0x6f354034c31204d2, 0x350024a343034832, 0x418350031b2320, 0x40f341014c23205c, 0x335304d230402303, 0x43024734003b0334], fw [0x11535100a430203, 0x6835100f332102f4, 0x204009433002d622, 0x1f535106752210, 0x60833407d9351043, 0x430401e435307f83, 0x320166350022b331, 0x46c321007231203, 0x7c3430071350008b, 0x324011b232028b23, 0x2094c35004323040, 0x1b035300d0350002, 0x7310065831301c63, 0x5202bf33100b3351, 0xee33003bb34001, 0x84353038632403e6, 0x3210710351043430, 0x5014833403c83210, 0x11a33403c0312014, 0x835401d8324057f3, 0x41036d35002e3310, 0x13235005dd33101, 0x2c35307163500715, 0x3230055350073032, 0x3034332001bc3100, 0x39532102ac304012, 0x33530216303030d3, 0x1305e935000e8351], fw [0x4aa32100f133007, 0x8533409223510049, 0x33006f431405b732, 0x4085731201213250, 0x350334024732100b, 0x4332008132102c53, 0x5002b13310103330, 0x5ca332034335000, 0xf3341080435000ec, 0xa0303f2314029432, 0x1006931200cd3300, 0x32a35200eb341083, 0xc330039c30301522, 0x400eca0205e6212, 0x14132402eb35300, 0x3932105b73250212, 0x3210042310039b35, 0x30088a2300223320, 0x2c53400857352001, 0x731201be31402823, 0x405073500882350, 0x342304082230502, 0xfc330043b3040031, 0x340017d315027932, 0x4026c35400553400, 0x11a353047135101d, 0x230100b3313043b3, 0x501c73240674352], fw [0x170a14066632100, 0xf631200f535004cf, 0x3540083351002531, 0x300f335201143140, 0xe53200110314021, 0x3321005333204cf3, 0x5304a934000b6350, 0x1d5304086935000, 0xc333400b034300bc, 0x332021f3410104a0, 0x4031b21500063120, 0xa0332009f31400e, 0xca0401ce3430102b, 0x4200823130081334, 0x1b301007c35000, 0x6b313054032100c5, 0xa24003e35108d235, 0x1040535301933410, 0x37d313015f332015, 0x833201ae3430088a, 0x24003532308d2314, 0x135332028235007, 0x9332021f3210012, 0x3230011313000e33, 0x4012433000173310, 0x85350039435302f, 0x4205039b35200563, 0x2105a62130052312], fw [0x40330005333400, 0x44334035d32403ae, 0x31300d0340002233, 0x4022e32300863050, 0x6c9a01022631301f, 0xb350032832101f73, 0x5003e8342017f352, 0x1431305bc30300, 0xb31400093130804, 0x332007133001ee31, 0x302ea30100c5a200, 0x1dd324002031301d, 0x63130580353003f3, 0x4202d433200d2302, 0xa333400af32004, 0x9d31307002120088, 0xa20055f34101a033, 0x1066433105966020, 0x18d334018a314045, 0x6321002630106bd3, 0x2101deb43015a340, 0x11231202d234102, 0xa121501773040260, 0x3030121324026b32, 0x300cf35101343400, 0x5943020153314012, 0xa350015133204a93, 0x20014634304cf334], fw [0x3af340033230102, 0xf034302ed33106e0, 0x321029932101f034, 0x1000531001683150, 0xd130200f8312017, 0xd314000431300672, 0x1022b314048d314, 0xac32101a430200, 0xdb31403413510153, 0x3050337323008432, 0x3002421202b13510, 0x7f33200bd320008, 0xe350005d34302473, 0x30007b3300146342, 0x307351043831203, 0x2833402913510538, 0x32300e8341030c33, 0x201ff34002e33510, 0x2e21502ca350002, 0xe303011534100dc3, 0x1402443510376350, 0x1331005e31300, 0x2e21406793540169, 0x303029435203d335, 0xa231402a83230, 0x2a7324034b350008, 0x5340020535202673, 0x5000793130260350], fw [0x4823201f, 0x333201de603049d3, 0x5101da332058e321, 0x3ae341036f32100, 0xe433204a534301b1, 0x3320086304005d30, 0x2004824102543050, 0xc3321024a305003, 0xf352024330400803, 0x2018f3320270303, 0x183224017832104, 0x5831301f9232008f, 0x3130437324001035, 0x1023730300bb3210, 0x490b4203b934003f, 0xf340015a3500444a, 0x403f03140122321]]
def PTl5 : List ℕ := [fw [0x44f363015e22003, 0xbf2320c0831406df, 0x313042230409da30, 0x402fd31300363610, 0x5000003f235102c, 0x2232023630503ef3, 0x404002210272323, 0x2f13120661a2003, 0xe032306c532306c1, 0x3140a8830504d332, 0x4028535008152140, 0x1d075009b8350068, 0x3323027d35001f43, 0x51086f33106b6334, 0x3ce304075021406, 0x4b23205c3214015d, 0x31003b0310058d20, 0x306e23320d1a3050, 0x61c3050bca36504b, 0xa335057023000ff3, 0x5007e2b500827312, 0xac7350005432101, 0x3f36003d5304072a, 0x21503b935005aa21, 0x408cd30501143310, 0x69431304b62320a9, 0x136001f220506283, 0x50059e35007a1341], fw [0xa7f35007423240c, 0x3c36001073030518, 0x230033172306c935, 0x105c32320af72050, 0x7b7a050738332047, 0xf31304bc30407e3b, 0x2103ff62404ab240, 0x4e32104d336201, 0xea330032710201bc, 0x36008c6304004733, 0x2066036204483340, 0xc3b363009000003f, 0xf6210c3f201065b3, 0x23008b0000148360, 0x32762507c3b2404, 0x393050192602037d, 0x214071b33101be31, 0x407fd33109b43600, 0x8a6304041f602079, 0xa361070e33406dc3, 0x2306cf36200c6312, 0x6a436003163400a, 0xea31300703300417, 0x30400b8343044824, 0x6bf363079a3150, 0x2b936001a032406f, 0x7324094922005112, 0x306263230111302], fw [0x835215027431606, 0xe761004ae32409d5, 0x3500c48360024624, 0x1028b33207553510, 0x4dc2020ab1221022, 0xe360039433201af2, 0x5001f360022a325, 0x28f202071134100, 0x4e3310014304003b, 0x31204fc303028120, 0x20ab030405543060, 0x780331049930404b, 0x73310817b5208152, 0x1500cb000080d230, 0x488304048733403, 0x7d21502dc36006f3, 0x35203ff723076632, 0x4047d30400bf0000, 0x1c323083e3310d8, 0x661006c43160ac73, 0x60030c35002d7360, 0xb1a30608c334108, 0x6b210509320024c, 0x323081634006dd23, 0x2046930308c33510, 0x2bd61502c422302a, 0x935101113420a8ab, 0x500430305006f361], fw [0x391360025831503, 0xc303038b3300026, 0x320072a21604fd30, 0x3001d33102f73130, 0x4d1b500532231037, 0x433202c832101e53, 0x2006182620086312, 0x4ee334046d24007, 0xe431207e332103e9, 0xb2406fe323011834, 0x4e1303051a2310, 0x69b3600515221005, 0x7361007631200873, 0x310864b520356331, 0x2c6612022c22100, 0x40321070321602b1, 0x312006b32305ad60, 0x307cb23206603210, 0x858214034b313074, 0xf352015a331005c3, 0x230af3a0202bd613, 0x6d343074536105, 0xd023201a83400026, 0x315015e260033333, 0x2003823200093310, 0x5a20204b5303023, 0x630400dd33005233, 0x510416360004e323], fw [0x53034100952410c, 0xc536002e83610446, 0x33202b8343027730, 0x30205341035f2030, 0x39c30103e2351041, 0xe604087833202102, 0x43006633002b0332, 0x838305044f36100, 0xa301028a340089d, 0x2030583221050d35, 0x101f9215035db010, 0x4b27500830212065, 0xa262042334300a23, 0x40058736307b7a01, 0x7ef361009230505, 0x3430300b0204081e, 0x3340292343088f36, 0x322314090b3500, 0x27b35103b0351052, 0x130407db32302e63, 0x43075021505d8725, 0x4e1351010b33203, 0xe96030518334070e, 0x321030430403fd33, 0x2088f30501953030, 0x376304050e334080, 0x6321061b23200f73, 0x21037d232084e331], fw [0x3e4305001036408, 0xbe331059a205000e, 0x3140034321000b36, 0x40a22330085e3610, 0x1e3200007362000, 0x5314015620407ea3, 0x4105ac3050228302, 0x5a8304042d35103, 0xf30408002120174, 0x30305da362048934, 0x309f6312071f3210, 0x2532430000330087, 0xa33203ff32104f62, 0x102d7320093e321, 0xafe603008b75308, 0x5a360028530305af, 0x30401ff613061c30, 0x4043534004fb7500, 0x117312008e362011, 0x6312008b75401ffb, 0x2100d631502af341, 0x6c220107602140c, 0xf936008653340231, 0x25401b8b0404ab22, 0x1045a34301a23310, 0xc532600f931206c, 0x431502f0330032d3, 0x32032b33202be360], fw [0xc8301050131200, 0x8334203d8232007d, 0x33004fe21501f633, 0x8ba362009f3130, 0x63a2420040314061, 0x1334005736404f03, 0x1200583610596332, 0x1bf360010736002, 0xb932003783600203, 0x220019e31202ff30, 0x5076331000f43600, 0x45f321000b34100b, 0x333000ec36201463, 0x408582100ab1204, 0x1d323017d20500, 0xe1330046c361007b, 0x3020467350076f36, 0x55d22107ff3620, 0x396332004f313004, 0xc361002236409043, 0x41027533205d0334, 0x58351030136005, 0xc7325010f204031c, 0x360008bb4300f436, 0x200c8361001b3350, 0x4fe214001936500f, 0x335005fa24208a43, 0x1308a3331012d232], fw [0x22622102ff30406, 0x6d32403e9702054a, 0x6030806721091936, 0x3006132006992020, 0x379306090f36307f, 0xf3210a7f360016c3, 0x6004e0340009d361, 0x412331035530300, 0x9a364047720100b8, 0x342009636307e372, 0x1007b32304d43600, 0xb33320097352023, 0xa330097a3300ba35, 0x3933310929323, 0x972330008b35303, 0xb530506393030413, 0x3400087363002330, 0x3083c33200c33200, 0x42b3010412221062, 0xb313007e36400613, 0x240523314051b343, 0x466321007736400, 0x743140659202066a, 0x3620ab9360012c36, 0x3df312006f3620, 0x911352005f33008c, 0xa36201bf30200683, 0x65061b3340097342], fw [0x92f36003bab2006, 0xf63210a8c3310573, 0x3500141362011a36, 0x306c930301d83600, 0x11433501123340c6, 0xc30200ee32000e53, 0x3407c233200e0315, 0x4be35100cc32102, 0x6230301ca703096b, 0x362041f35000f636, 0x3006f31400f33630, 0x502302034335105e, 0x7302095636300e83, 0x64043f33201d6361, 0x45c321052a35000, 0xdc365069235100b8, 0x32500d533207a423, 0x20045310002d3200, 0x3683030035221001, 0x2313076f34007133, 0x5067a304000c321, 0xc736400c631502, 0x1731202ee36004f0, 0x30500c236400c136, 0x3055bb21055b7230, 0x50934003e4304022, 0xc302031732006733, 0x4029e71000b8345], fw [0x154334017631401, 0x9936209cd351052a, 0x3030175365061532, 0x1017036104a43010, 0x16b364099820109b, 0xd363012e350070f3, 0x34070e325021b360, 0x161365016635105, 0x47240043d305015a, 0x3350159363067975, 0x70330405e06230, 0x1543640996321003, 0x5323015d35005d87, 0x2102ac20105d8623, 0x14f363009431504, 0x723300724332014a, 0x3640391343011835, 0x6f733502133320, 0x7c23150125b12017, 0x536401cab4001373, 0x640146b040084315, 0xea32403ff7210b, 0x55340011db210423, 0x3600161361025d23, 0x203793050ba3e020, 0x43134308fe362029, 0x343015436301093, 0x23010eb2100d0313], fw [0xd3c350012023204, 0x6730301a234108dc, 0x331068630200fe31, 0x301f833101c93630, 0x545321099636201c, 0x631301c336407282, 0x21053f3320285360, 0x61a330077332302, 0x7d36001ff61502bd, 0x61408f3360007b30, 0x3008036001bc3640, 0x8db35001ba3650c7, 0xa03011da0201b63, 0x6507603040c8c340, 0x1d836303dd26001, 0xab36100d23020594, 0x30601883130d5b30, 0x50a09361016a2210, 0x1c4362019e3610a2, 0x835003d2331067c2, 0x14050434302db332, 0x73b304073a34505, 0xcb361017534509ee, 0x363018e33405c636, 0x2018836309df3630, 0x860751016131504f, 0x331019d30501332, 0x21044f3510925220], fw [0x20e32106633520a, 0xbe33100db6100046, 0x330016820201f634, 0x19132102183620, 0xaff60305c3210033, 0x1b02011e30402323, 0x3001ff1010b29b53, 0x14b360015d32004, 0x4135005903210882, 0x30401ed332020b36, 0x307c13340aae6020, 0x9583610331725022, 0x536200cf2430c70a, 0x4013a22107b3334, 0x1f833403ff62302, 0x1b36301b23200331, 0x10201f3360074170, 0x20146703041b3010, 0x7a4334035730301e, 0x936401e736404133, 0x2101e436301bb204, 0x10a323003331000, 0x9f31407b0210019f, 0x340066560303a032, 0x1050536007d02420, 0x433610437221010, 0xe72101de36208423, 0x30093c2030749340], fw [0x27c36209b831304, 0x3310274315073f, 0x340037e326037636, 0x6b136005a33050, 0x352030a48340009, 0x333203b130302703, 0x6302133310251323, 0x29a36301c226007, 0x3e203005a21203de, 0x3400911324017d20, 0x6055635005943050, 0xafd350088436101d, 0x5332030c360043f3, 0x160aee22100d9341, 0x2393230bb031306, 0x953510bb03120815, 0x3040252315069036, 0x102503230ca02200, 0x48e2210225324024, 0x3362024e312008c3, 0x4001b9332067d350, 0x7a0350023e36408, 0x283310b393600830, 0x241009d310013e30, 0x1020aa4204e73210, 0x8ab3140b8632103b, 0x9340098e34102842, 0x610225364012b301], fw [0x1330071e31208, 0xc133107193600181, 0x2300851304029232, 0x501c822002ca3640, 0x65a23205d43310ba, 0x310005bf36002e33, 0x62037c36201d5221, 0xd5b30400ea35203, 0x3162300b122102be, 0x3620a1e3600bde33, 0x1063631204c52300, 0x2e43400272335074, 0x60302b536401ffa, 0x21002421304f3210, 0x29a33100ce35102, 0xaf32401b9221043f, 0x315054f60202a336, 0x3001636003563210, 0x1a3301040d34003d, 0x821300c334102493, 0x25029a36104c0321, 0x172330047230501, 0x5c34100bfb010618, 0x2320396360028c36, 0x5015720401912100, 0x2673050741302002, 0xb31504da22103276, 0x24009331207cf350], fw [0x33531409e872001, 0x1630403ea36000bc, 0x231036c3400af362, 0x308f4314058a3310, 0x199360076e20408b, 0xe3050bcc33103053, 0x2108e8351015c316, 0x7c3634019632103, 0x203640a0c2610c9f, 0x360031c364092136, 0x10319315025f3030, 0x1f43610336313076, 0x33310b142030aad3, 0x60007e33003e0320, 0x30a36401e532103, 0x73630399360068a, 0x343054b32102e332, 0x3000c32001da3400, 0x1e3243004b360062, 0x8304031736204723, 0x60022a3020728230, 0x11b240006d34003, 0xa036201a7220075e, 0x360030d331037934, 0x2e3363077f6010, 0x8e83630434303012, 0x6321091035103913, 0x400b0a713038b360], fw [0x2b624306f933202, 0xbd71303783610377, 0x363037336300eb34, 0x8935107d23500, 0x37133400e53400ba, 0x3404087036005103, 0x120420360041f754, 0xb31362038b36306, 0xbc6300ccf33101a1, 0x3150c0636002e430, 0x6036c35000291000, 0x4b350080b6230a1, 0xe34007dc21209b43, 0x5016821201bb206, 0x171210054e30404, 0xc9303018a3200b4a, 0x35105aa22001c136, 0x100d820303993300, 0xc8c36007f6230037, 0x73620598302017f3, 0x300128315022f312, 0x8a775101843360a, 0xad340034d3620c69, 0xb210062240025c22, 0x107de30101a92210, 0x49d3310a6ca0107a, 0x135103393640cf93, 0x50013a203076c360], fw [0x49e331007034008, 0xa1303006e35003ff, 0x625021634100ba30, 0x1004236000693600, 0x884315017123008d, 0xf62502f036003f93, 0x6101b87100107363, 0x6633210327a0206, 0x1533103b433501ee, 0x330024731303af36, 0x2030436000d33030, 0x4673600374231002, 0x6314055723002573, 0x6009252600062220, 0x85360039936307, 0x41b0205fa2140919, 0x2210802312044e23, 0x10ba3e4206343600, 0x407b530830240039, 0x436403bb36202273, 0x140002321038f363, 0x13210a1834003, 0x7732306923140036, 0x34104df321032772, 0x4036833403ca3300, 0x8fd10106fb34005c, 0x533202cf31500223, 0x3001cb34101be301], fw [0x3ff102044236305, 0x406020092304043e, 0x31309e23340c8c35, 0x40a31409dc3360, 0xb0a6130a0b321055, 0xb725074f324099b6, 0x5207a03320337302, 0x71f33103c6b4202, 0x4936200dd360018f, 0x35302ab23103fc36, 0x401cab030ba34030, 0x1a6240042336200d, 0xba020992f4200013, 0x10055b10206ea360, 0x125a03088434101, 0x8033004163630118, 0x3600331724011da0, 0x3051030503eb3240, 0x7133040179342032, 0x43600228a12019f3, 0x3001ca30306bf240, 0xbbd330024c31504, 0xa6362063a2140327, 0x723050c301008135, 0x81f304076c3120, 0xd8736000473010c6, 0x93210ba3f0400773, 0x32004231203cd363], fw [0x99210403c460200, 0xd1332083f36003db, 0x315005333205cd33, 0x4683630c682030, 0x793300cfa332052, 0xa360003a221010f2, 0x60442331045a365, 0xc7f34003bb32009, 0x14350045636206be, 0x3610c1330406bf22, 0x10454362003a3320, 0x53e36000c532502d, 0xab0203a326009103, 0x14044d3630292362, 0x83d360063636005, 0x7132501cd34002c8, 0x3300125a04044236, 0x107ee23207702600, 0x1fd2140011221000, 0x7321011da04030e3, 0x304393620283331, 0x7cf32102fe36007, 0xcd32109c33300abb, 0x72102723630be7a0, 0x207e372008873400, 0x11332010734304e, 0x36007602100ca93, 0x50002c3030357302], fw [0x1ffa2300c531201, 0x313010abb3210086, 0x3230778303011b21, 0x7036007193430, 0x50b530131341047, 0x130503ffa02007a3, 0x4304bc3340abc231, 0x95d23003c6b0204, 0xb836302a23250234, 0x332070733104b136, 0x40618213075a3040, 0x713600059210020, 0xd32005bc30507a03, 0x60017d20402daa12, 0x36301057336002, 0xaa23101893050295, 0x330021f332099240, 0x200cd310049d3630, 0x4c0324005c331084, 0x9751049c3140992e, 0x1301a4340005e301, 0x7d621504963650b, 0x731504943630196, 0x30402ea36104e732, 0x8df72300563010, 0x1ed3020053221037, 0x9330047a36304783, 0x15045a32501fd223], fw [0x672340002c34500, 0xb02050028334019a, 0x343035a336053633, 0x4046e30302373050, 0x253340023312072, 0x1306038eb1208283, 0x408d3360045d360, 0x50b32306e460305, 0xd36102643600013, 0x33402ce70502dd36, 0x1ffa2403043050, 0xb713020765332050, 0xb3630090b1202903, 0x40008bb420992100, 0xc230103fe31202, 0xfa3040228a130810, 0x36004fa36504e136, 0x1000631000433310, 0x525b02015a31202e, 0x221004a30104e53, 0x1400a43320af3b02, 0x18d35104e134104, 0xdf36206592010a6c, 0x724050536404c034, 0x5005e324055b6230, 0x3943600a9a33504c, 0xe365025e6500a092, 0x20049f3510146303], fw [0x10eb53013b31303, 0x2b31501e9321058a, 0x33501a721002b733, 0x201343430b5e2210, 0xf7b530721305006, 0x9324047234009033, 0x32006333404a1221, 0x9a3b03029834005, 0x7c36400df721005f, 0x321005d31207d021, 0x4029ea2307073210, 0xdfb530bfe330051, 0x930503c674200543, 0x45038630503c6b52, 0x61f362036830402, 0x9635105663630a28, 0x3600992e0109fb60, 0x30a62214000b3610, 0x5d3300221241055, 0xc362004633100cbb, 0x12000d3600c2b360, 0x964213087730402, 0x28a14003e31405d6, 0x34200bfb2100bdb5, 0x3012e30302bc3320, 0x52232301a634100b, 0x120600343130c03b, 0x200fc3600c13305], fw [0xccd350006e34008, 0xb436003952210768, 0x23000cc33400cb31, 0x2006935000933600, 0xc05305019e313070, 0x36005d93630889b, 0x100d63320237312, 0xcb60200bc23000, 0xb933401e23600149, 0x22000b532400b431, 0x3022e33202e43050, 0xb13310125a0500a, 0xb324065634208b76, 0x20b8a34005c5335, 0xc53430b7536101, 0x1da0500a8314002a, 0x30102daa130135b5, 0x3008d360029ea240, 0x8b7350001e301047, 0x30300a4361046b3, 0x30bff3300095232, 0x663362043030605, 0x86221005a3300464, 0x3030a62215016433, 0x1000e32101c22100, 0x59d31300e6321008, 0x3230480216007a3, 0x2501313610731330], fw [0x318353047136000, 0x6d360014e32101ca, 0xb520450361030e36, 0x3035da2300a03210, 0x8db340012332400e, 0x3360009b31206313, 0x3407572210140221, 0x2af3150b4f36001, 0xbb20503e630200a6, 0x21403f3314086522, 0x100d43300c0a3320, 0xcf3600d2530500d, 0x4321010632400c93, 0x6001023130355363, 0x61f3400331a0300, 0xff32300793500074, 0x3010327a0301cd34, 0x300f231305ef3320, 0xf031200ed331053, 0xf340002d36004263, 0x6060e3610d0b360, 0x2daa14006a30105, 0xb63040a9b634036c, 0x34200dd34504be36, 0x1019c22303623420, 0x5fb364072a2100cf, 0x934002c835001b43, 0x32000421400a0360], fw [0x125a0103fc31208, 0x32050197321015e, 0x361046e324026d36, 0x3baa13069c3630, 0x8bb53012435201f, 0xfa25068cb03014c3, 0x50018a3210189323, 0x9b4304018331401, 0x1936000b1202039c, 0x3410698340017f33, 0x1057130307902100, 0x35da24039ea13002, 0x7223035535301c73, 0x3105fe3150680364, 0x1d0b5001eb33001, 0xa36301c133100b0, 0x2060677350067236, 0x401feb5301653230, 0x21c210012922107a, 0xf3610153315062e3, 0x50011736007aa340, 0x50130506ca33007, 0x193400331a040570, 0x2400038212021832, 0x100d936101413210, 0x140323044b221013, 0xa3130327a040d253, 0x60013431501d1203], fw [0x4663420283b5203, 0xc135201e7313015d, 0x3120189304083f35, 0x336321099d3210, 0x1e03140ba3f03011, 0x1360051936006e53, 0x34000b32103baa14, 0x14e32301dc33401, 0xdb313062433006bb, 0x33101d2334006b31, 0x2025130301623600, 0x9ac30606b431309d, 0x4350080d22105a63, 0x40013630100f3330, 0x4e1331039ea1406, 0x1f36000eb36000e5, 0x3300283b41043d36, 0x1bc31303763210, 0x5c3210a5222001b, 0x731406b9363017a3, 0x6001b33320039261, 0xa5534306b23320b, 0x3b634023f36000af, 0x3040301321037630, 0x506d531309853410, 0x92136000f7b21001, 0xa340026e332019c3, 0x310167362085d331], fw [0x58321016032009, 0xac305018032002ce, 0xb5201b873006ff32, 0x4041335002353130, 0x2333340520340097, 0xf303017233100273, 0x30027b3410230360, 0x888361022c3230b, 0xd5631076e2050735, 0x36101aa330076230, 0x1029ea2504a83420, 0x1f136106f8a420b2, 0xe243015536206773, 0x6005983600151330, 0x9133600b5433208, 0x8c32101ff7150426, 0x34001443610a6221, 0x607a2b53000c3300, 0x72036001d0350037, 0xe32500743040992e, 0x300272310480201, 0x2ac21407083640a, 0x4636005563600126, 0x36207d2360078136, 0x10c5334003693020, 0x59a20405ca34000b, 0x120503c6a3203c63, 0x4200f3340008a332], fw [0x88736000893160b, 0x96351096f305067b, 0x3400002304084460, 0x202a231400a43150, 0x8c6305009730202b, 0x1331002420400013, 0x50029931307aa364, 0x22a3620125a0204, 0x69a2404f131403e2, 0x33200d7301028d31, 0x3028e360045c3500, 0x11da01011d321098, 0xb306012833203d73, 0x2108a63050a28304, 0xb96341058c31407, 0x44360079436405b6, 0x35002daa15027932, 0x4070a3050c146310, 0x3d033202f6b51076, 0x2351008934306fb3, 0x6000507150949230, 0x26c334026b31403, 0xd6315030f330022c, 0x321010e321026832, 0x104cb31302643320, 0x96f3060262313017, 0x822103d7303018f3, 0x230256334022d352], fw [0xff340003d32106, 0xfb350006524104f2, 0x35101f92140cb830, 0x4021323106e93610, 0x24834000713610aa, 0xd305002f33405c32, 0x1502c83630430321, 0x13826205f136000, 0x60330035f212035d, 0xa250525a13028a33, 0xa8834002403410, 0x9d3600b65360001, 0x3325005635208103, 0x6105aa2150011304, 0x21e3040ba3f0208, 0x403520ca9360022d, 0x30203a1302047232, 0x102d233204952210, 0x37221061a306019, 0x635007fe36306663, 0x500f82210435332, 0x2cb31305a333001, 0xed3300331a0500d7, 0x31404b2a23025734, 0x3936200183210, 0x327a05098b30500f, 0xc26102bf3310bb93, 0x25061f320049ba24], fw [0x88c362010f20500, 0xcc362013c23106f2, 0x3500088314018431, 0x4031e36000322430, 0x7a314005633203b, 0xaa15087b35201b87, 0x500079320043d340, 0x68f336034731402, 0x90360033e3130070, 0x350006b313002b32, 0x1074c36001eb3600, 0x81d3050018254083, 0x521004a933201093, 0x30039ea15081b314, 0x525a1404a434201, 0x7736000d73610256, 0x32105bd331032a33, 0x4009d340010e7250, 0x909360057a315060, 0xf221014670404963, 0x12026132303df331, 0x8fc36003b761008, 0x4a352038636000f7, 0x7250246232028374, 0x1030e314083a3340, 0x44323024420107b, 0x216073e22105a03, 0x42047b3320840362], fw [0x822000de3230c, 0x4d312080320600d9, 0x33401bc304007032, 0x103b233106ff3520, 0x3be3620387303026, 0x872101a131402ac2, 0x15051e3120338223, 0x3a1314079436005, 0xc361046f3310208, 0x360008b65200e331, 0x300e631301e83600, 0x50c332029eb1008c, 0x2361030d32307623, 0x410c16360041fb42, 0x1843350871b5003, 0x2e30400f23210388, 0x334011b205076f35, 0x69b30501b03430, 0x8aa32402c0323006, 0x52320b6422102053, 0x4035935000e2351, 0xc534104e433203, 0xf35001ffa2008c2, 0x3630345313095036, 0x36d32302e63010, 0x1af230015c3150bb, 0x9324003820102fd2, 0x2103f4b5204d5331], fw [0x57314014230501, 0x7d21209363350134, 0x3040401323003520, 0x50642360025e7510, 0x2c321017e363013, 0x1351092833409013, 0x400469a2503f2323, 0xbf70203ed31202, 0xd931508ff230063c, 0x3150a88306014530, 0x10486b4203b33600, 0x14321089a350014, 0x922100d13010c262, 0x26029ea200450315, 0x3a736203d734509, 0xf350001d3020556, 0x321035d701057132, 0x403cc33207af3150, 0x717306066034200f, 0x832305fe361012a2, 0x31009e36008e9353, 0xef3140b1834301, 0xf4341019a3200012, 0x3100bc031003be31, 0x4003523100352040, 0x28121303c5351099, 0xd362053532108983, 0x6004d730201b0315], fw [0x8582160c0230201, 0x313320448230086a, 0x303099e364071336, 0x44036204d1b510, 0x75a321029c30304d, 0x8a25072d36004343, 0x1208c923006fe353, 0x94531403cf35006, 0x5b303088d3600087, 0x321014921305dc32, 0x3000421509893630, 0x79331019133403c, 0x670204193620ba3e, 0x40124362090f330, 0x7d1205018133108, 0xc1304000036004b5, 0xa250ba0321028123, 0x204b2a2400506130, 0xab12050686313038, 0xa35104703320c553, 0x3100583320173351, 0x430334036236205, 0xbc304095a3150480, 0x241042b324016335, 0x1075a360015c3340, 0x3baa1203e736000d, 0xf603049ba2509413, 0x230089321035f202], fw [0x21d30400a336003, 0x933210a22350004c, 0x3350370223024420, 0x2021030504d73140, 0x85821504d633204a, 0x23630a0833505aa2, 0x16043536004ca314, 0xf230300ce30108, 0x2d31200dc3120670, 0x35200bd6130a7460, 0x301f4334081d3600, 0x8352160433360081, 0xb35103c323000e63, 0x3012021403e4362, 0x525a15090a31300, 0xca3310327a010228, 0xb0204ae33104ba36, 0x3002e221046e3600, 0x1fa313016333209d, 0x5304053320603d63, 0x1201cc30405c4b50, 0x815216062331500, 0x4632103f3351049a, 0x32300a833209b633, 0x508e630300bf3020, 0x4fba24020535100a, 0x232106bca0104883, 0x1507f134107b1361], fw [0xcaa331008332009, 0x8a20400b332000ee, 0x36000ed330009332, 0x5019f36008963400, 0x34e3130061340031, 0xc30402d636105073, 0x4203562320258361, 0x28f232025632500, 0x82324001f3210521, 0x315053036107ba32, 0x1009431202963610, 0x487230001a321084, 0x130501ff61401843, 0x23012e31307ac360, 0x4e934004d135107, 0xce2210406214010e, 0x6230234303004133, 0xca9304050d3010, 0x8be3060491260049, 0xba20012021505003, 0x1304a83210090602, 0x22b36204cd31300, 0xf772100f76230425, 0x362040023003e336, 0x5c321607173400, 0x8c420103542130ad, 0x360075a35002542, 0x3104ec3340329360], fw [0x160360087f33000, 0xca203055b6250ac3, 0x32402bf324039036, 0x7c234100352060, 0x2b73020a78331082, 0x6353059236000eb3, 0x303f130504ba323, 0x35a335054832309, 0x70340057222104a8, 0x36202a4304022b34, 0x3049930207b7a030, 0xcc32400225321012, 0x6361002420300353, 0x105763340046320, 0x27210005733205, 0x283120bcb3400372, 0x332005b22100cf21, 0x2094436007ff3420, 0x1f220401ffb01010, 0xd3200a7c36103f13, 0x310080350004b321, 0x4d8a200b1834005, 0x56334017f32105e0, 0xb5300d823101c730, 0x1027036000423130, 0x1ff713003f33205d, 0x8b530097314029b3, 0x21016431201b0321], fw [0x705202098331205, 0x7020500e034300df, 0x3210075332031330, 0x4048021500483040, 0x9332400dd321034, 0x2310682b5302bdb, 0x2105ce35206a4340, 0x3031507b021502, 0xfc32301ad3500a49, 0x3400082323034336, 0x102f8323019a3600, 0x587314022120105a, 0x4351052e30105a33, 0x2302f1313074b312, 0x50436005ae35301, 0xf332105ed3210555, 0x2040ba0323079021, 0x601c731202703300, 0x30d32105c733403f, 0xfb0203ba72007052, 0x500bfb02036f210, 0x3c531407b7a0403, 0xf1360062c2210876, 0x35003cf340003030, 0x103be32501b86130, 0x593352016c340004, 0xc334076021604753, 0x400a1a3400ba2304], fw [0xaf7210063f3600d, 0x4022000b12040075, 0x330051522000c631, 0x3008b632026f3320, 0x36a3050093302061, 0xa32302b1305020d3, 0x4004912300641312, 0x202330088d3500b, 0x6824002bd71501a0, 0x32500d9315070b36, 0x7121002daa100, 0xfa30100c3351072, 0xf351069670500113, 0x2102573320885315, 0x9263040ac521506, 0x29313038d352034a, 0x3040388362034530, 0x20a1e35003523400, 0x6331600d8301053, 0xf36006de321039eb, 0x2074c3400799323, 0x93a36101d833003, 0x323040ba3e0306a3, 0xb120803204061333, 0x4037d213059f3410, 0x6123320717330076, 0xf3210696b52020a6, 0x4019b304071d360], fw [0xca22101493010745, 0x34101202160c7f35, 0xb98365017b2030, 0x3d4321012432405b, 0xa362049932504893, 0x12074c35005d8b21, 0x32223036f23001, 0xb35101193050703, 0x21507fd3120ab120, 0x600d6301058d2040, 0x630362066c334072, 0x335009d436002bd7, 0x14085d3500030314, 0x161343072b35004, 0x4f341015f332005b, 0x231010a33506a133, 0x2098830405332050, 0x1533430018234021, 0xb3300c7f3600b6d3, 0x64038031307cd305]]
def PTl6 : List ℕ := [fw [0x1d430202d7b6002, 0x4061300a5a500306, 0x35204b637402ae32, 0x3039e37002e6a410, 0x510730025ff5102f, 0xdb60020f27002ac3, 0x15010ea3103ab342, 0x302340001300001, 0x7c6620465370008c, 0x3310244b64021a10, 0x937000736310, 0x33331015271602e, 0x6b62004137000eea, 0x310474b2001bd312, 0xe0000240b1300, 0x36203003430502f2, 0x3600558330009231, 0x602e6b6404a83740, 0x202400255372017, 0xe370002e30603a33, 0x4204b63730005202, 0x6721013336001, 0xe60300656320117, 0x3210028761024b37, 0x20168b4100060000, 0x36835001ad360049, 0xe372034710304273, 0x70025fe4203f3603], fw [0x4432300244a3101, 0x5366103d9331003b, 0xff327028361, 0x402d831401893320, 0x2d5334003235101c, 0xab6001701050312b, 0x51008ea21025fe52, 0xd3321015021301, 0x94663031a34202cf, 0x3140261b62014e24, 0x303a630601e13300, 0x46ea600271373025, 0xf4030050321012fb, 0x5101582720205221, 0x383340033db2104, 0x6eb600287360026d, 0x371012f603012fa0, 0x1026b37302bf3140, 0x6cb210028000005, 0x30604b6334035c3, 0x5003003400080315, 0x25d24000a436002, 0xe610102fbb5200c7, 0xe430258b0404e133, 0x2ad27000e3b400, 0x36460301b8202042, 0x8230012e21502353, 0x50047366002f6b63], fw [0x82203002530300, 0x8031404a470303b5, 0x100030b73004cb37, 0x184372017cb600, 0xc3230118326001, 0xe30400c0a0300a43, 0x3001527130013704, 0x540270030971400, 0xc131402d437004cf, 0x3520223713002935, 0x1040c30502ec3230, 0x325b340071720029, 0x3730000220026b3, 0x30003cb2001cb203, 0xc5217010924002, 0xce203018221201a4, 0x243050e206004700, 0xa0b3001573320, 0x158203028d373006, 0x6313014760300582, 0x21031bb230094360, 0x40000043b36000, 0x1a351012960301ca, 0x3400318b13036eb1, 0x602de31404683500, 0x1033260414330006, 0x63120037352002d3, 0x3003c000010d221], fw [0x339221002532304, 0x74a20008e621006e, 0x340016fb3202e024, 0x3003130200e33500, 0x39340001f210014, 0x423100e4230018db, 0x6101402410086304, 0x2de21300bf62100, 0xbe613016536001c3, 0x62300d7313033d72, 0x10167206046eb400, 0x54ae020247272017, 0x602016f603001d3, 0x3400bc631033db63, 0xe360030432301, 0x4e5403513600346, 0x34104fab30030232, 0x400bc72101087400, 0x334b0401f9305016, 0x96230025203001e2, 0x1000feb040143371, 0x16860403d4b1401, 0xa420200c63050091, 0x3600161724016162, 0x301d2751022e3400, 0x12b3600334b6302f, 0x531400143210361b, 0x21027436004f5335], fw [0xb7340036e71502, 0x530402bb7240006, 0x7620243726016970, 0x4003f32303a63400, 0x3f8b210147315000, 0x676500c7f5302f52, 0x1300a0740019d370, 0x84725019861402, 0xca37300d663201c3, 0x72104bbb30025ff0, 0x402d7750031c3130, 0x321031b323031, 0xa3140342370003f2, 0x202c63730036334, 0x203370026337003, 0x1831300332300346, 0x10100202120325a3, 0x2002861301fc2210, 0x11522102bc361055, 0x63060096b1003313, 0x5001ca6620059340, 0x8270602d735001, 0x4f2210347b5200e3, 0x7400346b3402fa27, 0x2021a50300ca6320, 0x55350054b760006, 0x635002b637303583, 0x7002b3372002f332], fw [0x3ec603033933400, 0x82703006031200c1, 0x31301a1603005137, 0xc7f5402a92400, 0x1ad305022236000e, 0x9370005933403327, 0x3202b51010490360, 0x2b9270005270500, 0xb933200ee6430361, 0x721020430400a5a4, 0x10370017f7230, 0xfb3700202321051, 0x43500029305049f2, 0x400361b5300e8632, 0x1d431201be50000, 0xc1243032d324004a, 0x323019330600df35, 0x3df7600168a430, 0x9e7050215a02023, 0x205000e76500483, 0x12026c2710045210, 0x105203003330600, 0xa76401906020540, 0x204019b215036eb4, 0x1006f23103e86130, 0x9e2210129b0400d, 0xb32102da372000a7, 0x620054203025ff50], fw [0x4121302fbb1400, 0x1730501cab500082, 0x705022e360054637, 0x4032523200e3b600, 0xcf36003fc102017, 0x9316006937002ae2, 0x7000e9330036e741, 0x495100025f50300, 0x9522101ad3400084, 0xb2104b710003b0f0, 0x5011c33000363410, 0x2e67250096b50044, 0x1270019472101653, 0x210342324002d370, 0xbc62400aa30500, 0x4237004083400509, 0x20700fe643006a21, 0x22376100693010, 0x25fe03003b702040, 0x9350021b71200283, 0x610539e03000ab24, 0x11c306044e20600, 0x3c74000a0b60039a, 0x10003ee60301a822, 0x1008330404b7a300, 0x31004d2101036, 0xeb340006b520474b, 0x600073b310281271], fw [0x240303000636200, 0x5375005d3600363, 0x323005c370000432, 0x4001730400033140, 0x4996600002374035, 0xe334044935003341, 0x1a9331000f313, 0x104401008730502, 0x2a66001981010499, 0x6300472270042736, 0x54e2400244b210, 0x187212003b72300c, 0xa000004937000476, 0x1500a5b400236305, 0x28301016221200, 0x3433000be71603b8, 0xb60002027000feb2, 0x1019b242012b3130, 0x8a3010546334003, 0x3330000f302002e3, 0x5003903120243221, 0xbf00000be00002, 0xe663000237100a4, 0x321016122101b336, 0x216b41037a7600, 0xf3030084724004, 0x1332028f313003f3, 0x31012e2160491316], fw [0xfc340017221203, 0xa340012d24000ee, 0xaa31016227, 0x200d3370032a3700, 0x2126150071726003, 0x331025c32500e80, 0x1c375010a302, 0x366b61010735100, 0x1b33501bef50001a, 0x3750018374001733, 0x5003b30200153730, 0x21af020259350001, 0x433200c7f43040f3, 0x700012374009f212, 0x1b933201e737000, 0x21371049ba3001b4, 0x24200a7340024c30, 0x5042f30603263710, 0xa4331000f314000, 0x2314017f760000d3, 0x7201dc332001c371, 0x248270009d30401, 0x29643001537000a2, 0x301000a364001733, 0x1004060300083730, 0x2b033001ca760003, 0xbb23025f50501236, 0x31031d36103dc350], fw [0x8d370003031401, 0xd123100e020501c7, 0x32102fbb13003a33, 0x500393050084a620, 0x46341001b351003, 0x9373009522000373, 0x4500847620119212, 0x47d760017931500, 0xc7e0100be7150035, 0x3730085370004137, 0x100b436001ff2070, 0x32335002131404c, 0x2230016970600bea, 0x210030334002f373, 0x11221008432104, 0xf2630002c3730213, 0x36200bf702007b36, 0x2b37204e06030, 0x81306002a335033, 0x4b30001c315015d3, 0x6008a37202d3221, 0x24666203beb6101, 0xea0100273730026, 0x331025f100003734, 0x1024466300153130, 0x233750021374002, 0x374014f20402092, 0x21001f33100b6312], fw [0x4cd20601fa34001, 0xbe75002712210004, 0x240005f374017463, 0x20037326006a3730, 0x46315021833203f, 0x3b2303a6312005a3, 0x7401616050032316, 0x1b1312011400000, 0x41313005737303ee, 0xb13012f601004e33, 0x5004d314004c3740, 0x4b37303ecb23006, 0x237101d322102d77, 0x2600463450045371, 0x2eb350003b32302, 0x5f10500c9210025f, 0xe1303e2206009476, 0x10434270012b3120, 0x4237501e5270004, 0x1373035032300373, 0x15039b3140261663, 0x36324001224000, 0x3531301ff206003e, 0x31501caa20009176, 0x1039633403dfb230, 0x473100159623009, 0x37100e33210366a, 0x610031324025ff42], fw [0x379231042035000, 0xc7f5000312210152, 0x613054720700bc72, 0x3001e30300873310, 0xbf3020212713007, 0xa334006b30400793, 0x32007360201e2630, 0x2cc36203c024000, 0x3b703050e2300088, 0x270006a331002431, 0x203cd31200723730, 0x361b64007037403b, 0xe05012c000025f1, 0x401eb202006f373, 0x9026003beb0203, 0xf23000102020371, 0x37300c336101a631, 0x6006231401f56200, 0x108b03006a371012, 0x9000049134100693, 0x71005672004a5603, 0x66315045636000, 0xb5762012300000b4, 0x762019b21601a030, 0x201bee4301521010, 0x3663610104f54006, 0x2374009171403b23, 0x34047eb210135603], fw [0x3d30400bfb6200, 0xbeb21000f3040108, 0x76000d6763009735, 0x9337400923750, 0x2e5203015d340033, 0x4705008631400a23, 0x7103ee3130083313, 0x170601024f20302, 0x953510028b21008c, 0x335044d350005723, 0x82a2103ec3230, 0x6e305000c230026, 0xc240008837300873, 0x3504b3303028f312, 0xb6370024362100, 0x86334022234001dd, 0x2210365270040930, 0x600ca76300e13320, 0x1672700388372034, 0x5b30009337100c71, 0x300843620083373, 0x9161400ca76503, 0xca30401946230048, 0x32001b4216009136, 0x1025f40204722050, 0x36221009d303002, 0x861502b2303016e2, 0x4000973400025304], fw [0xb0373033472600, 0x73a02016534000a2, 0x31400ae36200bc62, 0x601cab3002702210, 0xc7e0400ee764042, 0x1b6000ea33004d73, 0x41044e20700ac374, 0x7710100aa37100, 0xa933401922210052, 0x60600ee762009d32, 0x1020920700776130, 0x96a40004f302054, 0xf204006170401c73, 0x6002cc30201f1331, 0x3b5b31005270400, 0xb53620104f140547, 0x20600a2374004624, 0x3009331400862310, 0x3e637000cab53009, 0xf3710108b40050e2, 0x7000777150047714, 0xe8b300425b2300, 0xd332002fb713008e, 0xb6200ac37100a933, 0x104c6230003a3050, 0x5422100a833101b, 0x1350039837300973, 0x74002c21002d7b30], fw [0x348340010876500, 0xc431201be4050119, 0x2420082221037861, 0x4001360400773130, 0x1041040104e14035, 0xc360028360301dd2, 0x4010b2320049243, 0xdc26000bc32300, 0xbb314017473000ba, 0x37304f930400eeb2, 0x40300360017f7250, 0x3b0404026172100b, 0x93350084721038b2, 0x3000e8b630219304, 0x330003b30304, 0xa510000b83740130, 0x2100414370015821, 0x2036671300952030, 0x2c3351021af03010, 0x312052f30500153, 0x401c36430377340, 0x34c315006530200, 0x6c72100183410247, 0x24200b637100ac31, 0x404cb30600162030, 0x916150066306016, 0xe23000b33620099a, 0x3000b13730073a21], fw [0x42136000dd37504, 0x95b30031f3500152, 0x71400dc372023531, 0x3040671000136010, 0x34c371011472300e, 0x8330020133100c63, 0x2103ee6050091715, 0xe6371009737000, 0xa93040096b3003cf, 0x206026c24100d636, 0x3039aa3002996030, 0x2fd61200d5372006, 0x4221031760300d43, 0x3501402040073101, 0x2730501e266004, 0xa410001de30300d3, 0x373015972100aa30, 0x3008ea0600383700, 0x1b13310114763021, 0xae0500c710500143, 0x5000d036204d9760, 0x6ca60011476203, 0xf20400cd3140111, 0x370030f270008b21, 0x20194b2101044020, 0xca36300c9371034, 0x533000bc102035e3, 0x50010a3700529230], fw [0x44d3340431b6200, 0x52030096a2000d7, 0x325044b334010037, 0x100e631400c7f320, 0x3ba1300fe603017, 0xfa6202f660304393, 0x7000373720104e05, 0x14437202e522500, 0x2d31200f631400f4, 0x374008e10100f237, 0x400f131400de3120, 0x104e1501ab34000f, 0x3150100352012c7, 0x63017010001fb643, 0x1ca33000ee36404, 0xf2a30027724300ea, 0x37400e9373017fb2, 0x1002d332012c7620, 0x20920400e6374011, 0x4b23025fe02009e7, 0x250010212000eb50, 0x189351047830202, 0x6c27000e53750208, 0x33201f330600e437, 0x4008210101c33210, 0xe03720028a6100d, 0xf37300de37200cab, 0x4104af220009e714], fw [0x82a310096b2001, 0x53765009c351006c, 0x750027430403d033, 0x40937001063210, 0x2a52310451230000, 0x521202e522603b0e, 0x400c7e5300c3a06, 0xd330502d762300, 0x82716000032300c0, 0xa02006a370011436, 0x2014d350020e6230, 0x2f9360012b30300b, 0xca0201c100001013, 0x7401003750509206, 0xc7e51012cb2302, 0x41603025fe430065, 0xb130100362045233, 0x2042734003742700, 0x42f3050056320024, 0x8204037037002302, 0x21014333200fc374, 0x455334045332301, 0xb33400129b2400be, 0x71300fa373034824, 0x1007371600c75020, 0xfb35100f8373012, 0xc7230123b2303e22, 0x504a5604017f724], fw [0x278661035e32503, 0x7ab6001843120173, 0x3230121374004235, 0x14d34004a4b600, 0x73a03012c362016, 0xd372033271201143, 0x23017e3600378b03, 0x9235104cd20700, 0x6e3600346b010082, 0x714001f330006cb3, 0x13c3050096a300, 0x19f3030314360011, 0x7375016a32101bef, 0x4300c7f520104f15, 0x165372045a37003, 0x7035001f33050114, 0x3630074220012137, 0x1011337301123340, 0x32a30603b0f02049, 0x6710019f37001597, 0x62008e7150327332, 0x26d2200082b3200, 0xc131200a62210153, 0x7620190100010c37, 0x5015976500737140, 0x1943210375240007, 0x3b23010031501b22, 0x4104a5b630109374], fw [0xdd30100c530401, 0x4a361020a370012c, 0x323028f306000331, 0x33333002382040, 0x138372018832303b, 0x504013733400ca7, 0x610136335039f370, 0x6f210007361600, 0x6c7300104f050134, 0x372006570200e721, 0x3010450303096020, 0x29033001ad370006, 0xcb50046235104632, 0x4013e3720244643, 0x3bd350013037100, 0x84a02012d334007e, 0x3270104f43003034, 0x2012c363017c7650, 0x279b600117350024, 0x1623012131402d32, 0x41017f32100c1212, 0x53f330024e30601, 0x1b31301373310136, 0x3310159b52029437, 0x11920200c71010, 0x177372008e71302a, 0xa325012837201273, 0x630153b52023a307], fw [0x33d603009161201, 0xea305010c371002b, 0x370008261404eb20, 0x5008e61500a23260, 0x44e205013d370016, 0x2371003630400e3b, 0x300556350013e323, 0x38330014d37301, 0x94762014c37303d7, 0x3400261623014a36, 0x3017fb6200a43500, 0x9c31700b5360014, 0x93630051342013e3, 0x6001947650466230, 0x14637401c437000, 0x9e60301453340100, 0x3720082621036461, 0x5007371500826160, 0x1fa370007771300b, 0x73700367663013f3, 0x73008eb610168a01, 0x30bb30007361401, 0x3e373013d375013e, 0x3400364613025864, 0x3025fe50021c3320, 0x1f22700222350036, 0x166300fb3710174b, 0x63035137000f4340], fw [0x10f221016b37401, 0x410203a535000e1, 0x3120296312014330, 0x300a8330006b3420, 0x936000ca741011, 0x22310310231021af, 0x4033462300a0100, 0x177370007132000, 0xcab51008e7140164, 0x3150061605006734, 0x4234001623730, 0x20a340008e613023, 0xa32100beb0102150, 0x122300064323, 0x160373036676103, 0xb0f03019d34004a4, 0x360001370500ea37, 0x3ba1403781010, 0x104e030161704007, 0x761601a2372015b3, 0x73006330203b0f04, 0x3b0b02038f37003, 0x64714014a313023a, 0x306015936200b630, 0x201bef5300827150, 0xce212008c350015, 0x5374037a661019f3, 0x7202b13310153362], fw [0x19e340001a30102, 0x6d27002532030052, 0x702013c34000a075, 0x1bef1003163260, 0x173221016f71401e, 0xb243002934102013, 0x3001c37240191321, 0x1c1763018434503, 0x6e30101c372601c2, 0x373018331400a0b5, 0x1c1762006a3210, 0x172203018033401b, 0xe10301bee5300f52, 0x21026d23001c7370, 0x1fa321016f61400, 0xbcb21003ba15007c, 0x34000e3100010920, 0x600c3a02028b2700, 0x1a341016535003b, 0xe25018434105472, 0x40006b21008c306, 0x294330017537300, 0x73b2102193210378, 0xb0102eb36001e930, 0x302fb31404cb3340, 0x13b510171314028, 0x23060080b3101623, 0x13044e2040175370], fw [0x1a0362019d37201, 0xde312019c372019e, 0x3500082a04019131, 0x400f32020315b030, 0x49e2040184352016, 0x110001c3b64020a3, 0x3002fda200261b21, 0x21031401c1b2300, 0x3330501973710196, 0x332021a50000a132, 0x301a536101953750, 0x1fe3700017330010, 0x4e12020e72103b0e, 0x1401d2765003c350, 0x83370029870400, 0xbfb020193335009d, 0x31304cb305030f20, 0x500e334001913240, 0x268332018f331055, 0x6370011a312001d3, 0x2103af6630073a04, 0x1c1723018431504, 0x7522103b0f530090, 0x2700258603038f34, 0xd736200193210, 0x43b3700268316030, 0xb3300183334018b3, 0x7101f7370002d302], fw [0x25934003b010501, 0xfb76202963130091, 0x6020082a0501c136, 0x2000632100f32420, 0x3623400008210054, 0xb603000730000593, 0x30035c340017f721, 0xc7504003ca3003, 0x9e27101bef0300eb, 0x232054720501d5b6, 0x204e421301643050, 0x11c35000c7501034, 0xa27001b133500af2, 0x1200137060532372, 0x29e22101ad31401, 0x3630500342300073, 0xa0501bee54016fb5, 0x1008ea0300593500, 0x28433204d3360014, 0xd370003832101f73, 0x7100553400030303, 0x1bef04029a35003, 0x713300107371007e, 0x352002f30102e522, 0x700ad32004123710, 0x19e374000eb21028, 0x2305052927002273, 0x401df302014f207], fw [0x14b33001fbb2403, 0x74231012e370053b, 0x603020e76501c132, 0x3000ab2300c7e320, 0x4eb2060009310017, 0x10201d337202b12, 0x2101022320250332, 0x6b53008260504, 0xcd2050081350053b, 0xb04045535000b5a1, 0x301c537403b04030, 0x19861501c332401b, 0x3350043b35001382, 0x7001c136301ab305, 0x1360202cd24001, 0x6723003ec613014b, 0x350008ea0401bf33, 0x402e132604c73700, 0x2a233203b0f2303a, 0xe20501bc32402417, 0x2101bb37204fd270, 0x6d340000c33005, 0x4f20301b933401fd, 0x373017c76001fb76, 0x4035022100c37610, 0xbd353009c34100f, 0xc36001b732404692, 0x300104100000c300], fw [0x1bef320028b0202, 0xeb5200a0340022a, 0x76100c7f12041435, 0x18db21035e3600, 0xc6370022f321022, 0xa76201d332402a03, 0x50030b63201a0312, 0x4cd20400b5a1401, 0x9e37001d93130047, 0x7160246760021a10, 0x3007771403833310, 0x1a37103bd370021, 0xae53012f2010094b, 0x6000c3a0300dc270, 0x2613210013b2404, 0x903700434230018d, 0x61503ae20601d137, 0x304c627000ce3120, 0x2463600090220021, 0xaf0500db330002b3, 0x21000e721002d372, 0x1ce37401cd37400, 0xab2100ca36100b8, 0x330000eb53002733, 0x101cc324006e2100, 0x507a02020e76200c, 0x7f1401bef54006c3, 0x21019d30502ad205], fw [0x3d4603014b30702, 0x46765022ab2100ca, 0xa2100ca341000eb6, 0x1fb36400553700, 0x96b60013e33004b, 0xa714003cb6301bd2, 0x12004f3520205324, 0x4a1203001320100, 0x972100056b2001e9, 0x312015261402eb33, 0x100bb340012f2310, 0x204321033136000a, 0x330009533100c3a, 0x401f331401f2373, 0x21fb21026230600, 0xfd3530169b210091, 0xb60022a72100df37, 0xd6731004a3300, 0x3b222102e522002e, 0x1325010450501901, 0x201ec37501ea335, 0x1be5020215b6203, 0xb9a200315631011b, 0x203008462401fa37, 0x4024b33004203700, 0x10450200f731301e, 0x737401e633401e53, 0x730147b6101e3371], fw [0x4a723003ee72400, 0xc710200617050261, 0x765001934501d572, 0x10123b3003ee6230, 0x47a3050490350001, 0x63340061b6301602, 0x7001fba310241b62, 0x20a37303ec10103, 0xdf603001131400e3, 0xa40020937400c7e1, 0x40104f2502563300, 0x3e86030208335016, 0x9b03008061402063, 0x3103ec6160104e43, 0x52f3600056b6105, 0x92040052b6200be, 0x6030467230032e64, 0x3003ba16021ae540, 0x7537103b9b20019, 0x535101bee040047b, 0x2300093340203371, 0x7334008137000, 0x526040048220022e, 0x35003c8370005720, 0x4036235003443600, 0xc7f51016871501f, 0xe37102093730040b, 0x6300593700278621], fw [0x22a361022937402, 0x283130077b2300be, 0x615027876500d121, 0x28d24000893210, 0x217332010e715008, 0xf37200313210071b, 0x61002e3340084102, 0x1bee0202d710000, 0x5b32003a1350009c, 0x305002633002d237, 0x104f23006cb640, 0x6d370001b361022, 0x3740010272021e3, 0x7300826060230373, 0x21033204c624000, 0xe0270012a3310033, 0x32100c7e03040832, 0x1021837500c7f130, 0x21737201be101007, 0x53700022334001e3, 0x1300c7e120209334, 0x1833203a932600, 0xe8730003ca600235, 0x3700261762041627, 0x10a372011d3310, 0x10e614011c353052, 0xc603020f371006d3, 0x60054aa02020e362], fw [0x10a352045823000, 0x503450201320007e, 0x3120185370036471, 0x3000f21000473230, 0x16f7320028714015, 0x63700044334009f3, 0x13028a3210230334, 0x3a1312041576001, 0x3037004fe63002c7, 0x100032f2210028b6, 0x1001836100413120, 0x82b010136304007, 0x3a06029a370032e3, 0x2100d4321000e603, 0x80b63022a32102, 0x16b51003d31400a5, 0xb60013c342023537, 0x5021af5400032100, 0x1301023337402c, 0x5b50026835104c73, 0x30003a3140230374, 0x3e633100fc37002, 0x1e35000d6b1501be, 0xe5001a6351022f37, 0x2000935000383450, 0x278762022e375027, 0x97620035304022b3, 0x7303eb32101dd207], fw [0x1ab360039931501, 0xc430500b83400028, 0x71503c8350026b35, 0x10410301452040, 0x9e715026334004b, 0xab03016970500243, 0x1034433100a0b24, 0x1a9321008ea0502, 0x1a502009eb6303c1, 0x22100b6313010eb6, 0x1015c32300f73030, 0x2ca2210104e25024, 0x3606010460204b72, 0x300099b63021af32, 0x373024e37502, 0x4d3730096b6201be, 0xe510094b12024a37, 0x100c7e52005b3230, 0x114a14002424301c, 0xf302001630103676, 0x43003c1000082a06, 0x3b0e5400c7f0200, 0x9e60500aa31300ef, 0x37000242120091b0, 0x200ff30200407210, 0x278b520195316001, 0x130200a0360014b3, 0x5300553240054321], fw [0x2322102ea30603, 0xa635000813340265, 0x313029b305012fa4, 0x1028f370017d3530, 0x1073320270374045, 0x537000ef27100042, 0x504ab33000a0b40, 0x14b340021bb0200, 0x8260303ae207003e, 0x3010152616035233, 0x20161606032a3500, 0x26b3600080b15026, 0x73320456760000ab, 0x64007931400be101, 0x2302070104f0302, 0x54243008a33202b0, 0x3230006b6202a235, 0x1007433400fe3210, 0x10ea610270373021, 0x937000d43500013a, 0x300367b2102c5b30, 0x33323018320601, 0x4f24006d324003c, 0x34002a8323003023, 0x2001b3010104e230, 0x123330006933200c, 0x7405054af020056b, 0x62006833400a5b62], fw [0xa5a60024310003, 0x9d321016170302c5, 0xb5300b4b6001e620, 0x400c3a0500286140, 0x168a61028e37200e, 0x3b50019235300923, 0x32049b2300364614, 0x1ce326039833000, 0xcf37002af370028c, 0x3710240a2103ec71, 0x30147b31021a1010, 0x2143600104f04017, 0xc36000cab5200b83, 0x70005e3010091312, 0x80715011733100, 0x9e604012fa310165, 0x37002da22002d770, 0x402703340216b010, 0x3b137000bfb6100b, 0xeb23027e37501853, 0x2104a56060053301, 0x3cd37000b576000, 0x30312004f301004d, 0x21002c5763042132, 0x10269331024a3700, 0xd333100b5a15027, 0x836202c8323006f2, 0x710147a3102c5765], fw [0xa830403ee60602, 0x1e340005b2400091, 0x71301be50100eeb2, 0x300ff34302c53300, 0x643730061a6004d, 0xc60300e8b62050e2, 0x5025f5000019330, 0x1ab342029c33403, 0xc370006337200d6, 0x72103cf205026027, 0x4a470500b43210, 0x9ea21021e370029, 0x2340015260300e3b, 0x630082a0300fa332, 0x1073010080b1400, 0xf331200782310132, 0x332029f21203b861, 0x2043424000113030, 0x1ac22103cf24000a, 0x931201633500198b, 0x6101353020252a21, 0x80a31003ca4004, 0xd960303bd3600509, 0x20502d7b50005636, 0x2046832103af6430, 0x1f93600296315005, 0x1372029437300022, 0x13019934203ab306], fw [0x16910001c734001, 0x4b1203ea63200c3, 0xb6102dc34002b933, 0x202c9335007c3700, 0x317726051327000c, 0xb314051f24002c53, 0x630170103019d360, 0x216751011837202, 0xc137403121030456, 0xb600216b6102c534, 0xc633400feb630, 0x2a42130334305008, 0x260400c935001953, 0x4100783710274370, 0xbe323001362102, 0xb57130421760021a, 0xe02008b301029830, 0x4021ae51013d3500, 0x1b634204a4704022, 0x133001ff20500572, 0x5017cb500093212, 0x168b52004120302, 0x972120031203013d, 0x36001be504006c10, 0x39835000602200, 0x9e621010331302a, 0x9374013d32103e22, 0x4009e6060067370], fw [0x299724020130502, 0x9b340012fb01032e, 0x72402e7313009d32, 0x30084b6200e23140, 0x35c370032e726005, 0x420702e337202e23, 0x15025ff020091b61, 0x34a230018934104, 0x493700243a2104a4, 0x72303de230010450, 0x33137001be4000, 0x161a2100c7500006, 0x1b6001d266001b33, 0x700554e010182302, 0x28c370008132100, 0x287600020271010e, 0xb6302f235001bef1, 0x402b0305030bb630, 0x5552400531603021, 0x6a01008462302a03, 0x600108b520051321, 0x1bee3200fc30502, 0xd43710047723001d, 0x2400065b0303ef63, 0x102d0374011a3140, 0xa5b5003ab30501c, 0x7342000e76001c63, 0x21051f2700287330], fw [0x539e01019871403, 0x1375032eb64009e, 0x706028127000c830, 0x1016fb5202482050, 0xe8b6001f0343047, 0x8326012fb2301f56, 0x60009821004fe660, 0x24c203021930500, 0x99704014d330017f, 0x62401f631200b635, 0x3f27101a02120, 0x732020415b50001, 0x37320135b0200232, 0x2000a5b300371321, 0x129b2300d920301, 0x61b5100f53140013, 0x1000368360010923, 0xf43130198b420, 0x1bef1200c7404019, 0x1030283101030bb, 0x6000312310406631, 0x22aa0103cc33201, 0x14a1500ed33400ec, 0x32400eb31303b050, 0x33831205573400, 0xef2320298730004, 0x7614014771500a13, 0x7303de2700028713], fw [0x31937402a127001, 0xbee14021a501041c, 0xb3001b1306027e35, 0x103b5a3001bf2400, 0x3dc30700c0b21033, 0x4a30000937204353, 0x7002563060015303, 0x3a3304008ea0202, 0x7237100c7e5401e2, 0xa01009e7030147b6, 0x3010d33402f93400, 0x10b33400c7f03013, 0xc37002c536000bd3, 0x7301ee37200d7301, 0x3ea720042735004, 0x3b30404217210108, 0x3400477321031037, 0x3030f373012ca150, 0x13c306005e21200c, 0xf3400091a6101043, 0x12010231301ce312, 0x16fb01019331204, 0x9e20500c8212025c, 0x221009e704047220, 0x4027020703083340, 0xff31504d332100a, 0x933000b5b6200542, 0x7100cc21000c7e42], fw [0x168735008476001, 0x69b1300bc623032e, 0x324032c37400cab6, 0x30334b050168b640, 0x13606004d340039, 0xf350004e30201282, 0x7000c740300fd221, 0x27f71501bef1300, 0x8330301793320161, 0xb6303f3760001d36, 0x7322102702060, 0x314340032837400c, 0x3b62009476000736, 0x1500c0b230062202, 0x1bee12018231200, 0x16312001937000e3, 0xb21016162101d436, 0x200e375000bcb230, 0x4aa230021ae0303e, 0xe604001132303203, 0x34012136202ba210, 0xa0a4101cf37201, 0xbe102020c3420243, 0x60400e7301021a50, 0x4024360301183140, 0x1163150152b23029, 0xc3040057270014f2, 0x602c82210102272], fw [0x3f203003623100, 0x5136000f73230124, 0x3120158242013e37, 0x34031300202020, 0x33f37100c7f0403b, 0xe02033db0404e0b, 0x40169603008e614, 0x19336034b34000, 0x38360021af14001a, 0x36104a4760016c20, 0x301bee0304002210, 0x283613009f203007, 0xe343008e261021ae, 0x32009176001ee362, 0x3620400e3a3000, 0x39370041b3320131, 0x315049f270028f35, 0x10527201173700, 0x45536000ac21203f, 0x6370041333100312, 0x4012fa61012f323, 0x8261500c750503, 0x9e23200b4721011b, 0x30402e4314017f10, 0x203dc30603d03500, 0x183207049e270009, 0x161301e821203a13, 0x70000732500f9301], fw [0x47d6030198b6300, 0x1837104903040246, 0xb50021e330016fa6, 0x203583720194b530, 0x12230101d5624047, 0xd360025534203553, 0x71017fb60046eb20, 0x28a3700190b5201, 0x5431401523230298, 0x350018db62024b33, 0x2009c332025ff030, 0x136050075301021, 0xaf12012970400313, 0x34024e370001d330, 0x2e325042162301, 0x4e315015d350034c, 0x373007e326002b36, 0x135b12012b3500, 0x1be100000e66300f, 0xd32301b8212012fb, 0x3102073500309713, 0xde270002936100, 0x4236002743050454, 0x370014231302a927, 0xa66300363320, 0x2ef221001e324013, 0x335000e020403157, 0x30006663021ae01], fw [0x293320104e0202, 0x6d331003cb300169, 0x303039d330044124, 0x25fe32027f6140, 0x36d3740071b60036, 0xb374012e20203583, 0x300104f0204eb207, 0x5b31400c775001, 0x69605017631400ca, 0x7310121312011d36, 0x1011c32303121010, 0x21af010312a10005, 0x936000a232503347, 0x402b03600055335, 0x13321000f437000, 0x9e7260080615006c, 0x3500055360001a33, 0x20096b40016c3140, 0x3653720114b62032, 0x5a01009c31600443, 0x25016fa510216351, 0x1ec30101a1b6302, 0x4370302873050096, 0x71604f2230005c31, 0x3016960601663130, 0x2866201b030502c, 0xc312013c32100776, 0x1402eb370005e202], fw [0x129304006c33002, 0x1261401d510203e3, 0x240038f37403c2b2, 0x3012cb6302161010, 0x38d313034f27000e, 0xf210017f360008b2, 0x300c7e500306312, 0xa5b20025ff1204, 0x4d30701843620389, 0x362003bb02013c37, 0x2030235003b8b610, 0x230206021af13007, 0x3323018c334004f3, 0x1200c8312021ae12, 0x315303004761301, 0xff20400822310135, 0x312006d35000c930, 0x402b5716012cb620, 0xea34003beb60028, 0xf3400256340021a1, 0x2048b3600496631, 0x389361017f72003, 0x7e350037b372021a, 0xe140379334004062, 0x3029233000a0a400, 0x25ff14037532400d, 0x92210375205012a3, 0x710114b63017b312], fw [0x370029630600, 0x65b02042337000a0, 0x3500375206047f23, 0x6d32101823010, 0x5253400216b3200b, 0x735000b5b6001dd2, 0x601c73500250361, 0x245305001363401, 0xa63320073621018d, 0x71402a533202d730, 0x4034710202143400, 0x23531202e7370044, 0xd306015c37301a83, 0x3402e6a610013a21, 0x18db0101d5b6103, 0x85325037d10000c7, 0x5030325616033334, 0x4be64301686150, 0x716210382326016, 0x8b02013570200362, 0x5032d3500147b15, 0x167205005676203, 0x7d6040028b010031, 0x20501beb50010920, 0x50059321014b3230, 0x8132501cab52038, 0x9312018da6100553, 0x2103623700168101], fw [0x207360008071400, 0xcab310351350025f, 0xf13017d323006ca5, 0x17e34001fbb230, 0x14f20500c6372001, 0x330037e3700071b, 0x2000946620477370, 0x2221025fe1204, 0x20340046ea200298, 0xb040077b1300c521, 0x403b5b40010e7140, 0x18d715050e240016, 0x1714031b6140056b, 0x60036e7320032301, 0x1a937000a5a2002, 0x5f102008e661033a, 0x230039c30600b572, 0xfb30100362060, 0x533330010927000b, 0xcb030159b6204d33, 0x5000162120031206, 0x4eb204025fe1400, 0x47a02037d6030153, 0xb620201321006110, 0x2b334200542040, 0xb2321020a35000e, 0x37260405323003cb, 0x6003eb37002d7b04], fw [0x12d231037735000, 0xb466100527030052, 0x6020514370002d36, 0x6cb60033f3700, 0x2092050405330018, 0x822104be32101832, 0x501cf31502af305, 0x9e100008e76203, 0x5e37000471010047, 0x60303e23710061b3, 0x36236000bf7060, 0x295361017e350033, 0x837001be350040e3, 0x7003cb10104bf305, 0x4c3340034f23000, 0xf4303004761600ac, 0x20200aa370009960, 0x4044936000542050, 0x4e3120212101010, 0xc301021435000513, 0x501a42120185371, 0x3d637103d532400, 0xab23001e7340003c, 0x62303c0270016f72, 0x401fbb2104157650, 0x2623050092371008, 0x10103e2373000f3, 0x120108303037da60], fw [0x96a6000bc62501, 0x8d614004936001b1, 0x3020194b62014427, 0x101ee31501402310, 0x4a2300344350018, 0x3204003731202f93, 0x4200ad760040e340, 0x24e350046837000, 0x3624100b4760021f, 0xb2301a1b3101e431, 0x40031241021ab510, 0x3340021673203d, 0x431403b9b6003b96, 0x50216b6401bef02, 0x7d221012373001, 0x47b140168a420061, 0x623010f203019937, 0x204bf33001ca7300, 0x168b630082204005, 0x1340008eb2100cb3, 0x503333070212b62, 0x7e30201aa30603, 0xed374022f370054e, 0x270042036000c636, 0x1322101213250, 0x1923730020241007, 0x3a3103e9374032d3, 0x70462332012e272], fw [0x41637401a630502, 0x6232100821000414, 0x3400105242049a34, 0x21af520283b520, 0xd9202041237303b, 0x96040244b23016f1, 0x1040f371040e374, 0x183221004e35003, 0x7da21045324002ad, 0x2040082b31000e32, 0x104da33004f33210, 0x82631040c375045, 0x6765008060301213, 0x720193350010eb01, 0x5e31200d666202, 0x2334004f2120430, 0x37000bc72400ed32, 0x50429b4000eb3040, 0x1672400078301008, 0x2205021ae04002d3, 0x2503aa2210077603, 0x283a02005c36001, 0x74b30007d33100c3, 0x721016970300bd22, 0x10409340003f2310, 0x27020402e6a01034, 0x23060056360006c6, 0x340096a500479332], fw [0xc7e0201ab32100, 0xa5612011b321006c, 0xa4000c5215022e37, 0x10d32500847230, 0x27f10101c3b2401f, 0xa35001c1b6302563, 0x70036e316025fb51, 0x66302023620301, 0xe730600a06340099, 0xb300377360027936, 0x9e72403313400, 0x9e62303a130603e, 0x22070073231037e3, 0x300078332007b350, 0x1a1a31002731202, 0x63330003bb0300a0, 0xa50041f374009962, 0x300622120212b010, 0x96612004e36000e, 0xe66300122700258b, 0x2301e030100a5a30, 0xbe616037a36000, 0x273700414360041b, 0x335038e20501c1b6, 0x20472230016e2310, 0x4e33001c7372006, 0x1a30001433001c63, 0x61041837303cb714], fw [0x1f0323020136001, 0xa9330003630104b7, 0x630043c373039020, 0x2038e27000a12210, 0x54231048671603b, 0x9a3003a237001041, 0x100313010104e24, 0x42b230014771403, 0xa637003853620246, 0xb600014360016fa0, 0x1027020503fcb500, 0x393060236314043, 0x53710023230003e3, 0x320382372012fb61, 0x1e5230016972102, 0x32315023b221044a, 0x36005402050104f5, 0x3001831501cab630, 0x863320287331003, 0xf221002810104193, 0x1501243430223a61, 0x1d5623001830102, 0x2d31400a0a30021c, 0x351031b616008d36, 0x161726015d3070, 0x11e3430098320042, 0xa37401fd22102143, 0x7001cc2210013b30], fw [0x312102025271600, 0x37343037633001f5, 0xb62027976003b0e0, 0x3021ae4202237150, 0x300330025c334021, 0x670101dd205002b3, 0x500323320209206, 0x54301008f32504, 0x56b50018d7060457, 0x37403c2b03042f37, 0x25431500273020, 0x39c3700333350003, 0x6207024f31402133, 0x100d6b140240716, 0x32d340004771300, 0xa643044f36001e2, 0xb63025ff520288b1, 0x30031207003f3010, 0x325615021a404016, 0x1706013a343044a3, 0x7000d52210006623, 0x2ea305019b27200, 0x6ca300252715027f, 0x72500c5216018d71, 0x3022371402973130, 0x27fb63038e204045, 0x7373006cb400174b, 0x600174330036f312], fw [0x73301032561403, 0x27341016160402d1, 0x37004deb30003430, 0x602a1203013e3500, 0x123720004e331021, 0xaf51010440300042, 0x6016932100e3721, 0x2436050013b6102, 0x83715048661500e3, 0x623002e307026c21, 0x2021261301ab3300, 0x26a3150104e0400b, 0xc321001620202bb6, 0x1402653140264315, 0xbe714001432003, 0x457300342340029b, 0x37004a5605008730, 0x4005420602d23500, 0x20c372049b63001b, 0x8312046536001b42, 0x720486616003c750, 0x3b0100003537000, 0x4f32601041050416, 0x240012fa5102af31, 0x3029972504ecb300, 0x25e312029b306000, 0x1302036eb0104573, 0x3402af312021f603], fw [0x49236402f124002, 0x2ab61010c332008e, 0x3010124212032a31, 0x2027fa0202e93320, 0x2d7b630486101004, 0x5370001b33203343, 0x4001d34001aa305, 0xab240015271502, 0x1ae5200143310159, 0x6630019360004761, 0x5030701b23400, 0x28931401d1271003, 0x5303025f40402963, 0x50053f3700082301, 0x1c243021a40304, 0xc3700286313025f, 0xe0403d2312013571, 0x2027e33201192030, 0xd23130334b6003d, 0x4351025a22101e73, 0x5037da20008c321, 0x2bbb6300fb33204, 0x7a335003cb500252, 0xa2001bd325025035, 0x1037c34200873300, 0xc524202b5b23031, 0x2b50008e22100d43, 0x60016f332010eb31], fw [0x3ee1000219, 0x3600161603012e21, 0x4037737002302040, 0x36e341008220600c, 0xf350010f31302933, 0x15025d23000c7100]]
def PTl7 : List ℕ := [fw [0x17723000ab7000, 0x1ee61001b613003a, 0xa060042b700002a6, 0x1ee530027b730, 0x1bf620008a60003, 0xe6260045e0500277, 0x600019f120026b71, 0x3cb40003d62700, 0x2623002f6210017, 0x6050041707004677, 0xc75000136050, 0x11604003e627001, 0x8b740018715001e4, 0x50025b62001ab30, 0x31603003d62100, 0x1be530024b630037, 0x76000467600019e6, 0x4001a73000286070, 0x17b710013a60003, 0xe6040021f520001b, 0x40001ef610001632, 0x43607000a34000, 0x12704001b4050045, 0x100001a360001761, 0x4002e62100194060, 0x23040015b62003, 0x71000035a700023b, 0x230016b210004e21], fw [0x47b30001fb7400, 0xf72500116230007, 0x62100116030016b7, 0x2673000413240, 0xf707002b720001, 0xe506001971200010, 0x31203002c705, 0x1620000f62100, 0x1ee130021e420004, 0x406003ae02002ab3, 0x1e404000f6230, 0x3a70003d221000, 0x4f2500044020034b, 0x600021404003e102, 0x3a30001db7200, 0x66210005632003d, 0x1020018100001be6, 0x3001bf050025b200, 0x46210019e14001, 0xef12001cb62001bb, 0x10004e04001ee65, 0x1ab74002860500, 0x1a7000327050000, 0x1b404000364, 0x3001b500003d3240, 0x28b730001a30001, 0x94050029101000aa, 0x60000bb600042340], fw [0x2b370001737000, 0x4f5400263700000, 0xa70002bb500037b6, 0x2ca6000036210, 0x24a40003aa02002, 0xa330000600000050, 0x206050013603, 0x23b74000661000, 0x40000032b600041, 0x1000003a40003160, 0x7003e6070026a700, 0x30000045101001, 0xbe03000f704001fb, 0x210004f240021e52, 0x3b410021f0400, 0x4e62001f7700041, 0x7060028707002140, 0x300366700024a210, 0x215000011725000, 0x12300005b60001a7, 0x60000cb50000c500, 0x2721001e71200, 0x963200116060020, 0xb72002ab21000200, 0xe70300116070, 0x26b700008623000, 0xb360000ea600021f, 0x510019e050042324], fw [0x2776004037000, 0x4f640005a60002d, 0x74000307040029b6, 0x10013b600004f620, 0x32b700045f06002, 0xea60000177300006, 0x5002cb700003b70, 0x2f630001f30500, 0x19f05003db040001, 0x7710025a60003510, 0x2f2700028b240, 0x2cb620015b60002, 0x4a310021e020000b, 0x63002bb610002100, 0x26050036b6000, 0x1a705000b1000016, 0x6230003601000872, 0x500396600027b240, 0x1f3210008000001, 0x1605000e6050026b, 0x2300476300007000, 0x1f605000077300, 0x2ab700020a700000, 0x776000a3210013a2, 0x10025b73000c3500, 0x1ee040043a07003, 0x6a70002a321003b6, 0x30024b740041303], fw [0xe603003a50000, 0x236050004e050001, 0x3130005b63003310, 0x20036b200031b710, 0xf6070004b62001, 0x27050028a210040b, 0x500003b640035a30, 0x13730043a0300, 0x37b30003aa040024, 0xa700004f10001a37, 0x36b5000061040, 0x67620039b50000, 0x57730019602002ab, 0x730030b630001371, 0xc100000577600, 0x41040004e64001b, 0xe060003774002fb6, 0x20002b6200156050, 0x3776001bf04003, 0xaa03000eb6000267, 0x4000b620000f705, 0x8724000037300, 0x19f04002d7500017, 0x770000a643001f10, 0x1322100407500, 0x16100002eb62001, 0x930300027720001b, 0x130035604002db63], fw [0x1b602000560400, 0x4f6500352300019, 0x1000006106000277, 0x4100000c4050, 0x9b630030b60002, 0xe270000cf630024b, 0x610034b700006362, 0x53730042b3000, 0xb7250008b62002c, 0x704000b0000021e0, 0x5000337400461000, 0x7b52000ce02003, 0xba70000a0000036b, 0x620021f030008703, 0x187050022a1000, 0x1fa700004f21002b, 0xb300009773003035, 0x35b62002d7700, 0xa300035605000, 0x9776002f221001e7, 0x600034b620008772, 0x17703000877600, 0x2ba3000086030004, 0xe650033b51000710, 0x4000776200023720, 0x15a320011703002, 0xa721000b77000077, 0x650032b620041703], fw [0x27b30002160100, 0x30b72000f0000036, 0xa30000d705002677, 0x2fb7300111000, 0x267240002b20004, 0x3a05000b60300016, 0x70000f6060023a70, 0x3b60000b22000, 0x5a700045f030026, 0x6250002a700045e0, 0x2001ef050005b500, 0x1a7700039b51002, 0xeb730004400000b7, 0x240009373002db74, 0xba62002462100, 0x126050036a400043, 0xa040007106000450, 0x30008372000bb210, 0x16706001fb05003, 0xc35000286060004f, 0x430038b720007362, 0x3d6040003b4000, 0xc760001ef04002c, 0xb300020b70004675, 0xcf64002cb730, 0x57040004e20003, 0x7b73003af06002bb, 0x720046b500031604], fw [0x3705002ea3000, 0xcf53001bf02001a, 0x305003ae23001660, 0x50002310002a7300, 0x36b710001220000, 0xbb620011a2100137, 0x3000e7250004e61, 0xd704000ab6400, 0x7101001f7060035, 0xb730027b70000da6, 0x34b73001fa300, 0xf703002a100000, 0x2b600032b3000463, 0x3000066600033b62, 0x29760000ba7200, 0x1ef02002db70000b, 0x7720032b73003cb7, 0x1170700417050, 0xb776000b370000, 0xa774003af13000b3, 0x21002fa210000b30, 0xa776001fa3100, 0x3270400110000031, 0xb230003221000610, 0x100436050004e030, 0x41010023603000, 0x86050037350000cf, 0x43003aa050001100], fw [0x5721001077300, 0x10770003a400000f, 0x724003ae65000ab5, 0x47b70000e7720, 0xf7270024a50000, 0xda70002f604000e7, 0x76000d770003af05, 0x176030024a6000, 0xd776000cf100034, 0x1000012303002c60, 0x5000ea70003ae610, 0x7050038b03000, 0xc103000b372003ae, 0x53000ce530025704, 0x12370002ba4000, 0x436060037740000c, 0x765000c360000ce0, 0x4002db500012b030, 0xa3740026321001, 0x26040037b240004b, 0x2000006040012770, 0x17100003030400, 0x14f430004f05003a, 0x405002ba50003af0, 0x30027b600037a600, 0x28604003af62003, 0xaf61003b6040019e, 0x3003e6050000601], fw [0xe372001ab0500, 0x14103000d3700010, 0x6050012721001e60, 0x2002e221003bb740, 0x10370000c106000, 0x2a300001a4000407, 0x400004f15003af04, 0x137720031a0300, 0x45000046b300004, 0xe430013776001277, 0x10042b0600167030, 0x2b7700012772001, 0x1b740000a60003e6, 0x6003c340000b721, 0x4320001e10000, 0x3a5060019f060010, 0xb030010705003ae1, 0x300463700000b600, 0xce540004505000, 0xfb740011724003ab, 0x62003a404003c770, 0xeb62002360600, 0x2ca2000117270004, 0x5010018604000db6, 0x3c1000043a060, 0x2e2300018a70004, 0x63600021f01001fb, 0x700030370003ab61], fw [0xab60003da2100, 0x4360400041030013, 0x372003b621001270, 0x30016721000d7020, 0x4e150012371003, 0xfb730004f0400167, 0x270003b51000ce63, 0x15a40001e50000, 0x401000015b640047, 0xa300002b210015b3, 0xce61003eb010, 0x106060026721003, 0xdb24000c5020042b, 0x50001b300016604, 0x3cb72000cf3200, 0x8b60003ae060026, 0x606002da40001132, 0x4000f22100157740, 0x15a70000a770002, 0xe10000157760047a, 0x7000103030004e24, 0x3a60001310000, 0x4f13002ca300002, 0xb30000ce600013b6, 0x20010373001be040, 0x12b210005b20004, 0x2706000f32400116, 0x210001a20000cf54], fw [0x91000045f0500, 0x472300005b510002, 0x3210001b12002662, 0x40044b730009b400, 0x23700018b24004, 0x55000036b7000276, 0x50047b40003b100, 0x8b41000710300, 0xf1000017b01003d, 0x605001be05000270, 0x50003b72000ba700, 0x153740043b73004, 0x1b040036a500003b, 0x710042b240018774, 0x10706001877200, 0xc101002f6700000, 0xb6200045020041b2, 0x40016b710021e030, 0x141060017771002, 0x3604003d71300026, 0x4001ee020034b50, 0x177720003b4200, 0x47b600040b740027, 0xb400004f14002770, 0x5000cf6200143610, 0x4e130024221000, 0x6103000a75000123, 0x210025705001b100], fw [0x25a30001bf1200, 0xa370000f6030039, 0xb600019f32001ef0, 0x300436030001a600, 0x13120005b62002, 0x1e04001be650004b, 0x6100266040014100, 0x3725003736000, 0x19e16002a7050003, 0xb63003b606000e70, 0x50024a3000467400, 0x4f200018374002, 0xbb700017b70001db, 0x6200061020031606, 0x34a610009b7000, 0x4102001cb520017, 0x371001ab24001862, 0x10019b1300273400, 0x2b630043207002, 0x86210014e6300211, 0x1b402002ea21, 0x2cb20001940200, 0x14e60000ce510035, 0x2700025a70001632, 0x10031605001b1040, 0x1a7740045501001, 0x910500087040019e, 0x15001ab600045e63], fw [0x26723000ce3200, 0x1b71200267270036, 0xa200043203002670, 0x60004b60002a6040, 0x1b5030027100003, 0xcb3000195040022b, 0x200004e23000e604, 0xb73001f37400, 0x2a706001bf43002a, 0x704001ef150019f5, 0x4000aa7000403500, 0x47200036b40001, 0xeb60001e1060005a, 0x50000a3500009b62, 0xc5040019e0400, 0x40b700037a70000c, 0x5010008b630005a6, 0x10036a60001bf650, 0x106020034b30000, 0x7b510019f1600427, 0x40003b6050004f63, 0x17713001c10600, 0x1d3720030750002f, 0xa700001b20001670, 0x4002e670001c3620, 0x1a3740001270004, 0x5e030007102001ee, 0x150005b300008a70], fw [0x704002027000, 0x17604001e102001f, 0x7210047a20002150, 0x200362700017a700, 0x206030021f32000, 0x7500000cf61001ef, 0x60003cb600004360, 0x463500004f6100, 0x14500000ab210026, 0x626001ef630002b7, 0x2001c101001b1020, 0x15a60003ba21001, 0x9102002662700201, 0x18606001fb40, 0x3605003563000, 0xb624001ee64001b, 0xf060021f540002b0, 0x50004e5300206040, 0x19f03000cf12001, 0xee62002872400031, 0x287270001b73, 0x2fa60000a10000, 0x13a70001ab400047, 0xb20001e503003a10, 0x4405001ab700, 0x25b700027724001, 0xef43003d60300277, 0x27000cf140012706], fw [0x7b62000cf6000, 0xbb6100211010009, 0xb20001ee12000a72, 0x100273050025b600, 0x86210025605000, 0xab63001f3400002b, 0x40003a310003b62, 0x432040021f0500, 0x2e6050019b03000c, 0xe50003b221002c60, 0x400283240008b700, 0x3e603000b102004, 0xb60003d100003af, 0x20014f04001be62, 0x1a340002610000, 0xcf13003d6070009, 0xa400019e12002610, 0x2000ce12002ea700, 0x2bb200028100002, 0x73240006b620005b, 0x7300057140004e63, 0x42100000c10200, 0x20a6000427050026, 0x3230045e06000440, 0x4000aa5000226200, 0x3b74000ce14004, 0x1b030039a10002a3, 0x700045f040024b30], fw [0xb70000bb7000, 0xdb620030b50000c, 0xe030025a20002ba2, 0x27040029b500, 0x30770002db40000, 0x1b60000f604001b5, 0x5000cb51000ba60, 0x17606001950600, 0x13621000d100001b, 0x5020034b40002822, 0x1001950200326040, 0xe100001f306001, 0x4f03002e6300009a, 0x200045602001a605, 0x2e604001410200, 0x47a400021e510037, 0x7500014e04002774, 0x3210000267050, 0x2db30002b320004, 0x3100000fb610030b, 0x400256040005100, 0x2fa300035a6000, 0xc406002db60000c, 0xf040014f60001aa7, 0x19e020009b730, 0x43205000ce62000, 0x8b72004077000221, 0x1000d604000cf03], fw [0x1ef23002736000, 0x2d3400026b300013, 0xb630037b70003cb5, 0x2673000b6230, 0x12b230004f60002, 0x150400053210000b, 0x2000186030020670, 0x14101002150100, 0x1be140003b61000f, 0x7060019e35001ef2, 0x50013604001bf230, 0x19f24001ee43000, 0x16720028703003c7, 0x500001a500011716, 0xf6020011b7300, 0x25b30000b705001b, 0xf03001be02000cf5, 0x2001bf25003ae040, 0x2f230001ee03000, 0x16300019500001a7, 0x400019f260009a70, 0x1be43003170700, 0x19e060010b02001e, 0xe600019e54001860, 0x5001e505000fb730, 0xe715000b704001, 0x3b51001e502000eb, 0x630040b300000672], fw [0xce64004230600, 0x15100001ee23001b, 0x61400047600047a6, 0x1e1030021f120, 0x3ae050015a30000, 0xa20000ce65001b5, 0x10009b60001ee25, 0x195030045f0200, 0x15b610030b70000c, 0xe42001bf240015b6, 0x3002f6050019f250, 0x1be230021f02002, 0x1e0100041060004e, 0x14001ef620019e24, 0x3b30003010000, 0x1c103001b1030021, 0xf140004e60001f33, 0x1910400036730, 0x432060021e32000, 0xc404001be25002d3, 0x50001f7400005a30, 0x19e26000cf0200, 0xf7260040b400006, 0x620000bb720012b7, 0x17615000cf650, 0xcb600010302003, 0x1723000ab740005b, 0x7000317270026b21], fw [0x9a50001a33000, 0x36b30001e406001c, 0x102001b1010012a7, 0x112210027b050, 0x191030037b50004, 0x170400423050021f, 0x130010b730022103, 0x241000002b1000, 0x37b400021e12002f, 0xb60001ee63000fb2, 0x40016705000f7150, 0xb703000eb72001, 0x8b230021102000db, 0x70002ba70002d370, 0x10b700021e1400, 0xc506003c3700017, 0xb23000ce52004034, 0x4403001fb060, 0xc4030009a30003, 0x7724000f60500313, 0x23000a7400004f23, 0x37727000610500, 0x19f020008a21001e, 0xe050017101002633, 0x4105002ba600, 0x1b500016b73002, 0xbb600003a21001ef, 0x24000cf510046b70], fw [0x2f1000015b7400, 0x20b610015715001f, 0x3700029710001931, 0x2000b760003c7400, 0x46b600023100002, 0x2b600031100001fb, 0x230041304002cb60, 0x45e04001450600, 0x24b710037340001b, 0xf630009a60001210, 0xeb700019f140, 0x47a500035670000, 0xab400014b6100001, 0x3a32003e100, 0x1fb30002860300, 0x1eb120013b72001f, 0x70500137140012b7, 0x1000230500467300, 0x2a7700037324000, 0x86040030b3000173, 0x2300107020008221, 0x14e64001a10000, 0x18a210004f030000, 0x7010046b40002370, 0x3001cb51001bb620, 0x1ab230019b12001, 0xa700005b210011b, 0x24000fa21002bb40], fw [0x1b, 0x4000008100003d72, 0x40004e54002ca700, 0x3d6060047b50001, 0xe31200194000022b, 0x610042b400002b70, 0x1b70000ab3000, 0x632001be130046, 0x3400021b510019e3, 0x4000cf5000187030, 0x3ae030018221002, 0x91020022102001ef, 0x13001f730002d100]]
def PTl8 : List ℕ := [fw [0x4040000f6100, 0xf650000e120000, 0xf520000b50000010, 0x100004060000e620, 0x5010000f03000, 0xe0200001020000e, 0x40000f600000e13, 0xf020000f0400, 0xe3200005040000, 0x5000000e50000010, 0xf620000e630, 0xe600000502000, 0xf320000f5400001, 0x600003610000f10, 0xe540000b5100, 0x40000001030000, 0x7610000e53000076, 0x50000f530000f510, 0xe610000f43000, 0xf130000e, 0x510000f640000405, 0xf630000f1400, 0x40100006100000, 0xe100000e43000040, 0x20000f1200001040, 0x1050000e03000, 0x6600000f420000e, 0x1400005050000503], fw [0x5060, 0xe520000b61000, 0x4030000f500000e, 0x640000e650000e42]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 101 (Sgen 101 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_10 : span (Z 3) 10 12 = true := by decide +kernel
theorem j_3_0_22 : span (Z 3) 22 0 = true := @span_join (Z 3) 12 0 10 h_3_0_12 h_3_12_10
theorem z_3 : span (Z 3) 22 0 = true := j_3_0_22
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_312_12 : span (Z 4) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_324_12 : span (Z 4) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_336_12 : span (Z 4) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_348_12 : span (Z 4) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_360_12 : span (Z 4) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_372_12 : span (Z 4) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_384_12 : span (Z 4) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_396_12 : span (Z 4) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_408_12 : span (Z 4) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_420_12 : span (Z 4) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_432_12 : span (Z 4) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_444_12 : span (Z 4) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_456_12 : span (Z 4) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_468_12 : span (Z 4) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_480_6 : span (Z 4) 6 480 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_312_24 : span (Z 4) 24 312 = true := @span_join (Z 4) 12 312 12 h_4_312_12 h_4_324_12
theorem j_4_336_24 : span (Z 4) 24 336 = true := @span_join (Z 4) 12 336 12 h_4_336_12 h_4_348_12
theorem j_4_360_24 : span (Z 4) 24 360 = true := @span_join (Z 4) 12 360 12 h_4_360_12 h_4_372_12
theorem j_4_384_24 : span (Z 4) 24 384 = true := @span_join (Z 4) 12 384 12 h_4_384_12 h_4_396_12
theorem j_4_408_24 : span (Z 4) 24 408 = true := @span_join (Z 4) 12 408 12 h_4_408_12 h_4_420_12
theorem j_4_432_24 : span (Z 4) 24 432 = true := @span_join (Z 4) 12 432 12 h_4_432_12 h_4_444_12
theorem j_4_456_24 : span (Z 4) 24 456 = true := @span_join (Z 4) 12 456 12 h_4_456_12 h_4_468_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_48 : span (Z 4) 48 384 = true := @span_join (Z 4) 24 384 24 j_4_384_24 j_4_408_24
theorem j_4_432_48 : span (Z 4) 48 432 = true := @span_join (Z 4) 24 432 24 j_4_432_24 j_4_456_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_384_96 : span (Z 4) 96 384 = true := @span_join (Z 4) 48 384 48 j_4_384_48 j_4_432_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_384_102 : span (Z 4) 102 384 = true := @span_join (Z 4) 96 384 6 j_4_384_96 h_4_480_6
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_0_486 : span (Z 4) 486 0 = true := @span_join (Z 4) 384 0 102 j_4_0_384 j_4_384_102
theorem z_4 : span (Z 4) 486 0 = true := j_4_0_486
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_840_12 : span (Z 5) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_852_12 : span (Z 5) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_864_12 : span (Z 5) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_876_12 : span (Z 5) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_888_12 : span (Z 5) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_900_12 : span (Z 5) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_912_12 : span (Z 5) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_924_12 : span (Z 5) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_936_12 : span (Z 5) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_948_12 : span (Z 5) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_960_12 : span (Z 5) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_972_12 : span (Z 5) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_984_12 : span (Z 5) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_996_12 : span (Z 5) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1008_12 : span (Z 5) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1020_12 : span (Z 5) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1032_12 : span (Z 5) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1044_12 : span (Z 5) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1056_12 : span (Z 5) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1068_12 : span (Z 5) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1080_12 : span (Z 5) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1092_12 : span (Z 5) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1104_12 : span (Z 5) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1116_12 : span (Z 5) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1128_12 : span (Z 5) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1140_12 : span (Z 5) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1152_12 : span (Z 5) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1164_12 : span (Z 5) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1176_12 : span (Z 5) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1188_12 : span (Z 5) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1200_12 : span (Z 5) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1212_12 : span (Z 5) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1224_12 : span (Z 5) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1236_12 : span (Z 5) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1248_12 : span (Z 5) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1260_12 : span (Z 5) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1272_12 : span (Z 5) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1284_12 : span (Z 5) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1296_12 : span (Z 5) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1308_12 : span (Z 5) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1320_12 : span (Z 5) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1332_12 : span (Z 5) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1344_12 : span (Z 5) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1356_12 : span (Z 5) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1368_12 : span (Z 5) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1380_12 : span (Z 5) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1392_12 : span (Z 5) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1404_12 : span (Z 5) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1416_12 : span (Z 5) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1428_12 : span (Z 5) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1440_12 : span (Z 5) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1452_12 : span (Z 5) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1464_12 : span (Z 5) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1476_12 : span (Z 5) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1488_12 : span (Z 5) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1500_12 : span (Z 5) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1512_12 : span (Z 5) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1524_12 : span (Z 5) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1536_12 : span (Z 5) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1548_12 : span (Z 5) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1560_12 : span (Z 5) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1572_12 : span (Z 5) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1584_12 : span (Z 5) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1596_12 : span (Z 5) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1608_12 : span (Z 5) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1620_12 : span (Z 5) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1632_12 : span (Z 5) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1644_12 : span (Z 5) 12 1644 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1656_12 : span (Z 5) 12 1656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1668_12 : span (Z 5) 12 1668 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1680_12 : span (Z 5) 12 1680 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1692_12 : span (Z 5) 12 1692 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1704_12 : span (Z 5) 12 1704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1716_12 : span (Z 5) 12 1716 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1728_12 : span (Z 5) 12 1728 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1740_12 : span (Z 5) 12 1740 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1752_12 : span (Z 5) 12 1752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1764_12 : span (Z 5) 12 1764 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1776_12 : span (Z 5) 12 1776 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1788_12 : span (Z 5) 12 1788 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1800_12 : span (Z 5) 12 1800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1812_12 : span (Z 5) 12 1812 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1824_12 : span (Z 5) 12 1824 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1836_12 : span (Z 5) 12 1836 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1848_12 : span (Z 5) 12 1848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1860_12 : span (Z 5) 12 1860 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1872_12 : span (Z 5) 12 1872 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1884_12 : span (Z 5) 12 1884 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1896_12 : span (Z 5) 12 1896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1908_12 : span (Z 5) 12 1908 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1920_12 : span (Z 5) 12 1920 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1932_12 : span (Z 5) 12 1932 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1944_12 : span (Z 5) 12 1944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1956_12 : span (Z 5) 12 1956 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1968_12 : span (Z 5) 12 1968 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1980_12 : span (Z 5) 12 1980 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1992_12 : span (Z 5) 12 1992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2004_12 : span (Z 5) 12 2004 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2016_12 : span (Z 5) 12 2016 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2028_12 : span (Z 5) 12 2028 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2040_12 : span (Z 5) 12 2040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2052_12 : span (Z 5) 12 2052 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2064_12 : span (Z 5) 12 2064 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2076_12 : span (Z 5) 12 2076 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2088_12 : span (Z 5) 12 2088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2100_12 : span (Z 5) 12 2100 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2112_12 : span (Z 5) 12 2112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2124_12 : span (Z 5) 12 2124 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2136_12 : span (Z 5) 12 2136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2148_12 : span (Z 5) 12 2148 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2160_12 : span (Z 5) 12 2160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2172_12 : span (Z 5) 12 2172 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2184_12 : span (Z 5) 12 2184 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2196_12 : span (Z 5) 12 2196 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2208_12 : span (Z 5) 12 2208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2220_12 : span (Z 5) 12 2220 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2232_12 : span (Z 5) 12 2232 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2244_12 : span (Z 5) 12 2244 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2256_12 : span (Z 5) 12 2256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2268_12 : span (Z 5) 12 2268 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2280_12 : span (Z 5) 12 2280 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2292_12 : span (Z 5) 12 2292 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2304_12 : span (Z 5) 12 2304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2316_12 : span (Z 5) 12 2316 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2328_12 : span (Z 5) 12 2328 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2340_12 : span (Z 5) 12 2340 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2352_12 : span (Z 5) 12 2352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2364_12 : span (Z 5) 12 2364 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2376_12 : span (Z 5) 12 2376 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2388_12 : span (Z 5) 12 2388 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2400_12 : span (Z 5) 12 2400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2412_12 : span (Z 5) 12 2412 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2424_12 : span (Z 5) 12 2424 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2436_12 : span (Z 5) 12 2436 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2448_12 : span (Z 5) 12 2448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2460_12 : span (Z 5) 12 2460 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_2472_6 : span (Z 5) 6 2472 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_840_24 : span (Z 5) 24 840 = true := @span_join (Z 5) 12 840 12 h_5_840_12 h_5_852_12
theorem j_5_864_24 : span (Z 5) 24 864 = true := @span_join (Z 5) 12 864 12 h_5_864_12 h_5_876_12
theorem j_5_888_24 : span (Z 5) 24 888 = true := @span_join (Z 5) 12 888 12 h_5_888_12 h_5_900_12
theorem j_5_912_24 : span (Z 5) 24 912 = true := @span_join (Z 5) 12 912 12 h_5_912_12 h_5_924_12
theorem j_5_936_24 : span (Z 5) 24 936 = true := @span_join (Z 5) 12 936 12 h_5_936_12 h_5_948_12
theorem j_5_960_24 : span (Z 5) 24 960 = true := @span_join (Z 5) 12 960 12 h_5_960_12 h_5_972_12
theorem j_5_984_24 : span (Z 5) 24 984 = true := @span_join (Z 5) 12 984 12 h_5_984_12 h_5_996_12
theorem j_5_1008_24 : span (Z 5) 24 1008 = true := @span_join (Z 5) 12 1008 12 h_5_1008_12 h_5_1020_12
theorem j_5_1032_24 : span (Z 5) 24 1032 = true := @span_join (Z 5) 12 1032 12 h_5_1032_12 h_5_1044_12
theorem j_5_1056_24 : span (Z 5) 24 1056 = true := @span_join (Z 5) 12 1056 12 h_5_1056_12 h_5_1068_12
theorem j_5_1080_24 : span (Z 5) 24 1080 = true := @span_join (Z 5) 12 1080 12 h_5_1080_12 h_5_1092_12
theorem j_5_1104_24 : span (Z 5) 24 1104 = true := @span_join (Z 5) 12 1104 12 h_5_1104_12 h_5_1116_12
theorem j_5_1128_24 : span (Z 5) 24 1128 = true := @span_join (Z 5) 12 1128 12 h_5_1128_12 h_5_1140_12
theorem j_5_1152_24 : span (Z 5) 24 1152 = true := @span_join (Z 5) 12 1152 12 h_5_1152_12 h_5_1164_12
theorem j_5_1176_24 : span (Z 5) 24 1176 = true := @span_join (Z 5) 12 1176 12 h_5_1176_12 h_5_1188_12
theorem j_5_1200_24 : span (Z 5) 24 1200 = true := @span_join (Z 5) 12 1200 12 h_5_1200_12 h_5_1212_12
theorem j_5_1224_24 : span (Z 5) 24 1224 = true := @span_join (Z 5) 12 1224 12 h_5_1224_12 h_5_1236_12
theorem j_5_1248_24 : span (Z 5) 24 1248 = true := @span_join (Z 5) 12 1248 12 h_5_1248_12 h_5_1260_12
theorem j_5_1272_24 : span (Z 5) 24 1272 = true := @span_join (Z 5) 12 1272 12 h_5_1272_12 h_5_1284_12
theorem j_5_1296_24 : span (Z 5) 24 1296 = true := @span_join (Z 5) 12 1296 12 h_5_1296_12 h_5_1308_12
theorem j_5_1320_24 : span (Z 5) 24 1320 = true := @span_join (Z 5) 12 1320 12 h_5_1320_12 h_5_1332_12
theorem j_5_1344_24 : span (Z 5) 24 1344 = true := @span_join (Z 5) 12 1344 12 h_5_1344_12 h_5_1356_12
theorem j_5_1368_24 : span (Z 5) 24 1368 = true := @span_join (Z 5) 12 1368 12 h_5_1368_12 h_5_1380_12
theorem j_5_1392_24 : span (Z 5) 24 1392 = true := @span_join (Z 5) 12 1392 12 h_5_1392_12 h_5_1404_12
theorem j_5_1416_24 : span (Z 5) 24 1416 = true := @span_join (Z 5) 12 1416 12 h_5_1416_12 h_5_1428_12
theorem j_5_1440_24 : span (Z 5) 24 1440 = true := @span_join (Z 5) 12 1440 12 h_5_1440_12 h_5_1452_12
theorem j_5_1464_24 : span (Z 5) 24 1464 = true := @span_join (Z 5) 12 1464 12 h_5_1464_12 h_5_1476_12
theorem j_5_1488_24 : span (Z 5) 24 1488 = true := @span_join (Z 5) 12 1488 12 h_5_1488_12 h_5_1500_12
theorem j_5_1512_24 : span (Z 5) 24 1512 = true := @span_join (Z 5) 12 1512 12 h_5_1512_12 h_5_1524_12
theorem j_5_1536_24 : span (Z 5) 24 1536 = true := @span_join (Z 5) 12 1536 12 h_5_1536_12 h_5_1548_12
theorem j_5_1560_24 : span (Z 5) 24 1560 = true := @span_join (Z 5) 12 1560 12 h_5_1560_12 h_5_1572_12
theorem j_5_1584_24 : span (Z 5) 24 1584 = true := @span_join (Z 5) 12 1584 12 h_5_1584_12 h_5_1596_12
theorem j_5_1608_24 : span (Z 5) 24 1608 = true := @span_join (Z 5) 12 1608 12 h_5_1608_12 h_5_1620_12
theorem j_5_1632_24 : span (Z 5) 24 1632 = true := @span_join (Z 5) 12 1632 12 h_5_1632_12 h_5_1644_12
theorem j_5_1656_24 : span (Z 5) 24 1656 = true := @span_join (Z 5) 12 1656 12 h_5_1656_12 h_5_1668_12
theorem j_5_1680_24 : span (Z 5) 24 1680 = true := @span_join (Z 5) 12 1680 12 h_5_1680_12 h_5_1692_12
theorem j_5_1704_24 : span (Z 5) 24 1704 = true := @span_join (Z 5) 12 1704 12 h_5_1704_12 h_5_1716_12
theorem j_5_1728_24 : span (Z 5) 24 1728 = true := @span_join (Z 5) 12 1728 12 h_5_1728_12 h_5_1740_12
theorem j_5_1752_24 : span (Z 5) 24 1752 = true := @span_join (Z 5) 12 1752 12 h_5_1752_12 h_5_1764_12
theorem j_5_1776_24 : span (Z 5) 24 1776 = true := @span_join (Z 5) 12 1776 12 h_5_1776_12 h_5_1788_12
theorem j_5_1800_24 : span (Z 5) 24 1800 = true := @span_join (Z 5) 12 1800 12 h_5_1800_12 h_5_1812_12
theorem j_5_1824_24 : span (Z 5) 24 1824 = true := @span_join (Z 5) 12 1824 12 h_5_1824_12 h_5_1836_12
theorem j_5_1848_24 : span (Z 5) 24 1848 = true := @span_join (Z 5) 12 1848 12 h_5_1848_12 h_5_1860_12
theorem j_5_1872_24 : span (Z 5) 24 1872 = true := @span_join (Z 5) 12 1872 12 h_5_1872_12 h_5_1884_12
theorem j_5_1896_24 : span (Z 5) 24 1896 = true := @span_join (Z 5) 12 1896 12 h_5_1896_12 h_5_1908_12
theorem j_5_1920_24 : span (Z 5) 24 1920 = true := @span_join (Z 5) 12 1920 12 h_5_1920_12 h_5_1932_12
theorem j_5_1944_24 : span (Z 5) 24 1944 = true := @span_join (Z 5) 12 1944 12 h_5_1944_12 h_5_1956_12
theorem j_5_1968_24 : span (Z 5) 24 1968 = true := @span_join (Z 5) 12 1968 12 h_5_1968_12 h_5_1980_12
theorem j_5_1992_24 : span (Z 5) 24 1992 = true := @span_join (Z 5) 12 1992 12 h_5_1992_12 h_5_2004_12
theorem j_5_2016_24 : span (Z 5) 24 2016 = true := @span_join (Z 5) 12 2016 12 h_5_2016_12 h_5_2028_12
theorem j_5_2040_24 : span (Z 5) 24 2040 = true := @span_join (Z 5) 12 2040 12 h_5_2040_12 h_5_2052_12
theorem j_5_2064_24 : span (Z 5) 24 2064 = true := @span_join (Z 5) 12 2064 12 h_5_2064_12 h_5_2076_12
theorem j_5_2088_24 : span (Z 5) 24 2088 = true := @span_join (Z 5) 12 2088 12 h_5_2088_12 h_5_2100_12
theorem j_5_2112_24 : span (Z 5) 24 2112 = true := @span_join (Z 5) 12 2112 12 h_5_2112_12 h_5_2124_12
theorem j_5_2136_24 : span (Z 5) 24 2136 = true := @span_join (Z 5) 12 2136 12 h_5_2136_12 h_5_2148_12
theorem j_5_2160_24 : span (Z 5) 24 2160 = true := @span_join (Z 5) 12 2160 12 h_5_2160_12 h_5_2172_12
theorem j_5_2184_24 : span (Z 5) 24 2184 = true := @span_join (Z 5) 12 2184 12 h_5_2184_12 h_5_2196_12
theorem j_5_2208_24 : span (Z 5) 24 2208 = true := @span_join (Z 5) 12 2208 12 h_5_2208_12 h_5_2220_12
theorem j_5_2232_24 : span (Z 5) 24 2232 = true := @span_join (Z 5) 12 2232 12 h_5_2232_12 h_5_2244_12
theorem j_5_2256_24 : span (Z 5) 24 2256 = true := @span_join (Z 5) 12 2256 12 h_5_2256_12 h_5_2268_12
theorem j_5_2280_24 : span (Z 5) 24 2280 = true := @span_join (Z 5) 12 2280 12 h_5_2280_12 h_5_2292_12
theorem j_5_2304_24 : span (Z 5) 24 2304 = true := @span_join (Z 5) 12 2304 12 h_5_2304_12 h_5_2316_12
theorem j_5_2328_24 : span (Z 5) 24 2328 = true := @span_join (Z 5) 12 2328 12 h_5_2328_12 h_5_2340_12
theorem j_5_2352_24 : span (Z 5) 24 2352 = true := @span_join (Z 5) 12 2352 12 h_5_2352_12 h_5_2364_12
theorem j_5_2376_24 : span (Z 5) 24 2376 = true := @span_join (Z 5) 12 2376 12 h_5_2376_12 h_5_2388_12
theorem j_5_2400_24 : span (Z 5) 24 2400 = true := @span_join (Z 5) 12 2400 12 h_5_2400_12 h_5_2412_12
theorem j_5_2424_24 : span (Z 5) 24 2424 = true := @span_join (Z 5) 12 2424 12 h_5_2424_12 h_5_2436_12
theorem j_5_2448_24 : span (Z 5) 24 2448 = true := @span_join (Z 5) 12 2448 12 h_5_2448_12 h_5_2460_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_816_48 : span (Z 5) 48 816 = true := @span_join (Z 5) 24 816 24 j_5_816_24 j_5_840_24
theorem j_5_864_48 : span (Z 5) 48 864 = true := @span_join (Z 5) 24 864 24 j_5_864_24 j_5_888_24
theorem j_5_912_48 : span (Z 5) 48 912 = true := @span_join (Z 5) 24 912 24 j_5_912_24 j_5_936_24
theorem j_5_960_48 : span (Z 5) 48 960 = true := @span_join (Z 5) 24 960 24 j_5_960_24 j_5_984_24
theorem j_5_1008_48 : span (Z 5) 48 1008 = true := @span_join (Z 5) 24 1008 24 j_5_1008_24 j_5_1032_24
theorem j_5_1056_48 : span (Z 5) 48 1056 = true := @span_join (Z 5) 24 1056 24 j_5_1056_24 j_5_1080_24
theorem j_5_1104_48 : span (Z 5) 48 1104 = true := @span_join (Z 5) 24 1104 24 j_5_1104_24 j_5_1128_24
theorem j_5_1152_48 : span (Z 5) 48 1152 = true := @span_join (Z 5) 24 1152 24 j_5_1152_24 j_5_1176_24
theorem j_5_1200_48 : span (Z 5) 48 1200 = true := @span_join (Z 5) 24 1200 24 j_5_1200_24 j_5_1224_24
theorem j_5_1248_48 : span (Z 5) 48 1248 = true := @span_join (Z 5) 24 1248 24 j_5_1248_24 j_5_1272_24
theorem j_5_1296_48 : span (Z 5) 48 1296 = true := @span_join (Z 5) 24 1296 24 j_5_1296_24 j_5_1320_24
theorem j_5_1344_48 : span (Z 5) 48 1344 = true := @span_join (Z 5) 24 1344 24 j_5_1344_24 j_5_1368_24
theorem j_5_1392_48 : span (Z 5) 48 1392 = true := @span_join (Z 5) 24 1392 24 j_5_1392_24 j_5_1416_24
theorem j_5_1440_48 : span (Z 5) 48 1440 = true := @span_join (Z 5) 24 1440 24 j_5_1440_24 j_5_1464_24
theorem j_5_1488_48 : span (Z 5) 48 1488 = true := @span_join (Z 5) 24 1488 24 j_5_1488_24 j_5_1512_24
theorem j_5_1536_48 : span (Z 5) 48 1536 = true := @span_join (Z 5) 24 1536 24 j_5_1536_24 j_5_1560_24
theorem j_5_1584_48 : span (Z 5) 48 1584 = true := @span_join (Z 5) 24 1584 24 j_5_1584_24 j_5_1608_24
theorem j_5_1632_48 : span (Z 5) 48 1632 = true := @span_join (Z 5) 24 1632 24 j_5_1632_24 j_5_1656_24
theorem j_5_1680_48 : span (Z 5) 48 1680 = true := @span_join (Z 5) 24 1680 24 j_5_1680_24 j_5_1704_24
theorem j_5_1728_48 : span (Z 5) 48 1728 = true := @span_join (Z 5) 24 1728 24 j_5_1728_24 j_5_1752_24
theorem j_5_1776_48 : span (Z 5) 48 1776 = true := @span_join (Z 5) 24 1776 24 j_5_1776_24 j_5_1800_24
theorem j_5_1824_48 : span (Z 5) 48 1824 = true := @span_join (Z 5) 24 1824 24 j_5_1824_24 j_5_1848_24
theorem j_5_1872_48 : span (Z 5) 48 1872 = true := @span_join (Z 5) 24 1872 24 j_5_1872_24 j_5_1896_24
theorem j_5_1920_48 : span (Z 5) 48 1920 = true := @span_join (Z 5) 24 1920 24 j_5_1920_24 j_5_1944_24
theorem j_5_1968_48 : span (Z 5) 48 1968 = true := @span_join (Z 5) 24 1968 24 j_5_1968_24 j_5_1992_24
theorem j_5_2016_48 : span (Z 5) 48 2016 = true := @span_join (Z 5) 24 2016 24 j_5_2016_24 j_5_2040_24
theorem j_5_2064_48 : span (Z 5) 48 2064 = true := @span_join (Z 5) 24 2064 24 j_5_2064_24 j_5_2088_24
theorem j_5_2112_48 : span (Z 5) 48 2112 = true := @span_join (Z 5) 24 2112 24 j_5_2112_24 j_5_2136_24
theorem j_5_2160_48 : span (Z 5) 48 2160 = true := @span_join (Z 5) 24 2160 24 j_5_2160_24 j_5_2184_24
theorem j_5_2208_48 : span (Z 5) 48 2208 = true := @span_join (Z 5) 24 2208 24 j_5_2208_24 j_5_2232_24
theorem j_5_2256_48 : span (Z 5) 48 2256 = true := @span_join (Z 5) 24 2256 24 j_5_2256_24 j_5_2280_24
theorem j_5_2304_48 : span (Z 5) 48 2304 = true := @span_join (Z 5) 24 2304 24 j_5_2304_24 j_5_2328_24
theorem j_5_2352_48 : span (Z 5) 48 2352 = true := @span_join (Z 5) 24 2352 24 j_5_2352_24 j_5_2376_24
theorem j_5_2400_48 : span (Z 5) 48 2400 = true := @span_join (Z 5) 24 2400 24 j_5_2400_24 j_5_2424_24
theorem j_5_2448_30 : span (Z 5) 30 2448 = true := @span_join (Z 5) 24 2448 6 j_5_2448_24 h_5_2472_6
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_96 : span (Z 5) 96 768 = true := @span_join (Z 5) 48 768 48 j_5_768_48 j_5_816_48
theorem j_5_864_96 : span (Z 5) 96 864 = true := @span_join (Z 5) 48 864 48 j_5_864_48 j_5_912_48
theorem j_5_960_96 : span (Z 5) 96 960 = true := @span_join (Z 5) 48 960 48 j_5_960_48 j_5_1008_48
theorem j_5_1056_96 : span (Z 5) 96 1056 = true := @span_join (Z 5) 48 1056 48 j_5_1056_48 j_5_1104_48
theorem j_5_1152_96 : span (Z 5) 96 1152 = true := @span_join (Z 5) 48 1152 48 j_5_1152_48 j_5_1200_48
theorem j_5_1248_96 : span (Z 5) 96 1248 = true := @span_join (Z 5) 48 1248 48 j_5_1248_48 j_5_1296_48
theorem j_5_1344_96 : span (Z 5) 96 1344 = true := @span_join (Z 5) 48 1344 48 j_5_1344_48 j_5_1392_48
theorem j_5_1440_96 : span (Z 5) 96 1440 = true := @span_join (Z 5) 48 1440 48 j_5_1440_48 j_5_1488_48
theorem j_5_1536_96 : span (Z 5) 96 1536 = true := @span_join (Z 5) 48 1536 48 j_5_1536_48 j_5_1584_48
theorem j_5_1632_96 : span (Z 5) 96 1632 = true := @span_join (Z 5) 48 1632 48 j_5_1632_48 j_5_1680_48
theorem j_5_1728_96 : span (Z 5) 96 1728 = true := @span_join (Z 5) 48 1728 48 j_5_1728_48 j_5_1776_48
theorem j_5_1824_96 : span (Z 5) 96 1824 = true := @span_join (Z 5) 48 1824 48 j_5_1824_48 j_5_1872_48
theorem j_5_1920_96 : span (Z 5) 96 1920 = true := @span_join (Z 5) 48 1920 48 j_5_1920_48 j_5_1968_48
theorem j_5_2016_96 : span (Z 5) 96 2016 = true := @span_join (Z 5) 48 2016 48 j_5_2016_48 j_5_2064_48
theorem j_5_2112_96 : span (Z 5) 96 2112 = true := @span_join (Z 5) 48 2112 48 j_5_2112_48 j_5_2160_48
theorem j_5_2208_96 : span (Z 5) 96 2208 = true := @span_join (Z 5) 48 2208 48 j_5_2208_48 j_5_2256_48
theorem j_5_2304_96 : span (Z 5) 96 2304 = true := @span_join (Z 5) 48 2304 48 j_5_2304_48 j_5_2352_48
theorem j_5_2400_78 : span (Z 5) 78 2400 = true := @span_join (Z 5) 48 2400 30 j_5_2400_48 j_5_2448_30
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_1152_192 : span (Z 5) 192 1152 = true := @span_join (Z 5) 96 1152 96 j_5_1152_96 j_5_1248_96
theorem j_5_1344_192 : span (Z 5) 192 1344 = true := @span_join (Z 5) 96 1344 96 j_5_1344_96 j_5_1440_96
theorem j_5_1536_192 : span (Z 5) 192 1536 = true := @span_join (Z 5) 96 1536 96 j_5_1536_96 j_5_1632_96
theorem j_5_1728_192 : span (Z 5) 192 1728 = true := @span_join (Z 5) 96 1728 96 j_5_1728_96 j_5_1824_96
theorem j_5_1920_192 : span (Z 5) 192 1920 = true := @span_join (Z 5) 96 1920 96 j_5_1920_96 j_5_2016_96
theorem j_5_2112_192 : span (Z 5) 192 2112 = true := @span_join (Z 5) 96 2112 96 j_5_2112_96 j_5_2208_96
theorem j_5_2304_174 : span (Z 5) 174 2304 = true := @span_join (Z 5) 96 2304 78 j_5_2304_96 j_5_2400_78
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_1152_384 : span (Z 5) 384 1152 = true := @span_join (Z 5) 192 1152 192 j_5_1152_192 j_5_1344_192
theorem j_5_1536_384 : span (Z 5) 384 1536 = true := @span_join (Z 5) 192 1536 192 j_5_1536_192 j_5_1728_192
theorem j_5_1920_384 : span (Z 5) 384 1920 = true := @span_join (Z 5) 192 1920 192 j_5_1920_192 j_5_2112_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_768 : span (Z 5) 768 768 = true := @span_join (Z 5) 384 768 384 j_5_768_384 j_5_1152_384
theorem j_5_1536_768 : span (Z 5) 768 1536 = true := @span_join (Z 5) 384 1536 384 j_5_1536_384 j_5_1920_384
theorem j_5_0_1536 : span (Z 5) 1536 0 = true := @span_join (Z 5) 768 0 768 j_5_0_768 j_5_768_768
theorem j_5_1536_942 : span (Z 5) 942 1536 = true := @span_join (Z 5) 768 1536 174 j_5_1536_768 j_5_2304_174
theorem j_5_0_2478 : span (Z 5) 2478 0 = true := @span_join (Z 5) 1536 0 942 j_5_0_1536 j_5_1536_942
theorem z_5 : span (Z 5) 2478 0 = true := j_5_0_2478
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_216_12 : span (Z 6) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_228_12 : span (Z 6) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_12 : span (Z 6) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_252_12 : span (Z 6) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_264_12 : span (Z 6) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_276_12 : span (Z 6) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_12 : span (Z 6) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_300_12 : span (Z 6) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_312_12 : span (Z 6) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_324_12 : span (Z 6) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_12 : span (Z 6) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_348_12 : span (Z 6) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_360_12 : span (Z 6) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_372_12 : span (Z 6) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_12 : span (Z 6) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_396_12 : span (Z 6) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_408_12 : span (Z 6) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_420_12 : span (Z 6) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_12 : span (Z 6) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_444_12 : span (Z 6) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_456_12 : span (Z 6) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_468_12 : span (Z 6) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_12 : span (Z 6) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_492_12 : span (Z 6) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_504_12 : span (Z 6) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_516_12 : span (Z 6) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_12 : span (Z 6) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_540_12 : span (Z 6) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_552_12 : span (Z 6) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_564_12 : span (Z 6) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_12 : span (Z 6) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_588_12 : span (Z 6) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_600_12 : span (Z 6) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_612_12 : span (Z 6) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_12 : span (Z 6) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_636_12 : span (Z 6) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_648_12 : span (Z 6) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_660_12 : span (Z 6) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_12 : span (Z 6) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_684_12 : span (Z 6) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_696_12 : span (Z 6) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_708_12 : span (Z 6) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_12 : span (Z 6) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_732_12 : span (Z 6) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_744_12 : span (Z 6) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_756_12 : span (Z 6) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_12 : span (Z 6) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_780_12 : span (Z 6) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_792_12 : span (Z 6) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_804_12 : span (Z 6) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_12 : span (Z 6) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_828_12 : span (Z 6) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_840_12 : span (Z 6) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_852_12 : span (Z 6) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_12 : span (Z 6) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_876_12 : span (Z 6) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_888_12 : span (Z 6) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_900_12 : span (Z 6) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_12 : span (Z 6) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_924_12 : span (Z 6) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_936_12 : span (Z 6) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_948_12 : span (Z 6) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_12 : span (Z 6) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_972_12 : span (Z 6) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_984_12 : span (Z 6) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_996_12 : span (Z 6) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_12 : span (Z 6) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1020_12 : span (Z 6) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1032_12 : span (Z 6) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1044_12 : span (Z 6) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_12 : span (Z 6) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1068_12 : span (Z 6) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1080_12 : span (Z 6) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1092_12 : span (Z 6) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_12 : span (Z 6) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1116_12 : span (Z 6) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1128_12 : span (Z 6) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1140_12 : span (Z 6) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_12 : span (Z 6) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1164_12 : span (Z 6) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1176_12 : span (Z 6) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1188_12 : span (Z 6) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1200_12 : span (Z 6) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1212_12 : span (Z 6) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1656_12 : span (Z 6) 12 1656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1668_12 : span (Z 6) 12 1668 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1680_12 : span (Z 6) 12 1680 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1692_12 : span (Z 6) 12 1692 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1704_12 : span (Z 6) 12 1704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1716_12 : span (Z 6) 12 1716 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1728_12 : span (Z 6) 12 1728 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1740_12 : span (Z 6) 12 1740 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1752_12 : span (Z 6) 12 1752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1764_12 : span (Z 6) 12 1764 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1776_12 : span (Z 6) 12 1776 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1788_12 : span (Z 6) 12 1788 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1800_12 : span (Z 6) 12 1800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1812_12 : span (Z 6) 12 1812 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1824_12 : span (Z 6) 12 1824 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1836_12 : span (Z 6) 12 1836 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1848_12 : span (Z 6) 12 1848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1860_12 : span (Z 6) 12 1860 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1872_12 : span (Z 6) 12 1872 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1884_12 : span (Z 6) 12 1884 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1896_12 : span (Z 6) 12 1896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1908_12 : span (Z 6) 12 1908 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1920_12 : span (Z 6) 12 1920 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1932_12 : span (Z 6) 12 1932 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1944_12 : span (Z 6) 12 1944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1956_12 : span (Z 6) 12 1956 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1968_12 : span (Z 6) 12 1968 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1980_12 : span (Z 6) 12 1980 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1992_12 : span (Z 6) 12 1992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2004_12 : span (Z 6) 12 2004 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2016_12 : span (Z 6) 12 2016 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2028_12 : span (Z 6) 12 2028 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2040_12 : span (Z 6) 12 2040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2052_12 : span (Z 6) 12 2052 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2064_12 : span (Z 6) 12 2064 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2076_12 : span (Z 6) 12 2076 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2088_12 : span (Z 6) 12 2088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2100_12 : span (Z 6) 12 2100 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2112_12 : span (Z 6) 12 2112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2124_12 : span (Z 6) 12 2124 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2136_12 : span (Z 6) 12 2136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2148_12 : span (Z 6) 12 2148 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2160_12 : span (Z 6) 12 2160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2172_12 : span (Z 6) 12 2172 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2184_12 : span (Z 6) 12 2184 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2196_12 : span (Z 6) 12 2196 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2208_12 : span (Z 6) 12 2208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2220_12 : span (Z 6) 12 2220 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2232_12 : span (Z 6) 12 2232 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2244_12 : span (Z 6) 12 2244 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2256_12 : span (Z 6) 12 2256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2268_12 : span (Z 6) 12 2268 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2280_12 : span (Z 6) 12 2280 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2292_12 : span (Z 6) 12 2292 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2304_12 : span (Z 6) 12 2304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2316_12 : span (Z 6) 12 2316 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2328_12 : span (Z 6) 12 2328 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2340_12 : span (Z 6) 12 2340 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2352_12 : span (Z 6) 12 2352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2364_12 : span (Z 6) 12 2364 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2376_12 : span (Z 6) 12 2376 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2388_12 : span (Z 6) 12 2388 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2400_12 : span (Z 6) 12 2400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2412_12 : span (Z 6) 12 2412 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2424_12 : span (Z 6) 12 2424 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2436_12 : span (Z 6) 12 2436 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2448_12 : span (Z 6) 12 2448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2460_12 : span (Z 6) 12 2460 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2472_12 : span (Z 6) 12 2472 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2484_12 : span (Z 6) 12 2484 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2496_12 : span (Z 6) 12 2496 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2508_12 : span (Z 6) 12 2508 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2520_12 : span (Z 6) 12 2520 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2532_12 : span (Z 6) 12 2532 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2544_12 : span (Z 6) 12 2544 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2556_12 : span (Z 6) 12 2556 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2568_12 : span (Z 6) 12 2568 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2580_12 : span (Z 6) 12 2580 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2592_12 : span (Z 6) 12 2592 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2604_12 : span (Z 6) 12 2604 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2616_12 : span (Z 6) 12 2616 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2628_12 : span (Z 6) 12 2628 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2640_12 : span (Z 6) 12 2640 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2652_12 : span (Z 6) 12 2652 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2664_12 : span (Z 6) 12 2664 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2676_12 : span (Z 6) 12 2676 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2688_12 : span (Z 6) 12 2688 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2700_12 : span (Z 6) 12 2700 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2712_12 : span (Z 6) 12 2712 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2724_12 : span (Z 6) 12 2724 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2736_12 : span (Z 6) 12 2736 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2748_12 : span (Z 6) 12 2748 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2760_12 : span (Z 6) 12 2760 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2772_12 : span (Z 6) 12 2772 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2784_12 : span (Z 6) 12 2784 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2796_12 : span (Z 6) 12 2796 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2808_12 : span (Z 6) 12 2808 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2820_12 : span (Z 6) 12 2820 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2832_12 : span (Z 6) 12 2832 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2844_12 : span (Z 6) 12 2844 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2856_12 : span (Z 6) 12 2856 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2868_12 : span (Z 6) 12 2868 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2880_12 : span (Z 6) 12 2880 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2892_12 : span (Z 6) 12 2892 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2904_12 : span (Z 6) 12 2904 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2916_12 : span (Z 6) 12 2916 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2928_12 : span (Z 6) 12 2928 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2940_12 : span (Z 6) 12 2940 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2952_12 : span (Z 6) 12 2952 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2964_12 : span (Z 6) 12 2964 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2976_12 : span (Z 6) 12 2976 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2988_12 : span (Z 6) 12 2988 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3000_12 : span (Z 6) 12 3000 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3012_12 : span (Z 6) 12 3012 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3024_12 : span (Z 6) 12 3024 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3036_12 : span (Z 6) 12 3036 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3048_12 : span (Z 6) 12 3048 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3060_12 : span (Z 6) 12 3060 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3072_12 : span (Z 6) 12 3072 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3084_12 : span (Z 6) 12 3084 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3096_12 : span (Z 6) 12 3096 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3108_12 : span (Z 6) 12 3108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3120_12 : span (Z 6) 12 3120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3132_12 : span (Z 6) 12 3132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3144_12 : span (Z 6) 12 3144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3156_12 : span (Z 6) 12 3156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3168_12 : span (Z 6) 12 3168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3180_12 : span (Z 6) 12 3180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3192_12 : span (Z 6) 12 3192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3204_12 : span (Z 6) 12 3204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3216_12 : span (Z 6) 12 3216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3228_12 : span (Z 6) 12 3228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3240_12 : span (Z 6) 12 3240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3252_12 : span (Z 6) 12 3252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3264_12 : span (Z 6) 12 3264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3276_12 : span (Z 6) 12 3276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3288_12 : span (Z 6) 12 3288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3300_12 : span (Z 6) 12 3300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3312_12 : span (Z 6) 12 3312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3324_12 : span (Z 6) 12 3324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3336_12 : span (Z 6) 12 3336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3348_12 : span (Z 6) 12 3348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3360_12 : span (Z 6) 12 3360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3372_12 : span (Z 6) 12 3372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3384_12 : span (Z 6) 12 3384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3396_12 : span (Z 6) 12 3396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3408_12 : span (Z 6) 12 3408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3420_12 : span (Z 6) 12 3420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3432_12 : span (Z 6) 12 3432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3444_12 : span (Z 6) 12 3444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3456_12 : span (Z 6) 12 3456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_3468_1 : span (Z 6) 1 3468 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_24 : span (Z 6) 24 216 = true := @span_join (Z 6) 12 216 12 h_6_216_12 h_6_228_12
theorem j_6_240_24 : span (Z 6) 24 240 = true := @span_join (Z 6) 12 240 12 h_6_240_12 h_6_252_12
theorem j_6_264_24 : span (Z 6) 24 264 = true := @span_join (Z 6) 12 264 12 h_6_264_12 h_6_276_12
theorem j_6_288_24 : span (Z 6) 24 288 = true := @span_join (Z 6) 12 288 12 h_6_288_12 h_6_300_12
theorem j_6_312_24 : span (Z 6) 24 312 = true := @span_join (Z 6) 12 312 12 h_6_312_12 h_6_324_12
theorem j_6_336_24 : span (Z 6) 24 336 = true := @span_join (Z 6) 12 336 12 h_6_336_12 h_6_348_12
theorem j_6_360_24 : span (Z 6) 24 360 = true := @span_join (Z 6) 12 360 12 h_6_360_12 h_6_372_12
theorem j_6_384_24 : span (Z 6) 24 384 = true := @span_join (Z 6) 12 384 12 h_6_384_12 h_6_396_12
theorem j_6_408_24 : span (Z 6) 24 408 = true := @span_join (Z 6) 12 408 12 h_6_408_12 h_6_420_12
theorem j_6_432_24 : span (Z 6) 24 432 = true := @span_join (Z 6) 12 432 12 h_6_432_12 h_6_444_12
theorem j_6_456_24 : span (Z 6) 24 456 = true := @span_join (Z 6) 12 456 12 h_6_456_12 h_6_468_12
theorem j_6_480_24 : span (Z 6) 24 480 = true := @span_join (Z 6) 12 480 12 h_6_480_12 h_6_492_12
theorem j_6_504_24 : span (Z 6) 24 504 = true := @span_join (Z 6) 12 504 12 h_6_504_12 h_6_516_12
theorem j_6_528_24 : span (Z 6) 24 528 = true := @span_join (Z 6) 12 528 12 h_6_528_12 h_6_540_12
theorem j_6_552_24 : span (Z 6) 24 552 = true := @span_join (Z 6) 12 552 12 h_6_552_12 h_6_564_12
theorem j_6_576_24 : span (Z 6) 24 576 = true := @span_join (Z 6) 12 576 12 h_6_576_12 h_6_588_12
theorem j_6_600_24 : span (Z 6) 24 600 = true := @span_join (Z 6) 12 600 12 h_6_600_12 h_6_612_12
theorem j_6_624_24 : span (Z 6) 24 624 = true := @span_join (Z 6) 12 624 12 h_6_624_12 h_6_636_12
theorem j_6_648_24 : span (Z 6) 24 648 = true := @span_join (Z 6) 12 648 12 h_6_648_12 h_6_660_12
theorem j_6_672_24 : span (Z 6) 24 672 = true := @span_join (Z 6) 12 672 12 h_6_672_12 h_6_684_12
theorem j_6_696_24 : span (Z 6) 24 696 = true := @span_join (Z 6) 12 696 12 h_6_696_12 h_6_708_12
theorem j_6_720_24 : span (Z 6) 24 720 = true := @span_join (Z 6) 12 720 12 h_6_720_12 h_6_732_12
theorem j_6_744_24 : span (Z 6) 24 744 = true := @span_join (Z 6) 12 744 12 h_6_744_12 h_6_756_12
theorem j_6_768_24 : span (Z 6) 24 768 = true := @span_join (Z 6) 12 768 12 h_6_768_12 h_6_780_12
theorem j_6_792_24 : span (Z 6) 24 792 = true := @span_join (Z 6) 12 792 12 h_6_792_12 h_6_804_12
theorem j_6_816_24 : span (Z 6) 24 816 = true := @span_join (Z 6) 12 816 12 h_6_816_12 h_6_828_12
theorem j_6_840_24 : span (Z 6) 24 840 = true := @span_join (Z 6) 12 840 12 h_6_840_12 h_6_852_12
theorem j_6_864_24 : span (Z 6) 24 864 = true := @span_join (Z 6) 12 864 12 h_6_864_12 h_6_876_12
theorem j_6_888_24 : span (Z 6) 24 888 = true := @span_join (Z 6) 12 888 12 h_6_888_12 h_6_900_12
theorem j_6_912_24 : span (Z 6) 24 912 = true := @span_join (Z 6) 12 912 12 h_6_912_12 h_6_924_12
theorem j_6_936_24 : span (Z 6) 24 936 = true := @span_join (Z 6) 12 936 12 h_6_936_12 h_6_948_12
theorem j_6_960_24 : span (Z 6) 24 960 = true := @span_join (Z 6) 12 960 12 h_6_960_12 h_6_972_12
theorem j_6_984_24 : span (Z 6) 24 984 = true := @span_join (Z 6) 12 984 12 h_6_984_12 h_6_996_12
theorem j_6_1008_24 : span (Z 6) 24 1008 = true := @span_join (Z 6) 12 1008 12 h_6_1008_12 h_6_1020_12
theorem j_6_1032_24 : span (Z 6) 24 1032 = true := @span_join (Z 6) 12 1032 12 h_6_1032_12 h_6_1044_12
theorem j_6_1056_24 : span (Z 6) 24 1056 = true := @span_join (Z 6) 12 1056 12 h_6_1056_12 h_6_1068_12
theorem j_6_1080_24 : span (Z 6) 24 1080 = true := @span_join (Z 6) 12 1080 12 h_6_1080_12 h_6_1092_12
theorem j_6_1104_24 : span (Z 6) 24 1104 = true := @span_join (Z 6) 12 1104 12 h_6_1104_12 h_6_1116_12
theorem j_6_1128_24 : span (Z 6) 24 1128 = true := @span_join (Z 6) 12 1128 12 h_6_1128_12 h_6_1140_12
theorem j_6_1152_24 : span (Z 6) 24 1152 = true := @span_join (Z 6) 12 1152 12 h_6_1152_12 h_6_1164_12
theorem j_6_1176_24 : span (Z 6) 24 1176 = true := @span_join (Z 6) 12 1176 12 h_6_1176_12 h_6_1188_12
theorem j_6_1200_24 : span (Z 6) 24 1200 = true := @span_join (Z 6) 12 1200 12 h_6_1200_12 h_6_1212_12
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_1656_24 : span (Z 6) 24 1656 = true := @span_join (Z 6) 12 1656 12 h_6_1656_12 h_6_1668_12
theorem j_6_1680_24 : span (Z 6) 24 1680 = true := @span_join (Z 6) 12 1680 12 h_6_1680_12 h_6_1692_12
theorem j_6_1704_24 : span (Z 6) 24 1704 = true := @span_join (Z 6) 12 1704 12 h_6_1704_12 h_6_1716_12
theorem j_6_1728_24 : span (Z 6) 24 1728 = true := @span_join (Z 6) 12 1728 12 h_6_1728_12 h_6_1740_12
theorem j_6_1752_24 : span (Z 6) 24 1752 = true := @span_join (Z 6) 12 1752 12 h_6_1752_12 h_6_1764_12
theorem j_6_1776_24 : span (Z 6) 24 1776 = true := @span_join (Z 6) 12 1776 12 h_6_1776_12 h_6_1788_12
theorem j_6_1800_24 : span (Z 6) 24 1800 = true := @span_join (Z 6) 12 1800 12 h_6_1800_12 h_6_1812_12
theorem j_6_1824_24 : span (Z 6) 24 1824 = true := @span_join (Z 6) 12 1824 12 h_6_1824_12 h_6_1836_12
theorem j_6_1848_24 : span (Z 6) 24 1848 = true := @span_join (Z 6) 12 1848 12 h_6_1848_12 h_6_1860_12
theorem j_6_1872_24 : span (Z 6) 24 1872 = true := @span_join (Z 6) 12 1872 12 h_6_1872_12 h_6_1884_12
theorem j_6_1896_24 : span (Z 6) 24 1896 = true := @span_join (Z 6) 12 1896 12 h_6_1896_12 h_6_1908_12
theorem j_6_1920_24 : span (Z 6) 24 1920 = true := @span_join (Z 6) 12 1920 12 h_6_1920_12 h_6_1932_12
theorem j_6_1944_24 : span (Z 6) 24 1944 = true := @span_join (Z 6) 12 1944 12 h_6_1944_12 h_6_1956_12
theorem j_6_1968_24 : span (Z 6) 24 1968 = true := @span_join (Z 6) 12 1968 12 h_6_1968_12 h_6_1980_12
theorem j_6_1992_24 : span (Z 6) 24 1992 = true := @span_join (Z 6) 12 1992 12 h_6_1992_12 h_6_2004_12
theorem j_6_2016_24 : span (Z 6) 24 2016 = true := @span_join (Z 6) 12 2016 12 h_6_2016_12 h_6_2028_12
theorem j_6_2040_24 : span (Z 6) 24 2040 = true := @span_join (Z 6) 12 2040 12 h_6_2040_12 h_6_2052_12
theorem j_6_2064_24 : span (Z 6) 24 2064 = true := @span_join (Z 6) 12 2064 12 h_6_2064_12 h_6_2076_12
theorem j_6_2088_24 : span (Z 6) 24 2088 = true := @span_join (Z 6) 12 2088 12 h_6_2088_12 h_6_2100_12
theorem j_6_2112_24 : span (Z 6) 24 2112 = true := @span_join (Z 6) 12 2112 12 h_6_2112_12 h_6_2124_12
theorem j_6_2136_24 : span (Z 6) 24 2136 = true := @span_join (Z 6) 12 2136 12 h_6_2136_12 h_6_2148_12
theorem j_6_2160_24 : span (Z 6) 24 2160 = true := @span_join (Z 6) 12 2160 12 h_6_2160_12 h_6_2172_12
theorem j_6_2184_24 : span (Z 6) 24 2184 = true := @span_join (Z 6) 12 2184 12 h_6_2184_12 h_6_2196_12
theorem j_6_2208_24 : span (Z 6) 24 2208 = true := @span_join (Z 6) 12 2208 12 h_6_2208_12 h_6_2220_12
theorem j_6_2232_24 : span (Z 6) 24 2232 = true := @span_join (Z 6) 12 2232 12 h_6_2232_12 h_6_2244_12
theorem j_6_2256_24 : span (Z 6) 24 2256 = true := @span_join (Z 6) 12 2256 12 h_6_2256_12 h_6_2268_12
theorem j_6_2280_24 : span (Z 6) 24 2280 = true := @span_join (Z 6) 12 2280 12 h_6_2280_12 h_6_2292_12
theorem j_6_2304_24 : span (Z 6) 24 2304 = true := @span_join (Z 6) 12 2304 12 h_6_2304_12 h_6_2316_12
theorem j_6_2328_24 : span (Z 6) 24 2328 = true := @span_join (Z 6) 12 2328 12 h_6_2328_12 h_6_2340_12
theorem j_6_2352_24 : span (Z 6) 24 2352 = true := @span_join (Z 6) 12 2352 12 h_6_2352_12 h_6_2364_12
theorem j_6_2376_24 : span (Z 6) 24 2376 = true := @span_join (Z 6) 12 2376 12 h_6_2376_12 h_6_2388_12
theorem j_6_2400_24 : span (Z 6) 24 2400 = true := @span_join (Z 6) 12 2400 12 h_6_2400_12 h_6_2412_12
theorem j_6_2424_24 : span (Z 6) 24 2424 = true := @span_join (Z 6) 12 2424 12 h_6_2424_12 h_6_2436_12
theorem j_6_2448_24 : span (Z 6) 24 2448 = true := @span_join (Z 6) 12 2448 12 h_6_2448_12 h_6_2460_12
theorem j_6_2472_24 : span (Z 6) 24 2472 = true := @span_join (Z 6) 12 2472 12 h_6_2472_12 h_6_2484_12
theorem j_6_2496_24 : span (Z 6) 24 2496 = true := @span_join (Z 6) 12 2496 12 h_6_2496_12 h_6_2508_12
theorem j_6_2520_24 : span (Z 6) 24 2520 = true := @span_join (Z 6) 12 2520 12 h_6_2520_12 h_6_2532_12
theorem j_6_2544_24 : span (Z 6) 24 2544 = true := @span_join (Z 6) 12 2544 12 h_6_2544_12 h_6_2556_12
theorem j_6_2568_24 : span (Z 6) 24 2568 = true := @span_join (Z 6) 12 2568 12 h_6_2568_12 h_6_2580_12
theorem j_6_2592_24 : span (Z 6) 24 2592 = true := @span_join (Z 6) 12 2592 12 h_6_2592_12 h_6_2604_12
theorem j_6_2616_24 : span (Z 6) 24 2616 = true := @span_join (Z 6) 12 2616 12 h_6_2616_12 h_6_2628_12
theorem j_6_2640_24 : span (Z 6) 24 2640 = true := @span_join (Z 6) 12 2640 12 h_6_2640_12 h_6_2652_12
theorem j_6_2664_24 : span (Z 6) 24 2664 = true := @span_join (Z 6) 12 2664 12 h_6_2664_12 h_6_2676_12
theorem j_6_2688_24 : span (Z 6) 24 2688 = true := @span_join (Z 6) 12 2688 12 h_6_2688_12 h_6_2700_12
theorem j_6_2712_24 : span (Z 6) 24 2712 = true := @span_join (Z 6) 12 2712 12 h_6_2712_12 h_6_2724_12
theorem j_6_2736_24 : span (Z 6) 24 2736 = true := @span_join (Z 6) 12 2736 12 h_6_2736_12 h_6_2748_12
theorem j_6_2760_24 : span (Z 6) 24 2760 = true := @span_join (Z 6) 12 2760 12 h_6_2760_12 h_6_2772_12
theorem j_6_2784_24 : span (Z 6) 24 2784 = true := @span_join (Z 6) 12 2784 12 h_6_2784_12 h_6_2796_12
theorem j_6_2808_24 : span (Z 6) 24 2808 = true := @span_join (Z 6) 12 2808 12 h_6_2808_12 h_6_2820_12
theorem j_6_2832_24 : span (Z 6) 24 2832 = true := @span_join (Z 6) 12 2832 12 h_6_2832_12 h_6_2844_12
theorem j_6_2856_24 : span (Z 6) 24 2856 = true := @span_join (Z 6) 12 2856 12 h_6_2856_12 h_6_2868_12
theorem j_6_2880_24 : span (Z 6) 24 2880 = true := @span_join (Z 6) 12 2880 12 h_6_2880_12 h_6_2892_12
theorem j_6_2904_24 : span (Z 6) 24 2904 = true := @span_join (Z 6) 12 2904 12 h_6_2904_12 h_6_2916_12
theorem j_6_2928_24 : span (Z 6) 24 2928 = true := @span_join (Z 6) 12 2928 12 h_6_2928_12 h_6_2940_12
theorem j_6_2952_24 : span (Z 6) 24 2952 = true := @span_join (Z 6) 12 2952 12 h_6_2952_12 h_6_2964_12
theorem j_6_2976_24 : span (Z 6) 24 2976 = true := @span_join (Z 6) 12 2976 12 h_6_2976_12 h_6_2988_12
theorem j_6_3000_24 : span (Z 6) 24 3000 = true := @span_join (Z 6) 12 3000 12 h_6_3000_12 h_6_3012_12
theorem j_6_3024_24 : span (Z 6) 24 3024 = true := @span_join (Z 6) 12 3024 12 h_6_3024_12 h_6_3036_12
theorem j_6_3048_24 : span (Z 6) 24 3048 = true := @span_join (Z 6) 12 3048 12 h_6_3048_12 h_6_3060_12
theorem j_6_3072_24 : span (Z 6) 24 3072 = true := @span_join (Z 6) 12 3072 12 h_6_3072_12 h_6_3084_12
theorem j_6_3096_24 : span (Z 6) 24 3096 = true := @span_join (Z 6) 12 3096 12 h_6_3096_12 h_6_3108_12
theorem j_6_3120_24 : span (Z 6) 24 3120 = true := @span_join (Z 6) 12 3120 12 h_6_3120_12 h_6_3132_12
theorem j_6_3144_24 : span (Z 6) 24 3144 = true := @span_join (Z 6) 12 3144 12 h_6_3144_12 h_6_3156_12
theorem j_6_3168_24 : span (Z 6) 24 3168 = true := @span_join (Z 6) 12 3168 12 h_6_3168_12 h_6_3180_12
theorem j_6_3192_24 : span (Z 6) 24 3192 = true := @span_join (Z 6) 12 3192 12 h_6_3192_12 h_6_3204_12
theorem j_6_3216_24 : span (Z 6) 24 3216 = true := @span_join (Z 6) 12 3216 12 h_6_3216_12 h_6_3228_12
theorem j_6_3240_24 : span (Z 6) 24 3240 = true := @span_join (Z 6) 12 3240 12 h_6_3240_12 h_6_3252_12
theorem j_6_3264_24 : span (Z 6) 24 3264 = true := @span_join (Z 6) 12 3264 12 h_6_3264_12 h_6_3276_12
theorem j_6_3288_24 : span (Z 6) 24 3288 = true := @span_join (Z 6) 12 3288 12 h_6_3288_12 h_6_3300_12
theorem j_6_3312_24 : span (Z 6) 24 3312 = true := @span_join (Z 6) 12 3312 12 h_6_3312_12 h_6_3324_12
theorem j_6_3336_24 : span (Z 6) 24 3336 = true := @span_join (Z 6) 12 3336 12 h_6_3336_12 h_6_3348_12
theorem j_6_3360_24 : span (Z 6) 24 3360 = true := @span_join (Z 6) 12 3360 12 h_6_3360_12 h_6_3372_12
theorem j_6_3384_24 : span (Z 6) 24 3384 = true := @span_join (Z 6) 12 3384 12 h_6_3384_12 h_6_3396_12
theorem j_6_3408_24 : span (Z 6) 24 3408 = true := @span_join (Z 6) 12 3408 12 h_6_3408_12 h_6_3420_12
theorem j_6_3432_24 : span (Z 6) 24 3432 = true := @span_join (Z 6) 12 3432 12 h_6_3432_12 h_6_3444_12
theorem j_6_3456_13 : span (Z 6) 13 3456 = true := @span_join (Z 6) 12 3456 1 h_6_3456_12 h_6_3468_1
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_48 : span (Z 6) 48 384 = true := @span_join (Z 6) 24 384 24 j_6_384_24 j_6_408_24
theorem j_6_432_48 : span (Z 6) 48 432 = true := @span_join (Z 6) 24 432 24 j_6_432_24 j_6_456_24
theorem j_6_480_48 : span (Z 6) 48 480 = true := @span_join (Z 6) 24 480 24 j_6_480_24 j_6_504_24
theorem j_6_528_48 : span (Z 6) 48 528 = true := @span_join (Z 6) 24 528 24 j_6_528_24 j_6_552_24
theorem j_6_576_48 : span (Z 6) 48 576 = true := @span_join (Z 6) 24 576 24 j_6_576_24 j_6_600_24
theorem j_6_624_48 : span (Z 6) 48 624 = true := @span_join (Z 6) 24 624 24 j_6_624_24 j_6_648_24
theorem j_6_672_48 : span (Z 6) 48 672 = true := @span_join (Z 6) 24 672 24 j_6_672_24 j_6_696_24
theorem j_6_720_48 : span (Z 6) 48 720 = true := @span_join (Z 6) 24 720 24 j_6_720_24 j_6_744_24
theorem j_6_768_48 : span (Z 6) 48 768 = true := @span_join (Z 6) 24 768 24 j_6_768_24 j_6_792_24
theorem j_6_816_48 : span (Z 6) 48 816 = true := @span_join (Z 6) 24 816 24 j_6_816_24 j_6_840_24
theorem j_6_864_48 : span (Z 6) 48 864 = true := @span_join (Z 6) 24 864 24 j_6_864_24 j_6_888_24
theorem j_6_912_48 : span (Z 6) 48 912 = true := @span_join (Z 6) 24 912 24 j_6_912_24 j_6_936_24
theorem j_6_960_48 : span (Z 6) 48 960 = true := @span_join (Z 6) 24 960 24 j_6_960_24 j_6_984_24
theorem j_6_1008_48 : span (Z 6) 48 1008 = true := @span_join (Z 6) 24 1008 24 j_6_1008_24 j_6_1032_24
theorem j_6_1056_48 : span (Z 6) 48 1056 = true := @span_join (Z 6) 24 1056 24 j_6_1056_24 j_6_1080_24
theorem j_6_1104_48 : span (Z 6) 48 1104 = true := @span_join (Z 6) 24 1104 24 j_6_1104_24 j_6_1128_24
theorem j_6_1152_48 : span (Z 6) 48 1152 = true := @span_join (Z 6) 24 1152 24 j_6_1152_24 j_6_1176_24
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_1632_48 : span (Z 6) 48 1632 = true := @span_join (Z 6) 24 1632 24 j_6_1632_24 j_6_1656_24
theorem j_6_1680_48 : span (Z 6) 48 1680 = true := @span_join (Z 6) 24 1680 24 j_6_1680_24 j_6_1704_24
theorem j_6_1728_48 : span (Z 6) 48 1728 = true := @span_join (Z 6) 24 1728 24 j_6_1728_24 j_6_1752_24
theorem j_6_1776_48 : span (Z 6) 48 1776 = true := @span_join (Z 6) 24 1776 24 j_6_1776_24 j_6_1800_24
theorem j_6_1824_48 : span (Z 6) 48 1824 = true := @span_join (Z 6) 24 1824 24 j_6_1824_24 j_6_1848_24
theorem j_6_1872_48 : span (Z 6) 48 1872 = true := @span_join (Z 6) 24 1872 24 j_6_1872_24 j_6_1896_24
theorem j_6_1920_48 : span (Z 6) 48 1920 = true := @span_join (Z 6) 24 1920 24 j_6_1920_24 j_6_1944_24
theorem j_6_1968_48 : span (Z 6) 48 1968 = true := @span_join (Z 6) 24 1968 24 j_6_1968_24 j_6_1992_24
theorem j_6_2016_48 : span (Z 6) 48 2016 = true := @span_join (Z 6) 24 2016 24 j_6_2016_24 j_6_2040_24
theorem j_6_2064_48 : span (Z 6) 48 2064 = true := @span_join (Z 6) 24 2064 24 j_6_2064_24 j_6_2088_24
theorem j_6_2112_48 : span (Z 6) 48 2112 = true := @span_join (Z 6) 24 2112 24 j_6_2112_24 j_6_2136_24
theorem j_6_2160_48 : span (Z 6) 48 2160 = true := @span_join (Z 6) 24 2160 24 j_6_2160_24 j_6_2184_24
theorem j_6_2208_48 : span (Z 6) 48 2208 = true := @span_join (Z 6) 24 2208 24 j_6_2208_24 j_6_2232_24
theorem j_6_2256_48 : span (Z 6) 48 2256 = true := @span_join (Z 6) 24 2256 24 j_6_2256_24 j_6_2280_24
theorem j_6_2304_48 : span (Z 6) 48 2304 = true := @span_join (Z 6) 24 2304 24 j_6_2304_24 j_6_2328_24
theorem j_6_2352_48 : span (Z 6) 48 2352 = true := @span_join (Z 6) 24 2352 24 j_6_2352_24 j_6_2376_24
theorem j_6_2400_48 : span (Z 6) 48 2400 = true := @span_join (Z 6) 24 2400 24 j_6_2400_24 j_6_2424_24
theorem j_6_2448_48 : span (Z 6) 48 2448 = true := @span_join (Z 6) 24 2448 24 j_6_2448_24 j_6_2472_24
theorem j_6_2496_48 : span (Z 6) 48 2496 = true := @span_join (Z 6) 24 2496 24 j_6_2496_24 j_6_2520_24
theorem j_6_2544_48 : span (Z 6) 48 2544 = true := @span_join (Z 6) 24 2544 24 j_6_2544_24 j_6_2568_24
theorem j_6_2592_48 : span (Z 6) 48 2592 = true := @span_join (Z 6) 24 2592 24 j_6_2592_24 j_6_2616_24
theorem j_6_2640_48 : span (Z 6) 48 2640 = true := @span_join (Z 6) 24 2640 24 j_6_2640_24 j_6_2664_24
theorem j_6_2688_48 : span (Z 6) 48 2688 = true := @span_join (Z 6) 24 2688 24 j_6_2688_24 j_6_2712_24
theorem j_6_2736_48 : span (Z 6) 48 2736 = true := @span_join (Z 6) 24 2736 24 j_6_2736_24 j_6_2760_24
theorem j_6_2784_48 : span (Z 6) 48 2784 = true := @span_join (Z 6) 24 2784 24 j_6_2784_24 j_6_2808_24
theorem j_6_2832_48 : span (Z 6) 48 2832 = true := @span_join (Z 6) 24 2832 24 j_6_2832_24 j_6_2856_24
theorem j_6_2880_48 : span (Z 6) 48 2880 = true := @span_join (Z 6) 24 2880 24 j_6_2880_24 j_6_2904_24
theorem j_6_2928_48 : span (Z 6) 48 2928 = true := @span_join (Z 6) 24 2928 24 j_6_2928_24 j_6_2952_24
theorem j_6_2976_48 : span (Z 6) 48 2976 = true := @span_join (Z 6) 24 2976 24 j_6_2976_24 j_6_3000_24
theorem j_6_3024_48 : span (Z 6) 48 3024 = true := @span_join (Z 6) 24 3024 24 j_6_3024_24 j_6_3048_24
theorem j_6_3072_48 : span (Z 6) 48 3072 = true := @span_join (Z 6) 24 3072 24 j_6_3072_24 j_6_3096_24
theorem j_6_3120_48 : span (Z 6) 48 3120 = true := @span_join (Z 6) 24 3120 24 j_6_3120_24 j_6_3144_24
theorem j_6_3168_48 : span (Z 6) 48 3168 = true := @span_join (Z 6) 24 3168 24 j_6_3168_24 j_6_3192_24
theorem j_6_3216_48 : span (Z 6) 48 3216 = true := @span_join (Z 6) 24 3216 24 j_6_3216_24 j_6_3240_24
theorem j_6_3264_48 : span (Z 6) 48 3264 = true := @span_join (Z 6) 24 3264 24 j_6_3264_24 j_6_3288_24
theorem j_6_3312_48 : span (Z 6) 48 3312 = true := @span_join (Z 6) 24 3312 24 j_6_3312_24 j_6_3336_24
theorem j_6_3360_48 : span (Z 6) 48 3360 = true := @span_join (Z 6) 24 3360 24 j_6_3360_24 j_6_3384_24
theorem j_6_3408_48 : span (Z 6) 48 3408 = true := @span_join (Z 6) 24 3408 24 j_6_3408_24 j_6_3432_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 j_6_864_48 j_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 j_6_960_48 j_6_1008_48
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 j_6_1056_48 j_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_1632_96 : span (Z 6) 96 1632 = true := @span_join (Z 6) 48 1632 48 j_6_1632_48 j_6_1680_48
theorem j_6_1728_96 : span (Z 6) 96 1728 = true := @span_join (Z 6) 48 1728 48 j_6_1728_48 j_6_1776_48
theorem j_6_1824_96 : span (Z 6) 96 1824 = true := @span_join (Z 6) 48 1824 48 j_6_1824_48 j_6_1872_48
theorem j_6_1920_96 : span (Z 6) 96 1920 = true := @span_join (Z 6) 48 1920 48 j_6_1920_48 j_6_1968_48
theorem j_6_2016_96 : span (Z 6) 96 2016 = true := @span_join (Z 6) 48 2016 48 j_6_2016_48 j_6_2064_48
theorem j_6_2112_96 : span (Z 6) 96 2112 = true := @span_join (Z 6) 48 2112 48 j_6_2112_48 j_6_2160_48
theorem j_6_2208_96 : span (Z 6) 96 2208 = true := @span_join (Z 6) 48 2208 48 j_6_2208_48 j_6_2256_48
theorem j_6_2304_96 : span (Z 6) 96 2304 = true := @span_join (Z 6) 48 2304 48 j_6_2304_48 j_6_2352_48
theorem j_6_2400_96 : span (Z 6) 96 2400 = true := @span_join (Z 6) 48 2400 48 j_6_2400_48 j_6_2448_48
theorem j_6_2496_96 : span (Z 6) 96 2496 = true := @span_join (Z 6) 48 2496 48 j_6_2496_48 j_6_2544_48
theorem j_6_2592_96 : span (Z 6) 96 2592 = true := @span_join (Z 6) 48 2592 48 j_6_2592_48 j_6_2640_48
theorem j_6_2688_96 : span (Z 6) 96 2688 = true := @span_join (Z 6) 48 2688 48 j_6_2688_48 j_6_2736_48
theorem j_6_2784_96 : span (Z 6) 96 2784 = true := @span_join (Z 6) 48 2784 48 j_6_2784_48 j_6_2832_48
theorem j_6_2880_96 : span (Z 6) 96 2880 = true := @span_join (Z 6) 48 2880 48 j_6_2880_48 j_6_2928_48
theorem j_6_2976_96 : span (Z 6) 96 2976 = true := @span_join (Z 6) 48 2976 48 j_6_2976_48 j_6_3024_48
theorem j_6_3072_96 : span (Z 6) 96 3072 = true := @span_join (Z 6) 48 3072 48 j_6_3072_48 j_6_3120_48
theorem j_6_3168_96 : span (Z 6) 96 3168 = true := @span_join (Z 6) 48 3168 48 j_6_3168_48 j_6_3216_48
theorem j_6_3264_96 : span (Z 6) 96 3264 = true := @span_join (Z 6) 48 3264 48 j_6_3264_48 j_6_3312_48
theorem j_6_3360_96 : span (Z 6) 96 3360 = true := @span_join (Z 6) 48 3360 48 j_6_3360_48 j_6_3408_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_192 : span (Z 6) 192 1728 = true := @span_join (Z 6) 96 1728 96 j_6_1728_96 j_6_1824_96
theorem j_6_1920_192 : span (Z 6) 192 1920 = true := @span_join (Z 6) 96 1920 96 j_6_1920_96 j_6_2016_96
theorem j_6_2112_192 : span (Z 6) 192 2112 = true := @span_join (Z 6) 96 2112 96 j_6_2112_96 j_6_2208_96
theorem j_6_2304_192 : span (Z 6) 192 2304 = true := @span_join (Z 6) 96 2304 96 j_6_2304_96 j_6_2400_96
theorem j_6_2496_192 : span (Z 6) 192 2496 = true := @span_join (Z 6) 96 2496 96 j_6_2496_96 j_6_2592_96
theorem j_6_2688_192 : span (Z 6) 192 2688 = true := @span_join (Z 6) 96 2688 96 j_6_2688_96 j_6_2784_96
theorem j_6_2880_192 : span (Z 6) 192 2880 = true := @span_join (Z 6) 96 2880 96 j_6_2880_96 j_6_2976_96
theorem j_6_3072_192 : span (Z 6) 192 3072 = true := @span_join (Z 6) 96 3072 96 j_6_3072_96 j_6_3168_96
theorem j_6_3264_192 : span (Z 6) 192 3264 = true := @span_join (Z 6) 96 3264 96 j_6_3264_96 j_6_3360_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_384 : span (Z 6) 384 1920 = true := @span_join (Z 6) 192 1920 192 j_6_1920_192 j_6_2112_192
theorem j_6_2304_384 : span (Z 6) 384 2304 = true := @span_join (Z 6) 192 2304 192 j_6_2304_192 j_6_2496_192
theorem j_6_2688_384 : span (Z 6) 384 2688 = true := @span_join (Z 6) 192 2688 192 j_6_2688_192 j_6_2880_192
theorem j_6_3072_384 : span (Z 6) 384 3072 = true := @span_join (Z 6) 192 3072 192 j_6_3072_192 j_6_3264_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_2304_768 : span (Z 6) 768 2304 = true := @span_join (Z 6) 384 2304 384 j_6_2304_384 j_6_2688_384
theorem j_6_3072_397 : span (Z 6) 397 3072 = true := @span_join (Z 6) 384 3072 13 j_6_3072_384 j_6_3456_13
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_1536 : span (Z 6) 1536 1536 = true := @span_join (Z 6) 768 1536 768 j_6_1536_768 j_6_2304_768
theorem j_6_0_3072 : span (Z 6) 3072 0 = true := @span_join (Z 6) 1536 0 1536 j_6_0_1536 j_6_1536_1536
theorem j_6_0_3469 : span (Z 6) 3469 0 = true := @span_join (Z 6) 3072 0 397 j_6_0_3072 j_6_3072_397
theorem z_6 : span (Z 6) 3469 0 = true := j_6_0_3469
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_12 : span (Z 7) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_60_12 : span (Z 7) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_72_12 : span (Z 7) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_84_12 : span (Z 7) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_12 : span (Z 7) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_108_12 : span (Z 7) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_120_12 : span (Z 7) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_132_12 : span (Z 7) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_12 : span (Z 7) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_156_12 : span (Z 7) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_168_12 : span (Z 7) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_180_12 : span (Z 7) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_12 : span (Z 7) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_204_12 : span (Z 7) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_216_12 : span (Z 7) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_228_12 : span (Z 7) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_12 : span (Z 7) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_252_12 : span (Z 7) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_264_12 : span (Z 7) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_276_12 : span (Z 7) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_12 : span (Z 7) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_300_12 : span (Z 7) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_312_12 : span (Z 7) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_324_12 : span (Z 7) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_12 : span (Z 7) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_348_12 : span (Z 7) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_360_12 : span (Z 7) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_372_12 : span (Z 7) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_12 : span (Z 7) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_396_12 : span (Z 7) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_408_12 : span (Z 7) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_420_12 : span (Z 7) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_12 : span (Z 7) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_444_12 : span (Z 7) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_456_12 : span (Z 7) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_468_12 : span (Z 7) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_12 : span (Z 7) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_492_12 : span (Z 7) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_504_12 : span (Z 7) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_516_12 : span (Z 7) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_12 : span (Z 7) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_540_12 : span (Z 7) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_552_12 : span (Z 7) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_564_12 : span (Z 7) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_12 : span (Z 7) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_588_12 : span (Z 7) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_600_12 : span (Z 7) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_612_12 : span (Z 7) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_12 : span (Z 7) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_636_12 : span (Z 7) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_648_12 : span (Z 7) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_660_12 : span (Z 7) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_12 : span (Z 7) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_684_12 : span (Z 7) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_696_12 : span (Z 7) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_708_12 : span (Z 7) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_12 : span (Z 7) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_732_12 : span (Z 7) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_744_12 : span (Z 7) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_756_12 : span (Z 7) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_12 : span (Z 7) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_780_12 : span (Z 7) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_792_12 : span (Z 7) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_804_12 : span (Z 7) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_12 : span (Z 7) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_828_12 : span (Z 7) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_840_12 : span (Z 7) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_852_12 : span (Z 7) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_12 : span (Z 7) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_876_12 : span (Z 7) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_888_12 : span (Z 7) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_900_12 : span (Z 7) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_12 : span (Z 7) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_924_12 : span (Z 7) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_936_12 : span (Z 7) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_948_12 : span (Z 7) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_960_12 : span (Z 7) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_972_12 : span (Z 7) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1176_12 : span (Z 7) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1188_12 : span (Z 7) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1200_12 : span (Z 7) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1212_12 : span (Z 7) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1224_12 : span (Z 7) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1236_12 : span (Z 7) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1248_12 : span (Z 7) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1260_12 : span (Z 7) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1272_12 : span (Z 7) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1284_12 : span (Z 7) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1296_12 : span (Z 7) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1308_12 : span (Z 7) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1320_12 : span (Z 7) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1332_12 : span (Z 7) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1344_12 : span (Z 7) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1356_12 : span (Z 7) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1368_4 : span (Z 7) 4 1368 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_72_24 : span (Z 7) 24 72 = true := @span_join (Z 7) 12 72 12 h_7_72_12 h_7_84_12
theorem j_7_96_24 : span (Z 7) 24 96 = true := @span_join (Z 7) 12 96 12 h_7_96_12 h_7_108_12
theorem j_7_120_24 : span (Z 7) 24 120 = true := @span_join (Z 7) 12 120 12 h_7_120_12 h_7_132_12
theorem j_7_144_24 : span (Z 7) 24 144 = true := @span_join (Z 7) 12 144 12 h_7_144_12 h_7_156_12
theorem j_7_168_24 : span (Z 7) 24 168 = true := @span_join (Z 7) 12 168 12 h_7_168_12 h_7_180_12
theorem j_7_192_24 : span (Z 7) 24 192 = true := @span_join (Z 7) 12 192 12 h_7_192_12 h_7_204_12
theorem j_7_216_24 : span (Z 7) 24 216 = true := @span_join (Z 7) 12 216 12 h_7_216_12 h_7_228_12
theorem j_7_240_24 : span (Z 7) 24 240 = true := @span_join (Z 7) 12 240 12 h_7_240_12 h_7_252_12
theorem j_7_264_24 : span (Z 7) 24 264 = true := @span_join (Z 7) 12 264 12 h_7_264_12 h_7_276_12
theorem j_7_288_24 : span (Z 7) 24 288 = true := @span_join (Z 7) 12 288 12 h_7_288_12 h_7_300_12
theorem j_7_312_24 : span (Z 7) 24 312 = true := @span_join (Z 7) 12 312 12 h_7_312_12 h_7_324_12
theorem j_7_336_24 : span (Z 7) 24 336 = true := @span_join (Z 7) 12 336 12 h_7_336_12 h_7_348_12
theorem j_7_360_24 : span (Z 7) 24 360 = true := @span_join (Z 7) 12 360 12 h_7_360_12 h_7_372_12
theorem j_7_384_24 : span (Z 7) 24 384 = true := @span_join (Z 7) 12 384 12 h_7_384_12 h_7_396_12
theorem j_7_408_24 : span (Z 7) 24 408 = true := @span_join (Z 7) 12 408 12 h_7_408_12 h_7_420_12
theorem j_7_432_24 : span (Z 7) 24 432 = true := @span_join (Z 7) 12 432 12 h_7_432_12 h_7_444_12
theorem j_7_456_24 : span (Z 7) 24 456 = true := @span_join (Z 7) 12 456 12 h_7_456_12 h_7_468_12
theorem j_7_480_24 : span (Z 7) 24 480 = true := @span_join (Z 7) 12 480 12 h_7_480_12 h_7_492_12
theorem j_7_504_24 : span (Z 7) 24 504 = true := @span_join (Z 7) 12 504 12 h_7_504_12 h_7_516_12
theorem j_7_528_24 : span (Z 7) 24 528 = true := @span_join (Z 7) 12 528 12 h_7_528_12 h_7_540_12
theorem j_7_552_24 : span (Z 7) 24 552 = true := @span_join (Z 7) 12 552 12 h_7_552_12 h_7_564_12
theorem j_7_576_24 : span (Z 7) 24 576 = true := @span_join (Z 7) 12 576 12 h_7_576_12 h_7_588_12
theorem j_7_600_24 : span (Z 7) 24 600 = true := @span_join (Z 7) 12 600 12 h_7_600_12 h_7_612_12
theorem j_7_624_24 : span (Z 7) 24 624 = true := @span_join (Z 7) 12 624 12 h_7_624_12 h_7_636_12
theorem j_7_648_24 : span (Z 7) 24 648 = true := @span_join (Z 7) 12 648 12 h_7_648_12 h_7_660_12
theorem j_7_672_24 : span (Z 7) 24 672 = true := @span_join (Z 7) 12 672 12 h_7_672_12 h_7_684_12
theorem j_7_696_24 : span (Z 7) 24 696 = true := @span_join (Z 7) 12 696 12 h_7_696_12 h_7_708_12
theorem j_7_720_24 : span (Z 7) 24 720 = true := @span_join (Z 7) 12 720 12 h_7_720_12 h_7_732_12
theorem j_7_744_24 : span (Z 7) 24 744 = true := @span_join (Z 7) 12 744 12 h_7_744_12 h_7_756_12
theorem j_7_768_24 : span (Z 7) 24 768 = true := @span_join (Z 7) 12 768 12 h_7_768_12 h_7_780_12
theorem j_7_792_24 : span (Z 7) 24 792 = true := @span_join (Z 7) 12 792 12 h_7_792_12 h_7_804_12
theorem j_7_816_24 : span (Z 7) 24 816 = true := @span_join (Z 7) 12 816 12 h_7_816_12 h_7_828_12
theorem j_7_840_24 : span (Z 7) 24 840 = true := @span_join (Z 7) 12 840 12 h_7_840_12 h_7_852_12
theorem j_7_864_24 : span (Z 7) 24 864 = true := @span_join (Z 7) 12 864 12 h_7_864_12 h_7_876_12
theorem j_7_888_24 : span (Z 7) 24 888 = true := @span_join (Z 7) 12 888 12 h_7_888_12 h_7_900_12
theorem j_7_912_24 : span (Z 7) 24 912 = true := @span_join (Z 7) 12 912 12 h_7_912_12 h_7_924_12
theorem j_7_936_24 : span (Z 7) 24 936 = true := @span_join (Z 7) 12 936 12 h_7_936_12 h_7_948_12
theorem j_7_960_24 : span (Z 7) 24 960 = true := @span_join (Z 7) 12 960 12 h_7_960_12 h_7_972_12
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
theorem j_7_1176_24 : span (Z 7) 24 1176 = true := @span_join (Z 7) 12 1176 12 h_7_1176_12 h_7_1188_12
theorem j_7_1200_24 : span (Z 7) 24 1200 = true := @span_join (Z 7) 12 1200 12 h_7_1200_12 h_7_1212_12
theorem j_7_1224_24 : span (Z 7) 24 1224 = true := @span_join (Z 7) 12 1224 12 h_7_1224_12 h_7_1236_12
theorem j_7_1248_24 : span (Z 7) 24 1248 = true := @span_join (Z 7) 12 1248 12 h_7_1248_12 h_7_1260_12
theorem j_7_1272_24 : span (Z 7) 24 1272 = true := @span_join (Z 7) 12 1272 12 h_7_1272_12 h_7_1284_12
theorem j_7_1296_24 : span (Z 7) 24 1296 = true := @span_join (Z 7) 12 1296 12 h_7_1296_12 h_7_1308_12
theorem j_7_1320_24 : span (Z 7) 24 1320 = true := @span_join (Z 7) 12 1320 12 h_7_1320_12 h_7_1332_12
theorem j_7_1344_24 : span (Z 7) 24 1344 = true := @span_join (Z 7) 12 1344 12 h_7_1344_12 h_7_1356_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_48 : span (Z 7) 48 432 = true := @span_join (Z 7) 24 432 24 j_7_432_24 j_7_456_24
theorem j_7_480_48 : span (Z 7) 48 480 = true := @span_join (Z 7) 24 480 24 j_7_480_24 j_7_504_24
theorem j_7_528_48 : span (Z 7) 48 528 = true := @span_join (Z 7) 24 528 24 j_7_528_24 j_7_552_24
theorem j_7_576_48 : span (Z 7) 48 576 = true := @span_join (Z 7) 24 576 24 j_7_576_24 j_7_600_24
theorem j_7_624_48 : span (Z 7) 48 624 = true := @span_join (Z 7) 24 624 24 j_7_624_24 j_7_648_24
theorem j_7_672_48 : span (Z 7) 48 672 = true := @span_join (Z 7) 24 672 24 j_7_672_24 j_7_696_24
theorem j_7_720_48 : span (Z 7) 48 720 = true := @span_join (Z 7) 24 720 24 j_7_720_24 j_7_744_24
theorem j_7_768_48 : span (Z 7) 48 768 = true := @span_join (Z 7) 24 768 24 j_7_768_24 j_7_792_24
theorem j_7_816_48 : span (Z 7) 48 816 = true := @span_join (Z 7) 24 816 24 j_7_816_24 j_7_840_24
theorem j_7_864_48 : span (Z 7) 48 864 = true := @span_join (Z 7) 24 864 24 j_7_864_24 j_7_888_24
theorem j_7_912_48 : span (Z 7) 48 912 = true := @span_join (Z 7) 24 912 24 j_7_912_24 j_7_936_24
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_48 : span (Z 7) 48 1152 = true := @span_join (Z 7) 24 1152 24 j_7_1152_24 j_7_1176_24
theorem j_7_1200_48 : span (Z 7) 48 1200 = true := @span_join (Z 7) 24 1200 24 j_7_1200_24 j_7_1224_24
theorem j_7_1248_48 : span (Z 7) 48 1248 = true := @span_join (Z 7) 24 1248 24 j_7_1248_24 j_7_1272_24
theorem j_7_1296_48 : span (Z 7) 48 1296 = true := @span_join (Z 7) 24 1296 24 j_7_1296_24 j_7_1320_24
theorem j_7_1344_28 : span (Z 7) 28 1344 = true := @span_join (Z 7) 24 1344 4 j_7_1344_24 h_7_1368_4
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 j_7_864_48 j_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_1152_96 : span (Z 7) 96 1152 = true := @span_join (Z 7) 48 1152 48 j_7_1152_48 j_7_1200_48
theorem j_7_1248_96 : span (Z 7) 96 1248 = true := @span_join (Z 7) 48 1248 48 j_7_1248_48 j_7_1296_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_192 : span (Z 7) 192 1152 = true := @span_join (Z 7) 96 1152 96 j_7_1152_96 j_7_1248_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_1152_220 : span (Z 7) 220 1152 = true := @span_join (Z 7) 192 1152 28 j_7_1152_192 j_7_1344_28
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_604 : span (Z 7) 604 768 = true := @span_join (Z 7) 384 768 220 j_7_768_384 j_7_1152_220
theorem j_7_0_1372 : span (Z 7) 1372 0 = true := @span_join (Z 7) 768 0 604 j_7_0_768 j_7_768_604
theorem z_7 : span (Z 7) 1372 0 = true := j_7_0_1372
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_12 : span (Z 8) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_60_12 : span (Z 8) 12 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_72 : span (Z 8) 72 0 = true := @span_join (Z 8) 48 0 24 j_8_0_48 j_8_48_24
theorem z_8 : span (Z 8) 72 0 = true := j_8_0_72
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 101 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (7 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109338__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_109338__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365706106638066336238219045677184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365706106638066336238219045677184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109338__k10.upper, PEqualNP.Outside.V_meta_109338__k10.lower⟩
