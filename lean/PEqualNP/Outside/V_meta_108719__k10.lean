import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_108719__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffaaaf000) 64) 0xfcccf000e0000000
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
def rowsT : List ℕ := [12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 17, 18, 19, 19, 21, 21, 22, 22, 23, 23, 23, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 28, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 80, 80, 82, 82, 84, 84, 84, 86, 86, 86, 88, 88, 88, 90, 90, 90, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 81, 50, 51, 83, 29, 85, 30, 54, 31, 55, 87, 29, 89, 30, 58, 31, 59, 91, 29, 30, 60, 92, 96, 97, 50, 98, 51, 99, 44, 100, 45, 101, 46, 54, 102, 47, 55, 103, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 96, 81, 97, 98, 83, 99, 76, 100, 77, 85, 101, 78, 102, 79, 87, 103, 76, 104, 77, 89, 105, 78, 106, 79, 91, 107, 81, 112, 83, 114, 85, 92, 116, 87, 94, 118, 89, 92, 120, 91, 94, 122]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x92579ce736, 0xe38ce338cc879f3d, 0xe380001ce739b71c, 0x6719c6641cf9ef1c], fw [0x38e33e0f838, 0x2495fc3f0f0be7ce, 0xfc1c719f07c1c000, 0x7e1f8781f3e77e0], fw [0x12fc0a5ffc0, 0x4bf0257ff03caff0, 0xffe07e0007fe001f, 0x8001ff81e03f87ff], fw [0x3f483ff2940, 0xfd20ffc9503ff950, 0xffff801ff80007e0, 0x7fe0001ffc007ff], fw [0x3fffd084212, 0xffff4812053fffff, 0x249fffe0000007ff, 0xf8000001fffff800], fw [0x2492a5294ad, 0xffffffffffd14286, 0x49200000000007ff, 0xfffffffe00000000], fw [0x3ffffffffff, 0x924a92a4aae21429, 0x925ffffffffff800, 0x0]]
def NN : ℕ → ℕ
  | 2 => 2
  | 3 => 18
  | 4 => 193
  | 5 => 1168
  | 6 => 2247
  | 7 => 1198
  | 8 => 71
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc6b157538620097f]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xdf4615b3dedee360, 0xb98716abae923706, 0xa3437dbaa05c4979, 0x9d799ce69bbe4977, 0x7fadd1667d82af68, 0x77eb638571a1a155, 0x691313a95da3e3d4, 0x5ce4b44651ecea4c, 0x28ffd32e16793c37]]
def HTl4 : List ℕ := [fw [0x4e83f64d4e3d2f17, 0x4e33c7bc4c6e4dfa, 0x4b0c383e4ad243d3, 0x4ac49621482a4e03, 0x47b689ad472666c8, 0x467de90245ea13b3, 0x450500a144897c6e, 0x44829a9f4465799c, 0x40cba1093caac799, 0x3b9ccd7f3aae6dc8, 0x392e656838d66f2c, 0x3825a88e37c452ef, 0x37604e7b36bce15d, 0x3547d67431a8604d, 0x2c96a9c42736d5a9, 0x2662cbcc2623fe5c, 0x2300081a225e875f, 0x222bf48c21f3f077, 0x2102d4f420ba9536, 0x209f4b04204836af, 0x1fcf99c41da1662e, 0x1b9b051b1b4e2864, 0x1a92691918073020, 0x1634c7471443cf84, 0x14035dab1371df6c, 0x12e43e8911ff5f72, 0xcb7de300c21aa2e, 0xc1c15b10bf8aea2, 0xbe5034c0b5d3f68, 0x9e5ac70064473b6, 0x32ad5e102451199, 0xc1978f0083ad83], fw [0xaf4007e6adca81f2, 0xad93291facd7089d, 0xac1a49bca6349d5c, 0xa6098754a3953d43, 0xa16faa039f2df5ae, 0x9e5ec04e9d2295f0, 0x9bede09d998193f8, 0x96b249238f5dda57, 0x8e5a100f8df2ddbc, 0x8c76a6168aee83c6, 0x89a0050388da2061, 0x8872b53d8867b864, 0x84057300839f82d1, 0x81781bf0807dad0a, 0x7efd9a267d265ce7, 0x7982adbc78dbc650, 0x77bd5268758fe361, 0x74fd773b73a4ad27, 0x72ff1af372975975, 0x71fbaaeb706f06a7, 0x700797a46fcacfc1, 0x6b41e0686ae8e10f, 0x6a4cab2f689b1107, 0x686da1d067e807b2, 0x65ddf7e865acfc0e, 0x6560f05161c3b289, 0x60dff25c5d9896a4, 0x5ce45c3e5af28394, 0x5aa9a5af59a5cd71, 0x5933634c5830c28c, 0x5731abbb4ff59eab, 0x4f6f3dda4e9eeaae], fw [0xfd562c75fd4a1017, 0xfcdd3449fbde1d2e, 0xfb44fa43faebdb30, 0xf798a2f2f49da040, 0xf2df333df105a98f, 0xef9ef477ef1195dc, 0xee1a12b2ea9fd601, 0xe95a5fe3e95434e0, 0xe9485a95e8a06240, 0xe5881e63e325330d, 0xe31886bfe0e6efa6, 0xdf3ab11fde887e58, 0xdd4b7d22dce9969b, 0xda4b189ada1c6d76, 0xd9802f17d94b31a3, 0xd8377407d592766c, 0xd5195ee3d4ef4580, 0xd3f01d2bd3341e08, 0xd2b2c887d2004c67, 0xd010c88fcd7f690f, 0xcbb08922cb39843b, 0xca835b77c92b6cce, 0xc86c83c6c7ed37a1, 0xc74bf698c5c4b4ed, 0xc4c7b12fc0e68a18, 0xbf487584beef6c1f, 0xbd2976a6bb8d83c0, 0xba42b280b9a58e6f, 0xb87e8874b6cd6242, 0xb2cb7e70b2594376, 0xb215ab6fb1b983f5, 0xaff2bb63af7ed05b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff365aa8]]
def HTl5 : List ℕ := [fw [0xd13f0e30cfd6128, 0xcebef210c9d1283, 0xbd696f90b3c2bf7, 0xb1e57c90afa021d, 0xac47f360a886c11, 0xa6245af0a41fb93, 0xa116d3709e5ac70, 0x9bda00b098f19a3, 0x95ecd0b093ed59e, 0x92c3aa208c651b9, 0x8831937085db207, 0x832516d0811a64a, 0x7ecf37707dfaddb, 0x7c20dbe074edf53, 0x6cdf40506c19f82, 0x6b43a0506af9fb1, 0x68331d40645a617, 0x621253e05ff629a, 0x5b31c0b05930090, 0x4a5b2150478fd00, 0x474688204734282, 0x45779bf043aca49, 0x435529203f9e2e6, 0x3ecbb94039c8188, 0x39119ff03876900, 0x355b7370346a354, 0x335d719032b8dcf, 0x31445b502d35135, 0x2d02546025e392d, 0x19d5024019a1282, 0x1607443015f9932, 0xd7e4c800494c9d], fw [0x1ddb56a11d8a8940, 0x1d792f851d4ce707, 0x1d3a38ea1d335e4c, 0x1d316c661d2b7ac5, 0x1cf7d2c61c47174f, 0x1c45e9871c3363b5, 0x1be79c8b1b972e5b, 0x1b8c7c491b5f50a9, 0x1b5eaa691b2e6e72, 0x1adbab791a906f7e, 0x1a6e08611a6a3551, 0x1a691f221a10b469, 0x189c27651840995a, 0x17f6840717f11294, 0x16f190d716bd7f12, 0x165563201545933e, 0x14efb43d14ab7b5d, 0x1474eaad1442e691, 0x138b3700131fbca0, 0x12d17d2012bd40f8, 0x12b84d9d123093ab, 0x11e5c9dd11de792e, 0x11ce2f7311c4cc00, 0x117c92a710569ab8, 0x103d38f4101cc580, 0xffc707e0f66537d, 0xf52f2d90f308275, 0xf27a7370ecc78db, 0xeaf69820e98853c, 0xe7f0e880e4bd34b, 0xe132b230d999708, 0xd3f2f080d2d4a5b], fw [0x2c2b9efe2bf88c82, 0x2bd392c72b8ad65a, 0x2b4e53ac2b186e5d, 0x2ac246632a9f3dcf, 0x2a7850802a62a1b5, 0x2a07fc68294b8146, 0x288d87282867351b, 0x284fd9fb2849739c, 0x27c497ad27be9a8d, 0x27ad57c2276b0591, 0x274ce73827243fd6, 0x270a002426ff7d0f, 0x26b628f9265038ca, 0x2628fae12607d0a2, 0x25e4910025422678, 0x24cc788624c3626f, 0x24a3ddbd249297b4, 0x2428d1e924117197, 0x23f9374823a491e8, 0x22fba43e22b9079c, 0x22b8a78322a7c97c, 0x2253a1fc225149e3, 0x220f7fed220b35fd, 0x22069e5921aecd22, 0x2183ac77215585db, 0x213a8e7a2111d9f1, 0x209f4b041f9537c3, 0x1f8301031f54650a, 0x1f384cc41f32d20d, 0x1f1fd29e1e94f729, 0x1e48d3161e43f629, 0x1ded5bef1de730ec], fw [0x387d46c4380c9616, 0x380b200c36bd5ee0, 0x36b14064363fcb79, 0x362580ea356f4341, 0x3548f1fc353f46f6, 0x3518236a350d4bb3, 0x34c31b80346d9690, 0x34351ed2340be735, 0x33476b2a333ebac1, 0x33196d5c32ca18c3, 0x32be924332b37d2d, 0x32ad6dd232a92156, 0x32a0175f3289b9e0, 0x326c845c3262aa3a, 0x32286f32320e9050, 0x3205fa0031d3d247, 0x31c857ce31a8604d, 0x3170d6e731703055, 0x316a1a003116cd6b, 0x30bf3bd630ae8402, 0x304d2db130007ba9, 0x2fca73442fb49071, 0x2f77f6762f275c0f, 0x2ef678072e770351, 0x2e5bead52e31579e, 0x2e25ef0f2e24f502, 0x2df872512db77ec3, 0x2d9d83b92d894ae8, 0x2d775fbd2d6a63d0, 0x2d57d4822ca6ac08, 0x2c89a3f52c5d5843, 0x2c50bafc2c3075ef], fw [0x464a3ec8463d3f0a, 0x45ea13b345c6437f, 0x45a1f286455da62e, 0x4503e129446cbeb2, 0x4449ee604408e76f, 0x43bc3567431db14b, 0x42d5eed042874a28, 0x4281ff2e426ed94b, 0x424bd468423f1300, 0x423e1f7a4217a493, 0x4215500841e14bc7, 0x41dd74d741cc4968, 0x4166fc9b40fb4dd1, 0x40aa19584077ff53, 0x40455db33fc4ef8c, 0x3f6355773f329c49, 0x3eb7a3593ea7c2f3, 0x3e9e96963e9899df, 0x3df2ba3d3dd80262, 0x3dbf568f3d8ef3f4, 0x3d8e006e3d3a3fa5, 0x3d06a79d3cf34f45, 0x3cb6dd8f3c28e590, 0x3c1d8dbd3c0b93b9, 0x3b9ce4f23aeeeecb, 0x3ae7795c3ae160fe, 0x3ac5b9e23a4e2459, 0x3a4091f03a18cef4, 0x3a0c217239dac939, 0x39bc948639a04abe, 0x391ddd9838c37a68, 0x38a1d796388daf00], fw [0x53e430aa53d7bc52, 0x53d34e9b53ced006, 0x53cacdf753a3f289, 0x535a726e533ee5bc, 0x53079beb52b178fd, 0x52a3715c52851208, 0x522f865451f0bddf, 0x51902ebe50efc59e, 0x5083a45f5081ac1e, 0x504bdc08502e0122, 0x501f61c24f87be96, 0x4f2565204e98093d, 0x4e5f38834e4ef6a3, 0x4dd9f7494da1320f, 0x4d80da694d207cdd, 0x4d0463834c4968be, 0x4c2af8f14c0b3bad, 0x4b6f9a914b1bd039, 0x4b01daf94ac7c34e, 0x4a82f5484a79189e, 0x4a6e632c4a6d7a20, 0x49d908d449cc8404, 0x49b34b79498c73ae, 0x49775e4048d6cb8b, 0x48c2a62e48a7609c, 0x489659b248958e54, 0x488767cf4858b25c, 0x48466ced482a4e03, 0x4824fa9a4801d7fd, 0x477d75da46fbe40c, 0x46b500cf46b1d8df, 0x46925b794669f286], fw [0x63b26f9663974011, 0x62c33c9361f92b7d, 0x61a02218617ce439, 0x6123df5860de263e, 0x60bb309b60a3b791, 0x605d91906040b4f3, 0x603b27fc5fe0265a, 0x5fbd38295fba0df0, 0x5fafaed75f20a2e2, 0x5ed9e2e45ed24d30, 0x5ec9081e5e9e5cb6, 0x5e7a2a895e703e15, 0x5e5402425e3e39b9, 0x5ddac8aa5db066c5, 0x5d6d64d95d482d6c, 0x5d45419d5c647632, 0x5c5644685b5769fc, 0x5b4b90515b2b4529, 0x5ae446b15ab92356, 0x5ab6fa635ab4baf2, 0x5aacbb325a3051e8, 0x597e183b590551c4, 0x5877bdc158006973, 0x574382f056e6587f, 0x56d96b0956967cb5, 0x56100abc5601456d, 0x55dfa7ab557edf6b, 0x557c3469557423b5, 0x5532470b552b8df5, 0x551d81b05509f96f, 0x54de5e8f54db32b6, 0x543727065420f5f4], fw [0x7252886371e3dafa, 0x71cb1171717e8d71, 0x7154fbe171017a56, 0x70cc0376706f06a7, 0x7067cfd770301f08, 0x702fc9866ffc3d67, 0x6ffa84746fb8caac, 0x6ea0006f6e03667b, 0x6dc89e006d6a35f9, 0x6d696b336d341170, 0x6cb8a4956c9bed67, 0x6c68fcf76c6448cd, 0x6c61219c6c611e9f, 0x6c57574d6c3d7102, 0x6bf4833b6bf34a82, 0x6bdc22c76b41e068, 0x6b1d39bf6b1702eb, 0x6ad3bde86acddd4d, 0x6ac2dfdd6abea9a3, 0x6aa5e5636aa2123d, 0x6a9ded9a6a9dcf3e, 0x6a78e04f6a03e912, 0x696f9f5c6962d633, 0x68f37abd68dd1f90, 0x686d328a683a9fd4, 0x6821be48679282d0, 0x6790c34367786728, 0x67551a10663b5c54, 0x6601e60d65e15c9e, 0x6532fc8264c14fe6, 0x648f3fe364897fec, 0x642da53363ce4fc5], fw [0x81eb6718819c2982, 0x818b7fb981393451, 0x80bcf26980ad24b9, 0x80a5f26480530a7d, 0x802a2edf7ffc331b, 0x7fd910297fa62959, 0x7ebef4737eb1871a, 0x7e8240637da31289, 0x7d5027177cf24f60, 0x7cb3b5ba7c94c2fc, 0x7c93636b7c36b70e, 0x7c30e5107b843fe5, 0x7b1e6fec7b10e509, 0x7afa60bb7ae82a00, 0x7aa461887a6a8542, 0x7a6415037a4d7e97, 0x799755d3798c7717, 0x7982adbc791c7875, 0x78dbc65078b7dc48, 0x783f672a77e3445f, 0x77ca14dc7702d309, 0x770131fd76d26f44, 0x76a0d324761c84d6, 0x760365e875e4d401, 0x75d00cb47532d48b, 0x751ce8037508dc65, 0x74d8af4974b17889, 0x7440528473f71ef0, 0x73dbab8b73b1b7b4, 0x73843b02736b6895, 0x72d4a7d072d05f16, 0x72c17e8872891d33], fw [0x8e4eab7b8e44a2a2, 0x8de7f7728ddbaf7e, 0x8d473b188d19d376, 0x8cca8c108cc3be93, 0x8cc1cb1a8c3bed03, 0x8c1515388c0b15dc, 0x8c04ead98bee4d81, 0x8b979ccf8b847b88, 0x8b5118398a8704bd, 0x8a777b568a4c9eda, 0x89febdae89de94df, 0x896cca6e89403151, 0x893a7a6988ec59a8, 0x88e6ce6788d8a1c1, 0x8867b864884f26f1, 0x884e7af3878c82b3, 0x876d71728732f353, 0x86d39ad986c38358, 0x86a497a6867de3ac, 0x86674d1a85c93cb8, 0x857439e7855e905a, 0x85457d8685170374, 0x850aa0b884a785dc, 0x84a670c88450498c, 0x8443dbc4842d593f, 0x841cfeba83fb9ffa, 0x8397a59f835dbd61, 0x8331e6b5831c74b1, 0x831b442b83187279, 0x830cce7e83008779, 0x82c6c3c382a54d48, 0x825ed0ca82481864], fw [0x9aaf62b69a956a7f, 0x9a8f3e799a70f3ef, 0x9a6d1faa9a5b6215, 0x9a3ff8159a29eaa9, 0x9a27686799d68acb, 0x99d4e2bf99b14cc3, 0x99aa6db8996efa09, 0x991d6d969884a731, 0x97e912fd97cde557, 0x97bae89597b759b8, 0x978db01197706263, 0x976587e9974d311e, 0x97335673967e2a83, 0x9656ae90961a2fdd, 0x95e2a4b395e01c79, 0x95c6a7cb95c1b916, 0x959a4047956bafcd, 0x955ef4f0955e016a, 0x951cd40594dc7f66, 0x94d88a3994cb15c3, 0x94c5dd829486de8b, 0x9455a33a93b65f88, 0x938a53c992a8034c, 0x923d1cf591a735f6, 0x9177584590caa5a8, 0x90c780a890bddea6, 0x9060fd7c904f1d29, 0x90378e468ffaea02, 0x8f857f9b8f804720, 0x8f3ff9a38f19fa4b, 0x8f121bf38ef667ad, 0x8ee434af8ec94909], fw [0xa8429849a7bc32c1, 0xa7b12567a76605c4, 0xa6f5661ca6f21cdc, 0xa6e57e8fa6cdfc0e, 0xa6ac9d4ea6680a39, 0xa5dc2532a5db8bd5, 0xa573f48ba561ad30, 0xa5566dcea54bde1d, 0xa4fe7854a4e554b4, 0xa49e1352a4833a66, 0xa3faf9eda3d10ed0, 0xa386b129a3346377, 0xa31c87ada252f644, 0xa1f32d99a1cf59d2, 0xa1a97cf1a11df28f, 0xa0d2e4b0a0c4f5eb, 0xa05222459ffac610, 0x9fb92d7a9faa073f, 0x9f8dea429f6e475e, 0x9f685b829efd18f5, 0x9edfa7369eb2eed3, 0x9e98e8919e8ed327, 0x9e8dad939e6a575d, 0x9e625c759d9c9129, 0x9d7ef03c9d7d4963, 0x9d783acd9d35b669, 0x9d138a8e9cfae361, 0x9ca288259c4eb2ae, 0x9c32c4229b7d68a7, 0x9b4239469b38a384, 0x9b3286319b1caad3, 0x9b0eb2bd9b07fdc8], fw [0xb594f47db4ee1a49, 0xb4cf5777b48190d0, 0xb426fcd3b4072efb, 0xb3f33a82b373536d, 0xb34edc3db282db05, 0xb21e1633b1d30d58, 0xb1a243e4b159ce9a, 0xb0a8a587afc9bf63, 0xaf97a7daaf8a013a, 0xaf7f1056af63051d, 0xaf32ce31af15df26, 0xaeee3fefaeec3497, 0xaee9c029aed8c8c6, 0xaecccba5aeb992d4, 0xae95b940ae50198a, 0xae41b428ae28d968, 0xae1edabcae15a9c3, 0xae0df55cadf25019, 0xad91e159ad6d0681, 0xad380211ad024807, 0xaca2b188ac6ac948, 0xac5e0a73ac504e6f, 0xac272cf6ac1d34f5, 0xab9acef3ab73f780, 0xab65d618ab64ddfd, 0xaaddf808aab5bbe1, 0xaa58f49faa4eed5b, 0xa9ffd58ca9d7b55e, 0xa956486da91aaeae, 0xa919bb28a9184a6e, 0xa8f529aaa8e36795, 0xa8c3fddea8635239], fw [0xc2a3bee4c29dde49, 0xc29a3450c2804fb8, 0xc1832da2c15fe5be, 0xc133522dc1275736, 0xc11b54b1c11359c9, 0xc109a21dc0be01c5, 0xc0905395c0243c95, 0xbff1bf44bfc76893, 0xbfc487e2bfb13088, 0xbf9421d3bf817fcd, 0xbf5688b1bf46e246, 0xbf1fab6ebf11d571, 0xbf1170f3bed69eb1, 0xbe4bbb0fbe33010a, 0xbdc9c5f7bdc406af, 0xbd6d1c68bcfab46b, 0xbce9f7efbce90469, 0xbcdb7a5cbcdae7fd, 0xbc4e55d8bc214fa7, 0xbc03ae4dbb8d83c0, 0xbb51eb89bb35a485, 0xbb301008bb2ef32d, 0xbb2cda3eb9c2a5a6, 0xb96b8c15b9608a54, 0xb959ca6ab8e57d3b, 0xb8a3598eb88b3197, 0xb888f866b887a581, 0xb81a49f6b8059d60, 0xb7b6b3abb7a5898d, 0xb7187fe0b6f48578, 0xb62ce2acb60eb002, 0xb5eef4a1b5cb3bd6], fw [0xd0a2323fd09e971e, 0xd0856ac1d07fd8fa, 0xd05295eed0364cf1, 0xd0349f69d01fbfab, 0xcfce8f8dcfb3455b, 0xcece3249cea27040, 0xce6b48d9ce4bcc47, 0xce148fffce129b24, 0xcdee279fcdb49765, 0xcd7f690fcd570189, 0xcd1c3e89cd0fa647, 0xcceb0625cca2b9d1, 0xcc6d5ce1cc46eb55, 0xcb7b25b5cb4a780b, 0xcb42fb74caef9638, 0xcaa4a8ccca734387, 0xca6222bbc9e96780, 0xc9e78b9dc9c99b30, 0xc91381c0c8efeea4, 0xc8d4b450c83db1d2, 0xc7ffca82c7c14fb2, 0xc7b420a6c7b30002, 0xc78e444fc788cba8, 0xc7313fa6c71ab770, 0xc6a5a044c698516e, 0xc6844184c58890d2, 0xc5396c2fc500dd68, 0xc4dcaa80c4cf2850, 0xc4a4a66bc438fdf3, 0xc42c5756c3a51ec6, 0xc37272fac35000f8, 0xc2f8eca3c2f412d4], fw [0xdeed5ddfdea3c866, 0xde7c4064de60628a, 0xddd3c115dd5f23bc, 0xdd0bd50edcb28c33, 0xdc72c6f3dc612980, 0xdc409b9fdbdf1b5c, 0xdbbb8440db990ed7, 0xdb448566db01e7b1, 0xdad65e82da9d1530, 0xda96c4bfda7508e3, 0xda72ae3fda6f3137, 0xd9acf8c8d9a1b295, 0xd914f905d8f525ed, 0xd8bde767d8307aa8, 0xd7f88c68d7f4b7b1, 0xd79159a3d6a0cc99, 0xd68be9d4d6646751, 0xd65f78a2d6599807, 0xd64ad000d63708bd, 0xd53589cdd5195ee3, 0xd4ef0bebd4eb299f, 0xd4c5be7fd4b48e03, 0xd4591641d434dd83, 0xd3eeb489d3e6c286, 0xd3ad7902d38b469c, 0xd3832251d35062c9, 0xd326d4d6d2e0e605, 0xd276e9f0d25e9434, 0xd22f1e99d2296d4b, 0xd2140271d1f20c63, 0xd16e965cd13feee3, 0xd107eaced0c6a717], fw [0xedff30f7ed9b703c, 0xed88074aed754c15, 0xed55a620ed5109dd, 0xed479eb5ebbec1f0, 0xeb9f2ce6eb24ef8d, 0xeb1c5a20eadb03f7, 0xeab0c7d6ea97a6d0, 0xea673fa1ea547f3b, 0xea39c8fce9c2681f, 0xe9ac288ee9a49e62, 0xe8a0ead1e870ac02, 0xe8425fbfe7f390f4, 0xe7ea6983e796bcdf, 0xe75e7a77e73a3262, 0xe7162f90e70c1c87, 0xe6e9fb47e662a21c, 0xe641fd8de629cb9e, 0xe55161cde53bf61e, 0xe52eb093e52dbd0d, 0xe524b4b0e4ea6b71, 0xe4777823e464fc77, 0xe411cc62e3a95e9d, 0xe394a8bee37c56fd, 0xe36eff19e368dd9c, 0xe36498b9e25e29fe, 0xe24bcf69e2262526, 0xe204169fe16a04a4, 0xe14ddc97e0f2f8e7, 0xe0eafdffe0ad45c3, 0xe01f27eddfd652d2, 0xdfabb1bfdf5b7d8d, 0xdf4aafd2df053bda], fw [0xfbf6478cfbe92bde, 0xfbe41940fbdef29f, 0xfb801f95fb675279, 0xfb2ea0e6fa5a3d81, 0xfa4b4cf3f9e261af, 0xf9d89078f994ec2e, 0xf929e42df9157c4c, 0xf8e80611f8b29a4c, 0xf85d3faef8564c15, 0xf7537414f73e485a, 0xf70a325af6e5dad7, 0xf6832bc7f66b2936, 0xf6493f73f6450b67, 0xf59adeb2f5955103, 0xf4f21150f43db18f, 0xf4182b51f3e2b50b, 0xf3db718bf3dae1ab, 0xf379eb94f3708421, 0xf3123a42f30d2be8, 0xf307c9e3f2fe9445, 0xf2e59cbdf2b84577, 0xf29d0cbef273f877, 0xf2729c09f2656b7b, 0xf2115e0bf1f53276, 0xf1bc72adf17fa144, 0xf0f1b071f09e4b4d, 0xf0207fc7f010a814, 0xef8ae991ef5a0393, 0xeebda16feea5d67f, 0xee72ce69ee4257a8, 0xee388a76ee2fba7a, 0xee23707dee0d032c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff951232ff8355f5, 0xff7ee4e7ff7735e0, 0xff5a38a4ff576e5a, 0xff16577efef91584, 0xfea9f131fe833831, 0xfe3c379dfdda8d13, 0xfdb2e505fd276250, 0xfd202e8bfcc37187]]
def HTl6 : List ℕ := [fw [0x697238306685571, 0x663258f063795d6, 0x62aab3305ef741f, 0x5e5e8af05dd4a4b, 0x573f28c05352e4b, 0x51866cd047ae201, 0x473428204464167, 0x43aca4904363264, 0x40bfcd703f8ea45, 0x3e6cace03d49551, 0x3bc9c7d038edc37, 0x36be69403546d8a, 0x346a354033946f3, 0x335d719032489e6, 0x320bd64031993f2, 0x2f16aec02ebddf5, 0x2e748f702dec853, 0x2b7ece5028123ab, 0x26dee22026ac3e9, 0x26064d0024d686d, 0x235271a021c6627, 0x1b7b4d801af3a95, 0x1aa30d50195d193, 0x18a98dd01830329, 0x17e02310179be17, 0x14e48cc0142961e, 0x135b5dd012ae082, 0x120f40e0104b83b, 0x10058ed00f19892, 0xa4c8a700a4291a, 0xa34f8c008b7ea3, 0x6d822e0003bffa], fw [0xd1fef710d0d997b, 0xccc72f20cc46121, 0xcb671510cb60785, 0xc9546ad0c7a9286, 0xc799f000c69f85e, 0xc66d6940c2d259c, 0xc25de370c222858, 0xc2055550bfd3d25, 0xba430b60ba27c21, 0xb8dd5890b78708e, 0xb72b4b50b66536e, 0xb35b9b10b23e1d9, 0xb1817190af8e6ef, 0xaf13f4e0ae196a3, 0xadd60690ad27441, 0xabc86040a812ab8, 0xa53f22d0a481934, 0xa12fff50a05d009, 0x9fe54cc09c2fc08, 0x9c0b58e0949900a, 0x9444c44094192f1, 0x93ecc7008ec124d, 0x8bbd3ea08921297, 0x876f175086a76b0, 0x8332351081e42a8, 0x81af85f0816a47f, 0x7e2821f07c28e1c, 0x78bb81d077acbd1, 0x77205df073a35e5, 0x70c4a8106fcc6e6, 0x6f6be9e06de5b2c, 0x6caaeb906a52833], fw [0x14ab7b5d145f094a, 0x14462d76142f436a, 0x141c89441405b1da, 0x13b2304f137b821f, 0x135f8269132a014e, 0x131fbca0131885d0, 0x13025f2912f757a4, 0x12eb994212e6e483, 0x12e24a2112d730c3, 0x12ca4a2212acf360, 0x12ab3a6d1274d72f, 0x126980a511a600a4, 0x119ed11a118e2532, 0x11842d62117a007c, 0x116f32961150b668, 0x11100bac10f4258c, 0x10f0805510b41c74, 0x10a6d8cc107953f9, 0x1037d9b4101aebf2, 0xffc707e0fd50deb, 0xfb7b1ed0f695a8e, 0xf4ca3600f33902d, 0xf19b2f00f14fec6, 0xf11d7950f11d498, 0xf05aa4b0ee9949a, 0xe948cb00e93992a, 0xe47600b0e3ff4d4, 0xde6478c0dc7b8e4, 0xdbc764b0d8ebef7, 0xd7395d60d6f5f9c, 0xd569b5c0d52c836, 0xd374bda0d34ff1a], fw [0x1bcd2e6e1bb3a3f5, 0x1b8c7c491b888e04, 0x1b7cf7531b0bad68, 0x1af59e281af01d23, 0x1aac57551a93fa58, 0x1a6a35511a2afd47, 0x1a271d7119dd4cbc, 0x19d6da3919d2a3ff, 0x19b1e7f619b1c99a, 0x19a590b91983253d, 0x192d891818ec8594, 0x18cd3acf18c854ad, 0x18b41be1189fe39b, 0x1880c2ad187c027a, 0x185b0591184b241f, 0x183c5aa91801fb25, 0x17fbd9a817f794c5, 0x17e38a8417cd9dfc, 0x179fef1d179d90b7, 0x1797f43517523ec0, 0x1747f625174450ee, 0x171d0a4816decb75, 0x16da785e169712ab, 0x168c618416626dad, 0x1634f0fb161c1e8e, 0x15e0d8a315d7fdf6, 0x15855dc91581150f, 0x157e5a6d155a22b8, 0x15518b5115482807, 0x1536a63414d7a1d1, 0x14cc2d3914c5d849, 0x14b7a9f114b07552], fw [0x22f293d122dae4d8, 0x22d553b422d50dec, 0x22beed2d228f911b, 0x2289c6222256df52, 0x2245a1bb222ec115, 0x2224b61e22235eee, 0x21e8a22c21da9ac1, 0x21c1f1f8216faa6c, 0x21623d13212e12cb, 0x211d769c21147a77, 0x20dcdee620dba92f, 0x20d5beea20cb50f7, 0x20a496a5209f4b04, 0x209ada882080dc78, 0x207bcd5020722b0f, 0x2071c1432068f63d, 0x20125c1e2000dd10, 0x1fdb64301f830103, 0x1f646bb31f4578f5, 0x1f4419641f2c4083, 0x1ee77b471ee76d07, 0x1eccc5081ec7cc95, 0x1e5333b21e34f5de, 0x1dddca5f1dcf25e5, 0x1d33e6dd1d3091ad, 0x1d1b3b3b1d14cafc, 0x1c9a8b4e1c84a6bb, 0x1c60c0db1c491251, 0x1c480bcc1c3d2d10, 0x1c3363b51c29b8eb, 0x1c183ba11c06ac21, 0x1be79c8b1be3e200], fw [0x2b4daeca2b186e5d, 0x2a3d38ac2a1e276b, 0x29e3a94c29e33e17, 0x29d45f3b29917a84, 0x298450d229554d9f, 0x291bf07a29180313, 0x28a07173289f33f2, 0x2875b117286bc0ff, 0x2865e064284fd9fb, 0x28410e6d27f6337f, 0x27a027f42799bff7, 0x27635c5327583bd5, 0x274b418326f73ebb, 0x26f23b8126de0f38, 0x26ac55f3269bc108, 0x268603e02659e40a, 0x2637dfc72612f798, 0x25e4910025b9c15f, 0x25b69ff725b13d72, 0x2594d73c2584ac7d, 0x255603412552ccb5, 0x2535ba3a25307f32, 0x250f86c324f8ce5d, 0x24e4071024d066b3, 0x24cc788624a9bf24, 0x246c1d12244cdf7b, 0x2446cee7243c35b2, 0x2430e87724280833, 0x23b5f0b023b02df9, 0x236da8622356a85d, 0x23544ce023138d00, 0x230d2db22303c076], fw [0x337836a1336f9296, 0x336e949f3357d620, 0x3311b375330de43d, 0x32ffd32232ab9ffb, 0x323f223a3230fd19, 0x31f0af9c31d6f193, 0x31cab04431c2d1ec, 0x31c0c95731be4e1b, 0x31ba5e5c31b7ad8a, 0x31a71da63179ff02, 0x316109073111246e, 0x3107252a30ff6174, 0x30f5589b3098ad6b, 0x3056450c300f7dea, 0x30007ba92ff7f111, 0x2fd0ecc52fce00ad, 0x2fc751732fc19cf2, 0x2f7b85af2f67aed1, 0x2f6704d92f4f966b, 0x2f37fb352eed398d, 0x2eeca2fc2ed6a81e, 0x2e5bead52e4852c8, 0x2e3531812de3b466, 0x2dc5ea3f2dbdebc2, 0x2db059c72da87858, 0x2d5616cd2d4f9eda, 0x2d37bab62d28314f, 0x2d12e7be2cfd54d3, 0x2ce942d62c2ca9da, 0x2c1d80672bf0e74a, 0x2b9d0fa12b978460, 0x2b7093d62b5014c4], fw [0x3a21185c3a02a17d, 0x39fde71739f39985, 0x39c2e3d439be1250, 0x39ae7e6f39aa4835, 0x39896dd0396aa159, 0x395090fa39480fff, 0x3927570439076489, 0x38cae5d63880c4ca, 0x38775dc4384af640, 0x380faae9380eb763, 0x37eb881837d6f488, 0x37d559d637cd89fe, 0x37a66b91378d355f, 0x3780b2ad376d0a35, 0x3763214d3758eabb, 0x3737948437065933, 0x36f1353436bd5ee0, 0x36b1ea6336a25733, 0x3681b3a336594d9b, 0x364c09dc363b09c2, 0x36304c2b35fbc8d5, 0x35e06fdc359ebe44, 0x357dabb6357b4776, 0x3558b9453546649d, 0x34edd2ee34e9cc89, 0x34c64f4134940854, 0x346a725b346165ed, 0x345e29803457ebef, 0x34459a6a34327014, 0x342afdd034280e3e, 0x340a31ec33ea6a66, 0x338c11903379ac4c], fw [0x4269e3734241c458, 0x4221340c421efd57, 0x41b4e51841adceee, 0x41905d2f41499e8a, 0x413562424132547f, 0x411b0d5640d8cbc5, 0x40be636840b223cc, 0x4056378a4028f0c6, 0x3fe66c623f73481d, 0x3f72b9ac3f66f5f2, 0x3f4b88a23f31e38a, 0x3ef818773ea2279c, 0x3e6f03ef3e5acce8, 0x3e0540ec3df82f0b, 0x3df1c9123de9597d, 0x3dcd60cc3dbf5b7e, 0x3dbf36a93d6e95b3, 0x3d5a8d0e3d4ce853, 0x3d4620783d1dd5a3, 0x3d10be813d0c180e, 0x3cf0ae0e3cdaa0a2, 0x3c8740c43c8598b8, 0x3c82e4ac3c7fef7e, 0x3c6f34663c6202bc, 0x3c2cbc6b3c29ede9, 0x3c28e5903c1fb002, 0x3becfe423bde866c, 0x3bd956a43bd37609, 0x3b7fc8b73b429bb8, 0x3b1c8fdc3aadf53f, 0x3a99c8f63a6b9e8e, 0x3a4618123a247145], fw [0x49a338d549a2d2d5, 0x49963488498c73ae, 0x496a3729495ff9e5, 0x49557005493de505, 0x4939657449370134, 0x492204484918c032, 0x49021e5b48f48774, 0x48eaa7a948e8dd1b, 0x489993b148986197, 0x488cdb2b488208ff, 0x487765084845d490, 0x483665e7480723c7, 0x47d8080047d047c1, 0x47cc18ba47af2e4d, 0x4758e3d14734ff75, 0x4733f05f46eb1730, 0x46cee2f146c38fb2, 0x46b1d8df46abafe6, 0x4681c4c946612b7a, 0x45fadbf8459224df, 0x4581ca5a45606b9a, 0x4503ac3d44f4495a, 0x44ebf56e44eaa289, 0x44daa22744d5b372, 0x44ace014447d46fe, 0x4473511e4472ef4c, 0x445a32ea441e731d, 0x43df101f43da408c, 0x433ccd99432bf116, 0x432b81434302d83e, 0x42cb34b0428e7b06, 0x4281ff2e426a415a], fw [0x50a30612509d6f84, 0x5070a68b501f61c2, 0x50110d134ff24cb0, 0x4fefa5cc4fe8b80a, 0x4fe876294fdb0b42, 0x4fbeb95e4fb2fe00, 0x4fa8b8004fa890fb, 0x4f5367814f3ea90f, 0x4f2edb284f1b7f41, 0x4f0ec06c4f010468, 0x4ed7e2ef4ecdeaee, 0x4ecd27d64e907500, 0x4e79f2094e4b84ec, 0x4e24ad794e168c11, 0x4e1593f64dc52005, 0x4d6c2b694d6a7543, 0x4d6671da4cffa354, 0x4cb08b854c886b57, 0x4c87399d4c76ef4c, 0x4c3c79a64c0f2acb, 0x4c06fe664bebd05d, 0x4be8cce84be6197e, 0x4bcb64a74bca7121, 0x4bc900674ba9df4e, 0x4b941d8e4b92ae46, 0x4b7940bb4b74b3d7, 0x4b1408324af34e42, 0x4ae5e59d4a6da421, 0x4a6ce8ba4a4b9a07, 0x4a23d9924a16bbbd, 0x4a139e1d49f70a47, 0x49b7829349b34b79], fw [0x582d6d96582c44ca, 0x58191d5a57f761f1, 0x579ed042578ea045, 0x57800d7057774c95, 0x573246c956e6587f, 0x56d7b2cc56d73054, 0x56c3c09056c2cd0a, 0x56b7e4f45680e9a4, 0x560423a955ebaa2b, 0x55e5be5c5556ff69, 0x5552ebac553390fe, 0x5532470b5506af92, 0x54f01f8e54ee0e3d, 0x54cbe26c54acf4b8, 0x5483c3515459c64e, 0x5457d4e75452f9dd, 0x543aa2ee54377f71, 0x54244cba54171dae, 0x5411f148540a8493, 0x5402a20653ad1cdc, 0x53a4c8f753a1e895, 0x539ddd5c53595b80, 0x52a13bfd527a755c, 0x5278728852728281, 0x5259edb552485dd3, 0x51e3842a51e14020, 0x51c6951f51a65e24, 0x519cea90519a7622, 0x5184eef7516a48cd, 0x5100cf8350f26a21, 0x50da135650d98f61, 0x50cf90b550c65fbc], fw [0x5eddb9bf5ea0dd2b, 0x5e9dfb965e92330a, 0x5e718dde5e3e39b9, 0x5e02a1825de0c601, 0x5ddfa9265d9442fa, 0x5d4e02375d231996, 0x5d064a755d052f47, 0x5d0194265cf99ec3, 0x5ce867c95cccc5ad, 0x5ca496d95c84ee56, 0x5c735b9f5c1c420e, 0x5c161b655c11404d, 0x5c0a80635c05fc13, 0x5c00a4bb5bfd5b1b, 0x5bbe15445bb62aa2, 0x5ba4d0b95b927916, 0x5b8eb6495b3be790, 0x5b39ae5f5b288525, 0x5b1618635ae446b1, 0x5aa113e95a87f1dc, 0x5a878bb05a6769a4, 0x5a5124a75a3a1276, 0x5a0f693659fba00f, 0x59faac89599f2574, 0x598ecb1c597f3b91, 0x5962e7b75954bfad, 0x594e032d591fb435, 0x5905b6d958dd98a5, 0x58da3c5d58a7af2c, 0x58997138588e3e2a, 0x58898660587bf1cf, 0x585ad5cd582ea90a], fw [0x662328f3660ff5d0, 0x6603d2ee65fe02e5, 0x65c02d3f65a77e57, 0x65a4c8cd655fc58d, 0x655474dd65510cda, 0x654aea4965418009, 0x64e029b864bfa866, 0x64ad57a8645d6f4b, 0x644a938264478c78, 0x6436d7906433e39b, 0x63edbf4d63e351d3, 0x63d80d2f63cc0aaa, 0x63ba581663b7c1e4, 0x63b6b455639d77fe, 0x6389740e637acab0, 0x636eb7be630734de, 0x62d4f28e62c33c93, 0x62a820f862a2753d, 0x629bea3462781e8c, 0x6261e68162073eaa, 0x61c28b6a61c226ec, 0x618754aa60e3b703, 0x60b63e40607a7bf0, 0x6074bca8606783fc, 0x602d6e6f601dd261, 0x5fee43a45fcf22fd, 0x5fc728155fafaed7, 0x5fab6a645f9c21ae, 0x5f9aade85f99ba62, 0x5f8c30555f8b9df6, 0x5f6639735f65990c, 0x5f62a5905f232cd8], fw [0x6d3af54f6d2a23b4, 0x6d0deff46d03e11a, 0x6cff9a936cc17097, 0x6c9e1c136c9a1d79, 0x6c888f986c8398da, 0x6c7a51296c611e9f, 0x6c47d2026c3c487e, 0x6c3ab6a16c2ccd83, 0x6beee2596bc8afc4, 0x6bb56eab6ba0a49d, 0x6b9b033b6aee67cb, 0x6a63b5fb6a3efa48, 0x6a3981a16a217ff3, 0x6a15de286a02cc5f, 0x69e1f59f69a047ba, 0x697f185f697add0b, 0x69793fb2696ed216, 0x696c9bfd69561787, 0x693f04e46923a4cb, 0x690ea56a68fdd92f, 0x68e0cf4268d6a002, 0x68c81ad968c42688, 0x68c08151681d78c6, 0x67e0067867dfe472, 0x67d2d76c67b19361, 0x679cf2c2679c0258, 0x677fde4967518e4a, 0x67246df3670c9a4a, 0x66f5a64166f1b940, 0x66e9b3ec66dd0d4f, 0x66d5ab47669dce89, 0x6698f607663b5c54], fw [0x73ab619373814d20, 0x73775d10736a1e71, 0x735695297352e838, 0x733620ba73308ef3, 0x7314a6d572eb9518, 0x72e702ea72e55562, 0x72d075a472ca83ee, 0x72c59f2472b5d9c3, 0x729240d37278b829, 0x727287837263fb54, 0x724d86e77221effb, 0x7220fc7571cd3bac, 0x717ee84271532639, 0x7149d996711bfed2, 0x710f008b70fc8240, 0x70cc5fea70c0e905, 0x70a42187709edd98, 0x709727fe708ff2ab, 0x7073e01a70661a55, 0x70301f087002b06c, 0x6ffc3d676fe3153a, 0x6fccf4826fcbdaa4, 0x6fc05c406fbc5e79, 0x6f9bbc1e6f7a7563, 0x6f536fca6f1e12da, 0x6ef7a14e6ee12060, 0x6ec6fe976eaecc71, 0x6eabcafb6e6713a7, 0x6e5adca26e54961f, 0x6e0cde656db0d99f, 0x6da04c316d94e51e, 0x6d8200956d555ec5], fw [0x7b4d07767af42517, 0x7aa56daa7a923749, 0x7a9165057a737d73, 0x7a6c10ef7a5f9612, 0x7a4bd77b7a44b2fd, 0x7a420f9c79f4183e, 0x79effd3779d82056, 0x79cbaf8e79aa9bbd, 0x79a78bba793c9fcd, 0x793a8bed7932ec6e, 0x78ffbab978fb85f9, 0x78e7beb678d4330f, 0x789be376787f2956, 0x786c383f7808f9d1, 0x78064d407803e900, 0x77f5104277f2914e, 0x77e63fc677e3445f, 0x77cf062777ca14dc, 0x77aa52c877a245ae, 0x779bdf9877767478, 0x776543fc774ef0cb, 0x76e5937c76d54a0e, 0x76c81b0276a810ed, 0x765e2efb763bfc95, 0x7633d84a762f199a, 0x75adc54575279fe9, 0x751ce80375170605, 0x7513e4807503e7d9, 0x7500f53474da2344, 0x74c7c3c474a2c25c, 0x73f9b9e773f0a4dc, 0x73ce4ed573b8a0c7], fw [0x82eaed3782ded914, 0x82cfdde682b41bd7, 0x828708cb826a862f, 0x825c67b88222cd65, 0x821a1c1f81fb65cb, 0x81b5f1d381b41519, 0x819e13d881568ae4, 0x81547e5f8151488f, 0x813d67a7812cf65d, 0x8111188380e5dd72, 0x809caada80323767, 0x80199af17fbc8b07, 0x7fb62c9b7fb2917a, 0x7fa571ca7f99651d, 0x7f63422c7f237cec, 0x7f11df797f015f33, 0x7eb55df57ea61f7a, 0x7e759fcc7e5f800b, 0x7e4e88b47e277e4d, 0x7df53b5f7dd9f4b1, 0x7da8da3d7d96cdc3, 0x7d7062047d68e31a, 0x7d54ad797d4dcb29, 0x7d2a8bd47d1fe730, 0x7d0753507d0221fb, 0x7cebae637c93636b, 0x7c7fe0467c7c3b0f, 0x7c724f6b7c6b6ed4, 0x7c5daec17c554bf4, 0x7c52688e7c3038e5, 0x7c2c7f757bfd124e, 0x7bb6b42d7b6e9d60], fw [0x88e6ce6788c0f324, 0x88bfa19788bcaef2, 0x88664aa288580298, 0x883c6a248838ff7d, 0x8836ee90882a1116, 0x880217c687f4e3e2, 0x87ecac1787df668c, 0x87de730687d56aa9, 0x87d1e1c387b573a5, 0x879b216a87919dee, 0x877496f887476a2b, 0x874475048715b270, 0x86e4ef9386c2825b, 0x86bd3a89869e37cf, 0x869bccb7868158e2, 0x86674d1a86455eb7, 0x86232ac5861fb512, 0x8619939586154eb2, 0x85f097f885a24366, 0x859dc993858b8ace, 0x8582c1a58580cae0, 0x8578795485504d0c, 0x854b0319850edff7, 0x84fc856284bc1a6a, 0x84b4cc98844cdad1, 0x842d593f8425d5d4, 0x841cfeba841aba9d, 0x84088a848402a9e9, 0x83fe929083fb9ffa, 0x83baf60983b6711c, 0x83a3aee0839ec4dc, 0x83879462832b0544], fw [0x90e0707390d42676, 0x90c3bf7190b05d19, 0x90a746779074da49, 0x904c26359038bd43, 0x90073be090065c19, 0x9001bfd68fdb2108, 0x8fd065718f8115d1, 0x8ec34def8ec13630, 0x8e817c2f8e6f77e9, 0x8e5275598e3280d8, 0x8e1936368e17dc11, 0x8dfe5ab78de8c22d, 0x8de113188dd5a586, 0x8dafd1fc8d66557b, 0x8d5f71438d485cc9, 0x8d428b4c8d0ab9c8, 0x8d0535348cea7ef5, 0x8c7fabd18c731e18, 0x8c5cde878c39e8f0, 0x8c1fcf6a8c09746c, 0x8be51eb68bda32e8, 0x8bc6868f8b7523dc, 0x8b5c128c8b51a0ca, 0x8b3d35e28b2161fb, 0x8af315b88ad4f813, 0x8aa446ed8a91005b, 0x8a8704bd8a2f51ee, 0x8a29aab88a0f3070, 0x89c992a3899ab140, 0x8986a89b89649622, 0x8942823f89320839, 0x88f2b38688ed9748], fw [0x96acee4496aab73b, 0x969fbf3896936b04, 0x968c278495c2f03b, 0x95b87fdc95b6db5f, 0x95af4a3e95a6710d, 0x95a37cd09599a923, 0x959652b6958f37a5, 0x958369f695769c78, 0x955ef4f0955e016a, 0x954dc2b7953dc5fa, 0x9524ae70951d3446, 0x9516217495003638, 0x94d96a8794d3b0fa, 0x9486de8b94655c29, 0x944ff07a944cc0e3, 0x944ad03f943f3562, 0x9430573d9423eceb, 0x93d20d7393b4204d, 0x93a5806393a2666a, 0x939fcd0c93943fd8, 0x936549379361beaa, 0x934f014692d135c0, 0x92adcf8e929c6f3b, 0x9296942d927cd7f8, 0x923d1cf5923b9f8a, 0x9216190e920ab98c, 0x91defda091996b09, 0x9179b4cb915fc9c5, 0x91568c789149594a, 0x911810fb91106737, 0x90f7723990f30da1, 0x90e9406f90e83395], fw [0x9e6a575d9e625c75, 0x9e48fb699e48c6e0, 0x9e1808729e021041, 0x9ddf56df9d0b837a, 0x9cfc02ec9cd9c631, 0x9c9d21be9c894671, 0x9c8560f69c66b351, 0x9c5b99119c45a227, 0x9c3ec1189c23bf4a, 0x9c176ca69c07dd1b, 0x9bedb3b99bda9a26, 0x9bd3fcd79bc269ba, 0x9b98bc0a9b8e5863, 0x9b6350459b569078, 0x9b4d57ac9b0df5a7, 0x9afb823f9aa942a3, 0x9a78f4479a29eaa9, 0x9a042a0d99f7210c, 0x99eefe5399d4e2bf, 0x99bae85399b14cc3, 0x99a449ea999690d0, 0x998f915c998c2272, 0x997b509199343312, 0x991bdf2f98f9f56c, 0x98f5c16098ee6945, 0x98e5803298b898be, 0x985eb164984606fc, 0x9816ad5297f52a7d, 0x97f1ef9897db8d36, 0x97bae89597b4e52d, 0x97299fcc9726e8d2, 0x96ee678896e5f10b], fw [0xa7082fb3a6eb803d, 0xa6e60886a6aa98da, 0xa6a0c1bea67df807, 0xa6676e70a641cff3, 0xa6381ef4a6066d2b, 0xa5f75948a5e68d0d, 0xa5c4fba9a5a9ac7d, 0xa5840729a5715030, 0xa50eef21a4d3cab9, 0xa4c1f4d1a4a56b82, 0xa4a3ed53a47ec39a, 0xa44ac876a4104f26, 0xa3faf9eda3889abc, 0xa3578a3ca320f0fc, 0xa27cefeea252f644, 0xa2340beea22f9ae0, 0xa21bc43fa20aee9d, 0xa2082453a1c70d77, 0xa1a9cb7da19ee8fb, 0xa18571b6a183f38d, 0xa17ba9c5a1257101, 0xa1206189a1092cd2, 0xa0f41da3a0beb5af, 0xa08b430ca0221e6f, 0xa005aacd9fd81849, 0x9fa9fef29f95eca6, 0x9f8dd0d19f742780, 0x9f7109539f6d2c30, 0x9f55dbe49f51a5aa, 0x9f30cb459f1a28bb, 0x9f17cc4a9ea6fd85, 0x9e99e1d79e9390ae], fw [0xae874cedae798e2f, 0xae25d6a0ae15a9c3, 0xae0d0fe0adf7282d, 0xadece1ebadaab811, 0xad75352aad024807, 0xacfc3ac5acf2b187, 0xacd8fd5dacc2232b, 0xaca5652bac764066, 0xac6e0b22ac486dfa, 0xac1d34f5ac0f82ff, 0xabf773a0abef8b92, 0xabdcf096aba23b7f, 0xab9acef3ab9722d5, 0xab916280ab61e2a9, 0xab4cc812ab454d18, 0xab3d23e3ab33cf2b, 0xab1a71d1aaf7f42c, 0xaae30761aa9da96b, 0xaa9063cfaa429b42, 0xaa1cf104a9d343b0, 0xa9c5d092a9725576, 0xa96e37dda964eff9, 0xa95e4cd1a94af163, 0xa9361364a8fc7e7d, 0xa8f65c0ba8d34e8b, 0xa8d1db32a8aa1452, 0xa89f2995a898975a, 0xa82976a8a80baa38, 0xa7fc006da7faef20, 0xa7c24daca7918290, 0xa7613a21a749e8dc, 0xa723f876a71d7868], fw [0xb6f032b6b6825b71, 0xb63becf4b5ed3ba8, 0xb5d62c65b5823314, 0xb56df6ecb55e7d4b, 0xb54fee70b54e40ae, 0xb52d5131b5135cf1, 0xb4ec83b4b4e60684, 0xb4e1499fb4e12abf, 0xb4b8c68ab4967fd1, 0xb48f2f22b47ee567, 0xb47705e2b47581f4, 0xb464cf91b45006b2, 0xb3ca371bb3c1bd5a, 0xb3a491b8b3627a12, 0xb331986ab30ddd3d, 0xb2f34b09b2e98043, 0xb2cd7b74b2ad2672, 0xb291aad2b2547c2e, 0xb24f4a6cb2360e90, 0xb2170971b203a8cd, 0xb1cfa24db1b41db6, 0xb1854b67b1723384, 0xb1493b30b145eb28, 0xb1376dfbb11b2476, 0xb0efb531b0e88f7c, 0xb0c3e117aff2f69b, 0xafefe4fcafde004f, 0xafb2c53eaf9ca515, 0xaf5ea141af4dc877, 0xaf375d8faf02e1a8, 0xaee859adaeb73bfd, 0xaeab0157ae8b303c], fw [0xbe98527fbe72f565, 0xbe68f703be47e44f, 0xbe10069dbe0f605d, 0xbddf2466bdd3d3ea, 0xbdac7f93bd6b46bf, 0xbd222138bd1aeb45, 0xbd19d516bcfab46b, 0xbcb8383bbc71f2a3, 0xbc6cb6a8bc533aa6, 0xbc333d47bc2d7047, 0xbc178d74bbffdf4b, 0xbbb796e9bb7e076a, 0xbb72ab08bb7182cb, 0xbb59750abb563536, 0xbb514dc5bb3802ab, 0xbb1fa0eabafa4921, 0xbaf9b7cebaf8b395, 0xbac595ddbaa739fb, 0xbaa1c888ba804956, 0xba39b1c5b9d99994, 0xb9d8798db9d7b221, 0xb9a9ff7bb9a246cb, 0xb96e3506b9471c18, 0xb9268458b8e9b196, 0xb8a313fab88b3197, 0xb84034f9b7f64932, 0xb7a81239b7a1db9b, 0xb7a06a31b78c8963, 0xb76508d9b75c3151, 0xb741a91ab725a0a1, 0xb7254366b706e258, 0xb700edceb6f39c85], fw [0xc5396c2fc5169964, 0xc50457f0c501ffd7, 0xc4df0baec4ca8a4d, 0xc4c035e1c4bbebf1, 0xc4ab6eefc49aa2b4, 0xc46e1d0fc45f8316, 0xc438fdf3c40c0b74, 0xc4063bcfc3eb446e, 0xc38ed74fc35d51f2, 0xc35c4510c35000f8, 0xc346a8fbc31a5aff, 0xc2e8e334c2c20b69, 0xc2a3bee4c29dde49, 0xc248d14dc245edb7, 0xc233b6f7c1f24072, 0xc1b23cf8c17048b6, 0xc15d8817c145ad1d, 0xc1448e02c1397d9f, 0xc12d70c1c0f9c434, 0xc0f9890ac0be01c5, 0xc0af84e4c0ac48c7, 0xc09e11e3c0981bd5, 0xc097e6e0c0678da6, 0xc029e579bff971d4, 0xbff1bf44bfeaeede, 0xbfe7709abfe41440, 0xbfe2225abfdd4f03, 0xbfdc30b9bf58f285, 0xbf4c54fcbf2f1349, 0xbf218f46bf1b6c3d, 0xbf0a775dbef7cd43, 0xbedc3435bec5a73d], fw [0xcc60e15ecc29c4a3, 0xcbfc373acb95994c, 0xcb323c24cb297e33, 0xcb1aa05ccb17eb0f, 0xcb008fefcaa4a8cc, 0xca75a0baca754da1, 0xca73b977ca734b00, 0xca5c23bcca54b51d, 0xca2d3c4eca1bbb85, 0xca1a3f78c9f1f0f7, 0xc9f0fd71c9d4f5ca, 0xc9c2aac9c9bab618, 0xc99d3ca8c95e11ca, 0xc954f97dc945dc13, 0xc9367926c919da92, 0xc8df4be1c8d9b0d5, 0xc8b82996c89546f4, 0xc86f84e2c835c394, 0xc8011adec7ffe1f5, 0xc7ffca82c7ea290b, 0xc7cb509ec78b954e, 0xc788cba8c77d2e7a, 0xc7741863c76d368d, 0xc75493b1c7434da8, 0xc71e33d0c70190d6, 0xc6b1215cc6a9ed3c, 0xc6a25245c67bcbf7, 0xc650d3dec5d80e1d, 0xc5c843a3c5ac5a32, 0xc59f95e4c59076f7, 0xc577b0edc569bd90, 0xc5695d77c539ec8d], fw [0xd419de6cd3f8476e, 0xd36ff1cad3661667, 0xd365d288d35f39f6, 0xd3559ecfd33a9389, 0xd2fde3a5d2eb8505, 0xd2dd4904d2db11e6, 0xd2ccef89d2902af6, 0xd28160fbd228ac6a, 0xd224b0c1d2168fb9, 0xd20f9e95d1af3af4, 0xd1a72dfbd1613c19, 0xd149d7bad11d68b2, 0xd1102ddcd10ca0c9, 0xd0d6a503d0b11b21, 0xd0a92845d09b6704, 0xd04e39add04ce117, 0xd03a00dcd0349f69, 0xd02815b1d01c5f03, 0xd01bf03ad01b38c8, 0xcfe92a05cfd34732, 0xcfbd51ddcfb3455b, 0xcf3a59e9cf223a80, 0xcf152ec8cf0e0e37, 0xcedd07cecea94276, 0xcea27040ce8448bb, 0xce67dec6ce62d472, 0xce30e4cece199387, 0xcdff09a0cde4b416, 0xcdc4d63bcda8f180, 0xcd4ff3c3cd4cdea6, 0xcd290674cd1357a9, 0xccb8b25ccc6aa093], fw [0xd9839534d96e14d4, 0xd92b0266d8fbe6fa, 0xd8f0816dd8e54692, 0xd8d636ded8a8a884, 0xd88079edd8640ad7, 0xd85bc841d8427c1b, 0xd83c768cd829d6cd, 0xd81ff935d817d92f, 0xd7f9a7f0d7effcea, 0xd7c8d95ed7ad0661, 0xd7a1817fd782e67f, 0xd76437b2d75d944c, 0xd7489cddd728314e, 0xd71e4c84d6e5d4c6, 0xd6d89204d6c8fbd3, 0xd6c7d6ecd6bc9d29, 0xd6137766d61046f8, 0xd5fadeb5d5f8211e, 0xd5ef70b5d5ca2350, 0xd5c43f7dd5bfc796, 0xd5baffc6d59f0f13, 0xd57aceb7d5643321, 0xd55e23c6d559d74a, 0xd550cd53d54d18d1, 0xd53cf538d53a6fd4, 0xd52c0274d51bcaf9, 0xd513602ed5108e84, 0xd4fc4152d4d92526, 0xd4cccd80d4bbaf5f, 0xd483fdc0d4651b0a, 0xd4591641d453d593, 0xd434dd83d420e649], fw [0xe0364b9ee01f27ed, 0xe0091f3ce006f387, 0xe006ef8cdfed9346, 0xdfe4bbd8dfc12275, 0xdfb75d91df70f40f, 0xdf679383df190e7f, 0xdee1e962dede6d9b, 0xded99b84dec88ac8, 0xdebc49adde8bf0cd, 0xde0a725eddf32bc1, 0xddadaab5ddacb72f, 0xddab4675dd9216f2, 0xdd8423c9dd766fd6, 0xdd76639cdd58f666, 0xdd52c2a1dd4c6826, 0xdd1d0caadcfeda4d, 0xdcf64e40dce973ca, 0xdcd59450dcc984e8, 0xdcbcd766dc8b7f2d, 0xdc4ffd43dbf8d44e, 0xdbdcd61edbd46ad2, 0xdbcf00ecdbce938c, 0xdb74305cdb582636, 0xdb528d8adb3e64f4, 0xdb09848cdb01e7b1, 0xdafb0640dad07cd2, 0xdac5938ddabd4c0a, 0xdabbd600da9776a5, 0xda950f8eda6f3137, 0xda6f2139da06f092, 0xd9f9a64cd9e969d5, 0xd9d640bad992e1f3], fw [0xe7b4012ce75a9c88, 0xe7495c9be722208a, 0xe71f1a63e71d74a6, 0xe6faa454e6f2d7ea, 0xe6c45f4ce6b99d63, 0xe6934eebe6314421, 0xe5ce673fe5a13dbd, 0xe596b65ae54dbd70, 0xe54139d1e53bf61e, 0xe532b522e51f8f3f, 0xe4efc8f4e4eed56e, 0xe4e43538e4dabac4, 0xe4cf9fc8e4c85a87, 0xe4bbe753e4a33dc6, 0xe47c594ae45cbb6a, 0xe421460ae41cfd41, 0xe417b28fe3ac03c5, 0xe36eff19e34c8edb, 0xe3491929e328b547, 0xe30b5d8fe2f613a7, 0xe25b6581e204169f, 0xe1fabea2e1e3523d, 0xe1de131ae1d28c9a, 0xe1b411b6e182e55c, 0xe176a491e168594d, 0xe159c402e159311f, 0xe1494fd3e120c88b, 0xe11c3238e119f457, 0xe0e9647ee0e7cc9e, 0xe0a37031e088b856, 0xe070555ee06c0023, 0xe03fa9e8e03eb662], fw [0xeedbaee5eecbd3ee, 0xeeb4ff9ceeb4eb0c, 0xeeaed07dee527fbe, 0xee4696a0ee34c9b7, 0xee205085ede3f88f, 0xedcc862dedcb9db0, 0xedbe3d37edb290ed, 0xed86dc5bed787942, 0xed29ce92ed1f1920, 0xed1e3014ed1bf46d, 0xed1aa188ed146641, 0xed06b494ecad45fd, 0xeca2ee4beca1fac5, 0xec89bec8ec64016d, 0xec4e39fcec440a7b, 0xec2e6798ebfe35d9, 0xebcad7e6ebc2c6b2, 0xebc0fa89ebbf352e, 0xeb87817feb735c22, 0xeb354a33eae1a35c, 0xeadb03f7eabfdeb3, 0xeab28df1eab0df49, 0xeaa16b06ea4aef36, 0xea2e2bceea1363c8, 0xe9f55b55e9b4a596, 0xe9ac9a00e9628ed3, 0xe962537ee931d522, 0xe92cc94be91aa87a, 0xe908d28fe8faf4bc, 0xe8c77335e8863689, 0xe877691de82f0c76, 0xe7f41458e7b4971d], fw [0xf71c0850f700cc41, 0xf6e7dcfaf6d1abe8, 0xf6887246f684048f, 0xf67b83ebf654a87d, 0xf5ef9bb0f5eb1b9c, 0xf5dbc52ef5c8fb26, 0xf5b851dff57decdd, 0xf5415f10f535c7fc, 0xf511f5d5f5001a27, 0xf4fafe73f4b7389c, 0xf45843d7f43cbf40, 0xf416f611f3f2055c, 0xf3d9de4df3c6c901, 0xf3c2a94af3a07b92, 0xf39876e3f380468a, 0xf36fc506f316bea3, 0xf3123a42f2deb716, 0xf2d017b6f2c18445, 0xf29fb129f27f3d5c, 0xf26c7cb5f267d5d1, 0xf2656b7bf25e55dd, 0xf20b66c5f1e742cb, 0xf1aee57ff16de404, 0xf1654744f148bf31, 0xf118dc1af10fee77, 0xf10e7c5ff0c88d42, 0xf0a6cfd4f08aad3d, 0xf0314cc8f0207fc7, 0xefd132d1efc1ef34, 0xefc0b670efb51977, 0xef956c68ef8ae991, 0xef665cd4eefa1eb2], fw [0xfef103f1fedbdc30, 0xfeb611d1fea02efe, 0xfe8ee367fe574619, 0xfe081ff0fdfc4645, 0xfde21694fddbfb1d, 0xfd94fca5fd8db12b, 0xfd82eaabfd67b057, 0xfd6570e6fd62f0fa, 0xfd5d7126fd529675, 0xfd3137b5fce107dc, 0xfcd0add9fcb377a2, 0xfc97d95afc832cf3, 0xfc544bb9fc4d3e77, 0xfc471cadfc19b8fe, 0xfc0b5b0ffbdbffba, 0xfb952130fb80dd01, 0xfb538dbffb2873b5, 0xfb26f706fb260380, 0xfac446c4fa9efb36, 0xfa94cba8fa8adb34, 0xfa4f08a9fa4ee0a1, 0xf9970e73f994ec2e, 0xf98a20fdf989388c, 0xf8dca8a6f8c41e9f, 0xf8b454dbf8b1fb61, 0xf8967482f8905d9f, 0xf82f955ff8222a7b, 0xf7e2fcfff7df180d, 0xf7dc43e9f78be8aa, 0xf779ffeef76cacb3, 0xf73e485af73d2d2c, 0xf725dce0f721a6a6], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff5f791, 0xffacc0b4ffaac2c2, 0xff9ce4d5ff794ed9, 0xff46aea9ff321487]]
def HTl7 : List ℕ := [fw [0xe9f98520e9a3556, 0xe6624a40d85883a, 0xd1fef710cd235ec, 0xcc694210cb60785, 0xcb382580c3f63b4, 0xc29f5ab0c1f880f, 0xc1d51f60befbadd, 0xbd45ac40bbf5b63, 0xbae8f280b91853b, 0xb8755fb0b78d0d2, 0xb74dc810b71374a, 0xaa2b0a50a4da8bb, 0xa4cb85109bd5043, 0x9a65c3a09a26f39, 0x8ec124d08c0abc9, 0x85834500801c2d3, 0x7f6cdf007f23602, 0x790dfb106fb497b, 0x6ed731c069e7546, 0x69407cc0650c10e, 0x63a2a070636ec18, 0x62b80a90558d6f1, 0x54f8910054ca02d, 0x50fcaa80491aa4c, 0x44641670366f439, 0x31839f502de2468, 0x29ef99d0297201f, 0x26064d0024cd7a7, 0x2135b8901bb032a, 0x195d193018e6fb8, 0x142e90300c735ae, 0xa34f8c0044f8f3], fw [0x1ab703391ab49ef9, 0x1a93fa581a7fbc20, 0x1a6a82791a5b08c1, 0x1a52fba719ffa6c4, 0x1958c6e6192d8918, 0x185e7b3e17c9286e, 0x17c7bbfe17c49a79, 0x17b49dd217b1ab2d, 0x177879bd16b7b74c, 0x169712ab16924ef6, 0x167f04ce165c178c, 0x161ad46a16074b22, 0x1589185a157be94e, 0x15296e2214fe3ce0, 0x14d2a5f414d1b26e, 0x143119ff142487e7, 0x13fa8f8f13719efe, 0x1354d7801347ddf7, 0x1340a8a41316d04e, 0x12ca4a2212b36665, 0x12acf360127c909d, 0x126d14721191d659, 0x117a007c1177b490, 0x115f826a115c80f4, 0x1117c9a010bd945e, 0x10618f9810459b17, 0xfebab480fdad9ad, 0xfbea5ed0fb49713, 0xf7226900f4ed20c, 0xf344ed30f11d498, 0xeecfe770eeb6c9a, 0xedd837c0ec4cf65], fw [0x2774c170276cd063, 0x26f23b8126de0f38, 0x2673c7a7266bac02, 0x26672715264f7ad5, 0x26384a5b2637dfc7, 0x25dbbb3d259ba330, 0x2594d73c251b3c28, 0x24d3835e24cad218, 0x2464cb122401fe88, 0x23ee1da02396936b, 0x234d60d322e2ed60, 0x22ca50ea2266e294, 0x225627c3224a1b16, 0x2224b61e21c1f1f8, 0x21b2152c216613ee, 0x212e12cb20f7e56c, 0x20d83446204783bc, 0x200563721fdb41cd, 0x1fb809491fb2d7f4, 0x1f4419641f30963f, 0x1f2305641ee0eede, 0x1edd356e1eadc847, 0x1e69fae71e676a26, 0x1e4d33691dfdbd6f, 0x1d42ed421d24336c, 0x1d104c0b1c9a8b4e, 0x1c88d64f1c7c6587, 0x1c5841b31beb41e6, 0x1be3a2671bb5f047, 0x1bb070b21b84e908, 0x1b4c996f1b2fdf4f, 0x1b1cee381ae40731], fw [0x342a6ac434107fbe, 0x33e8155433c8c6f4, 0x33c11d303374756a, 0x3357fc70328bd701, 0x323f223a317403e8, 0x3171ec2931323228, 0x3130a64431032b52, 0x30c9ec2f30c8920a, 0x3099782630139811, 0x2ff341452fcbdf47, 0x2fbb6fc12f3061ca, 0x2eea9ee92ed08563, 0x2e95d4af2e8eef54, 0x2e8ae8e12e773c88, 0x2e25d9d52e0cc885, 0x2dedebdb2d85ae0c, 0x2d41b6542d37bab6, 0x2cda60b12c7a489c, 0x2bf338382b824761, 0x2b71a91d2b705790, 0x2b6d64eb2b17009b, 0x2aed201d2ae9b576, 0x2ae7a4892adac70f, 0x2ad39db62aa599db, 0x2a8297bc2a4e08b4, 0x2a4253e72a28f228, 0x2a254cf129f82024, 0x2995a58c294c82b0, 0x2918031328a14df1, 0x289439012852f95f, 0x283c40c72833779e, 0x2801030527fbb912], fw [0x411b0d5640f9b162, 0x40f97cd94056378a, 0x3fbc39733f8a7c2a, 0x3f3616ef3eef7711, 0x3ec8229f3eb97919, 0x3eb893143e3f0e5c, 0x3e0746713dfe0da5, 0x3dac38383da3b4cf, 0x3d5afcc13d59f89c, 0x3cdaa0a23ca7d705, 0x3c54ffe33c3cd86b, 0x3c2cbc6b3becfe42, 0x3b27d8323b0f675d, 0x3aa5e0763a8c432f, 0x3a6b9e8e3a659b26, 0x39f3998539d79ecb, 0x39cdb39539434c4a, 0x3867915838572706, 0x383fed9e380faae9, 0x380eb76337fb3efd, 0x37d6f48837b0ec31, 0x378466f337379484, 0x371612223700a673, 0x36d4a2e436b1ea63, 0x3668b3793656365c, 0x3615ff30361274a3, 0x357dabb6357b4776, 0x35630807355e8587, 0x354d253435474a26, 0x3546649d352d8df1, 0x34edd2ee34c64f41, 0x348f0cca3436ceec], fw [0x502601d04fb2fe00, 0x4facf0be4f89b356, 0x4f26f65f4f1ec11b, 0x4ecdeaee4ea82999, 0x4e52f1784e4b84ec, 0x4e4218794dfd7e0b, 0x4deaac574da8aa25, 0x4d86a0fa4d3efe88, 0x4cf3513b4ccda6fd, 0x4cc0de2c4c83f9a9, 0x4c76868b4bfba75c, 0x4bad34764ba9df4e, 0x4b5aca4b4b4fdf8e, 0x4b494d534abc6031, 0x4aacb6664a7303a5, 0x4a11f01a49fa9ed5, 0x49ce2e6149b4654c, 0x493de505492eae00, 0x4918246948f6698e, 0x48e8dd1b48220629, 0x4756217b472f7993, 0x46abafe646084035, 0x45d1a6f5452da5e7, 0x44ebf56e44cc7a38, 0x444f9ef443a4d39c, 0x432788b743269531, 0x42d2d46842b660c6, 0x425ab4eb424f7252, 0x423e86ca4221bf4c, 0x421de229420691dd, 0x42025ba341c88243, 0x414446a74132547f], fw [0x5e2ebd635e105284, 0x5e0a2b035e06eb2f, 0x5daaff1a5da9698e, 0x5d30ff4f5d052f47, 0x5cea67be5ce867c9, 0x5c8a4f8d5c892f86, 0x5c604ddf5bd73a51, 0x5b9a678f5b3be790, 0x5af0eaf25a58c832, 0x5a5291945a5124a7, 0x5a3d3f5c5a15bed2, 0x59b1a3c7597f3b91, 0x596be35e593cbb2b, 0x593c874c591af080, 0x5905b6d95886e25e, 0x5800a46957de072a, 0x5796bc7d57697c83, 0x5728c3815700bcab, 0x56f4034556885a61, 0x55e24e6355be9336, 0x55b4bc1a55a40102, 0x559a363c5552ebac, 0x554260cb5532470b, 0x5505322755000065, 0x5439f1a454244cba, 0x5422e97d54171dae, 0x53f6a12153e823f4, 0x53a06b2a53994575, 0x52637b37520f573a, 0x51990fa65167f1f6, 0x512a442850c65fbc, 0x50bdc5d950a7de26], fw [0x6d246f706d2400f9, 0x6cddf2476ccaf571, 0x6ca2a6f06ca1b36a, 0x6c7360c26be72f1f, 0x6bca908b6b9001da, 0x6a7c06976a3981a1, 0x6a1dec86696ed216, 0x6961d7556953083e, 0x692c81f06927194c, 0x68c4268868c08151, 0x68412cf0682866e6, 0x67c74f5d678fc1a7, 0x671ed30866e9b3ec, 0x66d5ab4766bcc16d, 0x66bc741b660ff5d0, 0x660e07eb660cfb09, 0x65cb10f864f98746, 0x64a2f66b646ae1f3, 0x6462f2f16436d790, 0x63f543fb63aa7a2d, 0x636eb7be63603add, 0x635cfec06348d1ce, 0x62a2753d628e04fc, 0x6209a87e61fd0af5, 0x61dfc94261bb2d56, 0x618cea2e61765d36, 0x6123ab5e610a06dd, 0x60cd341b605d358c, 0x601bfcb85ff85c4e, 0x5fd2d7315fc8e6ab, 0x5fab6a645f68ee34, 0x5f1d6ca15eb09544], fw [0x7ada8cc67acb694e, 0x7ac88f287a14edab, 0x7a0e4a4579f952d6, 0x79d8e74779aa9bbd, 0x798947fd7979b1cc, 0x7874f576784fc50c, 0x77fdceca77edab31, 0x77ec0d1d77c1447d, 0x77acf74b777d8379, 0x77048b8c76e5937c, 0x76a8fd6776561321, 0x76168881759c3afe, 0x758bc7df757da582, 0x7540e0ef753216f4, 0x7503e7d974c745b2, 0x74c0548e73fa8db3, 0x73f9b9e772e55562, 0x72cd14fc72c59f24, 0x72b940917263fb54, 0x71c5e4c1718dbdc7, 0x71532639713497d4, 0x711894bf70e19ac7, 0x70ca498070c36ce1, 0x70af97ae70956a0f, 0x7072c4ec705b74a0, 0x7059a77970573e66, 0x703664016ffd949f, 0x6fcbdaa46f1b568c, 0x6eaecc716e6713a7, 0x6e464f456dda342c, 0x6dcb56556d85a4c9, 0x6d555ec56d2a23b4], fw [0x876c9d4c8753f3bf, 0x870d716386bd3a89, 0x8655872c861fb512, 0x85fd44d485f9cf22, 0x85eb9f4085d2e8af, 0x85787954850c1b7a, 0x848ec9138464c7af, 0x84339b5584275a8a, 0x840a79fb8409e718, 0x83d17e8483cce831, 0x839a1a7783570c12, 0x831cb61c82e70197, 0x82b7a98082b7a585, 0x8271d86e8222cd65, 0x81fce77581c9c478, 0x81929f5b813ca6c6, 0x80bb285780a3e1ba, 0x805e60ae805d6d28, 0x805bfc6e80387ef9, 0x8034d9c2802a72dd, 0x802719958003789a, 0x7fcdc2a37fa70439, 0x7f864a497e8d8c17, 0x7e8520cb7dabbc39, 0x7d923be77d7bd922, 0x7d7649867d54ad79, 0x7d482c9e7d1fd732, 0x7cd8d0977cbe40aa, 0x7c9a1fce7c4397ec, 0x7c344b2d7bac9cf3, 0x7b312fe67b14c0d0, 0x7b0c7e3a7aed2c85], fw [0x95c7749c958f37a5, 0x95723a3e952ff355, 0x951d32ae95188bca, 0x95162174950f0bd6, 0x94bc1cbe9497f8c4, 0x944ff07a943f3562, 0x941e99fd93bf3258, 0x9379433b92d135c0, 0x9272a52d926320d3, 0x92462261923b9f8a, 0x9165a105911810fb, 0x90f74c9990e57fb0, 0x907c53a9906ef330, 0x903792548fccaa66, 0x8fb76a8d8f53a444, 0x8f52b0be8ee52ab9, 0x8edf1d918ec13630, 0x8e7b8ddf8e737cab, 0x8e71b0828e6feb27, 0x8de6002c8d925955, 0x8d7094ac8cfba52f, 0x8ca6114e8c130977, 0x8bffe1dd8bdd7f44, 0x8bda32e88bb98888, 0x8b5c128c8b56bc97, 0x8b55c9118aaf9837, 0x8a7ea6328a64b725, 0x8a0b528189cfd05c, 0x89a38de3894404e4, 0x8851f3b6884f99ac, 0x87ecac178794eb31, 0x87919dee878b70bd], fw [0xa45ff089a4468787, 0xa42eb825a3fefec0, 0xa3f34c12a3e66bd1, 0xa3b10ee1a3557e9b, 0xa31e3822a2b475ee, 0xa25d76ada25b78bb, 0xa1f764a2a1e2ca80, 0xa1a1b9eaa19b173e, 0xa16bbb2ca1257101, 0xa092cc8da033a0a4, 0xa027d33c9f8163d2, 0x9f6d77829f57f761, 0x9eca6ef79eb78e41, 0x9e9390ae9e45d729, 0x9dd7acff9dd6b979, 0x9d74fcbd9d3b912d, 0x9cffbea29cff969a, 0x9cc2c1889c39ee85, 0x9bef69b09b74d498, 0x9b650ad49b472a7b, 0x9afb823f9af789b3, 0x9a8fce069a63aa86, 0x9a2ab5e799eefe53, 0x99ede32599d692d9, 0x99d25c9f99b1823a, 0x988c7b27982ea2d6, 0x97f2150997c2abce, 0x97b0d02097abb46c, 0x9767ee9596c7ac0a, 0x96a2bb5596777efa, 0x96735f4396492cdc, 0x96207aff95d02309], fw [0xaf45fca1af2b487a, 0xaf2a54f4af1aae52, 0xaeeba7fbaedddb90, 0xaeb34371aeb0df31, 0xaeadf319ae7bfc58, 0xae533215ae170962, 0xadfbe6fcade66fa5, 0xada99ce3ad924c97, 0xad8e165dad04a821, 0xad024807acf8cf28, 0xaca6be59ac9a15d3, 0xac73b1fcac716b82, 0xabf50238abf248e5, 0xabef8264ab74b9f5, 0xab6c89deab1b2ca4, 0xaae3d945aacef89c, 0xaa933813aa3c6e11, 0xaa2b81c5a9bd0075, 0xa9ad7cdaa9a77492, 0xa947d977a8e84bca, 0xa8db6127a8a02a13, 0xa88e003fa7f81a8b, 0xa7e5e43fa7c91cc1, 0xa7c24daca72b97f5, 0xa723f876a6f6f75b, 0xa6eb803da6bcb2cb, 0xa63f8664a5f75948, 0xa5e9fce7a5e68d0d, 0xa5d17358a597feeb, 0xa58f7e47a568a2d9, 0xa531d99fa4fe1e61, 0xa4e5dd0ea4686acc], fw [0xbc87902dbc8359f3, 0xbc2d7047bc178d74, 0xbbde3f0cbb9d3b88, 0xbb790aa1bb59750a, 0xbb50998fbb0bbb85, 0xbab2b119baac8f9c, 0xbaa84ab9ba67ec3a, 0xba4e46abb98f8169, 0xb98bcf45b98b2e52, 0xb947c89fb8decb8e, 0xb8a1f8ccb8918e97, 0xb88aa880b888b3ea, 0xb8867246b86597e1, 0xb80ad8acb8024145, 0xb7f8ddfbb7768e3d, 0xb7612b46b75c3151, 0xb62c3813b5dab742, 0xb5a80d98b59c4f36, 0xb587e6b7b57b0016, 0xb5625426b5258d23, 0xb456b698b44f870e, 0xb42ab670b3a4db80, 0xb3627a12b2e88fa8, 0xb2ad2672b285c3df, 0xb26867e1b1b41db6, 0xb19a4a8eb10cbc27, 0xb10c8c43b0f815ff, 0xb0f0aac8b0efb531, 0xb096fd80afe801ce, 0xafe7821eafd0a565, 0xafbe4f6faf672745, 0xaf66bd79af5ea141], fw [0xc9a7f4afc9a2f175, 0xc99d3ca8c94c76fc, 0xc936b9d4c919da92, 0xc90a99fec8e895bb, 0xc86a7753c8356271, 0xc7e13526c794bd04, 0xc77d2e7ac71cd306, 0xc6f784dbc660e3ed, 0xc5fcb492c5ab0d02, 0xc5a349c5c58609a8, 0xc56fa321c540470f, 0xc4df7709c4c875e5, 0xc4995820c472a7ec, 0xc46e1d0fc3dec8bf, 0xc38d94dac38c5f23, 0xc37c06ebc35000f8, 0xc34b907cc331926c, 0xc322e103c3227737, 0xc319ac31c2fa9d2e, 0xc2b4e997c28c1a24, 0xc2737cc0c233b6f7, 0xc1f24072c198313b, 0xc17d7afcc1788289, 0xc17048b6c103e9a6, 0xc0be01c5c0981bd5, 0xbfe49cd1bf4b4142, 0xbf355cafbf218f46, 0xbf1176cfbec5a73d, 0xbec24df5be98527f, 0xbe68f703be2dad47, 0xbe218d29bd5d0d49, 0xbd1aeb45bcdbb33b], fw [0xd9530d27d92b0266, 0xd90a038fd84f7438, 0xd83ed35bd82e61aa, 0xd82bfd6ad7f71a91, 0xd7770535d744be48, 0xd71b284fd7121be1, 0xd70edf74d6ba2a9e, 0xd69b205ad63cc784, 0xd63ac702d61dff84, 0xd4efd82ed4bbaf5f, 0xd46f040fd46b1450, 0xd468637ed42f15bd, 0xd3c1da62d3bdb97b, 0xd3b7db1ed386bc62, 0xd2decc17d2c033de, 0xd2b4d34cd281a2b9, 0xd2780767d27252e6, 0xd23b4e94d22c3ba3, 0xd217bacdd2004c5f, 0xd1875e12d10ca0c9, 0xd0e0cf62d0946a5a, 0xd06ea1b6cfb3455b, 0xce888367ce84bb0c, 0xce67dec6ce2149ca, 0xce1ad320cd59e475, 0xcd4cb569cc93f40b, 0xcc423078cbf995e2, 0xcbcca66ecb512767, 0xcb4fe9e6cb26670b, 0xcb008fefca4a75eb, 0xca141247c9fed9a6, 0xc9f1f0f7c9f0fd71], fw [0xe857071ce7e4642c, 0xe7a4ff4ee79cab62, 0xe78b581be75d9608, 0xe7240712e723a540, 0xe6cf2911e6934eeb, 0xe65fbb6fe5dc3737, 0xe57beaa4e53f30fa, 0xe51af74ee4f27a4c, 0xe4dabac4e4659b0c, 0xe3e30a73e38981b9, 0xe326bd93e306ed7e, 0xe2a469d1e292de66, 0xe223fe11e2236fa0, 0xe1f9be43e1e2997e, 0xe1a8ce6be152dd90, 0xe0b5f6e0e0a27f06, 0xe06fec9de0364b9e, 0xe00b4302e006ef8c, 0xdffd9e47df458d8b, 0xdf30a572dedd725f, 0xdedaa3ddded99b84, 0xddff56e9ddf32bc1, 0xddcd45d0dd52c2a1, 0xdcd52739dcb35771, 0xdca44f79dc7399c8, 0xdc5f3463dc5afe29, 0xdb317abedb0459e4, 0xda9c3e0cda9254b3, 0xda87aa7cda860fca, 0xda3168a1da1dc029, 0xda09a0afd9a1eb28, 0xd96e14d4d962a057], fw [0xf79ec431f779ffee, 0xf75daaacf73d2d2c, 0xf725dce0f721a6a6, 0xf70a7c42f700cc41, 0xf6fa0203f6eb58e2, 0xf6e27751f6e01311, 0xf6d502aef6c7d3a2, 0xf6ab3038f68a4534, 0xf65dd2d0f64e9350, 0xf62b1adcf551f1f1, 0xf529287cf4571418, 0xf3a3edd5f3955db1, 0xf38ac94af34e2578, 0xf2d017b6f2c1c307, 0xf2a302a4f2a05bc0, 0xf2992c1df28bc136, 0xf26f6f52f25946ef, 0xf1ef5f03f17dddca, 0xf1412af4f01ce15d, 0xef8ae991ef37ef91, 0xee43643aee397f94, 0xee29f6afed86dc5b, 0xed1e5a15eca7c03b, 0xec64016debee9af9, 0xebea1b68ebe7b728, 0xebb2d44feba53d68, 0xeb9b5d9deb99930f, 0xeb832ebdeb49178b, 0xeb354a33eb32bef3, 0xe97f98e5e97445a6, 0xe911e16ee901725f, 0xe8c77335e8ab91ec], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffeb82bffb70069, 0xffb5e53bffaa54b7, 0xff991dbdff7d7ba1, 0xff35a44afeb6b207, 0xfeb15aaffeae110f, 0xfe5586adfdd93b19, 0xfd94fca5fd918806, 0xfd51c9ddfd38a7d0, 0xfd01da9bfcac5603, 0xfcab627dfc4fdb68, 0xfc3f8110fc2ff185, 0xfc139dabfbfeb921, 0xfbb66ccdfb84740e, 0xfb586520fb4a272c, 0xfb47a14cfb3a3c54, 0xfadf5efefade238a, 0xfadcfabefac9d34e, 0xfaa817e5fa3f5639, 0xfa280289f9970e73, 0xf93bc023f9319f98, 0xf8b4d99df816b5fe, 0xf803a1a0f7e2fcff, 0xf7b76586f7a0d582]]
def HTl8 : List ℕ := [fw [0xebee9af9e79cab62, 0xe3e30a73dedd725f, 0xda87aa7cd962a057, 0xd82e61aad82bfd6a, 0xd7f71a91d7770535, 0xd4efd82ec8e895bb, 0xc472a7ecb57b0016, 0xb10cbc27afd0a565, 0xaf66bd79ad024807, 0xa6f6f75ba4468787, 0x9a2ab5e799ede325, 0x99d692d999d25c9f, 0x923b9f8a90379254, 0x8de6002c894404e4, 0x878b70bd82e70197, 0x82b7a5858003789a, 0x7263fb546e6713a7, 0x6ca2a6f06ca1b36a, 0x6bca908b671ed308, 0x64a2f66b636eb7be, 0x6348d1ce61765d36, 0x5e0a2b03520f573a, 0x4fb2fe004a7303a5, 0x414446a73dac3838, 0x383fed9e3700a673, 0x3171ec292e0cc885, 0x2a4253e72637dfc7, 0x2005637217b49dd2, 0x16924ef6127c909d, 0x115f826a1117c9a0, 0xfdad9ad0c1f880f, 0xb74dc8108c0abc9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb5e53b, 0xff991dbdfd01da9b, 0xfc2ff185fbb66ccd, 0xf803a1a0f7e2fcff]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 4
  | 5 => 19
  | 6 => 36
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x8620097f
  | 3 => 0x16793c37
  | 4 => fw [0xff365aa8af7ed05b, 0x4e9eeaae0083ad83]
  | 5 => fw [0xfcc37187, 0xee0d032cdf053bda, 0xd0c6a717c2f412d4, 0xb5cb3bd6a8635239, 0x9b07fdc88ec94909, 0x8248186472891d33, 0x63ce4fc55420f5f4, 0x4669f286388daf00, 0x2c3075ef1de730ec, 0xd2d4a5b00494c9d]
  | 6 => fw [0xff321487f721a6a6, 0xeefa1eb2e7b4971d, 0xe03eb662d992e1f3, 0xd420e649cc6aa093, 0xc539ec8dbec5a73d, 0xb6f39c85ae8b303c, 0xa71d78689e9390ae, 0x96e5f10b90e83395, 0x88ed9748832b0544, 0x7b6e9d6073b8a0c7, 0x6d555ec5663b5c54, 0x5f232cd8582ea90a, 0x50c65fbc49b34b79, 0x426a415a3a247145, 0x3379ac4c2b5014c4, 0x2303c0761be3e200, 0x14b075520d34ff1a, 0x6a528330003bffa]
  | 7 => fw [0xf7a0d582, 0xe8ab91ecd962a057, 0xc9f0fd71bcdbb33b, 0xaf5ea141a4686acc, 0x95d02309878b70bd, 0x7aed2c856d2a23b4, 0x5eb0954450a7de26, 0x4132547f3436ceec, 0x27fbb9121ae40731, 0xec4cf650044f8f3]
  | 8 => 0xf7e2fcff08c0abc9
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl2 : List ℕ := [0x53310004330]
def PTl3 : List ℕ := [fw [0x40323000e224, 0xc321002a31200, 0x3d313003d3210017, 0x330000a321001734, 0x23214003f2130, 0xf341000f330000, 0xb214000822300703, 0x4100003130035332]]
def PTl4 : List ℕ := [fw [0xa4331013a23001, 0xa30400193230226, 0x321022035001b723, 0x1003024301262400, 0x1b2332022623400d, 0x321014934100922, 0x4001493510001224, 0x1ef240000e24001, 0x16252037b20403d8, 0xb32017133201eb22, 0x301c424101d22400, 0xc0312012d235002, 0xd3030032a4200a52, 0x401272140199214, 0xb9204037c35103, 0x8924300993030105, 0x3320289321000621, 0x18222400de6120, 0x10432100d8224010, 0xf340016923400492, 0x310053204002f214, 0x14d21400bf34301, 0xb23200993050486, 0x350010f350032524, 0x2009c32101242320, 0xee205001931200c, 0xd20400be2320032b, 0x12019a35001f8b43], fw [0x172243002535200, 0xde713016a22400dd, 0x214014d350018523, 0x4017f342016f2130, 0x8c34202c7352014, 0x93130037224014c2, 0x45012123000e2243, 0x30b32101e0a4200, 0xd2243002021300c1, 0x24300bc243012531, 0x3000522100a72340, 0xa6242009d25400f, 0xb204017c32402253, 0x4200742320071232, 0x6b254006624300, 0x9c23400612430159, 0x3400044240012821, 0x4005a24300572430, 0x18d240000a321004, 0x2243003e223013da, 0x4200392540010240, 0x2a3321002a24200, 0x282540017232001a, 0x2300000254021db4, 0x101d630100312340, 0xd03140148b42027, 0x8214001e245008c3, 0x5200a420401d6332], fw [0x114214015f23000, 0xdc245002224101d6, 0x31402d024300bf21, 0x500e235002c52400, 0x23e24001f8730007, 0x5220013da4300862, 0x3400462120080224, 0x7f212007a23401, 0xff24001ed3210038, 0x2250026213021e23, 0x2023c25400542340, 0x512140373240000, 0x7204004323202e92, 0x30022425400da240, 0xc2210024332100, 0x2b24500e72040230, 0x331017f352020124, 0x300a0210009d3130, 0x10f321009932101e, 0x1243003c20401d72, 0x230171301007c204, 0xec20401be24201, 0xbc254017b22501e4, 0x215005922101c534, 0x9934001cc2140, 0x195232017a20200f, 0x82040032a4301e0b, 0x1301612350173242], 0x32a02]
def PTl5 : List ℕ := [fw [0x7d9204023921204, 0x1a343044c72305ff, 0x23502a820401b920, 0x305c823605f72540, 0x73250057520604b, 0x42130405332015d3, 0x21000433005bb205, 0x22321400ae20601, 0x2640402892600380, 0x7250217214005034, 0x2ae21202122250, 0x34aa43012331300e, 0x2331006130405d62, 0x5400482040206212, 0x2a220505b936102, 0x5932606342230091, 0x21406b3b02012733, 0x203e331201f22120, 0x3300005bf243003, 0x1000006e20301582, 0x13073824005a2730, 0x1ae24003cc31500, 0x3f35200270000025, 0x334360001c20, 0x4003f36200043400, 0x1df241008c23501c, 0xc206048430102bb3, 0x6000532320095214], fw [0x69f30201f732105, 0xef2410585340068e, 0x2650480232068b25, 0x30689224070c2250, 0x126501020a342010, 0x50000101000005e2, 0x1400ac2410126403, 0x67a241067924202, 0xcc304026b33002ac, 0x214003a202031ab4, 0x40e33007d92060, 0x3d53130031b34014, 0xd350048132405ca3, 0x3505672320526214, 0x649226001220300, 0x31a5100c025005e5, 0x35000b5000063a25, 0x4013a25302032030, 0x25e2310126500062, 0xd2540057330062a2, 0x54035ea400553303, 0x33e34002e220400, 0x9900002b63050618, 0x252037b332065d22, 0x104fc35101e32050, 0x2452150260360004, 0xd340060d25400422, 0x50049b3510077254], fw [0x486a54009723200, 0x5312034e21202d1, 0x204016c201055d35, 0x1070524106fa3050, 0x1e2215046535101a, 0x433202e023200bfb, 0x13016e000022c360, 0x545724053520405, 0x3f2120125305083d, 0x2030033a4306e825, 0x400dd243075a2340, 0x1ef20404bb330065, 0x5221012730105e13, 0x300055302044ca24, 0x44431406d022400, 0xb5b5005b930105e8, 0x3150894a300126e4, 0x3022d24005c72320, 0x12335203c4232014, 0xd36000aa24105b93, 0x51066e205049b341, 0x1be204027620400, 0xe325002193320126, 0x5c8213011c00, 0x22636001292500, 0x828250083e206012, 0x6e3002d8340015db, 0x30033a40008a302], fw [0x67820501e224303, 0xb922400e63210187, 0x3020362215059a35, 0x10151332016a2040, 0x24f2040330221028, 0xf342032d22100553, 0x120395225034ab51, 0x75c254011cb5400, 0x1f30205d7221038a, 0x23402512040099a4, 0x3002763500143120, 0x33b50009d250008, 0xd34102f020500b5a, 0x2038121400b5a43, 0x4ba3120126b4103, 0x7d23403cc3610285, 0x321049f350073d25, 0x4037422303002210, 0x15e2200126102008, 0x42040730254018a2, 0x320363224022e303, 0x175210026031200, 0xf5b3402853310723, 0x251033e3210101b5, 0x71f235071d2540, 0x302500575205025, 0x632105d0214048da, 0x32002c31202db204], fw [0x46b213028536002, 0xf63020558a3001a3, 0xa0200a633200b835, 0x42b22402713050, 0x42722501a3b53032, 0x5205066e206043e2, 0x40002d2310376343, 0xd5313007825100, 0x772410195b530072, 0x2030558a3202c721, 0x207bea04006e2120, 0x25434002ca30300d, 0xf323067120401ce2, 0x306f5304055a731, 0x7ce234051c34105, 0xf72130101a1307c5, 0x24307c424302d034, 0x12640103e92250, 0x3e82150251205040, 0xba0303e5224020d0, 0x322342016eb52, 0x126e20031733201, 0x5a32055e61307a6, 0x2540126e1300fda3, 0x20126e1006752050, 0x79a225051c361006, 0x136003c424207043, 0x407912250790254], fw [0x3d6332001430300, 0x1f23503b7332001e, 0x226001d245045e34, 0x33f341024a2200, 0x3603130346204009, 0x9b13033720400082, 0x2300042450000234, 0x594204010022108, 0x5b36003742150014, 0x302048a21406f536, 0x126f4101cc2050, 0xb72240048250083, 0xe20506ce35003112, 0x1303112060053215, 0xa7205070c22002, 0xe220605c32320657, 0x205025a20505a2a4, 0x301deb5304602240, 0x3ee215008e224017, 0xea43006723200d92, 0x3083e204000b202, 0x3df232029535102, 0x41a4000ee3600745, 0x350044d21502f6b0, 0x207ee20402953610, 0x45330009b315003, 0x3b13009f234004c2, 0x3102fa305055a631], fw [0x3d21400ab21400, 0x3721203e2204009e, 0x2140285350002c25, 0x4002a25300292450, 0x282430323250002, 0x1225002026506333, 0x41001b265001a251, 0x19241013423100, 0x112530010242000e, 0x25201be315000a24, 0x2000921500082540, 0x2c3020002254007, 0xc23401a3a03027cb, 0x2405d9204006c245, 0x50121406cd30505, 0x9a341083c341004f, 0x2100670232020da4, 0x4cbb5100592250, 0x57235005221308b, 0xb203004923101493, 0x12022c35000e2221, 0x3d2215040e34202, 0x41b0302f674006be, 0x20502f6750025b23, 0x1026035000072030, 0x83820401bc250011, 0xa221040ba0405262, 0x1506ae3140470341], fw [0x13430403fe25107, 0x7835000bc25300ba, 0x24300b9265005833, 0x200b524300b42540, 0xe521003e826200a, 0xc23200ab25200a92, 0x5400a2215001e215, 0x5a340009a21604, 0x9f32101072240096, 0x2540095265009324, 0x3009225400912340, 0x9024305ee204027, 0xca530219361025da, 0x4000f82210486321, 0x1d1231008824301, 0xc3204069f3430085, 0x2530084214008325, 0x4008225400ef2120, 0xee245010022503e, 0x3340007124100ee3, 0x50006f243006d254, 0x127314072724000, 0x6224301e320402c6, 0x33200d1214005c26, 0x500542540486b210, 0x522420241a43004, 0x724308be20500462, 0x54004224300af234], fw [0x106221001533201, 0x4a243028c2400145, 0x24102a2204014424, 0x10140254013e2650, 0x2742130139243003, 0xc350013025200233, 0x500711304027f212, 0x11e254033aa4301, 0x1b252011a2540119, 0x2540116254028a20, 0x3011225201102420, 0x6f5350051c332017, 0xeb51024921200562, 0x3003a2120466221, 0x107265010625401, 0x523200ff25400fd, 0x232058c20200f825, 0x400f624300ba2100, 0x24e25000ef23400e, 0xc24302a534100a72, 0x3000e72620152213, 0xe525400dd23500, 0xdc221054d36006ff, 0x20404fc332014321, 0x5010020300bfa400, 0xd023500cf232006, 0x420400cb25400ca2, 0x5403a325001a3b42], fw [0x17323201a722501, 0xa6252056030101a2, 0x2520226340020a21, 0x406ff20502193410, 0x197243027cb13061, 0x3202044732005002, 0x501942140193225, 0x35f332002b21301, 0x26f1300cc2130778, 0x340026b340012610, 0x18426501f73500, 0x1832540016231006, 0x1350017e24301e32, 0x1502c7224017d254, 0x17c215017b24301, 0x7724301253040176, 0x2150285304017424, 0x3013e22400043500, 0x8be206016c254012, 0x6f420241b2301682, 0x3504bfa400437203, 0x1bc234012021000, 0xbb21201632120085, 0x220054d350058532, 0x1037230502de3610, 0x18f20606c9250015, 0xa24103cc310014d3, 0x401532540152254], fw [0x7bea03021b25401, 0x26f3206f5321021a, 0x25401e4215021725, 0x2008e21006422120, 0xde204008d243005, 0x830105a2b50020c2, 0x54010232306da360, 0x20325400ee34000, 0x7824303b731502d9, 0x22001ff25403e120, 0x501fd25401373040, 0x25822101f224301f, 0x12650126e1200a13, 0x5100a03130250214, 0x1ee243011132500, 0x8d210008c21001dc, 0x21400bfb50007222, 0x1024921401b42210, 0x8721001e0215014, 0xc25101d826501d12, 0x5400443010162305, 0x1c425402c720301, 0xbf23401bd21501bb, 0x2240027a51022b21, 0x4005921405853300, 0x19f20401b5251012, 0x6f1001b225401ad2, 0x41022423501ac243], fw [0x276343020e34006, 0xda35002842540137, 0x360027e25400b831, 0x2022b34300043600, 0x274254026d254009, 0x32120126f1201273, 0x402682540123342, 0x264262085b35002, 0x41b500261214005a, 0x210001d241032331, 0x400b5b5206843320, 0x41210085fa40015, 0xd721024b24306563, 0x32045e3300295314, 0x24424300e920302, 0x3f24105ab2050740, 0x2340212205056820, 0x3023a22401712040, 0x11c7200238265053, 0x72500786b5000b63, 0x1201d9301026d313, 0x18d304059235102, 0x30243006a31406da, 0x340059236104bfb5, 0x306a7b4006333320, 0x7f72500585305022, 0x22520500204019d3, 0x1407d92050626313], fw [0x36920302fb25402, 0xf925402f72430017, 0x204005f206036021, 0x4054d30407382030, 0x1f9202057eb2402e, 0x323402e023402da2, 0x4302d422402d2243, 0x11cb52033d21405, 0xab221064320502cd, 0x25202cb21505ab20, 0x400c633002c82540, 0x745340033821402c, 0x624201ff23102c52, 0x4302bcb5002c2254, 0x3f343013d22103, 0x3ab5102bf2540226, 0x35001a532402b824, 0x3000120100cd2210, 0x31a54015420402a, 0xc26502ab24201212, 0x2001e3120126f43, 0x25a4302a325205, 0x5ab50029f26500ee, 0x303029e243011ca3, 0x2029c21401212120, 0x2932540292254012, 0x64000302213028f2, 0x34028c265028b214], fw [0x17021000eb31200, 0xf5a24055d3300312, 0x331033b215077430, 0x4036925403682430, 0x57ea530367254000, 0xc32106453040126e, 0x41015c301035a252, 0x814340035925203, 0xd635102062040358, 0x265008524300d932, 0x1024334003562350, 0x355243073a213035, 0x4254035225202433, 0x50011720501af210, 0x312235031123500, 0xbfa43034424302e5, 0x331066e20400a134, 0x1033a24303392340, 0x8143600338252033, 0x7252021935102c32, 0x20032a2250282250, 0xae204062c20304, 0x4c62001133120126, 0x40203d124107a031, 0x4022c34003162540, 0x1f736000a136103c, 0xf210004923001552, 0x2405752040302254], fw [0x362310126f2000, 0x3521400143250041, 0x23203f5242002622, 0x100fb243022b3200, 0x20103e726501a, 0x13020109304001e2, 0x25015da5406ce360, 0x1c214010334003, 0xd924307783600014, 0x21503d3253000f23, 0x4000b23500072150, 0x3cd245020a330057, 0x236104ba34003c32, 0x1401332210486b04, 0x814350022933004, 0x2a214004f2140515, 0x23003ac254001122, 0x1a1312014d3020, 0x4142340126502011, 0xca34013f32301153, 0x103a324306df250, 0x34034306dc26001, 0x23362010331200a3, 0x2120280b0303d532, 0x3038b25404002140, 0xfb2100121203065, 0xd240000520400103, 0x21002120402d3203], fw [0xa0353047124303, 0xd8316000c33201d9, 0x332036c21300a723, 0x5007835404622240, 0xa02150745360041, 0xcb4106d9b2403892, 0x12025934300a4221, 0x96212045225406, 0xcd3040047250008f, 0x21401b4202008a23, 0x5020e33006ce3040, 0x204243044024301c, 0x322105a1230043d2, 0x540435252085b312, 0x195a43026030405, 0x8c2250187343042a, 0x2350429254022423, 0x1041c23208203040, 0x2e22050418254041, 0x72410054223007b3, 0x1208a62040204202, 0x411254004e22404, 0xf25105002060437, 0x2040137350040c23, 0x4085b30407382500, 0x36330078120500a, 0xe20502e1324011ca, 0x42040026503fd243], fw [0x3d636104f924304, 0xf82420029220009b, 0x33204f5251013221, 0x4016ea4002bb3200, 0x79251066230401f, 0xd20206d9a5300433, 0x1307de2500117213, 0x11521403dd20504, 0xdb25200b5643010f, 0x2140025732048db4, 0x104cd26500043210, 0x10421504b721300f, 0xf21205a620505ab2, 0x6009724100f9224, 0x4c1252052c21401, 0xdf20401e4240011c, 0x634011cb5302b633, 0x1044934102273610, 0x4a821204a6252009, 0x12320484361009c2, 0x5000e023500df241, 0xde214049225300, 0xd4224038072000d2, 0x214048a22500cd23, 0x10043353057eb130, 0x37d20500a1301009, 0x9b50047925403f82, 0x3004762430475234], fw [0x58225404dd25105, 0x4f204049f33001c7, 0x205057b254019e21, 0x4008522503632140, 0x55d361057423500e, 0xb33000f5b51018e2, 0x140126f3000da305, 0x42f25100a133201, 0x26e400057320005f, 0x20404be33502e130, 0x303fb30400aa2510, 0x380735003f32003b, 0x31302a220305412, 0x6204fa2060171213, 0x1e21607beb5403, 0x5eb5001112150219, 0x301016b245053922, 0x40537243001d2510, 0x87234052d241052, 0xb265015db21006e2, 0x200fd6320594213, 0x10422603a534101, 0x58214006e20500e0, 0x2030597214000130, 0x2035b24100613210, 0x5072540260331013, 0xd24302fa33004ff2, 0x5404fe26503f0340], fw [0x105b50007723601, 0x7a23201c32240484, 0x351012610102f6a5, 0x401c121408be2040, 0x1c522002e531201c, 0xc20400ee32101af2, 0x35060022404b9213]]
def PTl6 : List ℕ := [fw [0x319265037d10100, 0xe024002d7a6001b8, 0x605010ab60006832, 0x101be321025e3500, 0x192503006da13031, 0x24302d7240000f0, 0x30d2540464350, 0x1a8b60007c35004, 0x3f250007da610010, 0x20500d820400d632, 0x5011a720030a2540, 0x309254020933201f, 0x823201eca63002e2, 0x3200d9312033d220, 0x2aa635030527603, 0x4265006db13039f, 0x370032e206000900, 0x17f22101f2b610, 0x19d340030025401a, 0x8a52038ab5300050, 0x278352010d234, 0x2fd25101e920401, 0xecb4302fb265006d, 0x73502d9203013a20, 0x500c02120038a500, 0x2102260110b6003d, 0x4e40000100004643, 0x40003bb500028321], fw [0x3b000001f20402, 0x4320402a92500342, 0x2150038000033f26, 0x5033e265033d2760, 0x33c2430143243033, 0xa23202b632500387, 0x23003a3300337251, 0x1eb2040194b5103, 0xb034003b12060103, 0x6430334232033224, 0x3009735000803210, 0x3312430108206012, 0x1b13026471400463, 0x32038fe200275640, 0x1ecb03032c21601, 0xb860203b3b6300bd, 0x60301f2613032826, 0x2008cb03010aa510, 0x23e321015da60002, 0x30000323254045c2, 0x4007325000f3212, 0x1aca03006d63000, 0x53603036635001f2, 0x713032e20502aa73, 0x401f2b4101557200, 0x3b03300105a50020, 0x9b41031a265021e7, 0x200053a03037d105], fw [0x52030001b6401, 0x8ca3001f5207032a, 0x330012da02021835, 0x194a60012d6430, 0x35e2540396223022, 0x221019c350035d2, 0x52001f30402c0304, 0xe205000570500, 0x3bb1000570000401, 0xa500358254024a31, 0x301a370401925040, 0x129b300197226005, 0x300000cc330004e2, 0x5041475001eda54, 0x123654030520400, 0xb935003293300352, 0x265019320701a320, 0x40345330034f2540, 0x3743020176a03027, 0x5721001721200963, 0x21014e2340044000, 0x1e5a24015d62101, 0x1a643011965401b6, 0x704006da630159a4, 0x3014921301146430, 0x76a30014421500c, 0x7b4201f4a1301df3, 0x1303462210249205], fw [0x103a50007832100, 0x57241028c2040378, 0xa41003223200d634, 0x300e420303822430, 0x7d0000381254038, 0x254003d34004792, 0x60159b63037e235, 0x15020403d4e5003, 0x612600217a23003b, 0xa200223b41035621, 0x20359340016e2070, 0x3772510123612020, 0x43130209b4202123, 0x43014e221000fb64, 0x192e530110b4001, 0x6b21502ce3600130, 0x350015d60500c530, 0x30012240025a2500, 0x25925200a1a60019, 0x2104036e265006d0, 0x27320404a5207, 0x1e43040009b2301, 0x92f0302e5b610062, 0x23101a9224033333, 0x1921010005b140, 0x51000411250008, 0xf350006420502e5b, 0x3100602140324304], fw [0x3ad253016420403, 0xac254001b2420348, 0x63103aa265049023, 0x318350008ca400, 0x11f32100a5000008, 0xcb5003a72650238a, 0x43003860202a6250, 0x30735200a100001, 0x2050009a410340, 0xb51003bb63031931, 0x501a52300478b600, 0x1922130140606039, 0xe2350414b230264a, 0x210038b62015da04, 0x156205026e24000, 0xcb32103962540217, 0xb5002f4204009900, 0xd2250029e7150, 0x2ba33000f7b21010, 0x5a20039023501692, 0x7022a3320224212, 0x223a24015564303, 0x262040104330008c, 0x388100008024, 0x8620402213430, 0x3a0f510114212021, 0xfa640194603008c7, 0x2101ac2040291725], fw [0x1eb205011921304, 0x8534000552070057, 0x64103cc26503a5b0, 0x10102b6002192120, 0x1932040194a2100c, 0x700003c8265029e6, 0x1602e5b410291603, 0x7672101a830400, 0x5522100193400023, 0xa54028f704034873, 0x4003530401482050, 0xfa1300bd000000, 0x4320025e370028fa, 0x600059b6303b9252, 0x1020100e521204, 0x7836003a5b3100d7, 0x32102ad340007132, 0x1024ca4303b23040, 0xc53600053b2401f, 0x2a5103ff20402722, 0x403b426500c5370, 0x3b325401a621301, 0xe261600ea2210005, 0xa5302ed221018ea3, 0x2e8350021ca040, 0x3a5a5100c7a3203f, 0x32400001a5300dc3, 0x400076b50011a725], fw [0x4a5204013cb6000, 0x4e230015b350040c, 0x221029b3500099b6, 0x30009a50000f6150, 0x3df20501c220703c, 0x171003a0f0100193, 0x2101a7324038f101, 0x3c061501a533004, 0x2334000a82200057, 0xa3200cc31203e525, 0x4015b32102822050, 0x184202008cb6203e, 0x2276013c32101422, 0x2003ba41003a312, 0x1b33120281a4303, 0xdc235035b2060038, 0xa540005703021fa0, 0x5014422601353210, 0x2001040194221019, 0xe34001bc30503d62, 0x16000a32101eca43, 0x842070275a5300, 0x386030166250002e, 0x21001ce23403ad30, 0x302e43300076b630, 0x2bb25103a010101f, 0x13700023a23025e3, 0x4002237130437206], fw [0x23623041025400, 0xf631200403050378, 0x615017a20401ecb6, 0x3006e3410459e500, 0x16c21500b3b63006, 0xda14013034002ea2, 0x4008420403d4101, 0x3543120114a1201, 0x1a000011900003d2, 0x3120117000028160, 0x203ff203008cb600, 0x360b60040522102b, 0x5a150414b5003c0a, 0x140114000013a203, 0x192f5301ed33100, 0xa410003ff2650366, 0x3600140100034071, 0x84205014c2060, 0x16920500a5b6203f, 0xc21400a4b60000f6, 0x1302372240105000, 0x5633000a1b6201, 0x20000348730028f, 0x6030105b20038e10, 0x3bc305039f3600, 0x1027120053a53018, 0x2b600192f1201921, 0x28fa1402e0205], fw [0x10d330041261302, 0xb4a1202d2a23042e, 0x243006b31203c620, 0x40069315014b2600, 0xa243000310100a, 0x5a01003c22101a73, 0x30000623002b1340, 0x3343050117a2102, 0x91010076a50008c, 0xa430424234013023, 0x3bb30019d3210, 0x8ca500421215009, 0x9a5401a3a5001573, 0x5003dc3040227250, 0x192405010125000, 0x112030348630024a, 0x324022b3040478b0, 0x30260214002c3020, 0x12d0000373203021, 0x5214028c2230192f, 0x140303221038c304, 0x59a3001ac10003, 0x8e340008d2210036, 0x2100076a41001120, 0x402ae32100703210, 0x76b40014d20400b, 0xdb6400bcb6101230, 0x14e20503e1304], fw [0xbda53004830402, 0x20230021f20501a5, 0x25003e925001a134, 0x3000f714010bb010, 0x10ab640014205011, 0xab610105b6301e27, 0x1401b6a600028220, 0x3fea13044823500, 0x7d6150102b6103a5, 0xa010122313039234, 0x119a1300102040, 0x2b8350006d61401e, 0x920701a024000b3a, 0x200552040053606, 0xfb53006d63404, 0x78340000d2100242, 0x2130436b5100f7b6, 0x5002920504153210, 0x2e83700355204041, 0xca41000560204962, 0x5001edb5100a5a43, 0x223b6101f130500, 0x3862100a4a430004, 0x3120005b6300a1a4, 0x3014c22100a11000, 0x1b1302d7a54013, 0x732002b510102772, 0x400bd24002e5a51], fw [0x283613019722100, 0x3221502b52150209, 0xa6101924040388a6, 0xdea23010b6140, 0x3c0616038e740000, 0x720100fb252003bb, 0x5100503210038b14, 0x291604030da6300, 0xe82200179a60002e, 0x214009f3030447b4, 0x1ac703003bb210, 0x583030267215030, 0x8a52020835004141, 0x110b50022c614, 0x180351011a10203, 0x96a2101952040140, 0xa50012f232010d32, 0x1018c705009f3130, 0xdea41022a20601b, 0x8702011ab620119b, 0x23007d6120100301, 0x2572140117b2502, 0x482120023b63011a, 0xa420114b62021830, 0x6010b10104173400, 0x2e8340011760302f, 0x2340016e20600387, 0x401c22050038221], fw [0xf7704010a61002, 0xd76030105a420103, 0xa510192e54001924, 0x10102a4301f52040, 0x1172210301203028, 0x2206011aa430119a, 0x54032e2070469340, 0x459e510114a4303, 0x6335001e5a210059, 0xb50040d203000f21, 0x4020974100f7a240, 0x10ba210378610028, 0x1a30003120402d7b, 0x60008c625000e234, 0x105b30020b32100, 0x59b200066221013c, 0xb6401a23310053b6, 0x303a5a4100112050, 0xf3352034b204004, 0x5321041e10000042, 0x3101a8100018ca60, 0x3b23060396b6101, 0xba30400a16050193, 0x2050117621036333, 0x44b620291b620, 0x2792340116330046, 0x5b600192500028a3, 0x40319332004d202], fw [0x42540459e1001, 0x28a410003243003c, 0x226027a22102b720, 0x400e330202783120, 0x24301b8b6000b, 0xd62102b561400591, 0x10ab30010bb51, 0x91210000230101, 0x21a54029e614002d, 0x212004723003c420, 0x50452260035b2040, 0xa3400005704006, 0x1221013cb500076b, 0x510378a61016b243, 0x2922101b000000, 0x2824501eca030415, 0x30401ac203006723, 0x117a640076b210, 0x9c2240060220004, 0x1350015d60302b56, 0x3502b5b630110a30, 0x194100008024301, 0x10a43019d360014d, 0x304006db54007b30, 0x2029721404787030, 0x1216320102100018, 0xca4001b8705025c2, 0x31013cb40010ba54], fw [0x2f8203002221500, 0x5436002633300076, 0x7300021243046c20, 0x300d122400e52040, 0x202650062224001, 0xe265001d2650291a, 0x6000a5b530192102, 0x1c254014322500, 0xb4301005c231001a, 0x2540019265008332, 0x1013fa1200543210, 0x3e320400a1b5301c, 0x215001725400152, 0x260030201013ca23, 0x2c7234041434000, 0x1421500001000012, 0x243016920602af20, 0x40176b2404333300, 0x2b720700ad203002, 0x3612000e225021d3, 0x40433340000d254, 0xc265039420400, 0xb215013fa430212, 0x320000924101b420, 0x2000822502d26230, 0x2d2b62016b225003, 0xf221041e71201003, 0x140007252008cb53], fw [0x4b265004a24300, 0x4925400482650176, 0xa650047226004625, 0x404233300414b600, 0x4523501f8214004, 0x4243020b304003b1, 0x422210041252, 0x3f254035720500, 0x3d242007e23402b9, 0x65402ea212007db5, 0x200df23101122210, 0x3a2510039254003, 0x7265010c32102573, 0x5200d525000bdb23, 0x35236003425400, 0x3324201216050005, 0xa030029304003026, 0x5002f254002e2520, 0x2d254002c263002, 0xb251002a25000b3b, 0x52018eb63023a204, 0x18cb63022e33200, 0x2822100272540065, 0x20300eb2050076b6, 0x2623400252530, 0x24232004d230022, 0xb321006021000453, 0x300385a240023254], fw [0x6a23503ca33201, 0x82a2100692760005, 0x60600a8223007d61, 0x402ff30401833610, 0x5362100c934000e, 0x71000057a4102ae3, 0x4000ff30100bd100, 0x180371006526500, 0x162100043100064, 0x2150063254006226, 0x503bda640179a630, 0xe2203005f254038, 0x9304018ea6002213, 0x120464360005e254, 0x5d216007d71400, 0x38b50005b215003c, 0x205005a265009921, 0x3005827600572320, 0x4787600096242005, 0x625400deb5300552, 0x1502fd2340182a43, 0x9224502f921401, 0xb0b6300542650052, 0x2360051243005025, 0x40001a200168a520, 0x76b30004e216004, 0xd254019e330004c2, 0x310179a540199210], fw [0x9027600a170301, 0xe6b62008f252004e, 0x2060005603035024, 0x8d265018cb400, 0x47d340016e20504a, 0x520501b0a24008b2, 0x25008a2350002302, 0x8926500f634300, 0x8825400872520085, 0x262023220400c023, 0x4008427600832650, 0x822120081215011, 0xb20007f265007e2, 0x6503d23030190343, 0x99615007d24300, 0x7c21500bc221007a, 0x2410079265047920, 0x50103b6101d63300, 0x782250022304010, 0xab31018ca4200772, 0x5201d3b620320234, 0x1c22060076a6100, 0x75214024b3040478, 0x3500073251007225, 0x4007125100702510, 0xad213006f265035, 0xb205006832000963, 0x13006b2350221320], fw [0xb4214013cb5302, 0x5e3600168a040351, 0xb6000b225401c3a1, 0x300b122500b02430, 0x18262100f121400a, 0xf254035435201d3a, 0x4301e662100ae252, 0xad254005830501, 0x9931400ac25400ab, 0x25100aa26500a924, 0x300e821400a82540, 0x3d4f0100a726500a, 0x621500e422102282, 0x400e321500a3252, 0xa2254029110001, 0x28b5101c3a54021c, 0xb120038a60016424, 0x3020710000612500, 0x9e21300c5305005, 0x370300362030201a, 0x13009c26500e5205, 0x9b242009a21503, 0xeca5400992540098, 0x2630121b64009722, 0x5001f22100d92150, 0x2001000417330009, 0x6265009526200942, 0x51009222600cf213], fw [0x41433000d923600, 0xd826300d7251006d, 0x635029e61000d525, 0x100d424100d32650, 0xd2251011321400d, 0x2150112224011ab, 0x500119b600460321, 0xcf25401df36200, 0x97340000221200cb, 0x22100ca226013cb2, 0x102a820400c92520, 0x2af205015821002e, 0x832100c822400472, 0x2100c724300b9370, 0x192e4201af32400, 0xc7a62037321300c6, 0x26500c421501e6a4, 0x300c324300c22430, 0x173224002b321000, 0xa24000c026501422, 0x2500fe21300be235, 0xfc21402b561000, 0xbc24300fd232008c, 0x321022ca50017020, 0x4006722100c7b020, 0x41436000ba26500b, 0x9265013fb5200b82, 0x4300b725400b5265], fw [0x1c36130176b1300, 0xfa241047874000f9, 0x225021837001e6a2, 0x102d9204016d2240, 0x2a1231009961400f, 0x8243018c60201952, 0x500f6265001f243, 0xf425103c5a5000, 0xf22540168b6200f1, 0x23500f0254026e20, 0x500ef254023e2240, 0x33f2400055205013, 0x2352003623201d3b, 0x5000ed22500eb215, 0x114b6101a921300, 0xea254005c2040157, 0x34000e925400e826, 0x50201a5400e72430, 0xf71000e426500e, 0x32630010301007d6, 0x1300e12520308721, 0xbcb5000e021502, 0x6e27000df25200de, 0x241011e21300dd25, 0x100d320200dc2240, 0x11a710009a20503b, 0xda5000db21203516, 0x2402c23400197243], fw [0x18eb51021fa6301, 0x8cb5201d93120305, 0x20502ce304015021, 0x2011d26501cf3120, 0x11c231045471000b, 0xf325021ea5200056, 0x101e92060092221, 0x11a243011925402, 0x9b340018ea400176, 0xa040386614007930, 0x1011625404862060, 0x115226010a321011, 0x3265000f715045b2, 0x500b3a040196210, 0x39330011125400, 0x1b6204147400038, 0xb6000c7b32014c20, 0x501a8703010d2510, 0x10b6040182b51002, 0x36020108216003bb, 0x2001062650104265, 0x103243001c30002, 0xda2050012250038b, 0x340021ea43007b22, 0x100fe2540179b130, 0x3e212002821000f, 0xb254016b22601146, 0x12048a3020053704], fw [0x13f243034031001, 0x3e235010a100026e, 0x20301e3306016f21, 0x4012910000172030, 0x13a216005370501b, 0xa50013925203663, 0x21016f352037b340, 0x138212027932101, 0x372540135254002e, 0x2150381b60017020, 0x5007610001632340, 0x1342250371304013, 0x3232012110300892, 0x400061301012e221, 0x27cb24012d24301, 0x5b234012c23100c0, 0x2020159214032e20, 0x4008c30301012040, 0xd93250157360012, 0xa265018c60500983, 0x4300683040358260, 0x23726003870300, 0x8ca600159b500126, 0x2120041303018c70, 0x20105b1001b93400, 0x1242540123254012, 0x225304a620501202, 0x42015737003fc204], fw [0x175330003730101, 0xc13120198214006d, 0x715010b100015b26, 0x503e924000543040, 0x1833140030301002, 0xf3010303204003e2, 0x6201803140158212, 0xc7b620264a5400, 0xc834000c5204038f, 0xf10015621503f620, 0x7046437001552430, 0x15f3210129b50003, 0xba30015225400532, 0x301c3b6303cc221, 0x102b4000b934003, 0xa01000267243007d, 0x713014f25403c564, 0x302e83600291a030, 0x1b21003c0610008, 0xcb40006d7300340b, 0x1003f620400c5304, 0x14a253011961301, 0x492540291b640147, 0x25400d5203014621, 0x6014524301442630, 0x6d7340192e52020, 0xb3700121b5301e66, 0x2500ea2600074210], fw [0x2b7206018326503, 0x1c35001822430159, 0xb130180276045b20, 0x4016422501b42120, 0x1220017d25200d, 0x203017c251006f3, 0x2101d2203000fa14, 0x17a214018eb4001, 0x7925400922400178, 0x254035b20701af21, 0x4017726501762650, 0x209b010110a50006, 0x2320174253018cb, 0x6000531000023716, 0x1d933000f760403, 0x22340007d7150009, 0xa530159103014c30, 0x4016c2520005a540, 0x1e6b51027ca53031, 0xd203013a206016a2, 0x5400112210169252, 0x15b3700001a5402, 0xb9b6301672540130, 0x330016523600e334, 0x3016427601632650, 0x4e221003860101c, 0x4321016126501602, 0x430087210015f254], fw [0x9a221021fb1301, 0x75360041ca0101a2, 0x254027a621021eb6, 0x2011f350003ba430, 0x13422101a024102a, 0x922104147600038a, 0x5200c7a4200fb243, 0x19e21501d822302, 0x5021203273120366, 0x30401f4a1200d020, 0x50105a4002b9a540, 0x537260379240002, 0x2321019926501982, 0x5300862210195215, 0x479204004532001, 0x9321601912650190, 0x24500bda50046030, 0x4021022002b72050, 0xbb2100264625010, 0xab6101c8215018b2, 0x62018a24302d8203, 0x6e301018825202, 0x53230040164100c6, 0x3400201b62018725, 0x4007933200c52430, 0x9971200a1a40011, 0xa2000022010121b, 0x6300842060291a23], fw [0xf92100038a2100, 0xe2205032c20401fe, 0x214029b33001d221, 0x201f13600159b530, 0x1c72140194b50001, 0xe20204a1b5001c32, 0x540121b0300bd640, 0x1c126500bd70301, 0xfc35202313010016, 0x21001a3a0402eb25, 0x1bf265013c1000, 0x478b400059b3001a, 0xca6003f622102916, 0x503bd6500059a43, 0x40834001ba26200, 0xa172301df32403b2, 0x35001b922401b725, 0x4003ba500140b500, 0x4147300053a5400b, 0x731301653250291a, 0x401b225401b1243, 0x19722501b022401, 0xaf2650115204015d, 0x70401ad254028220, 0x701ab26301aa2430, 0x1420200bda40030, 0xda6000b936000bdb, 0x6201a92650361250], fw [0xbd221003c30400, 0x4d22103b237001e8, 0x265008ca42035823, 0x15b3400264b640, 0xf3343000f10100c, 0x633001e624301e42, 0x3202b061301e6a61, 0x53a2101e125201, 0xb8a40007d2100355, 0x21301df265027722, 0x1021f60502912030, 0x7632100f7721016, 0x4202009970201272, 0x210110b300013100, 0x76a43020d23401, 0xd923500743030140, 0x70301d8254046f33, 0x10b30101d62510, 0x1ac6030085250004, 0x203034932002e13, 0x12017a25000bda21, 0x1d3243021830402, 0xb35000b522101f5, 0x20601d2253022820, 0x3007431201d02210, 0x194a4000db202047, 0x87500192f0403a05, 0x10270300b6b31], fw [0x478b50018e10002, 0x713140205251022a, 0x31401a3a6001b660, 0x30360b2300f03010, 0x2012540192e02012, 0x371301ff25201fe2, 0x6503ca2600025252, 0x1fd254039f30401, 0xec103000f614000f, 0xb6101c825201f924, 0x10233204003e2020, 0xa1a42003c206027, 0xcb6301aca04000f7, 0x13003860400d6312, 0x18331502ce37001, 0xf261001803160174, 0x3130076a4003bd25, 0x13c72101f52530, 0x26e26000f7321001, 0xd3020099a130129b, 0x60009630302b8340, 0x8a313013ca6000, 0xf7a50017730401f0, 0x224010aa4000f770, 0x301b325200e52130, 0x2212150212325014, 0x830401ea25204262, 0x30016322101f5205], fw [0x3e4204010b60602, 0x6920302a02260229, 0x253001e212019320, 0x60478100001d2140, 0x105b4002d8225022, 0x7252003ba4002252, 0x5402242530260234, 0x14222600bf33102, 0x2127602622060017, 0x213007b2050194b6, 0x1037d102041cb010, 0x111301025c204003, 0x1205026220400162, 0x320386b60018cb30, 0x232205021e24302, 0xf2330021d26200c5, 0x321018eb61037db5, 0x2032f20500142120, 0xf213016920400b, 0xda54010b71400bca, 0x2100f7a600292321, 0x21724101b732000, 0xb6a430291b53014c, 0x2040129a50046b20, 0x301ecb5302492140, 0x20d265024634001a, 0xc605020430502472, 0x1400a734001e3204], fw [0x5604002b33001, 0x732100209b610015, 0x2050009641014f36, 0x76a6002432140, 0x24226501e2713010, 0xb6030140706023f2, 0x6502f4221023d265, 0x3c4204043a20400, 0x1d312003e203000e, 0x2210414b40002920, 0x4023b25400933300, 0x16200325312002, 0xc215023726502362, 0x16013a2210009b60, 0xd93430360a1404, 0x173500274214027a, 0xb600306303012972, 0x101c023200602150, 0x234252016b221043, 0xb204009220502b0b, 0x630272213010b705, 0x232236030fb6003, 0x91b6300536050025, 0x21401b6703014070, 0x4048620501a8b040, 0x4c23000f7603027, 0x24300232230121a, 0x1301e23140054370], fw [0x1a7210041435001, 0x7d2150117a6501a5, 0x2320067231018ea5, 0x265242043b2050, 0x23654005f21301e, 0x33040110a41037da, 0x310070320037ca41, 0x4b304026026501, 0xab4100cc212010b, 0xa51025c265010aa2, 0x4012d60201ecb130, 0x290204006d10301d, 0xf325019a21000862, 0x5016d2210054234, 0x102a41027563002, 0x53265005023101c5, 0x2040282204005360, 0x4019d35002522650, 0x66220028d225004, 0xd231020a30400a16, 0x3028520402c9206, 0x3da205005322102, 0x502650168731024d, 0x2410201a12004621, 0x3024b23500ed3320, 0x29120400f7a25019, 0x2f02032c20602472, 0x65015b360003ba60], fw [0x28a265011770403, 0x6637000a5a210288, 0x2540085214044b30, 0x50287215039f3050, 0x832140059a50033, 0xb30604a520601b6b, 0x60004464300ae350, 0x35c205019271403, 0xbe25000203320099, 0x6130099b61000570, 0x601be21002ad3500, 0x302210129b21027, 0xe24301702230129a, 0x420391a420128a43, 0x274312043d33002, 0x7a25402792510159, 0xa63002361300bdb5, 0x1c22040194a500, 0x6d21401e272002a, 0x92340005605031e2, 0x501a8b500271276, 0x159b4302a723402, 0x6f234026e265009a, 0x204010b621006e24, 0x1018122501b8a300, 0x2aab5002a323102c, 0xd35002db20500f71, 0x632230062214], fw [0x155a52005370601, 0xf271002ab2540414, 0xb30020b360015973, 0x16d32104792070, 0x22a316016122102a, 0x72250223b5101b42, 0x4000fa610443204, 0x9835200a321400, 0x65204006d63202fd, 0x2500254312010ab4, 0x5430502a22540, 0x2a126500bc62101c, 0xb2100221326037c6, 0x2101b6100038fe10, 0x10ab210209b3202, 0x8f100029a23502fa, 0x203005d23200b6a3, 0x1029826502832130, 0x297235031c33003d, 0x4e0102d422302962, 0x5403523040205250, 0x15d604008030502, 0x5924202ce3500140, 0xa510057632029225, 0x402cc23402902650, 0xab203012f210013, 0xca240184262013c7, 0x301ed720035f340], fw [0x32e2210151a6001, 0xe130400ae34002ff, 0x32100d6215030521, 0x500d321400043300, 0x16534302cd243009, 0x9654043720301596, 0x30003c2040134204, 0x117604010b70400, 0x3bb600192e5003f6, 0x20502fc24302c624, 0x30264616002c3430, 0x2c424302c325400c, 0x221501eda510053b, 0x6101b321201a8724, 0x478303001e20401, 0x1220402bd24300bd, 0xa6001ed73102bb25, 0x202ba26500f73040, 0x105a60006e34002b, 0x6265038fe50015da, 0x21000632100b5234, 0x7d64303f620602, 0xb2221024ca6103ba, 0x610031d260042120, 0x502b025400583130, 0x2af262006e22101c, 0x371602ad25101943, 0x102052120323206], fw [0x2f12530459f1003, 0x7db41037cb51008c, 0x1000168a0201f130, 0x4014f3300194b410, 0x2ab33001d5210026, 0x33520192f430416a, 0x5000deb6000bc643, 0x14422102c032101, 0x9d37000c7a52003b, 0xb40018eb31001122, 0x30364205018ea430, 0xa1b40018ca43001, 0x2210406340031e2, 0x2100f3213003e206, 0x436b0100eb23401, 0xa624010ab62006e, 0x24001d6350033725, 0x27631202df2650, 0x10a7210186321007, 0x6330005520602dc2, 0x65008cb21028e312, 0x281b40018333202, 0xd823501e92050180, 0x33200cc342001722, 0x2d521402a82050, 0x115205021122101c, 0x826202b5214020f2, 0x2100403030016230], fw [0x16e20401a360302f, 0x426500c7643008c7, 0x3028f60402f2265]]
def PTl7 : List ℕ := [fw [0x1ff120010b7100, 0x9100000af45000a, 0x6120006a41001aa2, 0x2ef2400147030, 0x96400022a60000, 0x2000000bb30002ca, 0x30023b500018f62, 0x6721000ca0400, 0x3aa500017a640001, 0x27403001ef4, 0x3001fe430006a300, 0x11a300016a52002, 0x6030040b6000000, 0x5a010026b04, 0xaf620006b6000, 0x3960600274020009, 0x621002f100001fe6, 0x2001e4000015a520, 0x28a040045706000, 0x6b500031a300009b, 0x30000af40000af41, 0x2d254001ff4000, 0x2a020035b40001d, 0xa50001ee63002920, 0x30037b600001b400, 0x1ee40001eb61003, 0x8a310003720000a5, 0x10042205002aa40], fw [0x27f620038b6100, 0x1fa120027504001e, 0xf150009a210035b0, 0x30027e4200177030, 0x2ee010046a40001, 0x16240024b400021a, 0x2000080000039604, 0x27e51001ef5200, 0x1ea4300070000023, 0xa7000367060035b7, 0x2c607001ef020, 0x1e5000002b60004, 0x3b50001d610001ca, 0x14000af510044a05, 0x1ba23001850200, 0x18e54000e7040021, 0xa50003b100002e40, 0x1000ea7000152210, 0x60000018f04004, 0xe05002ef500022b, 0x7000050000040e02, 0xb100018f5400, 0x1d70300227050039, 0x6170003000000d10, 0x1ab700018f460, 0x1aa130036616003, 0x922100301000037a, 0x40000b606000a406], fw [0xa15004260400, 0x2ef40003f2030016, 0xa210027e620006a6, 0x51020006b230, 0xa0000040f60001, 0x1b2100083210005b, 0x620004b730003102, 0x24100000ba7000, 0x46b500003b620001, 0x100001c603000371, 0x381010002a700, 0x1fe140016240002, 0xe4020016a50003cb, 0x61002ef20000a405, 0x2fa700009b4000, 0x90000002b730016, 0x603001ff140027a5, 0x1b7400421000, 0x1fe250001b70000, 0x2604001e502001ff, 0x45001ee41003b607, 0xba50002c60300, 0x27f61002ee200037, 0xb700000b240021b7, 0x275020010a400, 0x1ef410010a60000, 0xeb700018e050008b, 0x50002fa50001ee35], fw [0x22b210005a5100, 0x166400004a520009, 0xb730025100004460, 0x4001a212002ee340, 0x24a63000d000000, 0x81000006a540021b, 0x300028a500043703, 0x2a300005a4300, 0xb040004a04001d, 0xb510027f20003aa7, 0x2a620019b600, 0x3a43003eb50002, 0x7f520001a63000c0, 0xb7060000100, 0x25b60000c20400, 0x1b6040037a300025, 0xb4000071020000a6, 0x30008b740018e030, 0x22a640002704001, 0x66210021a63003d7, 0x40002a540002b50, 0x3cb500007b6200, 0xb0000001a510027, 0xe4300007070001a4, 0x2310000382230, 0x1c100000ae65000, 0x2a500046b200020a, 0x5400006040038b60], fw [0x1a3300011b6000, 0x38100002ee30003c, 0x1000027f540001b3, 0x17b5000275000, 0x9a420027e21002, 0x7f410020a50000bb, 0x730010000000a504, 0x2ca05002010000, 0x1d32100367040015, 0x6030026704002ee2, 0x10009240000a1030, 0xbb400037b40002, 0x74000027a520008a, 0x23000ab63000b702, 0xae610007a4100, 0x26a1400236040000, 0xb20001d223001c21, 0x3000af31002ef540, 0x3f1000000b60001, 0xb221000d606000e0, 0x24721002e502, 0x8a51002fb7000, 0x1d6140039603002e, 0xf52002ee31000a10, 0x14b6000286040, 0x3b604001e101000, 0x6a610006330001e6, 0x13000af320017b21], fw [0xda54000031000, 0xca03003f604002d, 0xa030015b40001434, 0x2b12001ba700, 0x14370003aa60000, 0x1b2300236210024a, 0x600007a30001ef40, 0xba52000cb7000, 0xca510029a03002c, 0xa64000fb030016b7, 0x17321001d1000, 0x1ab400000b73000, 0xeb74001ff500001b, 0x200018f060009a30, 0x18e02003774000, 0x2ef320039100001f, 0xe60000ba41000aa4, 0x200296050001a700, 0x24b500002202003, 0xcb600025603000db, 0x23000a6100036b50, 0x46a700040f4000, 0xae43000af640014, 0x7050009a51002ba5, 0x2000af4200411010, 0x27e54002aa41002, 0x9a640028a53000cb, 0x740004602002ee52], fw [0x12b73002362400, 0x13f100044a700032, 0xa520029607002810, 0x2e50100185000, 0x1ea410001a30003, 0xdb600010a5100051, 0x600051010022303, 0xfa620015b5000, 0x3106001eb410008, 0xb630003101000ea2, 0x3002ee2400226250, 0x31a42000a506000, 0x7b51001e715001a7, 0x300030a530046703, 0x1d716001aa5000, 0xae500037a50000f, 0xa540020621001ca2, 0x10009a50000ea650, 0x446210021b50002, 0xef41000e706002ea, 0x320006b710011b73, 0xb740002ef0100, 0xda61002e5000017, 0xb7000023120004b6, 0x20017b400003b510, 0xf6070002a10001, 0xb740014740001b2, 0x3000ca230014770], fw [0xbb700012a6200, 0x1ba03000bb620013, 0xe41000f706004660, 0x30044a040013f400, 0x2f6030009b60000, 0xe221003cb7000022, 0x54001d6060011100, 0x1d6030012a5400, 0x1251000ab520009, 0xb500029603000c70, 0x6000e60400035000, 0x152500044205002, 0x606000ae6400002, 0x1500166060046a50, 0x14b24000e62100, 0x13101000ae31003a, 0xb2000113210011a5, 0x1001f500000f3030, 0x291000044603000, 0xf604001a3200009b, 0x610011b40002c605, 0x41a300040f0500, 0x367030013f12002f, 0xa210007106000710, 0x10010a63003aa400, 0x11a24000e703000, 0xae52001c2040018f, 0x3001b6060042a04], fw [0x18505002c61500, 0xfb72003f605001a, 0x7200046b40004260, 0x5000b340000eb130, 0x1c6060015621002, 0x9604001c7040022b, 0x6000071030045703, 0x3d7030043b0300, 0x17b2400003040039, 0x60700147600009a6, 0x37b500010b400, 0x86030015650001, 0x6b72000825100007, 0x210014a73000db71, 0x14360002123000, 0xc60600223210005, 0x1030013a400015b7, 0x20014a70000c2030, 0x31030034a53001, 0xc6050024a300014a, 0x65000a106000cb63, 0xa102000af6100, 0x1fe500028624000a, 0xe600044606000625, 0x40008a7000052430, 0x42040038b40004, 0x2a700011a5000227, 0x21001c2210003243], fw [0x15a210019a4100, 0x1d6130029205000a, 0xe120018a520040e0, 0x30017a63000af350, 0x1aa540001321004, 0x1a60002c6060043b, 0x6000267070016a53, 0x23603001410000, 0x396210011b610046, 0xa200019a32003510, 0x4606003ba740, 0xf1000025703001, 0x8a430017a5100267, 0x5001d101000ea03, 0x15a510001a5000, 0x1db710018f150038, 0xa230001b210010b2, 0x30016a410037a530, 0x4704000c605001, 0xda510018f5200267, 0x3000ba40001db70, 0x1e100000a40400, 0x3aa3000092420023, 0x6060035a240008b2, 0x10015a43001ca040, 0x6a40002c604000, 0x6b70003ab400021a, 0x600000703003d707], fw [0x15626000f25400, 0x2a70500017300010, 0x6400021a70003530, 0x30037a7000287060, 0x14b13000e265004, 0x4221001db210018f, 0x430009a700018605, 0x17b60000ae0200, 0x101000012302001b, 0x100001ea42001ff3, 0xc705001fe400, 0x8b60000f606003, 0xea540038b30001da, 0x23001ca13002c717, 0x45100000d25400, 0x1ba210006b21000c, 0x1000022b030013e1, 0x20024b700023a500, 0x12b02003f603001, 0xda71000a402001fe, 0x20002ef300018f05, 0xab41001da5400, 0x1ca65000af60001b, 0xa540018e06000d70, 0x7001aa12001b6050, 0x126020045b70000, 0x7730000e224002c7, 0x7000a1010004703], fw [0x1d6160004b7000, 0x40f030016b630018, 0xe150040f45002fa6, 0x3ab700030b600, 0x1ff430042603002, 0x7f50000c604001aa, 0x700025b72001ee15, 0x1e506000922100, 0x15b610040f52000a, 0xf500030b50000af1, 0x1ee5000087210, 0x20a210011224000, 0x6a51001d623001c6, 0x130041a50001ab50, 0x18e62001b62100, 0xca05001ab600000, 0xb21001db50000bb5, 0x23b71000ab510, 0xa4030023a21000, 0xaf300013106000e2, 0x30013100000f704, 0x4702000060500, 0x15100001fe30000e, 0x605003b603000d70, 0x30030b700040e600, 0x19a400018e46002, 0x710000185010001a, 0x600010a50000ae30], fw [0x26100001db6300, 0x1cb730019106001e, 0xe640019101000af6, 0x3000ae420006b400, 0x37614001bb61002, 0xa70003662400181, 0x100181020018f13, 0x18f420027f0300, 0xa21000267060042, 0xa050025a41000260, 0x200296060024a610, 0x20b70003fa70000, 0xae450018f0200006, 0x30044a030040e40, 0x2702001ff4200, 0x2b300037a600006, 0xb30001ab620014b0, 0x30010a7000466060, 0x38b700016b40001, 0xee5200405020040e, 0x1400122540019b51, 0x102400008b2000, 0x143030043b70001e, 0xf130018b62002163, 0x63210017b730, 0x1fe450014b70001, 0xf5060040f14000d6, 0x50002b700027e20], fw [0x1ff630028a5100, 0x2e10000282040011, 0xa400008b40003cb3, 0x1524300416040, 0x6b310018405000, 0x6a63003ab50000ae, 0x63003f6060005a52, 0xae40001d70600, 0x4a53001e106001e, 0x1020040f020029a5, 0x10011b70001ef120, 0x1ee60001a213001, 0x8f14002c1000011b, 0x300035705002c203, 0x41a70001ab3000, 0x17a400009b70001c, 0x7060006b10000ae3, 0x20021b2000237060, 0x2a63003eb70000, 0x1a640000321001fe, 0x610042204003ab30, 0x1ff20001622100, 0x1d7210013102000a, 0xf6500457040000a6, 0x4001eb52001fe230, 0x45705000a503001, 0x3e20000d60400396, 0x50012b300014265], fw [0x1ff10003eb6000, 0x14305000ca700018, 0x402001b2540025b7, 0x1b10001ab200, 0x9a530002a60002, 0x7e50002630400006, 0x7001ff64001aa60, 0x19102001e40400, 0x25626001b6030022, 0xb130021b72001772, 0x10018103001c6210, 0x13401001a254003, 0xeb400014b400018e, 0x320021a40001f212, 0x14a400022b4000, 0x18e04002fb72003f, 0xa03001ef61001065, 0x20b63000af430, 0x1fb500019232000, 0xd706000ea210037a, 0x2000373400022703, 0x18243000aa6100, 0x8a240025a400016, 0x10000232040022a4, 0xab310007a420, 0x44204000c205001, 0x5a50000a400002b6, 0x20001c203001f106], fw [0x21b60002322100, 0x3d100003cb400005, 0x104000f7030013e4, 0x410000046030, 0x27f40000c603003, 0x7b20001710000031, 0x40040100000ca24, 0xa502003ea5200, 0x12a6000102500018, 0x100001c6040021b4, 0x1e4020001b500, 0x1f1030024b30003, 0xeb52001ef600026b, 0x73000ae350030a51, 0x10b50000ba5300, 0x3e7260028a70001f, 0xf25000d705000310, 0x500243210029a050, 0x3b6060025b63001, 0xf243000af520030a, 0x42000aa430008703, 0x1ef35000af0200, 0xa5000027f600036, 0xb700014b050024b2, 0x1001ff60000d6070, 0x11b500043303000, 0xc7040023b6300117, 0x21001d254001c265], fw [0x1ef50000564300, 0x21a3000046040001, 0xb600008b70002f62, 0x1001f4020027f640, 0x242540003643001, 0xa64000e100002f6, 0x40011a600020604, 0x1e713002a10600, 0xf6030016a40001e, 0x4030008a50000265, 0x4001ef300014b210, 0x61000001651002, 0x8603001aa400030b, 0x300038b500042a60, 0xfa63001e61500, 0x4460500212540027, 0xe400000615000ea2, 0x40013e1000441000, 0x17340001ee30002, 0xee400008a4000202, 0x2100437040027106, 0x18403001560600, 0x27f630028b61001f, 0x10000317300030b4, 0x1ee02000f7070, 0xb6020000705000, 0xea04001ca03000da, 0x6300013300013501], fw [0x39a21002b24300, 0xba30002a232000a, 0xb61001e7120010b7, 0x2ee500023a040, 0x37b30001ef63001, 0xee42003e703003e1, 0x1e5010009642, 0x1aa30003b60500, 0x1ee1300221000043, 0x1000014721001ee4, 0x5002710300405000, 0xe606000e204000, 0x6a700012a630016a, 0x700039613001c607, 0x177400030b6100, 0x27f210025b50001b, 0x705003ab60002724, 0x3001da700018f160, 0x86510015a40002, 0x6265003910100157, 0x6002f2210013f41, 0x184000018e5200, 0x1850400007040000, 0xa60001f4030044a2, 0x10028606000aa310, 0x36b710027405001, 0x1a530024b6000066, 0x54002c2050018e56], fw [0x46b70000e6030013, 0x5000039b610004a5, 0x2b10000d6030, 0x3db500023b70000, 0x17210015a700027e, 0x30044203001ee32, 0x9a40001ff6500, 0x4b50000e624000e, 0xb72003aa20004110, 0x12a30001f5020, 0x1d7040004706002, 0xb1030018e4300361, 0x2a1020046706, 0x1ff62003570300, 0x1f4000010603001f, 0x5040014a74001fe4, 0x20014321001ef650, 0x35b600027e60001, 0xe50300127020013a, 0x410006730001fe15]]
def PTl8 : List ℕ := [fw [0xf410000e3200, 0xe610000e100000, 0xf6500005010000f6, 0x10000e4000005030, 0xe310000e45000, 0x402000040100004, 0x1020000e20, 0xf15000023200, 0x4040000f630000, 0x10600001000000f6, 0x20000f300000b500, 0xe640000e12000, 0xe500000f310000e, 0x3500005060000f32, 0xa400000a3200, 0xe410000f640000, 0xf400000504000010, 0x10000b610000e620, 0xf120000f10000, 0xe65000000000004, 0x50000e300000f52, 0x4060000f4500, 0xf600000f420000, 0x50200006320000f2, 0xe4200001030, 0xe600000105000, 0x403000010400005, 0x50000e520000e63], fw [0x5000000e43000, 0xf430000e150000f, 0x350000f500000a41]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 117 (Sgen 117 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_2 : span (Z 2) 2 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 2 0 = true := h_2_0_2
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_6 : span (Z 3) 6 12 = true := by decide +kernel
theorem j_3_0_18 : span (Z 3) 18 0 = true := @span_join (Z 3) 12 0 6 h_3_0_12 h_3_12_6
theorem z_3 : span (Z 3) 18 0 = true := j_3_0_18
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
theorem h_4_192_1 : span (Z 4) 1 192 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_193 : span (Z 4) 193 0 = true := @span_join (Z 4) 192 0 1 j_4_0_192 h_4_192_1
theorem z_4 : span (Z 4) 193 0 = true := j_4_0_193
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
theorem h_5_1164_4 : span (Z 5) 4 1164 = true := by decide +kernel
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
theorem j_5_1152_16 : span (Z 5) 16 1152 = true := @span_join (Z 5) 12 1152 4 h_5_1152_12 h_5_1164_4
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
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_400 : span (Z 5) 400 768 = true := @span_join (Z 5) 384 768 16 j_5_768_384 j_5_1152_16
theorem j_5_0_1168 : span (Z 5) 1168 0 = true := @span_join (Z 5) 768 0 400 j_5_0_768 j_5_768_400
theorem z_5 : span (Z 5) 1168 0 = true := j_5_0_1168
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
theorem h_6_2244_3 : span (Z 6) 3 2244 = true := by decide +kernel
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
theorem j_6_2232_15 : span (Z 6) 15 2232 = true := @span_join (Z 6) 12 2232 3 h_6_2232_12 h_6_2244_3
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
theorem j_6_2208_39 : span (Z 6) 39 2208 = true := @span_join (Z 6) 24 2208 15 j_6_2208_24 j_6_2232_15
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
theorem j_6_2112_135 : span (Z 6) 135 2112 = true := @span_join (Z 6) 96 2112 39 j_6_2112_96 j_6_2208_39
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_327 : span (Z 6) 327 1920 = true := @span_join (Z 6) 192 1920 135 j_6_1920_192 j_6_2112_135
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_711 : span (Z 6) 711 1536 = true := @span_join (Z 6) 384 1536 327 j_6_1536_384 j_6_1920_327
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2247 : span (Z 6) 2247 0 = true := @span_join (Z 6) 1536 0 711 j_6_0_1536 j_6_1536_711
theorem z_6 : span (Z 6) 2247 0 = true := j_6_0_2247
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
theorem h_7_1188_10 : span (Z 7) 10 1188 = true := by decide +kernel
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
theorem j_7_1176_22 : span (Z 7) 22 1176 = true := @span_join (Z 7) 12 1176 10 h_7_1176_12 h_7_1188_10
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
theorem j_7_1152_46 : span (Z 7) 46 1152 = true := @span_join (Z 7) 24 1152 22 j_7_1152_24 j_7_1176_22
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_430 : span (Z 7) 430 768 = true := @span_join (Z 7) 384 768 46 j_7_768_384 j_7_1152_46
theorem j_7_0_1198 : span (Z 7) 1198 0 = true := @span_join (Z 7) 768 0 430 j_7_0_768 j_7_768_430
theorem z_7 : span (Z 7) 1198 0 = true := j_7_0_1198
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
theorem h_8_60_11 : span (Z 8) 11 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_23 : span (Z 8) 23 48 = true := @span_join (Z 8) 12 48 11 h_8_48_12 h_8_60_11
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_71 : span (Z 8) 71 0 = true := @span_join (Z 8) 48 0 23 j_8_0_48 j_8_48_23
theorem z_8 : span (Z 8) 71 0 = true := j_8_0_71
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 117 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (44 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108719__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_108719__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919288204179953111173326438400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919288204179953111173326438400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108719__k10.upper, PEqualNP.Outside.V_meta_108719__k10.lower⟩
