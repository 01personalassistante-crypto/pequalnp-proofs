import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_108246__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffecffffff88) 64) 0xffeef0e000000000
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
def rowsT : List ℕ := [3, 5, 6, 7, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 48, 52, 52, 52, 52, 64, 64, 65, 65, 65, 66, 66, 66, 66, 68, 68, 69, 69, 69, 69, 70, 70, 70, 70, 96, 96, 96, 97, 97, 97, 97, 100, 100, 100, 100, 67, 37, 38, 39, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 49, 81, 50, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 37, 49, 38, 50, 98, 39, 51, 99, 37, 38, 44, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 49, 50, 56, 112, 53, 54, 60, 116, 72, 80, 67, 73, 81, 67, 74, 82, 98, 76, 84, 71, 77, 85, 101, 71, 78, 86, 102, 98, 104, 112, 99, 101, 105, 113, 101, 102, 108, 116]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1f03e0, 0xf0478e0f1e66666c, 0xd995b0f01e070038, 0xe071e66666cd995b], fw [0x213e27, 0x908bf017e787878f, 0x1e19d001e078003f, 0x7e787878f1e19d], fw [0xf21ff8, 0x3c092792ff807f0, 0x1fe1ef01ff803c00, 0x3807f807f01fe1e], fw [0x444449, 0x2513ffe007fff800, 0x1ffe00000000003f, 0xfc007fff8001ffe0], fw [0x888892, 0x4bfd248257ffffff, 0xe000000000003fc0, 0x7ffffffe0000], fw [0xfff104, 0x3fffffffaaaaaa5, 0x4aa0effe00003fff, 0xffff800000000000], fw [0xffffff, 0xfe2249048555555a, 0xb55f1fffffffc000, 0x0]]
def NN : ℕ → ℕ
  | 4 => 6
  | 5 => 248
  | 6 => 1137
  | 7 => 996
  | 8 => 68
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf870acfda8aed408, 0x838404767757dcf3, 0x6e8a236f422750a2]]
def HTl5 : List ℕ := [fw [0x34334289331131fb, 0x3236a5092f28c44c, 0x2ea5fbd92c0b4185, 0x2c0ad83e2bc870c9, 0x2ad99aac2a5b35c6, 0x29966546291f41e8, 0x27eb324226d693c3, 0x26854aa7262ffc79, 0x249616c423d7c56c, 0x2353facf221a208c, 0x221452d621113eea, 0x209f032b1dfec412, 0x1d073d821bd2ffbb, 0x1a9dab271a08bc94, 0x17fa59ce17a49dda, 0x178e725016de7d05, 0x16113fa615ade55d, 0x152202291480b018, 0x140e9eb412ebc86b, 0x12c307f011a670e4, 0x1187dded11601fa2, 0x10842b2c0e7c848d, 0xe0214040d95c2c2, 0xd2ff0240be73571, 0xbb52773098255ec, 0x8a26a34081880b4, 0x7000f280689d134, 0x63eb6160614ece3, 0x42790fe0301011e, 0x1ac6abf017d903b, 0xfe83d500f576f4, 0xde092d00a66f7a], fw [0x7d9f7e6a7d49c305, 0x7c416fb87b2f630c, 0x7aa5db4f79a94cce, 0x79296bf3789f9685, 0x73538bac73453ce4, 0x72fa25c672eafa86, 0x718548ec7102f05a, 0x6ecf282c6e9c7218, 0x6dd723806ce4f039, 0x6b91d57c6a68a9dc, 0x6a21b6dc69867af5, 0x690b7bdd67003b6a, 0x6630c4d264f006c8, 0x64530fef6447dbcc, 0x6325ed6e6252bbd3, 0x62149e1460ae361b, 0x6048ef705f8b2cec, 0x5ee4e7965d581bcd, 0x5c5d9e1a5bca16b2, 0x5b6d0c645a14e369, 0x583bc3a558200146, 0x580e28f856736053, 0x550de107547049c0, 0x5274e4524ed1c155, 0x4d75f3524b983e6f, 0x4a21eab4492c630b, 0x48f062d8486aad44, 0x4623a3af448f7816, 0x42082e9a4032cc51, 0x3f2cc5e63ea98eee, 0x3c797af53c47d630, 0x37e8de7136c62385], fw [0xc734d2fdc698d616, 0xc52e0647c367f86e, 0xc2d4f33bbfe24a72, 0xbfdfeb6abfd7c92e, 0xbe658cf2be5e8a71, 0xbd365520bc83e24d, 0xba6e0333b883dd09, 0xb39db6fcb2c39aec, 0xb2621ef2b1660840, 0xb10721fbb0c792b4, 0xb094fc50ae27418b, 0xacdd0ec5abdd1cc8, 0xa942acada8ffb823, 0xa8c7e0d5a82b9287, 0xa7de0f34a7637ed7, 0xa74878f3a4101d72, 0xa389fc02a0c39eb7, 0x9f25feed9e9f67ae, 0x9c9e9b069b8be36d, 0x9b8ad85a993f72c6, 0x985679bf969530a2, 0x963f8cd093fe6ba2, 0x937edb7392879f45, 0x91be59ed910e7e88, 0x8f941eb98e1a3fcf, 0x8cf309738c3e4ae6, 0x8c1843938ada9d8a, 0x8a17a0bf883722b7, 0x8663cbc7853dccc2, 0x82f5f482813568da, 0x80ba598f80561093, 0x7f4576487eea0346], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfea689defe8d237f, 0xfe66b4e0fdc2839e, 0xfda4ea49fcc41f1e, 0xfcaf6e9cfbc5de93, 0xfa471940fa324ade, 0xfa2206e5f7eda376, 0xf77c4e4cf73ad3dc, 0xf6181183f5b98eab, 0xf148efaef12b69c1, 0xf0a376c3ef12104f, 0xeef91958ee4cfaaf, 0xed872410ec2ccd0e, 0xeaef8780e911d29d, 0xe88f1489e8454adb, 0xe58cfa53e487b5a6, 0xe3f85073e39d37dd, 0xe1b3a90be1706f13, 0xe1192991dfdcdb5e, 0xde241af4dd0172aa, 0xdbce384cdb282bf2, 0xdb143ea0daa7855d, 0xda367215d896b4c1, 0xd7c7eb44d79edb67, 0xd4fdc08cd4fa5de8, 0xd4c372b3d4568b3e, 0xd2e67f0ad22290f6, 0xceb56f72cdb995c2, 0xcca68df4cc9a57fa]]
def HTl6 : List ℕ := [fw [0xd0d23960cfe6f0f, 0xce6de050caee577, 0xc004b200be299be, 0xbbef1ce0b9bb549, 0xb689e3b0ac0eed7, 0xabec6980aa39d42, 0xa94ccfe0a6cda7c, 0xa30865309d7439e, 0x9b508ba095663d6, 0x91a9c6708f6939f, 0x8b7a3c0085e8a6d, 0x800bdff07f388e4, 0x7922371071bef12, 0x7000f2806b7ec8b, 0x65aea3106255e00, 0x58b659e055bd27c, 0x4ec45b504b5e085, 0x4b1a133045a613a, 0x43c324a041aa562, 0x3ec07d303dd85c0, 0x3c4384903c2d4ca, 0x3c0bd0003a63f17, 0x39e99650392636b, 0x306d735029aa01b, 0x28c5535021cfa18, 0x1ed4eff01e51fe7, 0x1a1eacd019879e1, 0x12a519700f1884a, 0xdfb6e500da64df, 0xbaacb0009b0494, 0x9aec640088fe29, 0x3fd3ce0020bd35], fw [0x19804ebb19281362, 0x190bd1dc18abb47c, 0x1889e1b41875181c, 0x18687a841864340e, 0x18113502178150c9, 0x17098dba16e9b531, 0x16d4e6cf16c4a2d6, 0x16b2979716adee29, 0x1695d0e816388772, 0x15f19bdd14957f52, 0x14711772145b8465, 0x144631b71430b155, 0x141eea3d13ed7785, 0x13dd6fcd13b09c78, 0x13831b78134aaf69, 0x131b8efc12f520d9, 0x12e6a78b12a5eb2b, 0x126a329b126650e6, 0x124aeafb1207f756, 0x116c81c910cbccd0, 0x10aae4a2109a0f32, 0x10662430105b269a, 0x10482730103f4a35, 0x100e21260fcfdcd4, 0xfb779f20fb715f3, 0xf721a4b0f4a399e, 0xf11816b0ef2a9cb, 0xebff6b50e96e6d8, 0xe7c848d0e6e48aa, 0xe464ed80e308ae9, 0xe1c51160dc1fb19, 0xd61246f0d4612b4], fw [0x262997af2625105d, 0x2614614e260a1bc0, 0x25f124c925ca9ce5, 0x25bbd1b62590814e, 0x25762ba525450620, 0x24bb1ca024b82c70, 0x2476819b24524939, 0x2405f63d23f72885, 0x23cc875423c272b7, 0x23c1f6d323a2ab14, 0x2389ba00235515f1, 0x230b03f622ab4779, 0x229ac2f122652c14, 0x21ff11d220ca2cea, 0x204fc71e204da45e, 0x1fd35c6d1fa39d0a, 0x1f8a90e01f649ae4, 0x1f6401701ec76c06, 0x1eac296b1eab21a4, 0x1e65c58b1e5ca414, 0x1e11ab351df3976a, 0x1dead0691dc8d94c, 0x1d8eed211d862c44, 0x1cfb18a81cde99ba, 0x1c7269981c539117, 0x1bbeffb01b9b6c9b, 0x1b2fbf701b228876, 0x1b135b6d1b0950d1, 0x1af05be41a95434e, 0x1a762cb51a4a9f70, 0x1a2d39d41a26c41e, 0x1a22ef1f19c2aeba], fw [0x368ce92e3530e25e, 0x34ba8f0f349cf5ba, 0x3485483a34433d9e, 0x343aa48534298a88, 0x33caedb0338118f1, 0x337ae4013361415c, 0x33323a8a331fb88c, 0x331db85132d63b3d, 0x326fdd2732508149, 0x32352b2131fa4013, 0x31d4599031c49e15, 0x31af47343199e119, 0x31234c04311a1256, 0x311723053113d492, 0x3055ae4f304ad84c, 0x2f8e64572f3aff63, 0x2f39089a2f372bbb, 0x2eec03942e6536a4, 0x2e5eab142e490cd0, 0x2e427aa42e32df4d, 0x2e1fee002d594893, 0x2cdaaf7e2cc2a129, 0x2c1a7b062bb3eb75, 0x2b99ab1d2b17ea1b, 0x2b00542229d28c10, 0x294109012884e566, 0x2882307728595c10, 0x2857c35f2838ae86, 0x280eb371279b8234, 0x274fd1d227037e07, 0x26f74e1626e0062b, 0x26c4d69f26531c57], fw [0x4327e69342f00806, 0x42ae2712423cfeca, 0x42082e9a4148e0ff, 0x4132c5ca412d99b6, 0x411cc5e0411c5b98, 0x40c9dbb0407e21cc, 0x407a615840775f5c, 0x4072b6db40614561, 0x40603d28403d9a2a, 0x3fe5f0ce3fcb9b25, 0x3f4103333f2cc5e6, 0x3f108c203ef37328, 0x3eb6eec23ea7b8b9, 0x3e3580713db9d1db, 0x3db3dad63da35c34, 0x3d7cc8b43d36c199, 0x3d36c1823d20e68c, 0x3ced420c3cd28d20, 0x3c8abca93bbccbd7, 0x3b5594713b4d84bb, 0x3af0bfe63ad2adb3, 0x3aa15ffe3a80be07, 0x3a75270d3a6ba023, 0x3a62a3273a48f2e0, 0x39f83316396bb72d, 0x3948b0cb392e1d4d, 0x38cce69c38ba8817, 0x38759ba73855c86f, 0x3845626038218fc7, 0x381b0cf537f68f41, 0x37a7f5c437404713, 0x36d73bb936d0fe00], fw [0x502858a84fdff038, 0x4fdfeee94fb3cde7, 0x4e8295044e7805c0, 0x4e59d82b4e06ed21, 0x4d95cf154d66a02d, 0x4cfebfc94cfcf0d0, 0x4ce4cf524c8681ca, 0x4c80c4d84c57eea0, 0x4c361ed84c1a0d95, 0x4bcb60384bc456e7, 0x4bbf2cda4bbf2bc6, 0x4b78bb844b5f6894, 0x4b3821524b1ca107, 0x4ae2a7844ab49b8a, 0x4aa40b4c4aa0953a, 0x4a95d2264a85d260, 0x4a74d7b84a6116c2, 0x49b8df54498cf126, 0x49861e9f48c4dd76, 0x48c2fa4348addd71, 0x48ad742a489a48d1, 0x48582b0e47f5d0e3, 0x47e0d99d47d04929, 0x4794a4c4477c3698, 0x47197c9446fdd1b2, 0x464a73a64623a3af, 0x45c1ddd44594b390, 0x45748ff945725fbd, 0x45377d18448dce2e, 0x443792344427fb90, 0x43bc777343949ded, 0x43738778436b679a], fw [0x617bbb6261414a09, 0x6139d166611aca26, 0x604621aa602ef499, 0x5f0bac325ef6f0f4, 0x5edc597f5ea9de03, 0x5e5aea195d571878, 0x5d124db85cd5683d, 0x5c792dc45c5d9e1a, 0x5c5d1b615c0fbd30, 0x5bf5f3645be38379, 0x5bce14f55ad6403a, 0x5a7c6c655a692629, 0x5a585f9d5a54a057, 0x5a4c063b59e80fa5, 0x591c16e159122bf8, 0x58ea721c589dd888, 0x58897aa058866ca5, 0x58435356582bf02a, 0x57970e97574ca698, 0x569f70a75673f984, 0x56455bab563566bc, 0x56329761560790ba, 0x55ab03f155364d94, 0x5522204154fcb85f, 0x54cb35b554107edb, 0x53838ccd535af791, 0x530a2234528443ce, 0x5268809a52425b72, 0x51f6767651de2e1f, 0x51be58ed51923078, 0x515f47ab50d86e42, 0x50d5de7550d4ef98], fw [0x7158aa0871204395, 0x70dc1ace70c96904, 0x705e25d56fdcafef, 0x6f72394e6f348bed, 0x6f1af4616f17803e, 0x6ee0e9dd6eaab6e9, 0x6e73dc396e35792f, 0x6e21090c6e0f9245, 0x6d5fd0c06d36fc36, 0x6d145e4c6c48cc30, 0x6c36a0966c01cd0f, 0x6bd7492d6bb72e81, 0x6b745d416b2b4df5, 0x6a188f3e6a093d67, 0x69a788e86906da39, 0x690507fd689ee8b2, 0x6847340767bdbd5d, 0x67b7fcc9679a139a, 0x6772b182676be4cf, 0x6735e1a06732d740, 0x67170946667e4736, 0x66748b91665a2f74, 0x663cf9f6662171ad, 0x66163e8066061c99, 0x6605361e65fe296a, 0x65dff77165cefef7, 0x659e0745650d4930, 0x64596bee64301a29, 0x6326d9e062faaf51, 0x62d9a9e262c63f9b, 0x62580051624b4063, 0x61f8a0d061eea6ca], fw [0x826cfe6a820d3275, 0x81c59a6681ad2e44, 0x8194c50f818846c0, 0x811f113b80f541a0, 0x80981702808db9eb, 0x7fd21bbe7f9f690e, 0x7f7913607f3dff29, 0x7f380e8e7eea0346, 0x7eba86d37e9a0483, 0x7e21d8687e217a52, 0x7e19efa67e0a9365, 0x7da8cb8f7d7edb0e, 0x7d1baf1b7d134a05, 0x7cad6fd17c643c19, 0x7c44164a7c355fa2, 0x7bbdece57b878382, 0x7b5601c77b41a30e, 0x7b0980ce7a3b5afd, 0x7a13870f79fab7b9, 0x792949e379128bb1, 0x79003a0678d21ed4, 0x78797408786720e5, 0x7808759f778b97ea, 0x77731b0976bbef65, 0x754d3fca7546d3d6, 0x7530eb5f752a4205, 0x74fd4f2074de5f91, 0x74b8662574b0c4e4, 0x74018ee773718661, 0x724081b4723de5bf, 0x723080ec720a5c38, 0x71e3aa4771c72f43], fw [0x9004d7d18fe7d8d0, 0x8fe05eff8fa52926, 0x8f9cc1b28f8d9672, 0x8f77f7108f490cf6, 0x8f126bb48f063464, 0x8ea3e0af8e56fe67, 0x8e35da828e3194e8, 0x8e27e4d88e17815d, 0x8d8ac6cc8d85edf3, 0x8d7e413d8d76666e, 0x8d6b6bbf8d6239cc, 0x8d149aa78c02cabc, 0x8bae19888ba6119e, 0x8b9b50698b871da0, 0x8b3f0e048b3572e6, 0x8af8b73f8af83160, 0x8adfc7dd8a79bf6c, 0x8a3b8952899fd039, 0x8989fb6d89878c25, 0x896cefbe8960396a, 0x892b5f64890b6628, 0x889aeb1f885ab7af, 0x8816ed1b87627792, 0x86fced6886f2b75d, 0x862916e186089702, 0x85c9ccc185ae17c9, 0x85745a9f8564cb42, 0x8559af128551e307, 0x8515727884fe967c, 0x84eb97e1844529b4, 0x831507aa8305e7ce, 0x82d360be82b89060], fw [0x9c992a819c7e9ee3, 0x9c6d11cb9be81234, 0x9b8ff9ae9b891bcf, 0x9b8365849b4b1b5b, 0x9b490d249b364110, 0x9b01abde9af8349b, 0x9aa9d7bd9aa934f1, 0x9aa7fb949a9802e7, 0x9a82f2829a421a56, 0x99ec5ef199d20930, 0x99a54cfa995da786, 0x9952e882993f72c6, 0x98e40ba4989c327b, 0x97edb4a497e06fd3, 0x976598d49740fadc, 0x96dca9e896c9a96b, 0x9679b565967002e8, 0x965e6b4d963a5a8d, 0x963a381395d6809b, 0x954193e49532610e, 0x949f761e948ed00e, 0x943944fc94204ce6, 0x93ce4de393963d33, 0x935c92e19316af5f, 0x92f76a9592ee3894, 0x928adb17926517d0, 0x9264154e920731f4, 0x9204d56291b78ba5, 0x918892cd916b2b19, 0x910ceed5909607ad, 0x907db47c90736eee, 0x90675978905a77f7], fw [0xa979df4ea9741c9a, 0xa9110be7a8e0e6d2, 0xa8d0df73a87d5458, 0xa87196fea858d27e, 0xa84f37aca82cf6fe, 0xa8240e3ea803de76, 0xa7fafbc6a7d3c265, 0xa790a9a2a7178db2, 0xa6d08487a654500c, 0xa6484895a5f61c13, 0xa58e1d1ba546e722, 0xa5059b65a47de6de, 0xa4599959a4427c4e, 0xa41b507ba3dcfba5, 0xa3b40583a36a9d26, 0xa31ab35fa2fdcb29, 0xa2d327eda273b67d, 0xa26c5c9ba244bb54, 0xa1e068aea160b548, 0xa13a512ea1372381, 0xa126770ea11a181a, 0xa114026da0ffd5cb, 0xa0e7c407a0b236a6, 0xa09fbea8a0706cee, 0xa02c8c75a01a8262, 0xa00387499f945c8c, 0x9f4c41f49f406573, 0x9f25feed9eed6a3a, 0x9ead3a559e92ddb6, 0x9e3440de9e22cc54, 0x9dd2b0b59d4f2188, 0x9d28d03e9cda8cab], fw [0xb954e578b953d8c8, 0xb93a0f56b93957e1, 0xb842320db83fdb9f, 0xb8375a79b82e7f59, 0xb82d7446b813ca6d, 0xb7fb7018b7f94c32, 0xb7adb4beb7a88c0e, 0xb7a49108b74e1bff, 0xb74708dfb715cd06, 0xb69586a6b68360c3, 0xb639e39ab5f49d27, 0xb5e20eb2b5b47f7d, 0xb5397063b4eeec67, 0xb4e93b0bb4d7ed2d, 0xb4c8c73fb441ce71, 0xb3b21ba0b362cd14, 0xb352024fb31e3642, 0xb2d1b220b2c5102c, 0xb2466ff0b2276e78, 0xb212c00bb1d1dcdd, 0xb1c0f422b16cf513, 0xb1321968b0ecbd87, 0xb021775faffbcc5c, 0xafe62654ae914ebe, 0xae60f5d9add4bac8, 0xadb11a74ad87d657, 0xad4f6ee2ad26d5c8, 0xad17fd96acdb1e66, 0xab687ec9ab58d9ca, 0xaa56b4f6aa4b9718, 0xaa119128aa0b6290, 0xa9f23132a9c1cc91], fw [0xc70b34e8c6d971b0, 0xc6b8022bc69ca937, 0xc698d616c68c2a25, 0xc62b3a71c5e54899, 0xc5d6db87c59c0678, 0xc54cc699c50ef9da, 0xc4fa1ca1c4ce2e73, 0xc4061ac3c3eb14df, 0xc3e36f99c3a135f3, 0xc383c253c375b170, 0xc3355864c31bfb34, 0xc3104effc2fb72d3, 0xc2efbfd3c2dcc3e1, 0xc2797dbec277e754, 0xc2050663c18bb0f3, 0xc1762fcdc17256c7, 0xc1402d0ac10dd465, 0xc10bb95fc0b5cd46, 0xc04e3e68c04b8b93, 0xc014571fc00ce6bd, 0xbfbd4f4fbf78cf81, 0xbf504ea3bf2f2e23, 0xbee77b98be908f14, 0xbe31de01be2e00f5, 0xbe0a2bcfbdf25047, 0xbdd366c0bd663aa3, 0xbd5cac07bd49ec23, 0xbd177b4dbd04250e, 0xbca2300abc80db9f, 0xbc6ed703bc1f8f0d, 0xbb44756ebb272e1b, 0xbab51cb7baa87fce], fw [0xd4f72dd3d4aa0dd8, 0xd4968c3bd4729095, 0xd3b1f31ed37cf1ef, 0xd3356d00d32046f7, 0xd283eed9d1b91429, 0xd1a7c7ced1a1602e, 0xd17926ecd0f46550, 0xd0e78822d0d99473, 0xd0a1c10dd095fe12, 0xd08bd1f1d0064b4b, 0xcf950dc3cf8edfe3, 0xcf3dfa4acf04bade, 0xce8838dcce7555c8, 0xcdf560d7cdb83c94, 0xcda9bde7cd8d3c0e, 0xcd8398bfcd565252, 0xcd37983ccd0d1a56, 0xccf7ee2ccce6ac7d, 0xccb49391cca30ca1, 0xcc8d521ccc6de886, 0xcc31d57dcbff253d, 0xcbf408eecbd83f42, 0xcbcc1c9fcb673fa4, 0xcb422d07cb24e02f, 0xcb212d85caf6770e, 0xca492680ca08a6e1, 0xc9f2509cc9db7b0c, 0xc9d9ea6bc97faab1, 0xc94ac224c91106df, 0xc8b66559c8b645ad, 0xc87d2515c80689f4, 0xc77a3e43c7121917], fw [0xe3d76ee9e39d37dd, 0xe34dfd2fe33b7202, 0xe3153597e2d52834, 0xe29924dce2504b21, 0xe24404e4e1ff7f2d, 0xe0cd6780e0a05b73, 0xe072be25e0522f90, 0xe03ab819e02c4b07, 0xdff7c38fdfeab791, 0xdfd89940dfb692f8, 0xdf75db41df6c235b, 0xdf239df3dec2752d, 0xde5b8a43de59a710, 0xde43c677ddea92a0, 0xdddad98fdd8c7db0, 0xdd81b46edd452f53, 0xdd370ba4dcaea2de, 0xdc9313efdc828756, 0xdc75e3d2dc5482cd, 0xdb0828dedafea995, 0xdade4669dad9797f, 0xda8ee16cda3a4536, 0xda3339c4d907927f, 0xd8b9f8f8d8133cc2, 0xd7bcf1b0d795e1c2, 0xd73b0872d6b30865, 0xd68edd15d68d5bd2, 0xd6177d87d5ff9a99, 0xd5f57240d5e530d6, 0xd594a123d559939c, 0xd557daf9d54c79dc, 0xd52c1372d4fdef4e], fw [0xf3a11c30f37bedb9, 0xf369039bf35bafc6, 0xf3542ef7f349b2ec, 0xf3042049f2e95d79, 0xf195ea29f178758e, 0xf1660e9ff0e2cb52, 0xf0c868b7f0a31f35, 0xf0538814f0331fef, 0xeffcd23befb6b965, 0xef9b0674ef32c5e0, 0xee55fb8eed7336b7, 0xed43cc76ed22a824, 0xec97e54aec7f8677, 0xec7966b5ebf199ee, 0xebed1f15ebd0d84e, 0xeb35f619eaffa618, 0xeaef8780eae6215f, 0xeae0345beaccfa61, 0xeab92747ea987ff2, 0xea5c31aeea0015f8, 0xe9fc01e2e9bd6604, 0xe9a4d7ace950cf92, 0xe9323d22e911d29d, 0xe8fd80f6e8cfe5bb, 0xe8b63e82e85e13ac, 0xe805528ae7ff2d67, 0xe7dd8855e7850249, 0xe766f35be6e0220f, 0xe6110dfce5f0dc2c, 0xe5bcaf24e5bc3825, 0xe57a4fafe4e5cb93, 0xe4e57a10e41b30dc], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff8f35ed, 0xff79f443fefd5c0f, 0xfec775c5febb13cb, 0xfe868dbbfe7dd05a, 0xfdf353e5fdc70492, 0xfdc2839efd8cb2b0, 0xfd5d0989fd45547c, 0xfd430fe0fcdb8d70, 0xfc708522fbd47e47, 0xfb70aacdfb65965e, 0xfb35bfc6fad0aca6, 0xfaba50adfa6003da, 0xfa2ddedafa169441, 0xf9ccfea7f98727be, 0xf96f8792f8c0185b, 0xf85cec68f7b6da8c, 0xf73ad3dcf71a06a9, 0xf6d90e01f6d7f6d6, 0xf6c91ee6f6b176f3, 0xf6765d4bf671e728, 0xf6222a6bf6176cb6, 0xf53950adf48cb0b0, 0xf46a8730f4417753, 0xf430fbfcf42e608c, 0xf3d642ecf3b59236]]
def HTl7 : List ℕ := [fw [0x11a9c58511a35ea3, 0x10ec690f0fb779f2, 0xf1926260e464ed8, 0xe41e9bf0deabaee, 0xdab13d60d856743, 0xc9f6e2c0c8ee954, 0xc82e1a70c710e23, 0xc44854d0c366224, 0xbe8886b0b67e00d, 0xb448e190b3b8f07, 0xac35b0e0a8d7cd0, 0xa8a218f0a74fd60, 0xa6cda7c094248ed, 0x9285c0408cd436e, 0x849ef0c0823fcb6, 0x7da489b07afaa9b, 0x79223710783dd62, 0x7779d1f07513ec9, 0x71b2dda068d1934, 0x601f8d70587f48e, 0x57693e104ec45b5, 0x4a7ee7b0488387f, 0x45c0df0043b0881, 0x433435c03d0293c, 0x3b381a50361beb4, 0x2fdae6b02f730ae, 0x2d1f285025f4b15, 0x226f8ad021ceba0, 0x1b221ab014a88c4, 0x12caf0300ea5c0d, 0xd3867d00584f93, 0x3fd3ce000010db], fw [0x20dece3620c66426, 0x20c3f33120ab1fe1, 0x2048db03203b5b83, 0x1ff58c671fc068e1, 0x1fb7ce2b1f521276, 0x1f449ec11f0a52e2, 0x1f0a2a2e1eee5764, 0x1ede10721eab21a4, 0x1e8cdcb41e74a8a4, 0x1e11ab351dfc6c27, 0x1d8252d11d79b1e3, 0x1d6630211d3da080, 0x1c6adf6d1c1c9034, 0x1b9b6c9b1b7c4df6, 0x1b15391e1a95434e, 0x19dad2a7197e2961, 0x195f1e9d19132113, 0x18f8dd5518d479a8, 0x187e2d401825d47e, 0x17d8a480173279d5, 0x16e5935216ae9e69, 0x168db5971651fd07, 0x161715bb15d38254, 0x158c7e731551b281, 0x149cb720145b8465, 0x142924e9142714a1, 0x1426690713dd6fcd, 0x1392e8b31375537a, 0x136bbad7133b4af5, 0x1332040a1307c9d2, 0x12e6a78b1237a92d, 0x1218555511d651da], fw [0x321244a331ec2acb, 0x3199e119318512ab, 0x31381b3e311d0ae9, 0x308f113a308dedd5, 0x301c559830087b6c, 0x2fed4b552f78dffc, 0x2f4887172f0cce87, 0x2e32df4d2db33c34, 0x2daa91f42d6e68bc, 0x2d445c612ce1e621, 0x2ce13a872cdfb8d9, 0x2cc2a1292c96d185, 0x2c7215a72becd58a, 0x2bdb233c2b79239e, 0x2b012ed82ad326d5, 0x2aa95dcf2a660ba9, 0x2a6497052a4c3a68, 0x2a0cdac9294063bc, 0x288ac737288535aa, 0x28783ae028307b99, 0x27b8708827a29e2c, 0x27775e3527000133, 0x26ae4a312619f89a, 0x2619e37d25f13a1a, 0x25a70ca62590814e, 0x255a3fac24a359eb, 0x23ce5d0923a2ab14, 0x238320c523071015, 0x22ed0bd022df665e, 0x22def63a22c7f9ec, 0x222e018a2194a103, 0x21908b6320fcfd26], fw [0x425dc10b4141ed49, 0x412d99b64120941b, 0x4107e10e40ada093, 0x4044c32540346d84, 0x3fe5f0ce3fafaf2c, 0x3ef8c96b3e066582, 0x3d4eff863d04076b, 0x3bea58b63b7d87e5, 0x3b6a07f23b343db6, 0x3b29b07d3b12b0ce, 0x3b06ab993a520db5, 0x3a15719839f83316, 0x39f2a7a7399db494, 0x398135a63963ab96, 0x393842af39150584, 0x38f62d0338c2ccd5, 0x38218fc737e993b6, 0x37db140437c52462, 0x376bf9083737df3a, 0x372174d83718c8a1, 0x37002f1f36e4f87a, 0x36d73bb936a2f283, 0x369036963671ffb4, 0x35d67da5358f6014, 0x3581ab8534feed71, 0x34ba8f0f344cfbda, 0x34433d9e3437572b, 0x341903d833689093, 0x33508a15331fb88c, 0x331ef62732a7c62d, 0x32991574326fdd27, 0x325ffbb03255fd3f], fw [0x4ef504964ed83923, 0x4ea447984ea37cfc, 0x4e3c7d054db9bef1, 0x4dabec7f4daa08fe, 0x4d8ddc544d6de90b, 0x4d1298a24cd5deae, 0x4cc9dd684c7cb2d2, 0x4bf9dd364bd9c7a7, 0x4baa0c8e4b8e21c7, 0x4b78b0034b75ba06, 0x4b72efc74b2b4261, 0x4ad57b394aa40b4c, 0x4a6d2e5e4a42bad5, 0x4a2dd2954a25a021, 0x49d2f59d49d12783, 0x499df697498cf126, 0x496708a749653d15, 0x49623e074942f667, 0x48ea1e4b48cd55e2, 0x48c4dd7648bd16f2, 0x4831e32647a2f00e, 0x4779c22e473755a1, 0x4736aa0747062c92, 0x464a73a64642450a, 0x462fa5e64595ee6e, 0x45748ff94534929c, 0x4528965544f3234d, 0x44ba0685447e678b, 0x4434868c43fd9eaf, 0x4380308143167bfb, 0x42ee4ec742c7ac49, 0x42b6fd3a42941f12], fw [0x6204771761da1904, 0x618a91b4611aca26, 0x61132eec610b02b3, 0x60da2e20609983b0, 0x5f8f5f945f6a31b6, 0x5f586e545f53aee6, 0x5f47a88d5f319a02, 0x5f1fab4b5f1dc0eb, 0x5f108bc65e47dd3e, 0x5e4257b35d70919c, 0x5d647b925d1d1bc9, 0x5d02d9145c888cba, 0x5c6e37115c005378, 0x5bcf7f255b5e2238, 0x5b4a54a55b3191f6, 0x5afb65e25ad6403a, 0x5ac492c05ab64417, 0x5a030f625a00e6fb, 0x5975290c5935aba7, 0x59246b2159035556, 0x58b93e13587ddf20, 0x58772ba558413d87, 0x57f6e54557d2228b, 0x57be8dc357863186, 0x5745afca5715de1c, 0x544668f5541b9811, 0x53d6a526534b9c83, 0x52e8eeec526bec6c, 0x5268809a52508f61, 0x52425b72521a93e2, 0x51184ea45003dd48, 0x4fe829bd4fdff038], fw [0x7401cce173a98d7f, 0x738d2a8573425722, 0x732cfb9372f14ae5, 0x72d5334d724d9fdd, 0x71ed3090719f544b, 0x7163ab8f712d6385, 0x70f66c6270a43555, 0x702628b9700d92ab, 0x6f23a31d6f1af461, 0x6e53e0166e1c4570, 0x6e0f92456d7b2b94, 0x6d7b0a2e6d6083dc, 0x6d13df496c14c7a4, 0x6c01cd0f6bef4a1e, 0x6baec7d16ba0b885, 0x6b9481446b53af3b, 0x6b3cd9ab6b2e0bf3, 0x6b15a8b76ac062da, 0x6ab37a1b6a69d65e, 0x6a63b95a6a4781c4, 0x6a3616686a17a44c, 0x69fe08ec6915640b, 0x68b33d7d6891ec85, 0x686c938768124b39, 0x680f2e7167a81252, 0x670ea44c66c1744e, 0x665b7b40662f3727, 0x6628ba8b65e42062, 0x6547a2f164ad647a, 0x647d59d3642798ef, 0x63d945f362fa8649, 0x62c63f9b624843a2], fw [0x8559af1284fe967c, 0x84d3e4f084940861, 0x84452d88840e80bb, 0x83fefb3b83e552e4, 0x8331448782b8da6c, 0x823fe6d58194c50f, 0x819095fb80fe1fdb, 0x80fb147180cea216, 0x80b20f4f80a82848, 0x809fa7fc807e2a0b, 0x8012d8727fc975cc, 0x7fbb05af7f7c45ce, 0x7f7913607f4e39f7, 0x7f13057c7ef14b3a, 0x7eeddc4f7eec6dc0, 0x7ee3c22b7e19efa6, 0x7e0458da7db5404b, 0x7d860be17d5751c7, 0x7d1baf1b7c722e17, 0x7c0a2f867bc3a546, 0x7b9d9d997b5ae575, 0x7ad8be08796b4421, 0x79350a36792949e3, 0x79003a06784b7347, 0x781af5d278146704, 0x7808759f77a4efde, 0x778cca8d7776e1f2, 0x75eb7e94752a4205, 0x7529089175282db3, 0x751705c574de508e, 0x74dddbba745094d9, 0x744341047430d51b], fw [0x98e6b236989c327b, 0x98829bad9857feec, 0x984c60a5982a3152, 0x97b47f8997ac1cba, 0x970da60596b55478, 0x9656d86e95eefc60, 0x95d6809b95754316, 0x954a5b7c951c0ff4, 0x94a23d66948bf510, 0x9415b6f594032035, 0x93833c46925b4523, 0x9214fbc59204d562, 0x91ff4bc991efdbb6, 0x91aafe0e918fca44, 0x9142b7d3910a29f4, 0x90f3fd4190dbc2e4, 0x907db47c905a77f7, 0x8feb80d98f7e7811, 0x8f1d3d528eacf824, 0x8e9d302a8e66a9cc, 0x8e4505f48e3b8769, 0x8e0d4a888dcefd00, 0x8dcd59218d76666e, 0x8d6c04f08d643f86, 0x8d149aa78ce7dc59, 0x8c7688cf8bf9de91, 0x8be8d6568bbeb855, 0x8a85b8df8a022da0, 0x897baf8c8966b129, 0x887bec8d8879e519, 0x8736217f86e4a822, 0x8654c8d6858acc8f], fw [0xa9110be7a8dbb5b3, 0xa8b611b3a874b53a, 0xa850b574a7d80ed2, 0xa7bafe69a71128e8, 0xa6cf36e3a6baf259, 0xa6b22e1ea691010d, 0xa6656f35a649b3b3, 0xa6426c25a62c9759, 0xa5b2c0b5a59d90e4, 0xa5489a0da5459e5b, 0xa4e68824a4aa03f0, 0xa4837c34a3ec2124, 0xa3e9d109a279ce91, 0xa1fc632ea1e4902b, 0xa1d92368a13a512e, 0xa0db52e29f0f9a56, 0x9ef7d9629ed08e0b, 0x9ea643319e63f03b, 0x9e3cec0f9e3440de, 0x9e2ae2ac9e1e8f6f, 0x9dd6de3d9dd1e3c1, 0x9d8d17669d61ffdd, 0x9d0e49ec9bf050d9, 0x9b8365849b5d22bf, 0x9b4938a29b0a8058, 0x9ae257e59adc31ad, 0x9ad6a2249a681254, 0x9a617fd19a4b677b, 0x9a1ee54c99f2babd, 0x99d1b54e99be4b07, 0x99b5e5f199b38061, 0x99500bbd994a1c20], fw [0xb68360c3b674a51c, 0xb647e8e6b63e8a14, 0xb5e20eb2b5d10f3c, 0xb5a70048b4f41fe3, 0xb4ac0e03b4a0d6fb, 0xb478eee1b44f9a00, 0xb40b5571b40749c5, 0xb3cb9135b3ac4995, 0xb37faf9eb31c5151, 0xb2cb2798b2c189a4, 0xb2b36821b2791c87, 0xb251d396b2277f7c, 0xb2018c3ab1aa8293, 0xb1a0a8cfb19ffd35, 0xb16f7fc0b0c2e8d2, 0xb0ab9838b028da24, 0xb001631eafb36460, 0xaf91e983af268ae7, 0xaf2359b3af17735d, 0xaf0f2b6faf06f90b, 0xaea9cde0aea09b9f, 0xae914ebeae6b2675, 0xae30785bae2bef9a, 0xadf95b94add4bac8, 0xad576483ad0bc46c, 0xac59616aac454b36, 0xac2c6190abeba8e2, 0xaba8d403ab1c70c2, 0xaaf99a53aaba1d49, 0xaab84ef3aa24b6d1, 0xaa19025aa9862ef8, 0xa979df4ea9621c99], fw [0xc51432eac5113853, 0xc50f8cc9c4a67a62, 0xc47c2f26c474d479, 0xc4493437c3d0f35e, 0xc37a6390c379e23f, 0xc3732073c32f8582, 0xc326eb3cc2efbfd3, 0xc2c0f5b2c2b892fa, 0xc22d7e52c215cb61, 0xc1da1ab3c1af02f8, 0xc1a83751c148d69a, 0xc13ced96c097dba5, 0xc048bc5ec02b2c03, 0xc014571fbf75c3d9, 0xbf0ef887beba0cc1, 0xbe5c7742be3ff854, 0xbe02793fbdd43354, 0xbdb69e59bdb4efb1, 0xbd7fb237bd3cafe4, 0xbd04250ebcffb898, 0xbcbd1e4ebc83e710, 0xbc7c9eb4bbeedde0, 0xbb600cc1bb423ec4, 0xbafd9772bafc2c8f, 0xbac56840ba9f6cd1, 0xba7d5112ba50b435, 0xb9fe7646b9cccfd8, 0xb9b60160b99c49e9, 0xb97d2897b96509d6, 0xb93b2ce3b9029e2e, 0xb83974b1b832959a, 0xb743d176b6ee6579], fw [0xd37cd82fd3382292, 0xd2fb3fb3d295b84d, 0xd278819fd2571b69, 0xd22db263d1dd9453, 0xd1cc7eb2d1a1405d, 0xd1528bb0d0bc19e6, 0xd0adda87d09d5866, 0xd0988a55d080c907, 0xd021830fcfe6efa9, 0xcf9a4b16cf916e46, 0xcf42e406cecccd10, 0xce72b839ce23132c, 0xcdda1b08cdd4b554, 0xcd71c0d1cd5b9e13, 0xcd413af2ccce8c07, 0xccc8d6a9ccb49391, 0xcc9e1019cc938a63, 0xcc46f9cdcc399f50, 0xcc1698ddcbd83f42, 0xcb845b49cb0ea379, 0xcaf2ff54c97dba52, 0xc9081f45c8ff3d60, 0xc849aa02c81b20c8, 0xc80b1ab5c7fab90e, 0xc7b3285cc7a4e5c4, 0xc7866ef7c7692d34, 0xc703c5a0c703b0e3, 0xc6eb49dbc6b42d14, 0xc65fb1c0c6510420, 0xc64ff746c58c2a24, 0xc58693acc53e44ce, 0xc53d9934c52de5ee], fw [0xe39d37dde3519c12, 0xe33b7202e2e4710c, 0xe2608a35e23aef99, 0xe1bee3fce19cb88d, 0xe1099c94e054d1c2, 0xe039f60fdfbe9720, 0xdfb692f8df69a26a, 0xdf1c19aadf1a8340, 0xdefbe9e2decbcdd1, 0xdea7a24fde9a2849, 0xdddad98fddc88ff3, 0xddaf5537dd73f4b5, 0xdd452f53dcee277f, 0xdc5feb3bdc1b6b6d, 0xdbecdd3ddb7cd5ce, 0xdb240af6db1143de, 0xdad479eddad09ce1, 0xdaca2f33da94ec33, 0xd9df7b0bd9cb3359, 0xd8caef89d8c22af9, 0xd8a01554d856554b, 0xd7c9ca07d7a187f4, 0xd781a197d764bc5b, 0xd72497e1d7177e3e, 0xd6f1564fd64263e7, 0xd6038352d5f78164, 0xd5d77253d594a123, 0xd54242bfd530a0a6, 0xd503db1ed4b66659, 0xd48cadddd4739c5d, 0xd4729095d4472cf4, 0xd3b868f2d3ae9d25], fw [0xf3e96f69f3d9caad, 0xf3d642ecf3ae335d, 0xf3826e3ff32576f8, 0xf237c448f21f3987, 0xf1ea588af1c3ac07, 0xf1a08b3af1384722, 0xf0b55a2df0749412, 0xf04cf0e4f0331fef, 0xf01f8ddbefef01f9, 0xefe5809aef36fa65, 0xef1d0a68ee86ae10, 0xee0dd872ed9457e2, 0xed8d9212ed2e6ddd, 0xecefc672ecc38e78, 0xecc2c047ecac8ae9, 0xec9b997dec37a9af, 0xec317bcfec30ea15, 0xec065484ebf199ee, 0xeb2580adeae77d39, 0xeae0345bea5ad880, 0xea2c0953e98dfc26, 0xe90526f8e8ed2ae4, 0xe8a1c129e7e63250, 0xe7e4c8f3e7d02a18, 0xe7850249e741c0ad, 0xe6f1b5e8e6ebc26c, 0xe698dbb2e694ec88, 0xe6161d9ee558e199, 0xe54f454de51a3a2e, 0xe4ab8c87e4916d24, 0xe4362654e3e70ab7, 0xe3d329d2e3add0d4], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffae5119ffa6301a, 0xff3d5adefeccf28e, 0xfe851938fe034054, 0xfdb00d97fcf7f6d0, 0xfccee6f3fcab2e30, 0xfc708522fc101ba8, 0xfbd47e47fbd163ff, 0xfad0aca6fa1406a0, 0xf9e7cb3ff96ff2c0, 0xf96f8792f94eb21e, 0xf8f8eef2f8e4366d, 0xf8d39f85f89bcf44, 0xf77bf795f70fdd63, 0xf6f2eaeff6ef3811, 0xf6d956c8f6d5d5b0, 0xf6187c98f6176cb6, 0xf5c32b8ef5abc6e9, 0xf5260c61f4ea5bb3]]
def HTl8 : List ℕ := [fw [0xd2fb3fb3d278819f, 0xd0988a55c7866ef7, 0xbe3ff854bdb4efb1, 0xbc83e710b4ac0e03, 0xb40749c5b3cb9135, 0xb1a0a8cfb19ffd35, 0xb0ab9838af91e983, 0xaf2359b3aa19025a, 0xa9621c99a59d90e4, 0xa0db52e29dd1e3c1, 0x989c327b84fe967c, 0x74de508e71ed3090, 0x70f66c626d6083dc, 0x6b53af3b6a17a44c, 0x686c9387647d59d3, 0x63d945f35f8f5f94, 0x5f53aee65c888cba, 0x5ab6441758772ba5, 0x57f6e5455715de1c, 0x4e3c7d054cc9dd68, 0x4baa0c8e4b72efc7, 0x49d2f59d49653d15, 0x4831e3264434868c, 0x3b06ab9937db1404, 0x3737df3a33689093, 0x2f78dffc2c96d185, 0x23ce5d091f0a2a2e, 0x1e74a8a41c6adf6d, 0x1a95434e18d479a8, 0x16ae9e6908cd436e, 0x7779d1f0488387f, 0x43b0881003fd3ce], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf9e7cb3feae77d39, 0xe7850249de9a2849]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 4
  | 6 => 18
  | 7 => 16
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x422750a2
  | 5 => fw [0xcc9a57fa7eea0346, 0x36c6238500a66f7a]
  | 6 => fw [0xf3b59236e41b30dc, 0xd4fdef4ec7121917, 0xbaa87fcea9c1cc91, 0x9cda8cab905a77f7, 0x82b8906071c72f43, 0x61eea6ca50d4ef98, 0x436b679a36d0fe00, 0x26531c5719c2aeba, 0xd4612b40020bd35]
  | 7 => fw [0xf4ea5bb3e3add0d4, 0xd3ae9d25c52de5ee, 0xb6ee6579a9621c99, 0x994a1c20858acc8f, 0x7430d51b624843a2, 0x4fdff03842941f12, 0x3255fd3f20fcfd26, 0x11d651da000010db]
  | 8 => 0xde9a2849003fd3ce
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x8321003, 0x5342004e241005a2, 0x2000652210010240]]
def PTl5 : List ℕ := [fw [0x181334017c33400, 0xbf315016d3250198, 0x314015832300f431, 0x4017233101503250, 0x11c312000b314014, 0xb335008523100203, 0x6000f83300081315, 0x1be22100f435101, 0xa53320047a420127, 0x334001431400be20, 0x3001c31300ab3510, 0x1093250025a42019, 0x430500fc32400893, 0x41009933200f6334, 0x1e026000ee31200, 0xea31500e73140109, 0x332005b30100f632, 0x300da32100833040, 0x10c305010c320004, 0x7000019430400002, 0x2000ce3340154321, 0xc9323007d35100, 0xb632500b53150025, 0x41332011f32, 0x400f822100a43240, 0xa031200e0343010, 0x9324010433400533, 0x3200b63120397331], fw [0xa304021d33200, 0x91332005b3320291, 0x32101f9221023074, 0x2aa31303043140, 0x27e324027b314027, 0xa313006234100477, 0x230204342003a331, 0x25e314025a31500, 0xbf36102112200251, 0x3030025723024c31, 0x5018a34102413140, 0x24c33101f9330006, 0x623000f132100b12, 0x1301943060164350, 0x253325008136100, 0x21352021a3120048, 0x3010412b01028c33, 0x40285312020a3130, 0x1db313005e361026, 0xb31200ae315012ab, 0x3005e351008a214, 0x1e5336023735203, 0x8331201cc3240034, 0x2130004232014c00, 0x19835100b73120, 0x1b231400a7312028, 0xc31301a331401a13, 0x2101f533201d4305], fw [0x87314005831200, 0xd123203c23420112, 0x3300135352025c25, 0x1d636003aa3400, 0x6d3410207304038, 0xa332011935101c12, 0x2400fb3620298343, 0x363350014f31200, 0x1b23200c13140021, 0x3620284342018d36, 0x39031303423400, 0x3ef33401fd231033, 0xf340041035002262, 0x41035a3520327340, 0x175213034c32500, 0x90202000d3230092, 0x342025c230008f33, 0x2008522102b43120, 0x3a233402f5351038, 0xe32102a8740010c3, 0x60005e3520303351, 0x5e310023e31602, 0xec35000213240128, 0x2320148361022a30, 0x600af332017a2410, 0x223420018352000, 0xe332000b35202f53, 0x1402bc3150000210], fw [0x503420, 0x8b3250088312006, 0xf30100b234202e23, 0x6100e93420079325, 0x74314007333500, 0x72314007c3230067, 0x324005130100d034, 0x1010721202033510, 0x19b221004033400a, 0xf341003831300b63, 0x24032f2500054340, 0x14321009734000, 0x93342000d3240061, 0x3320009334000334, 0x50001312005b3410, 0x793240077312000, 0x33240081314012aa, 0x5102eb2510054330, 0x68303042234201, 0x8d305008a2130049, 0x3140048314000f32, 0x1033933101933510, 0xc31200fb332002, 0xd33202a0240001d3, 0x3400133140012312]]
def PTl6 : List ℕ := [fw [0x17521603bda6000, 0xa43500034341020e, 0x361009a321006033, 0x21eb4300253130, 0x28321013f340008, 0x735202b437000270, 0x3cc20500f4205, 0x16621500d631201, 0xd331201e6350008d, 0x32100cbb51008c32, 0x302c1350001f0000, 0x7d314008a321013, 0xf37001cb35000843, 0x3200833250033212, 0x1600001ac27000, 0xd23210080321007f, 0x34500ec314002b31, 0x2003332503953500, 0x1f714018d324007, 0xb315014230501013, 0x4016420401e2250, 0x14335000e231401, 0x6b33200d635002e5, 0xb040121305033e20, 0x300b2340006b3140, 0x1843600045343006, 0x83340181a5000cba, 0x610001000007f314], fw [0x34e340020e36001, 0x42314011c3500016, 0xa530125220024136, 0x10214350015d3040, 0x10e212020e321028, 0x730401d1a520251b, 0x42018433000c7314, 0x8e703000520401, 0x531200bb32402ab, 0x360004e00001dd20, 0x5000330402113140, 0x277140001a5301e, 0xb13035d20400b53, 0x34003f3120172221, 0x2133000b334500, 0xb234101e2206011c, 0x33403ae30401a230, 0x500ae31401163140, 0x318204022e360004, 0x121300a034100ac3, 0x14004a73400b8332, 0x3c00001dd20601, 0xa122400a6334021f, 0xb03019a33201d2b4, 0x101d1b14010d3210, 0x32f204002a20300a, 0x233403ae370009f3, 0x3101003410102205], fw [0xc6b1400bdb5101, 0x1314015f350021e, 0xb41027533102b434, 0x1a6101673140, 0x1d1a600281b6302a, 0xb304010c32101633, 0x130144212019e332, 0x15f334026a35101, 0x28a60000a3200143, 0x321003ca53010220, 0x3020fb1200553260, 0x39b2060175206027, 0x30401da214014f3, 0x23008a7210365340, 0x74243007535102, 0x3234000ef312030e, 0x3300067312010035, 0x1028836000513200, 0x26a3500281710005, 0xa303006da2100693, 0x4200e633400e5331, 0xe231500e134102, 0x32350006500001a9, 0x21600dc341003c73, 0x102c230401dba500, 0x331000d8315008, 0x825001a921200613, 0x1200c6b1300f3204], fw [0x1020402f834000, 0x3130101633520099, 0x3170012303001b35, 0x8120401103210, 0x6035002ce330014, 0x2315038420600553, 0x1005135000c0232, 0x2530301b930402, 0xce34002e23600018, 0x32102bfb53006da2, 0x3006271202bbb130, 0xc35000bda5101d, 0xd204015624002bbb, 0x210016b40003f352, 0x65a54013033400, 0x85316037520402cd, 0x226036d370015231, 0x20062a530120a500, 0x20721402d2205006, 0x2b51011833201de3, 0x201783500178214, 0x116315028632103, 0xc3350011c32302f7, 0x205010c30402d422, 0x1009723203063600, 0x16a205016e332025, 0xb34000a035100f32, 0x501abb03038e305], fw [0x3d5b4001fb35002, 0x5e21401d33430181, 0x3130139205001020, 0x3001930103a12050, 0x127221003332403b, 0xc2050142360039b2, 0x700b7204018d312, 0xa9a14035f34000, 0x313020167315012c, 0x20500c63150281b6, 0x401c9334021a2050, 0x163314014d36001f, 0x7203007b30402817, 0x500292206026f370, 0x270305039537000, 0xa324000bda6003b7, 0x360010033200b330, 0x4000e230013f3600, 0x1a92060080304002, 0x9203011173000a22, 0x303332050019314, 0x693010147b0202, 0xfe340004aa6300e5, 0x221002d212021137, 0x1030630400dc2210, 0xdf000029133101e, 0x9270033c360008aa, 0x5300343010247324], fw [0x18360014000001, 0xac25002ae22101e2, 0x203018c362009134, 0x1ed35000362210, 0x18d3250102212005, 0x1330002e30502793, 0x502fa3400292204, 0x3ae36002bfb5402, 0x70370029f20500cd, 0x71300dfa6402bbb1, 0x4024922101392210, 0x29220701a2312009, 0x5204000630300913, 0x600143360014b221, 0xd5a54020c20501, 0x2720300753010189, 0x334006e24001e933, 0x4006032101423040, 0x33433000cda64009, 0xf3300059324025d2, 0x60009137001b1302, 0x31ab53015b31200, 0x5c221018133402e3, 0x3250051321000a33, 0x147b0300b17340, 0xd823000bdb40000, 0x4221016b31502fb3, 0x510029204010b221], fw [0x35d20300a326000, 0x87203017c000036d, 0x350034e360024e31, 0x40181734034aa040, 0x39cb0302cd225007, 0x4225037520603d7b, 0x5000b033201d1314, 0x2e732101e7b2100, 0x5537202ad212021e, 0xa50001e202012c20, 0x601aa20300ba2130, 0x1e2270036e34000a, 0x724301ea350009e3, 0x52036d340028a243, 0xe434001c731400, 0x4920500fb232016a, 0x20300e3221033920, 0x4008e75002173500, 0x492030144203002, 0x7a61012130402b03, 0x40039b20401b6332, 0xfda24039533000, 0xb1a6300fdb210208, 0x33201eb32100d121, 0x7c20101843500, 0x143370034e370002, 0x771301e333200f7b, 0x600308321007c203], fw [0x27b31302bf70601, 0x8c31200f7750011f, 0x350026f305021a20, 0x4027032400382100, 0xb3360036e36002f, 0x72040160a5400c6b, 0x15017ca13007b210, 0x1a733100f320302, 0x1fb2102af332024d, 0x20300f122000d230, 0x402c520400dc2050, 0x34ab53001f756032, 0x522102d220601ac2, 0x600df7510159350, 0x85371002e36002, 0xfb350003e3040016, 0x73201fa334028a22, 0x1e8340038c2050, 0xfda6101f4b41027, 0x6221028736001ea3, 0x401f63230147a64, 0x97214026420401, 0x45a5302cf3710031, 0x361006822100f320, 0x602ba30501ea3140, 0x24633401e8341000, 0x1734008eb5000373, 0x30009d240022d204], fw [0x260334023731201, 0xc223001a122601f4, 0x3303037520, 0x50057203006d7350, 0x1dc20403bc20401a, 0x5a64002b33001287, 0x50095205008e350, 0x28340019f30400, 0x6574202ba3040102, 0x20200c2a61024834, 0x1003d21200043020, 0x24333400f7b50002, 0xb340023f31201843, 0x4001e22040083361, 0xf1230035f35002, 0x38345038e3040148, 0x221023f304016d30, 0x1026f36001673020, 0x37db13023033401d, 0x6221001b30203ae3, 0x50022d34103a4205, 0x226313002920501, 0xd1714014e22103b7, 0x3500008303030a21, 0x400b3370007f2040, 0x247352004030301f, 0x331303d0306021a3, 0x34027e31203b7304], fw [0x3d35102be21200, 0x350003c721004e, 0xb13035f330002e37, 0xa974501ac2040, 0x12137002b436000e, 0xe2040300334003b3, 0x130043b410286345, 0x13422103c334001, 0x47b0500c82210336, 0x3040288370018320, 0x2013f350027b3140, 0x1cda640033361011, 0x5305009a34000bd1, 0x1003cb42029c351, 0x279304035f36000, 0xd822100bdb210270, 0x325003ab53012136, 0x2032400043a500, 0x14c3500018350002, 0x6321008e74502fe3, 0x5001d1a210021331, 0x35352012c20701, 0x442050027b530358, 0x23200183040027a2, 0x26322101c52050, 0x3100139206021, 0x833002b0350034a7, 0x41001fb1301a1231], fw [0x186221006935101, 0xac2030027715014a, 0x203025f351006c10, 0x1006db4001523300, 0x19e3140348205006, 0xd74002c134003363, 0x12004c243002e304, 0x16b4100b330300, 0x70b4200a9b6102bd, 0x32300d5742006db4, 0x100f735000e63210, 0x18310002031300e, 0x734000a221200cd7, 0x45024834000cb735, 0x2ae34503d1a0500, 0xdfb12030323003a1, 0x2040001b12031c33, 0x401f4a5203e23400, 0x1eb350013220400b, 0xd734026420301aea, 0x1601abb0401e7a53, 0x3131402b031300, 0xfb21703a720301dd, 0x2030233b01005221, 0x16c32400063130, 0x3a720500ae30401f, 0x4a50003d20203003, 0x500144204004d301], fw [0x153207004ab3400, 0x1432100833140111, 0x7350043b430233a5, 0x1009c35102907200, 0x292205008e760023, 0x3b51010d73400a62, 0x300099362024e316, 0x2f5334003c74102, 0xde34002f2a510271, 0x221033434000a9a6, 0x3e360001e2120, 0x1fb340021fa54003, 0xab5400fd74501af3, 0x2402373070139207, 0x2e434501a230400, 0xf774500603400035, 0x3120294230001430, 0x3030c33003ca2050, 0x2de330011224302e, 0x237002f720601ca2, 0x2401aea140013312, 0x351332014f30200, 0x27b5400fb21602d4, 0x33400c430201f433, 0x100bf202018c2400, 0x20c20400f221000f, 0x7b0300f122102383, 0x4001fb1400a9705], fw [0x233a41029074003, 0x92203008ab21002a, 0x213025b350033036, 0x2027124000e23320, 0x34633401d2a60024, 0xa342038e30601392, 0x402a73040031371, 0x37321034134503, 0x3e34500ea21000d9, 0x35101aea1300d822, 0xbdb3101c72210, 0x2223100fb215005, 0xa3240145734001a2, 0x21025d20400ac221, 0x395340027831600, 0x91350004e7050019, 0x3320050221015736, 0x1ba24302cd2200, 0x1a23600065b01004, 0xab0302bb75000cdb, 0x1303b737000b4321, 0xb3361022321000, 0xc2b53026d221034e, 0x3500064305000332, 0x300bdb0103113230, 0x3cc2040005260007, 0xb305030834502ba3, 0x7004eb14007a203], fw [0x37f403009933200, 0x1530202ab37000f7, 0x30301213030065b0, 0x30128b1302f2b410, 0x3c6303007d33200e, 0x737003783310120b, 0x130119b4200c2715, 0x313330009d24300, 0x1837000472050005, 0x221037433101c922, 0x102c03060001b410, 0x3c235000f7760023, 0x310101572030111b, 0x4200ff3610290a53, 0x8533203c234000, 0x95212010db210161, 0x240036631501a230, 0x20356362001e2030, 0x364334020d340015, 0xf3210270360012c2, 0x4000c2300233b31, 0x28834000bdb6103, 0x6e370001fa050160, 0x742028835001a122, 0x7001232102b43500, 0x4224000fdb1300a, 0x9a0403a42040233a, 0x6100df76102f5330], fw [0x33c350033c34002, 0x2870500dd21202e5, 0xa65002834103d035, 0x5b35002e82400, 0x39536002e2340000, 0xe343010432100c6a, 0x6002e235003d0304, 0x5931301ab75600, 0x1e3340392205001a, 0x345021c221016420, 0x3036d36000553240, 0x19020403bc203011, 0x4221007f22100502, 0x700145b12006db01, 0x8337102c720601, 0xad30201bd3600127, 0x2200072213007b32, 0x100d5b1302963520, 0xc3340306321002, 0xd20200e9340000a3, 0x1200b1b030008313, 0xb2321007934002, 0x12b50027c2040004, 0x345000333400cbb4, 0x101b137201f47310, 0x2ab30500c6b54038, 0x834101af37000c2b, 0x54006430400e8b61], fw [0x1ff715000131200, 0x1b31200ae3020078, 0x2120008304038e37, 0x3be350007a2210, 0x5834202d220701e, 0x745009931402f13, 0x500128b140004314, 0x81205026a30402, 0x69206005632101a1, 0x22501573040120b1, 0x4039b2050119b430, 0x50334005a31203b, 0xe3300014350037fe, 0x102143300062b41, 0x375207030630500, 0x9420502712600175, 0x2120394340012072, 0x101da21600403130, 0x853140055325030, 0x637002ef2030016b, 0x21033c370026f304, 0x340023134001, 0x15304003733100c3, 0x35000363150160b1, 0x3002b350026a3060, 0x9821500f030103b, 0x70502e5b0300313, 0x240095215036a330], fw [0x2d2204000332100, 0x4c31300c5320009e, 0x34300b3305005835, 0x201ff71200e73500, 0x5a36200c6715003, 0x63160198212001fa, 0x101da2150097210, 0x353430065b2102, 0xf7340103332009f, 0x3210027a21033033, 0x32072102ba3600, 0x9d2200099315001, 0x2350010535000343, 0x3200833240348203, 0x1f314007422000, 0xf301011c340004c, 0x2210081334006632, 0x1010c30503a52210, 0x10c33100e4350007, 0xb31400f0215006d3, 0x40003d203029f204, 0x2f7207031ab5000, 0x1532300ee2210031, 0x332000232203a120, 0x3008531501322120, 0x1aea12000a31300e, 0x73600008314036e3, 0x5000fb214003f343], fw [0x59352, 0x66345021834000, 0xd025001ef3400075, 0x332005a32501f720, 0x50083332008e3030, 0xe9350020721502e, 0x5b21005135200603, 0x3400017120095202, 0x2b313003435101, 0x43340007820200b5, 0x3400031351017823, 0x2007d35101b53400, 0x693320099301006, 0x3230181b3400cbb, 0x40004a33402a0330, 0x1b132502e826000, 0x47324016a22100ae, 0x3120348204018831, 0x3011e21200dc2030, 0x14232101d2b43018, 0x1713004720402873, 0x50020303017d221]]
def PTl7 : List ℕ := [fw [0x31735001c60400, 0x19b52000a3210043, 0xa50001c205002260, 0x2001ba210007e020, 0x2bf540030745001, 0xd7300015b610021a, 0x60001eb040036b70, 0x2f7350002a7000, 0x1b700034101003b, 0xa50000db60001d10, 0x7e32002b7050, 0x276060025a60000, 0x2b20003da50002e7, 0x51001a6050025a70, 0x1e370000eb5100, 0x30000033b600028, 0xa700007f530015b0, 0x4002be03003db200, 0xa3300000500000, 0x2000000ea4000010, 0x167040021705, 0x2704002d75700, 0x2f10100075050011, 0x103003ba40001c70, 0x5000960500111020, 0x20a700041f03000, 0x7f340007e50002c7, 0x350000000000d603], fw [0xf64003b73500, 0x2b030030100001b, 0x6060025724004360, 0x3003eb3000067040, 0x26b40001d750003, 0x9746000a0000029b, 0x60000d7040008321, 0x2d603000900000, 0x3c2030003730003e, 0xb50002d707001db2, 0x10000f300004a600, 0xe65000a350002, 0x7605002621400070, 0x19a400000e40, 0x2d100000040200, 0x1f60700060000014, 0x1000002a620001a2, 0x4003874200217020, 0x50000037751002, 0x5624003db30003c6, 0x400016130007f40, 0x20100001420500, 0xab4000357560034, 0x7340000a53000cb7, 0x1710200147030, 0x276030033746001, 0xaa70003834000241, 0x327420022604], fw [0x9a640009a7000, 0x77120027100001e, 0x7030021a030002b6, 0x1d74000397030, 0x86100019a51000, 0x46050000e640000e, 0x320007a530005721, 0x30b40001f60500, 0xc7020000f610000, 0x1010002b210007b5, 0x1000c0000006a740, 0x19a710003106002, 0x6b60000e7030019b, 0x51003a605000a740, 0x19a310005a6400, 0x3c746003eb60000a, 0x7210043604003777, 0x28a600039a040, 0x2e7060033b70000, 0xab60001f7060026b, 0x700015a600012706, 0x121000000a6100, 0xe1200001060006, 0x60200303300022a6, 0x97050001b210, 0x291000037750003, 0xb50001e7500026b, 0x300007f500014604], fw [0x15b60002810000, 0x153040040724001b, 0xa060019b70000d70, 0x3000ca630007a610, 0xea210007106003, 0x8b600021b60001fa, 0x21001fb610016b21, 0x1000007f6400, 0x147050024b500011, 0x1b605000aa3, 0x1d3210033a600, 0xe500019b31000, 0xaa400008703000d7, 0x50000f320025100, 0x1e3210036b4000, 0x4b700000f52000b, 0xa740002b100013b6, 0x2e716003db600, 0x3c603001d330000, 0x670500081000007e, 0x65002e6210016100, 0x3f735003e74600, 0x1e304002e6050001, 0x3030030b70000310, 0x4000e0000033b500, 0x373510025102000, 0xaa64002e60400163, 0x50000db210039a03], fw [0x1a60003da2000, 0x11a530014603000f, 0x7020019a610041f6, 0x20a60001e7040, 0x414050010705002, 0xbf0200180000031b, 0x6000367030000503, 0x17000000610000, 0x8b71001b7070016, 0x28703000fa6, 0x4001e350000e7230, 0x7e42002b500001, 0x2604000fa60001b6, 0x30007e64001d350, 0x3c606000fb6000, 0xea410007e400031, 0xb700039603000924, 0x30730000b1000, 0x16706001c606000, 0x7f610007101000ea, 0x6400062210007e62, 0x25604000eb6200, 0x533000256050007, 0xf420006703000e61, 0x300206040004a700, 0x29b500032603000, 0x86160015b030019b, 0x610038b500038740], fw [0x2d7040019a6400, 0x8704003c2210003, 0x10100106030019b5, 0x3ca0300047040, 0x111060037b70000, 0xb7020017a520041f, 0x2003db400006621, 0x16a250005b3000, 0x247400015a250002, 0x7500007f520014a2, 0x5000b6050041f140, 0x14a210013a74002, 0x1b7000027210013a, 0x700009702001d340, 0x7e60000fa5000, 0x3c60500157040019, 0xa700009b400024b6, 0x33b40000ea720, 0x9703001c000001, 0x621000b7070008a, 0x710006604003aa60, 0x7500000470200, 0x13a40001c100000e, 0x713000eb41000ab3, 0x41f04002e2210, 0x26b500021203000, 0xeb61002460300106, 0x500227050036321], fw [0x39604001db4000, 0x19a720010a210008, 0x715001fa74003960, 0x5003770600237030, 0x30b300032605001, 0x81060004b600026b, 0x20001ea750017106, 0x15a71001b22100, 0x1da650037100001b, 0x2060021703001eb7, 0x350000256030, 0x1ca250037303002, 0x1a020041e5000356, 0x6001ba150004705, 0xea60000175000, 0x21603003da600008, 0x7130002b04003610, 0x15b700041e600, 0xb6030003735003, 0xba70003672100074, 0x200091000031100, 0x7e52001110400, 0x272500017460019, 0x6030007503000040, 0x5003aa70001f6030, 0x41f500017500002, 0x6a60000f100000d1, 0x7340012705], fw [0x41a50000131000, 0x1db300008b210002, 0xa500000403002270, 0x2002674000011000, 0x1050001703003, 0x1321000a7420026a, 0x1400097410036b50, 0x26a300032a6000, 0x3960600074050028, 0x6030000e31000eb5, 0xe5200383300, 0x13a600043a60000, 0x87160031b40001e1, 0x34a020015303, 0x3b1000024a7400, 0x9b60001ab600007, 0x734001ba070023a6, 0x4003ca70001aa600, 0x67460010703001, 0x8103000574500243, 0x4000417140017103, 0x22a63000e60300, 0x373040037b500026, 0xa700021a640007f3, 0x1a2210000f410, 0x2bf030009b70000, 0x46020029b300035b, 0x61003db500007102], fw [0x6605000821000, 0x247030015b500038, 0xb300014605002d70, 0x50000e530016a710, 0x38b40000ca30000, 0xe7450000b1200026, 0x40001a500000e30, 0x11101001460600, 0xf620031b50000a, 0xb700028713001c60, 0x5003c204000d7210, 0x5b210008b70003, 0x3b300032a2100101, 0xc6020037704, 0x38350000a34000, 0x1a7030007f41000c, 0x7350000f50001071, 0x50013a5000016030, 0x8706002e603001, 0x3a200032a70000e2, 0x21001e7600005b40, 0x21202001b60700, 0xc605000eb600006, 0x6070001b40002471, 0x30005b50001ba050, 0x191000008613002, 0xd7060013b200009a, 0x10000b7460028a64], fw [0x2321000710000, 0x41e03000cb600014, 0x621000cb410041e0, 0x40037b040021a700, 0x127160020605003, 0x2a400018101000e6, 0x210000f020043a70, 0x15a70000b70600, 0x2bf6000171010035, 0x607001f606001db6, 0x1061300177030, 0x87210019b40002, 0x1b40002bf0500023, 0x3000b6070000406, 0xa730001ba0400, 0x257040004b430019, 0xa50001f2210001b5, 0x9b1000127030, 0x1b100009341002, 0x6a400003b420033b, 0x3100263400029b40, 0x415000037b0300, 0x510000356040032, 0xb310031b21001071, 0x60000e420002b140, 0x7e300001b51000, 0xf74500005040013b, 0x40001eb600009602], fw [0x1b2050014b7200, 0x1040016b50001e, 0x3600016a70000a75, 0x4110000236020, 0xab51002be61001, 0x66030007504000b6, 0x60004603000ea50, 0x1b030000f6300, 0x3bb61002b1000002, 0xa6000004010027a7, 0x1a6030007e530, 0x20603000b705002, 0xa103002b40300197, 0x45000b6020033a71, 0x1c703004070300, 0x237020038730002a, 0xe10003c6210032a6, 0x10005b700000f120, 0x31a61000d321000, 0x6b51001772400107, 0x700167510032221, 0x35605003310000, 0x157560005b230035, 0x60300147560022b3, 0x8603002e6060, 0xe340013746000, 0xca60000f603003ba, 0x30001b207002a106], fw [0xe510029a3000, 0x7e340000f510021, 0x6050026a20002be6, 0x2000ca7000067070, 0x8a700000506002, 0xbf52001a6210000b, 0x41002be32003da70, 0x7502002072500, 0x1f746000e1000014, 0xa700002b50000960, 0x30007f0200106040, 0x387500037306000, 0xe63001e756002be, 0x20019a60002af10, 0x2e607003c10000, 0x2be4300047030003, 0x105001d752000132, 0x1002b10600227040, 0x2af510022a70000, 0xf60001c6030014b, 0x70001c7510028a40, 0x1eb03003da4000, 0x1b75700167030037, 0x703003e1000034a0, 0x1001a72500147060, 0x7406002bf65001, 0x6721003eb70003a6, 0x4000aa500025a71], fw [0x25b620000f6500, 0x5b10001da70002a, 0xe500019b410022b6, 0x2bf3200066030, 0x1a6040008714003, 0x91000005b6000071, 0x400041000001a71, 0x2bf13002674600, 0x41e0200317210003, 0x103001ba03001eb5, 0x310200257210, 0xab500007f63001, 0xdb50003ba6000074, 0x10029b700031340, 0x247460009a4000, 0x106060007f600015, 0x703001b204002760, 0x4002770400237400, 0x4000031b30000, 0x7400002be52001a1, 0x103001ca70, 0x21a40002be6500, 0x2af5000086140022, 0x735003ca21000010, 0x20000e5400217450, 0x2be04001f100000, 0x9a60001b717002bf, 0x64002b104000ea70], fw [0x312000860600, 0x1e30300351000007, 0x1030009640001ca0, 0x50000e020007e540, 0xeb40001b703000, 0x50200053210007e, 0x51001e7700000501, 0x7f510005a7000, 0x1e604002a1000002, 0x3500007506003a60, 0x3002e1000007b410, 0x167160028605000, 0xf40000db700038b, 0x70002bf120021602, 0x26a500000f3100, 0x151000019b71003d, 0xa300007e630039a7, 0x14a0500431000, 0x1b610000e61000, 0xcb30001260300256, 0x230005730002be60, 0x1eb21000aa7000, 0x2f1040000e410001, 0x72100163210016b7, 0x2100001b6210, 0xe60003ca04002, 0x8742001022100087, 0x50000f540036b21], fw [0x67060013a3000, 0x3735000381000036, 0xb60000ab21002b10, 0x20007e610001a400, 0x1b600013b50002, 0xea2100321000018b, 0x400007e410039204, 0x19a410001a7000, 0x2070500027030037, 0xb060005a300007f5, 0x40012b700007f650, 0xf420006b61002, 0x4b7000107140007f, 0x32000a1000000f53, 0x1d721001f62100, 0x1060700013500010, 0x7060001b20000230, 0x4001e7210002b700, 0x12704001b100000, 0x5a6000005050022b, 0x70002bf04001db70, 0x23340000da7000, 0x18a500030b60002b, 0x4020000f34002be1, 0x20000e62003a1000, 0x6a21001b604003, 0xdb700008101003eb, 0x400007f120000404], fw [0xea7100226, 0x50022a300011630, 0x2bf10000740400, 0xc7040024b400025, 0x715001a705000071, 0x2000c705001b2030, 0x326210039203000, 0xe101000fb5000075, 0x100373700006606, 0x1aa21001675000, 0x2d703001c7040013, 0xb300013b70001f60, 0x4002be0500317400, 0xc604000eb52001, 0x42210005a5000026, 0x30007f310007f62]]
def PTl8 : List ℕ := [fw [0x4000000e5000, 0x5020000f500000, 0xf100000f210000f5, 0x10000e400000e640, 0xe210000f63000, 0x1030000e600000f, 0x400000e100000e31, 0x1060000f6400, 0xe6500004010000, 0xa5200000000000e2, 0xf410000f520, 0x5050000f24000, 0xe61000040400005, 0x100005030000f23, 0xf600000e6300, 0xe430000f540000, 0xf650000f200000f3, 0x10200001010, 0xe540000e53000, 0xf5300005060000e, 0x6200001040000f62, 0x4030000f3100, 0xe2400005000000, 0x4060000e41000050, 0x40000e520000b310, 0xf610000e30000, 0x40200001050000e, 0x230000e510000b30], fw [0xf4300004, 0x500007240000100]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 108 (Sgen 108 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_6 : span (Z 4) 6 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 6 0 = true := h_4_0_6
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
theorem h_5_240_8 : span (Z 5) 8 240 = true := by decide +kernel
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_56 : span (Z 5) 56 192 = true := @span_join (Z 5) 48 192 8 j_5_192_48 h_5_240_8
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_248 : span (Z 5) 248 0 = true := @span_join (Z 5) 192 0 56 j_5_0_192 j_5_192_56
theorem z_5 : span (Z 5) 248 0 = true := j_5_0_248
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
theorem h_6_1128_9 : span (Z 6) 9 1128 = true := by decide +kernel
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
theorem j_6_1104_33 : span (Z 6) 33 1104 = true := @span_join (Z 6) 24 1104 9 j_6_1104_24 h_6_1128_9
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
theorem j_6_1056_81 : span (Z 6) 81 1056 = true := @span_join (Z 6) 48 1056 33 j_6_1056_48 j_6_1104_33
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_177 : span (Z 6) 177 960 = true := @span_join (Z 6) 96 960 81 j_6_960_96 j_6_1056_81
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_369 : span (Z 6) 369 768 = true := @span_join (Z 6) 192 768 177 j_6_768_192 j_6_960_177
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_1137 : span (Z 6) 1137 0 = true := @span_join (Z 6) 768 0 369 j_6_0_768 j_6_768_369
theorem z_6 : span (Z 6) 1137 0 = true := j_6_0_1137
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
theorem j_7_960_36 : span (Z 7) 36 960 = true := @span_join (Z 7) 24 960 12 j_7_960_24 h_7_984_12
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_228 : span (Z 7) 228 768 = true := @span_join (Z 7) 192 768 36 j_7_768_192 j_7_960_36
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_996 : span (Z 7) 996 0 = true := @span_join (Z 7) 768 0 228 j_7_0_768 j_7_768_228
theorem z_7 : span (Z 7) 996 0 = true := j_7_0_996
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
theorem h_8_60_8 : span (Z 8) 8 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_20 : span (Z 8) 20 48 = true := @span_join (Z 8) 12 48 8 h_8_48_12 h_8_60_8
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_68 : span (Z 8) 68 0 = true := @span_join (Z 8) 48 0 20 j_8_0_48 j_8_48_20
theorem z_8 : span (Z 8) 68 0 = true := j_8_0_68
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 108 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (67 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108246__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_108246__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603373497184846678279061504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603373497184846678279061504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108246__k10.upper, PEqualNP.Outside.V_meta_108246__k10.lower⟩
