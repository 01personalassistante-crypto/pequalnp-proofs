import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4524

def bitk (k : Nat) : Bool → ZMod k := fun v => if v then 1 else 0

def inH (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitk k (p i)) = bitk k (x i)

noncomputable def hu (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => inH k R x) (fun x => Classical.propDecidable (inH k R x))
    Finset.univ

def Rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat)
    ∈ ({0, 1, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))

def q0 : Fin 4 -> Bool := fun i => Nat.testBit 4 i.val
def q1 : Fin 4 -> Bool := fun i => Nat.testBit 6 i.val
def q2 : Fin 4 -> Bool := fun i => Nat.testBit 2 i.val
def wpt : Fin 4 -> Bool := fun i => Nat.testBit 0 i.val

def cFun : (Fin 4 → Bool) → ZMod 2 := fun p => if p = q0 then 1 else if p = q1 then 1 else if p = q2 then 1 else 0

set_option maxRecDepth 20000 in
theorem wNotRel : wpt ∉ Rel := by
  simp only [Rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

set_option maxRecDepth 20000 in
theorem wInH : inH 2 Rel wpt :=
  ⟨cFun, by decide, fun i => by fin_cases i <;> decide⟩

set_option maxRecDepth 20000 in
theorem wInHull : wpt ∈ hu 2 Rel := by
  classical
  simp only [hu, Finset.mem_filter, Finset.mem_univ, true_and]
  exact wInH

theorem neHull : Rel ≠ hu 2 Rel := by
  intro he
  apply wNotRel
  rw [he]
  exact wInHull

end PEqualNP.Outside.L_lib_4524

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_4524 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_4524.neHull h
