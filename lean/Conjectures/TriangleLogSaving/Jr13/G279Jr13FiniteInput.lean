import Conjectures.TriangleLogSaving.Jr13.G278Jr13FiniteBridge
import Conjectures.TriangleLogSaving.Jr13.G284Jr13Columns

namespace JR13

open Finset

lemma cols_set {x : ℕ} (hx : x < 1129) : (cols x).toFinset = C x := by
  by_cases hb : x < 1120
  · simpa [cols,hb,TLS09.C] using (legacy_col hb).symm
  · change (cols x).toFinset = localReaders x
    rw [extra_readers_eq (Nat.le_of_not_gt hb)]
    have hNew : ∀ i : Fin 9, (cols (1120 + i.val)).toFinset =
        extraReaders.filter (fun r => 1120 + i.val ∈ R r) := by
      intro i
      fin_cases i <;> decide +kernel
    let i : Fin 9 := ⟨x - 1120, by omega⟩
    have hi : 1120 + i.val = x := by change 1120 + (x - 1120) = x; omega
    simpa only [hi] using hNew i

lemma cols_mem {r x : ℕ} (hx : x < 1129) : r ∈ cols x ↔ r ∈ C x := by
  rw [← List.mem_toFinset,cols_set hx]

def geometryFast (x : ℕ) : Prop :=
  let Q := (cols x).toFinset
  let P := Q.filter (· < 140)
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ y ∈ R p, y ∈ R q → y = x) ∧
  (∀ r ∈ Q, ∀ s ∈ Q, 140 ≤ r → 140 ≤ s → par r = par s → r = s) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → near (TLS09.shade p) (TLS09.shade q)) ∧
  (∀ p ∈ P, (∀ r ∈ Q, par r = p → r = p) →
    ∀ q ∈ P, q ≠ p → ∃ r ∈ Q, par r = q ∧ 140 ≤ r ∧ (R r).card ≤ 2) ∧
  ∀ e ∈ insert 1133 Q,
    ∃ r ∈ Q, 5 ≤ r ∧ r ≠ e ∧
      ∃ s ∈ Q, 5 ≤ s ∧ s ≠ e ∧ ∀ y ∈ R r, y ∈ R s → y = x

instance (x : ℕ) : Decidable (geometryFast x) := by
  unfold geometryFast near TLS09.near
  dsimp only
  apply @instDecidableAnd

def checkGeometry (x : ℕ) : Bool := decide (geometryFast x)

lemma geometry_of_pass {x : ℕ} (hx : x < 1129) (h : checkGeometry x = true) : GeometryAt x := by
  have hf : geometryFast x := of_decide_eq_true h
  simpa only [geometryFast,GeometryAt,parents,cols_set hx] using hf

def geometryFastBits (x : ℕ) : Prop :=
  let Q := (cols x).toFinset
  let P := Q.filter (· < 140)
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → rb p &&& rb q = 2 ^ x) ∧
  (∀ r ∈ Q, ∀ s ∈ Q, 140 ≤ r → 140 ≤ s → par r = par s → r = s) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → near (TLS09.shade p) (TLS09.shade q)) ∧
  (∀ p ∈ P, (∀ r ∈ Q, par r = p → r = p) →
    ∀ q ∈ P, q ≠ p → ∃ r ∈ Q, par r = q ∧ 140 ≤ r ∧ (rowList r).length ≤ 2) ∧
  ∀ e ∈ insert 1133 Q,
    ∃ r ∈ Q, 5 ≤ r ∧ r ≠ e ∧
      ∃ s ∈ Q, 5 ≤ s ∧ s ≠ e ∧ rb r &&& rb s = 2 ^ x

instance (x : ℕ) : Decidable (geometryFastBits x) := by
  unfold geometryFastBits near TLS09.near
  dsimp only
  apply @instDecidableAnd

def checkGeometryBits (x : ℕ) : Bool := decide (geometryFastBits x)

private lemma meet_bit {r s x y : ℕ} (eq : rb r &&& rb s = 2 ^ x)
    (hr : y ∈ R r) (hs : y ∈ R s) : y = x := by
  have hit : (rb r &&& rb s).testBit y = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
    exact ⟨hr,hs⟩
  rw [eq,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  exact hit.symm

lemma checkGeometry_of_bits {x : ℕ} (h : checkGeometryBits x = true) :
    checkGeometry x = true := by
  have hb : geometryFastBits x := of_decide_eq_true h
  apply decide_eq_true
  change geometryFast x
  rcases hb with ⟨parentsEq,childUnique,colors,smallChild,witness⟩
  refine ⟨fun p hp q hq hn y hy hz => meet_bit (parentsEq p hp q hq hn) hy hz,
    childUnique,colors,?_,?_⟩
  · intro p hp onlyParent q hq hn
    obtain ⟨r,hr,hp',hlarge,hshort⟩ := smallChild p hp onlyParent q hq hn
    have eq : (rowList r).toFinset = R r := by
      ext y
      exact List.mem_toFinset.trans rowList_mem
    exact ⟨r,hr,hp',hlarge,eq ▸ ((List.toFinset_card_le (rowList r)).trans hshort)⟩
  · intro e he
    obtain ⟨r,hr,hr5,hre,s,hs,hs5,hse,eq⟩ := witness e he
    exact ⟨r,hr,hr5,hre,s,hs,hs5,hse,fun y => meet_bit eq⟩

def checkPairs (p : ℕ) : Bool :=
  (rowList p).all fun x => (rowList p).all fun y =>
    decide (y ≤ x) || verifyPair x y

lemma pair_pass {p x y : ℕ} (h : checkPairs p = true) (hx : x ∈ R p)
    (hy : y ∈ R p) (hxy : x < y) : verifyPair x y = true := by
  have ha := List.all_eq_true.mp h x (rowList_mem.mpr hx)
  have hb := List.all_eq_true.mp ha y (rowList_mem.mpr hy)
  exact (Bool.or_eq_true_iff.mp hb).resolve_left (by simpa using hxy)

end JR13
