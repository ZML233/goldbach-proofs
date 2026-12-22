import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.SymmDiff
import Mathlib.FieldTheory.Finiteness

namespace TriangleKernel19
open Finset
noncomputable section

def family (R J : Finset ℕ) (f : ℕ → ℕ → ℕ) :=
  J.powerset.filter fun S => ∀ i ∈ R, (∑ j ∈ S, f i j) % 2 = 0

def vec (J S : Finset ℕ) (j : ↥J) : ZMod 2 := if j.val ∈ S then 1 else 0

def mat (R J : Finset ℕ) (f : ℕ → ℕ → ℕ) : Matrix (↥R) (↥J) (ZMod 2) :=
  Matrix.of fun i j => (f i.val j.val : ZMod 2)

theorem entry (R J : Finset ℕ) (f : ℕ → ℕ → ℕ) (S : Finset ℕ) (hs : S ⊆ J) (i : ↥R) :
    (mat R J f).mulVecLin (vec J S) i = ((∑ j ∈ S, f i.val j : ℕ) : ZMod 2) := by
  change (∑ j : ↥J, (f i.val j.val : ZMod 2) * (if j.val ∈ S then 1 else 0)) = _
  simp only [mul_ite,mul_one,mul_zero,Nat.cast_sum]
  rw [show (∑ j : ↥J, if j.val ∈ S then (f i.val j.val : ZMod 2) else 0) = ∑ j ∈ J, if j ∈ S then (f i.val j : ZMod 2) else 0 from Finset.sum_attach J (fun j => if j ∈ S then (f i.val j : ZMod 2) else 0),sum_ite_mem]
  exact congrArg (fun T : Finset ℕ => ∑ j ∈ T, (f i.val j : ZMod 2)) (inter_eq_right.mpr hs)

theorem memfam (R J : Finset ℕ) (f : ℕ → ℕ → ℕ) (S : Finset ℕ) :
    S ∈ family R J f ↔ S ⊆ J ∧ vec J S ∈ LinearMap.ker (mat R J f).mulVecLin := by
  rw [family,mem_filter,mem_powerset,LinearMap.mem_ker]
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    funext i
    rw [entry R J f S hs i]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_iff_mod_eq_zero.mpr (h _ i.property))
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun i hi => ?_⟩
    have hz := congrFun h ⟨i,hi⟩
    rw [entry R J f S hs] at hz
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ 2).mp hz)

theorem closed (R J : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∅ ∈ family R J f ∧ ∀ S ∈ family R J f, ∀ T ∈ family R J f, symmDiff S T ∈ family R J f := by
  constructor
  · simp [family]
  intro S hs T ht
  obtain ⟨hs,hx⟩ := (memfam R J f S).mp hs
  obtain ⟨ht,hy⟩ := (memfam R J f T).mp ht
  refine (memfam R J f _).mpr ⟨?_,?_⟩
  · intro j hj
    rcases mem_symmDiff.mp hj with h|h
    · exact hs h.1
    · exact ht h.1
  · have he : vec J (symmDiff S T) = vec J S + vec J T := by
      funext j
      by_cases h₁ : j.val ∈ S <;> by_cases h₂ : j.val ∈ T <;>
        simp [vec,mem_symmDiff,h₁,h₂,show (1 : ZMod 2) + 1 = 0 by decide]
    rw [he]
    exact Submodule.add_mem _ hx hy

theorem size (R J : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    (family R J f).card = 2^(J.card - (mat R J f).rank) := by
  classical
  let M := mat R J f
  let E := LinearMap.ker M.mulVecLin
  let F := family R J f
  let φ : ↥F → ↥E := fun s => ⟨vec J s.val, ((memfam R J f _).mp s.property).2⟩
  have hi : Function.Injective φ := by
    intro s t h
    have eq : vec J s.val = vec J t.val := congrArg Subtype.val h
    have hs := ((memfam R J f _).mp s.property).1
    have ht := ((memfam R J f _).mp t.property).1
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ J
    · have he := congrFun eq ⟨j,hj⟩
      by_cases h₁ : j ∈ s.val <;> by_cases h₂ : j ∈ t.val <;> simp [vec,h₁,h₂] at he ⊢
    · simp [mt (@hs j) hj,mt (@ht j) hj]
  have hu : Function.Surjective φ := by
    intro v
    let S := J.filter fun j => if h : j ∈ J then v.val ⟨j,h⟩ ≠ 0 else False
    have he : vec J S = v.val := by
      funext j
      have h : ∀ z : ZMod 2, (if z ≠ 0 then 1 else 0) = z := by decide
      simpa [vec,S,j.property] using h (v.val j)
    have hmem : S ∈ family R J f :=
      (memfam R J f _).mpr ⟨filter_subset _ _,he.symm ▸ v.property⟩
    exact ⟨⟨S,hmem⟩,Subtype.ext he⟩
  have hdim : M.rank + Module.finrank (ZMod 2) ↥E = J.card := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,Fintype.card_coe] at h
    exact h
  have he := Fintype.card_congr (Equiv.ofBijective φ ⟨hi,hu⟩)
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at he
  exact he.trans (congrArg (fun n : ℕ => 2^n) (show Module.finrank (ZMod 2) ↥E = J.card - M.rank by omega))
end
end TriangleKernel19



theorem Conjectures.TriangleLogSaving.ArCut1 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
let m := fun n => (rows n).card
let I := fun n => Finset.range (m n)
let K := fun n => (I n).powerset.filter fun V =>
  ∀ q ∈ rows n, (∑ j ∈ V, bit q j) % 2 = 0
let L := fun n => (rows n).powerset.filter fun U =>
  ∀ j ∈ I n, (∑ q ∈ U, bit q j) % 2 = 0
∀ n : ℕ,
  (∅ ∈ K n ∧ ∀ V₁ ∈ K n, ∀ V₂ ∈ K n, symmDiff V₁ V₂ ∈ K n) ∧
  (∅ ∈ L n ∧ ∀ U₁ ∈ L n, ∀ U₂ ∈ L n, symmDiff U₁ U₂ ∈ L n) ∧
  ∃ h : ℕ, h ≤ m n ∧ (K n).card = 2 ^ h ∧ (L n).card = 2 ^ h) := by
  classical
  intro rows bit m I K L n
  let f := fun j q : ℕ => bit q j
  refine ⟨TriangleKernel19.closed (rows n) (I n) bit, TriangleKernel19.closed (I n) (rows n) f,?_⟩
  let A := TriangleKernel19.mat (rows n) (I n) bit
  refine ⟨m n - A.rank,Nat.sub_le _ _,?_,?_⟩
  · have h := TriangleKernel19.size (rows n) (I n) bit
    have hc : (I n).card = m n := Finset.card_range _
    rw [hc] at h
    exact h
  · have h := TriangleKernel19.size (I n) (rows n) f
    rw [show TriangleKernel19.mat (I n) (rows n) f = A.transpose by rfl,Matrix.rank_transpose] at h
    exact h
