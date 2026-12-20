import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeASupport

/- FreeAReduce -/
section
/-!
# Reduction in the free directions

At each rank we first use the primitive in the first free coordinate,
then integration in the subsequent coordinates. Rank increases only
after every free direction on the current faces has been removed.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


namespace Comparison
variable (C : A.Comparison)

theorem closed_sub {x : A.FormsD} (hx : C.tame.extend x = 0) (y : A.FormsD) :
    C.tame.extend (x - C.tame.extend y) = 0 := by
  have h : C.tame.extend.comp C.tame.extend = 0 := by
    apply Regular.ext (C.tame.regular.comp C.tame.regular) Regular.zero
    intro a u
    simp only [LinearMap.comp_apply,TameMap.extend_embed,C.sq,map_zero,LinearMap.zero_apply]
  rw [map_sub,hx,← LinearMap.comp_apply,h,LinearMap.zero_apply,sub_zero]

theorem advance (hr : r ≤ n) {x : A.FormsD} (hx : A.Progress r r x)
    (hz : C.tame.extend x = 0) :
    ∃ y, A.Progress (r+1) (r+1) (x - C.tame.extend y) := by
  have h (k : ℕ) (hk : r ≤ k) (hkn : k ≤ n) :
      ∃ y, A.Progress r k (x - C.tame.extend y) := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨0,by rw [map_zero,sub_zero];exact hx⟩
    | succ k hk ih =>
      obtain ⟨y,hy⟩ := ih (Nat.le_of_succ_le hkn)
      let i : Fin n := ⟨k,hkn⟩
      let z := C.homD r i (x - C.tame.extend y)
      have hi : r ≤ i.val := hk
      obtain ⟨hp,ho⟩ := C.sub_homD_progress hi hy
      have hclosed := C.closed_sub (C.closed_sub hz y) z
      have hc := C.constant_of_closed hi hp ho hclosed
      refine ⟨y+z,?_⟩
      rw [map_add,← sub_sub]
      exact hp.next ho hc
  obtain ⟨y,hy⟩ := h n hr le_rfl
  exact ⟨y,hy.rank⟩

end Comparison

theorem free_reduce (A : Family n K N) (C : A.Comparison) :
    ∀ x, A.low x → C.tame.extend x = 0 → ∃ y, A.finite (x - C.tame.extend y) := by
  intro x hx hz
  have h (r : ℕ) (hr : r ≤ n+1) : ∃ y, A.Progress r r (x - C.tame.extend y) := by
    induction r with
    | zero =>
      exact ⟨0,by rw [map_zero,sub_zero]; exact start hx⟩
    | succ r ih =>
      obtain ⟨y,hy⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨z,hz'⟩ := C.advance (Nat.le_of_succ_le_succ hr) hy (C.closed_sub hz y)
      refine ⟨y+z,?_⟩
      rw [map_add,← sub_sub]
      exact hz'
  obtain ⟨y,hy⟩ := h (n+1) le_rfl
  exact ⟨y,hy.finish⟩

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end
