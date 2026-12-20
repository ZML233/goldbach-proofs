import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassMaskBase

/- TopDMeek -/
section
/-!
The differential preserves the one-divisor condition. Gathering the
coordinate terms of the derivative makes the normal exterior factor
explicit before we test each pole order.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family
variable (A : Family n K N)

theorem differential_on_atom (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n))
    (z : Sheet 2 (Fin n)) :
    A.differential (A.stamp z (atom (s,a) u)) =
      (∑ i : Fin n, A.stamp (wedge 2 i z)
        (A.repack (A.fraction (polyFlow (Pi.single i 1) (A.numer s a u))
          (MonicBase.den none a (A.free s u)) (A.pole s u)))) -
      (∑ l, (A.pole s u l : ℂ_[2]) • A.stamp (up (A.slope l) z) (A.divide l 1 (atom (s,a) u))) -
      ∑ l, (dworkGamma 2 * A.γ l) • A.stamp (up (A.slope l) z) (A.divide l 2 (atom (s,a) u)) := by
  rw [A.differential_stamp]
  simp only [coeffP,A.derive_atom,map_sub,map_sum,map_smul,Finset.sum_sub_distrib,
    dotProduct_single,mul_one,up,LinearMap.sum_apply,LinearMap.smul_apply,
    A.stamp_sum,A.stamp_smul,Finset.smul_sum,smul_smul]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl sum_comm) sum_comm

private lemma spin_zero {a : Row 2 (Fin n)} {z : Sheet 2 (Fin n)}
    (h : up a z = 0) (b : Row 2 (Fin n)) : up a (up b z) = 0 := by
  rw [← mul_apply_eq_comp,up_up,LinearMap.neg_apply,mul_apply_eq_comp,h,map_zero,neg_zero]

private lemma spin_wedge {a : Row 2 (Fin n)} {z : Sheet 2 (Fin n)}
    (h : up a z = 0) (i : Fin n) : up a (wedge 2 i z) = 0 := by
  have he : up (Pi.single i (1:ℂ_[2])) = wedge 2 i := by
    simp [up,Pi.single_apply,ite_smul]
  rw [← he]
  exact spin_zero h _

theorem differential_meek (j : Fin K) (x : A.FormsP) (hx : x ∈ A.meekSpace j) :
    A.differential x ∈ A.meekSpace j := by
  apply poly_induction
  rintro ⟨s,a,T⟩ u hu
  have hx' := hx s a T u hu
  have hb : A.pole s u j ≤ A.limit j + 1 := by
    rw [pole]
    split
    · next hj => exact Nat.succ_le_succ (hx' hj).2
    exact Nat.zero_le _
  have hw : A.pole s u j = 0 ∨ up (A.slope j) (word (A.chart s).a T) = 0 := by
    by_cases hj : j ∈ s.val
    · right
      rw [A.slope_chart s j hj]
      exact up_kill _ (hx' hj).1
    exact Or.inl (ite_eq_right hj)
  have other (l : Fin K) (hjl : j ≠ l) (k : ℕ) :
      A.stamp (up (A.slope l) (word (A.chart s).a T)) (A.divide l k (atom (s,a) u))
        ∈ A.meekSpace j := by
    apply A.stamp_meek j (A.divide_guard hjl k _ _ (A.atom_control s a u j _ hb))
    exact hw.imp (fun h => A.divide_guard hjl k 0 _ (A.atom_control s a u j 0 h.le))
      (fun h => spin_zero h _)
  rw [← A.stamp_atom,A.differential_on_atom]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · apply Submodule.sum_mem
    intro i _
    apply A.stamp_meek j (A.repack_control _ _ _ _ hb)
    exact hw.imp (fun h => A.repack_control _ _ _ _ h.le) (fun h => spin_wedge h _)
  · apply Submodule.sum_mem
    intro l _
    by_cases hjl : j = l
    · subst l
      rcases hw with h|h
      · rw [h,Nat.cast_zero,zero_smul]
        exact Submodule.zero_mem _
      rw [h,A.stamp_zero,smul_zero]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (other l hjl 1)
  apply Submodule.sum_mem
  intro l _
  by_cases hjl : j = l
  · subst l
    rcases hw with h|h
    · by_cases hg : A.γ j = 0
      · rw [hg,mul_zero,zero_smul]
        exact Submodule.zero_mem _
      refine Submodule.smul_mem _ _ (A.stamp_meek j ?_ (Or.inr ?_))
      · rw [limit,ite_eq_right hg]
        exact A.divide_control j 2 0 _ (A.atom_control s a u j 0 h.le)
      rw [← mul_apply_eq_comp,up_sq,LinearMap.zero_apply]
    rw [h,A.stamp_zero,smul_zero]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (other l hjl 2)

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
