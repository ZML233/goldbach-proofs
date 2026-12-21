import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillGauge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Ring.Units

/- Weighted determinant argument from the verified
   PrimeGap186Kloosterman2Correlation.Kl3Change by gfhdhytghd, after
   Google DeepMind formal-papers, Apache-2.0. Adapted to the opposite
   direction of the morphism and smaller convergence radius. -/
open Dwork
noncomputable section
namespace Kl3Mill.Linear
open scoped Matrix
section WeightedDet

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]

private lemma norm_prod_diff {ι : Type*} (s : Finset ι) (f g : ι → R) (w : ι → ℝ)
    (hf : ∀ i, ‖f i - g i‖ < w i) (hg : ∀ i, ‖g i‖ ≤ w i) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < ∏ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hwi := (norm_nonneg _).trans_lt (hf i)
    have hws := (norm_nonneg _).trans_lt ih
    have hu : ‖f i‖ ≤ w i := by
      calc
        _ = ‖f i - g i + g i‖ := by rw [sub_add_cancel]
        _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf i).le (hg i))
    have hv : ‖∏ j ∈ s, g j‖ ≤ ∏ j ∈ s, w j := by
      refine (Finset.norm_prod_le _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hg j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      show f i * (∏ j ∈ s, f j) - g i * ∏ j ∈ s, g j =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * ∏ j ∈ s, g j by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hu
        (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left ih hwi))
    · exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hv
        (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (hf i) hws))

private lemma matrix_unit [CompleteSpace R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι R) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hu : ∀ i j, ‖U i j - (1 : Matrix ι ι R) i j‖ * w i < w j) :
    IsUnit U := by
  have h : ‖U.det - (1 : Matrix ι ι R).det‖ < 1 := by
    rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
    apply lt_of_le_of_lt (Finset.univ_nonempty.norm_sum_le_sup'_norm _)
    apply (Finset.sup'_lt_iff _).mpr
    intro σ _
    rw [← mul_sub]
    refine (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one R _)).trans_lt ?_)
    have ht := norm_prod_diff Finset.univ (fun i => U (σ i) i)
      (fun i => (1 : Matrix ι ι R) (σ i) i) (fun i => w i / w (σ i))
      (fun i => (lt_div_iff₀ (hw _)).mpr (hu _ _)) (fun i => by
        by_cases he : σ i = i
        · simp [Matrix.one_apply, he, (hw i).ne']
        · rw [Matrix.one_apply, ite_eq_right he, norm_zero]
          exact div_nonneg (hw _).le (hw _).le)
    rw [Finset.prod_div_distrib, Equiv.prod_comp σ w,
      div_self (Finset.prod_pos (fun i _ => hw i)).ne'] at ht
    exact ht
  rw [Matrix.det_one, norm_sub_rev] at h
  rw [Matrix.isUnit_iff_isUnit_det]
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h

end WeightedDet

variable {p : ℕ} [Fact p.Prime]

private lemma theta_iter (j : Fin 3) : (θ p)^[j.val] (e p 0) = e p j := by
  fin_cases j
  · rfl
  · exact θ_e0
  · exact (congrArg (θ p) θ_e0).trans θ_e1

private lemma iter_bound (h : X p) (n : ℕ) :
    Controlled (W p ^ n * ‖h - 1‖)
      ((θ p)^[n] (proj p h) - (θ p)^[n] (e p 0)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, Function.iterate_zero_apply, Function.iterate_zero_apply,
      ← proj_one, ← map_sub (proj p)]
    exact proj_bound _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub (θ p),
      pow_succ', mul_assoc]
    exact ih.theta

lemma H_unit {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) : IsUnit (H h) := by
  refine matrix_unit (H h) (fun j => W p ^ j.val) (fun _ => pow_pos (W_pos p) _) ?_
  intro i j
  have hb := iter_bound h j.val i
  rw [← H_col hh j, theta_iter, Pi.sub_apply] at hb
  change ‖H h i j - (1 : Mat p (rad p)) i j‖ * W p ^ i.val < W p ^ j.val
  rw [Matrix.one_apply]
  exact hb.trans_lt (mul_lt_of_lt_one_right (pow_pos (W_pos p) _) hs)
end Kl3Mill.Linear
end
