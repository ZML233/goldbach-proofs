import Conjectures.Erdos.P114.M0642
noncomputable section
open Polynomial Complex MeasureTheory Set Metric
open scoped Topology ENNReal
namespace EHP
theorem imaginary_moved_circle_equation (τ : ℝ) (hτ : 0 < τ) (w : ℂ) :
    w ∈ sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)) ↔ w.im = τ*‖w‖^2 := by
  have he : 4*τ^2*‖w-(((1/(2*τ):ℝ):ℂ)*I)‖^2-1 =
      4*τ*(τ*‖w‖^2-w.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re,
      mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, add_zero, mul_one]
    field_simp
    ring
  have hr : 0 ≤ (1/(2*τ):ℝ) := by positivity
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr]
  have hd : (4*τ^2:ℝ) > 0 := by positivity
  have hcancel : 4*τ^2*(1/(2*τ))^2 = (1:ℝ) := by field_simp; ring
  constructor
  · intro hh
    rw [hh, hcancel, sub_self] at he
    have hv : τ*‖w‖^2-w.im = 0 := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
    linarith
  · intro hh
    rw [← hh, sub_self, mul_zero] at he
    nlinarith
theorem imaginary_moved_real_union_endpoint (τ : ℝ) (hτ : 0 < τ) :
    (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))) ∪ {I/(τ:ℂ)} =
      sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)) := by
  have htc : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  ext w
  constructor
  · rintro (⟨v, ⟨r, hr, rfl⟩, rfl⟩ | he)
    · have hh := mobius_real_mem_circle ((τ:ℂ)*I) (by simpa using hτ.ne') r
      simpa only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
        zero_mul, add_zero, abs_of_pos hτ] using hh
    · rw [mem_singleton_iff] at he
      subst w
      apply (imaginary_moved_circle_equation τ hτ _).mpr
      simp only [div_im, I_re, I_im, ofReal_re, ofReal_im,
        norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
        normSq_ofReal]
      field_simp
      ring
  · intro hw
    by_cases hend : w = I/(τ:ℂ)
    · exact Or.inr hend
    left
    have hd : 1-(-((τ:ℂ)*I))*w ≠ 0 := by
      intro he
      apply hend
      apply (eq_div_iff htc).mpr
      linear_combination (norm := (ring_nf; simp)) -I*he
    have him : (mobius (-((τ:ℂ)*I)) w).im = 0 := by
      have hh := (imaginary_moved_circle_equation τ hτ w).mp hw
      rw [Complex.sq_norm] at hh
      simp only [Complex.normSq_apply] at hh
      unfold mobius
      rw [div_im]
      simp only [sub_re, sub_im, one_re, one_im, neg_mul, neg_re, neg_im,
        mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      rw [← sub_div]
      apply div_eq_zero_iff.mpr
      left
      nlinarith [hh]
    refine ⟨mobius (-((τ:ℂ)*I)) w, ?_, ?_⟩
    · refine ⟨(mobius (-((τ:ℂ)*I)) w).re, mem_univ _, ?_⟩
      apply Complex.ext <;> simp [him]
    · simpa only [neg_neg] using mobius_inverse hd
theorem inverse_moved_real_length_eq_circle (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ : ℝ) (hτ : 0 < τ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ)))) =
      μH[1] (p.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hz : μH[1] (p.eval ⁻¹' {I/(τ:ℂ)}) = 0 := (fiber_finite p hn _).measure_zero _
  rw [← imaginary_moved_real_union_endpoint τ hτ, preimage_union]
  apply le_antisymm (measure_mono subset_union_left)
  exact (measure_union_le _ _).trans_eq (by rw [hz, add_zero])
end EHP
