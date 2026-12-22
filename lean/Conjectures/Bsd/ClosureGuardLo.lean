import Mathlib

namespace Chord
open Real

lemma up (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) (x) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => h t (interior_subset ht))
    Set.self_mem_Ici hx hx

lemma low (x : ℝ) (hx : 0 ≤ x) : 0 ≤ sinh x - x := by
  have h := up (fun t => sinh t - t) (fun t => cosh t - 1)
    (fun t => (hasDerivAt_sinh t).sub (hasDerivAt_id' t))
    (fun t _ => sub_nonneg.mpr (one_le_cosh t)) x hx
  simpa using h

lemma sec (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x * cosh x - sinh x := by
  have h := up (fun t => t * cosh t - sinh t) (fun t => t*sinh t)
    (fun t => by
      convert ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
      ring)
    (fun t ht => mul_nonneg ht (by linarith [low t ht])) x hx
  simpa using h

lemma trap (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x * sinh x - 2 * cosh x + 2 := by
  have h := up (fun t => t*sinh t - 2*cosh t + 2) (fun t => t*cosh t - sinh t)
    (fun t => by
      convert (((hasDerivAt_id' t).mul (hasDerivAt_sinh t)).sub
        ((hasDerivAt_cosh t).const_mul 2)).add_const 2 using 1
      ring)
    sec x hx
  simp at h
  linarith

lemma guard (x : ℝ) (hx : 0 < x) :
    1 - cosh x / (sinh x/x)^3 ≤ x^4/4 := by
  have hc := up (fun t => cosh t - t^2/2) (fun t => sinh t-t)
    (fun t => by
      convert (hasDerivAt_cosh t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      ring) low x hx.le
  have hu := up (fun t => t*(cosh t + 2)-3*sinh t)
    (fun t => t*sinh t - 2*cosh t + 2)
    (fun t => by
      convert ((hasDerivAt_id' t).mul ((hasDerivAt_cosh t).add_const 2)).sub
        ((hasDerivAt_sinh t).const_mul 3) using 1
      ring) trap x hx.le
  simp only [sinh_zero,cosh_zero,zero_mul,zero_pow,mul_zero,zero_div,sub_zero] at hc hu
  norm_num at hc
  have hs : 0 < sinh x := by linarith [low x hx.le]
  rw [div_pow,div_div_eq_mul_div,mul_div_assoc,← div_pow]
  by_cases h : 2 ≤ x^2
  · nlinarith [show 0 ≤ (x^2-2)*(x^2+2) from mul_nonneg (by linarith) (by positivity),mul_nonneg (cosh_pos x).le (show 0 ≤ (x/sinh x)^3 by positivity)]
  have ht : 1-x^2/6 ≤ x / sinh x := by
    apply (le_div_iff₀ hs).mpr
    nlinarith [mul_le_mul_of_nonneg_left (trap x hx.le) hx.le]
  have h1 : 1+x^2/2 ≤ cosh x := by linarith
  have h2 : 1-x^2/6 ≥ 0 := by linarith
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ h2 ht 3) (by positivity) (cosh_pos x).le
  have poly : 1 - (1+x^2/2)*(1-x^2/6)^3 ≤ x^4/4 := by
    have hv : 0 ≤ 16-x^2 := by linarith
    nlinarith only [show 0 ≤ x^4*(36+x^2*(16-x^2)) by positivity]
  linarith
end Chord

theorem Conjectures.Bsd.ClosureGuardLo : (by classical exact ∀ x : ℝ, 1 - Real.cosh x / (dslope Real.sinh (0 : ℝ) x) ^ 3 ≤ x ^ 4 / 4) := by
  intro x
  by_cases h : x = 0
  · subst x
    rw [dslope_same,(Real.hasDerivAt_sinh 0).deriv]
    norm_num
  rw [dslope_of_ne _ h,slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
  rcases lt_or_gt_of_ne h with h|h
  · simpa [show (-x)^4 = x^4 by ring] using Chord.guard (-x) (by linarith)
  exact Chord.guard x h
