import Mathlib
open MeasureTheory ProbabilityTheory
private lemma gt_bound (a r : ℝ) (ha : 0 ≤ a) (hr : a ≤ r) :
    2 * r^2 ≤ 8 * Real.exp (-(a^2/2)) * Real.exp ((a/2+1/2)*r) := by
  have hp : r/2 ≤ (Real.exp (r/8))^2 := by
    have h := Real.add_one_le_exp (r/8)
    have u := pow_le_pow_left₀ (show 0 ≤ r/8+1 by linarith) h 2
    nlinarith [sq_nonneg (1-r/8)]
  have hq := pow_le_pow_left₀ (show 0 ≤ r/2 by linarith) hp 2
  rw [← pow_mul,← Real.exp_nat_mul] at hq
  rw [mul_assoc,← Real.exp_add]
  have s := Real.exp_le_exp.mpr (show ((2*2:ℕ):ℝ)*(r/8) ≤ -(a^2/2)+(a/2+1/2)*r by
    push_cast;nlinarith)
  nlinarith

set_option maxHeartbeats 1500000 in

theorem Conjectures.Bsd.ClosureGaussProductTail : (by classical exact ∀ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {X Y : α → ℝ}, MeasureTheory.MeasurePreserving X μ (ProbabilityTheory.gaussianReal 0 2) → MeasureTheory.MeasurePreserving Y μ (ProbabilityTheory.gaussianReal 0 2) → ∀ {a : ℝ}, 0 ≤ a → ∀ {f : α → ℝ}, (∀ w, |f w| ≤ 2 * (|X w| * |Y w|)) → (∀ w, |X w| ≤ a → f w = 0) → |∫ w, f w ∂μ| ≤ 128 * Real.exp (-(a ^ 2 / 16))) := by
  intro α _ μ X Y hx hy a ha f hf hz
  letI : IsProbabilityMeasure μ := hx.hasLaw.isProbabilityMeasure
  let t := a/2+1/2
  let G := fun (Z : α → ℝ) w => Real.exp (t * Z w) + Real.exp (-t * Z w)
  have law (Z : α → ℝ) (h : MeasurePreserving Z μ (gaussianReal 0 2)) (u : ℝ) :
      (∫ w, Real.exp (u * Z w) ∂μ) = Real.exp (u^2) := by
    change mgf Z μ u = _
    rw [mgf_gaussianReal h.hasLaw]
    norm_num
    <;> ring_nf
  have int (Z : α → ℝ) (h : MeasurePreserving Z μ (gaussianReal 0 2)) (u : ℝ) :
      Integrable (fun w => Real.exp (u*Z w)) μ := by
    rw [← mgf_pos_iff,mgf_gaussianReal h.hasLaw]
    exact Real.exp_pos _
  have both (Z : α → ℝ) (h : MeasurePreserving Z μ (gaussianReal 0 2)) :
      Integrable (G Z) μ ∧ (∫ w, G Z w ∂μ) = 2*Real.exp (t^2) := by
    refine ⟨(int Z h t).add (int Z h (-t)),?_⟩
    unfold G
    rw [integral_add (int Z h t) (int Z h (-t)),law Z h,law Z h,neg_sq,two_mul]
  obtain ⟨ix,ex⟩ := both X hx
  obtain ⟨iy,ey⟩ := both Y hy
  let C := 8 * Real.exp (-(a^2/2))
  have cp : 0 < C := by unfold C;positivity
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le ((ix.add iy).const_mul C) ?_) ?_
  · apply Filter.Eventually.of_forall
    intro w
    change ‖f w‖ ≤ C * (G X w + G Y w)
    rw [Real.norm_eq_abs]
    have lo (Z : α → ℝ) : Real.exp (t * |Z w|) ≤ G Z w := by
      unfold G
      rcases le_total 0 (Z w) with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      rw [abs_of_nonpos h,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    have px : 0 ≤ G X w := (Real.exp_pos _).le.trans (lo X)
    have py : 0 ≤ G Y w := (Real.exp_pos _).le.trans (lo Y)
    by_cases e : |X w| ≤ a
    · rw [hz w e,abs_zero];positivity
    let r := max |X w| |Y w|
    have r1 : |X w| ≤ r := le_max_left _ _
    have r2 : |Y w| ≤ r := le_max_right _ _
    refine (hf w).trans (le_trans ?_ ((gt_bound a r ha ((le_of_not_ge e).trans r1)).trans
      (mul_le_mul_of_nonneg_left ?_ cp.le)))
    · rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul r1 r2 (abs_nonneg _) ((abs_nonneg _).trans r1)) (by norm_num)
    · change Real.exp (t*r) ≤ _
      rcases le_total |X w| |Y w| with h|h
      · unfold r;rw [max_eq_right h];exact (lo Y).trans (le_add_of_nonneg_left px)
      unfold r;rw [max_eq_left h];exact (lo X).trans (le_add_of_nonneg_right py)
  · change (∫ w, C * (G X w + G Y w) ∂μ) ≤ _
    rw [integral_const_mul,integral_add ix iy,ex,ey]
    have e : -(a^2/2)+t^2 ≤ 1 + -(a^2/16) := by unfold t;nlinarith [sq_nonneg (3*a-4)]
    have z := Real.exp_le_exp.mpr e
    rw [Real.exp_add 1] at z
    have b := z.trans (mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le)
    rw [Real.exp_add] at b
    unfold C
    linarith
