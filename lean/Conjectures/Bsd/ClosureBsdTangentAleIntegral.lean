import Mathlib
open MeasureTheory
open Filter
open scoped Topology

lemma ale_integral_local {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n x ≤ g x + ε)
    {c : ℝ} (hb : ∀ᶠ n in atTop, ∀ x, f n x - f n 0 ≤ |x| * c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ x, f n x ∂μ) ≤ (∫ x, g x ∂μ) + ε := by
  let F n x := max (f n x - g x) 0
  have hF n : Integrable (F n) μ := ((hf n).sub hg).sup (integrable_const _)
  have ht : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => max (|x| * c + (g 0 + 1) - g x) 0)
    · exact .of_forall fun n => (hF n).aestronglyMeasurable
    · filter_upwards [hb,h 0 1 one_pos] with n hn hn'
      refine .of_forall fun x => ?_
      unfold F
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith [hn x]) le_rfl
    · exact (((hi.abs.mul_const c).add (integrable_const _)).sub hg).sup (integrable_const _)
    · exact .of_forall fun x => by
        refine tendsto_order.2 ⟨?_, ?_⟩
        · intro a ha
          exact Filter.Eventually.of_forall (fun n => lt_of_lt_of_le ha (le_max_right _ _))
        · intro a ha
          filter_upwards [h x (a / 2) (by linarith)] with n hn
          have hfg : f n x - g x ≤ a / 2 := by linarith
          have hmax : max (f n x - g x) 0 ≤ a / 2 := max_le hfg (by linarith)
          exact lt_of_le_of_lt hmax (by linarith)
  rw [integral_zero] at ht
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, (∫ x, F n x ∂μ) < ε := by
    exact (tendsto_order.1 ht).2 ε hε
  filter_upwards [hsmall] with n hn
  have hle : (∫ x, f n x ∂μ) - (∫ x, g x ∂μ) ≤ ∫ x, F n x ∂μ := by
    rw [← integral_sub (hf n) hg]
    exact integral_mono ((hf n).sub hg) (hF n) (fun x => le_max_left ..)
  linarith

theorem Conjectures.Bsd.ClosureBsdTangentAleIntegral : (by classical exact ∀ {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ] (hi : MeasureTheory.Integrable id μ) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, MeasureTheory.Integrable (f n) μ) (hg : MeasureTheory.Integrable g μ) (h : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, f n x ≤ g x + ε) {c : ℝ} (hb : ∀ᶠ n in Filter.atTop, ∀ x, f n x - f n 0 ≤ |x| * c), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (∫ x, f n x ∂μ) ≤ (∫ x, g x ∂μ) + ε) := by
  classical
  intro μ _ hi f g hf hg h c hb ε hε
  exact ale_integral_local hi hf hg h hb ε hε
