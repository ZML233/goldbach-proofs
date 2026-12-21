import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Lower
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Avg

noncomputable section
namespace V16
open V17 Finset MeasureTheory Filter
open scoped Classical

private def projOffsets (K : ℕ) : Finset ℤ :=
  Icc 0 (⌊h K / 10^11⌋₊ : ℤ)

private lemma projOffsets_card (K : ℕ) :
    h K / 10^11 ≤ ((projOffsets K).card : ℝ) := by
  have hc : (projOffsets K).card = ⌊h K / 10^11⌋₊ + 1 := by
    rw [projOffsets, Int.card_Icc]
    omega
  rw [hc, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

private lemma projOffsets_spec {K : ℕ} {ε : ℝ} (p : ParamBounds K ε)
    (j : ℕ) {r : ℤ} (hr : r ∈ projOffsets K) :
    r ∈ grid (P K) ∧ around K j (a K (center K j) r) := by
  obtain ⟨hr0, hr1⟩ := mem_Icc.mp hr
  have hh : 0 < h K := by linarith [p.h_ge]
  have h0 : 0 ≤ (r : ℝ) := by exact_mod_cast hr0
  have h1 : (r : ℝ) ≤ h K / 10^11 := by
    refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ h K / 10^11))
    exact_mod_cast hr1
  constructor
  · have h2 : 2 * r < (P K : ℤ) := by
      exact_mod_cast (show 2 * (r : ℝ) < (P K : ℝ) by linarith [p.P_lo])
    rw [grid, mem_Ico]
    omega
  · unfold around a tol
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity), div_le_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le h0]

private lemma proj_bessel_window {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ}
    (p : ParamBounds K ε) (x : X K) :
    ((M K ε:ℝ)*P K) * (∑ r ∈ grid (P K),
      ‖Bpost (a K (center K j) r) G K ε j x‖^2) ≤
    ∑ l ∈ pairs K ε, ‖Am17.window G K (L K ε l.1 l.2) j x‖^2 := by
  let W := fun i k => Am17.window G K (L K ε i k) j x
  have hm : M K ε ≤ P K := by have := p.grid_lt; omega
  have hh : h K ≠ 0 := by linarith [p.h_ge]
  have he (r : ℤ) : Bpost (a K (center K j) r) G K ε j x =
      A16.proj K ε (center K j) W r := by
    rw [Bpost, pairs, sum_product, sum_comm]
    rfl
  simp_rw [he]
  refine (A16.proj_bessel hh hm p.M_pos (center K j) W).trans_eq ?_
  rw [pairs, sum_product, sum_comm]

private lemma projection_lower_one {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ}
    (p : ParamBounds K ε)
    (hw : ∀ c, around K j c →
      ∃ good : Set (Ω K), MeasurableSet good ∧ 1/2000 ≤ (law K).real good ∧
        ∀ y ∈ good, 1/10000 ≤ ‖Bpost c G K ε j (draw K ε y)‖) :
    ∃ S : Ω K → ℝ, Integrable S (law K) ∧
      (h K)^2 / 10^25 ≤ (∫ y, S y ∂law K) ∧
      ∀ y, (M K ε:ℝ)*S y ≤ ∑ l ∈ pairs K ε,
        ‖Am17.window G K (L K ε l.1 l.2) j (draw K ε y)‖^2 := by
  have events := fun r (hr : r ∈ projOffsets K) =>
    hw (a K (center K j) r) (projOffsets_spec p j hr).2
  choose! E hm hp hlarge using events
  let W := fun r : ℤ => (E r).indicator (1 : Ω K → ℝ)
  have hi (r) (hr : r ∈ projOffsets K) : Integrable (W r) (law K) :=
    (integrable_const (1 : ℝ)).indicator (hm r hr)
  have hprob (r) (hr : r ∈ projOffsets K) : 1/2000 ≤ ∫ y, W r y ∂law K := by
    unfold W
    rw [integral_indicator_one (hm r hr)]
    exact hp r hr
  refine ⟨fun y => (P K:ℝ) * ((1/10000)^2 * ∑ r ∈ projOffsets K, W r y),
    ((integrable_finsetSum _ hi).const_mul _).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hi]
    have hh : 0 ≤ h K := by linarith [p.h_ge]
    have hs := sum_le_sum hprob
    rw [sum_const, nsmul_eq_mul] at hs
    calc
      _ ≤ 20 * h K * ((1/10000)^2 * (h K / 10^11 * (1/2000))) := by
        linarith only [sq_nonneg (h K)]
      _ ≤ (P K : ℝ) * ((1/10000)^2 * (((projOffsets K).card : ℝ) * (1/2000))) := by
        have hP := p.P_lo
        have hc := projOffsets_card K
        gcongr
      _ ≤ _ := by gcongr
  · intro y
    rw [← mul_assoc]
    refine le_trans ?_ (proj_bessel_window (G := G) (j := j) p (draw K ε y))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : projOffsets K ⊆ grid (P K) :=
      fun _ hr => (projOffsets_spec p j hr).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    unfold W
    by_cases hy : y ∈ E r
    · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      exact pow_le_pow_left₀ (by norm_num) (hlarge r hr y hy) 2
    · rw [Set.indicator_of_notMem hy, mul_zero]
      exact sq_nonneg _

theorem projection_lower {G : ℂ → ℂ} (hG : LG G) {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, (∀ x, (roots G K x (baseL K)).Finite) →
      ∃ S : Ω K → ℝ, Integrable S (law K) ∧
        (K:ℝ)*(h K)^2 / 10^30 ≤ (∫ y, S y ∂law K) ∧
        ∀ y, (M K ε:ℝ)*S y ≤ ∑ l ∈ pairs K ε, ∑ j ∈ range K,
          ‖Am17.window G K (L K ε l.1 l.2) j (draw K ε y)‖^2 := by
  filter_upwards [eventually_params he he', many_subwindows hG he he',
    eventually_ge_atTop 200] with K p hw hk
  intro hf
  let J := Icc 1 (K / 100)
  have hj (j : ℕ) (hmem : j ∈ J) : inner K j := by
    obtain ⟨hj0,hj1⟩ := mem_Icc.mp hmem
    exact ⟨hj0, by omega⟩
  have hsub : J ⊆ range K := by
    intro j hmem
    rw [mem_range]
    have := (hj j hmem).2
    omega
  have hc : (K : ℝ) / 200 ≤ (J.card : ℝ) := by
    rw [div_le_iff₀ (by norm_num), show J.card = K / 100 by simp [J]]
    exact_mod_cast (show K ≤ K / 100 * 200 by omega)
  have hlocal := fun j (hmem : j ∈ J) => projection_lower_one p (hw hf j (hj j hmem))
  choose! S hi hmass hpoint using hlocal
  refine ⟨fun y => ∑ j ∈ J, S j y, integrable_finsetSum J hi, ?_, ?_⟩
  · rw [integral_finsetSum J hi]
    have hs := sum_le_sum hmass
    rw [sum_const, nsmul_eq_mul] at hs
    calc
      _ ≤ (K : ℝ) / 200 * ((h K)^2 / 10^25) := by
        linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (h K))]
      _ ≤ (J.card : ℝ) * ((h K)^2 / 10^25) := by gcongr
      _ ≤ _ := hs
  · intro y
    rw [mul_sum, sum_comm (s := pairs K ε)]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      sum_nonneg (fun _ _ => sq_nonneg _)))
    exact sum_le_sum (fun j hmem => hpoint j hmem y)

end V16
end
