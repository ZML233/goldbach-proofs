import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Aux

section SourceBudget
open Filter
open scoped Topology

namespace V17

lemma ParamBounds.loss_mul_P_le {K : ℕ} {ε : ℝ} (p : ParamBounds K ε) :
    loss K ε * (P K : ℝ) ≤ 200 / R K ε := by
  have hr : 1 ≤ R K ε := by linarith only [p.R_ge]
  have hr0 : 0 < R K ε := by linarith only [hr]
  have hh : 0 < h K := by linarith only [p.h_ge]
  have hp : 0 < (P K : ℝ) := by linarith only [p.P_lo, hh]
  have hm : (M K ε : ℝ)^2 * R K ε ≤ h K := calc
    _ ≤ (R K ε ^ 20)^2 * R K ε := by gcongr; exact p.M_hi
    _ = R K ε ^ 41 := by ring
    _ ≤ R K ε ^ 100 := pow_le_pow_right₀ hr (by decide)
    _ ≤ h K := p.R100
  unfold loss
  field_simp
  linarith only [hm]

lemma cell_budget_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, cellScale K *
      (10 / R K ε + Real.sqrt (noiseRate K) + loss K ε * (P K : ℝ)) ≤
        1/100000 * (1/1000) / 2 := by
  have ht : Tendsto cellScale atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp h_tendsto)
  have hlim : Tendsto (fun K => 210 * (cellScale K / R K ε) + (cellScale K)⁻¹)
      atTop (𝓝 0) := by
    simpa only [cellScale, Function.comp_apply, mul_zero, add_zero] using
      ((log_h_pow_div_R_tendsto he 2).const_mul 210).add (tendsto_inv_atTop_zero.comp ht)
  filter_upwards [eventually_params he he', ht.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000 * (1/1000) / 2))]
    with K p hc hb
  have hs : Real.sqrt (noiseRate K) = ((cellScale K)^2)⁻¹ := by
    have heq : noiseRate K = (((cellScale K)^2)^2)⁻¹ := by
      unfold noiseRate cellScale
      ring
    rw [heq, Real.sqrt_inv, Real.sqrt_sq (sq_nonneg _)]
  rw [hs]
  calc
    _ ≤ cellScale K * (10 / R K ε + ((cellScale K)^2)⁻¹ + 200 / R K ε) :=
      mul_le_mul_of_nonneg_left (add_le_add_right p.loss_mul_P_le _) hc.le
    _ = 210 * (cellScale K / R K ε) + (cellScale K)⁻¹ := by
      have hcancel : cellScale K * ((cellScale K)^2)⁻¹ = (cellScale K)⁻¹ := by
        field_simp
      rw [mul_add, mul_add, hcancel]
      ring
    _ ≤ _ := hb

lemma high_budget_eventually {ε C : ℝ} (he : 0 < ε) (hC : 0 < C) :
    ∀ᶠ K in atTop,
      10000 * C * (1 + 2 * Real.log (h K)) / (R K ε)^2 ≤ noiseRate K / 5 := by
  have ht : Tendsto (fun K => (150000 * C) * ((Real.log (h K))^9 / R K ε))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (log_h_pow_div_R_tendsto he 9).const_mul (150000 * C)
  filter_upwards [(Real.tendsto_log_atTop.comp h_tendsto).eventually_ge_atTop 1,
    (R_tendsto he).eventually_ge_atTop 1,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with K hl hr hb
  change 1 ≤ Real.log (h K) at hl
  change 150000 * C * ((Real.log (h K))^9 / R K ε) ≤ 1 at hb
  have hl0 : 0 < Real.log (h K) := by linarith only [hl]
  have hr0 : 0 < R K ε := by linarith only [hr]
  rw [← mul_div_assoc, div_le_iff₀ hr0, one_mul] at hb
  have hh : 50000 * C * (1 + 2 * Real.log (h K)) * (Real.log (h K))^8 ≤
      (R K ε)^2 := calc
    _ ≤ 50000 * C * (3 * Real.log (h K)) * (Real.log (h K))^8 := by
      gcongr
      linarith only [hl]
    _ = 150000 * C * (Real.log (h K))^9 := by ring
    _ ≤ R K ε := hb
    _ ≤ (R K ε)^2 := by nlinarith only [hr]
  unfold noiseRate
  field_simp
  linarith only [hh]

lemma noise_budget_eventually {ε C : ℝ} (he : 0 < ε) (hC : 0 < C) :
    ∀ᶠ K in atTop, 10000 * C / (R K ε)^2 ≤ noiseRate K / 5 := by
  filter_upwards [high_budget_eventually he hC,
    (Real.tendsto_log_atTop.comp h_tendsto).eventually_ge_atTop 0] with K hb hl
  change 0 ≤ Real.log (h K) at hl
  apply le_trans _ hb
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (by linarith only [hl])) (sq_nonneg _)

lemma ParamBounds.band_budget {K : ℕ} {ε : ℝ} (p : ParamBounds K ε)
    (hr : 4 ≤ R K ε) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 100 * R K ε / (M K ε : ℝ)) :
    B K ε * ((d + 7 / h K) * B K ε + 7 * freq K ε / h K)^2 ≤ 1 := by
  have hr1 : 1 ≤ R K ε := by linarith only [hr]
  have hr0 : 0 < R K ε := by linarith only [hr]
  have hm : 0 < (M K ε : ℝ) := by exact_mod_cast p.M_pos
  have hh : 0 < h K := by linarith only [p.h_ge]
  have hb : 1 ≤ B K ε := one_le_pow₀ hr1
  have hb0 : 0 < B K ε := by linarith only [hb]
  have hf : freq K ε ≤ (M K ε : ℝ) := calc
    _ ≤ 4 * (M K ε : ℝ) * 0.11 := mul_le_mul_of_nonneg_left p.delta_hi (by positivity)
    _ ≤ _ := by linarith only [hm]
  have hf0 : 0 ≤ freq K ε := by
    have hδ : 0 < delta K := by linarith only [p.delta_lo]
    unfold freq
    positivity
  have hsq : (M K ε : ℝ)^2 ≤ h K := calc
    _ ≤ (R K ε ^ 20)^2 := by gcongr; exact p.M_hi
    _ = R K ε ^ 40 := by ring
    _ ≤ R K ε ^ 100 := pow_le_pow_right₀ hr1 (by decide)
    _ ≤ h K := p.R100
  have hshift : 7 / h K ≤ 7 * R K ε / (M K ε : ℝ) := by
    rw [div_le_div_iff₀ hh hm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.M_le_h.trans
      (le_mul_of_one_le_left hh.le hr1)) (by norm_num)
  have hfreq : 7 * freq K ε / h K ≤ 7 * R K ε * B K ε / (M K ε : ℝ) := by
    rw [div_le_div_iff₀ hh hm]
    calc
      _ ≤ 7 * (M K ε : ℝ) * (M K ε : ℝ) := by gcongr
      _ = 7 * (M K ε : ℝ)^2 := by ring
      _ ≤ 7 * h K := by gcongr
      _ ≤ _ := by
        have h7 : (7:ℝ) ≤ 7 * R K ε * B K ε :=
          (le_mul_of_one_le_right (by norm_num) hr1).trans
            (le_mul_of_one_le_right (by positivity) hb)
        exact mul_le_mul_of_nonneg_right h7 hh.le
  have hlarge : 114 * R K ε ^ 16 ≤ (M K ε : ℝ) := calc
    _ ≤ (R K ε ^ 4 / 2) * R K ε ^ 16 := by
      have hp : (4:ℝ)^4 ≤ R K ε ^ 4 := by gcongr
      exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
    _ = R K ε ^ 20 / 2 := by ring
    _ ≤ _ := p.M_lo
  have hbound : R K ε ^ 5 * ((d + 7 / h K) * B K ε + 7 * freq K ε / h K) ≤ 1 := calc
    _ ≤ R K ε ^ 5 * ((100 * R K ε / (M K ε : ℝ) + 7 * R K ε / (M K ε : ℝ)) *
        B K ε + 7 * R K ε * B K ε / (M K ε : ℝ)) := by gcongr
    _ = 114 * R K ε ^ 16 / (M K ε : ℝ) := by unfold B; ring
    _ ≤ 1 := (div_le_one hm).mpr hlarge
  nth_rw 1 [show B K ε = (R K ε ^ 5)^2 by unfold B; ring]
  rw [← mul_pow]
  have hnonneg : 0 ≤ R K ε ^ 5 * ((d + 7 / h K) * B K ε + 7 * freq K ε / h K) := by
    positivity
  exact pow_le_one₀ hnonneg hbound

lemma band_budget_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ 100 * R K ε / (M K ε : ℝ) →
      B K ε * ((d + 7 / h K) * B K ε + 7 * freq K ε / h K)^2 ≤ 1 := by
  filter_upwards [eventually_params he he', (R_tendsto he).eventually_ge_atTop 4] with K p hr
  exact fun _ hd hd' => p.band_budget hr hd hd'

end V17
end SourceBudget

section SourceCombine
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace V17

theorem exists_good_window {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ}
    (p : ParamBounds K ε)
    (hc : ∀ r ∈ grid (P K), CountGoal G K ε (loc K j r))
    (hn : ∀ r ∈ grid (P K), central K ε r → NearGoal G K ε j r)
    (hp : 1/1000 ≤ (law K).real (bandEvent K ε (center K j)))
    (hb : cellScale K * (10 / R K ε + Real.sqrt (noiseRate K) + loss K ε * P K) ≤
      1/100000 * (1/1000) / 2) :
    ∃ good : Set (Ω K), MeasurableSet good ∧ good ⊆ bandEvent K ε (center K j) ∧
      1/2000 ≤ (law K).real good ∧
      ∀ y ∈ good, ∃ (J : ℤ → ℝ) (S : Finset ℤ),
        (∀ r ∈ grid (P K), 1 ≤ J r) ∧
        (∀ r ∈ grid (P K), ∀ s : Finset ℂ, covers G K (draw K ε y) s →
          countZ G K (draw K ε y) s (loc K j r) ≤ J r) ∧
        (∀ r ∈ grid (P K), r ∉ S → central K ε r ∧
          near G K (draw K ε y) (loc K j r) (bandValue K ε (center K j) r y) tol) ∧
        (∑ r ∈ (grid (P K)).filter (· ∈ S), wt (P K) (M K ε) r * J r) +
          loss K ε * (∑ r ∈ grid (P K), J r) ≤ 1/100000 := by
  unfold CountGoal at hc
  choose! J hm h1 hi h2 hcount using hc
  unfold NearGoal at hn
  choose! E hEm hEprob hnear using hn
  let g := grid (P K)
  let tail := fun r : ℤ => R K ε * P K / M K ε < |(r : ℝ)|
  have hcentral (r : ℤ) (hr : r ∈ g) (ht : r ∉ g.filter tail) : central K ε r :=
    le_of_not_gt fun h => ht (mem_filter.mpr ⟨hr, h⟩)
  have htail : ∑ r ∈ g.filter tail, wt (P K) (M K ε) r ≤ 10 / R K ε :=
    wt_tail p.M_pos p.grid_lt (by linarith [p.R_ge])
  have hband : MeasurableSet (bandEvent K ε (center K j)) :=
    measurable_snd (twoBand_meas K ε (center K j))
  have hl : 0 ≤ loss K ε := by
    have hh : 0 ≤ h K := by linarith [p.h_ge]
    unfold loss
    positivity
  have hQ : ∀ᵐ y ∂law K, ∀ r ∈ g, ∀ s : Finset ℂ, covers G K (draw K ε y) s →
      countZ G K (draw K ε y) s (loc K j r) ≤ J r y := by
    rw [eventually_all_finset]
    exact hcount
  obtain ⟨good, hgm, hsub, hmass, hg⟩ :=
    aggError_good (J := J) (E := E) (κ := 1/100000)
      (fun r _ => wt_nonneg (P K) (M K ε) r) (sum_wt p.M_pos p.grid_lt)
      (filter_subset tail g) htail
      (fun r hr ht => hEm r hr (hcentral r hr ht))
      (fun r hr ht => hEprob r hr (hcentral r hr ht))
      hm h1 hi h2 (sq_nonneg (Real.log (h K))) hl hband hp (by norm_num)
      (by simpa only [g, grid_card] using hb) hQ
  refine ⟨good, hgm, hsub, le_trans (by norm_num) hmass, ?_⟩
  intro y hy
  obtain ⟨herr, hJ⟩ := hg y hy
  let S := g.filter (fun r => tail r ∨ y ∈ E r)
  refine ⟨fun r => J r y, S, fun r hr => h1 r hr y, hJ, ?_, ?_⟩
  · intro r hr hrS
    have hrt : ¬ (tail r ∨ y ∈ E r) := fun h => hrS (mem_filter.mpr ⟨hr, h⟩)
    have hrc : central K ε r := le_of_not_gt (not_or.mp hrt).1
    exact ⟨hrc, hnear r hr hrc y (hsub hy) (not_or.mp hrt).2⟩
  · have hS : g.filter (· ∈ S) = S :=
      (filter_mem_eq_inter).trans (inter_eq_right.mpr (filter_subset _ _))
    rw [aggError_filter_eq] at herr
    rw [show (grid (P K)).filter (· ∈ S) = S from hS]
    exact herr

end V17
end
end SourceCombine
