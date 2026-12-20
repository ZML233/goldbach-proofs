import Conjectures.BrownianBuriedPoints.Landing.HarmonicLawCore
import Conjectures.BrownianBuriedPoints.Landing.Defs
import Conjectures.BrownianBuriedPoints.Landing.MakarovRadial
import Mathlib.Analysis.Complex.Poisson
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingHarmonicLaw

open MeasureTheory ProbabilityTheory Set Topology Filter Metric Complex
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingRiemannMap
open Conjectures.BrownianBuriedPoints.LandingMakarovMGF
open scoped ENNReal NNReal Real

noncomputable section

/-! ### 4. Reusable Strong Markov first-hit composition lemma for open targets -/

set_option maxHeartbeats 4000000 in
/-- **Strong Markov First-Hit Composition Lemma:**
Let `O : Set ℂ` be open, `Stop : Set ℂ` be closed, and `After : ℂ → Set Ω` be jointly measurable
on `O × Ω` with `∀ w ∈ O, μ.real (After w) ≤ B₂` (`0 ≤ B₂`).
If every `g ∈ Full` hits `O` at some `t ≥ 0` while avoiding `Stop` on `[0, t]`, AND at the first
time `t₀ : ℝ≥0` with `t₀ ≤ t` where `Y y g t₀ ∈ O` (and `Y y g` avoids `Stop` on `[0, t₀]`) we have
`shiftMap2 t₀ g ∈ After (Y y g t₀)`, then
`μ.real Full ≤ μ.real {g | ∃ t ≥ 0, Y y g t ∈ O ∧ ∀ s ∈ Icc 0 t, Y y g s ∉ Stop} * B₂`. -/
theorem strongMarkov_first_hit_open {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {O Stop : Set ℂ} (hO_open : IsOpen O) (hStop_closed : IsClosed Stop)
    {y : ℂ} {After : ℂ → Set Ω}
    (hAfter_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ O ∧ p.2 ∈ After p.1})
    {B₂ : ℝ} (hB₂_nn : 0 ≤ B₂) (hB₂ : ∀ w ∈ O, (P.prod P).real (After w) ≤ B₂)
    {Full : Set Ω}
    (hFull : ∀ g ∈ Full, ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ O ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t, Y y g s ∉ Stop) ∧
      ∀ t₀ : ℝ≥0, (t₀ : ℝ) ≤ t → Y y g t₀ ∈ O → (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y y g s ∉ Stop) →
        shiftMap2 t₀ g ∈ After (Y y g t₀)) :
    (P.prod P).real Full ≤
      (P.prod P).real {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ O ∧
        ∀ s ∈ Set.Icc (0 : ℝ) t, Y y g s ∉ Stop} * B₂ := by
  let μ := P.prod P
  have hpre := hB.toIsPreBrownianReal
  let Pre : Set Ω := {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ O ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y y g s ∉ Stop}
  -- Exhaust `Full` by `Full_T T := {g ∈ Full | witness t ≤ T}`
  let FullT : ℕ → Set Ω := fun T =>
    {g ∈ Full | ∃ t ∈ Set.Icc (0 : ℝ) (T : ℝ), Y y g t ∈ O ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t, Y y g s ∉ Stop) ∧
      ∀ t₀ : ℝ≥0, (t₀ : ℝ) ≤ t → Y y g t₀ ∈ O → (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y y g s ∉ Stop) →
        shiftMap2 t₀ g ∈ After (Y y g t₀)}
  have hFullT_mono : Monotone FullT := fun T₁ T₂ hle g ⟨hgF, t, ht, h1, h2, h3⟩ =>
    ⟨hgF, t, ⟨ht.1, ht.2.trans (by exact_mod_cast hle)⟩, h1, h2, h3⟩
  have hFullT_union : (⋃ T : ℕ, FullT T) = Full := by
    ext g; simp only [FullT, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hgF, _⟩; exact hgF
    · intro hgF
      obtain ⟨t, ht0, h1, h2, h3⟩ := hFull g hgF
      obtain ⟨T, hT⟩ := exists_nat_gt t
      exact ⟨T, hgF, t, ⟨ht0, hT.le⟩, h1, h2, h3⟩
  -- For fixed `T ≥ 1`, exhaust `FullT T` by dyadic mesh `n`: `g` hits `O` at some dyadic `k / 2^n ≤ t`!
  have hbound_T : ∀ T : ℕ, 1 ≤ T → μ (FullT T) ≤ μ Pre * ENNReal.ofReal B₂ := by
    intro T hT1
    let FullTn : ℕ → Set Ω := fun n =>
      {g ∈ Full | ∃ t ∈ Set.Icc (0 : ℝ) (T : ℝ), Y y g t ∈ O ∧
        (∀ s ∈ Set.Icc (0 : ℝ) t, Y y g s ∉ Stop) ∧
        (∀ t₀ : ℝ≥0, (t₀ : ℝ) ≤ t → Y y g t₀ ∈ O → (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y y g s ∉ Stop) →
          shiftMap2 t₀ g ∈ After (Y y g t₀)) ∧
        ∃ k ≤ T * 2 ^ n,
          let tk : ℝ≥0 := (k : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹
          (tk : ℝ) ≤ t ∧ Y y g tk ∈ O}
    have hTn_mono : Monotone FullTn := by
      intro n₁ n₂ hle g ⟨hgF, t, ht, htO, htStop, htSh, k, hk_le, htk_le, hO⟩
      refine ⟨hgF, t, ht, htO, htStop, htSh, k * 2 ^ (n₂ - n₁), ?_, ?_⟩
      · calc k * 2 ^ (n₂ - n₁) ≤ (T * 2 ^ n₁) * 2 ^ (n₂ - n₁) := Nat.mul_le_mul_right _ hk_le
          _ = T * (2 ^ n₁ * 2 ^ (n₂ - n₁)) := by ring
          _ = T * 2 ^ n₂ := by rw [← pow_add, Nat.add_sub_cancel' hle]
      · have htk_eq : ((k * 2 ^ (n₂ - n₁) : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n₂)⁻¹ =
            (k : ℝ≥0) * ((2 : ℝ≥0) ^ n₁)⁻¹ := by
          push_cast
          have hpow : (2 : ℝ≥0) ^ n₂ = (2 : ℝ≥0) ^ n₁ * (2 : ℝ≥0) ^ (n₂ - n₁) := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          rw [hpow, mul_inv]
          have hne : (2 : ℝ≥0) ^ (n₂ - n₁) ≠ 0 := by positivity
          calc (k : ℝ≥0) * (2 : ℝ≥0) ^ (n₂ - n₁) * (((2 : ℝ≥0) ^ n₁)⁻¹ * ((2 : ℝ≥0) ^ (n₂ - n₁))⁻¹)
              = (k : ℝ≥0) * ((2 : ℝ≥0) ^ n₁)⁻¹ * ((2 : ℝ≥0) ^ (n₂ - n₁) * ((2 : ℝ≥0) ^ (n₂ - n₁))⁻¹) := by ring
            _ = (k : ℝ≥0) * ((2 : ℝ≥0) ^ n₁)⁻¹ * 1 := by rw [mul_inv_cancel₀ hne]
            _ = (k : ℝ≥0) * ((2 : ℝ≥0) ^ n₁)⁻¹ := mul_one _
        rw [htk_eq]; exact ⟨htk_le, hO⟩
    have hTn_union : (⋃ n : ℕ, FullTn n) = FullT T := by
      ext g; simp only [FullTn, FullT, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hgF, t, ht, htO, htStop, htSh, _⟩; exact ⟨hgF, t, ht, htO, htStop, htSh⟩
      · rintro ⟨hgF, t, ht, htO, htStop, htSh⟩
        by_cases ht0 : t = 0
        · subst ht0
          refine ⟨0, hgF, 0, ht, htO, htStop, htSh, 0, Nat.zero_le _, ?_⟩
          simpa using htO
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hpre_open : IsOpen ((Y y g) ⁻¹' O) := hO_open.preimage (continuous_Y y g)
          obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hpre_open t htO
          obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hδ ht_pos) (by norm_num : (1 / 2 : ℝ) < 1)
          let k : ℕ := ⌊t * (2 : ℝ) ^ n⌋₊
          have hk_le_t : (k : ℝ) / (2 : ℝ) ^ n ≤ t := by
            rw [div_le_iff₀ (by positivity)]
            exact Nat.floor_le (mul_nonneg ht.1 (by positivity))
          have hk_le_N : k ≤ T * 2 ^ n := by
            have h1 : (k : ℝ) ≤ (T * 2 ^ n : ℕ) := by
              push_cast; have := (div_le_iff₀ (by positivity)).mp (hk_le_t.trans ht.2); linarith
            exact_mod_cast h1
          have htk_eq : (((k : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := by
            push_cast; rw [div_eq_mul_inv]
          have hdist : dist ((k : ℝ) / (2 : ℝ) ^ n) t < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hk_le_t), neg_sub]
            have hlt_fl : t * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
            have h1 : t - (k : ℝ) / (2 : ℝ) ^ n < (1 / 2 : ℝ) ^ n := by
              rw [one_div_pow, lt_div_iff₀ (by positivity), sub_mul,
                div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]; linarith
            exact h1.trans (hn.trans_le (min_le_left _ _))
          have hkO : Y y g (((k : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ) ∈ O := by
            rw [htk_eq]; exact hbδ hdist
          exact ⟨n, hgF, t, ht, htO, htStop, htSh, k, hk_le_N, htk_eq.symm ▸ hk_le_t, hkO⟩
    have hbound_Tn : ∀ n : ℕ, μ (FullTn n) ≤ μ Pre * ENNReal.ofReal B₂ := by
      intro n
      set dt : ℝ≥0 := ((2 : ℝ≥0) ^ n)⁻¹
      let tk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * dt
      let A : ℕ → Set Ω := fun k =>
        if k ≤ T * 2 ^ n then
          {g : Ω | Y y g (tk k) ∈ O ∧ (∀ j < k, Y y g (tk j) ∉ O) ∧
            ∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), Y y g s ∉ Stop}
        else ∅
      have hAm : ∀ k, MeasurableSet (A k) := fun k => by
        dsimp only [A]; split_ifs
        · have hm1 : MeasurableSet {g : Ω | Y y g (tk k) ∈ O} :=
            hO_open.measurableSet.preimage ((measurable_Y_eval (tk k)).comp (measurable_const.prodMk measurable_id))
          have hm2 : MeasurableSet {g : Ω | ∀ j < k, Y y g (tk j) ∉ O} := by
            have heq : {g : Ω | ∀ j < k, Y y g (tk j) ∉ O} =
                ⋂ j : ℕ, ⋂ (_ : j < k), {g : Ω | Y y g (tk j) ∈ Oᶜ} := by ext g; simp
            rw [heq]
            exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
              hO_open.measurableSet.compl.preimage
                ((measurable_Y_eval (tk j)).comp (measurable_const.prodMk measurable_id))
          have hm3 : MeasurableSet {g : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), Y y g s ∉ Stop} := by
            by_cases hStop_emp : Stop = ∅
            · simp [hStop_emp]
            · have hStop_ne : Stop.Nonempty := Set.nonempty_iff_ne_empty.mpr hStop_emp
              have heq : {g : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), Y y g s ∉ Stop} =
                  ⋃ m : ℕ, {g : Ω | ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ (tk k : ℝ) →
                    1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y y g (r : ℝ)) Stop} := by
                ext g; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
                constructor
                · intro hns
                  have hcont : Continuous (fun s : ℝ => Metric.infDist (Y y g s) Stop) :=
                    (Metric.continuous_infDist_pt Stop).comp (continuous_Y y g)
                  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, (tk k).coe_nonneg⟩ hcont.continuousOn
                  have hpos : 0 < Metric.infDist (Y y g s₀) Stop :=
                    (hStop_closed.notMem_iff_infDist_pos hStop_ne).mp (hns s₀ hs₀)
                  obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist (Y y g s₀) Stop)
                  refine ⟨m, fun r hr0 hrk => ?_⟩
                  have h1 : 1 / ((m : ℝ) + 1) < Metric.infDist (Y y g s₀) Stop := by
                    rw [div_lt_iff₀ (by positivity)]
                    have h2 := (div_lt_iff₀ hpos).mp hm; nlinarith
                  exact h1.le.trans (hmin ⟨hr0, hrk⟩)
                · rintro ⟨m, hm⟩ s hs hsS
                  by_cases hk0 : (tk k : ℝ) = 0
                  · have hs0 : s = 0 := le_antisymm (hk0 ▸ hs.2) hs.1
                    subst hs0
                    have h1 := hm 0 (by simp) (by simp [hk0])
                    simp only [Rat.cast_zero, Metric.infDist_zero_of_mem hsS] at h1
                    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                    linarith
                  · have htk_pos : 0 < (tk k : ℝ) := lt_of_le_of_ne (tk k).coe_nonneg (Ne.symm hk0)
                    have hcont : Continuous (fun t : ℝ => Metric.infDist (Y y g t) Stop) :=
                      (Metric.continuous_infDist_pt Stop).comp (continuous_Y y g)
                    have hle_neg := AvoidanceRotationalTube.le_on_Icc_of_rat hcont.neg htk_pos
                      (fun r hr0 hrk => neg_le_neg (hm r hr0 hrk)) s hs
                    dsimp only [Pi.neg_apply] at hle_neg
                    have h0 : Metric.infDist (Y y g s) Stop = 0 := Metric.infDist_zero_of_mem hsS
                    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                    linarith
              rw [heq]
              refine MeasurableSet.iUnion fun m => ?_
              have heq2 : {g : Ω | ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ (tk k : ℝ) →
                  1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y y g (r : ℝ)) Stop} =
                  ⋂ r : ℚ, ⋂ (_ : 0 ≤ (r : ℝ)), ⋂ (_ : (r : ℝ) ≤ (tk k : ℝ)),
                    {g : Ω | 1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y y g (r : ℝ)) Stop} := by ext g; simp
              rw [heq2]
              exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
                measurableSet_le measurable_const
                  ((Metric.continuous_infDist_pt Stop).measurable.comp
                    ((measurable_Y_eval (r : ℝ)).comp (measurable_const.prodMk measurable_id)))
          exact hm1.inter (hm2.inter hm3)
        · exact MeasurableSet.empty
      have hAstop : ∀ k, stopMap2 (tk k) ⁻¹' A k = A k := fun k => by
        dsimp only [A]; split_ifs
        · ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y]
          rw [X_stopMap2_of_le (tk k) g le_rfl]
          refine and_congr_right fun _ => and_congr ?_ ?_
          · refine forall_congr' fun j => imp_congr_right fun hj => ?_
            have hle : (tk j : ℝ) ≤ (tk k : ℝ) := by dsimp [tk]; gcongr
            rw [X_stopMap2_of_le (tk k) g hle]
          · refine forall_congr' fun s => imp_congr_right fun hs => ?_
            rw [X_stopMap2_of_le (tk k) g hs.2]
        · ext g; simp
      have hAdisj : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij => by
        dsimp only; rw [Set.disjoint_left]; intro g hi hj
        dsimp only [A] at hi hj
        by_cases hi1 : i ≤ T * 2 ^ n <;> by_cases hj1 : j ≤ T * 2 ^ n
        · simp only [hi1, ↓reduceIte, hj1] at hi hj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hj.2.1 i hlt hi.1
          · exact hi.2.1 j hgt hj.1
        · simp only [hj1, ↓reduceIte] at hj; exact hj
        · simp only [hi1, ↓reduceIte] at hi; exact hi
        · simp only [hi1, ↓reduceIte] at hi; exact hi
      have hA_sub_Pre : (⋃ k : ℕ, A k) ⊆ Pre := by
        refine Set.iUnion_subset fun k g hg => ?_
        dsimp only [A] at hg; split_ifs at hg
        · exact ⟨tk k, (tk k).coe_nonneg, hg.1, hg.2.2⟩
        · exact False.elim hg
      let H : ℕ → Set (Ω × Ω) := fun k =>
        {p : Ω × Ω | Y y p.1 (tk k) ∈ O ∧ p.2 ∈ After (Y y p.1 (tk k))}
      have hHm : ∀ k, MeasurableSet (H k) := fun k =>
        hAfter_meas.preimage
          (((measurable_Y_eval (tk k)).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
      have hsub : FullTn n ⊆ ⋃ k : ℕ, A k ∩ {g : Ω | (stopMap2 (tk k) g, shiftMap2 (tk k) g) ∈ H k} := by
        rintro g ⟨hgF, t, ht, htO, htStop, htSh, k₁, hk₁_le, htk₁_le, hk₁O⟩
        have hex : ∃ k ≤ T * 2 ^ n, Y y g (tk k) ∈ O := ⟨k₁, hk₁_le, hk₁O⟩
        classical
        let k₀ := Nat.find hex
        have hk₀_spec : k₀ ≤ T * 2 ^ n ∧ Y y g (tk k₀) ∈ O := Nat.find_spec hex
        have hk₀_min : ∀ j < k₀, Y y g (tk j) ∉ O := fun j hj hjO =>
          Nat.find_min hex hj ⟨hj.le.trans hk₀_spec.1, hjO⟩
        have hk₀_le_k₁ : k₀ ≤ k₁ := Nat.find_min' hex ⟨hk₁_le, hk₁O⟩
        have htk₀_le_t : (tk k₀ : ℝ) ≤ t :=
          (show (tk k₀ : ℝ) ≤ (tk k₁ : ℝ) by dsimp [tk]; gcongr).trans htk₁_le
        have hk₀Stop : ∀ s ∈ Set.Icc (0 : ℝ) (tk k₀ : ℝ), Y y g s ∉ Stop := fun s hs =>
          htStop s ⟨hs.1, hs.2.trans htk₀_le_t⟩
        have hstop_eq : Y y (stopMap2 (tk k₀) g) (tk k₀) = Y y g (tk k₀) := by
          dsimp only [Y]; rw [X_stopMap2_of_le (tk k₀) g le_rfl]
        refine Set.mem_iUnion.mpr ⟨k₀, ?_, ?_⟩
        · dsimp only [A]; simp only [hk₀_spec.1, ↓reduceIte]
          exact ⟨hk₀_spec.2, hk₀_min, hk₀Stop⟩
        · dsimp only [H, Set.mem_ofPred_eq]
          rw [hstop_eq]
          exact ⟨hk₀_spec.2, htSh (tk k₀) htk₀_le_t hk₀_spec.2 hk₀Stop⟩
      have hSM := strongMarkov_nat_stop hpre tk A hAm hAstop hAdisj H hHm
      have hinner : ∀ k : ℕ, ∀ g ∈ A k, μ {h : Ω | (stopMap2 (tk k) g, h) ∈ H k} ≤ ENNReal.ofReal B₂ := by
        intro k g _
        by_cases hmem : Y y (stopMap2 (tk k) g) (tk k) ∈ O
        · have hset : {h : Ω | (stopMap2 (tk k) g, h) ∈ H k} = After (Y y (stopMap2 (tk k) g) (tk k)) := by
            ext h; simp only [H, Set.mem_ofPred_eq, and_iff_right hmem]
          rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal (hB₂ _ hmem)
        · have hemp : {h : Ω | (stopMap2 (tk k) g, h) ∈ H k} = ∅ := by
            ext h; simp only [H, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun hh => hmem hh.1
          rw [hemp, measure_empty]; exact bot_le
      calc μ (FullTn n) ≤ μ (⋃ k : ℕ, A k ∩ {g : Ω | (stopMap2 (tk k) g, shiftMap2 (tk k) g) ∈ H k}) :=
            measure_mono hsub
        _ = ∑' k : ℕ, ∫⁻ g in A k, μ {h : Ω | (stopMap2 (tk k) g, h) ∈ H k} ∂μ := hSM
        _ ≤ ∑' k : ℕ, ∫⁻ _ in A k, ENNReal.ofReal B₂ ∂μ :=
            tsum_le_tsum fun k => setLIntegral_mono' (hAm k) (hinner k)
        _ = ENNReal.ofReal B₂ * ∑' k : ℕ, μ (A k) := by
            rw [← ENNReal.tsum_mul_left]; congr 1; ext k; rw [setLIntegral_const]
        _ = ENNReal.ofReal B₂ * μ (⋃ k : ℕ, A k) := by rw [measure_iUnion hAdisj hAm]
        _ ≤ ENNReal.ofReal B₂ * μ Pre := by gcongr
        _ = μ Pre * ENNReal.ofReal B₂ := mul_comm _ _
    rw [← hTn_union, hTn_mono.measure_iUnion]
    exact iSup_le hbound_Tn
  have hle_enn : μ Full ≤ μ Pre * ENNReal.ofReal B₂ := by
    rw [← hFullT_union, hFullT_mono.measure_iUnion]
    refine iSup_le fun T => ?_
    exact (measure_mono (hFullT_mono (Nat.le_succ T))).trans (hbound_T (T + 1) (Nat.succ_le_succ (Nat.zero_le T)))
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top) hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB₂_nn] at h1
  exact h1

/-! ### 5. Conformal invariance of harmonic measure (`landingPt` lands on Makarov-good radial limits) -/

/-- Any local exit probability on an open set `V ⊆ ℂ` is `C²` harmonic on `V`. -/
lemma isHarmonicOn_of_exitProb {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (Ev : ℂ → Set Ω)
    (hEv_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})
    (hloc : ∀ z ∈ V, ∀ r > 0, Metric.ball z r ⊆ V → ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball z r) →
      (f ∈ Ev z ↔ shiftMap2 t₀ f ∈ Ev (z + X f t₀))) :
    IsHarmonicOn (fun z => (P.prod P).real (Ev z)) V :=
  ⟨hV, fun _ hz => exitProb_contDiff_harmonic_of_local hB hV Ev hEv_meas hloc hz⟩

/-- Event that Brownian motion started at `z` hits `S` and its first landing point lies in `G`. -/
def landingInOpen (S G : Set ℂ) (z : ℂ) : Set Ω :=
  {f : Ω | (∃ t : ℝ, 0 ≤ t ∧ Y z f t ∈ S) ∧ landingPt S z f ∈ G}

lemma mem_landingInOpen_iff {S G : Set ℂ} (hS : IsClosed S) (hG : IsOpen G) {z : ℂ} {f : Ω} :
    f ∈ landingInOpen S G z ↔
      ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), Y z f s ∉ S \ G) ∧
        (∃ t ∈ Set.Icc (0 : ℝ) (q : ℝ), Y z f t ∈ S) := by
  constructor
  · rintro ⟨hhit, hlandG⟩
    obtain ⟨ht0_nn, ht0_S, ht0_min⟩ := hitTime_spec hS hhit
    set t₀ := hitTime S z f
    have hnot_Icc : ∀ s ∈ Set.Icc (0 : ℝ) t₀, Y z f s ∉ S \ G := by
      intro s hs hmem
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact ht0_min s ⟨hs.1, hlt⟩ hmem.1
      · exact hmem.2 hlandG
    have hop : IsOpen ((Y z f) ⁻¹' (S \ G)ᶜ) := (hS.sdiff hG).isOpen_compl.preimage (continuous_Y z f)
    obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hop t₀ (hnot_Icc t₀ ⟨ht0_nn, le_rfl⟩)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t₀ hδ)
    refine ⟨q, ht0_nn.trans hq1.le, fun s hs => ?_, t₀, ⟨ht0_nn, hq1.le⟩, ht0_S⟩
    by_cases hst : s ≤ t₀
    · exact hnot_Icc s ⟨hs.1, hst⟩
    · push Not at hst
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]; linarith [hs.2, hq2]
      exact hbδ hdist
  · rintro ⟨q, _, havoid, t, ht, htS⟩
    have hhit : ∃ u : ℝ, 0 ≤ u ∧ Y z f u ∈ S := ⟨t, ht.1, htS⟩
    obtain ⟨ht0_nn, ht0_S, _⟩ := hitTime_spec hS hhit
    have ht0_le : hitTime S z f ≤ t :=
      csInf_le ⟨0, fun _ hu => hu.1⟩ ⟨ht.1, htS⟩
    have hnot : Y z f (hitTime S z f) ∉ S \ G := havoid _ ⟨ht0_nn, ht0_le.trans ht.2⟩
    refine ⟨hhit, ?_⟩
    by_contra hnotG
    exact hnot ⟨ht0_S, hnotG⟩

lemma measurableSet_landingInOpen {S G : Set ℂ} (hS : IsClosed S) (hG : IsOpen G) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ landingInOpen S G p.1} := by
  have heq : {p : ℂ × Ω | p.2 ∈ landingInOpen S G p.1} =
      ⋃ q : ℚ, ⋃ (_ : 0 ≤ (q : ℝ)),
        ({p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 s ∉ S \ G} ∩
         {p : ℂ × Ω | ∃ t ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 t ∈ S}) := by
    ext ⟨z, f⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact mem_landingInOpen_iff hS hG
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => MeasurableSet.inter ?_ ?_
  · -- `Avoid_q` for closed `S \ G`
    by_cases hemp : S \ G = ∅
    · simp [hemp]
    · have hne : (S \ G).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      have hcl : IsClosed (S \ G) := hS.sdiff hG
      have hA : {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 s ∉ S \ G} =
          ⋃ m : ℕ, ⋂ r : ℚ, ⋂ (_ : 0 ≤ (r : ℝ)), ⋂ (_ : (r : ℝ) ≤ (q : ℝ)),
            {p : ℂ × Ω | 1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y p.1 p.2 (r : ℝ)) (S \ G)} := by
        ext ⟨z, f⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
        constructor
        · intro hns
          have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) (S \ G)) :=
            (Metric.continuous_infDist_pt (S \ G)).comp (continuous_Y z f)
          obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hq⟩ hcont.continuousOn
          have hpos : 0 < Metric.infDist (Y z f s₀) (S \ G) :=
            (hcl.notMem_iff_infDist_pos hne).mp (hns s₀ hs₀)
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist (Y z f s₀) (S \ G))
          refine ⟨m, fun r hr0 hrq => ?_⟩
          have h1 : 1 / ((m : ℝ) + 1) < Metric.infDist (Y z f s₀) (S \ G) := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ hpos).mp hm; nlinarith
          exact h1.le.trans (hmin ⟨hr0, hrq⟩)
        · rintro ⟨m, hm⟩ s hs hsSG
          by_cases hq0 : (q : ℝ) = 0
          · have hs0 : s = 0 := le_antisymm (hq0 ▸ hs.2) hs.1
            subst hs0
            have h1 := hm 0 (by simp) (by simp [hq0])
            simp only [Rat.cast_zero, Metric.infDist_zero_of_mem hsSG] at h1
            have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            linarith
          · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne hq (Ne.symm hq0)
            have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) (S \ G)) :=
              (Metric.continuous_infDist_pt (S \ G)).comp (continuous_Y z f)
            have hle := AvoidanceRotationalTube.le_on_Icc_of_rat hcont.neg hq_pos
              (fun r hr0 hrq => neg_le_neg (hm r hr0 hrq)) s hs
            dsimp only [Pi.neg_apply] at hle
            have h0 : Metric.infDist (Y z f s) (S \ G) = 0 := Metric.infDist_zero_of_mem hsSG
            have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            linarith
      rw [hA]
      exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le measurable_const
          ((Metric.continuous_infDist_pt (S \ G)).measurable.comp (measurable_Y_eval (r : ℝ)))
  · -- `Hit_q` for closed `S`
    by_cases hemp : S = ∅
    · simp [hemp]
    · have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      have hH : {p : ℂ × Ω | ∃ t ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 t ∈ S} =
          ⋂ m : ℕ, ⋃ r : ℚ, ⋃ (_ : 0 ≤ (r : ℝ)), ⋃ (_ : (r : ℝ) ≤ (q : ℝ)),
            {p : ℂ × Ω | Metric.infDist (Y p.1 p.2 (r : ℝ)) S < 1 / ((m : ℝ) + 1)} := by
        ext ⟨z, f⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · rintro ⟨t, ht, htS⟩ m
          by_cases ht0 : t = 0
          · subst ht0
            refine ⟨0, le_rfl, by simpa using hq, ?_⟩
            simp only [Rat.cast_zero, Metric.infDist_zero_of_mem htS]; positivity
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) S) :=
              (Metric.continuous_infDist_pt S).comp (continuous_Y z f)
            have hop : IsOpen {s : ℝ | Metric.infDist (Y z f s) S < 1 / ((m : ℝ) + 1)} :=
              isOpen_lt hcont continuous_const
            have ht_in : Metric.infDist (Y z f t) S < 1 / ((m : ℝ) + 1) := by
              rw [Metric.infDist_zero_of_mem htS]; positivity
            obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hop t ht_in
            have hlt : max 0 (t - δ) < t := max_lt ht_pos (by linarith)
            obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
            refine ⟨r, (le_max_left _ _).trans hr1.le, hr2.le.trans ht.2, hbδ ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr2), neg_sub]
            have : t - δ < (r : ℝ) := (le_max_right _ _).trans_lt hr1
            linarith
        · intro hall
          have hex : ∀ m : ℕ, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ) ∧
              Metric.infDist (Y z f (r : ℝ)) S < 1 / ((m : ℝ) + 1) := fun m => by
            rcases hall m with ⟨r, hr0, hrq, hlt⟩; exact ⟨r, hr0, hrq, hlt⟩
          choose rm hrm0 hrmq hrm_lt using hex
          obtain ⟨t, ht_Icc, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.isSeqCompact (fun m => ⟨hrm0 m, hrmq m⟩)
          have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) S) :=
            (Metric.continuous_infDist_pt S).comp (continuous_Y z f)
          have ht_lim : Tendsto (fun m : ℕ => Metric.infDist (Y z f (rm (φ m) : ℝ)) S) atTop
              (𝓝 (Metric.infDist (Y z f t) S)) := hcont.continuousAt.tendsto.comp hφ_tend
          have ht_zero : Metric.infDist (Y z f t) S ≤ 0 := by
            have hlim0 : Tendsto (fun m : ℕ => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
            exact le_of_tendsto_of_tendsto ht_lim hlim0 (Filter.Eventually.of_forall fun m => (hrm_lt (φ m)).le)
          have htS : Y z f t ∈ S :=
            (hS.mem_iff_infDist_zero hne).mpr (le_antisymm ht_zero Metric.infDist_nonneg)
          exact ⟨t, ht_Icc, htS⟩
      rw [hH]
      exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun _ => measurableSet_lt
          ((Metric.continuous_infDist_pt S).measurable.comp (measurable_Y_eval (r : ℝ))) measurable_const

lemma landingInOpen_local {S G : Set ℂ} (hS : IsClosed S) (_hG : IsOpen G)
    {z : ℂ} {t₀ : ℝ≥0} {f : Ω} (havoid : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y z f s ∉ S) :
    f ∈ landingInOpen S G z ↔ shiftMap2 t₀ f ∈ landingInOpen S G (z + X f t₀) := by
  have hY_shift : ∀ s : ℝ, 0 ≤ s → Y (z + X f t₀) (shiftMap2 t₀ f) s = Y z f ((t₀ : ℝ) + s) := fun s hs => by
    dsimp only [Y]; rw [X_shiftMap2 t₀ f hs]; ring
  have hhit_iff : (∃ t : ℝ, 0 ≤ t ∧ Y z f t ∈ S) ↔ (∃ u : ℝ, 0 ≤ u ∧ Y (z + X f t₀) (shiftMap2 t₀ f) u ∈ S) := by
    constructor
    · rintro ⟨t, ht0, htS⟩
      have hgt : (t₀ : ℝ) < t := by
        by_contra hle; push Not at hle; exact havoid t ⟨ht0, hle⟩ htS
      refine ⟨t - (t₀ : ℝ), sub_nonneg.mpr hgt.le, ?_⟩
      rw [hY_shift _ (sub_nonneg.mpr hgt.le), add_sub_cancel]; exact htS
    · rintro ⟨u, hu0, huS⟩
      refine ⟨(t₀ : ℝ) + u, add_nonneg t₀.coe_nonneg hu0, ?_⟩
      rwa [← hY_shift u hu0]
  have hland_eq : ∀ (hhit : ∃ t : ℝ, 0 ≤ t ∧ Y z f t ∈ S),
      landingPt S z f = landingPt S (z + X f t₀) (shiftMap2 t₀ f) := fun hhit => by
    have hhit2 := hhit_iff.mp hhit
    obtain ⟨ht1_nn, ht1_S, _⟩ := hitTime_spec hS hhit
    obtain ⟨ht2_nn, ht2_S, _⟩ := hitTime_spec hS hhit2
    have ht1_gt : (t₀ : ℝ) < hitTime S z f := by
      by_contra hle; push Not at hle; exact havoid _ ⟨ht1_nn, hle⟩ ht1_S
    have htime_eq : hitTime S z f = (t₀ : ℝ) + hitTime S (z + X f t₀) (shiftMap2 t₀ f) := by
      apply le_antisymm
      · refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨add_nonneg t₀.coe_nonneg ht2_nn, ?_⟩
        rwa [← hY_shift _ ht2_nn]
      · have hle : hitTime S (z + X f t₀) (shiftMap2 t₀ f) ≤ hitTime S z f - (t₀ : ℝ) := by
          refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨sub_nonneg.mpr ht1_gt.le, ?_⟩
          rw [hY_shift _ (sub_nonneg.mpr ht1_gt.le), add_sub_cancel]; exact ht1_S
        linarith
    dsimp only [landingPt]; rw [htime_eq, ← hY_shift _ ht2_nn]
  exact ⟨fun ⟨h1, hG1⟩ => ⟨hhit_iff.mp h1, hland_eq h1 ▸ hG1⟩,
    fun ⟨h2, hG2⟩ => ⟨hhit_iff.mpr h2, (hland_eq (hhit_iff.mpr h2)).symm ▸ hG2⟩⟩

/-- Beurling boundary regularity: if `S` is compact connected non-subsingleton, `G` is open,
and `q ∈ S ∩ G`, then `(P.prod P).real (landingInOpen S G z) → 1` as `z → q`. -/
lemma probReal_landingInOpen_tendsto_one {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S G : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    (hG : IsOpen G) {q : ℂ} (hqS : q ∈ S) (hqG : q ∈ G) :
    Tendsto (fun z : ℂ => (P.prod P).real (landingInOpen S G z)) (𝓝 q) (𝓝 1) := by
  let μ := P.prod P
  obtain ⟨y_far, hyS, hne⟩ : ∃ y ∈ S, y ≠ q := by
    by_contra h; push Not at h
    exact hS_ns fun a ha b hb => by rw [h a ha, h b hb]
  obtain ⟨R₁, hR₁, hball₁⟩ := Metric.isOpen_iff.mp hG q hqG
  set R : ℝ := min R₁ (dist y_far q / 15)
  have hR_pos : 0 < R := lt_min hR₁ (div_pos (dist_pos.mpr hne) (by norm_num))
  have hball_G : Metric.ball q R ⊆ G := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have h15R : 15 * R ≤ dist y_far q := by
    have : R ≤ dist y_far q / 15 := min_le_right _ _; linarith
  obtain ⟨p₀, hp₀_pos, hp₀_lt1, hdecay⟩ := beurling_continuum_scale_decay hB
  let Ev : ℂ → Set Ω := fun z => (landingInOpen S G z)ᶜ
  have hEv_meas_all : MeasurableSet {p : ℂ × Ω | p.2 ∈ Ev p.1} :=
    (measurableSet_landingInOpen hS_comp.isClosed hG).compl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (show 1 - p₀ < 1 by linarith)
  set r₀ : ℝ := R / (64 : ℝ) ^ M
  have hr₀_pos : 0 < r₀ := div_pos hR_pos (by positivity)
  have h64r : 64 ^ M * r₀ = R := by dsimp [r₀]; field_simp [(show (64 : ℝ) ^ M ≠ 0 by positivity)]
  have hmeas_M : MeasurableSet {p : ℂ × Ω | p.1 ∈ Metric.ball q (64 ^ M * r₀) ∧ p.2 ∈ Ev p.1} :=
    (Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter hEv_meas_all
  have hkill : ∀ z ∈ Metric.ball q (64 ^ M * r₀), ∀ f : Ω,
      (∃ t : ℝ, 0 ≤ t ∧ Y z f t ∈ S ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, dist (Y z f s) q < 64 ^ M * r₀) →
      f ∉ Ev z := by
    rintro z _ f ⟨t, ht0, htS, hstay⟩ hnot
    apply hnot
    have hhit : ∃ u : ℝ, 0 ≤ u ∧ Y z f u ∈ S := ⟨t, ht0, htS⟩
    obtain ⟨ht0_nn, _, _⟩ := hitTime_spec hS_comp.isClosed hhit
    have hle : hitTime S z f ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, htS⟩
    refine ⟨hhit, hball_G ?_⟩
    rw [Metric.mem_ball, ← h64r]
    exact hstay _ ⟨ht0_nn, hle⟩
  have hloc : ∀ z ∈ Metric.ball q (64 ^ M * r₀), ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (Y z f s) q < 64 ^ M * r₀) →
      f ∈ Ev z → shiftMap2 t₀ f ∈ Ev (z + X f t₀) := by
    intro z hz t₀ f hstay hfEv
    have havoid : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y z f s ∉ S := fun s hs hsS =>
      hkill z hz f ⟨s, hs.1, hsS, fun u hu => hstay u ⟨hu.1, hu.2.trans hs.2⟩⟩ hfEv
    intro hmem
    exact hfEv ((landingInOpen_local hS_comp.isClosed hG havoid).mpr hmem)
  have hbd := hdecay M S hS_conn q y_far r₀ hr₀_pos hqS hyS (by rwa [h64r]) Ev hmeas_M hkill hloc
  filter_upwards [Metric.ball_mem_nhds q hr₀_pos] with z hz
  have hcompl_le : μ.real (Ev z) ≤ (1 - p₀) ^ M := hbd z hz
  have hm_z : MeasurableSet (landingInOpen S G z) :=
    (measurableSet_landingInOpen hS_comp.isClosed hG).preimage (measurable_const.prodMk measurable_id)
  have hadd : μ.real (landingInOpen S G z) + μ.real (Ev z) = 1 := by
    have hunion : μ (landingInOpen S G z) + μ (Ev z) = 1 := by
      have h1 := measure_union (μ := μ) (s₁ := landingInOpen S G z) (s₂ := Ev z) disjoint_compl_right hm_z.compl
      rw [Set.union_compl_self, measure_univ] at h1
      exact h1.symm
    have h2 := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at h2
    exact h2
  have hle1 : μ.real (landingInOpen S G z) ≤ 1 := probReal_le_one
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  linarith

set_option maxHeartbeats 4000000 in
/-- Common measure-theoretic lifting lemma: if compact sets `EK K ⊆ S` satisfy
`(2π)⁻¹ * volume.real (GoodK K) ≤ μ.real (landingInOpen S G x)` for every open `G ⊇ EK K`,
where `GoodK K ⊆ [0, 2π]` increases to a full-measure subset of `[0, 2π)`, then
`landingPt S x f ∈ ⋃ K, EK K` holds almost surely. -/
private lemma ae_landingPt_in_compact_iUnion {P : Measure F} [IsProbabilityMeasure P]
    {S : Set ℂ} (hS_comp : IsCompact S) {x : ℂ}
    (GoodK : ℕ → Set ℝ) (EK : ℕ → Set ℂ)
    (hGoodK_mono : Monotone GoodK)
    (hGoodK_sub : ∀ K, GoodK K ⊆ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hGoodK_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))), ∃ K : ℕ, θ ∈ GoodK K)
    (hEK_comp : ∀ K, IsCompact (EK K))
    (hEK_ne : ∀ K, GoodK K ≠ ∅ → (EK K).Nonempty)
    (hOpen_lb : ∀ K, GoodK K ≠ ∅ → ∀ G : Set ℂ, IsOpen G → EK K ⊆ G →
      (2 * Real.pi)⁻¹ * volume.real (GoodK K) ≤ (P.prod P).real (landingInOpen S G x)) :
    ∀ᵐ f ∂(P.prod P), ∃ K : ℕ, (∃ t : ℝ, 0 ≤ t ∧ Y x f t ∈ S) ∧ landingPt S x f ∈ EK K := by
  let μ := P.prod P
  let EvK : ℕ → Set Ω := fun K => {f : Ω | (∃ t : ℝ, 0 ≤ t ∧ Y x f t ∈ S) ∧ landingPt S x f ∈ EK K}
  have hEK_inter : ∀ K : ℕ, (EK K).Nonempty →
      EvK K = ⋂ n : ℕ, landingInOpen S {w : ℂ | Metric.infDist w (EK K) < 1 / ((n : ℝ) + 1)} x := fun K hne => by
    ext f; simp only [EvK, landingInOpen, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hhit, hmem⟩ n => ⟨hhit, by rw [Metric.infDist_zero_of_mem hmem]; positivity⟩, fun hall => ?_⟩
    refine ⟨(hall 0).1, ((hEK_comp K).isClosed.mem_iff_infDist_zero hne).mpr (le_antisymm ?_ Metric.infDist_nonneg)⟩
    by_contra hpos; push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / Metric.infDist (landingPt S x f) (EK K))
    have h1 : 1 / ((n : ℝ) + 1) < Metric.infDist (landingPt S x f) (EK K) := by
      rw [div_lt_iff₀ (by positivity)]; have h2 := (div_lt_iff₀ hpos).mp hn; nlinarith
    linarith [(hall n).2]
  have hEK_lb : ∀ K : ℕ, (2 * Real.pi)⁻¹ * volume.real (GoodK K) ≤ μ.real (EvK K) := by
    intro K
    by_cases hGK_emp : GoodK K = ∅
    · rw [hGK_emp]; simp [Measure.real]
    · have hne : (EK K).Nonempty := hEK_ne K hGK_emp
      let Gn : ℕ → Set ℂ := fun n => {w : ℂ | Metric.infDist w (EK K) < 1 / ((n : ℝ) + 1)}
      have hGn_open : ∀ n : ℕ, IsOpen (Gn n) := fun n =>
        isOpen_lt (Metric.continuous_infDist_pt (EK K)) continuous_const
      have hGn_sub : ∀ n : ℕ, EK K ⊆ Gn n := fun n w hw => by
        dsimp [Gn]; rw [Metric.infDist_zero_of_mem hw]; positivity
      have hanti : Antitone (fun n : ℕ => landingInOpen S (Gn n) x) := fun n₁ n₂ hle f ⟨hhit, hlt⟩ => by
        refine ⟨hhit, ?_⟩
        dsimp only [Gn, Set.mem_ofPred_eq] at hlt ⊢
        have hleR : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
        exact hlt.trans_le (one_div_le_one_div_of_le (show (0 : ℝ) < (n₁ : ℝ) + 1 by positivity) hleR)
      have hmeas_Gn : ∀ n : ℕ, MeasurableSet (landingInOpen S (Gn n) x) := fun n =>
        (measurableSet_landingInOpen hS_comp.isClosed (hGn_open n)).preimage (measurable_const.prodMk measurable_id)
      have htend := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
        (tendsto_measure_iInter_atTop (fun n => (hmeas_Gn n).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩)
      rw [hEK_inter K hne]
      exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => hOpen_lb K hGK_emp (Gn n) (hGn_open n) (hGn_sub n))
  have hvol_union : volume (⋃ K : ℕ, GoodK K) = ENNReal.ofReal (2 * Real.pi) := by
    have hle1 : volume (⋃ K : ℕ, GoodK K) ≤ ENNReal.ofReal (2 * Real.pi) := by
      calc volume (⋃ K : ℕ, GoodK K) ≤ volume (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
            measure_mono (Set.iUnion_subset hGoodK_sub)
        _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Icc, sub_zero]
    have hge1 : ENNReal.ofReal (2 * Real.pi) ≤ volume (⋃ K : ℕ, GoodK K) := by
      have hIco_eq : volume (Set.Ico (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
        rw [Real.volume_Ico, sub_zero]
      rw [← hIco_eq]
      have h1 : (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) {θ | ∃ K, θ ∈ GoodK K} =
          volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
        have hle_a : (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) Set.univ ≤
            (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) {θ | ∃ K, θ ∈ GoodK K} :=
          measure_mono_ae (hGoodK_ae.mono fun _ h _ => h)
        have hge_a : (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) {θ | ∃ K, θ ∈ GoodK K} ≤
            (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) Set.univ := measure_mono (Set.subset_univ _)
        rw [Measure.restrict_apply_univ] at hle_a hge_a
        exact le_antisymm hge_a hle_a
      rw [Measure.restrict_apply' measurableSet_Ico, Set.inter_comm] at h1
      rw [← h1]
      exact measure_mono fun θ ⟨_, K, hK⟩ => Set.mem_iUnion.mpr ⟨K, hK⟩
    exact le_antisymm hle1 hge1
  have hvol_tend : Tendsto (fun K : ℕ => (2 * Real.pi)⁻¹ * volume.real (GoodK K)) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun K : ℕ => volume (GoodK K)) atTop (𝓝 (ENNReal.ofReal (2 * Real.pi))) := by
      rw [← hvol_union]; exact tendsto_measure_iUnion_atTop hGoodK_mono
    have ht2 : Tendsto (fun K : ℕ => volume.real (GoodK K)) atTop (𝓝 (2 * Real.pi)) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp ht1
      rw [ENNReal.toReal_ofReal (by positivity)] at h; exact h
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have ht3 := ht2.const_mul (2 * Real.pi)⁻¹
    rwa [inv_mul_cancel₀ h2pi_ne] at ht3
  have hEvK_union_one : μ (⋃ K : ℕ, EvK K) = 1 := by
    apply le_antisymm prob_le_one
    have h1 : 1 ≤ μ.real (⋃ K : ℕ, EvK K) := by
      refine le_of_tendsto hvol_tend (Filter.Eventually.of_forall fun K => ?_)
      exact (hEK_lb K).trans (measureReal_mono (Set.subset_iUnion EvK K))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h1
  have hmeas_EvK : ∀ K : ℕ, MeasurableSet (EvK K) := fun K => by
    by_cases hEK_emp : EK K = ∅
    · have hemp : EvK K = ∅ := by ext f; simp [EvK, hEK_emp]
      rw [hemp]; exact MeasurableSet.empty
    · rw [hEK_inter K (Set.nonempty_iff_ne_empty.mpr hEK_emp)]
      exact MeasurableSet.iInter fun n =>
        (measurableSet_landingInOpen hS_comp.isClosed
          (isOpen_lt (Metric.continuous_infDist_pt (EK K)) continuous_const)).preimage
          (measurable_const.prodMk measurable_id)
  have hae_union : ∀ᵐ f ∂μ, f ∈ ⋃ K : ℕ, EvK K := by
    rw [ae_iff]
    have hcm := (prob_compl_eq_zero_iff (MeasurableSet.iUnion hmeas_EvK)).mpr hEvK_union_one
    simpa [Set.compl_def] using hcm
  filter_upwards [hae_union] with f hf
  rcases Set.mem_iUnion.mp hf with ⟨K, hK⟩
  exact ⟨K, hK⟩

/-- **Conformal Invariance of Harmonic Measure (Bounded Case 1):**
If `Ω = connectedComponentIn Sᶜ x` and `(φ, ψ)` is a Riemann map of `Ω` from `ball 0 1`
with `φ 0 = x`, then for `(P.prod P)`-a.e. `f`, `landingPt S x f` is `radialLimit φ θ`
at some angle `θ ∈ [0, 2π]` satisfying `MakarovGoodAt φ K θ` for some `K : ℕ`. -/
theorem ae_landingPt_makarov_bounded {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x : ℂ} (_hx : x ∉ S) {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ (connectedComponentIn Sᶜ x))
    (hbij : Set.BijOn φ (Metric.ball 0 1) (connectedComponentIn Sᶜ x))
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w)
    (hφ0 : φ 0 = x) :
    ∀ᵐ f ∂(P.prod P), ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∃ K : ℕ, MakarovGoodAt φ K θ) ∧ landingPt S x f = radialLimit φ θ := by
  let μ := P.prod P
  set U : Set ℂ := connectedComponentIn Sᶜ x
  have hU_open : IsOpen U := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hU_sub : U ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hfront_sub_S : frontier U ⊆ S := by
    intro q hq
    by_contra hq_notS
    have hq_open : IsOpen (connectedComponentIn Sᶜ q) := hS_comp.isClosed.isOpen_compl.connectedComponentIn
    have hq_mem : q ∈ connectedComponentIn Sᶜ q := mem_connectedComponentIn hq_notS
    obtain ⟨w, hw_cc, hw_U⟩ := mem_closure_iff.mp hq.1 (connectedComponentIn Sᶜ q) hq_open hq_mem
    have heq_cc : connectedComponentIn Sᶜ q = U :=
      (connectedComponentIn_eq hw_cc).trans (connectedComponentIn_eq hw_U).symm
    exact hq.2 (hU_open.interior_eq.symm ▸ (heq_cc ▸ hq_mem))
  let GoodK : ℕ → Set ℝ := fun K => Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {θ : ℝ | MakarovGoodAt φ K θ}
  let FK : ℕ → Set ℂ := fun K => radialLimit φ '' GoodK K
  have hGoodK_comp : ∀ K : ℕ, IsCompact (GoodK K) := fun K =>
    isCompact_Icc.inter_right (isClosed_makarovGoodAt hφ hbij.injOn K)
  have hFK_comp : ∀ K : ℕ, IsCompact (FK K) := fun K =>
    (hGoodK_comp K).image_of_continuousOn
      ((continuousOn_radialLimit_makarovGoodAt hU_open hφ hψ hbij hleft K).mono Set.inter_subset_right)
  have hFK_sub_S : ∀ K : ℕ, FK K ⊆ S := by
    rintro K _ ⟨θ, ⟨_, hθ_mak⟩, rfl⟩
    exact hfront_sub_S (makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hθ_mak).2.1
  have hae_lift := ae_landingPt_in_compact_iUnion (P := P) hS_comp (x := x) GoodK FK
    (fun K₁ K₂ hle θ ⟨hI, hm⟩ => ⟨hI, fun k hk m hmk => hm k (hle.trans hk) m hmk⟩)
    (fun _ => Set.inter_subset_left)
    (by
      filter_upwards [ae_exists_makarovGoodAt hφ hbij.injOn, ae_restrict_mem measurableSet_Ico] with θ ⟨K, hK⟩ hIco
      exact ⟨K, ⟨hIco.1, hIco.2.le⟩, hK⟩)
    hFK_comp
    (fun K hne => (Set.nonempty_iff_ne_empty.mpr hne).image _)
    (fun K _ G hG hFKG => by
      let u : ℂ → ℝ := fun z => μ.real (landingInOpen S G z)
      have hu_harm : IsHarmonicOn u U :=
        isHarmonicOn_of_exitProb hB hU_open (landingInOpen S G)
          ((hU_open.measurableSet.preimage measurable_fst).inter (measurableSet_landingInOpen hS_comp.isClosed hG))
          (fun _ _ _ _ hball _ _ hstay => landingInOpen_local hS_comp.isClosed hG fun s hs => hU_sub (hball (hstay s hs)))
      have hh_harm : IsHarmonicOn (fun w => u (φ w)) (Metric.ball 0 1) :=
        isHarmonicOn_comp_holo hu_harm Metric.isOpen_ball hφ fun w hw => hbij.mapsTo hw
      let rm : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
      have hrm_01 : ∀ m : ℕ, 0 < rm m ∧ rm m < 1 := fun m => by
        dsimp [rm]
        have h1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
        exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]⟩
      have hrm_tend : Tendsto rm atTop (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun m => (hrm_01 m).2⟩
        have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have heq0 : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) =
              (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun m : ℕ => m + 1) := by
            ext m; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          rw [heq0]
          exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        rwa [sub_zero] at h1
      have hcont_m : ∀ m : ℕ, Continuous (fun θ : ℝ => u (φ ((rm m : ℂ) * Complex.exp (Complex.I * θ)))) := fun m =>
        (isHarmonicOn_continuousOn hh_harm).comp_continuous
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
          fun θ => by
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hrm_01 m).1, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact (hrm_01 m).2
      have hmvp_m : ∀ m : ℕ,
          (2 * Real.pi)⁻¹ * ∫ θ in GoodK K, u (φ ((rm m : ℂ) * Complex.exp (Complex.I * θ))) ≤ u x := by
        intro m
        have hmvp := disk_mvp_of_harmonic hh_harm (hrm_01 m).1 (hrm_01 m).2
        rw [hφ0] at hmvp; rw [hmvp]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        rw [intervalIntegral.integral_of_le (by positivity), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact setIntegral_mono_set ((hcont_m m).continuousOn.integrableOn_compact isCompact_Icc)
          (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          (Filter.Eventually.of_forall fun _ h => h.1)
      have hfin_K : IsFiniteMeasure (volume.restrict (GoodK K)) := by
        constructor
        have h1 : volume.restrict (GoodK K) Set.univ ≤ volume (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
          rw [Measure.restrict_apply_univ]; exact measure_mono Set.inter_subset_left
        exact h1.trans_lt (by rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_lt_top)
      have hdct : Tendsto (fun m : ℕ => ∫ θ in GoodK K, u (φ ((rm m : ℂ) * Complex.exp (Complex.I * θ))))
          atTop (𝓝 (∫ _ in GoodK K, (1 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun m => (hcont_m m).aestronglyMeasurable) (integrable_const 1)
          (fun _ => Filter.Eventually.of_forall fun _ => by dsimp only [u]; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact probReal_le_one) ?_
        filter_upwards [ae_restrict_mem (hGoodK_comp K).measurableSet] with θ hθ
        have hrad := (makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hθ.2).1
        have hp_FK : radialLimit φ θ ∈ FK K := ⟨θ, hθ, rfl⟩
        exact (probReal_landingInOpen_tendsto_one hB hS_comp hS_conn hS_ns hG (hFK_sub_S K hp_FK) (hFKG hp_FK)).comp
          (hrad.comp hrm_tend)
      simpa [setIntegral_const, smul_eq_mul, mul_one] using
        le_of_tendsto (hdct.const_mul (2 * Real.pi)⁻¹) (Filter.Eventually.of_forall hmvp_m))
  filter_upwards [hae_lift] with f ⟨K, _, θ, ⟨hθ_Icc, hθ_mak⟩, hland⟩
  exact ⟨θ, hθ_Icc, ⟨K, hθ_mak⟩, hland.symm⟩

/-- **Conformal Invariance of Harmonic Measure (Unbounded / Inverted Case 2):**
Given `z₀ ∈ S`, `c > 0`, `T(z) = c / (z - z₀)`, `U = T '' (connectedComponentIn Sᶜ x) ∪ {0}`,
and a Riemann map `(φ, ψ)` of `U` from `ball 0 1` with `φ 0 = T x`, for `(P.prod P)`-a.e. `f`,
`landingPt S x f ≠ z₀` and `T (landingPt S x f) = radialLimit φ θ` for some `θ ∈ [0, 2π]`
satisfying `MakarovGoodAt φ K θ` for some `K : ℕ`. -/
theorem ae_landingPt_makarov_inverted {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x z₀ : ℂ} (hx : x ∉ S) (hz₀ : z₀ ∈ S) {c : ℝ} (hc : 0 < c)
    (hU_open : IsOpen ((fun z : ℂ => (c : ℂ) / (z - z₀)) '' connectedComponentIn Sᶜ x ∪ {0}))
    {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ ((fun z : ℂ => (c : ℂ) / (z - z₀)) '' connectedComponentIn Sᶜ x ∪ {0}))
    (hbij : Set.BijOn φ (Metric.ball 0 1) ((fun z : ℂ => (c : ℂ) / (z - z₀)) '' connectedComponentIn Sᶜ x ∪ {0}))
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w)
    (hφ0 : φ 0 = (c : ℂ) / (x - z₀)) :
    ∀ᵐ f ∂(P.prod P), ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∃ K : ℕ, MakarovGoodAt φ K θ) ∧ landingPt S x f ≠ z₀ ∧
        (c : ℂ) / (landingPt S x f - z₀) = radialLimit φ θ := by
  let μ := P.prod P
  set Ωx : Set ℂ := connectedComponentIn Sᶜ x
  let T : ℂ → ℂ := fun z => (c : ℂ) / (z - z₀)
  let Tinv : ℂ → ℂ := fun q => z₀ + (c : ℂ) / q
  set U : Set ℂ := T '' Ωx ∪ {0}
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hT_inv : ∀ q : ℂ, q ≠ 0 → T (Tinv q) = q := fun q hq => by
    dsimp [T, Tinv]; rw [add_sub_cancel_left]; field_simp [hc_ne, hq]
  have hinv_T : ∀ z : ℂ, z ≠ z₀ → Tinv (T z) = z := fun z hz => by
    dsimp [T, Tinv]; field_simp [hc_ne, sub_ne_zero.mpr hz]; ring
  have hΩx_open : IsOpen Ωx := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hΩx_sub : Ωx ⊆ Sᶜ := connectedComponentIn_subset _ _
  have h0_in_U : (0 : ℂ) ∈ U := Or.inr rfl
  have hfront_ne0 : ∀ q ∈ frontier U, q ≠ 0 := fun q hq h0 => by
    subst h0; exact hq.2 (hU_open.interior_eq.symm ▸ h0_in_U)
  have hTinv_front_S : ∀ q ∈ frontier U, Tinv q ∈ S := by
    intro q hq
    have hq0 : q ≠ 0 := hfront_ne0 q hq
    by_contra hnotS
    set p := Tinv q
    have hTp : T p = q := hT_inv q hq0
    by_cases hpΩ : p ∈ Ωx
    · exact hq.2 (hU_open.interior_eq.symm ▸ Or.inl ⟨p, hpΩ, hTp⟩)
    · have hcc_open : IsOpen (connectedComponentIn Sᶜ p) := hS_comp.isClosed.isOpen_compl.connectedComponentIn
      have hcc_mem : p ∈ connectedComponentIn Sᶜ p := mem_connectedComponentIn hnotS
      have hV_open : IsOpen ({w : ℂ | w ≠ 0} ∩ Tinv ⁻¹' connectedComponentIn Sᶜ p) :=
        isOpen_iff_mem_nhds.mpr fun w hw =>
          Filter.inter_mem (isOpen_ne.mem_nhds hw.1)
            ((continuousAt_const.add (continuousAt_const.div continuousAt_id hw.1)).preimage_mem_nhds
              (hcc_open.mem_nhds hw.2))
      obtain ⟨w, ⟨hw0, hw_cc⟩, hwU⟩ := mem_closure_iff.mp hq.1 _ hV_open ⟨hq0, hcc_mem⟩
      rcases hwU with ⟨u, huΩ, rfl⟩ | rfl
      · have hu_ne : u ≠ z₀ := fun h => hΩx_sub huΩ (by rwa [h])
        rw [Set.mem_preimage, hinv_T u hu_ne] at hw_cc
        have hcc1 : connectedComponentIn Sᶜ p = connectedComponentIn Sᶜ u := connectedComponentIn_eq hw_cc
        have hcc2 : Ωx = connectedComponentIn Sᶜ u := connectedComponentIn_eq huΩ
        exact hpΩ ((hcc1.trans hcc2.symm) ▸ hcc_mem)
      · exact hw0 rfl
  obtain ⟨w₀, hw₀_ball, hφw₀⟩ := hbij.surjOn h0_in_U
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; subst h0; rw [hφ0] at hφw₀
    exact div_ne_zero hc_ne (sub_ne_zero.mpr (fun h => hx (by rwa [h]))) hφw₀
  have hTinv_maps : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {w₀}, Tinv (φ w) ∈ Ωx := by
    intro w ⟨hw_ball, hw_ne⟩
    have hφw_ne0 : φ w ≠ 0 := fun h0 => hw_ne (hbij.injOn hw_ball hw₀_ball (h0.trans hφw₀.symm))
    rcases hbij.mapsTo hw_ball with ⟨u, huΩ, hu_eq⟩ | h0
    · rw [← hu_eq, hinv_T u (fun h => hΩx_sub huΩ (by rwa [h]))]; exact huΩ
    · exact False.elim (hφw_ne0 h0)
  have hTinv_holo : DifferentiableOn ℂ (fun w => Tinv (φ w)) (Metric.ball 0 1 \ {w₀}) := by
    intro w ⟨hw_ball, hw_ne⟩
    have hφw_ne0 : φ w ≠ 0 := fun h0 => hw_ne (hbij.injOn hw_ball hw₀_ball (h0.trans hφw₀.symm))
    exact ((differentiableAt_const z₀).add ((differentiableAt_const (c : ℂ)).div
      (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)) hφw_ne0)).differentiableWithinAt
  let GoodK : ℕ → Set ℝ := fun K => Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {θ : ℝ | MakarovGoodAt φ K θ}
  let FK : ℕ → Set ℂ := fun K => radialLimit φ '' GoodK K
  let EK : ℕ → Set ℂ := fun K => Tinv '' FK K
  have hGoodK_comp : ∀ K : ℕ, IsCompact (GoodK K) := fun K =>
    isCompact_Icc.inter_right (isClosed_makarovGoodAt hφ hbij.injOn K)
  have hFK_comp : ∀ K : ℕ, IsCompact (FK K) := fun K =>
    (hGoodK_comp K).image_of_continuousOn
      ((continuousOn_radialLimit_makarovGoodAt hU_open hφ hψ hbij hleft K).mono Set.inter_subset_right)
  have hFK_front : ∀ K : ℕ, FK K ⊆ frontier U := by
    rintro K _ ⟨θ, ⟨_, hθ_mak⟩, rfl⟩
    exact (makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hθ_mak).2.1
  have hEK_comp : ∀ K : ℕ, IsCompact (EK K) := fun K =>
    (hFK_comp K).image_of_continuousOn (continuousOn_const.add
      (continuousOn_const.div continuousOn_id fun q hq => hfront_ne0 q (hFK_front K hq)))
  have hEK_sub_S : ∀ K : ℕ, EK K ⊆ S := by
    rintro K _ ⟨q, hq, rfl⟩; exact hTinv_front_S q (hFK_front K hq)
  have hae_lift := ae_landingPt_in_compact_iUnion (P := P) hS_comp (x := x) GoodK EK
    (fun K₁ K₂ hle θ ⟨hI, hm⟩ => ⟨hI, fun k hk m hmk => hm k (hle.trans hk) m hmk⟩)
    (fun _ => Set.inter_subset_left)
    (by
      filter_upwards [ae_exists_makarovGoodAt hφ hbij.injOn, ae_restrict_mem measurableSet_Ico] with θ ⟨K, hK⟩ hIco
      exact ⟨K, ⟨hIco.1, hIco.2.le⟩, hK⟩)
    hEK_comp
    (fun K hne => ((Set.nonempty_iff_ne_empty.mpr hne).image _).image _)
    (fun K _ G hG hEKG => by
      let u : ℂ → ℝ := fun z => μ.real (landingInOpen S G z)
      have hu_harm : IsHarmonicOn u Ωx :=
        isHarmonicOn_of_exitProb hB hΩx_open (landingInOpen S G)
          ((hΩx_open.measurableSet.preimage measurable_fst).inter (measurableSet_landingInOpen hS_comp.isClosed hG))
          (fun _ _ _ _ hball _ _ hstay => landingInOpen_local hS_comp.isClosed hG fun s hs => hΩx_sub (hball (hstay s hs)))
      have hh_harm : IsHarmonicOn (fun w => u (Tinv (φ w))) (Metric.ball 0 1 \ {w₀}) :=
        isHarmonicOn_comp_holo hu_harm (Metric.isOpen_ball.sdiff isClosed_singleton) hTinv_holo hTinv_maps
      have hw₀_lt1 : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀_ball
      let rm : ℕ → ℝ := fun m => 1 - (1 - ‖w₀‖) / ((m : ℝ) + 2)
      have hrm_bounds : ∀ m : ℕ, ‖w₀‖ < rm m ∧ rm m < 1 := fun m => by
        dsimp [rm]
        have h1 : (1 - ‖w₀‖) / ((m : ℝ) + 2) < 1 - ‖w₀‖ := by
          rw [div_lt_iff₀ (by positivity)]; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
        exact ⟨by linarith, by linarith [div_pos (sub_pos.mpr hw₀_lt1) (show (0 : ℝ) < (m : ℝ) + 2 by positivity)]⟩
      have hrm_tend : Tendsto rm atTop (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun m => (hrm_bounds m).2⟩
        have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have heq1 : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) =
              (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun m : ℕ => m + 1) := by
            ext m; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          rw [heq1]
          exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have heq : rm = fun m : ℕ => 1 - (1 - ‖w₀‖) * (1 / ((m : ℝ) + 2)) := by ext m; dsimp [rm]; ring
        rw [heq]
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - ‖w₀‖))
        rwa [mul_zero, sub_zero] at h2
      have hcont_m : ∀ m : ℕ, Continuous (fun θ : ℝ => u (Tinv (φ ((rm m : ℂ) * Complex.exp (Complex.I * θ))))) := fun m =>
        (isHarmonicOn_continuousOn hh_harm).comp_continuous
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
          fun θ => by
            have hnorm_eq : ‖(rm m : ℂ) * Complex.exp (Complex.I * θ)‖ = rm m := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((norm_nonneg w₀).trans_lt (hrm_bounds m).1),
                mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
            refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm_eq]; exact (hrm_bounds m).2, ?_⟩
            intro heq; rw [heq] at hnorm_eq; linarith [(hrm_bounds m).1]
      have hmvp_m : ∀ m : ℕ,
          (2 * Real.pi)⁻¹ * ∫ θ in GoodK K, u (Tinv (φ ((rm m : ℂ) * Complex.exp (Complex.I * θ)))) ≤ u x := by
        intro m
        have hmvp := disk_mvp_of_punctured_harmonic (B := 1) hw₀_ball hw₀_ne hh_harm
          (fun _ _ => by dsimp only [u]; rw [abs_of_nonneg measureReal_nonneg]; exact probReal_le_one)
          (hrm_bounds m).1 (hrm_bounds m).2
        rw [hφ0, hinv_T x (fun h => hx (by rwa [h]))] at hmvp; rw [hmvp]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        rw [intervalIntegral.integral_of_le (by positivity), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact setIntegral_mono_set ((hcont_m m).continuousOn.integrableOn_compact isCompact_Icc)
          (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          (Filter.Eventually.of_forall fun _ h => h.1)
      have hfin_K : IsFiniteMeasure (volume.restrict (GoodK K)) := by
        constructor
        have h1 : volume.restrict (GoodK K) Set.univ ≤ volume (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
          rw [Measure.restrict_apply_univ]; exact measure_mono Set.inter_subset_left
        exact h1.trans_lt (by rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_lt_top)
      have hdct : Tendsto (fun m : ℕ => ∫ θ in GoodK K, u (Tinv (φ ((rm m : ℂ) * Complex.exp (Complex.I * θ)))))
          atTop (𝓝 (∫ _ in GoodK K, (1 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun m => (hcont_m m).aestronglyMeasurable) (integrable_const 1)
          (fun _ => Filter.Eventually.of_forall fun _ => by dsimp only [u]; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact probReal_le_one) ?_
        filter_upwards [ae_restrict_mem (hGoodK_comp K).measurableSet] with θ hθ
        have hrad := makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hθ.2
        have hp_EK : Tinv (radialLimit φ θ) ∈ EK K := ⟨radialLimit φ θ, ⟨θ, hθ, rfl⟩, rfl⟩
        have hTinv_cont : ContinuousAt Tinv (radialLimit φ θ) :=
          continuousAt_const.add (continuousAt_const.div continuousAt_id (hfront_ne0 _ hrad.2.1))
        exact (probReal_landingInOpen_tendsto_one hB hS_comp hS_conn hS_ns hG (hEK_sub_S K hp_EK) (hEKG hp_EK)).comp
          (hTinv_cont.tendsto.comp (hrad.1.comp hrm_tend))
      simpa [setIntegral_const, smul_eq_mul, mul_one] using
        le_of_tendsto (hdct.const_mul (2 * Real.pi)⁻¹) (Filter.Eventually.of_forall hmvp_m))
  filter_upwards [hae_lift] with f ⟨K, _, q, ⟨θ, ⟨hθ_Icc, hθ_mak⟩, hq_eq⟩, hland⟩
  rw [← hq_eq] at hland
  have hq_ne0 : radialLimit φ θ ≠ 0 :=
    hfront_ne0 _ (makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hθ_mak).2.1
  have hp_ne : landingPt S x f ≠ z₀ := by
    rw [← hland]; dsimp [Tinv]; intro h
    exact div_ne_zero hc_ne hq_ne0 (by linear_combination h)
  exact ⟨θ, hθ_Icc, ⟨K, hθ_mak⟩, hp_ne, by rw [← hland]; exact hT_inv _ hq_ne0⟩

end

end Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
