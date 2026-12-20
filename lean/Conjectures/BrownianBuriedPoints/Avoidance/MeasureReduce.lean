import Mathlib
import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.Avoidance.StripOrder

namespace Conjectures.BrownianBuriedPoints.AvoidanceMeasureReduce

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceStrip
open scoped ENNReal NNReal Real

noncomputable section

/-! ### 1. Exact `scaleMap` / `scaleMap2` MeasurableEquiv -/

lemma scaleMap_comp_inv {c : ℝ≥0} (hc : c ≠ 0) (f : F) :
    scaleMap c⁻¹ (scaleMap c f) = f := by
  ext t
  change (Real.sqrt (c⁻¹ : ℝ≥0))⁻¹ * ((Real.sqrt (c : ℝ≥0))⁻¹ * f (c * (c⁻¹ * t))) = f t
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hsq : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  rw [NNReal.coe_inv, Real.sqrt_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul,
    ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma scaleMap_inv_comp {c : ℝ≥0} (hc : c ≠ 0) (f : F) :
    scaleMap c (scaleMap c⁻¹ f) = f := by
  have h1 := scaleMap_comp_inv (c := c⁻¹) (inv_ne_zero hc) f
  simpa [inv_inv] using h1

/-- `scaleMap2 c` packaged as a `MeasurableEquiv` for `c ≠ 0`. -/
def scaleMap2Equiv (c : ℝ≥0) (hc : c ≠ 0) : Ω ≃ᵐ Ω where
  toFun := scaleMap2 c
  invFun := scaleMap2 c⁻¹
  left_inv := fun ⟨f₁, f₂⟩ => Prod.ext (scaleMap_comp_inv hc f₁) (scaleMap_comp_inv hc f₂)
  right_inv := fun ⟨f₁, f₂⟩ => Prod.ext (scaleMap_inv_comp hc f₁) (scaleMap_inv_comp hc f₂)
  measurable_toFun := measurable_scaleMap2 c
  measurable_invFun := measurable_scaleMap2 c⁻¹

/-! ### 2. Single-BM hitting/last-exit helper lemmas -/

/-- Event that a single Brownian trajectory started at `z` starts at `0` and hits `{‖w‖ = R}`. -/
def Good1 (z : ℂ) (R : ℝ) : Set Ω :=
  {f : Ω | X f 0 = 0 ∧ ∃ T : ℝ, 0 ≤ T ∧ ‖z + X f T‖ = R}

/-- First hitting time of `{‖w‖ = R}` by `t ↦ z + X f t`. -/
def hitTime (z : ℂ) (R : ℝ) (f : Ω) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ‖z + X f t‖ = R}

/-- Event that a single Brownian trajectory started at `z` (`‖z‖ < 1`) makes a final crossing
of `{1 ≤ ‖w‖ ≤ e^l}` before first hitting `{‖w‖ = e^l}` that lifts continuously into `W`. -/
def SingleCrossInStrip (z : ℂ) (l : ℝ) (W : Set (ℝ × ℝ)) : Set Ω :=
  {f : Ω | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧
    ‖z + X f t₁‖ = 1 ∧ ‖z + X f t₂‖ = Real.exp l ∧
    (∀ t ∈ Set.Ico (0 : ℝ) t₂, ‖z + X f t‖ < Real.exp l) ∧
    (∀ t ∈ Set.Ioo t₁ t₂, 1 < ‖z + X f t‖ ∧ ‖z + X f t‖ < Real.exp l) ∧
    ∃ Γ : ℝ → ℝ × ℝ, ContinuousOn Γ (Set.Icc t₁ t₂) ∧
      (∀ t ∈ Set.Icc t₁ t₂, expMap (Γ t) = z + X f t) ∧
      (∀ t ∈ Set.Ioo t₁ t₂, Γ t ∈ W)}

lemma hitTime_spec {z : ℂ} {R : ℝ} (hz : ‖z‖ < R) {f : Ω} (hf : f ∈ Good1 z R) :
    0 < hitTime z R f ∧ ‖z + X f (hitTime z R f)‖ = R ∧
      ∀ t ∈ Set.Ico (0 : ℝ) (hitTime z R f), ‖z + X f t‖ < R := by
  rcases hf with ⟨hX0, T, hT0, hTR⟩
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖z + X f t‖ = R}
  have hS_ne : S.Nonempty := ⟨T, hT0, hTR⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hcont : Continuous (fun t : ℝ => ‖z + X f t‖) :=
    continuous_norm.comp (continuous_const.add (continuous_X f))
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_singleton.preimage hcont)
  have hτ_mem : hitTime z R f ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ_pos : 0 < hitTime z R f := lt_of_le_of_ne hτ_mem.1 fun h0 => by
    have h1 := hτ_mem.2
    rw [← h0, hX0, add_zero] at h1
    linarith
  have hlt_before : ∀ t ∈ Set.Ico (0 : ℝ) (hitTime z R f), ‖z + X f t‖ < R := by
    intro t ⟨ht0, htτ⟩
    by_contra hge
    push Not at hge
    have h0_lt : ‖z + X f 0‖ < R := by rwa [hX0, add_zero]
    have hmem : R ∈ Set.Icc ‖z + X f 0‖ ‖z + X f t‖ := ⟨h0_lt.le, hge⟩
    obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc ht0 hcont.continuousOn hmem
    have hle : hitTime z R f ≤ s := csInf_le hS_bdd ⟨hs.1, hsR⟩
    linarith [hs.2]
  exact ⟨hτ_pos, hτ_mem.2, hlt_before⟩

lemma exists_last_exit_crossing {z : ℂ} {l : ℝ} (hl : 0 < l) (hz : ‖z‖ < 1) {f : Ω}
    (hf : f ∈ Good1 z (Real.exp l)) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ t₁ < hitTime z (Real.exp l) f ∧
      ‖z + X f t₁‖ = 1 ∧
      ∀ t ∈ Set.Ioo t₁ (hitTime z (Real.exp l) f),
        1 < ‖z + X f t‖ ∧ ‖z + X f t‖ < Real.exp l := by
  have hzR : ‖z‖ < Real.exp l := hz.trans (Real.one_lt_exp_iff.mpr hl)
  obtain ⟨hτ_pos, hτ_eq, hτ_lt⟩ := hitTime_spec hzR hf
  set τ := hitTime z (Real.exp l) f
  have hcont : Continuous (fun t : ℝ => ‖z + X f t‖) :=
    continuous_norm.comp (continuous_const.add (continuous_X f))
  set A : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ τ ∧ ‖z + X f t‖ ≤ 1}
  have hA_ne : A.Nonempty := ⟨0, le_rfl, hτ_pos.le, by rw [hf.1, add_zero]; exact hz.le⟩
  have hA_bdd : BddAbove A := ⟨τ, fun t ht => ht.2.1⟩
  have hA_closed : IsClosed A :=
    isClosed_Ici.inter (isClosed_Iic.inter (isClosed_Iic.preimage hcont))
  set t₁ := sSup A
  have ht₁_mem : t₁ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₁_lt : t₁ < τ := lt_of_le_of_ne ht₁_mem.2.1 fun heq => by
    have h1 := ht₁_mem.2.2
    rw [heq, hτ_eq] at h1
    linarith [Real.one_lt_exp_iff.mpr hl]
  have hgt_after : ∀ t ∈ Set.Ioo t₁ τ, 1 < ‖z + X f t‖ := by
    intro t ⟨ht1, ht2⟩
    by_contra hle
    push Not at hle
    have hmemA : t ∈ A := ⟨ht₁_mem.1.trans ht1.le, ht2.le, hle⟩
    exact not_lt_of_ge (le_csSup hA_bdd hmemA) ht1
  have ht₁_eq : ‖z + X f t₁‖ = 1 := by
    apply le_antisymm ht₁_mem.2.2
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen ((fun t => ‖z + X f t‖) ⁻¹' Set.Iio 1) := isOpen_Iio.preimage hcont
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen t₁ hlt
    set s := min (t₁ + δ / 2) ((t₁ + τ) / 2)
    have hs1 : t₁ < s := lt_min (by linarith) (by linarith)
    have hs2 : s < τ := (min_le_right _ _).trans_lt (by linarith)
    have hs_ball : s ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
      linarith [min_le_left (t₁ + δ / 2) ((t₁ + τ) / 2)]
    have hs_lt1 : ‖z + X f s‖ < 1 := hb hs_ball
    linarith [hgt_after s ⟨hs1, hs2⟩]
  exact ⟨t₁, ht₁_mem.1, ht₁_lt, ht₁_eq, fun t ht => ⟨hgt_after t ht, hτ_lt t ⟨ht₁_mem.1.trans ht.1.le, ht.2⟩⟩⟩

/-! ### 3. Normalized (`c = 0, r = 1, R = exp l`) theorem from a single-strip bound -/

/-- A crossing `U` is avoidable if some continuous crossing of `{1 ≤ ‖z‖ ≤ e^l}` is disjoint from `U`. -/
def Avoidable (l : ℝ) (U : Set ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧
    ‖γ 0‖ = 1 ∧ ‖γ 1‖ = Real.exp l ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ Real.exp l) ∧
    Disjoint U (γ '' Set.Icc 0 1)

lemma avoidance_normalized {P : Measure F} [IsProbabilityMeasure P]
    (hgood : ∀ (z : ℂ) (R : ℝ), ‖z‖ < R →
      ∀ᵐ f ∂(P.prod P), X f 0 = 0 ∧ ∃ T : ℝ, 0 ≤ T ∧ ‖z + X f T‖ = R)
    {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hstrip : ∀ (l : ℝ), 10 ≤ l → ∀ (z : ℂ), ‖z‖ < 1 →
      ∀ (W : Set (ℝ × ℝ)) (M : ℝ), 1 ≤ M → IsOpen W →
        W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M →
        (∀ x ∈ Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W} ≤ ENNReal.ofReal (4 * Real.pi)) →
        (∫ x in (0 : ℝ)..l, (volume {y : ℝ | (x, y) ∈ W}).toReal ≤ 2 * Real.pi * l + 1) →
        (∀ x ∈ Set.Ioo (0 : ℝ) l, ∀ y : ℝ,
          ∃ q₁ q₂ : ℤ, ∀ q : ℤ, (x, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂) →
        (P.prod P) (SingleCrossInStrip z l W) ≤ ENNReal.ofReal (K₀ * l * Real.exp (-l / 2)))
    {k : ℕ} (hk : 1 ≤ k) {l : ℝ} (hl : 10 ≤ l)
    (J : Set (Set ℂ)) (hJ_count : J.Countable)
    (hJ_disj : ∀ U ∈ J, ∀ V ∈ J, U ≠ V → Disjoint U V)
    (hJ_props : ∀ U ∈ J, IsCompact U ∧ IsConnected U ∧
      (∀ z ∈ U, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp l) ∧
      (∃ z ∈ U, ‖z‖ = 1) ∧ (∃ z ∈ U, ‖z‖ = Real.exp l))
    (a : Fin k → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    let μ := P.prod P
    let ν := Measure.pi (fun _ : Fin k => μ)
    ν {f : Fin k → Ω | ∃ U ∈ J, ∀ i,
      Disjoint U ((fun t => a i + X (f i) t) '' Set.Icc 0 (hitTime (a i) (Real.exp l) (f i)))} ≤
    ENNReal.ofReal ((7 * K₀ ^ k) * (1 + l) ^ (k + 1) * Real.exp (-(k : ℝ) * l / 2)) := by
  classical
  intro μ ν
  have hl_pos : 0 < l := by linarith
  set B : ℝ := (7 * K₀ ^ k) * (1 + l) ^ (k + 1) * Real.exp (-(k : ℝ) * l / 2)
  have hB_nn : 0 ≤ B := by positivity
  -- Full-measure event `GoodK`
  let GoodK : Set (Fin k → Ω) := Set.univ.pi (fun i : Fin k => Good1 (a i) (Real.exp l))
  have hGoodK_compl_zero : ν GoodKᶜ = 0 := by
    have hsub : GoodKᶜ ⊆ ⋃ i : Fin k,
        Set.univ.pi (fun j : Fin k => if j = i then (Good1 (a i) (Real.exp l))ᶜ else Set.univ) := by
      intro f hf
      simp only [GoodK, Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hf
      rcases hf with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using hi
      · simp [hji]
    have hle : ν GoodKᶜ ≤ ∑ i : Fin k,
        ν (Set.univ.pi (fun j : Fin k => if j = i then (Good1 (a i) (Real.exp l))ᶜ else Set.univ)) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    have hzero_term : ∀ i : Fin k,
        ν (Set.univ.pi (fun j : Fin k => if j = i then (Good1 (a i) (Real.exp l))ᶜ else Set.univ)) = 0 := by
      intro i
      rw [Measure.pi_pi]
      have hi0 : μ (Good1 (a i) (Real.exp l))ᶜ = 0 := by
        have hlt : ‖a i‖ < Real.exp l := (ha i).trans (Real.one_lt_exp_iff.mpr hl_pos)
        exact ae_iff.mp (hgood (a i) (Real.exp l) hlt)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi0]
    simp only [hzero_term, Finset.sum_const_zero] at hle
    exact le_antisymm hle zero_le
  let EvK (U : Set ℂ) : Set (Fin k → Ω) :=
    {f : Fin k → Ω | f ∈ GoodK ∧ ∀ i : Fin k,
      Disjoint U ((fun t => a i + X (f i) t) '' Set.Icc 0 (hitTime (a i) (Real.exp l) (f i)))}
  set Target : Set (Fin k → Ω) :=
    {f : Fin k → Ω | ∃ U ∈ J, ∀ i,
      Disjoint U ((fun t => a i + X (f i) t) '' Set.Icc 0 (hitTime (a i) (Real.exp l) (f i)))}
  have hTarget_le : ν Target ≤ ν (⋃ U ∈ J, EvK U) := by
    have hsub : Target ⊆ (⋃ U ∈ J, EvK U) ∪ GoodKᶜ := by
      intro f hf
      by_cases hfg : f ∈ GoodK
      · rcases hf with ⟨U, hUJ, hUdisj⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨U, hUJ, hfg, hUdisj⟩)
      · exact Or.inr hfg
    calc ν Target ≤ ν ((⋃ U ∈ J, EvK U) ∪ GoodKᶜ) := measure_mono hsub
      _ ≤ ν (⋃ U ∈ J, EvK U) + ν GoodKᶜ := measure_union_le _ _
      _ = ν (⋃ U ∈ J, EvK U) := by rw [hGoodK_compl_zero, add_zero]
  -- Core finite subfamily bound
  have hfin_bound : ∀ F : Finset (Set ℂ), (∀ U ∈ F, U ∈ J) →
      ν (⋃ U ∈ F, EvK U) ≤ ENNReal.ofReal B := by
    intro F hFJ
    let Fav : Finset (Set ℂ) := F.filter (fun U => Avoidable l U)
    -- Any non-avoidable `U ∈ F` has `EvK U = ∅`
    have hsub_av : (⋃ U ∈ F, EvK U) ⊆ ⋃ U ∈ Fav, EvK U := by
      intro f hf
      rcases Set.mem_iUnion₂.mp hf with ⟨U, hUF, hfg, hUdisj⟩
      have hU_av : Avoidable l U := by
        let i₀ : Fin k := ⟨0, hk⟩
        obtain ⟨t₁, ht₁0, ht₁τ, hnorm1, hmid⟩ :=
          exists_last_exit_crossing hl_pos (ha i₀) (hfg i₀ trivial)
        set τ := hitTime (a i₀) (Real.exp l) (f i₀)
        have hτ_eq : ‖a i₀ + X (f i₀) τ‖ = Real.exp l :=
          (hitTime_spec ((ha i₀).trans (Real.one_lt_exp_iff.mpr hl_pos)) (hfg i₀ trivial)).2.1
        let γ : ℝ → ℂ := fun s => a i₀ + X (f i₀) (t₁ + s * (τ - t₁))
        refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
        · have hcont : Continuous γ :=
            continuous_const.add ((continuous_X (f i₀)).comp (by fun_prop))
          exact hcont.continuousOn
        · dsimp [γ]; simp [hnorm1]
        · dsimp [γ]; simp [hτ_eq]
        · intro s hs
          by_cases hs0 : s = 0
          · subst hs0; dsimp [γ]; simp [hnorm1, (Real.one_lt_exp_iff.mpr hl_pos).le]
          · by_cases hs1 : s = 1
            · subst hs1; dsimp [γ]; simp [hτ_eq, (Real.one_lt_exp_iff.mpr hl_pos).le]
            · have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
              have ht_oo : t₁ + s * (τ - t₁) ∈ Set.Ioo t₁ τ :=
                ⟨by nlinarith [hs_oo.1, ht₁τ], by nlinarith [hs_oo.2, ht₁τ]⟩
              have hm := hmid _ ht_oo
              exact ⟨hm.1.le, hm.2.le⟩
        · refine (hUdisj i₀).mono_right ?_
          rintro z ⟨s, hs, rfl⟩
          exact ⟨t₁ + s * (τ - t₁), ⟨by nlinarith [hs.1, ht₁0, ht₁τ], by nlinarith [hs.2, ht₁τ]⟩, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_filter.mpr ⟨hUF, hU_av⟩, hfg, hUdisj⟩
    by_cases hFav_emp : Fav = ∅
    · have hemp : (⋃ U ∈ F, EvK U) = ∅ := Set.subset_empty_iff.mp (hsub_av.trans (by simp [hFav_emp]))
      rw [hemp, measure_empty]; exact zero_le
    · set m : ℕ := Fav.card
      have hm : 0 < m := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFav_emp)
      let e : Fin m ≃ {U : Set ℂ // U ∈ Fav} := (Fintype.equivFinOfCardEq (Fintype.card_coe Fav)).symm
      let Ufin : Fin m → Set ℂ := fun i => (e i).1
      have hUfin_mem : ∀ i : Fin m, Ufin i ∈ J := fun i => hFJ _ (Finset.mem_filter.mp (e i).2).1
      have hUfin_disj : ∀ i j : Fin m, i ≠ j → Disjoint (Ufin i) (Ufin j) := by
        intro i j hij
        refine hJ_disj (Ufin i) (hUfin_mem i) (Ufin j) (hUfin_mem j) ?_
        intro heq
        exact hij (e.injective (Subtype.ext heq))
      have hUfin_props : ∀ i : Fin m, IsCompact (Ufin i) ∧ IsConnected (Ufin i) ∧
          (∀ z ∈ Ufin i, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp l) ∧
          (∃ z ∈ Ufin i, ‖z‖ = 1) ∧ (∃ z ∈ Ufin i, ‖z‖ = Real.exp l) :=
        fun i => hJ_props (Ufin i) (hUfin_mem i)
      have hUfin_av : ∀ i : Fin m, Avoidable l (Ufin i) :=
        fun i => (Finset.mem_filter.mp (e i).2).2
      obtain ⟨N, W, M, block, _hN1, hNle, hM1, hW_open, hW_sub, hW_slice, hW_int, hW_two, hcapture⟩ :=
        finite_avoidable_strip_cover hl hm Ufin hUfin_disj hUfin_props hUfin_av
      have hcov_strips : (⋃ U ∈ Fav, EvK U) ⊆
          ⋃ s : Fin N, Set.univ.pi (fun j : Fin k => SingleCrossInStrip (a j) l (W s)) := by
        intro f hf
        rcases Set.mem_iUnion₂.mp hf with ⟨U, hUFav, hfg, hUdisj⟩
        set i : Fin m := e.symm ⟨U, hUFav⟩
        have hUi : Ufin i = U := by simp [Ufin, i]
        refine Set.mem_iUnion.mpr ⟨block i, fun j _ => ?_⟩
        obtain ⟨t₁, ht₁0, ht₁τ, hnorm1, hmid⟩ :=
          exists_last_exit_crossing hl_pos (ha j) (hfg j trivial)
        have hτspec := hitTime_spec ((ha j).trans (Real.one_lt_exp_iff.mpr hl_pos)) (hfg j trivial)
        set τ := hitTime (a j) (Real.exp l) (f j)
        have hcont : ContinuousOn (fun t => a j + X (f j) t) (Set.Icc t₁ τ) :=
          (continuous_const.add (continuous_X (f j))).continuousOn
        have hdisj_sub : Disjoint (Ufin i) ((fun t => a j + X (f j) t) '' Set.Icc t₁ τ) := by
          rw [hUi]
          exact (hUdisj j).mono_right (Set.image_mono (Set.Icc_subset_Icc_left ht₁0))
        obtain ⟨Γ, hΓ_cont, hΓ_exp, hΓ_W⟩ :=
          hcapture i (fun t => a j + X (f j) t) t₁ τ ht₁τ hcont hnorm1 hτspec.2.1 hmid hdisj_sub
        exact ⟨t₁, τ, ht₁0, ht₁τ, hnorm1, hτspec.2.1, hτspec.2.2, hmid, Γ, hΓ_cont, hΓ_exp, hΓ_W⟩
      have h1 : ν (⋃ U ∈ F, EvK U) ≤
          ∑ s : Fin N, ∏ j : Fin k, μ (SingleCrossInStrip (a j) l (W s)) := by
        calc ν (⋃ U ∈ F, EvK U)
            ≤ ν (⋃ s : Fin N, Set.univ.pi (fun j : Fin k => SingleCrossInStrip (a j) l (W s))) :=
              measure_mono (hsub_av.trans hcov_strips)
          _ ≤ ∑ s : Fin N, ν (Set.univ.pi (fun j : Fin k => SingleCrossInStrip (a j) l (W s))) :=
              measure_iUnion_fintype_le _ _
          _ = ∑ s : Fin N, ∏ j : Fin k, μ (SingleCrossInStrip (a j) l (W s)) := by
              congr 1; ext s; exact Measure.pi_pi _ _
      have hterm : ∀ s : Fin N,
          ∏ j : Fin k, μ (SingleCrossInStrip (a j) l (W s)) ≤
            ENNReal.ofReal ((K₀ * l * Real.exp (-l / 2)) ^ k) := by
        intro s
        calc ∏ j : Fin k, μ (SingleCrossInStrip (a j) l (W s))
            ≤ ∏ _j : Fin k, ENNReal.ofReal (K₀ * l * Real.exp (-l / 2)) :=
              Finset.prod_le_prod fun j _ =>
                hstrip l hl (a j) (ha j) (W s) (M s) (hM1 s) (hW_open s) (hW_sub s)
                  (hW_slice s) (hW_int s) (hW_two s)
          _ = (ENNReal.ofReal (K₀ * l * Real.exp (-l / 2))) ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ENNReal.ofReal ((K₀ * l * Real.exp (-l / 2)) ^ k) :=
              (ENNReal.ofReal_pow (by positivity) k).symm
      have hreal_bound : (N : ℝ) * (K₀ * l * Real.exp (-l / 2)) ^ k ≤ B := by
        have hN7 : (N : ℝ) ≤ 7 * (1 + l) := by
          have hpi : Real.pi < 3.15 := Real.pi_lt_d2
          nlinarith
        have hpow_le : (K₀ * l * Real.exp (-l / 2)) ^ k ≤
            K₀ ^ k * (1 + l) ^ k * Real.exp (-(k : ℝ) * l / 2) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          have hexp_eq : (k : ℝ) * (-l / 2) = -(k : ℝ) * l / 2 := by ring
          rw [hexp_eq]
          gcongr
          linarith
        have hmul : (N : ℝ) * (K₀ * l * Real.exp (-l / 2)) ^ k ≤
            (7 * (1 + l)) * (K₀ ^ k * (1 + l) ^ k * Real.exp (-(k : ℝ) * l / 2)) :=
          mul_le_mul hN7 hpow_le (by positivity) (by positivity)
        have hB_eq : (7 * (1 + l)) * (K₀ ^ k * (1 + l) ^ k * Real.exp (-(k : ℝ) * l / 2)) = B := by
          dsimp [B]; rw [pow_succ]; ring
        linarith
      calc ν (⋃ U ∈ F, EvK U)
          ≤ ∑ s : Fin N, ∏ j : Fin k, μ (SingleCrossInStrip (a j) l (W s)) := h1
        _ ≤ ∑ _s : Fin N, ENNReal.ofReal ((K₀ * l * Real.exp (-l / 2)) ^ k) :=
            Finset.sum_le_sum fun s _ => hterm s
        _ = (N : ℝ≥0∞) * ENNReal.ofReal ((K₀ * l * Real.exp (-l / 2)) ^ k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((N : ℝ) * (K₀ * l * Real.exp (-l / 2)) ^ k) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hreal_bound
  -- Pass from finite subfamilies to countable `J` via `Monotone.measure_iUnion`
  refine hTarget_le.trans ?_
  by_cases hJ_emp : J = ∅
  · simp [hJ_emp]
  · obtain ⟨U_seq, hU_seq⟩ := hJ_count.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hJ_emp)
    let S : ℕ → Set (Fin k → Ω) := fun n => ⋃ j ∈ Finset.range n, EvK (U_seq j)
    have hS_mono : Monotone S := by
      intro m n hmn f hf
      rcases Set.mem_iUnion₂.mp hf with ⟨j, hj, hfj⟩
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn), hfj⟩
    have hunion_eq : (⋃ U ∈ J, EvK U) = ⋃ n : ℕ, S n := by
      ext f
      simp only [S, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨U, hUJ, hfU⟩
        rw [hU_seq] at hUJ
        rcases hUJ with ⟨j, rfl⟩
        exact ⟨j + 1, j, Nat.lt_succ_self j, hfU⟩
      · rintro ⟨n, j, _, hfj⟩
        exact ⟨U_seq j, hU_seq ▸ ⟨j, rfl⟩, hfj⟩
    rw [hunion_eq, hS_mono.measure_iUnion]
    refine iSup_le fun n => ?_
    let Fn : Finset (Set ℂ) := (Finset.range n).image U_seq
    have hFn_sub : S n ⊆ ⋃ U ∈ Fn, EvK U := by
      intro f hf
      rcases Set.mem_iUnion₂.mp hf with ⟨j, hj, hfj⟩
      exact Set.mem_iUnion₂.mpr ⟨U_seq j, Finset.mem_image_of_mem U_seq hj, hfj⟩
    have hFn_J : ∀ U ∈ Fn, U ∈ J := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨j, _, rfl⟩
      exact hU_seq ▸ ⟨j, rfl⟩
    exact (measure_mono hFn_sub).trans (hfin_bound Fn hFn_J)

/-! ### 4. Full Reduction (Arbitrary `c, r, R` → Normalized `c = 0, r = 1, R = exp l`) -/

/-- Master reduction theorem: given `ae_hits_sphere`-style full-measure hitting (`hgood`) and
a single-BM crossing bound in bounded open strips (`hstrip`), the full `Avoidance` bound holds
for all `c, r, R, J, a` with `C = 7 * K₀ ^ k`. -/
theorem avoidance_of_single_strip_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hgood : ∀ (z : ℂ) (R : ℝ), ‖z‖ < R →
      ∀ᵐ f ∂(P.prod P), X f 0 = 0 ∧ ∃ T : ℝ, 0 ≤ T ∧ ‖z + X f T‖ = R)
    {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hstrip : ∀ (l : ℝ), 10 ≤ l → ∀ (z : ℂ), ‖z‖ < 1 →
      ∀ (W : Set (ℝ × ℝ)) (M : ℝ), 1 ≤ M → IsOpen W →
        W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M →
        (∀ x ∈ Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W} ≤ ENNReal.ofReal (4 * Real.pi)) →
        (∫ x in (0 : ℝ)..l, (volume {y : ℝ | (x, y) ∈ W}).toReal ≤ 2 * Real.pi * l + 1) →
        (∀ x ∈ Set.Ioo (0 : ℝ) l, ∀ y : ℝ,
          ∃ q₁ q₂ : ℤ, ∀ q : ℤ, (x, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂) →
        (P.prod P) (SingleCrossInStrip z l W) ≤ ENNReal.ofReal (K₀ * l * Real.exp (-l / 2)))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
    ∀ c : ℂ, ∀ r R : ℝ, 0 < r → r < R → 10 ≤ Real.log (R / r) →
    ∀ J : Set (Set ℂ), J.Countable → (∀ U ∈ J, ∀ V ∈ J, U ≠ V → Disjoint U V) →
    (∀ U ∈ J, IsCompact U ∧ IsConnected U ∧ (∀ x ∈ U, r ≤ dist x c ∧ dist x c ≤ R) ∧
      (U ∩ Metric.sphere c r).Nonempty ∧ (U ∩ Metric.sphere c R).Nonempty) →
    ∀ a : Fin k → ℂ, (∀ i, dist (a i) c < r) →
    let Y (f : Fin k → Ω) (i : Fin k) (t : ℝ) := a i + X (f i) t
    let τ (f : Fin k → Ω) (i : Fin k) := sInf {t : ℝ | 0 ≤ t ∧ dist (Y f i t) c = R}
    let ν := Measure.pi (fun _ : Fin k => P.prod P)
    ν.real {f | ∃ U ∈ J, ∀ i, Disjoint U (Y f i '' Set.Icc 0 (τ f i))} ≤
      C * (1 + Real.log (R / r)) ^ (k + 1) * Real.exp (-(k : ℝ) * Real.log (R / r) / 2) := by
  refine ⟨7 * K₀ ^ k, by positivity, ?_⟩
  intro c r R hr hlt hl J hJ_count hJ_disj hJ_props a ha Y τ ν
  set l : ℝ := Real.log (R / r)
  have hrR_pos : 0 < R / r := div_pos (hr.trans hlt) hr
  have hexp_l : Real.exp l = R / r := Real.exp_log hrR_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  -- Affine bijection `φ z = r⁻¹ * (z - c)` taking `{r ≤ dist z c ≤ R}` to `{1 ≤ ‖w‖ ≤ e^l}`
  let φ : ℂ → ℂ := fun z => (r : ℂ)⁻¹ * (z - c)
  have hφ_cont : Continuous φ := by unfold φ; fun_prop
  have hφ_inj : Function.Injective φ := fun z₁ z₂ h => by
    dsimp [φ] at h
    have h1 : z₁ - c = z₂ - c := mul_left_cancel₀ (inv_ne_zero hr_ne) h
    exact sub_left_inj.mp h1
  have hφ_norm : ∀ z : ℂ, ‖φ z‖ = dist z c / r := fun z => by
    dsimp [φ]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_eq_div, dist_eq_norm]
  let J' : Set (Set ℂ) := (fun U => φ '' U) '' J
  have hJ'_count : J'.Countable := hJ_count.image _
  have hJ'_disj : ∀ U' ∈ J', ∀ V' ∈ J', U' ≠ V' → Disjoint U' V' := by
    rintro _ ⟨U, hUJ, rfl⟩ _ ⟨V, hVJ, rfl⟩ hne
    have hUV : U ≠ V := fun h => hne (by rw [h])
    exact Set.disjoint_image_of_injective hφ_inj (hJ_disj U hUJ V hVJ hUV)
  have hJ'_props : ∀ U' ∈ J', IsCompact U' ∧ IsConnected U' ∧
      (∀ z ∈ U', 1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp l) ∧
      (∃ z ∈ U', ‖z‖ = 1) ∧ (∃ z ∈ U', ‖z‖ = Real.exp l) := by
    rintro _ ⟨U, hUJ, rfl⟩
    obtain ⟨hUc, hUconn, hUann, ⟨z₁, hz₁U, hz₁s⟩, ⟨z₂, hz₂U, hz₂s⟩⟩ := hJ_props U hUJ
    refine ⟨hUc.image hφ_cont, hUconn.image φ hφ_cont.continuousOn, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hxU, rfl⟩
      rw [hφ_norm, hexp_l, one_le_div hr, div_le_div_iff_of_pos_right hr]
      exact hUann x hxU
    · refine ⟨φ z₁, ⟨z₁, hz₁U, rfl⟩, ?_⟩
      rw [hφ_norm, Metric.mem_sphere.mp hz₁s, div_self hr.ne']
    · refine ⟨φ z₂, ⟨z₂, hz₂U, rfl⟩, ?_⟩
      rw [hφ_norm, Metric.mem_sphere.mp hz₂s, hexp_l]
  let a' : Fin k → ℂ := fun i => φ (a i)
  have ha' : ∀ i, ‖a' i‖ < 1 := fun i => by
    dsimp [a']; rw [hφ_norm, div_lt_one hr]; exact ha i
  -- Scale-invariance equivalence `Φ` on `(Fin k → Ω)` with `t_r = r^2`
  let t_r : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have ht_r_ne : t_r ≠ 0 := by
    intro h0
    have : (t_r : ℝ) = 0 := by simp [h0]
    have hsq : r ^ 2 = 0 := this
    exact hr.ne' (sq_eq_zero_iff.mp hsq)
  have hsqrt_tr : Real.sqrt (t_r : ℝ) = r := Real.sqrt_sq hr.le
  let Φ : (Fin k → Ω) ≃ᵐ (Fin k → Ω) :=
    MeasurableEquiv.piCongrRight (fun _ : Fin k => scaleMap2Equiv t_r ht_r_ne)
  have hmp_single : MeasurePreserving (scaleMap2 t_r) (P.prod P) (P.prod P) :=
    measurePreserving_scaleMap2 hB.toIsPreBrownianReal ht_r_ne
  have hmp_Φ : MeasurePreserving Φ ν ν := by
    refine ⟨Φ.measurable, ?_⟩
    have hmap_i : ∀ i : Fin k, (P.prod P).map (scaleMap2 t_r) = P.prod P :=
      fun _ => hmp_single.map_eq
    have : ∀ i : Fin k, SigmaFinite ((P.prod P).map (scaleMap2 t_r)) :=
      fun i => by rw [hmap_i i]; infer_instance
    change (Measure.pi (fun _ : Fin k => P.prod P)).map (fun f i => scaleMap2 t_r (f i)) = _
    rw [Measure.pi_map_pi (fun _ => (measurable_scaleMap2 t_r).aemeasurable)]
    congr 1
    funext i
    exact hmap_i i
  -- Exact set identity under `Φ`!
  have hY_scale : ∀ (f : Fin k → Ω) (i : Fin k) (t : ℝ), 0 ≤ t →
      a' i + X (Φ f i) t = φ (Y f i (r ^ 2 * t)) := by
    intro f i t ht
    change (r : ℂ)⁻¹ * (a i - c) + X (scaleMap2 t_r (f i)) t =
      (r : ℂ)⁻¹ * (a i + X (f i) (r ^ 2 * t) - c)
    rw [X_scaleMap2 t_r (f i) ht, hsqrt_tr]
    change (r : ℂ)⁻¹ * (a i - c) + (r : ℂ)⁻¹ * X (f i) (r ^ 2 * t) =
      (r : ℂ)⁻¹ * (a i + X (f i) (r ^ 2 * t) - c)
    ring
  have hτ_scale : ∀ (f : Fin k → Ω) (i : Fin k),
      hitTime (a' i) (Real.exp l) (Φ f i) = τ f i / r ^ 2 := by
    intro f i
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    set S₁ : Set ℝ := {t : ℝ | 0 ≤ t ∧ dist (Y f i t) c = R}
    set S₂ : Set ℝ := {u : ℝ | 0 ≤ u ∧ ‖a' i + X (Φ f i) u‖ = Real.exp l}
    have hS_eq : S₂ = (fun t : ℝ => t / r ^ 2) '' S₁ := by
      ext u
      simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hu0, hunorm⟩
        refine ⟨r ^ 2 * u, ⟨mul_nonneg hr2_pos.le hu0, ?_⟩, mul_div_cancel_left₀ u hr2_pos.ne'⟩
        rw [hY_scale f i u hu0, hφ_norm, hexp_l] at hunorm
        exact (div_left_inj₀ hr.ne').mp hunorm
      · rintro ⟨t, ⟨ht0, htdist⟩, rfl⟩
        have hu0 : 0 ≤ t / r ^ 2 := div_nonneg ht0 hr2_pos.le
        refine ⟨hu0, ?_⟩
        rw [hY_scale f i (t / r ^ 2) hu0, mul_div_cancel₀ t hr2_pos.ne', hφ_norm, htdist, hexp_l]
    change sInf S₂ = sInf S₁ / r ^ 2
    rw [hS_eq]
    by_cases hS₁ : S₁.Nonempty
    · have hbdd : BddBelow S₁ := ⟨0, fun t ht => ht.1⟩
      have hbdd2 : BddBelow ((fun t => t / r ^ 2) '' S₁) :=
        ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg ht.1 hr2_pos.le⟩
      apply le_antisymm
      · rw [le_div_iff₀ hr2_pos]
        refine le_csInf hS₁ fun t ht => ?_
        rw [← le_div_iff₀ hr2_pos]
        exact csInf_le hbdd2 ⟨t, ht, rfl⟩
      · refine le_csInf (hS₁.image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact div_le_div_of_nonneg_right (csInf_le hbdd ht) hr2_pos.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hS₁, Set.image_empty, Real.sInf_empty, zero_div]
  have hpre_eq : {f : Fin k → Ω | ∃ U ∈ J, ∀ i, Disjoint U (Y f i '' Set.Icc 0 (τ f i))} =
      Φ ⁻¹' {g : Fin k → Ω | ∃ U' ∈ J', ∀ i,
        Disjoint U' ((fun t => a' i + X (g i) t) '' Set.Icc 0 (hitTime (a' i) (Real.exp l) (g i)))} := by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have himg : ∀ i : Fin k,
        (fun t => a' i + X (Φ f i) t) '' Set.Icc 0 (hitTime (a' i) (Real.exp l) (Φ f i)) =
          φ '' (Y f i '' Set.Icc 0 (τ f i)) := by
      intro i
      rw [hτ_scale f i]
      ext z
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨u, ⟨hu0, hu_le⟩, rfl⟩
        refine ⟨Y f i (r ^ 2 * u), ⟨r ^ 2 * u, ⟨mul_nonneg hr2_pos.le hu0, ?_⟩, rfl⟩,
          (hY_scale f i u hu0).symm⟩
        have hle := (le_div_iff₀ hr2_pos).mp hu_le
        linarith [mul_comm (r ^ 2) u]
      · rintro ⟨_, ⟨t, ⟨ht0, ht_le⟩, rfl⟩, rfl⟩
        have hu0 : 0 ≤ t / r ^ 2 := div_nonneg ht0 hr2_pos.le
        refine ⟨t / r ^ 2, ⟨hu0, div_le_div_of_nonneg_right ht_le hr2_pos.le⟩, ?_⟩
        rw [hY_scale f i (t / r ^ 2) hu0, mul_div_cancel₀ t hr2_pos.ne']
    constructor
    · rintro ⟨U, hUJ, hdisj⟩
      refine ⟨φ '' U, ⟨U, hUJ, rfl⟩, fun i => ?_⟩
      rw [himg i]
      exact Set.disjoint_image_of_injective hφ_inj (hdisj i)
    · rintro ⟨_, ⟨U, hUJ, rfl⟩, hdisj⟩
      refine ⟨U, hUJ, fun i => ?_⟩
      have h1 := hdisj i
      rw [himg i] at h1
      rw [Set.disjoint_left]
      intro x hxU hxY
      exact Set.disjoint_left.mp h1 ⟨x, hxU, rfl⟩ ⟨x, hxY, rfl⟩
  have hnorm_bound := avoidance_normalized hgood hK₀ hstrip hk hl J' hJ'_count hJ'_disj hJ'_props a' ha'
  have hmeas_eq : ν {f : Fin k → Ω | ∃ U ∈ J, ∀ i, Disjoint U (Y f i '' Set.Icc 0 (τ f i))} =
      ν {g : Fin k → Ω | ∃ U' ∈ J', ∀ i,
        Disjoint U' ((fun t => a' i + X (g i) t) '' Set.Icc 0 (hitTime (a' i) (Real.exp l) (g i)))} := by
    rw [hpre_eq]
    exact hmp_Φ.measure_preimage_emb Φ.measurableEmbedding _
  have hle_enn : ν {f : Fin k → Ω | ∃ U ∈ J, ∀ i, Disjoint U (Y f i '' Set.Icc 0 (τ f i))} ≤
      ENNReal.ofReal ((7 * K₀ ^ k) * (1 + l) ^ (k + 1) * Real.exp (-(k : ℝ) * l / 2)) :=
    hmeas_eq ▸ hnorm_bound
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

end

end Conjectures.BrownianBuriedPoints.AvoidanceMeasureReduce
