import Mathlib

namespace Conjectures.BrownianBuriedPoints.AvoidanceCarleman

open MeasureTheory Set Filter Topology Real
open scoped Real

noncomputable section

/-! ### 1. Smooth `C²` convex cutoff `psi δ` -/

/-- Smooth `C²` convex cutoff vanishing on `(-∞, δ]` and matching `t - (3/2)δ` on `[2δ, ∞)`. -/
def psi (δ t : ℝ) : ℝ :=
  if t ≤ δ then 0
  else if t ≤ 2 * δ then δ * (((t - δ) / δ) ^ 3 - ((t - δ) / δ) ^ 4 / 2)
  else t - (3 / 2 : ℝ) * δ

def psiDeriv (δ t : ℝ) : ℝ :=
  if t ≤ δ then 0
  else if t ≤ 2 * δ then 3 * ((t - δ) / δ) ^ 2 - 2 * ((t - δ) / δ) ^ 3
  else 1

def psiDeriv2 (δ t : ℝ) : ℝ :=
  if t ≤ δ then 0
  else if t ≤ 2 * δ then (6 * ((t - δ) / δ) - 6 * ((t - δ) / δ) ^ 2) / δ
  else 0

lemma psi_eq_zero_of_le {δ t : ℝ} (ht : t ≤ δ) : psi δ t = 0 := by
  simp [psi, ht]

lemma psi_nonneg {δ t : ℝ} (hδ : 0 < δ) : 0 ≤ psi δ t := by
  unfold psi
  split_ifs with h1 h2
  · exact le_rfl
  · have hu0 : 0 ≤ (t - δ) / δ := div_nonneg (by linarith) hδ.le
    have hu1 : (t - δ) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have hpoly : 0 ≤ ((t - δ) / δ) ^ 3 - ((t - δ) / δ) ^ 4 / 2 := by
      have : ((t - δ) / δ) ^ 3 - ((t - δ) / δ) ^ 4 / 2 =
          ((t - δ) / δ) ^ 3 * (1 - (t - δ) / δ / 2) := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg hu0 3) (by linarith)
    exact mul_nonneg hδ.le hpoly
  · linarith

lemma psi_le_self_of_nonneg {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : psi δ t ≤ t := by
  unfold psi
  split_ifs with h1 h2
  · exact ht
  · set u := (t - δ) / δ
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ.le
    have hu1 : u ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have ht_eq : t = δ * (1 + u) := by
      dsimp [u]; field_simp; ring
    rw [ht_eq]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    have : u ^ 3 - u ^ 4 / 2 ≤ 1 + u := by
      nlinarith [sq_nonneg u, sq_nonneg (u - 1)]
    exact this
  · linarith

lemma sub_two_mul_le_psi {δ t : ℝ} (hδ : 0 < δ) : t - 2 * δ ≤ psi δ t := by
  unfold psi
  split_ifs with h1 h2
  · linarith
  · have hnn : 0 ≤ δ * (((t - δ) / δ) ^ 3 - ((t - δ) / δ) ^ 4 / 2) := by
      have := psi_nonneg (t := t) hδ
      simp only [psi, h1, h2, ↓reduceIte] at this
      exact this
    linarith
  · linarith

lemma psiDeriv_nonneg {δ t : ℝ} (hδ : 0 < δ) : 0 ≤ psiDeriv δ t := by
  unfold psiDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · set u := (t - δ) / δ
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ.le
    have hu1 : u ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have : 3 * u ^ 2 - 2 * u ^ 3 = u ^ 2 * (3 - 2 * u) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg u) (by linarith)
  · norm_num

lemma psiDeriv_le_one {δ t : ℝ} (hδ : 0 < δ) : psiDeriv δ t ≤ 1 := by
  unfold psiDeriv
  split_ifs with h1 h2
  · norm_num
  · set u := (t - δ) / δ
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ.le
    have hu1 : u ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have : 1 - (3 * u ^ 2 - 2 * u ^ 3) = (1 - u) ^ 2 * (1 + 2 * u) := by ring
    have hnn : 0 ≤ (1 - u) ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · exact le_rfl

lemma psiDeriv2_nonneg {δ t : ℝ} (hδ : 0 < δ) : 0 ≤ psiDeriv2 δ t := by
  unfold psiDeriv2
  split_ifs with h1 h2
  · exact le_rfl
  · set u := (t - δ) / δ
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ.le
    have hu1 : u ≤ 1 := (div_le_one hδ).mpr (by linarith)
    refine div_nonneg ?_ hδ.le
    have : 6 * u - 6 * u ^ 2 = 6 * u * (1 - u) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)
  · exact le_rfl

lemma hasDerivAt_psi {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (psi δ) (psiDeriv δ t) t := by
  have hδne : δ ≠ 0 := hδ.ne'
  let fMid : ℝ → ℝ := fun x => δ * (((x - δ) / δ) ^ 3 - ((x - δ) / δ) ^ 4 / 2)
  let gMid : ℝ → ℝ := fun x => 3 * ((x - δ) / δ) ^ 2 - 2 * ((x - δ) / δ) ^ 3
  have hfMid : ∀ x, HasDerivAt fMid (gMid x) x := by
    intro x
    have hu : HasDerivAt (fun x => (x - δ) / δ) (1 / δ) x := by
      simpa using ((hasDerivAt_id x).sub_const δ).div_const δ
    have h3 : HasDerivAt (fun x => ((x - δ) / δ) ^ 3) (3 * ((x - δ) / δ) ^ 2 * (1 / δ)) x := by
      simpa using hu.fun_pow 3
    have h4 : HasDerivAt (fun x => ((x - δ) / δ) ^ 4 / 2)
        (4 * ((x - δ) / δ) ^ 3 * (1 / δ) / 2) x := by
      simpa using (hu.fun_pow 4).div_const 2
    have hdiff := (h3.sub h4).const_mul δ
    convert hdiff using 1
    dsimp [gMid]; field_simp; ring
  have hLeft : ∀ x, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := fun x => hasDerivAt_const x 0
  have hRight : ∀ x, HasDerivAt (fun x : ℝ => x - (3 / 2 : ℝ) * δ) 1 x := fun x => by
    simpa using (hasDerivAt_id x).sub_const ((3 / 2 : ℝ) * δ)
  by_cases hlt1 : t < δ
  · have heq : psi δ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt1] with x hx
      simp [psi, hx.le]
    have hd : psiDeriv δ t = 0 := by simp [psiDeriv, hlt1.le]
    rw [hd]; exact (hLeft t).congr_of_eventuallyEq heq
  · push Not at hlt1
    by_cases heq1 : t = δ
    · rw [heq1]
      have hd : psiDeriv δ δ = 0 := by simp [psiDeriv]
      rw [hd]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h_ev : (fun h : ℝ => h⁻¹ • (psi δ (δ + h) - psi δ δ)) =ᶠ[𝓝[≠] 0]
          fun h : ℝ => if h ≤ 0 then 0 else h⁻¹ • (fMid (δ + h) - fMid δ) := by
        filter_upwards [eventually_nhdsWithin_of_forall fun h _ => trivial,
          nhdsWithin_le_nhds (Ioo_mem_nhds (show (-δ : ℝ) < 0 by linarith) hδ)] with h _ hh
        have hψδ : psi δ δ = 0 := by simp [psi]
        have hfδ : fMid δ = 0 := by simp [fMid]
        by_cases hh0 : h ≤ 0
        · simp [hh0, psi, hψδ, show δ + h ≤ δ by linarith]
        · push Not at hh0
          have h1 : ¬ δ + h ≤ δ := by linarith
          have h2 : δ + h ≤ 2 * δ := by linarith [hh.2]
          simp [show ¬ h ≤ 0 by linarith, psi, h1, h2, hψδ, hfδ, fMid]
      have hf0 : Filter.Tendsto (fun h : ℝ => h⁻¹ • (fMid (δ + h) - fMid δ)) (𝓝[≠] 0) (𝓝 0) := by
        have h := (hfMid δ).tendsto_slope_zero
        simpa [gMid] using h
      refine Filter.Tendsto.congr' h_ev.symm ?_
      rw [Metric.tendsto_nhds] at hf0 ⊢
      intro ε hε
      filter_upwards [hf0 ε hε] with h hh
      split_ifs
      · simpa using hε
      · exact hh
    · have hgt1 : δ < t := lt_of_le_of_ne hlt1 (Ne.symm heq1)
      by_cases hlt2 : t < 2 * δ
      · have heq : psi δ =ᶠ[𝓝 t] fMid := by
          filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
          simp [psi, not_le.mpr hx.1, hx.2.le, fMid]
        have hd : psiDeriv δ t = gMid t := by
          simp [psiDeriv, not_le.mpr hgt1, hlt2.le, gMid]
        rw [hd]; exact (hfMid t).congr_of_eventuallyEq heq
      · push Not at hlt2
        by_cases heq2 : t = 2 * δ
        · subst heq2
          have hd : psiDeriv δ (2 * δ) = 1 := by
            have h1 : ¬ 2 * δ ≤ δ := by linarith
            simp [psiDeriv, h1, show (2 * δ - δ) / δ = 1 by field_simp; ring]
            norm_num
          rw [hd, hasDerivAt_iff_tendsto_slope_zero]
          have hψ2 : psi δ (2 * δ) = δ / 2 := by
            have h1 : ¬ 2 * δ ≤ δ := by linarith
            simp [psi, h1, show (2 * δ - δ) / δ = 1 by field_simp; ring]
            ring
          have hf2 : fMid (2 * δ) = δ / 2 := by
            simp [fMid, show (2 * δ - δ) / δ = 1 by field_simp; ring]; ring
          have hg2 : gMid (2 * δ) = 1 := by
            simp [gMid, show (2 * δ - δ) / δ = 1 by field_simp; ring]; norm_num
          have h_ev : (fun h : ℝ => h⁻¹ • (psi δ (2 * δ + h) - psi δ (2 * δ))) =ᶠ[𝓝[≠] 0]
              fun h : ℝ => if h ≤ 0 then h⁻¹ • (fMid (2 * δ + h) - fMid (2 * δ)) else 1 := by
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioo_mem_nhds (show (-δ : ℝ) < 0 by linarith) hδ)] with h hne hh
            rw [hψ2, hf2]
            by_cases hh0 : h ≤ 0
            · have h1 : ¬ 2 * δ + h ≤ δ := by linarith [hh.1]
              have h2 : 2 * δ + h ≤ 2 * δ := by linarith
              simp [hh0, psi, h1, h2, fMid]
            · push Not at hh0
              have h1 : ¬ 2 * δ + h ≤ δ := by linarith
              have h2 : ¬ 2 * δ + h ≤ 2 * δ := by linarith
              simp only [show ¬ h ≤ 0 by linarith, ↓reduceIte, smul_eq_mul]
              have hval : psi δ (2 * δ + h) = 2 * δ + h - 3 / 2 * δ := by
                simp [psi, h1, h2]
              rw [hval]
              have : 2 * δ + h - 3 / 2 * δ - δ / 2 = h := by ring
              rw [this, inv_mul_cancel₀ hne]
          have hf1 : Filter.Tendsto (fun h : ℝ => h⁻¹ • (fMid (2 * δ + h) - fMid (2 * δ)))
              (𝓝[≠] 0) (𝓝 1) := by
            have h := (hfMid (2 * δ)).tendsto_slope_zero
            rwa [hg2] at h
          refine Filter.Tendsto.congr' h_ev.symm ?_
          rw [Metric.tendsto_nhds] at hf1 ⊢
          intro ε hε
          filter_upwards [hf1 ε hε] with h hh
          split_ifs
          · exact hh
          · simpa using hε
        · have hgt2 : 2 * δ < t := lt_of_le_of_ne hlt2 (Ne.symm heq2)
          have heq : psi δ =ᶠ[𝓝 t] fun x => x - (3 / 2 : ℝ) * δ := by
            filter_upwards [lt_mem_nhds hgt2] with x hx
            simp [psi, show ¬ x ≤ δ by linarith, not_le.mpr hx]
          have hd : psiDeriv δ t = 1 := by
            simp [psiDeriv, show ¬ t ≤ δ by linarith, not_le.mpr hgt2]
          rw [hd]; exact (hRight t).congr_of_eventuallyEq heq

lemma hasDerivAt_psiDeriv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (psiDeriv δ) (psiDeriv2 δ t) t := by
  have hδne : δ ≠ 0 := hδ.ne'
  let gMid : ℝ → ℝ := fun x => 3 * ((x - δ) / δ) ^ 2 - 2 * ((x - δ) / δ) ^ 3
  let hMid : ℝ → ℝ := fun x => (6 * ((x - δ) / δ) - 6 * ((x - δ) / δ) ^ 2) / δ
  have hgMid : ∀ x, HasDerivAt gMid (hMid x) x := by
    intro x
    have hu : HasDerivAt (fun x => (x - δ) / δ) (1 / δ) x := by
      simpa using ((hasDerivAt_id x).sub_const δ).div_const δ
    have h2 : HasDerivAt (fun x => 3 * ((x - δ) / δ) ^ 2) (3 * (2 * ((x - δ) / δ) ^ 1 * (1 / δ))) x := by
      simpa using (hu.pow 2).const_mul 3
    have h3 : HasDerivAt (fun x => 2 * ((x - δ) / δ) ^ 3) (2 * (3 * ((x - δ) / δ) ^ 2 * (1 / δ))) x := by
      simpa using (hu.pow 3).const_mul 2
    convert h2.sub h3 using 1
    dsimp [hMid]; field_simp; ring
  by_cases hlt1 : t < δ
  · have heq : psiDeriv δ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt1] with x hx
      simp [psiDeriv, hx.le]
    have hd : psiDeriv2 δ t = 0 := by simp [psiDeriv2, hlt1.le]
    rw [hd]; exact (hasDerivAt_const t 0).congr_of_eventuallyEq heq
  · push Not at hlt1
    by_cases heq1 : t = δ
    · rw [heq1]
      have hd : psiDeriv2 δ δ = 0 := by simp [psiDeriv2]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero]
      have hgδ : gMid δ = 0 := by simp [gMid]
      have hhδ : hMid δ = 0 := by simp [hMid]
      have hψδ : psiDeriv δ δ = 0 := by simp [psiDeriv]
      have h_ev : (fun h : ℝ => h⁻¹ • (psiDeriv δ (δ + h) - psiDeriv δ δ)) =ᶠ[𝓝[≠] 0]
          fun h : ℝ => if h ≤ 0 then 0 else h⁻¹ • (gMid (δ + h) - gMid δ) := by
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (-δ : ℝ) < 0 by linarith) hδ)] with h hh
        rw [hψδ, hgδ]
        by_cases hh0 : h ≤ 0
        · simp [hh0, psiDeriv, show δ + h ≤ δ by linarith]
        · push Not at hh0
          simp [show ¬ h ≤ 0 by linarith, psiDeriv, show ¬ δ + h ≤ δ by linarith,
            show δ + h ≤ 2 * δ by linarith [hh.2], gMid]
      have hg0 : Filter.Tendsto (fun h : ℝ => h⁻¹ • (gMid (δ + h) - gMid δ)) (𝓝[≠] 0) (𝓝 0) := by
        have h := (hgMid δ).tendsto_slope_zero
        rwa [hhδ] at h
      refine Filter.Tendsto.congr' h_ev.symm ?_
      rw [Metric.tendsto_nhds] at hg0 ⊢
      intro ε hε
      filter_upwards [hg0 ε hε] with h hh
      split_ifs
      · simpa using hε
      · exact hh
    · have hgt1 : δ < t := lt_of_le_of_ne hlt1 (Ne.symm heq1)
      by_cases hlt2 : t < 2 * δ
      · have heq : psiDeriv δ =ᶠ[𝓝 t] gMid := by
          filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
          simp [psiDeriv, not_le.mpr hx.1, hx.2.le, gMid]
        have hd : psiDeriv2 δ t = hMid t := by
          simp [psiDeriv2, not_le.mpr hgt1, hlt2.le, hMid]
        rw [hd]; exact (hgMid t).congr_of_eventuallyEq heq
      · push Not at hlt2
        by_cases heq2 : t = 2 * δ
        · subst heq2
          have hd : psiDeriv2 δ (2 * δ) = 0 := by
            have h1 : ¬ 2 * δ ≤ δ := by linarith
            simp [psiDeriv2, h1, show (2 * δ - δ) / δ = 1 by field_simp; ring]
          rw [hd, hasDerivAt_iff_tendsto_slope_zero]
          have hg2 : gMid (2 * δ) = 1 := by
            simp [gMid, show (2 * δ - δ) / δ = 1 by field_simp; ring]; norm_num
          have hh2 : hMid (2 * δ) = 0 := by
            simp [hMid, show (2 * δ - δ) / δ = 1 by field_simp; ring]
          have hψ2 : psiDeriv δ (2 * δ) = 1 := by
            have h1 : ¬ 2 * δ ≤ δ := by linarith
            simp [psiDeriv, h1, show (2 * δ - δ) / δ = 1 by field_simp; ring]; norm_num
          have h_ev : (fun h : ℝ => h⁻¹ • (psiDeriv δ (2 * δ + h) - psiDeriv δ (2 * δ))) =ᶠ[𝓝[≠] 0]
              fun h : ℝ => if h ≤ 0 then h⁻¹ • (gMid (2 * δ + h) - gMid (2 * δ)) else 0 := by
            filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (-δ : ℝ) < 0 by linarith) hδ)] with h hh
            rw [hψ2, hg2]
            by_cases hh0 : h ≤ 0
            · simp [hh0, psiDeriv, show ¬ 2 * δ + h ≤ δ by linarith [hh.1],
                show 2 * δ + h ≤ 2 * δ by linarith, gMid]
            · push Not at hh0
              simp [show ¬ h ≤ 0 by linarith, psiDeriv, show ¬ 2 * δ + h ≤ δ by linarith,
                show ¬ 2 * δ + h ≤ 2 * δ by linarith]
          have hg0 : Filter.Tendsto (fun h : ℝ => h⁻¹ • (gMid (2 * δ + h) - gMid (2 * δ)))
              (𝓝[≠] 0) (𝓝 0) := by
            have h := (hgMid (2 * δ)).tendsto_slope_zero
            rwa [hh2] at h
          refine Filter.Tendsto.congr' h_ev.symm ?_
          rw [Metric.tendsto_nhds] at hg0 ⊢
          intro ε hε
          filter_upwards [hg0 ε hε] with h hh
          split_ifs
          · exact hh
          · simpa using hε
        · have hgt2 : 2 * δ < t := lt_of_le_of_ne hlt2 (Ne.symm heq2)
          have heq : psiDeriv δ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [lt_mem_nhds hgt2] with x hx
            simp [psiDeriv, show ¬ x ≤ δ by linarith, not_le.mpr hx]
          have hd : psiDeriv2 δ t = 0 := by
            simp [psiDeriv2, show ¬ t ≤ δ by linarith, not_le.mpr hgt2]
          rw [hd]; exact (hasDerivAt_const t 1).congr_of_eventuallyEq heq

lemma continuous_psiDeriv2 {δ : ℝ} (hδ : 0 < δ) : Continuous (psiDeriv2 δ) := by
  have hδne : δ ≠ 0 := hδ.ne'
  have hmid : Continuous (fun t : ℝ => (6 * ((t - δ) / δ) - 6 * ((t - δ) / δ) ^ 2) / δ) := by
    fun_prop
  have hval : psiDeriv2 δ = fun t =>
      max 0 ((6 * ((t - δ) / δ) - 6 * ((t - δ) / δ) ^ 2) / δ) := by
    ext t
    unfold psiDeriv2
    set u := (t - δ) / δ
    split_ifs with h1 h2
    · have hu : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have hle : (6 * u - 6 * u ^ 2) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) hδ.le
      exact (max_eq_left hle).symm
    · have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ.le
      have hu1 : u ≤ 1 := (div_le_one hδ).mpr (by linarith)
      have hge : 0 ≤ (6 * u - 6 * u ^ 2) / δ :=
        div_nonneg (by nlinarith) hδ.le
      exact (max_eq_right hge).symm
    · have hu : 1 ≤ u := (one_le_div hδ).mpr (by linarith)
      have hle : (6 * u - 6 * u ^ 2) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) hδ.le
      exact (max_eq_left hle).symm
  rw [hval]
  exact continuous_const.max hmid

lemma contDiff_psi {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (psi δ) := by
  have hd1 : deriv (psi δ) = psiDeriv δ := funext fun t => (hasDerivAt_psi hδ t).deriv
  have hd2 : deriv (psiDeriv δ) = psiDeriv2 δ := funext fun t => (hasDerivAt_psiDeriv hδ t).deriv
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_psi hδ t).differentiableAt, fun h => by simp at h, ?_⟩
  rw [hd1, show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_psiDeriv hδ t).differentiableAt, fun h => by simp at h, ?_⟩
  rw [hd2, show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
  exact continuous_psiDeriv2 hδ

/-! ### 2. 1D Wirtinger inequality for `C¹` compactly-supported functions inside a bounded open set -/

/-- 1D Wirtinger inequality on a single open interval `(a, b)` for `f` compactly supported in `(a, b)`. -/
lemma wirtinger_interval {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Ioo a b) :
    ∫ x in a..b, f x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, (deriv f x) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set ω : ℝ := Real.pi / (b - a)
  have hω : 0 < ω := div_pos Real.pi_pos hba
  have h_sin_ne : ∀ x ∈ Set.Ioo a b, Real.sin (ω * (x - a)) ≠ 0 := by
    intro x hx
    refine ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · exact mul_pos hω (sub_pos.mpr hx.1)
    · have h1 : x - a < b - a := sub_lt_sub_right hx.2 a
      calc ω * (x - a) < ω * (b - a) := mul_lt_mul_of_pos_left h1 hω
        _ = Real.pi := div_mul_cancel₀ Real.pi hba.ne'
  -- Define h(x) = f(x)^2 * ω * cos(ω(x-a)) / sin(ω(x-a)) on (a,b) and 0 outside
  let h : ℝ → ℝ := fun x =>
    if x ∈ Set.Ioo a b then f x ^ 2 * (ω * Real.cos (ω * (x - a)) / Real.sin (ω * (x - a))) else 0
  let q : ℝ → ℝ := fun x =>
    if x ∈ Set.Ioo a b then
      deriv f x - ω * (Real.cos (ω * (x - a)) / Real.sin (ω * (x - a))) * f x
    else deriv f x
  have h_out : ∀ x, x ∉ tsupport f → f x = 0 ∧ deriv f x = 0 := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    exact ⟨hev.eq_of_nhds, by simpa using hev.deriv.eq_of_nhds⟩
  have h_hasDeriv : ∀ x ∈ Set.Icc a b,
      HasDerivAt h (deriv f x ^ 2 - ω ^ 2 * f x ^ 2 - q x ^ 2) x := by
    intro x hx
    by_cases hmem : x ∈ tsupport f
    · have hxoo : x ∈ Set.Ioo a b := hsupp hmem
      have hsin : Real.sin (ω * (x - a)) ≠ 0 := h_sin_ne x hxoo
      have h_ev : h =ᶠ[𝓝 x] fun y =>
          f y ^ 2 * (ω * Real.cos (ω * (y - a)) / Real.sin (ω * (y - a))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hxoo] with y hy
        exact if_pos hy
      have hf' : HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt
      have hf2 : HasDerivAt (fun y => f y ^ 2) (2 * f x * deriv f x) x := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using hf'.fun_pow 2
      have hlin : HasDerivAt (fun y => ω * (y - a)) ω x := by
        simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
      have hcos : HasDerivAt (fun y => ω * Real.cos (ω * (y - a)))
          (ω * (-Real.sin (ω * (x - a)) * ω)) x :=
        (hlin.cos).const_mul ω
      have hsin_d : HasDerivAt (fun y => Real.sin (ω * (y - a)))
          (Real.cos (ω * (x - a)) * ω) x := hlin.sin
      have hcot : HasDerivAt (fun y => ω * Real.cos (ω * (y - a)) / Real.sin (ω * (y - a)))
          (((ω * (-Real.sin (ω * (x - a)) * ω)) * Real.sin (ω * (x - a)) -
            (ω * Real.cos (ω * (x - a))) * (Real.cos (ω * (x - a)) * ω)) /
            Real.sin (ω * (x - a)) ^ 2) x :=
        hcos.div hsin_d hsin
      have hprod := hf2.mul hcot
      refine hprod.congr_of_eventuallyEq h_ev |>.congr_deriv ?_
      simp only [q, hxoo, ↓reduceIte]
      have hsc : Real.sin (ω * (x - a)) ^ 2 + Real.cos (ω * (x - a)) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      field_simp [hsin]
      nlinarith [hsc]
    · have h_ev0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hmem
      have h_evh : h =ᶠ[𝓝 x] 0 := by
        filter_upwards [h_ev0] with y hy
        simp [h, hy]
      have ⟨hfx, hdfx⟩ := h_out x hmem
      have hqx : q x = 0 := by simp [q, hfx, hdfx]
      have hval : deriv f x ^ 2 - ω ^ 2 * f x ^ 2 - q x ^ 2 = 0 := by
        simp [hfx, hdfx, hqx]
      rw [hval]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_evh
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hcont_q : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hmem : x ∈ tsupport f
    · have hxoo : x ∈ Set.Ioo a b := hsupp hmem
      have h_ev : q =ᶠ[𝓝 x] fun y =>
          deriv f y - ω * (Real.cos (ω * (y - a)) / Real.sin (ω * (y - a))) * f y := by
        filter_upwards [isOpen_Ioo.mem_nhds hxoo] with y hy
        exact if_pos hy
      refine ContinuousAt.congr ?_ h_ev.symm
      have hsin : Real.sin (ω * (x - a)) ≠ 0 := h_sin_ne x hxoo
      have h1 : ContinuousAt (fun y => Real.cos (ω * (y - a)) / Real.sin (ω * (y - a))) x :=
        ContinuousAt.div (by fun_prop) (by fun_prop) hsin
      exact hcont_df.continuousAt.sub ((continuousAt_const.mul h1).mul hcont_f.continuousAt)
    · have h_ev0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hmem
      have h_evq : q =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [h_ev0, h_ev0.deriv] with y hy hdy
        have hdy' : deriv f y = 0 := by simpa using hdy
        simp [q, hy, hdy']
      exact continuousAt_const.congr h_evq.symm
  have hint_df2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume a b :=
    (hcont_df.pow 2).intervalIntegrable a b
  have hint_f2 : IntervalIntegrable (fun x => ω ^ 2 * f x ^ 2) volume a b :=
    (continuous_const.mul (hcont_f.pow 2)).intervalIntegrable a b
  have hint_q2 : IntervalIntegrable (fun x => q x ^ 2) volume a b :=
    (hcont_q.pow 2).intervalIntegrable a b
  have hint_tot : IntervalIntegrable (fun x => deriv f x ^ 2 - ω ^ 2 * f x ^ 2 - q x ^ 2) volume a b :=
    (hint_df2.sub hint_f2).sub hint_q2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
    rw [Set.uIcc_of_le hab.le] at hx; exact h_hasDeriv x hx) hint_tot
  have hha : h a = 0 := by simp [h]
  have hhb : h b = 0 := by simp [h]
  rw [hha, hhb, sub_self] at hftc
  have hsplit : ∫ x in a..b, (deriv f x ^ 2 - ω ^ 2 * f x ^ 2 - q x ^ 2) =
      (∫ x in a..b, deriv f x ^ 2) - ω ^ 2 * (∫ x in a..b, f x ^ 2) - ∫ x in a..b, q x ^ 2 := by
    rw [intervalIntegral.integral_sub (hint_df2.sub hint_f2) hint_q2,
      intervalIntegral.integral_sub hint_df2 hint_f2, intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have hq_nn : 0 ≤ ∫ x in a..b, q x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg (q x))
  have hineq : ω ^ 2 * ∫ x in a..b, f x ^ 2 ≤ ∫ x in a..b, deriv f x ^ 2 := by linarith
  have hωinv : (ω ^ 2)⁻¹ = ((b - a) / Real.pi) ^ 2 := by
    dsimp [ω]; field_simp
  calc ∫ x in a..b, f x ^ 2
      = (ω ^ 2)⁻¹ * (ω ^ 2 * ∫ x in a..b, f x ^ 2) := by
          field_simp [hω.ne']
    _ ≤ (ω ^ 2)⁻¹ * ∫ x in a..b, deriv f x ^ 2 :=
          mul_le_mul_of_nonneg_left hineq (by positivity)
    _ = ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv f x ^ 2 := by rw [hωinv]

/-- Connected component of a bounded open subset of `ℝ` is an open interval `Set.Ioo a b`. -/
lemma connectedComponentIn_eq_Ioo_of_isOpen_isBounded {U : Set ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {x : ℝ} (hx : x ∈ U) :
    ∃ a b : ℝ, a < b ∧ connectedComponentIn U x = Set.Ioo a b := by
  set C := connectedComponentIn U x
  have hC_sub : C ⊆ U := connectedComponentIn_subset U x
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hC_open : IsOpen C := hU.connectedComponentIn
  have hC_bdd : Bornology.IsBounded C := hUb.subset hC_sub
  have hne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hbelow : BddBelow C := hC_bdd.bddBelow
  have habove : BddAbove C := hC_bdd.bddAbove
  refine ⟨sInf C, sSup C, ?_, ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open x (mem_connectedComponentIn hx)
    have h1 : x - ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    have h2 : x + ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    have hle1 : sInf C ≤ x - ε / 2 := csInf_le hbelow h1
    have hle2 : x + ε / 2 ≤ sSup C := le_csSup habove h2
    linarith
  · apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open y hy
      have h1 : y - ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
      have h2 : y + ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hbelow h1) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup habove h2)⟩
    · intro y hy
      obtain ⟨u, huC, huy⟩ := exists_lt_of_csInf_lt hne hy.1
      obtain ⟨v, hvC, hyv⟩ := exists_lt_of_lt_csSup hne hy.2
      exact hC_conn.isPreconnected.Icc_subset huC hvC ⟨huy.le, hyv.le⟩

/-- 1D Wirtinger inequality on any bounded open set `U ⊆ ℝ` of Lebesgue measure `≤ L`. -/
lemma wirtinger_open {U : Set ℝ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {L : ℝ} (hL : 0 < L) (hvol : volume U ≤ ENNReal.ofReal L)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ U)
    {M : ℝ} (hM : 0 < M) (hU_sub : U ⊆ Set.Ioo (-M) M) :
    ∫ x in (-M : ℝ)..M, f x ^ 2 ≤ (L / Real.pi) ^ 2 * ∫ x in (-M : ℝ)..M, (deriv f x) ^ 2 := by
  classical
  have hK : IsCompact (tsupport f) := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := -M) (b := M)) (isClosed_tsupport f) ?_
    exact hsupp.trans (hU_sub.trans Set.Ioo_subset_Icc_self)
  -- Cover `tsupport f` by finitely many distinct connected components of `U`
  have hcov : tsupport f ⊆ ⋃ x ∈ tsupport f, connectedComponentIn U x :=
    fun x hx => Set.mem_biUnion hx (mem_connectedComponentIn (hsupp hx))
  obtain ⟨Fset, hFsub, hFfin, hFcov⟩ := hK.elim_finite_subcover_image
    (fun x _ => hU.connectedComponentIn) hcov
  let F : Finset ℝ := hFfin.toFinset
  have hF_mem_sub : ∀ x ∈ F, x ∈ tsupport f := fun x hx => hFsub (hFfin.mem_toFinset.mp hx)
  -- Deduplicate components
  let comps : Finset (Set ℝ) := F.image (fun x => connectedComponentIn U x)
  have hcomp_props : ∀ C ∈ comps,
      ∃ a b : ℝ, a < b ∧ C = Set.Ioo a b ∧ b - a ≤ L ∧ C ⊆ U := by
    intro C hC
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hC
    have hxU : x ∈ U := hsupp (hF_mem_sub x hxF)
    obtain ⟨a, b, hab, hCeq⟩ := connectedComponentIn_eq_Ioo_of_isOpen_isBounded hU hUb hxU
    have hCsub : connectedComponentIn U x ⊆ U := connectedComponentIn_subset U x
    have hlen : b - a ≤ L := by
      have hv1 : ENNReal.ofReal (b - a) = volume (Set.Ioo a b) := (Real.volume_Ioo).symm
      have hv2 : volume (Set.Ioo a b) ≤ ENNReal.ofReal L := by
        rw [← hCeq]; exact (measure_mono hCsub).trans hvol
      exact (ENNReal.ofReal_le_ofReal_iff hL.le).mp (hv1.trans_le hv2)
    exact ⟨a, b, hab, hCeq, hlen, hCsub⟩
  have hcomp_disj : Set.PairwiseDisjoint (↑comps : Set (Set ℝ)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨x₁, hx₁F, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨x₂, hx₂F, rfl⟩ := Finset.mem_image.mp hC₂
    exact Set.disjoint_left.mpr fun z hz1 hz2 =>
      hne ((connectedComponentIn_eq (show z ∈ connectedComponentIn U x₁ from hz1)).trans
        (connectedComponentIn_eq (show z ∈ connectedComponentIn U x₂ from hz2)).symm)
  have hcov_comps : tsupport f ⊆ ⋃ C ∈ comps, C := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    exact Set.mem_iUnion₂.mpr ⟨connectedComponentIn U y,
      Finset.mem_image_of_mem _ (hFfin.mem_toFinset.mpr hyF), hxy⟩
  -- For each C ∈ comps, build a localized function `fC` equal to `f` on `C` and `0` outside `C`
  have hstep : ∀ C ∈ comps,
      ∫ x in C, f x ^ 2 ≤ (L / Real.pi) ^ 2 * ∫ x in C, (deriv f x) ^ 2 := by
    intro C hC
    obtain ⟨a, b, hab, hCeq, hlen, hCsub⟩ := hcomp_props C hC
    have hC_open : IsOpen C := by rw [hCeq]; exact isOpen_Ioo
    -- fC agrees with f on C and is 0 outside C
    let fC : ℝ → ℝ := fun x => if x ∈ C then f x else 0
    have hC_cl_inter : tsupport f ∩ C = tsupport f ∩ closure C := by
      apply Set.Subset.antisymm (Set.inter_subset_inter_right _ subset_closure)
      intro x ⟨hxf, hxcl⟩
      refine ⟨hxf, ?_⟩
      have hxU : x ∈ U := hsupp hxf
      have hcc_open : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
      obtain ⟨y, hycc, hyC⟩ := mem_closure_iff.mp hxcl (connectedComponentIn U x)
        hcc_open (mem_connectedComponentIn hxU)
      obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hC
      have hEq : connectedComponentIn U x = connectedComponentIn U z := by
        rw [connectedComponentIn_eq hycc, ← connectedComponentIn_eq hyC]
      rw [← hEq]
      exact mem_connectedComponentIn hxU
    have hfC_contDiff : ContDiff ℝ 1 fC := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxC : x ∈ C
      · have hev : fC =ᶠ[𝓝 x] f := by
          filter_upwards [hC_open.mem_nhds hxC] with y hy; exact if_pos hy
        exact (hf.contDiffAt).congr_of_eventuallyEq hev
      · by_cases hxf : x ∈ tsupport f
        · have hx_not_cl : x ∉ closure C := by
            intro hxcl
            have hmem : x ∈ tsupport f ∩ closure C := ⟨hxf, hxcl⟩
            rw [← hC_cl_inter] at hmem
            exact hxC hmem.2
          have hev : fC =ᶠ[𝓝 x] 0 := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_not_cl] with y hy
            exact if_neg (fun h => hy (subset_closure h))
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hev0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxf
          have hev : fC =ᶠ[𝓝 x] 0 := by
            filter_upwards [hev0] with y hy; simp [fC, hy]
          exact contDiffAt_const.congr_of_eventuallyEq hev
    have htsupp_fC : tsupport fC ⊆ Set.Ioo a b := by
      rw [← hCeq]
      have hsub : Function.support fC ⊆ tsupport f ∩ closure C := by
        intro x hx
        simp only [Function.mem_support, fC] at hx
        by_cases hxC : x ∈ C
        · rw [if_pos hxC] at hx
          exact ⟨subset_tsupport f hx, subset_closure hxC⟩
        · rw [if_neg hxC] at hx
          exact (hx rfl).elim
      have hcl_closed : IsClosed (tsupport f ∩ closure C) :=
        (isClosed_tsupport f).inter isClosed_closure
      calc tsupport fC = closure (Function.support fC) := rfl
        _ ⊆ tsupport f ∩ closure C := closure_minimal hsub hcl_closed
        _ = tsupport f ∩ C := hC_cl_inter.symm
        _ ⊆ C := Set.inter_subset_right
    have hderiv_eq : ∀ x ∈ C, deriv fC x = deriv f x := by
      intro x hxC
      have hev : fC =ᶠ[𝓝 x] f := by
        filter_upwards [hC_open.mem_nhds hxC] with y hy; exact if_pos hy
      exact hev.deriv.eq_of_nhds
    have hw := wirtinger_interval hab hfC_contDiff htsupp_fC
    have h_int_eq1 : ∫ x in C, f x ^ 2 = ∫ x in a..b, fC x ^ 2 := by
      rw [hCeq, intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
      have hxC : x ∈ C := hCeq ▸ hx
      simp [fC, hxC]
    have h_int_eq2 : ∫ x in C, (deriv f x) ^ 2 = ∫ x in a..b, (deriv fC x) ^ 2 := by
      rw [hCeq, intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
      have hxC : x ∈ C := hCeq ▸ hx
      rw [hderiv_eq x hxC]
    rw [h_int_eq1, h_int_eq2]
    have hsq_le : ((b - a) / Real.pi) ^ 2 ≤ (L / Real.pi) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right hlen Real.pi_pos.le
    have hnn : 0 ≤ ∫ x in a..b, (deriv fC x) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg _)
    exact hw.trans (mul_le_mul_of_nonneg_right hsq_le hnn)
  -- Convert interval integrals on [-M, M] to sums over C ∈ comps
  have hU_in_Ioc : ⋃ C ∈ comps, C ⊆ Set.Ioc (-M) M := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨_, _, _, _, _, hCsub⟩ := hcomp_props C hC
    exact Set.Ioo_subset_Ioc_self (hU_sub (hCsub hxC))
  have hcont_f2 : Continuous (fun x => f x ^ 2) := hf.continuous.pow 2
  have hcont_df2 : Continuous (fun x => deriv f x ^ 2) := (hf.continuous_deriv (by norm_num)).pow 2
  have hint_f2 : IntegrableOn (fun x => f x ^ 2) (Set.Ioc (-M) M) volume :=
    hcont_f2.integrableOn_Ioc
  have hint_df2 : IntegrableOn (fun x => deriv f x ^ 2) (Set.Ioc (-M) M) volume :=
    hcont_df2.integrableOn_Ioc
  have hf_zero_outside : ∀ x ∈ Set.Ioc (-M) M, x ∉ ⋃ C ∈ comps, C → f x ^ 2 = 0 := by
    intro x _ hx
    have hxf : x ∉ tsupport f := fun h => hx (hcov_comps h)
    have : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxf).eq_of_nhds
    simp [this]
  have hLHS : ∫ x in (-M : ℝ)..M, f x ^ 2 = ∑ C ∈ comps, ∫ x in C, f x ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hmU : MeasurableSet (⋃ C ∈ comps, C) :=
      Finset.measurableSet_biUnion comps fun C hC => by
        obtain ⟨a, b, _, hCeq, _, _⟩ := hcomp_props C hC
        rw [hCeq]; exact measurableSet_Ioo
    have h1 : ∫ x in Set.Ioc (-M) M, f x ^ 2 = ∫ x in ⋃ C ∈ comps, C, f x ^ 2 := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := fun x => f x ^ 2)
        measurableSet_Ioc.nullMeasurableSet hU_in_Ioc ?_
      filter_upwards with x hx
      exact hf_zero_outside x hx.1 hx.2
    rw [h1]
    have hbi := integral_biUnion_finset comps (s := id) (fun C hC => by
      obtain ⟨a, b, _, hCeq, _, _⟩ := hcomp_props C hC
      rw [id, hCeq]; exact measurableSet_Ioo) hcomp_disj (fun C hC =>
      hint_f2.mono_set (fun x hx => hU_in_Ioc (Set.mem_biUnion hC hx)))
    simpa using hbi
  have hRHS_ge : ∑ C ∈ comps, ∫ x in C, (deriv f x) ^ 2 ≤ ∫ x in (-M : ℝ)..M, (deriv f x) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hbi := integral_biUnion_finset comps (s := id) (fun C hC => by
      obtain ⟨a, b, _, hCeq, _, _⟩ := hcomp_props C hC
      rw [id, hCeq]; exact measurableSet_Ioo) hcomp_disj (fun C hC =>
      hint_df2.mono_set (fun x hx => hU_in_Ioc (Set.mem_biUnion hC hx)))
    have hbi' : ∑ C ∈ comps, ∫ x in C, (deriv f x) ^ 2 = ∫ x in ⋃ C ∈ comps, C, (deriv f x) ^ 2 := by
      simpa using hbi.symm
    rw [hbi']
    exact setIntegral_mono_set hint_df2
      (Filter.Eventually.of_forall fun x => sq_nonneg (deriv f x))
      (Filter.Eventually.of_forall hU_in_Ioc)
  calc ∫ x in (-M : ℝ)..M, f x ^ 2
      = ∑ C ∈ comps, ∫ x in C, f x ^ 2 := hLHS
    _ ≤ ∑ C ∈ comps, ((L / Real.pi) ^ 2 * ∫ x in C, (deriv f x) ^ 2) :=
        Finset.sum_le_sum fun C hC => hstep C hC
    _ = (L / Real.pi) ^ 2 * ∑ C ∈ comps, ∫ x in C, (deriv f x) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (L / Real.pi) ^ 2 * ∫ x in (-M : ℝ)..M, (deriv f x) ^ 2 :=
        mul_le_mul_of_nonneg_left hRHS_ge (by positivity)

/-! ### 3. 2D Carleman energy decay + Caccioppoli + Subharmonic Mean Value -/

/-- Partial derivatives in `x` and `y` for `g : ℝ × ℝ → ℝ`. -/
def dx (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun u => g (u, y)) x
def dy (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun v => g (x, v)) y
def dxx (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun u => dx g u y) x
def dyy (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun v => dy g x v) y
def lap (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := dxx g x y + dyy g x y

/-- Smooth `C²` horizontal cutoff `χ(x)`: `1` on `(-∞, a]`, `0` on `[a + 1, ∞)`, `|χ'| ≤ 2`. -/
def hcut (a x : ℝ) : ℝ :=
  if x ≤ a then 1
  else if x ≤ a + 1 then 1 - (3 * (x - a) ^ 2 - 2 * (x - a) ^ 3)
  else 0

def hcutDeriv (a x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x ≤ a + 1 then -(6 * (x - a) - 6 * (x - a) ^ 2)
  else 0

lemma hcut_eq_one_of_le {a x : ℝ} (h : x ≤ a) : hcut a x = 1 := by simp [hcut, h]
lemma hcut_eq_zero_of_ge {a x : ℝ} (h : a + 1 ≤ x) : hcut a x = 0 := by
  unfold hcut
  split_ifs with h1 h2
  · linarith
  · have : x = a + 1 := by linarith
    subst this; ring
  · rfl

lemma hcut_nonneg (a x : ℝ) : 0 ≤ hcut a x := by
  unfold hcut
  split_ifs with h1 h2
  · norm_num
  · set u := x - a
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have : 1 - (3 * u ^ 2 - 2 * u ^ 3) = (1 - u) ^ 2 * (1 + 2 * u) := by ring
    rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
  · exact le_rfl

lemma hcut_le_one (a x : ℝ) : hcut a x ≤ 1 := by
  unfold hcut
  split_ifs with h1 h2
  · exact le_rfl
  · set u := x - a
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have : 3 * u ^ 2 - 2 * u ^ 3 = u ^ 2 * (3 - 2 * u) := by ring
    have hnn : 0 ≤ u ^ 2 * (3 - 2 * u) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · norm_num

lemma abs_hcutDeriv_le_two (a x : ℝ) : |hcutDeriv a x| ≤ 2 := by
  unfold hcutDeriv
  split_ifs with h1 h2
  · norm_num
  · set u := x - a
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have h0 : 0 ≤ 6 * u - 6 * u ^ 2 := by nlinarith
    have h2' : 6 * u - 6 * u ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    rw [abs_neg, abs_of_nonneg h0]
    exact h2'
  · norm_num

lemma hasDerivAt_hcut (a x : ℝ) : HasDerivAt (hcut a) (hcutDeriv a x) x := by
  have heq : hcut a = fun t => 1 - psiDeriv 1 (t - a + 1) := by
    ext t
    unfold hcut psiDeriv
    have h1 : t - a + 1 ≤ 1 ↔ t ≤ a := by constructor <;> intro h <;> linarith
    have h2 : t - a + 1 ≤ 2 * 1 ↔ t ≤ a + 1 := by constructor <;> intro h <;> linarith
    simp only [h1, h2]
    split_ifs <;> ring_nf
  have hdeq : hcutDeriv a x = -psiDeriv2 1 (x - a + 1) := by
    unfold hcutDeriv psiDeriv2
    have h1 : x - a + 1 ≤ 1 ↔ x ≤ a := by constructor <;> intro h <;> linarith
    have h2 : x - a + 1 ≤ 2 * 1 ↔ x ≤ a + 1 := by constructor <;> intro h <;> linarith
    simp only [h1, h2]
    split_ifs <;> ring_nf
  rw [heq, hdeq]
  have hlin : HasDerivAt (fun t : ℝ => t - a + 1) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const a).add_const 1
  have hcomp := (hasDerivAt_psiDeriv one_pos (x - a + 1)).comp x hlin
  have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub hcomp
  simpa [Function.comp_def] using hsub

lemma continuous_hcutDeriv (a : ℝ) : Continuous (hcutDeriv a) := by
  have heq : hcutDeriv a = fun x => -psiDeriv2 1 (x - a + 1) := by
    ext x
    unfold hcutDeriv psiDeriv2
    have h1 : x - a + 1 ≤ 1 ↔ x ≤ a := by constructor <;> intro h <;> linarith
    have h2 : x - a + 1 ≤ 2 * 1 ↔ x ≤ a + 1 := by constructor <;> intro h <;> linarith
    simp only [h1, h2]
    split_ifs <;> ring_nf
  rw [heq]
  exact ((continuous_psiDeriv2 one_pos).comp (by fun_prop)).neg

/-- Helper: coordinate derivatives of a `C²` function `g : ℝ × ℝ → ℝ` are continuous and match `fderiv`. -/
lemma contDiff_slice_x {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (y : ℝ) :
    ContDiff ℝ 2 (fun x => g (x, y)) :=
  hg.comp (contDiff_id.prodMk contDiff_const)

lemma contDiff_slice_y {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    ContDiff ℝ 2 (fun y => g (x, y)) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

lemma dx_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x y : ℝ) :
    dx g x y = fderiv ℝ g (x, y) (1, 0) := by
  have h1 : HasFDerivAt g (fderiv ℝ g (x, y)) (x, y) :=
    (hg.differentiable (by norm_num) (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun u : ℝ => (u, y)) (1, 0) x := by
    simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (h1.comp_hasDerivAt x h2).deriv

lemma dy_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x y : ℝ) :
    dy g x y = fderiv ℝ g (x, y) (0, 1) := by
  have h1 : HasFDerivAt g (fderiv ℝ g (x, y)) (x, y) :=
    (hg.differentiable (by norm_num) (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun v : ℝ => (x, v)) (0, 1) y := by
    simpa using (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (h1.comp_hasDerivAt y h2).deriv

lemma contDiff_dx {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => dx g p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => dx g p.1 p.2) = fun p => fderiv ℝ g p (1, 0) := by
    ext ⟨x, y⟩; exact dx_eq_fderiv hg x y
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff).comp (hg.fderiv_right (by norm_num))

lemma contDiff_dy {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => dy g p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => dy g p.1 p.2) = fun p => fderiv ℝ g p (0, 1) := by
    ext ⟨x, y⟩; exact dy_eq_fderiv hg x y
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff).comp (hg.fderiv_right (by norm_num))

lemma continuous_dxx {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (fun p : ℝ × ℝ => dxx g p.1 p.2) := by
  have hdx := contDiff_dx hg
  have heq : (fun p : ℝ × ℝ => dxx g p.1 p.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ => dx g q.1 q.2) p (1, 0) := by
    ext ⟨x, y⟩
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => dx g q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => dx g q.1 q.2) (x, y)) (x, y) :=
      (hdx.differentiable (by norm_num) (x, y)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (u, y)) (1, 0) x := by
      simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (h1.comp_hasDerivAt x h2).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
    (hdx.continuous_fderiv (by norm_num))

lemma continuous_dyy {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (fun p : ℝ × ℝ => dyy g p.1 p.2) := by
  have hdy := contDiff_dy hg
  have heq : (fun p : ℝ × ℝ => dyy g p.1 p.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ => dy g q.1 q.2) p (0, 1) := by
    ext ⟨x, y⟩
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => dy g q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => dy g q.1 q.2) (x, y)) (x, y) :=
      (hdy.differentiable (by norm_num) (x, y)).hasFDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (x, v)) (0, 1) y := by
      simpa using (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (h1.comp_hasDerivAt y h2).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp
    (hdy.continuous_fderiv (by norm_num))

lemma intervalIntegral_swap_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f (x, y) = ∫ y in c..d, ∫ x in a..b, f (x, y) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable f ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private def polarGθ (g : ℝ × ℝ → ℝ) (x₀ y₀ ρ θ : ℝ) : ℝ :=
  -dx g (x₀ + ρ * Real.cos θ) (y₀ + ρ * Real.sin θ) * (ρ * Real.sin θ) +
   dy g (x₀ + ρ * Real.cos θ) (y₀ + ρ * Real.sin θ) * (ρ * Real.cos θ)

private def polarGθ' (g : ℝ × ℝ → ℝ) (x₀ y₀ ρ θ : ℝ) : ℝ :=
  (-fderiv ℝ (fun q : ℝ × ℝ => dx g q.1 q.2) (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ)
      (-ρ * Real.sin θ, ρ * Real.cos θ)) * (ρ * Real.sin θ) +
    (-dx g (x₀ + ρ * Real.cos θ) (y₀ + ρ * Real.sin θ)) * (ρ * Real.cos θ) +
  (fderiv ℝ (fun q : ℝ × ℝ => dy g q.1 q.2) (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ)
      (-ρ * Real.sin θ, ρ * Real.cos θ) * (ρ * Real.cos θ) +
    dy g (x₀ + ρ * Real.cos θ) (y₀ + ρ * Real.sin θ) * (ρ * -Real.sin θ))

set_option maxHeartbeats 800000 in
/-- Subharmonic mean value inequality on a closed disk `ball (x₀, y₀) r`:
for `C²` subharmonic `g` (`lap g ≥ 0`), `g (x₀, y₀) ≤ (1 / (π r²)) ∬_{ball} g`. -/
lemma subharmonic_mean_value_disk {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {x₀ y₀ r : ℝ} (hr : 0 < r)
    (hsub : ∀ x y, (x - x₀) ^ 2 + (y - y₀) ^ 2 ≤ r ^ 2 → 0 ≤ lap g x y)
    (hnn : ∀ x y, 0 ≤ g (x, y)) :
    g (x₀, y₀) ≤ (4 / (Real.pi * r ^ 2)) *
      ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y) := by
  -- Define polar circle average A(ρ) = (1 / (2π)) ∫_0^{2π} g(x₀ + ρ cos θ, y₀ + ρ sin θ) dθ
  let G : ℝ → ℝ → ℝ := fun ρ θ => g (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ)
  let A : ℝ → ℝ := fun ρ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G ρ θ
  let Gr : ℝ → ℝ → ℝ := fun ρ θ =>
    dx g (x₀ + ρ * Real.cos θ) (y₀ + ρ * Real.sin θ) * Real.cos θ +
    dy g (x₀ + ρ * Real.cos θ) (y₀ + ρ * Real.sin θ) * Real.sin θ
  let B : ℝ → ℝ := fun ρ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Gr ρ θ
  have hG_deriv_ρ : ∀ ρ θ, HasDerivAt (fun s => G s θ) (Gr ρ θ) ρ := by
    intro ρ θ
    have h1 : HasFDerivAt g (fderiv ℝ g (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ))
        (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ) :=
      (hg.differentiable (by norm_num) _).hasFDerivAt
    have h2 : HasDerivAt (fun s => (x₀ + s * Real.cos θ, y₀ + s * Real.sin θ))
        (Real.cos θ, Real.sin θ) ρ := by
      have ha : HasDerivAt (fun s => x₀ + s * Real.cos θ) (Real.cos θ) ρ := by
        simpa using ((hasDerivAt_id ρ).mul_const (Real.cos θ)).const_add x₀
      have hb : HasDerivAt (fun s => y₀ + s * Real.sin θ) (Real.sin θ) ρ := by
        simpa using ((hasDerivAt_id ρ).mul_const (Real.sin θ)).const_add y₀
      exact ha.prodMk hb
    have hcomp := h1.comp_hasDerivAt ρ h2
    refine hcomp.congr_deriv ?_
    have hlin : fderiv ℝ g (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ) (Real.cos θ, Real.sin θ) =
        Real.cos θ * fderiv ℝ g (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ) (1, 0) +
        Real.sin θ * fderiv ℝ g (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ) (0, 1) := by
      have hvec : (Real.cos θ, Real.sin θ) =
          Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin, ← dx_eq_fderiv hg, ← dy_eq_fderiv hg]
    dsimp [Gr]; ring
  -- Derivative of ρ * Gr ρ θ w.r.t. ρ plus (1/ρ) ∂_{θθ} G = ρ * lap g
  let Gθ : ℝ → ℝ → ℝ := polarGθ g x₀ y₀
  let Gθ' : ℝ → ℝ → ℝ := polarGθ' g x₀ y₀
  have hGθ_hasDeriv : ∀ ρ θ, HasDerivAt (fun φ => Gθ ρ φ) (Gθ' ρ θ) θ := by
    intro ρ θ
    have hγθ : HasDerivAt (fun φ => (x₀ + ρ * Real.cos φ, y₀ + ρ * Real.sin φ))
        (-ρ * Real.sin θ, ρ * Real.cos θ) θ := by
      have ha : HasDerivAt (fun φ => x₀ + ρ * Real.cos φ) (ρ * -Real.sin θ) θ :=
        ((Real.hasDerivAt_cos θ).const_mul ρ).const_add x₀
      have hb : HasDerivAt (fun φ => y₀ + ρ * Real.sin φ) (ρ * Real.cos θ) θ :=
        ((Real.hasDerivAt_sin θ).const_mul ρ).const_add y₀
      exact (ha.prodMk hb).congr_deriv (by ext <;> simp)
    have hd_dx := (((contDiff_dx hg).differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt θ hγθ
    have hd_dy := (((contDiff_dy hg).differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt θ hγθ
    have hd_rsin : HasDerivAt (fun φ => ρ * Real.sin φ) (ρ * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul ρ
    have hd_rcos : HasDerivAt (fun φ => ρ * Real.cos φ) (ρ * -Real.sin θ) θ :=
      (Real.hasDerivAt_cos θ).const_mul ρ
    simpa [Gθ, Gθ', polarGθ, polarGθ'] using (hd_dx.fun_neg.fun_mul hd_rsin).fun_add (hd_dy.fun_mul hd_rcos)
  have hGθ'_cont : Continuous (fun p : ℝ × ℝ => polarGθ' g x₀ y₀ p.1 p.2) := by
    have hmap : Continuous (fun p : ℝ × ℝ => (x₀ + p.1 * Real.cos p.2, y₀ + p.1 * Real.sin p.2)) := by
      fun_prop
    have hc_dx := ((contDiff_dx hg).continuous).comp hmap
    have hc_dy := ((contDiff_dy hg).continuous).comp hmap
    have hv : Continuous (fun p : ℝ × ℝ => (-p.1 * Real.sin p.2, p.1 * Real.cos p.2)) := by
      fun_prop
    have hc_fdx := (((contDiff_dx hg).continuous_fderiv (by norm_num)).comp hmap).clm_apply hv
    have hc_fdy := (((contDiff_dy hg).continuous_fderiv (by norm_num)).comp hmap).clm_apply hv
    unfold polarGθ'
    fun_prop
  have hpolar_id : ∀ ρ θ, HasDerivAt (fun s => s * Gr s θ)
      (ρ * lap g (x₀ + ρ * Real.cos θ) (y₀ + ρ * Real.sin θ) - Gθ' ρ θ / ρ) ρ ∨ ρ = 0 := by
    intro ρ θ
    by_cases hρ : ρ = 0
    · exact Or.inr hρ
    · left
      -- Compute mixed coordinate derivatives directly via symmetric second fderiv!
      set p : ℝ × ℝ := (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ)
      set u : ℝ × ℝ := (Real.cos θ, Real.sin θ)
      set v : ℝ × ℝ := (-Real.sin θ, Real.cos θ)
      have hdx_c := contDiff_dx hg
      have hdy_c := contDiff_dy hg
      have hγρ : HasDerivAt (fun s => (x₀ + s * Real.cos θ, y₀ + s * Real.sin θ)) u ρ := by
        exact (((hasDerivAt_id ρ).mul_const _).const_add x₀).prodMk
          (((hasDerivAt_id ρ).mul_const _).const_add y₀) |>.congr_deriv (by ext <;> simp [u])
      -- First derivative of Gr(s, θ) in s
      have hd_dx_s := ((hdx_c.differentiable (by norm_num) p).hasFDerivAt).comp_hasDerivAt ρ hγρ
      have hd_dy_s := ((hdy_c.differentiable (by norm_num) p).hasFDerivAt).comp_hasDerivAt ρ hγρ
      have hd_Gr : HasDerivAt (fun s => Gr s θ)
          (fderiv ℝ (fun q : ℝ × ℝ => dx g q.1 q.2) p u * Real.cos θ +
           fderiv ℝ (fun q : ℝ × ℝ => dy g q.1 q.2) p u * Real.sin θ) ρ :=
        (hd_dx_s.mul_const (Real.cos θ)).fun_add (hd_dy_s.mul_const (Real.sin θ))
      have hd_sGr := (hasDerivAt_id ρ).fun_mul hd_Gr
      -- Express fderivs in standard basis e1 = (1,0), e2 = (0,1)
      let e1 : ℝ × ℝ := (1, 0)
      let e2 : ℝ × ℝ := (0, 1)
      set Lx := fderiv ℝ (fun q : ℝ × ℝ => dx g q.1 q.2) p
      set Ly := fderiv ℝ (fun q : ℝ × ℝ => dy g q.1 q.2) p
      have hLx_e1 : Lx e1 = dxx g p.1 p.2 := by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ => dx g q.1 q.2) Lx p :=
          (hdx_c.differentiable (by norm_num) p).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (t, p.2)) e1 p.1 := by
          simpa [e1] using (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact (h1.comp_hasDerivAt p.1 h2).deriv.symm
      have hLy_e2 : Ly e2 = dyy g p.1 p.2 := by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ => dy g q.1 q.2) Ly p :=
          (hdy_c.differentiable (by norm_num) p).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (p.1, t)) e2 p.2 := by
          simpa [e2] using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact (h1.comp_hasDerivAt p.2 h2).deriv.symm
      -- Symmetry of mixed coordinate derivatives: Lx e2 = Ly e1
      have hmix : Lx e2 = Ly e1 := by
        have hsym := hg.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := p)
        have hLx_eq : ∀ w : ℝ × ℝ, Lx w = fderiv ℝ (fderiv ℝ g) p w e1 := by
          intro w
          have hcomp : (fun q : ℝ × ℝ => dx g q.1 q.2) =
              (ContinuousLinearMap.apply ℝ ℝ e1) ∘ (fderiv ℝ g) := by
            ext ⟨a, b⟩; exact dx_eq_fderiv hg a b
          have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
            ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p).hasFDerivAt
          have h2 := ((ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt).comp p h1
          rw [← hcomp] at h2
          have := congrArg (fun L => L w) h2.fderiv
          simpa [Lx] using this
        have hLy_eq : ∀ w : ℝ × ℝ, Ly w = fderiv ℝ (fderiv ℝ g) p w e2 := by
          intro w
          have hcomp : (fun q : ℝ × ℝ => dy g q.1 q.2) =
              (ContinuousLinearMap.apply ℝ ℝ e2) ∘ (fderiv ℝ g) := by
            ext ⟨a, b⟩; exact dy_eq_fderiv hg a b
          have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
            ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p).hasFDerivAt
          have h2 := ((ContinuousLinearMap.apply ℝ ℝ e2).hasFDerivAt).comp p h1
          rw [← hcomp] at h2
          have := congrArg (fun L => L w) h2.fderiv
          simpa [Ly] using this
        rw [hLx_eq e2, hLy_eq e1]
        exact hsym e2 e1
      have hu_eq : u = Real.cos θ • e1 + Real.sin θ • e2 := by ext <;> simp [u, e1, e2]
      have hv_eq : (-ρ * Real.sin θ, ρ * Real.cos θ) = (-ρ * Real.sin θ) • e1 + (ρ * Real.cos θ) • e2 := by
        ext <;> simp [e1, e2]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      refine hd_sGr.congr_deriv ?_
      dsimp [Gθ', polarGθ']
      change 1 * Gr ρ θ + ρ * (Lx u * Real.cos θ + Ly u * Real.sin θ) =
        ρ * (dxx g p.1 p.2 + dyy g p.1 p.2) -
          ((-Lx (-ρ * Real.sin θ, ρ * Real.cos θ) * (ρ * Real.sin θ) + -dx g p.1 p.2 * (ρ * Real.cos θ) +
            (Ly (-ρ * Real.sin θ, ρ * Real.cos θ) * (ρ * Real.cos θ) + dy g p.1 p.2 * (ρ * -Real.sin θ)))) / ρ
      rw [hu_eq, hv_eq, map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hLx_e1, hLy_e2, hmix]
      dsimp [Gr, p]
      set s := Real.sin θ
      set c := Real.cos θ
      set A1 := dx g (x₀ + ρ * c) (y₀ + ρ * s)
      set A2 := dy g (x₀ + ρ * c) (y₀ + ρ * s)
      set B1 := dxx g (x₀ + ρ * c) (y₀ + ρ * s)
      set B2 := dyy g (x₀ + ρ * c) (y₀ + ρ * s)
      set B12 := Ly e1
      field_simp [hρ]
      have hcs : c ^ 2 + s ^ 2 = 1 := by linarith [hsc]
      linear_combination ρ * (B1 + B2) * hcs
  -- Now prove A(ρ) is nondecreasing on [0, r]: first prove B(ρ) ≥ 0 for all ρ ∈ (0, r]
  have hB_nonneg : ∀ ρ ∈ Set.Ioo (0 : ℝ) r, 0 ≤ B ρ := by
    intro ρ hρ
    -- Prove t ↦ t * B t has derivative ≥ 0 on (0, r)
    have h_deriv_tB : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        HasDerivAt (fun s => s * B s)
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            t * lap g (x₀ + t * Real.cos θ) (y₀ + t * Real.sin θ)) t := by
      intro t ht
      have htne : t ≠ 0 := ht.1.ne'
      have h_inner : HasDerivAt (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), s * Gr s θ)
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (t * lap g (x₀ + t * Real.cos θ) (y₀ + t * Real.sin θ) - Gθ' t θ / t)) t := by
        -- Leibniz rule on compact interval [0, 2π]
        have hF_deriv : ∀ s ∈ Metric.ball t (t / 2), ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun u => u * Gr u θ)
              (s * lap g (x₀ + s * Real.cos θ) (y₀ + s * Real.sin θ) - Gθ' s θ / s) s := by
          intro s hs θ _
          have hs_pos : 0 < s := by
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have := (abs_lt.mp hs).1
            linarith [ht.1]
          exact (hpolar_id s θ).resolve_right hs_pos.ne'
        set δs : ℝ := t / 2
        have hδs : 0 < δs := half_pos ht.1
        set F' : ℝ → ℝ → ℝ := fun s θ =>
          s * lap g (x₀ + s * Real.cos θ) (y₀ + s * Real.sin θ) - Gθ' s θ / s
        have hcont_d : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2)
            (Set.Icc (t - δs) (t + δs) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
          have hmap : Continuous (fun p : ℝ × ℝ => (x₀ + p.1 * Real.cos p.2, y₀ + p.1 * Real.sin p.2)) := by
            fun_prop
          have hc_lap : Continuous (fun p : ℝ × ℝ => lap g (x₀ + p.1 * Real.cos p.2) (y₀ + p.1 * Real.sin p.2)) :=
            ((continuous_dxx hg).comp hmap).add ((continuous_dyy hg).comp hmap)
          exact (continuous_fst.mul hc_lap).continuousOn.sub
            (hGθ'_cont.continuousOn.div continuous_fst.continuousOn (fun p hp => ne_of_gt (by
              have hp1 : t - t / 2 ≤ p.1 := hp.1.1
              linarith [ht.1])))
        obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_d
        have hcont_F'_t : Continuous (fun θ => F' t θ) := by
          have hmap : Continuous (fun θ => (x₀ + t * Real.cos θ, y₀ + t * Real.sin θ)) := by fun_prop
          have hc_lap : Continuous (fun θ => lap g (x₀ + t * Real.cos θ) (y₀ + t * Real.sin θ)) :=
            ((continuous_dxx hg).comp hmap).add ((continuous_dyy hg).comp hmap)
          exact (continuous_const.mul hc_lap).sub
            ((hGθ'_cont.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop)).div_const t)
        have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
          (F := fun s θ => s * Gr s θ)
          (F' := F')
          (bound := fun _ => K)
          (Metric.ball_mem_nhds t hδs)
          (Filter.Eventually.of_forall fun s => by
            have hmap : Continuous (fun θ => (x₀ + s * Real.cos θ, y₀ + s * Real.sin θ)) := by fun_prop
            have h1 := ((contDiff_dx hg).continuous).comp hmap
            have h2 := ((contDiff_dy hg).continuous).comp hmap
            have hcont_s : Continuous (fun θ => s * Gr s θ) :=
              continuous_const.mul ((h1.mul Real.continuous_cos).add (h2.mul Real.continuous_sin))
            exact hcont_s.aestronglyMeasurable)
          (by
            have hmap : Continuous (fun θ => (x₀ + t * Real.cos θ, y₀ + t * Real.sin θ)) := by fun_prop
            have h1 := ((contDiff_dx hg).continuous).comp hmap
            have h2 := ((contDiff_dy hg).continuous).comp hmap
            have hcont_t : Continuous (fun θ => t * Gr t θ) :=
              continuous_const.mul ((h1.mul Real.continuous_cos).add (h2.mul Real.continuous_sin))
            exact hcont_t.intervalIntegrable _ _)
          hcont_F'_t.aestronglyMeasurable
          (Filter.Eventually.of_forall fun θ hθ s hs => by
            rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
            rw [Metric.mem_ball, Real.dist_eq] at hs
            exact hK (s, θ) ⟨⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩,
              Set.Ioc_subset_Icc_self hθ⟩)
          intervalIntegrable_const
          (Filter.Eventually.of_forall fun θ hθ s hs => hF_deriv s hs θ (Set.uIoc_subset_uIcc hθ))
        exact hleib.2
      -- Periodicity kills ∫_0^{2π} (Gθ' t θ / t) dθ = (Gθ t (2π) - Gθ t 0) / t = 0
      have hGθ'_t_cont : Continuous (fun θ => Gθ' t θ) :=
        hGθ'_cont.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop)
      have hper : ∫ θ in (0 : ℝ)..(2 * Real.pi), Gθ' t θ / t = 0 := by
        rw [intervalIntegral.integral_div]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
          (fun θ _ => hGθ_hasDeriv t θ) (hGθ'_t_cont.intervalIntegrable 0 (2 * Real.pi))
        rw [hftc]
        have h2pi : Gθ t (2 * Real.pi) = Gθ t 0 := by
          simp [Gθ, polarGθ, Real.cos_two_pi, Real.sin_two_pi]
        rw [h2pi, sub_self, zero_div]
      have h_eq_tB : (fun s => s * B s) = fun s => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), s * Gr s θ := by
        ext s
        dsimp [B]
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [h_eq_tB]
      refine (h_inner.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
      congr 1
      have hcont_lap : Continuous (fun θ => t * lap g (x₀ + t * Real.cos θ) (y₀ + t * Real.sin θ)) := by
        have hmap : Continuous (fun θ => (x₀ + t * Real.cos θ, y₀ + t * Real.sin θ)) := by fun_prop
        have h1 := (continuous_dxx hg).comp hmap
        have h2 := (continuous_dyy hg).comp hmap
        dsimp [lap]; fun_prop
      have hcont_per : Continuous (fun θ => Gθ' t θ / t) := hGθ'_t_cont.div_const t
      rw [intervalIntegral.integral_sub (hcont_lap.intervalIntegrable _ _) (hcont_per.intervalIntegrable _ _),
        hper, sub_zero]
    -- Show t * B t is monotone on [0, ρ] and equals 0 at t = 0
    have hcont_tB : ContinuousOn (fun s => s * B s) (Set.Icc 0 ρ) := by
      have hcont_B : Continuous B := by
        have hcont_Gr : Continuous (fun p : ℝ × ℝ => Gr p.1 p.2) := by
          have hmap : Continuous (fun p : ℝ × ℝ => (x₀ + p.1 * Real.cos p.2, y₀ + p.1 * Real.sin p.2)) := by fun_prop
          have h1 := ((contDiff_dx hg).continuous).comp hmap
          have h2 := ((contDiff_dy hg).continuous).comp hmap
          dsimp [Gr]; fun_prop
        exact continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_Gr _ _)
      exact (continuous_id.mul hcont_B).continuousOn
    have hmono : MonotoneOn (fun s => s * B s) (Set.Icc 0 ρ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ) hcont_tB ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (h_deriv_tB t ⟨ht.1, ht.2.trans hρ.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(h_deriv_tB t ⟨ht.1, ht.2.trans hρ.2⟩).deriv]
        refine mul_nonneg (by positivity) ?_
        refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
        refine mul_nonneg ht.1.le (hsub _ _ ?_)
        have : (x₀ + t * Real.cos θ - x₀) ^ 2 + (y₀ + t * Real.sin θ - y₀) ^ 2 = t ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [this]
        exact pow_le_pow_left₀ ht.1.le (ht.2.trans hρ.2).le 2
    have h0le : 0 * B 0 ≤ ρ * B ρ := hmono ⟨le_rfl, hρ.1.le⟩ ⟨hρ.1.le, le_rfl⟩ hρ.1.le
    rw [zero_mul] at h0le
    exact nonneg_of_mul_nonneg_right h0le hρ.1
  -- Show A'(ρ) = B(ρ) for all ρ ∈ (0, r), hence A(ρ) ≥ A(0) = g(x₀, y₀)
  have hA_deriv : ∀ ρ, HasDerivAt A (B ρ) ρ := by
    intro ρ
    have hcont_Gr : Continuous (fun p : ℝ × ℝ => Gr p.1 p.2) := by
      have hmap : Continuous (fun p : ℝ × ℝ => (x₀ + p.1 * Real.cos p.2, y₀ + p.1 * Real.sin p.2)) := by fun_prop
      have h1 := ((contDiff_dx hg).continuous).comp hmap
      have h2 := ((contDiff_dy hg).continuous).comp hmap
      dsimp [Gr]; fun_prop
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hcont_Gr.continuousOn (s := Set.Icc (ρ - 1) (ρ + 1) ×ˢ Set.Icc 0 (2 * Real.pi)))
    have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := G) (F' := Gr) (bound := fun _ => K)
      (Metric.ball_mem_nhds ρ one_pos)
      (Filter.Eventually.of_forall fun s => by
        have : Continuous (fun θ => G s θ) := hg.continuous.comp (by fun_prop)
        exact this.aestronglyMeasurable)
      ((hg.continuous.comp (by fun_prop : Continuous fun θ => (x₀ + ρ * Real.cos θ, y₀ + ρ * Real.sin θ))).intervalIntegrable _ _)
      ((hcont_Gr.comp (f := fun θ : ℝ => (ρ, θ)) (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ hθ s hs => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        rw [Metric.mem_ball, Real.dist_eq] at hs
        exact hK (s, θ) ⟨⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩,
          Set.Ioc_subset_Icc_self hθ⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ s _ => hG_deriv_ρ s θ)
    exact hleib.2.const_mul (2 * Real.pi)⁻¹
  have hA_mono : MonotoneOn A (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun ρ _ => (hA_deriv ρ).continuousAt.continuousWithinAt)
      (fun ρ _ => (hA_deriv ρ).differentiableAt.differentiableWithinAt) ?_
    intro ρ hρ
    rw [interior_Icc] at hρ
    rw [(hA_deriv ρ).deriv]
    exact hB_nonneg ρ hρ
  have hA0 : A 0 = g (x₀, y₀) := by
    dsimp [A, G]
    simp only [zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  have hA_ge : ∀ ρ ∈ Set.Icc (0 : ℝ) r, g (x₀, y₀) ≤ A ρ := fun ρ hρ => by
    rw [← hA0]; exact hA_mono ⟨le_rfl, hr.le⟩ hρ hρ.1
  -- Integrate ρ * g(x₀, y₀) ≤ ρ * A(ρ) over [0, r] and pass to Cartesian integral over [x₀-r, x₀+r] × [y₀-r, y₀+r]
  have hcont_A : Continuous A := by
    have hcont_G : Continuous (fun p : ℝ × ℝ => G p.1 p.2) :=
      hg.continuous.comp (by fun_prop)
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_G _ _)
  have hint_r2 : (r ^ 2 / 2) * g (x₀, y₀) ≤ ∫ ρ in (0 : ℝ)..r, ρ * A ρ := by
    have h1 : ∫ ρ in (0 : ℝ)..r, ρ * g (x₀, y₀) = (r ^ 2 / 2) * g (x₀, y₀) := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    rw [← h1]
    refine intervalIntegral.integral_mono_on hr.le
      (continuous_id.mul continuous_const |>.intervalIntegrable _ _)
      (continuous_id.mul hcont_A |>.intervalIntegrable _ _) ?_
    intro ρ hρ
    exact mul_le_mul_of_nonneg_left (hA_ge ρ hρ) hρ.1
  -- Relate ∫_0^r ∫_0^{2π} ρ G(ρ, θ) dθ dρ to Cartesian integral via polar change of variables on ℝ × ℝ
  have hpolar_le : ∫ ρ in (0 : ℝ)..r, ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi), G ρ θ) ≤
      ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y) := by
    let hR : ℝ × ℝ → ℝ := fun w => if w.1 ^ 2 + w.2 ^ 2 < r ^ 2 then g (x₀ + w.1, y₀ + w.2) else 0
    have hcont_gshift : Continuous (fun w : ℝ × ℝ => g (x₀ + w.1, y₀ + w.2)) :=
      hg.continuous.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
    let box : Set (ℝ × ℝ) := Set.Ioc (-r) r ×ˢ Set.Ioc (-r) r
    have hbox_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Ioc
    have hbox_int : IntegrableOn (fun w : ℝ × ℝ => g (x₀ + w.1, y₀ + w.2)) box volume :=
      (hcont_gshift.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hdisk_meas : MeasurableSet {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} :=
      isOpen_lt (by fun_prop) continuous_const |>.measurableSet
    have hdisk_sub_box : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} ⊆ box := by
      rintro ⟨u, v⟩ huv
      have huv' : u ^ 2 + v ^ 2 < r ^ 2 := huv
      have hu2 : u ^ 2 < r ^ 2 := by nlinarith [sq_nonneg v]
      have hv2 : v ^ 2 < r ^ 2 := by nlinarith [sq_nonneg u]
      have hu : |u| < r := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg u) hu2
      have hv : |v| < r := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg v) hv2
      exact ⟨⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hu).2]⟩,
        ⟨by linarith [(abs_lt.mp hv).1], by linarith [(abs_lt.mp hv).2]⟩⟩
    have hhR_int : Integrable hR volume := by
      have heq : hR = {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2}.indicator
          (fun w : ℝ × ℝ => g (x₀ + w.1, y₀ + w.2)) := by
        ext w; simp [hR, Set.indicator]
      rw [heq]
      exact (hbox_int.mono_set hdisk_sub_box).integrable_indicator hdisk_meas
    have hpol := integral_comp_polarCoord_symm hR
    have hpol_eq : ∀ ρ θ : ℝ, polarCoord.symm (ρ, θ) = (ρ * Real.cos θ, ρ * Real.sin θ) := fun _ _ => rfl
    have hsq_polar : ∀ ρ θ : ℝ, (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      intro ρ θ
      have := Real.cos_sq_add_sin_sq θ
      linear_combination ρ ^ 2 * this
    have hcomp_int : Integrable (fun p : ℝ × ℝ => p.1 • hR (polarCoord.symm p))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      have hcont_p : Continuous (fun p : ℝ × ℝ => p.1 * g (x₀ + p.1 * Real.cos p.2, y₀ + p.1 * Real.sin p.2)) :=
        continuous_fst.mul (hg.continuous.comp (by fun_prop))
      have hbox_p : IntegrableOn
          (fun p : ℝ × ℝ => |p.1 * g (x₀ + p.1 * Real.cos p.2, y₀ + p.1 * Real.sin p.2)|)
          (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
        ((hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)).norm
      refine Integrable.mono'
        (g := (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ => |p.1 * g (x₀ + p.1 * Real.cos p.2, y₀ + p.1 * Real.sin p.2)|)) ?_ ?_ ?_
      · rw [Measure.prod_restrict]
        exact (hbox_p.integrable_indicator (measurableSet_Ioo.prod measurableSet_Ioo)).mono_measure
          Measure.restrict_le_self
      · refine Measurable.aestronglyMeasurable ?_
        have h2 : Measurable hR :=
          hcont_gshift.measurable.ite hdisk_meas measurable_const
        exact measurable_fst.smul (h2.comp continuous_polarCoord_symm.measurable)
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
        have hρ0' : 0 < ρ := hρ0
        have hlt_iff : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 < r ^ 2 ↔ ρ < r := by
          rw [hsq_polar]
          exact ⟨fun h => by nlinarith [hρ0', hr], fun h => by nlinarith [hρ0', hr]⟩
        by_cases hρr : ρ < r
        · have hmem : (ρ, θ) ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρr⟩, hθ⟩
          rw [Set.indicator_of_mem hmem]
          simp [hR, hpol_eq, hlt_iff, hρr, smul_eq_mul, Real.norm_eq_abs]
        · have hnot : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρr h.1.2
          rw [Set.indicator_of_notMem hnot]
          simp [hR, hpol_eq, hlt_iff, hρr]
    have h1 : ∫ w : ℝ × ℝ, hR w =
        ∫ ρ in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ρ * hR (polarCoord.symm (ρ, θ)) := by
      rw [← hpol]
      have htar : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
      rw [htar, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact MeasureTheory.integral_prod _ hcomp_int
    have h2 : ∫ ρ in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ρ * hR (polarCoord.symm (ρ, θ)) =
        ∫ ρ in (0 : ℝ)..r, ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi), G ρ θ) := by
      have hsplit : ∫ ρ in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            ρ * hR (polarCoord.symm (ρ, θ)) =
          ∫ ρ in Set.Ioo (0 : ℝ) r, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            ρ * hR (polarCoord.symm (ρ, θ)) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
          (f := fun ρ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * hR (polarCoord.symm (ρ, θ)))
          measurableSet_Ioi.nullMeasurableSet (fun x hx => hx.1) ?_
        filter_upwards with ρ ⟨hρ0, hnot⟩
        have hge : r ≤ ρ := by by_contra hlt; push_neg at hlt; exact hnot ⟨hρ0, hlt⟩
        have hzero : ∀ θ : ℝ, ρ * hR (polarCoord.symm (ρ, θ)) = 0 := by
          intro θ
          have hge2 : ¬ (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 < r ^ 2 := by
            rw [hsq_polar]; nlinarith [hρ0, hr]
          simp [hR, hpol_eq, hge2]
        simp_rw [hzero]
        simp
      rw [hsplit, intervalIntegral.integral_of_le hr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
      have hinner : ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * hR (polarCoord.symm (ρ, θ)) =
          ∫ θ in (-Real.pi)..Real.pi, ρ * G ρ θ := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        have hlt2 : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 < r ^ 2 := by
          rw [hsq_polar]; nlinarith [hρ.1, hρ.2]
        simp [hR, G, hpol_eq, hlt2]
      rw [hinner, intervalIntegral.integral_const_mul]
      congr 1
      have hper : Function.Periodic (G ρ) (2 * Real.pi) := fun θ => by
        simp [G, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using this
    have h3 : ∫ w : ℝ × ℝ, hR w ≤
        ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y) := by
      have h_eq_box : ∫ w : ℝ × ℝ, hR w = ∫ w in box, hR w := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
        have hnot : ¬ w.1 ^ 2 + w.2 ^ 2 < r ^ 2 := fun h => hw (hdisk_sub_box h)
        simp [hR, hnot]
      rw [h_eq_box]
      have hle_box : ∫ w in box, hR w ≤ ∫ w in box, g (x₀ + w.1, y₀ + w.2) := by
        refine setIntegral_mono_on hhR_int.integrableOn hbox_int hbox_meas fun w _ => ?_
        dsimp [hR]; split_ifs
        · exact le_rfl
        · exact hnn _ _
      refine hle_box.trans_eq ?_
      dsimp [box]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod]
      · rw [← intervalIntegral.integral_of_le (a := -r) (b := r) (by linarith)]
        have hinner : ∀ u, ∫ v in Set.Ioc (-r) r, g (x₀ + u, y₀ + v) =
            ∫ y in (y₀ - r)..(y₀ + r), g (x₀ + u, y) := by
          intro u
          rw [← intervalIntegral.integral_of_le (by linarith)]
          simpa [add_comm, sub_eq_add_neg] using
            intervalIntegral.integral_comp_add_left (fun y => g (x₀ + u, y)) y₀ (a := -r) (b := r)
        simp_rw [hinner]
        simpa [add_comm, sub_eq_add_neg] using
          intervalIntegral.integral_comp_add_left
            (fun x => ∫ y in (y₀ - r)..(y₀ + r), g (x, y)) x₀ (a := -r) (b := r)
      · rw [Measure.prod_restrict]; exact hbox_int
    rw [← h2, ← h1]
    exact h3
  -- Combine: (r^2 / 2) g(x₀, y₀) ≤ (2π)⁻¹ * ∬_{square} g, so g(x₀, y₀) ≤ (1/(π r^2)) ∬ ≤ (4/(π r^2)) ∬
  have hmul : ∫ ρ in (0 : ℝ)..r, ρ * A ρ =
      (2 * Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G ρ θ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext ρ; dsimp [A]; ring
  rw [hmul] at hint_r2
  have hstep : (r ^ 2 / 2) * g (x₀, y₀) ≤
      (2 * Real.pi)⁻¹ * ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y) :=
    hint_r2.trans (mul_le_mul_of_nonneg_left hpolar_le (by positivity))
  have hdiv : g (x₀, y₀) ≤ (1 / (Real.pi * r ^ 2)) *
      ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y) := by
    have hpos : 0 < r ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hstep (inv_pos.mpr hpos).le
    calc g (x₀, y₀) = (r ^ 2 / 2)⁻¹ * ((r ^ 2 / 2) * g (x₀, y₀)) := by field_simp [hr.ne']
      _ ≤ (r ^ 2 / 2)⁻¹ * ((2 * Real.pi)⁻¹ *
            ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y)) := this
      _ = (1 / (Real.pi * r ^ 2)) *
            ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y) := by
          field_simp [Real.pi_ne_zero, hr.ne']
  have hnn_int : 0 ≤ ∫ x in (x₀ - r)..(x₀ + r), ∫ y in (y₀ - r)..(y₀ + r), g (x, y) :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ =>
      intervalIntegral.integral_nonneg (by linarith) fun y _ => hnn x y
  refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ hnn_int)
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)


end

end Conjectures.BrownianBuriedPoints.AvoidanceCarleman
