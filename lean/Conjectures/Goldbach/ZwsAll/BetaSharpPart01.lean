import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/
/- Copyright 2026 Change of Basis Project. Apache-2.0. Modified for this proof. -/

/- BetaSharpPart01 -/
section
noncomputable section

private def spectrum_main (d T : ℝ) : ℝ :=
  (T / Real.pi) * Real.log (d * T / (2 * Real.pi * Real.exp 1))

private theorem spectrum_main_eq {d T : ℝ} (hd : 0 < d) (hT : 0 < T) :
    spectrum_main d T = (T / Real.pi) * (Real.log (d * T / (2 * Real.pi)) - 1) := by
  unfold spectrum_main
  rw [show d * T / (2 * Real.pi * Real.exp 1) =
    (d * T / (2 * Real.pi)) / Real.exp 1 by ring,
    Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]

private theorem spectrum_main_sub_le {d a b : ℝ} (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) :
    spectrum_main d b - spectrum_main d a ≤
      ((b - a) / Real.pi) * Real.log (d * b / (2 * Real.pi)) := by
  have hlog : Real.log (d * b / (2 * Real.pi)) =
      Real.log (d * a / (2 * Real.pi)) + Real.log (b / a) := by
    rw [← Real.log_mul (show d * a / (2 * Real.pi) ≠ 0 by positivity)
      (show b / a ≠ 0 by positivity)]
    congr 1
    field_simp [ha.ne', Real.pi_ne_zero]
  have hratio := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
  have he := mul_le_mul_of_nonneg_left hratio (show 0 ≤ a / Real.pi by positivity)
  calc
    spectrum_main d b - spectrum_main d a =
        ((b - a) / Real.pi) * Real.log (d * b / (2 * Real.pi)) +
          (a / Real.pi) * Real.log (b / a) - (b - a) / Real.pi := by
      rw [spectrum_main_eq hd hb, spectrum_main_eq hd ha, hlog]
      ring
    _ ≤ _ := by
      have ht : (a / Real.pi) * (b / a - 1) = (b - a) / Real.pi := by
        field_simp [ha.ne', Real.pi_ne_zero]
      rw [ht] at he
      linarith

private theorem spectrum_log_le {d B W : ℝ} (hd : 0 < d) (hB : 0 < B) (hBW : B ≤ W) :
    Real.log (d * B / (2 * Real.pi)) ≤ Real.log (d * W) := by
  apply Real.log_le_log (by positivity)
  calc
    d * B / (2 * Real.pi) ≤ d * B := by
      rw [div_le_iff₀ (by positivity)]
      have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show 0 ≤ d * B by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hBW hd.le

private theorem spectrum_main_low {B L t : ℝ}
    (hBt : B ≤ 2 * t + (2 + 1 / 32)) (ht : 0 ≤ t) (hL : 0 ≤ L) :
    B / Real.pi * L + 0.35 * L + 6.5 ≤ (0.637 * t + 1) * L + 13 := by
  have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hcoef : B / Real.pi ≤ 0.637 * t + 0.65 := by
    calc
      B / Real.pi ≤ (2 * t + (2 + 1 / 32)) / Real.pi :=
        div_le_div_of_nonneg_right hBt Real.pi_pos.le
      _ = (2 / Real.pi) * t + (2 + 1 / 32) / Real.pi := by ring
      _ ≤ _ := by
        have h₁ : 2 / Real.pi ≤ (0.637 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        have h₂ : (2 + 1 / 32) / Real.pi ≤ (0.65 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ ht) h₂
  have he : (0.637 * t + 0.65) * L + 0.35 * L = (0.637 * t + 1) * L := by ring
  linarith only [mul_le_mul_of_nonneg_right hcoef hL, he]

private theorem spectrum_main_high {A B L t : ℝ}
    (hBA : B - A ≤ 2 * t + 1 / 32) (ht : 0 ≤ t) (hL : 0 ≤ L) :
    (B - A) / Real.pi * L + (0.35 * L + 6.5) + (0.35 * L + 6.5) ≤
      (0.637 * t + 1) * L + 13 := by
  have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hcoef : (B - A) / Real.pi ≤ 0.637 * t + 0.3 := by
    calc
      (B - A) / Real.pi ≤ (2 * t + 1 / 32) / Real.pi :=
        div_le_div_of_nonneg_right hBA Real.pi_pos.le
      _ = (2 / Real.pi) * t + (1 / 32) / Real.pi := by ring
      _ ≤ _ := by
        have h₁ : 2 / Real.pi ≤ (0.637 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        have h₂ : (1 / 32) / Real.pi ≤ (0.3 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ ht) h₂
  have he : (0.637 * t + 0.3) * L + 0.35 * L + 0.35 * L = (0.637 * t + 1) * L := by ring
  linarith only [mul_le_mul_of_nonneg_right hcoef hL, he]

private theorem spectrum_centered {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) ∧
      |(∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) - spectrum_main (d : ℝ) T| ≤
        0.35 * Real.log ((d : ℝ) * T) + 6.5 := by
  simpa [spectrum_main, Nat.cast_sum] using
    Conjectures.Goldbach.GmDirichletZeroCount d χ hχ T hT

private theorem spectrum_height_bounds {γ τ t : ℝ} (h : |γ - τ| ≤ t) :
    |τ| - t ≤ |γ| ∧ |γ| ≤ |τ| + t := by
  have h₁ := abs_add_le (γ - τ) τ
  have h₂ := abs_add_le (τ - γ) γ
  rw [sub_add_cancel] at h₁ h₂
  rw [abs_sub_comm τ γ] at h₂
  constructor <;> linarith

theorem spectrum_window_sum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ t ∧ χ.LFunction ρ = 0) :
    (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      (0.637 * t + 1) * (Real.log (d : ℝ) + Real.log (4 + |τ| + t)) + 13 := by
  classical
  let B := max 2 (|τ| + t)
  let W := 4 + |τ| + t
  let L := Real.log ((d : ℝ) * W)
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hB : 2 ≤ B := le_max_left _ _
  have hBp : 0 < B := by linarith
  have hBW : B ≤ W := by
    apply max_le <;> dsimp [W] <;> linarith [abs_nonneg τ]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hdp : 0 < (d : ℝ) := by linarith
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have hW : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg τ]
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ (d : ℝ) * W := mul_le_mul hd hW (by norm_num) hdp.le
  have hlogs : Real.log (d : ℝ) + Real.log (4 + |τ| + t) = L := by
    exact (Real.log_mul hdp.ne' (show W ≠ 0 by positivity)).symm
  rw [hlogs]
  change (∑ ρ ∈ S, m ρ) ≤ _
  obtain ⟨ZB, hZB, eB⟩ := spectrum_centered χ hχ hB
  change |(∑ ρ ∈ ZB, m ρ) - spectrum_main (d : ℝ) B| ≤
    0.35 * Real.log ((d : ℝ) * B) + 6.5 at eB
  have hSB : S ⊆ ZB := by
    intro ρ hρ
    obtain ⟨h₀, h₁, h₂, hz⟩ := hS ρ hρ
    exact (hZB ρ).mpr ⟨h₀, h₁, (spectrum_height_bounds h₂).2.trans (le_max_right _ _), hz⟩
  have hlogB : Real.log ((d : ℝ) * B) ≤ L :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hBW hdp.le)
  have hupper : (∑ ρ ∈ ZB, m ρ) ≤ spectrum_main (d : ℝ) B + (0.35 * L + 6.5) :=
    by linarith [(abs_le.mp eB).2]
  by_cases hlow : |τ| - t ≤ 2 + 1 / 32
  · have hBt : B ≤ 2 * t + (2 + 1 / 32) := by apply max_le <;> linarith
    have hmain : spectrum_main (d : ℝ) B ≤ B / Real.pi * L := by
      rw [spectrum_main_eq hdp hBp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [spectrum_log_le hdp hBp hBW]
    calc
      (∑ ρ ∈ S, m ρ) ≤ ∑ ρ ∈ ZB, m ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSB (fun ρ _ _ => hm ρ)
      _ ≤ B / Real.pi * L + 0.35 * L + 6.5 := by linarith
      _ ≤ _ := spectrum_main_low hBt ht hL
  · let A := |τ| - t - 1 / 32
    have hA : 2 ≤ A := by dsimp [A]; linarith
    have hAp : 0 < A := by linarith
    have hBA : B = |τ| + t := by
      apply max_eq_right
      linarith
    have hAB : A ≤ B := by rw [hBA]; dsimp [A]; linarith
    obtain ⟨ZA, hZA, eA⟩ := spectrum_centered χ hχ hA
    change |(∑ ρ ∈ ZA, m ρ) - spectrum_main (d : ℝ) A| ≤
      0.35 * Real.log ((d : ℝ) * A) + 6.5 at eA
    have hsub : ZA ⊆ ZB := by
      intro ρ hρ
      obtain ⟨h₀, h₁, h₂, hz⟩ := (hZA ρ).mp hρ
      exact (hZB ρ).mpr ⟨h₀, h₁, h₂.trans hAB, hz⟩
    have hdisjoint : Disjoint S ZA := by
      apply Finset.disjoint_left.mpr
      intro ρ hρ hρA
      have h₁ := (spectrum_height_bounds (hS ρ hρ).2.2.1).1
      have h₂ := ((hZA ρ).mp hρA).2.2.1
      dsimp [A] at h₂
      linarith
    have hsum : (∑ ρ ∈ S, m ρ) + (∑ ρ ∈ ZA, m ρ) ≤ ∑ ρ ∈ ZB, m ρ := by
      rw [← Finset.sum_union hdisjoint]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSB hsub)
        (fun ρ _ _ => hm ρ)
    have hlogA : Real.log ((d : ℝ) * A) ≤ L :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hAB.trans hBW) hdp.le)
    have hlower : spectrum_main (d : ℝ) A - (0.35 * L + 6.5) ≤ (∑ ρ ∈ ZA, m ρ) :=
      by linarith [(abs_le.mp eA).1]
    have hdiff : spectrum_main (d : ℝ) B - spectrum_main (d : ℝ) A ≤
        (B - A) / Real.pi * L :=
      (spectrum_main_sub_le hdp hAp hBp).trans
        (mul_le_mul_of_nonneg_left (spectrum_log_le hdp hBp hBW)
          (div_nonneg (sub_nonneg.mpr hAB) Real.pi_pos.le))
    have hw : B - A ≤ 2 * t + 1 / 32 := by rw [hBA]; dsimp [A]; linarith
    calc
      (∑ ρ ∈ S, m ρ) ≤ (B - A) / Real.pi * L + (0.35 * L + 6.5) + (0.35 * L + 6.5) :=
        by linarith
      _ ≤ _ := spectrum_main_high hw ht hL

theorem spectrum_window_count {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ t ∧ χ.LFunction ρ = 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        (0.637 * t + 1) * (Real.log (d : ℝ) + Real.log (4 + |τ| + t)) + 13 := by
  classical
  obtain ⟨ZB, hZB, _⟩ := spectrum_centered χ hχ (le_max_left (2 : ℝ) (|τ| + t))
  let Z := ZB.filter (fun ρ => |ρ.im - τ| ≤ t)
  have hZ (ρ : ℂ) :
      ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ t ∧ χ.LFunction ρ = 0 := by
    rw [Finset.mem_filter, hZB]
    constructor
    · rintro ⟨⟨h₀, h₁, _, hz⟩, hwin⟩
      exact ⟨h₀, h₁, hwin, hz⟩
    · rintro ⟨h₀, h₁, hwin, hz⟩
      exact ⟨⟨h₀, h₁, (spectrum_height_bounds hwin).2.trans (le_max_right _ _), hz⟩, hwin⟩
  exact ⟨Z, hZ, spectrum_window_sum_le χ hχ τ ht Z (fun ρ hρ => (hZ ρ).mp hρ)⟩

open MeasureTheory Set

private theorem spectrum_segment_indicator_integral {F g : ℝ → ℝ} {a b r : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (-g t) t) :
    (∫ t in Ioc a b, (Ioi r).indicator g t) =
      if r ≤ b then F (max a r) - F b else 0 := by
  classical
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  split_ifs with hr
  · have hi : Ioi r ∩ Ioc a b = Ioc (max a r) b := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]
      tauto
    rw [hi, ← intervalIntegral.integral_of_le (max_le hab hr)]
    have hu : ∀ t ∈ uIcc (max a r) b, t ∈ Icc a b := by
      rw [uIcc_of_le (max_le hab hr)]
      exact Icc_subset_Icc (le_max_left _ _) le_rfl
    have hgi : IntervalIntegrable g volume (max a r) b :=
      (hg.mono hu).intervalIntegrable
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun t => -g t) (fun t ht => hF t (hu t ht)) hgi.neg
    rw [intervalIntegral.integral_neg] at he
    linarith
  · have hi : Ioi r ∩ Ioc a b = ∅ := by
      ext t
      constructor
      · intro ht
        exact (hr (ht.1.le.trans ht.2.2)).elim
      · simp
    rw [hi, setIntegral_empty]

private theorem spectrum_segment_sum_le {ι : Type*} (S : Finset ι) (m r : ι → ℝ)
    {D D' F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (-g t) t)
    (hD : ∀ t ∈ Icc a b, HasDerivAt D (D' t) t)
    (hg : ContinuousOn g (Icc a b)) (hD' : ContinuousOn D' (Icc a b))
    (hgne : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hcount : ∀ t ∈ Icc a b, (∑ j ∈ S, if r j < t then m j else 0) ≤ D t) :
    (∑ j ∈ S, m j * (if r j ≤ b then F (max a (r j)) - F b else 0)) ≤
      D a * F a - D b * F b + ∫ t in a..b, D' t * F t := by
  classical
  have hFc : ContinuousOn F (Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc a b) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hi (j : ι) : Integrable (fun t => (Ioi (r j)).indicator g t)
      (volume.restrict (Ioc a b)) :=
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioi
  have hsumInt (j : ι) : Integrable (fun t => m j * (Ioi (r j)).indicator g t)
      (volume.restrict (Ioc a b)) := (hi j).const_mul (m j)
  have hs :
      (∑ j ∈ S, m j * (if r j ≤ b then F (max a (r j)) - F b else 0)) =
        ∫ t in Ioc a b, ∑ j ∈ S, m j * (Ioi (r j)).indicator g t := by
    rw [integral_finsetSum _ (fun j _ => hsumInt j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, spectrum_segment_indicator_integral hab hg hF]
  have hDg : IntervalIntegrable (fun t => D t * g t) volume a b := by
    rw [← uIcc_of_le hab] at hDc hg
    exact (hDc.mul hg).intervalIntegrable
  have hDF : IntervalIntegrable (fun t => D' t * F t) volume a b := by
    rw [← uIcc_of_le hab] at hD' hFc
    exact (hD'.mul hFc).intervalIntegrable
  have hle : (∫ t in Ioc a b, ∑ j ∈ S, m j * (Ioi (r j)).indicator g t) ≤
      ∫ t in a..b, D t * g t := by
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_on (integrable_finsetSum _ (fun j _ => hsumInt j))
      hDg.1 measurableSet_Ioc
    intro t ht
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    calc
      _ = (∑ j ∈ S, if r j < t then m j else 0) * g t := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : r j < t <;> simp [Set.indicator, hj]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount t ht') (hgne t ht')
  have hp (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => D x * F x) (D' t * F t - D t * g t) t := by
    rw [uIcc_of_le hab] at ht
    convert (hD t ht).mul (hF t ht) using 1; ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hp (hDF.sub hDg)
  rw [intervalIntegral.integral_sub hDF hDg] at he
  rw [hs]
  linarith

private def spectrum_majorant (L A t : ℝ) : ℝ :=
  (0.637 * t + 1) * (L + Real.log (A + t)) + 13

private def spectrum_density (L A t : ℝ) : ℝ :=
  0.637 * (L + Real.log (A + t)) + (0.637 * t + 1) / (A + t)

private theorem spectrum_density_deriv {L A t : ℝ} (h : 0 < A + t) :
    HasDerivAt (spectrum_majorant L A) (spectrum_density L A t) t := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log (A + x)) (1 / (A + t)) t := by
    have hi : HasDerivAt (fun x : ℝ => A + x) 1 t := (hasDerivAt_id t).const_add A
    simpa only [Function.comp_def, one_div, mul_one] using
      (Real.hasDerivAt_log h.ne').comp t hi
  have hlin : HasDerivAt (fun x : ℝ => 0.637 * x + 1) 0.637 t := by
    simpa using ((hasDerivAt_id t).const_mul (0.637 : ℝ)).add_const 1
  have hp : HasDerivAt (fun x : ℝ => (0.637 * x + 1) * (L + Real.log (A + x)))
      (0.637 * (L + Real.log (A + t)) + (0.637 * t + 1) * (1 / (A + t))) t :=
    hlin.mul (hlog.const_add L)
  have he : 0.637 * (L + Real.log (A + t)) + (0.637 * t + 1) * (1 / (A + t)) =
      spectrum_density L A t := by
    simp only [spectrum_density, div_eq_mul_inv, one_mul]
  rw [he] at hp
  exact hp.add_const (13 : ℝ)

private theorem spectrum_density_cont {L A a b : ℝ} (ha : 0 < A + a) :
    ContinuousOn (spectrum_density L A) (Icc a b) := by
  unfold spectrum_density
  have hn (x : ℝ) (hx : x ∈ Icc a b) : A + x ≠ 0 := by linarith [hx.1]
  have hl : ContinuousOn (fun x : ℝ => Real.log (A + x)) (Icc a b) := by
    intro x hx
    exact ((Real.continuousAt_log (hn x hx)).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  exact (continuousOn_const.mul (continuousOn_const.add hl)).add
    (((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
      (continuousOn_const.add continuousOn_id) hn)

private theorem spectrum_density_le {L A t : ℝ} (hA : 4 ≤ A) (ht : 0 ≤ t) :
    spectrum_density L A t ≤
      0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + t / 4) := by
  have hAp : 0 < A := by linarith
  have hlim : (0.637 * t + 1) / (A + t) ≤ (0.887 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog : Real.log (A + t) ≤ Real.log A + Real.log (1 + t / 4) := by
    have he : A + t = A * (1 + t / A) := by field_simp [hAp.ne']
    rw [he, Real.log_mul hAp.ne' (by positivity)]
    apply add_le_add le_rfl
    exact Real.log_le_log (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_left ht (by norm_num) hA))
  unfold spectrum_density
  linarith

private theorem spectrum_log_inc {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Real.log (1 + t / 4) ≤ Real.log (1 + a / 4) + Real.log (t / a) := by
  have ht : 0 < t := ha.trans_le hat
  rw [← Real.log_mul (show 1 + a / 4 ≠ 0 by positivity) (show t / a ≠ 0 by positivity)]
  apply Real.log_le_log (by positivity)
  calc
    1 + t / 4 ≤ t / a + t / 4 := by
      exact add_le_add ((one_le_div ha).mpr hat) le_rfl
    _ = (1 + a / 4) * (t / a) := by field_simp [ha.ne']

private theorem spectrum_log_ratio_deriv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => Real.log (x / a)) t⁻¹ t := by
  have hi : HasDerivAt (fun z : ℝ => z / a) (1 / a) t := (hasDerivAt_id t).div_const a
  have he : (t / a)⁻¹ * (1 / a) = t⁻¹ := by field_simp [ha.ne', ht.ne']
  simpa only [Function.comp_def, he] using
    (Real.hasDerivAt_log (div_ne_zero ht.ne' ha.ne')).comp t hi

private theorem spectrum_inv_deriv (H : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => H / x) (-(H / t ^ 2)) t := by
  have h : HasDerivAt (fun x : ℝ => H / x) ((0 * t - H * 1) / t ^ 2) t :=
    (hasDerivAt_const t H).div (hasDerivAt_id t) ht.ne'
  simpa [neg_div] using h

private theorem spectrum_inv_sq_deriv (H : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => H / x ^ 2) (-(2 * H / t ^ 3)) t := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have hj : HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t := hi.mul hi
    simpa [pow_two, two_mul] using hj
  have h : HasDerivAt (fun x : ℝ => H / x ^ 2) ((0 * t ^ 2 - H * (2 * t)) / (t ^ 2) ^ 2) t :=
    (hasDerivAt_const t H).div hp (pow_ne_zero 2 ht.ne')
  convert h using 1
  field_simp [ht.ne']; ring

private theorem spectrum_div_pow_cont {a b H : ℝ} (n : ℕ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => H / t ^ n) (Icc a b) := by
  have hp : ContinuousOn (fun t : ℝ => t ^ n) (Icc a b) := continuousOn_id.pow n
  exact continuousOn_const.div hp (fun t ht => pow_ne_zero n (ha.trans_le ht.1).ne')

private theorem spectrum_mid_integral_le {L A x₀ x₁ H : ℝ}
    (hA : 4 ≤ A) (hx₀ : 0 < x₀) (hx : x₀ ≤ x₁) (hH : 0 ≤ H) :
    (∫ t in x₀..x₁, spectrum_density L A t * (H / t)) ≤
      (0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + x₁ / 4)) *
        (H * Real.log (x₁ / x₀)) := by
  let K := 0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + x₁ / 4)
  have hne (t : ℝ) (ht : t ∈ uIcc x₀ x₁) : 0 < t := by
    rw [uIcc_of_le hx] at ht
    exact hx₀.trans_le ht.1
  have hcont : ContinuousOn (fun t => H / t) (uIcc x₀ x₁) :=
    continuousOn_const.div continuousOn_id (fun t ht => (hne t ht).ne')
  have hd : ContinuousOn (spectrum_density L A) (uIcc x₀ x₁) := by
    rw [uIcc_of_le hx]
    exact spectrum_density_cont (by linarith)
  have hKi : IntervalIntegrable (fun t => K * (H / t)) volume x₀ x₁ :=
    (continuousOn_const.mul hcont).intervalIntegrable
  have hmon := intervalIntegral.integral_mono_on hx (hd.mul hcont).intervalIntegrable hKi
    (fun t ht => by
      have ht₀ : 0 < t := hx₀.trans_le ht.1
      have hlog := Real.log_le_log (show 0 < 1 + t / 4 by positivity)
        (show 1 + t / 4 ≤ 1 + x₁ / 4 by linarith [ht.2])
      have hb : spectrum_density L A t ≤ K := by
        dsimp only [K]
        linarith only [spectrum_density_le (L := L) hA ht₀.le, hlog]
      exact mul_le_mul_of_nonneg_right hb (div_nonneg hH ht₀.le))
  have hprim (t : ℝ) (ht : t ∈ uIcc x₀ x₁) :
      HasDerivAt (fun z => K * H * Real.log z) (K * (H / t)) t := by
    convert (Real.hasDerivAt_log (hne t ht).ne').const_mul (K * H) using 1
    simp only [div_eq_mul_inv, mul_assoc]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hKi
  rw [he] at hmon
  rw [Real.log_div (hx₀.trans_le hx).ne' hx₀.ne']
  refine hmon.trans_eq ?_
  dsimp [K]
  ring

set_option maxHeartbeats 600000 in
private theorem spectrum_tail_integral_le {L A a R H : ℝ}
    (hL : 0 ≤ L) (hA : 4 ≤ A) (ha : 0 < a) (hR : a ≤ R) (hH : 0 ≤ H) :
    (∫ t in a..R, spectrum_density L A t * (H / t ^ 2)) ≤
      (0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + a / 4) + 0.637) *
        (H / a) := by
  let K := 0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + a / 4)
  have hK : 0 ≤ K := by
    have hlogA := Real.log_nonneg (show 1 ≤ A by linarith)
    have hloga := Real.log_nonneg (show 1 ≤ 1 + a / 4 by linarith)
    dsimp [K]
    positivity
  have hne (t : ℝ) (ht : t ∈ uIcc a R) : 0 < t := by
    rw [uIcc_of_le hR] at ht
    exact ha.trans_le ht.1
  have hcont : ContinuousOn (fun t => H / t ^ 2) (uIcc a R) := by
    rw [uIcc_of_le hR]
    exact spectrum_div_pow_cont 2 ha
  have hd : ContinuousOn (spectrum_density L A) (uIcc a R) := by
    rw [uIcc_of_le hR]
    exact spectrum_density_cont (by linarith)
  have hlogc : ContinuousOn (fun t => Real.log (t / a)) (uIcc a R) :=
    fun t ht => (spectrum_log_ratio_deriv ha (hne t ht)).continuousAt.continuousWithinAt
  have hKi : IntervalIntegrable (fun t => (K + 0.637 * Real.log (t / a)) * (H / t ^ 2))
      volume a R :=
    ((continuousOn_const.add (continuousOn_const.mul hlogc)).mul hcont).intervalIntegrable
  have hmon := intervalIntegral.integral_mono_on hR (hd.mul hcont).intervalIntegrable hKi
    (fun t ht => by
      have ht₀ := ha.trans_le ht.1
      have hb : spectrum_density L A t ≤ K + 0.637 * Real.log (t / a) := by
        dsimp only [K]
        linarith only [spectrum_density_le (L := L) hA ht₀.le, spectrum_log_inc ha ht.1]
      exact mul_le_mul_of_nonneg_right hb (div_nonneg hH (sq_nonneg t)))
  let P := fun t : ℝ => -(H / t) * (K + 0.637 * (Real.log (t / a) + 1))
  have hprim (t : ℝ) (ht : t ∈ uIcc a R) :
      HasDerivAt P ((K + 0.637 * Real.log (t / a)) * (H / t ^ 2)) t := by
    have ht₀ := hne t ht
    have hl := spectrum_log_ratio_deriv ha ht₀
    have hterm : HasDerivAt (fun z => K + 0.637 * (Real.log (z / a) + 1))
        (0.637 * t⁻¹) t := by
      simpa using (((hl.add_const 1).const_mul (0.637 : ℝ)).const_add K)
    have hp : HasDerivAt P
        (-(-(H / t ^ 2)) * (K + 0.637 * (Real.log (t / a) + 1)) +
          -(H / t) * (0.637 * t⁻¹)) t := (spectrum_inv_deriv H ht₀).neg.mul hterm
    convert hp using 1
    field_simp [ht₀.ne']; ring
  have hP₁ : P a = -(H / a) * (K + 0.637) := by simp [P, ha.ne']
  have hP₂ : P R ≤ 0 := by
    have hlogR := Real.log_nonneg ((one_le_div ha).mpr hR)
    have hRp := ha.trans_le hR
    change -(H / R) * (K + 0.637 * (Real.log (R / a) + 1)) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hH hRp.le)) (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hKi, hP₁] at hmon
  change _ ≤ (K + 0.637) * (H / a)
  calc
    _ ≤ P R - (-(H / a) * (K + 0.637)) := hmon
    _ ≤ 0 - (-(H / a) * (K + 0.637)) := sub_le_sub_right hP₂ _
    _ = _ := by ring

private def spectrum_drop (F : ℝ → ℝ) (a b r : ℝ) : ℝ :=
  if r ≤ b then F (max a r) - F b else 0

private theorem spectrum_envelope_decompose {H₀ H₁ H₂ x₀ x₁ R t : ℝ} {K : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁)
    (hte : t ≤ R) (ht : 0 ≤ t) (hmatch : H₁ / x₀ = H₀)
    (hK₀ : ∀ s ≥ 0, K s ≤ H₀)
    (hK₁ : ∀ s > 0, K s ≤ H₁ / s)
    (hK₂ : ∀ s > 0, K s ≤ H₂ / s ^ 2) :
    K t ≤ H₂ / R ^ 2 + spectrum_drop (fun s => H₂ / s ^ 2) x₁ R t +
      (if t ≤ x₁ then H₁ / x₁ - H₂ / x₁ ^ 2 else 0) +
      spectrum_drop (fun s => H₁ / s) x₀ x₁ t := by
  simp only [spectrum_drop, ite_eq_left hte]
  by_cases h₁ : t ≤ x₁
  · simp only [ite_eq_left h₁, max_eq_left h₁]
    by_cases h₀ : t ≤ x₀
    · rw [max_eq_left h₀, hmatch]
      linarith only [hK₀ t ht]
    · rw [max_eq_right (le_of_not_ge h₀)]
      linarith only [hK₁ t (hx₀.trans (lt_of_not_ge h₀))]
  · simp only [ite_eq_right h₁, max_eq_right (le_of_not_ge h₁)]
    linarith only [hK₂ t ((hx₀.trans_le hx₀₁).trans (lt_of_not_ge h₁))]

def spectrum_bound (d τ H₀ H₁ H₂ : ℝ) : ℝ :=
  let x₀ := H₁ / H₀
  let x₁ := max x₀ (H₂ / H₁)
  let J := H₀ * x₀ + H₁ * Real.log (x₁ / x₀) + H₂ / x₁
  let Jlog := J * Real.log (1 + x₁ / 4) + H₂ / x₁
  (0.637 * J + H₀) * (Real.log d + Real.log (4 + |τ|)) +
    13 * H₀ + 0.887 * J + 0.637 * Jlog

theorem spectrum_bound_mono_modulus {d q τ H₀ H₁ H₂ : ℝ}
    (hd : 0 < d) (hdq : d ≤ q) (h₀ : 0 < H₀) (h₁ : 0 < H₁) (h₂ : 0 ≤ H₂) :
    spectrum_bound d τ H₀ H₁ H₂ ≤ spectrum_bound q τ H₀ H₁ H₂ := by
  let x₀ := H₁ / H₀
  let x₁ := max x₀ (H₂ / H₁)
  let J := H₀ * x₀ + H₁ * Real.log (x₁ / x₀) + H₂ / x₁
  have hx₀ : 0 < x₀ := div_pos h₁ h₀
  have hx₀₁ : x₀ ≤ x₁ := le_max_left _ _
  have hx₁ : 0 < x₁ := hx₀.trans_le hx₀₁
  have hlog : 0 ≤ Real.log (x₁ / x₀) := Real.log_nonneg ((one_le_div hx₀).mpr hx₀₁)
  have hJ : 0 ≤ J := by
    exact add_nonneg (add_nonneg (mul_nonneg h₀.le hx₀.le) (mul_nonneg h₁.le hlog)) (div_nonneg h₂ hx₁.le)
  have hmain := mul_le_mul_of_nonneg_left
    (add_le_add (Real.log_le_log hd hdq) (le_refl (Real.log (4 + |τ|))))
    (show 0 ≤ 0.637 * J + H₀ by positivity)
  exact add_le_add (add_le_add (add_le_add hmain le_rfl) le_rfl) le_rfl

set_option maxHeartbeats 600000 in
theorem spectrum_weighted_sum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0)
    (K : ℝ → ℝ) {H₀ H₁ H₂ : ℝ} (h₀ : 0 < H₀) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hK₀ : ∀ t ≥ 0, K t ≤ H₀)
    (hK₁ : ∀ t > 0, K t ≤ H₁ / t)
    (hK₂ : ∀ t > 0, K t ≤ H₂ / t ^ 2) :
    (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * K |ρ.im - τ|) ≤
      spectrum_bound (d : ℝ) τ H₀ H₁ H₂ := by
  classical
  let x₀ := H₁ / H₀
  let x₁ := max x₀ (H₂ / H₁)
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  let r : ℂ → ℝ := fun ρ => |ρ.im - τ|
  let L := Real.log (d : ℝ)
  let A := 4 + |τ|
  let D := spectrum_majorant L A
  let D' := spectrum_density L A
  let F₁ := fun t : ℝ => H₁ / t
  let F₂ := fun t : ℝ => H₂ / t ^ 2
  let Δ := F₁ x₁ - F₂ x₁
  let R := max x₁ (∑ ρ ∈ S, r ρ)
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hr (ρ : ℂ) : 0 ≤ r ρ := abs_nonneg _
  have hA : 4 ≤ A := by dsimp [A]; linarith [abs_nonneg τ]
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast NeZero.pos d)
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀₁ : x₀ ≤ x₁ := le_max_left _ _
  have hx₁ : 0 < x₁ := hx₀.trans_le hx₀₁
  have hR : x₁ ≤ R := le_max_left _ _
  have hrR (ρ : ℂ) (hρ : ρ ∈ S) : r ρ ≤ R :=
    (Finset.single_le_sum (f := r) (fun j _ => hr j) hρ).trans (le_max_right _ _)
  have hmatch : F₁ x₀ = H₀ := by
    dsimp [F₁, x₀]
    field_simp [h₀.ne', h₁.ne']
  have hΔ : 0 ≤ Δ := by
    have hx : H₂ / H₁ ≤ x₁ := le_max_right _ _
    have hp := (div_le_iff₀ h₁).mp hx
    dsimp [Δ, F₁, F₂]
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < x₁ ^ 2)]
    have he : H₁ / x₁ * x₁ ^ 2 = x₁ * H₁ := by field_simp [hx₁.ne']
    rwa [he]
  have hcount (t : ℝ) (ht : 0 ≤ t) : (∑ ρ ∈ S, if r ρ ≤ t then m ρ else 0) ≤ D t := by
    rw [← Finset.sum_filter]
    apply spectrum_window_sum_le χ hχ τ ht
    intro z hz
    have hh := Finset.mem_filter.mp hz
    obtain ⟨h₃, h₄, hz₀⟩ := hS z hh.1
    exact ⟨h₃, h₄, hh.2, hz₀⟩
  have hcount_lt (t : ℝ) (ht : 0 ≤ t) : (∑ ρ ∈ S, if r ρ < t then m ρ else 0) ≤ D t := by
    apply le_trans _ (hcount t ht)
    apply Finset.sum_le_sum
    intro ρ _
    by_cases hρ : r ρ < t
    · simp [hρ, hρ.le]
    · rw [ite_eq_right hρ]
      split_ifs <;> first | exact hm ρ | exact le_rfl
  have hcount_R : (∑ ρ ∈ S, m ρ) ≤ D R := by
    calc
      _ = ∑ ρ ∈ S, if r ρ ≤ R then m ρ else 0 :=
        Finset.sum_congr rfl (fun ρ hρ => (ite_eq_left (hrR ρ hρ)).symm)
      _ ≤ _ := hcount R ((hx₁.trans_le hR).le)
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (D' t) t :=
    spectrum_density_deriv (by linarith)
  have hgD {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn D' (Icc a b) :=
    spectrum_density_cont (by linarith)
  have hdrops₁ : (∑ ρ ∈ S, m ρ * spectrum_drop F₁ x₀ x₁ (r ρ)) ≤
      D x₀ * F₁ x₀ - D x₁ * F₁ x₁ + ∫ t in x₀..x₁, D' t * F₁ t := by
    exact spectrum_segment_sum_le S m r (g := fun t => H₁ / t ^ 2) hx₀₁
      (fun t ht => spectrum_inv_deriv H₁ (hx₀.trans_le ht.1))
      (fun t ht => hD t (hx₀.le.trans ht.1)) (spectrum_div_pow_cont 2 hx₀) (hgD hx₀.le)
      (fun t _ => div_nonneg h₁.le (sq_nonneg t))
      (fun t ht => hcount_lt t (hx₀.le.trans ht.1))
  have hdrops₂ : (∑ ρ ∈ S, m ρ * spectrum_drop F₂ x₁ R (r ρ)) ≤
      D x₁ * F₂ x₁ - D R * F₂ R + ∫ t in x₁..R, D' t * F₂ t := by
    exact spectrum_segment_sum_le S m r (g := fun t => 2 * H₂ / t ^ 3) hR
      (fun t ht => spectrum_inv_sq_deriv H₂ (hx₁.trans_le ht.1))
      (fun t ht => hD t (hx₁.le.trans ht.1)) (spectrum_div_pow_cont 3 hx₁) (hgD hx₁.le)
      (fun t ht => div_nonneg (by positivity) (pow_nonneg (hx₁.le.trans ht.1) 3))
      (fun t ht => hcount_lt t (hx₁.le.trans ht.1))
  have hD₀ : D 0 = L + Real.log A + 13 := by simp [D, spectrum_majorant]
  have hbnd₀ := mul_le_mul_of_nonneg_right hcount_R (show 0 ≤ F₂ R by dsimp [F₂]; positivity)
  have hbndJ := mul_le_mul_of_nonneg_right (hcount x₁ hx₁.le) hΔ
  have henvelope (ρ : ℂ) (hρ : ρ ∈ S) :
      K (r ρ) ≤ F₂ R + spectrum_drop F₂ x₁ R (r ρ) +
        (if r ρ ≤ x₁ then Δ else 0) + spectrum_drop F₁ x₀ x₁ (r ρ) :=
    spectrum_envelope_decompose hx₀ hx₀₁ (hrR ρ hρ) (hr ρ) hmatch hK₀ hK₁ hK₂
  have hsplit :
      (∑ ρ ∈ S, m ρ * K (r ρ)) ≤
        (∑ ρ ∈ S, m ρ) * F₂ R + (∑ ρ ∈ S, m ρ * spectrum_drop F₂ x₁ R (r ρ)) +
          (∑ ρ ∈ S, if r ρ ≤ x₁ then m ρ else 0) * Δ +
          (∑ ρ ∈ S, m ρ * spectrum_drop F₁ x₀ x₁ (r ρ)) := by
    have hjump (z : ℂ) :
        m z * (if r z ≤ x₁ then Δ else 0) = (if r z ≤ x₁ then m z else 0) * Δ := by
      split_ifs <;> simp
    calc
      _ ≤ ∑ ρ ∈ S, m ρ * (F₂ R + spectrum_drop F₂ x₁ R (r ρ) +
        (if r ρ ≤ x₁ then Δ else 0) + spectrum_drop F₁ x₀ x₁ (r ρ)) :=
        Finset.sum_le_sum (fun ρ hρ => mul_le_mul_of_nonneg_left (henvelope ρ hρ) (hm ρ))
      _ = _ := by simp only [mul_add, hjump, Finset.sum_add_distrib, Finset.sum_mul]
  have hIBP :
      (∑ ρ ∈ S, m ρ * K (r ρ)) ≤
        D x₀ * H₀ + (∫ t in x₀..x₁, D' t * F₁ t) + ∫ t in x₁..R, D' t * F₂ t := by
    refine hsplit.trans ((add_le_add (add_le_add (add_le_add hbnd₀ hdrops₂) hbndJ) hdrops₁).trans_eq ?_)
    rw [hmatch]
    dsimp only [Δ]
    ring
  let C := 0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + x₁ / 4)
  have hfirst : D x₀ ≤ D 0 + C * x₀ := by
    have hc : ContinuousOn D' (uIcc 0 x₀) := by
      rw [uIcc_of_le hx₀.le]
      exact hgD le_rfl
    have hci : IntervalIntegrable (fun _ : ℝ => C) volume 0 x₀ := intervalIntegrable_const
    have hp : (∫ t in 0..x₀, D' t) = D x₀ - D 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [uIcc_of_le hx₀.le] at ht
        exact hD t ht.1) hc.intervalIntegrable
    have hbound (t : ℝ) (ht : t ∈ Icc 0 x₀) : D' t ≤ C := by
      have hl := Real.log_le_log (show 0 < 1 + t / 4 by linarith [ht.1])
        (show 1 + t / 4 ≤ 1 + x₁ / 4 by linarith [ht.2, hx₀₁])
      dsimp only [D', C]
      linarith only [spectrum_density_le (L := L) hA ht.1, hl]
    have hi := intervalIntegral.integral_mono_on hx₀.le hc.intervalIntegrable hci hbound
    rw [hp, intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul, sub_zero, mul_comm x₀ C] at hi
    linarith
  have hmiddle : (∫ t in x₀..x₁, D' t * F₁ t) ≤ C * (H₁ * Real.log (x₁ / x₀)) :=
    spectrum_mid_integral_le (L := L) hA hx₀ hx₀₁ h₁.le
  have htail : (∫ t in x₁..R, D' t * F₂ t) ≤ (C + 0.637) * (H₂ / x₁) :=
    spectrum_tail_integral_le hL hA hx₁ hR h₂.le
  change (∑ ρ ∈ S, m ρ * K (r ρ)) ≤ _
  calc
    _ ≤ D x₀ * H₀ + (∫ t in x₀..x₁, D' t * F₁ t) + ∫ t in x₁..R, D' t * F₂ t := hIBP
    _ ≤ (D 0 + C * x₀) * H₀ + C * (H₁ * Real.log (x₁ / x₀)) + (C + 0.637) * (H₂ / x₁) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hfirst h₀.le) hmiddle) htail
    _ = _ := by rw [hD₀]; unfold spectrum_bound; dsimp only [C, A, L]; ring

def spectrum_zeros {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : Type :=
  {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0}

theorem spectrum_weighted_tsum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) (K : ℝ → ℝ)
    {H₀ H₁ H₂ : ℝ} (h₀ : 0 < H₀) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hK : ∀ t ≥ 0, 0 ≤ K t)
    (hK₀ : ∀ t ≥ 0, K t ≤ H₀)
    (hK₁ : ∀ t > 0, K t ≤ H₁ / t)
    (hK₂ : ∀ t > 0, K t ≤ H₂ / t ^ 2) :
    let F := fun ρ : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction ρ.val : ℝ) * K |ρ.val.im - τ|
    Summable F ∧ (∑' ρ, F ρ) ≤ spectrum_bound (d : ℝ) τ H₀ H₁ H₂ := by
  classical
  intro F
  let e : spectrum_zeros χ ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  have hF (z : spectrum_zeros χ) : 0 ≤ F z :=
    mul_nonneg (Nat.cast_nonneg _) (hK _ (abs_nonneg _))
  have hfinite (S : Finset (spectrum_zeros χ)) :
      ∑ z ∈ S, F z ≤ spectrum_bound (d : ℝ) τ H₀ H₁ H₂ := by
    have he (z : ℂ) (hz : z ∈ S.map e) : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
      exact w.property
    have hb := spectrum_weighted_sum_le χ hχ τ (S.map e) he K h₀ h₁ h₂ hK₀ hK₁ hK₂
    rw [Finset.sum_map] at hb
    refine le_trans (le_of_eq ?_) hb
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  exact ⟨summable_of_sum_le hF hfinite, Real.tsum_le_of_sum_le hF hfinite⟩

theorem spectrum_log_window_tsum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) (K : ℝ → ℝ) {u v l r : ℝ}
    (hu : 0 < u) (huv : u < v) (hl : 0 < l) (hr : 0 < r)
    (hK : ∀ t ≥ 0, 0 ≤ K t)
    (hK₀ : ∀ t ≥ 0, K t ≤ Real.log (v / u))
    (hK₁ : ∀ t > 0, K t ≤ (2 / u) / t)
    (hK₂ : ∀ t > 0, K t ≤ ((2 / l + 2 / r) / u + 5 / u ^ 2) / t ^ 2) :
    let F := fun ρ : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction ρ.val : ℝ) * K |ρ.val.im - τ|
    Summable F ∧ (∑' ρ, F ρ) ≤
      spectrum_bound (d : ℝ) τ (Real.log (v / u)) (2 / u) ((2 / l + 2 / r) / u + 5 / u ^ 2) :=
  spectrum_weighted_tsum_le χ hχ τ K (Real.log_pos ((one_lt_div hu).mpr huv))
    (by positivity) (by positivity) hK hK₀ hK₁ hK₂

end

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

namespace SmoothingLimit

def smoothlimit_laplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))

private theorem smoothlimit_compact {f : ℝ → ℂ} {a b : ℝ}
    (h : tsupport f ⊆ Icc a b) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure h

private theorem smoothlimit_weight_integrable {f : ℝ → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (z : ℂ) :
    Integrable (fun x : ℝ => f x * Complex.exp (z * (x : ℂ))) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact hfc.mono (fun x hx => fun h => hx (by simp [h]))

private def smoothlimit_radius (a : ℝ) (n : ℕ) : ℝ :=
  (a / 2) * (1 / ((n : ℝ) + 1))

private theorem smoothlimit_radius_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    smoothlimit_radius a n ≤ a / 2 := by
  unfold smoothlimit_radius
  have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (show 0 ≤ a / 2 by positivity)

private def smoothlimit_bump (a : ℝ) (ha : 0 < a) (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := smoothlimit_radius a n / 2
  rOut := smoothlimit_radius a n
  rIn_pos := by unfold smoothlimit_radius; positivity
  rIn_lt_rOut := half_lt_self (by unfold smoothlimit_radius; positivity)

private theorem smoothlimit_radius_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (smoothlimit_bump a ha n).rOut) atTop (𝓝 0) := by
  simpa [smoothlimit_bump, smoothlimit_radius] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a / 2)

def smoothlimit_mollify (a : ℝ) (ha : 0 < a) (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  ((smoothlimit_bump a ha n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

theorem smoothlimit_mollify_smooth {a : ℝ} (ha : 0 < a) (n : ℕ) {f : ℝ → ℂ}
    (hf : Continuous f) : ContDiff ℝ ∞ (smoothlimit_mollify a ha n f) := by
  let B := smoothlimit_bump a ha n
  exact B.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) B.contDiff_normed hf.locallyIntegrable

theorem smoothlimit_mollify_support {a b : ℝ} (ha : 0 < a) (n : ℕ) {f : ℝ → ℂ}
    (hf : tsupport f ⊆ Icc a b) : tsupport (smoothlimit_mollify a ha n f) ⊆ Icc (a / 2) (b + a / 2) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra h
  apply hx
  change (∫ t : ℝ, (smoothlimit_bump a ha n).normed volume t • f (x - t)) = 0
  have hzero (t : ℝ) : (smoothlimit_bump a ha n).normed volume t • f (x - t) = 0 := by
    by_cases ht : t ∈ support ((smoothlimit_bump a ha n).normed volume)
    · rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have ht' := abs_le.mp (ht.le.trans (smoothlimit_radius_le ha n))
      have hz : f (x - t) = 0 := by
        by_contra hz
        have hxt := hf (subset_closure (show x - t ∈ support f from hz))
        exact h ⟨by linarith [hxt.1, ht'.1], by linarith [hxt.2, ht'.2]⟩
      rw [hz, smul_zero]
    · have hz : (smoothlimit_bump a ha n).normed volume t = 0 := not_not.mp ht
      rw [hz, zero_smul]
  simp [hzero]

theorem smoothlimit_mollify_tendsto {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : Continuous f) (x : ℝ) :
    Tendsto (fun n => smoothlimit_mollify a ha n f x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (smoothlimit_radius_tendsto a ha) hf x

def smoothlimit_multiplier (a : ℝ) (ha : 0 < a) (n : ℕ) (z : ℂ) : ℂ :=
  smoothlimit_laplace (fun t => ((smoothlimit_bump a ha n).normed volume t : ℂ)) z

theorem smoothlimit_laplace_mollify {a b : ℝ} (ha : 0 < a) (n : ℕ)
    {f : ℝ → ℂ} (hf : Continuous f) (hs : tsupport f ⊆ Icc a b) (z : ℂ) :
    smoothlimit_laplace (smoothlimit_mollify a ha n f) z =
      smoothlimit_multiplier a ha n z * smoothlimit_laplace f z := by
  let B := smoothlimit_bump a ha n
  let k : ℝ → ℂ := fun t => (B.normed volume t : ℂ)
  have hkc : HasCompactSupport k :=
    (B.hasCompactSupport_normed (μ := volume)).mono (fun x hx => fun h => hx (by simp [k, h]))
  have hk : Continuous k := Complex.continuous_ofReal.comp B.continuous_normed
  let F : ℝ → ℂ := fun t => f t * Complex.exp (z * (t : ℂ))
  let K : ℝ → ℂ := fun t => k t * Complex.exp (z * (t : ℂ))
  calc
    _ = ∫ x : ℝ, (K ⋆[ContinuousLinearMap.mul ℝ ℂ] F) x := by
      apply integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (∫ t : ℝ, B.normed volume t • f (x - t)) * Complex.exp (z * (x : ℂ)) =
        (∫ t : ℝ, K t * F (x - t))
      rw [← integral_mul_const]
      apply integral_congr_ae (Eventually.of_forall fun t => ?_)
      have hzt : z * (x : ℂ) = z * (t : ℂ) + z * ((x - t : ℝ) : ℂ) := by push_cast; ring
      rw [hzt, Complex.exp_add, Complex.real_smul]
      change k t * f (x - t) * (Complex.exp (z * (t : ℂ)) *
        Complex.exp (z * ((x - t : ℝ) : ℂ))) = K t * F (x - t)
      dsimp only [K, F]
      ring
    _ = _ := integral_convolution (ContinuousLinearMap.mul ℝ ℂ)
      (smoothlimit_weight_integrable hk hkc z)
      (smoothlimit_weight_integrable hf (smoothlimit_compact hs) z)

theorem smoothlimit_multiplier_tendsto {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Tendsto (fun n => smoothlimit_multiplier a ha n z) atTop (𝓝 1) := by
  let f : ℝ → ℂ := fun t => Complex.exp (z * ((-t : ℝ) : ℂ))
  have h := smoothlimit_mollify_tendsto ha (f := f) (by unfold f; fun_prop) 0
  have he (n : ℕ) : smoothlimit_mollify a ha n f 0 = smoothlimit_multiplier a ha n z := by
    apply integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [f, Complex.real_smul]
  simpa only [he, f, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using h

private theorem smoothlimit_laplace_norm_le {f : ℝ → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {z : ℂ} {M : ℝ} (hM : ∀ x ∈ support f, z.re * x ≤ M) :
    ‖smoothlimit_laplace f z‖ ≤ Real.exp M * ∫ x : ℝ, ‖f x‖ := by
  calc
    _ ≤ ∫ x : ℝ, ‖f x * Complex.exp (z * (x : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, Real.exp M * ‖f x‖ := by
      apply integral_mono (smoothlimit_weight_integrable hf hfc z).norm
        ((hf.integrable_of_hasCompactSupport hfc).norm.const_mul _)
      intro x
      change ‖f x * Complex.exp (z * (x : ℂ))‖ ≤ Real.exp M * ‖f x‖
      by_cases hx : x ∈ support f
      · rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, mul_comm (Real.exp M)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM x hx)) (norm_nonneg _)
      · have hz : f x = 0 := not_not.mp hx
        simp [hz]
    _ = _ := integral_const_mul _ _

theorem smoothlimit_multiplier_norm_le {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ℂ) :
    ‖smoothlimit_multiplier a ha n z‖ ≤ Real.exp (|z.re| * (a / 2)) := by
  let B := smoothlimit_bump a ha n
  let k : ℝ → ℂ := fun t => (B.normed volume t : ℂ)
  have hkc : HasCompactSupport k :=
    (B.hasCompactSupport_normed (μ := volume)).mono (fun x hx => fun h => hx (by simp [k, h]))
  have hk : Continuous k := Complex.continuous_ofReal.comp B.continuous_normed
  have hM (t : ℝ) (ht : t ∈ support k) : z.re * t ≤ |z.re| * (a / 2) := by
    have ht' : t ∈ support (B.normed volume) := fun h => ht (by simp [k, h])
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at ht'
    calc
      _ ≤ |z.re * t| := le_abs_self _
      _ = |z.re| * |t| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht'.le.trans (smoothlimit_radius_le ha n)) (abs_nonneg _)
  have hi : (∫ t : ℝ, ‖k t‖) = 1 := by
    simpa only [k, Complex.norm_real, Real.norm_of_nonneg (B.nonneg_normed _)] using
      B.integral_normed (μ := volume)
  change ‖smoothlimit_laplace k z‖ ≤ _
  simpa only [hi, mul_one] using smoothlimit_laplace_norm_le hk hkc hM

def smoothlimit_primeSum (c : ℕ → ℂ) (f : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, c n * f (Real.log (n : ℝ))

private theorem smoothlimit_primeSum_finite (c : ℕ → ℂ) {f : ℝ → ℂ} {b : ℝ}
    (hs : tsupport f ⊆ Iic b) :
    smoothlimit_primeSum c f = ∑ n ∈ Finset.range (⌊Real.exp b⌋₊ + 1),
      c n * f (Real.log (n : ℝ)) := by
  apply tsum_eq_sum
  intro n hn
  have hn₀ : n ≠ 0 := by
    intro he
    subst n
    exact hn (Finset.mem_range.mpr (Nat.succ_pos _))
  have hz : f (Real.log (n : ℝ)) = 0 := by
    by_contra hz
    have hlog := hs (subset_closure (show Real.log (n : ℝ) ∈ support f from hz))
    have hn₁ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀
    have hle := (Real.log_le_iff_le_exp hn₁).1 hlog
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))
  rw [hz, mul_zero]

private theorem smoothlimit_split {f : ℝ → ℂ} {a b : ℝ} (hs : tsupport f ⊆ Icc a b)
    {g : ℂ → ℝ} (hg : g 0 = 0) : tsupport (fun x => g (f x)) ⊆ Icc a b := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  exact hs (subset_closure (show x ∈ support f from fun he => hx (by simp [he, hg])))

private theorem smoothlimit_split_value (z : ℂ) : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
  rw [mul_comm Complex.I, Complex.re_add_im]

private theorem smoothlimit_laplace_split {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (hs : tsupport f ⊆ Icc a b) (z : ℂ) :
    smoothlimit_laplace f z = smoothlimit_laplace (fun x => ((f x).re : ℂ)) z +
      Complex.I * smoothlimit_laplace (fun x => ((f x).im : ℂ)) z := by
  let F : ℝ → ℂ := fun x => ((f x).re : ℂ)
  let G : ℝ → ℂ := fun x => ((f x).im : ℂ)
  have hFc : HasCompactSupport F :=
    (smoothlimit_compact hs).mono (fun x hx => fun he => hx (by simp [F, he]))
  have hGc : HasCompactSupport G :=
    (smoothlimit_compact hs).mono (fun x hx => fun he => hx (by simp [G, he]))
  have hF : Integrable (fun x : ℝ => F x * Complex.exp (z * (x : ℂ))) :=
    smoothlimit_weight_integrable (by unfold F; fun_prop) hFc z
  have hG : Integrable (fun x : ℝ => G x * Complex.exp (z * (x : ℂ))) :=
    smoothlimit_weight_integrable (by unfold G; fun_prop) hGc z
  unfold smoothlimit_laplace
  calc
    _ = ∫ x : ℝ, F x * Complex.exp (z * (x : ℂ)) +
        Complex.I * (G x * Complex.exp (z * (x : ℂ))) := by
      apply integral_congr_ae (Eventually.of_forall fun x => ?_)
      have he : f x = F x + Complex.I * G x := smoothlimit_split_value _
      change f x * _ = _
      calc
        _ = (F x + Complex.I * G x) * Complex.exp (z * (x : ℂ)) :=
          congrArg (fun w => w * Complex.exp (z * (x : ℂ))) he
        _ = _ := by ring
    _ = _ := by rw [integral_add hF (hG.const_mul _), integral_const_mul]

private theorem smoothlimit_primeSum_split (c : ℕ → ℂ) {f : ℝ → ℂ}
    {a b : ℝ} (hs : tsupport f ⊆ Icc a b) :
    smoothlimit_primeSum c f = smoothlimit_primeSum c (fun x => ((f x).re : ℂ)) +
      Complex.I * smoothlimit_primeSum c (fun x => ((f x).im : ℂ)) := by
  let F : ℝ → ℂ := fun x => ((f x).re : ℂ)
  let G : ℝ → ℂ := fun x => ((f x).im : ℂ)
  have hF : tsupport F ⊆ Iic b := by
    apply closure_minimal _ isClosed_Iic
    exact (fun _ hx => (hs (subset_closure (fun he => hx (by simp [F, he])))).2)
  have hG : tsupport G ⊆ Iic b := by
    apply closure_minimal _ isClosed_Iic
    exact (fun _ hx => (hs (subset_closure (fun he => hx (by simp [G, he])))).2)
  change smoothlimit_primeSum c f = smoothlimit_primeSum c F + Complex.I * smoothlimit_primeSum c G
  rw [smoothlimit_primeSum_finite c (hs.trans Icc_subset_Iic_self),
    smoothlimit_primeSum_finite c hF, smoothlimit_primeSum_finite c hG,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have he : f (Real.log (n : ℝ)) = F (Real.log (n : ℝ)) + Complex.I * G (Real.log (n : ℝ)) :=
    smoothlimit_split_value _
  rw [he]
  ring

def smoothlimit_rhs {Z : Type*} (p : ℂ) (t : ℕ → ℂ) (z m : Z → ℂ) (f : ℝ → ℂ) : ℂ :=
  p * smoothlimit_laplace f 1 - (∑' i, smoothlimit_laplace f (t i)) -
    ∑' i, m i * smoothlimit_laplace f (z i)

def smoothlimit_real_formula {Z : Type*} (c : ℕ → ℂ) (p : ℂ) (t : ℕ → ℂ) (z m : Z → ℂ) : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ {a b : ℝ}, 0 < a → tsupport f ⊆ Icc a b →
    let g : ℝ → ℂ := fun x => (f x : ℂ)
    smoothlimit_primeSum c g = smoothlimit_rhs p t z m g ∧
      Summable (fun i => smoothlimit_laplace g (t i)) ∧
      Summable (fun i => m i * smoothlimit_laplace g (z i))

private theorem smoothlimit_sum_split {Z : Type*} {u v w : Z → ℂ}
    (hu : Summable u) (hv : Summable v) (hw : ∀ i, w i = u i + Complex.I * v i) :
    (∑' i, w i) = (∑' i, u i) + Complex.I * ∑' i, v i := by
  simp_rw [hw]
  rw [hu.tsum_add (hv.mul_left _), hv.tsum_mul_left]

theorem smoothlimit_complex_formula {Z : Type*} {c : ℕ → ℂ} {p : ℂ} {t : ℕ → ℂ}
    {z m : Z → ℂ} (hreal : smoothlimit_real_formula c p t z m)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) :
    smoothlimit_primeSum c f = smoothlimit_rhs p t z m f := by
  let r : ℝ → ℝ := fun x => (f x).re
  let i : ℝ → ℝ := fun x => (f x).im
  obtain ⟨hr, hrt, hrz⟩ := hreal r (Complex.reCLM.contDiff.comp hf) ha (smoothlimit_split hs Complex.zero_re)
  obtain ⟨hi, hit, hiz⟩ := hreal i (Complex.imCLM.contDiff.comp hf) ha (smoothlimit_split hs Complex.zero_im)
  have htr := smoothlimit_sum_split hrt hit (fun j => smoothlimit_laplace_split hf.continuous hs (t j))
  have hzr := smoothlimit_sum_split (w := fun j => m j * smoothlimit_laplace f (z j)) hrz hiz (fun j => by
    rw [smoothlimit_laplace_split hf.continuous hs (z j)]
    dsimp only [r, i]
    ring)
  rw [smoothlimit_primeSum_split c hs]
  change smoothlimit_primeSum c (fun x => (r x : ℂ)) +
    Complex.I * smoothlimit_primeSum c (fun x => (i x : ℂ)) = _
  rw [hr, hi]
  unfold smoothlimit_rhs
  rw [htr, hzr, smoothlimit_laplace_split hf.continuous hs 1]
  dsimp only [r, i]
  ring

private theorem smoothlimit_primeSum_tendsto (c : ℕ → ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) :
    Tendsto (fun n => smoothlimit_primeSum c (smoothlimit_mollify a ha n f)) atTop
      (𝓝 (smoothlimit_primeSum c f)) := by
  have hsm (n : ℕ) : tsupport (smoothlimit_mollify a ha n f) ⊆ Iic (b + a / 2) :=
    (smoothlimit_mollify_support ha n hs).trans Icc_subset_Iic_self
  have hsf : tsupport f ⊆ Iic (b + a / 2) :=
    fun x hx => (hs hx).2.trans (by linarith)
  simp_rw [smoothlimit_primeSum_finite c (hsm _), smoothlimit_primeSum_finite c hsf]
  exact tendsto_finsetSum _ (fun j _ => (smoothlimit_mollify_tendsto ha hf (Real.log (j : ℝ))).const_mul (c j))

private theorem smoothlimit_laplace_tendsto {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) (z : ℂ) :
    Tendsto (fun n => smoothlimit_laplace (smoothlimit_mollify a ha n f) z) atTop
      (𝓝 (smoothlimit_laplace f z)) := by
  simp_rw [smoothlimit_laplace_mollify ha _ hf hs]
  simpa using (smoothlimit_multiplier_tendsto ha z).mul_const (smoothlimit_laplace f z)

private theorem smoothlimit_trivial_norm_le {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) (n j : ℕ) {z : ℂ}
    (hz : z.re ≤ -(2 * (j : ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_mollify a ha n f) z‖ ≤
      (∫ x : ℝ, ‖f x‖) * (Real.exp (-a)) ^ j := by
  let J : ℝ := ∫ x : ℝ, ‖f x‖
  have hz₀ : z.re ≤ 0 := hz.trans (neg_nonpos.mpr (by positivity))
  have hm : ‖smoothlimit_multiplier a ha n z‖ ≤ Real.exp (-z.re * (a / 2)) := by
    simpa only [abs_of_nonpos hz₀] using smoothlimit_multiplier_norm_le ha n z
  have hL : ‖smoothlimit_laplace f z‖ ≤ Real.exp (z.re * a) * J :=
    smoothlimit_laplace_norm_le hf (smoothlimit_compact hs) fun x hx =>
      mul_le_mul_of_nonpos_left (hs (subset_closure hx)).1 hz₀
  rw [smoothlimit_laplace_mollify ha n hf hs, norm_mul]
  calc
    _ ≤ Real.exp (-z.re * (a / 2)) * (Real.exp (z.re * a) * J) :=
      mul_le_mul hm hL (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (z.re * (a / 2)) * J := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-a * (j : ℝ)) * J :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        calc
          z.re * (a / 2) ≤ -(2 * (j : ℝ)) * (a / 2) :=
            mul_le_mul_of_nonneg_right hz (by positivity)
          _ = _ := by ring)) (integral_nonneg fun _ => norm_nonneg _)
    _ = _ := by rw [mul_comm, mul_comm (-a), Real.exp_nat_mul]

theorem smoothlimit_formula_of_summable {Z : Type*} {c : ℕ → ℂ} {p : ℂ} {t : ℕ → ℂ}
    {z m : Z → ℂ} (hreal : smoothlimit_real_formula c p t z m)
    (ht : ∀ j, (t j).re ≤ -(2 * (j : ℝ)))
    (hz : ∀ j, m j ≠ 0 → (z j).re = 1 / 2)
    {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b)
    (habs : Summable (fun j => ‖m j * smoothlimit_laplace f (z j)‖)) :
    smoothlimit_primeSum c f = smoothlimit_rhs p t z m f := by
  have hT : Tendsto (fun n => ∑' j, smoothlimit_laplace (smoothlimit_mollify a ha n f) (t j))
      atTop (𝓝 (∑' j, smoothlimit_laplace f (t j))) :=
    tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (Real.exp_nonneg (-a)) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))).mul_left
        (∫ x : ℝ, ‖f x‖))
      (fun j => smoothlimit_laplace_tendsto hf ha hs (t j))
      (Eventually.of_forall fun n j => smoothlimit_trivial_norm_le hf ha hs n j (ht j))
  have hZ : Tendsto (fun n => ∑' j, m j * smoothlimit_laplace (smoothlimit_mollify a ha n f) (z j))
      atTop (𝓝 (∑' j, m j * smoothlimit_laplace f (z j))) := by
    apply tendsto_tsum_of_dominated_convergence (habs.mul_left (Real.exp ((1 / 2) * (a / 2))))
    · exact fun j => (smoothlimit_laplace_tendsto hf ha hs (z j)).const_mul (m j)
    · apply Eventually.of_forall
      intro n j
      by_cases hj : m j = 0
      · simp [hj]
      · have hm := smoothlimit_multiplier_norm_le ha n (z j)
        rw [hz j hj, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
        rw [smoothlimit_laplace_mollify ha n hf hs, ← mul_left_comm, norm_mul]
        exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  have hlhs := smoothlimit_primeSum_tendsto c hf ha hs
  have hrhs : Tendsto (fun n => smoothlimit_rhs p t z m (smoothlimit_mollify a ha n f)) atTop
      (𝓝 (smoothlimit_rhs p t z m f)) :=
    (((smoothlimit_laplace_tendsto hf ha hs 1).const_mul p).sub hT).sub hZ
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n =>
    (smoothlimit_complex_formula hreal (smoothlimit_mollify_smooth ha n hf) (half_pos ha)
      (smoothlimit_mollify_support ha n hs)).symm)

def smoothlimit_ramp (u A B v x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (A - u))) * max 0 (min 1 ((v - x) / (v - B))) / max u x

def smoothlimit_window (u A B v τ x : ℝ) : ℂ :=
  (smoothlimit_ramp u A B v x : ℂ) *
    Complex.exp (-((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ))

private theorem smoothlimit_ramp_continuous {u : ℝ} (hu : 0 < u) (A B v : ℝ) :
    Continuous (smoothlimit_ramp u A B v) := by
  unfold smoothlimit_ramp
  exact (show Continuous (fun x => max 0 (min 1 ((x - u) / (A - u))) *
    max 0 (min 1 ((v - x) / (v - B)))) by fun_prop).div (by fun_prop)
    (fun x => ne_of_gt (hu.trans_le (le_max_left u x)))

theorem smoothlimit_window_continuous {u : ℝ} (hu : 0 < u) (A B v τ : ℝ) :
    Continuous (smoothlimit_window u A B v τ) := by
  have h := smoothlimit_ramp_continuous hu A B v
  unfold smoothlimit_window
  fun_prop

private theorem smoothlimit_ramp_zero_left {u A B v x : ℝ} (huA : u < A) (hx : x ≤ u) :
    smoothlimit_ramp u A B v x = 0 := by
  have h : (x - u) / (A - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  simp [smoothlimit_ramp, max_eq_left ((min_le_right _ _).trans h)]

private theorem smoothlimit_ramp_zero_right {u A B v x : ℝ} (hBv : B < v) (hx : v ≤ x) :
    smoothlimit_ramp u A B v x = 0 := by
  have h : (v - x) / (v - B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  simp [smoothlimit_ramp, max_eq_left ((min_le_right _ _).trans h)]

theorem smoothlimit_window_support {u A B v τ : ℝ} (huA : u < A) (hBv : B < v) :
    tsupport (smoothlimit_window u A B v τ) ⊆ Icc u v := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  refine ⟨le_of_not_gt (fun h => hx ?_), le_of_not_gt (fun h => hx ?_)⟩
  · simp [smoothlimit_window, smoothlimit_ramp_zero_left huA h.le]
  · simp [smoothlimit_window, smoothlimit_ramp_zero_right hBv h.le]

private theorem smoothlimit_ramp_left {u A B v x : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) (hx : x ∈ Icc u A) :
    smoothlimit_ramp u A B v x = (A - u)⁻¹ + (-(u / (A - u))) / x := by
  have h₁ : 0 ≤ (x - u) / (A - u) := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr huA).le
  have h₂ : (x - u) / (A - u) ≤ 1 := (div_le_one (sub_pos.mpr huA)).mpr (sub_le_sub_right hx.2 u)
  have h₃ : 1 ≤ (v - x) / (v - B) := (le_div_iff₀ (sub_pos.mpr hBv)).mpr (by linarith [hx.2])
  rw [smoothlimit_ramp, min_eq_right h₂, max_eq_right h₁, min_eq_left h₃,
    max_eq_right zero_le_one, mul_one, max_eq_right hx.1]
  field_simp [(sub_pos.mpr huA).ne', (hu.trans_le hx.1).ne']
  ring

private theorem smoothlimit_ramp_middle {u A B v x : ℝ} (huA : u < A)
    (hBv : B < v) (hx : x ∈ Icc A B) :
    smoothlimit_ramp u A B v x = 0 + 1 / x := by
  have h₁ : 1 ≤ (x - u) / (A - u) := (le_div_iff₀ (sub_pos.mpr huA)).mpr (by linarith [hx.1])
  have h₂ : 1 ≤ (v - x) / (v - B) := (le_div_iff₀ (sub_pos.mpr hBv)).mpr (by linarith [hx.2])
  simp [smoothlimit_ramp, min_eq_left h₁, min_eq_left h₂, max_eq_right (huA.le.trans hx.1)]

private theorem smoothlimit_ramp_right {u A B v x : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) (hx : x ∈ Icc B v) :
    smoothlimit_ramp u A B v x = -((v - B)⁻¹) + (v / (v - B)) / x := by
  have h₁ : 1 ≤ (x - u) / (A - u) := (le_div_iff₀ (sub_pos.mpr huA)).mpr (by linarith [hx.1])
  have h₂ : 0 ≤ (v - x) / (v - B) := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hBv).le
  have h₃ : (v - x) / (v - B) ≤ 1 := (div_le_one (sub_pos.mpr hBv)).mpr (by linarith [hx.1])
  have hux : u ≤ x := huA.le.trans (hAB.trans hx.1)
  rw [smoothlimit_ramp, min_eq_left h₁, max_eq_right zero_le_one, min_eq_right h₃,
    max_eq_right h₂, one_mul, max_eq_right hux]
  field_simp [(sub_pos.mpr hBv).ne', (hu.trans_le hux).ne']
  ring

private def smoothlimit_wave (ξ x : ℝ) : ℂ := Complex.exp ((ξ : ℂ) * Complex.I * (x : ℂ))

private theorem smoothlimit_wave_norm (ξ x : ℝ) : ‖smoothlimit_wave ξ x‖ = 1 := by
  rw [smoothlimit_wave, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem smoothlimit_wave_deriv (ξ x : ℝ) :
    HasDerivAt (smoothlimit_wave ξ) (((ξ : ℂ) * Complex.I) * smoothlimit_wave ξ x) x := by
  unfold smoothlimit_wave
  let k : ℂ := (ξ : ℂ) * Complex.I
  simpa only [smoothlimit_wave, k, Function.comp_apply, mul_comm (Complex.exp _)] using
    ((Complex.hasDerivAt_exp (k * (x : ℂ))).comp (x : ℂ)
      (hasDerivAt_const_mul k)).comp_ofReal

private theorem smoothlimit_interval_integrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable g volume a b :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

private theorem smoothlimit_wave_ibp {a b ξ : ℝ} (hab : a ≤ b) {g d : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (d x) x)
    (hc : ContinuousOn d (Icc a b)) :
    ((ξ : ℂ) * Complex.I) * (∫ x in a..b, (g x : ℂ) * smoothlimit_wave ξ x) =
      (g b : ℂ) * smoothlimit_wave ξ b - (g a : ℂ) * smoothlimit_wave ξ a -
      ∫ x in a..b, (d x : ℂ) * smoothlimit_wave ξ x := by
  let k : ℂ := (ξ : ℂ) * Complex.I
  have hw : Continuous (smoothlimit_wave ξ) := by unfold smoothlimit_wave; fun_prop
  have hgc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hG : ContinuousOn (fun x => (g x : ℂ) * smoothlimit_wave ξ x) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hgc).mul hw.continuousOn
  have hD : ContinuousOn (fun x => (d x : ℂ) * smoothlimit_wave ξ x) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hc).mul hw.continuousOn
  have hKG : ContinuousOn (fun x => k * ((g x : ℂ) * smoothlimit_wave ξ x)) (Icc a b) :=
    continuousOn_const.mul hG
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := fun x => (g x : ℂ) * smoothlimit_wave ξ x)
    (f' := fun x => (d x : ℂ) * smoothlimit_wave ξ x + k * ((g x : ℂ) * smoothlimit_wave ξ x))
    (fun x hx => by
      rw [uIcc_of_le hab] at hx
      convert ((hg x hx).ofReal_comp.mul (smoothlimit_wave_deriv ξ x)) using 1
      dsimp only [k]
      ring)
    (smoothlimit_interval_integrable hab (hD.add hKG))
  rw [intervalIntegral.integral_add (smoothlimit_interval_integrable hab hD)
    (smoothlimit_interval_integrable hab hKG),
    intervalIntegral.integral_const_mul] at hInt
  exact eq_sub_of_add_eq (by simpa only [add_comm] using hInt)

private theorem smoothlimit_wave_integral_norm {a b ξ : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ‖∫ x in a..b, (g x : ℂ) * smoothlimit_wave ξ x‖ ≤ ∫ x in a..b, |g x| := by
  simpa only [norm_mul, smoothlimit_wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := fun x => (g x : ℂ) * smoothlimit_wave ξ x) hab

private def smoothlimit_piece (k q x : ℝ) : ℝ := k + q / x

private def smoothlimit_piece_d (q x : ℝ) : ℝ := -q / x ^ 2

private def smoothlimit_piece_dd (q x : ℝ) : ℝ := 2 * q / x ^ 3

private theorem smoothlimit_piece_deriv (k q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (smoothlimit_piece k q) (smoothlimit_piece_d q x) x := by
  convert (hasDerivAt_inv hx.ne').const_mul q |>.const_add k using 1
  · ext y
    simp [smoothlimit_piece, div_eq_mul_inv]
  · simp [smoothlimit_piece_d, div_eq_mul_inv]

private theorem smoothlimit_piece_d_deriv (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (smoothlimit_piece_d q) (smoothlimit_piece_dd q x) x := by
  convert (hasDerivAt_const x (-q)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx.ne') using 1
  · ext y
    rfl
  · simp [smoothlimit_piece_dd]
    field_simp [hx.ne']

private theorem smoothlimit_integral_abs_of_sign {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (h : (∀ x ∈ Icc a b, 0 ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ 0)) :
    (∫ x in a..b, |f x|) = |∫ x in a..b, f x| := by
  rcases h with hpos | hneg
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab hpos)]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonneg (hpos x (uIcc_of_le hab ▸ hx)))
  · have hn : 0 ≤ ∫ x in a..b, -f x :=
      intervalIntegral.integral_nonneg hab (fun x hx => neg_nonneg.mpr (hneg x hx))
    rw [intervalIntegral.integral_neg, neg_nonneg] at hn
    rw [abs_of_nonpos hn, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonpos (hneg x (uIcc_of_le hab ▸ hx)))

private theorem smoothlimit_piece_variation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k q : ℝ) :
    (∫ x in a..b, |smoothlimit_piece_d q x|) =
      |smoothlimit_piece k q b - smoothlimit_piece k q a| := by
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (smoothlimit_piece k q) (smoothlimit_piece_d q x) x :=
    smoothlimit_piece_deriv k q (ha.trans_le ((uIcc_of_le hab ▸ hx).1))
  have hcd : ContinuousOn (smoothlimit_piece_d q) (uIcc a b) := by
    unfold smoothlimit_piece_d
    exact continuousOn_const.div (continuous_pow 2).continuousOn
      (fun x hx => show x ^ 2 ≠ 0 from pow_ne_zero 2 (ha.trans_le ((uIcc_of_le hab ▸ hx).1)).ne')
  rw [smoothlimit_integral_abs_of_sign hab, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcd.intervalIntegrable]
  rcases le_or_gt q 0 with hq | hq
  · exact Or.inl (fun x _ => div_nonneg (neg_nonneg.mpr hq) (sq_nonneg x))
  · exact Or.inr (fun x _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (sq_nonneg x))

private theorem smoothlimit_piece_d_bound {a b ξ : ℝ} (ha : 0 < a) (hab : a ≤ b) (q : ℝ) :
    |ξ| * ‖∫ x in a..b, (smoothlimit_piece_d q x : ℂ) * smoothlimit_wave ξ x‖ ≤
      2 * (|q| / a ^ 2) := by
  let d := smoothlimit_piece_d q
  let e := smoothlimit_piece_dd q
  have hbd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt d (e x) x :=
    smoothlimit_piece_d_deriv q (ha.trans_le hx.1)
  have hce : ContinuousOn e (Icc a b) := by
    unfold e smoothlimit_piece_dd
    exact continuousOn_const.div (continuous_pow 3).continuousOn
      (fun x hx => show x ^ 3 ≠ 0 from pow_ne_zero 3 (ha.trans_le hx.1).ne')
  have hInt : (∫ x in a..b, |e x|) = |d b - d a| := by
    rw [smoothlimit_integral_abs_of_sign hab, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hbd x (uIcc_of_le hab ▸ hx)) (smoothlimit_interval_integrable hab hce)]
    rcases le_or_gt 0 q with hq | hq
    · exact Or.inl (fun x hx => div_nonneg (by positivity) (pow_nonneg (ha.le.trans hx.1) _))
    · exact Or.inr (fun x hx => div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hq.le) (pow_nonneg (ha.le.trans hx.1) _))
  have hb : 0 < b := ha.trans_le hab
  have hneg : 0 ≤ a⁻¹ ^ 2 - b⁻¹ ^ 2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (inv_nonneg.mpr hb.le) (inv_anti₀ ha hab) 2)
  have he : |d b - d a| = |q| / a ^ 2 - |q| / b ^ 2 := by
    have heq : d b - d a = q * (a⁻¹ ^ 2 - b⁻¹ ^ 2) := by
      simp only [d, smoothlimit_piece_d, div_eq_mul_inv, inv_pow]
      ring
    rw [heq, abs_mul, abs_of_nonneg hneg]
    simp [div_eq_mul_inv, inv_pow, mul_sub]
  have hmul : ‖(ξ : ℂ) * Complex.I‖ = |ξ| := by simp [Real.norm_eq_abs]
  calc
    _ = ‖((ξ : ℂ) * Complex.I) * (∫ x in a..b, (d x : ℂ) * smoothlimit_wave ξ x)‖ := by rw [norm_mul, hmul]
    _ = ‖(d b : ℂ) * smoothlimit_wave ξ b - (d a : ℂ) * smoothlimit_wave ξ a -
        ∫ x in a..b, (e x : ℂ) * smoothlimit_wave ξ x‖ := by rw [smoothlimit_wave_ibp hab hbd hce]
    _ ≤ (|d b| + |d a|) + (∫ x in a..b, |e x|) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (smoothlimit_wave_integral_norm hab e))
      simpa only [norm_mul, smoothlimit_wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] using
        norm_sub_le ((d b : ℂ) * smoothlimit_wave ξ b) ((d a : ℂ) * smoothlimit_wave ξ a)
    _ = _ := by
      rw [hInt, he]
      simp only [d, smoothlimit_piece_d, abs_div, abs_neg, abs_pow, abs_of_pos ha, abs_of_pos hb]
      ring

theorem smoothlimit_window_laplace_eq {u A B v τ : ℝ} (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    smoothlimit_laplace (smoothlimit_window u A B v τ) ρ =
      ∫ x in u..v, (smoothlimit_ramp u A B v x : ℂ) *
        Complex.exp (((ρ.im - τ : ℝ) : ℂ) * Complex.I * (x : ℂ)) := by
  have huv : u ≤ v := huA.le.trans (hAB.trans hBv.le)
  let g : ℝ → ℂ := fun x => (smoothlimit_ramp u A B v x : ℂ) * smoothlimit_wave (ρ.im - τ) x
  change smoothlimit_laplace (smoothlimit_window u A B v τ) ρ = ∫ x in u..v, g x
  rw [smoothlimit_laplace, intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
    calc
      ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im _).symm
      _ = _ := by rw [hρ]; push_cast; norm_num
  have hexp : -((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ) + ρ * (x : ℂ) =
      ((ρ.im - τ : ℝ) : ℂ) * Complex.I * (x : ℂ) := by
    calc
      _ = -((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ) +
        ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) * (x : ℂ) := by nth_rw 1 [he]
      _ = _ := by push_cast; ring
  by_cases hx : x ∈ Icc u v
  · rw [indicator_of_mem hx]
    change smoothlimit_window u A B v τ x * Complex.exp (ρ * (x : ℂ)) = g x
    rw [smoothlimit_window, mul_assoc, ← Complex.exp_add, hexp]
    rfl
  · have hz : smoothlimit_ramp u A B v x = 0 := by
      by_cases hxu : u ≤ x
      · exact smoothlimit_ramp_zero_right hBv (le_of_lt (lt_of_not_ge fun h => hx ⟨hxu, h⟩))
      · exact smoothlimit_ramp_zero_left huA (le_of_lt (lt_of_not_ge hxu))
    rw [indicator_of_notMem hx]
    simp [smoothlimit_window, hz]

private theorem smoothlimit_ramp_integral_le {u A B v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ x in u..v, |smoothlimit_ramp u A B v x|) ≤ Real.log (v / u) := by
  rw [← integral_inv_of_pos hu (hu.trans_le huv)]
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc u v) :=
    continuousOn_id.inv₀ (fun x hx => (hu.trans_le hx.1).ne')
  apply intervalIntegral.integral_mono_on huv ((smoothlimit_ramp_continuous hu A B v).abs.intervalIntegrable u v)
    (smoothlimit_interval_integrable huv hi)
  intro x hx
  change |smoothlimit_ramp u A B v x| ≤ x⁻¹
  have hx₀ := hu.trans_le hx.1
  have hf : ∀ y : ℝ, 0 ≤ max 0 (min 1 y) ∧ max 0 (min 1 y) ≤ 1 :=
    fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨hl, hl₁⟩ := hf ((x - u) / (A - u))
  obtain ⟨hr, hr₁⟩ := hf ((v - x) / (v - B))
  rw [smoothlimit_ramp, max_eq_right hx.1, abs_of_nonneg (div_nonneg (mul_nonneg hl hr) hx₀.le), ← one_div]
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul hl₁ hr₁ hr zero_le_one) hx₀.le

private def smoothlimit_osc (ξ a b : ℝ) (g : ℝ → ℝ) : ℂ :=
  ∫ x in a..b, (g x : ℂ) * smoothlimit_wave ξ x

private theorem smoothlimit_abs_sub_three {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |1 / a - 0| + |1 / b - 1 / a| + |0 - 1 / b| = 2 / a := by
  have hb := ha.trans_le hab
  have h := one_div_le_one_div_of_le ha hab
  rw [sub_zero, zero_sub, abs_of_nonneg (by positivity : 0 ≤ 1 / a),
    abs_of_nonpos (sub_nonpos.mpr h), abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / b)]
  ring

private theorem smoothlimit_second_charge {u A B v : ℝ} (hu : 0 < u)
    (huA : u < A) (hAB : A ≤ B) (hBv : B < v) :
    2 * (|-(u / (A - u))| / u ^ 2) + 2 * (|(1 : ℝ)| / A ^ 2) +
      2 * (|v / (v - B)| / B ^ 2) ≤ (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2 := by
  have hA := hu.trans huA
  have hB := hA.trans_le hAB
  have hl := sub_pos.mpr huA
  have hr := sub_pos.mpr hBv
  have hv := hB.trans hBv
  rw [abs_neg, abs_of_pos (div_pos hu hl), abs_one, abs_of_pos (div_pos hv hr)]
  have he : v / (v - B) / B ^ 2 = 1 / (v - B) / B + 1 / B ^ 2 := by
    field_simp [hr.ne', hB.ne']
    ring
  have hL : u / (A - u) / u ^ 2 = 1 / (A - u) / u := by
    field_simp [hl.ne', hu.ne']
  rw [he, hL]
  have hmid : 1 / A ^ 2 ≤ 1 / u ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hu)
    (pow_le_pow_left₀ hu.le huA.le 2)
  have hright : 1 / B ^ 2 ≤ 1 / u ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hu)
    (pow_le_pow_left₀ hu.le (huA.le.trans hAB) 2)
  have hwidth : 1 / (v - B) / B ≤ 1 / (v - B) / u :=
    div_le_div_of_nonneg_left (by positivity) hu (huA.le.trans hAB)
  rw [add_div, show 2 / (A - u) = 2 * (1 / (A - u)) by ring,
    show 2 / (v - B) = 2 * (1 / (v - B)) by ring, mul_div_assoc, mul_div_assoc]
  linarith only [hmid, hright, hwidth, show 0 ≤ 1 / u ^ 2 by positivity,
    show 5 / u ^ 2 = 5 * (1 / u ^ 2) by ring]

set_option maxHeartbeats 600000 in
theorem smoothlimit_window_envelopes {u A B v τ : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    let W := ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖
    let r := |ρ.im - τ|
    W ≤ Real.log (v / u) ∧ r * W ≤ 2 / u ∧
      r ^ 2 * W ≤ (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2 := by
  intro W r
  let ξ := ρ.im - τ
  let L := smoothlimit_laplace (smoothlimit_window u A B v τ) ρ
  let g := smoothlimit_ramp u A B v
  let kL := (A - u)⁻¹
  let qL := -(u / (A - u))
  let kR := -((v - B)⁻¹)
  let qR := v / (v - B)
  let gL := smoothlimit_piece kL qL
  let gM := smoothlimit_piece 0 1
  let gR := smoothlimit_piece kR qR
  let dL := smoothlimit_piece_d qL
  let dM := smoothlimit_piece_d 1
  let dR := smoothlimit_piece_d qR
  let J := smoothlimit_osc ξ u A dL + smoothlimit_osc ξ A B dM + smoothlimit_osc ξ B v dR
  let K : ℂ := (ξ : ℂ) * Complex.I
  have huv := huA.le.trans (hAB.trans hBv.le)
  have hA := hu.trans huA
  have hB := hA.trans_le hAB
  have hL : L = smoothlimit_osc ξ u v g := smoothlimit_window_laplace_eq huA hAB hBv hρ
  have hleft : EqOn g gL (Icc u A) := fun _ hx => smoothlimit_ramp_left hu huA hAB hBv hx
  have hmid : EqOn g gM (Icc A B) := fun _ hx => smoothlimit_ramp_middle huA hBv hx
  have hright : EqOn g gR (Icc B v) := fun _ hx => smoothlimit_ramp_right hu huA hAB hBv hx
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (g x : ℂ) * smoothlimit_wave ξ x) volume a b := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp (smoothlimit_ramp_continuous hu A B v)).mul
      (by unfold smoothlimit_wave; fun_prop)
  have hseg {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : EqOn g f (Icc a b)) :
      smoothlimit_osc ξ a b g = smoothlimit_osc ξ a b f := by
    apply intervalIntegral.integral_congr
    intro x hx
    change (g x : ℂ) * smoothlimit_wave ξ x = (f x : ℂ) * smoothlimit_wave ξ x
    rw [hf (uIcc_of_le hab ▸ hx)]
  have hsplit : L = smoothlimit_osc ξ u A gL + smoothlimit_osc ξ A B gM + smoothlimit_osc ξ B v gR := by
    rw [hL, ← hseg huA.le hleft, ← hseg hAB hmid, ← hseg hBv.le hright]
    unfold smoothlimit_osc
    rw [intervalIntegral.integral_add_adjacent_intervals (hi u A) (hi A B),
      intervalIntegral.integral_add_adjacent_intervals (hi u B) (hi B v)]
  have hEnd₁ : gL u = 0 := (hleft ⟨le_rfl, huA.le⟩).symm.trans (smoothlimit_ramp_zero_left huA le_rfl)
  have hEnd₂ : gL A = 1 / A := by
    calc
      _ = g A := (hleft ⟨huA.le, le_rfl⟩).symm
      _ = 1 / A := by
        simpa only [gM, smoothlimit_piece, zero_add] using hmid (show A ∈ Icc A B from ⟨le_rfl, hAB⟩)
  have hEnd₃ : gR B = 1 / B := by
    calc
      _ = g B := (hright ⟨le_rfl, hBv.le⟩).symm
      _ = 1 / B := by
        simpa only [gM, smoothlimit_piece, zero_add] using hmid (show B ∈ Icc A B from ⟨hAB, le_rfl⟩)
  have hEnd₄ : gR v = 0 := (hright ⟨hBv.le, le_rfl⟩).symm.trans (smoothlimit_ramp_zero_right hBv le_rfl)
  have hdc {a b q : ℝ} (ha : 0 < a) : ContinuousOn (smoothlimit_piece_d q) (Icc a b) := by
    unfold smoothlimit_piece_d
    exact continuousOn_const.div (continuous_pow 2).continuousOn
      (fun x hx => show x ^ 2 ≠ 0 from pow_ne_zero 2 (ha.trans_le hx.1).ne')
  have hIBP {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k q : ℝ) :
      K * smoothlimit_osc ξ a b (smoothlimit_piece k q) =
        (smoothlimit_piece k q b : ℂ) * smoothlimit_wave ξ b -
          (smoothlimit_piece k q a : ℂ) * smoothlimit_wave ξ a -
          smoothlimit_osc ξ a b (smoothlimit_piece_d q) :=
    smoothlimit_wave_ibp hab (fun x hx => smoothlimit_piece_deriv k q (ha.trans_le hx.1)) (hdc ha)
  have he : K * L = -J := by
    rw [hsplit, mul_add, mul_add]
    change K * smoothlimit_osc ξ u A (smoothlimit_piece kL qL) +
      K * smoothlimit_osc ξ A B (smoothlimit_piece 0 1) +
      K * smoothlimit_osc ξ B v (smoothlimit_piece kR qR) = -J
    rw [hIBP hu huA.le, hIBP hA hAB, hIBP hB hBv.le]
    change (↑(gL A) : ℂ) * _ - (↑(gL u) : ℂ) * _ - _ +
      ((↑(gM B) : ℂ) * _ - (↑(gM A) : ℂ) * _ - _) +
      ((↑(gR v) : ℂ) * _ - (↑(gR B) : ℂ) * _ - _) = _
    rw [hEnd₁, hEnd₂, hEnd₃, hEnd₄]
    simp only [J, gM, smoothlimit_piece, zero_add]
    push_cast
    ring
  have hnormK : ‖K‖ = r := by
    change ‖(ξ : ℂ) * Complex.I‖ = |ξ|
    simp [Real.norm_eq_abs]
  have hnorm : r * W = ‖J‖ := by
    change r * ‖L‖ = _
    rw [← hnormK, ← norm_mul, he, norm_neg]
  have htriangle : ‖J‖ ≤ ‖smoothlimit_osc ξ u A dL‖ + ‖smoothlimit_osc ξ A B dM‖ +
      ‖smoothlimit_osc ξ B v dR‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  constructor
  · change ‖L‖ ≤ _
    rw [hL]
    exact (smoothlimit_wave_integral_norm huv g).trans (smoothlimit_ramp_integral_le hu huv)
  constructor
  · rw [hnorm]
    refine htriangle.trans ((add_le_add (add_le_add (smoothlimit_wave_integral_norm huA.le dL)
      (smoothlimit_wave_integral_norm hAB dM)) (smoothlimit_wave_integral_norm hBv.le dR)).trans ?_)
    rw [smoothlimit_piece_variation hu huA.le kL qL, smoothlimit_piece_variation hA hAB 0 1,
      smoothlimit_piece_variation hB hBv.le kR qR]
    change |gL A - gL u| + |gM B - gM A| + |gR v - gR B| ≤ _
    rw [hEnd₁, hEnd₂, hEnd₃, hEnd₄]
    simp only [gM, smoothlimit_piece, zero_add]
    rw [smoothlimit_abs_sub_three hA hAB]
    exact div_le_div_of_nonneg_left (by norm_num) hu huA.le
  · calc
      _ = r * (r * W) := by ring
      _ = r * ‖J‖ := by rw [hnorm]
      _ ≤ r * (‖smoothlimit_osc ξ u A dL‖ + ‖smoothlimit_osc ξ A B dM‖ +
          ‖smoothlimit_osc ξ B v dR‖) := mul_le_mul_of_nonneg_left htriangle (abs_nonneg _)
      _ ≤ 2 * (|qL| / u ^ 2) + 2 * (|(1 : ℝ)| / A ^ 2) + 2 * (|qR| / B ^ 2) := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (smoothlimit_piece_d_bound hu huA.le qL)
          (smoothlimit_piece_d_bound hA hAB 1)) (smoothlimit_piece_d_bound hB hBv.le qR)
      _ ≤ _ := smoothlimit_second_charge hu huA hAB hBv

theorem smoothlimit_window_quadratic_decay {u A B v τ : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      (Real.log (v / u) + (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2) /
        (1 + |ρ.im - τ| ^ 2) := by
  obtain ⟨h₀, _, h₂⟩ := smoothlimit_window_envelopes (τ := τ) hu huA hAB hBv hρ
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_add, mul_one, mul_comm ‖smoothlimit_laplace _ _‖]
  linarith only [h₀, h₂]

def smoothlimit_gm_coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

def smoothlimit_gm_multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ := by
  classical
  exact if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then (analyticOrderNatAt χ.LFunction z : ℂ) else 0

theorem smoothlimit_gm_term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℂ → ℂ) (z : ℂ) :
    smoothlimit_gm_multiplicity χ z * W z = GoldbachR581.dirichletCriticalZeroTerm χ W z := by
  classical
  by_cases hs : z.re ∈ Ioo (0 : ℝ) 1
  · have hne : z ≠ 1 := fun e => by simpa [e] using hs.2
    have ha := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (Or.inl hne)
    have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
    have ho : analyticOrderAt χ.LFunction z ≠ ⊤ := by
      intro he
      apply hm
      rw [ha.meromorphicOrderAt_eq, he]
      rfl
    have hn : GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
      apply WithTop.coe_injective
      rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt ho]
      simp
    by_cases hz : χ.LFunction z = 0
    · rw [smoothlimit_gm_multiplicity, ite_eq_left ⟨hs.1, hs.2, hz⟩,
        GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hs, hn, Int.cast_natCast]
    · have h0 : analyticOrderAt χ.LFunction z = 0 := ha.analyticOrderAt_eq_zero.2 hz
      simp [smoothlimit_gm_multiplicity, hz, GoldbachR581.dirichletCriticalZeroTerm, hs, hn,
        analyticOrderNatAt, h0]
  · simp [smoothlimit_gm_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs,
      show ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) from fun h => hs ⟨h.1, h.2.1⟩]

private theorem smoothlimit_gm_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    smoothlimit_real_formula (smoothlimit_gm_coefficient χ) (if q = 1 then 1 else 0)
      (GoldbachR581.dirichletTrivialZero χ) id (smoothlimit_gm_multiplicity χ) := by
  intro f hf a b ha hs
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have ht := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero χ
    (hf.continuous.integrable_of_hasCompactSupport hc)
    (subset_closure.trans (hs.trans Icc_subset_Ici_self)) ha).of_norm
  have hz := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero χ hf hs).of_norm
  have he := GoldbachR581.mangoldtSum_eq_full_zero_sums hχ hf hs ha
  simp only [smoothlimit_rhs, id_eq]
  change GoldbachR581.mangoldtSum χ f =
      (if q = 1 then (1 : ℂ) else 0) * GoldbachR581.laplaceTransform f 1 -
        (∑' j, GoldbachR581.laplaceTransform f (GoldbachR581.dirichletTrivialZero χ j)) -
        (∑' z, smoothlimit_gm_multiplicity χ z * GoldbachR581.laplaceTransform f z) ∧ _ ∧ _
  simp_rw [smoothlimit_gm_term_eq]
  refine ⟨?_, ht, hz⟩
  by_cases hq : q = 1 <;> simpa [hq] using he

private theorem smoothlimit_gm_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) :
    (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2 * (j : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

def smoothlimit_grh : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

theorem smoothlimit_gm_line {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hρ : 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0) : ρ.re = 1 / 2 :=
  GoldbachR581.Triangular.re_eq_half_of_grh hgrh hχ hρ.1 hρ.2.1 hρ.2.2

private def smoothlimit_majorant (H₀ H₁ H₂ r : ℝ) : ℝ :=
  if r = 0 then H₀ else min H₀ (min (H₁ / r) (H₂ / r ^ 2))

theorem smoothlimit_gm_window_charge {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {u A B v : ℝ} (hu : 0 < u)
    (huA : u < A) (hAB : A ≤ B) (hBv : B < v) (τ : ℝ) :
    let f := smoothlimit_window u A B v τ
    let F := fun ρ : ℂ => ‖GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace f) ρ‖
    Summable F ∧ (∑' ρ, F ρ) ≤ spectrum_bound (q : ℝ) τ (Real.log (v / u)) (2 / u)
      ((2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2) := by
  classical
  intro f F
  let H₀ := Real.log (v / u)
  let H₁ := 2 / u
  let H₂ := (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2
  let K := smoothlimit_majorant H₀ H₁ H₂
  have huv : u < v := huA.trans_le (hAB.trans hBv.le)
  have h₀ : 0 < H₀ := Real.log_pos ((one_lt_div hu).mpr huv)
  have h₁ : 0 < H₁ := by dsimp [H₁]; positivity
  have h₂ : 0 < H₂ := by
    dsimp [H₂]
    have hl := sub_pos.mpr huA
    have hr := sub_pos.mpr hBv
    positivity
  have hK (r : ℝ) (hr : 0 ≤ r) : 0 ≤ K r := by
    unfold K smoothlimit_majorant
    split_ifs
    · exact h₀.le
    · exact le_min h₀.le (le_min (div_nonneg h₁.le hr) (div_nonneg h₂.le (sq_nonneg r)))
  have hK₀ (r : ℝ) (_ : 0 ≤ r) : K r ≤ H₀ := by
    by_cases hr : r = 0
    · simp [K, smoothlimit_majorant, hr]
    · dsimp only [K, smoothlimit_majorant]
      rw [ite_eq_right hr]
      exact min_le_left _ _
  have hK₁ (r : ℝ) (hr : 0 < r) : K r ≤ H₁ / r := by
    dsimp only [K, smoothlimit_majorant]
    rw [ite_eq_right hr.ne']
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hK₂ (r : ℝ) (hr : 0 < r) : K r ≤ H₂ / r ^ 2 := by
    dsimp only [K, smoothlimit_majorant]
    rw [ite_eq_right hr.ne']
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hs, hb⟩ := spectrum_weighted_tsum_le χ hχ τ K h₀ h₁ h₂ hK hK₀ hK₁ hK₂
  let S : Set ℂ := {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0}
  let G : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ) * K |ρ.im - τ|
  have hG : Summable (S.indicator G) := (summable_subtype_iff_indicator (s := S)).mp hs
  have hle (ρ : ℂ) : F ρ ≤ S.indicator G ρ := by
    by_cases hρ : ρ ∈ S
    · have ⟨hF₀, hF₁, hF₂⟩ := smoothlimit_window_envelopes (τ := τ) hu huA hAB hBv
        (smoothlimit_gm_line hgrh hχ hρ)
      let r := |ρ.im - τ|
      have hW : ‖smoothlimit_laplace f ρ‖ ≤ K r := by
        by_cases hr : r = 0
        · simpa [K, smoothlimit_majorant, hr] using hF₀
        · have hp : 0 < r := lt_of_le_of_ne (abs_nonneg _) (fun he => hr he.symm)
          dsimp only [K, smoothlimit_majorant]
          rw [ite_eq_right hr]
          refine le_min hF₀ (le_min ?_ ?_)
          · apply (le_div_iff₀ hp).2
            simpa only [mul_comm] using hF₁
          · apply (le_div_iff₀ (sq_pos_of_pos hp)).2
            simpa only [mul_comm] using hF₂
      rw [indicator_of_mem hρ]
      dsimp only [F, G]
      have hroot : 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0 := hρ
      rw [← smoothlimit_gm_term_eq, smoothlimit_gm_multiplicity, ite_eq_left hroot, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    · rw [indicator_of_notMem hρ]
      dsimp only [F]
      have hroot : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0) := hρ
      rw [← smoothlimit_gm_term_eq, smoothlimit_gm_multiplicity, ite_eq_right hroot, zero_mul, norm_zero]
  have hsF : Summable F := hG.of_nonneg_of_le (fun ρ => norm_nonneg _) hle
  refine ⟨hsF, (hsF.tsum_le_tsum hle hG).trans ?_⟩
  rw [← tsum_subtype]
  exact hb

theorem smoothlimit_gm_continuous_formula {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {w : ℝ → ℂ} (hw : Continuous w)
    {a b : ℝ} (ha : 0 < a) (hws : tsupport w ⊆ Icc a b)
    (habs : Summable (fun ρ : ℂ => ‖GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace w) ρ‖)) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) w =
      (if q = 1 then smoothlimit_laplace w 1 else 0) -
        (∑' j, smoothlimit_laplace w (GoldbachR581.dirichletTrivialZero χ j)) -
        ∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace w) ρ := by
  classical
  have hzero (ρ : ℂ) (hρ : smoothlimit_gm_multiplicity χ ρ ≠ 0) : ρ.re = 1 / 2 := by
    apply smoothlimit_gm_line hgrh hχ
    by_contra h
    exact hρ (by simp [smoothlimit_gm_multiplicity, h])
  have hs : Summable (fun ρ : ℂ => ‖smoothlimit_gm_multiplicity χ ρ * smoothlimit_laplace w (id ρ)‖) := by
    simp_rw [id_eq, smoothlimit_gm_term_eq]
    exact habs
  have he := smoothlimit_formula_of_summable (smoothlimit_gm_real hχ) (smoothlimit_gm_trivial χ)
    hzero hw ha hws hs
  unfold smoothlimit_rhs at he
  simp_rw [id_eq, smoothlimit_gm_term_eq] at he
  by_cases hq : q = 1 <;> simpa [hq] using he

theorem smoothlimit_gm_window_formula {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {u A B v : ℝ} (hu : 0 < u)
    (huA : u < A) (hAB : A ≤ B) (hBv : B < v) (τ : ℝ) :
    let w := smoothlimit_window u A B v τ
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) w =
      (if q = 1 then smoothlimit_laplace w 1 else 0) -
        (∑' j, smoothlimit_laplace w (GoldbachR581.dirichletTrivialZero χ j)) -
        ∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace w) ρ :=
  smoothlimit_gm_continuous_formula hgrh hχ (smoothlimit_window_continuous hu A B v τ) hu
    (smoothlimit_window_support huA hBv) (smoothlimit_gm_window_charge hgrh hχ hu huA hAB hBv τ).1

end SmoothingLimit

end
end
