import Mathlib

open MeasureTheory Filter

private lemma expo_exp_integrable_and_integral {t c : ℝ} (ht : 0 < t) (hc : c < t⁻¹) :
    let expo_t : Measure ℝ :=
      (volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal (t⁻¹ * Real.exp (-t⁻¹ * x))
    Integrable (fun x : ℝ => Real.exp (c * x)) expo_t ∧
    (∫ x, Real.exp (c * x) ∂expo_t) = 1 / (1 - c * t) := by
  intro expo_t
  have hrate : 0 < t⁻¹ - c := sub_pos.mpr hc
  let densNN : ℝ → NNReal := fun x => ⟨t⁻¹ * Real.exp (-t⁻¹ * x), by positivity⟩
  have hdens_eq : (fun x : ℝ => ENNReal.ofReal (t⁻¹ * Real.exp (-t⁻¹ * x))) = fun x => (densNN x : ENNReal) := by
    ext x
    exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
  have hdens_meas : Measurable densNN :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable.subtype_mk
  have hprod_eq : ∀ x : ℝ,
      t⁻¹ * Real.exp (-t⁻¹ * x) * Real.exp (c * x) = t⁻¹ * Real.exp (-(t⁻¹ - c) * x) := by
    intro x
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_base : IntegrableOn (fun x : ℝ => Real.exp (-(t⁻¹ - c) * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint_scaled : Integrable (fun x : ℝ => (densNN x : ℝ) * Real.exp (c * x))
      (volume.restrict (Set.Ioi 0)) := by
    have h1 := hint_base.const_mul t⁻¹
    exact h1.congr (ae_of_all _ fun x => (hprod_eq x).symm)
  have hint : Integrable (fun x : ℝ => Real.exp (c * x)) expo_t := by
    change Integrable (fun x : ℝ => Real.exp (c * x)) ((volume.restrict (Set.Ioi 0)).withDensity _)
    rw [hdens_eq, integrable_withDensity_iff_integrable_smul₀ hdens_meas.aemeasurable]
    exact hint_scaled.congr (ae_of_all _ fun x => rfl)
  refine ⟨hint, ?_⟩
  change (∫ x, Real.exp (c * x) ∂((volume.restrict (Set.Ioi 0)).withDensity _)) = _
  rw [hdens_eq, integral_withDensity_eq_integral_smul₀ hdens_meas.aemeasurable]
  have hcongr : (∫ x in Set.Ioi (0 : ℝ), densNN x • Real.exp (c * x)) =
      t⁻¹ * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(t⁻¹ - c) * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (t⁻¹ * Real.exp (-t⁻¹ * x)) * Real.exp (c * x) = t⁻¹ * Real.exp (-(t⁻¹ - c) * x)
    exact hprod_eq x
  rw [hcongr, integral_exp_mul_Ioi (by linarith : -(t⁻¹ - c) < 0) 0]
  have hne : t ≠ 0 := ne_of_gt ht
  have hne2 : 1 - c * t ≠ 0 := by
    have : c * t < 1 := by
      have := mul_lt_mul_of_pos_right hc ht
      rwa [inv_mul_cancel₀ hne] at this
    linarith
  have hne3 : t⁻¹ - c ≠ 0 := ne_of_gt hrate
  simp only [mul_zero, Real.exp_zero]
  field_simp [hne, hne2, hne3]

private lemma integrable_cut_expo {t U D : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) :
    let expo_t : Measure ℝ :=
      (volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal (t⁻¹ * Real.exp (-t⁻¹ * x))
    Integrable (fun x : ℝ => if 100 < x ∧ x ≤ U then f x else -D) expo_t := by
  intro expo_t
  have hconst_int : Integrable (fun _ : ℝ => (1 : ℝ)) expo_t := by
    have h1 := (expo_exp_integrable_and_integral (t := t) (c := 0) ht (inv_pos.mpr ht)).1
    exact h1.congr (ae_of_all _ fun x => by simp)
  have hcomp : IsCompact (Set.Icc (100 : ℝ) (max 100 U)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  have hmeas : AEStronglyMeasurable (fun x : ℝ => if 100 < x ∧ x ≤ U then f x else -D) expo_t :=
    (Measurable.ite (measurableSet_Ioc (a := 100) (b := U)) hf.measurable measurable_const).aestronglyMeasurable
  refine Integrable.mono' (hconst_int.const_mul (max M |D|)) hmeas (ae_of_all _ fun x => ?_)
  simp only [mul_one, Real.norm_eq_abs]
  split_ifs with hx
  · have hmem : x ∈ Set.Icc (100 : ℝ) (max 100 U) :=
      ⟨hx.1.le, hx.2.trans (le_max_right 100 U)⟩
    have hfx := hM x hmem
    rw [Real.norm_eq_abs] at hfx
    exact hfx.trans (le_max_left M |D|)
  · rw [abs_neg]
    exact le_max_right M |D|

private lemma poly_exp_decay {A B ε : ℝ} (n p : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ y : ℝ, M ≤ y →
      (2 * y) ^ n * (A + B * (1 + (2 * y) ^ (n + 2)) ^ p) ≤ ε * Real.exp y := by
  have htend : Tendsto (fun y : ℝ => (2 * y) ^ n * (A + B * (1 + (2 * y) ^ (n + 2)) ^ p) / Real.exp y)
      atTop (nhds 0) := by
    -- Bounded by C' * y^K / exp y for K = n + (n + 2) * p
    let K : ℕ := n + (n + 2) * p
    let C' : ℝ := (2 : ℝ) ^ n * (A + B * (2 * (2 : ℝ) ^ (n + 2)) ^ p)
    have hlim : Tendsto (fun y : ℝ => C' * (y ^ K / Real.exp y)) atTop (nhds 0) := by
      have h1 : Tendsto (fun y : ℝ => y ^ K / Real.exp y) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, Real.exp_neg] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K)
      simpa using h1.const_mul C'
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hy0 : 0 ≤ y := by linarith
      have h1 : 1 + (2 * y) ^ (n + 2) ≤ 2 * (2 : ℝ) ^ (n + 2) * y ^ (n + 2) := by
        have hpow : (1 : ℝ) ≤ (2 * y) ^ (n + 2) := one_le_pow₀ (by linarith)
        rw [mul_pow] at hpow ⊢
        nlinarith
      have h2 : (1 + (2 * y) ^ (n + 2)) ^ p ≤ (2 * (2 : ℝ) ^ (n + 2)) ^ p * y ^ ((n + 2) * p) := by
        calc (1 + (2 * y) ^ (n + 2)) ^ p
            ≤ (2 * (2 : ℝ) ^ (n + 2) * y ^ (n + 2)) ^ p := pow_le_pow_left₀ (by positivity) h1 p
          _ = (2 * (2 : ℝ) ^ (n + 2)) ^ p * y ^ ((n + 2) * p) := by rw [mul_pow, ← pow_mul]
      have h3 : (2 * y) ^ n * (A + B * (1 + (2 * y) ^ (n + 2)) ^ p) ≤ C' * y ^ K := by
        have hy_p : (1 : ℝ) ≤ y ^ ((n + 2) * p) := one_le_pow₀ hy
        rw [mul_pow]
        have hA' : A ≤ A * y ^ ((n + 2) * p) := le_mul_of_one_le_right hA hy_p
        have hB' : B * (1 + (2 * y) ^ (n + 2)) ^ p ≤ B * ((2 * (2 : ℝ) ^ (n + 2)) ^ p * y ^ ((n + 2) * p)) :=
          mul_le_mul_of_nonneg_left h2 hB
        have hsum : A + B * (1 + (2 * y) ^ (n + 2)) ^ p ≤
            (A + B * (2 * (2 : ℝ) ^ (n + 2)) ^ p) * y ^ ((n + 2) * p) := by linarith
        calc (2 : ℝ) ^ n * y ^ n * (A + B * (1 + (2 * y) ^ (n + 2)) ^ p)
            ≤ (2 : ℝ) ^ n * y ^ n * ((A + B * (2 * (2 : ℝ) ^ (n + 2)) ^ p) * y ^ ((n + 2) * p)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = C' * (y ^ n * y ^ ((n + 2) * p)) := by simp only [C']; ring
          _ = C' * y ^ K := by rw [← pow_add]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h3 (Real.exp_pos y).le
  have hev := (tendsto_order.mp htend).2 ε hε
  rw [eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  refine ⟨max 1 M₀, le_max_left 1 M₀, fun y hy => ?_⟩
  have hlt := hM₀ y ((le_max_right 1 M₀).trans hy)
  exact ((div_lt_iff₀ (Real.exp_pos y)).mp hlt).le

theorem Conjectures.Bsd.ClosureWindowLapCutApprox : (by classical exact let expo : ℝ → MeasureTheory.Measure ℝ := fun t => (MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal (t⁻¹ * Real.exp (-t⁻¹ * x))
let cut : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ := fun U D f x => if 100 < x ∧ x ≤ U then f x else -D
let score : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ := fun t U D f => ∫ x, cut U D f x ∂(expo t)
∀ {A B ε : ℝ} (n p : ℕ), 0 ≤ A → 0 ≤ B → 0 < ε → ∀ᶠ X : ℝ in Filter.atTop, ∀ {U D : ℝ} {f g : ℝ → ℝ}, Continuous f → Continuous g → (∀ x, 0 ≤ x → |cut U D f x - g x| ≤ X ^ n * (A + B * (1 + x) ^ p)) → (∀ x ∈ Set.Ioc 100 (X ^ (n + 2)), |cut U D f x - g x| ≤ ε) → MeasureTheory.Integrable g (expo (X ^ (n + 1))) ∧ |score (X ^ (n + 1)) U D f - ∫ x, g x ∂(expo (X ^ (n + 1)))| ≤ 4 * ε) := by
  classical
  intro expo cut score A B ε n p hA hB hε
  obtain ⟨M, hM1, hM⟩ := poly_exp_decay n p hA hB hε
  let C : ℝ := (A + B * (1 + 100) ^ p) * Real.exp 100
  have hC0 : 0 ≤ C := by positivity
  rw [eventually_atTop]
  refine ⟨max (max 2 (C / ε)) (2 * M), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left 2 (C / ε)).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hXC : C / ε ≤ X := (le_max_right 2 (C / ε)).trans ((le_max_left _ _).trans hX)
  have hXM : 2 * M ≤ X := (le_max_right _ _).trans hX
  intro U D f g hf hg hglob hmid
  let t : ℝ := X ^ (n + 1)
  have ht_pos : 0 < t := pow_pos hXpos (n + 1)
  have ht_ge2 : 2 ≤ t := by
    calc (2 : ℝ) ≤ X := hX2
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (n + 1) := pow_le_pow_right₀ hX1 (Nat.succ_pos n)
  let a : ℝ := t⁻¹ / 2
  have ha_lt : a < t⁻¹ := by
    have : 0 < t⁻¹ := inv_pos.mpr ht_pos
    dsimp only [a]; linarith
  have hneg1_lt : (-1 : ℝ) < t⁻¹ := by linarith [inv_pos.mpr ht_pos]
  have hzero_lt : (0 : ℝ) < t⁻¹ := inv_pos.mpr ht_pos
  have hexp_neg1 := expo_exp_integrable_and_integral ht_pos hneg1_lt
  have hexp_0 := expo_exp_integrable_and_integral ht_pos hzero_lt
  have hexp_a := expo_exp_integrable_and_integral ht_pos ha_lt
  have hpt : ∀ x : ℝ, 0 ≤ x →
      |cut U D f x - g x| ≤ X ^ n * C * Real.exp (-x) + ε + ε * Real.exp (a * x) := by
    intro x hx0
    by_cases hx100 : x ≤ 100
    · have h1 := hglob x hx0
      have hpow : (1 + x) ^ p ≤ (1 + 100) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      have hexp1 : 1 ≤ Real.exp 100 * Real.exp (-x) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have h2 : X ^ n * (A + B * (1 + x) ^ p) ≤ X ^ n * C * Real.exp (-x) := by
        have hAB : A + B * (1 + x) ^ p ≤ A + B * (1 + 100) ^ p := by nlinarith
        calc X ^ n * (A + B * (1 + x) ^ p)
            ≤ X ^ n * (A + B * (1 + 100) ^ p) := mul_le_mul_of_nonneg_left hAB (by positivity)
          _ ≤ X ^ n * (A + B * (1 + 100) ^ p) * (Real.exp 100 * Real.exp (-x)) :=
              le_mul_of_one_le_right (by positivity) hexp1
          _ = X ^ n * C * Real.exp (-x) := by simp only [C]; ring
      have h3 : 0 ≤ ε + ε * Real.exp (a * x) := by positivity
      linarith
    · push Not at hx100
      by_cases hxbig : x ≤ X ^ (n + 2)
      · have h1 := hmid x ⟨hx100, hxbig⟩
        have h2 : 0 ≤ X ^ n * C * Real.exp (-x) := by positivity
        have h3 : 0 ≤ ε * Real.exp (a * x) := by positivity
        linarith
      · push Not at hxbig
        let y : ℝ := a * x
        have hx_eq : x = 2 * y * t := by
          simp only [y, a]
          have : t ≠ 0 := ne_of_gt ht_pos
          field_simp [this]
        have hX_le_2y : X ≤ 2 * y := by
          have h1 : X * t = X ^ (n + 2) := by
            simp only [t, pow_succ]; ring
          have h2 : X * t < 2 * y * t := by linarith
          exact (lt_of_mul_lt_mul_right h2 ht_pos.le).le
        have hy_ge_M : M ≤ y := by linarith
        have hx_le : x ≤ (2 * y) ^ (n + 2) := by
          have ht_le : t ≤ (2 * y) ^ (n + 1) := pow_le_pow_left₀ hXpos.le hX_le_2y (n + 1)
          calc x = 2 * y * t := hx_eq
            _ ≤ 2 * y * (2 * y) ^ (n + 1) := mul_le_mul_of_nonneg_left ht_le (by linarith)
            _ = (2 * y) ^ (n + 2) := by rw [pow_succ]; ring
        have h1 := hglob x hx0
        have h2 : X ^ n * (A + B * (1 + x) ^ p) ≤ (2 * y) ^ n * (A + B * (1 + (2 * y) ^ (n + 2)) ^ p) := by
          have hXn : X ^ n ≤ (2 * y) ^ n := pow_le_pow_left₀ hXpos.le hX_le_2y n
          have hxp : (1 + x) ^ p ≤ (1 + (2 * y) ^ (n + 2)) ^ p :=
            pow_le_pow_left₀ (by linarith) (by linarith) p
          exact mul_le_mul hXn (by nlinarith) (by positivity) (by positivity)
        have h3 := hM y hy_ge_M
        have h4 : 0 ≤ X ^ n * C * Real.exp (-x) + ε := by positivity
        linarith
  let dom : ℝ → ℝ := fun x => X ^ n * C * Real.exp ((-1 : ℝ) * x) + ε * Real.exp ((0 : ℝ) * x) + ε * Real.exp (a * x)
  have hdom_int : Integrable dom (expo t) :=
    ((hexp_neg1.1.const_mul (X ^ n * C)).add (hexp_0.1.const_mul ε)).add (hexp_a.1.const_mul ε)
  have hcut_int : Integrable (cut U D f) (expo t) := integrable_cut_expo ht_pos hf
  have hae_pos : ∀ᵐ x ∂(expo t), 0 ≤ x := by
    have h1 : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact le_of_lt hx
    exact (withDensity_absolutelyContinuous _ _) h1
  have hdiff_int : Integrable (fun x => cut U D f x - g x) (expo t) := by
    have hmeas : AEStronglyMeasurable (fun x => cut U D f x - g x) (expo t) :=
      hcut_int.aestronglyMeasurable.sub hg.aestronglyMeasurable
    refine Integrable.mono' hdom_int hmeas ?_
    filter_upwards [hae_pos] with x hx0
    rw [Real.norm_eq_abs]
    simpa [dom] using hpt x hx0
  have hg_int : Integrable g (expo t) := by
    have heq : g = fun x => cut U D f x - (cut U D f x - g x) := by ext x; ring
    rw [heq]
    exact hcut_int.sub hdiff_int
  refine ⟨hg_int, ?_⟩
  have hsub_int : score t U D f - ∫ x, g x ∂(expo t) = ∫ x, (cut U D f x - g x) ∂(expo t) :=
    (integral_sub hcut_int hg_int).symm
  rw [hsub_int]
  have habs_le : |∫ x, (cut U D f x - g x) ∂(expo t)| ≤ ∫ x, dom x ∂(expo t) := by
    calc |∫ x, (cut U D f x - g x) ∂(expo t)|
        ≤ ∫ x, |cut U D f x - g x| ∂(expo t) := abs_integral_le_integral_abs
      _ ≤ ∫ x, dom x ∂(expo t) := by
          refine integral_mono_ae hdiff_int.abs hdom_int ?_
          filter_upwards [hae_pos] with x hx0
          simpa [dom] using hpt x hx0
  have hdom_val : ∫ x, dom x ∂(expo t) =
      X ^ n * C * (1 / (1 + t)) + ε * 1 + ε * 2 := by
    have hI1 : Integrable (fun x => X ^ n * C * Real.exp ((-1 : ℝ) * x)) (expo t) :=
      hexp_neg1.1.const_mul (X ^ n * C)
    have hI2 : Integrable (fun x => ε * Real.exp ((0 : ℝ) * x)) (expo t) :=
      hexp_0.1.const_mul ε
    have hI3 : Integrable (fun x => ε * Real.exp (a * x)) (expo t) :=
      hexp_a.1.const_mul ε
    have hI12 : Integrable (fun x => X ^ n * C * Real.exp ((-1 : ℝ) * x) + ε * Real.exp ((0 : ℝ) * x)) (expo t) :=
      hI1.add hI2
    change (∫ x, (X ^ n * C * Real.exp ((-1 : ℝ) * x) + ε * Real.exp ((0 : ℝ) * x)) +
      ε * Real.exp (a * x) ∂(expo t)) = _
    rw [integral_add hI12 hI3, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hexp_neg1.2, hexp_0.2, hexp_a.2]
    have ha_val : 1 / (1 - a * t) = 2 := by
      simp only [a]
      have : t ≠ 0 := ne_of_gt ht_pos
      field_simp [this]; ring
    have h0_val : 1 / (1 - (0 : ℝ) * t) = 1 := by norm_num
    have hm1_val : 1 - (-1 : ℝ) * t = 1 + t := by ring
    rw [ha_val, h0_val, hm1_val]
  have hterm1 : X ^ n * C * (1 / (1 + t)) ≤ ε := by
    have h1 : X ^ n / (1 + t) ≤ 1 / X := by
      rw [div_le_div_iff₀ (by linarith) hXpos, one_mul]
      have : X ^ n * X = t := by simp only [t, pow_succ]
      linarith
    have h2 : C ≤ ε * X := by linarith [(div_le_iff₀ hε).mp hXC]
    calc X ^ n * C * (1 / (1 + t))
        = C * (X ^ n / (1 + t)) := by ring
      _ ≤ (ε * X) * (1 / X) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = ε := by field_simp [ne_of_gt hXpos]
  linarith
