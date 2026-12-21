import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Window

section Sourceparams
noncomputable section
open Filter
open scoped Topology

namespace V17

lemma h_tendsto : Tendsto h atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma R_tendsto {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun K => R K ε) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < ε / 100 by positivity)).comp h_tendsto

lemma log_h_pow_div_R_tendsto {ε : ℝ} (he : 0 < ε) (d : ℕ) :
    Tendsto (fun K => (Real.log (h K))^d / R K ε) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast, R] using
    ((isLittleO_log_rpow_rpow_atTop (d : ℝ) (show 0 < ε / 100 by positivity)
      ).tendsto_div_nhds_zero.comp h_tendsto)

lemma params_R_pow {K : ℕ} (hh : 1 ≤ h K) (ε : ℝ) (d : ℕ) :
    R K ε ^ d = h K ^ (ε / 100 * (d : ℝ)) :=
  (Real.rpow_mul_natCast (by linarith : 0 ≤ h K) _ _).symm

lemma params_R100 {K : ℕ} {ε : ℝ} (he' : ε < 1/2) (hh : 1 ≤ h K) :
    R K ε ^ 100 ≤ h K := by
  rw [params_R_pow hh]
  apply Real.rpow_le_self_of_one_le hh
  norm_num
  linarith

lemma eventually_R100_le_h {ε : ℝ} (he' : ε < 1/2) :
    ∀ᶠ K in atTop, R K ε ^ 100 ≤ h K :=
  (h_tendsto.eventually_ge_atTop 1).mono fun _ hh => params_R100 he' hh

lemma params_P_delta {K : ℕ} (hh : 1 ≤ h K) :
    20 * h K ≤ (P K : ℝ) ∧ (P K : ℝ) ≤ 22 * h K ∧
    0.09 ≤ delta K ∧ delta K ≤ 0.11 := by
  have h0 : 0 < h K := by linarith
  have hp : 20 * h K ≤ (P K : ℝ) ∧ (P K : ℝ) ≤ 22 * h K := by
    unfold P
    push_cast
    constructor
    · linarith [Nat.le_ceil (10 * h K)]
    · linarith [Nat.ceil_lt_add_one (show 0 ≤ 10 * h K by positivity)]
  have hp0 : 0 < (P K : ℝ) := lt_of_lt_of_le (by positivity) hp.1
  refine ⟨hp.1, hp.2, ?_⟩
  unfold delta
  rw [le_div_iff₀ hp0, div_le_iff₀ hp0]
  constructor <;> linarith [hp.1, hp.2]

lemma params_M_floor {K : ℕ} {ε : ℝ} (hr : 2 ≤ R K ε) :
    100 ≤ (M K ε : ℝ) ∧ R K ε ^ 20 / 2 ≤ (M K ε : ℝ) ∧
    (M K ε : ℝ) ≤ R K ε ^ 20 := by
  have hbig : (2 : ℝ) ^ 20 ≤ R K ε ^ 20 := by gcongr
  have hf := Nat.lt_floor_add_one (R K ε ^ 20)
  unfold M
  refine ⟨?_, ?_, Nat.floor_le (by positivity)⟩ <;> linarith

lemma params_M_sq {K : ℕ} {ε : ℝ} (hk : 0 < K)
    (hr : 1 ≤ R K ε) (hrh : R K ε ^ 100 ≤ h K)
    (hm : (M K ε : ℝ) ≤ R K ε ^ 20) :
    M K ε ^ 2 ≤ K := by
  have hl : h K ≤ (K : ℝ) := by
    unfold h
    linarith [Real.log_le_sub_one_of_pos (show 0 < (K : ℝ) by positivity)]
  have hs : (M K ε : ℝ)^2 ≤ (K : ℝ) := calc
    _ ≤ (R K ε ^ 20)^2 := by gcongr
    _ = R K ε ^ (20 * 2) := (pow_mul _ _ _).symm
    _ ≤ R K ε ^ 100 := pow_le_pow_right₀ hr (by decide)
    _ ≤ (K : ℝ) := hrh.trans hl
  exact_mod_cast hs

lemma params_u {K : ℕ} {ε : ℝ} (hh : 100 ≤ h K)
    (hm : 100 ≤ (M K ε : ℝ)) (hmh : (M K ε : ℝ) ≤ h K)
    (hd : 0.09 ≤ delta K) (hd' : delta K ≤ 0.11)
    (i j : ℕ) (hi : i < M K ε) (hj : j < M K ε) :
    0 < u K ε i j ∧ Real.log (2 * Real.pi) - 3/10 ≤ u K ε i j ∧
    u K ε i j < 2 * h K - 4 * Real.log 16 := by
  have hi' : (i : ℝ) < M K ε := by exact_mod_cast hi
  have hj' : (j : ℝ) < M K ε := by exact_mod_cast hj
  have hlow : 3 * (M K ε : ℝ) * 0.09 ≤ u K ε i j := by
    unfold u
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) i]) hd (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hupp : u K ε i j ≤ 5 * h K * 0.11 := by
    unfold u
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) j]) hd' (by linarith)
      (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity),
      Real.pi_lt_four]
  · linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)]

lemma params_scale_bound {K : ℕ} (hk : 0 < K) (hh : 1 ≤ h K) :
    0 ≤ len K * h K / Real.pi / K ∧ len K * h K / Real.pi / K ≤ 2 * h K := by
  have h0 : 0 < h K := by linarith
  have hs : Real.sqrt (2 * Real.pi) ≤ Real.pi := by
    have : Real.sqrt (2 * Real.pi) < 3 := by
      apply (Real.sqrt_lt' (by norm_num)).mpr
      linarith [Real.pi_lt_four]
    exact this.le.trans Real.pi_gt_three.le
  unfold len t
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 2 * (Real.pi * (K : ℝ)) * h K / Real.pi / K := by gcongr
    _ = 2 * h K := by field_simp

lemma params_scale_mul_M {K : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hk : 0 < K) (hh : 1 ≤ h K) (hm : (M K ε : ℝ) ≤ R K ε ^ 20) :
    (len K * h K / Real.pi / K) ^ (1 - ε / 4) * (M K ε : ℝ) ≤ 2 * h K := by
  have h0 : 0 < h K := by linarith
  obtain ⟨hs0, hs⟩ := params_scale_bound hk hh
  have hs' : (len K * h K / Real.pi / K) ^ (1 - ε / 4) ≤ 2 * h K ^ (1 - ε / 4) := by
    refine (Real.rpow_le_rpow hs0 hs (show 0 ≤ 1 - ε / 4 by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h0.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by linarith)) (by positivity)
  calc
    _ ≤ 2 * h K ^ (1 - ε / 4) * R K ε ^ 20 :=
      mul_le_mul hs' hm (by positivity) (by positivity)
    _ = 2 * h K ^ (1 - ε / 4 + ε / 100 * (20 : ℕ)) := by
      rw [params_R_pow hh, mul_assoc, ← Real.rpow_add h0]
    _ ≤ 2 * h K := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_self_of_one_le hh
      push_cast
      linarith

lemma params_scale {K : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hk : 0 < K) (hh : 1 ≤ h K) (hm0 : 0 < M K ε)
    (hm : (M K ε : ℝ) ≤ R K ε ^ 20) (hp : 20 * h K ≤ (P K : ℝ)) :
    1 / 100000 * (len K * h K / Real.pi / K) ^ (1 - ε / 4) ≤
      (P K : ℝ) / (10000 * (M K ε : ℝ)) := by
  apply (le_div_iff₀ (by positivity : 0 < 10000 * (M K ε : ℝ))).mpr
  linarith only [params_scale_mul_M he he' hk hh hm, hp, hh]

structure ParamBounds (K : ℕ) (ε : ℝ) : Prop where
  h_ge : 100 ≤ h K
  R_ge : 2 ≤ R K ε
  R100 : R K ε ^ 100 ≤ h K
  M_pos : 0 < M K ε
  grid_lt : 9 * M K ε < P K
  M_sq : M K ε ^ 2 ≤ K
  delta_lo : 0.09 ≤ delta K
  delta_hi : delta K ≤ 0.11
  M_lo : R K ε ^ 20 / 2 ≤ (M K ε : ℝ)
  M_hi : (M K ε : ℝ) ≤ R K ε ^ 20
  M_le_h : (M K ε : ℝ) ≤ h K
  P_lo : 20 * h K ≤ (P K : ℝ)
  P_hi : (P K : ℝ) ≤ 22 * h K
  u_bounds : ∀ i j : ℕ, i < M K ε → j < M K ε →
    0 < u K ε i j ∧ Real.log (2 * Real.pi) - 3/10 ≤ u K ε i j ∧
    u K ε i j < 2 * h K - 4 * Real.log 16
  scale : 1 / 100000 * (len K * h K / Real.pi / K) ^ (1 - ε / 4) ≤
      (P K : ℝ) / (10000 * (M K ε : ℝ))

lemma paramBounds_of_large {K : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hk : 0 < K) (hh : 100 ≤ h K) (hr : 2 ≤ R K ε) : ParamBounds K ε := by
  have hh1 : 1 ≤ h K := by linarith
  have hr1 : 1 ≤ R K ε := by linarith
  have hrh := params_R100 he' hh1
  obtain ⟨hm100, hmlo, hmhi⟩ := params_M_floor hr
  obtain ⟨hplo, hphi, hdlo, hdhi⟩ := params_P_delta hh1
  have hmh : (M K ε : ℝ) ≤ h K :=
    hmhi.trans ((pow_le_pow_right₀ hr1 (show 20 ≤ (100 : ℕ) by decide)).trans hrh)
  have hm0 : 0 < M K ε := by
    exact_mod_cast (show (0 : ℝ) < M K ε by linarith)
  have hgrid : 9 * M K ε < P K := by
    exact_mod_cast (show 9 * (M K ε : ℝ) < (P K : ℝ) by linarith)
  exact ⟨hh, hr, hrh, hm0, hgrid, params_M_sq hk hr1 hrh hmhi,
    hdlo, hdhi, hmlo, hmhi, hmh, hplo, hphi,
    params_u hh hm100 hmh hdlo hdhi, params_scale he he' hk hh1 hm0 hmhi hplo⟩

lemma eventually_params {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ParamBounds K ε := by
  filter_upwards [eventually_gt_atTop 0, h_tendsto.eventually_ge_atTop 100,
    (R_tendsto he).eventually_ge_atTop 2] with K hk hh hr
  exact paramBounds_of_large he he' hk hh hr

lemma ParamBounds.L_bounds {K : ℕ} {ε : ℝ} (b : ParamBounds K ε)
    (i j : ℕ) (hi : i < M K ε) (hj : j < M K ε) :
    0 < L K ε i j - 2 * Real.log K ∧
    Real.log (2 * Real.pi) - 3/10 ≤ L K ε i j - 2 * Real.log K ∧
    L K ε i j - 2 * Real.log K < 2 * Real.log K - 4 * Real.log 16 := by
  simpa only [L, h, add_sub_cancel_left] using b.u_bounds i j hi hj

end V17
end
end Sourceparams

section Sourcelaw
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical ENNReal
namespace V17

theorem μ_eq_pi (K : ℕ) :
    μ K = Measure.pi (fun _ : Fin (K+1) => volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [μ, ← Set.pi_univ_Icc]
  exact Measure.restrict_pi_pi (fun _ : Fin (K+1) => (volume : Measure ℝ))
    (fun _ => Set.Icc 0 1)

instance μ_prob (K : ℕ) : IsProbabilityMeasure (μ K) := by
  rw [μ_eq_pi]
  exact ⟨by simp [Measure.pi_univ, Real.volume_Icc]⟩

instance law_prob (K : ℕ) : IsProbabilityMeasure (law K) := by
  unfold law
  infer_instance

theorem measurable_draw (K : ℕ) (ε : ℝ) : Measurable (draw K ε) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val ∈ mid K ε
  · simp only [draw, ite_eq_left hi, arg]
    apply Measurable.fract
    fun_prop
  · simp only [draw, ite_eq_right hi]
    fun_prop

private abbrev lawUnit := volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem law_affine (b q : ℝ) (hq : 0 < q) (T : Set ℝ) :
    volume ((fun y : ℝ => b + y / q) ⁻¹' T) = ENNReal.ofReal q * volume T := by
  change volume ((fun y : ℝ => y / q) ⁻¹' ((fun z => b + z) ⁻¹' T)) = _
  simp only [div_eq_mul_inv, Real.volume_preimage_mul_right (inv_ne_zero hq.ne'),
    inv_inv, abs_of_pos hq, measure_preimage_add]

private theorem law_noise (b q : ℝ) (hq : 1 ≤ q) (T : Set ℝ) (hT : MeasurableSet T) :
    lawUnit ((fun y : ℝ => Int.fract (b + y / q)) ⁻¹' T) ≤
      ENNReal.ofReal (Real.exp q) * lawUnit T := by
  have hq0 : 0 < q := by linarith
  let U := T ∩ Set.Icc (0 : ℝ) 1
  let A := fun c : ℝ => (fun y : ℝ => c + y / q) ⁻¹' U
  have hs : (fun y : ℝ => Int.fract (b + y / q)) ⁻¹' T ∩ Set.Icc (0 : ℝ) 1 ⊆
      A (Int.fract b) ∪ A (Int.fract b - 1) := by
    rintro y ⟨hy, hy0, hy1⟩
    have hf : Int.fract (Int.fract b + y / q) ∈ U :=
      ⟨by rw [Int.fract_fract_add]; exact hy,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have h0 := add_nonneg (Int.fract_nonneg b) (div_nonneg hy0 hq0.le)
    have h2 : Int.fract b + y / q < 2 := by
      linarith [Int.fract_lt_one b, (div_le_one hq0).2 (hy1.trans hq)]
    by_cases h1 : Int.fract b + y / q < 1
    · left
      rw [Int.fract, Int.floor_eq_zero_iff.mpr ⟨h0,h1⟩, Int.cast_zero, sub_zero] at hf
      exact hf
    · right
      have he : ⌊Int.fract b + y / q⌋ = 1 := by
        rw [Int.floor_eq_iff, Int.cast_one]
        constructor <;> linarith
      rw [Int.fract, he, Int.cast_one, show Int.fract b + y / q - 1 = Int.fract b - 1 + y / q by ring] at hf
      exact hf
  have he : 2 * q ≤ Real.exp q := by
    have h0 := Real.add_one_le_exp (q / 2)
    have h1 : (q / 2 + 1)^2 ≤ (Real.exp (q / 2))^2 :=
      pow_le_pow_left₀ (by linarith) h0 2
    rw [sq (Real.exp _), ← Real.exp_add, add_halves] at h1
    nlinarith [sq_nonneg (q / 2 - 1)]
  unfold lawUnit
  rw [Measure.restrict_apply (hT.preimage (Measurable.fract (by fun_prop))),
    Measure.restrict_apply hT]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  unfold A
  rw [law_affine _ _ hq0, law_affine _ _ hq0, ← add_mul, ← ENNReal.ofReal_add hq0.le hq0.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith : q + q ≤ Real.exp q)) _

private theorem law_cost (K : ℕ) (ε : ℝ) (hq : 1 ≤ (h K)^2) :
    (∏ i : Fin (K+1), ENNReal.ofReal (Real.exp (if i.val ∈ mid K ε then (h K)^2 else 0))) ≤
      ENNReal.ofReal (Real.exp K) := by
  let D := univ.filter fun i : Fin (K+1) => i.val ∈ mid K ε
  have hs : D.image Fin.val ⊆ Icc 1 ⌊(K:ℝ) / (h K)^2⌋₊ := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    obtain ⟨hmem, hle⟩ := mem_filter.mp (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hmem).1).1, Nat.le_floor hle⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective, Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hq0 : 0 < (h K)^2 := by linarith
  have hc' : (D.card : ℝ) ≤ K / (h K)^2 := (Nat.le_floor_iff (by positivity)).mp hc
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((le_div_iff₀ hq0).mp hc'))

private theorem law_boxes (K : ℕ) (ν : Measure (X K))
    (hb : ∀ s : Fin (K+1) → Set ℝ, (∀ i, MeasurableSet (s i)) →
      ν (Set.univ.pi s) ≤ ∏ i, lawUnit (s i))
    (S : Set (X K)) (hS : MeasurableSet S) : ν S ≤ μ K S := by
  have hle : ν.toOuterMeasure ≤
      OuterMeasure.pi (fun _ : Fin (K+1) => lawUnit.toOuterMeasure) := by
    rw [OuterMeasure.le_pi]
    intro s _
    let s' := fun i => toMeasurable lawUnit (s i)
    have hsub : Set.univ.pi s ⊆ Set.univ.pi s' :=
      Set.pi_mono fun _ _ => subset_toMeasurable _ _
    change ν (Set.univ.pi s) ≤ ∏ i, lawUnit (s i)
    refine (measure_mono hsub).trans ?_
    simpa only [s', measure_toMeasurable] using hb s' (fun _ => measurableSet_toMeasurable _ _)
  rw [μ_eq_pi, Measure.pi, toMeasure_apply _ _ hS]
  exact hle S

private theorem law_rectangle (K : ℕ) (ε : ℝ) (hq : 1 ≤ (h K)^2)
    (x : X K) (s : Fin (K+1) → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    μ K ((fun y => draw K ε (x,y)) ⁻¹' Set.univ.pi s) ≤
      ENNReal.ofReal (Real.exp K) * ∏ i, lawUnit (s i) := by
  let f := fun (i : Fin (K+1)) (r : ℝ) =>
    if i.val ∈ mid K ε then Int.fract (arg K x i.val + r / (h K)^2) else r
  let c := fun i : Fin (K+1) =>
    ENNReal.ofReal (Real.exp (if i.val ∈ mid K ε then (h K)^2 else 0))
  have hbox : ((fun y => draw K ε (x,y)) ⁻¹' Set.univ.pi s) =
      Set.univ.pi (fun i => f i ⁻¹' s i) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, draw, f]
  rw [hbox, μ_eq_pi, Measure.pi_pi]
  calc
    _ ≤ ∏ i, c i * lawUnit (s i) := by
      refine Finset.prod_le_prod fun i _ => ?_
      by_cases hi : i.val ∈ mid K ε
      · simpa only [f, c, ite_eq_left hi] using law_noise (arg K x i.val) _ hq _ (hs i)
      · simp [f, c, hi, lawUnit]
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib]
      exact mul_le_mul_left (law_cost K ε hq) _

theorem draw_section_le (K : ℕ) (ε : ℝ) (hq : 1 ≤ (h K)^2)
    (x : X K) (S : Set (X K)) (hS : MeasurableSet S) :
    μ K ((fun y => draw K ε (x,y)) ⁻¹' S) ≤ ENNReal.ofReal (Real.exp K) * μ K S := by
  let f := fun y => draw K ε (x,y)
  have hf : Measurable f := (measurable_draw K ε).comp measurable_prodMk_left
  let C := ENNReal.ofReal (Real.exp (K:ℝ))
  let D := ENNReal.ofReal (Real.exp (-(K:ℝ)))
  have hdc : D * C = 1 := by
    unfold D C
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have hcd : C * D = 1 := (mul_comm C D).trans hdc
  have hle : (D • (μ K).map f) S ≤ μ K S := by
    refine law_boxes K _ ?_ S hS
    intro s hs
    rw [smul_apply, smul_eq_mul, Measure.map_apply hf (MeasurableSet.univ_pi hs)]
    refine (mul_le_mul_right (law_rectangle K ε hq x s hs) D).trans ?_
    rw [← mul_assoc, hdc, one_mul]
  rw [smul_apply, smul_eq_mul, Measure.map_apply hf hS] at hle
  have hmul := mul_le_mul_right hle C
  rw [← mul_assoc, hcd, one_mul] at hmul
  exact hmul

theorem law_draw_le_of_sq (K : ℕ) (ε : ℝ) (hq : 1 ≤ (h K)^2)
    (S : Set (X K)) (hS : MeasurableSet S) :
    (law K).real (draw K ε ⁻¹' S) ≤ Real.exp K * (μ K).real S := by
  have hle : law K (draw K ε ⁻¹' S) ≤ ENNReal.ofReal (Real.exp K) * μ K S := by
    rw [law, Measure.prod_apply (hS.preimage (measurable_draw K ε))]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp K) * μ K S)
      (fun x => draw_section_le K ε hq x S hS)).trans ?_
    simp
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top (μ K) S)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  exact hr

theorem law_draw_le (ε : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ S : Set (X K), MeasurableSet S →
      (law K).real (draw K ε ⁻¹' S) ≤ Real.exp K * (μ K).real S := by
  have ht : Tendsto h atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with K hK
  exact law_draw_le_of_sq K ε (one_le_pow₀ hK)

end V17
end
end Sourcelaw

section Sourcegrid
noncomputable section
open Finset
open scoped ComplexConjugate
namespace V17

theorem grid_card (p : ℕ) : (grid p).card = p := by
  rw [grid, Int.card_Ico]
  omega

theorem grid_sum_range {A : Type*} [AddCommMonoid A] (p : ℕ) (f : ℤ → A) :
    ∑ r ∈ grid p, f r = ∑ n ∈ range p, f (-((p / 2 : ℕ) : ℤ) + n) := by
  rw [grid, Int.Ico_eq_finset_map, sum_map,
    show ((p : ℤ) - ↑(p / 2) - -↑(p / 2)).toNat = p by omega]
  rfl

private theorem avgrid_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem avgrid_e_pow (x : ℝ) (n : ℕ) : e x ^ n = e (n * x) := by
  unfold e
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm]

private theorem avgrid_e_conj (x : ℝ) : conj (e x) = e (-x) := by
  simp [e, ← Complex.exp_conj]

theorem grid_sum_e_of_not_dvd {p : ℕ} (hp : 0 < p) {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) :
    (∑ r ∈ grid p, e ((k : ℝ) * (2 * Real.pi * r / p))) = 0 := by
  let x : ℝ := (k : ℝ) * (2 * Real.pi / p)
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hne : e x ≠ 1 := by
    intro he
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
    have hr : x = (n : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hn
    have hkn : (k : ℝ) = p * (n : ℝ) := by
      unfold x at hr
      field_simp at hr
      linarith
    exact hk ⟨n, by exact_mod_cast hkn⟩
  have hpow : e x ^ p = 1 := by
    rw [avgrid_e_pow, show (p : ℝ) * x = k * (2 * Real.pi) by unfold x; field_simp]
    unfold e
    push_cast
    rw [show Complex.I * ((k : ℂ) * (2 * Real.pi)) =
      k * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [grid_sum_range]
  let b : ℤ := -↑(p / 2)
  calc
    _ = e (b * x) * ∑ n ∈ range p, e x ^ n := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro n _
      rw [avgrid_e_pow, ← avgrid_e_add]
      congr 1
      unfold b x
      push_cast
      ring
    _ = 0 := by rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

theorem grid_sum_e {p : ℕ} {k : ℤ} (hk : |k| < (p : ℤ)) :
    (∑ r ∈ grid p, e ((k : ℝ) * (2 * Real.pi * r / p))) =
      if k = 0 then (p : ℂ) else 0 := by
  by_cases h0 : k = 0
  · subst k
    simp [e, grid_card]
  rw [ite_eq_right h0]
  rw [abs_lt] at hk
  apply grid_sum_e_of_not_dvd (by omega)
  intro hd
  have := Int.natAbs_le_of_dvd_ne_zero hd h0
  omega

/-- The shifted Fejér kernel, expanded at an arbitrary real argument. -/
theorem grid_kernel_expand (m : ℕ) (x y : ℝ) :
    ((‖(∑ i ∈ range m, e (i * x)) / (m : ℂ)‖ ^ 2 : ℝ) : ℂ) * e (y * x) =
      (∑ i ∈ range m, ∑ j ∈ range m, e ((y + i - j) * x)) / (m : ℂ)^2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_div₀, map_sum,
    map_natCast, div_mul_div_comm, div_mul_eq_mul_div, sq]
  congr 1
  rw [sum_mul, sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum, sum_mul]
  refine sum_congr rfl ?_
  intro j _
  rw [avgrid_e_conj, ← avgrid_e_add, ← avgrid_e_add]
  congr 1
  ring

theorem ker_mul_zed_pow_eq_sum (p m d : ℕ) (r : ℤ) :
    (ker p m r : ℂ) * zed p m r ^ d =
      (∑ i ∈ range m, ∑ j ∈ range m,
        e (((4*d*m : ℕ) + (i : ℝ) - j) * (2 * Real.pi * r / p))) / (m : ℂ)^2 := by
  unfold ker zed
  rw [avgrid_e_pow, show (d : ℝ) * (4 * m * (2 * Real.pi * r / p)) =
    ((4*d*m : ℕ) : ℝ) * (2 * Real.pi * r / p) by push_cast; ring]
  exact grid_kernel_expand _ _ _

theorem ker_eq_sum (p m : ℕ) (r : ℤ) :
    (ker p m r : ℂ) =
      (∑ i ∈ range m, ∑ j ∈ range m,
        e (((i : ℝ) - j) * (2 * Real.pi * r / p))) / (m : ℂ)^2 := by
  simpa using ker_mul_zed_pow_eq_sum p m 0 r

theorem ker_mul_zed_eq_sum (p m : ℕ) (r : ℤ) :
    (ker p m r : ℂ) * zed p m r =
      (∑ i ∈ range m, ∑ j ∈ range m,
        e ((4 * (m : ℝ) + i - j) * (2 * Real.pi * r / p))) / (m : ℂ)^2 := by
  simpa using ker_mul_zed_pow_eq_sum p m 1 r

private theorem avgrid_ratio (p m z : ℂ) :
    m / p * (z / m^2) = z / (p * m) := by
  by_cases hm : m = 0
  · simp [hm]
  rw [div_mul_div_comm, sq, mul_left_comm p, mul_div_mul_left _ _ hm]

theorem wt_mul_zed_pow_eq_sum (p m d : ℕ) (r : ℤ) :
    (wt p m r : ℂ) * zed p m r ^ d =
      (∑ i ∈ range m, ∑ j ∈ range m,
        e (((4*d*m : ℕ) + (i : ℝ) - j) * (2 * Real.pi * r / p))) / ((p : ℂ) * m) := by
  rw [wt, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast, mul_assoc, ker_mul_zed_pow_eq_sum, avgrid_ratio]

/-- Orthogonality of all harmonics whose shifted band fits below the grid period. -/
theorem sum_wt_mul_zed_pow {p m : ℕ} (hm : 0 < m) (d : ℕ) (hp : 4*d*m + m ≤ p) :
    (∑ r ∈ grid p, (wt p m r : ℂ) * zed p m r ^ d) = if d = 0 then 1 else 0 := by
  have hentry (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ range m) :
      (∑ r ∈ grid p, e (((4*d*m : ℕ) + (i : ℝ) - j) * (2 * Real.pi * r / p))) =
        if d = 0 ∧ i = j then (p : ℂ) else 0 := by
    rw [mem_range] at hi hj
    have hb : |((4*d*m : ℕ) : ℤ) + i - j| < (p : ℤ) := by
      rw [abs_lt]
      omega
    have he : (((4*d*m : ℕ) : ℤ) + i - j = 0) ↔ d = 0 ∧ i = j := by
      by_cases hd : d = 0
      · subst d
        simp [sub_eq_zero]
      have hdm := Nat.mul_le_mul_right m (show 1 ≤ 4*d by omega)
      omega
    have hs := grid_sum_e hb
    simp only [he] at hs
    push_cast at hs ⊢
    exact hs
  simp_rw [wt_mul_zed_pow_eq_sum]
  rw [← sum_div, sum_comm]
  have hs (i : ℕ) (hi : i ∈ range m) :
      (∑ r ∈ grid p, ∑ j ∈ range m,
        e (((4*d*m : ℕ) + (i : ℝ) - j) * (2 * Real.pi * r / p))) =
        if d = 0 then (p : ℂ) else 0 := by
    rw [sum_comm, sum_congr rfl (hentry i hi)]
    by_cases hd : d = 0 <;> simp [hd, hi]
  rw [sum_congr rfl hs, sum_const, card_range, nsmul_eq_mul]
  have hp' : 0 < p := by omega
  by_cases hd : d = 0
  · rw [ite_eq_left hd, ite_eq_left hd, mul_comm (m : ℂ) (p : ℂ),
      div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hp'.ne') (Nat.cast_ne_zero.mpr hm.ne'))]
  · simp [hd]

theorem sum_wt {p m : ℕ} (hm : 0 < m) (hp : 9*m < p) :
    ∑ r ∈ grid p, wt p m r = 1 := by
  apply Complex.ofReal_injective
  simpa using sum_wt_mul_zed_pow (p := p) hm 0 (by omega)

theorem sum_wt_mul_zed {p m : ℕ} (hm : 0 < m) (hp : 9*m < p) :
    ∑ r ∈ grid p, (wt p m r : ℂ) * zed p m r = 0 := by
  simpa using sum_wt_mul_zed_pow (p := p) hm 1 (by omega)

theorem sum_wt_mul_zed_sq {p m : ℕ} (hm : 0 < m) (hp : 9*m < p) :
    ∑ r ∈ grid p, (wt p m r : ℂ) * zed p m r ^ 2 = 0 := by
  simpa using sum_wt_mul_zed_pow (p := p) hm 2 (by omega)

theorem grid_delta_mul_sub {K : ℕ} (hh : h K ≠ 0) (c : ℝ) (r : ℤ) :
    delta K * (a K c r - c) = 2 * Real.pi * r / P K := by
  rw [a, add_sub_cancel_left, delta, div_mul_eq_mul_div]
  congr 1
  field_simp

theorem grid_freq_mul_sub {K : ℕ} (hh : h K ≠ 0) (ε c : ℝ) (r : ℤ) :
    freq K ε * (a K c r - c) = 4 * M K ε * (2 * Real.pi * r / P K) := by
  rw [freq, mul_assoc, grid_delta_mul_sub hh]

theorem grid_e_freq {K : ℕ} (hh : h K ≠ 0) (ε c : ℝ) (r : ℤ) :
    e (freq K ε * (a K c r - c)) = zed (P K) (M K ε) r := by
  rw [grid_freq_mul_sub hh, zed]

theorem grid_u_mul_sub {K : ℕ} (hh : h K ≠ 0) (ε c : ℝ) (r : ℤ) (i j : ℕ) :
    u K ε i j * (a K c r - c) =
      (4 * (M K ε : ℝ) + i - j) * (2 * Real.pi * r / P K) := by
  rw [u, mul_assoc, grid_delta_mul_sub hh]

theorem grid_ker_mul_zed_eq_sum_u {K : ℕ} (hh : h K ≠ 0) (ε c : ℝ) (r : ℤ) :
    (ker (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r =
      (∑ i ∈ range (M K ε), ∑ j ∈ range (M K ε),
        e (u K ε i j * (a K c r - c))) / (M K ε : ℂ)^2 := by
  simp_rw [grid_u_mul_sub hh]
  exact ker_mul_zed_eq_sum _ _ _

theorem grid_wt_mul_zed_eq_sum_u {K : ℕ} (hh : h K ≠ 0) (ε c : ℝ) (r : ℤ) :
    (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r =
      (∑ i ∈ range (M K ε), ∑ j ∈ range (M K ε),
        e (u K ε i j * (a K c r - c))) / ((P K : ℂ) * M K ε) := by
  simp_rw [grid_u_mul_sub hh]
  simpa using wt_mul_zed_pow_eq_sum (P K) (M K ε) 1 r

theorem grid_wt_nonneg (p m : ℕ) (r : ℤ) : 0 ≤ wt p m r := by
  unfold wt ker
  positivity

theorem grid_zed_norm (p m : ℕ) (r : ℤ) : ‖zed p m r‖ = 1 := by
  simp [zed, e, Complex.norm_exp]

theorem grid_sum_u {K : ℕ} (hh : h K ≠ 0) (ε c : ℝ) (r : ℤ) :
    (∑ i ∈ range (M K ε), ∑ j ∈ range (M K ε),
      e (u K ε i j * (a K c r - c))) =
      (M K ε : ℂ)^2 * (zed (P K) (M K ε) r * (ker (P K) (M K ε) r : ℂ)) := by
  by_cases hm : M K ε = 0
  · simp [hm]
  rw [mul_comm (zed _ _ _), grid_ker_mul_zed_eq_sum_u hh ε c,
    mul_div_cancel₀ _ (pow_ne_zero 2 (by exact_mod_cast hm : (M K ε : ℂ) ≠ 0))]
end V17
end
end Sourcegrid

section Sourcetail
noncomputable section
open Finset
namespace V17

theorem wt_nonneg (p m : ℕ) (r : ℤ) : 0 ≤ wt p m r := by
  unfold wt ker
  positivity

theorem ker_le_one (p m : ℕ) (r : ℤ) : ker p m r ≤ 1 := by
  by_cases hm : m = 0
  · simp [ker, hm]
  have hm' : 0 < (m : ℝ) := by positivity
  unfold ker
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans (one_pow 2).le
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hm', one_mul]
  have he (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal x
  exact (norm_sum_le _ _).trans (by simp [he])

private lemma tail_grid_abs {p : ℕ} {r : ℤ} (hr : r ∈ grid p) :
    2 * r.natAbs ≤ p := by
  rw [grid, mem_Ico] at hr
  omega

private lemma tail_chord {p : ℕ} {r : ℤ} (hp : 0 < (p : ℝ)) (hr : r ∈ grid p) :
    4 * |(r : ℝ)| / p ≤ ‖e (2 * Real.pi * r / p) - 1‖ := by
  have hb : 2 * |(r : ℝ)| ≤ (p : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast tail_grid_abs hr
  have hh : |2 * Real.pi * (r : ℝ) / p / 2| = Real.pi * |(r : ℝ)| / p := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hp,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hx : |2 * Real.pi * (r : ℝ) / p / 2| ≤ Real.pi / 2 := by
    rw [hh, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hx) (by norm_num : (0 : ℝ) ≤ 2))
  rw [hh]
  have := Real.pi_pos
  apply le_of_eq
  field_simp
  ring

private lemma tail_geom (m : ℕ) (x : ℝ) :
    ‖∑ i ∈ range m, e (i * x)‖ * ‖e x - 1‖ ≤ 2 := by
  have hi (i : ℕ) : e (i * x) = (e x)^i := by
    rw [e, e, Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm,
      Complex.exp_nat_mul]
  simp_rw [hi]
  rw [← norm_mul, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  simp [norm_pow, e, Complex.norm_exp_I_mul_ofReal]
  norm_num

theorem wt_le_inv_sq {p m : ℕ} {r : ℤ} (hm : 0 < m) (hp : 0 < p)
    (hr : r ∈ grid p) (hr0 : 0 < |(r : ℝ)|) :
    wt p m r ≤ (p : ℝ) / (4 * m * |(r : ℝ)| ^ 2) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let x := 2 * Real.pi * r / p
  let S := ‖∑ i ∈ range m, e (i * x)‖
  have hs : S * (4 * |(r : ℝ)| / p) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (tail_chord hp' hr) (norm_nonneg _)).trans (tail_geom m x)
  have hb : S ≤ 2 / (4 * |(r : ℝ)| / p) := (le_div_iff₀ (by positivity)).mpr hs
  unfold wt ker
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ (m : ℝ) / p * ((2 / (4 * |(r : ℝ)| / p)) / m) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hb hm'.le) 2) (by positivity)
    _ = _ := by field_simp; ring

private lemma tail_step {A n : ℝ} (ha : 1 ≤ A) (hn : A < n) :
    1 / (4 * n ^ 2) ≤ 2 * (1 / (A + n) - 1 / (A + n + 1)) := by
  have ha' : 0 < A := by linarith
  have hn' : 0 < n := ha'.trans hn
  have h : (A + n) * (A + n + 1) ≤ 8 * n ^ 2 :=
    calc
      _ ≤ (2*n) * (4*n) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  rw [div_sub_div _ _ (by positivity) (by positivity), ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma tail_side {p m : ℕ} {A : ℝ} (hm : 0 < m) (hp : 0 < p) (ha : 1 ≤ A)
    (s : Finset ℤ) (hs : ∀ r ∈ s, r ∈ grid p ∧ A < |(r : ℝ)|)
    (hi : Set.InjOn Int.natAbs ↑s) :
    ∑ r ∈ s, wt p m r ≤ (p : ℝ) / m * 2 * (1 / A) := by
  have ha' : 0 < A := by linarith
  let f : ℕ → ℝ := fun n => 1 / (A + n)
  let d : ℕ → ℝ := fun n => f n - f (n + 1)
  have hsub : s.image Int.natAbs ⊆ range (p + 1) := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hn
    have := tail_grid_abs (hs r hr).1
    rw [mem_range]
    omega
  have hd (n : ℕ) : 0 ≤ d n := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity : 0 < A + (n : ℝ))
    simp
  have hsum : ∑ r ∈ s, d r.natAbs ≤ 1 / A := by
    rw [← sum_image (f := d) hi]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hd n)).trans ?_
    change ∑ n ∈ range (p + 1), (f n - f (n + 1)) ≤ 1 / A
    rw [sum_range_sub']
    exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])
  calc
    _ ≤ ∑ r ∈ s, (p : ℝ) / m * 2 * d r.natAbs := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hgrid, hgt⟩ := hs r hr
      refine (wt_le_inv_sq hm hp hgrid (ha'.trans hgt)).trans ?_
      have hdiff : d r.natAbs = 1 / (A + |(r : ℝ)|) - 1 / (A + |(r : ℝ)| + 1) := by
        simp only [d, f, Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs, add_assoc]
      rw [hdiff, mul_assoc ((p : ℝ) / m) 2]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_step ha hgt)
        (by positivity : 0 ≤ (p : ℝ) / m))
      apply le_of_eq
      rw [div_mul_div_comm, mul_one, ← mul_assoc, mul_comm (m : ℝ) 4]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

theorem wt_tail_four {p m : ℕ} {T : ℝ} (hm : 0 < m) (hp : 9 * m < p) (hT : 1 ≤ T) :
    ∑ r ∈ (grid p).filter (fun (r : ℤ) => T * p / m < |(r : ℝ)|), wt p m r ≤ 4 / T := by
  have hp0 : 0 < p := by omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp0
  have ht : 0 < T := by linarith
  let A := T * p / m
  have ha : 1 ≤ A := by
    apply (le_div_iff₀ hm').mpr
    have hmp : (m : ℝ) ≤ p := by exact_mod_cast (by omega : m ≤ p)
    exact mul_le_mul hT hmp hm'.le ht.le
  let s := (grid p).filter (fun (r : ℤ) => A < |(r : ℝ)|)
  have hside (q : ℤ → Prop) [DecidablePred q]
      (hi : Set.InjOn Int.natAbs {r | q r}) :
      ∑ r ∈ s.filter q, wt p m r ≤ 2 / T := by
    refine (tail_side hm hp0 ha _ ?_ ?_).trans ?_
    · intro r hr
      exact mem_filter.mp (mem_filter.mp hr).1
    · exact hi.mono fun r hr => (mem_filter.mp hr).2
    · unfold A
      apply le_of_eq
      field_simp
  change ∑ r ∈ s, wt p m r ≤ 4 / T
  rw [← sum_filter_add_sum_filter_not s (fun r => 0 ≤ r)]
  have h₁ := hside (fun r => 0 ≤ r) (by
    intro x hx y hy he
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    omega)
  have h₂ := hside (fun r => ¬ 0 ≤ r) (by
    intro x hx y hy he
    change ¬ 0 ≤ x at hx
    change ¬ 0 ≤ y at hy
    omega)
  exact (add_le_add h₁ h₂).trans (by apply le_of_eq; ring)

theorem wt_tail {p m : ℕ} {T : ℝ} (hm : 0 < m) (hp : 9 * m < p) (hT : 1 ≤ T) :
    ∑ r ∈ (grid p).filter (fun (r : ℤ) => T * p / m < |(r : ℝ)|), wt p m r ≤ 10 / T := by
  exact (wt_tail_four hm hp hT).trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))

end V17
end
end Sourcetail

section Sourcehar
noncomputable section
open Filter Finset
open scoped Classical
namespace V17

lemma band_sum_sub {E : Type*} [AddCommGroup E] (K : ℕ) {x y : ℝ}
    (hxy : x ≤ y) (f : ℕ → E) :
    ∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => x < Real.log n ∧ Real.log n ≤ y), f n =
      (∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ y), f n) -
      (∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ x), f n) := by
  have hs : (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ x) ⊆
      (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ y) := by
    intro n hn
    obtain ⟨hn, hx⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn, hx.trans hxy⟩
  rw [← sum_sdiff_eq_sub hs]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, Finset.mem_sdiff, ← not_le]
  tauto

lemma band_prefix_harmonic {K : ℕ} (hk : 1 ≤ K) {x : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ h K) :
    (∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ x), 1 / (n:ℝ)) ∈
      Set.Icc x (1+x) := by
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hcut : Real.exp x ≤ K := by
    simpa only [h, Real.exp_log hk'] using Real.exp_le_exp.mpr hxk
  have heq : (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ x) = Icc 1 ⌊Real.exp x⌋₊ := by
    ext n
    by_cases hn : 1 ≤ n
    · have hp : (0:ℝ) < n := by exact_mod_cast hn
      simp only [mem_filter, mem_Icc, hn, true_and, Real.log_le_iff_le_exp hp,
        Nat.le_floor_iff (Real.exp_pos x).le]
      exact ⟨And.right, fun hnx => ⟨Nat.cast_le.mp (hnx.trans hcut), hnx⟩⟩
    · simp [hn]
  rw [heq]
  have hlo := log_le_harmonic_floor (Real.exp x) (Real.exp_pos _).le
  have hup := harmonic_floor_le_one_add_log (Real.exp x) (Real.one_le_exp_iff.mpr hx)
  simpa only [Set.mem_Icc, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, Real.log_exp, one_div] using And.intro hlo hup

lemma band_harmonic {K : ℕ} (hk : 1 ≤ K) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyk : y ≤ h K) :
    (∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => x < Real.log n ∧ Real.log n ≤ y), 1 / (n:ℝ)) ∈
      Set.Icc (y-x-1) (1+(y-x)) := by
  rw [band_sum_sub K hxy]
  obtain ⟨hxl, hxu⟩ := band_prefix_harmonic hk hx (hxy.trans hyk)
  obtain ⟨hyl, hyu⟩ := band_prefix_harmonic hk (hx.trans hxy) hyk
  constructor <;> linarith

lemma band_freq_bounds {K : ℕ} {ε : ℝ} (he' : ε < 1/2)
    (hh : 100 ≤ h K) (hb : 100000 ≤ B K ε) :
    B K ε < freq K ε ∧ freq K ε + B K ε / 10000 < h K - 2 * Real.log (h K) := by
  have h1 : 1 ≤ h K := by linarith
  have h0 : 0 < h K := by linarith
  have hp : 20 * h K ≤ (P K : ℝ) ∧ (P K : ℝ) ≤ 22 * h K := by
    unfold P
    push_cast
    constructor
    · linarith [Nat.le_ceil (10 * h K)]
    · linarith [Nat.ceil_lt_add_one (show 0 ≤ 10 * h K by positivity)]
  have hp0 : (0:ℝ) < P K := by linarith [hp.1]
  have hd : 1/11 ≤ delta K ∧ delta K ≤ 1/10 := by
    unfold delta
    rw [le_div_iff₀ hp0, div_le_iff₀ hp0]
    constructor <;> linarith [hp.1, hp.2]
  have hm : M K ε = ⌊(B K ε)^2⌋₊ := by
    unfold M B
    rw [← pow_mul]
  have hml : 10 * B K ε < (M K ε : ℝ) := by
    rw [hm]
    nlinarith [Nat.lt_floor_add_one ((B K ε)^2)]
  have hmu : (M K ε : ℝ) ≤ Real.sqrt (h K) := by
    rw [hm]
    refine (Nat.floor_le (sq_nonneg _)).trans ?_
    unfold B R
    rw [← pow_mul, ← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le h1
    norm_num
    linarith
  have hs : 10 * Real.sqrt (h K) ≤ h K := by
    nlinarith [Real.sq_sqrt h0.le, sq_nonneg (Real.sqrt (h K) - 10)]
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h0)
  rw [Real.log_sqrt h0.le] at hlog
  unfold freq
  have hm0 : 0 ≤ (M K ε : ℝ) := Nat.cast_nonneg _
  constructor
  · linarith [mul_le_mul_of_nonneg_left hd.1 hm0]
  · linarith [mul_le_mul_of_nonneg_left hd.2 hm0]

lemma band_parameters_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧ 100 ≤ h K ∧ 100000 ≤ B K ε ∧
      B K ε < freq K ε ∧ freq K ε + B K ε / 10000 < h K - 2 * Real.log (h K) := by
  have th : Tendsto h atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tr : Tendsto (fun K => R K ε) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < ε / 100 by positivity)).comp th
  have tb : Tendsto (fun K => B K ε) atTop atTop :=
    (tendsto_pow_atTop (show (10:ℕ) ≠ 0 by decide)).comp tr
  filter_upwards [eventually_ge_atTop 1, th.eventually (eventually_ge_atTop 100),
    tb.eventually (eventually_ge_atTop 100000)] with K hk hh hb
  exact ⟨hk, hh, hb, band_freq_bounds he' hh hb⟩

lemma band_disjoint {K : ℕ} {ε : ℝ} (hf : B K ε ≤ freq K ε) :
    Disjoint (low K ε) (side K ε) := by
  refine Finset.disjoint_left.mpr ?_
  intro n hn hs
  exact (not_lt_of_ge ((mem_filter.mp hn).2.trans hf)) (mem_filter.mp hs).2.1

lemma band_harmonics_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, Disjoint (low K ε) (side K ε) ∧
      (∑ n ∈ low K ε, 1 / (n:ℝ)) ∈ Set.Icc (0.9 * B K ε) (1.1 * B K ε) ∧
      (∑ n ∈ side K ε, 1 / (n:ℝ)) ∈
        Set.Icc (0.9 * (B K ε / 10000)) (1.1 * (B K ε / 10000)) := by
  filter_upwards [band_parameters_eventually he he'] with K hK
  obtain ⟨hk, hh, hb, hf, htop⟩ := hK
  have hlog := Real.log_nonneg (show 1 ≤ h K by linarith)
  have hu : freq K ε + B K ε / 10000 ≤ h K := by linarith
  have hl : B K ε ≤ h K := by linarith
  refine ⟨band_disjoint hf.le, ?_, ?_⟩
  · unfold low
    obtain ⟨h₁,h₂⟩ := band_prefix_harmonic hk (by linarith) hl
    constructor <;> linarith
  · unfold side
    obtain ⟨h₁,h₂⟩ := band_harmonic hk (x := freq K ε) (by linarith) (by linarith) hu
    constructor <;> linarith

lemma band_log_cut_iff {K n : ℕ} (hk : 1 ≤ K) (hh : 0 < h K) (hn : 1 ≤ n) :
    (n:ℝ) ≤ K / (h K)^2 ↔ Real.log n ≤ h K - 2 * Real.log (h K) := by
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Real.log_le_log_iff hn' (by positivity), Real.log_div hk'.ne' (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  rfl

lemma band_high_harmonic {K : ℕ} (hk : 1 ≤ K) (hh : 1 ≤ h K) :
    (∑ n ∈ (Icc 1 K : Finset ℕ).filter
      (fun (n : ℕ) => h K - 2 * Real.log (h K) < Real.log n), 1 / (n:ℝ)) ≤
      1 + 2 * Real.log (h K) := by
  have hch : h K - 2 * Real.log (h K) ≤ h K := by linarith [Real.log_nonneg hh]
  have hc : 0 ≤ h K - 2 * Real.log (h K) := by
    have hh' : 0 < h K := by linarith
    have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hh')
    rw [Real.log_sqrt hh'.le] at hl
    nlinarith [Real.sq_sqrt hh'.le, sq_nonneg (Real.sqrt (h K) - 2)]
  have hu := (band_harmonic hk hc hch le_rfl).2
  have heq : (Icc 1 K : Finset ℕ).filter
      (fun (n : ℕ) => h K - 2 * Real.log (h K) < Real.log n ∧ Real.log n ≤ h K) =
      (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => h K - 2 * Real.log (h K) < Real.log n) := by
    apply Finset.filter_congr
    intro n hn
    obtain ⟨hn, hnk⟩ := mem_Icc.mp hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    exact and_iff_left (Real.log_le_log hn' (Nat.cast_le.mpr hnk))
  rw [heq] at hu
  linarith

lemma band_high_eventually :
    ∀ᶠ K : ℕ in atTop,
    (∑ n ∈ (Icc 1 K : Finset ℕ).filter
      (fun (n : ℕ) => h K - 2 * Real.log (h K) < Real.log n), 1 / (n:ℝ)) ≤
      1 + 2 * Real.log (h K) := by
  have th : Tendsto h atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, th.eventually (eventually_ge_atTop 1)] with K hk hh
  exact band_high_harmonic hk hh

lemma band_mid_mem {K : ℕ} {ε : ℝ} (hk : 1 ≤ K) (hh : 1 ≤ h K)
    (hb : 0 ≤ B K ε) (hf : B K ε < freq K ε)
    (htop : freq K ε + B K ε / 10000 < h K - 2 * Real.log (h K)) (n : ℕ) :
    n ∈ mid K ε ↔ 1 ≤ n ∧
      ((B K ε < Real.log n ∧ Real.log n ≤ freq K ε) ∨
       (freq K ε + B K ε / 10000 < Real.log n ∧ Real.log n ≤ h K - 2 * Real.log (h K))) := by
  by_cases hn : 1 ≤ n
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
    have he : n ≤ K ↔ Real.log n ≤ h K :=
      (Nat.cast_le (α := ℝ)).symm.trans (Real.log_le_log_iff hn' hk').symm
    have hupper : h K - 2 * Real.log (h K) ≤ h K := by linarith [Real.log_nonneg hh]
    have hstart : freq K ε ≤ freq K ε + B K ε / 10000 := by linarith
    simp only [mid, low, side, mem_filter, Finset.mem_sdiff, Finset.mem_union, mem_Icc, hn, true_and, he,
      band_log_cut_iff hk (by linarith) hn]
    constructor
    · rintro ⟨⟨hu, hex⟩, hc⟩
      rcases le_or_gt (Real.log n) (freq K ε) with hl | hl
      · exact Or.inl ⟨lt_of_not_ge fun hx => hex (.inl ⟨hu, hx⟩), hl⟩
      · exact Or.inr ⟨lt_of_not_ge fun hx => hex (.inr ⟨hu, hl, hx⟩), hc⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · have hc := (hy.trans hstart).trans htop.le
        refine ⟨⟨hc.trans hupper, ?_⟩, hc⟩
        rintro (⟨_, hl⟩ | ⟨_, hs, _⟩)
        · exact hx.not_ge hl
        · exact hy.not_gt hs
      · refine ⟨⟨hy.trans hupper, ?_⟩, hy⟩
        rintro (⟨_, hl⟩ | ⟨_, _, hs⟩)
        · exact ((hf.trans_le hstart).trans hx).not_ge hl
        · exact hx.not_ge hs
  · simp [mid, hn]

lemma band_support_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, B K ε < freq K ε ∧
      freq K ε + B K ε / 10000 < h K - 2 * Real.log (h K) ∧
      ∀ n : ℕ, n ∈ mid K ε ↔ 1 ≤ n ∧
        ((B K ε < Real.log n ∧ Real.log n ≤ freq K ε) ∨
         (freq K ε + B K ε / 10000 < Real.log n ∧ Real.log n ≤ h K - 2 * Real.log (h K))) := by
  filter_upwards [band_parameters_eventually he he'] with K hK
  obtain ⟨hk, hh, hb, hf, htop⟩ := hK
  exact ⟨hf, htop, band_mid_mem (ε := ε) hk (by linarith) (by linarith) hf htop⟩

lemma band_mid_sum_eventually {E : Type*} [AddCommGroup E] {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, ∀ f : ℕ → E,
      ∑ n ∈ mid K ε, f n =
        ((∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ freq K ε), f n) -
         (∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ B K ε), f n)) +
        ((∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ h K - 2 * Real.log (h K)), f n) -
         (∑ n ∈ (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => Real.log n ≤ freq K ε + B K ε / 10000), f n)) := by
  filter_upwards [band_parameters_eventually he he'] with K hK
  obtain ⟨hk, hh, hb, hf, htop⟩ := hK
  intro f
  rw [← band_sum_sub K hf.le f, ← band_sum_sub K htop.le f]
  let s := (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => B K ε < Real.log n ∧ Real.log n ≤ freq K ε)
  let v := (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) =>
    freq K ε + B K ε / 10000 < Real.log n ∧ Real.log n ≤ h K - 2 * Real.log (h K))
  have hd : Disjoint s v := by
    refine Finset.disjoint_left.mpr ?_
    intro n hs hv
    linarith [(mem_filter.mp hs).2.2, (mem_filter.mp hv).2.1]
  have hm : mid K ε = s ∪ v := by
    ext n
    have hm' := band_mid_mem (ε := ε) hk (by linarith) (by linarith) hf htop n
    rw [Finset.mem_union]
    constructor
    · intro hn
      have hi := (Finset.mem_sdiff.mp (mem_filter.mp hn).1).1
      exact ((hm'.mp hn).2).imp (fun hx => mem_filter.mpr ⟨hi,hx⟩)
        (fun hx => mem_filter.mpr ⟨hi,hx⟩)
    · rintro (hs | hv)
      · exact hm'.mpr ⟨(mem_Icc.mp (mem_filter.mp hs).1).1, .inl (mem_filter.mp hs).2⟩
      · exact hm'.mpr ⟨(mem_Icc.mp (mem_filter.mp hv).1).1, .inr (mem_filter.mp hv).2⟩
  rw [hm, sum_union hd]

lemma band_total_sum_eventually {E : Type*} [AddCommGroup E] {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, ∀ f : ℕ → E,
      ∑ n ∈ Icc 1 K, f n =
        (∑ n ∈ low K ε, f n) + (∑ n ∈ side K ε, f n) + (∑ n ∈ mid K ε, f n) +
        ∑ n ∈ (Icc 1 K : Finset ℕ).filter
          (fun (n : ℕ) => h K - 2 * Real.log (h K) < Real.log n), f n := by
  filter_upwards [band_parameters_eventually he he'] with K hK
  obtain ⟨hk, hh, hb, hf, htop⟩ := hK
  intro f
  have hsub : low K ε ∪ side K ε ⊆ Icc 1 K :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let s := Icc 1 K \ (low K ε ∪ side K ε)
  have hhigh : s.filter (fun (n : ℕ) => ¬ (n:ℝ) ≤ K / (h K)^2) =
      (Icc 1 K : Finset ℕ).filter
        (fun (n : ℕ) => h K - 2 * Real.log (h K) < Real.log n) := by
    ext n
    simp only [s, mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hn, _⟩, hx⟩
      rw [band_log_cut_iff hk (by linarith) (mem_Icc.mp hn).1] at hx
      exact ⟨hn, lt_of_not_ge hx⟩
    · rintro ⟨hn, hx⟩
      refine ⟨⟨hn, ?_⟩, ?_⟩
      · intro hm
        rcases Finset.mem_union.mp hm with hl | hs
        · linarith [(mem_filter.mp hl).2]
        · linarith [(mem_filter.mp hs).2.2]
      · rw [band_log_cut_iff hk (by linarith) (mem_Icc.mp hn).1]
        exact hx.not_ge
  rw [← sum_union (band_disjoint hf.le), add_assoc, ← hhigh]
  unfold mid
  rw [sum_filter_add_sum_filter_not, sum_sdiff_eq_sub hsub]
  abel

end V17
end
end Sourcehar

section Sourcequant
noncomputable section
open MeasureTheory Filter Finset ProbabilityTheory
open scoped Classical ComplexConjugate
namespace V17
namespace Narrow

def uni : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem uni_prob : IsProbabilityMeasure uni := by
  constructor
  simp [uni, Real.volume_Icc]

theorem cube (K : ℕ) : μ K = Measure.pi (fun _ : Fin (K+1) => uni) := by
  unfold μ uni
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem cube_prob (K : ℕ) : IsProbabilityMeasure (μ K) := by
  have := uni_prob
  rw [cube]
  infer_instance

variable {K : ℕ}

theorem ci {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X K → E} (hf : Continuous f) : Integrable f (μ K) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

def term (n : ℕ) (c x : ℝ) : ℂ :=
  e (2*Real.pi*x - c*Real.log n) / (Real.sqrt n:ℂ)

theorem term_cts (n : ℕ) (c : ℝ) : Continuous (term n c) := by
  unfold term e
  fun_prop

theorem term_sq (n : ℕ) (c x : ℝ) : ‖term n c x‖^2 = 1 / (n : ℝ) := by
  unfold term e
  rw [norm_div, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem term_zero (n : ℕ) (c : ℝ) (m : ℕ) (hm : m ≠ 0) :
    (∫ x, term n c x ^ m ∂uni) = 0 := by
  let w : ℂ := m * (2 * (Real.pi : ℂ) * Complex.I)
  have hw : w ≠ 0 := by
    unfold w
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have hterm : ∀ x : ℝ, term n c x ^ m =
      Complex.exp (w * x) * (e (-(c * Real.log n)) / (Real.sqrt n : ℂ))^m := by
    intro x
    unfold term e w
    rw [div_pow, div_pow, ← mul_div_assoc, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  simp_rw [hterm]
  rw [integral_mul_const]
  unfold uni
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hw]
  simp [w, Complex.exp_nat_mul_two_pi_mul_I]

theorem coordinate_zero (i : Fin (K+1)) (n : ℕ) (c : ℝ) (m : ℕ) (hm : m ≠ 0) :
    (∫ y, term n c (y i) ^ m ∂μ K) = 0 := by
  have := uni_prob
  rw [cube]
  have he := measurePreserving_eval (fun _ : Fin (K+1) => uni) i
  exact (integral_map he.measurable.aemeasurable
    (f := fun x : ℝ => term n c x ^ m) ((term_cts n c).pow m).aestronglyMeasurable).symm.trans
    (by rw [he.map_eq]; exact term_zero n c m hm)

theorem block_cts (K : ℕ) (s : Finset ℕ) (c : ℝ) : Continuous (block K s c) := by
  unfold block e
  fun_prop

theorem val_idx {n : ℕ} (hn : n ∈ Icc 1 K) : (Fin.ofNat (K+1) n).val = n :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_Icc.mp hn).2)

def idx (K : ℕ) (s : Finset ℕ) := s.image (Fin.ofNat (K+1))

def subtotal (K : ℕ) (s : Finset ℕ) (c : ℝ) (v : ↥(idx K s) → ℝ) : ℂ :=
  ∑ i, term i.val.val c (v i)

theorem subtotal_cts (K : ℕ) (s : Finset ℕ) (c : ℝ) : Continuous (subtotal K s c) := by
  unfold subtotal term e
  fun_prop

theorem subtotal_eq {s : Finset ℕ} (hs : s ⊆ Icc 1 K) (c : ℝ) (y : X K) :
    subtotal K s c (fun i => y i.val) = block K s c y := by
  unfold subtotal
  rw [Finset.sum_coe_sort (idx K s) (fun i => term i.val c (y i))]
  unfold idx
  rw [Finset.sum_image]
  · refine sum_congr rfl fun n hn => ?_
    rw [val_idx (hs hn)]
    rfl
  · intro n hn j hj he
    simpa only [val_idx (hs hn), val_idx (hs hj)] using congrArg Fin.val he

theorem indep {s t : Finset ℕ} (hs : s ⊆ Icc 1 K) (ht : t ⊆ Icc 1 K)
    (hd : Disjoint s t) (c : ℝ) :
    IndepFun (block K s c) (block K t c) (μ K) := by
  have := uni_prob
  have di : Disjoint (idx K s) (idx K t) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
    obtain ⟨j, hj, he⟩ := mem_image.mp hj
    have he' : j = n := by
      simpa only [val_idx (hs hn), val_idx (ht hj)] using congrArg Fin.val he
    exact Finset.disjoint_left.mp hd hn (he' ▸ hj)
  have hh : iIndepFun (fun (i : Fin (K+1)) (y : X K) => y i) (μ K) := by
    rw [cube]
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h1 := (hh.indepFun_finset _ _ di (fun i => measurable_pi_apply i)).comp
    (subtotal_cts K s c).measurable (subtotal_cts K t c).measurable
  simpa only [Function.comp_def, subtotal_eq hs, subtotal_eq ht] using h1


theorem cross_zero {U Y : X K → ℂ} (hu : Continuous U) (hy : Continuous Y)
    (hi : IndepFun U Y (μ K)) (m : ℕ) (hm : (∫ y, U y ^ m ∂μ K) = 0)
    (g : ℂ → ℂ) (hg : Continuous g) :
    (∫ y, (U y ^ m * g (Y y)).re ∂μ K) = 0 := by
  have hi' : Integrable (fun y => U y ^ m * g (Y y)) (μ K) :=
    ci ((hu.pow m).mul (hg.comp hy))
  have hzero := hi.integral_fun_comp_mul_comp (f := fun z => z ^ m) (g := g)
    hu.aemeasurable hy.aemeasurable (by fun_prop) hg.aestronglyMeasurable
  rw [hm, zero_mul] at hzero
  exact (integral_re hi').trans (by rw [hzero]; simp)

theorem expand_two (x y : ℂ) (v : ℝ) (hx : ‖x‖^2 = v) :
    ‖x+y‖^2 = v + ‖y‖^2 + (x^1 * (2 * conj y)).re := by
  subst v
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_one]
  norm_num
  ring

theorem expand_four (x y : ℂ) (v : ℝ) (hx : ‖x‖^2 = v) :
    ‖x+y‖^4 = v^2 + (4*v) * ‖y‖^2 + ‖y‖^4 +
      (x^1 * (4 * ((v:ℂ) + (‖y‖:ℂ)^2) * conj y)).re +
      (x^2 * (2 * (conj y)^2)).re := by
  subst v
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul ‖y‖]
  simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re,
    Complex.add_im, pow_one, pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

theorem increment {U Y : X K → ℂ} (hu : Continuous U) (hy : Continuous Y)
    (hi : IndepFun U Y (μ K)) {v : ℝ} (hv : ∀ y, ‖U y‖^2 = v)
    (hm : ∀ m : ℕ, m ≠ 0 → (∫ y, U y ^ m ∂μ K) = 0) :
    (∫ y, ‖U y + Y y‖^2 ∂μ K) = v + (∫ y, ‖Y y‖^2 ∂μ K) ∧
    (∫ y, ‖U y + Y y‖^4 ∂μ K) = v^2 + (4*v) * (∫ y, ‖Y y‖^2 ∂μ K) +
      (∫ y, ‖Y y‖^4 ∂μ K) := by
  have := cube_prob K
  constructor
  · simp_rw [fun y => expand_two (U y) (Y y) v (hv y)]
    rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      cross_zero hu hy hi 1 (hm 1 one_ne_zero) (fun z => 2 * conj z) (by fun_prop),
      integral_add (integrable_const _) (ci (by fun_prop)), integral_const]
    simp
  · simp_rw [fun y => expand_four (U y) (Y y) v (hv y)]
    rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      cross_zero hu hy hi 2 (hm 2 (by decide)) (fun z => 2 * (conj z)^2) (by fun_prop),
      integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      cross_zero hu hy hi 1 (hm 1 one_ne_zero)
        (fun z => 4 * ((v:ℂ) + (‖z‖:ℂ)^2) * conj z) (by fun_prop),
      integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_add (integrable_const _) (ci (by fun_prop)), integral_const_mul, integral_const]
    simp

theorem moments {s : Finset ℕ} (hs : s ⊆ Icc 1 K) (c : ℝ) :
    (∫ y, ‖block K s c y‖^2 ∂μ K) = ∑ n ∈ s, 1 / (n : ℝ) ∧
    (∫ y, ‖block K s c y‖^4 ∂μ K) ≤ 2 * (∑ n ∈ s, 1 / (n : ℝ))^2 := by
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert n s hn ih =>
    have hns : {n} ⊆ Icc 1 K := (Finset.singleton_subset_iff.mpr (hs (mem_insert_self _ _)))
    have hss : s ⊆ Icc 1 K := (Finset.subset_insert _ _).trans hs
    have hi := indep hns hss (Finset.disjoint_singleton_left.mpr hn) c
    have hv : ∀ y, ‖block K {n} c y‖^2 = 1 / (n : ℝ) := by
      intro y
      simpa only [block, Finset.sum_singleton, term] using
        term_sq n c (y (Fin.ofNat (K+1) n))
    have hm : ∀ m : ℕ, m ≠ 0 → (∫ y, block K {n} c y ^ m ∂μ K) = 0 := by
      intro m hm
      simpa only [block, Finset.sum_singleton, term] using
        coordinate_zero (K := K) (Fin.ofNat (K+1) n) n c m hm
    have hadd : ∀ y, block K (insert n s) c y = block K {n} c y + block K s c y := by
      intro y
      simp only [block, sum_insert hn, sum_singleton]
    obtain ⟨h2,h4⟩ := increment (block_cts K {n} c) (block_cts K s c) hi hv hm
    obtain ⟨i2,i4⟩ := ih hss
    simp_rw [hadd, h2, h4, i2, sum_insert hn]
    exact ⟨True.intro, by nlinarith [sq_nonneg (1 / (n:ℝ))]⟩

def shell (r : ℝ) : Set ℂ := {z | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 8*r}

theorem shell_meas (r : ℝ) : MeasurableSet (shell r) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem majorant (r : ℝ) (hr : 0 < r) (z : ℂ) :
    8 * r^2 * ‖z‖^2 ≤ ‖z‖^4 + 2*r^4 + (shell r).indicator (fun _ => 16*r^4) z := by
  by_cases hz : z ∈ shell r
  · rw [Set.indicator_of_mem hz]
    nlinarith only [sq_nonneg (‖z‖^2 - 4*r^2), sq_nonneg (r^2)]
  rw [Set.indicator_of_notMem hz]
  by_cases hl : r/2 ≤ ‖z‖
  · have hu : 8*r ≤ ‖z‖ := le_of_not_ge fun hu => hz ⟨hl,hu⟩
    have hsq : 8*r^2 ≤ ‖z‖^2 := by nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 8*r) (norm_nonneg z) |>.2 hu]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖z‖), sq_nonneg (r^2)]
  · have hsq := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ r/2)).2 (le_of_not_ge hl)
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg r), sq_nonneg (‖z‖^2)]

theorem shell_prob {s : Finset ℕ} (hs : s ⊆ Icc 1 K) (c r : ℝ) (hr : 0 < r)
    (hl : 9 * r^2 / 10 ≤ ∑ n ∈ s, 1 / (n : ℝ))
    (hu : (∑ n ∈ s, 1 / (n : ℝ)) ≤ 11 * r^2 / 10) :
    1 / 8 ≤ (μ K).real (block K s c ⁻¹' shell r) := by
  have := cube_prob K
  let E := block K s c ⁻¹' shell r
  have hE : MeasurableSet E := (block_cts K s c).measurable (shell_meas r)
  have hc := block_cts K s c
  have hpt : ∀ y : X K, 8 * r^2 * ‖block K s c y‖^2 ≤
      ‖block K s c y‖^4 + 2*r^4 + E.indicator (fun _ => 16*r^4) y := by
    intro y
    simpa only [E, Set.indicator, Set.mem_preimage] using majorant r hr (block K s c y)
  have h := integral_mono (μ := μ K)
    (f := fun y => 8 * r^2 * ‖block K s c y‖^2)
    (g := fun y => ‖block K s c y‖^4 + 2*r^4 + E.indicator (fun _ => 16*r^4) y)
    (ci (by fun_prop))
    ((ci (f := fun y => ‖block K s c y‖^4 + 2*r^4) (by fun_prop)).add
      ((integrable_const (16*r^4)).indicator hE)) hpt
  obtain ⟨h2,h4⟩ := moments hs c
  rw [integral_const_mul, h2, integral_add (ci (by fun_prop)) ((integrable_const _).indicator hE),
    integral_add (ci (by fun_prop)) (integrable_const _), integral_const, integral_indicator_const _ hE] at h
  simp only [smul_eq_mul, probReal_univ, one_mul] at h
  have hs0 : 0 ≤ ∑ n ∈ s, 1 / (n : ℝ) := le_trans (by positivity) hl
  have hs2 := (sq_le_sq₀ hs0 (by positivity)).2 hu
  change 1 / 8 ≤ (μ K).real E
  apply le_of_mul_le_mul_right _ (show 0 < r^4 by positivity)
  linarith only [h, h4, hs2, mul_le_mul_of_nonneg_left hl (sq_nonneg r), sq_nonneg (r^2)]

end Narrow

def twoBand (K : ℕ) (ε c : ℝ) : Set (X K) :=
  {y | Real.sqrt (B K ε) / 2 ≤ ‖block K (low K ε) c y‖ ∧
    ‖block K (low K ε) c y‖ ≤ 8 * Real.sqrt (B K ε) ∧
    Real.sqrt (B K ε) / 200 ≤ ‖block K (side K ε) c y‖ ∧
    ‖block K (side K ε) c y‖ ≤ 8 * Real.sqrt (B K ε) / 100}

open Narrow in
theorem twoBand_eq (K : ℕ) (ε c : ℝ) :
    twoBand K ε c =
      (block K (low K ε) c ⁻¹' shell (Real.sqrt (B K ε))) ∩
      (block K (side K ε) c ⁻¹' shell (Real.sqrt (B K ε) / 100)) := by
  ext y
  simp only [twoBand, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, shell, and_assoc]
  rw [show Real.sqrt (B K ε) / 100 / 2 = Real.sqrt (B K ε) / 200 by ring,
    show 8 * (Real.sqrt (B K ε) / 100) = 8 * Real.sqrt (B K ε) / 100 by ring]

open Narrow in
theorem twoBand_meas (K : ℕ) (ε c : ℝ) : MeasurableSet (twoBand K ε c) := by
  rw [twoBand_eq]
  exact ((block_cts K _ c).measurable (shell_meas _)).inter
    ((block_cts K _ c).measurable (shell_meas _))

open Narrow in
theorem twoBand_prob {K : ℕ} {ε : ℝ} (hB : 0 < B K ε)
    (hd : Disjoint (low K ε) (side K ε))
    (hl : (∑ n ∈ low K ε, 1 / (n : ℝ)) ∈ Set.Icc (9 * B K ε / 10) (11 * B K ε / 10))
    (hs : (∑ n ∈ side K ε, 1 / (n : ℝ)) ∈
      Set.Icc (9 * (B K ε / 10000) / 10) (11 * (B K ε / 10000) / 10))
    (c : ℝ) : 1 / 64 ≤ (μ K).real (twoBand K ε c) := by
  have hlow : low K ε ⊆ Icc 1 K := filter_subset _ _
  have hside : side K ε ⊆ Icc 1 K := filter_subset _ _
  have hr := Real.sqrt_pos.mpr hB
  have hsq := Real.sq_sqrt hB.le
  have hsq' : (Real.sqrt (B K ε) / 100)^2 = B K ε / 10000 := by
    rw [div_pow, hsq]
    norm_num
  have h1 := shell_prob hlow c _ hr (by rw [hsq]; exact hl.1) (by rw [hsq]; exact hl.2)
  have h2 := shell_prob hside c (Real.sqrt (B K ε) / 100) (by positivity)
    (by rw [hsq']; exact hs.1) (by rw [hsq']; exact hs.2)
  have hi := indep hlow hside hd c
  rw [twoBand_eq, Measure.real, hi.measure_inter_preimage_eq_mul _ _ (shell_meas _) (shell_meas _),
    ENNReal.toReal_mul]
  rw [show (1 : ℝ) / 64 = 1 / 8 * (1 / 8) by norm_num]
  exact mul_le_mul h1 h2 (by norm_num) (by positivity)

theorem eventually_twoBand (ε : ℝ)
    (hd : ∀ᶠ K in atTop, Disjoint (low K ε) (side K ε))
    (hl : ∀ᶠ K in atTop, (∑ n ∈ low K ε, 1 / (n : ℝ)) ∈
      Set.Icc (9 * B K ε / 10) (11 * B K ε / 10))
    (hs : ∀ᶠ K in atTop, (∑ n ∈ side K ε, 1 / (n : ℝ)) ∈
      Set.Icc (9 * (B K ε / 10000) / 10) (11 * (B K ε / 10000) / 10)) :
    ∀ᶠ K in atTop, ∀ c : ℝ, 1 / 1000 ≤ (μ K).real (twoBand K ε c) := by
  filter_upwards [eventually_ge_atTop 2, hd, hl, hs] with K hK hd' hl' hs' c
  have hh : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hb : 0 < B K ε := by unfold B R; positivity
  exact le_trans (by norm_num) (twoBand_prob hb hd' hl' hs' c)

theorem twoBand_law (K : ℕ) (ε c : ℝ) :
    (law K).real {p | p.2 ∈ twoBand K ε c} = (μ K).real (twoBand K ε c) := by
  have := Narrow.cube_prob K
  change ((μ K).prod (μ K)).real (Prod.snd ⁻¹' twoBand K ε c) = _
  rw [← Set.univ_prod, measureReal_prod_prod, probReal_univ, one_mul]

end V17
end
end Sourcequant
