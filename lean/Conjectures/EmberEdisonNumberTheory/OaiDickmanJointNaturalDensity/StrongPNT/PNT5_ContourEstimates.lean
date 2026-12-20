import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT5_ContourReflectedTail

open Set Function Filter Complex Real
open ComplexConjugate
open MeasureTheory

namespace Erdos970

lemma log_pow_over_xsq_integral_bounded :
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ), 3 < T → ∫ x in Set.Ioo (3 : ℝ) T, (Real.log x) ^ n / x ^ 2 < C := by
  have elt3 : Real.exp 1 < 3 := by
    linarith[Real.exp_one_lt_d9]
  have log3gt1: 1 < Real.log 3 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    exact elt3
  intro n
  induction n with
  | zero =>
    use 1
    constructor
    · norm_num
    · intro T hT
      have Tgt3 : (3 : ℝ) < T := hT
      simp only [pow_zero]
      have hx0 : ∀ x ∈ Set.uIcc (3 : ℝ) T, x ≠ 0 := by
        intro x hx h0
        rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have deriv_v : ∀ x ∈ Set.uIcc (3 : ℝ) T,
          HasDerivAt (fun y : ℝ ↦ -y⁻¹) (x⁻¹ ^ 2) x := by
        intro x hx
        have hd := (hasDerivAt_inv (hx0 x hx)).neg
        convert hd using 1
        rw [inv_pow]
        ring
      have int_v' : IntervalIntegrable (fun x : ℝ ↦ x⁻¹ ^ 2)
          MeasureTheory.volume (3 : ℝ) T := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
        exact (continuousAt_inv₀ (hx0 x hx)).pow 2
      have hconv : ∫ x in (3 : ℝ)..T, (1 : ℝ) / x ^ 2 =
          ∫ x in (3 : ℝ)..T, x⁻¹ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        change (1 : ℝ) / x ^ 2 = x⁻¹ ^ 2
        rw [one_div, ← inv_pow]
      have hval : ∫ x in (3 : ℝ)..T, (1 : ℝ) / x ^ 2 = 1 / 3 - T⁻¹ := by
        rw [hconv, intervalIntegral.integral_eq_sub_of_hasDerivAt deriv_v int_v']
        ring
      have hIoo : ∫ x in (3 : ℝ)..T, (1 : ℝ) / x ^ 2 =
          ∫ x in Set.Ioo (3 : ℝ) T, (1 : ℝ) / x ^ 2 := by
        rw [intervalIntegral.integral_of_le Tgt3.le]
        exact MeasureTheory.integral_Ioc_eq_integral_Ioo
      rw [← hIoo, hval]
      have hTinv : 0 < T⁻¹ := inv_pos.mpr (by linarith)
      linarith
  | succ d ih =>
    obtain ⟨Cd, Cdpos, IH⟩ := ih
    use (Real.log 3) ^ (d + 1) / 3 + ((d : ℝ) + 1) * Cd
    constructor
    · have logpowpos : (Real.log 3) ^ (d + 1) > 0 := by
        refine pow_pos ?_ (d + 1)
        linarith
      have :  0 < (Real.log 3) ^ (d + 1) / 3 := by
        exact div_pos logpowpos (by norm_num)
      have dbound : d + 1 ≥ 1 := by
        exact Nat.le_add_left 1 d
      have : Real.log 3 ^ (d + 1) / 3 + (↑d + 1) * Cd > 0 / 3 + 0 := by
        have term1_pos : 0 < Real.log 3 ^ (d + 1) / 3 := this
        have term2_pos : 0 < (↑d + 1) * Cd := by
          refine (mul_pos_iff_of_pos_right Cdpos).mpr ?_
          exact Nat.cast_add_one_pos d
        refine add_lt_add ?_ term2_pos
        refine div_lt_div₀ logpowpos ?_ ?_ ?_
        linarith
        linarith
        linarith
      ring_nf at this
      ring_nf
      exact this
    · intro T hT
      have hx0 : ∀ x ∈ Set.uIcc (3 : ℝ) T, x ≠ 0 := by
        intro x hx h0
        rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have cont_u : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ (d + 1)) (Set.uIcc (3 : ℝ) T) := by
        refine continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
        exact (Real.continuousAt_log (hx0 x hx)).pow (d + 1)
      have cont_v : ContinuousOn (fun x : ℝ ↦ -x⁻¹) (Set.uIcc (3 : ℝ) T) := by
        refine continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
        exact (continuousAt_inv₀ (hx0 x hx)).neg
      have deriv_u : ∀ x ∈ Set.Ioo (min (3 : ℝ) T) (max (3 : ℝ) T),
          HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (d + 1))
            (((d : ℝ) + 1) * ((Real.log x) ^ d * x⁻¹)) x := by
        intro x hx
        have hmin : min (3 : ℝ) T = 3 := min_eq_left hT.le
        have hx3 : (3 : ℝ) < x := lt_of_le_of_lt hmin.ge hx.1
        have hx0' : x ≠ 0 := by
          intro h0
          linarith
        have hd := (Real.hasDerivAt_log hx0').pow (d + 1)
        convert hd using 1
        rw [Nat.add_sub_cancel]
        push_cast
        ring
      have deriv_v : ∀ x ∈ Set.Ioo (min (3 : ℝ) T) (max (3 : ℝ) T),
          HasDerivAt (fun y : ℝ ↦ -y⁻¹) (x⁻¹ ^ 2) x := by
        intro x hx
        have hmin : min (3 : ℝ) T = 3 := min_eq_left hT.le
        have hx3 : (3 : ℝ) < x := lt_of_le_of_lt hmin.ge hx.1
        have hx0' : x ≠ 0 := by
          intro h0
          linarith
        have hd := (hasDerivAt_inv hx0').neg
        convert hd using 1
        rw [inv_pow]
        ring
      have cont_w : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ d * x⁻¹) (Set.uIcc (3 : ℝ) T) := by
        refine continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
        exact ((Real.continuousAt_log (hx0 x hx)).pow d).mul (continuousAt_inv₀ (hx0 x hx))
      have int_u' : IntervalIntegrable (fun x : ℝ ↦ ((d : ℝ) + 1) * ((Real.log x) ^ d * x⁻¹))
          MeasureTheory.volume (3 : ℝ) T :=
        ContinuousOn.intervalIntegrable (continuousOn_const.mul cont_w)
      have int_v' : IntervalIntegrable (fun x : ℝ ↦ x⁻¹ ^ 2)
          MeasureTheory.volume (3 : ℝ) T := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
        exact (continuousAt_inv₀ (hx0 x hx)).pow 2
      have IBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        cont_u cont_v deriv_u deriv_v int_u' int_v'
      have h1 : ∫ x in (3 : ℝ)..T, (Real.log x) ^ (d + 1) / x ^ 2 =
          ∫ x in (3 : ℝ)..T, (Real.log x) ^ (d + 1) * x⁻¹ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      have h2 : ∫ x in (3 : ℝ)..T, ((d : ℝ) + 1) * ((Real.log x) ^ d * x⁻¹) * (-x⁻¹) =
          -((d : ℝ) + 1) * ∫ x in (3 : ℝ)..T, (Real.log x) ^ d / x ^ 2 := by
        have h2' : ∫ x in (3 : ℝ)..T, ((d : ℝ) + 1) * ((Real.log x) ^ d * x⁻¹) * (-x⁻¹) =
            ∫ x in (3 : ℝ)..T, (-((d : ℝ) + 1)) * ((Real.log x) ^ d / x ^ 2) := by
          apply intervalIntegral.integral_congr
          intro x hx
          ring
        rw [h2', intervalIntegral.integral_const_mul]
      have hIoo1 : ∫ x in (3 : ℝ)..T, (Real.log x) ^ (d + 1) / x ^ 2 =
          ∫ x in Set.Ioo (3 : ℝ) T, (Real.log x) ^ (d + 1) / x ^ 2 := by
        rw [intervalIntegral.integral_of_le hT.le]
        exact MeasureTheory.integral_Ioc_eq_integral_Ioo
      have hIoo2 : ∫ x in (3 : ℝ)..T, (Real.log x) ^ d / x ^ 2 =
          ∫ x in Set.Ioo (3 : ℝ) T, (Real.log x) ^ d / x ^ 2 := by
        rw [intervalIntegral.integral_of_le hT.le]
        exact MeasureTheory.integral_Ioc_eq_integral_Ioo
      rw [← hIoo1, h1, IBP]
      rw [h2, hIoo2]
      have hIH : ∫ x in Set.Ioo (3 : ℝ) T, (Real.log x) ^ d / x ^ 2 < Cd := IH T hT
      have hA : 0 ≤ (Real.log T) ^ (d + 1) * T⁻¹ :=
        mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) (d + 1))
          (inv_nonneg.mpr (by linarith))
      have hB : ((d : ℝ) + 1) * ∫ x in Set.Ioo (3 : ℝ) T, (Real.log x) ^ d / x ^ 2 <
          ((d : ℝ) + 1) * Cd := mul_lt_mul_of_pos_left hIH (by positivity)
      have hL : (Real.log T) ^ (d + 1) * (-T⁻¹) - (Real.log 3) ^ (d + 1) * (-(3 : ℝ)⁻¹) -
          (-((d : ℝ) + 1) * ∫ x in Set.Ioo (3 : ℝ) T, (Real.log x) ^ d / x ^ 2) =
          -((Real.log T) ^ (d + 1) * T⁻¹) + (Real.log 3) ^ (d + 1) / 3 +
          ((d : ℝ) + 1) * ∫ x in Set.Ioo (3 : ℝ) T, (Real.log x) ^ d / x ^ 2 := by
        ring
      rw [hL]
      linarith

theorem I3Bound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {A Cζ : ℝ} (hCζ : LogDerivZetaHasBound A Cζ) (Cζpos : 0 < Cζ) (hA : A ∈ Set.Ioc 0 (1 / 2)) :
    ∃ (C : ℝ) (_ : 0 < C),
      ∀ (X : ℝ) (_ : 3 < X)
        {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
        {T : ℝ} (_ : 3 < T),

        let σ₁ : ℝ := 1 - A / (Real.log T)
        ‖I₃ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T)) / ε := by

  obtain ⟨CM, hCM, hMellin⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨Cint, hCint, hIntegral⟩ := log_pow_over_xsq_integral_bounded 9
  let c : ℂ := 1 / (2 * (Real.pi : ℂ) * Complex.I)
  have hc : 0 < ‖c‖ := by
    rw [norm_pos_iff]
    simp [c, Real.pi_ne_zero]
  refine Exists.intro (‖c‖ * (Cζ * CM * Cint)) ?_
  refine Exists.intro (mul_pos hc (mul_pos (mul_pos Cζpos hCM) hCint)) ?_
  intro X hX ε hε hε1 T hT σ₁
  have hXpos : 0 < X := by linarith
  have hEnds : -T ≤ (-3 : ℝ) := by linarith
  have hlogT : 1 < Real.log T := log_pos T hT
  have hlogTpos : 0 < Real.log T := zero_lt_one.trans hlogT
  have hAquot : A / Real.log T ≤ (1 : ℝ) / 2 := calc
    A / Real.log T ≤ (1 / 2) / Real.log T :=
      div_le_div_of_nonneg_right hA.2 hlogTpos.le
    _ ≤ (1 / 2) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hlogT.le
    _ = 1 / 2 := div_one _
  have hσpos : 0 < σ₁ := by
    change 0 < 1 - A / Real.log T
    linarith
  have hσ2 : σ₁ ≤ 2 := by
    change 1 - A / Real.log T ≤ 2
    have hquotNonneg := div_nonneg hA.1.le hlogTpos.le
    linarith
  have hXpow : X ^ σ₁ = X * X ^ (-A / Real.log T) := by
    change X ^ (1 - A / Real.log T) = _
    rw [show 1 - A / Real.log T = 1 + (-A / Real.log T) by ring,
      Real.rpow_add hXpos, Real.rpow_one]

  let weight : ℝ := Cζ * CM * X ^ σ₁ / ε
  have hWeight : 0 ≤ weight :=
    div_nonneg (mul_nonneg (mul_nonneg Cζpos.le hCM.le) (Real.rpow_nonneg hXpos.le _))
      hε.le
  let f : ℝ → ℂ := fun t ↦
    SmoothedChebyshevIntegrand SmoothingF ε X ((σ₁ : ℂ) + (t : ℂ) * Complex.I)
  let g : ℝ → ℝ := fun t ↦ Real.log |t| ^ 9 / t ^ 2
  have hbound (t : ℝ) (ht : t ∈ Set.Ioo (-T) (-3)) : ‖f t‖ ≤ weight * g t := by
    have htneg : t < 0 := ht.2.trans (by norm_num)
    have ht3 : 3 < |t| := by rw [abs_of_neg htneg]; linarith [ht.2]
    have htT : |t| < T := by rw [abs_of_neg htneg]; linarith [ht.1]
    have hlogtpos : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hlogt : Real.log |t| ≤ Real.log T := Real.log_le_log (by linarith) htT.le
    have hσt : σ₁ ∈ Set.Ici (1 - A / Real.log |t|) := by
      change 1 - A / Real.log |t| ≤ 1 - A / Real.log T
      exact sub_le_sub_left (div_le_div_of_nonneg_left hA.1.le hlogtpos hlogt) 1
    let s : ℂ := (σ₁ : ℂ) + (t : ℂ) * Complex.I
    have hsre : s.re = σ₁ := by simp [s, Complex.mul_re]
    have hζ : ‖(deriv riemannZeta) s / riemannZeta s‖ ≤ Cζ * Real.log |t| ^ 9 :=
      hCζ σ₁ t ht3 hσt
    have hM : ‖MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s‖ ≤
        CM * (ε * ‖s‖ ^ 2)⁻¹ := by
      refine hMellin σ₁ hσpos s ?_ ?_ ε hε hε1
      · simpa only [hsre] using (le_rfl : σ₁ ≤ σ₁)
      · simpa only [hsre] using hσ2
    have hsSq : t ^ 2 ≤ ‖s‖ ^ 2 := by
      change t ^ 2 ≤ ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have htSq : 0 < t ^ 2 := sq_pos_of_ne_zero htneg.ne
    have hV : ‖(X : ℂ) ^ s‖ = X ^ σ₁ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hsre]
    calc
      ‖f t‖ = ‖(deriv riemannZeta) s / riemannZeta s‖ *
          ‖MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s‖ * X ^ σ₁ := by
        change ‖(-(deriv riemannZeta) s / riemannZeta s) *
          MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s * (X : ℂ) ^ s‖ = _
        simp only [norm_mul, neg_div, norm_neg, hV]
      _ ≤ (Cζ * Real.log |t| ^ 9) * (CM * (ε * ‖s‖ ^ 2)⁻¹) * X ^ σ₁ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hζ hM (norm_nonneg _) (mul_nonneg Cζpos.le (pow_nonneg hlogtpos.le _)))
          (Real.rpow_nonneg hXpos.le _)
      _ = weight * (Real.log |t| ^ 9 / ‖s‖ ^ 2) := by
        dsimp only [weight]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ weight * g t := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (pow_nonneg hlogtpos.le _) htSq hsSq) hWeight

  have hgCont : ContinuousOn g (Set.Icc (-T) (-3)) := by
    have hneg (t : ℝ) (ht : t ∈ Set.Icc (-T) (-3)) : t < 0 :=
      lt_of_le_of_lt ht.2 (by norm_num)
    have habs : ContinuousOn (fun t : ℝ ↦ |t|) (Set.Icc (-T) (-3)) :=
      continuous_abs.continuousOn
    have hlog : ContinuousOn (fun t : ℝ ↦ Real.log |t|) (Set.Icc (-T) (-3)) :=
      habs.log (fun t ht ↦ abs_ne_zero.mpr (hneg t ht).ne)
    change ContinuousOn (fun t : ℝ ↦ Real.log |t| ^ 9 / t ^ 2) (Set.Icc (-T) (-3))
    exact (hlog.pow 9).div ((continuousOn_id' _).pow 2)
      (fun t ht ↦ pow_ne_zero 2 (hneg t ht).ne)
  have hgInt : MeasureTheory.IntegrableOn (fun t ↦ weight * g t) (Set.Ioo (-T) (-3))
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    have hcont : ContinuousOn (fun t ↦ weight * g t) (Set.Icc (-T) (-3)) :=
      continuousOn_const.mul hgCont
    exact (ContinuousOn.integrableOn_Icc hcont).mono_set Set.Ioo_subset_Icc_self
  have hIntegrals : ‖∫ t in Set.Ioo (-T) (-3), f t‖ ≤
      ∫ t in Set.Ioo (-T) (-3), weight * g t := by
    apply MeasureTheory.norm_integral_le_of_norm_le hgInt
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hbound)

  have hgReflection : (∫ t in Set.Ioo (-T) (-3), g t) =
      ∫ t in Set.Ioo (3 : ℝ) T, Real.log t ^ 9 / t ^ 2 := by
    let q : ℝ → ℝ := fun t ↦ Real.log t ^ 9 / t ^ 2
    have habs : (∫ t in Set.Ioo (-T) (-3), g t) =
        ∫ t in Set.Ioo (-T) (-3), q (-t) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have htneg : t < 0 := ht.2.trans (by norm_num)
      simp only [g, q, abs_of_neg htneg, neg_sq]
    have hnegInt : (∫ t in (-T)..(-3), q (-t)) =
        ∫ t in Set.Ioo (-T) (-3), q (-t) := by
      rw [intervalIntegral.integral_of_le hEnds, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hposInt : (∫ t in (3 : ℝ)..T, q t) =
        ∫ t in Set.Ioo (3 : ℝ) T, q t := by
      rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ t in Set.Ioo (-T) (-3), q (-t) := habs
      _ = ∫ t in (-T)..(-3), q (-t) := hnegInt.symm
      _ = ∫ t in (3 : ℝ)..T, q t := by
        simpa only [neg_neg] using (intervalIntegral.integral_comp_neg (a := -T) (b := (-3 : ℝ)) q)
      _ = _ := hposInt

  have hfSet : (∫ t in (-T)..(-3), f t) = ∫ t in Set.Ioo (-T) (-3), f t := by
    rw [intervalIntegral.integral_of_le hEnds, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  change ‖c * (Complex.I * (∫ t in (-T)..(-3), f t))‖ ≤ _
  rw [hfSet]
  simp only [norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖c‖ * (∫ t in Set.Ioo (-T) (-3), weight * g t) :=
      mul_le_mul_of_nonneg_left hIntegrals (norm_nonneg c)
    _ = ‖c‖ * (weight * ∫ t in Set.Ioo (3 : ℝ) T, Real.log t ^ 9 / t ^ 2) := by
      rw [MeasureTheory.integral_const_mul weight g, hgReflection]
    _ ≤ ‖c‖ * (weight * Cint) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hIntegral T hT).le hWeight)
        (norm_nonneg c)
    _ = _ := by
      dsimp only [weight]
      rw [hXpow]
      ring

end Erdos970
