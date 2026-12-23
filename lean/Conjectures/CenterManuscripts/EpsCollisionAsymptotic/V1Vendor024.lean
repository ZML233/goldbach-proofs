import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor023

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.RoughMRTScale =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.RoughMRTScale with local module paths and explicit expressions.

namespace AllScalesEPSElliott
open Real Filter MeasureTheory
noncomputable section

private theorem short_length_saving :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, exp (L^(199/200:ℝ))/2 ≤ D →
      10 ≤ D ∧ log (log D)/log D ≤ 10*L^(-(81/100:ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<19/200)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<199/200)).eventually_ge_atTop 20]
    with L hL hsplit hlarge D hD
  have hp : 0 < L := by linarith
  change 2 ≤ L^(19/200:ℝ) at hsplit
  change 20 ≤ L^(199/200:ℝ) at hlarge
  have hD₁ : 10 ≤ D := by linarith only [hD,hlarge,add_one_le_exp (L^(199/200:ℝ))]
  have hD₀ : 0 < D := by linarith
  have hlog := log_le_log (by positivity) hD
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hlog
  have hv := mul_le_mul_of_nonneg_left hsplit (rpow_nonneg hp.le (9/10:ℝ))
  rw [← rpow_add hp,show (9/10+19/200:ℝ)=199/200 by norm_num] at hv
  have hx : L^(9/10:ℝ) ≤ log D := by linarith only [hlog,hv,hlarge,log_two_lt_d9]
  have hlpos := (rpow_pos_of_pos hp _).trans_le hx
  have hpow : L^(81/100:ℝ) ≤ (log D)^(9/10:ℝ) := by
    rw [show (81/100:ℝ) = (9/10)*(9/10) by norm_num,rpow_mul hp.le]
    exact rpow_le_rpow (rpow_nonneg hp.le _) hx (by norm_num)
  refine ⟨hD₁,?_⟩
  calc
    _ ≤ ((log D)^(1/10:ℝ)/(1/10:ℝ))/log D :=
      div_le_div_of_nonneg_right (log_le_rpow_div hlpos.le (by norm_num)) hlpos.le
    _ = 10/((log D)^(9/10:ℝ)) := by
      rw [div_eq_div_iff (by positivity) (rpow_pos_of_pos hlpos _).ne']
      have he : (log D)^(1/10:ℝ)*(log D)^(9/10:ℝ) = log D := by rw [← rpow_add hlpos]; norm_num
      linarith only [he]
    _ ≤ _ := by
      rw [rpow_neg hp.le,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (rpow_pos_of_pos hp _) hpow) (by norm_num)

theorem elliott_rough_short_mean (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X Y D : ℝ) (f : ℕ → ℂ),
      IsOneBoundedMultiplicative f → 0 < X → X/2 ≤ Y → Y ≤ X^2 → L^(1000:ℝ) ≤ log X →
      L ≤ exp (elliottMStar f X/40) → exp (L^(199/200:ℝ))/2 ≤ D → D ≤ Y →
      ∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ C*Y*D*L^(-(81/100:ℝ)) := by
  obtain ⟨C,hC,hest⟩ := hmrt.estimate
  refine ⟨12*C,by positivity,?_⟩
  filter_upwards [short_length_saving,eventually_ge_atTop (2:ℝ)] with L hlen hL
  intro X Y D f hf hX hXY hYX hLX hM hD hDY θ
  obtain ⟨h10,hs⟩ := hlen D hD
  have hY : 0 < Y := by linarith
  have hLp : 0 < L := by linarith
  have hLm : 1 ≤ L := by linarith
  have hlogX := log_le_log hX (by linarith : X ≤ Y*2)
  rw [log_mul hY.ne' (by norm_num)] at hlogX
  have hLpow : L^(900:ℝ)*L^(100:ℝ) = L^(1000:ℝ) := by rw [← rpow_add hLp]; norm_num
  have h100 : 2 ≤ L^(100:ℝ) := hL.trans (self_le_rpow_of_one_le hLm (by norm_num))
  have hbig := mul_le_mul_of_nonneg_left h100 (rpow_nonneg hLp.le (900:ℝ))
  rw [hLpow] at hbig
  have hYlog : L^(900:ℝ) ≤ log Y := by
    have := one_le_rpow hLm (by norm_num : 0 ≤ (900:ℝ))
    linarith only [hLX,hlogX,hbig,this,log_two_lt_d9]
  have hlogPos : 0 < log Y := lt_of_lt_of_le (rpow_pos_of_pos hLp (900:ℝ)) hYlog
  have hlogD : 1 ≤ log D :=
    (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans (by linarith))
  have hq : 1 ≤ mrtQ Y D := le_min
    (one_le_rpow ((one_le_rpow hLm (by norm_num)).trans hYlog) (by norm_num)) (one_le_pow₀ hlogD)
  have hcap : mrtQ Y D ≤ (log (2*X^2))^(1/125:ℝ) := by
    apply (min_le_left ..).trans
    apply rpow_le_rpow hlogPos.le _ (by norm_num)
    exact log_le_log hY (hYX.trans (by nlinarith only [sq_nonneg X]))
  have hdist := elliott_mrt_distance (fun p hp => hf.2.1 _ hp.pos) hY.le hXY hYX hq hcap
  have hm' := (log_le_iff_le_exp hLp).mpr hM
  have hpret : exp (-mrtDistance f Y (mrtQ Y D)/20) ≤ L^(-(81/100:ℝ)) := by
    rw [rpow_def_of_pos hLp,exp_le_exp]
    linarith only [hm',hdist,log_nonneg hLm]
  have hlogSave : 1/(log Y)^(1/700:ℝ) ≤ L^(-(81/100:ℝ)) := by
    rw [rpow_neg hLp.le,one_div]
    apply inv_anti₀ (rpow_pos_of_pos hLp _)
    calc
      _ ≤ L^((900:ℝ)*(1/700:ℝ)) := rpow_le_rpow_of_exponent_le hLm (by norm_num)
      _ = (L^(900:ℝ))^(1/700:ℝ) := rpow_mul hLp.le _ _
      _ ≤ _ := rpow_le_rpow (rpow_nonneg hLp.le _) hYlog (by norm_num)
  apply (hest Y D h10 hDY f hf.1 hf.2.1 hf.2.2 θ).trans
  have herr := add_le_add (add_le_add hpret hs) hlogSave
  have hz := mul_le_mul_of_nonneg_left herr (show 0 ≤ C*D*Y by positivity)
  linarith only [hz]

end
end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.RoughCenteringGrowingL =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.HighFrequency.RoughCenteringGrowingL with local module paths and explicit expressions.

namespace AllScalesEPSElliott.HighFrequency

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

def residueCoeff {l : ℕ} [NeZero l] (b a : ZMod l) : ℂ :=
  (l : ℂ)⁻¹ * ZMod.stdAddChar (a * (-b))

theorem residue_indicator {l : ℕ} [NeZero l] (b x : ZMod l) :
    ∑ a, residueCoeff b a * ZMod.stdAddChar (a * x) = if x = b then 1 else 0 := by
  have he (a : ZMod l) : residueCoeff b a * ZMod.stdAddChar (a*x) =
      (l : ℂ)⁻¹ * ZMod.stdAddChar (a*(x-b)) := by
    rw [residueCoeff, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [he]
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l), ZMod.card]
  by_cases hx : x = b <;> simp [hx, sub_eq_zero]

theorem residue_coeff_l1 {l : ℕ} [NeZero l] (b : ZMod l) :
    ∑ a : ZMod l, ‖residueCoeff b a‖ = 1 := by
  simp [residueCoeff, ZMod.stdAddChar_apply, Circle.norm_coe, ZMod.card]

theorem split_shift_residues {l : ℕ} [NeZero l] (s : Finset ℕ) (f : ℕ → ℂ)
    (C : ℝ) (hc : ∀ r : ZMod l, ‖∑ z ∈ s.filter (fun z : ℕ => (z : ZMod l) = r), f z‖ ≤ C) :
    ‖∑ z ∈ s, f z‖ ≤ (l : ℝ) * C := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod l)))
    (g := fun z : ℕ => (z : ZMod l)) (fun _ _ => mem_univ _) f]
  apply (norm_sum_le _ _).trans
  simpa [ZMod.card] using (sum_le_sum (s := (univ : Finset (ZMod l))) (g := fun _ => C)
    (fun r _ => hc r))

def trigSum {I : Type*} (s : Finset I) (k : I → ℤ) (w : I → ℂ) : C((AddCircle (1 : ℝ)), ℂ) :=
  ∑ i ∈ s, w i • fourier (k i)

private theorem moment_two {I : Type*} (s : Finset I) (k : I → ℤ) (w : I → ℂ) :
    ((∫ θ, ‖trigSum s k w θ‖^2 ∂(@AddCircle.haarAddCircle 1 inferInstance) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if k i = k j then conj (w i) * w j else 0 := by
  let P := trigSum s k w
  have mapP : ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 inferInstance) ℂ P = ∑ i ∈ s, w i • fourierLp 2 (k i) := by
    simp [P, trigSum, fourierLp, map_sum, map_smul]
  change ((∫ θ, ‖P θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance) : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 inferInstance), mapP, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))]
  split <;> simp [mul_comm]

private theorem squared_trigSum (s : Finset ℕ) (w : ℕ → ℂ) (h : ℤ) (θ : (AddCircle (1 : ℝ))) :
    (trigSum s (fun z => h*z) w θ)^2 = trigSum (s ×ˢ s)
      (fun p => h*(p.1+p.2 : ℤ)) (fun p => w p.1*w p.2) θ := by
  simp only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, sq,
    Finset.sum_product, sum_mul, mul_sum, mul_add, fourier_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def shiftEnergy (s : Finset ℕ) : ℕ :=
  ∑ p ∈ s ×ˢ s, ((s ×ˢ s).filter (fun q => p.1 + p.2 = q.1 + q.2)).card

theorem weighted_rough_fourth_moment (s : Finset ℕ) (a : ℕ → ℂ) (h : ℤ) (hh : h ≠ 0)
    (D : ℕ) (hD : 0 < D) (hz : ∀ z ∈ s, D ≤ z) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∫ θ, ‖trigSum s (fun z => h*z) (fun z => a z / z) θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance))
      ≤ (shiftEnergy s : ℝ) * ((D : ℝ)⁻¹)^4 := by
  let w (z : ℕ) := a z / (z : ℂ)
  let t := s ×ˢ s
  let f (p : ℕ × ℕ) := h*(p.1+p.2 : ℤ)
  let b (p : ℕ × ℕ) := w p.1*w p.2
  have hw (z : ℕ) (hs : z ∈ s) : ‖w z‖ ≤ (D : ℝ)⁻¹ := by
    change ‖a z / (z : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) (ha z hs)).trans
      (inv_anti₀ (by exact_mod_cast hD) (by exact_mod_cast hz z hs))
  have hb (p : ℕ × ℕ) (hp : p ∈ t) : ‖b p‖ ≤ ((D : ℝ)⁻¹)^2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    simpa [b, sq] using mul_le_mul (hw _ h₁) (hw _ h₂) (norm_nonneg _) (by positivity)
  have hp4 (θ : (AddCircle (1 : ℝ))) : ‖trigSum s (fun z => h*z) w θ‖^4 = ‖trigSum t f b θ‖ ^ 2 := by
    rw [← squared_trigSum]
    simp [norm_pow, ← pow_mul]
  change (∫ θ, ‖trigSum s (fun z => h*z) w θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ _
  simp_rw [hp4]
  have hi : 0 ≤ (∫ θ, ‖trigSum t f b θ‖^2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) := integral_nonneg fun _ => sq_nonneg _
  rw [← Complex.norm_of_nonneg hi, moment_two]
  apply (norm_sum_le _ _).trans
  simp only [shiftEnergy, Nat.cast_sum]
  refine sum_le_sum ?_ |>.trans_eq (Finset.sum_mul ..).symm
  intro p hp
  apply (norm_sum_le _ _).trans
  have hfreq (q : ℕ × ℕ) : f p = f q ↔ p.1 + p.2 = q.1 + q.2 := by
    change h * _ = h * _ ↔ _
    rw [mul_right_inj' hh]
    exact_mod_cast Iff.rfl
  calc
    _ ≤ ∑ q ∈ t, if p.1+p.2=q.1+q.2 then ((D : ℝ)⁻¹)^4 else 0 := by
      apply sum_le_sum
      intro q hq
      simp only [hfreq]
      split
      · rw [norm_mul, Complex.norm_conj]
        simpa only [← pow_add] using mul_le_mul (hb p hp) (hb q hq) (norm_nonneg _) (sq_nonneg _)
      · simp
    _ = _ := by simp [← sum_filter, t]

theorem short_sum_with_residue {l : ℕ} [NeZero l] {V M : Type*}
    (v : Finset V) (s : Finset M) (x : V → M → ZMod l) (b : ZMod l)
    (f : V → M → ℂ) (C : ℝ)
    (hz : ∀ a : ZMod l, ∑ t ∈ v, ‖∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n)‖ ≤ C) :
    ∑ t ∈ v, ‖∑ n ∈ s, (if x t n = b then f t n else 0)‖ ≤ C := by
  have he (t n) : (if x t n = b then f t n else 0) =
      ∑ a, residueCoeff b a * (f t n * ZMod.stdAddChar (a*x t n)) := by
    have h := congrArg (fun z => f t n * z) (residue_indicator b (x t n))
    simp only [mul_sum] at h
    rw [← Finset.sum_congr rfl (fun a (_ : a ∈ (univ : Finset (ZMod l))) =>
      (mul_left_comm (f t n) (residueCoeff b a) (ZMod.stdAddChar (a*x t n)))), h]
    split <;> simp_all
  simp_rw [he]
  have ht (t) : ‖∑ n ∈ s, ∑ a, residueCoeff b a * (f t n * ZMod.stdAddChar (a*x t n))‖ ≤
      ∑ a, ‖residueCoeff b a‖ * ‖∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n)‖ := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    simpa [norm_mul] using norm_sum_le univ
      (fun a => residueCoeff b a * ∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n))
  apply (sum_le_sum fun t _ => ht t).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ a : ZMod l, ‖residueCoeff b a‖ * C := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hz a) (norm_nonneg _)
    _ = C := by rw [← sum_mul, residue_coeff_l1, one_mul]

theorem residue_bin_sum_bound {l : ℕ} [NeZero l] {J I Q : Type*}
    (bins : Finset J) (subsets : Finset I) (factors : J → I → Finset Q)
    (weight : J → I → Q → ℝ) (shifts : J → I → Q → Finset ℕ) (f : J → I → Q → ℕ → ℂ)
    (SV C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ j ∈ bins, ∀ i ∈ subsets, ∀ q ∈ factors j i, 0 ≤ weight j i q)
    (hs : ∀ j ∈ bins, ∀ i ∈ subsets, ∑ q ∈ factors j i, weight j i q ≤ SV)
    (hf : ∀ j ∈ bins, ∀ i ∈ subsets, ∀ q ∈ factors j i, ∀ a : ZMod l,
      ‖∑ z ∈ (shifts j i q).filter (fun z : ℕ => (z : ZMod l) = a), f j i q z‖ ≤ C) :
    ‖∑ j ∈ bins, ∑ i ∈ subsets, ∑ q ∈ factors j i,
      (weight j i q : ℂ) * ∑ z ∈ shifts j i q, f j i q z‖ ≤
       bins.card * (subsets.card * (SV * ((l : ℝ)*C))) := by
  have hl : 0 ≤ (l : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ bins, ∑ _i ∈ subsets, SV * ((l : ℝ)*C) := by
      apply sum_le_sum
      intro j hj
      apply (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i hi
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ q ∈ factors j i, weight j i q * ((l : ℝ)*C) := by
          apply sum_le_sum
          intro q hq
          rw [norm_mul, Complex.norm_of_nonneg (hw j hj i hi q hq)]
          exact mul_le_mul_of_nonneg_left
            (split_shift_residues _ _ C (hf j hj i hi q hq)) (hw j hj i hi q hq)
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs j hj i hi) hl
    _ = _ := by simp

theorem centering_budget {SV L η X bins subsets pieces full remainder : ℝ} {l J : ℕ}
    (hSV : 0 ≤ SV) (hL : 0 < L) (hη : 0 < η)
    (hb : bins ≤ L / η) (hs : subsets ≤ 2^J) (hs₀ : 0 ≤ subsets)
    (hp₀ : 0 ≤ pieces) (hp : pieces ≤ L ^ (-(21:ℝ)/20))
    (hf : full ≤ SV*(η + X⁻¹ + L^(-8:ℤ)))
    (hpart : remainder ≤ bins * (subsets * (SV * ((l : ℝ)*pieces)))) :
    full + remainder ≤ SV * (η + X⁻¹ + L^(-8:ℤ) +
        (l : ℝ)*2^J*η⁻¹*L^(-(1:ℝ)/20)) := by
  have hpart' : remainder ≤ (L/η) * (2^J * (SV * ((l : ℝ)*L^(-(21:ℝ)/20)))) := by
    apply hpart.trans
    gcongr
  have he : L * L^(-(21:ℝ)/20) = L^(-(1:ℝ)/20) := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]
    norm_num
  rw [← he]
  exact (add_le_add hf hpart').trans_eq (by ring)

end

end AllScalesEPSElliott.HighFrequency
