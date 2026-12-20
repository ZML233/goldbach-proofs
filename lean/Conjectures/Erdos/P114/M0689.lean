import Conjectures.Erdos.P114.M0674
import Conjectures.Erdos.P114.M0665
import Conjectures.Erdos.P114.M0289
import Conjectures.Erdos.P114.M0022
import Conjectures.Erdos.P114.M0682
section
noncomputable section
namespace EHP
open Certificates
theorem samplingFactorLower_le (k : ℕ) (hk : 2≤k) :
    (samplingFactorLower k:ℝ) ≤ sampledEnergyFactor k := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let lo := (samplingPiLower:ℝ)/(2*K)
  let hi := (samplingAngleUpper k:ℝ)
  let A := 1-lo^2/6+hi^4/120
  have hK : (2:ℝ)≤K := by dsimp [K]; exact_mod_cast hk
  have hden : 0<2*K := by linarith
  have hx : 0<x := div_pos Real.pi_pos hden
  have hsin : 0<Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx
    (div_lt_self Real.pi_pos (by linarith : 1<2*K))
  have hlx : lo≤x := div_le_div_of_nonneg_right
    (by norm_num [samplingPiLower]; linarith only [Real.pi_gt_d20]) hden.le
  have hlo : 0≤lo := div_nonneg (by norm_num [samplingPiLower]) hden.le
  have hhi : hi=(samplingPiUpper:ℝ)/(2*K) := by simp [hi,K,samplingAngleUpper]
  have hxh : x≤hi := by
    rw [hhi]
    exact div_le_div_of_nonneg_right (by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]) hden.le
  have ht := (abs_le.mp (sinTaylor_error 4 x)).2
  have htay : sinTaylor 4 x=x-x^3/6 := by
    norm_num [sinTaylor,Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]
    ring
  rw [htay,abs_of_pos hx] at ht
  norm_num [Nat.factorial] at ht
  have hv : Real.sin x≤x*(1-x^2/6+x^4/120) := by linarith only [ht]
  have hquad : 1-x^2/6+x^4/120 ≤ A := by
    dsimp only [A]
    linarith only [pow_le_pow_left₀ hlo hlx 2,pow_le_pow_left₀ hx.le hxh 4]
  have hupper := hv.trans (mul_le_mul_of_nonneg_left hquad hx.le)
  have hA : 0<A := pos_of_mul_pos_right (hsin.trans_le hupper) hx.le
  have hrepr : sampledEnergyFactor k=x/Real.sin x := by
    unfold sampledEnergyFactor
    change Real.pi/(2*(K*Real.sin x))=(Real.pi/(2*K))/Real.sin x
    ring
  rw [hrepr]
  have hr : (samplingFactorLower k:ℝ)=1/A := by
    simp [samplingFactorLower,A,hi,lo,K]
  rw [hr]
  exact (div_le_div_iff₀ hA hsin).mpr (by simpa only [one_mul] using hupper)
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
open Certificates
private theorem descentContourRate_cast (n k : ℕ) (hk : k≤n) :
    centeredContourRate (n-k) k (999/1000) (42/25)=(descentContourRate n k:ℝ) := by
  unfold centeredContourRate descentContourRate
  push_cast
  rw [Nat.sub_add_cancel hk]
private theorem descentDiskRate_cast (n k : ℕ) (hk : k≤n) :
    diskContourRate (n-k) k (999/1000) (3/2) (5/4) (179/200)=(descentDiskRate n k:ℝ) := by
  unfold diskContourRate descentDiskRate
  push_cast
  rw [Nat.sub_add_cancel hk]
theorem rational_contour_sampling_bound (n k : ℕ) (hk : 2≤k) (hkn : k<n)
    (hsin : 0<samplingSinLower k) (hcos : 0≤samplingCosLower k) (T ρ : ℚ)
    (hT : 0≤T) (hρ : 0≤ρ) :
    sampledContourError (n-k) k T ρ ≤ (rationalContourSamplingUpper n k T ρ:ℝ) := by
  have hn : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hden : 0≤2*(n:ℝ)-1 := by linarith
  have hrate : 0≤(ρ:ℝ) := by exact_mod_cast hρ
  have hTr : 0≤(T:ℝ) := by exact_mod_cast hT
  obtain ⟨ha,hb⟩ := sampled_trig_error_enclosures k hk hsin hcos
  have hsum := add_le_add ha (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hrate) hden)
  have hsum₀ := add_nonneg (sampledSine_upper_error_nonneg k (by omega)) (div_nonneg
    (mul_nonneg (sampledSine_lower_error_nonneg k (by omega)) hrate) hden)
  have hpi : Real.pi≤(samplingPiUpper:ℝ) := by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]
  unfold sampledContourError rationalContourSamplingUpper
  rw [Nat.sub_add_cancel hkn.le]
  push_cast
  have hpU : 0≤(samplingPiUpper:ℝ) := Real.pi_pos.le.trans hpi
  apply mul_le_mul _ hsum hsum₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)) hTr
theorem contour_sampling_bound (n k : ℕ) (hk : 2≤k) (hkn : k<n)
    (hsin : 0<samplingSinLower k) (hcos : 0≤samplingCosLower k) :
    contourSampledError (n-k) k (999/1000) (42/25)≤(contourSamplingUpper n k:ℝ) := by
  have hr : 0≤(descentContourRate n k:ℝ) := by
    rw [←descentContourRate_cast n k hkn.le]
    apply centeredContourRate_nonneg <;> norm_num
  have hh := rational_contour_sampling_bound n k hk hkn hsin hcos (42/25) (descentContourRate n k)
    (by norm_num) (by exact_mod_cast hr)
  simpa only [sampledContourError,Rat.cast_div,Rat.cast_ofNat,←descentContourRate_cast n k hkn.le,
    contourSampledError,contourSamplingUpper] using hh
theorem conditional_derivative_energy_budget (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hd : F.natDegree=n) (hk : 2≤k) (hkn : k+2≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hM : ∀ j, ‖ξ j‖≤R)
    (w₀ u : ℂ) (hu : ‖u‖=1) (sample : ℚ)
    (hsin : 0<samplingSinLower k) (hcos : 0≤samplingCosLower k)
    (hsample : samplingUpper n k≤sample ∨ (descentContourRate n k≤1 ∧ contourSamplingUpper n k≤sample) ∨
      (descentDiskRate n k≤1 ∧ diskSamplingUpper n k≤sample)) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      affineLineDeficit F w₀ u + R*(sample:ℝ) := by
  subst n
  rcases hsample with hold|⟨hrate,hnew⟩|⟨hrate,hnew⟩
  · apply (sampled_derivative_energy_gain F hF hc k (by omega) hkn ξ hξ R hR hM w₀ u hu).trans
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      ((descent_sampling_bound _ k hk (by omega) hsin hcos).trans ((Rat.cast_le (K:=ℝ)).mpr hold)) hR)
  · apply sampled_derivative_energy_gain_of_unit F hF hc k (by omega) hkn ξ hξ R hR hM w₀ u hu
    intro g hg hdeg hgc η hη hunit
    have hh := root_energy_factor_le_centered_contour g hg (by omega) hdeg hgc η hη hunit k
      (by omega) u.arg (999/1000) (42/25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by
        rw [descentContourRate_cast _ _ (by omega)]; exact_mod_cast hrate)
    exact hh.trans (add_le_add (le_refl _) ((contour_sampling_bound F.natDegree k hk (by omega)
      hsin hcos).trans ((Rat.cast_le (K:=ℝ)).mpr hnew)))
  · apply sampled_derivative_energy_gain_of_unit F hF hc k (by omega) hkn ξ hξ R hR hM w₀ u hu
    intro g hg hdeg hgc η hη hunit
    let ρ := descentDiskRate F.natDegree k
    have hρr : 0≤(ρ:ℝ) := by
      rw [show (ρ:ℝ)=diskContourRate (F.natDegree-k) k (999/1000) (3/2) (5/4) (179/200) from
        (descentDiskRate_cast _ _ (by omega)).symm]
      apply diskContourRate_nonneg <;> norm_num
    have herr := rational_contour_sampling_bound F.natDegree k hk (by omega) hsin hcos (3/2) ρ
      (by norm_num) (by exact_mod_cast hρr)
    have hupp : sampledContourError (F.natDegree-k) k (3/2) (ρ:ℝ) ≤ (sample:ℝ) := by
      exact (by simpa only [diskSamplingUpper, ρ, Rat.cast_div, Rat.cast_ofNat] using herr :
        sampledContourError (F.natDegree-k) k (3/2) (ρ:ℝ) ≤ (diskSamplingUpper F.natDegree k:ℝ)).trans
          ((Rat.cast_le (K:=ℝ)).mpr hnew)
    have hh := root_energy_factor_le_disk_contour g hg (by omega) hdeg hgc η hη hunit
      k (by omega) u.arg (999/1000) (3/2) (89/200) (5/4) (179/200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [descentDiskRate_cast _ _ (by omega)]; exact_mod_cast hrate)
    rw [descentDiskRate_cast _ _ (by omega)] at hh
    exact hh.trans (add_le_add (le_refl _) hupp)
end EHP
end
end
