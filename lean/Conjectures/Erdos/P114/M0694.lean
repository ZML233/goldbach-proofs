import Conjectures.Erdos.P114.M0576
import Conjectures.Erdos.P114.M0589
import Conjectures.Erdos.P114.M0682
import Conjectures.Erdos.P114.M0283
import Conjectures.Erdos.P114.M0022
import Mathlib.Analysis.Real.Pi.Bounds
section
noncomputable section
open Complex Finset
namespace EHP
private theorem norm_one_sub_real_mul_sq (a : ℝ) (z : ℂ) :
    ‖1-(a:ℂ)*z‖^2 = 1-2*a*z.re+a^2*‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring
private theorem radial_ratio_square (z : ℂ) (hz : ‖z‖≤1) (d : ℝ) (hd : 0≤d) (hd' : d<1) :
    (‖1-z‖/‖1-(d:ℂ)*z‖)^2 ≤ 2/(1+d^2)-2*(1-d)^2/(1+d^2)^2*z.re := by
  let x := z.re
  let q := ‖z‖^2
  have hx : x≤1 := (Complex.re_le_norm z).trans hz
  have hq : q≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hdz : ‖(d:ℂ)*z‖≤d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hd
  have hden : 0<1-2*d*x+d^2*q := by
    rw [show 1-2*d*x+d^2*q=‖1-(d:ℂ)*z‖^2 from (norm_one_sub_real_mul_sq d z).symm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (inverse_disk_nonzero _ d hd' hdz))
  have hpos : 0<1-2*d*x+d^2 := by
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hd'), mul_nonneg hd (sub_nonneg.mpr hx)]
  have hD : 0<1+d^2 := by positivity
  have hz' : ‖1-z‖^2=1-2*x+q := by
    simpa only [Complex.ofReal_one,one_mul,mul_one,one_pow] using norm_one_sub_real_mul_sq 1 z
  rw [div_pow,hz',norm_one_sub_real_mul_sq]
  change (1-2*x+q)/(1-2*d*x+d^2*q)≤_
  calc
    _ ≤ (2-2*x)/(1-2*d*x+d^2) := by
      apply (div_le_div_iff₀ hden hpos).mpr
      have hlast : 0≤1+d-2*d*x := by
        linarith only [hd',mul_nonneg hd (sub_nonneg.mpr hx)]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd'.le)) hlast]
    _ ≤ _ := by
      change _ ≤ 2/(1+d^2)-2*(1-d)^2/(1+d^2)^2*x
      apply (div_le_iff₀ hpos).mpr
      field_simp [hD.ne']
      nlinarith only [mul_nonneg (mul_nonneg hd (sq_nonneg (1-d))) (sq_nonneg x)]
theorem centered_radial_product_ratio {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (hξ : ∀ i, ‖ξ i‖≤1) (u : ℂ) (hu : ‖u‖≤1)
    (d W : ℝ) (hd : 0≤d) (hd' : d<1) (hW : 0≤W) (hW₂ : 2≤W^2) :
    ‖rootProduct ξ u‖/‖rootProduct ξ ((d:ℂ)*u)‖ ≤ W^m := by
  let z := fun i => ξ i*u
  have hzu (i : Fin m) : ‖z i‖≤1 := by
    simpa only [z,norm_mul,one_mul] using mul_le_mul (hξ i) hu (norm_nonneg _) zero_le_one
  let v := fun i => ‖1-z i‖/‖1-(d:ℂ)*z i‖
  have hv (i : Fin m) : 0≤v i := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc' : ∑ i, (z i).re = 0 := by simp only [z,←Complex.re_sum,←sum_mul,hc,zero_mul,Complex.zero_re]
  have hs := sum_le_sum (s:=univ) (fun i _ => radial_ratio_square (z i) (hzu i) d hd hd')
  simp only [sum_sub_distrib,←mul_sum,hc',mul_zero,sub_zero,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hmean : (∑ i, (v i)^2)/(m:ℝ)≤W^2 := by
    apply (div_le_iff₀ hm').mpr
    have h : 2/(1+d^2)≤(2:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [sq_nonneg d]
    simpa only [mul_comm (W^2) (m:ℝ)] using hs.trans
      (mul_le_mul_of_nonneg_left (h.trans hW₂) hm'.le)
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) (fun i => (v i)^2)
    (fun _ _ => zero_le_one) (by simpa using hm') (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _)
    (h.trans hmean) m
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hm.ne'] at hp
  have hprod : (∏ i, v i) ≤ W^m := by
    apply (sq_le_sq₀ (prod_nonneg (fun i _ => hv i)) (pow_nonneg hW _)).mp
    simpa only [Finset.prod_pow,←pow_mul,mul_comm m 2] using hp
  simpa only [v,z,rootProduct,norm_prod,prod_div_distrib,mul_left_comm (d:ℂ)] using hprod
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
def radialContourRate (m k : ℕ) (c T A W : ℝ) : ℝ :=
  (2*A)^k*W^m/(c*T)^(2*(m+k))
private theorem paired_kernel_bound {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖≤1) (hcent : ∑ j,ξ j=0) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0<k) (hq : 0<q) (c T r a A W : ℝ)
    (hc : 0<c) (hc₁ : c<1) (hT : 0<T) (hcr : 1<c*T) (hr : T≤r)
    (ha : 0≤a) (ha₁ : a<1) (hcut : 1/(c*T^2)≤a)
    (hA : 1/(1-a^2)≤A) (hA₂ : A≤2) (hW : 0≤W) (hW₂ : 2≤W^2)
    (w : ℂ) (hw : ‖w‖=c*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤
      (radialContourRate m k c T A W*(T/r)^(2*(m+k)))^q := by
  have hr₀ := hT.trans_le hr
  have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
  have hA₀ : 0<A := (one_div_pos.mpr hD).trans_le hA
  let t : ℂ := ((r:ℂ)*w)⁻¹
  let u : ℂ := conj (w/(r:ℂ))
  have ht : ‖t‖≤a := by
    calc
      _ = 1/(c*r^2) := by
        simp only [t,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
        ring
      _ ≤ 1/(c*T^2) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hr _) hc.le)
      _ ≤ a := hcut
  have hu : ‖u‖=c := by
    simp only [u,norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
    field_simp
  have hw₁ : 1<‖w‖ := hw ▸ hcr.trans_le (mul_le_mul_of_nonneg_left hr hc.le)
  have hw₀ := norm_pos_iff.mp (zero_lt_one.trans hw₁)
  have hcw : conj w ≠ 0 := by simpa using hw₀
  have hphase : t=(((‖w‖^2)⁻¹:ℝ):ℂ)*u := by
    dsimp only [t,u]
    rw [Complex.ofReal_inv,Complex.ofReal_pow,←Complex.mul_conj',map_div₀,Complex.conj_ofReal]
    field_simp [hw₀,hcw,Complex.ofReal_ne_zero.mpr hr₀.ne']
  have hscale_lt : (‖w‖^2)⁻¹<1 := by
    rw [inv_lt_one₀ (by positivity : 0<‖w‖^2)]
    exact one_lt_pow₀ hw₁ (by decide)
  have hratio := centered_radial_product_ratio hm ξ hcent hξ u (hu.le.trans hc₁.le)
    _ W (by positivity) hscale_lt hW hW₂
  rw [←hphase] at hratio
  have hξt (j : Fin m) : ‖ξ j*t‖≤a := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hξ j) ht (norm_nonneg _) zero_le_one
  have hres := (centered_disk_resolvent hm ξ hcent t a ha ha₁ hξt).trans hA
  have hminus := outer_mode_bound_of_resolvent hm ξ hξ H hH k q hk hq t u
    (by rw [hH t (mem_ball_zero_iff.mpr (ht.trans_lt ha₁))]; exact hres.trans hA₂)
    (hu.trans_lt hc₁) _ le_rfl
  have hboth : ‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖ ≤
      ((2*A)^k*W^m)^q := by
    calc
      _ = ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*(‖H t‖*‖exteriorModeMinus ξ H k q u‖) := by
        simp only [exteriorModePlus,norm_mul,norm_pow]; ring
      _ ≤ ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*((2:ℝ)^k*‖rootProduct ξ u‖)^q :=
        mul_le_mul_of_nonneg_left hminus (by positivity)
      _ = ((2*‖rootResolvent ξ t‖)^k*(‖rootProduct ξ u‖/‖rootProduct ξ t‖))^q := by
        rw [←mul_pow,norm_div,norm_pow,mul_pow (2:ℝ)]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (by linarith only [hres] : 2*‖rootResolvent ξ t‖≤2*A) _)
        hratio (by positivity) (by positivity)) q
  calc
    _ = ((c*r)^(2*(m+k)*q))⁻¹*(‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖) := by
      simp only [exteriorModeKernel,norm_mul,norm_inv,norm_pow,norm_conj,hw,t,u,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = _ := by
      have hscale : ((c*r)^(2*(m+k)))⁻¹ = ((c*T)^(2*(m+k)))⁻¹*(T/r)^(2*(m+k)) := by
        simp only [←inv_pow,←mul_pow]
        congr 1
        field_simp
      rw [pow_mul,←inv_pow,hscale]
      simp only [radialContourRate,div_eq_mul_inv,mul_pow,inv_pow]
      ring
theorem radial_polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (hcent : ∑ i,ξ i=0) (k q : ℕ) (hk : 0<k) (hq : 0<q)
    (c T r a A W : ℝ) (hc : 0<c) (hc₁ : c<1) (hT : 1<T) (hcr : 1<c*T) (hr : T≤r)
    (ha : 0≤a) (ha₁ : a<1) (hcut : 1/(c*T^2)≤a)
    (hA : 1/(1-a^2)≤A) (hA₂ : A≤2) (hW : 0≤W) (hW₂ : 2≤W^2)
    (hrate : radialContourRate p.natDegree k c T A W≤1) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤
      (p.natDegree:ℝ)/r*(radialContourRate p.natDegree k c T A W*(T/r)^(2*(p.natDegree+k))) := by
  have hT₀ : 0<T := zero_lt_one.trans hT
  have hr₀ := hT₀.trans_le hr
  have hr₁ := hT.trans_le hr
  have hcr' := hcr.le.trans (mul_le_mul_of_nonneg_left hr hc.le)
  obtain ⟨H,_,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hs := fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hs k q r hr₁,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let ρ := radialContourRate p.natDegree k c T A W*(T/r)^(2*(p.natDegree+k))
  apply le_trans (b:=ρ^q)
  · apply circleAverage_annulus_bound _ (c*r) _ hcr'
    · intro w hw
      have hlo : 1≤‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
      exact exteriorModeKernel_analytic hn ξ hunit H hHa k q r hr₀ w
        ⟨((div_lt_one hr₀).mpr hr₁).trans_le hlo,
          (mem_closedBall_zero_iff.mp hw.1).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc₁) hr₀])⟩
    · exact fun w hw => paired_kernel_bound hn ξ hunit hcent H hs k q hk hq c T r a A W hc hc₁
        hT₀ hcr hr ha ha₁ hcut hA hA₂ hW hW₂ w (mem_sphere_zero_iff_norm.mp hw)
  · have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
    have hA₀ := (one_div_pos.mpr hD).le.trans hA
    have hρ : 0≤radialContourRate p.natDegree k c T A W := by unfold radialContourRate; positivity
    have hp : (T/r)^(2*(p.natDegree+k))≤1 :=
      pow_le_one₀ (div_nonneg hT₀.le hr₀.le) ((div_le_one hr₀).mpr hr)
    have hbound : radialContourRate p.natDegree k c T A W*(T/r)^(2*(p.natDegree+k))≤1 := by
      simpa only [one_mul] using mul_le_mul hrate hp (by positivity) zero_le_one
    exact pow_le_of_le_one (mul_nonneg hρ (by positivity)) hbound hq.ne'
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem root_energy_factor_le_radial_contour {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ c T a A W ρ : ℝ) (hc₀ : 0<c) (hc₁ : c<1)
    (hT : 1<T) (hT₂ : T≤2) (hcr : 1<c*T) (ha : 0≤a) (ha₁ : a<1)
    (hcut : 1/(c*T^2)≤a) (hA : 1/(1-a^2)≤A) (hA₂ : A≤2)
    (hW : 0≤W) (hW₂ : 2≤W^2) (hρ : 0≤ρ) (hρ₁ : ρ≤1)
    (hrate : radialContourRate m k c T A W≤ρ) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal+sampledContourError m k T ρ := by
  subst m
  apply root_energy_factor_le_exterior_modes p hp hn rfl hc ξ hξ hunit k hk ψ T ρ hT hT₂ hρ
  intro hcent r hr q
  have h := radial_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent k (q+1) hk
    (by omega) c T r a A W hc₀ hc₁ hT hcr hr ha ha₁ hcut hA hA₂ hW hW₂ (hrate.trans hρ₁)
  have hT₀ := zero_lt_one.trans hT
  have hr₀ := hT₀.trans_le hr
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hrate (by positivity)) (by positivity))
end EHP
end
end
section
noncomputable section
namespace EHP
open Certificates
theorem small_order_sampling_angles (k : ℕ) (hk : 2≤k) (hk' : k≤5) :
    let b := samplingTrigBounds k
    let x := Real.pi/(2*(k:ℝ))
    Real.sin x ∈ Set.Icc (b.sinLow:ℝ) (b.sinHigh:ℝ) ∧ (b.cosLow:ℝ)≤Real.cos x := by
  let x := Real.pi/(2*(k:ℝ))
  let y := (31415926/10000000:ℝ)/(2*(k:ℝ))
  have hnear : |x-y|≤1/20000000 := by
    rw [abs_le]
    dsimp only [x,y]
    interval_cases k <;> constructor <;> norm_num <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]
  have hrem : |y|^13/(Nat.factorial 13:ℝ)≤1/1000000000 := by
    dsimp only [y]
    interval_cases k <;> norm_num [Nat.factorial]
  constructor
  · apply sin_mem_of_taylor_center 12 x y _ _ (1/1000000000) (1/20000000) _ _ hrem hnear
    all_goals dsimp only [y]
    all_goals interval_cases k <;> norm_num [samplingTrigBounds,sinTaylor,
      Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]
  · apply (cos_mem_of_taylor_center 12 x y _ 1 (1/1000000000) (1/20000000) _ _ hrem hnear).1
    all_goals dsimp only [y]
    all_goals interval_cases k <;> norm_num [samplingTrigBounds,cosTaylor,
      Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
open Certificates
private theorem radial_sample_error_le (r : RadialSamplingRow) (n k : ℕ) (hk : 2≤k)
    (hmax : k≤5) (hkn : k<n) (hT : 0≤r.cutoff) (hr : 0≤r.rate) :
    sampledContourError (n-k) k (r.cutoff:ℝ) (r.rate:ℝ) ≤ (r.errorUpper n k:ℝ) := by
  let b := samplingTrigBounds k
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  have hK : 0<K := by dsimp [K]; exact_mod_cast (by omega : 0<k)
  have hsin : 0<(b.sinLow:ℝ) := by
    dsimp only [b]
    interval_cases k <;> norm_num [samplingTrigBounds]
  have hcos : 0≤(b.cosLow:ℝ) := by
    dsimp only [b]
    interval_cases k <;> norm_num [samplingTrigBounds]
  obtain ⟨hs,hc⟩ := small_order_sampling_angles k hk hmax
  have hl : K*(b.sinLow:ℝ)≤K*Real.sin x := mul_le_mul_of_nonneg_left hs.1 hK.le
  have hu : K*Real.sin x≤K*(b.sinHigh:ℝ) := mul_le_mul_of_nonneg_left hs.2 hK.le
  have hAs := (mul_pos hK hsin).trans_le hl
  have hPL : (samplingPiLower:ℝ)≤Real.pi := by norm_num [samplingPiLower]; linarith only [Real.pi_gt_d20]
  have hPU : Real.pi≤(samplingPiUpper:ℝ) := by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]
  have hPL₀ : 0<(samplingPiLower:ℝ) := by norm_num [samplingPiLower]
  have ha : sampledUpperError k≤1/(K*(b.sinLow:ℝ))-2/(samplingPiUpper:ℝ) :=
    sub_le_sub (one_div_le_one_div_of_le (mul_pos hK hsin) hl)
      (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hPU)
  have hb : sampledLowerError k≤2/(samplingPiLower:ℝ)-(b.cosLow:ℝ)/(K*(b.sinHigh:ℝ)) := by
    apply sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hPL₀ hPL)
    exact (div_le_div_of_nonneg_left hcos hAs hu).trans (div_le_div_of_nonneg_right hc hAs.le)
  have hn : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hden : 0≤2*(n:ℝ)-1 := by linarith
  have hrate : 0≤(r.rate:ℝ) := by exact_mod_cast hr
  have hTr : 0≤(r.cutoff:ℝ) := by exact_mod_cast hT
  have hsum := add_le_add ha (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hrate) hden)
  have hsum₀ := add_nonneg (sampledSine_upper_error_nonneg k (by omega)) (div_nonneg
    (mul_nonneg (sampledSine_lower_error_nonneg k (by omega)) hrate) hden)
  have hPU₀ := Real.pi_pos.le.trans hPU
  unfold sampledContourError RadialSamplingRow.errorUpper
  rw [Nat.sub_add_cancel hkn.le]
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPU (Nat.cast_nonneg _))
    hTr) hsum hsum₀ (by positivity)
theorem radial_derivative_energy_budget (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hd : F.natDegree=n) (hkn : k+2≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hM : ∀ j, ‖ξ j‖≤R) (w₀ u : ℂ) (hu : ‖u‖=1)
    (r : RadialSamplingRow) (sample : ℚ) (hv : r.valid n k sample) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      affineLineDeficit F w₀ u + R*(sample:ℝ) := by
  subst n
  obtain ⟨hk,hmax,hT,hT₂,hcr,ha,ha₁,hcut,hA,hA₂,hr,hr₁,hrate,herr⟩ := hv
  apply sampled_derivative_energy_gain_of_unit F hF hc k (by omega) hkn ξ hξ R hR hM w₀ u hu
  intro g hg hdeg hgc η hη hunit
  have hrate' : radialContourRate (F.natDegree-k) k (radialContourFraction:ℝ) (r.cutoff:ℝ)
      (r.resolvent:ℝ) (radialProductFactor:ℝ)≤(r.rate:ℝ) := by
    unfold radialContourRate
    rw [Nat.sub_add_cancel (by omega : k≤F.natDegree)]
    exact_mod_cast hrate
  have hh := root_energy_factor_le_radial_contour g hg (by omega) hdeg hgc η hη hunit k (by omega)
    u.arg (radialContourFraction:ℝ) (r.cutoff:ℝ) (r.radius:ℝ) (r.resolvent:ℝ) (radialProductFactor:ℝ)
    (r.rate:ℝ) (by norm_num [radialContourFraction]) (by norm_num [radialContourFraction])
    (by exact_mod_cast hT) (by exact_mod_cast hT₂) (by exact_mod_cast hcr)
    (by exact_mod_cast ha) (by exact_mod_cast ha₁) (by exact_mod_cast hcut)
    (by exact_mod_cast hA) (by exact_mod_cast hA₂) (by norm_num [radialProductFactor])
    (by norm_num [radialProductFactor]) (by exact_mod_cast hr) (by exact_mod_cast hr₁) hrate'
  have hs := radial_sample_error_le r F.natDegree k hk hmax (by omega) (zero_lt_one.trans hT).le hr
  exact hh.trans (add_le_add (le_refl _) (hs.trans ((Rat.cast_le (K:=ℝ)).mpr herr)))
end EHP
end
end
