import Conjectures.Erdos.P114.M0556
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open Finset Complex Real Set
namespace EHP
private theorem shifted_disk_ratio (z : ℂ) (a : ℝ) (ha : 0≤a) (ha' : a<1) (hz : ‖z‖≤a) :
    ‖z-(a^2:ℝ)‖ ≤ a*‖1-z‖ := by
  have hzsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h := mul_nonneg (show 0≤1-a^2 by nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (by linarith : 0≤1+a)])
    (sub_nonneg.mpr hzsq)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at h ⊢
  linarith only [h]
private theorem corrected_inverse_bound (z : ℂ) (a : ℝ) (ha : 0≤a) (ha' : a<1)
    (hz : ‖z‖≤a) : ‖(1-z)⁻¹-z/((1-a^2:ℝ):ℂ)‖≤1/(1-a^2) := by
  have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha') (by linarith : 0<1+a)]
  have hDc : ((1-a^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have h₁ := inverse_disk_nonzero z a ha' hz
  have hnorm := norm_pos_iff.mpr h₁
  have hid : (1-z)⁻¹-z/((1-a^2:ℝ):ℂ)=1+z*(z-(a^2:ℝ))/((1-z)*((1-a^2:ℝ):ℂ)) := by
    field_simp [h₁,hDc]
    push_cast
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hD.le]
  have hb := mul_le_mul hz (shifted_disk_ratio z a ha ha' hz) (norm_nonneg _) ha
  have hrem : ‖z‖*‖z-(a^2:ℝ)‖/(‖1-z‖*(1-a^2)) ≤ a^2/(1-a^2) := by
    rw [← div_div]
    gcongr
    apply (div_le_iff₀ hnorm).mpr
    linarith only [hb]
  calc
    _ ≤ 1+a^2/(1-a^2) := by linarith only [hrem]
    _ = _ := by field_simp; ring
theorem centered_disk_resolvent {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hc : ∑ i,ξ i=0) (t : ℂ) (a : ℝ) (ha : 0≤a) (ha' : a<1)
    (hξ : ∀ i, ‖ξ i*t‖≤a) : ‖rootResolvent ξ t‖≤1/(1-a^2) := by
  have hsum : (∑ i, ξ i*t/((1-a^2:ℝ):ℂ))=0 := by rw [←Finset.sum_div,←sum_mul,hc,zero_mul,zero_div]
  have hle := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => (1-ξ i*t)⁻¹-ξ i*t/((1-a^2:ℝ):ℂ))
  rw [sum_sub_distrib,hsum,sub_zero] at hle
  have hb := hle.trans (sum_le_sum (fun i _ => corrected_inverse_bound (ξ i*t) a ha ha' (hξ i)))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  rw [rootResolvent,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)).mpr
  linarith only [hb]
private theorem log_chord_lower (a x : ℝ) (ha : 0<a) (ha' : a<1) (hx : |x|≤a) :
    (a+x)*Real.log (1-a)+(a-x)*Real.log (1+a) ≤ 2*a*Real.log (1-x) := by
  let l := (a+x)/(2*a)
  let r := (a-x)/(2*a)
  have h₁ : 0≤l := div_nonneg (by linarith only [(abs_le.mp hx).1]) (by positivity)
  have h₂ : 0≤r := div_nonneg (by linarith only [(abs_le.mp hx).2]) (by positivity)
  have hsum : l+r=1 := by dsimp [l,r]; field_simp; ring
  have harg : l*(1-a)+r*(1+a)=1-x := by dsimp [l,r]; field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 1-a∈Ioi (0:ℝ) by exact sub_pos.mpr ha')
    (show 1+a∈Ioi (0:ℝ) from mem_Ioi.mpr (by positivity)) h₁ h₂ hsum
  simp only [smul_eq_mul,harg] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0≤2*a by positivity)
  dsimp only [l,r] at hh
  field_simp [ha.ne'] at hh
  linarith only [hh]
theorem centered_disk_product {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i,ξ i=0) (t : ℂ)
    (a b : ℝ) (ha : 0<a) (ha' : a<1) (hb : 0<b) (hs : b^2≤1-a^2)
    (hξ : ∀ i, ‖ξ i*t‖≤a) : b^m≤‖rootProduct ξ t‖ := by
  let x := fun i => (ξ i*t).re
  have hx (i : Fin m) : |x i|≤a := (Complex.abs_re_le_norm _).trans (hξ i)
  have hx₁ (i : Fin m) : 0<1-x i := by linarith only [(abs_le.mp (hx i)).2,ha']
  have hsum : ∑ i, x i=0 := by
    dsimp only [x]
    rw [←Complex.re_sum,←sum_mul,hc,zero_mul,Complex.zero_re]
  have hs₁ := Finset.sum_le_sum (s:=univ) (fun i _ => log_chord_lower a (x i) ha ha' (hx i))
  simp only [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,hsum, add_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs₁
  have hl : 2*Real.log b ≤ Real.log (1-a)+Real.log (1+a) := by
    rw [←Real.log_mul (by linarith : 1-a≠0) (by positivity : 1+a≠0)]
    have hh := Real.log_le_log (sq_pos_of_pos hb) (show b^2≤(1-a)*(1+a) by linarith only [hs])
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hlogs : (m:ℝ)*Real.log b≤∑ i,Real.log (1-x i) := by
    apply (mul_le_mul_iff_of_pos_left (show 0<2*a by positivity)).mp
    linarith only [hs₁,mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ha.le)]
  have hp := Real.exp_le_exp.mpr hlogs
  rw [←Real.log_pow,Real.exp_log (pow_pos hb _),←Real.log_prod (fun i _ => (hx₁ i).ne'),
    Real.exp_log (prod_pos (fun i _ => hx₁ i))] at hp
  rw [rootProduct,norm_prod]
  exact hp.trans (prod_le_prod₀ (fun i _ => (hx₁ i).le) (fun i _ =>
    by simpa only [x,Complex.sub_re,Complex.one_re] using Complex.re_le_norm (1-ξ i*t)))
end EHP
