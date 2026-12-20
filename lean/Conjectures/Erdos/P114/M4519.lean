import Conjectures.Erdos.P114.M4492
import Conjectures.Erdos.P114.M4469
import Conjectures.Erdos.P114.M4503
import Conjectures.Erdos.P114.M0493
import Conjectures.Erdos.P114.M0495
import Conjectures.Erdos.P114.M0511
import Conjectures.Erdos.P114.M0634
import Conjectures.Erdos.P114.M0638
import Conjectures.Erdos.P114.M0708
import Conjectures.Erdos.P114.M0563
section
noncomputable section
open Polynomial Complex Set Metric
namespace EHP
theorem large_critical_points_in_disk (F : ℂ[X]) (hF : F.Monic) (hn : 256≤F.natDegree)
    (k : ℕ) (hk : 2≤k) (hkn : 256*k≤33*F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hR : ∀ i, ‖ξ i‖≤(577/1000:ℝ)) (hS : (∑ i,‖ξ i‖)≤(229/100:ℝ))
    (hlow : ∀ w : ℂ, ‖w‖≤19/20 →
      ‖(F-polynomialHighPart F k).derivative.eval w‖ ≤
      (F.natDegree:ℝ)*(19/20:ℝ)^(F.natDegree-1)*Real.exp (-(46/5:ℝ))/4)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) : ‖ζ‖ < 19/20 := by
  let Q := F-polynomialHighPart F k
  let r : ℝ := 19/20
  let W := Real.exp (-(46/5:ℝ))
  have hr : 0<r := by norm_num [r]
  have hW : 0<W := Real.exp_pos _
  have hnpos : (0:ℝ)<F.natDegree := by exact_mod_cast (by omega : 0<F.natDegree)
  by_contra! hz
  have hzpos : 0<‖ζ‖ := hr.trans_le hz
  have hqdeg : Q.natDegree≤k := natDegree_le_of_degree_le
    (polynomialHighPart_remainder_degree F k (by omega)).le
  have hddeg : Q.derivative.natDegree≤F.natDegree-1 :=
    ((natDegree_derivative_le Q).trans (Nat.sub_le _ _)).trans (by omega)
  have hbound := polynomial_disk_growth Q.derivative (F.natDegree-1) hddeg r hr
    ((F.natDegree:ℝ)*r^(F.natDegree-1)*W/4) (by positivity) hlow ‖ζ‖ hz ζ le_rfl
  have he : ((F.natDegree:ℝ)*r^(F.natDegree-1)*W/4)*(‖ζ‖/r)^(F.natDegree-1) =
      ((F.natDegree:ℝ)*‖ζ‖^(F.natDegree-1)*W)/4 := by
    have hp : r^(F.natDegree-1)*(‖ζ‖/r)^(F.natDegree-1)=‖ζ‖^(F.natDegree-1) := by
      rw [←mul_pow,show r*(‖ζ‖/r)=‖ζ‖ by field_simp]
    linear_combination (F.natDegree:ℝ)*W/4*hp
  rw [he] at hbound
  have hhigh := polynomialHighPart_derivative_lower_bound F hF hn k hk hkn ξ hξ hR hS ζ hz
  have hnorm : ‖Q.derivative.eval ζ‖=‖(polynomialHighPart F k).derivative.eval ζ‖ := by
    simp only [Q,derivative_sub,eval_sub,show F.derivative.eval ζ=0 from hζ,zero_sub,norm_neg]
  rw [hnorm] at hbound
  change (24/25:ℝ)*F.natDegree*‖ζ‖^(F.natDegree-1)*W ≤ _ at hhigh
  have hp : 0<(F.natDegree:ℝ)*‖ζ‖^(F.natDegree-1)*W := by positivity
  linarith only [hhigh,hbound,hp]
theorem large_critical_values_in_disk (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (hn : 256≤F.natDegree) (hD : lineDeficit F≤(4/5:ℝ)) :
    ∃ v : ℂ, ∀ z∈criticalValues F, ‖z-v‖ < (1/4:ℝ) := by
  let k := Nat.ceil (2*Real.sqrt (F.natDegree:ℝ))
  obtain ⟨hk,hkn,hksq,hm⟩ := large_derivative_choice F.natDegree hn
  change 0<k at hk
  change 256*k≤33*F.natDegree at hkn
  change 4*F.natDegree≤k^2 at hksq
  change 223≤F.natDegree-k at hm
  have hk2 : 2≤k := by
    by_contra! h
    have he : k=1 := by omega
    rw [he] at hksq
    norm_num at hksq
    omega
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration (monicIteratedDerivative F k)
  obtain ⟨hR,hS⟩ := sampled_derivative_root_caps F hF hc hn k hk hm hksq ξ hξ 0 1
    (by norm_num) (by rwa [← lineDeficit_eq_affine_zero_one])
  let Q := F-polynomialHighPart F k
  let r : ℝ := 19/20
  have hr : 0<r := by norm_num [r]
  let B := (F.natDegree:ℝ)*r^(F.natDegree-1)/4
  have hB : 0≤B := by dsimp [B]; positivity
  have hW : Real.exp (-(46/5:ℝ))≤1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hlow := fun w hw => (large_low_part_derivative_on_disk F hF hn k hk hkn ξ hξ hS hD w hw).le
  have hlow' (w : ℂ) (hw : ‖w-(0:ℂ)‖≤r) : ‖Q.derivative.eval w‖≤B := by
    rw [sub_zero] at hw
    have h := hlow w hw
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hW) (by norm_num))
  refine ⟨Q.eval 0,?_⟩
  rintro _ ⟨ζ,hζ,rfl⟩
  have hz := large_critical_points_in_disk F hF hn k hk2 hkn ξ hξ
    (fun i => (hR i).le) hS.le hlow ζ hζ
  have hT := polynomialHighPart_large_growth F hF hn k hkn ξ hξ hS r
    (by norm_num [r]) ζ hz.le
  have hQ := polynomial_lipschitz_on_disk Q 0 r B hlow' ζ 0
    (by simpa only [sub_zero] using hz.le) (by simpa using hr.le)
  rw [sub_zero] at hQ
  have hsum : F.eval ζ-Q.eval 0 =
      (polynomialHighPart F k).eval ζ+(Q.eval ζ-Q.eval 0) := by
    simp only [Q,eval_sub]
    ring
  have hBr : B*r = (F.natDegree:ℝ)*r^F.natDegree/4 := by
    dsimp only [B]
    have hpow : r^(F.natDegree-1)*r=r^F.natDegree := by
      rw [←pow_succ,show F.natDegree-1+1=F.natDegree by omega]
    linear_combination (F.natDegree:ℝ)/4*hpow
  rw [hsum]
  calc
    _ ≤ _ := norm_add_le _ _
    _ < 500*r^F.natDegree + B*r := add_lt_add_of_lt_of_le hT (hQ.trans (mul_le_mul_of_nonneg_left hz.le hB))
    _ = (500+(F.natDegree:ℝ)/4)*r^F.natDegree := by rw [hBr]; ring
    _ < _ := large_critical_value_radius F.natDegree hn
theorem large_normalized_line_deficit (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (hn : 256≤F.natDegree) (hd : diam (criticalValues F)=2) :
    (4/5:ℝ)<lineDeficit F := by
  by_contra! hD
  obtain ⟨v,hv⟩ := large_critical_values_in_disk F hF hc hn hD
  have hdiam : diam (criticalValues F)≤(1/2:ℝ) := by
    apply diam_le_of_forall_dist_le (by norm_num)
    intro x hx y hy
    have ht := dist_triangle x v y
    rw [dist_comm v y] at ht
    simp only [dist_eq_norm] at ht
    rw [dist_eq_norm]
    linarith only [ht,hv x hx,hv y hy]
  linarith only [hd,hdiam]
end EHP
end
end
section
noncomputable section
open Polynomial Metric
namespace EHP
theorem large_affine_line_deficit (F : ℂ[X]) (hF : F.Monic) (hn : 256≤F.natDegree)
    (hd : 0<diam (criticalValues F)) (w₀ u : ℂ) (hu : ‖u‖=1) :
    (4/5:ℝ)*(diam (criticalValues F)/2)^(F.natDegree:ℝ)⁻¹ < affineLineDeficit F w₀ u :=
  affine_line_deficit_of_normalized_diameter F hF (by omega) hd (4/5)
    (fun G hG hdeg hc hdiam => large_normalized_line_deficit G hG hc
      (by simpa only [hdeg] using hn) hdiam) w₀ u hu
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set
open scoped ENNReal
namespace EHP
theorem large_degree_circle_mass (n : ℕ) (hn : 256 ≤ n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal (sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1) +
      ENNReal.ofReal ((4/5:ℝ) * (diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹) ≤
        ENNReal.ofReal (mobiusUniversalBound n) := by
  apply length_add_first_excess_diameter_le_of_line_bound n (by omega) (4/5) (by norm_num)
    ?_ p hp hd hc hcv
  rintro F hF hdeg _ ⟨x, hx, y, hy, hxy⟩ w₀ u hu _
  have hdpos : 0 < diam (criticalValues F) :=
    (dist_pos.mpr hxy).trans_le
      (dist_le_diam_of_mem (criticalValues_finite F (by omega)).isCompact.isBounded hx hy)
  simpa only [hdeg] using (large_affine_line_deficit F hF (by omega) hdpos w₀ u hu).le
theorem large_degree_length_add_diameter (n : ℕ) (hn : 256 ≤ n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal ((4/5:ℝ) * (diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹) ≤
      ENNReal.ofReal (mobiusUniversalBound n) :=
  (add_le_add (le_add_right (le_refl (length p))) (le_refl _)).trans
    (large_degree_circle_mass n hn p hp hd hc hcv)
end EHP
end
end
section
noncomputable section
open Polynomial Metric
namespace EHP
theorem large_degree_exponential_cutoff (n : ℕ) (hn : 256≤n) :
    (739/800:ℝ)^n < 1/(128*(n:ℝ)^2) := by
  have hdec (m : ℕ) (hm : 256≤m) :
      128*(m:ℝ)^2*(739/800:ℝ)^m < 1 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hmR : (256:ℝ)≤m := by exact_mod_cast hm
      have hstep : ((m:ℝ)+1)^2*(739/800) ≤ (m:ℝ)^2 := by
        nlinarith [sq_nonneg ((m:ℝ)-256)]
      calc
        128*((m+1:ℕ):ℝ)^2*(739/800:ℝ)^(m+1) =
            128*(((m:ℝ)+1)^2*(739/800))*(739/800:ℝ)^m := by rw [Nat.cast_succ,pow_succ]; ring
        _ ≤ 128*(m:ℝ)^2*(739/800:ℝ)^m := by gcongr
        _ < _ := ih
  apply (lt_div_iff₀ (by positivity : 0<128*(n:ℝ)^2)).mpr
  linarith only [hdec n hn]
theorem large_degree_competitor_diameter (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hL : length (model n) ≤ length p) :
    diam (criticalValues p)/2 < (739/800:ℝ)^n := by
  have hd₀ : 0<p.natDegree := by omega
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnonneg : 0 ≤ (4/5:ℝ)*(diam (criticalValues p)/2)^(n:ℝ)⁻¹ :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hmass := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (large_degree_length_add_diameter n hn p hp hd hc hcv)
  rw [ENNReal.toReal_add (length_lt_top p hd₀).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hnonneg,ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n (by omega))] at hmass
  have hcomp := ENNReal.toReal_mono (length_lt_top p hd₀).ne hL
  have hgap := mobiusUniversalBound_lt_model_add_gap n (by omega)
  have hr : (diam (criticalValues p)/2)^(n:ℝ)⁻¹ < (739/800:ℝ) := by
    linarith only [hmass,hcomp,hgap,mobius_gap_lt_rational]
  have h := pow_lt_pow_left₀ hr (Real.rpow_nonneg (by positivity) _) (by omega : n≠0)
  rw [← Real.rpow_natCast ((diam (criticalValues p)/2)^(n:ℝ)⁻¹) n,
    ← Real.rpow_mul (by positivity : 0≤diam (criticalValues p)/2),
    inv_mul_cancel₀ hn₀.ne',Real.rpow_one] at h
  exact h
theorem large_degree_strict_of_diameter (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hdiam : 1/(128*(n:ℝ)^2) ≤ diam (criticalValues p)/2) :
    length p < length (model n) := by
  by_contra! hL
  exact (not_lt_of_ge hdiam)
    ((large_degree_competitor_diameter n hn p hp hd hc hcv hL).trans (large_degree_exponential_cutoff n hn))
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric
namespace EHP
theorem large_degree_positive_diameter_strict (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) : length p<length (model n) := by
  by_contra! hL
  have hsmall := (large_degree_competitor_diameter n hn p hp hd hc hunit hL).trans
    (large_degree_exponential_cutoff n hn)
  apply (not_lt_of_ge hL)
  apply short_arc_strict_of_normalized_line_bound n (by omega) _ p hp hd hc hunit hpos hsmall.le
  intro q hq hdq hdiam _
  have hh := large_affine_line_deficit q hq (by omega) (by rw [hdiam]; norm_num) 0 1 (by simp)
  have he : affineLineDeficit q 0 1=lineDeficit q := by
    simp only [affineLineDeficit,lineDeficit,affineLineTruncation,inverseLineTruncation,one_mul,zero_add]
  rw [hdiam,he,show (2:ℝ)/2 = 1 by norm_num,Real.one_rpow,mul_one] at hh
  linarith
theorem large_degree_length_comparison (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p ≤ length (model n) :=
  (comparison_and_equality_of_positive_diameter n (by omega)
    (large_degree_positive_diameter_strict n hn) p hp hd).1
theorem large_degree_equality_classification (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p = length (model n) ↔ IsExtremalForm n p :=
  (comparison_and_equality_of_positive_diameter n (by omega)
    (large_degree_positive_diameter_strict n hn) p hp hd).2
end EHP
end
end
