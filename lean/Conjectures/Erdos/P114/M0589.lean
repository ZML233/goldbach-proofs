import Conjectures.Erdos.P114.M0542
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
section
noncomputable section
open Complex Real MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate
namespace EHP
def exteriorModeKernel {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ)
    (k q : ℕ) (r : ℝ) (w : ℂ) : ℂ :=
  (w^(2*(m+k)*q))⁻¹ * exteriorModePlus ξ H k q ((r*w)⁻¹) *
    conj (exteriorModeMinus ξ H k q (conj (w/r)))
theorem exteriorModeKernel_analytic {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 0 < r) (w : ℂ) (hw : 1/r < ‖w‖ ∧ ‖w‖ < r) :
    AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  have hw0 : w≠0 := norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0 < 1/r).trans hw.1))
  have hrC : (r : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ht₁ : (↑r*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply inv_lt_one_of_one_lt₀
    have := (div_lt_iff₀ hr).mp hw.1
    nlinarith
  have ht₂ : w/↑r ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).mpr hw.2
  obtain ⟨hplus,hminus⟩ := exterior_modes_analytic hm ξ hξ H hH k q
  have hreflection := analytic_conjugate_reflection (exteriorModeMinus ξ H k q) hminus
  have ha : AnalyticAt ℂ (fun z : ℂ => (↑r*z)⁻¹) w :=
    (analyticAt_const.mul analyticAt_id).inv (mul_ne_zero hrC hw0)
  have hb : AnalyticAt ℂ (fun z : ℂ => z/↑r) w := analyticAt_id.div_const
  have combine (F G : ℂ → ℂ) (u v : ℂ → ℂ) (N : ℕ)
      (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1))
      (hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1))
      (hu : AnalyticAt ℂ u w) (hv : AnalyticAt ℂ v w)
      (hu' : u w ∈ ball (0 : ℂ) 1) (hv' : v w ∈ ball (0 : ℂ) 1) :
      AnalyticAt ℂ (fun z => (z^N)⁻¹ * F (u z) * G (v z)) w := by
    have hf := AnalyticAt.comp (x := w) (f := u) (hF (u w) hu') hu
    have hg := AnalyticAt.comp (x := w) (f := v) (hG (v w) hv') hv
    have hid : AnalyticAt ℂ (fun z : ℂ => z) w := analyticAt_id
    exact (((hid.pow N).inv (pow_ne_zero N hw0)).mul hf).mul hg
  have result := combine (exteriorModePlus ξ H k q)
    (fun z => conj (exteriorModeMinus ξ H k q (conj z)))
    (fun z => (↑r*z)⁻¹) (fun z => z/↑r) (2*(m+k)*q) hplus hreflection ha hb ht₁ ht₂
  exact result
theorem exteriorModeKernel_annulus {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 2 ≤ r) :
    ∀ w ∈ closedBall (0 : ℂ) ((9/10:ℝ)*r) \ ball 0 1,
      AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  intro w hw
  have hlo : 1 ≤ ‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
  have hup : ‖w‖ ≤ (9/10:ℝ)*r := mem_closedBall_zero_iff.mp hw.1
  apply exteriorModeKernel_analytic hm ξ hξ H hH k q r (by linarith) w
  constructor
  · have : 1/r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · linarith
end EHP
end
end
section
noncomputable section
open Complex Real MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate
namespace EHP
theorem rootResolvent_sqrt_pair_bound {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (t u : ℂ) (ht : ‖t‖ ≤ 5/18) (hu : ‖u‖ ≤ 9/10) :
    ‖H t‖*‖H u‖ ≤ 4 := by
  have ht1 : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h₁ := (rootResolvent_norm_bounds hm ξ hξ t (5/18) (by norm_num) (by norm_num) ht).2
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u (9/10) (by norm_num) (by norm_num) hu).2
  rw [← hH t ht1] at h₁
  rw [← hH u hu1] at h₂
  norm_num at h₁ h₂
  have hs : (‖H t‖*‖H u‖)^2 ≤ (18/13:ℝ)*10 := by
    rw [mul_pow]
    exact mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)
  nlinarith [mul_nonneg (norm_nonneg (H t)) (norm_nonneg (H u))]
theorem exteriorModeKernel_sphere_bound {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) (w : ℂ)
    (hw : ‖w‖=(9/10:ℝ)*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hden : 0 < (9/10:ℝ)*r^2 := by positivity
  let a : ℝ := 1/((9/10:ℝ)*r^2)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha5 : a ≤ 5/18 := by
    dsimp [a]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have ha1 : a < 1 := by linarith
  have ht : ‖((r:ℂ)*w)⁻¹‖=a := by
    simp only [norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,a]
    ring
  have hu : ‖conj (w/(r:ℂ))‖=(9/10:ℝ) := by
    rw [norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw]
    field_simp
  have hplus := (exterior_modes_norm_bounds hm ξ hξ H k q ((r*w)⁻¹) a
    ha0 ha1 ht.le).1
  have hminus := (exterior_modes_norm_bounds hm ξ hξ H k q (conj (w/r)) (9/10)
    (by norm_num) (by norm_num) hu.le).2
  have hpair := rootResolvent_sqrt_pair_bound hm ξ hξ H hH ((r*w)⁻¹) (conj (w/r))
    (ht.le.trans ha5) hu.le
  have hfactors :
      ‖exteriorModePlus ξ H k q ((r*w)⁻¹)‖ *
        ‖exteriorModeMinus ξ H k q (conj (w/r))‖ ≤
      4 * (((1-a)⁻¹)^((m+k)*q) * (1+(9/10:ℝ))^((m+k)*q)) := by
    calc
      _ ≤ (‖H ((r*w)⁻¹)‖*((1-a)⁻¹^(m+k))^q) *
          (‖H (conj (w/r))‖*((1+(9/10:ℝ))^(m+k))^q) :=
        mul_le_mul hplus hminus (norm_nonneg _) (by positivity)
      _ = (‖H ((r*w)⁻¹)‖*‖H (conj (w/r))‖) *
          (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) := by
        simp only [pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpair (by positivity)
  have halgebra :
      (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) =
      ((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
    rw [Nat.mul_assoc 2 (m+k) q,pow_mul,← inv_pow,← mul_pow,← mul_pow]
    congr 1
    dsimp [a]
    field_simp
  unfold exteriorModeKernel
  rw [norm_mul,norm_mul,norm_inv,norm_pow,norm_conj,hw,mul_assoc]
  calc
    _ ≤ (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (4*(((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q))) :=
      mul_le_mul_of_nonneg_left hfactors (by positivity)
    _ = _ := by rw [← mul_assoc,mul_comm _ 4,mul_assoc,halgebra]
theorem exteriorModeKernel_average_bound {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  apply circleAverage_annulus_bound _ ((9/10:ℝ)*r) _ (by linarith)
    (exteriorModeKernel_annulus hm ξ hξ H hHa k q r hr)
  intro w hw
  exact exteriorModeKernel_sphere_bound hm ξ hξ H hH k q r hr w
    (mem_sphere_zero_iff_norm.mp hw)
theorem exterior_mode_scalar_decay (r : ℝ) (hr : 2 ≤ r) :
    (1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)) ≤ (95/117:ℝ)*(2/r)^2 := by
  have hr0 : 0 < r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0 < (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply (div_le_iff₀ hd).mpr
  rw [div_pow]
  field_simp
  nlinarith
theorem exteriorModeKernel_average_decay {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤
      4*((95/117:ℝ)*(2/r)^2)^((m+k)*q) := by
  apply (exteriorModeKernel_average_bound hm ξ hξ H hHa hH k q r hr).trans
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0 < (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    (exterior_mode_scalar_decay r hr) _
end EHP
end
end
section
noncomputable section
open Complex Real
open scoped ComplexConjugate
namespace EHP
theorem exp_twice_arg (z : ℂ) (hz : z≠0) :
    Complex.exp (2*(z.arg : ℂ)*Complex.I)=z/conj z := by
  have hn : (‖z‖ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : Complex.exp ((z.arg : ℂ)*Complex.I)=z/(‖z‖ : ℂ) := by
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  have hc : Complex.exp (-((z.arg : ℂ)*Complex.I))=conj z/(‖z‖ : ℂ) := by
    have hh := congrArg (conj : ℂ → ℂ) he
    simpa only [map_div₀,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I,
      mul_neg,neg_mul] using hh
  rw [show 2*(z.arg : ℂ)*Complex.I=(z.arg : ℂ)*Complex.I-
    (-((z.arg : ℂ)*Complex.I)) by ring,Complex.exp_sub,he,hc]
  field_simp
theorem exp_phase_difference (V G : ℂ) (hV : V≠0) (hG : G≠0) (k q : ℕ) :
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I)=
      ((V/conj V)^k/(G/conj G))^q := by
  rw [show 2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I=
    (q : ℂ)*((k : ℂ)*(2*(V.arg : ℂ)*Complex.I)-2*(G.arg : ℂ)*Complex.I) by
      push_cast; ring]
  rw [Complex.exp_nat_mul,Complex.exp_sub,Complex.exp_nat_mul,
    exp_twice_arg V hV,exp_twice_arg G hG]
theorem sqrt_mode_product (A B H : ℂ) (hH : ‖H‖^2=‖A‖) (k q : ℕ) :
    (H*(A^k/B)^q)*conj (H*(B/A^k)^q)=
      (‖A‖ : ℂ)*((A/conj A)^k/(B/conj B))^q := by
  simp only [map_mul,map_pow,map_div₀]
  have hn : H*conj H=(‖A‖ : ℂ) := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,hH]
  calc
    _ = (H*conj H)*((A^k/B)*(conj B/conj A^k))^q := by
      rw [mul_pow]; ring
    _ = _ := by
      rw [hn]
      congr 2
      rw [div_pow,div_div]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem unit_circle_inverse_argument (r : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    conj (w/(r:ℂ))=((r:ℂ)*w)⁻¹ := by
  rw [map_div₀,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
  simp only [div_eq_mul_inv,mul_inv_rev]
theorem root_phase_algebra (m k q : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (w A B : ℂ) (hw : ‖w‖=1) (hA : A≠0) (hB : B≠0) :
    ((((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)))^k /
      ((((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)))^q =
      (w^(2*(m+k)*q))⁻¹*((A/conj A)^k/(B/conj B))^q := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hAc : conj A≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hA
  have hBc : conj B≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hB
  have hv : ((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)) =
      (A/conj A)/w^2 := by
    simp only [map_div₀,map_mul,Complex.conj_natCast,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    field_simp
  have hg : (((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)=w^(2*m)*(B/conj B) := by
    simp only [map_mul,map_pow,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    simp only [mul_pow,inv_pow,pow_mul]
    field_simp
    ring
  rw [hv,hg]
  have hwq : (w^(2*(m+k)*q))⁻¹=((w^(2*(m+k)))⁻¹)^q := by
    rw [pow_mul,inv_pow]
  rw [hwq,← mul_pow]
  congr 1
  simp only [div_pow,pow_mul,pow_add]
  field_simp
def polynomialExteriorMode (p : ℂ[X]) (k q : ℕ) (z : ℂ) : ℂ :=
  (‖p.derivative.eval z/p.eval z‖ : ℂ)*
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*(p.derivative.eval z/p.eval z).arg-
      (p.eval z).arg : ℝ) : ℂ)*Complex.I)
theorem polynomialExteriorMode_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1 < r) (w : ℂ) (hw : ‖w‖=1) :
    polynomialExteriorMode p k q ((r:ℂ)*w)=
      ((p.natDegree:ℂ)/(r:ℂ))*exteriorModeKernel ξ H k q r w := by
  have hr0 : 0 < r := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hz0 : (r:ℂ)*w≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
  have hzn : ‖(r:ℂ)*w‖=r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,mul_one]
  have hzn1 : 1 < ‖(r:ℂ)*w‖ := by rwa [hzn]
  have ht : ((r:ℂ)*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,hzn]
    exact inv_lt_one_of_one_lt₀ hr
  have hA := rootResolvent_ne_zero hn ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hB := rootProduct_ne_zero ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hP := rootProduct_polynomial_identity p hp ξ hξ ((r:ℂ)*w) hz0
  have hV := rootResolvent_logDerivative p hp hn ξ hξ hunit ((r:ℂ)*w) hzn1
  have hmC : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hPn : p.eval ((r:ℂ)*w)≠0 := by rw [hP]; exact mul_ne_zero (pow_ne_zero _ hz0) hB
  have hVn : p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)≠0 := by
    rw [hV]; exact div_ne_zero (mul_ne_zero hmC hA) hz0
  have hnorm : ‖p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)‖=
      (p.natDegree:ℝ)/r*‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ := by
    rw [hV,norm_div,norm_mul,Complex.norm_natCast,hzn]
    ring
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ hVn hPn k q,hnorm,hV,hP,
    root_phase_algebra p.natDegree k q hn r hr0 w _ _ hw hA hB]
  unfold exteriorModeKernel exteriorModePlus exteriorModeMinus
  rw [unit_circle_inverse_argument r w hw]
  have hs := sqrt_mode_product (rootResolvent ξ ((r:ℂ)*w)⁻¹)
    (rootProduct ξ ((r:ℂ)*w)⁻¹) (H ((r:ℂ)*w)⁻¹) (hH _ ht) k q
  push_cast
  calc
    _ = ((p.natDegree:ℂ)/(r:ℂ))*(w^(2*(p.natDegree+k)*q))⁻¹*
        ((‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ : ℂ)*
        ((rootResolvent ξ ((r:ℂ)*w)⁻¹/conj (rootResolvent ξ ((r:ℂ)*w)⁻¹))^k /
          (rootProduct ξ ((r:ℂ)*w)⁻¹/conj (rootProduct ξ ((r:ℂ)*w)⁻¹)))^q) := by ring
    _ = _ := by rw [← hs]; ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_average_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1 < r) :
    circleAverage (polynomialExteriorMode p k q) 0 r=
      ((p.natDegree:ℂ)/(r:ℂ))*circleAverage (exteriorModeKernel ξ H k q r) 0 1 := by
  calc
    _ = circleAverage (fun w : ℂ => ((p.natDegree:ℂ)/(r:ℂ))*
        exteriorModeKernel ξ H k q r w) 0 1 := by
      rw [circleAverage_eq_circleAverage_zero_one]
      apply circleAverage_congr_sphere
      intro w hw
      have hwn : ‖w‖=1 := by simpa only [abs_one,mem_sphere_zero_iff_norm] using hw
      simpa only [add_zero] using polynomialExteriorMode_kernel p hp hn ξ hξ hunit H hH k q r hr w hwn
    _ = _ := by simpa only [smul_eq_mul] using
        (circleAverage_fun_smul (a := (p.natDegree:ℂ)/(r:ℂ))
          (f := exteriorModeKernel ξ H k q r) (c := 0) (R := 1))
theorem polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤
      4*(p.natDegree:ℝ)/r*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q) := by
  obtain ⟨H,hH0,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hHnorm : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖ :=
    fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hHnorm k q r (by linarith),
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  calc
    _ ≤ ((p.natDegree:ℝ)/r)*(4*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q)) :=
      mul_le_mul_of_nonneg_left (exteriorModeKernel_average_decay hn ξ hunit H hHa hHnorm k q r hr)
        (by positivity)
    _ = _ := by ring
end EHP
end
end
