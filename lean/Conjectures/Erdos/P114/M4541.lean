import Conjectures.Erdos.P114.M0671
import Conjectures.Erdos.P114.M4499
import Conjectures.Erdos.P114.M0382
import Conjectures.Erdos.P114.M0669
import Conjectures.Erdos.P114.M0374
import Conjectures.Erdos.P114.M4535
import Conjectures.Erdos.P114.M4365
import Conjectures.Erdos.P114.M4540
section
noncomputable section
open Polynomial Complex Metric Set
open scoped Topology InnerProductSpace
namespace EHP
theorem nonic_chord_exterior_coefficient (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9)
    (hc : IsCentered p) (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (c : ℂ) (δ : ℝ) (hδ : 0<δ) (hs : δ≤4/5) (hsq : ‖c‖^2+δ^2=1)
    (hball : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ-c‖≤δ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    (4/9)*‖c‖-(28/25)*δ ≤ ‖iteratedDeriv 9 H 0/((9:ℕ).factorial:ℂ)‖ := by
  let ρ : ℝ := 27/25*δ
  let s : ℝ := ‖c‖+2/5*δ
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ≤1 := by dsimp [ρ]; linarith only [hs]
  have hC : 0<‖c‖ := by
    by_contra! hf
    have hz := le_antisymm hf (norm_nonneg c)
    rw [hz] at hsq
    nlinarith only [hsq,pow_le_pow_left₀ hδ.le hs 2]
  let u : ℂ := ‖c‖⁻¹ • c
  have hu : ‖u‖=1 := by
    rw [show ‖u‖=‖(‖c‖⁻¹:ℝ)‖*‖c‖ by exact norm_smul _ _,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hC),inv_mul_cancel₀ hC.ne']
  have hcdir : ‖c‖ • u=c := by simp [u,hC.ne']
  let w : ℂ := s • u
  have hw : ⟪w,u⟫_ℝ=s := by
    change ⟪s • u,u⟫_ℝ=s
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  have hgeom (ζ : ℂ) (hζ : IsCriticalPoint p ζ) :
      ‖c‖ ≤ ⟪p.eval ζ,u⟫_ℝ ∧ ‖p.eval ζ-w‖≤ρ :=
    shifted_chord_disk_geometry u (p.eval ζ) _ δ hu (hunit _ hζ) hC hδ hsq
      (by rw [hcdir]; exact hball _ hζ)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (ρ:ℂ) (by decide : 0<9)
  have ha₀ : a≠0 := by
    intro h
    rw [h,zero_pow (by decide : 9≠0)] at ha
    exact hρ.ne' (Complex.ofReal_eq_zero.mp ha.symm)
  have han : ‖a‖^9=ρ := by rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  have has := (pow_le_one_iff_of_nonneg (norm_nonneg a) (by decide : 9≠0)).mp (han.le.trans hρ1)
  let q := affineNormalizedPolynomial (p-C w) a 0
  have hsub : (p-C w).Monic := hp.sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdsub : (p-C w).natDegree=p.natDegree := natDegree_sub_C
  have hdq : q.natDegree=9 := (affineNormalizedPolynomial_natDegree _ a 0 ha₀).trans (hdsub.trans hd)
  have hq : q.Monic := affineNormalizedPolynomial_monic _ hsub a 0 ha₀
  have hcq : IsCentered q :=
    affineNormalizedPolynomial_centered_zero _ (isCentered_sub_C p (by omega) hc w) a ha₀
  have heval (z : ℂ) : q.eval z=(a^9)⁻¹*(p.eval (a*z)-w) := by
    simp only [q,affineNormalizedPolynomial_eval,hdsub,hd,eval_sub,eval_C,add_zero]
  have hev (z : ℂ) : q.eval z=ρ⁻¹ • (p.eval (a*z)-w) := by
    rw [heval,ha,Complex.real_smul,Complex.ofReal_inv]
  have hcrit (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : IsCriticalPoint p (a*ζ) := by
    have h := (affineNormalizedPolynomial_critical (p-C w) a 0 ζ ha₀).mp hζ
    simpa only [IsCriticalPoint,add_zero,derivative_sub,derivative_C,sub_zero] using h
  have hcv (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖≤1 := by
    rw [hev,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),←div_eq_inv_mul]
    exact (div_le_one hρ).mpr (hgeom _ (hcrit _ hζ)).2
  have hproj (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : -(10/27)≤⟪q.eval ζ,u⟫_ℝ := by
    rw [hev,real_inner_smul_left,inner_sub_left,hw]
    calc
      _ = ρ⁻¹*(‖c‖-s) := by dsimp [ρ,s]; field_simp [hδ.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hgeom _ (hcrit _ hζ)).1 _) (inv_nonneg.mpr hρ.le)
  obtain ⟨gq,hgq0,hgqa,hgqp⟩ := exists_exterior_multiplier_on_unitDisk q hq (by omega) hcv
  have hgq (t : ℂ) (ht : t∈ball 0 1) := (hgqp t ht).1
  obtain ⟨Hq,hHq0,hHq1,hHqa,hHqp⟩ := exists_exterior_jacobian_square_root q (by omega) gq hgq0 hgqa hgq
  have hHq (t : ℂ) (ht : t∈ball 0 1) := (hHqp t ht).1
  let coeff (J : ℂ → ℂ) := iteratedDeriv 9 J 0 / ((9:ℕ).factorial:ℂ)
  have hlow := nonic_normalized_exterior_projection q hq hdq hcq u hu hcv hproj
    gq Hq hgq0 hgqa hgq hHq0 hHq1 hHqa hHq
  have he := affine_exterior_nth_coefficient 9 (by decide) p q hp hd hdq a w ha₀ has heval
    g H gq Hq hg0 hga hg hH0 hHa hH hgq0 hgqa hgq hHq0 hHqa hHq
  have he' : coeff H=(4/9:ℝ) • w+ρ • coeff Hq := by
    dsimp only [coeff]
    rw [he,ha,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  have hn := real_inner_le_norm (coeff H) u
  rw [hu,mul_one] at hn
  have hh : ⟪coeff H,u⟫_ℝ=(4/9)*s+ρ*⟪coeff Hq,u⟫_ℝ := by
    rw [he',inner_add_left,real_inner_smul_left,hw,real_inner_smul_left]
  rw [hh] at hn
  change -(292/243) ≤ ⟪coeff Hq,u⟫_ℝ at hlow
  change (4/9)*‖c‖-(28/25)*δ ≤ ‖coeff H‖
  have hx := mul_le_mul_of_nonneg_left hlow hρ.le
  dsimp only [s,ρ] at hx hn
  linarith only [hx,hn]
end EHP
end
end
section
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
open Certificates
private theorem nonic_chord_lower : ChordExteriorCoefficientBound 9 (28/25) := by
  intro p hp hd hc hu c δ hδ hsmall hsq hball g H hg0 hga hg hH0 hHa hH
  convert nonic_chord_exterior_coefficient p hp hd hc hu c δ hδ hsmall hsq hball
    g H hg0 hga hg hH0 hHa hH using 1; norm_num
theorem nonic_not_maximizing_shifted (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9)
    (hc : IsCentered p) (hlo : 1/6≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤9/25) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=9 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_of_chord 9 (by decide) 8
    FiniteCircle.nonicShiftedCells FiniteCircle.nonicShiftedCells_checked
    (61/40) (2443/1000) (41/50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) nonic_universal_energy ?_ ?_
    collinear_line_bound_nine (by norm_num) ?_ p hp hd hc (by linarith) ?_ ?_
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using nonic_chord_lower
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert nonic_universal_gap using 1; norm_num
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using hhi
theorem degree_nine_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9) :
    length p ≤ length (model 9) ∧ (length p=length (model 9) ↔ IsExtremalForm 9 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 9 (by decide) _ p hp hd
  intro q hq hdq hc _ hpos hm
  obtain ⟨hlo,hhi⟩ := nonic_maximizer_diameter_interval q hq hdq hc hm hpos
  exact False.elim (nonic_not_maximizing_shifted q hq hdq hc hlo.le
    (hhi.le.trans (by norm_num)) hm)
theorem comparison_and_equality_of_degree_ge_9 (n : ℕ) (hn : 9≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p ≤ length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  by_cases h : n=9
  · rw [h]
    exact degree_nine_comparison_and_equality p hp (hd.trans h)
  · exact comparison_and_equality_of_degree_ge_10 n (by omega) p hp hd
end EHP
end
end
