import Conjectures.Erdos.P114.M0713
import Conjectures.Erdos.P114.M0671
import Conjectures.Erdos.P114.M0382
import Conjectures.Erdos.P114.M0669
import Conjectures.Erdos.P114.M0374
noncomputable section
open Polynomial Complex Metric Set
open scoped Topology InnerProductSpace
namespace EHP
def NormalizedExteriorProjection (n : ℕ) (K : ℝ) : Prop :=
  ∀ (p : ℂ[X]), p.Monic → p.natDegree=n → IsCentered p →
    ∀ (u : ℂ), ‖u‖=1 → (∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1) →
    (∀ ζ, IsCriticalPoint p ζ → 0≤⟪p.eval ζ,u⟫_ℝ) →
    ∀ (g H : ℂ → ℂ), g 0=1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1) →
    H 0=1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) →
    -K ≤ ⟪iteratedDeriv n H 0/(n.factorial:ℂ),u⟫_ℝ
theorem chordExteriorCoefficientBound_of_projection (n : ℕ) (hn : 2≤n) (K : ℝ)
    (hprojection : NormalizedExteriorProjection n K) : ChordExteriorCoefficientBound n K := by
  intro p hp hd hc hunit c δ hδ hs hsq hball g H hg0 hga hg hH0 hHa hH
  have hδle : δ≤1 := by linarith only [hs]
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
  have hw : ⟪c,u⟫_ℝ=‖c‖ := by
    calc
      _ = ⟪‖c‖ • u,u⟫_ℝ := by rw [hcdir]
      _ = _ := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  have hgeom (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖c‖≤⟪p.eval ζ,u⟫_ℝ :=
    (shifted_chord_disk_geometry u (p.eval ζ) _ δ hu (hunit _ hζ) hC hδ hsq
      (by rw [hcdir]; exact hball _ hζ)).1
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (δ:ℂ) (by omega : 0<n)
  have ha₀ : a≠0 := by
    intro h
    rw [h,zero_pow (by omega : n≠0)] at ha
    exact hδ.ne' (Complex.ofReal_eq_zero.mp ha.symm)
  have han : ‖a‖^n=δ := by rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have has := (pow_le_one_iff_of_nonneg (norm_nonneg a) (by omega : n≠0)).mp (han.le.trans hδle)
  let q := affineNormalizedPolynomial (p-C c) a 0
  have hsub : (p-C c).Monic := hp.sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdsub : (p-C c).natDegree=p.natDegree := natDegree_sub_C
  have hdq : q.natDegree=n := (affineNormalizedPolynomial_natDegree _ a 0 ha₀).trans (hdsub.trans hd)
  have hq : q.Monic := affineNormalizedPolynomial_monic _ hsub a 0 ha₀
  have hcq : IsCentered q :=
    affineNormalizedPolynomial_centered_zero _ (isCentered_sub_C p (by omega) hc c) a ha₀
  have heval (z : ℂ) : q.eval z=(a^n)⁻¹*(p.eval (a*z)-c) := by
    simp only [q,affineNormalizedPolynomial_eval,hdsub,hd,eval_sub,eval_C,add_zero]
  have hev (z : ℂ) : q.eval z=δ⁻¹ • (p.eval (a*z)-c) := by
    rw [heval,ha,Complex.real_smul,Complex.ofReal_inv]
  have hcrit (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : IsCriticalPoint p (a*ζ) := by
    have h := (affineNormalizedPolynomial_critical (p-C c) a 0 ζ ha₀).mp hζ
    simpa only [IsCriticalPoint,add_zero,derivative_sub,derivative_C,sub_zero] using h
  have hcv (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖≤1 := by
    rw [hev,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),←div_eq_inv_mul]
    exact (div_le_one hδ).mpr (hball _ (hcrit _ hζ))
  have hproj (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : 0≤⟪q.eval ζ,u⟫_ℝ := by
    rw [hev,real_inner_smul_left,inner_sub_left,hw]
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr (hgeom _ (hcrit _ hζ)))
  obtain ⟨gq,hgq0,hgqa,hgqp⟩ := exists_exterior_multiplier_on_unitDisk q hq (by omega) hcv
  have hgq (t : ℂ) (ht : t∈ball 0 1) := (hgqp t ht).1
  obtain ⟨Hq,hHq0,hHq1,hHqa,hHqp⟩ := exists_exterior_jacobian_square_root q (by omega) gq hgq0 hgqa hgq
  have hHq (t : ℂ) (ht : t∈ball 0 1) := (hHqp t ht).1
  let coeff (J : ℂ → ℂ) := iteratedDeriv n J 0 / (n.factorial:ℂ)
  have hlow := hprojection q hq hdq hcq u hu hcv hproj gq Hq hgq0 hgqa hgq hHq0 hHqa hHq
  have he := affine_exterior_nth_coefficient n (by omega) p q hp hd hdq a c ha₀ has heval
    g H gq Hq hg0 hga hg hH0 hHa hH hgq0 hgqa hgq hHq0 hHqa hHq
  let B : ℝ := (1-(n:ℝ)⁻¹)/2
  have he' : coeff H=B • c+δ • coeff Hq := by
    dsimp only [coeff,B]
    rw [he,ha,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  have hnorm := real_inner_le_norm (coeff H) u
  rw [hu,mul_one,he',inner_add_left,real_inner_smul_left,real_inner_smul_left,hw] at hnorm
  change -K≤⟪coeff Hq,u⟫_ℝ at hlow
  change B*‖c‖-K*δ ≤ ‖coeff H‖
  rw [he']
  linarith only [hnorm,mul_le_mul_of_nonneg_left hlow hδ.le]
end EHP
