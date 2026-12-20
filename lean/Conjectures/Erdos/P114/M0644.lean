import Conjectures.Erdos.P114.M0382
import Conjectures.Erdos.P114.M0120
import Conjectures.Erdos.P114.M0467
import Conjectures.Erdos.P114.M0630
import Conjectures.Erdos.P114.M0639
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
open Polynomial Complex Metric Set
open scoped Topology
namespace EHP
theorem disk_exterior_coefficient_lower (n : ℕ) (hn : 2≤n) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (c : ℂ) (δ : ℝ) (hδ : 0<δ) (hs : δ≤1)
    (hball : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ-c‖≤δ)
    (K : ℝ) (hK : 0≤K) (hupper : mobiusUniversalBound n/(2*Real.pi)-1≤K^2)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    (1-(n:ℝ)⁻¹)/2*‖c‖-K*δ≤‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ := by
  have hn₀ : 0<n := by omega
  have hnp : 0<p.natDegree := by omega
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (δ:ℂ) hn₀
  have han : ‖a‖^n=δ := by rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have ha₀ : a≠0 := by
    intro h
    rw [h,norm_zero,zero_pow hn₀.ne'] at han
    exact hδ.ne' han.symm
  have has := (pow_le_one_iff_of_nonneg (norm_nonneg a) hn₀.ne').mp (han.le.trans hs)
  let q := affineNormalizedPolynomial (p-C c) a 0
  have hsub : (p-C c).Monic := hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hnp))
  have hdsub : (p-C c).natDegree=p.natDegree := natDegree_sub_C
  have hdq : q.natDegree=n := (affineNormalizedPolynomial_natDegree _ a 0 ha₀).trans (hdsub.trans hd)
  have hq : q.Monic := affineNormalizedPolynomial_monic _ hsub a 0 ha₀
  have heval (z : ℂ) : q.eval z=(a^n)⁻¹*(p.eval (a*z)-c) := by
    simp only [q,affineNormalizedPolynomial_eval,hdsub,hd,eval_sub,eval_C,add_zero]
  have hcvq (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖≤1 := by
    have hζ' := (affineNormalizedPolynomial_critical (p-C c) a 0 ζ ha₀).mp hζ
    have hcr : IsCriticalPoint p (a*ζ) := by
      simpa only [IsCriticalPoint,add_zero,derivative_sub,derivative_C,sub_zero] using hζ'
    rw [heval,norm_mul,norm_inv,norm_pow,han,←div_eq_inv_mul]
    exact (div_le_one hδ).mpr (hball _ hcr)
  obtain ⟨gq,hgq0,hgqa,hgqp⟩ := exists_exterior_multiplier_on_unitDisk q hq (by omega) hcvq
  have hgq (t : ℂ) (ht : t∈ball 0 1) := (hgqp t ht).1
  obtain ⟨Hq,hHq0,hHq1,hHqa,hHqp⟩ := exists_exterior_jacobian_square_root q (by omega) gq hgq0 hgqa hgq
  have hHq (t : ℂ) (ht : t∈ball 0 1) := (hHqp t ht).1
  let v (j : ℕ) (f : ℂ → ℂ) := iteratedDeriv j f 0/(j.factorial:ℂ)
  let b : ℝ := (1-(n:ℝ)⁻¹)/2
  have hb : 0≤b := by
    have h1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    dsimp [b]
    have hi := (inv_le_one₀ (lt_of_lt_of_le zero_lt_one h1)).mpr h1
    linarith
  have hshift := affine_exterior_nth_coefficient n hn₀ p q hp hd hdq a c ha₀ has heval g H gq Hq
    hg0 hga hg hH0 hHa hH hgq0 hgqa hgq hHq0 hHqa hHq
  have hbC : (b:ℂ)=(1-(n:ℂ)⁻¹)/2 := by dsimp [b]; push_cast; rfl
  change v n H=((1-(n:ℂ)⁻¹)/2)*c+a^n*v n Hq at hshift
  rw [←hbC] at hshift
  obtain ⟨hall,henergy⟩ := exterior_coefficient_square_sum_bound q hq (by omega)
    hcvq gq Hq hgq0 hgqa hgq hHq0 hHq1 hHqa hHq
  have htail : Summable (fun j => ‖v (j+2) Hq‖^2) := (summable_nat_add_iff 2).mpr hall
  have he := (htail.le_tsum (n-2) (fun j _ => sq_nonneg ‖v (j+2) Hq‖)).trans henergy
  rw [Nat.sub_add_cancel hn,hdq] at he
  have hv : ‖v n Hq‖≤K :=
    (sq_le_sq₀ (norm_nonneg _) hK).mp (he.trans hupper)
  have hnorm := norm_sub_le (v n H) (a^n*v n Hq)
  rw [show v n H-a^n*v n Hq=(b:ℂ)*c by rw [hshift]; ring,
    norm_mul (b:ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,norm_mul,norm_pow,han] at hnorm
  change b*‖c‖-K*δ≤‖v n H‖
  linarith only [hnorm,mul_le_mul_of_nonneg_left hv hδ.le]
theorem disk_first_exterior_energy_of_bound (n : ℕ) (hn : 2≤n) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (c : ℂ) (δ : ℝ) (hδ : 0<δ) (hs : δ≤1)
    (hball : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ-c‖≤δ) :
    ∀ (K : ℝ), 0≤K → mobiusUniversalBound n/(2*Real.pi)-1≤K^2 →
    ∃ y : ℝ, 0≤y ∧ (1-(n:ℝ)⁻¹)/2*‖c‖-K*δ≤y ∧
      2*Real.pi*((1-(n:ℝ)⁻¹)/2)^2*y^2 ≤
        sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1 := by
  intro K hK hupper
  have hnp : 0<p.natDegree := by omega
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp hnp hunit
  have hg (t : ℂ) (ht : t∈ball 0 1) := (hgp t ht).1
  obtain ⟨H,hH0,_,hHa,hHp⟩ := exists_exterior_jacobian_square_root p hnp g hg0 hga hg
  have hH (t : ℂ) (ht : t∈ball 0 1) := (hHp t ht).1
  refine ⟨_,norm_nonneg _,disk_exterior_coefficient_lower n hn p hp hd c δ hδ hs hball
    K hK hupper g H hg0 hga hg hH0 hHa hH,?_⟩
  simpa only [hd] using first_exterior_coefficient_energy p hp (by omega) hunit
    g H hg0 hga hg hH0 hHa hH
theorem disk_first_exterior_energy (n : ℕ) (hn : 2≤n) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (c : ℂ) (δ : ℝ) (hδ : 0<δ) (hs : δ≤1)
    (hball : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ-c‖≤δ) :
    ∃ y : ℝ, 0≤y ∧ (1-(n:ℝ)⁻¹)/2*‖c‖-Real.sqrt ((n:ℝ)/3)*δ≤y ∧
      2*Real.pi*((1-(n:ℝ)⁻¹)/2)^2*y^2 ≤
        sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1 := by
  apply disk_first_exterior_energy_of_bound n hn p hp hd hunit c δ hδ hs hball
    (Real.sqrt ((n:ℝ)/3)) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact (mobius_energy_bounds n hn).2.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) Real.pi_gt_three.le)
end EHP
