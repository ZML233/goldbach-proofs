import Conjectures.Erdos.P114.M0474
import Conjectures.Erdos.P114.M0438
import Conjectures.Erdos.P114.M0201
import Conjectures.Erdos.P114.M0649
import Conjectures.Erdos.P114.M0529
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem scaleRoots_eval_inverse_mul (p : ℂ[X]) (r z : ℂ) (hr : r≠0) :
    (p.scaleRoots r).eval z=r^p.natDegree*p.eval (r⁻¹*z) := by
  have h := scaleRoots_eval_mul p (r⁻¹*z) r
  simpa only [← mul_assoc,mul_inv_cancel₀ hr,one_mul] using h
theorem affineRealInverse_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0<r)
    (u : ℂ) (hu : u≠0) :
    affineRealInverse (p.scaleRoots (r:ℂ)) 0 u=
      (fun z : ℂ => (r⁻¹:ℝ)*z) ⁻¹' affineRealInverse p 0 u := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext z
  simp only [affineRealInverse,mem_preimage,affine_real_membership _ _ _ hu,sub_zero]
  rw [scaleRoots_eval_inverse_mul p _ z hrC]
  have he : u⁻¹*((r:ℂ)^p.natDegree*p.eval ((r:ℂ)⁻¹*z))=
      ((r^p.natDegree:ℝ):ℂ)*(u⁻¹*p.eval ((r⁻¹:ℝ)*z)) := by
    push_cast
    ring
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    mul_eq_zero,pow_ne_zero _ hr.ne',false_or]
theorem polynomialAngularCount_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0<r)
    (φ θ h : ℝ) :
    polynomialAngularCount (p.scaleRoots (r:ℂ)) φ θ h=
      polynomialAngularCount p φ θ (r⁻¹*h) := by
  rw [polynomialAngularCount_eq_intersections,
    affineRealInverse_scaleRoots_positive p r hr _ (Complex.exp_ne_zero _),
    curveIntersectionCount_preimage_real_mul _ r⁻¹ (inv_ne_zero hr.ne'),
    polynomialAngularCount_eq_intersections]
theorem sampledLineDeficit_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0<r)
    (k : ℕ) (ψ : ℝ) :
    sampledLineDeficit (p.scaleRoots (r:ℂ)) k ψ=ENNReal.ofReal r*sampledLineDeficit p k ψ := by
  unfold sampledLineDeficit
  simp only [natDegree_scaleRoots,polynomialAngularCount_scaleRoots_positive p r hr]
  have he (θ : ℝ) : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p (ψ-(k:ℝ)*θ) θ (r⁻¹*h))=
      ENNReal.ofReal r*(∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h) := by
    simpa only [inv_inv] using lintegral_comp_positive_mul
      (fun h : ℝ => (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h)
      r⁻¹ (inv_pos.mpr hr)
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring
theorem root_enumeration_scaleRoots (p : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (r : ℂ) (hr : r≠0) :
    (List.ofFn (fun j => r*ξ j) : Multiset ℂ)=(p.scaleRoots r).roots := by
  rw [roots_scaleRoots p (isUnit_iff_ne_zero.mpr hr),← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Function.comp_def]
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem root_energy_le_sampled_unit_of_degree {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hm : 2≤m) (hdeg : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    weightedRootEnergy ξ (fun _ => 1)≤
      sampledLineDeficit p k ψ+ENNReal.ofReal (sampledErrorBound m k) := by
  subst m
  exact root_energy_le_sampled_unit p hp hm hc ξ hξ hunit k hk ψ
theorem weightedRootEnergy_constant (m : ℕ) (a : ℂ) :
    weightedRootEnergy (fun _ : Fin m => a) (fun _ => 1)=0 := by
  have he (z : ℂ) : weightedRootDefect (fun _ : Fin m => a) (fun _ => 1) z=0 := by
    simp [weightedRootDefect,nsmul_eq_mul]
  simp only [weightedRootEnergy,he,ENNReal.ofReal_zero,lintegral_zero,mul_zero]
theorem root_energy_le_sampled_radius (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (R : ℝ) (hR : 0≤R)
    (hbound : ∀ j, ‖ξ j‖≤R) (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    weightedRootEnergy ξ (fun _ => 1)≤
      sampledLineDeficit p k ψ+ENNReal.ofReal (R*sampledErrorBound p.natDegree k) := by
  rcases hR.eq_or_lt with hR | hR
  · have hzero : ξ=fun _ => 0 := by
      funext j
      exact norm_eq_zero.mp (le_antisymm (by simpa only [← hR] using hbound j) (norm_nonneg _))
    rw [hzero,weightedRootEnergy_constant]
    exact zero_le
  · let q := p.scaleRoots ((R⁻¹:ℝ):ℂ)
    let η := fun j : Fin p.natDegree => ((R⁻¹:ℝ):ℂ)*ξ j
    have hs : ((R⁻¹:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne')
    have hq : q.Monic := (monic_scaleRoots_iff _).mpr hp
    have hd : q.natDegree=p.natDegree := natDegree_scaleRoots _ _
    have hη : (List.ofFn η : Multiset ℂ)=q.roots := root_enumeration_scaleRoots p ξ hξ _ hs
    have hηunit : ∀ j, ‖η j‖≤1 := by
      intro j
      dsimp only [η]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hR).le]
      calc
        _ ≤ R⁻¹*R := mul_le_mul_of_nonneg_left (hbound j) (inv_pos.mpr hR).le
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hh := root_energy_le_sampled_unit_of_degree q hq hn hd
      (centered_scaleRoots p hc _) η hη hηunit k hk ψ
    dsimp only [q,η] at hh
    rw [weightedRootEnergy_positive_scale ξ (fun _ => 1) R⁻¹ (inv_pos.mpr hR),
      sampledLineDeficit_scaleRoots_positive p R⁻¹ (inv_pos.mpr hR)] at hh
    have he : ENNReal.ofReal R*ENNReal.ofReal R⁻¹=1 := by
      rw [← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',ENNReal.ofReal_one]
    have hmul : ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*weightedRootEnergy ξ (fun _ => 1))≤
        ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*sampledLineDeficit p k ψ+
          ENNReal.ofReal (sampledErrorBound p.natDegree k)) := by gcongr
    simpa only [mul_add,← mul_assoc,he,one_mul,← ENNReal.ofReal_mul hR.le] using hmul
end EHP
end
end
