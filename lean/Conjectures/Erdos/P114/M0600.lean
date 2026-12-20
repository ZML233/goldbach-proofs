import Conjectures.Erdos.P114.M0586
import Conjectures.Erdos.P114.M0458
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledPointCount_eq_curve_ae (p : ℂ[X]) (hp : p ≠ 0)
    (S : Set ℂ) (k : ℕ) (θ : ℝ) :
    ∀ᵐ h : ℝ, sampledPointCount p.eval S k θ h =
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h := by
  filter_upwards [ae_source_lines_miss_roots p hp θ] with h hh
  apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
  ext z
  constructor
  · rintro ⟨hz,hn,he,hproj⟩
    exact ⟨⟨hz,he⟩,hproj⟩
  · rintro ⟨⟨hz,he⟩,hproj⟩
    obtain ⟨x,hx⟩ := exists_rotated_line_parameter θ h z hproj
    refine ⟨hz,?_,he,hproj⟩
    simpa only [hx] using hh x
theorem sampling_intersection_area (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [← sampledPointCount_integral p hn k hk S hS]
  apply lintegral_congr
  intro θ
  apply lintegral_congr_ae
  filter_upwards [sampledPointCount_eq_curve_ae p (ne_zero_of_natDegree_gt hn) S k θ]
    with h hh
  exact hh.symm
theorem sampledSine_projectiveArgument (k : ℕ) (hk : 0 < k)
    (z : ℂ) (hz : z.re ≠ 0) (w : ℝ) :
    sampledSine k (w-projectiveArgument z) = sampledSine k (w-z.arg) := by
  have hn : z≠0 := fun he => hz (by rw [he]; rfl)
  have hzero := (projectiveArgument_fiber z hn (projectiveArgument z)
    (projectiveArgument_mem z)).mp ⟨hz,rfl⟩
  have hs : Real.sin (-projectiveArgument z+z.arg)=0 := by
    have he := imaginary_rotated_product z (-projectiveArgument z)
    have hh : ‖z‖*Real.sin (-projectiveArgument z+z.arg)=0 := by
      rw [← he]
      simpa only [Complex.ofReal_neg] using hzero
    exact (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hn)
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hs
  rw [show w-projectiveArgument z=(w-z.arg)+(j : ℝ)*Real.pi by linarith]
  exact ((sampledSine_periodic k hk).int_mul j) (w-z.arg)
theorem sampling_intersection_area_arg (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-(p.eval z).arg+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [sampling_intersection_area p hn k hk S hS]
  apply lintegral_congr_ae
  have ha : ∀ᵐ z : ℂ, (p.eval z).re≠0 := by
    exact compl_mem_ae_iff.mpr (polynomial_inverse_imaginary_line_volume_zero p hn)
  filter_upwards [ha.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
  apply congrArg ENNReal.ofReal
  apply congrArg (fun t : ℝ => ‖p.derivative.eval z/p.eval z‖ * t)
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
  exact sampledSine_projectiveArgument k hk (p.eval z) hz _
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledSine_target_phase (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : z≠0)
    (a w : ℝ) (ha : (Complex.exp (-(a : ℂ)*Complex.I)*z).im=0) :
    sampledSine k (w-a) = sampledSine k (w-z.arg) := by
  have he := imaginary_rotated_product z (-a)
  have hh : ‖z‖*Real.sin (-a+z.arg)=0 := by
    rw [← he]
    simpa only [Complex.ofReal_neg] using ha
  have hs := (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hz)
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hs
  rw [show w-a=(w-z.arg)+(j : ℝ)*Real.pi by linarith]
  exact ((sampledSine_periodic k hk).int_mul j) (w-z.arg)
theorem sampledSine_exp_mul_arg (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : z≠0)
    (t w : ℝ) :
    sampledSine k (w-(Complex.exp ((t : ℂ)*Complex.I)*z).arg) =
      sampledSine k (w-t-z.arg) := by
  have he : Complex.exp (-((t+z.arg : ℝ) : ℂ)*Complex.I)*
      (Complex.exp ((t : ℂ)*Complex.I)*z)=(‖z‖ : ℂ) := by
    rw [← mul_assoc,← Complex.exp_add]
    rw [show -((t+z.arg : ℝ) : ℂ)*Complex.I+(t : ℂ)*Complex.I =
      -(z.arg : ℂ)*Complex.I by push_cast; ring]
    calc
      _ = Complex.exp (-(z.arg : ℂ)*Complex.I)*
          ((‖z‖ : ℂ)*Complex.exp ((z.arg : ℂ)*Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ)*(Complex.exp (-(z.arg : ℂ)*Complex.I)*
          Complex.exp ((z.arg : ℂ)*Complex.I)) := by ring
      _ = _ := by rw [← Complex.exp_add]; simp
  have hm := sampledSine_target_phase k hk (Complex.exp ((t : ℂ)*Complex.I)*z)
    (mul_ne_zero (Complex.exp_ne_zero _) hz) (t+z.arg) w (by rw [he]; rfl)
  convert hm.symm using 1; congr 1; ring
theorem sampling_intersection_area_phase (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (ψ : ℝ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  let c : ℂ := Complex.exp (((Real.pi/2-ψ : ℝ) : ℂ)*Complex.I)
  have hc : c≠0 := Complex.exp_ne_zero _
  let Q : ℂ[X] := C c*p
  have hQn : Q.natDegree=p.natDegree := natDegree_C_mul hc
  have hQeval (z : ℂ) : Q.eval z=c*p.eval z := by simp [Q]
  have hQratio (z : ℂ) : Q.derivative.eval z/Q.eval z = p.derivative.eval z/p.eval z := by
    simp only [Q,derivative_C_mul,eval_mul,eval_C]
    exact mul_div_mul_left _ _ hc
  have hphase (θ : ℝ) (z : ℂ) :
      Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*Q.eval z =
      Complex.exp (-((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z := by
    rw [hQeval,← mul_assoc]
    dsimp [c]
    rw [← Complex.exp_add]
    apply congrArg (fun t : ℂ => Complex.exp t * p.eval z)
    push_cast
    ring
  have ha := sampling_intersection_area_arg Q (by simpa [hQn] using hn) k hk S hS
  simp_rw [hphase,hQratio] at ha
  rw [ha]
  have hzero : volume {z : ℂ | p.eval z=0}=0 :=
    (Polynomial.finite_setOfPred_isRoot (ne_zero_of_natDegree_gt hn)).measure_zero volume
  have hz : ∀ᵐ z : ℂ, p.eval z≠0 := compl_mem_ae_iff.mpr hzero
  apply lintegral_congr_ae
  filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
  rw [hQeval]
  apply congrArg ENNReal.ofReal
  apply congrArg (fun t : ℝ => ‖p.derivative.eval z/p.eval z‖ * t)
  have he := sampledSine_exp_mul_arg k hk (p.eval z) hz (Real.pi/2-ψ)
    (Real.pi/2+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)
  rw [sub_add_eq_add_sub]
  unfold c
  rw [he]
  apply congrArg (sampledSine k)
  ring
end EHP
end
end
