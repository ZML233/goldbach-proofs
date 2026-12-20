import Conjectures.Erdos.P114.M0473
noncomputable section
open Polynomial Complex Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem curveIntersectionCount_eq_parameter_count (S : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount S θ h=
      ({x : ℝ | Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I) ∈ S}.encard : ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I)
  have hinj : Function.Injective g := by
    intro x y he
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) he))
  have he : {z : ℂ | z ∈ S ∧ normalProjection θ z=h}=g '' {x : ℝ | g x ∈ S} := by
    ext z
    constructor
    · rintro ⟨hz,hproj⟩
      obtain ⟨x,hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x,by simpa only [g,hx,mem_ofPred_eq] using hz,hx⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [he,hinj.encard_image]
theorem targetDiskLineSlice_zero (p : ℂ[X]) (φ T : ℝ) (z : ℂ) :
    z ∈ targetDiskLineSlice p φ T ↔
      |(Complex.exp (-(φ:ℂ)*Complex.I)*p.eval z).im|+
        max (‖p.eval z‖-T^p.natDegree) 0=0 := by
  simp only [targetDiskLineSlice,mem_ofPred_eq]
  constructor
  · rintro ⟨hn,hi⟩
    rw [hi,abs_zero,max_eq_right (sub_nonpos.mpr hn),add_zero]
  · intro he
    have hmax : 0≤max (‖p.eval z‖-T^p.natDegree) 0 := le_max_right _ _
    have ha : |(Complex.exp (-(φ:ℂ)*Complex.I)*p.eval z).im|=0 :=
      le_antisymm (by linarith) (abs_nonneg _)
    refine ⟨?_,abs_eq_zero.mp ha⟩
    have hm := le_max_left (‖p.eval z‖-T^p.natDegree) 0
    linarith
theorem measurable_targetDiskLineSlice_count (p : ℂ[X]) (T : ℝ) :
    Measurable (fun v : ℝ × (ℝ × ℝ) =>
      curveIntersectionCount (targetDiskLineSlice p v.1 T) v.2.1 v.2.2) := by
  simp_rw [curveIntersectionCount_eq_parameter_count,targetDiskLineSlice_zero]
  apply measurable_zero_count
  fun_prop
theorem measurable_sampled_truncated_count (p : ℂ[X]) (k : ℕ) (ψ T : ℝ) :
    Measurable (fun v : ℝ × ℝ =>
      curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*v.1) T) v.1 v.2) := by
  simpa only [Function.comp_def] using!
    (measurable_targetDiskLineSlice_count p T).comp
      (show Measurable (fun v : ℝ × ℝ => (ψ-(k:ℝ)*v.1,v)) by fun_prop)
theorem measurable_sampled_truncated_projection (p : ℂ[X]) (k : ℕ) (ψ T : ℝ) :
    Measurable (fun θ : ℝ => projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ) :=
  (measurable_sampled_truncated_count p k ψ T).lintegral_prod_right.ennreal_toReal
end EHP
