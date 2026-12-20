import Conjectures.Erdos.P114.M0244
import Conjectures.Erdos.P114.M0262
noncomputable section
open Polynomial Complex MeasureTheory Set
open scoped Topology ENNReal
namespace EHP
theorem inverse_mobius_real_Ici_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ici R))) =
      ∫⁻ r in Ici R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ)) := by
  let S : ℕ → Set ℝ := fun k => Icc R (R+(k : ℝ))
  have hm : Monotone S := by
    intro j k hjk
    have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact Icc_subset_Icc le_rfl (by linarith)
  have hcover : (⋃ k, S k) = Ici R := by
    apply iUnion_Icc_eq_Ici_self_iff.mpr
    intro r hr
    obtain ⟨k, hk⟩ := exists_nat_ge (r-R)
    exact ⟨k, by linarith⟩
  let T : ℕ → Set ℂ := fun k =>
    p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' S k))
  have hTm : Monotone T := fun j k hjk => preimage_mono (image_mono (image_mono (hm hjk)))
  have hTcover : (⋃ k, T k) =
      p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ici R)) := by
    simp only [T, ← preimage_iUnion, ← image_iUnion, hcover]
  have hh := setLIntegral_iUnion_of_directed (μ := volume)
    (fun r : ℝ => ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
      inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ))) hm.directed_le
  rw [hcover] at hh
  calc
    _ = ⨆ k, μH[1] (T k) := by rw [← hTcover]; exact hTm.measure_iUnion
    _ = ⨆ k, ∫⁻ r in S k, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ)) := by
      apply iSup_congr
      intro k
      exact inverse_mobius_real_interval_length p hn ((τ : ℂ)*I) R (R+(k : ℝ))
        (fun r _ => imaginary_mobius_real_no_pole τ r)
    _ = _ := hh.symm
theorem inverse_mobius_real_Ioi_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) =
      ∫⁻ r in Ioi R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hset : Ici R = {R} ∪ Ioi R := by
    ext r
    simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi, le_iff_eq_or_lt]
    tauto
  have hnull : μH[1] (p.eval ⁻¹' {mobius ((τ : ℂ)*I) (R : ℂ)}) = 0 :=
    (fiber_finite p hn _).measure_zero _
  have he := inverse_mobius_real_Ici_length p hn τ R
  rw [hset, image_union, image_union, image_singleton, image_singleton, preimage_union] at he
  have hmeasure : μH[1] ((p.eval ⁻¹' {mobius ((τ : ℂ)*I) (R : ℂ)}) ∪
      (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R)))) =
      μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) := by
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hnull, zero_add])
    · exact measure_mono subset_union_right
  rw [hmeasure] at he
  rw [← hset] at he
  exact he.trans (setLIntegral_congr (Ioi_ae_eq_Ici (μ := volume) (a := R)).symm)
theorem inverse_mobius_ray_radial_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) :
    μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) =
    ∫⁻ ρ in Ioo (curvedRayStart τ R) (1/τ),
      ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*inverseSpeed p (curvedTargetArm τ ρ) := by
  rw [inverse_mobius_real_Ioi_length p hn τ R]
  exact lintegral_mobius_ray_radial τ R hτ hR (inverseSpeed p)
end EHP
