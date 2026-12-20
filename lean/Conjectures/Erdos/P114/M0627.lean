import Conjectures.Erdos.P114.M0623
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem integral_closedBall_split_radius (f : ℂ → ℝ) (a T : ℝ) (haT : a ≤ T)
    (hi : IntegrableOn f (closedBall 0 T)) :
    (∫ z in closedBall (0:ℂ) T, f z) = (∫ z in closedBall (0:ℂ) a, f z)+
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T, f z := by
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hsub : S ⊆ closedBall 0 T := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.2.le
  have hdis : Disjoint (closedBall (0:ℂ) a) S := by
    apply Set.disjoint_left.mpr
    intro z hz hzs
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp hz)) hzs.1
  have he : closedBall (0:ℂ) T =ᵐ[volume] closedBall (0:ℂ) a ∪ S := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0:ℂ) T)] with z hz
    have hn : ‖z‖≠T := by
      intro h
      exact hz (mem_sphere_zero_iff_norm.mpr h)
    simp only [mem_closedBall_zero_iff,mem_union,S,mem_preimage,mem_Ioo]
    constructor
    · intro h
      by_cases hza : ‖z‖ ≤ a
      · exact Or.inl hza
      · exact Or.inr ⟨lt_of_not_ge hza,lt_of_le_of_ne h hn⟩
    · rintro (h | h)
      · exact h.trans haT
      · exact h.2.le
  rw [setIntegral_congr_set he,setIntegral_union hdis hS
    (hi.mono_set (closedBall_subset_closedBall haT)) (hi.mono_set hsub)]
theorem sampled_disk_error_bound_of_interior (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ T Z : ℝ) (hT : 2 ≤ T)
    (hint : (1/2:ℝ)*(∫ z in closedBall (0:ℂ) 2, ‖p.derivative.eval z/p.eval z‖ *
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      2*Real.pi*(p.natDegree:ℝ)*
        (1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi)-Z) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      2*Real.pi*(p.natDegree:ℝ)*
        (1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi+
        4*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
          ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))/
          (2*((p.natDegree+k:ℕ):ℝ)-1)*(95/117:ℝ)^(p.natDegree+k)) - Z := by
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
    (sampledSine k (ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)
  have hi := sampled_interior_integrable p hp.ne_zero k hk ψ T (by linarith)
  have he := integral_closedBall_split_radius f 2 T hT hi
  have hext := sampled_exterior_annulus_error p hp hn ξ hξ hunit k hk ψ T hT
  have hneg : (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
    (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) = -f := by
    funext z
    simp only [f,Pi.neg_apply]
    ring
  rw [hneg] at hext
  change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T, -f z)| ≤ _ at hext
  rw [integral_neg,mul_neg,abs_neg] at hext
  have hbound := add_le_add hint ((le_abs_self _).trans hext)
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, f z) ≤ _
  rw [he,mul_add]
  convert hbound using 1; ring
theorem sampled_disk_error_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ T : ℝ) (hT : 2 ≤ T) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      2*Real.pi*(p.natDegree:ℝ)*
        (1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi+
        4*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
          ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))/
          (2*((p.natDegree+k:ℕ):ℝ)-1)*(95/117:ℝ)^(p.natDegree+k)) := by
  have hint := sampled_interior_error_bound p hp.ne_zero k hk ψ 1 (by norm_num)
  simp only [mul_one] at hint
  simpa only [sub_zero] using sampled_disk_error_bound_of_interior p hp hn ξ hξ hunit k hk ψ T 0 hT
    (by simpa only [sub_zero] using hint)
end EHP
