import Conjectures.Erdos.P114.M0284
import Conjectures.Erdos.P114.M0286
import Conjectures.Erdos.P114.M0298
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem circle_projection_measurability (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hcircle : S ⊆ lemniscate p) :
    (∀ θ : ℝ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∀ θ : ℝ, AEMeasurable (curveIntersectionCount G θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount G θ h) := by
    rcases G.eq_empty_or_nonempty with he | hne
    · have hc : curveIntersectionCount G = (fun (_θ _h : ℝ) => (0 : ℝ≥0∞)) := by
        funext θ h
        simp [he, curveIntersectionCount]
      rw [hc]
      simp only [lintegral_zero]
      exact ⟨fun _ => aemeasurable_const, measurable_const⟩
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        U ∩ lemniscate p ⊆ A.trace := by
      apply exists_regular_inverse_circle_arc p z.1 (hcircle z.2.1)
      intro hz
      exact z.2.2 ⟨z.1, hz, rfl⟩
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    have hcover' : G ⊆ ⋃ j, (A (v j)).trace := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hv hz)
      exact mem_iUnion.mpr ⟨j, hsub (v j) ⟨hj, hcircle hz.1⟩⟩
    exact ⟨projection_count_measurable_of_analytic_cover G hG _ hcover',
      (projection_properties_of_countable_analytic_cover G hG _ hcover').1⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hae (θ : ℝ) : curveIntersectionCount S θ =ᵐ[volume] curveIntersectionCount G θ := by
    simpa only [heq] using projection_count_ae_union_countable G (S ∩ C) hD θ
  have hproj (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount G θ h := lintegral_congr_ae (hae θ)
  exact ⟨fun θ => (hgood.1 θ).congr (hae θ).symm,
    by simpa only [funext hproj] using hgood.2⟩
end EHP
