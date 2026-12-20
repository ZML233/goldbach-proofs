import Conjectures.Erdos.P114.M0280
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem crofton_polynomial_circle_subset (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hcircle : S ⊆ lemniscate p) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount G θ h) = 2 * μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [he, curveIntersectionCount]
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
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover U hU hcover
    apply crofton_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hv hz)
    exact mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hcircle hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  simpa only [heq] using crofton_union_countable G (S ∩ C) hD hgood
theorem crofton_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (lemniscate p) θ h) = 2 * length p := by
  exact crofton_polynomial_circle_subset p hn (lemniscate p)
    (isClosed_lemniscate p).measurableSet (Subset.refl _)
end EHP
