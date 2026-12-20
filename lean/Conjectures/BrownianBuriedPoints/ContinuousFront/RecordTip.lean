import Conjectures.BrownianBuriedPoints.ContinuousFront.Right

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {f : Ω} {a b t u : ℝ}

lemma passage.reached (h : passage f b a t) : X f t ∈ reach (T f t) (bank b) := by
  refine (closed_reach _ (closed_bank b)).closure_subset ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := Metric.continuous_iff.mp (continuous_X f) t ε hε
  obtain ⟨s,hs₀,hst⟩ := exists_between (max_lt h.1 (show t-δ < t by linarith))
  obtain ⟨hs₀,hs'⟩ := max_lt_iff.mp hs₀
  obtain ⟨c,hc,hc'⟩ := exists_between (h.2.2.1 s hst)
  have hcb := hc'.trans_le (front_le_bank f b s)
  have ht : t ∈ timesR c b f := ⟨h.1.le,active_of_front_lt h.1.le hcb (h.value.trans_lt hc)⟩
  let w := sInf (timesR c b f)
  have hz : w ∈ timesZ c b f := inf_in_Z hcb ⟨t,ht⟩
  have hw : w ≤ t := csInf_le ⟨0,fun _ h' => h'.1⟩ ht
  have hl : s ≤ w := by
    refine le_csInf ⟨_,ht⟩ (fun v hv => ?_)
    by_contra! hvs
    exact hc'.not_ge ((decreasing f b hvs.le).trans (le_of_active hv.1 hcb hv.2))
  refine ⟨X f w,increasing (image_mono (Icc_subset_Icc_right hw)) hz.2.2,?_⟩
  rw [dist_comm]
  exact hs w (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)

/-- During the isolated excursion, the old trace and the new trace meet
only at the cut. A tip strictly left of the cut cannot then be reachable. -/
lemma cut_excludes {A : Set ℂ} {x : ℂ} {q t : ℝ}
    (ht : q ≤ t) (hx : X f t ∉ T f q)
    (ha : ∀ u ∈ Icc q t, X f u ∉ A)
    (hc : ∀ u ∈ Icc q t, X f u ∈ T f q → X f u = x) :
    X f t ∉ reach (T f t) A := by
  classical
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((compact_trace f q).isClosed.isOpen_compl.mem_nhds hx)
  rintro (hm|hm)
  · exact ha t ⟨ht,le_rfl⟩ hm
  obtain ⟨g,hg,hg',hg₀,hg₁⟩ := avoid_cut {x} (hm r hr _)
  let D := X f '' Icc q t
  have hd : IsClosed D := (isCompact_Icc.image (continuous_X f)).isClosed
  have hcov : g '' I_unit ⊆ T f q ∪ D := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := (hg' hz).1
    rcases le_total s q with h|h
    · exact .inl ⟨s,⟨hs.1,h⟩,rfl⟩
    exact .inr ⟨s,⟨h,hs.2⟩,rfl⟩
  have h₀ := mem_image_of_mem g zero_mem_I_unit
  have h₁ := mem_image_of_mem g one_mem_I_unit
  have hnot : g 0 ∉ D := by rintro ⟨s,hs,he⟩; exact ha _ hs (he.symm ▸ hg₀)
  obtain ⟨z,hz,hz',s,hs,rfl⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Icc.image g hg) _ _ (compact_trace f q).isClosed hd hcov
      ⟨g 0,h₀,(hcov h₀).resolve_right hnot⟩ ⟨g 1,h₁,(hcov h₁).resolve_left (hsub hg₁)⟩
  exact (hg' hz).2 (Finset.mem_singleton.mpr (hc _ hs hz'))

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
