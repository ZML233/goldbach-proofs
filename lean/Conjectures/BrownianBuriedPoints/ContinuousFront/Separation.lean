import Conjectures.BrownianBuriedPoints.ContinuousFront.Distribution
import Conjectures.BrownianBuriedPoints.FrozenTargets.BuriedNoSep

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets.PeanoMenger, FrozenTargets.BuriedNoSep
and Excursions.BrownianBase (Apache-2.0).
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section
variable {f : Ω} {t b : ℝ} {p : ℂ} {A B U V : Set ℂ} {D : Finset ℂ}

lemma no_reach_sep (ht : 0 ≤ t) (hp : p ∉ reach (T f t) (bank b)) :
    p.re < b ∧ ∃ r > 0, ∃ D : Finset ℂ, FinSepSet (T f t) (bank b) (closedBall p r) D := by
  have hnb : p ∉ bank b := fun h => hp (Or.inl h)
  refine ⟨lt_of_not_ge hnb, ?_⟩
  have hna : ¬ ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc (T f t) (bank b) (closedBall p r) n :=
    fun h => hp (Or.inr h)
  push Not at hna
  obtain ⟨r,hr,n,hn⟩ := hna
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((closed_bank b).isOpen_compl.mem_nhds hnb)
  have hd : Disjoint (bank b) (closedBall p (min s r)) :=
    disjoint_right.mpr fun _ hz => hsub (closedBall_subset_closedBall (min_le_left _ _) hz)
  obtain ⟨D,_,hD⟩ := (peano_menger_closed (continuous_X f) ht (closed_bank b)
    isClosed_closedBall hd n).mp (fun h => hn
      (arcs_mono Subset.rfl (closedBall_subset_closedBall (min_le_right _ _)) h))
  exact ⟨_, lt_min hs hr, D, hD⟩

/-- A finite separator survives a short continuation unless the tip lies on
the target or is approached by trace points on its side. -/
lemma side_touch (hB : IsClosed B) (hxb : X f t ∉ B)
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hcov : T f t \ (D : Set ℂ) ⊆ U ∪ V)
    (ha : A ∩ (T f t \ (D : Set ℂ)) ⊆ U)
    (hb : B ∩ (T f t \ (D : Set ℂ)) ⊆ V)
    (hno : ∀ u > t, ¬ FinSepSet (T f u) A B D) :
    X f t ∈ closure (T f t ∩ V) := by
  by_contra hx
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hB.union isClosed_closure).isOpen_compl.mem_nhds (show X f t ∉ B ∪ closure (T f t ∩ V)
      from fun h => h.elim hxb hx))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuous_iff.mp (continuous_X f) t r hr
  let u := t + δ / 2
  have htu : t < u := by dsimp [u]; linarith
  have hor {z : ℂ} (hz : z ∈ T f u) : z ∈ T f t ∨ z ∈ ball (X f t) r := by
    obtain ⟨s,⟨h0,hs⟩,rfl⟩ := hz
    rcases le_or_gt s t with h | h
    · exact .inl ⟨s,⟨h0,h⟩,rfl⟩
    · right
      apply hδ'
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
      dsimp [u] at hs
      linarith
  have keep {z : ℂ} (hz : z ∈ T f t) (hv : z ∈ V) : z ∈ V \ closedBall (X f t) r :=
    ⟨hv, fun h => hsub h (.inr (subset_closure ⟨hz,hv⟩))⟩
  apply hno u htu
  refine ⟨U ∪ ball (X f t) r, V \ closedBall (X f t) r, hU.union isOpen_ball,
    hV.sdiff isClosed_closedBall, disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · rintro z (hu | hu) hv
    · exact disjoint_left.mp hd hu hv.1
    exact hv.2 (ball_subset_closedBall hu)
  · rintro z ⟨hz,hf⟩
    rcases hor hz with ho | hn
    · exact (hcov ⟨ho,hf⟩).imp Or.inl (keep ho)
    exact .inl (.inr hn)
  · rintro z ⟨hza,hz,hf⟩
    exact (hor hz).imp_left (fun ho => ha ⟨hza,ho,hf⟩)
  · rintro z ⟨hzb,hz,hf⟩
    have ho := (hor hz).resolve_right (fun hn => hsub (ball_subset_closedBall hn) (.inl hzb))
    exact keep ho (hb ⟨hzb,ho,hf⟩)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
