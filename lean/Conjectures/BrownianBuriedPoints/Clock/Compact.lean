import Conjectures.BrownianBuriedPoints.Clock.Basic

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {S A W : Set ℂ} {x y z : ℂ} {f : Ω} {r : ℝ}

lemma all_finite {ι : Type*} {I : Finset ι} {B : ι → Set ℂ}
    (h : connectedAll S A (⋃ i ∈ I, B i)) : ∃ i ∈ I, connectedAll S A (B i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg,_⟩ := h 1
    simpa using (hg 0).2.2.2.2
  | @insert a I _ ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases all_split h with h|h
    · exact ⟨a,Finset.mem_insert_self _ _,h⟩
    obtain ⟨b,hb,hb'⟩ := ih h
    exact ⟨b,Finset.mem_insert_of_mem hb,hb'⟩

def comes (S : Set ℂ) (x : ℂ) (W : Set ℂ) :=
  ∀ r : ℝ, 0 < r → connectedAll S (ball x r) (thickening r W)

lemma comes_hit (hs : IsClosed S) (hk : IsCompact W) (hc : comes S x W) :
    (RClass S x ∩ W).Nonempty := by
  classical
  have hx : x ∈ S := by
    apply hs.closure_subset
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨g,hg,_⟩ := hc _ hr 1
    exact ⟨_,(hg 0).2.2.1 zero_mem_I_unit,by
      rw [dist_comm]; exact (hg 0).2.2.2.1⟩
  by_contra hn
  have he (z : W) : ∃ r : ℝ, 0 < r ∧ ¬connectedAll S (ball x r) (ball z.val r) := by
    by_contra! hh
    apply hn
    refine ⟨_,⟨hx,hs.closure_subset ?_,.inr hh⟩,z.property⟩
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨g,hg,_⟩ := hh _ hr 1
    exact ⟨_,(hg 0).2.2.1 one_mem_I_unit,by
      rw [dist_comm]; exact (hg 0).2.2.2.2⟩
  choose d hd hd' using he
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover (fun z : W => ball z.val (d z))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hd _)⟩)
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open
    (isOpen_biUnion fun _ _ => isOpen_ball) hI
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ (I : Set W), r < d z := by
    rw [eventually_all_finite I.finite_toSet]
    exact fun z _ => (eventually_lt_nhds (hd z)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hlt,hr'⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and ht)).exists
  have hconn : connectedAll S (ball x r) (⋃ z ∈ I, ball z.val (d z)) :=
    fun n => arcs_mono Subset.rfl ((thickening_mono hlt.le _).trans hsub) (hc r hr n)
  obtain ⟨z,hz,hz'⟩ := all_finite hconn
  exact hd' z (fun n => arc_expand (hz' n) Subset.rfl
    (ball_subset_ball (hr' z hz).le) Subset.rfl)

lemma of_related (h : y ∈ RClass S x) (hne : x ≠ y) (hy : y ∈ W) :
    comes S x W := fun r hr n =>
  arcs_mono Subset.rfl (ball_subset_thickening hy r) (h.2.2.resolve_left hne r hr n)

end
end Conjectures.BrownianBuriedPoints.ClockAux
