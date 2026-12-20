import Conjectures.BrownianBuriedPoints.Clock.Basic
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Colors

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

abbrev Route := ℚ × ℚ

def walk (e : Route) (u : ℝ) : ℝ := max 0 (min 1 ((e.1:ℝ)+e.2*u))

lemma walk_cont (e : Route) : Continuous (walk e) := by unfold walk; fun_prop

lemma walk_mem (e : Route) (u : ℝ) : walk e u ∈ I_unit :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

def stops (f : Ω) (C : Set ℂ) (e : Route) :=
  insert (1:ℝ) {u | 0 ≤ u ∧ X f (walk e u) ∈ C}

def label (f : Ω) (C : Set ℂ) (e : Route) :=
  X f (walk e (sInf (stops f C e)))

variable {C S U V : Set ℂ} {D : Finset ℂ} {x y z : ℂ} {e : Route}
  {u v r : ℝ} {f : Ω}

lemma first_label (hc : IsClosed C) (hu : u ∈ I_unit) (h : X f (walk e u) ∈ C) :
    ∃ v ∈ Icc 0 u, label f C e = X f (walk e v) ∧ X f (walk e v) ∈ C ∧
      ∀ w ∈ Ico 0 v, X f (walk e w) ∉ C := by
  let A := stops f C e
  have ha : IsClosed A := by
    rw [show A = {1} ∪ {s | 0 ≤ s ∧ X f (walk e s) ∈ C} from singleton_union.symm]
    exact isClosed_singleton.union (isClosed_Ici.inter
      (hc.preimage ((continuous_X _).comp (walk_cont _))))
  have hb : 0 ∈ lowerBounds A :=
    fun _ ht => ht.elim (fun h' => zero_le_one.trans_eq h'.symm) (fun h' => h'.1)
  have hm : u ∈ A := .inr ⟨hu.1,h⟩
  have hl := csInf_le ⟨0,hb⟩ hm
  refine ⟨sInf A,⟨le_csInf ⟨u,hm⟩ hb,hl⟩,rfl,?_,?_⟩
  · rcases ha.csInf_mem ⟨u,hm⟩ ⟨0,hb⟩ with he | h'
    · rw [le_antisymm hl (hu.2.trans_eq he.symm)]; exact h
    exact h'.2
  intro s hs hs'
  exact hs.2.not_ge (csInf_le ⟨0,hb⟩ (show s ∈ A from .inr ⟨hs.1,hs'⟩))

lemma as_reach (h : z ∈ RClass S x) (hr : 0 < r) :
    z ∈ reach S (ball x r) := by
  rcases h.2.2 with e|h'
  · exact .inl (e ▸ mem_ball_self hr)
  right
  intro ε hε n
  exact arc_expand (h' _ (lt_min hr hε) n) Subset.rfl
    (ball_subset_ball (min_le_left _ _))
    ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall)

lemma on_side (h : Color S (ball y r) V U D) (hy : z ∈ RClass S y)
    (hne : y ≠ z) (hr : 0 < r) : z ∈ closure (S ∩ V) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨g,hg,hs,h₀,h₁⟩ := avoid_cut D (arc_expand
    (hy.2.2.resolve_left hne _ (lt_min hr hδ) _) Subset.rfl
    (ball_subset_ball (min_le_left _ _)) (ball_subset_ball (min_le_right _ _)))
  have hm := mem_image_of_mem g one_mem_I_unit
  exact ⟨_,⟨(hs hm).1,h.avoid hg hs h₀ hm⟩,by rw [dist_comm]; exact mem_ball.mp h₁⟩

lemma sides {A B : Set ℂ} (h : FinSepSet S A B D) (x : ℂ) :
    ∃ E : Finset ℂ, x ∈ E ∧ ∃ U V : Set ℂ,
      Color S A U V E ∧ Color S B V U E := by
  classical
  obtain ⟨U,V,hu,hv,hd,hc,ha,hb⟩ := h
  let E := insert x D
  have hs : S \ (E : Set ℂ) ⊆ S \ (D : Set ℂ) :=
    fun _ h => ⟨h.1,fun hm => h.2 (Finset.mem_insert_of_mem hm)⟩
  have hcov : S \ (E : Set ℂ) ⊆ (U \ (E : Set ℂ)) ∪ (V \ (E : Set ℂ)) := by
    intro z hz
    exact (hc (hs hz)).imp (fun h => ⟨h,hz.2⟩) (fun h => ⟨h,hz.2⟩)
  have ho := hu.sdiff E.finite_toSet.isClosed
  have ho' := hv.sdiff E.finite_toSet.isClosed
  have hd' : Disjoint (U \ (E : Set ℂ)) (V \ (E : Set ℂ)) :=
    hd.mono sdiff_subset sdiff_subset
  exact ⟨E,Finset.mem_insert_self _ _,_,_,
    ⟨ho,ho',hd',hcov,fun _ hz => ⟨ha ⟨hz.1,hs hz.2⟩,hz.2.2⟩,
      disjoint_left.mpr fun _ hz => hz.2⟩,
    ⟨ho',ho,hd'.symm,fun _ hz => (hcov hz).symm,
      fun _ hz => ⟨hb ⟨hz.1,hs hz.2⟩,hz.2.2⟩,disjoint_left.mpr fun _ hz => hz.2⟩⟩


end
end Conjectures.BrownianBuriedPoints.ClockAux
