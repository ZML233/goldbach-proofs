import Conjectures.BrownianBuriedPoints.FiniteContact.Similarity
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Constructions.Polish.Basic


/-
SPDX-License-Identifier: Apache-2.0
Analytic measurability argument adapted from the MarkedClosure scratch proof.
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open TopologicalSpace
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]

lemma cover_le {s t : Set Z} (ht : MeasurableSet t) (h : s ≤ᵐ[μ] t) :
    toMeasurable μ s ≤ᵐ[μ] t := by
  rw [ae_subset, Set.sdiff_eq, Measure.measure_toMeasurable_inter_of_sfinite ht.compl]
  exact ae_subset.mp h

open PiNat

abbrev Stream := ℕ → ℕ

variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [OpensMeasurableSpace Z]
  [T2Space Z] (μ : Measure Z) [IsFiniteMeasure μ]

/-- For any countably branching tree of sets whose children cover their parent,
almost every point of the measurable hull of the root lifts to a branch of hulls.
For the image of Baire space the branch determines an actual preimage. -/
lemma ae_range {f : Stream → Z} (hf : Continuous f) :
    toMeasurable μ (range f) ≤ᵐ[μ] range f := by
  classical
  let E (U : Set Stream) := toMeasurable μ (f '' U)
  let d := denseSeq Stream
  have step (n : ℕ) (x : Stream) :
      ∀ᵐ z ∂μ, z ∈ E (cylinder x n) → z ∈ closure (f '' cylinder x n) ∧
        ∃ y : Stream, y ∈ cylinder x n ∧ z ∈ E (cylinder y (n+1)) := by
    have hc : E (cylinder x n) ≤ᵐ[μ] closure (f '' cylinder x n) :=
      cover_le μ isClosed_closure.measurableSet
        (Filter.Eventually.of_forall fun _ h => subset_closure h)
    have he : E (cylinder x n) ≤ᵐ[μ] ⋃ k : ℕ,
        E (cylinder (Function.update x n k) (n+1)) := by
      apply cover_le μ (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _)
      apply Filter.Eventually.of_forall
      rintro _ ⟨y,hy,rfl⟩
      rw [← iUnion_cylinder_update x n] at hy
      obtain ⟨k,hk⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨k,subset_toMeasurable _ _ (mem_image_of_mem _ hk)⟩
    filter_upwards [hc,he] with z h₁ h₂ hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp (h₂ hz)
    exact ⟨h₁ hz,_,update_mem_cylinder x n k,hk⟩
  have hall := ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun k => step n (d k)))
  filter_upwards [hall] with z hz hroot
  have hs (n : ℕ) (x : Stream) (h : z ∈ E (cylinder x n)) :
      z ∈ closure (f '' cylinder x n) ∧
        ∃ y : Stream, y ∈ cylinder x n ∧ z ∈ E (cylinder y (n+1)) := by
    obtain ⟨k, hk⟩ := (denseRange_denseSeq Stream).exists_mem_open
      (isOpen_cylinder _ x n) ⟨x,self_mem_cylinder _ _⟩
    have he : cylinder (d k) n = cylinder x n := mem_cylinder_iff_eq.mp hk
    rw [← he] at h ⊢
    exact hz n k h
  let Node (n : ℕ) := {x : Stream // z ∈ E (cylinder x n)}
  have hnext (n : ℕ) (x : Node n) : ∃ y : Node (n+1), y.val ∈ cylinder x.val n := by
    obtain ⟨y,hy,he⟩ := (hs n x.val x.property).2
    exact ⟨⟨y,he⟩,hy⟩
  choose next hn using hnext
  have h0 : z ∈ E (cylinder (fun _ => 0) 0) := by
    rw [cylinder_zero]
    simpa only [E,image_univ] using hroot
  let a : (n : ℕ) → Node n := Nat.rec ⟨_,h0⟩ next
  let b : Stream := fun i => (a (i+1)).val i
  have hb (n : ℕ) : b ∈ cylinder (a n).val n := by
    apply mem_cylinder_iff.mpr
    intro i hi
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hl ih =>
      have h : (a (n+1)).val ∈ cylinder (a n).val n := hn n (a n)
      exact ih.trans (mem_cylinder_iff.mp h i hl).symm
  refine ⟨b,?_⟩
  by_contra hne
  obtain ⟨U,V,hu,hv,hbu,hzv,hd⟩ := t2_separation hne
  obtain ⟨_,⟨x,n,rfl⟩,hbx,hsub⟩ := (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
    (show b ∈ f ⁻¹' U from hbu) (hu.preimage hf)
  have hc := (hs n (a n).val (a n).property).1
  rw [← mem_cylinder_iff_eq.mp (hb n),mem_cylinder_iff_eq.mp hbx] at hc
  obtain ⟨_,hvv,y,hy,rfl⟩ := mem_closure_iff.mp hc V hv hzv
  exact disjoint_left.mp hd (hsub hy) hvv

lemma null_analytic {s : Set Z} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  rcases hs with rfl | ⟨f,hf,rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  refine (measurableSet_toMeasurable μ (range f)).nullMeasurableSet.congr ?_
  filter_upwards [ae_range μ hf] with z hz
  exact ⟨hz,fun h => subset_toMeasurable _ _ h⟩

lemma null_projection [StandardBorelSpace Z] [SecondCountableTopology Z]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {s : Set (Z × Y)}
    (hs : MeasurableSet s) : NullMeasurableSet {z | ∃ y, (z,y) ∈ s} μ := by
  have he : {z | ∃ y, (z,y) ∈ s} = Prod.fst '' s := by
    ext z
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(z,y),hy,rfl⟩
    · rintro ⟨⟨z,y⟩,h,rfl⟩
      exact ⟨y,h⟩
  rw [he]
  exact null_analytic μ (hs.analyticSet_image measurable_fst)


end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
