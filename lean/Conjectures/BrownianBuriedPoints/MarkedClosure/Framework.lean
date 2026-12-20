import Conjectures.BrownianBuriedPoints.FrozenTargets.Defs
import Conjectures.BrownianBuriedPoints.Splice.MeasureZero
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic

-- SPDX-License-Identifier: Apache-2.0

/-!
# Framework for the proof of ordinary component measurability

The first part develops a countable coding of open sets and projections
over compact sets. The second part collects the topology of compact
connections. Adapted in part from Apache-2.0 work on Seam and MarkedClosure.
-/
section
-- Adapted from the Apache-2.0 cross_desk_bbp_marked_closure reductions.

/-! # Open and closed set codes, and analytic projections -/
open Set Topology TopologicalSpace MeasureTheory
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux.Panel

section
abbrev Base := ↥(countableBasis ℂ)

def cell (i : Base) : Set ℂ := i.val

lemma cell_open (i : Base) : IsOpen (cell i) := isOpen_of_mem_countableBasis i.property

lemma refine_cell {U : Set ℂ} (ho : IsOpen U) {x : ℂ} (hx : x ∈ U) :
    ∃ i : Base, x ∈ cell i ∧ cell i ⊆ U := by
  obtain ⟨V, hv, h, hs⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open hx ho
  exact ⟨⟨V,hv⟩,h,hs⟩

lemma compact_cell {U : Set ℂ} (ho : IsOpen U) {x : ℂ} (hx : x ∈ U) :
    ∃ i : Base, x ∈ cell i ∧ IsCompact (closure (cell i)) ∧ closure (cell i) ⊆ U := by
  obtain ⟨L, hl, hm, hs⟩ := exists_compact_between isCompact_singleton ho
    (singleton_subset_iff.mpr hx)
  obtain ⟨i, hi, hi'⟩ := refine_cell isOpen_interior (hm (mem_singleton x))
  have hsub := closure_minimal (hi'.trans interior_subset) hl.isClosed
  exact ⟨i,hi,hl.of_isClosed_subset isClosed_closure hsub,hsub.trans hs⟩

def region (s : Finset Base) : Set ℂ := ⋃ i ∈ s, cell i

lemma region_open (s : Finset Base) : IsOpen (region s) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => cell_open i

lemma refine_region {C U : Set ℂ} (hc : IsCompact C) (ho : IsOpen U) (hs : C ⊆ U) :
    ∃ s : Finset Base, C ⊆ region s ∧ region s ⊆ U := by
  classical
  let I := {i : Base // cell i ⊆ U}
  have hcov : C ⊆ ⋃ i : I, cell i.val := by
    intro x hx
    obtain ⟨i, hi, hi'⟩ := refine_cell ho (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,hi'⟩,hi⟩
  obtain ⟨s, h⟩ := hc.elim_finite_subcover _ (fun i : I => cell_open i.val) hcov
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (h hx)
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hi, hm⟩
  · intro x hx
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property hm

variable {Z : Type*} [MeasurableSpace Z]

def Hit (H : Z → Set ℂ) (U : Set ℂ) : Set Z := {z | (H z ∩ U).Nonempty}

def Effros (H : Z → Set ℂ) : Prop := ∀ U, IsOpen U → MeasurableSet (Hit H U)

lemma effros_of_compact_tests {H : Z → Set ℂ}
    (h : ∀ C : Set ℂ, IsCompact C → MeasurableSet (Hit H C)) : Effros H := by
  intro U ho
  let I := {i : Base // IsCompact (closure (cell i)) ∧ closure (cell i) ⊆ U}
  have he : Hit H U = ⋃ i : I, Hit H (closure (cell i.val)) := by
    ext z
    constructor
    · rintro ⟨x,hx,hu⟩
      obtain ⟨i,hi,hc,hs⟩ := compact_cell ho hu
      exact mem_iUnion.mpr ⟨⟨i,hc,hs⟩,x,hx,subset_closure hi⟩
    · intro hm
      obtain ⟨i,x,hx,hi⟩ := mem_iUnion.mp hm
      exact ⟨x,hx,i.property.2 hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => h _ i.property.1

def outside (A : Base → Set Z) (z : Z) : Set ℂ :=
  {x | ∀ i : Base, x ∈ cell i → z ∈ A i}

omit [MeasurableSpace Z] in
lemma closed_outside (A : Base → Set Z) (z : Z) : IsClosed (outside A z) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ ∀ i : Base, x ∈ cell i → z ∈ A i at hx
  push Not at hx
  obtain ⟨i,hi,hn⟩ := hx
  exact ⟨cell i,fun _ h h' => hn (h' i h),cell_open i,hi⟩

lemma effros_outside {A : Base → Set Z} (ha : ∀ i, MeasurableSet (A i)) :
    Effros (outside A) := by
  classical
  apply effros_of_compact_tests
  intro C hc
  let I := {s : Finset Base // C ⊆ region s}
  have he : (Hit (outside A) C)ᶜ = ⋃ s : I, ⋂ i ∈ s.val, (A i)ᶜ := by
    ext z
    constructor
    · intro hz
      let J := {i : Base // z ∉ A i}
      have hcov : C ⊆ ⋃ i : J, cell i.val := by
        intro x hx
        have hn : ¬ ∀ i : Base, x ∈ cell i → z ∈ A i := fun h => hz ⟨x,h,hx⟩
        push Not at hn
        obtain ⟨i,hi,hni⟩ := hn
        exact mem_iUnion.mpr ⟨⟨i,hni⟩,hi⟩
      obtain ⟨s, hs⟩ := hc.elim_finite_subcover _ (fun i : J => cell_open i.val) hcov
      have hsub : C ⊆ region (s.image Subtype.val) := by
        intro x hx
        obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hs hx)
        exact mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hi, hm⟩
      refine mem_iUnion.mpr ⟨⟨_,hsub⟩,mem_iInter₂.mpr ?_⟩
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    · intro hz
      obtain ⟨s,hs⟩ := mem_iUnion.mp hz
      rintro ⟨x,hx,hc'⟩
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (s.property hc')
      exact mem_iInter₂.mp hs i hi (hx i h)
  have hm : MeasurableSet (Hit (outside A) C)ᶜ := by
    rw [he]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => (ha i).compl
  simpa only [compl_compl] using hm.compl
end

section
variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]

lemma cover_le {s t : Set Z} (ht : MeasurableSet t) (h : s ≤ᵐ[μ] t) :
    toMeasurable μ s ≤ᵐ[μ] t := by
  rw [ae_subset, Set.sdiff_eq, Measure.measure_toMeasurable_inter_of_sfinite ht.compl]
  exact ae_subset.mp h
end

section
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

section
variable {Z : Type*} [MeasurableSpace Z] {A : Z → Set ℂ}

def Graph (A : Z → Set ℂ) : Set (Z × ℂ) := {p | p.2 ∈ A p.1}

lemma Effros.closure_graph (ha : Effros A) :
    MeasurableSet (Graph (fun z => closure (A z))) := by
  have he : Graph (fun z => closure (A z)) =
      ⋂ i : Base, (Prod.snd ⁻¹' (cell i)ᶜ ∪ Prod.fst ⁻¹' Hit A (cell i)) := by
    ext p
    constructor
    · intro hp
      refine mem_iInter.mpr fun i => or_iff_not_imp_left.mpr ?_
      intro hi
      have hm : p.2 ∈ cell i := not_not.mp hi
      obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hp _ (cell_open i) hm
      exact ⟨x,hx',hx⟩
    · intro hp
      apply mem_closure_iff.mpr
      intro U ho hu
      obtain ⟨i,hi,hs⟩ := refine_cell ho hu
      obtain ⟨x,hx,hxi⟩ := (mem_iInter.mp hp i).resolve_left (fun h => h hi)
      exact ⟨x,hs hxi,hx⟩
  rw [he]
  exact MeasurableSet.iInter fun i => ((cell_open i).measurableSet.compl.preimage
    measurable_snd).union ((ha _ (cell_open i)).preimage measurable_fst)

lemma Effros.graph (ha : Effros A) (hc : ∀ z, IsClosed (A z)) :
    MeasurableSet (Graph A) := by
  have he : (fun z => closure (A z)) = A := funext fun z => (hc z).closure_eq
  rw [← he]
  exact ha.closure_graph

lemma Effros.misses (ha : Effros A) {U : Set ℂ} (ho : IsOpen U) :
    MeasurableSet {z | Disjoint (A z) U} := by
  have he : {z | Disjoint (A z) U} = (Hit A U)ᶜ := by
    ext z
    exact disjoint_iff_inter_eq_empty.trans not_nonempty_iff_eq_empty.symm
  rw [he]
  exact (ha _ ho).compl

lemma Effros.in_open (ha : Effros A) (hc : ∀ z, IsCompact (A z)) {U : Set ℂ} (ho : IsOpen U) :
    MeasurableSet {z | A z ⊆ U} := by
  let I := {s : Finset Base // closure (region s) ⊆ U}
  have he : {z | A z ⊆ U} = ⋃ s : I, {z | Disjoint (A z) (closure (region s.val))ᶜ} := by
    ext z
    constructor
    · intro hz
      obtain ⟨V,hv,ha',hs⟩ := normal_exists_closure_subset (hc z).isClosed ho hz
      obtain ⟨s,h,h'⟩ := refine_region (hc z) hv ha'
      exact mem_iUnion.mpr ⟨⟨s,(closure_mono h').trans hs⟩,disjoint_left.mpr fun _ hx hn =>
        hn (subset_closure (h hx))⟩
    · intro hz
      obtain ⟨s,h⟩ := mem_iUnion.mp hz
      exact fun _ hx => s.property (not_not.mp (disjoint_left.mp h hx))
  rw [he]
  exact MeasurableSet.iUnion fun _ => ha.misses isClosed_closure.isOpen_compl

lemma Effros.compact_hit (ha : Effros A) (hc : ∀ z, IsCompact (A z))
    {C : Set ℂ} (hC : IsClosed C) : MeasurableSet (Hit A C) := by
  have he : Hit A C = {z | A z ⊆ Cᶜ}ᶜ := by
    ext z
    simp only [Hit, mem_ofPred_eq, mem_compl_iff, Set.subset_def, Set.Nonempty, mem_inter_iff]
    push Not
    rfl
  rw [he]
  exact (ha.in_open hc hC.isOpen_compl).compl

lemma Effros.domain_hit (ha : Effros A) (hc : ∀ z, IsCompact (A z)) (w : ℂ) :
    Effros (fun z => connectedComponentIn (A z)ᶜ w) := by
  intro U _
  let I := {s : Finset Base // (connectedComponentIn (region s) w ∩ U).Nonempty}
  have he : Hit (fun z => connectedComponentIn (A z)ᶜ w) U =
      ⋃ s : I, {z | Disjoint (A z) (region s.val)} := by
    ext z
    constructor
    · rintro ⟨x,hx,hxu⟩
      have hw := connectedComponentIn_nonempty_iff.mp
        (show (connectedComponentIn (A z)ᶜ w).Nonempty from ⟨x,hx⟩)
      have hop := (hc z).isClosed.isOpen_compl
      have hpc := hop.connectedComponentIn.isConnected_iff_isPathConnected.mp
        (isConnected_connectedComponentIn_iff.mpr hw)
      obtain ⟨γ,hγ⟩ := hpc.joinedIn w (mem_connectedComponentIn hw) x hx
      have hs : range γ ⊆ (A z)ᶜ := by
        rintro _ ⟨t,rfl⟩
        exact connectedComponentIn_subset _ _ (hγ t)
      obtain ⟨s,h₁,h₂⟩ := refine_region (isCompact_range γ.continuous) hop hs
      have hl := (isPreconnected_range γ.continuous).subset_connectedComponentIn
        (show w ∈ range γ from ⟨0,γ.source⟩) h₁ (show x ∈ range γ from ⟨1,γ.target⟩)
      exact mem_iUnion.mpr ⟨⟨s,x,hl,hxu⟩,disjoint_left.mpr fun _ h h' => h₂ h' h⟩
    · intro hz
      obtain ⟨s,hs⟩ := mem_iUnion.mp hz
      obtain ⟨x,hx,hxu⟩ := s.property
      have hsub : region s.val ⊆ (A z)ᶜ := fun _ h h' => disjoint_left.mp hs h' h
      exact ⟨x,connectedComponentIn_mono w hsub hx,hxu⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => ha.misses (region_open i.val)
end

section
abbrev Code := Base → Bool

def showOpen (c : Code) : Set ℂ := {x | ∃ i, c i = true ∧ x ∈ cell i}

lemma open_show (c : Code) : IsOpen (showOpen c) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨i,hi,hx⟩
  exact ⟨_,fun _ h => ⟨i,hi,h⟩,cell_open i,hx⟩

lemma code_exists {U : Set ℂ} (ho : IsOpen U) : ∃ c, showOpen c = U := by
  classical
  refine ⟨fun i => decide (cell i ⊆ U),?_⟩
  ext x
  constructor
  · rintro ⟨i,h,hi⟩
    exact of_decide_eq_true h hi
  · intro hx
    obtain ⟨i,hi,hs⟩ := refine_cell ho hx
    exact ⟨i,decide_eq_true hs,hi⟩

variable {Z : Type*} [MeasurableSpace Z] {u v : Z → Code} {r : Z → ℂ}
  {A B : Z → Set ℂ}

lemma code_at (hu : Measurable u) (i : Base) : MeasurableSet {z | u z i = true} :=
  (measurableSet_singleton true).preimage ((measurable_pi_apply i).comp hu)

lemma Effros.pull {Y : Type*} [MeasurableSpace Y] {g : Y → Z}
    (ha : Effros A) (hg : Measurable g) : Effros (fun z => A (g z)) :=
  fun _ ho => (ha _ ho).preimage hg

lemma Effros.sub (ha : Effros A) (hb : Effros B) (hc : ∀ z, IsClosed (B z)) :
    MeasurableSet {z | A z ⊆ B z} := by
  have he : {z | A z ⊆ B z} = ⋂ i : Base, ((Hit A (cell i))ᶜ ∪ Hit B (cell i)) := by
    ext z
    constructor
    · intro hs
      refine mem_iInter.mpr fun i => or_iff_not_imp_left.mpr ?_
      intro hn
      obtain ⟨x,hx,hi⟩ := show z ∈ Hit A (cell i) from not_not.mp hn
      exact ⟨x,hs hx,hi⟩
    · intro h x hx
      by_contra hn
      obtain ⟨i,hi,hs⟩ := refine_cell (hc z).isOpen_compl hn
      obtain ⟨y,hy,hiy⟩ := (mem_iInter.mp h i).resolve_left (fun e => e ⟨x,hx,hi⟩)
      exact hs hiy hy
  rw [he]
  exact MeasurableSet.iInter fun i => (ha _ (cell_open i)).compl.union (hb _ (cell_open i))

def gap (A : Z → Set ℂ) (u v : Z → Code) (z : Z) :=
  A z \ (showOpen (u z) ∪ showOpen (v z))

lemma effros_gap (ha : Effros A) (hc : ∀ z, IsClosed (A z)) (hu : Measurable u)
    (hv : Measurable v) : Effros (gap A u v) := by
  let M (i : Base) := Hit A (cell i) ∩ {z | u z i = true}ᶜ ∩ {z | v z i = true}ᶜ
  have he : gap A u v = outside M := by
    funext z
    ext x
    constructor
    · intro h i hi
      exact ⟨⟨⟨x,h.1,hi⟩,fun e => h.2 (Or.inl ⟨i,e,hi⟩)⟩,
        fun e => h.2 (Or.inr ⟨i,e,hi⟩)⟩
    · intro h
      constructor
      · by_contra hn
        obtain ⟨i,hi,hs⟩ := refine_cell (hc z).isOpen_compl hn
        obtain ⟨y,hy,hiy⟩ := (h i hi).1.1
        exact hs hiy hy
      · rintro (⟨i,he,hi⟩ | ⟨i,he,hi⟩)
        · exact (h i hi).1.2 he
        · exact (h i hi).2 he
  rw [he]
  exact effros_outside fun i =>
    ((ha _ (cell_open i)).inter (code_at hu i).compl).inter (code_at hv i).compl
end

section
lemma Effros.inter_closed {Z : Type*} [MeasurableSpace Z] {A B : Z → Set ℂ}
    (ha : Effros A) (hb : Effros B) (hc : ∀ z, IsClosed (A z)) (hd : ∀ z, IsClosed (B z)) :
    Effros (fun z => A z ∩ B z) := by
  let M (i : Base) := Hit A (cell i) ∩ Hit B (cell i)
  have he : (fun z => A z ∩ B z) = outside M := by
    funext z
    ext x
    constructor
    · intro hx i hi
      exact ⟨⟨x,hx.1,hi⟩,x,hx.2,hi⟩
    · intro hx
      constructor
      · by_contra hn
        obtain ⟨i,hi,hs⟩ := refine_cell (hc z).isOpen_compl hn
        obtain ⟨a,h,h'⟩ := (hx i hi).1
        exact hs h' h
      · by_contra hn
        obtain ⟨i,hi,hs⟩ := refine_cell (hd z).isOpen_compl hn
        obtain ⟨a,h,h'⟩ := (hx i hi).2
        exact hs h' h
  rw [he]
  exact effros_outside fun i => (ha _ (cell_open i)).inter (hb _ (cell_open i))

lemma Effros.disjoint_closed {Z : Type*} [MeasurableSpace Z] {A B : Z → Set ℂ}
    (ha : Effros A) (hb : Effros B) (hc : ∀ z, IsClosed (A z)) (hd : ∀ z, IsClosed (B z)) :
    MeasurableSet {z | Disjoint (A z) (B z)} := by
  have h := ((ha.inter_closed hb hc hd) _ isOpen_univ).compl
  simpa only [Hit,inter_univ,Set.compl_ofPred,not_nonempty_iff_eq_empty,
    ← disjoint_iff_inter_eq_empty] using h
end

end Conjectures.BrownianBuriedPoints.MarkedClosureAux.Panel
end

section
/-! # Marked observations of compact connections -/
open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open ExcursionsBrownianBase FrozenTargets

/-- The union of all compact connected subsets of Z containing x. -/
def links (Z : Set ℂ) (x : ℂ) :=
  {y | ∃ D : Set ℂ, IsCompact D ∧ IsPreconnected D ∧ x ∈ D ∧ D ⊆ Z ∧ y ∈ D}

namespace Links
variable {Z W : Set ℂ} {x : ℂ}

theorem sub : links Z x ⊆ Z := by
  rintro y ⟨D,_,_,_,h,h'⟩
  exact h h'

theorem self (hx : x ∈ Z) : x ∈ links Z x :=
  ⟨{x},isCompact_singleton,isPreconnected_singleton,mem_singleton _,singleton_subset_iff.mpr hx,
    mem_singleton _⟩

theorem mono (hs : Z ⊆ W) : links Z x ⊆ links W x := by
  rintro y ⟨D,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨D,h₁,h₂,h₃,h₄.trans hs,h₅⟩

theorem restrict (hs : links Z x ⊆ W) : links Z x ⊆ links W x := by
  rintro y ⟨D,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨D,h₁,h₂,h₃,fun z hz => hs ⟨D,h₁,h₂,h₃,h₄,hz⟩,h₅⟩

theorem connected (hx : x ∈ Z) : IsConnected (links Z x) := by
  let S := {D : Set ℂ | IsCompact D ∧ IsPreconnected D ∧ x ∈ D ∧ D ⊆ Z}
  have he : links Z x = ⋃₀ S := by
    ext y
    constructor
    · rintro ⟨D,h₁,h₂,h₃,h₄,h₅⟩
      exact ⟨D,⟨h₁,h₂,h₃,h₄⟩,h₅⟩
    · rintro ⟨D,⟨h₁,h₂,h₃,h₄⟩,h₅⟩
      exact ⟨D,h₁,h₂,h₃,h₄,h₅⟩
  refine ⟨⟨x,self hx⟩,?_⟩
  rw [he]
  exact isPreconnected_sUnion x S (fun _ h => h.2.2.1) (fun _ h => h.2.1)

theorem component : links Z x ⊆ connectedComponentIn Z x := by
  rintro y ⟨D,_,h₁,h₂,h₃,h₄⟩
  exact h₁.subset_connectedComponentIn h₂ h₃ h₄

end Links

namespace Panel
variable {Z : Type*} [MeasurableSpace Z] {A B : Z → Set ℂ}

lemma Effros.closed (ha : Effros A) : Effros (fun z => closure (A z)) := by
  intro U ho
  have he : Hit (fun z => closure (A z)) U = Hit A U := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx _ ho h
      exact ⟨y,hy',hy⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,subset_closure hx,h⟩
  rw [he]
  exact ha _ ho

lemma Effros.preconnected (ha : Effros A) (hc : ∀ z, IsCompact (A z)) :
    MeasurableSet {z | IsPreconnected (A z)} := by
  let I := {p : Finset Base × Finset Base // Disjoint (region p.1) (region p.2)}
  have he : {z | IsPreconnected (A z)} =
      (⋃ i : I, {z | A z ⊆ region i.val.1 ∪ region i.val.2} ∩
        Hit A (region i.val.1) ∩ Hit A (region i.val.2))ᶜ := by
    ext z
    constructor
    · intro h he
      obtain ⟨i,⟨h₁,h₂⟩,h₃⟩ := mem_iUnion.mp he
      obtain ⟨y,_,hu,hv⟩ := h _ _ (region_open _) (region_open _) h₁ h₂ h₃
      exact disjoint_left.mp i.property hu hv
    · intro h
      by_contra hn
      rw [mem_ofPred_eq, isPreconnected_iff_subset_of_fully_disjoint_closed
        (hc z).isClosed] at hn
      push Not at hn
      obtain ⟨L,R,hL,hR,hcov,hd,hnL,hnR⟩ := hn
      obtain ⟨U,V,hu,hv,hlu,hrv,hd'⟩ := normal_separation hL hR hd
      obtain ⟨s,hs,hs'⟩ := refine_region ((hc z).inter_right hL) hu (inter_subset_right.trans hlu)
      obtain ⟨t,ht,ht'⟩ := refine_region ((hc z).inter_right hR) hv (inter_subset_right.trans hrv)
      obtain ⟨x,hx,hxR⟩ := not_subset.mp hnR
      obtain ⟨y,hy,hyL⟩ := not_subset.mp hnL
      apply h
      refine mem_iUnion.mpr ⟨⟨(s,t),hd'.mono hs' ht'⟩,
        ⟨?_,x,hx,hs ⟨hx,(hcov hx).resolve_right hxR⟩⟩,y,hy,ht ⟨hy,(hcov hy).resolve_left hyL⟩⟩
      intro w hw
      exact (hcov hw).imp (fun e => hs ⟨hw,e⟩) (fun e => ht ⟨hw,e⟩)
  rw [he]
  exact (MeasurableSet.iUnion fun _ => ((ha.in_open hc
    ((region_open _).union (region_open _))).inter (ha _ (region_open _))).inter
      (ha _ (region_open _))).compl

lemma effros_trace (a b : ℝ) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {g : Y → ℝ → ℂ} (hg : ∀ t, Continuous (fun z => g z t)) :
    Effros (fun z => g z '' Icc a b) := by
  intro U ho
  let I := ↥(Icc a b)
  have he : Hit (fun z => g z '' Icc a b) U = ⋃ t : I, (fun z => g z t.val) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,hu⟩
      exact mem_iUnion.mpr ⟨⟨t,ht⟩,hu⟩
    · intro h
      obtain ⟨t,ht⟩ := mem_iUnion.mp h
      exact ⟨_,⟨t,t.property,rfl⟩,ht⟩
  rw [he]
  exact (isOpen_iUnion fun t : I => ho.preimage (hg t.val)).measurableSet

end Panel
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
end

section
open Set Topology
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux

/-- A nonempty relatively clopen subset, recorded by ambient sets. -/
structure Piece (Z : Set ℂ) where
  carrier : Set ℂ
  ne : carrier.Nonempty
  sub : carrier ⊆ Z
  relOpen : ∃ O, IsOpen O ∧ Z ∩ O = carrier
  relClosed : closure carrier ∩ Z ⊆ carrier

namespace Piece
variable {Z : Set ℂ}

def whole (h : Z.Nonempty) : Piece Z :=
  ⟨Z,h,Subset.rfl,⟨univ,isOpen_univ,inter_univ _⟩,inter_subset_right⟩

def part (R : Piece Z) {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (hcov : R.carrier ⊆ U ∪ V) (hdis : R.carrier ∩ (U ∩ V) = ∅)
    (hm : (R.carrier ∩ U).Nonempty) : Piece Z where
  carrier := R.carrier ∩ U
  ne := hm
  sub := inter_subset_left.trans R.sub
  relOpen := by
    obtain ⟨O,ho,he⟩ := R.relOpen
    exact ⟨O ∩ U,ho.inter hu,by rw [← inter_assoc,he]⟩
  relClosed := by
    intro x hx
    have hr : x ∈ R.carrier := R.relClosed ⟨closure_mono inter_subset_left hx.1,hx.2⟩
    refine ⟨hr, (hcov hr).resolve_right ?_⟩
    intro h
    obtain ⟨y,hy,hyr,hyu⟩ := mem_closure_iff.mp hx.1 V hv h
    exact (show y ∈ (∅ : Set ℂ) from hdis ▸ (show y ∈ R.carrier ∩ (U ∩ V)
      from ⟨hyr,hyu,hy⟩)).elim

end Piece

def Piece.inter {Z : Set ℂ} (P Q : Piece Z) {x : ℂ} (hp : x ∈ P.carrier)
    (hq : x ∈ Q.carrier) : Piece Z where
  carrier := P.carrier ∩ Q.carrier
  ne := ⟨x,hp,hq⟩
  sub := inter_subset_left.trans P.sub
  relOpen := by
    obtain ⟨O,ho,he⟩ := P.relOpen
    obtain ⟨W,hw,he'⟩ := Q.relOpen
    refine ⟨O ∩ W,ho.inter hw,?_⟩
    rw [← he,← he']
    ext
    simp only [mem_inter_iff]
    tauto
  relClosed := fun _ h => ⟨P.relClosed ⟨closure_mono inter_subset_left h.1,h.2⟩,
    Q.relClosed ⟨closure_mono inter_subset_right h.1,h.2⟩⟩

end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-!
# Compact fibers of clopen neighborhoods

We use the compactness argument in Lemma 1 of Lipham, van Mill, Tuncali,
Tymchatyn and Valkenburg, *Buried points of plane continua*, arXiv:2401.10206.
Here the subspace is arbitrary, so its fiber can contain many of its points.
-/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open ExcursionsBrownianBase FrozenTargets

def fiber (Z : Set ℂ) (x : ℂ) : Set ℂ :=
  {b | ∀ R : Piece Z, x ∈ R.carrier → b ∈ closure R.carrier}

namespace Fiber
variable {Z W A : Set ℂ} {x y : ℂ}

theorem self (Z : Set ℂ) (x : ℂ) : x ∈ fiber Z x :=
  fun _ hx => subset_closure hx

theorem sub (hx : x ∈ Z) : fiber Z x ⊆ closure Z :=
  fun _ hb => hb (Piece.whole ⟨x,hx⟩) hx

theorem mono (hx : x ∈ Z) (h : Z ⊆ W) : fiber Z x ⊆ fiber W x := by
  intro y hy R hxR
  obtain ⟨O,ho,he⟩ := R.relOpen
  have hxO : x ∈ O := (show x ∈ W ∩ O from he.symm ▸ hxR).2
  have hs : Z ∩ O ⊆ R.carrier := by
    rw [← he]
    exact inter_subset_inter_left _ h
  let Q : Piece Z := ⟨Z ∩ O,⟨x,hx,hxO⟩,inter_subset_left,⟨_,ho,rfl⟩,by
    intro z hz
    have hzR := R.relClosed ⟨closure_mono hs hz.1,h hz.2⟩
    exact ⟨hz.2,(show z ∈ W ∩ O from he.symm ▸ hzR).2⟩⟩
  exact closure_mono hs (hy Q ⟨hx,hxO⟩)

theorem closed (Z : Set ℂ) (x : ℂ) : IsClosed (fiber Z x) := by
  have he : fiber Z x = ⋂ i : {R : Piece Z // x ∈ R.carrier}, closure i.val.carrier :=
    Set.ext fun _ => ⟨fun h => mem_iInter.mpr fun i => h _ i.property,
      fun h R hR => mem_iInter.mp h ⟨R,hR⟩⟩
  rw [he]
  exact isClosed_iInter fun _ => isClosed_closure

theorem compact (hx : x ∈ Z) (hc : IsCompact (closure Z)) : IsCompact (fiber Z x) :=
  hc.of_isClosed_subset (closed _ _) (sub hx)

theorem eq (hy : y ∈ Z) (hf : y ∈ fiber Z x) (hx : x ∈ Z) :
    fiber Z x = fiber Z y := by
  apply Subset.antisymm
  · intro t ht R hyR
    by_cases h : x ∈ R.carrier
    · exact ht R h
    obtain ⟨O,ho,he⟩ := R.relOpen
    have hx' : x ∉ closure R.carrier := fun e => h (R.relClosed ⟨e,hx⟩)
    have hs : Z ∩ (closure R.carrier)ᶜ ⊆ Oᶜ :=
      fun _ hz hzo => hz.2 (subset_closure (he ▸ (show _ ∈ Z ∩ O from ⟨hz.1,hzo⟩)))
    let Q : Piece Z := ⟨Z ∩ (closure R.carrier)ᶜ,⟨x,hx,hx'⟩,inter_subset_left,
      ⟨_,isClosed_closure.isOpen_compl,rfl⟩,by
        intro z hz
        refine ⟨hz.2,fun e => ?_⟩
        have hh := R.relClosed ⟨e,hz.2⟩
        exact closure_minimal hs ho.isClosed_compl hz.1
          (show z ∈ Z ∩ O from he.symm ▸ hh).2⟩
    exact False.elim (closure_minimal hs ho.isClosed_compl (hf Q ⟨hx,hx'⟩)
      (show y ∈ Z ∩ O from he.symm ▸ hyR).2)
  · exact fun _ ht R hxR => ht R (R.relClosed ⟨hf R hxR,hy⟩)

theorem intersects (ha : IsCompact A) (hx : x ∈ Z)
    (hh : ∀ R : Piece Z, x ∈ R.carrier → (A ∩ closure R.carrier).Nonempty) :
    (A ∩ fiber Z x).Nonempty := by
  let J := {R : Piece Z // x ∈ R.carrier}
  let F (i : J) := A ∩ closure i.val.carrier
  let j : J := ⟨Piece.whole ⟨x,hx⟩,hx⟩
  have : Nonempty J := ⟨j⟩
  have hd : Directed (· ⊇ ·) F := by
    intro i k
    refine ⟨⟨i.val.inter k.val i.property k.property,i.property,k.property⟩,
      inter_subset_inter_right _ (closure_mono inter_subset_left),
      inter_subset_inter_right _ (closure_mono inter_subset_right)⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd (fun i => hh i.val i.property) (fun _ => ha.inter_right isClosed_closure)
      (fun _ => ha.isClosed.inter isClosed_closure)
  exact ⟨t,(mem_iInter.mp ht j).1,fun R hR => (mem_iInter.mp ht ⟨R,hR⟩).2⟩

theorem around (hc : IsCompact (closure Z)) (hx : x ∈ Z) {O : Set ℂ}
    (ho : IsOpen O) (hs : fiber Z x ⊆ O) :
    ∃ R : Piece Z, x ∈ R.carrier ∧ closure R.carrier ⊆ O := by
  by_contra! hn
  have hh (R : Piece Z) (hR : x ∈ R.carrier) :
      ((closure Z \ O) ∩ closure R.carrier).Nonempty := by
    obtain ⟨y,hy,hy'⟩ := not_subset.mp (hn R hR)
    exact ⟨y,⟨closure_mono R.sub hy,hy'⟩,hy⟩
  obtain ⟨_,ha,hb⟩ := intersects (hc.diff ho) hx hh
  exact ha.2 (hs hb)

theorem connected (hc : IsCompact (closure Z)) (hx : x ∈ Z) :
    IsConnected (fiber Z x) := by
  refine ⟨⟨x,self _ _⟩,?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (closed Z x)]
  intro L R hL hR hcov hd
  obtain ⟨U,V,hu,hv,hlu,hrv,hd'⟩ := normal_separation hL hR hd
  have hsub := hcov.trans (union_subset_union hlu hrv)
  obtain ⟨P,hxP,hP⟩ := around hc hx (hu.union hv) hsub
  have hpc := subset_closure.trans hP
  have hdis : P.carrier ∩ (U ∩ V) = ∅ := by rw [disjoint_iff_inter_eq_empty.mp hd',inter_empty]
  rcases hcov (self _ _) with h|h
  · let Q := P.part hu hv hpc hdis ⟨x,hxP,hlu h⟩
    have hq : closure Q.carrier ⊆ Vᶜ := closure_minimal
      (show Q.carrier ⊆ Vᶜ from fun _ ht => disjoint_left.mp hd' ht.2) hv.isClosed_compl
    exact Or.inl fun y hy => (hcov hy).resolve_right fun e => hq (hy Q ⟨hxP,hlu h⟩) (hrv e)
  · let Q := P.part hv hu (hpc.trans (union_comm U V).le) (by rw [inter_comm V U,hdis])
      ⟨x,hxP,hrv h⟩
    have hq : closure Q.carrier ⊆ Uᶜ := closure_minimal
      (show Q.carrier ⊆ Uᶜ from fun _ ht => disjoint_left.mp hd'.symm ht.2) hu.isClosed_compl
    exact Or.inr fun y hy => (hcov hy).resolve_left fun e => hq (hy Q ⟨hxP,hrv h⟩) (hlu e)

end Fiber
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
end

section
open Set Topology TopologicalSpace Filter
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
namespace Links

/-- A compact connection to V restricts to a compact connection to V inside U. -/
theorem first {U V H : Set ℂ} {x : ℂ} (hU : IsClosed U) (hV : IsClosed V)
    (hk : IsCompact H) (hs : H ⊆ U ∪ V) (hc : IsPreconnected H)
    (hx : x ∈ H \ V) (hm : (H ∩ V).Nonempty) :
    (links (H ∩ U) x ∩ V).Nonempty := by
  let Z := H ∩ U
  have hZ : IsCompact Z := hk.inter_right hU
  have hz : IsCompact (closure Z) := by rwa [hZ.isClosed.closure_eq]
  have hxz : x ∈ Z := ⟨hx.1,(hs hx.1).resolve_right hx.2⟩
  have hsu : fiber Z x ⊆ Z := (Fiber.sub hxz).trans hZ.isClosed.closure_eq.le
  have hlink : fiber Z x ⊆ links Z x := fun _ hy =>
    ⟨_,Fiber.compact hxz hz,(Fiber.connected hz hxz).isPreconnected,Fiber.self _ _,hsu,hy⟩
  by_contra hn
  have hvo : fiber Z x ⊆ Vᶜ := fun _ hy hv => hn ⟨_,hlink hy,hv⟩
  obtain ⟨Q,hxQ,hQ⟩ := Fiber.around hz hxz hV.isOpen_compl hvo
  obtain ⟨O,ho,he⟩ := Q.relOpen
  have hcl : H ∩ closure Q.carrier ⊆ O \ V := by
    intro y hy
    have hyv := hQ hy.2
    have hyz : y ∈ Z := ⟨hy.1,(hs hy.1).resolve_right hyv⟩
    exact ⟨(show y ∈ Z ∩ O from he.symm ▸ Q.relClosed ⟨hy.2,hyz⟩).2,hyv⟩
  obtain ⟨y,hy,hyV⟩ := hm
  obtain ⟨w,hw,hwO,hw'⟩ := hc (O \ V) (closure Q.carrier)ᶜ (ho.sdiff hV)
    isClosed_closure.isOpen_compl
    (fun _ h => or_iff_not_imp_right.mpr fun e => hcl ⟨h,not_not.mp e⟩)
    ⟨x,hx.1,hcl ⟨hx.1,subset_closure hxQ⟩⟩ ⟨y,hy,fun h => hQ h hyV⟩
  have hwz : w ∈ Z := ⟨hw,(hs hw).resolve_right hwO.2⟩
  exact hw' (subset_closure (he ▸ (show w ∈ Z ∩ O from ⟨hwz,hwO.1⟩)))

end Links
namespace Alarm

theorem nested {ι : Type*} [Nonempty ι] (H : ι → Set ℂ)
    (hd : Directed (· ⊇ ·) H) (hk : ∀ i, IsCompact (H i)) (hc : ∀ i, IsConnected (H i)) :
    IsConnected (⋂ i, H i) := by
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed H hd
    (fun i => (hc i).nonempty) hk (fun i => (hk i).isClosed), ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hu hv hsub hno
  by_contra! hn'
  obtain ⟨x,hx,hxv⟩ := not_subset.mp hn'.2
  obtain ⟨y,hy,hyu⟩ := not_subset.mp hn'.1
  let A := (⋂ i, H i) \ V
  let B := (⋂ i, H i) \ U
  have hc' := isClosed_iInter (fun i => (hk i).isClosed)
  have hda : Disjoint A B := disjoint_left.mpr fun _ hz hz' =>
    (hsub hz.1).elim hz'.2 hz.2
  obtain ⟨W,Z,hw,hz,haw,hbz,hwz⟩ := normal_separation (hc'.sdiff hv) (hc'.sdiff hu) hda
  have hcov : (⋂ i, H i) ⊆ W ∪ Z := by
    intro z hz'
    by_cases hzv : z ∈ V
    · exact .inr (hbz ⟨hz',fun hzu => (notMem_empty z)
        (hno ▸ (show z ∈ (⋂ i, H i) ∩ (U ∩ V) from ⟨hz',hzu,hzv⟩))⟩)
    exact .inl (haw ⟨hz',hzv⟩)
  let F i := H i \ (W ∪ Z)
  have hdn : Directed (· ⊇ ·) F := by
    intro i j
    obtain ⟨k,hi,hj⟩ := hd i j
    exact ⟨k,sdiff_subset_sdiff hi Subset.rfl,sdiff_subset_sdiff hj Subset.rfl⟩
  have hkn (i) : IsCompact (F i) := (hk i).diff (hw.union hz)
  have hne (i) : (F i).Nonempty := by
    apply Set.sdiff_nonempty.mpr
    intro hh
    obtain ⟨w,_,hw',hz'⟩ := (hc i).isPreconnected W Z hw hz hh
      ⟨x,mem_iInter.mp hx i,haw ⟨hx,hxv⟩⟩ ⟨y,mem_iInter.mp hy i,hbz ⟨hy,hyu⟩⟩
    exact disjoint_left.mp hwz hw' hz'
  obtain ⟨w,hw'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hdn hne hkn (fun i => (hkn i).isClosed)
  exact (mem_iInter.mp hw' (Classical.choice ‹Nonempty ι›)).2
    (hcov (mem_iInter.mpr fun i => (mem_iInter.mp hw' i).1))

end Alarm
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
end
