import Conjectures.BookProblems.BookProblem428.Base

noncomputable section

open Set Filter Topology Function MeasureTheory

namespace Squares428

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

namespace StepConstruction

private structure Stage (X : Type) [TopologicalSpace X] where
  step : Step X
  D : Set X
  countD : D.Countable
  eqH : step.H = closure D
  countTests : step.tests.Countable

private def pastTests {a : O} (f : ∀ b, b < a → Stage X) : Set (Set X) :=
  ⋃ b, ⋃ h : b < a, (f b h).step.tests

private structure Valid {a : O} (f : ∀ b, b < a → Stage X) (t : Step X) : Prop where
  op : ∀ U ∈ t.tests, IsOpen U
  outside : t.x ∉ t.H
  earlier : ∀ b, ∀ h : b < a, (f b h).step.x ∈ t.H ∧ (f b h).step.H ⊆ t.H
  hit : ∀ F : Finset (Set X), (↑F : Set (Set X)) ⊆ pastTests f →
    (∀ U ∈ F, t.x ∈ U) → (t.H ∩ ⋂ U ∈ F, U).Nonempty
  fiber : t.K = {y ∈ t.H | Tracked (pastTests f) t.x y}
  separate : ∃ V ∈ t.tests, t.x ∈ V ∧ Disjoint (closure V) t.H
  reverse : ∃ V ∈ t.tests, t.H ⊆ V ∧ t.x ∉ closure V
  refines : Refines t.tests t.K

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] in
private theorem representatives {T : Set (Set X)} (hT : T.Countable) :
    ∃ R : Set X, R.Countable ∧ ∀ F : Finset (Set X), (↑F : Set (Set X)) ⊆ T →
      ∀ x : X, (∀ U ∈ F, x ∈ U) → (R ∩ ⋂ U ∈ F, U).Nonempty := by
  let B : Set (Set (Set X)) := {F | (F.Finite ∧ F ⊆ T) ∧ (⋂₀ F).Nonempty}
  have hB : B.Countable := (countable_ofPred_finite_subset hT).mono fun _ h => h.1
  have : Countable B := hB.to_subtype
  let pick : B → X := fun F => F.property.2.choose
  refine ⟨range pick, countable_range pick, ?_⟩
  intro F hF x hx
  have hne : (⋂₀ (↑F : Set (Set X))).Nonempty := ⟨x, mem_sInter.mpr hx⟩
  let i : B := ⟨↑F, ⟨F.finite_toSet, hF⟩, hne⟩
  refine ⟨pick i, mem_range_self i, mem_iInter₂.mpr ?_⟩
  exact mem_sInter.mp i.property.2.choose_spec

omit [T2Space X] [CompactSpace X] in
private theorem closedFiber {H : Set X} (hH : IsClosed H) (T : Set (Set X)) (x : X) :
    IsClosed {y ∈ H | Tracked T x y} := by
  have heq : {y ∈ H | Tracked T x y} = H ∩ ⋂ U ∈ T, ⋂ (_ : x ∈ U), closure U := by
    ext y
    simp only [mem_ofPred_eq, Tracked, mem_inter_iff, mem_iInter]
  rw [heq]
  exact hH.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_closure)

private theorem extendStage (ns : ¬ TopologicalSpace.SeparableSpace X)
    (ref : ∀ K : Set X, IsClosed K →
      ∃ T : Set (Set X), T.Countable ∧ (∀ U ∈ T, IsOpen U) ∧ Refines T K)
    (a : O) (f : ∀ b, b < a → Stage X) : ∃ d : Stage X, Valid f d.step := by
  have hPast : (pastTests f).Countable :=
    (O.countable_Iio a).biUnion (t := fun b h => (f b h).step.tests)
      fun b h => (f b h).countTests
  obtain ⟨R, hR, hits⟩ := representatives hPast
  let E := ⋃ b, ⋃ h : b < a, insert (f b h).step.x (f b h).D
  have hE : E.Countable :=
    (O.countable_Iio a).biUnion (t := fun b h => insert (f b h).step.x (f b h).D)
      fun b h => (f b h).countD.insert _
  let D := E ∪ R
  have hD : D.Countable := hE.union hR
  have hex : ∃ x : X, x ∉ closure D := by
    by_contra! hdense
    exact ns ⟨D, hD, hdense⟩
  obtain ⟨x, hx⟩ := hex
  let K := {y ∈ closure D | Tracked (pastTests f) x y}
  obtain ⟨T, hT, hOpen, hRef⟩ := ref K (closedFiber isClosed_closure (pastTests f) x)
  obtain ⟨V, hV, hXV, hVH⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := x)) isClosed_closure.isOpen_compl (singleton_subset_iff.mpr hx)
  let W := (closure V)ᶜ
  have hW : IsOpen W := isClosed_closure.isOpen_compl
  have hHW : closure D ⊆ W := fun _ hy hv => hVH hv hy
  have hXW : x ∉ closure W := by
    have hWV : W ⊆ Vᶜ := compl_subset_compl.mpr subset_closure
    exact fun h => closure_minimal hWV hV.isClosed_compl h (hXV (mem_singleton x))
  let t : Step X := { x := x, H := closure D, K := K, tests := insert V (insert W T) }
  refine ⟨{ step := t, D := D, countD := hD, eqH := rfl,
            countTests := (hT.insert W).insert V }, ?_⟩
  refine { op := ?_, outside := hx, earlier := ?_, hit := ?_, fiber := rfl,
           separate := ?_, reverse := ?_, refines := ?_ }
  · intro U hU
    rcases hU with rfl | rfl | hU
    · exact hV
    · exact hW
    · exact hOpen U hU
  · intro b h
    have hsub : insert (f b h).step.x (f b h).D ⊆ D := by
      intro y hy
      exact Or.inl (mem_iUnion₂.mpr ⟨b, h, hy⟩)
    rw [(f b h).eqH]
    exact ⟨subset_closure (hsub (mem_insert _ _)),
      closure_mono ((subset_insert _ _).trans hsub)⟩
  · intro F hF hmem
    obtain ⟨y, hy, hbox⟩ := hits F hF x hmem
    exact ⟨y, subset_closure (show y ∈ D from Or.inr hy), hbox⟩
  · exact ⟨V, mem_insert _ _, hXV (mem_singleton x), disjoint_left.mpr fun _ hv hh => hVH hv hh⟩
  · exact ⟨W, Or.inr (mem_insert _ _), hHW, hXW⟩
  · intro U hU hKU
    obtain ⟨A, hA, hKA, htrack⟩ := hRef U hU hKU
    refine ⟨A, hA, hKA, ?_⟩
    intro u v huv hv
    exact htrack u v (fun B hB => huv B (Or.inr (Or.inr hB))) hv

end StepConstruction

open StepConstruction

theorem makeSystem (ns : ¬ TopologicalSpace.SeparableSpace X)
    (ref : ∀ K : Set X, IsClosed K →
      ∃ T : Set (Set X), T.Countable ∧ (∀ U ∈ T, IsOpen U) ∧ Refines T K) :
    ∃ s : O → Step X, FiberSequence s := by
  let nextStage (a : O) (f : ∀ b, b < a → Stage X) := (extendStage ns ref a f).choose
  let g : O → Stage X := wellFounded_lt.fix nextStage
  have hg (a : O) : Valid (fun b (_ : b < a) => g b) (g a).step := by
    have eq : g a = nextStage a (fun b _ => g b) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (extendStage ns ref a (fun b _ => g b)).choose_spec
  refine ⟨fun a => (g a).step, ?_⟩
  exact {
    co := fun a => (g a).countTests
    op := fun a => (hg a).op
    closedH := fun a => (g a).eqH.symm ▸ isClosed_closure
    outside := fun a => (hg a).outside
    earlier := fun b a h => (hg a).earlier b h
    hit := fun a => (hg a).hit
    fiber := fun a => (hg a).fiber
    separate := fun a => (hg a).separate
    reverse := fun a => (hg a).reverse
    refines := fun a => (hg a).refines
  }

end Squares428
