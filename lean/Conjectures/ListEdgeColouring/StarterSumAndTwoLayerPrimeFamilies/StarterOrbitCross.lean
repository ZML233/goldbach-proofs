import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterDiagonalMatching

open Finset
open scoped Classical
namespace StarterTwoLayer

noncomputable def diagTranslate {p : ℕ} (a : ZMod p) (M : Finset (Edge p)) : Finset (Edge p) :=
  M.map (edgeTranslate (diagonal a)).toEmbedding

theorem crossEdge_injective_left {p : ℕ} (d : ZMod p) :
    Function.Injective (fun x : ZMod p=>crossEdge x d) := by
  intro x y h
  have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h' with hq|hq
  · exact congrArg Prod.snd hq.1
  · exact False.elim (Bool.false_ne_true (congrArg Prod.fst hq.1))

theorem mem_diagTranslate_cross {p : ℕ} (a x d : ZMod p) (M : Finset (Edge p)) :
    crossEdge x d∈diagTranslate a M ↔ crossEdge (x-a) d∈M := by
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := mem_map.mp h
    have heq : (edgeTranslate (diagonal a)) e=(edgeTranslate (diagonal a)) (crossEdge (x-a) d) := by
      rw [edgeTranslate_diagonal_cross,sub_add_cancel]
      exact eq
    exact (edgeTranslate (diagonal a)).injective heq ▸ he
  · intro h
    refine mem_map.mpr ⟨crossEdge (x-a) d,h,?_⟩
    change (edgeTranslate (diagonal a)) (crossEdge (x-a) d)=crossEdge x d
    rw [edgeTranslate_diagonal_cross,sub_add_cancel]

/-- Any representative of the remaining orbit contains exactly one of the
surviving cross-column d edges. All translates are certified disjoint. -/
theorem unique_cross_column {p : ℕ} (M : Finset (Edge p)) (d : ZMod p)
    (hsep : ∀ a b : ZMod p, a≠b → Disjoint (diagTranslate a M) (diagTranslate b M))
    (hcover : ∃ a : ZMod p, crossEdge 0 d∈diagTranslate a M) :
    ∃! x : ZMod p, crossEdge x d∈M := by
  obtain ⟨a,ha⟩ := hcover
  let x := 0-a
  have hx : crossEdge x d∈M := (mem_diagTranslate_cross a 0 d M).mp ha
  refine ⟨x,hx,?_⟩
  intro y hy
  by_contra zn
  let b := y-x
  have hb : 0≠b := fun h=>zn (sub_eq_zero.mp h.symm)
  have left : crossEdge y d∈diagTranslate 0 M := by
    apply (mem_diagTranslate_cross _ _ _ _).mpr
    simpa using hy
  have right : crossEdge y d∈diagTranslate b M := by
    apply (mem_diagTranslate_cross _ _ _ _).mpr
    convert hx using 1
    dsimp [b]
    abel_nf
  exact Finset.disjoint_left.mp (hsep 0 b hb) left right

theorem unique_anchoring_shift {p : ℕ} (M : Finset (Edge p)) (d : ZMod p)
    (hsep : ∀ a b : ZMod p, a≠b → Disjoint (diagTranslate a M) (diagTranslate b M))
    (hcover : ∃ a : ZMod p, crossEdge 0 d∈diagTranslate a M) :
    ∃! a : ZMod p, crossEdge 0 d∈diagTranslate a M := by
  obtain ⟨a,ha⟩ := hcover
  refine ⟨a,ha,fun b hb=>?_⟩
  by_contra ne
  exact Finset.disjoint_left.mp (hsep b a ne) hb ha

/-- In a represented leftover orbit there is a unique anchored matching.
If the only surviving cross column is d, then that matching's only cross
edge is (0,d), before removing the anchor to recover the two starters. -/
theorem anchored_cross_only {p : ℕ} [NeZero p] (M : Finset (Edge p)) (d : ZMod p)
    (hsep : ∀ a b : ZMod p, a≠b → Disjoint (diagTranslate a M) (diagTranslate b M))
    (hcover : ∃ a : ZMod p, crossEdge 0 d∈diagTranslate a M)
    (hcol : ∀ a x t : ZMod p, crossEdge x t∈diagTranslate a M → t=d) :
    ∃ a : ZMod p, crossEdge 0 d∈diagTranslate a M ∧
      (∀ b : ZMod p, crossEdge 0 d∈diagTranslate b M → b=a) ∧
      (∀ x t : ZMod p, crossEdge x t∈diagTranslate a M → x=0 ∧ t=d) := by
  obtain ⟨a,ha,uniq⟩ := unique_anchoring_shift M d hsep hcover
  refine ⟨a,ha,uniq,?_⟩
  intro x t ht
  have hd := hcol a x t ht
  subst t
  have w0 := (mem_diagTranslate_cross a 0 d M).mp ha
  have wx := (mem_diagTranslate_cross a x d M).mp ht
  obtain ⟨v,hv,unique⟩ := unique_cross_column M d hsep hcover
  have hright := (unique _ wx).trans (unique _ w0).symm
  exact ⟨sub_left_inj.mp hright,rfl⟩

end StarterTwoLayer
