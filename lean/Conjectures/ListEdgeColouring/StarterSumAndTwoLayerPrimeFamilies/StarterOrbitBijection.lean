import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitReverseFamily
open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

theorem wing_anchorPair_eq {p : ℕ} [Fact p.Prime] (b : Bool) {d : ZMod p}
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) :
    wing b d (anchorPair d A B) = if b then B else A := by
  have hHd : StarterResearch.isStarter p (if b then B else A) := by
    cases b <;> simp [hA,hB]
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,hrep⟩ := mem_wing.mp he
    have hLayer (v : Vert p) (hv : v ∈ f.1) : v.1 = b := by
      rw [hrep,Sym2.mem_map] at hv
      obtain ⟨i,-,rfl⟩ := hv
      rfl
    have hb (q : Bool) (C : Finset (Sym2 (Fin (p-1)))) (hf' : f ∈ liftWing q d C) :
        q = b := by
      have hx : ∃ v : Vert p, v ∈ f.1 := by
        induction f.val using Sym2.inductionOn with
        | _ x y => exact ⟨x,Sym2.mem_mk_left _ _⟩
      obtain ⟨v,hv⟩ := hx
      exact ((incident_liftWing hf' hv).1).symm.trans (hLayer v hv)
    have hsub (C : Finset (Sym2 (Fin (p-1)))) (h' : f ∈ liftWing b d C) : e ∈ C := by
      obtain ⟨g,hg,hg'⟩ := mem_liftWing.mp h'
      exact (Sym2.map.injective (wingPoint_injective b d)
        (hg'.symm.trans hrep)) ▸ hg
    rcases mem_anchorPair.mp hf with rfl|hl|hr
    · have h0 : false = b := hLayer (false,0) (Sym2.mem_mk_left _ _)
      have h1 : true = b := hLayer (true,0+d) (Sym2.mem_mk_right _ _)
      exact (Bool.false_ne_true (h0.trans h1.symm)).elim
    · have h := hb false A hl
      subst b
      exact hsub A hl
    · have h := hb true B hr
      subst b
      exact hsub B hr
  · intro h
    let f : Edge p := ⟨e.map (wingPoint b d), by
      intro he
      exact hHd.1 _ h ((Sym2.isDiag_map (wingPoint_injective b d)).mp he)⟩
    have h' : f ∈ liftWing b d (if b then B else A) := mem_liftWing.mpr ⟨e,h,rfl⟩
    refine mem_wing.mpr ⟨f,mem_anchorPair.mpr ?_,rfl⟩
    cases b
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

theorem diagonal_mem_rebuild_iff {p : ℕ} [Fact p.Prime]
    {Eset : Finset (Fin p)} {d t : ZMod p} {A B : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) (hB : StarterResearch.isStarter p B) :
    diagonalMatching t ∈ rebuildFamily p Eset d A B ↔
      t ∉ Eset.image (ZMod.finEquiv p) ∧ t ≠ d := by
  constructor
  · intro h
    rcases mem_rebuildFamily.mp h with ⟨e,ha,hb,he⟩|⟨a,he⟩
    · have heq := diagonalMatching_injective he
      subst e
      exact ⟨ha,hb⟩
    · have hf : ¬allFixed (diagTranslate a (anchorPair d A B)) :=
        not_fixed_of_mem_orbit (shifted_anchor_not_fixed hA hB) (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
      exact (hf (he ▸ diagonalMatching_fixed t)).elim
  · rintro ⟨ha,hb⟩
    exact mem_rebuildFamily.mpr (Or.inl ⟨t,ha,hb,rfl⟩)

theorem rebuildFamily_injective_data {p : ℕ} [Fact p.Prime] {Eset : Finset (Fin p)}
    {d d' : ZMod p} (hd : d ∉ Eset.image (ZMod.finEquiv p)) (hd' : d' ∉ Eset.image (ZMod.finEquiv p))
    {A B C D : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) (hB : StarterResearch.isStarter p B)
    (hC : StarterResearch.isStarter p C) (hD : StarterResearch.isStarter p D)
    (hEq : rebuildFamily p Eset d A B = rebuildFamily p Eset d' C D) :
    d = d' ∧ A = C ∧ B = D := by
  have heq : d=d' := by
    by_contra h
    have he : diagonalMatching d ∈ rebuildFamily p Eset d' C D :=
      (diagonal_mem_rebuild_iff hC hD).mpr ⟨hd,h⟩
    rw [← hEq] at he
    exact ((diagonal_mem_rebuild_iff hA hB).mp he).2 rfl
  subst d'
  have he : anchorPair d A B ∈ rebuildFamily p Eset d C D := by
    rw [← hEq]
    exact mem_rebuildFamily.mpr (Or.inr ⟨0,(diagTranslate_zero _).symm⟩)
  obtain ⟨a,ha⟩ : ∃ a : ZMod p, anchorPair d A B = diagTranslate a (anchorPair d C D) := by
    rcases mem_rebuildFamily.mp he with ⟨t,-,-,ht⟩|hh
    · exact (shifted_anchor_not_fixed hA hB (ht.symm ▸ diagonalMatching_fixed t)).elim
    · exact hh
  have ha0 : a = 0 := by
    have h : crossEdge 0 d ∈ diagTranslate a (anchorPair d C D) :=
      ha ▸ mem_anchorPair.mpr (Or.inl rfl)
    rcases (mem_shifted_anchorPair hC hD _).mp h with h'|⟨i,j,_,h'⟩|⟨i,j,_,h'⟩
    · exact (crossEdge_injective_left d h').symm
    · exact (shifted_cross_internal_ne h').elim
    · exact (shifted_cross_internal_ne h').elim
  rw [ha0,diagTranslate_zero] at ha
  refine ⟨rfl, ?_,?_⟩
  · simpa only [wing_anchorPair_eq _ hA hB,wing_anchorPair_eq _ hC hD,Bool.false_eq_true,ite_false]
      using congrArg (wing false d) ha
  · simpa only [wing_anchorPair_eq _ hA hB,wing_anchorPair_eq _ hC hD,ite_true]
      using congrArg (wing true d) ha

abbrev StarterSet (p : ℕ) := {A : Finset (Sym2 (Fin (p-1))) // StarterResearch.isStarter p A}
abbrev SurvivingOffsets (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) :=
  {d : ZMod p // d ∉ Eset.image (ZMod.finEquiv p)}
abbrev StarterData (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) :=
  SurvivingOffsets p Eset × StarterSet p × StarterSet p

def validDiagonalFamily (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p))
    (F : Finset (Finset (Edge p))) : Prop :=
  let S := (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding
  F.card = 2*p-1-Eset.card ∧ F.biUnion id = S ∧
    (∀ M∈F, perfect M ∧ M ⊆ S) ∧ (∀ M∈F, ∀ N∈F, M ≠ N → Disjoint M N) ∧
    ∀ a : ZMod p, familyImage (diagonal a) F = F

abbrev DiagonalFamilies (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) :=
  {F : Finset (Finset (Edge p)) // validDiagonalFamily p Eset F}

noncomputable def packData (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p))
    (D : StarterData p Eset) : DiagonalFamilies p Eset :=
  ⟨rebuildFamily p Eset D.1 D.2.1 D.2.2,
    rebuildFamily_valid p Eset _ D.1.2 D.2.1.2 D.2.2.2⟩

noncomputable def diagonalFamilyEquiv (p : ℕ) [Fact p.Prime] (ho : Odd p) (Eset : Finset (Fin p))
    (hE : Eset.card ≤ p-1) : StarterData p Eset ≃ DiagonalFamilies p Eset := by
  apply Equiv.ofBijective (packData p Eset)
  constructor
  · intro X Y h
    have hh := rebuildFamily_injective_data X.1.2 Y.1.2 X.2.1.2 X.2.2.2 Y.2.1.2 Y.2.2.2
      (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext hh.1) (Prod.ext (Subtype.ext hh.2.1) (Subtype.ext hh.2.2))
  · intro F
    obtain ⟨hcard,hunion,hAll,hDis,hFix⟩ := F.2
    obtain ⟨d,N,hNF,hd,ha,hOnly,hCols,hShape,hL,hR⟩ :=
      deleted_factorization_has_anchored_starters p ho Eset hE F hcard hFix hAll hunion hDis
    let D : StarterData p Eset := (⟨d,hd⟩,⟨wing false d N,hL⟩,⟨wing true d N,hR⟩)
    refine ⟨D,Subtype.ext ?_⟩
    change rebuildFamily p Eset d (wing false d N) (wing true d N) = F.val
    ext M
    rw [mem_rebuildFamily,anchorPair_extract_inverse (hAll _ hNF).1 ha hL hR]
    exact (hShape M).symm

@[simp] theorem diagonalFamilyEquiv_val (p : ℕ) [Fact p.Prime] (ho : Odd p) (Eset : Finset (Fin p))
    (hE : Eset.card ≤ p-1) (D : StarterData p Eset) :
    (diagonalFamilyEquiv p ho Eset hE D).val = rebuildFamily p Eset D.1 D.2.1 D.2.2 := rfl

end StarterTwoLayer
