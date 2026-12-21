import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitRebuild

open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

def shaftPoint {p : ℕ} [Fact p.Prime] (b : Bool) (d a : ZMod p)
    (i : Fin (p-1)) : Vert p :=
  (b, center b d + StarterSingle.nonzeroEmb p i + a)

theorem shift_wingPoint {p : ℕ} [Fact p.Prime] (b : Bool) (d a : ZMod p) (i : Fin (p-1)) :
    translate (diagonal a) (wingPoint b d i) = shaftPoint b d a i := diagonal_translate a _

theorem mem_shifted_liftWing {p : ℕ} [Fact p.Prime] (b : Bool) (d a : ZMod p)
    {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A) (e : Edge p) :
    e ∈ diagTranslate a (liftWing b d A) ↔
      ∃ i j : Fin (p-1), s(i,j) ∈ A ∧ e.1 = s(shaftPoint b d a i,shaftPoint b d a j) := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    obtain ⟨q,hq,hrep⟩ := mem_liftWing.mp hf
    have hex : ∃ i j : Fin (p-1), q=s(i,j) := by
      induction q using Sym2.inductionOn with | _ i j => exact ⟨i,j,rfl⟩
    obtain ⟨i,j,rfl⟩ := hex
    refine ⟨i,j,hq,?_⟩
    change f.1.map (translate (diagonal a)) = _
    rw [hrep,Sym2.map_mk,Sym2.map_mk,shift_wingPoint,shift_wingPoint]
  · rintro ⟨i,j,hij,he⟩
    let f : Edge p := ⟨s(wingPoint b d i,wingPoint b d j), by
      intro h
      exact hA.1 _ hij (Sym2.mk_isDiag_iff.mpr
        ((wingPoint_injective b d) (Sym2.mk_isDiag_iff.mp h)))⟩
    refine mem_map.mpr ⟨f,mem_liftWing.mpr ⟨s(i,j),hij,(Sym2.map_mk ..).symm⟩,?_⟩
    apply Subtype.ext
    change (s(wingPoint b d i,wingPoint b d j) : Sym2 (Vert p)).map (translate (diagonal a)) = _
    rw [Sym2.map_mk,shift_wingPoint,shift_wingPoint,he]

theorem mem_shifted_anchorPair {p : ℕ} [Fact p.Prime] {d a : ZMod p}
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) (e : Edge p) :
    e ∈ diagTranslate a (anchorPair d A B) ↔
      e = crossEdge a d ∨
        (∃ i j : Fin (p-1), s(i,j) ∈ A ∧ e.1 = s(shaftPoint false d a i,shaftPoint false d a j)) ∨
        (∃ i j : Fin (p-1), s(i,j) ∈ B ∧ e.1 = s(shaftPoint true d a i,shaftPoint true d a j)) := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    rcases mem_anchorPair.mp hf with rfl|h|h
    · apply Or.inl
      change edgeTranslate (diagonal a) (crossEdge 0 d) = crossEdge a d
      rw [edgeTranslate_diagonal_cross,zero_add]
    · exact Or.inr (Or.inl ((mem_shifted_liftWing false d a hA _).mp (mem_map.mpr ⟨f,h,rfl⟩)))
    · exact Or.inr (Or.inr ((mem_shifted_liftWing true d a hB _).mp (mem_map.mpr ⟨f,h,rfl⟩)))
  · rintro (rfl|h|h)
    · exact (mem_diagTranslate_cross a a d _).mpr (by
        rw [sub_self]; exact mem_anchorPair.mpr (Or.inl rfl))
    · obtain ⟨f,hf,he⟩ := mem_map.mp ((mem_shifted_liftWing false d a hA _).mpr h)
      exact mem_map.mpr ⟨f,mem_anchorPair.mpr (Or.inr (Or.inl hf)),he⟩
    · obtain ⟨f,hf,he⟩ := mem_map.mp ((mem_shifted_liftWing true d a hB _).mpr h)
      exact mem_map.mpr ⟨f,mem_anchorPair.mpr (Or.inr (Or.inr hf)),he⟩

theorem shifted_internal_unique {p : ℕ} [Fact p.Prime] {b : Bool} {d a a' : ZMod p}
    {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    {i j k l : Fin (p-1)} (hij : s(i,j) ∈ A) (hkl : s(k,l) ∈ A)
    (h : s(shaftPoint b d a i,shaftPoint b d a j) =
      s(shaftPoint b d a' k,shaftPoint b d a' l)) : a = a' := by
  have aux (k l : Fin (p-1)) (hkl : s(k,l) ∈ A)
      (h₁ : shaftPoint b d a i = shaftPoint b d a' k)
      (h₂ : shaftPoint b d a j = shaftPoint b d a' l) : a = a' := by
    have h₁' := congrArg Prod.snd h₁
    have h₂' := congrArg Prod.snd h₂
    change center b d + StarterSingle.nonzeroEmb p i + a =
      center b d + StarterSingle.nonzeroEmb p k + a' at h₁'
    change center b d + StarterSingle.nonzeroEmb p j + a =
      center b d + StarterSingle.nonzeroEmb p l + a' at h₂'
    have hd : StarterSingle.nonzeroEmb p i - StarterSingle.nonzeroEmb p j =
        StarterSingle.nonzeroEmb p k - StarterSingle.nonzeroEmb p l := by
      linear_combination h₁' - h₂'
    obtain ⟨rfl,_⟩ := StarterSingle.oriented_pair_unique hA hij hkl hd
    exact add_left_cancel h₁'
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact aux k l hkl h₁ h₂
  · exact aux l k (Sym2.eq_swap ▸ hkl) h₁ h₂

theorem shifted_cross_internal_ne {p : ℕ} [Fact p.Prime]
    {b : Bool} {d a x t : ZMod p} {i j : Fin (p-1)} :
    (crossEdge x t).val ≠ s(shaftPoint b d a i,shaftPoint b d a j) := by
  intro h
  have he := Sym2.eq_iff.mp h
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  all_goals
    have h₃ : false = b := congrArg Prod.fst h₁
    have h₄ : true = b := congrArg Prod.fst h₂
    exact Bool.false_ne_true (h₃.trans h₄.symm)

theorem shifted_opposite_wings_ne {p : ℕ} [Fact p.Prime]
    {d a b : ZMod p} {i j k l : Fin (p-1)} :
    s(shaftPoint false d a i,shaftPoint false d a j) ≠
      s(shaftPoint true d b k,shaftPoint true d b l) := by
  intro h
  rcases Sym2.eq_iff.mp h with h|h
  all_goals exact Bool.false_ne_true (congrArg Prod.fst h.1)

theorem anchor_translates_disjoint {p : ℕ} [Fact p.Prime] {d a b : ZMod p}
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) (hab : a ≠ b) :
    Disjoint (diagTranslate a (anchorPair d A B)) (diagTranslate b (anchorPair d A B)) := by
  apply Finset.disjoint_left.mpr
  intro e he₁ he₂
  rcases (mem_shifted_anchorPair hA hB e).mp he₁ with rfl|⟨i,j,hij,h₁⟩|⟨i,j,hij,h₁⟩ <;>
    rcases (mem_shifted_anchorPair hA hB _).mp he₂ with hc|⟨k,l,hkl,h₂⟩|⟨k,l,hkl,h₂⟩
  · exact hab (crossEdge_injective_left d hc)
  · exact shifted_cross_internal_ne h₂
  · exact shifted_cross_internal_ne h₂
  · exact shifted_cross_internal_ne ((congrArg Subtype.val hc).symm.trans h₁)
  · exact hab (shifted_internal_unique hA hij hkl (h₁.symm.trans h₂))
  · exact shifted_opposite_wings_ne (h₁.symm.trans h₂)
  · exact shifted_cross_internal_ne ((congrArg Subtype.val hc).symm.trans h₁)
  · exact shifted_opposite_wings_ne (h₂.symm.trans h₁)
  · exact hab (shifted_internal_unique hB hij hkl (h₁.symm.trans h₂))

theorem internal_shaft_cover {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p)
    {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    {x y : ZMod p} (hne : x ≠ y) :
    ∃ a : ZMod p, ∃ i j : Fin (p-1), s(i,j) ∈ A ∧
    s((b,x),(b,y)) = s(shaftPoint b d a i,shaftPoint b d a j) := by
  obtain ⟨i,j,hij,hd⟩ := hA.2.2.2 (x-y) (sub_ne_zero.mpr hne)
  let a := x-center b d-StarterSingle.nonzeroEmb p i
  refine ⟨a,i,j,hij,?_⟩
  have hl : (b,x) = shaftPoint b d a i := Prod.ext rfl (by
    change x = center b d + StarterSingle.nonzeroEmb p i + a
    simp [a])
  have hr : (b,y) = shaftPoint b d a j := Prod.ext rfl (by
    change y = center b d + StarterSingle.nonzeroEmb p j + a
    have h' : StarterSingle.nonzeroEmb p i-StarterSingle.nonzeroEmb p j=x-y := by
      simpa [StarterSingle.nonzeroEmb,Nat.cast_add] using hd
    dsimp [a]
    linear_combination h')
  rw [hl,hr]

end StarterTwoLayer
