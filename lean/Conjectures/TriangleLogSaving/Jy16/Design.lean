import Mathlib

open Finset
namespace PositiveCollision

abbrev Cut := Finset ℕ
abbrev Rows := Finset Cut

structure Design (D : Cut) (F : Rows) : Prop where
  size : F.card = D.card
  data : ∀ U ∈ F, U ⊆ D ∧ U.card = 4
  deg : ∀ x ∈ D, (F.filter fun U => x ∈ U).card = 4
  linear : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → (U ∩ V).card ≤ 1
  faithful : ∀ z : ℕ → ℝ, (∀ U ∈ F, ∑ x ∈ U, z x = 0) → ∀ x ∈ D, z x = 0

def Possible (D : Cut) := ∃ F, Design D F

theorem relabel {A D : Cut} (h : Possible A) (hc : A.card = D.card) : Possible D := by
  classical
  obtain ⟨F, hF⟩ := h
  let e : {x // x ∈ A} ≃ {x // x ∈ D} := equivOfCardEq hc
  let f := Equiv.extendSubtype e
  have hd : A.image f = D := by
    refine eq_of_subset_of_card_le ?_ ?_
    · exact image_subset_iff.mpr fun x hx => e.extendSubtype_mem x hx
    · rw [card_image_of_injective _ f.injective,hc]
  have mem (x : ℕ) (U : Cut) : f x ∈ U.image f ↔ x ∈ U := by
    simp [mem_image,f.injective.eq_iff]
  have inj := image_injective f.injective
  refine ⟨F.image (image f), ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj,hF.size,hc]
  · intro V hV
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hV
    exact ⟨(image_mono f (hF.data U hu).1).trans hd.subset,
      (card_image_of_injective _ f.injective).trans (hF.data U hu).2⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hd.symm ▸ hy : y ∈ A.image f)
    rw [filter_image,card_image_of_injective _ inj]
    simp only [mem,hF.deg x hx]
  · intro U hU V hV ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hV
    rw [← image_inter _ _ f.injective,card_image_of_injective _ f.injective]
    exact hF.linear u hu v hv (fun eq => ne (congrArg (image f) eq))
  · intro z hz y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hd.symm ▸ hy : y ∈ A.image f)
    refine hF.faithful (z ∘ f) ?_ x hx
    intro U hu
    simpa only [sum_image f.injective.injOn,Function.comp_apply] using
      hz (image f U) (mem_image_of_mem _ hu)

theorem Design.join {A B : Cut} {F G : Rows} (a : Design A F) (b : Design B G)
    (h : Disjoint A B) : Design (A ∪ B) (F ∪ G) := by
  have sep (U : Cut) (hu : U ∈ F) (V : Cut) (hv : V ∈ G) : Disjoint U V :=
    h.mono (a.data U hu).1 (b.data V hv).1
  have fg : Disjoint F G := by
    refine disjoint_left.mpr fun U hu hv => ?_
    have ez := disjoint_self.mp (sep U hu U hv)
    have : U.card = 0 := card_eq_zero.mpr ez
    exact (by omega : 0 ≠ 4) (this.symm.trans (a.data U hu).2)
  constructor
  · rw [card_union_of_disjoint fg,card_union_of_disjoint h,a.size,b.size]
  · intro U hu
    rcases mem_union.mp hu with h₁|h₂
    · exact ⟨(a.data U h₁).1.trans subset_union_left,(a.data U h₁).2⟩
    · exact ⟨(b.data U h₂).1.trans subset_union_right,(b.data U h₂).2⟩
  · intro x hx
    rw [filter_union]
    rcases mem_union.mp hx with h₁|h₂
    · have g : (G.filter fun U => x ∈ U) = ∅ := filter_eq_empty_iff.mpr fun U u mem =>
        disjoint_left.mp h h₁ ((b.data U u).1 mem)
      rw [g,union_empty,a.deg x h₁]
    · have f : (F.filter fun U => x ∈ U) = ∅ := filter_eq_empty_iff.mpr fun U u mem =>
        disjoint_left.mp h ((a.data U u).1 mem) h₂
      rw [f,empty_union,b.deg x h₂]
  · intro U hu V hv ne
    rcases mem_union.mp hu with u|u <;> rcases mem_union.mp hv with v|v
    · exact a.linear _ u _ v ne
    · rw [disjoint_iff_inter_eq_empty.mp (sep U u V v)]; simp
    · rw [disjoint_iff_inter_eq_empty.mp (sep V v U u).symm]; simp
    · exact b.linear _ u _ v ne
  · intro z hz x hx
    rcases mem_union.mp hx with ha|hb
    · exact a.faithful z (fun U u => hz _ (mem_union_left _ u)) _ ha
    · exact b.faithful z (fun U u => hz _ (mem_union_right _ u)) _ hb

theorem combine {A B D : Cut} (a : Possible A) (b : Possible B)
    (hc : A.card + B.card = D.card) : Possible D := by
  obtain ⟨T,td,ct⟩ := exists_subset_card_eq (show A.card ≤ D.card by omega)
  obtain ⟨F,hf⟩ := relabel a ct.symm
  obtain ⟨G,hg⟩ := relabel (D := D \ T) b (by rw [card_sdiff_of_subset td,ct]; omega)
  exact ⟨G ∪ F, sdiff_union_of_subset td ▸ hg.join hf (by exact sdiff_disjoint)⟩

end PositiveCollision
