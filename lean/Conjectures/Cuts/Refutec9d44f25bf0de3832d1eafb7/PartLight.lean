import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private def equalPairs {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) :
    Finset (α × α) :=
  (s ×ˢ s).filter fun z => f z.1 = f z.2

private theorem card_sq_le_pairs {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card ^ 2 ≤ (equalPairs s f).card * (s.image f).card := by
  let fiber := fun b => s.filter fun a => f a = b
  have hsum : s.card = ∑ b ∈ s.image f, (fiber b).card :=
    card_eq_sum_card_fiberwise (f := f) fun _ ha => mem_image_of_mem f ha
  have hpairs : (equalPairs s f).card = ∑ b ∈ s.image f, (fiber b).card ^ 2 := by
    have hmap : Set.MapsTo (fun z : α × α => f z.1)
        (equalPairs s f : Set (α × α)) (s.image f) := by
      intro z hz
      exact mem_image_of_mem f (mem_product.mp (mem_filter.mp hz).1).1
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun b _ => ?_
    rw [sq, ← card_product]
    apply congrArg Finset.card
    ext z
    simp only [equalPairs, fiber, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hc⟩, heq⟩, hb⟩
      exact ⟨⟨ha, hb⟩, hc, heq.symm.trans hb⟩
    · rintro ⟨⟨ha, hb⟩, hc, hd⟩
      exact ⟨⟨⟨ha, hc⟩, hb.trans hd.symm⟩, hb⟩
  rw [hsum, hpairs, Nat.mul_comm]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (s.image f) 1 (fun b => (fiber b).card)

private def rowPair (p : E × E) : V × V := (row p.1, row p.2)

private theorem card_rowPairs (L : Finset E) (R : ℕ)
    (hl : ∀ i ∈ L.image row,
      ((L.filter fun e => ∃ f ∈ L, row f = i ∧ col f = col e).image row).card ≤ R) :
    ((equalPairs L col).image rowPair).card ≤ (L.image row).card * R := by
  let rows := fun i => (L.filter fun e => ∃ f ∈ L, row f = i ∧ col f = col e).image row
  let block := fun i => ({i} : Finset V) ×ˢ rows i
  have hsub : (equalPairs L col).image rowPair ⊆ (L.image row).biUnion block := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hp, heq⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    refine mem_biUnion.mpr ⟨row p.1, mem_image_of_mem row ha, ?_⟩
    refine mem_product.mpr ⟨mem_singleton_self _, mem_image_of_mem row ?_⟩
    exact mem_filter.mpr ⟨hb, p.1, ha, rfl, heq⟩
  calc
    _ ≤ ∑ i ∈ L.image row, (block i).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ L.image row, R := by
      refine sum_le_sum fun i hi => ?_
      simpa only [block, card_product, card_singleton, one_mul] using
        (show (rows i).card ≤ R from hl i hi)
    _ = _ := by simp

private theorem card_pairs_le_walks (F L : Finset E) (hs : L ⊆ F) :
    (equalPairs (equalPairs L col) rowPair).card ≤ (walks F).card := by
  let turn := fun z : (E × E) × (E × E) => (z.1, z.2.swap)
  refine card_le_card_of_injOn turn ?_ ?_
  · intro z hz
    obtain ⟨hp, hr⟩ := mem_filter.mp hz
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨ha, hc₁⟩ := mem_filter.mp h₁
    obtain ⟨hb, hc₂⟩ := mem_filter.mp h₂
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hs ha₁, hs ha₂⟩,
      mem_product.mpr ⟨hs hb₂, hs hb₁⟩⟩, ?_⟩
    exact ⟨hc₁, congrArg Prod.snd hr, hc₂.symm, (congrArg Prod.fst hr).symm⟩
  · intro z _ y _ h
    exact congrArg turn h

theorem light (F : Finset E) (L : Finset E) (R : ℕ) (hs : L ⊆ F) (hl : ∀ i ∈ L.image row, ((L.filter fun e => ∃ f ∈ L, row f = i ∧ col f = col e).image row).card ≤ R) :
 L.card ^ 4 ≤ (walks F).card * (F.image row).card * R * (F.image col).card ^ 2 := by
  have hrow := (card_rowPairs L R hl).trans
    (Nat.mul_le_mul_right R (card_le_card (image_mono (f := row) hs)))
  have hcol := (card_sq_le_pairs L col).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_mono (f := col) hs)))
  have hwalk := (card_sq_le_pairs (equalPairs L col) rowPair).trans
    (Nat.mul_le_mul (card_pairs_le_walks F L hs) hrow)
  calc
    L.card ^ 4 = (L.card ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ ((equalPairs L col).card * (F.image col).card) ^ 2 := Nat.pow_le_pow_left hcol 2
    _ = (equalPairs L col).card ^ 2 * (F.image col).card ^ 2 := mul_pow _ _ _
    _ ≤ _ := by
      rw [Nat.mul_assoc (walks F).card (F.image row).card R]
      exact Nat.mul_le_mul_right _ hwalk

end Mx
