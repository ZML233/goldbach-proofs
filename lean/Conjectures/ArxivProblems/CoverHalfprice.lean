import Mathlib

open Finset


theorem Conjectures.ArxivProblems.CoverHalfprice : (∀ n : ℕ,
letI := Classical.propDecidable
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
∀ (B G : Finset (Finset (Fin n))) (r m : ℕ) (q : ℝ),
1 ≤ r → 0 < q → m*q ≤ 1 → (∀ A ∈ B, A.card ≤ m) →
(∀ A ∈ B, ∀ D ∈ B, A ≠ D → Disjoint A D) → ∅ ∉ G →
(∀ A ∈ B, ∀ E ∈ A.powersetCard r, hit G E) →
(∑ A ∈ B, (Nat.choose A.card r : ℝ)*q^r) ≤ ∑ T ∈ G, q^T.card) := by
  classical
  intro n hit B G r m q hr hq hmq hm hd hem he
  letI := Classical.propDecidable
  let P (A : Finset (Fin n)) := G.filter (fun T => T ⊆ A)
  have dis : (B : Set _).PairwiseDisjoint P := by
    intro A ha D hh ne
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show T ≠ ∅ from fun e => hem (e ▸ h1))
    exact disjoint_left.mp (hd A ha D hh ne) (h2 hx) ((mem_filter.mp hu).2 hx)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show B.biUnion P ⊆ G from biUnion_subset.mpr fun _ _ => filter_subset _ _)
    (f:=fun T => q^T.card) (fun _ _ _ => by positivity))
  rw [sum_biUnion dis]
  apply sum_le_sum
  intro A ha
  choose! f hf hs using (show ∀ E ∈ A.powersetCard r, ∃ T ∈ G, T ⊆ E from he A ha)
  have hp (E) (h : E ∈ A.powersetCard r) : f E ∈ P A :=
    mem_filter.mpr ⟨hf E h,(hs E h).trans (mem_powersetCard.mp h).1⟩
  have hcount : (↑(A.card.choose r) : ℝ)*q^r = ∑ E ∈ A.powersetCard r, q^r := by
    rw [sum_const,card_powersetCard,nsmul_eq_mul]
  rw [hcount,← sum_fiberwise_of_maps_to hp]
  apply sum_le_sum
  intro T ht
  let R := (A.powersetCard r).filter (fun E => f E = T)
  have hin {E} (h : E ∈ R) : T ⊆ E := (mem_filter.mp h).2 ▸ hs E (mem_filter.mp h).1
  by_cases hn : R.Nonempty
  · obtain ⟨E,hE⟩ := hn
    have hk : T.card ≤ r := (card_le_card (hin hE)).trans_eq
      (mem_powersetCard.mp (mem_filter.mp hE).1).2
    have hb : R.card ≤ m ^ (r-T.card) := by
      apply le_trans _ (Nat.pow_le_pow_left (hm A ha) (r-T.card))
      apply le_trans _ (Nat.choose_le_pow _ _)
      rw [← card_powersetCard]
      apply card_le_card_of_injOn (fun E => E \ T)
      · intro F hF
        obtain ⟨h1,h2⟩ := mem_powersetCard.mp (mem_filter.mp hF).1
        exact mem_powersetCard.mpr ⟨sdiff_subset.trans h1,by rw [card_sdiff_of_subset (hin hF),h2]⟩
      intro X hx Y hy eq
      exact (sdiff_union_of_subset (hin hx)).symm.trans
        ((congrArg (· ∪ T) eq).trans (sdiff_union_of_subset (hin hy)))
    change (∑ _ ∈ R, q^r) ≤ q^T.card
    rw [sum_const,nsmul_eq_mul]
    have hx : (R.card : ℝ) ≤ (m:ℝ)^(r-T.card) := by exact_mod_cast hb
    calc
      _ ≤ (m:ℝ)^(r-T.card)*q^r := by gcongr
      _ = ((m:ℝ)*q)^(r-T.card) * q^T.card := by
        rw [mul_pow,mul_assoc,← pow_add,Nat.sub_add_cancel hk]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hmq)
  change (∑ _ ∈ R, q^r) ≤ q^T.card
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  positivity
