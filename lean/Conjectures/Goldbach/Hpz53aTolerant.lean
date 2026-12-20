import Mathlib

open Finset

private theorem splitChoices {C G : Finset ℕ} {k j : ℕ} (hg : G ⊆ C) (hj : j ≤ k) :
    ((C.powersetCard k).filter (fun S => (S \ G).card = j)).card =
      (C \ G).card.choose j * G.card.choose (k-j) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  have recover (U V : Finset ℕ) (hu : U ⊆ C \ G) (hv : V ⊆ G) :
      (U ∪ V) \ G = U ∧ (U ∪ V) ∩ G = V := by
    constructor <;> ext x <;> simp only [mem_sdiff, mem_inter, mem_union] <;> grind
  refine card_bij' (fun S _ => (S \ G, S ∩ G)) (fun p _ => p.1 ∪ p.2) ?_ ?_
    (fun S _ => sdiff_union_inter S G) ?_
  · intro S hs
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    obtain ⟨hsub,hk⟩ := mem_powersetCard.mp hs
    have := card_sdiff_add_card_inter S G
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by change (S ∩ G).card = k-j; omega⟩⟩
    exact fun x hx => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  · rintro ⟨U,V⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    change U ∈ _ at hu
    change V ∈ _ at hv
    obtain ⟨hu,eu⟩ := mem_powersetCard.mp hu
    obtain ⟨hv,ev⟩ := mem_powersetCard.mp hv
    have hd : Disjoint U V := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hu hx)).2 (hv hy)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hu.trans sdiff_subset)
      (hv.trans hg), ?_⟩, ?_⟩
    · change (U ∪ V).card = k
      rw [card_union_of_disjoint hd, eu, ev]
      omega
    · rw [(recover U V hu hv).1, eu]
  · rintro ⟨U,V⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    have e := recover U V (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1
    exact Prod.ext e.1 e.2

theorem Conjectures.Goldbach.Hpz53aTolerant : (by
  classical
  exact
    ∀ (R C : Finset ℕ) (G : ℕ → Finset ℕ) (w b : ℕ → ℕ) (k : ℕ),
      (∀ i ∈ R, G i ⊆ C) →
      (∑ S ∈ C.powersetCard k, ∑ i ∈ R.filter (fun i => (S \ G i).card ≤ b i), w i) =
        ∑ i ∈ R, w i * ∑ j ∈ Finset.range (min k (b i) + 1),
          (C \ G i).card.choose j * (G i).card.choose (k-j)) := by
  classical
  intro R C G w b k h
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 1
  let J := range (min k (b i) + 1)
  have e : (C.powersetCard k).filter (fun S => (S \ G i).card ≤ b i) =
      (C.powersetCard k).filter (fun S => (S \ G i).card ∈ J) := by
    apply filter_congr
    intro S hs
    have hm := card_le_card (sdiff_subset (s := S) (t := G i))
    have hk := (mem_powersetCard.mp hs).2
    rw [show J = range _ from rfl, mem_range]
    omega
  rw [e, ← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun j hj => ?_
  exact splitChoices (h i hi) (by rw [mem_range] at hj; omega)
