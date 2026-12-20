import Mathlib.Data.Nat.Choose.Sum

open Finset

theorem Conjectures.Goldbach.Hpz32vLiftRisk : (by
  classical
  exact
    ∀ (Q Z M : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ) (k : ℕ),
      let N := fun (V : Finset ℕ) =>
        ((V.powersetCard k).filter (fun Y => Y.image f = Z)).card
      let U := M.filter (fun t => ∀ r ∈ Z, ¬ ((Q.filter (fun q => f q = r)) ⊆ A t))
      (((Q.powersetCard k).filter (fun Y => Y.image f = Z ∧
        ∀ t ∈ M, (Y ∩ A t).Nonempty)).card : ℤ) =
        ∑ J ∈ U.powerset, (-1 : ℤ)^J.card * (N (Q \ J.biUnion A) : ℤ)) := by
  classical
  intro Q Z M A f k
  let B := (Q.powersetCard k).filter (fun Y => Y.image f = Z)
  let U := M.filter (fun t => ∀ r ∈ Z, ¬ ((Q.filter (fun q => f q = r)) ⊆ A t))
  let bad (Y : Finset ℕ) := M.filter (fun t => ¬ (Y ∩ A t).Nonempty)
  have hu : ∀ Y ∈ B, bad Y ⊆ U := by
    intro Y hy t ht
    obtain ⟨hq,hz⟩ := mem_filter.mp hy
    obtain ⟨hm,hno⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hm, ?_⟩
    intro r hr hs
    rw [← hz] at hr
    obtain ⟨q,hq',hf⟩ := mem_image.mp hr
    exact hno ⟨q,mem_inter.mpr ⟨hq',hs (mem_filter.mpr ⟨(mem_powersetCard.mp hq).1 hq',hf⟩)⟩⟩
  have hgood : B.filter (fun Y => bad Y = ∅) =
      (Q.powersetCard k).filter (fun Y => Y.image f = Z ∧ ∀ t ∈ M, (Y ∩ A t).Nonempty) := by
    ext Y
    simp only [B, bad, mem_filter, filter_eq_empty_iff, not_not, and_assoc]
  have hcount : ∀ J ∈ U.powerset, B.filter (fun Y => J ⊆ bad Y) =
      ((Q \ J.biUnion A).powersetCard k).filter (fun Y => Y.image f = Z) := by
    intro J hj
    have hm : J ⊆ M := (mem_powerset.mp hj).trans (filter_subset _ M)
    ext Y
    simp only [B, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hy,hk⟩,hz⟩,hs⟩
      refine ⟨⟨?_,hk⟩,hz⟩
      intro q hq
      refine mem_sdiff.mpr ⟨hy hq,?_⟩
      intro h
      obtain ⟨t,ht,ha⟩ := mem_biUnion.mp h
      exact (mem_filter.mp (hs ht)).2 ⟨q,mem_inter.mpr ⟨hq,ha⟩⟩
    · rintro ⟨⟨hy,hk⟩,hz⟩
      refine ⟨⟨⟨hy.trans sdiff_subset,hk⟩,hz⟩,?_⟩
      intro t ht
      refine mem_filter.mpr ⟨hm ht,?_⟩
      rintro ⟨q,hq⟩
      obtain ⟨h1,h2⟩ := mem_inter.mp hq
      exact (mem_sdiff.mp (hy h1)).2 (mem_biUnion.mpr ⟨t,ht,h2⟩)
  dsimp only
  rw [← hgood, natCast_card_filter]
  calc
    _ = ∑ Y ∈ B, ∑ J ∈ U.powerset, if J ⊆ bad Y then (-1 : ℤ)^J.card else 0 := by
      refine sum_congr rfl fun Y hy => ?_
      have he : U.powerset.filter (fun J => J ⊆ bad Y) = (bad Y).powerset := by
        ext J
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (hu Y hy),h⟩⟩
      rw [← sum_filter, he, sum_powerset_neg_one_pow_card]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun J hj => ?_
      rw [← sum_filter,hcount J hj,sum_const,nsmul_eq_mul,mul_comm]
