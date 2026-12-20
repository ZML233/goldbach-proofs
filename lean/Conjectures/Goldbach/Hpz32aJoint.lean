import Mathlib.Data.Nat.Choose.Sum

open Finset

theorem Conjectures.Goldbach.Hpz32aJoint : (by
  classical
  exact
    ∀ (M Q : Finset ℕ) (A : ℕ → Finset ℕ) (d k : ℕ), d ≤ k →
      let F := (Q.powersetCard k).filter (fun X : Finset ℕ => ∀ t ∈ M, (X ∩ A t).Nonempty)
      let R := fun J : Finset ℕ => Q \ J.biUnion A
      (∑ D ∈ Q.powersetCard d, ((F.filter (fun X => D ⊆ X)).card : ℤ)^2) =
        ∑ J ∈ M.powerset, ∑ K ∈ M.powerset, (-1 : ℤ)^(J.card + K.card) *
          ((R J ∩ R K).card.choose d : ℤ) *
          (Nat.choose ((R J).card - d) (k-d) : ℤ) *
          (Nat.choose ((R K).card - d) (k-d) : ℤ)) := by
  classical
  intro M Q A d k hdk
  let F := (Q.powersetCard k).filter (fun X : Finset ℕ => ∀ t ∈ M, (X ∩ A t).Nonempty)
  let R := fun J : Finset ℕ => Q \ J.biUnion A
  let c (J : Finset ℕ) := (-1 : ℤ)^J.card * (Nat.choose ((R J).card - d) (k-d) : ℤ)
  let W (D J : Finset ℕ) := if D ⊆ R J then c J else 0
  have hexp : ∀ D ∈ Q.powersetCard d, ((F.filter (fun X => D ⊆ X)).card : ℤ) =
      ∑ J ∈ M.powerset, W D J := by
    intro D hD
    have hd := (mem_powersetCard.mp hD).2
    let B := (Q.powersetCard k).filter (fun X => D ⊆ X)
    let bad (Y : Finset ℕ) := M.filter (fun t => ¬ (Y ∩ A t).Nonempty)
    have hgood : B.filter (fun Y => bad Y = ∅) = F.filter (fun X => D ⊆ X) := by
      ext Y
      simp only [B,F,bad,mem_filter,filter_eq_empty_iff,not_not,and_assoc]
      exact and_congr_right (fun _ => and_comm)
    have hcount : ∀ J ∈ M.powerset, B.filter (fun Y => J ⊆ bad Y) =
        ((R J).powersetCard k).filter (fun Y => D ⊆ Y) := by
      intro J hj
      have hm := mem_powerset.mp hj
      ext Y
      simp only [B,R,mem_filter,mem_powersetCard]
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
    rw [← hgood, natCast_card_filter]
    calc
      _ = ∑ Y ∈ B, ∑ J ∈ M.powerset, if J ⊆ bad Y then (-1 : ℤ)^J.card else 0 := by
        refine sum_congr rfl fun Y _ => ?_
        have he : M.powerset.filter (fun J => J ⊆ bad Y) = (bad Y).powerset := by
          ext J
          simp only [mem_filter,mem_powerset]
          exact ⟨And.right, fun h => ⟨h.trans (filter_subset _ M),h⟩⟩
        rw [← sum_filter, he, sum_powerset_neg_one_pow_card]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun J hj => ?_
        rw [← sum_filter,hcount J hj,sum_const,nsmul_eq_mul,mul_comm]
        by_cases hs : D ⊆ R J
        · rw [card_filter_powersetCard_subset D (R J) k hs (by rw [hd]; exact hdk),hd]
          simp only [W,if_pos hs,c]
        · have hz : ((R J).powersetCard k).filter (fun Y => D ⊆ Y) = ∅ :=
            filter_eq_empty_iff.mpr (fun _ hm h => hs (h.trans (mem_powersetCard.mp hm).1))
          simp [hz,W,hs]
  dsimp only
  calc
    _ = ∑ D ∈ Q.powersetCard d, ∑ J ∈ M.powerset, ∑ K ∈ M.powerset, W D J * W D K := by
      refine sum_congr rfl fun D hD => ?_
      rw [hexp D hD, sq, sum_mul]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun K _ => ?_
      have he : ∀ D : Finset ℕ, W D J * W D K =
          if D ⊆ R J ∩ R K then c J * c K else 0 := by
        intro D
        have hiff : D ⊆ R J ∩ R K ↔ D ⊆ R J ∧ D ⊆ R K :=
          ⟨fun h => ⟨h.trans inter_subset_left,h.trans inter_subset_right⟩,
           fun h => subset_inter h.1 h.2⟩
        by_cases hj : D ⊆ R J <;> by_cases hk : D ⊆ R K <;> simp [W,hiff,hj,hk]
      have hset : (Q.powersetCard d).filter (fun D => D ⊆ R J ∩ R K) =
          (R J ∩ R K).powersetCard d := by
        ext D
        simp only [mem_filter,mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (inter_subset_left.trans sdiff_subset),h.2⟩,h.1⟩⟩
      simp only [he]
      rw [← sum_filter,hset,sum_const,nsmul_eq_mul,card_powersetCard]
      dsimp only [c,R]
      rw [pow_add]
      ring
