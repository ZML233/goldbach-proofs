import Mathlib
import Conjectures.LogRank.FlowCut
theorem bestPair {t : ℕ} (P N : Finset (Fin t)) (F : Finset (Finset (Fin t))) (he : P.card = N.card) (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) : ∃ f : ↥P ≃ ↥N, ∀ S ∈ F, ∀ i j : ↥P, i.val ∉ S → (f i).val ∈ S → j.val ∈ S → (f j).val ∈ S := by
  classical
  let v (T : Finset (Fin t)) (x : ↥P) (y : ↥N) : ℕ :=
    if x.val ∈ T then (if y.val ∈ T then 1 else 0) else 0
  let score (f : ↥P ≃ ↥N) (T : Finset (Fin t)) := ∑ x : ↥P, v T x (f x)
  let f₀ : ↥P ≃ ↥N := Fintype.equivOfCardEq (by simpa using he)
  obtain ⟨f,_,maximal⟩ := Finset.exists_max_image Finset.univ
    (fun e : ↥P ≃ ↥N => ∑ T ∈ F, score e T) ⟨f₀,Finset.mem_univ _⟩
  refine ⟨f,?_⟩
  intro S hs i j hi hfi hj
  by_contra hfj
  have ji : j ≠ i := fun e => hi (e ▸ hj)
  let g := (Equiv.swap i j).trans f
  let B := (Finset.univ.erase i).erase j
  have eq (T : Finset (Fin t)) (e : ↥P ≃ ↥N) : score e T =
      v T i (e i) + (v T j (e j) + ∑ x ∈ B, v T x (e x)) := by
    unfold B score
    rw [Finset.add_sum_erase _ (fun x : ↥P => v T x (e x)) (Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩),
      Finset.add_sum_erase _ (fun x : ↥P => v T x (e x)) (Finset.mem_univ i)]
  have changeScore (T : Finset (Fin t)) : score g T =
      v T i (f j) + (v T j (f i) + ∑ x ∈ B, v T x (f x)) := by
    rw [eq]
    have same : (∑ x ∈ B, v T x (g x)) = ∑ x ∈ B, v T x (f x) := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨a,h⟩ := Finset.mem_erase.mp hx
      have b := (Finset.mem_erase.mp h).1
      simp only [g,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne b a]
    rw [same]
    simp [g]
  apply (not_lt_of_ge (maximal g (Finset.mem_univ _)))
  apply Finset.sum_lt_sum
  · intro T ht
    rw [changeScore,eq]
    rcases hl S hs T ht with h|h|h
    · have a := Finset.disjoint_left.mp h hj
      have b := Finset.disjoint_left.mp h hfi
      simp only [v,if_neg a,if_neg b]
      split_ifs <;> omega
    · simp only [v,if_pos (h hj),if_pos (h hfi)]
      split_ifs <;> omega
    · have a : i.val ∉ T := fun u => hi (h u)
      have b : (f j).val ∉ T := fun u => hfj (h u)
      simp only [v,if_neg a,if_neg b]
      split_ifs <;> omega
  · refine ⟨S,hs,?_⟩
    rw [changeScore,eq]
    simp [v,hi,hj,hfi,hfj]

open Finset in
theorem laminarPair {t : ℕ} (P N : Finset (Fin t)) (F : Finset (Finset (Fin t)))
    (he : P.card = N.card) (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    ∃ f : ↥P ≃ ↥N, ∀ (H : Finset (Fin t)) (G : Finset (Finset (Fin t))), G ⊆ F →
    let U := G.biUnion id
    (Finset.univ.filter fun i : ↥P => i.val ∉ H ∧ (f i).val ∈ H).card ≤
      (∑ S ∈ G, ((S ∩ N).card - (S ∩ P).card)) + ((H ∩ N) \ U).card + ((U ∩ P) \ H).card := by
  classical
  obtain ⟨f,hf⟩ := bestPair P N F he hl
  refine ⟨f,?_⟩
  intro H G hG U
  let C := fun S : Finset (Fin t) => univ.filter fun i : ↥P => i.val ∉ S ∧ (f i).val ∈ S
  have inj : Function.Injective (fun i : ↥P => (f i).val) :=
    Subtype.val_injective.comp f.injective
  have hc : ∀ S ∈ G, (C S).card ≤ (S ∩ N).card - (S ∩ P).card := by
    intro S hS
    by_cases h : (C S).Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
      let T := univ.filter fun j : ↥P => j.val ∈ S
      have ht : T.card = (S ∩ P).card := by
        rw [← card_image_of_injective T Subtype.val_injective]
        congr 1
        ext x
        constructor
        · intro h
          obtain ⟨j,hj,rfl⟩ := mem_image.mp h
          exact mem_inter.mpr ⟨(mem_filter.mp hj).2,j.property⟩
        · intro h
          obtain ⟨hs,hp⟩ := mem_inter.mp h
          exact mem_image.mpr ⟨⟨x,hp⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
      have dis : Disjoint (C S) T := by
        exact disjoint_left.mpr fun j hj hj' => (mem_filter.mp hj).2.1 (mem_filter.mp hj').2
      have sub : (C S ∪ T).image (fun j => (f j).val) ⊆ S ∩ N := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        refine mem_inter.mpr ⟨?_,(f j).property⟩
        rcases mem_union.mp hj with h|h
        · exact (mem_filter.mp h).2.2
        · exact hf S (hG hS) i j ha hb (mem_filter.mp h).2
      have := card_le_card sub
      rw [card_image_of_injective _ inj,card_union_of_disjoint dis,ht] at this
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  let X := univ.filter fun i : ↥P => (f i).val ∈ (H ∩ N) \ U
  let Y := univ.filter fun i : ↥P => i.val ∈ (U ∩ P) \ H
  have hx : X.card ≤ ((H ∩ N) \ U).card := by
    rw [← card_image_of_injective X inj]
    apply card_le_card
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  have hy : Y.card ≤ ((U ∩ P) \ H).card := by
    rw [← card_image_of_injective Y Subtype.val_injective]
    apply card_le_card
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  have sub : C H ⊆ G.biUnion C ∪ X ∪ Y := by
    intro i hi
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    by_cases h : i.val ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨h,i.property⟩,ha⟩⟩)
    apply mem_union_left
    by_cases hn : (f i).val ∈ U
    · obtain ⟨S,hS,hs⟩ := mem_biUnion.mp hn
      exact mem_union_left _ (mem_biUnion.mpr ⟨S,hS,mem_filter.mpr
        ⟨mem_univ _,fun he => h (mem_biUnion.mpr ⟨S,hS,he⟩),hs⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨hb,(f i).property⟩,hn⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ hy
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_biUnion_le.trans (Finset.sum_le_sum hc)) hx

theorem Conjectures.LogRank.RouteLaminar : (by
  classical
  exact
    ∀ (m n t d : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
        (A : Fin t → Finset (Fin m)) (B : Fin t → Finset (Fin n)) (neg : Fin t → Bool)
        (F : Finset (Finset (Fin t))),
      let N := Finset.univ.filter fun i => neg i = true
      let P := Finset.univ.filter fun i => neg i = false
      let H := fun (i : Fin m) (j : Fin n) => Finset.univ.filter fun k => i ∈ A k ∧ j ∈ B k
      P.card = N.card →
      (∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) →
      (∀ i j, M i j = 0 ∨ M i j = 1) →
      (∀ i j, M i j = ∑ k ∈ H i j, (if neg k then (-1 : ℝ) else 1)) →
      (∀ i j, ∃ G ⊆ F, let U := G.biUnion id;
                        (∑ S ∈ G, ((S ∩ N).card - (S ∩ P).card)) +
                        ((H i j ∩ N) \ U).card + ((U ∩ P) \ H i j).card ≤ d) →
      ∃ u : ℕ, u ≤ 2^(64*(d+1)^3*(1+Nat.log 2 (4*P.card))^2) ∧
        ∃ (X : Fin u → Finset (Fin m)) (Y : Fin u → Finset (Fin n)) (color : Fin u → ℝ),
          (∀ i j, ∃! k, i ∈ X k ∧ j ∈ Y k) ∧
          ∀ k, ∀ i ∈ X k, ∀ j ∈ Y k, M i j = color k) := by
  classical
  intro m n t d M A B neg F N P H he hl hM hm hg
  obtain ⟨f,hf⟩ := laminarPair P N F he hl
  let e : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  have count (Q : Finset (Fin t)) (g : Fin P.card ≃ ↥Q) (k : Fin t) :
      (Finset.univ.filter fun a => (g a).val = k).card = if k ∈ Q then 1 else 0 := by
    by_cases h : k ∈ Q
    · rw [if_pos h]
      suffices (Finset.univ.filter fun a => (g a).val = k) = {g.symm ⟨k,h⟩} by rw [this,Finset.card_singleton]
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun ha => (g.apply_eq_iff_eq_symm_apply).mp (Subtype.ext ha),fun ha => by rw [ha,g.apply_symm_apply]⟩
    · rw [if_neg h,Finset.card_eq_zero]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha => h ((Finset.mem_filter.mp ha).2 ▸ (g a).property)
  apply Conjectures.LogRank.FlowCut m n t P.card d M A B neg
    (fun a => (e a).val) (fun a => ((e.trans f) a).val)
  · intro k
    rw [count P e k,count N (e.trans f) k]
    cases h : neg k <;> simp [N,P,h]
  · exact hM
  · intro i j
    rw [hm i j]
    unfold H
    rw [Finset.sum_filter]
  · intro i j
    obtain ⟨G,hG,hcost⟩ := hg i j
    apply le_trans _ ((hf (H i j) G hG).trans hcost)
    apply le_of_eq
    apply Finset.card_equiv e
    intro a
    simp [H]
