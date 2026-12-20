import Mathlib

open Finset
open Sum

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.Hpg18vDual : (by
  classical
  exact
    ∀ S A B : Finset ℕ, A ⊆ S → B ⊆ S → ∀ r c : ℕ → ℕ,
    let good := fun C : Finset ℕ => C ⊆ S ∧
      (∀ i : ℕ, (C.filter (fun x => r x = i)).card = (B.filter (fun x => r x = i)).card) ∧
      (∀ j : ℕ, (C.filter (fun x => c x = j)).card = (B.filter (fun x => c x = j)).card)
    let score := fun u v : ℕ → ℤ =>
      (∑ x ∈ B, (u (r x) - v (c x))) -
      ∑ x ∈ S, max 0 (u (r x) - v (c x) - (if x ∈ A then 1 else 0))
    ∃ C : Finset ℕ, ∃ u v : ℕ → ℤ, good C ∧
      score u v = ((A ∩ C).card : ℤ) ∧
      (∀ D : Finset ℕ, good D → (A ∩ C).card ≤ (A ∩ D).card) ∧
      (∀ w z : ℕ → ℤ, score w z ≤ score u v)) := by
  classical
  dsimp only
  intro S A B _ hB r c
  let good := fun C : Finset ℕ => C ⊆ S ∧
    (∀ i, (C.filter (fun x => r x = i)).card = (B.filter (fun x => r x = i)).card) ∧
    (∀ j, (C.filter (fun x => c x = j)).card = (B.filter (fun x => c x = j)).card)
  let cost := fun x => if x ∈ A then (1:ℤ) else 0
  let score := fun u v : ℕ → ℤ =>
    (∑ x ∈ B, (u (r x) - v (c x))) - ∑ x ∈ S, max 0 (u (r x) - v (c x) - cost x)
  have gap (C : Finset ℕ) (hc : good C) (u v : ℕ → ℤ) :
      score u v + ∑ x ∈ S, max 0 (u (r x) - v (c x) - cost x) =
      ((A ∩ C).card : ℤ) + ∑ x ∈ C, (u (r x) - v (c x) - cost x) := by
    have fibers (t : ℕ → ℕ) (w : ℕ → ℤ)
        (ht : ∀ i, (C.filter (fun x => t x = i)).card = (B.filter (fun x => t x = i)).card) :
        ∑ x ∈ C, w (t x) = ∑ x ∈ B, w (t x) := by
      have rep (D : Finset ℕ) (hd : D ⊆ S) : (∑ i ∈ S.image t,
          ∑ _x ∈ D.filter (fun x => t x = i), w i) = ∑ x ∈ D, w (t x) :=
        sum_fiberwise_of_maps_to' (fun x hx => mem_image_of_mem t (hd hx)) w
      rw [← rep C hc.1,← rep B hB]
      exact sum_congr rfl fun i _ => by rw [sum_const,sum_const,ht i]
    have cf : (∑ x ∈ C, cost x) = ((A ∩ C).card : ℤ) := by
      unfold cost
      rw [← sum_filter, filter_mem_eq_inter,Finset.inter_comm]
      simp
    dsimp only [score]
    simp only [sum_sub_distrib,cf,fibers r u hc.2.1,fibers c v hc.2.2]
    omega
  have weak (C : Finset ℕ) (hc : good C) (u v : ℕ → ℤ) :
      score u v ≤ ((A ∩ C).card : ℤ) := by
    let z := fun x => u (r x) - v (c x) - cost x
    have h : ∑ x ∈ C, z x ≤ ∑ x ∈ S, max 0 (z x) :=
      (sum_le_sum (s:=C) (fun x _ => le_max_right 0 (z x))).trans
        (sum_le_sum_of_subset_of_nonneg hc.1 fun _ _ _ => le_max_left _ _)
    unfold z at h
    have := gap C hc u v
    omega
  let P := fun k : ℤ => ∃ u v, score u v = k
  have hb : ∃ m : ℤ, ∀ k, P k → k ≤ m := by
    refine ⟨((A ∩ B).card : ℤ),?_⟩
    rintro _ ⟨u,v,rfl⟩
    exact weak B ⟨hB,fun _ => rfl,fun _ => rfl⟩ u v
  obtain ⟨_,⟨u,v,rfl⟩,best⟩ := Int.exists_greatest_of_bdd (P:=P) hb
    ⟨score 0 0,0,0,rfl⟩
  have opt (w z : ℕ → ℤ) : score w z ≤ score u v := best _ ⟨w,z,rfl⟩
  let dlt := fun x => u (r x) - v (c x) - cost x
  let E := S
  let T := B.disjSum E
  let U := E.disjSum B
  let N : (ℕ ⊕ ℕ) → Finset (ℕ ⊕ ℕ) := Sum.elim
    (fun x => (E.filter (fun y => r y = r x ∧ 0 ≤ dlt y)).disjSum ∅)
    (fun x => (E.filter (fun y => y = x ∧ dlt y ≤ 0)).disjSum (B.filter (fun y => c y = c x)))
  have hall (D : Finset (ℕ ⊕ ℕ)) (hd : D ⊆ T) : D.card ≤ (D.biUnion N).card := by
    let I := D.toLeft.image r
    let J := D.toRight.image c
    let W := B.filter (fun y => c y ∈ J)
    let L := E.filter (fun y => (r y ∈ I ∧ 0 ≤ dlt y) ∨ (y ∈ D.toRight ∧ dlt y ≤ 0))
    have hL : D.toLeft ⊆ B.filter (fun x => r x ∈ I) := fun x hx =>
      mem_filter.mpr ⟨inl_mem_disjSum.mp (hd (mem_toLeft.mp hx)),mem_image_of_mem _ hx⟩
    have hR : D.toRight ⊆ E := fun _ h => inr_mem_disjSum.mp (hd (mem_toRight.mp h))
    have cover : L.disjSum W ⊆ D.biUnion N := by
      rintro (y|y) hy
      · obtain ⟨he,h⟩ := mem_filter.mp (inl_mem_disjSum.mp hy)
        rcases h with ⟨hi,hg⟩|⟨hy,hg⟩
        · obtain ⟨x,hx,e⟩ := mem_image.mp hi
          exact mem_biUnion.mpr ⟨inl x,mem_toLeft.mp hx,
            inl_mem_disjSum.mpr (mem_filter.mpr ⟨he,e.symm,hg⟩)⟩
        · exact mem_biUnion.mpr ⟨inr y,mem_toRight.mp hy,
            inl_mem_disjSum.mpr (mem_filter.mpr ⟨he,rfl,hg⟩)⟩
      · obtain ⟨hb,hj⟩ := mem_filter.mp (inr_mem_disjSum.mp hy)
        obtain ⟨x,hx,e⟩ := mem_image.mp hj
        exact mem_biUnion.mpr ⟨inr x,mem_toRight.mp hx,
          inr_mem_disjSum.mpr (mem_filter.mpr ⟨hb,e.symm⟩)⟩
    let w := fun i => u i + (if i ∈ I then 1 else 0)
    let z := fun j => v j + (if j ∈ J then 1 else 0)
    have count (Q R : Finset ℕ) (hs : R ⊆ Q) :
        (∑ x ∈ Q, if x ∈ R then (1:ℤ) else 0) = (R.card : ℤ) := by
      rw [← sum_filter,show Q.filter (fun x => x ∈ R) = R by
        ext x; rw [mem_filter]; exact ⟨And.right,fun h => ⟨hs h,h⟩⟩]
      simp
    have a : (∑ x ∈ B, (w (r x) - z (c x))) = (∑ x ∈ B, (u (r x) - v (c x))) +
        (((B.filter (fun x => r x ∈ I)).card : ℤ) - W.card) := by
      have e (x : ℕ) : w (r x) - z (c x) = u (r x) - v (c x) +
          ((if r x ∈ I then 1 else 0) - (if c x ∈ J then 1 else 0)) := by
        unfold w z; omega
      simp_rw [e]
      rw [sum_add_distrib,sum_sub_distrib (s:=B) (f:=fun x => if r x ∈ I then (1:ℤ) else 0)]
      rw [← sum_filter, ← sum_filter]
      simp [W]
    have b : (∑ x ∈ E, max 0 (w (r x) - z (c x) - cost x)) + D.toRight.card ≤
        (∑ x ∈ E, max 0 (dlt x)) + L.card := by
      rw [← count E D.toRight hR, ← count E L (filter_subset _ _),
          ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      have htx : x ∈ D.toRight → c x ∈ J := fun h => mem_image_of_mem _ h
      have hl : x ∈ L ↔ (r x ∈ I ∧ 0 ≤ dlt x) ∨ (x ∈ D.toRight ∧ dlt x ≤ 0) := by
        simp only [L,mem_filter,hx,true_and]
      dsimp only [w,z,dlt] at hl ⊢
      by_cases hi : r x ∈ I <;> by_cases hj : c x ∈ J <;>
        by_cases hr : x ∈ D.toRight <;> by_cases hm : x ∈ L <;>
        simp [hi,hj,hr,hm] at hl htx ⊢ <;> omega
    apply le_trans _ (card_le_card cover)
    rw [card_disjSum,← card_toLeft_add_card_toRight (u:=D)]
    have o := opt w z
    unfold score at o
    unfold dlt E at b
    have := card_le_card hL
    omega
  have hall' (Z : Finset ↥T) : Z.card ≤ (Z.biUnion (fun x => N x.val)).card := by
    have h := hall (Z.image Subtype.val) (by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property)
    have he : (Z.image Subtype.val).biUnion N = Z.biUnion (fun x => N x.val) := by
      ext y
      simp
    rwa [card_image_of_injective _ Subtype.val_injective,he] at h
  obtain ⟨f,hf,hn⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : ↥T => N x.val)).mp hall'
  let l := fun (x : ℕ) (h : x ∈ B) => (⟨inl x,inl_mem_disjSum.mpr h⟩ : ↥T)
  let d := fun (x : ℕ) (h : x ∈ E) => (⟨inr x,inr_mem_disjSum.mpr h⟩ : ↥T)
  have left (x : ℕ) (hx : x ∈ B) :
      ∃ y ∈ E, (r y = r x ∧ 0 ≤ dlt y) ∧ f (l x hx) = inl y := by
    have h := hn (l x hx)
    change f (l x hx) ∈ (E.filter (fun y => r y = r x ∧ 0 ≤ dlt y)).disjSum (∅ : Finset ℕ) at h
    rcases mem_disjSum.mp h with ⟨y,h,e⟩|⟨_,h,_⟩
    · exact ⟨y,(mem_filter.mp h).1,(mem_filter.mp h).2,e.symm⟩
    · exact (notMem_empty _ h).elim
  let g := fun x => if h : x ∈ B then (left x h).choose else 0
  have gl (x : ℕ) (hx : x ∈ B) : g x ∈ E ∧ (r (g x) = r x ∧ 0 ≤ dlt (g x)) ∧ f (l x hx) = inl (g x) := by
    unfold g
    rw [dite_eq_left hx]
    exact (left x hx).choose_spec
  have gi : Set.InjOn g B := by
    intro x hx y hy h
    have e := hf (((gl x hx).2.2.trans (congrArg Sum.inl h)).trans (gl y hy).2.2.symm)
    exact Sum.inl.inj (congrArg Subtype.val e)
  let C := B.image g
  have sub : C ⊆ E := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (gl x hx).1
  have fill : T.attach.image f = U := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨⟨x,hx⟩,_,rfl⟩ := mem_image.mp hy
      have h := hn ⟨x,hx⟩
      cases x with
      | inl x =>
        exact disjSum_mono (filter_subset _ _) (empty_subset B) h
      | inr x =>
        exact disjSum_mono (filter_subset _ _) (filter_subset _ _) h
    · rw [card_image_of_injective _ hf,card_attach]
      simp only [T,U,card_disjSum]
      omega
  have pos (y : ℕ) (hy : y ∈ C) : 0 ≤ dlt y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (gl x hx).2.1.2
  have nonpos (y : ℕ) (hy : y ∈ E) (h : y ∉ C) : dlt y ≤ 0 := by
    have hh : (inl y : ℕ ⊕ ℕ) ∈ U := inl_mem_disjSum.mpr hy
    rw [← fill] at hh
    obtain ⟨⟨x,hx⟩,_,he⟩ := mem_image.mp hh
    cases x with
    | inl x =>
      have hxb := inl_mem_disjSum.mp hx
      have e := Sum.inl.inj ((gl x hxb).2.2.symm.trans he)
      exact (h (mem_image.mpr ⟨x,hxb,e⟩)).elim
    | inr x =>
      have ht := hn ⟨inr x,hx⟩
      rw [he] at ht
      exact (mem_filter.mp (inl_mem_disjSum.mp ht)).2.2
  have exactGap (hC : good C) : score u v = ((A ∩ C).card : ℤ) := by
    have h : ∑ x ∈ S, max 0 (dlt x) = ∑ x ∈ C, dlt x := by
      rw [← sum_subset sub (f:=fun x => max 0 (dlt x)) (fun x hx h =>
        max_eq_left (nonpos x hx h))]
      exact sum_congr rfl fun x hx => max_eq_right (pos x hx)
    have hg := gap C hC u v
    unfold dlt at h
    rw [h] at hg
    exact add_right_cancel hg
  suffices hC : good C by
    refine ⟨C,u,v,hC,exactGap hC,?_,opt⟩
    intro D hD
    have h := weak D hD u v
    rw [exactGap hC] at h
    exact_mod_cast h
  refine ⟨sub,?_,?_⟩
  · intro i
    have e : C.filter (fun y => r y = i) = (B.filter (fun x => r x = i)).image g := by
      ext y
      constructor
      · intro h
        obtain ⟨hm,he⟩ := mem_filter.mp h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(gl x hx).2.1.1.symm.trans he⟩,rfl⟩
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem g hx,(gl x hx).2.1.1.trans h⟩
    rw [e,card_image_of_injOn]
    exact gi.mono (show ↑(B.filter (fun x => r x = i)) ⊆ (B : Set ℕ) from
      fun _ h => (mem_filter.mp h).1)
  · intro j
    let F := fun (s : Finset ℕ) => s.filter (fun x => c x = j)
    have fsub : F C ⊆ F E := fun _ h =>
      mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    let W := (F E \ F C).disjSum (F B)
    have ne (x : ℕ) (hx : x ∈ E) (y : ℕ) (hy : y ∈ C) : f (d x hx) ≠ inl y := by
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      intro h
      have bad := congrArg Subtype.val (hf (h.trans (gl b hb).2.2.symm))
      cases (show (inr x : ℕ ⊕ ℕ) = inl b from bad)
    have right (x : ℕ) (hx : x ∈ E) : f (d x hx) ∈ W ↔ c x = j := by
      have h := hn (d x hx)
      change f (d x hx) ∈ (E.filter (fun y => y = x ∧ dlt y ≤ 0)).disjSum
        (B.filter (fun y => c y = c x)) at h
      rcases mem_disjSum.mp h with ⟨y,h,e⟩|⟨y,h,e⟩
      · obtain ⟨hy,he⟩ := mem_filter.mp h
        have hc : y ∉ C := fun hm => ne x hx y hm e.symm
        rw [← e]
        have ec : c y = c x := congrArg c he.1
        simp [W,F,hy,ec,hc]
      · obtain ⟨hy,he⟩ := mem_filter.mp h
        rw [← e]
        simp [W,F,hy,he]
    have hcard : (F E).card = W.card := by
      refine card_bij (fun x h => f (d x (mem_filter.mp h).1)) ?_ ?_ ?_
      · exact fun x h => (right x (mem_filter.mp h).1).mpr (mem_filter.mp h).2
      · intro x hx y hy h
        exact Sum.inr.inj (congrArg Subtype.val (hf h))
      · intro y hy
        have h : y ∈ U := disjSum_mono (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1)
          (fun _ h => (mem_filter.mp h).1) hy
        rw [← fill] at h
        obtain ⟨⟨x,hx⟩,_,rfl⟩ := mem_image.mp h
        cases x with
        | inl b =>
          have hb : b ∈ B := inl_mem_disjSum.mp hx
          change f (l b hb) ∈ W at hy
          rw [(gl b hb).2.2] at hy
          obtain ⟨h1,h2⟩ := mem_sdiff.mp (inl_mem_disjSum.mp hy)
          exact (h2 (mem_filter.mpr ⟨mem_image_of_mem g hb,(mem_filter.mp h1).2⟩)).elim
        | inr x =>
          have he : x ∈ E := inr_mem_disjSum.mp hx
          exact ⟨x,mem_filter.mpr ⟨he,(right x he).mp hy⟩,rfl⟩
    unfold W at hcard
    rw [card_disjSum] at hcard
    have := card_sdiff_add_card_eq_card fsub
    change (F C).card = (F B).card
    omega
