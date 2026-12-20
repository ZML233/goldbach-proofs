import Mathlib

open Finset
open Sum
set_option maxHeartbeats 1200000 in
private theorem boundedTable : (by
  classical
  exact
    ∀ (E P : Finset ℕ) (g b : ℕ → ℕ) (u : ℕ → ℕ → ℕ),
    (∃ x : ℕ → ℕ → ℕ, (∀ t ∈ E, ∀ p ∈ P, x t p ≤ u t p) ∧
      (∀ t ∈ E, (∑ p ∈ P, x t p) = g t) ∧
      (∀ p ∈ P, (∑ t ∈ E, x t p) ≤ b p)) ↔
      (∀ S : Finset ℕ, S ⊆ E →
        (∑ t ∈ S, g t) ≤ ∑ p ∈ P, min (b p) (∑ t ∈ S, u t p))) := by
  classical
  intro E P g b u
  constructor
  · rintro ⟨x,hx,hr,hc⟩ S hs
    calc
      _ = ∑ t ∈ S, ∑ p ∈ P, x t p := sum_congr rfl fun t ht => (hr t (hs ht)).symm
      _ = ∑ p ∈ P, ∑ t ∈ S, x t p := sum_comm
      _ ≤ _ := sum_le_sum fun p hp => le_min
        ((sum_le_sum_of_subset hs).trans (hc p hp))
        (sum_le_sum fun t ht => hx t (hs ht) p hp)
  intro cut
  let cap := fun p => ∑ t ∈ E, u t p
  let slack := fun p => cap p - b p
  let X := Sigma (fun _ : ℕ => ℕ)
  let Y := Sigma (fun _ : ℕ => X)
  let slots := fun (F : Finset ℕ) (v : ℕ → ℕ) =>
    (F.sigma (fun i => range (v i)) : Finset X)
  have sz (F : Finset ℕ) (v : ℕ → ℕ) : (slots F v).card = ∑ i ∈ F, v i := by
    simp only [slots,card_sigma,card_range]
  let A := slots E g
  let B := slots P slack
  let T := A.disjSum B
  let pool := fun (p : ℕ) (F : Finset ℕ) => slots F (fun t => u t p)
  let U : Finset Y := P.sigma (fun p => pool p E)
  let N : (X ⊕ X) → Finset Y := Sum.elim
    (fun x => U.filter (fun y => y.2.1 = x.1))
    (fun x => U.filter (fun y => y.1 = x.1))
  have hall (D : Finset (X ⊕ X)) (hd : D ⊆ T) : D.card ≤ (D.biUnion N).card := by
    let S := D.toLeft.image (fun x => x.1)
    let J := D.toRight.image (fun x => x.1)
    have ha : D.toLeft ⊆ A := fun _ h => inl_mem_disjSum.mp (hd (mem_toLeft.mp h))
    have hb : D.toRight ⊆ B := fun _ h => inr_mem_disjSum.mp (hd (mem_toRight.mp h))
    have hs : S ⊆ E := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact (mem_sigma.mp (ha hx)).1
    have left : D.toLeft ⊆ slots S g := fun x hx =>
      mem_sigma.mpr ⟨mem_image_of_mem _ hx,(mem_sigma.mp (ha hx)).2⟩
    have right : D.toRight ⊆ slots P (fun p => if p ∈ J then slack p else 0) := by
      intro x hx
      obtain ⟨hp,hi⟩ := mem_sigma.mp (hb hx)
      have hj : x.1 ∈ J := mem_image_of_mem _ hx
      exact mem_sigma.mpr ⟨hp, by simp only [ite_eq_left hj]; exact hi⟩
    let W : Finset Y := P.sigma (fun p => pool p (if p ∈ J then E else S))
    have cover : W ⊆ D.biUnion N := by
      intro y hy
      obtain ⟨hp,hp'⟩ := mem_sigma.mp hy
      obtain ⟨ht,hi⟩ := mem_sigma.mp hp'
      by_cases hj : y.1 ∈ J
      · rw [ite_eq_left hj] at ht
        obtain ⟨x,hx,e⟩ := mem_image.mp hj
        exact mem_biUnion.mpr ⟨inr x,mem_toRight.mp hx,
          mem_filter.mpr ⟨mem_sigma.mpr ⟨hp,mem_sigma.mpr ⟨ht,hi⟩⟩,e.symm⟩⟩
      · rw [ite_eq_right hj] at ht
        obtain ⟨x,hx,e⟩ := mem_image.mp ht
        exact mem_biUnion.mpr ⟨inl x,mem_toLeft.mp hx,
          mem_filter.mpr ⟨mem_sigma.mpr ⟨hp,mem_sigma.mpr ⟨hs ht,hi⟩⟩,e.symm⟩⟩
    apply le_trans _ (card_le_card cover)
    rw [← card_toLeft_add_card_toRight (u:=D)]
    refine (Nat.add_le_add (card_le_card left) (card_le_card right)).trans ?_
    rw [sz,sz]
    refine (Nat.add_le_add_right (cut S hs) _).trans ?_
    unfold W pool
    rw [← sum_add_distrib,card_sigma]
    refine sum_le_sum fun p _ => ?_
    rw [sz]
    have hc : (∑ t ∈ S, u t p) ≤ cap p := sum_le_sum_of_subset hs
    unfold slack cap at *
    split_ifs <;> omega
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
  let F := fun x => if h : x ∈ T then f ⟨x,h⟩ else (⟨0,⟨0,0⟩⟩ : Y)
  have fi : Set.InjOn F T := by
    intro x hx y hy h
    change x ∈ T at hx
    change y ∈ T at hy
    have h' : f ⟨x,hx⟩ = f ⟨y,hy⟩ := by simpa only [F,dite_eq_left hx,dite_eq_left hy] using h
    exact congrArg Subtype.val (hf h')
  have fn (x) (hx : x ∈ T) : F x ∈ N x := by
    unfold F
    rw [dite_eq_left hx]
    exact hn ⟨x,hx⟩
  let j := fun x => (F (inl x)).1
  have row (x : X) (h : x ∈ A) :
      F (inl x) ∈ U ∧ (F (inl x)).2.1 = x.1 :=
    mem_filter.mp (fn _ (inl_mem_disjSum.mpr h))
  let L := fun t => A.filter (fun x => x.1 = t)
  let R := fun p => A.filter (fun x => j x = p)
  have fibers (K : Finset ℕ) (v : ℕ → ℕ) (i : ℕ) (hi : i ∈ K) :
      ((slots K v).filter (fun x => x.1 = i)).card = v i := by
    have e : (slots K v).filter (fun x => x.1 = i) = slots {i} v := by
      ext x
      simp only [slots,mem_filter,mem_sigma,mem_singleton]
      constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨h.1.symm ▸ hi,h.2⟩,h.1⟩
    rw [e,sz,sum_singleton]
  let Xtp := fun t p => ((L t).filter (fun x => j x = p)).card
  refine ⟨Xtp,?_,?_,?_⟩
  · intro t ht p hp
    let V : Finset Y := ({p} : Finset ℕ).sigma (fun k => pool k {t})
    have card : V.card = u t p := by
      unfold V pool
      rw [card_sigma,sum_singleton,sz,sum_singleton]
    rw [← card]
    refine card_le_card_of_injOn (fun x => F (inl x)) ?_ ?_
    · intro x hx
      obtain ⟨hl,hp'⟩ := mem_filter.mp hx
      obtain ⟨ha,he⟩ := mem_filter.mp hl
      obtain ⟨hU,ht'⟩ := row x ha
      exact mem_sigma.mpr ⟨mem_singleton.mpr hp',mem_sigma.mpr
        ⟨mem_singleton.mpr (ht'.trans he),(mem_sigma.mp (mem_sigma.mp hU).2).2⟩⟩
    · intro x hx y hy h
      exact Sum.inl.inj (fi (inl_mem_disjSum.mpr (mem_filter.mp (mem_filter.mp hx).1).1)
        (inl_mem_disjSum.mpr (mem_filter.mp (mem_filter.mp hy).1).1) h)
  · intro t ht
    have h : Set.MapsTo j (L t) P := fun x hx =>
      (mem_sigma.mp (row x (mem_filter.mp hx).1).1).1
    exact (card_eq_sum_card_fiberwise h).symm.trans (fibers E g t ht)
  · intro p hp
    have eq : (∑ t ∈ E, Xtp t p) = (R p).card := by
      have h : Set.MapsTo (fun x : X => x.1) (R p) E := fun _ hx =>
        (mem_sigma.mp (mem_filter.mp hx).1).1
      rw [card_eq_sum_card_fiberwise h]
      refine sum_congr rfl fun t _ => ?_
      unfold Xtp L R
      rw [filter_filter,filter_filter]
      congr 1
      ext a
      simp only [mem_filter,and_comm]
    rw [eq]
    let D := B.filter (fun x => x.1 = p)
    let V : Finset Y := ({p} : Finset ℕ).sigma (fun k => pool k E)
    have card : V.card = cap p := by
      unfold V pool
      rw [card_sigma,sum_singleton,sz]
    have sub : (R p).disjSum D ⊆ T := disjSum_mono (filter_subset _ _) (filter_subset _ _)
    have h : ((R p).disjSum D).card ≤ V.card := by
      refine card_le_card_of_injOn F ?_ (fi.mono sub)
      rintro (x|x) hx
      · obtain ⟨ha,hj⟩ := mem_filter.mp (inl_mem_disjSum.mp hx)
        exact mem_sigma.mpr ⟨mem_singleton.mpr hj,(mem_sigma.mp (row x ha).1).2⟩
      · obtain ⟨hb,he⟩ := mem_filter.mp (inr_mem_disjSum.mp hx)
        have h' : F (inr x) ∈ U ∧ (F (inr x)).1 = x.1 :=
          mem_filter.mp (fn _ (inr_mem_disjSum.mpr hb))
        exact mem_sigma.mpr ⟨mem_singleton.mpr (h'.2.trans he),(mem_sigma.mp h'.1).2⟩
    have hd : D.card = slack p := fibers P slack p hp
    rw [card_disjSum,hd,card] at h
    unfold slack at h
    omega

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Hpq18sMarginCut : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (d c : ℕ → ℕ),
      let ok := fun R : ℕ → Finset ℕ =>
        (∀ i ∈ T, R i ⊆ X ∧ (R i).card = d i) ∧
        ∀ x ∈ X, (T.filter (fun i => x ∈ R i)).card = c x
      let fail := fun (R : ℕ → Finset ℕ) (F : Finset ℕ) =>
        ∀ i ∈ F, ∀ x ∈ R i, ¬ Nat.Prime x

      ∀ F ⊆ T, (∑ i ∈ T, d i) = (∑ x ∈ X, c x) →
        ((∃ R, ok R ∧ fail R F) ↔
          (∀ S ⊆ T, (∑ i ∈ S, d i) ≤
            ∑ x ∈ X, min (c x) (if Nat.Prime x then (S \ F).card else S.card)))) := by

  classical
  intro T X d c ok fail F sub total
  let u := fun i x => if Nat.Prime x ∧ i ∈ F then 0 else (1 : ℕ)
  have group (S : Finset ℕ) (x : ℕ) : (∑ i ∈ S, u i x) =
      if Nat.Prime x then (S \ F).card else S.card := by
    by_cases h : Nat.Prime x
    · have e : S \ F = S.filter (fun i => i ∉ F) := by ext; simp
      rw [if_pos h,e,card_filter]
      exact sum_congr rfl fun i _ => by by_cases a : i ∈ F <;> simp [u,h,a]
    · simp [u,h]
  simp_rw [← group]
  rw [← boundedTable T X d c u]
  constructor
  · rintro ⟨R,⟨hr,hc⟩,hf⟩
    let v := fun i x => if x ∈ R i then 1 else (0 : ℕ)
    refine ⟨v,?_,?_,?_⟩
    · intro i hi x hx
      by_cases e : x ∈ R i
      · have h : ¬ (Nat.Prime x ∧ i ∈ F) := fun p => hf i p.2 x e p.1
        simp [u,v,e,h]
      · simp [v,e]
    · intro i hi
      have e : X.filter (fun x => x ∈ R i) = R i := by
        ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨(hr i hi).1 hx,hx⟩⟩
      unfold v
      rw [← card_filter, e, (hr i hi).2]
    · intro x hx
      unfold v
      rw [← card_filter, hc x hx]
  · rintro ⟨v,hv,hr,hc⟩
    let R := fun i => X.filter (fun x => v i x = 1)
    have cell (i : ℕ) (hi : i ∈ T) (x : ℕ) (hx : x ∈ X) :
        (if v i x = 1 then 1 else 0) = v i x := by
      have h := hv i hi x hx
      unfold u at h
      split at h <;> split <;> omega
    have eq : (∑ x ∈ X, ∑ i ∈ T, v i x) = ∑ x ∈ X, c x := by
      rw [sum_comm,← total]
      exact sum_congr rfl hr
    have sat := (sum_eq_sum_iff_of_le hc).mp eq
    refine ⟨R,⟨?_,?_⟩,?_⟩
    · intro i hi
      refine ⟨filter_subset _ _,?_⟩
      unfold R
      rw [card_filter,← hr i hi]
      exact sum_congr rfl (cell i hi)
    · intro x hx
      rw [card_filter,← sat x hx]
      refine sum_congr rfl fun i hi => ?_
      simpa [R,hx] using cell i hi x hx
    · intro i hi x hx hp
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      have b := hv i (sub hi) x hx
      simp [u,hi,hp,e] at b
