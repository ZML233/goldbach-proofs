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

private theorem enlarge (B : Finset ℕ) (l u : ℕ → ℕ) (n : ℕ)
    (hu : ∀ i ∈ B, u i ≤ l i)
    (hl : (∑ i ∈ B, u i) ≤ n) (hn : n ≤ ∑ i ∈ B, l i) :
    ∃ f : ℕ → ℕ, (∀ i ∈ B, u i ≤ f i ∧ f i ≤ l i) ∧ (∑ i ∈ B, f i) = n := by
  classical
  induction B using Finset.induction_on generalizing n with
  | empty => exact ⟨u, by simp, le_antisymm hl (by simpa using hn)⟩
  | @insert j B hj ih =>
    rw [sum_insert hj] at hl hn
    have low : (∑ i ∈ B, u i) ≤ ∑ i ∈ B, l i :=
      sum_le_sum fun i hi => hu i (mem_insert_of_mem hi)
    let k := max (∑ i ∈ B, u i) (n - l j)
    have h := hu j (mem_insert_self j B)
    obtain ⟨f,hf,he⟩ := ih k (fun i hi => hu i (mem_insert_of_mem hi))
      (le_max_left _ _) (by unfold k; omega)
    let g := fun i => if i = j then n-k else f i
    have eq (i) (hi : i ∈ B) : g i = f i := if_neg (by intro h'; subst i; contradiction)
    refine ⟨g,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [g,if_true]; unfold k; omega
      · rw [eq i hi]; exact hf i hi
    · rw [sum_insert hj, sum_congr rfl eq, he, show g j = n-k by simp [g]]
      unfold k; omega

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Hpr18vSplitCap : (by
  classical
  exact
    ∀ (B : Finset ℕ) (l r c : ℕ → ℕ) (a b : ℕ),
      a ≤ (∑ i ∈ B, l i) → b ≤ (∑ i ∈ B, r i) →
      let ok := fun (u v : ℕ → ℕ) => (∀ i ∈ B, u i ≤ l i ∧ v i ≤ r i) ∧
        (∑ i ∈ B, u i) = a ∧ (∑ i ∈ B, v i) = b
      let E := fun (u v : ℕ → ℕ) => ∑ i ∈ B, Nat.dist (u i + v i) (c i)
      let C := fun f : ℕ → ℕ => ∑ i ∈ B, min (c i) (f i)
      let M := min (min (a+b) (C (fun i => l i + r i))) (min (a + C r) (b + C l))
      ∃ u v, ok u v ∧ E u v + 2*M = a+b+(∑ i ∈ B, c i) ∧
        ∀ y z, ok y z → E u v ≤ E y z) := by

  classical
  intro B l r c a b ha hb ok E C M
  have sub : C (fun i => l i + r i) ≤ C l + C r := by
    unfold C
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by dsimp only; omega
  let p := min M (min a (C l))
  have pm : p ≤ M := min_le_left _ _
  have pa : p ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have pl : p ≤ C l := (min_le_right _ _).trans (min_le_right _ _)
  have pb : M - p ≤ b := by unfold p M; omega
  have pr : M - p ≤ C r := by unfold p M; omega
  let t := fun i : ℕ => if i = 0 then p else M-p
  let w := fun i : ℕ => if i = 0 then l else r
  let T : Finset ℕ := {0,1}
  have cut (S : Finset ℕ) (hs : S ⊆ T) :
      (∑ i ∈ S, t i) ≤ ∑ x ∈ B, min (c x) (∑ i ∈ S, w i x) := by
    have split : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0,1} := by
      by_cases z : 0 ∈ S <;> by_cases o : 1 ∈ S
      · exact Or.inr (Or.inr (Or.inr (Subset.antisymm hs (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption))))
      · right; left; ext x; have h : x ∈ S → x = 0 ∨ x = 1 := by simpa [T] using (show x ∈ S → x ∈ T from fun a => hs a)
        simp; grind
      · right; right; left; ext x; have h : x ∈ S → x = 0 ∨ x = 1 := by simpa [T] using (show x ∈ S → x ∈ T from fun a => hs a)
        simp; grind
      · left; ext x; have h : x ∈ S → x = 0 ∨ x = 1 := by simpa [T] using (show x ∈ S → x ∈ T from fun a => hs a)
        simp; grind
    rcases split with rfl|rfl|rfl|rfl
    · simp
    · simpa [t,w,C] using pl
    · simpa [t,w,C] using pr
    · have bound : p + (M-p) ≤ C (fun x => l x + r x) := by have le : M ≤ C (fun x => l x + r x) := (min_le_left _ _).trans (min_le_right _ _); omega
      simpa [t,w,C] using bound
  obtain ⟨f,hf,hr,hc⟩ := (boundedTable T B t c w).mpr cut
  have left : ∀ i ∈ B, f 0 i ≤ l i := fun i hi => by simpa [w] using hf 0 (by simp [T]) i hi
  have right : ∀ i ∈ B, f 1 i ≤ r i := fun i hi => by simpa [w] using hf 1 (by simp [T]) i hi
  have s₀ : (∑ i ∈ B, f 0 i) = p := by simpa [t] using hr 0 (by simp [T])
  have s₁ : (∑ i ∈ B, f 1 i) = M - p := by simpa [t] using hr 1 (by simp [T])
  obtain ⟨u,hu,hua⟩ := enlarge B l (f 0) a left (s₀.le.trans pa) ha
  obtain ⟨v,hv,hvb⟩ := enlarge B r (f 1) b right (s₁.le.trans pb) hb
  have good : ok u v := ⟨fun i hi => ⟨(hu i hi).2,(hv i hi).2⟩,hua,hvb⟩
  have ge : M ≤ C (fun i => u i + v i) := by
    have le : (∑ i ∈ B, (f 0 i + f 1 i)) ≤ C (fun i => u i + v i) := by
      refine sum_le_sum fun i hi => le_min ?_ (Nat.add_le_add (hu i hi).1 (hv i hi).1)
      simpa [T] using hc i hi
    rw [sum_add_distrib,s₀,s₁] at le
    omega
  have top (y z) (h : ok y z) : C (fun i => y i + z i) ≤ M := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · rw [← h.2.1,← h.2.2,← sum_add_distrib]
      exact sum_le_sum fun i _ => min_le_right _ _
    · exact sum_le_sum fun i hi => min_le_min le_rfl (Nat.add_le_add (h.1 i hi).1 (h.1 i hi).2)
    · unfold C
      rw [← h.2.1, ← sum_add_distrib]
      exact sum_le_sum fun i hi => by have := h.1 i hi; dsimp only; omega
    · unfold C
      rw [← h.2.2, ← sum_add_distrib]
      exact sum_le_sum fun i hi => by have := h.1 i hi; dsimp only; omega
  have dist (y z) (h : ok y z) :
      E y z + 2*C (fun i => y i + z i) = a+b+∑ i ∈ B, c i := by
    unfold E C
    rw [← h.2.1,← h.2.2,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Nat.dist]; omega
  have exactE := dist u v good
  rw [le_antisymm (top u v good) ge] at exactE
  exact ⟨u,v,good,exactE,fun y z h => by have := top y z h; have := dist y z h; omega⟩
