import Mathlib

open Finset
namespace Window82

variable {n e k m q x d : ℕ} {D S : Finset ℕ}

def key (q i : ℕ) := min i (q-i)
def bad (q : ℕ) (D : Finset ℕ) :=
  (D.filter fun i => 2*i ≠ q).image (key q)

lemma badLe (q : ℕ) (D : Finset ℕ) : (bad q D).card ≤ D.card :=
  card_image_le.trans (card_filter_le _ _)

lemma badUnion (q : ℕ) (D S : Finset ℕ) : bad q (D ∪ S) = bad q D ∪ bad q S := by
  rw [bad,filter_union,image_union,bad,bad]

lemma baddouble {i j : ℕ} (hi : i ∈ D) (hj : j ∈ D) (he : i+j=q) :
    (bad q D).card < D.card := by
  have hs : bad q D ⊆ bad q (D.erase i) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hu,hne⟩ := mem_filter.mp hu
    by_cases h : u = i
    · subst u
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,hj⟩,by omega⟩,by unfold key; omega⟩
    · exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_erase.mpr ⟨h,hu⟩,hne⟩,rfl⟩
  exact lt_of_le_of_lt ((card_le_card hs).trans (badLe _ _)) (card_erase_lt_of_mem hi)

lemma fill (n q m : ℕ) (D : Finset ℕ)
    (hc : max 1 (q-n) + m + (bad q D).card ≤ (q-1)/2+1) :
    ∃ S ⊆ Icc 1 n \ D, S.card = 2*m ∧ S.sum id = m*q := by
  let P := Icc (max 1 (q-n)) ((q-1)/2)
  have hm : m ≤ (P \ bad q D).card := by
    have h := le_card_sdiff (bad q D) P
    unfold P at *
    rw [Nat.card_Icc] at h
    omega
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hm
  let f := fun a => q-a
  have hl (a : ℕ) (h : a ∈ A) :
      1 ≤ a ∧ a < f a ∧ f a ≤ n ∧ a ∉ D ∧ f a ∉ D ∧ a + f a = q := by
    obtain ⟨hp,hb⟩ := mem_sdiff.mp (ha h)
    obtain ⟨hu,hv⟩ := mem_Icc.mp hp
    unfold f
    refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
    · intro hh
      exact hb (mem_image.mpr ⟨a,mem_filter.mpr ⟨hh,by omega⟩,by unfold key; omega⟩)
    · intro hh
      exact hb (mem_image.mpr ⟨q-a,mem_filter.mpr ⟨hh,by omega⟩,by unfold key; omega⟩)
  have hi : Set.InjOn f A := by
    intro a ha b hb he
    have := hl _ ha
    have := hl _ hb
    omega
  have hd : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]
    intro a h h'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
    have := hl _ h
    have := hl _ hb
    omega
  refine ⟨A ∪ A.image f, ?_, ?_, ?_⟩
  · intro a h
    rw [mem_sdiff,mem_Icc]
    rcases mem_union.mp h with hh|hh
    · obtain ⟨hl',hh',hu,hd,_,_⟩ := hl _ hh
      exact ⟨⟨hl',hh'.le.trans hu⟩,hd⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
      obtain ⟨hl',hh',hu,_,hd,_⟩ := hl _ hb
      exact ⟨⟨hl'.trans hh'.le,hu⟩,hd⟩
  · rw [card_union_of_disjoint hd,card_image_of_injOn hi,hc,two_mul]
  · rw [sum_union hd,sum_image hi,← sum_add_distrib]
    change (∑ i ∈ A, (i + f i)) = m*q
    rw [sum_congr rfl (fun i hi => (hl i hi).2.2.2.2.2),sum_const,hc,smul_eq_mul]

lemma pad (n q m : ℕ) (hs : S ⊆ Icc 1 n \ D)
    (hc : max 1 (q-n) + m + (bad q (D ∪ S)).card ≤ (q-1)/2+1) :
    ∃ A ⊆ Icc 1 n \ D, A.card = 2*m+S.card ∧ A.sum id = m*q+S.sum id := by
  obtain ⟨B,hb,hk,hj⟩ := fill n q m (D ∪ S) hc
  have hd : Disjoint B S := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (hb h)).2 (mem_union_right _ h')
  exact ⟨B ∪ S,union_subset (hb.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)) hs,
    by rw [card_union_of_disjoint hd,hk],by rw [sum_union hd,hj]⟩


lemma collide (n e v q : ℕ) (A B : Finset ℕ)
    (hc : n-e-1 ≤ A.card+B.card) (hn : 2*e+4 ≤ n)
    (ha : ∀ a ∈ A, a ≤ q ∧ e+3+v ≤ q-a ∧ q-a ≤ n+v)
    (hb : ∀ b ∈ B, e+3+v ≤ b ∧ b ≤ n+v) :
    ∃ a ∈ A, ∃ b ∈ B, a+b=q := by
  let f := fun a => q-a
  have hi : Set.InjOn f A := by
    intro a h b h' he
    have := ha _ h
    have := ha _ h'
    unfold f at he
    omega
  by_contra! he
  have hd : Disjoint (A.image f) B := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    exact he a ha' _ h (Nat.add_sub_of_le (ha a ha').1)
  have hs : A.image f ∪ B ⊆ Icc (e+3+v) (n+v) := by
    intro i hi
    rw [mem_Icc]
    rcases mem_union.mp hi with h|h
    · obtain ⟨a,ha',rfl⟩ := mem_image.mp h
      exact (ha _ ha').2
    · exact hb _ h
  have h := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injOn hi,Nat.card_Icc] at h
  omega

lemma triple (hn : 2*e+4 ≤ n) (hx : e+1 ≤ x) (hx' : x ≤ n-e) (hd : D.card ≤ e) :
    ∃ S ⊆ Icc 1 n \ D, S.card = 3 ∧ S.sum id = n+1+x := by
  let A := Icc 1 n \ D
  let s := n+1+x
  let B := A.filter fun i => 3*i ≤ s
  let C := A.filter fun i => ¬ 3*i ≤ s
  have hA : n-e ≤ A.card := by
    have hu := le_card_sdiff D (Icc 1 n)
    rw [Nat.card_Icc] at hu
    unfold A
    omega
  have hbc : B.card+C.card = A.card := card_filter_add_card_filter_not _
  have hb (i : ℕ) (h : i ∈ B) : i ∈ A ∧ 1 ≤ i ∧ i ≤ n ∧ 3*i ≤ s := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := mem_Icc.mp (mem_sdiff.mp h1).1
    exact ⟨h1,h3,h4,h2⟩
  have hc (i : ℕ) (h : i ∈ C) : i ∈ A ∧ 1 ≤ i ∧ i ≤ n ∧ s < 3*i := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := mem_Icc.mp (mem_sdiff.mp h1).1
    exact ⟨h1,h3,h4,by omega⟩
  have hs : s = n+1+x := rfl
  have hBn : B.Nonempty := by
    have hu : C ⊆ Icc (e+3) n := fun i h => mem_Icc.mpr (by have := hc _ h; omega)
    have ht := card_le_card hu
    rw [Nat.card_Icc] at ht
    apply card_pos.mp
    omega
  have hCn : C.Nonempty := by
    have hu : B ⊆ Icc 1 (n-e-1) := fun i h => mem_Icc.mpr (by have := hb _ h; omega)
    have ht := card_le_card hu
    rw [Nat.card_Icc] at ht
    apply card_pos.mp
    omega
  let a := B.max' hBn
  let b := C.min' hCn
  have ha : a ∈ B := max'_mem _ _
  have hb' : b ∈ C := min'_mem _ _
  have h1 := hb _ ha
  have h2 := hc _ hb'
  have make (i j t : ℕ) (hi : i ∈ A) (hj : j ∈ A) (ht : t ∈ A)
      (hij : i < j) (hjt : j < t) (hh : i+j+t=s) :
      ∃ S ⊆ A, S.card = 3 ∧ S.sum id = s := by
    refine ⟨{i,j,t},insert_subset hi (insert_subset hj (singleton_subset_iff.mpr ht)),?_,?_⟩
    · simp [hij.ne,hjt.ne,(hij.trans hjt).ne]
    · simp [hij.ne,hjt.ne,(hij.trans hjt).ne,← add_assoc,hh]
  by_cases h : a+b+e+3 ≤ s
  · obtain ⟨i,hi,j,hj,hij⟩ := collide n e (x-b) (s-b) B (C.erase b)
      (by rw [card_erase_of_mem hb']; omega) hn
      (fun i h' => by
        have hh : i ≤ a := le_max' _ _ h'
        have := hb _ h'
        omega)
      (fun j h' => by
        obtain ⟨hne,hj⟩ := mem_erase.mp h'
        have hh : b ≤ j := min'_le _ _ hj
        have := hc _ hj
        omega)
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have hi' := hb _ hi
    have hj'' := hc _ hj'
    have hh : b ≤ j := min'_le _ _ hj'
    exact make i b j hi'.1 h2.1 hj''.1 (by omega) (by omega) (by omega)
  · obtain ⟨i,hi,j,hj,hij⟩ := collide n e (x-a) (s-a) (B.erase a) C
      (by rw [card_erase_of_mem ha]; omega) hn
      (fun i h' => by
        obtain ⟨hne,hi⟩ := mem_erase.mp h'
        have hh : i ≤ a := le_max' _ _ hi
        have := hb _ hi
        omega)
      (fun j h' => by
        have hh : b ≤ j := min'_le _ _ h'
        have := hc _ h'
        omega)
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    have hi'' := hb _ hi'
    have hj' := hc _ hj
    have hh : i ≤ a := le_max' _ _ hi'
    exact make i a j hi''.1 h1.1 hj'.1 (by omega) (by omega) (by omega)


lemma core (hn : n = 2*m+2*e+2) (hm : 1 ≤ m)
    (hx : e+1 ≤ x) (hx' : x ≤ n-e) (hd : D.card ≤ e) :
    ∃ S ⊆ Icc 1 n \ D, S.card = 2*m+1 ∧ S.sum id = m*(n+1)+x := by
  have finish (S : Finset ℕ) (hs : S ⊆ Icc 1 n \ D) (h3 : S.card = 3)
      (ht : S.sum id = n+1+x) (hb : (bad (n+1) (D ∪ S)).card ≤ e+2) :
      ∃ A ⊆ Icc 1 n \ D, A.card = 2*m+1 ∧ A.sum id = m*(n+1)+x := by
    obtain ⟨A,hA,hc,hj⟩ := pad n (n+1) (m-1) hs (by omega)
    rw [h3] at hc
    rw [ht,Nat.sub_mul,one_mul] at hj
    have := Nat.mul_le_mul_right (n+1) hm
    rw [one_mul] at this
    exact ⟨A,hA,by omega,by omega⟩
  by_cases hdx : x ∈ D
  case neg =>
    have hs : {x} ⊆ Icc 1 n \ D := singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hdx⟩)
    have h0 : (bad (n+1) (D ∪ {x})).card ≤ e+1 := by
      have := (badLe (n+1) (D ∪ {x})).trans (card_union_le _ _)
      simp only [card_singleton] at this
      omega
    simpa using pad n (n+1) m hs (by omega)
  let c := m+e+1
  let d := if x=e+1 then c else if x=n-e then c+1 else x
  have hq : 1 ≤ d ∧ d ≤ n ∧ 2*e+3 ≤ x+d ∧ x+d+2*e+3 ≤ 2*(n+1) := by
    dsimp [d,c]
    split_ifs <;> omega
  by_cases hdd : d ∈ D
  case neg =>
    have hs : {d} ⊆ Icc 1 n \ D := singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hq.1,hq.2.1⟩,hdd⟩)
    have hb : bad (2*d) (D ∪ {d}) = bad (2*d) D := by
      rw [badUnion]
      have he : bad (2*d) {d} = ∅ := by
        ext i
        simp [bad]
      rw [he,union_empty]
    have h' := badLe (2*d) D
    have he : x=e+1 ∧ d=m+e+1 ∨ x=n-e ∧ d=m+e+2 := by
      have hne : d ≠ x := fun h => hdd (h.symm ▸ hdx)
      dsimp [d,c] at hne ⊢
      split_ifs at * <;> omega
    obtain ⟨A,hA,hc,hj⟩ := pad n (2*d) m hs (by rw [hb]; omega)
    refine ⟨A,hA,by simpa using hc,?_⟩
    rw [sum_singleton,id_eq] at hj
    rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [hj,hb,ha,hn]; ring
    · rw [hj,hb,ha,show n-e=2*m+e+2 by omega,hn]; ring
  let z := n+1-d
  have hz : 1 ≤ z ∧ z ≤ n ∧ z+d = n+1 := by dsimp [z]; omega
  by_cases hz' : z ∈ D
  · obtain ⟨S,hs,hc,hj⟩ := triple (n:=n) (by omega) hx hx' hd
    apply finish S hs hc hj
    rw [badUnion]
    have he := baddouble hz' hdd hz.2.2
    have hf := badLe (n+1) S
    exact (card_union_le _ _).trans (by omega)
  have he := baddouble hdx hdd (rfl : x+d=x+d)
  have hb : (bad (x+d) (D ∪ {z})).card ≤ e := by
    rw [badUnion]
    have hu := badLe (x+d) {z}
    rw [card_singleton] at hu
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨P,hP,hc,hj⟩ := fill n (x+d) 1 (D ∪ {z}) (by omega)
  have hzP : z ∉ P := fun h => (mem_sdiff.mp (hP h)).2 (by simp)
  have hz0 : z ∈ Icc 1 n \ D := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hz.1,hz.2.1⟩,hz'⟩
  have hs : insert z P ⊆ Icc 1 n \ D :=
    insert_subset hz0 (hP.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left))
  apply finish (insert z P) hs (by rw [card_insert_of_notMem hzP,hc])
  · rw [sum_insert hzP,hj,id_eq]; omega
  · rw [show insert z P = {z} ∪ P by simp,← union_assoc,badUnion]
    have hu := baddouble (show z ∈ D ∪ {z} by simp) (mem_union_left {z} hdd) hz.2.2
    have hle := card_union_le D {z}
    rw [card_singleton] at hle
    have := badLe (n+1) P
    exact (card_union_le _ _).trans (by omega)


end Window82

theorem Conjectures.Goldbach.Hpz82vWindow : (by
  classical
  exact
    ∀ k e : ℕ, Odd k → 3 ≤ k →
    let U := Finset.Icc 1 (k+2*e+1)
    let L := k*(k+1)/2 + k*e
    ∀ D ⊆ U, D.card ≤ e → ∀ t : ℕ, L ≤ t → t ≤ L+k →
      ∃ S ⊆ U \ D, S.card = k ∧ S.sum id = t) := by
  classical
  intro k e hk h3 U L D _ hd t ht ht'
  obtain ⟨m,hm⟩ := hk
  have hk' : k = 2*m+1 := by omega
  let n := k+2*e+1
  have hn : n=2*m+2*e+2 := by unfold n; omega
  have hl : L = m*(n+1)+e+1 := by
    unfold L
    rw [hk',hn]
    have he : (2*m+1)*(2*m+1+1)=2*((2*m+1)*(m+1)) := by ring
    rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring
  obtain ⟨S,hS,hk'',hs⟩ := Window82.core (n:=n) (x:=t-m*(n+1)) hn
    (by omega) (by omega) (by omega) hd
  exact ⟨S,hS,hk''.trans hk'.symm,by omega⟩
