import Mathlib

open Finset
namespace CenterPairs82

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

end CenterPairs82


open Finset
namespace Centre82

variable {n m e c d : ℕ} {D : Finset ℕ}

lemma oneBad (hk : 5 ≤ n) (ho : Odd n)
    (ha : ∃ S ⊆ Icc 1 n \ {n/2+1}, S.card = n-2 ∧ 2*S.sum id = (n-2)*(n+1)) :
    False := by
  obtain ⟨S,hs,hcard,he⟩ := ha
  let U := Icc 1 n \ ({n/2+1} : Finset ℕ)
  have hc : n/2+1 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,by omega⟩
  have hu : U.card = n-1 := by
    unfold U
    rw [sdiff_singleton_eq_erase,card_erase_of_mem hc,Nat.card_Icc]
    omega
  have hc' : (U \ S).card = 1 := by
    rw [card_sdiff_of_subset hs,hcard,hu]
    omega
  obtain ⟨a,h⟩ := card_eq_one.mp hc'
  have hm : a ∈ U := (mem_sdiff.mp (show a ∈ U \ S by rw [h]; simp)).1
  have hne : a ≠ n/2+1 := fun h' => (mem_sdiff.mp hm).2 (mem_singleton.mpr h')
  have ht : 2 * (Icc 1 n).sum id = n*(n+1) := by
    have hp : Icc 1 n = (range (n+1)).erase 0 := by
      ext i
      simp
      omega
    have hr := sum_erase_add (range (n+1)) id (show 0 ∈ range (n+1) by simp)
    rw [show id (0 : ℕ) = 0 from rfl,add_zero] at hr
    rw [hp,hr]
    change 2 * (∑ i ∈ range (n+1), i) = _
    rw [sum_range_id,Nat.add_sub_cancel, mul_comm (n+1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]
  have hx := sum_sdiff (f:=id) hs
  change (U \ S).sum id + S.sum id = U.sum id at hx
  rw [h,sum_singleton] at hx
  have hy : U.sum id + (n/2+1) = (Icc 1 n).sum id := by
    rw [show U = (Icc 1 n).erase (n/2+1) from sdiff_singleton_eq_erase _ _]
    exact sum_erase_add _ id hc
  obtain ⟨b,hb⟩ := ho
  change a + S.sum id = _ at hx
  have hz : (n-2)*(n+1) + 2*(n+1) = n*(n+1) := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  omega


open CenterPairs82

lemma eraseMid (hc : 2*c=n+1) (S : Finset ℕ) :
    bad (n+1) (S.erase c) = bad (n+1) S := by
  unfold bad
  congr 1
  ext i
  simp only [mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => h.2 (by rw [he,hc]),h.1⟩,h.2⟩⟩

lemma centered (hn : n = 2*m+2*e+1) (hm : 2 ≤ m)
    (hc : 2*c=n+1) (he : e ≠ 1) (hsu : D ⊆ Icc 1 n) (hd : D.card ≤ e) :
    ∃ A ⊆ Icc 1 n \ D, A.card = 2*m+1 ∧ A.sum id = m*(n+1)+c := by
  have finish (S : Finset ℕ) (hs : S ⊆ Icc 1 n \ D) (h3 : S.card = 3)
      (ht : S.sum id = n+1+c) (hb : (bad (n+1) (D ∪ S)).card ≤ e+1) :
      ∃ A ⊆ Icc 1 n \ D, A.card = 2*m+1 ∧ A.sum id = m*(n+1)+c := by
    obtain ⟨A,hA,hk,hj⟩ := pad n (n+1) (m-1) hs (by omega)
    rw [h3] at hk
    rw [ht,Nat.sub_mul,one_mul] at hj
    have hh := Nat.mul_le_mul_right (n+1) (show 1 ≤ m by omega)
    rw [one_mul] at hh
    exact ⟨A,hA,by omega,by omega⟩
  by_cases hcD : c ∈ D
  case neg =>
    have hs : {c} ⊆ Icc 1 n \ D := singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hcD⟩)
    have hh : bad (n+1) {c} = ∅ := by ext; simp [bad,hc]
    have hb : (bad (n+1) (D ∪ {c})).card ≤ e := by
      rw [badUnion,hh,union_empty]
      exact (badLe _ _).trans hd
    simpa using pad n (n+1) m hs (by omega)
  have hcard := card_erase_of_mem hcD
  by_cases hlow : (bad (n+1) D).card+2 ≤ e
  · obtain ⟨S,hs,hk,ht⟩ := triple (n:=n) (x:=c) (by omega) (by omega) (by omega) hd
    apply finish S hs hk ht
    rw [badUnion]
    have := badLe (n+1) S
    exact (card_union_le _ _).trans (by omega)
  have hh := badLe (n+1) (D.erase c)
  rw [eraseMid hc] at hh
  have hpos := card_pos.mpr (show D.Nonempty from ⟨_,hcD⟩)
  have hd' : (D.erase c).Nonempty := card_pos.mp (by omega)
  obtain ⟨d,hD,hmin⟩ := exists_min_image (D.erase c) (fun i => Nat.dist i c) hd'
  obtain ⟨hne,hdd⟩ := mem_erase.mp hD
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hsu hdd)
  let z := n+1-d
  have hz : 1 ≤ z ∧ z ≤ n ∧ z+d = n+1 := by unfold z; omega
  have hz' : z ∉ D := by
    intro h
    have hzD : z ∈ D.erase c := mem_erase.mpr ⟨by omega,h⟩
    have hbad := baddouble hzD hD hz.2.2
    rw [eraseMid hc] at hbad
    omega
  have hsmall : ∃ P ⊆ Icc 1 n \ (D ∪ {z}), P.card=2 ∧ P.sum id=c+d := by
    by_cases hn' : Nat.dist d c ≤ 2
    · have hj := baddouble hcD hdd (rfl : c+d=c+d)
      have hb : (bad (c+d) (D ∪ {z})).card ≤ e := by
        rw [badUnion]
        have hu := badLe (c+d) {z}
        rw [card_singleton] at hu
        exact (card_union_le _ _).trans (by omega)
      unfold Nat.dist at hn'
      simpa using fill n (c+d) 1 (D ∪ {z}) (by omega)
    · have hmk (i j : ℕ) (hi : 1 ≤ i) (hj : j ≤ n) (hij : i < j)
          (hs : i+j=c+d) (hx : i ≠ z) (hy : j ≠ z) (hin : i ≠ c) (hjn : j ≠ c)
          (hti : Nat.dist i c < Nat.dist d c) (htj : Nat.dist j c < Nat.dist d c) :
          ∃ P ⊆ Icc 1 n \ (D ∪ {z}), P.card=2 ∧ P.sum id=c+d := by
        have hni : i ∉ D := fun h => hti.not_ge (hmin i (mem_erase.mpr ⟨hin,h⟩))
        have hnj : j ∉ D := fun h => htj.not_ge (hmin j (mem_erase.mpr ⟨hjn,h⟩))
        refine ⟨{i,j},insert_subset ?_ (singleton_subset_iff.mpr ?_),by simp [hij.ne],by simp [hij.ne,hs]⟩
        · simp [hi,hij.le.trans hj,hni,hx]
        · simp [hi.trans hij.le,hj,hnj,hy]
      rcases lt_or_gt_of_ne hne with hd|hd
      · apply hmk (d+1) (c-1) <;> simp only [Nat.dist] at * <;> omega
      · apply hmk (c+1) (d-1) <;> simp only [Nat.dist] at * <;> omega
  obtain ⟨P,hP,hk,hj⟩ := hsmall
  have hzP : z ∉ P := fun h => (mem_sdiff.mp (hP h)).2 (by simp)
  have hz0 : z ∈ Icc 1 n \ D := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hz.1,hz.2.1⟩,hz'⟩
  have hs : insert z P ⊆ Icc 1 n \ D :=
    insert_subset hz0 (hP.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left))
  apply finish (insert z P) hs (by rw [card_insert_of_notMem hzP,hk])
  · rw [sum_insert hzP,hj,id_eq]; omega
  · rw [show insert z P = {z} ∪ P by simp,← union_assoc,badUnion,← eraseMid hc (D ∪ {z})]
    have hh' : z ∈ (D ∪ {z}).erase c := mem_erase.mpr ⟨by omega,by simp⟩
    have hd' : d ∈ (D ∪ {z}).erase c := mem_erase.mpr ⟨hne,mem_union_left _ hdd⟩
    have hu := baddouble hh' hd' hz.2.2
    rw [card_erase_of_mem (mem_union_left _ hcD)] at hu
    have hle := card_union_le D {z}
    rw [card_singleton] at hle
    have := badLe (n+1) P
    exact (card_union_le _ _).trans (by omega)


end Centre82

theorem Conjectures.Goldbach.Hpz82vCenter : (by
  classical
  exact
    ∀ k e : ℕ, Odd k → 5 ≤ k →
    let U := Finset.Icc 1 (k+2*e)
    ((∀ D ⊆ U, D.card ≤ e →
      ∃ S ⊆ U \ D, S.card = k ∧ 2*S.sum id = k*(k+2*e+1)) ↔ e ≠ 1)) := by
  classical
  intro k e hk h5 U
  constructor
  · intro h h1
    subst e
    let n := k+2*1
    have hn : 5 ≤ n := by unfold n; omega
    have ho : Odd n := by
      obtain ⟨m,hm⟩ := hk
      exact ⟨m+1,by dsimp [n]; omega⟩
    have hc : {n/2+1} ⊆ U := singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega,by dsimp [n]; omega⟩)
    have ha := h _ hc (by simp)
    apply Centre82.oneBad hn ho
    rwa [show n-2=k by unfold n; omega]
  · intro he D hsu hd
    obtain ⟨m,hm⟩ := hk
    have hk' : k = 2*m+1 := by omega
    let c := m+e+1
    obtain ⟨A,ha,hc,hs⟩ := Centre82.centered (n:=k+2*e) (c:=c) (m:=m)
      (by omega) (by omega) (by unfold c;omega) he hsu hd
    refine ⟨A,ha,hc.trans hk'.symm,?_⟩
    rw [hs,hk']
    dsimp [c]
    ring
