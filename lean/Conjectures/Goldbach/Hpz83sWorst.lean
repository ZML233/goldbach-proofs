import Mathlib



open Finset in
theorem hpzAssignment {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Finset ℕ)
    (d : ι → ℕ → ℕ) (hA : ∀ S : Finset ι, S.card ≤ (S.biUnion A).card) :
    ∃ (g : ι → ℕ) (q : ℕ → ℕ), Function.Injective g ∧ (∀ i, g i ∈ A i) ∧
      ∀ i, ∀ j ∈ A i, d i (g i) + q (g i) ≤ d i j + q j := by
  classical
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hA
  let U := univ.biUnion A
  by_contra hfail
  have grow (k : ℕ) : ∃ (p : ι → ℕ) (q : ℕ → ℕ),
      (∀ i, ∀ j ∈ A i, p i ≤ d i j + q j) ∧
      k + (∑ j ∈ U, q j) ≤ ∑ i, p i := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩ <;> simp
    | succ k ih =>
      obtain ⟨p, q, hp, hv⟩ := ih
      let T := fun i => (A i).filter fun j => p i = d i j + q j
      have bad : ¬ ∀ S : Finset ι, S.card ≤ (S.biUnion T).card := by
        intro hall
        obtain ⟨g, hg, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
        refine hfail ⟨g, q, hg, fun i => (mem_filter.mp (ht i)).1, ?_⟩
        intro i j hj
        exact (mem_filter.mp (ht i)).2.symm.le.trans (hp i j hj)
      push Not at bad
      obtain ⟨S, hS⟩ := bad
      let V := S.biUnion T
      have hVU : V ⊆ U := by
        intro j hj
        obtain ⟨i, _, ht⟩ := mem_biUnion.mp hj
        exact mem_biUnion.mpr ⟨i, mem_univ _, (mem_filter.mp ht).1⟩
      refine ⟨fun i => p i + if i ∈ S then 1 else 0,
        fun j => q j + if j ∈ V then 1 else 0, ?_, ?_⟩
      · intro i j hj
        have hle := hp i j hj
        have hinc (hi : i ∈ S) (he : p i = d i j + q j) : j ∈ V :=
          mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hj, he⟩⟩
        dsimp only
        split_ifs with hi hji
        · omega
        · have hne := mt (hinc hi) hji
          omega
        · omega
        · omega
      · change V.card < S.card at hS
        simp only [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter,
          inter_eq_right.mpr hVU, univ_inter]
        omega
  obtain ⟨p, q, hp, hv⟩ := grow ((∑ i, d i (f i)) + 1)
  have hsub : univ.image f ⊆ U := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨i, hi, hmem i⟩
  have hq : (∑ i, q (f i)) ≤ ∑ j ∈ U, q j := by
    rw [← sum_image hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hbound : (∑ i, p i) ≤ ∑ i, (d i (f i) + q (f i)) :=
    sum_le_sum fun i _ => hp i _ (hmem i)
  rw [sum_add_distrib] at hbound
  omega



open Finset

theorem hpzDual
    (hassign : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (A : ι → Finset ℕ) (d : ι → ℕ → ℕ),
      (∀ S : Finset ι, S.card ≤ (S.biUnion A).card) →
      ∃ (g : ι → ℕ) (q : ℕ → ℕ), Function.Injective g ∧ (∀ i, g i ∈ A i) ∧
        ∀ i, ∀ j ∈ A i, d i (g i) + q (g i) ≤ d i j + q j)
    (n : ℕ) (E : Fin n → Finset ℕ) (c : Fin n → ℕ → ℕ)
    (hE : ∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card)
    (hc : ∀ i j, c i j ≤ 1) :
    ∃ (g : Fin n → ℕ) (q : ℕ → ℕ), Function.Injective g ∧
      (∀ i, g i ∈ E i) ∧ (∀ j, 0 < q j → ∃ i, g i = j) ∧
      ∀ i, ∀ j ∈ E i, c i (g i) + q (g i) ≤ c i j + q j := by
  classical
  let U := univ.biUnion E
  let I := Fin n ⊕ Fin (U.card - n)
  let A : I → Finset ℕ := Sum.elim E fun _ => U
  let d : I → ℕ → ℕ := Sum.elim c fun _ _ => 0
  have base (i) : E i ⊆ U := subset_biUnion_of_mem E (mem_univ i)
  have size : Fintype.card I = U.card := by
    have big := hE univ
    rw [card_univ,Fintype.card_fin] at big
    change 2 * n ≤ U.card at big
    unfold I
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hall (S : Finset I) : S.card ≤ (S.biUnion A).card := by
    by_cases h : S.toRight.Nonempty
    · obtain ⟨v,hv⟩ := h
      have sub : U ⊆ S.biUnion A := subset_biUnion_of_mem A (mem_toRight.mp hv)
      exact (card_le_univ S).trans (size.le.trans (card_le_card sub))
    have empty := not_nonempty_iff_eq_empty.mp h
    have count := card_toLeft_add_card_toRight (u := S)
    rw [empty,card_empty] at count
    have sub : S.toLeft.biUnion E ⊆ S.biUnion A := by
      apply biUnion_subset.mpr
      intro i hi
      exact subset_biUnion_of_mem A (mem_toLeft.mp hi)
    have bound := (hE S.toLeft).trans (card_le_card sub)
    omega
  obtain ⟨g,q,inj,mem,opt⟩ := hassign A d hall
  have full : univ.image g = U := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      rcases i with i|v
      · exact base i (mem _)
      exact mem _
    rw [card_image_of_injective _ inj,card_univ,size]
  let P := q '' (U : Set ℕ)
  let a := sInf P
  let price := fun j => if j ∈ U then q j - a else 0
  have low (j) (hj : j ∈ U) : a ≤ q j := Nat.sInf_le (s := P) ⟨j,hj,rfl⟩
  refine ⟨fun i => g (.inl i),price,inj.comp Sum.inl_injective,
    fun i => mem (.inl i),?_,?_⟩
  · intro j hj
    have inU : j ∈ U := by
      by_contra miss
      simp [price,miss] at hj
    have inG : j ∈ univ.image g := full.symm ▸ inU
    obtain ⟨i,_,rfl⟩ := mem_image.mp inG
    rcases i with i|v
    · exact ⟨i,rfl⟩
    have ne : P.Nonempty := ⟨_,g (.inr v),inU,rfl⟩
    obtain ⟨l,hl,eq⟩ := Nat.sInf_mem ne
    have bound : q (g (.inr v)) ≤ q l := by
      simpa [d] using opt (.inr v) l hl
    change q l = a at eq
    rw [show price (g (.inr v)) = q (g (.inr v)) - a by simp [price,inU]] at hj
    omega
  intro i j hj
  have opt' : c i (g (.inl i)) + q (g (.inl i)) ≤ c i j + q j := opt (.inl i) j hj
  have hm : g (.inl i) ∈ U := base i (mem _)
  have hn := base i hj
  have b1 := low _ hm
  have b2 := low _ hn
  simp only [price,ite_eq_left hm,ite_eq_left hn]
  omega




private theorem hpzScaledCount (m d : ℕ) (L Q : ℕ → ℕ)
    (hQ : ∀ t, Q t ≤ L t) (hB : ∀ t, L t ≤ Q t + m)
    (hD : ∀ t, 2*L (t+1) ≤ Q t) (k : ℕ) :
    (∑ t ∈ Finset.range k, (L t - Q t))*2^d + m*2^d ≤
      L 0 + m + m*d*2^d := by
  induction k generalizing d L Q with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_mul,zero_add]
    cases d with
    | zero => simp
    | succ d =>
      have := Nat.mul_le_mul_right (2^(d+1)) (Nat.le_mul_of_pos_right m (Nat.succ_pos d))
      exact this.trans (Nat.le_add_left _ _)
  | succ k ih =>
    rw [Finset.sum_range_succ']
    let tail := ∑ t ∈ Finset.range k, (L (t+1) - Q (t+1))
    have next (e : ℕ) : tail * 2^e + m * 2^e ≤ L 1 + m + m*e*2^e :=
      ih e (fun t => L (t+1)) (fun t => Q (t+1)) (fun t => hQ _)
        (fun t => hB _) (fun t => hD _)
    have hh := hQ 0
    have hb := hB 0
    have hd : 2 * L 1 ≤ Q 0 := hD 0
    change (tail + (L 0 - Q 0))*2^d + m*2^d ≤ _
    cases d with
    | zero =>
      have := next 0
      simp only [pow_zero,mul_one,mul_zero,add_zero] at this ⊢
      omega
    | succ d =>
      have δ : L 0 - Q 0 ≤ m := by omega
      have cost : (L 0 - Q 0)*2^(d+1) + m ≤ m*2^(d+1) + (L 0 - Q 0) := by
        have t := Nat.le_mul_of_pos_right (m-(L 0 - Q 0)) (by positivity : 0 < 2^(d+1))
        rw [Nat.mul_sub_right_distrib] at t
        have := Nat.mul_le_mul_right (2^(d+1)) δ
        omega
      have he : L 0 - Q 0 + Q 0 = L 0 := Nat.sub_add_cancel hh
      rw [pow_succ] at cost ⊢
      nlinarith only [next d,cost,he,hd]

theorem hpzCountUpper (n m d : ℕ) (L Q : ℕ → ℕ) (hL : L 0 ≤ n)
    (hQ : ∀ t, Q t ≤ L t) (hB : ∀ t, L t ≤ Q t + m)
    (hD : ∀ t, 2*L (t+1) ≤ Q t) (hday : m*2^d ≤ n+m) (k : ℕ) :
    (∑ t ∈ Finset.range k, (L t - Q t)) ≤ m*d + (n+m-m*2^d)/2^d := by
  have upper := hpzScaledCount m d L Q hQ hB hD k
  rw [add_comm (m*d),← Nat.sub_le_iff_le_add,
    Nat.le_div_iff_mul_le (by positivity : 0 < 2^d),Nat.mul_sub_right_distrib]
  omega




open Finset

private theorem hpzCount {n m : ℕ} (D : Finset (Fin n)) (g : Fin n → ℕ)
    (hg : Function.Injective g) (hmn : m ≤ n)
    (root : ∀ i : Fin n, i.val < m → i ∈ D)
    (children : ∀ i ∈ D, m + 2*i.val ≤ g i ∧ g i ≤ m + 2*i.val + 1)
    (force : ∀ i ∈ D, ∀ j : Fin n, g i = j.val → j ∈ D)
    (d q : ℕ) (hq : q ≤ m) (h : (m+q)*2^d ≤ n+m) :
    m*d + q ≤ D.card := by
  let P := fun s : ℕ => D.filter (fun i => i.val < s)
  have incl (u s : ℕ) (hu : u ≤ m) (hus : u ≤ s) :
      range u ⊆ (P s).image Fin.val := by
    intro a ha
    have hl := mem_range.mp ha
    let i : Fin n := ⟨a,by omega⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨root i (by dsimp [i]; omega),
      by dsimp [i]; omega⟩,rfl⟩
  have step (s : ℕ) (hs : m + 2*s ≤ n) :
      m + (P s).card ≤ (P (m+2*s)).card := by
    have dis : Disjoint (range m) ((P s).image g) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have := (children i (mem_filter.mp hi).1).1
      have := mem_range.mp ha
      omega
    have sub : range m ∪ (P s).image g ⊆ (P (m+2*s)).image Fin.val := by
      apply union_subset (incl m _ le_rfl (by omega))
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hd,hlt⟩ := mem_filter.mp hi
      have := (children i hd).2
      have small : g i < m+2*s := by omega
      let j : Fin n := ⟨g i, small.trans_le hs⟩
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨force i hd j rfl,small⟩,rfl⟩
    have := card_le_card sub
    rwa [card_union_of_disjoint dis,card_range,card_image_of_injective _ hg,
      card_image_of_injective _ Fin.val_injective] at this
  have bound (a s : ℕ) (ha : (m+s)*2^a ≤ n+m) :
      m*a + (P s).card ≤ D.card := by
    induction a generalizing s with
    | zero => simpa using card_filter_le D (fun i => i.val < s)
    | succ a ih =>
      have eq : (m+(m+2*s))*2^a = (m+s)*2^(a+1) := by ring
      have h' : (m+(m+2*s))*2^a ≤ n+m := eq.trans_le ha
      have le := Nat.le_mul_of_pos_right (m+(m+2*s)) (by positivity : 0 < 2^a)
      have lower := step s (by omega)
      have upper := ih (m+2*s) h'
      rw [Nat.mul_succ]
      omega
  have first := card_le_card (incl q q hq le_rfl)
  rw [card_range,card_image_of_injective _ Fin.val_injective] at first
  exact (Nat.add_le_add_left first _).trans (bound d q h)

theorem hpzLower :
    ∀ (n m d : ℕ), 0 < m → m ≤ n → m*2^d ≤ n+m → n+m < m*2^(d+1) →
      ∃ (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ),
        R.card = m ∧ (∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card) ∧
        Set.InjOn f (↑(Finset.univ \ R) : Set (Fin n)) ∧
        (∀ i, i ∉ R → f i ∈ E i) ∧
        ∀ g : Fin n → ℕ, Function.Injective g → (∀ i, g i ∈ E i) →
          m*d + (n+m-m*2^d)/2^d ≤ (Finset.univ.filter fun i => i ∈ R ∨ g i ≠ f i).card := by
  intro n m d hm hmn hlo hhi
  let R := univ.filter (fun i : Fin n => i.val < m)
  let B := fun i : Fin n => ({m+2*i.val, m+2*i.val+1} : Finset ℕ)
  let E := fun i : Fin n => B i ∪ (if i ∈ R then ∅ else {i.val})
  refine ⟨E,R,Fin.val,?_,?_,Fin.val_injective.injOn,?_,?_⟩
  · have im : R.image Fin.val = range m := by
      ext a
      constructor
      · intro ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (mem_filter.mp hi).2
      intro ha
      have h := mem_range.mp ha
      exact mem_image.mpr ⟨⟨a,h.trans_le hmn⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    rw [←card_image_of_injective R Fin.val_injective,im,card_range]
  · intro S
    have pair : (↑S : Set (Fin n)).PairwiseDisjoint B := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro a hi hj
      simp only [B,mem_insert,mem_singleton] at hi hj
      omega
    have sub : S.biUnion B ⊆ S.biUnion E := by
      intro a ha
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ hb⟩
    have card (i : Fin n) : (B i).card = 2 := by
      unfold B
      rw [card_insert_of_notMem (by simp),card_singleton]
    have := card_le_card sub
    rw [card_biUnion pair] at this
    simpa [card,mul_comm] using this
  · intro i hi
    simp [E,hi]
  intro g hg hmem
  let D := univ.filter (fun i : Fin n => i ∈ R ∨ g i ≠ i.val)
  let q := (n+m-m*2^d)/2^d
  have child (i : Fin n) (hi : i ∈ D) : m + 2*i.val ≤ g i ∧ g i ≤ m + 2*i.val + 1 := by
    have e : g i ∈ B i := by
      rcases mem_union.mp (hmem i) with h|h
      · exact h
      rcases (mem_filter.mp hi).2 with h'|h'
      · simp [h'] at h
      split at h
      · simp at h
      exact (h' (mem_singleton.mp h)).elim
    simp only [B,mem_insert,mem_singleton] at e
    omega
  have hq : q < m := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d)).mpr
    rw [pow_succ,←mul_assoc] at hhi
    omega
  have hqd : (m+q)*2^d ≤ n+m := by
    have hh : q * 2^d ≤ n+m-m*2^d := Nat.div_mul_le_self _ _
    rw [add_mul]
    omega
  refine hpzCount D g hg hmn (fun i hi =>
    mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩)
    child ?_ d q hq.le hqd
  intro i hi j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _,Or.inr ?_⟩
  intro eq
  have e : i = j := hg (hj.trans eq.symm)
  have := (child i hi).1
  omega



open Finset

private theorem hpzSlices {n : ℕ} (h : Fin n → ℕ) (k : ℕ) (hk : ∀ i, h i ≤ k) :
    ∑ t ∈ range k, (univ.filter fun i => t < h i).card = ∑ i, h i := by
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have heq : (range k).filter (fun t => t < h i) = range (h i) := by
    ext t
    simp only [mem_filter,mem_range]
    have := hk i
    omega
  simp [heq]

theorem hpzUpper
    (dual : ∀ (n : ℕ) (E : Fin n → Finset ℕ) (c : Fin n → ℕ → ℕ),
      (∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card) →
      (∀ i j, c i j ≤ 1) →
      ∃ (g : Fin n → ℕ) (q : ℕ → ℕ), Function.Injective g ∧ (∀ i, g i ∈ E i) ∧
        (∀ j, 0 < q j → ∃ i, g i = j) ∧
        ∀ i, ∀ j ∈ E i, c i (g i) + q (g i) ≤ c i j + q j)
    (counting : ∀ (n m d : ℕ) (L Q : ℕ → ℕ), L 0 ≤ n → (∀ t, Q t ≤ L t) →
      (∀ t, L t ≤ Q t + m) → (∀ t, 2*L (t+1) ≤ Q t) → m*2^d ≤ n+m →
      ∀ k : ℕ, (∑ t ∈ Finset.range k, (L t - Q t)) ≤ m*d + (n+m-m*2^d)/2^d)
    (n m d : ℕ) (hday : m*2^d ≤ n+m)
    (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ)
    (hR : R.card = m) (hE : ∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card)
    (hf : Set.InjOn f (↑(Finset.univ \ R) : Set (Fin n))) (hfe : ∀ i, i ∉ R → f i ∈ E i) :
    ∃ g : Fin n → ℕ, Function.Injective g ∧ (∀ i, g i ∈ E i) ∧
      (univ.filter fun i => i ∈ R ∨ g i ≠ f i).card ≤ m*d + (n+m-m*2^d)/2^d := by
  classical
  let c := fun i j => if i ∈ R ∨ j ≠ f i then 1 else 0
  have hc : ∀ i j, c i j ≤ 1 := by intro i j; simp only [c]; split <;> omega
  obtain ⟨g,q,hg,hge,hq,opt⟩ := dual n E c hE hc
  let p := fun i => q (g i)
  let h := fun i => c i (g i) + p i
  let S := fun t => univ.filter (fun i => t < h i)
  let T := fun t => univ.filter (fun i => t < p i)
  let L := fun t => (S t).card
  let Q := fun t => (T t).card
  have use (t : ℕ) (j : ℕ) (hj : t < q j) : j ∈ (T t).image g := by
    obtain ⟨i,rfl⟩ := hq j (by omega)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have hL : L 0 ≤ n := by
    simpa using (card_le_univ (S 0))
  have hQ : ∀ t, Q t ≤ L t := by
    intro t
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i,lt_of_lt_of_le (mem_filter.mp hi).2 (Nat.le_add_left _ _)⟩
  have hB : ∀ t, L t ≤ Q t + m := by
    intro t
    have hu : ((S t \ R).image f) ⊆ (T t).image g := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨his,hir⟩ := mem_sdiff.mp hi
      have le := opt i (f i) (hfe i hir)
      have hz : c i (f i) = 0 := by simp [c,hir]
      rw [hz,zero_add] at le
      exact use t _ (lt_of_lt_of_le (mem_filter.mp his).2 le)
    have he := card_le_card hu
    have hi : Set.InjOn f (↑(S t \ R) : Set (Fin n)) := by
      apply hf.mono
      intro i hh
      exact mem_sdiff.mpr ⟨mem_univ i,(mem_sdiff.mp hh).2⟩
    rw [card_image_of_injOn hi,card_image_of_injective _ hg] at he
    have hleft := le_card_sdiff R (S t)
    unfold L Q
    omega
  have hD : ∀ t, 2 * L (t+1) ≤ Q t := by
    intro t
    have sub : (S (t+1)).biUnion E ⊆ (T t).image g := by
      intro j hj
      obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hj
      apply use
      have hl : t+1 < c i (g i) + q (g i) := (mem_filter.mp hi).2
      have := opt i j hh
      have := hc i j
      omega
    have le := (hE _).trans (card_le_card sub)
    rw [card_image_of_injective _ hg] at le
    exact le
  let k := ∑ i, h i
  have hk : ∀ i, h i ≤ k := fun i => single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hk' : ∀ i, p i ≤ k := fun i => le_trans (Nat.le_add_left _ _) (hk i)
  have bd := counting n m d L Q hL hQ hB hD hday k
  have hsum : ∑ t ∈ range k, (L t - Q t) = (univ.filter fun i => i ∈ R ∨ g i ≠ f i).card := by
    rw [Finset.sum_tsub_distrib _ (fun t _ => hQ t)]
    change (∑ t ∈ range k, (univ.filter fun i => t < h i).card) -
      (∑ t ∈ range k, (univ.filter fun i => t < p i).card) = _
    rw [hpzSlices h k hk,hpzSlices p k hk']
    simp only [h,sum_add_distrib,Nat.add_sub_cancel,c]
    rw [← sum_filter]
    simp
  exact ⟨g,hg,hge,hsum ▸ bd⟩


theorem Conjectures.Goldbach.Hpz83sWorst : (
by
  classical
  exact
    ∀ (n m d : ℕ), 0 < m → m ≤ n → m*2^d ≤ n+m → n+m < m*2^(d+1) →
      IsGreatest {c : ℕ | ∃ (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ),
        R.card = m ∧ (∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card) ∧
        Set.InjOn f (↑(Finset.univ \ R) : Set (Fin n)) ∧
        (∀ i, i ∉ R → f i ∈ E i) ∧
        IsLeast {t : ℕ | ∃ g : Fin n → ℕ, Function.Injective g ∧ (∀ i, g i ∈ E i) ∧
          (Finset.univ.filter fun i => i ∈ R ∨ g i ≠ f i).card = t} c}
        (m*d + (n+m-m*2^d)/2^d)
) :=
  by
  intro n m d hm hmn hlo hhi
  have up := hpzUpper (hpzDual (@hpzAssignment)) hpzCountUpper n m d hlo
  constructor
  · obtain ⟨E,R,f,hR,hE,hf,hfe,lb⟩ := hpzLower n m d hm hmn hlo hhi
    obtain ⟨g,hg,he,cg⟩ := up E R f hR hE hf hfe
    refine ⟨E,R,f,hR,hE,hf,hfe,⟨g,hg,he,le_antisymm cg (lb g hg he)⟩,?_⟩
    rintro t ⟨j,hj,hje,rfl⟩
    exact lb j hj hje
  · rintro t ⟨E,R,f,hR,hE,hf,hfe,least⟩
    obtain ⟨g,hg,he,cg⟩ := up E R f hR hE hf hfe
    exact le_trans (least.2 ⟨g,hg,he,rfl⟩) cg
