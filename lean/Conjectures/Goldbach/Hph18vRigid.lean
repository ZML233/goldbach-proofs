import Mathlib

theorem Conjectures.Goldbach.Hph18vRigid : (by
  classical
  exact
    ∀ (n : ℕ) (w : ℕ → ℕ → ℤ),
    (∀ i < n, w i (i+1) ≤ 1 ∧ w (i+1) i ≤ 0) →
    let ok := fun p : ℕ → ℤ => p 0 = 0 ∧ ∀ i ≤ n, ∀ j ≤ n, p j - p i ≤ w i j

    ∀ m : ℤ, let good := fun p : ℕ → ℤ => ok p ∧ p n = m
    ∀ p y : ℕ → ℤ, good p → good y → (∃ i ≤ n, p i ≠ y i) →
    ∃ a ≤ n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ z : ℕ → ℤ, good z ∧
      ∀ i ≤ n, if (∀ u : ℕ → ℤ, good u → u i - u a = p i - p a)
      then z i = p i + s ∧ |z i - y i| < |p i - y i| else z i = p i) := by
  classical
  dsimp only
  intro n w _ m p y hp hy hdiff
  let good := fun u : ℕ → ℤ =>
    (u 0 = 0 ∧ ∀ i ≤ n, ∀ j ≤ n, u j - u i ≤ w i j) ∧ u n = m
  change good p at hp
  change good y at hy
  obtain ⟨r,hr,hd⟩ := hdiff
  obtain ⟨s,hs,hdir⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 < s * (y r - p r) := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; omega⟩
    · exact ⟨-1, Or.inr rfl, by rw [Int.neg_mul, Int.one_mul]; omega⟩
  let δ := fun (u : ℕ → ℤ) (i : ℕ) => s * (u i - p i)
  let U := fun i => (Finset.range (n+1)).filter
    (fun j => ∀ u, good u → δ u i ≤ δ u j)
  have mem (i j : ℕ) : j ∈ U i ↔ j ≤ n ∧ ∀ u, good u → δ u i ≤ δ u j := by
    simp only [U, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (U r) (fun i => (U i).card)
    ⟨r,(mem r r).mpr ⟨hr,fun _ _ => le_rfl⟩⟩
  obtain ⟨han,hra⟩ := (mem r a).mp ha
  have inc (i : ℕ) (hi : i ∈ U a) : 0 < δ y i :=
    lt_of_lt_of_le (lt_of_lt_of_le hdir (hra y hy)) (((mem a i).mp hi).2 y hy)
  have back (i : ℕ) (hi : i ∈ U a) : a ∈ U i := by
    obtain ⟨hin,hai⟩ := (mem a i).mp hi
    have hir : i ∈ U r := (mem r i).mpr ⟨hin,fun u hu => (hra u hu).trans (hai u hu)⟩
    have sub : U i ⊆ U a := by
      intro j hj
      obtain ⟨hjn,hij⟩ := (mem i j).mp hj
      exact (mem a j).mpr ⟨hjn,fun u hu => (hai u hu).trans (hij u hu)⟩
    rw [Finset.eq_of_subset_of_card_le sub (hmin i hir)]
    exact (mem a a).mpr ⟨han,fun _ _ => le_rfl⟩
  let z := fun i => if i ∈ U a then p i + s else p i
  have fixed (i : ℕ) (h : p i = y i) : z i = p i := by
    have hnot : i ∉ U a := fun hi => by
      have hx := inc i hi
      simp [δ,h] at hx
    exact ite_eq_right hnot
  refine ⟨a,han,s,hs,z,⟨⟨(fixed 0 (hp.1.1.trans hy.1.1.symm)).trans hp.1.1,?_⟩,
    (fixed n (hp.2.trans hy.2.symm)).trans hp.2⟩,?_⟩
  · intro i hi j hj
    have edge := hp.1.2 i hi j hj
    by_contra hbad
    change ¬ z j - z i ≤ w i j at hbad
    dsimp only [z] at hbad
    rcases hs with h|h
    · subst s
      have hj' : j ∈ U a := by split_ifs at hbad <;> first | assumption | omega
      have hi' : i ∈ U a := by
        refine (mem a i).mpr ⟨hi,fun u hu => (((mem a j).mp hj').2 u hu).trans ?_⟩
        have hw := hu.1.2 i hi j hj
        simp only [δ,one_mul]
        split_ifs at hbad <;> omega
      simp only [ite_eq_left hi',ite_eq_left hj'] at hbad
      omega
    · subst s
      have hi' : i ∈ U a := by split_ifs at hbad <;> first | assumption | omega
      have hj' : j ∈ U a := by
        refine (mem a j).mpr ⟨hj,fun u hu => (((mem a i).mp hi').2 u hu).trans ?_⟩
        have hw := hu.1.2 i hi j hj
        simp only [δ,Int.neg_mul, Int.one_mul]
        split_ifs at hbad <;> omega
      simp only [ite_eq_left hi',ite_eq_left hj'] at hbad
      omega
  · intro i hi
    split
    next he =>
      have hit : i ∈ U a := by
        refine (mem a i).mpr ⟨hi,fun u hu => ?_⟩
        have h := he u hu
        show s * (u a - p a) ≤ s * (u i - p i)
        rw [show u a - p a = u i - p i by omega]
      have hz : z i = p i + s := ite_eq_left hit
      refine ⟨hz,?_⟩
      have ht := inc i hit
      rw [hz]
      rcases hs with h|h
      · simp only [δ,h,one_mul] at ht ⊢
        rw [abs_of_nonpos (by omega : p i + 1 - y i ≤ 0), abs_of_nonpos (by omega : p i - y i ≤ 0)]
        omega
      · simp only [δ,h,Int.neg_mul, Int.one_mul] at ht ⊢
        rw [abs_of_nonneg (by omega : 0 ≤ p i + -1 - y i), abs_of_nonneg (by omega : 0 ≤ p i - y i)]
        omega
    next he =>
      apply ite_eq_right
      intro hit
      apply he
      intro u hu
      have eq := le_antisymm (((mem a i).mp hit).2 u hu) (((mem i a).mp (back i hit)).2 u hu)
      rcases hs with h|h <;> simp only [δ,h,one_mul,Int.neg_mul, Int.one_mul] at eq <;> omega
