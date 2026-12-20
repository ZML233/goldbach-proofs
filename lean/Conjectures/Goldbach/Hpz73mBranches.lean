import Mathlib

theorem Conjectures.Goldbach.Hpz73mBranches : (by
  classical
  exact
    ∀ (n : ℕ) (f : Fin (n+1) → (Fin (n+1) → Bool) → Bool),
      (∀ i x y, (∀ j < i, x j = y j) → f i x = f i y) →
      let E := fun x : Fin (n+1) → Bool => Finset.univ.filter fun i => x i ≠ f i x
      ∀ k : ℕ,
        (Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card = k).card = Nat.choose n k ∧
        (Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card = k+1).card = Nat.choose n k) := by
  classical
  intro n f hf E k
  have hE_inj : Function.Injective E := by
    intro x y hxy
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hfi : f i x = f i y := hf i x y (fun j hj => ih j hj)
      have hmem : (i ∈ E x) ↔ (i ∈ E y) := by rw [hxy]
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hfi] at hmem
      cases hx : x i <;> cases hy : y i <;> cases hfy : f i y <;> simp_all
  have hcard_eq : Fintype.card (Fin (n + 1) → Bool) = Fintype.card (Finset (Fin (n + 1))) := by
    simp
  have hE_bij : Function.Bijective E :=
    (Fintype.bijective_iff_injective_and_card E).mpr ⟨hE_inj, hcard_eq⟩
  let base : Finset (Fin (n + 1)) := Finset.univ.erase (0 : Fin (n + 1))
  have hbase_card : base.card = n := by
    simp [base]
  have hpc_card : (base.powersetCard k).card = Nat.choose n k := by
    rw [Finset.card_powersetCard, hbase_card]
  constructor
  · have himg : (Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card = k).image E =
        base.powersetCard k := by
      ext S
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, base]
      constructor
      · rintro ⟨x, ⟨h0, hcard⟩, rfl⟩
        refine ⟨?_, hcard⟩
        intro i hi
        exact Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hi), Finset.mem_univ i⟩
      · rintro ⟨hsub, hcard⟩
        rcases hE_bij.2 S with ⟨x, rfl⟩
        refine ⟨x, ⟨?_, hcard⟩, rfl⟩
        intro h0
        exact (Finset.mem_erase.mp (hsub h0)).1 rfl
    rw [← hpc_card, ← himg, Finset.card_image_of_injective _ hE_inj]
  · have himg : (Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card = k + 1).image (fun x => (E x).erase 0) =
        base.powersetCard k := by
      ext T
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, base]
      constructor
      · rintro ⟨x, ⟨h0, hcard⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro i hi
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
        · rw [Finset.card_erase_of_mem h0, hcard]
          omega
      · rintro ⟨hsub, hcard⟩
        have h0T : (0 : Fin (n + 1)) ∉ T := fun h0 => (Finset.mem_erase.mp (hsub h0)).1 rfl
        rcases hE_bij.2 (insert 0 T) with ⟨x, hx⟩
        refine ⟨x, ⟨?_, ?_⟩, ?_⟩
        · rw [hx]; exact Finset.mem_insert_self 0 T
        · rw [hx, Finset.card_insert_of_notMem h0T, hcard]
        · rw [hx, Finset.erase_insert h0T]
    have hinj_on : Set.InjOn (fun x => (E x).erase 0)
        ((Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card = k + 1) : Set (Fin (n + 1) → Bool)) := by
      intro x hx y hy hxy
      have hx0 : 0 ∈ E x := (Finset.mem_filter.mp hx).2.1
      have hy0 : 0 ∈ E y := (Finset.mem_filter.mp hy).2.1
      dsimp only at hxy
      apply hE_inj
      rw [← Finset.insert_erase hx0, ← Finset.insert_erase hy0, hxy]
    rw [← hpc_card, ← himg, Finset.card_image_of_injOn hinj_on]
