import Mathlib

theorem Conjectures.Bsd.ClosureCompoundDetMulEqSumPrincipalMinors : (by classical exact ∀ {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix n m R) (B : Matrix m n R), Matrix.det (A * B) = ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n), Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m))) := by
  classical
  intro R m n _ _ _ _ _ A B
  -- Step 1: Expand det (A * B) via Leibniz formula and Fintype.prod_sum
  have h1 : Matrix.det (A * B) =
      ∑ f : n → m, (∏ i : n, B (f i) i) * Matrix.det (Matrix.of fun i j : n => A i (f j)) := by
    rw [Matrix.det_apply]
    have hmul : ∀ σ : Equiv.Perm n,
        ∏ i : n, (A * B) (σ i) i = ∑ f : n → m, (∏ i : n, B (f i) i) * (∏ i : n, A (σ i) (f i)) := by
      intro σ
      simp only [Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => mul_comm _ _
    simp_rw [hmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, mul_smul_comm]
  rw [h1]
  -- Step 2: Drop non-injective f (zero determinant due to repeated columns)
  have h2 : (∑ f : n → m, (∏ i : n, B (f i) i) * Matrix.det (Matrix.of fun i j : n => A i (f j))) =
      ∑ f ∈ Finset.univ.filter (fun f : n → m => Function.Injective f),
        (∏ i : n, B (f i) i) * Matrix.det (Matrix.of fun i j : n => A i (f j)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hfinj : Function.Injective f
    · simp [hfinj]
    · simp only [hfinj, ↓reduceIte]
      have hrep : ∃ j₁ j₂ : n, j₁ ≠ j₂ ∧ f j₁ = f j₂ := by
        unfold Function.Injective at hfinj
        push Not at hfinj
        obtain ⟨j₁, j₂, heq, hne⟩ := hfinj
        exact ⟨j₁, j₂, hne, heq⟩
      obtain ⟨j₁, j₂, hne, heq⟩ := hrep
      have hdet0 : Matrix.det (Matrix.of fun i j : n => A i (f j)) = 0 :=
        Matrix.det_zero_of_column_eq hne fun i => by simp [heq]
      rw [hdet0, mul_zero]
  rw [h2]
  -- Step 3: Fiber over s = Finset.univ.image f ∈ powersetCard (Fintype.card n)
  have hfiber : (∑ f ∈ Finset.univ.filter (fun f : n → m => Function.Injective f),
        (∏ i : n, B (f i) i) * Matrix.det (Matrix.of fun i j : n => A i (f j))) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        ∑ f ∈ (Finset.univ.filter (fun f : n → m => Function.Injective f)).filter
          (fun f => Finset.univ.image f = s),
          (∏ i : n, B (f i) i) * Matrix.det (Matrix.of fun i j : n => A i (f j)) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro f hf
    have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  rw [hfiber]
  -- Step 4: Evaluate each fiber s using an equivalence e : n ≃ s
  refine Finset.sum_congr rfl fun s hs => ?_
  have hscard : s.card = Fintype.card n := (Finset.mem_powersetCard.mp hs).2
  have heqcard : Fintype.card n = Fintype.card s := by rw [Fintype.card_coe, hscard]
  let e : n ≃ s := Fintype.equivOfCardEq heqcard
  -- Reindex the fiber over τ : Equiv.Perm n via τ ↦ fun i => (e (τ i)).1
  have hbij : (∑ f ∈ (Finset.univ.filter (fun f : n → m => Function.Injective f)).filter
        (fun f => Finset.univ.image f = s),
        (∏ i : n, B (f i) i) * Matrix.det (Matrix.of fun i j : n => A i (f j))) =
      ∑ τ : Equiv.Perm n,
        (∏ i : n, B (e (τ i)).1 i) * Matrix.det (Matrix.of fun i j : n => A i (e (τ j)).1) := by
    symm
    refine Finset.sum_nbij (fun (τ : Equiv.Perm n) => fun i : n => (e (τ i)).1) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i j hij
        exact τ.injective (e.injective (Subtype.ext hij))
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e (τ i)).2
        · intro hx
          refine ⟨τ.symm (e.symm ⟨x, hx⟩), ?_⟩
          simp
    · intro τ₁ _ τ₂ _ hEq
      ext i
      have hi : (e (τ₁ i)).1 = (e (τ₂ i)).1 := congrFun hEq i
      exact e.injective (Subtype.ext hi)
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨hfinj, hfimg⟩ := hf
      have hmem : ∀ i : n, f i ∈ s := fun i => by rw [← hfimg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : n → n := fun i => e.symm ⟨f i, hmem i⟩
      have hginj : Function.Injective g := fun i j hij => by
        have h1 : (⟨f i, hmem i⟩ : s) = ⟨f j, hmem j⟩ := e.symm.injective hij
        exact hfinj (congrArg Subtype.val h1)
      let τ : Equiv.Perm n := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ τ), ?_⟩
      ext i
      change (e (e.symm ⟨f i, hmem i⟩)).1 = f i
      simp
    · intro τ _; rfl
  rw [hbij]
  -- Pull sign τ out of det (A i (e (τ j)))
  have hcol : ∀ τ : Equiv.Perm n,
      Matrix.det (Matrix.of fun i j : n => A i (e (τ j)).1) =
        Equiv.Perm.sign τ • Matrix.det (Matrix.of fun i j : n => A i (e j).1) := by
    intro τ
    rw [← Matrix.det_transpose (Matrix.of fun i j : n => A i (e (τ j)).1),
        ← Matrix.det_transpose (Matrix.of fun i j : n => A i (e j).1)]
    have hsub : Matrix.transpose (Matrix.of fun i j : n => A i (e (τ j)).1) =
        (Matrix.transpose (Matrix.of fun i j : n => A i (e j).1)).submatrix τ id := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute]
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hcol]
  have hfac : (∑ τ : Equiv.Perm n, (∏ i : n, B (e (τ i)).1 i) *
        (Equiv.Perm.sign τ • Matrix.det (Matrix.of fun i j : n => A i (e j).1))) =
      Matrix.det (Matrix.of fun i j : n => B (e i).1 j) *
        Matrix.det (Matrix.of fun i j : n => A i (e j).1) := by
    rw [Matrix.det_apply (Matrix.of fun i j : n => B (e i).1 j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, mul_smul_comm, smul_mul_assoc]
  rw [hfac, ← Matrix.det_mul]
  have hprod : (Matrix.of fun i j : n => B (e i).1 j) * (Matrix.of fun i j : n => A i (e j).1) =
      ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)).submatrix e e := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hprod, Matrix.det_submatrix_equiv_self]
