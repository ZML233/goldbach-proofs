import Mathlib

private lemma finrank_biSup_le_sum {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (s : Finset ι) (S : ι → Submodule ℚ V) :
    Module.finrank ℚ (⨆ i ∈ s, S i : Submodule ℚ V) ≤ ∑ i ∈ s, Module.finrank ℚ (S i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    have hsup_eq : (⨆ i ∈ insert a t, S i : Submodule ℚ V) = S a ⊔ (⨆ i ∈ t, S i) := by
      simp [iSup_or, iSup_sup_eq]
    rw [hsup_eq, Finset.sum_insert ha]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ t, S i)
    omega

theorem Conjectures.Goldbach.Hpy25sOrderStep : (by
  classical
  exact
    ∀ (p m q : ℕ) (A : Matrix (Fin p) (Fin m × Fin q) ℚ)
        (B : Matrix (Fin p × Fin m) (Fin q) ℚ),
      (∀ i j k, A i (j,k) = B (i,j) k) →
      B.rank ≤ m * A.rank ∧ A.rank ≤ m * B.rank) := by
  classical
  intro p m q A B hAB
  let M : Fin m → Matrix (Fin p) (Fin q) ℚ := fun j i k => A i (j, k)
  let embed : Fin m → (Fin p → ℚ) →ₗ[ℚ] (Fin p × Fin m → ℚ) := fun j =>
    { toFun := fun v x => if x.2 = j then v x.1 else 0
      map_add' := fun u v => by
        ext x
        by_cases hx : x.2 = j <;> simp [hx]
      map_smul' := fun c u => by
        ext x
        by_cases hx : x.2 = j <;> simp [hx] }
  let inj : Fin m → (Fin q → ℚ) →ₗ[ℚ] (Fin m × Fin q → ℚ) := fun j =>
    { toFun := fun w x => if x.1 = j then w x.2 else 0
      map_add' := fun u v => by
        ext x
        by_cases hx : x.1 = j <;> simp [hx]
      map_smul' := fun c u => by
        ext x
        by_cases hx : x.1 = j <;> simp [hx] }
  let proj : Fin m → (Fin p × Fin m → ℚ) →ₗ[ℚ] (Fin p → ℚ) := fun j =>
    { toFun := fun v i => v (i, j)
      map_add' := fun u v => by
        ext i
        rfl
      map_smul' := fun c u => by
        ext i
        rfl }
  have hM_le_A : ∀ j : Fin m, (M j).rank ≤ A.rank := by
    intro j
    have hcomp : (M j).mulVecLin = A.mulVecLin.comp (inj j) := by
      refine LinearMap.ext fun w => funext fun i => ?_
      change ∑ k : Fin q, A i (j, k) * w k =
        ∑ x : Fin m × Fin q, A i x * (if x.1 = j then w x.2 else 0)
      rw [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [hj']
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    change Module.finrank ℚ (LinearMap.range (M j).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range A.mulVecLin)
    rw [hcomp]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range (inj j) A.mulVecLin)
  have hM_le_B : ∀ j : Fin m, (M j).rank ≤ B.rank := by
    intro j
    have hcomp : (M j).mulVecLin = (proj j).comp B.mulVecLin := by
      refine LinearMap.ext fun w => funext fun i => ?_
      change ∑ k : Fin q, A i (j, k) * w k = ∑ k : Fin q, B (i, j) k * w k
      simp only [hAB]
    change Module.finrank ℚ (LinearMap.range (M j).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range B.mulVecLin)
    rw [hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le (proj j) (LinearMap.range B.mulVecLin)
  constructor
  · have hrange : LinearMap.range B.mulVecLin ≤
        ⨆ j ∈ (Finset.univ : Finset (Fin m)),
          Submodule.map (embed j) (LinearMap.range (M j).mulVecLin) := by
      rintro y ⟨w, rfl⟩
      have hdecomp : B.mulVecLin w =
          ∑ j ∈ (Finset.univ : Finset (Fin m)), embed j ((M j).mulVecLin w) := by
        ext ⟨i, j₀⟩
        rw [Finset.sum_apply, Finset.sum_eq_single j₀]
        · change ∑ k : Fin q, B (i, j₀) k * w k =
            if j₀ = j₀ then ∑ k : Fin q, A i (j₀, k) * w k else 0
          simp [hAB]
        · intro j _ hj
          simp [embed, Ne.symm hj]
        · intro hj₀
          exact absurd (Finset.mem_univ j₀) hj₀
      rw [hdecomp]
      refine Submodule.sum_mem _ fun j hj => ?_
      refine Submodule.mem_iSup_of_mem j ?_
      refine Submodule.mem_iSup_of_mem hj ?_
      exact Submodule.mem_map_of_mem ⟨w, rfl⟩
    have h1 : B.rank ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)),
        Module.finrank ℚ (Submodule.map (embed j) (LinearMap.range (M j).mulVecLin)) :=
      (Submodule.finrank_mono hrange).trans (finrank_biSup_le_sum Finset.univ _)
    have h2 : ∑ j ∈ (Finset.univ : Finset (Fin m)),
        Module.finrank ℚ (Submodule.map (embed j) (LinearMap.range (M j).mulVecLin)) ≤
        ∑ _j ∈ (Finset.univ : Finset (Fin m)), A.rank := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact (Submodule.finrank_map_le (embed j) _).trans (hM_le_A j)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1.trans h2
  · have hrange : LinearMap.range A.mulVecLin ≤
        ⨆ j ∈ (Finset.univ : Finset (Fin m)), LinearMap.range (M j).mulVecLin := by
      rintro y ⟨w, rfl⟩
      have hdecomp : A.mulVecLin w =
          ∑ j ∈ (Finset.univ : Finset (Fin m)), (M j).mulVecLin (fun k => w (j, k)) := by
        ext i
        rw [Finset.sum_apply]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M]
        exact Fintype.sum_prod_type _
      rw [hdecomp]
      refine Submodule.sum_mem _ fun j hj => ?_
      refine Submodule.mem_iSup_of_mem j ?_
      refine Submodule.mem_iSup_of_mem hj ?_
      exact ⟨fun k => w (j, k), rfl⟩
    have h1 : A.rank ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), (M j).rank :=
      (Submodule.finrank_mono hrange).trans (finrank_biSup_le_sum Finset.univ _)
    have h2 : ∑ j ∈ (Finset.univ : Finset (Fin m)), (M j).rank ≤
        ∑ _j ∈ (Finset.univ : Finset (Fin m)), B.rank :=
      Finset.sum_le_sum fun j _ => hM_le_B j
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1.trans h2
