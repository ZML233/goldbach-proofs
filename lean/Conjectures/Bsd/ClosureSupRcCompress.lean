import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.Bsd.ClosureSupRcCompress : (by classical exact ∀ {I K : Type*} [Fintype I] [RCLike K] {h : ℝ}, 0 ≤ h → (Nat.card I : ℝ) ≤ Real.exp h → ∀ (M : Matrix I I K), (∀ i j, ‖M i j‖ ≤ Real.exp h) → ∃ (U V : Matrix I I K) (t : Finset I), (∀ i, ∑ j : I, (if U i j = 0 then (0 : ℝ) else max 1 ‖U i j‖) ≤ Real.exp (h + h + h)) ∧ (∀ i, ∑ j : I, (if V i j = 0 then (0 : ℝ) else max 1 ‖V i j‖) ≤ Real.exp (h + h + h)) ∧ (∀ i j, i ∉ t → V i j = 0) ∧ t.card = M.rank ∧ M = U * V) := by
  classical
  intro I K fi rk h hh hi M hm
  rw [Nat.card_eq_fintype_card] at hi
  obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq (s:=Finset.univ (α:=I))
    (n:=M.rank) (by rw [Finset.card_univ];exact M.rank_le_card_width)
  let E := (WithLp.linearEquiv 2 K (I → K)).symm
  let S : Submodule K (EuclideanSpace K I) :=
    (Submodule.span K (Set.range M.col)).map E.toLinearMap
  have hf : Module.finrank K S = t.card := by
    rw [ht, Matrix.rank_eq_finrank_span_cols]
    exact E.finrank_map_eq _
  let e : Fin (Module.finrank K S) ≃ ↥t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hf])
  let B := (stdOrthonormalBasis K S).reindex e
  let x (j : I) : S := ⟨E (M.col j),M.col j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
  let U : Matrix I I K := Matrix.of (fun i j => if hj : j ∈ t then (B ⟨j,hj⟩).val i else 0)
  let V : Matrix I I K := Matrix.of (fun i j => if hi : i ∈ t then B.repr (x j) ⟨i,hi⟩ else 0)
  have one : 1 ≤ Real.exp h := Real.one_le_exp_iff.mpr hh
  have two : 1 ≤ Real.exp (h+h) := Real.one_le_exp_iff.mpr (add_nonneg hh hh)
  have rows (N : Matrix I I K) (hn : ∀ i j, ‖N i j‖ ≤ Real.exp (h+h)) (i : I) :
      ∑ j, (if N i j = 0 then (0 : ℝ) else max 1 ‖N i j‖) ≤ Real.exp (h+h+h) := by
    calc
      _ ≤ ∑ _j : I, Real.exp (h+h) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split
        · exact (Real.exp_pos _).le
        · exact max_le two (hn i j)
      _ = (Fintype.card I:ℝ) * Real.exp (h+h) := by simp
      _ ≤ _ := by
        rw [Real.exp_add (h+h) h, mul_comm (Real.exp (h+h))]
        exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
  have hcol (j : I) : ‖x j‖ ≤ Real.exp (h+h) := by
    change ‖(x j).val‖ ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le,EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _i : I, (Real.exp h)^2 := by
        exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hm i j) 2
      _ = (Fintype.card I:ℝ) * (Real.exp h)^2 := by simp
      _ ≤ _ := by
        rw [Real.exp_add,← sq (Real.exp h),sq ((Real.exp h)^2)]
        exact mul_le_mul_of_nonneg_right (hi.trans (le_self_pow₀ one (by decide : (2:ℕ) ≠ 0))) (sq_nonneg _)
  refine ⟨U,V,t,rows U ?_,rows V ?_,?_,ht,?_⟩
  · intro i j
    simp only [U,Matrix.of_apply]
    split
    next hj =>
      refine (PiLp.norm_apply_le (B ⟨j,hj⟩).val i).trans ?_
      change ‖B ⟨j,hj⟩‖ ≤ _
      rw [B.orthonormal.1]
      exact two
    · rw [norm_zero]; exact (Real.exp_pos _).le
  · intro i j
    simp only [V,Matrix.of_apply]
    split
    next hi =>
      refine (PiLp.norm_apply_le (B.repr (x j)) ⟨i,hi⟩).trans ?_
      rw [B.repr.norm_map]
      exact hcol j
    · rw [norm_zero]; exact (Real.exp_pos _).le
  · intro i j hi
    simp [V,hi]
  · ext i j
    rw [Matrix.mul_apply,← Finset.sum_subset (Finset.subset_univ t)
      (show ∀ a ∈ Finset.univ, a ∉ t → U i a * V a j = 0 by intro a _ ha;simp [V,ha])]
    rw [Finset.sum_subtype t (p:=fun a => a ∈ t) (fun _ => Iff.rfl)]
    let P : S →ₗ[K] K := (LinearMap.proj i).comp (E.symm.toLinearMap.comp S.subtype)
    have z := congrArg (fun y => P y) (B.sum_repr (x j))
    dsimp only at z
    rw [map_sum] at z
    simp only [map_smul,smul_eq_mul] at z
    change P (x j) = _
    rw [← z]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [U,V,Matrix.of_apply,dite_eq_left a.property]
    rw [mul_comm]
    rfl
