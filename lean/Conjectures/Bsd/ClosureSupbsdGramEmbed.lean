import Mathlib

theorem Conjectures.Bsd.ClosureSupbsdGramEmbed : (by classical exact ∀ {Z J : Type*} [Fintype J] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : Z → E) (y : Z → F) (e : J → Z), Function.Bijective (fun t : J → ℝ => ∑ i, t i • x (e i)) → (∀ i j, inner ℝ (y i) (y j) = inner ℝ (x i) (x j)) → ∃ f : E →ₗᵢ[ℝ] F, ∀ i, f (x i) = y i) := by
  classical
  intro Z J _ E F _ _ _ _ x y e bij gram
  let A : (J → ℝ) →ₗ[ℝ] E := {
    toFun := fun t => ∑ i, t i • x (e i)
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,smul_smul] }
  let B : (J → ℝ) →ₗ[ℝ] F := {
    toFun := fun t => ∑ i, t i • y (e i)
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,smul_smul] }
  let R := LinearEquiv.ofBijective A bij
  let f := B.comp R.symm.toLinearMap
  have fx (u : E) (i : Z) : inner ℝ (f u) (y i) = inner ℝ u (x i) := by
    obtain ⟨t,rfl⟩ := R.surjective u
    change inner ℝ (B (R.symm (R t))) _ = inner ℝ (A t) _
    rw [R.symm_apply_apply]
    simp [A,B,sum_inner,real_inner_smul_left,gram]
  have ff (u v : E) : inner ℝ (f u) (f v) = inner ℝ u v := by
    obtain ⟨t,rfl⟩ := R.surjective v
    change inner ℝ (f u) (B (R.symm (R t))) = inner ℝ u (A t)
    rw [R.symm_apply_apply]
    simp [A,B,inner_sum,inner_smul_right,fx]
  refine ⟨f.isometryOfInner ff, fun i => ?_⟩
  change f (x i) = y i
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right,
    ff,fx,sub_self,real_inner_comm,inner_sub_left,fx,gram,sub_self,sub_self]
