import Mathlib

theorem Conjectures.Cuts.Refute133e486b7fa9caf3e98a0b57 : ¬ (by
  classical
  exact ∀ (Q : ℂ), Q ≠ 0 →
    let e0 : Fin 2 → ℂ := ![1, 0]
    let e1 : Fin 2 → ℂ := ![0, 1]
    let F1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, Q]
    let N1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let id2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Ntot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.kroneckerMap (· * ·) N1 id2 + Matrix.kroneckerMap (· * ·) id2 N1
    let Ftot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.kroneckerMap (· * ·) F1 F1
    let invSub : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := LinearMap.ker (Matrix.mulVecLin Ntot)
    N1 * N1 = 0 ∧
      Module.finrank ℂ invSub = 2 ∧
      (∀ v ∈ invSub, Ftot.mulVec v ∈ invSub) ∧
      ∃ b : Module.Basis (Fin 2) ℂ invSub,
        (b 0).val = (fun p => e0 p.1 * e0 p.2) ∧
        (b 1).val = (fun p => e1 p.1 * e0 p.2 - e0 p.1 * e1 p.2) ∧
        Ftot.mulVec (b 0).val = (1 : ℂ) • (b 0).val ∧
        Ftot.mulVec (b 1).val = Q • (b 1).val + (b 0).val)  := by
  classical
  intro H
  have h := H (1 : ℂ) (by norm_num)
  dsimp only at h
  rcases h with ⟨_, _, _, b, hb0, hb1, _, hF1⟩
  have h00 := congrFun hF1 (0, 0)
  rw [hb0, hb1] at h00
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply] at h00
