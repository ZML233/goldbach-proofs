import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.TwinPrimes.Fqkl3Kl2BoundaryInertiaV2 : (by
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
        Ftot.mulVec (b 1).val = Q • (b 1).val) := by
  intro Q _hQ
  dsimp only
  set e0 : Fin 2 → ℂ := ![1, 0]
  set e1 : Fin 2 → ℂ := ![0, 1]
  set F1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, Q]
  set N1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  set id2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  set Ntot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kroneckerMap (· * ·) N1 id2 + Matrix.kroneckerMap (· * ·) id2 N1
  set Ftot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kroneckerMap (· * ·) F1 F1
  set invSub : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := LinearMap.ker (Matrix.mulVecLin Ntot)
  have hN1_sq : N1 * N1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N1, Matrix.mul_apply, Fin.sum_univ_two]
  have hNtot_apply : ∀ (v : Fin 2 × Fin 2 → ℂ),
      Ntot.mulVec v (0, 0) = v (0, 1) + v (1, 0) ∧
      Ntot.mulVec v (0, 1) = v (1, 1) ∧
      Ntot.mulVec v (1, 0) = v (1, 1) ∧
      Ntot.mulVec v (1, 1) = 0 := by
    intro v
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Ntot, N1, id2, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hmem : ∀ (v : Fin 2 × Fin 2 → ℂ),
      v ∈ invSub ↔ v (1, 1) = 0 ∧ v (0, 1) + v (1, 0) = 0 := by
    intro v
    have hN := hNtot_apply v
    constructor
    · intro hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have h00 : Ntot.mulVec v (0, 0) = 0 := congrFun hv (0, 0)
      have h01 : Ntot.mulVec v (0, 1) = 0 := congrFun hv (0, 1)
      exact ⟨hN.2.1 ▸ h01, hN.1 ▸ h00⟩
    · rintro ⟨h11, hsum⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact hN.1.trans hsum
      · exact hN.2.1.trans h11
      · exact hN.2.2.1.trans h11
      · exact hN.2.2.2
  have hFtot_apply : ∀ (v : Fin 2 × Fin 2 → ℂ),
      Ftot.mulVec v (0, 0) = v (0, 0) + v (0, 1) + v (1, 0) + v (1, 1) ∧
      Ftot.mulVec v (0, 1) = Q * v (0, 1) + Q * v (1, 1) ∧
      Ftot.mulVec v (1, 0) = Q * v (1, 0) + Q * v (1, 1) ∧
      Ftot.mulVec v (1, 1) = Q * Q * v (1, 1) := by
    intro v
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [Ftot, F1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply]; try ring)
  have hFtot_inv : ∀ v ∈ invSub, Ftot.mulVec v ∈ invSub := by
    intro v hv
    rw [hmem] at hv ⊢
    rcases hv with ⟨h11, hsum⟩
    have hF := hFtot_apply v
    rw [hF.2.2.2, hF.2.2.1, hF.2.1, h11]
    constructor
    · ring
    · calc
        Q * v (0, 1) + Q * 0 + (Q * v (1, 0) + Q * 0) = Q * (v (0, 1) + v (1, 0)) := by ring
        _ = Q * 0 := by rw [hsum]
        _ = 0 := by ring
  let u0 : Fin 2 × Fin 2 → ℂ := fun p => e0 p.1 * e0 p.2
  let u1 : Fin 2 × Fin 2 → ℂ := fun p => e1 p.1 * e0 p.2 - e0 p.1 * e1 p.2
  let e : invSub ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v => ![v.val (0, 0), v.val (1, 0)]
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp
      invFun := fun c =>
        ⟨fun p => c 0 * u0 p + c 1 * u1 p, by
          rw [hmem]
          simp [u0, u1, e0, e1]⟩
      left_inv := fun v => by
        have hv := (hmem v.val).mp v.property
        rcases hv with ⟨h11, hsum⟩
        apply Subtype.ext
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · simp [u0, u1, e0, e1]
        · simp [u0, u1, e0, e1]
          have h01 : v.val (0, 1) = -v.val (1, 0) := by
            calc
              v.val (0, 1) = (v.val (0, 1) + v.val (1, 0)) - v.val (1, 0) := by ring
              _ = 0 - v.val (1, 0) := by rw [hsum]
              _ = -v.val (1, 0) := by ring
          exact h01.symm
        · simp [u0, u1, e0, e1]
        · simp [u0, u1, e0, e1, h11]
      right_inv := fun c => by
        ext i
        fin_cases i <;> simp [u0, u1, e0, e1] }
  let b : Module.Basis (Fin 2) ℂ invSub := Module.Basis.ofEquivFun e
  have hb0 : (b 0).val = u0 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [b, e, Module.Basis.coe_ofEquivFun, u0, u1, e0, e1]
  have hb1 : (b 1).val = u1 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [b, e, Module.Basis.coe_ofEquivFun, u0, u1, e0, e1]
  have hfinrank : Module.finrank ℂ invSub = 2 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  have hFb0 : Ftot.mulVec (b 0).val = (1 : ℂ) • (b 0).val := by
    rw [hb0]
    have hF := hFtot_apply u0
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, u0, e0]
  have hFb1 : Ftot.mulVec (b 1).val = Q • (b 1).val := by
    rw [hb1]
    have hF := hFtot_apply u1
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, u1, e0, e1]
  exact ⟨hN1_sq, hfinrank, hFtot_inv, b, hb0, hb1, hFb0, hFb1⟩
