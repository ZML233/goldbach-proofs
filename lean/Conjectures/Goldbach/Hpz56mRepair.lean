import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection

open Matrix

private theorem repairEnd {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (f : V →ₗ[ℚ] V) :
    ∃ p : V →ₗ[ℚ] V, p.comp p = p ∧
      Module.finrank ℚ (LinearMap.range (f - p)) ≤
        Module.finrank ℚ (LinearMap.range (f.comp f - f)) := by
  let d := f.comp f - f
  let K := LinearMap.ker d
  obtain ⟨C, hc⟩ := K.exists_isCompl
  let π := K.projection C hc
  let p := f.comp π
  have hid {x : V} (hx : x ∈ K) : f (f x) = f x := by
    have h : d x = 0 := LinearMap.mem_ker.mp hx
    exact sub_eq_zero.mp h
  have hclosed {x : V} (hx : x ∈ K) : f x ∈ K := by
    apply LinearMap.mem_ker.mpr
    change f (f (f x)) - f (f x) = 0
    rw [hid hx, hid hx, sub_self]
  have hproj (x : V) : π x ∈ K := Submodule.projection_apply_mem hc x
  refine ⟨p, ?_, ?_⟩
  · ext x
    change f (π (f (π x))) = f (π x)
    rw [Submodule.projection_apply_of_mem_left hc (hclosed (hproj x)), hid (hproj x)]
  · have hle : K ≤ LinearMap.ker (f - p) := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      change f x - f (π x) = 0
      rw [Submodule.projection_apply_of_mem_left hc hx, sub_self]
    have hdim := Submodule.finrank_mono hle
    have h₁ := (f - p).finrank_range_add_finrank_ker
    have h₂ := d.finrank_range_add_finrank_ker
    change Module.finrank ℚ (LinearMap.ker d) ≤ _ at hdim
    change _ ≤ Module.finrank ℚ (LinearMap.range d)
    omega

private theorem matrixRankAdd {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem matrixRepair {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℚ) :
    ∃ P : Matrix (Fin n) (Fin n) ℚ, P * P = P ∧ (Y - P).rank ≤ (Y * Y - Y).rank := by
  obtain ⟨p, hp, hrank⟩ := repairEnd (Matrix.toLin' Y)
  let P := LinearMap.toMatrix' p
  have hP : Matrix.toLin' P = p := Matrix.toLin'_toMatrix' p
  refine ⟨P, Matrix.toLin'.injective ?_, ?_⟩
  · rw [Matrix.toLin'_mul, hP, hp]
  · change Module.finrank ℚ (LinearMap.range (Matrix.toLin' (Y - P))) ≤
        Module.finrank ℚ (LinearMap.range (Matrix.toLin' (Y * Y - Y)))
    have hsub (A B : Matrix (Fin n) (Fin n) ℚ) :
        Matrix.toLin' (A - B) = Matrix.toLin' A - Matrix.toLin' B :=
      map_sub Matrix.toLin' A B
    rw [hsub, hsub, hP, Matrix.toLin'_mul]
    exact hrank

private theorem repairLower {n : ℕ} (Y Q : Matrix (Fin n) (Fin n) ℚ)
    (hQ : Q * Q = Q) : (Y * Y - Y).rank ≤ 2 * (Y - Q).rank := by
  let D := Y - Q
  have hfactor : Y * Y - Y = Y * D + D * (Q - 1) := by
    dsimp only [D]
    rw [sub_mul, mul_sub, mul_sub, mul_sub, mul_one, mul_one, hQ]
    abel
  rw [hfactor]
  calc
    (Y * D + D * (Q - 1)).rank ≤ (Y * D).rank + (D * (Q - 1)).rank :=
      matrixRankAdd _ _
    _ ≤ D.rank + D.rank := by
      have h₁ := Matrix.rank_mul_le_right Y D
      have h₂ := Matrix.rank_mul_le_left D (Q - 1)
      omega
    _ = 2 * D.rank := (two_mul _).symm

theorem Conjectures.Goldbach.Hpz56mRepair : (by
  classical
  exact
    ∀ (n : ℕ) (Y : Matrix (Fin n) (Fin n) ℚ),
      let d := (Y * Y - Y).rank
      (∃ P : Matrix (Fin n) (Fin n) ℚ, P * P = P ∧ (Y - P).rank ≤ d) ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℚ, Q * Q = Q → d ≤ 2 * (Y - Q).rank) := by
  intro n Y
  exact ⟨matrixRepair Y, fun Q hQ => repairLower Y Q hQ⟩
