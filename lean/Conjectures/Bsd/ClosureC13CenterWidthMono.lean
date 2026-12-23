import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

theorem Conjectures.Bsd.ClosureC13CenterWidthMono : (∀ {ι : Type*} [Fintype ι]
    (y r : ι → ℕ) (t : ι → ℚ), Monotone (fun a => Conjectures.Bsd.SeedC10C13.C13.centerWidth y r a t)) := by
  intro ι _ y r t a b hab
  have pos (v : Conjectures.Bsd.SeedC03.QRow ℕ) : 0 ≤ v.sq := by
    apply Conjectures.Bsd.SeedC03.HMat.nonneg_iff.mpr
    intro x
    have e : x.adj * v.sq.mat * x = (v * x).adj * (v * x) := by
      simp only [Conjectures.Bsd.SeedC03.HMat.mat_sq, Conjectures.Bsd.SeedC03.QMat.adj_mul,
        Conjectures.Bsd.SeedC03.QMat.mul_assoc]
    rw [Conjectures.Bsd.SeedC03.HMat.quad, e, Conjectures.Bsd.SeedC03.QMat.tr_fintype]
    apply Finset.sum_nonneg
    intro j _
    rw [Conjectures.Bsd.SeedC03.QMat.mul_apply_fintype, Fintype.sum_unique,
      Conjectures.Bsd.SeedC03.QMat.adj_apply, Quaternion.star_mul_self, Quaternion.re_coe]
    exact Quaternion.normSq_nonneg
  have step (v : Conjectures.Bsd.SeedC03.QRow ℕ) (i : ι) : a i • v.sq ≤ b i • v.sq := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ]
    intro x
    rw [Conjectures.Bsd.SeedC03.HMat.smul_quad, Conjectures.Bsd.SeedC03.HMat.smul_quad]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab i)
      (Conjectures.Bsd.SeedC03.HMat.quad_nonneg (pos v) x)
  apply Finset.sum_le_sum
  intro i _
  exact step _ i
