import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

noncomputable section
namespace RM
open Matrix Module
variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {I : Type} [Fintype I] [DecidableEq I]
variable {j : Matrix κ κ ℝ} {J : Matrix I I ℝ} {C : Subring (Matrix I I ℤ)}
  {n N : ℕ} {v : κ → ℤ}

theorem down_den (T : Cyc.LatticeTest j J n v) (inc : End J ≤ C)
    (stable : ∀ x ∈ C, T.b * x * T.a ∈ End j)
    (den : HasTraceDenominator C N) : HasTraceDenominator (End j) N where
  pos := den.pos
  exists_projection x := by
    obtain ⟨y, hy, eq⟩ := den.exists_projection (T.a * x * T.b)
    refine ⟨_, stable y hy, fun w hw => ?_⟩
    have eq' := eq _ (inc ((T.ha.mul hw).mul T.hb))
    have rotate (z : Matrix I I ℤ) :
        (T.b * z * T.a * w).trace = (z * (T.a * w * T.b)).trace := by
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm T.b, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [rotate, eq', ← rotate]
    simp only [← Matrix.mul_assoc, T.split, one_mul]
    rw [Matrix.mul_assoc x T.b T.a, T.split, mul_one]

theorem regular (den : HasTraceDenominator C N) (x : Matrix I I ℤ)
    (hx : x ∈ C) (h : ∀ y ∈ C, (x * y).trace = 0) : x = 0 := by
  ext i k
  obtain ⟨e, he, eq⟩ := den.exists_projection (single k i 1)
  have h0 := eq _ hx
  rw [trace_mul_comm e x, h _ he, trace_single_mul, one_smul] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (by exact_mod_cast den.pos.ne')

end RM
end
