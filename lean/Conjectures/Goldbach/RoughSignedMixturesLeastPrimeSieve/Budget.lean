import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Apx

noncomputable section
open Finset
open scoped Classical

namespace QMix

theorem budget {N : ℕ} {J B C : ℝ} (g : Good N) (hj : 1 ≤ J) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (hI : (∑ p ∈ P N, ((I N p).card:ℝ)) ≤ J * N / L N)
    (hT : (∑ p ∈ P N, ((short N p).card:ℝ)) ≤ (N:ℝ) / L N^8)
    (hP : (∑ p ∈ P N, 1 / ((p:ℝ)-2)) ≤ J * A N) :
    (∑ p ∈ P N, ((18+4*B) * Err N * (1/((p:ℝ)-2)) +
      ((I N p).card:ℝ) * (128*C^2 * cost N / L N) / Y N +
      ((short N p).card:ℝ) * (128 * L N) / Y N)) ≤
      ((18+4*B)*J + 128*C^2*J/SelTr.S 1 + 128/SelTr.S 1) * cost N := by
  have hL := g.logpos
  have hA := g.A1
  have hN : (0:ℝ) < N := by exact_mod_cast g.pos
  have hY := ypositive g
  have hS := SelTr.sPos N
  have hS1 := SelTr.sPos 1
  have hsqrt : 0 < Real.sqrt (L N) := Real.sqrt_pos.2 hL
  have hcost : 0 ≤ cost N := by unfold cost; positivity
  have herr : 0 ≤ Err N := by unfold Err; positivity
  have hsmall : 1 / L N^5 ≤ cost N := by
    have hsle : Real.sqrt (L N) ≤ L N := by
      nlinarith [Real.sq_sqrt hL.le, Real.sqrt_nonneg (L N), g.one]
    have hp : L N ≤ L N^5 := by
      simpa using (pow_le_pow_right₀ g.one (show 1 ≤ 5 by decide))
    calc
      _ ≤ 1 / Real.sqrt (L N) := div_le_div_of_nonneg_left zero_le_one hsqrt (hsle.trans hp)
      _ ≤ cost N := by
        unfold cost
        exact div_le_div_of_nonneg_right (one_le_pow₀ hA) hsqrt.le
  have hfirst : ((18+4*B) * Err N) * (J*A N) = (18+4*B)*J*cost N := by
    unfold Err cost
    ring
  have hsecond : (J*N/L N)*(128*C^2*cost N/L N)/Y N =
      (128*C^2*J/SelTr.S N)*cost N := by
    unfold Y
    field_simp
  have hthird : ((N:ℝ)/L N^8)*(128*L N)/Y N =
      (128/SelTr.S N)*(1/L N^5) := by
    unfold Y
    field_simp
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div]
  calc
    _ ≤ ((18+4*B)*Err N)*(J*A N) +
        (J*N/L N)*(128*C^2*cost N/L N)/Y N +
        ((N:ℝ)/L N^8)*(128*L N)/Y N := by
      gcongr
    _ = (18+4*B)*J*cost N + (128*C^2*J/SelTr.S N)*cost N +
        (128/SelTr.S N)*(1/L N^5) := by rw [hfirst,hsecond,hthird]
    _ ≤ (18+4*B)*J*cost N + (128*C^2*J/SelTr.S 1)*cost N +
        (128/SelTr.S 1)*cost N := by
      gcongr
      · exact slow N
      · exact slow N
    _ = _ := by ring

end QMix
