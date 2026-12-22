import Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli.Weight
import Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli.Phase
open Finset BettinChandee
noncomputable section
open scoped ComplexConjugate
namespace Mixed

lemma expandBound {ι : Type} (U : Finset ι) (g : ι → ℕ → ℂ) (W : ℕ) :
    (∑ d ∈ Icc 1 W, ‖∑ u ∈ U, g u d‖^2) ≤
    ∑ u ∈ U, ∑ v ∈ U, ‖∑ d ∈ Icc 1 W, g u d * conj (g v d)‖ := by
  have X : (↑(∑ d ∈ Icc 1 W, ‖∑ u ∈ U, g u d‖^2) : ℂ) =
      ∑ u ∈ U, ∑ v ∈ U, ∑ d ∈ Icc 1 W, g u d * conj (g v d) := by
    rw [Complex.ofReal_sum]
    calc
      _ = ∑ d ∈ Icc 1 W, ∑ u ∈ U, ∑ v ∈ U, g u d * conj (g v d) := by
        apply sum_congr rfl
        intro d hd
        rw [Complex.sq_norm,← Complex.mul_conj, map_sum, sum_mul]
        simp only [mul_sum]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u hu
        rw [sum_comm]
  have Y := congrArg (fun z : ℂ => ‖z‖) X
  have h : 0 ≤ ∑ d ∈ Icc 1 W, ‖∑ u ∈ U, g u d‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] at Y
  rw [Y]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

lemma applyAbel {q N W : ℕ} {u v : Pt} {a b : ℕ → ℂ} {R : ℝ}
    (hW : 1 ≤ W) (hq : 1 ≤ q) (hu : 1 ≤ u.1) (hv : 1 ≤ v.1)
    (ha : var W a ≤ 1) (hb : var W b ≤ 1) (hn : 0 ≤ R)
    (H : proper q u → proper q v → ∀ n ≤ W,
      ‖∑ i ∈ range n, osc (pairq q u v) (coeff q N u v) (i+1)‖ ≤ R) :
    ‖∑ d ∈ Icc 1 W, a d * wave q N u d * conj (b d * wave q N v d)‖ ≤ 3*R := by
  by_cases A : proper q u
  · by_cases B : proper q v
    · have E :
          (∑ d ∈ Icc 1 W, a d * wave q N u d * conj (b d * wave q N v d)) =
          ∑ i ∈ range W, combine a b i * osc (pairq q u v) (coeff q N u v) (i+1) := by
        rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
        apply sum_congr rfl
        intro i hi
        rw [add_comm 1, ← pairWave hq N _ hu hv A B,map_mul,combine]
        ring
      rw [E]
      exact abel hW ha hb (H A B)
    · simp only [show ∀ d, wave q N v d = 0 from fun d => waveZero q N v d (Or.inl B),mul_zero,map_zero,sum_const_zero,norm_zero]
      positivity
  · simp only [show ∀ d, wave q N u d = 0 from fun d => waveZero q N u d (Or.inl A),mul_zero,zero_mul,sum_const_zero,norm_zero]
    positivity
end Mixed
