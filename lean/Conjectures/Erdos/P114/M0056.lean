import Conjectures.Erdos.P114.M0005
import Mathlib.Analysis.Complex.LocallyUniformLimit
noncomputable section
open Complex Filter Set
open scoped Topology BigOperators
namespace EHP
def linearTailWeight (q x : ℝ) (k : ℕ) : ℝ := q ^ (k+1) / (2 * (k+1 : ℕ) - x)
theorem linearTailWeight_nonneg (q x : ℝ) (hq : 0 ≤ q) (hx : x < 2) (k : ℕ) :
    0 ≤ linearTailWeight q x k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  exact div_nonneg (pow_nonneg hq _) (by linarith)
theorem linearTailWeight_le (q x : ℝ) (hq : 0 ≤ q) (hx : x < 2) (k : ℕ) :
    linearTailWeight q x k ≤ (q / (2-x)) * q ^ k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hden : 0 < 2-x := by linarith
  calc
    linearTailWeight q x k ≤ q ^ (k+1) / (2-x) :=
      div_le_div_of_nonneg_left (pow_nonneg hq _) hden (by linarith)
    _ = _ := by rw [pow_succ]; ring
theorem linear_tail_series_bound (u : ℕ → ℂ) (q x E : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hx : x < 2)
    (hu : Summable (fun k => ‖u k‖ ^ 2)) (hE : (∑' k, ‖u k‖ ^ 2) ≤ E) :
    Summable (fun k => (linearTailWeight q x k : ℂ) * u k) ∧
      ‖∑' k, (linearTailWeight q x k : ℂ) * u k‖ ≤
        Real.sqrt E * q / ((2-x) * Real.sqrt (1-q^2)) := by
  have hE0 : 0 ≤ E := (tsum_nonneg fun k => sq_nonneg ‖u k‖).trans hE
  have huBound (k : ℕ) : ‖u k‖ ≤ Real.sqrt E :=
    (Real.le_sqrt (norm_nonneg _) hE0).mpr
      ((hu.le_tsum k (fun j _ => sq_nonneg ‖u j‖)).trans hE)
  have hx0 : 0 < 2-x := by linarith
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hden : 0 < 1-q^2 := by linarith
  let a : ℕ → ℂ := fun k => (linearTailWeight q x k : ℂ)
  have haNorm (k : ℕ) : ‖a k‖ = linearTailWeight q x k := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (linearTailWeight_nonneg q x hq0 hx k)]
  have hterms : Summable (fun k => a k * u k) := by
    apply ((summable_geometric_of_lt_one hq0 hq1).mul_left
      ((q / (2-x)) * Real.sqrt E)).of_norm_bounded
    intro k
    rw [norm_mul, haNorm]
    calc
      linearTailWeight q x k * ‖u k‖ ≤ (q / (2-x) * q^k) * Real.sqrt E :=
        mul_le_mul (linearTailWeight_le q x hq0 hx k) (huBound k)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have haMajor := (hasSum_geometric_of_lt_one (sq_nonneg q) hq2).mul_left
    ((q / (2-x)) ^ 2)
  have haLe (k : ℕ) : ‖a k‖ ^ 2 ≤ (q / (2-x)) ^ 2 * (q^2)^k := by
    rw [haNorm]
    calc
      linearTailWeight q x k ^ 2 ≤ (q / (2-x) * q^k)^2 :=
        (sq_le_sq₀ (linearTailWeight_nonneg q x hq0 hx k) (by positivity)).mpr
          (linearTailWeight_le q x hq0 hx k)
      _ = _ := by rw [mul_pow, pow_right_comm]
  have ha : Summable (fun k => ‖a k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) haLe haMajor.summable
  have haSum : (∑' k, ‖a k‖ ^ 2) ≤ (q / (2-x))^2 / (1-q^2) := by
    calc
      _ ≤ ∑' k : ℕ, (q / (2-x)) ^ 2 * (q^2)^k :=
        ha.tsum_le_tsum haLe haMajor.summable
      _ = _ := by rw [haMajor.tsum_eq]; simp only [div_eq_mul_inv]
  have hnorm := norm_hasSum_smul_sq_le u a (∑' k, a k * u k) hu ha
    (by simpa only [smul_eq_mul] using hterms.hasSum)
  have hbound : ‖∑' k, a k * u k‖ ^ 2 ≤ E * ((q / (2-x))^2 / (1-q^2)) :=
    hnorm.trans (mul_le_mul hE haSum (tsum_nonneg fun k => sq_nonneg _) hE0)
  have hsquare : (Real.sqrt E * q / ((2-x) * Real.sqrt (1-q^2))) ^ 2 =
      E * ((q / (2-x))^2 / (1-q^2)) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hE0, Real.sq_sqrt hden.le, div_pow]
    field_simp
  refine ⟨hterms, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rwa [hsquare]
theorem linear_tail_series_analytic (u : ℕ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (q x B : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hx : x < 2)
    (ha : ∀ k, AnalyticOnNhd ℂ (u k) U)
    (hb : ∀ k β, β ∈ U → ‖u k β‖ ≤ B) :
    AnalyticOnNhd ℂ (fun β => ∑' k, (linearTailWeight q x k : ℂ) * u k β) U := by
  have hs := (summable_geometric_of_lt_one hq0 hq1).mul_left ((q / (2-x)) * B)
  have hd : ∀ k, DifferentiableOn ℂ (fun β => (linearTailWeight q x k : ℂ) * u k β) U :=
    fun k => (analyticOnNhd_const.mul (ha k)).differentiableOn
  apply (differentiableOn_tsum_of_summable_norm hs hd hU _).analyticOnNhd hU
  intro k β hβ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (linearTailWeight_nonneg q x hq0 hx k)]
  calc
    linearTailWeight q x k * ‖u k β‖ ≤ (q / (2-x) * q^k) * B :=
      mul_le_mul (linearTailWeight_le q x hq0 hx k) (hb k β hβ)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring
end EHP
