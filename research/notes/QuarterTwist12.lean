import Conjectures.Goldbach.GrhProgressionError
import Mathlib.NumberTheory.Chebyshev
-- Adapted from GoldbachProgression.progressionBound_of_smoothedTwistedBound.
namespace GoldbachProgression
open GoldbachSmoothing
set_option maxHeartbeats 1000000 in
theorem nonprincipal12 (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X : ℕ), 2 ≤ X → χ ≠ 1 →
      ‖twistedVonMangoldt χ X‖ ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  obtain ⟨D, hD, hEstimate⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D+1, by positivity, ?_⟩
  intro q _ χ X hX hχ
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hz : M = 0 := by simp [M, Goldbach.principalFlag, hχ]
  rw [hz, sub_zero] at hAM
  change ‖S‖ ≤ (D+1)*h*L^2
  exact (norm_le_norm_sub_add S A).trans ((add_le_add hXS hAM).trans_eq (by ring))
#print axioms nonprincipal12
end GoldbachProgression
namespace QuarterFifth.Dyadic11
open Finset DirichletCharacter
open scoped Classical
noncomputable section

open GoldbachProgression ArithmeticFunction
def pf12 {n : ℕ} (χ : DirichletCharacter ℂ n) (s : ℕ) : ℂ :=
  if s.Prime then χ s else 0
def theta12 {n : ℕ} (χ : DirichletCharacter ℂ n) (X : ℕ) : ℂ :=
  ∑ s ∈ range (X+1), pf12 χ s * (Real.log s : ℂ)

theorem powers12 {n : ℕ} (χ : DirichletCharacter ℂ n) (X : ℕ) (hx : 1 ≤ X) :
    ‖theta12 χ X‖ ≤ ‖twistedVonMangoldt χ X‖ + 2*Real.sqrt X*Real.log X := by
  have hh := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ X by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hh
  refine (norm_le_norm_sub_add _ (twistedVonMangoldt χ X)).trans ?_
  rw [add_comm]
  refine add_le_add le_rfl (le_trans ?_ hh)
  unfold theta12 twistedVonMangoldt
  rw [← sum_sub_distrib, sum_filter]
  have he : Ioc 0 X = (range (X+1)).erase 0 := by
    ext i
    simp only [mem_Ioc, mem_erase, mem_range]
    omega
  rw [he, ← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < X+1))]
  simp only [pf12, Nat.not_prime_zero, ↓reduceIte, zero_mul, ArithmeticFunction.map_zero,
    Complex.ofReal_zero, mul_zero, sub_zero, zero_add]
  refine norm_sum_le_of_le _ fun i _ => ?_
  by_cases hi : i.Prime
  · simp [hi, vonMangoldt_apply_prime]
  · simp only [hi, ↓reduceIte, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)

theorem abel12 (f : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w)
    (H : ℝ) (M : ℕ) (h : ∀ i < M, ‖∑ j ∈ range (i+1), f j‖ ≤ H) :
    ‖(∑ j ∈ range M, f j * (w j : ℂ)) -
      (∑ j ∈ range M, f j) * (w M : ℂ)‖ ≤ H*(w 0-w M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    let S := ∑ j ∈ range M, f j
    let T := ∑ j ∈ range M, f j * (w j : ℂ)
    have he : (∑ j ∈ range (M+1), f j * (w j : ℂ)) -
        (∑ j ∈ range (M+1), f j) * (w (M+1) : ℂ) =
        T-S*(w M : ℂ) + (∑ j ∈ range (M+1), f j) * ((w M-w (M+1) : ℝ) : ℂ) := by
      simp only [T,S,sum_range_succ,Complex.ofReal_sub]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ M)))]
    exact (add_le_add (ih fun i hi => h i (by omega))
      (mul_le_mul_of_nonneg_right (h M (by omega)) (sub_nonneg.mpr (hw (Nat.le_succ M))))).trans_eq
      (by ring)

def w12 (j : ℕ) := (Real.log (max (2:ℝ) j))⁻¹

theorem primePrefix12 {n : ℕ} (χ : DirichletCharacter ℂ n) (H : ℝ) (M : ℕ)
    (hh : 0 ≤ H) (h : ∀ i < M, ‖theta12 χ i‖ ≤ H) :
    ‖∑ j ∈ range M, pf12 χ j‖ ≤ H*w12 0 := by
  have hw (i : ℕ) : 0 < Real.log (max (2:ℝ) i) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have ha : Antitone w12 := by
    intro i j hij
    unfold w12
    exact inv_anti₀ (hw i) (Real.log_le_log (by positivity) (max_le_max le_rfl (Nat.cast_le.mpr hij)))
  let f := fun j => pf12 χ j * (Real.log j : ℂ)
  have he (j : ℕ) : f j * (w12 j : ℂ) = pf12 χ j := by
    by_cases hj : j.Prime
    · have hm : (2:ℝ) ≤ j := by exact_mod_cast hj.two_le
      have hn : Real.log j ≠ 0 := (Real.log_pos (by linarith : (1:ℝ) < j)).ne'
      unfold f w12
      rw [max_eq_right hm, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, mul_one]
    · simp [f,pf12,hj]
  have ht := abel12 f w12 ha H M h
  simp_rw [he] at ht
  have hs : ‖∑ j ∈ range M, f j‖ ≤ H := by
    cases M with
    | zero => simpa using hh
    | succ m => exact h m (Nat.lt_succ_self _)
  refine (norm_le_norm_sub_add _ ((∑ j ∈ range M, f j) * (w12 M : ℂ))).trans ?_
  have hp : 0 ≤ w12 M := (inv_pos.mpr (hw M)).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  exact (add_le_add ht (mul_le_mul_of_nonneg_right hs hp)).trans_eq (by ring)

def thetaCap12 (C : ℝ) (Q M : ℕ) :=
  C*Real.sqrt M*(Real.log (2*(Q:ℝ)*M))^2 + 2*Real.sqrt M*Real.log M

theorem grhPrefix12 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q M n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n),
      n ≤ Q → χ ≠ 1 → ∀ u ≤ M,
      ‖∑ j ∈ range u, pf12 χ j‖ ≤ thetaCap12 C Q M * w12 0 := by
  obtain ⟨C,hC,h⟩ := nonprincipal12 hg
  refine ⟨C,hC,?_⟩
  intro Q M n _ χ hn hc u hu
  have hp : 0 ≤ Real.log M := Real.log_natCast_nonneg _
  have hh : 0 ≤ thetaCap12 C Q M := by unfold thetaCap12; positivity
  refine primePrefix12 χ _ u hh fun i hi => ?_
  by_cases hx : 2 ≤ i
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have h2 : (2:ℝ) ≤ i := by exact_mod_cast hx
    have h3 : i ≤ M := by omega
    have h4 : (1:ℝ) ≤ 2*n*i := by nlinarith
    have h5 := Real.log_nonneg h4
    have h6 : (1:ℝ) ≤ i := by linarith
    have h7 := Real.log_nonneg h6
    refine (powers12 χ i (by omega)).trans (add_le_add ((h n χ i hx hc).trans ?_) ?_)
    · change _ ≤ C*Real.sqrt M*(Real.log (2*(Q:ℝ)*M))^2
      gcongr
    · change _ ≤ 2*Real.sqrt M*Real.log M
      gcongr
  · interval_cases i <;> simpa [theta12, sum_range_succ, pf12] using hh
#print axioms powers12
#print axioms grhPrefix12
end
end QuarterFifth.Dyadic11

