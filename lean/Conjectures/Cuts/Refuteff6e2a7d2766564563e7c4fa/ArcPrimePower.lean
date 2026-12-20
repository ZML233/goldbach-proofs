import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcPrimeBase
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Removing higher prime powers and passing from initial sums to intervals. -/

namespace GN06.Arc

open Finset ArithmeticFunction
open scoped Classical
noncomputable section

variable {q : ℕ}

def charErr (χ : DirichletCharacter ℂ q) (lo hi : ℕ) (β : ℝ) : ℂ :=
  (∑ n ∈ Icc lo hi, (logPrime n : ℂ) * χ (n : ZMod q) * phase (n * β)) -
    if χ = 1 then (∑ n ∈ Icc lo hi, phase (n * β)) else 0

private theorem gap_nonneg (n : ℕ) : 0 ≤ vonMangoldt n - logPrime n := by
  by_cases hp : n.Prime
  · rw [logPrime, ite_eq_left hp, vonMangoldt_apply_prime hp, sub_self]
  · rw [logPrime, ite_eq_right hp, sub_zero]
    exact vonMangoldt_nonneg

theorem power_gap (N : ℕ) :
    (∑ n ∈ Icc 1 N, (vonMangoldt n - logPrime n)) ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
    sum_filter, ← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (Nat.zero_le _) le_rfl)
    (fun n _ _ => gap_nonneg n)

theorem remove_powers (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ) :
    ‖(∑ n ∈ Icc 1 N, (logPrime n : ℂ) * χ (n : ZMod q) * phase (n * β)) -
      expSum (fun n => vM n * χ (n : ZMod q)) N β‖ ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [norm_sub_rev, expSum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (power_gap N))
  intro n _
  rw [← sub_mul, ← sub_mul, vM, ← Complex.ofReal_sub, norm_mul, phase_norm, mul_one,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gap_nonneg n)]
  exact mul_le_of_le_one_right (gap_nonneg n) (χ.norm_le_one _)

private theorem split_sum (f : ℕ → ℂ) {lo hi : ℕ} (hlo : 3 ≤ lo) (hlh : lo ≤ hi) :
    (∑ n ∈ Icc lo hi, f n) = (∑ n ∈ Icc 1 hi, f n) - ∑ n ∈ Icc 1 (lo-1), f n := by
  have hd : Disjoint (Icc lo hi) (Icc 1 (lo-1)) := by
    rw [disjoint_left]
    intro n hn hm
    simp only [mem_Icc] at hn hm
    omega
  have hu : Icc lo hi ∪ Icc 1 (lo-1) = Icc 1 hi := by
    ext n
    simp only [mem_union, mem_Icc]
    omega
  rw [eq_sub_iff_add_eq, ← sum_union hd, hu]

theorem charErr_split (χ : DirichletCharacter ℂ q) {lo hi : ℕ}
    (hlo : 3 ≤ lo) (hlh : lo ≤ hi) (β : ℝ) :
    charErr χ lo hi β = charErr χ 1 hi β - charErr χ 1 (lo-1) β := by
  unfold charErr
  rw [split_sum _ hlo hlh, split_sum (fun n => phase (n * β)) hlo hlh]
  by_cases hc : χ = 1
  · simp only [ite_eq_left hc]
    abel
  · simp only [ite_eq_right hc, sub_zero]

private theorem log_scale [NeZero q] {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Real.log (2 * (q : ℝ) * N) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hfour : (4 : ℝ) ≤ 2 * (q : ℝ) * N := calc
    _ = 2 * (1 : ℝ) * 2 := by norm_num
    _ ≤ _ := by gcongr
  exact (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))

theorem charErr_initial (h : Character) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ),
      2 ≤ N → |β| ≤ 1 / 2 →
      ‖charErr χ 1 N β‖ ≤
        K * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) * Real.log (2 * q * N) ^ 2 := by
  obtain ⟨K, hK, hχ⟩ := h
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨(1 + |D|) + K, by linarith [abs_nonneg D], ?_⟩
  intro q _ χ N β hN hβ
  have hw := hχ q χ N β hN hβ
  have h1 : expSum (fun _ => 1) N β = ∑ n ∈ Icc 1 N, phase (n * β) := by
    simp [expSum]
  rw [h1] at hw
  have hL : 1 ≤ Real.log (2 * (q : ℝ) * N) ^ 2 := one_le_pow₀ (log_scale hN)
  have hT : 1 ≤ Real.sqrt (1 + (N : ℝ) * |β|) := by
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have herror : Chebyshev.psi N - Chebyshev.theta N ≤
      (1 + |D|) * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) *
        Real.log (2 * (q : ℝ) * N) ^ 2 := by
    calc
      _ ≤ D * Real.sqrt N := hD N
      _ ≤ (1 + |D|) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (Real.sqrt_nonneg _)
      _ ≤ (1 + |D|) * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) :=
        le_mul_of_one_le_right (by positivity) hT
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  unfold charErr
  rw [← sub_add_sub_cancel _ (expSum (fun n => vM n * χ (n : ZMod q)) N β) _]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add ((remove_powers χ N β).trans herror) hw).trans_eq (by ring)

private theorem endpoint_scale [NeZero q] {K : ℝ} (hK : 0 ≤ K)
    {N X : ℕ} (hN : 2 ≤ N) (hNX : N ≤ 2 * X) (β : ℝ) :
    K * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) *
        Real.log (2 * (q : ℝ) * N) ^ 2 ≤
    (2 * K) * Real.sqrt X * Real.sqrt (1 + 2 * (X : ℝ) * |β|) *
        Real.log (4 * (q : ℝ) * X) ^ 2 := by
  have hnx : (N : ℝ) ≤ 2 * X := by exact_mod_cast hNX
  have hs : Real.sqrt N ≤ 2 * Real.sqrt X := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hl : Real.log (2 * (q : ℝ) * N) ≤ Real.log (4 * (q : ℝ) * X) := by
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ 2 * (q : ℝ) * (2 * X) := by gcongr
      _ = _ := by ring
  have hlog := zero_le_one.trans (log_scale (q := q) hN)
  have ht : Real.sqrt (1 + (N : ℝ) * |β|) ≤ Real.sqrt (1 + 2 * (X : ℝ) * |β|) := by
    gcongr
  rw [show 2 * K * Real.sqrt X = K * (2 * Real.sqrt X) by ring]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs hK) ht
    (Real.sqrt_nonneg _) (by positivity)) (pow_le_pow_left₀ hlog hl 2)
    (sq_nonneg _) (by positivity)

theorem charErr_interval (h : Character) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (lo hi X : ℕ) (β : ℝ), 3 ≤ lo → lo ≤ hi → hi ≤ 2 * X → |β| ≤ 1 / 2 →
      ‖charErr χ lo hi β‖ ≤
        C * Real.sqrt X * Real.sqrt (1 + 2 * (X : ℝ) * |β|) *
          Real.log (4 * (q : ℝ) * X) ^ 2 := by
  obtain ⟨K, hK, hinit⟩ := charErr_initial h
  refine ⟨4 * K, by linarith, ?_⟩
  intro q _ χ lo hi X β hlo hlh hh hβ
  have hlow : 2 ≤ lo - 1 := by omega
  have hhigh : 2 ≤ hi := by omega
  have hpos := zero_le_one.trans hK
  have hiBound := (hinit q χ hi β hhigh hβ).trans
    (endpoint_scale hpos hhigh hh β)
  have loBound := (hinit q χ (lo - 1) β hlow hβ).trans
    (endpoint_scale hpos hlow (show lo - 1 ≤ 2 * X by omega) β)
  rw [charErr_split χ hlo hlh]
  exact (norm_sub_le _ _).trans ((add_le_add hiBound loBound).trans_eq (by ring))

end
end GN06.Arc
