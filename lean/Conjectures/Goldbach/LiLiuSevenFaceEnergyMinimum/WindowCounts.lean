import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.WindowCountCore

namespace GoldbachWindowCounts


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallPrimes_lt {r : ℕ} (h : r ∈ smallPrimes) : r < 33 := by
  simp [smallPrimes] at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem tabA : ∀ i : Fin 33,
    (i.val ∈ smallPrimes ↔ Nat.Prime i.val ∧ i.val ^ 3 ≤ 32768) := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem tabB : ∀ i : Fin 33,
    (i.val ∈ smallPrimes ↔ Nat.Prime i.val ∧ i.val ^ 3 ≤ 32772) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem mem_smallPrimes {n r : ℕ} (hn : n = 32768 ∨ n = 32772) :
    r ∈ smallPrimes ↔ Nat.Prime r ∧ r ^ 3 ≤ n := by
  by_cases hr : r < 33
  · rcases hn with rfl | rfl
    · exact tabA ⟨r, hr⟩
    · exact tabB ⟨r, hr⟩
  · have h33 : 33 ^ 3 ≤ r ^ 3 := by
      exact Nat.pow_le_pow_left (by omega : 33 ≤ r) 3
    constructor
    · exact fun h => (hr (smallPrimes_lt h)).elim
    · rintro ⟨_, h⟩
      rcases hn with rfl | rfl <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem mem_face {n p r : ℕ} (hn : n = 32768 ∨ n = 32772) :
    r ∈ face n p ↔ Nat.Prime r ∧ r ^ 3 ≤ n ∧ r ∣ n - p := by
  simp only [face, List.mem_filter, decide_eq_true_eq, mem_smallPrimes hn, and_assoc]

/-- Counts primes p in [ceil(n/3),floor(2n/3)] with exactly the given face. -/
def centralCount (n : ℕ) (t : List ℕ) : ℕ :=
  ∑ p ∈ Finset.Ico ((n+2)/3) (2*n/3+1), if Nat.Prime p ∧ face n p = t then 1 else 0


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem wheel_eq : wheel = Nat.factorial 181 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem trial_iff {p : ℕ} (hlo : 181 < p) (hhi : p < 182 * 182) :
    trial p = true ↔ Nat.Prime p := by
  simp only [trial, decide_eq_true_eq, wheel_eq]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hroot hdiv
    have hs : Nat.sqrt p < 182 := Nat.sqrt_lt.mpr hhi
    have hf : d ∣ Nat.factorial 181 := Nat.dvd_factorial (by omega) (by omega)
    have h1 := Nat.dvd_gcd hdiv hf
    rw [h] at h1
    have hd1 := Nat.le_of_dvd Nat.zero_lt_one h1
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt hlo) (hp.dvd_factorial.mp h))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem scan_nat_sum (f : ℕ → ℕ) (lo len : ℕ) :
    scan f lo len = ∑ p ∈ Finset.Ico lo (lo+len), f p := by
  induction len with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih, Nat.add_succ, Finset.sum_Ico_succ_top (by omega : lo ≤ lo+k)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem central_eq_count {n : ℕ} (hn : n = 32768 ∨ n = 32772)
    (t : List ℕ) : centralCount n t = count n ((n+2)/3) (2*n/3+1) t := by
  unfold centralCount count
  rw [scan_nat_sum]
  have bounds : (n+2)/3 + (2*n/3+1-(n+2)/3) = 2*n/3+1 := by
    rcases hn with rfl | rfl <;> decide
  rw [bounds]
  apply Finset.sum_congr rfl
  intro p hp
  rcases Finset.mem_Ico.mp hp with ⟨hp₁, hp₂⟩
  have hh : 181 < p ∧ p < 182 * 182 := by
    rcases hn with rfl | rfl <;> norm_num at hp₁ hp₂ ⊢ <;> omega
  simp only [indicator, trial_iff hh.1 hh.2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem counts32768 :
  [centralCount 32768 [3],
   centralCount 32768 [5],
   centralCount 32768 [13],
   centralCount 32768 [3, 5],
   centralCount 32768 [3, 13],
   centralCount 32768 [5, 13],
   centralCount 32768 [3, 5, 13]] = [224, 76, 16, 68, 26, 14, 4] := by
  simpa only [central_eq_count (n := 32768) (Or.inl rfl)] using rawCounts32768

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem counts32772 :
  [centralCount 32772 [5],
   centralCount 32772 [7],
   centralCount 32772 [11],
   centralCount 32772 [5, 7],
   centralCount 32772 [5, 11],
   centralCount 32772 [7, 11],
   centralCount 32772 [5, 7, 11]] = [154, 82, 52, 33, 20, 10, 4] := by
  simpa only [central_eq_count (n := 32772) (Or.inr rfl)] using rawCounts32772


end GoldbachWindowCounts
