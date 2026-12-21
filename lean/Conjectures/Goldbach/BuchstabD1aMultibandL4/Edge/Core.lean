import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Interface
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith

/- A truncated Buchstab decomposition on the prime variable.
   The replacement unit for a single large prime is 1. Two large
   primes charge one half each, and a single large prime with a
   cofactor below M charges zero. -/
noncomputable section
namespace L4Edge
open Finset
open scoped Classical

structure Level (N : ℕ) (m : ℝ) : Prop where
  size : 1 < N
  low : 1/3 < m
  high : m ≤ 0.361

def Rough (N : ℕ) (m : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, floorExp m ≤ expo N p

def unit (N : ℕ) (m : ℝ) (q : ℕ) : ℝ :=
  if expo N q < m then 1 - rate m (expo N q) else 0

def core (N : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  if Rough N m n then 1 - ∑ p ∈ n.primeFactors, unit N m p else 0

def charge (N : ℕ) (m : ℝ) (y : ℕ) : ℝ :=
  if expo N y < m then 0 else if ∃ p ∈ y.primeFactors, m ≤ expo N p then 1/2 else 1

def part (N : ℕ) (m : ℝ) (n p : ℕ) : ℝ :=
  if m ≤ expo N p then charge N m (n/p) else 0

def remain (N : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  1 - ∑ p ∈ n.primeFactors, part N m n p

def major (N : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  core N m n * remain N m n

def W (N : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  if 1-delta ≤ expo N n then major N m n else 0

variable {N n p q : ℕ} {m : ℝ}

theorem span_pos (h : Level N m) : 0 < span m := by
  unfold span delta
  linarith [h.low]

theorem floor_gt (h : Level N m) : 0.277 < floorExp m := by
  unfold floorExp delta
  linarith [h.high]

theorem floor_lt (h : Level N m) : floorExp m < m := by
  unfold floorExp delta
  linarith [h.low]

theorem rate_nn (m t : ℝ) : 0 ≤ rate m t := le_max_left _ _

theorem rate_le (h : Level N m) {t : ℝ} (ht : t ≤ m) : rate m t ≤ 4/3 := by
  apply max_le (by norm_num)
  rw [div_le_iff₀ (span_pos h)]
  unfold pivot
  linarith

theorem rate_below {t : ℝ} (h : Level N m) (ht : t ≤ pivot m) : rate m t = 0 := by
  apply max_eq_left
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (span_pos h).le

theorem rate_three (h : Level N m) {a b c : ℝ} (ht : 1 - delta ≤ a+b+c) :
    2 ≤ rate m a + rate m b + rate m c := by
  have f (t : ℝ) : 2*(t-pivot m)/span m ≤ rate m t := le_max_right _ _
  apply le_trans _ (add_le_add (add_le_add (f a) (f b)) (f c))
  rw [← add_div,← add_div,le_div_iff₀ (span_pos h)]
  unfold pivot span
  linarith

theorem expo_mul (N : ℕ) (hp : 0 < p) (hq : 0 < q) :
    expo N (p*q) = expo N p + expo N q := by
  rw [expo,expo,expo,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem expo_mono (N : ℕ) (hp : 0 < p) (h : p ≤ q) : expo N p ≤ expo N q :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h))
    (Real.log_natCast_nonneg N)

theorem expo_N (h : 1 < N) : expo N N = 1 :=
  div_self (Real.log_pos (by exact_mod_cast h : (1:ℝ) < N)).ne'

@[simp] theorem expo_one (N : ℕ) : expo N 1 = 0 := by simp [expo]
@[simp] theorem expo_zero (N : ℕ) : expo N 0 = 0 := by simp [expo]

theorem expo_pos {a : ℝ} (ha : 0 < a) (he : a ≤ expo N n) : 1 < n := by
  by_contra ht
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt ht) with rfl | rfl <;>
    simp only [expo_zero,expo_one] at he <;> exact ha.not_ge he

theorem expo_rpow (h : 1 < N) (hn : 0 < n) (a : ℝ) :
    a ≤ expo N n ↔ (N:ℝ)^a ≤ n := by
  have hh : (1:ℝ) < N := by exact_mod_cast h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := Real.log_pos hh
  rw [expo,le_div_iff₀ ht,← Real.log_le_log_iff (by positivity) hn',Real.log_rpow (by positivity)]

theorem primeFac (h : p.Prime) : p.primeFactors = {p} := by
  rw [← Nat.toFinset_factors,Nat.primeFactorsList_prime h]
  rfl

theorem fac2 (hp : p.Prime) (hq : q.Prime) : (p*q).primeFactors = {p,q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,primeFac hp,primeFac hq]
  simp

theorem fac3 {r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p*q*r).primeFactors = {p,q,r} := by
  rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    fac2 hp hq,primeFac hr]
  simp

end L4Edge
end
