import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
open ArithmeticFunction

theorem Conjectures.Goldbach.RoughHighProductTripleTest : (by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    let u := n.minFac
    let m := n / u
    let v := m.minFac
    n < (u * v)^2 →
      ArithmeticFunction.cardFactors n ≤ 3 ∧
      ((ArithmeticFunction.cardFactors n = 3 ∧ Squarefree n) ↔
        (u < v ∧ v^2 < m))) := by
  intro n hn
  dsimp only
  let u := n.minFac
  let m := n / u
  let v := m.minFac
  change n < (u * v)^2 → _ ∧ ((_ ∧ _) ↔ u < v ∧ v^2 < m)
  intro h
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have en : u * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at en; omega)
  have cn : cardFactors n = 1 + cardFactors m := by
    rw [← en, cardFactors_mul hu.ne_zero hm.ne', cardFactors_apply_prime hu]
  by_cases e : m = 1
  · have vv : v = 1 := by simp [v, e]
    have := hu.two_le
    rw [cn, e, cardFactors_one, vv]
    omega
  have hv : v.Prime := Nat.minFac_prime e
  let w := m / v
  have em : v * w = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at em; omega)
  have huv : u ≤ v := Nat.minFac_le_of_dvd hv.two_le (dvd_trans (Nat.minFac_dvd m) (by rw [← en]; exact dvd_mul_left _ _))
  have cm : cardFactors m = 1 + cardFactors w := by
    rw [← em, cardFactors_mul hv.ne_zero hw.ne', cardFactors_apply_prime hv]
  by_cases ew : w = 1
  · have := hv.two_le
    rw [cn, cm, ew, cardFactors_one, ← em, ew, mul_one]
    have : v ≤ v^2 := by nlinarith
    omega
  have hvw : v ≤ w.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime ew).two_le
    (dvd_trans (Nat.minFac_dvd w) (by rw [← em]; exact dvd_mul_left _ _))
  have wp : w.Prime := by
    by_contra bad
    have b : u * v ≤ w := le_trans (Nat.mul_le_mul (huv.trans hvw) hvw)
      (by rw [← sq]; exact Nat.minFac_sq_le_self hw bad)
    apply h.not_ge
    calc
      (u*v)^2 = (u*v)*(u*v) := sq _
      _ ≤ (u*v)*w := Nat.mul_le_mul_left _ b
      _ = n := by rw [mul_assoc,em,en]
  have vw := hvw.trans (Nat.minFac_le hw)
  rw [cn, cm, cardFactors_apply_prime wp]
  refine ⟨by decide, ?_⟩
  rw [← en, ← em, Nat.squarefree_mul_iff, Nat.coprime_mul_iff_right, Nat.squarefree_mul_iff,
    Nat.coprime_primes hu hv, Nat.coprime_primes hu wp, Nat.coprime_primes hv wp,
    sq, mul_lt_mul_iff_right₀ hv.pos]
  exact ⟨fun h => ⟨lt_of_le_of_ne huv h.2.1.1, lt_of_le_of_ne vw h.2.2.2.1⟩,
    fun h => ⟨rfl, ⟨h.1.ne, (h.1.trans h.2).ne⟩, hu.squarefree, h.2.ne, hv.squarefree, wp.squarefree⟩⟩
