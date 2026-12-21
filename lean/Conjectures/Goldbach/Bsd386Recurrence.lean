import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Bsd386Recurrence : (by
  classical
  exact
    let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    ∀ p : ℕ, p.Prime → 23<p → |(A p:ℝ)| ≤ 2*Real.sqrt p →
     ∀ k : ℕ, B p (k+2)=2*t p*B p (k+1)-B p k ∧ |B p k| ≤ 2) := by
  classical
  intro A t z B p hp _ h k
  have pos : 0 < 2 * Real.sqrt p := by have := hp.pos; positivity
  have ht : |t p| ≤ 1 := by
    unfold t;rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul];exact h
  have hs := Real.sq_sqrt (show 0 ≤ 1 - t p ^ 2 by nlinarith [sq_abs (t p),abs_nonneg (t p)])
  have zn : ‖z p‖ = 1 := by
    have q : Complex.normSq (z p) = 1 := by
      rw [Complex.normSq_apply];simp [z];nlinarith
    have := Complex.sq_norm (z p)
    nlinarith [norm_nonneg (z p)]
  constructor
  · have e : z p ^ 2 = 2*(t p:ℂ)*z p - 1 := by
      rw [pow_two] at hs; simp only [pow_two] at hs
      apply Complex.ext <;> simp [z,pow_two] <;> nlinarith
    unfold B
    rw [pow_add,e,pow_succ];simp;ring
  unfold B
  have a := Complex.abs_re_le_norm (z p ^ k)
  rw [norm_pow,zn,one_pow] at a
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
