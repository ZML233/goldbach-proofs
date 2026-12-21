import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Bsd386Euler : (by
  classical
  exact
    let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    ∀ p : ℕ, p.Prime → 23<p → |(A p:ℝ)| ≤ 2*Real.sqrt p →
     ∀ x : ℝ, |x|<1 → HasSum (fun k : ℕ => B p (k+1)*x^k) ((2*t p-2*x)/(1-2*t p*x+x^2))) := by
  classical
  intro A t z B p hp _ h x hx
  have pos : 0 < 2 * Real.sqrt p := by have := hp.pos; positivity
  have ht : |t p| ≤ 1 := by
    unfold t;rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul];exact h
  have hs := Real.sq_sqrt (show 0 ≤ 1 - t p ^ 2 by nlinarith [sq_abs (t p),abs_nonneg (t p)])
  have zn : ‖z p‖ = 1 := by
    have q : Complex.normSq (z p) = 1 := by
      rw [Complex.normSq_apply];simp [z];nlinarith
    have := Complex.sq_norm (z p)
    nlinarith [norm_nonneg (z p)]
  have t1 : ‖z p * (x:ℂ)‖ < 1 := by simpa [norm_mul,zn,Real.norm_eq_abs] using hx
  have c := (Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one t1).mul_left (z p))).mul_left (2:ℝ)
  have den : Complex.normSq (1 - z p * (x:ℂ)) = 1-2*t p*x+x^2 := by
    rw [Complex.normSq_apply];simp [z];linear_combination x^2 * hs
  have val : 2 * (z p * (1-z p*(x:ℂ))⁻¹).re = (2*t p-2*x)/(1-2*t p*x+x^2) := by
    rw [Complex.mul_re,Complex.inv_re,Complex.inv_im,den]
    simp [z]
    ring_nf
    <;> linear_combination -2*x*(1-2*t p*x+x^2)⁻¹ * hs
  rw [val] at c
  convert c using 1
  funext k
  simp [B,mul_pow,pow_succ',mul_assoc,← Complex.ofReal_pow]
  <;> ring
