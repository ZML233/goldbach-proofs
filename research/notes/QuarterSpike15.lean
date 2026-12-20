import QuarterEnvelope15
namespace QuarterFifth.Dyadic11
open Finset
open scoped Classical
noncomputable section

theorem spike15 (I : Finset ℕ) (j : ℕ) (hj : j ∈ I) (a : ℝ)
    (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ I, |if i = j then a else (0 : ℝ)| ^ k) = |a| ^ k := by
  rw [sum_eq_single_of_mem j hj]
  · simp
  · intro i _ hi
    simp [hi,zero_pow hk.ne']

theorem momentGate15 (I : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) (h : (∑ i ∈ I, |x i| ^ k) < τ ^ k) :
    ∀ i ∈ I, |x i| < τ := by
  intro i hi
  by_contra! hbad
  exact h.not_ge ((pow_le_pow_left₀ hτ hbad k).trans
    (single_le_sum (f := fun j => |x j| ^ k) (fun j _ => by positivity) hi))

/-- x = normalized signed discrepancy, z = normalized signed minor arc.
The common deterministic shift is c. -/
theorem minorGate15 {x z c r τ : ℝ} (h : |x-z-c| ≤ r)
    (hz : |z| < τ - |c| - r) : |x| < τ := by
  rw [abs_le] at h
  rw [abs_lt] at hz ⊢
  constructor <;> linarith [le_abs_self c,neg_le_abs c]

theorem oneSide15 {x z c r τ : ℝ} (h : |x-z-c| ≤ r)
    (hz : z < τ - c - r) : x < τ := by
  linarith [(abs_le.mp h).2]

theorem margin15 {x z c : ℝ} (hc : |c| ≤ 0.000119)
    (h : |x-z-c| ≤ 0.000001) :
    (|z| ≤ 0.011916 → |x| < 0.01203679) ∧
    (|z| ≤ 0.007246 → |x| < 0.00736699) := by
  constructor <;> intro hz <;> apply minorGate15 h <;> linarith

end
end QuarterFifth.Dyadic11
