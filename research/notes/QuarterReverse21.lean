import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
namespace QuarterFifth.Reverse21

/-- Evaluation of the actual divisor sum on rough inputs. -/
theorem roughSquare (D : Finset ℕ) (w : ℕ → ℝ) (m r : ℕ)
    (one : 1 ∈ D) (unit : w 1 = 1)
    (support : ∀ d ∈ D, 1 ≤ d ∧ d ≤ r)
    (rough : ∀ d : ℕ, 1 ≤ d → d ≤ r → d ∣ m → d = 1) :
    (∑ d ∈ D.filter (fun d => d ∣ m), w d)^2 = 1 := by
  have h : D.filter (fun d => d ∣ m) = {1} := by
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd,hm⟩
      exact rough d (support d hd).1 (support d hd).2 hm
    · rintro rfl
      exact ⟨one,one_dvd _⟩
  rw [h, sum_singleton, unit, one_pow]

/-- Count rough hits of a fixed marker by the full marked quadratic form.
    x indexes product pairs, n x is their complement. -/
theorem marked {α : Type} (B : Finset α) (D : Finset ℕ) (w : ℕ → ℝ)
    (n : α → ℕ) (a r : ℕ) (one : 1 ∈ D) (unit : w 1 = 1)
    (support : ∀ d ∈ D, 1 ≤ d ∧ d ≤ r)
    (T : Finset α) (sub : T ⊆ B) (hit : ∀ x ∈ T, a ∣ n x)
    (rough : ∀ x ∈ T, ∀ d : ℕ, 1 ≤ d → d ≤ r → d ∣ n x → d = 1) :
    (T.card : ℝ) ≤ ∑ x ∈ B, if a ∣ n x then
      (∑ d ∈ D.filter (fun d => d ∣ n x), w d)^2 else 0 := by
  let f := fun x => if a ∣ n x then
      (∑ d ∈ D.filter (fun d => d ∣ n x), w d)^2 else (0 : ℝ)
  have h : ∑ x ∈ T, f x = ∑ _x ∈ T, (1 : ℝ) := by
    apply sum_congr rfl
    intro x hx
    dsimp [f]
    rw [ite_eq_left (hit x hx)]
    exact roughSquare D w (n x) r one unit support (rough x hx)
  have h' : ∑ x ∈ T, f x ≤ ∑ x ∈ B, f x := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro x _ _
    dsimp [f]
    split
    · exact sq_nonneg _
    · exact le_rfl
  rw [h] at h'
  simpa using h'

/-- Marked version of ChenG3SwitchedUpper.selberg_upper_sieve's finite expansion. -/
theorem expand {α : Type} (B : Finset α) (D : Finset ℕ) (w : ℕ → ℝ)
    (n : α → ℕ) (a : ℕ) :
    (∑ x ∈ B, if a ∣ n x then
      (∑ d ∈ D.filter (fun d => d ∣ n x), w d)^2 else 0) =
    ∑ d ∈ D, ∑ e ∈ D, w d * w e *
      ((B.filter (fun x => Nat.lcm a (Nat.lcm d e) ∣ n x)).card : ℝ) := by
  have aux : ∀ x ∈ B, (if a ∣ n x then
      (∑ d ∈ D.filter (fun d => d ∣ n x), w d)^2 else 0) =
      ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm a (Nat.lcm d e) ∣ n x then w d * w e else 0 := by
    intro x _
    by_cases ha : a ∣ n x
    · rw [ite_eq_left ha, sq, sum_filter, sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases hd : d ∣ n x <;> by_cases he : e ∣ n x <;>
        simp [Nat.lcm_dvd_iff, ha, hd, he]
    · simp [Nat.lcm_dvd_iff, ha]
  rw [sum_congr rfl aux, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

#print axioms expand
theorem corner {t x y z : ℝ} (ht : t < 0.09)
    (hy : x ≤ y) (hz : y ≤ z) (hl : 0.4097 ≤ x+y+z)
    (hu : x+y+z ≤ 0.410000001) (hs : 0.0896 ≤ t) :
    t+x+y+2*0.067 < 0.499999 ∧ 1 < t+x+y+6*z := by
  constructor <;> linarith

theorem costs :
    (0.507971 : ℝ) + 0.016067 < 0.525 ∧
    (0.525 : ℝ)*0.02/0.49 < 0.02143 ∧
    (0.525 : ℝ)*0.00000002/0.49999999 < 0.000000022 ∧
    (0.525 : ℝ)*0.004^3/(144*0.249^4) < 0.000000062 := by
  norm_num

theorem transfer {X c lo d₂ d₃ d₄ A B err : ℝ}
    (h : X = c + lo + d₂ + d₃ + d₄ + A + B + err)
    (hc : c ≤ 0.000119) (ha : A ≤ 0.000125) (he : err ≤ 0.000009)
    (hb : B ≤ 0.000000022) (hf : d₄ ≤ 0.000000062)
    (fail : 0.00736699 ≤ X) :
    0.0071139 < lo + d₂ + d₃ := by linarith

#print axioms roughSquare
#print axioms marked
#print axioms corner
#print axioms costs
#print axioms transfer
end QuarterFifth.Reverse21
