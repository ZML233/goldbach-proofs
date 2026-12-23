import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ExplorepFGramAux

theorem gram (A : Finset ℕ) (a b : ℕ → ℝ) :
    2*((∑ i ∈ A, a i * a i)*(∑ i ∈ A, b i * b i) -
      (∑ i ∈ A, a i * b i)^2) =
    ∑ i ∈ A, ∑ j ∈ A, (a i*b j-a j*b i)^2 := by
  let U := ∑ i ∈ A, a i*a i
  let V := ∑ i ∈ A, b i*b i
  let C := ∑ i ∈ A, a i*b i
  have row (i : ℕ) :
      (∑ j ∈ A, (a i*b j-a j*b i)^2) =
        (a i*a i)*V - (2*(a i*b i))*C + (b i*b i)*U := by
    calc
      _ = ∑ j ∈ A, ((a i*a i)*(b j*b j) - (2*(a i*b i))*(a j*b j) +
          (b i*b i)*(a j*a j)) := by
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, U, V, C]
  change 2*(U*V-C^2) = _
  simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  change 2*(U*V-C^2) = U*V-(2*C)*C+V*U
  ring

theorem cross_eq (s t x y : ℝ) (hs : 0 < s) (hst : s < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (s/(s+x))*(t/(t+y))-(s/(s+y))*(t/(t+x)) = 0 ↔ x=y := by
  have ht : 0 < t := hs.trans hst
  have h₁ : s+x ≠ 0 := by positivity
  have h₂ : s+y ≠ 0 := by positivity
  have h₃ : t+x ≠ 0 := by positivity
  have h₄ : t+y ≠ 0 := by positivity
  have hden : (s+x)*(t+y)*(s+y)*(t+x) ≠ 0 := by positivity
  have hcalc :
      (s/(s+x))*(t/(t+y))-(s/(s+y))*(t/(t+x)) =
        (s*t*(t-s)*(y-x))/((s+x)*(t+y)*(s+y)*(t+x)) := by
    field_simp [h₁,h₂,h₃,h₄]
    ring
  constructor
  · intro h
    rw [hcalc] at h
    have hz := (div_eq_iff hden).mp h
    have hstp : 0 < s*t*(t-s) := mul_pos (mul_pos hs ht) (sub_pos.mpr hst)
    have hh : y-x = 0 := (mul_eq_zero.mp (by simpa only [zero_mul] using hz)).resolve_left hstp.ne'
    exact (sub_eq_zero.mp hh).symm
  · intro h
    rw [h, sub_self]

end ExplorepFGramAux

theorem Conjectures.Goldbach.ExplorepFStieltjesGramDefect : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    ∀ s t : ℝ, 0 < s → s < t →
    let f := fun u : ℝ => fun m : ℕ => u/(u+x m)
    let G := fun u v : ℝ => ∑ m ∈ A, f u m * f v m
    (0 < G s s * G t t - G s t ^ 2 ↔ ∃ i ∈ A, ∃ j ∈ A, x i ≠ x j)) := by
  classical
  intro N hN hEven
  let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
  let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
  let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
  let f := fun u : ℝ => fun m : ℕ => u/(u+x m)
  let G := fun u v : ℝ => ∑ m ∈ A, f u m * f v m
  change ∀ s t : ℝ, 0 < s → s < t →
    (0 < G s s * G t t - G s t ^ 2 ↔ ∃ i ∈ A, ∃ j ∈ A, x i ≠ x j)
  intro s t hs hst
  let c (i j : ℕ) := f s i * f t j - f s j * f t i
  have hx (i : ℕ) : 0 ≤ x i := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hc (i j : ℕ) : c i j = 0 ↔ x i = x j :=
    ExplorepFGramAux.cross_eq s t (x i) (x j) hs hst (hx i) (hx j)
  have hg : 2*(G s s * G t t - G s t ^ 2) = ∑ i ∈ A, ∑ j ∈ A, (c i j)^2 :=
    ExplorepFGramAux.gram A (f s) (f t)
  constructor
  · intro hp
    by_contra h
    have hzero : (∑ i ∈ A, ∑ j ∈ A, (c i j)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hxe : x i = x j := by
        by_contra hne
        exact h ⟨i, hi, j, hj, hne⟩
      simp only [(hc i j).mpr hxe, zero_pow (by decide : 2 ≠ 0)]
    linarith
  · rintro ⟨i, hi, j, hj, hne⟩
    have hcne : c i j ≠ 0 := fun h => hne ((hc i j).mp h)
    have hpij : 0 < (c i j)^2 := sq_pos_of_ne_zero hcne
    have hin : (c i j)^2 ≤ ∑ k ∈ A, (c i k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (c i k)) hj
    have hout : (∑ k ∈ A, (c i k)^2) ≤ ∑ k ∈ A, ∑ l ∈ A, (c k l)^2 :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (c k l))) hi
    linarith

