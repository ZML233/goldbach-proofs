import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz52mLoss : (by
  classical
  exact
    ∀ (S : Finset ℕ) (x : ℕ → ℕ) (w : ℕ → ℝ) (X H : ℕ),
      (∀ i ∈ S, x i ≤ X) →
      let K := fun i j => ((H - Nat.dist (x i) (x j) : ℕ) : ℝ)
      let A := fun t => ∑ i ∈ S.filter (fun i => x i ≤ t ∧ t < x i + H), w i
      2 * (∑ t ∈ Finset.range (X+H), (A t)^2) +
        (∑ i ∈ S, ∑ j ∈ S, K i j * (w i - w j)^2) =
        2 * ∑ i ∈ S, (w i)^2 * ∑ j ∈ S, K i j) := by
  classical
  intro S x w X H hx K A
  let F (i j t : ℕ) := (x i ≤ t ∧ t < x i+H) ∧ (x j ≤ t ∧ t < x j+H)
  have row (t : ℕ) : (A t)^2 =
      ∑ i ∈ S, ∑ j ∈ S, if F i j t then w i * w j else 0 := by
    unfold A
    rw [sq,sum_mul_sum]
    simp only [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases h : x i ≤ t ∧ t < x i+H <;> simp [F,h]
  have cov : (∑ t ∈ range (X+H), (A t)^2) =
      ∑ i ∈ S, ∑ j ∈ S, K i j * (w i*w j) := by
    simp_rw [row]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have he : (range (X+H)).filter (F i j) =
        Ico (max (x i) (x j)) (min (x i+H) (x j+H)) := by
      ext t
      have := hx i hi
      simp only [F,mem_filter,mem_range,mem_Ico]
      omega
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Ico]
    have h : min (x i+H) (x j+H) - max (x i) (x j) = H - Nat.dist (x i) (x j) := by
      unfold Nat.dist
      omega
    rw [h]
  have sym (i j) : K i j = K j i := by unfold K; rw [Nat.dist_comm]
  have eq (i j) : K i j * (w i - w j)^2 =
      w i ^ 2 * K i j + w j ^ 2 * K j i - 2 * (K i j * (w i * w j)) := by
    rw [sym i j]
    ring
  rw [cov]
  simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [sum_comm (f:=fun i j => w j ^ 2 * K j i)]
  simp only [← mul_sum]
  ring
