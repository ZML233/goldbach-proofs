import Conjectures.Goldbach.FerrNextDeficitErasurePivot
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace FerrNull

theorem combine {m : ℕ} (N : ℕ) (u : Fin m → ℕ → ℝ) (c : Fin m → ℝ) (k : ℕ) :
    Defect.S N (fun x => ∑ i, c i * u i x) k = ∑ i, c i * Defect.S N (u i) k := by
  unfold Defect.S
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem residual {m r : ℕ} (c f : Fin m → ℝ) (a : Fin m → Fin r → ℝ) (b : Fin r → ℝ)
    (hc : ∀ j, (∑ i, c i * a i j) = 0) :
    (∑ i, c i * (f i - ∑ j, a i j * b j)) = ∑ i, c i * f i := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  suffices h : (∑ i, ∑ j, c i * (a i j * b j)) = 0 by rw [h, sub_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [← mul_assoc, ← Finset.sum_mul, hc, zero_mul]

theorem bound {m r : ℕ} (N : ℕ) (hN : 8 ≤ N)
    (u : Fin m → ℕ → ℝ) (a : Fin m → Fin r → ℝ) (b : Fin r → ℕ → ℝ)
    (c : Fin m → ℝ) (hc : ∀ j, (∑ i, c i * a i j) = 0) :
    let U := fun x => ∑ i, c i * u i x
    let R := fun (i : Fin m) (k : ℕ) => Defect.S N (u i) k - ∑ j, a i j * b j k
    (N:ℝ) * ((∑ x ∈ Defect.X N, U x ^ 2 * (Defect.P x + Defect.P (N-x))) -
      2 * (∑ x ∈ Defect.supp N, U x ^ 2)) ≤
      2 * (∑ i, c i ^ 2) * ∑ i, ∑ k ∈ Defect.K N, R i k ^ 2 := by
  intro U R
  have he :
      (N:ℝ) * ((∑ x ∈ Defect.X N, U x ^ 2 * (Defect.P x + Defect.P (N-x))) -
        2 * (∑ x ∈ Defect.supp N, U x ^ 2)) =
        2 * ∑ k ∈ Defect.K N, (Defect.S N U k)^2 := by
    have h := Defect.base N hN U U
    simp_rw [← pow_two] at h
    have h' : (∑ x ∈ Defect.X N, U x ^ 2 * (Defect.P x + Defect.P (N-x))) -
        2 * (∑ x ∈ Defect.supp N, U x ^ 2) =
        2 / (N:ℝ) * ∑ k ∈ Defect.K N, (Defect.S N U k)^2 := by linarith
    rw [h']
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hne]
  have hpoint (k : ℕ) : Defect.S N U k = ∑ i, c i * R i k :=
    (combine N u c k).trans (residual c (fun i => Defect.S N (u i) k) a (fun j => b j k) hc).symm
  rw [he]
  calc
    _ ≤ 2 * ∑ k ∈ Defect.K N, (∑ i, c i ^ 2) * ∑ i, R i k ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro k _
      rw [hpoint k]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm (s := Defect.K N)]
      ring

end FerrNull


theorem Conjectures.Goldbach.FerrNextDeficitModelNull : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let M := fun x : ℕ => P x + P (N-x)
    let H := X.filter (fun x => x.Prime ∧ (N-x).Prime)
    let S := fun (u : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, u x * (P x - P (N-x)) * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    let D := fun (u v : ℕ → ℝ) => (∑ x ∈ X, u x * v x * M x) - 2 / (N:ℝ) * ∑ k ∈ K, S u k * S v k
    ∀ (m r : ℕ) (u : Fin m → ℕ → ℝ) (a : Fin m → Fin r → ℝ) (b : Fin r → ℕ → ℝ),
    let R := fun (i : Fin m) (k : ℕ) => S (u i) k - ∑ j, a i j * b j k
    ∀ c : Fin m → ℝ, (∀ j, (∑ i, c i * a i j) = 0) →
    let U := fun x => ∑ i, c i * u i x
    (N:ℝ) * ((∑ x ∈ X, U x ^ 2 * M x) - 2 * (∑ x ∈ H, U x ^ 2)) ≤
      2 * (∑ i, c i ^ 2) * ∑ i, ∑ k ∈ K, R i k ^ 2) := by
  classical
  intro N hN _ X K P M H S D m r u a b R c hc U
  exact FerrNull.bound N hN u a b c hc
