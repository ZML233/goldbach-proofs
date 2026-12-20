import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz63mOrbit : (by
  classical
  exact
    ∀ (n h p : ℕ) (D : Fin n → Fin n) (x y : Fin n → ℝ), 0 < p →
      (∀ i, D^[h+p] i = D^[h] i) →
      let r : ℝ := -1/2
      let S := fun (k : ℕ) (i : Fin n) => (∑ j ∈ Finset.range k, r^j * y (D^[j] i)) / 2
      ((∀ i, 2*x i + x (D i) = y i) ↔
        ∀ i, x i = (S (h+p) i - r^p * S h i) / (1-r^p))) := by
  classical
  intro n h p D x y hp hD r S
  have hr : r = -1/2 := rfl
  have hrp_ne : 1 - r ^ p ≠ 0 := by
    have hlt : |r ^ p| < 1 := by
      rw [abs_pow]
      have hr' : |r| = 1 / 2 := by rw [hr]; norm_num
      rw [hr']
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    intro hh
    rw [show r ^ p = 1 from by linarith] at hlt
    norm_num at hlt
  have hS_succ : ∀ (k : ℕ) (i : Fin n), S (k+1) i = S k i + r^k * y (D^[k] i) / 2 := by
    intro k i
    simp only [S]
    rw [Finset.sum_range_succ]
    ring
  have hA : ∀ (k : ℕ) (i : Fin n), 2 * S k i + S k (D i) = y i - r^k * y (D^[k] i) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [S]
    | succ k ih =>
      intro i
      rw [hS_succ k i, hS_succ k (D i)]
      have hDk : D^[k] (D i) = D^[k+1] i := by
        rw [Function.iterate_succ_apply]
      rw [hDk]
      have h1 := ih i
      rw [pow_succ, hr]
      linear_combination h1
  constructor
  · intro hx i
    have hiter : ∀ k (i : Fin n), x i = S k i + r^k * x (D^[k] i) := by
      intro k
      induction k with
      | zero =>
        intro i
        simp [S]
      | succ k ih =>
        intro i
        rw [ih i, hS_succ k i]
        have h1 := hx (D^[k] i)
        have h2 : D (D^[k] i) = D^[k+1] i := by rw [Function.iterate_succ_apply']
        rw [h2] at h1
        have h3 : x (D^[k] i) = y (D^[k] i) / 2 + r * x (D^[k+1] i) := by
          rw [hr]; linarith
        rw [h3, pow_succ]
        ring
    have h1 := hiter h i
    have h2 := hiter (h + p) i
    rw [hD i] at h2
    have h3 : r ^ h * x (D^[h] i) = x i - S h i := by linarith
    have h4 : x i = S (h + p) i + r ^ p * (x i - S h i) := by
      calc x i = S (h + p) i + r ^ (h + p) * x (D^[h] i) := h2
        _ = S (h + p) i + r ^ p * (r ^ h * x (D^[h] i)) := by rw [pow_add]; ring
        _ = S (h + p) i + r ^ p * (x i - S h i) := by rw [h3]
    rw [eq_div_iff hrp_ne]
    linarith [h4]
  · intro hx i
    have h1 := hA (h+p) i
    have h2 := hA h i
    rw [hD i] at h1
    rw [hx i, hx (D i)]
    field_simp
    rw [pow_add] at h1
    linear_combination h1 - r ^ p * h2
