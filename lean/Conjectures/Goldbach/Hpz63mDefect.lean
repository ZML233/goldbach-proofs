import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz63mDefect : (by
  classical
  exact
    ∀ (n : ℕ) (D : Fin n → Fin n) (x : Fin n → ℝ),
      let m := fun i => (Finset.univ.filter (fun j => D j = i)).card
      (∀ i, m i ≤ 2) →
      let s := Real.sqrt 2
      let G := (∑ i, (2*x i+x (D i))^2) - (2-s)^2 * ∑ i, (x i)^2
      0 ≤ G ∧ G = s * (∑ i, (x (D i)+s*x i)^2) +
        (s-1) * ∑ i, (2-(m i : ℝ)) * (x i)^2) := by
  classical
  intro n D x m hm s G
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs1 : (1 : ℝ) ≤ s := by nlinarith [hs2, hs0]
  -- The fiber identity: Σ (x (D i))^2 = Σ (m i) * (x i)^2
  have hC : ∑ i, (x (D i)) ^ 2 = ∑ i, (m i : ℝ) * (x i) ^ 2 := by
    have h1 : ∀ i, (m i : ℝ) * (x i) ^ 2
        = ∑ j ∈ Finset.univ.filter (fun j => D j = i), (x (D j)) ^ 2 := by
      intro i
      rw [Finset.sum_congr rfl (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hj])]
      rw [Finset.sum_const, nsmul_eq_mul]
    simp_rw [h1]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (Fintype.sum_ite_eq (D j) (fun _ => (x (D j)) ^ 2)).symm
  -- expand Σ (2 x i + x (D i))^2
  have e1 : ∑ i, (2 * x i + x (D i)) ^ 2
      = 4 * (∑ i, (x i) ^ 2) + 4 * (∑ i, x i * x (D i)) + ∑ i, (x (D i)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  -- expand Σ (x (D i) + s x i)^2
  have e2 : ∑ i, (x (D i) + s * x i) ^ 2
      = (∑ i, (x (D i)) ^ 2) + 2 * s * (∑ i, x i * x (D i))
        + s ^ 2 * (∑ i, (x i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  -- expand Σ (2 - m i) x i ^ 2
  have e3 : ∑ i, (2 - (m i : ℝ)) * (x i) ^ 2
      = 2 * (∑ i, (x i) ^ 2) - ∑ i, (m i : ℝ) * (x i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  -- main identity
  have hmain : G = s * (∑ i, (x (D i) + s * x i) ^ 2)
      + (s - 1) * ∑ i, (2 - (m i : ℝ)) * (x i) ^ 2 := by
    have hGdef : G = (∑ i, (2 * x i + x (D i)) ^ 2)
        - (2 - s) ^ 2 * ∑ i, (x i) ^ 2 := rfl
    rw [hGdef, e1, e2, e3, hC]
    ring_nf
    have hs3 : s ^ 3 = 2 * s := by
      calc s ^ 3 = s * s ^ 2 := by ring
        _ = 2 * s := by rw [hs2]; ring
    rw [hs3]
    rw [hs2]
    ring
  -- nonnegativity
  have hnn : 0 ≤ G := by
    rw [hmain]
    apply add_nonneg
    · exact mul_nonneg hs0 (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    · apply mul_nonneg (by linarith)
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg
      · have hi := hm i
        have h2 : (m i : ℝ) ≤ 2 := by exact_mod_cast hi
        linarith
      · exact sq_nonneg _
  exact ⟨hnn, hmain⟩
