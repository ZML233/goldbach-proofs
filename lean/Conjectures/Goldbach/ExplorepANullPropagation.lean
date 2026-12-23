import Mathlib

theorem Conjectures.Goldbach.ExplorepANullPropagation : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let D := fun k : ℕ => ∑ m ∈ A, (1-2*x m)*(x m)^k
    B = ∅ → ∀ (d : ℕ) (c : Fin d → ℝ), (∑ i : Fin d, ∑ j : Fin d, c i * c j * D (i.val+j.val)) = 0 → ∀ k : ℕ, ∑ i : Fin d, c i * D (i.val+k) = 0) := by
  classical
  intro N hN hEven A x B D hB d c hQ k
  let p : ℕ → ℝ := fun m => ∑ i : Fin d, c i * (x m) ^ i.val
  have hnonneg_w : ∀ m ∈ A, 0 ≤ 1 - 2 * x m := by
    intro m hm
    have hm_not_prime : ¬ m.Prime := by
      intro hp
      have hmB : m ∈ B := Finset.mem_filter.mpr ⟨hm, hp⟩
      simp [hB] at hmB
    have hmem := (Finset.mem_filter.mp hm).2
    have hcase : m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a * b := hmem.2.2.2.2
    rcases hcase with hp | ⟨a, b, ha, hb, rfl⟩
    · exact absurd hp hm_not_prime
    · have hsq : (a * b).minFac ^ 2 ≤ a * b := by
        have hma : (a * b).minFac ≤ a := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
        have hmb : (a * b).minFac ≤ b := Nat.minFac_le_of_dvd hb.two_le (dvd_mul_left b a)
        rw [sq]
        exact Nat.mul_le_mul hma hmb
      have hm_gt1 : (1 : ℝ) < ((a * b : ℕ) : ℝ) := by
        exact_mod_cast (show 1 < a * b by
          calc 1 < 2 * 2 := by norm_num
            _ ≤ a * b := Nat.mul_le_mul ha.two_le hb.two_le)
      have hlog_pos : 0 < Real.log ((a * b : ℕ) : ℝ) := Real.log_pos hm_gt1
      have hmf_pos : (0 : ℝ) < (((a * b).minFac : ℕ) : ℝ) := by
        exact_mod_cast Nat.minFac_pos (a * b)
      have hsqR : (((a * b).minFac : ℕ) : ℝ) ^ 2 ≤ ((a * b : ℕ) : ℝ) := by
        exact_mod_cast hsq
      have hlog_le : 2 * Real.log (((a * b).minFac : ℕ) : ℝ) ≤ Real.log ((a * b : ℕ) : ℝ) := by
        have h1 : Real.log ((((a * b).minFac : ℕ) : ℝ) ^ 2) ≤ Real.log ((a * b : ℕ) : ℝ) :=
          Real.log_le_log (pow_pos hmf_pos 2) hsqR
        rw [Real.log_pow] at h1
        simpa using h1
      have h2x_le : 2 * x (a * b) ≤ 1 := by
        dsimp only [x]
        rw [show 2 * (Real.log (((a * b).minFac : ℕ) : ℝ) / Real.log ((a * b : ℕ) : ℝ)) =
              (2 * Real.log (((a * b).minFac : ℕ) : ℝ)) / Real.log ((a * b : ℕ) : ℝ) by ring]
        exact (div_le_one hlog_pos).mpr hlog_le
      linarith only [h2x_le]
  have hQ_eq : (∑ i : Fin d, ∑ j : Fin d, c i * c j * D (i.val + j.val)) =
      ∑ m ∈ A, (1 - 2 * x m) * (p m) ^ 2 := by
    calc (∑ i : Fin d, ∑ j : Fin d, c i * c j * D (i.val + j.val))
        = ∑ i : Fin d, ∑ j : Fin d, ∑ m ∈ A, c i * c j * ((1 - 2 * x m) * (x m) ^ (i.val + j.val)) := by
            simp only [D, Finset.mul_sum]
      _ = ∑ i : Fin d, ∑ m ∈ A, ∑ j : Fin d, c i * c j * ((1 - 2 * x m) * (x m) ^ (i.val + j.val)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Finset.sum_comm
      _ = ∑ m ∈ A, ∑ i : Fin d, ∑ j : Fin d, c i * c j * ((1 - 2 * x m) * (x m) ^ (i.val + j.val)) := by
            exact Finset.sum_comm
      _ = ∑ m ∈ A, (1 - 2 * x m) * (p m) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [p]
            rw [sq, Finset.sum_mul]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_add]
            ring
  have hsum_zero : ∑ m ∈ A, (1 - 2 * x m) * (p m) ^ 2 = 0 := by
    rw [← hQ_eq, hQ]
  have hterm_zero : ∀ m ∈ A, (1 - 2 * x m) * (p m) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun m hm => mul_nonneg (hnonneg_w m hm) (sq_nonneg (p m)))).mp hsum_zero
  have hp_zero : ∀ m ∈ A, (1 - 2 * x m) * p m = 0 := by
    intro m hm
    rcases mul_eq_zero.mp (hterm_zero m hm) with hw | hpsq
    · rw [hw, zero_mul]
    · have hp0 : p m = 0 := sq_eq_zero_iff.mp hpsq
      rw [hp0, mul_zero]
  calc ∑ i : Fin d, c i * D (i.val + k)
      = ∑ i : Fin d, ∑ m ∈ A, c i * ((1 - 2 * x m) * (x m) ^ (i.val + k)) := by
          simp only [D, Finset.mul_sum]
    _ = ∑ m ∈ A, ∑ i : Fin d, c i * ((1 - 2 * x m) * (x m) ^ (i.val + k)) := by
          exact Finset.sum_comm
    _ = ∑ m ∈ A, ((1 - 2 * x m) * p m) * (x m) ^ k := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [p]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add]
          ring
    _ = ∑ m ∈ A, 0 * (x m) ^ k := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hp_zero m hm]
    _ = 0 := by simp
