import Mathlib

theorem Conjectures.Goldbach.Hpz59vPropagate : (by
  classical
  exact
    ∀ (T h : ℕ) (X : ℕ → Finset ℕ) (r E : ℕ → ℕ),
      0 < h →
      let D := fun i => ∑ x ∈ X i, (h - r x)
      (∀ i < T, 4 * D i ≤ D (i+1) + E i) →
      4^T * D 0 ≤ h * ((X T).filter (fun x => r x < h)).card +
        ∑ i ∈ Finset.range T, 4^(T - (i+1)) * E i) := by
  intro T h X r E _ D hstep
  have hind : ∀ n ≤ T, 4 ^ n * D 0 ≤ D n + ∑ i ∈ Finset.range n, 4 ^ (n - (i + 1)) * E i := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 4 ^ n * D 0 ≤ D n + ∑ i ∈ Finset.range n, 4 ^ (n - (i + 1)) * E i :=
        ih (Nat.le_of_succ_le hn)
      have h2 : 4 * D n ≤ D (n + 1) + E n := hstep n hn
      have hsum : 4 * ∑ i ∈ Finset.range n, 4 ^ (n - (i + 1)) * E i =
          ∑ i ∈ Finset.range n, 4 ^ (n + 1 - (i + 1)) * E i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        have hexp : n + 1 - (i + 1) = (n - (i + 1)) + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
      calc 4 ^ (n + 1) * D 0
          = 4 * (4 ^ n * D 0) := by rw [pow_succ', mul_assoc]
        _ ≤ 4 * (D n + ∑ i ∈ Finset.range n, 4 ^ (n - (i + 1)) * E i) := Nat.mul_le_mul_left 4 h1
        _ = 4 * D n + 4 * ∑ i ∈ Finset.range n, 4 ^ (n - (i + 1)) * E i := mul_add 4 _ _
        _ ≤ (D (n + 1) + E n) + ∑ i ∈ Finset.range n, 4 ^ (n + 1 - (i + 1)) * E i := by
            rw [hsum]
            exact Nat.add_le_add_right h2 _
        _ = D (n + 1) + (∑ i ∈ Finset.range n, 4 ^ (n + 1 - (i + 1)) * E i + E n) := by ring
        _ = D (n + 1) + ∑ i ∈ Finset.range (n + 1), 4 ^ (n + 1 - (i + 1)) * E i := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  have hDT : D T ≤ h * ((X T).filter (fun x => r x < h)).card := by
    dsimp only [D]
    rw [← Finset.sum_filter_add_sum_filter_not (X T) (fun x => r x < h)]
    have hzero : ∑ x ∈ (X T).filter (fun x => ¬ r x < h), (h - r x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [Finset.mem_filter] at hx
      omega
    have hle : ∑ x ∈ (X T).filter (fun x => r x < h), (h - r x) ≤
        h * ((X T).filter (fun x => r x < h)).card := by
      calc ∑ x ∈ (X T).filter (fun x => r x < h), (h - r x)
          ≤ ∑ _x ∈ (X T).filter (fun x => r x < h), h := Finset.sum_le_sum (fun x _ => Nat.sub_le h (r x))
        _ = ((X T).filter (fun x => r x < h)).card * h := by rw [Finset.sum_const, smul_eq_mul]
        _ = h * ((X T).filter (fun x => r x < h)).card := mul_comm _ _
    omega
  exact (hind T le_rfl).trans (Nat.add_le_add_right hDT _)
