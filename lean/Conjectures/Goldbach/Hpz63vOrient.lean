import Mathlib

private lemma sum_Ico_pow_eq (r : ℚ) :
    ∀ m n : ℕ, m ≤ n → r ^ n - r ^ m = -(1 - r) * ∑ i ∈ Finset.Ico m n, r ^ i := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, mul_add, ← ih, pow_succ]
    ring

private lemma sum_Ico_one_eq (m n : ℕ) (hmn : m ≤ n) :
    (n : ℚ) - (m : ℚ) = ∑ _i ∈ Finset.Ico m n, (1 : ℚ) := by
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hmn]

private lemma det4_row_diff (x p q : Fin 4 → ℚ) :
    (Matrix.of (fun i : Fin 4 => ![(1 : ℚ), x i, p i, q i])).det =
      (x 1 - x 0) * ((p 2 - p 1) * (q 3 - q 2) - (p 3 - p 2) * (q 2 - q 1)) -
      (x 2 - x 1) * ((p 1 - p 0) * (q 3 - q 2) - (p 3 - p 2) * (q 1 - q 0)) +
      (x 3 - x 2) * ((p 1 - p 0) * (q 2 - q 1) - (p 2 - p 1) * (q 1 - q 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  ring

private lemma three_point_det_pos {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {r0 r1 r2 : ℕ} (h01 : r0 < r1) (h12 : r1 < r2) :
    0 < (a ^ r1 - a ^ r0) * (b ^ r2 - b ^ r1) - (a ^ r2 - a ^ r1) * (b ^ r1 - b ^ r0) := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hba : 0 < b := by linarith
  rw [sum_Ico_pow_eq a r0 r1 (Nat.le_of_lt h01),
      sum_Ico_pow_eq b r1 r2 (Nat.le_of_lt h12),
      sum_Ico_pow_eq a r1 r2 (Nat.le_of_lt h12),
      sum_Ico_pow_eq b r0 r1 (Nat.le_of_lt h01)]
  have hfactor :
      (-(1 - a) * ∑ u ∈ Finset.Ico r0 r1, a ^ u) * (-(1 - b) * ∑ v ∈ Finset.Ico r1 r2, b ^ v) -
      (-(1 - a) * ∑ v ∈ Finset.Ico r1 r2, a ^ v) * (-(1 - b) * ∑ u ∈ Finset.Ico r0 r1, b ^ u) =
      (1 - a) * (1 - b) *
        ∑ u ∈ Finset.Ico r0 r1, ∑ v ∈ Finset.Ico r1 r2, (a ^ u * b ^ v - a ^ v * b ^ u) := by
    have h1 :
        (∑ u ∈ Finset.Ico r0 r1, a ^ u) * (∑ v ∈ Finset.Ico r1 r2, b ^ v) -
        (∑ v ∈ Finset.Ico r1 r2, a ^ v) * (∑ u ∈ Finset.Ico r0 r1, b ^ u) =
        ∑ u ∈ Finset.Ico r0 r1, ∑ v ∈ Finset.Ico r1 r2, (a ^ u * b ^ v - a ^ v * b ^ u) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← h1]
    ring
  rw [hfactor]
  refine mul_pos (mul_pos ha1 hb1) ?_
  refine Finset.sum_pos (fun u hu => ?_) (Finset.nonempty_Ico.mpr h01)
  refine Finset.sum_pos (fun v hv => ?_) (Finset.nonempty_Ico.mpr h12)
  have hur1 : u < r1 := (Finset.mem_Ico.mp hu).2
  have hr1v : r1 ≤ v := (Finset.mem_Ico.mp hv).1
  have huv : u < v := Nat.lt_of_lt_of_le hur1 hr1v
  have hsub : v = u + (v - u) := by omega
  have hpos_diff : 0 < v - u := by omega
  have hrew : a ^ u * b ^ v - a ^ v * b ^ u = a ^ u * b ^ u * (b ^ (v - u) - a ^ (v - u)) := by
    conv_lhs => rw [hsub]
    rw [pow_add, pow_add]
    ring
  rw [hrew]
  have hpow_lt : a ^ (v - u) < b ^ (v - u) :=
    pow_lt_pow_left₀ hab (le_of_lt ha) (Nat.ne_of_gt hpos_diff)
  exact mul_pos (mul_pos (pow_pos ha u) (pow_pos hba u)) (sub_pos.mpr hpow_lt)

private lemma triple_sum_identity (a b : ℚ) (S0 S1 S2 : Finset ℕ) :
    (∑ _r ∈ S0, (1 : ℚ)) *
        ((-(1 - a) * ∑ r ∈ S1, a ^ r) * (-(1 - b) * ∑ r ∈ S2, b ^ r) -
         (-(1 - a) * ∑ r ∈ S2, a ^ r) * (-(1 - b) * ∑ r ∈ S1, b ^ r)) -
    (∑ _r ∈ S1, (1 : ℚ)) *
        ((-(1 - a) * ∑ r ∈ S0, a ^ r) * (-(1 - b) * ∑ r ∈ S2, b ^ r) -
         (-(1 - a) * ∑ r ∈ S2, a ^ r) * (-(1 - b) * ∑ r ∈ S0, b ^ r)) +
    (∑ _r ∈ S2, (1 : ℚ)) *
        ((-(1 - a) * ∑ r ∈ S0, a ^ r) * (-(1 - b) * ∑ r ∈ S1, b ^ r) -
         (-(1 - a) * ∑ r ∈ S1, a ^ r) * (-(1 - b) * ∑ r ∈ S0, b ^ r)) =
    (1 - a) * (1 - b) *
      ∑ r0 ∈ S0, ∑ r1 ∈ S1, ∑ r2 ∈ S2,
        ((a ^ r1 - a ^ r0) * (b ^ r2 - b ^ r1) - (a ^ r2 - a ^ r1) * (b ^ r1 - b ^ r0)) := by
  have hinner :
      ∑ r0 ∈ S0, ∑ r1 ∈ S1, ∑ r2 ∈ S2,
        ((a ^ r1 - a ^ r0) * (b ^ r2 - b ^ r1) - (a ^ r2 - a ^ r1) * (b ^ r1 - b ^ r0)) =
      (∑ _r ∈ S0, (1 : ℚ)) *
          ((∑ r ∈ S1, a ^ r) * (∑ r ∈ S2, b ^ r) - (∑ r ∈ S2, a ^ r) * (∑ r ∈ S1, b ^ r)) -
      (∑ _r ∈ S1, (1 : ℚ)) *
          ((∑ r ∈ S0, a ^ r) * (∑ r ∈ S2, b ^ r) - (∑ r ∈ S2, a ^ r) * (∑ r ∈ S0, b ^ r)) +
      (∑ _r ∈ S2, (1 : ℚ)) *
          ((∑ r ∈ S0, a ^ r) * (∑ r ∈ S1, b ^ r) - (∑ r ∈ S1, a ^ r) * (∑ r ∈ S0, b ^ r)) := by
    have hpt : ∀ r0 r1 r2 : ℕ,
        (a ^ r1 - a ^ r0) * (b ^ r2 - b ^ r1) - (a ^ r2 - a ^ r1) * (b ^ r1 - b ^ r0) =
        (1 : ℚ) * (a ^ r1 * b ^ r2) - (1 : ℚ) * (a ^ r2 * b ^ r1) -
        (1 : ℚ) * (a ^ r0 * b ^ r2) + (1 : ℚ) * (a ^ r2 * b ^ r0) +
        (1 : ℚ) * (a ^ r0 * b ^ r1) - (1 : ℚ) * (a ^ r1 * b ^ r0) := fun _ _ _ => by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, one_mul,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hinner]
  ring

theorem Conjectures.Goldbach.Hpz63vOrient : (by
  classical
  exact
    ∀ a b : ℚ, 0 < a → a < b → b < 1 →
      ∀ k : Fin 4 → ℕ, StrictMono k →
        0 < (Matrix.of (fun i : Fin 4 => ![(1 : ℚ), (k i : ℚ), a^(k i), b^(k i)])).det) := by
  intro a b ha hab hb k hk
  have h01 : k 0 < k 1 := hk (by decide : (0 : Fin 4) < 1)
  have h12 : k 1 < k 2 := hk (by decide : (1 : Fin 4) < 2)
  have h23 : k 2 < k 3 := hk (by decide : (2 : Fin 4) < 3)
  rw [det4_row_diff (fun i => (k i : ℚ)) (fun i => a ^ k i) (fun i => b ^ k i)]
  rw [sum_Ico_one_eq (k 0) (k 1) (Nat.le_of_lt h01),
      sum_Ico_one_eq (k 1) (k 2) (Nat.le_of_lt h12),
      sum_Ico_one_eq (k 2) (k 3) (Nat.le_of_lt h23),
      sum_Ico_pow_eq a (k 0) (k 1) (Nat.le_of_lt h01),
      sum_Ico_pow_eq a (k 1) (k 2) (Nat.le_of_lt h12),
      sum_Ico_pow_eq a (k 2) (k 3) (Nat.le_of_lt h23),
      sum_Ico_pow_eq b (k 0) (k 1) (Nat.le_of_lt h01),
      sum_Ico_pow_eq b (k 1) (k 2) (Nat.le_of_lt h12),
      sum_Ico_pow_eq b (k 2) (k 3) (Nat.le_of_lt h23)]
  rw [triple_sum_identity a b (Finset.Ico (k 0) (k 1)) (Finset.Ico (k 1) (k 2)) (Finset.Ico (k 2) (k 3))]
  refine mul_pos (mul_pos (by linarith) (by linarith)) ?_
  refine Finset.sum_pos (fun r0 hr0 => ?_) (Finset.nonempty_Ico.mpr h01)
  refine Finset.sum_pos (fun r1 hr1 => ?_) (Finset.nonempty_Ico.mpr h12)
  refine Finset.sum_pos (fun r2 hr2 => ?_) (Finset.nonempty_Ico.mpr h23)
  have hr01 : r0 < r1 := Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hr0).2 (Finset.mem_Ico.mp hr1).1
  have hr12 : r1 < r2 := Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hr1).2 (Finset.mem_Ico.mp hr2).1
  exact three_point_det_pos ha hab hb hr01 hr12
