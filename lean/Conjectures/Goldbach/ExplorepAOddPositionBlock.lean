import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma weighted_cauchy_schwarz {α : Type*} (s : Finset α) (w a b : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i) ^ 2 ≤ (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have h1 : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) -
        (∑ i ∈ s, w i * a i * b i) ^ 2) := by
    have hsplit : ∀ i j : α,
        w i * w j * (a i * b j - a j * b i) ^ 2 =
        (w i * a i ^ 2) * (w j * b j ^ 2) + (w i * b i ^ 2) * (w j * a j ^ 2) -
        2 * ((w i * a i * b i) * (w j * a j * b j)) := fun i j => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private lemma x_eq_one_of_prime {m : ℕ} (hm : m.Prime) :
    Real.log (m.minFac : ℝ) / Real.log (m : ℝ) = 1 := by
  rw [hm.minFac_eq]
  have hlog : Real.log (m : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hm.one_lt))
  exact div_self hlog

private lemma weight_nonneg_of_mul_primes {m a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hm : m = a * b) :
    0 ≤ 1 - 2 * (Real.log (m.minFac : ℝ) / Real.log (m : ℝ)) := by
  have hm_gt : 1 < m := by
    have ha2 := ha.two_le
    have hb2 := hb.two_le
    nlinarith
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm_gt)
  have hmf_pos : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast Nat.minFac_pos m
  have hle_a : m.minFac ≤ a := Nat.minFac_le_of_dvd ha.two_le (hm ▸ dvd_mul_right a b)
  have hle_b : m.minFac ≤ b := Nat.minFac_le_of_dvd hb.two_le (hm ▸ dvd_mul_left b a)
  have hsq : m.minFac * m.minFac ≤ m :=
    (Nat.mul_le_mul hle_a hle_b).trans_eq hm.symm
  have hsq_real : (m.minFac : ℝ) ^ 2 ≤ (m : ℝ) := by
    rw [sq]
    exact_mod_cast hsq
  have hlog_le : 2 * Real.log (m.minFac : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 : Real.log ((m.minFac : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (sq_pos_of_pos hmf_pos) hsq_real
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hdiv : 2 * (Real.log (m.minFac : ℝ) / Real.log (m : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hlog_pos]
    exact hlog_le
  linarith

private lemma sum_y_eq_zero_of_symm (N : ℕ) (B : Finset ℕ)
    (hB_le : ∀ m ∈ B, m ≤ N) (hB_symm : ∀ m ∈ B, N - m ∈ B) :
    ∑ m ∈ B, (2 * (m : ℝ) - (N : ℝ)) = 0 := by
  have hbij : ∑ m ∈ B, (2 * ((N - m : ℕ) : ℝ) - (N : ℝ)) =
      ∑ m ∈ B, (2 * (m : ℝ) - (N : ℝ)) := by
    refine Finset.sum_bij (fun m _ => N - m) ?_ ?_ ?_ ?_
    · exact fun m hm => hB_symm m hm
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 := hB_le m₁ hm₁
      have h2 := hB_le m₂ hm₂
      omega
    · intro m hm
      refine ⟨N - m, hB_symm m hm, ?_⟩
      have h1 := hB_le m hm
      omega
    · intro m hm
      rfl
  have hneg : ∑ m ∈ B, (2 * ((N - m : ℕ) : ℝ) - (N : ℝ)) =
      - ∑ m ∈ B, (2 * (m : ℝ) - (N : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.cast_sub (hB_le m hm)]
    ring
  linarith

private lemma coprime_sub_left_of_coprime {m N : ℕ} (hm : m ≤ N) (hcop : m.Coprime N) :
    (N - m).Coprime N := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have hd1 : Nat.gcd (N - m) N ∣ N - m := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (N - m) N ∣ N := Nat.gcd_dvd_right _ _
  have hsum : (N - m) + m = N := by omega
  have hd2' : Nat.gcd (N - m) N ∣ (N - m) + m := by rwa [hsum]
  have hd3 : Nat.gcd (N - m) N ∣ m := (Nat.dvd_add_right hd1).mp hd2'
  have hd4 : Nat.gcd (N - m) N ∣ Nat.gcd m N := Nat.dvd_gcd hd3 hd2
  rwa [hcop.gcd_eq_one] at hd4

theorem Conjectures.Goldbach.ExplorepAOddPositionBlock : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let G := fun (f g : ℝ → ℝ) => ∑ m ∈ A, (1-2*x m)*f (x m)*g (x m)
    let y := fun m : ℕ => 2*(m:ℝ)-(N:ℝ)
    ∀ f : ℝ → ℝ, (∑ m ∈ A, (1-2*x m)*f (x m)*y m)^2 ≤ (G f f + (B.card : ℝ)*(f 1)^2) * (∑ m ∈ A, ((1-2*x m)*(y m)^2 + (if m.Prime then (y m)^2 else 0)))) := by
  classical
  intro N hN _hNeven A x B G y f
  set C := A.filter (fun m => ¬ m.Prime)
  have hB_le : ∀ m ∈ B, m ≤ N := by
    intro m hm
    have hmA : m ∈ A := (Finset.mem_filter.mp hm).1
    have hlt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hmA).1
    omega
  have hB_symm : ∀ m ∈ B, N - m ∈ B := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmA, hmP⟩
    rcases Finset.mem_filter.mp hmA with ⟨hmR, h1, h2, hcop, hNmP, _⟩
    have hlt : m < N := Finset.mem_range.mp hmR
    have hpos : 0 < m := hmP.pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hNmP⟩
    refine ⟨by omega, by omega, coprime_sub_left_of_coprime (by omega) hcop, ?_, Or.inl hNmP⟩
    have hsub : N - (N - m) = m := by omega
    rwa [hsub]
  have hsumB_y : ∑ m ∈ B, y m = 0 := sum_y_eq_zero_of_symm N B hB_le hB_symm
  have hLHS : ∑ m ∈ A, (1 - 2 * x m) * f (x m) * y m =
      ∑ m ∈ C, (1 - 2 * x m) * f (x m) * y m := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime)]
    have hB0 : ∑ m ∈ B, (1 - 2 * x m) * f (x m) * y m = 0 := by
      have hcongr : ∑ m ∈ B, (1 - 2 * x m) * f (x m) * y m =
          ∑ m ∈ B, (- f 1) * y m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hx1 : x m = 1 := x_eq_one_of_prime (Finset.mem_filter.mp hm).2
        rw [hx1]
        ring
      rw [hcongr, ← Finset.mul_sum, hsumB_y, mul_zero]
    change (∑ m ∈ B, (1 - 2 * x m) * f (x m) * y m) + _ = _
    rw [hB0, zero_add]
  have hRHS1 : G f f + (B.card : ℝ) * (f 1) ^ 2 =
      ∑ m ∈ C, (1 - 2 * x m) * (f (x m)) ^ 2 := by
    change (∑ m ∈ A, (1 - 2 * x m) * f (x m) * f (x m)) + (B.card : ℝ) * (f 1) ^ 2 = _
    rw [← Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime)]
    have hB1 : ∑ m ∈ B, (1 - 2 * x m) * f (x m) * f (x m) = - ((B.card : ℝ) * (f 1) ^ 2) := by
      have hcongr : ∑ m ∈ B, (1 - 2 * x m) * f (x m) * f (x m) = ∑ _m ∈ B, (-(f 1) ^ 2) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hx1 : x m = 1 := x_eq_one_of_prime (Finset.mem_filter.mp hm).2
        rw [hx1]
        ring
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      ring
    have hC1 : ∑ m ∈ C, (1 - 2 * x m) * f (x m) * f (x m) =
        ∑ m ∈ C, (1 - 2 * x m) * (f (x m)) ^ 2 :=
      Finset.sum_congr rfl fun m _ => by ring
    change ((∑ m ∈ B, (1 - 2 * x m) * f (x m) * f (x m)) +
      (∑ m ∈ C, (1 - 2 * x m) * f (x m) * f (x m))) + (B.card : ℝ) * (f 1) ^ 2 = _
    rw [hB1, hC1]
    ring
  have hRHS2 : ∑ m ∈ A, ((1 - 2 * x m) * (y m) ^ 2 + (if m.Prime then (y m) ^ 2 else 0)) =
      ∑ m ∈ C, (1 - 2 * x m) * (y m) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime)]
    have hB2 : ∑ m ∈ B, ((1 - 2 * x m) * (y m) ^ 2 + (if m.Prime then (y m) ^ 2 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmP : m.Prime := (Finset.mem_filter.mp hm).2
      have hx1 : x m = 1 := x_eq_one_of_prime hmP
      simp only [hx1, hmP, ↓reduceIte]
      ring
    have hC2 : ∑ m ∈ C, ((1 - 2 * x m) * (y m) ^ 2 + (if m.Prime then (y m) ^ 2 else 0)) =
        ∑ m ∈ C, (1 - 2 * x m) * (y m) ^ 2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmNP : ¬ m.Prime := (Finset.mem_filter.mp hm).2
      simp only [hmNP, ↓reduceIte, add_zero]
    change (∑ m ∈ B, _) + (∑ m ∈ C, _) = _
    rw [hB2, zero_add, hC2]
  have hwC : ∀ m ∈ C, 0 ≤ 1 - 2 * x m := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmA, hmNP⟩
    rcases Finset.mem_filter.mp hmA with ⟨_, _, _, _, _, hfac⟩
    rcases hfac with hmP | ⟨a, b, ha, hb, hab⟩
    · exact absurd hmP hmNP
    · exact weight_nonneg_of_mul_primes ha hb hab
  rw [hLHS, hRHS1, hRHS2]
  exact weighted_cauchy_schwarz C (fun m => 1 - 2 * x m) (fun m => f (x m)) y hwC
