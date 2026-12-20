import Mathlib

theorem Conjectures.Goldbach.ZparCutoffTieAndRatWitness : (by
  classical
  exact (
(∀ (α : ℝ), 1 / 3 < α → α < 1 / 2 →
    let L1 : ℝ := 2 * Real.log ((1 - α) / α);
    let U1 : ℝ := 2 * Real.log (((1 / 2 : ℝ) / (1 - 1 / 2)) * ((1 - α) / α));
    U1 - L1 = 0) ∧
  (∀ (a b η θ : ℝ),
    1 / 3 < a → a < b → b < 1 / 2 → 0 ≤ η → η < 1 → 2 * b < θ → θ ≤ 1 →
    let J : ℝ → ℝ := fun x => Real.log ((1 - x) / x);
    let Lth : ℝ := (2 / θ) * Real.log ((θ - a) / a);
    let Uth : ℝ := (2 / θ) * Real.log (((1 / 2 : ℝ) / (θ - 1 / 2)) * ((θ - b) / b));
    (0 < J a - J b) ∧
    ((0 < Lth - Uth - (1 + η) * (J a - J b)) ↔ (η < (Lth - Uth) / (J a - J b) - 1))) ∧
  (let phi : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then -2 else 1;
    let Delta : Fin 3 → Fin 3 → ℚ := fun i j => 2 * phi i * phi j;
    let mZero : Fin 2 → Fin 2 → ℚ := fun i j => if i = j then 0 else 1;
    let mTwin : Fin 2 → Fin 2 → ℚ := fun i j => if i = j then 1 else 0;
    (∑ i : Fin 3, phi i = 0) ∧
    (∑ i : Fin 3, ((i.val + 1 : ℕ) : ℚ) * phi i = 0) ∧
    (∀ i : Fin 3, ∑ j : Fin 3, Delta i j = 0) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, Delta i j = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, Delta i j = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (if 0 < Delta i j then Delta i j else 0) = 16) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (if Delta i j < 0 then -Delta i j else 0) = 16) ∧
    (Delta 0 0 = 2 ∧ Delta 0 0 ≠ 0) ∧
    (∀ i j : Fin 2, 0 ≤ mZero i j ∧ 0 ≤ mTwin i j) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, mZero i j = ∑ j : Fin 2, mTwin i j) ∧
    (∀ j : Fin 2, ∑ i : Fin 2, mZero i j = ∑ i : Fin 2, mTwin i j) ∧
    (mZero 0 0 = 0 ∧ mTwin 0 0 = 1))
)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ _
    dsimp only
    have h1 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [h1, one_mul, sub_self]
  · intro a b η θ ha hab hb _ _ _ _
    dsimp only
    have hpos : 0 < (1 - b) / b := div_pos (by linarith) (by linarith)
    have hlt : (1 - b) / b < (1 - a) / a := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hJ : 0 < Real.log ((1 - a) / a) - Real.log ((1 - b) / b) :=
      sub_pos.mpr (Real.log_lt_log hpos hlt)
    refine ⟨hJ, ?_⟩
    constructor
    · intro h
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hJ]
      linarith
    · intro h
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hJ] at h
      linarith
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_three]
      norm_num
    · simp only [Fin.sum_univ_three]
      norm_num
    · intro i
      fin_cases i <;> simp only [Fin.sum_univ_three] <;> norm_num
    · intro j
      fin_cases j <;> simp only [Fin.sum_univ_three] <;> norm_num
    · simp only [Fin.sum_univ_three]
      norm_num
    · simp only [Fin.sum_univ_three]
      norm_num
    · simp only [Fin.sum_univ_three]
      norm_num
    · norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro i
      fin_cases i <;> simp only [Fin.sum_univ_two] <;> norm_num
    · intro j
      fin_cases j <;> simp only [Fin.sum_univ_two] <;> norm_num
    · norm_num
