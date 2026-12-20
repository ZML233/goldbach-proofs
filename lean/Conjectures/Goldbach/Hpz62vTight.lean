import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz62vTight : (by
  classical
  exact
    ∀ (I : Finset ℕ) (c : ℕ → ℕ → ℚ),
      let valid := fun (p q : ℕ → ℚ) (M : ℕ → ℕ → ℚ) =>
        (∀ i ∈ I, ∀ j ∈ I, 0 ≤ M i j) ∧
        (∀ i ∈ I, (∑ j ∈ I, M i j) ≤ p i) ∧
        (∀ j ∈ I, (∑ i ∈ I, M i j) ≤ q j)
      let cost := fun (p q : ℕ → ℚ) (M : ℕ → ℕ → ℚ) =>
        (∑ i ∈ I, (p i + q i)) - ∑ i ∈ I, ∑ j ∈ I, (2 - c i j) * M i j
      ∀ (p q h : ℕ → ℚ) (M : ℕ → ℕ → ℚ), valid p q M →
        (∀ i ∈ I, |h i| ≤ 1) → (∀ i ∈ I, ∀ j ∈ I, h i - h j ≤ c i j) →
        let D := ∑ i ∈ I, (p i - q i) * h i
        D ≤ cost p q M ∧ (D = cost p q M ↔
          ((∀ i ∈ I, (∑ j ∈ I, M i j) < p i → h i = 1) ∧
           (∀ j ∈ I, (∑ i ∈ I, M i j) < q j → h j = -1) ∧
           (∀ i ∈ I, ∀ j ∈ I, 0 < M i j → h i - h j = c i j)))) := by
  classical

  intro I c valid cost p q h M v b lip D
  let A := fun i => (p i - ∑ j ∈ I, M i j)*(1-h i)
  let B := fun j => (q j - ∑ i ∈ I, M i j)*(1+h j)
  let C := fun i j => M i j*(c i j-(h i-h j))
  have a (i) (hi : i ∈ I) : 0 ≤ A i :=
    mul_nonneg (sub_nonneg.mpr (v.2.1 i hi)) (sub_nonneg.mpr (abs_le.mp (b i hi)).2)
  have r (j) (hj : j ∈ I) : 0 ≤ B j :=
    mul_nonneg (sub_nonneg.mpr (v.2.2 j hj)) (by linarith [(abs_le.mp (b j hj)).1])
  have s (i) (hi : i ∈ I) (j) (hj : j ∈ I) : 0 ≤ C i j :=
    mul_nonneg (v.1 i hi j hj) (sub_nonneg.mpr (lip i hi j hj))
  have eq : cost p q M-D = (∑ i ∈ I, A i) + (∑ j ∈ I, B j) + ∑ i ∈ I, ∑ j ∈ I, C i j := by
    have sw : (∑ j ∈ I, B j) = (∑ i ∈ I, q i*(1+h i)) - ∑ i ∈ I, ∑ j ∈ I, M i j*(1+h j) := by
      unfold B
      simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [sw]
    unfold cost D
    simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold A C
    rw [sub_mul (p i) _ (1-h i),Finset.sum_mul]
    have aux : (∑ j ∈ I, (2-c i j)*M i j) =
        (∑ j ∈ I, M i j*(1-h i))+(∑ j ∈ I, M i j*(1+h j))-
          ∑ j ∈ I, M i j*(c i j-(h i-h j)) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [aux]
    ring
  have u := Finset.sum_nonneg a
  have w := Finset.sum_nonneg r
  have n (i) (hi : i ∈ I) := Finset.sum_nonneg (s i hi)
  have z := Finset.sum_nonneg n
  refine ⟨by linarith,?_,?_⟩
  · intro e
    have aa := (Finset.sum_eq_zero_iff_of_nonneg a).mp (by linarith)
    have bb := (Finset.sum_eq_zero_iff_of_nonneg r).mp (by linarith)
    have cc := (Finset.sum_eq_zero_iff_of_nonneg n).mp (by linarith)
    refine ⟨?_,?_,?_⟩
    · intro i hi t
      have l := (mul_eq_zero.mp (aa i hi)).resolve_left (sub_pos.mpr t).ne'
      linarith
    · intro j hj t
      have l := (mul_eq_zero.mp (bb j hj)).resolve_left (sub_pos.mpr t).ne'
      linarith
    intro i hi j hj t
    have l := (Finset.sum_eq_zero_iff_of_nonneg (s i hi)).mp (cc i hi) j hj
    exact (sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left t.ne')).symm
  rintro ⟨l,m,k⟩
  have aa : (∑ i ∈ I, A i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases (v.2.1 i hi).eq_or_lt with e|e
    · simp [A,e]
    simp [A,l i hi e]
  have bb : (∑ j ∈ I, B j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rcases (v.2.2 j hj).eq_or_lt with e|e
    · simp [B,e]
    simp [B,m j hj e]
  have cc : (∑ i ∈ I, ∑ j ∈ I, C i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rcases (v.1 i hi j hj).eq_or_lt with e|e
    · simp [C,← e]
    simp [C,k i hi j hj e]
  linarith
