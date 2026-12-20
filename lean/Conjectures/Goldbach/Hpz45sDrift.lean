import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz45sDrift : by
  classical
  exact
    ∀ (I : Finset ℕ) (p q : ℕ → ℚ) (r : ℚ),
      0 < r → (∀ i ∈ I, 0 ≤ p i ∧ 0 ≤ q i) →
      (∑ i ∈ I, p i) = 1 → (∑ i ∈ I, q i) = r →
      let D := ∑ i ∈ I, max 0 (r * p i - q i)
      let E := fun b : ℕ → ℚ =>
        |(∑ i ∈ I, p i * (b i)^2) - (∑ i ∈ I, q i * (b i)^2) / r|
      (∀ b : ℕ → ℚ, (∀ i ∈ I, |b i| ≤ 1) → E b ≤ D / r) ∧
        ∃ b : ℕ → ℚ, (∀ i ∈ I, |b i| ≤ 1) ∧ E b = D / r := by
  classical
  intro I p q r hr hp hps hqs
  dsimp only
  let z : ℕ → ℚ := fun i => r*p i-q i
  let D : ℚ := ∑ i ∈ I, max 0 (z i)
  have hz : ∑ i ∈ I, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, hps, hqs]
    ring
  have hD : 0 ≤ D := Finset.sum_nonneg fun i hi => le_max_left _ _
  have hneg : ∑ i ∈ I, min 0 (z i) = -D := by
    have heq : ∑ i ∈ I, (min 0 (z i) + max 0 (z i)) = ∑ i ∈ I, z i := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : 0 ≤ z i
      · simp [min_eq_left h, max_eq_right h]
      · have h' := le_of_not_ge h
        simp [min_eq_right h', max_eq_left h']
    rw [Finset.sum_add_distrib, hz] at heq
    change (∑ i ∈ I, min 0 (z i)) + D = 0 at heq
    linarith
  have hE (b : ℕ → ℚ) :
      |(∑ i ∈ I, p i * (b i)^2) - (∑ i ∈ I, q i * (b i)^2) / r| =
      |∑ i ∈ I, z i * (b i)^2| / r := by
    have heq : (∑ i ∈ I, z i * (b i)^2) =
        r*(∑ i ∈ I, p i * (b i)^2) - (∑ i ∈ I, q i * (b i)^2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [z]
      ring
    rw [heq, ← abs_of_pos hr, ← abs_div]
    congr 1
    rw [abs_of_pos hr]
    field_simp
  change (∀ b : ℕ → ℚ, (∀ i ∈ I, |b i| ≤ 1) →
    |(∑ i ∈ I, p i * (b i)^2) - (∑ i ∈ I, q i * (b i)^2) / r| ≤ D/r) ∧ _
  constructor
  · intro b hb
    rw [hE]
    apply div_le_div_of_nonneg_right _ hr.le
    apply abs_le.mpr
    have hlocal (i : ℕ) (hi : i ∈ I) :
        min 0 (z i) ≤ z i * (b i)^2 ∧ z i * (b i)^2 ≤ max 0 (z i) := by
      have h0 := sq_nonneg (b i)
      have hb' := abs_le.mp (hb i hi)
      have h1 : (b i)^2 ≤ 1 := by
        nlinarith [mul_nonneg (show 0 ≤ 1+b i by linarith) (show 0 ≤ 1-b i by linarith)]
      by_cases h : 0 ≤ z i
      · rw [min_eq_left h, max_eq_right h]
        exact ⟨mul_nonneg h h0, mul_le_of_le_one_right h h1⟩
      · have h' := le_of_not_ge h
        rw [min_eq_right h', max_eq_left h']
        exact ⟨by nlinarith [mul_nonneg (show 0 ≤ -z i by linarith) (show 0 ≤ 1-(b i)^2 by linarith)], mul_nonpos_of_nonpos_of_nonneg h' h0⟩
    constructor
    · rw [← hneg]
      exact Finset.sum_le_sum fun i hi => (hlocal i hi).1
    · exact Finset.sum_le_sum fun i hi => (hlocal i hi).2
  · let b : ℕ → ℚ := fun i => if 0 ≤ z i then 1 else 0
    refine ⟨b, ?_, ?_⟩
    · intro i hi
      dsimp [b]
      split <;> norm_num
    · rw [hE]
      have heq : ∑ i ∈ I, z i * (b i)^2 = D := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : 0 ≤ z i
        · simp [b, h, max_eq_right h]
        · simp [b, h, max_eq_left (le_of_not_ge h)]
      rw [heq, abs_of_nonneg hD]
