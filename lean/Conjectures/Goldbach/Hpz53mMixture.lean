import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz53mMixture : (by
  classical
  exact
    ∀ (I T : Finset ℕ) (a : ℕ → ℕ → ℝ) (b u q : ℕ → ℝ) (c B : ℝ),
      let F := fun t (p : ℕ → ℝ) => b t + ∑ i ∈ I, a t i / p i
      0 ≤ c → (∀ t ∈ T, 0 ≤ u t ∧ F t q ≤ B ∧ (0 < u t → F t q = B)) →
      (∑ t ∈ T, u t) = 1 → (∑ i ∈ I, q i) = 1 →
      (∀ i ∈ I, 0 < q i ∧ (∑ t ∈ T, u t * a t i) = c * q i ^ 2) →
      ∀ p : ℕ → ℝ, (∀ i ∈ I, 0 < p i) → (∑ i ∈ I, p i) = 1 →
        ∃ t ∈ T, B + c * (∑ i ∈ I, (p i - q i)^2 / p i) ≤ F t p) := by
  classical
  intro I T a b u q c B F _ ht hu hq ha p hp hp1
  have diff (t) : F t p - F t q = ∑ i ∈ I, a t i * (1 / p i - 1 / q i) := by
    simp only [F,add_sub_add_left_eq_sub,mul_sub,← sum_sub_distrib,mul_one_div]
  have eq : (∑ t ∈ T, u t * (F t p - F t q)) = c * ∑ i ∈ I, (p i - q i)^2 / p i := by
    simp only [diff,mul_sum]
    rw [sum_comm]
    have h1 : (∑ i ∈ I, c * (q i - p i)) = 0 := by
      rw [← mul_sum,sum_sub_distrib,hq,hp1]
      ring
    conv_rhs => rw [← add_zero (∑ i ∈ I, _), ← h1, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [← mul_assoc]
    rw [← sum_mul,(ha i hi).2]
    have hpi := hp i hi
    have hqi := (ha i hi).1
    field_simp
    <;> ring
  have ht' : T.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hu
  obtain ⟨t,htm,hmax⟩ := exists_max_image T (fun t => F t p) ht'
  refine ⟨t,htm,?_⟩
  have hub : ∑ j ∈ T, u j * (F j p - F j q) ≤ ∑ j ∈ T, u j * (F t p - B) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨h0,_,he⟩ := ht j hj
    rcases h0.eq_or_lt with hh|hh
    · simp [← hh]
    rw [he hh]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hmax j hj) le_rfl) h0
  rw [eq,← sum_mul,hu,one_mul] at hub
  linarith
