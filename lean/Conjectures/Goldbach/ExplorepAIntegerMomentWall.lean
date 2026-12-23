import Mathlib
import Conjectures.Goldbach.ZpFactorGap

private lemma integer_wall (f : ℕ → ℝ) (S : Finset ℕ)
    (h : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) (j : ℕ) :
    (∑ i ∈ S, (f i)^2) ≤ (j : ℝ) + ((∑ i ∈ S, f i) - (j : ℝ))^2 := by
  induction S using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    positivity
  | @insert i S hi ih =>
    obtain ⟨hi0, hi1⟩ := h i (Finset.mem_insert_self ..)
    have hs : ∀ k ∈ S, 0 ≤ f k ∧ f k ≤ 1 := fun k hk =>
      h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    by_cases hj : (j : ℝ) ≤ ∑ k ∈ S, f k
    · linarith only [ih hs j, mul_nonneg hi0 (sub_nonneg.mpr hj)]
    · have hlt := lt_of_not_ge hj
      cases j with
      | zero =>
        rw [Nat.cast_zero] at hlt
        exact (hlt.not_ge (Finset.sum_nonneg fun k hk => (hs k hk).1)).elim
      | succ j =>
        rw [Nat.cast_succ] at hlt ⊢
        linarith only [ih hs j, mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hlt.le)]

theorem Conjectures.Goldbach.ExplorepAIntegerMomentWall : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let M := fun k : ℕ => ∑ m ∈ A, (x m)^k
    B = ∅ → ∀ j : ℕ, (j : ℝ) ≤ 2*M 1 → 2*M 1 ≤ (j : ℝ)+1 → 4*M 2 ≤ (j : ℝ) + (2*M 1 - (j : ℝ))^2) := by
  classical
  intro N hN _ A x B M hB j _ _
  have hx (m : ℕ) (hm : m ∈ A) : 0 ≤ 2*x m ∧ 2*x m ≤ 1 := by
    have hmn : N ≤ 4*m := (Finset.mem_filter.mp hm).2.1
    have hnp : ¬ m.Prime := by
      intro hp
      have hmB : m ∈ B := Finset.mem_filter.mpr ⟨hm, hp⟩
      rw [hB] at hmB
      exact Finset.notMem_empty m hmB
    have hb : 0 < x m ∧ x m ≤ 1/2 ∧ _ :=
      (Conjectures.Goldbach.ZpFactorGap m (by omega)).2 hnp
    constructor <;> linarith only [hb.1, hb.2.1]
  have hw := integer_wall (fun m => 2*x m) A hx j
  simp only [mul_pow, show (2 : ℝ)^2 = 4 by norm_num, ← Finset.mul_sum] at hw
  simpa only [M, pow_one] using hw
