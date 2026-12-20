import Mathlib
open Finset
private theorem testLayer {n : ℕ} (hn : 0 < n) (x y : ℤ) :
    |(y:ℚ) - x / (n:ℚ)| < 1 ↔
    -(n:ℤ) < y * n - x ∧ y * n - x < n := by
  have p : 0 < (n:ℚ) := by positivity
  rw [abs_lt]
  have e : (y:ℚ) - x / (n:ℚ) = (y*n - (x:ℚ))/(n:ℚ) := by field_simp
  rw [e,lt_div_iff₀ p,div_lt_iff₀ p,neg_one_mul,one_mul]
  norm_cast

private theorem liftLayer {n : ℕ} (hn : 0 < n) (x z y : ℤ)
    (hz : |(z:ℚ) - x / ((n+1:ℕ):ℚ)| < 1)
    (hy : |(y:ℚ) - ((x-z:ℤ):ℚ) / (n:ℚ)| < 1) :
    |(y:ℚ) - x / ((n+1:ℕ):ℚ)| < 1 := by
  rw [testLayer hn] at hy
  rw [testLayer (Nat.succ_pos n)] at hz ⊢
  push_cast at hz ⊢
  have n0 : 0 < (n:ℤ) := by positivity
  have a := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hy.1)
    (show (0:ℤ) ≤ n + 1 by omega)
  have b := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hy.2)
    (show (0:ℤ) ≤ n + 1 by omega)
  constructor
  · apply lt_of_mul_lt_mul_left _ n0.le
    linarith
  · apply lt_of_mul_lt_mul_left _ n0.le
    linarith

theorem Conjectures.Goldbach.Hpw22aLayerSplit : (by
  classical
  exact
    ∀ (E : Finset ℕ) (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ E) →
      let near := fun (x : ℕ → ℚ) (z : ℕ → ℤ) =>
        (∀ i ∈ E, |(z i : ℚ) - x i| < 1) ∧
        ∀ A ∈ F, |∑ i ∈ A, ((z i : ℚ) - x i)| < 1
      (∀ x, ∃ z, near x z) →
      ∀ (d : ℕ), 0 < d → ∀ X : ℕ → ℤ,
      ∃ Y : Fin d → ℕ → ℤ, (∀ i ∈ E, ∑ j, Y j i = X i) ∧
        ∀ j, near (fun i => (X i : ℚ) / d) (Y j)) := by
  classical
  intro E F _ near round d hd X
  have block (A : Finset ℕ) (Y Z : ℕ → ℤ) (n : ℕ) :
      (∑ i ∈ A, ((Y i : ℚ) - (Z i : ℚ) / n)) =
      ((∑ i ∈ A, Y i : ℤ) : ℚ) - ((∑ i ∈ A, Z i : ℤ) : ℚ) / n := by
    simp [sum_sub_distrib,div_eq_mul_inv,sum_mul]
  induction d generalizing X with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨fun _ => X,?_,?_⟩
      · simp
      intro j
      simp [near]
    have hn : 0 < n := by omega
    obtain ⟨z,hz⟩ := round (fun i => (X i : ℚ) / ((n+1:ℕ):ℚ))
    obtain ⟨Y,sumY,ny⟩ := ih hn (fun i => X i - z i)
    refine ⟨Fin.cons z Y,?_,?_⟩
    · intro i hi
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [sumY i hi]
      omega
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hz
      simp only [Fin.cons_succ]
      refine ⟨fun i hi => liftLayer hn (X i) (z i) (Y k i) (hz.1 i hi) ((ny k).1 i hi),?_⟩
      intro A ha
      have p := hz.2 A ha
      have q := (ny k).2 A ha
      rw [block] at p q ⊢
      rw [sum_sub_distrib] at q
      exact liftLayer hn _ _ _ p q
