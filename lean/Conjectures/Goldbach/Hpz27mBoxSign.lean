import Mathlib

theorem Conjectures.Goldbach.Hpz27mBoxSign : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      ∀ s : Fin n → ℤ, (∀ i, |s i| = 1) →
      (∀ i j, i ≠ j → (s i : ℚ) * H i j * (s j : ℚ) ≤ 0) →
      ∀ (b : Fin n → ℚ) (L U : Fin n → ℤ),
      let ok := fun x : Fin n → ℤ => ∀ i, L i ≤ x i ∧ x i ≤ U i
      let q := fun x : Fin n → ℤ => (∑ i, b i * (x i : ℚ)) +
        ∑ i, ∑ j, (x i : ℚ) * H i j * (x j : ℚ)
      ∀ x, ok x →
      (∀ y, ok y → ((∀ i, y i = x i ∨ y i = x i + s i) ∨
        (∀ i, y i = x i ∨ y i = x i - s i)) → q x ≤ q y) →
      ∀ z, ok z → (∀ i, |z i - x i| ≤ 1) → q x ≤ q z) := by
  classical
  intro n H hH s hs hsign b L U
  dsimp only
  intro x hx hmin z hz hnear
  let ok (a : Fin n → ℤ) := ∀ i, L i ≤ a i ∧ a i ≤ U i
  let lin (a : Fin n → ℤ) : ℚ := ∑ i, b i * (a i : ℚ)
  let quad (a : Fin n → ℤ) : ℚ := ∑ i, ∑ j, (a i : ℚ) * H i j * (a j : ℚ)
  let q (a : Fin n → ℤ) := lin a + quad a
  change q x ≤ q z
  have steps (i : Fin n) :
      z i = x i ∨ z i = x i + s i ∨ z i = x i - s i := by
    have hi := abs_le.mp (hnear i)
    have si := hs i
    by_cases hp : 0 ≤ s i
    · rw [abs_of_nonneg hp] at si
      omega
    · rw [abs_of_neg (lt_of_not_ge hp)] at si
      omega
  let y (i : Fin n) := if z i = x i + s i then z i else x i
  let w (i : Fin n) := if z i = x i + s i then x i else z i
  have hy (i : Fin n) : y i = x i ∨ y i = x i + s i := by
    by_cases hi : z i = x i + s i
    · right
      simp [y, hi]
    · left
      simp [y, hi]
  have hw (i : Fin n) : w i = x i ∨ w i = x i - s i := by
    by_cases hi : z i = x i + s i
    · left
      simp [w, hi]
    · rcases steps i with hxz|hp|hn
      · left
        simp [w, hxz]
      · exact (hi hp).elim
      · right
        simpa only [w, ite_eq_right hi] using hn
  have hoy : ok y := by
    intro i
    by_cases hi : z i = x i + s i
    · simpa [y, hi] using hz i
    · simpa [y, hi] using hx i
  have how : ok w := by
    intro i
    by_cases hi : z i = x i + s i
    · simpa [w, hi] using hx i
    · simpa [w, hi] using hz i
  have hmy : q x ≤ q y := hmin y hoy (Or.inl hy)
  have hmw : q x ≤ q w := hmin w how (Or.inr hw)
  have hdecomp (i : Fin n) : (z i : ℚ) = (y i : ℚ) + (w i : ℚ) - (x i : ℚ) := by
    by_cases hi : z i = x i + s i <;> simp [y, w, hi] <;> ring
  have dy (i : Fin n) : (y i : ℚ) - (x i : ℚ) = 0 ∨
      (y i : ℚ) - (x i : ℚ) = (s i : ℚ) := by
    rcases hy i with hi|hi
    · left
      simp [hi]
    · right
      exact_mod_cast (show y i - x i = s i by omega)
  have dw (i : Fin n) : (w i : ℚ) - (x i : ℚ) = 0 ∨
      (w i : ℚ) - (x i : ℚ) = -(s i : ℚ) := by
    rcases hw i with hi|hi
    · left
      simp [hi]
    · right
      exact_mod_cast (show w i - x i = -s i by omega)
  let C (i j : Fin n) := ((y i : ℚ) - (x i : ℚ)) * H i j * ((w j : ℚ) - (x j : ℚ))
  have hC (i j : Fin n) : 0 ≤ C i j := by
    by_cases hij : i = j
    · subst j
      by_cases hi : z i = x i + s i <;> simp [C, y, w, hi]
    · dsimp only [C]
      rcases dy i with hi|hi
      · simp [hi]
      · rcases dw j with hj|hj
        · simp [hj]
        · rw [hi, hj, mul_neg]
          exact neg_nonneg.mpr (hsign i j hij)
  have hX : 0 ≤ ∑ i, ∑ j, (C i j + C j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (hC i j) (hC j i)
  have linearEq : lin z + lin x = lin y + lin w := by
    simp only [lin, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hdecomp i]
    ring
  have quadEq : quad z + quad x = (quad y + quad w) + ∑ i, ∑ j, (C i j + C j i) := by
    simp only [quad, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [C]
    rw [hH j i, hdecomp i, hdecomp j]
    ring
  change lin x + quad x ≤ lin z + quad z
  dsimp only [q] at hmy hmw
  linarith
