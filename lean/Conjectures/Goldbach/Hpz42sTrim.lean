import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem Conjectures.Goldbach.Hpz42sTrim : (by
  classical
  exact
    ∀ (I : Finset ℕ) (h : ℕ → ℕ) (a b : ℕ), 1 ≤ a → a ≤ b →
      let H := I.image h
      let m := fun u => (I.filter (fun i => h i = u)).card
      let K := I.filter (fun i => a ≤ m (h i) ∧ m (h i) ≤ b)
      (I.card - K.card)*b + K.card*(a-1) ≤
        H.card*(a-1)*b + ∑ u ∈ H, m u * (m u - 1)) := by
  classical
  intro I h a b ha hab
  dsimp only
  set H := I.image h
  set m : ℕ → ℕ := fun u => (I.filter (fun i => h i = u)).card
  set P : ℕ → Prop := fun u => a ≤ m u ∧ m u ≤ b
  set K := I.filter (fun i => P (h i))
  set L := I.filter (fun i => ¬ P (h i))
  have hKL : K.card + L.card = I.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [K, L, Finset.mem_union, Finset.mem_filter]
      by_cases hPi : P (h i) <;> simp [hPi]
    · rw [Finset.disjoint_left]
      intro i hiK hiL
      simp only [K, L, Finset.mem_filter] at hiK hiL
      exact hiL.2 hiK.2
  have hsub : I.card - K.card = L.card := by omega
  have hK_sum : K.card = ∑ u ∈ H, (if P u then m u else 0) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := h) (t := H)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hPu : P u
      · simp only [hPu, ↓reduceIte]
        congr 1
        ext i
        simp only [K, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hiI, _⟩, hhi⟩
          exact ⟨hiI, hhi⟩
        · rintro ⟨hiI, hhi⟩
          exact ⟨⟨hiI, hhi ▸ hPu⟩, hhi⟩
      · simp only [hPu, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [K, Finset.mem_filter] at hi
        exact hPu (hi.2 ▸ hi.1.2)
    · intro i hi
      exact Finset.mem_image_of_mem h (Finset.mem_filter.mp hi).1
  have hL_sum : L.card = ∑ u ∈ H, (if P u then 0 else m u) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := h) (t := H)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hPu : P u
      · simp only [hPu, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [L, Finset.mem_filter] at hi
        exact hi.1.2 (hi.2 ▸ hPu)
      · simp only [hPu, ↓reduceIte]
        congr 1
        ext i
        simp only [L, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hiI, _⟩, hhi⟩
          exact ⟨hiI, hhi⟩
        · rintro ⟨hiI, hhi⟩
          exact ⟨⟨hiI, hhi ▸ hPu⟩, hhi⟩
    · intro i hi
      exact Finset.mem_image_of_mem h (Finset.mem_filter.mp hi).1
  have hH_sum : H.card * (a - 1) * b = ∑ _u ∈ H, (a - 1) * b := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_assoc]
  rw [hsub, hL_sum, hK_sum, hH_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hPu : P u
  · simp only [hPu, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    have h1 : m u * (a - 1) ≤ m u * (m u - 1) :=
      Nat.mul_le_mul_left (m u) (by have := hPu.1; omega)
    exact le_trans h1 (Nat.le_add_left _ _)
  · simp only [hPu, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    by_cases hlt : m u < a
    · have h1 : m u * b ≤ (a - 1) * b :=
        Nat.mul_le_mul_right b (by omega)
      exact le_trans h1 (Nat.le_add_right _ _)
    · have h1 : m u * b ≤ m u * (m u - 1) :=
        Nat.mul_le_mul_left (m u) (by simp only [P] at hPu; omega)
      exact le_trans h1 (Nat.le_add_left _ _)
