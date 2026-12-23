import Mathlib

theorem Conjectures.Goldbach.BsdClosureExportRadcomC07C08V2 : (by classical exact ∀ {t : ℕ} (m : Finset (Fin t) → Finset (Fin t) → ℝ) {c b u κ : ℝ}, 0 < (t : ℝ) → 0 ≤ c → c ≤ 1 → b = (t : ℝ) * c → 0 ≤ u → 0 < κ → 1 ≤ κ ^ 2 * t → (∀ s, m ∅ s ≤ max (b - s.card) 0 * u) → (∀ k i, i ∉ k → ∀ s, Disjoint (insert i k) s → m (insert i k) s ≤ (1 - c) * m k s + c * m k (insert i s)) → m Finset.univ ∅ ≤ κ * (t * u)) := by
  classical
  intro t m c b u κ ht hc hc' hb hu hκ large base step
  let z := κ * t
  have hz : 0 < z := mul_pos hκ ht
  have spin : ∀ (k s : Finset (Fin t)), Disjoint k s →
      2 * z * m k s ≤ ((b - s.card - k.card * c) ^ 2 + k.card * c * (1 - c) + z ^ 2) * u := by
    intro k
    induction k using Finset.induction_on with
    | empty =>
      intro s hd
      refine (mul_le_mul_of_nonneg_left (base s) (by positivity)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hu
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
      rcases max_choice (b - s.card) 0 with h | h
      · rw [h]
        linarith only [sq_nonneg (b - s.card - z)]
      · rw [h, mul_zero]
        positivity
    | @insert i k hi ih =>
      intro s hd
      refine (mul_le_mul_of_nonneg_left (step k i hi s hd) (by positivity)).trans ?_
      obtain ⟨hn, hd⟩ := Finset.disjoint_insert_left.mp hd
      have e := add_le_add
        (mul_le_mul_of_nonneg_left (ih s hd) (sub_nonneg.mpr hc'))
        (mul_le_mul_of_nonneg_left (ih _ (Finset.disjoint_insert_right.mpr ⟨hi, hd⟩)) hc)
      convert e using 1
      · ring
      · rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hn]
        push_cast
        ring
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * z)
  refine (spin Finset.univ ∅ (by simp)).trans ?_
  rw [← mul_assoc κ, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu
  simp only [hb, Finset.card_empty, Nat.cast_zero, sub_zero, Finset.card_univ,
    Fintype.card_fin, sub_self]
  have hc'' : c * (1 - c) ≤ 1 := by linarith only [sq_nonneg (c - 1/2)]
  dsimp [z]
  linarith only [mul_le_mul_of_nonneg_right large ht.le, mul_le_mul_of_nonneg_left hc'' ht.le]

