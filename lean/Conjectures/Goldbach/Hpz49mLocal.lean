import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz49mLocal : (by
  classical
  exact
    ∀ (S T : Finset ℕ) (L : ℕ → Finset ℕ) (w : ℕ → ℚ) (a : ℕ → ℕ),
      (∀ s ∈ S, 0 ≤ w s ∧ L s ⊆ T) → (∀ i ∈ T, 0 < a i) →
      let q := fun i => ∑ s ∈ S.filter (fun s => i ∈ L s), w s
      let d := fun i => ∑ j ∈ T, ∑ s ∈ S.filter (fun s => i ∈ L s ∧ j ∈ L s), w s
      (∑ i ∈ T, (((2:ℚ) * a i + 1) * q i - d i) / ((a i:ℚ) * (a i + (1:ℚ)))) ≤
        ∑ s ∈ S.filter (fun s => (L s).Nonempty), w s) := by
  classical
  intro S T L w a hs ha q d
  let z := fun i s => if i ∈ L s then w s else 0
  have de (i) : d i = ∑ s ∈ S, (L s).card * z i s := by
    unfold d
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s h
    unfold z
    by_cases hi : i ∈ L s
    · simp only [hi,true_and,ite_true]
      rw [← Finset.sum_filter, show T.filter (fun j => j ∈ L s) = L s by
        ext j; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun hj => (hs s h).2 hj)]
      simp
    · simp [hi]
  have qe (i) : q i = ∑ s ∈ S, z i s := by simp [q,z,Finset.sum_filter]
  simp only [de, qe, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro s h
  obtain ⟨hw,hL⟩ := hs s h
  by_cases he : (L s).Nonempty
  · rw [ite_eq_left he]
    let n : ℚ := (L s).card
    have hn : 0 < n := by unfold n; exact_mod_cast Finset.card_pos.mpr he
    have eq : (∑ i ∈ T, if i ∈ L s then w s / n else 0) = w s := by
      rw [← Finset.sum_filter, show T.filter (fun j => j ∈ L s) = L s by
        ext j; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun hj => hL hj)]
      rw [Finset.sum_const, nsmul_eq_mul]
      change n * (w s / n) = w s
      field_simp
    refine le_trans ?_ (le_of_eq eq)
    apply Finset.sum_le_sum
    intro i hi
    have u : 0 < (a i : ℚ) := by exact_mod_cast ha i hi
    unfold z
    by_cases e : i ∈ L s
    · simp only [e,ite_true]
      have v : 0 ≤ ((a i : ℚ)-n)*((a i : ℚ)+1-n) := by
        by_cases h' : (L s).card ≤ a i
        · have h'' : n ≤ (a i : ℚ) := by unfold n; exact_mod_cast h'
          exact mul_nonneg (by linarith) (by linarith)
        · have h'' : (a i : ℚ) + 1 ≤ n := by unfold n; exact_mod_cast (show a i + 1 ≤ (L s).card by omega)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have u' : 0 < (a i : ℚ)+1 := by linarith
      field_simp
      unfold n at *
      linarith only [mul_nonneg v hw]
    · simp [e]
  · simp [z, Finset.not_nonempty_iff_eq_empty.mp he]
