import Mathlib

theorem Conjectures.Goldbach.RoughThreeMarkRemainder : (by
  classical
  exact ∀ (U : Finset ℕ) (w : ℕ → ℝ) (x g a b c : ℝ),
    let R := ∑ i ∈ U, w i
    0 < x → x < g → 2 + x ≤ 6*g → 1 + 6*x ≤ 7*g →
    a ≤ b → a ≤ c → g < a + b → g < a + c →
    a + b + c + R = 1 → g < R → 2*(g-a) ≤ R →
    (∀ i ∈ U, g - x < w i ∧ (w i < x ∨ g < w i) ∧
      (a + w i < x ∨ g < a + w i)) →
    (U.card = 1 ∧ ∀ i ∈ U, g < w i) ∨
    (U.card = 2 ∧ ∀ i ∈ U, w i < x ∧ g < a + w i)) := by
  intro U w x g a b c R hx hxg h1 h2 hab hac hg1 hg2 hs hr hra hw
  have ha : 3*a > 4*g-1 := by linarith
  have hag : a+g > 2*x := by linarith
  have hm : R < 2*g-x := by linarith
  have hp : ∀ i ∈ U, g < a + w i := by
    intro i hi
    rcases hw i hi with ⟨h,_,h'|h'⟩
    · linarith
    · exact h'
  have hn : U.Nonempty := by
    by_contra he
    have hu := Finset.not_nonempty_iff_eq_empty.mp he
    have hz : R = 0 := by simp [R, hu]
    linarith
  by_cases hcard : U.card = 1
  · left
    refine ⟨hcard, ?_⟩
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hcard
    have he : R = w j := by simp [R, hj]
    simpa [hj] using (show g < w j by linarith)
  right
  have hc : 2 ≤ U.card := by have := Finset.card_pos.mpr hn; omega
  have h3 : U.card < 3 := by
    by_contra! h
    have hsum : ∑ _i ∈ U, (g-a) < R :=
      Finset.sum_lt_sum_of_nonempty hn (fun i hi => by linarith [hp i hi])
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hd : (3 : ℝ) ≤ U.card := by exact_mod_cast h
    by_cases hga : g ≤ a
    · linarith
    · linarith [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ g-a)]
  refine ⟨by omega, ?_⟩
  intro i hi
  refine ⟨?_,hp i hi⟩
  rcases (hw i hi).2.1 with hl|hl
  · exact hl
  have hsum : ∑ _j ∈ U.erase i, (g-x) ≤ ∑ j ∈ U.erase i, w j :=
    Finset.sum_le_sum (fun j hj => (hw j (Finset.mem_of_mem_erase hj)).1.le)
  have he : (U.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi]; omega
  rw [Finset.sum_const, he, one_smul] at hsum
  have hh : w i + ∑ j ∈ U.erase i, w j = R := Finset.add_sum_erase U w hi
  linarith
