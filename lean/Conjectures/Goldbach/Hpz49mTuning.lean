import Mathlib

open Finset

private lemma localTerm (t a : ℕ) (ht : 0 < t) (ha : 0 < a) :
    ((2:ℚ)*a+1-t)/(a*(a+(1:ℚ))) ≤ 1/(t:ℚ) := by
  have : (0:ℚ) < t := by positivity
  have : (0:ℚ) < a := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_or_gt t a with h | h
  · have h' : (t:ℚ) ≤ a := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show (0:ℚ) ≤ a+1-t by linarith)]
  · have h' : (a:ℚ)+1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt h
    nlinarith [mul_nonneg (show (0:ℚ) ≤ t-a by linarith) (show (0:ℚ) ≤ t-(a+1) by linarith)]

private lemma optimal (q d : ℚ) (n : ℕ) (hn : 1 ≤ n)
    (hq : 0 ≤ q) (h : q ≤ d) (hu : d ≤ n*q) :
    ∃ a : ℕ, (1 ≤ a ∧ a ≤ n) ∧
    (∀ b : ℕ, 1 ≤ b → ((2:ℚ)*b+1)*q / (b*(b+(1:ℚ))) - d / (b*(b+(1:ℚ))) ≤
        ((2*a+1)*q-d)/(a*(a+(1:ℚ)))) ∧
    q^2/d ≤ ((2*a+1)*q-d)/(a*(a+(1:ℚ))) := by
  rcases hq.eq_or_lt with hz | hp
  · subst q
    have hd : d = 0 := by simpa using le_antisymm (show d ≤ 0 by simpa using hu) h
    subst d
    exact ⟨1, ⟨le_rfl, hn⟩, by simp, by simp⟩
  let a := ⌊d/q⌋₊
  have ha : 1 ≤ a := Nat.le_floor (by simpa using (le_div_iff₀ hp).mpr (show (1:ℚ)*q ≤ d by simpa))
  have han : a ≤ n := Nat.floor_le_of_le (by exact (div_le_iff₀ hp).mpr hu)
  have lo : (a:ℚ)*q ≤ d := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (hq.trans h) hp.le))
  have hi : d ≤ ((a:ℚ)+1)*q := ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (d/q))).le
  have ap : (0:ℚ) < a := by exact_mod_cast ha
  have dp : 0 < d := hp.trans_le h
  refine ⟨a, ⟨ha,han⟩, ?_, ?_⟩
  · intro b hb
    have bp : (0:ℚ) < b := by exact_mod_cast hb
    have h₁ := mul_le_mul_of_nonneg_right (localTerm a b ha hb) (sub_nonneg.mpr hi)
    have h₂ := mul_le_mul_of_nonneg_right (localTerm (a+1) b (by omega) hb) (sub_nonneg.mpr lo)
    push_cast at h₂
    have ht := add_le_add h₁ h₂
    convert ht using 1 <;> field_simp <;> ring
  · rw [div_le_div_iff₀ dp (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem Conjectures.Goldbach.Hpz49mTuning : (by
  classical
  exact
    ∀ (T : Finset ℕ) (q d : ℕ → ℚ),
      (∀ i ∈ T, 0 ≤ q i ∧ q i ≤ d i ∧ d i ≤ T.card * q i) →
      let F := fun a : ℕ → ℕ => ∑ i ∈ T,
        (((2:ℚ) * a i + 1) * q i - d i) / ((a i:ℚ) * (a i + (1:ℚ)))
      ∃ a : ℕ → ℕ, (∀ i ∈ T, 1 ≤ a i ∧ a i ≤ T.card) ∧
        (∀ b : ℕ → ℕ, (∀ i ∈ T, 1 ≤ b i) → F b ≤ F a) ∧
        (∑ i ∈ T, q i ^ 2 / d i) ≤ F a) := by
  intro T q d h F
  have aux (i : ℕ) (hi : i ∈ T) :=
    optimal (q i) (d i) T.card (card_pos.mpr ⟨i,hi⟩) (h i hi).1 (h i hi).2.1 (h i hi).2.2
  choose! a ha using aux
  refine ⟨a, fun i hi => (ha i hi).1, ?_, ?_⟩
  · intro b hb
    refine sum_le_sum fun i hi => ?_
    rw [sub_div]
    exact (ha i hi).2.1 (b i) (hb i hi)
  · exact sum_le_sum fun i hi => (ha i hi).2.2
