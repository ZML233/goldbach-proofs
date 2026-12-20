import Mathlib

theorem Conjectures.Goldbach.Hpz57aPartial : (by
  classical
  exact
    ∀ (n : ℕ) (g : Fin n → Fin n → ℝ),
      (∀ i j, -1 ≤ g i j ∧ g i j ≤ 1) →
      -(n : ℝ) ≤ (∑ i, ∑ j, g i j) →
      let W := fun i => ∑ j, (g i j)^2
      let D := max 0 ((n : ℝ) - ∑ i, W i)
      let P := ∑ i, ∑ j, max 0 (g i j)
      let E := ∑ i, max 0 (W i - 1)
      (∀ i, g i i = 0) → (∀ i j, g i j = g j i) →
      ∃ f : Fin n → Fin n, Function.Involutive f ∧
        (∀ i, f i ≠ i → g i (f i) < -(3:ℝ)/4) ∧
        ((Finset.univ.filter (fun i => f i = i)).card : ℝ) ≤ 7*P + 4*D + 16*E) := by
  classical
  -- Direct mutual-choice argument, included here so no other module is needed.
  have pairBound : (by
    classical
    exact
      ∀ (n : ℕ) (F : Fin n → Finset (Fin n)),
        (∀ i, i ∉ F i) → (∀ i j, j ∈ F i ↔ i ∈ F j) →
        ∃ f : Fin n → Fin n, Function.Involutive f ∧
          (∀ i, f i ≠ i → f i ∈ F i) ∧
          (∑ i, (F i).card) ≤ (Finset.univ.filter (fun i => f i ≠ i)).card +
            2 * ∑ i, ((F i).card - 1)) := by
    classical
    intro n F hloop hsym
    -- Each nonisolated vertex selects one neighbor. Keep the mutual choices.
    let g (i : Fin n) := if h : (F i).Nonempty then h.choose else i
    have hg (i : Fin n) (h : (F i).Nonempty) : g i ∈ F i := by
      simpa only [g, dite_eq_left h] using h.choose_spec
    let f (i : Fin n) := if g (g i) = i then g i else i
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : g (g i) = i
      · have hi' : g (g (g i)) = g i := congrArg g hi
        rw [show f i = g i from ite_eq_left hi]
        exact (show f (g i) = g (g i) from ite_eq_left hi').trans hi
      · simp only [f, ite_eq_right hi]
    · intro i hi
      by_cases h : (F i).Nonempty
      · by_cases he : g (g i) = i
        · simpa only [f, ite_eq_left he] using hg i h
        · exact (hi (ite_eq_right he)).elim
      · exact (hi (by simp [f, g, h])).elim
    · -- A failed choice i → j injects into the spare slot (j,i).
      let D := Finset.univ.filter (fun i => g (g i) ≠ i)
      let R (j : Fin n) := (F j).erase (g j)
      have hD : D.card ≤ (Finset.univ.sigma R).card := by
        apply Finset.card_le_card_of_injOn (fun i => (⟨g i,i⟩ : (_j : Fin n) × Fin n))
        · intro i hi
          have hne := (Finset.mem_filter.mp hi).2
          have h : (F i).Nonempty := by
            by_contra hem
            exact hne (by simp [g, hem])
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
            ⟨Ne.symm hne, (hsym i (g i)).mp (hg i h)⟩⟩
        · intro i _ j _ he
          exact congrArg (fun u : (_j : Fin n) × Fin n => u.2) he
      have hR (j : Fin n) : (R j).card = (F j).card - 1 := by
        by_cases h : (F j).Nonempty
        · exact Finset.card_erase_of_mem (hg j h)
        · simp [R, Finset.not_nonempty_iff_eq_empty.mp h]
      rw [Finset.card_sigma] at hD
      simp_rw [hR] at hD
      have bound : (∑ i, (F i).card) ≤ (Finset.univ.filter (fun i => f i ≠ i)).card +
          D.card + ∑ i, ((F i).card - 1) := by
        unfold D
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : (F i).Nonempty
        · have hgi : g i ≠ i := fun he => hloop i ((congrArg (fun u => u ∈ F i) he).mp (hg i h))
          by_cases h' : g (g i) = i
          · have hfi : f i ≠ i := by simpa only [f, ite_eq_left h'] using hgi
            rw [ite_eq_left hfi]
            omega
          · rw [ite_eq_left h']
            omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
          exact Nat.zero_le _
      omega
  intro n g hb htotal W D P E hzero hsym
  let F (i : Fin n) := Finset.univ.filter (fun j => g i j < -(3:ℝ)/4)
  have hf0 (i : Fin n) : i ∉ F i := by simp [F, hzero, show ¬(0:ℝ) < -3/4 by norm_num]
  have hfs (i j : Fin n) : j ∈ F i ↔ i ∈ F j := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsym i j]
  obtain ⟨f,hf,hedge,hcover⟩ := pairBound n F hf0 hfs
  refine ⟨f,hf,fun i hi => (Finset.mem_filter.mp (hedge i hi)).2,?_⟩
  let C (i j : Fin n) := if g i j < -(3:ℝ)/4 then (1:ℝ) else 0
  have count (i : Fin n) : (∑ j, C i j) = ((F i).card : ℝ) := by
    simp only [C, F, Finset.sum_boole]
  have low (i j : Fin n) : 4 * (g i j)^2 + 3 * g i j ≤ C i j + 7 * max 0 (g i j) := by
    obtain ⟨hl,hu⟩ := hb i j
    unfold C
    split
    · next h => nlinarith [le_max_left (0:ℝ) (g i j), mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ g i j + 1 by linarith) (show 4 * g i j - 1 ≤ 0 by linarith)]
    · next h =>
      rcases le_total (g i j) 0 with h'|h'
      · nlinarith [le_max_left (0:ℝ) (g i j), mul_nonpos_of_nonpos_of_nonneg h' (show 0 ≤ 4 * g i j + 3 by linarith)]
      · nlinarith [le_max_right (0:ℝ) (g i j)]
  have row (i : Fin n) : 4 * W i + 3 * (∑ j, g i j) ≤
      ((F i).card : ℝ) + 7 * ∑ j, max 0 (g i j) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => low i j)
    simpa only [W, Finset.sum_add_distrib, ← Finset.mul_sum, count i] using h
  have mass : 4 * (∑ i, W i) + 3 * (∑ i, ∑ j, g i j) ≤
      (∑ i, ((F i).card : ℝ)) + 7 * P := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
    simpa only [P, Finset.sum_add_distrib, ← Finset.mul_sum] using h
  have extra (i : Fin n) : (((F i).card - 1 : ℕ) : ℝ) ≤ 8 * max 0 (W i - 1) := by
    have en : 9 * ((F i).card : ℝ) ≤ 16 * W i := by
      rw [← count]
      unfold W
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold C
      split <;> nlinarith [sq_nonneg (g i j)]
    by_cases h : (F i).card ≤ 1
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (le_max_left _ _)
    · have h2 : (2:ℝ) ≤ (F i).card := by exact_mod_cast (show 2 ≤ (F i).card by omega)
      rw [Nat.cast_sub (show 1 ≤ (F i).card by omega), Nat.cast_one]
      linarith [le_max_right (0:ℝ) (W i - 1)]
  have surplus : (∑ i, (((F i).card - 1 : ℕ) : ℝ)) ≤ 8 * E := by
    unfold E
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => extra i)
  have cov := Nat.cast_le (α := ℝ) |>.mpr hcover
  push_cast at cov
  have partition : ((Finset.univ.filter (fun i => f i = i)).card : ℝ) +
      ((Finset.univ.filter (fun i => f i ≠ i)).card : ℝ) = (n : ℝ) := by
    exact_mod_cast (by simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => f i = i) :
        (Finset.univ.filter (fun i => f i = i)).card +
        (Finset.univ.filter (fun i => f i ≠ i)).card = n)
  have hd : (n : ℝ) - ∑ i, W i ≤ D := le_max_right _ _
  linarith only [partition, cov, surplus, mass, htotal, hd]
