import Mathlib

theorem Conjectures.Goldbach.AnfwCometSixhundredninetytwoAndNinehundredninetytwoValleys : (by
  classical
  exact
    (((Finset.Icc 2 346).filter (fun p => p.Prime ∧ (692 - p).Prime)).card = 11) ∧
    (((Finset.Icc 2 496).filter (fun p => p.Prime ∧ (992 - p).Prime)).card = 13)) := by
  let isP (m : ℕ) : Bool :=
    decide (2 ≤ m) &&
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all
      (fun d => decide (m % d ≠ 0) || decide (m = d))
  have hP_iff : ∀ m : ℕ, m < 1369 → (m.Prime ↔ isP m = true) := by
    intro m hm
    constructor
    · intro hp
      have h2 : 2 ≤ m := hp.two_le
      have hall : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all
          (fun d => decide (m % d ≠ 0) || decide (m = d)) = true := by
        rw [List.all_eq_true]
        intro d hd
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases hmod : m % d = 0
        · right
          have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
          rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            omega
          · exact hself.symm
        · left
          exact hmod
      simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h2, hall⟩
    · intro h
      simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at h
      obtain ⟨h2, hall⟩ := h
      by_contra hnp
      set q := m.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hq_ge : 2 ≤ q := hqp.two_le
      have hq_sq : q * q ≤ m := by
        rw [← sq]
        exact Nat.minFac_sq_le_self (by omega) hnp
      have hq_le : q ≤ 36 := by
        by_contra hgt
        have : 37 * 37 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hq_mem : q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
        interval_cases q <;> first | decide | (norm_num at hqp; done)
      have hd := hall q hq_mem
      have hqdvd : q ∣ m := Nat.minFac_dvd m
      have hqmod : m % q = 0 := Nat.mod_eq_zero_of_dvd hqdvd
      rcases hd with hne | heq
      · exact hne hqmod
      · rw [← heq] at hqp
        exact hnp hqp
  have hcard : ∀ (n m c : ℕ) (S : Finset ℕ), m < 1369 → n ≤ m →
      (Finset.Icc 2 n).filter (fun p => (isP p && isP (m - p)) = true) = S →
      S.card = c →
      ((Finset.Icc 2 n).filter (fun p => p.Prime ∧ (m - p).Prime)).card = c := by
    intro n m c S hm hnm hfilt hSc
    have heq : (Finset.Icc 2 n).filter (fun p => p.Prime ∧ (m - p).Prime) = S := by
      rw [← hfilt]
      apply Finset.filter_congr
      intro p hp
      have hp_le : p ≤ n := (Finset.mem_Icc.mp hp).2
      rw [hP_iff p (by omega), hP_iff (m - p) (by omega)]
      exact Iff.of_eq (Bool.and_eq_true _ _).symm
    rw [heq, hSc]
  refine ⟨?_, ?_⟩
  · exact hcard 346 692 11 {19, 31, 61, 73, 79, 151, 193, 229, 271, 283, 313}
      (by omega) (by omega) (by decide) (by decide)
  · exact hcard 496 992 13 {73, 109, 139, 163, 181, 223, 241, 283, 331, 349, 373, 379, 421}
      (by omega) (by omega) (by decide) (by decide)
