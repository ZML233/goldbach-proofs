import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

private def isPrime512 (n : ℕ) : Bool :=
  2 ≤ n &&
  (n == 2 || n % 2 != 0) &&
  (n == 3 || n % 3 != 0) &&
  (n == 5 || n % 5 != 0) &&
  (n == 7 || n % 7 != 0) &&
  (n == 11 || n % 11 != 0) &&
  (n == 13 || n % 13 != 0) &&
  (n == 17 || n % 17 != 0) &&
  (n == 19 || n % 19 != 0)

private theorem prime_check {n p : ℕ} (hn : n.Prime) (hp1 : p ≠ 1) :
    (n == p || n % p != 0) = true := by
  by_cases h : n = p
  · simp [h]
  · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    right
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hn.eq_one_or_self_of_dvd p hdvd with rfl | rfl
    · exact hp1 rfl
    · exact h rfl

private theorem isPrime512_iff {n : ℕ} (hn : n ≤ 512) : isPrime512 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime512, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hn2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩
    by_contra hnp
    have hmod : ∀ p, (n = p ∨ n % p ≠ 0) → p.Prime → ¬ (p ∣ n) := by
      intro p hp hpp hdvd
      rcases hp with rfl | hne
      · exact hnp hpp
      · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
    have hn2' : ¬ (2 ∣ n) := hmod 2 h2 (by decide)
    have hn3' : ¬ (3 ∣ n) := hmod 3 h3 (by decide)
    have hn5' : ¬ (5 ∣ n) := hmod 5 h5 (by decide)
    have hn7' : ¬ (7 ∣ n) := hmod 7 h7 (by decide)
    have hn11' : ¬ (11 ∣ n) := hmod 11 h11 (by decide)
    have hn13' : ¬ (13 ∣ n) := hmod 13 h13 (by decide)
    have hn17' : ¬ (17 ∣ n) := hmod 17 h17 (by decide)
    have hn19' : ¬ (19 ∣ n) := hmod 19 h19 (by decide)
    set m := n.minFac
    have hm_prime : m.Prime := Nat.minFac_prime (by omega)
    have hm_ge2 : 2 ≤ m := hm_prime.two_le
    have hm_dvd : m ∣ n := Nat.minFac_dvd n
    have hm_sq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le22 : m ≤ 22 := by
      by_contra hgt
      have h23 : 23 ≤ m := by omega
      have h529 : 23 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h23 2
      omega
    have hcases : ∀ k ≤ 22, 2 ≤ k →
        k % 2 = 0 ∨ k % 3 = 0 ∨ k % 5 = 0 ∨ k % 7 = 0 ∨
        k % 11 = 0 ∨ k % 13 = 0 ∨ k % 17 = 0 ∨ k % 19 = 0 := by decide
    rcases hcases m hm_le22 hm_ge2 with hc | hc | hc | hc | hc | hc | hc | hc
    · exact hn2' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
    · exact hn3' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
    · exact hn5' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
    · exact hn7' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
    · exact hn11' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
    · exact hn13' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
    · exact hn17' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
    · exact hn19' (dvd_trans (Nat.dvd_of_mod_eq_zero hc) hm_dvd)
  · intro hp
    simp only [isPrime512, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hp.two_le, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact prime_check hp (by decide)
    · exact prime_check hp (by decide)
    · exact prime_check hp (by decide)
    · exact prime_check hp (by decide)
    · exact prime_check hp (by decide)
    · exact prime_check hp (by decide)
    · exact prime_check hp (by decide)
    · exact prime_check hp (by decide)

private theorem card_goldbach_eq {hi N c : ℕ} (hhi : hi ≤ 512) (hN : N ≤ 512)
    [DecidablePred (fun p => p.Prime ∧ (N - p).Prime)]
    (hcalc : ((Finset.Icc 2 hi).filter (fun p => isPrime512 p && isPrime512 (N - p))).card = c) :
    ((Finset.Icc 2 hi).filter (fun p => p.Prime ∧ (N - p).Prime)).card = c := by
  rw [← hcalc]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hq⟩
    exact ⟨⟨h1, h2⟩, (isPrime512_iff (by omega)).mpr hp, (isPrime512_iff (by omega)).mpr hq⟩
  · rintro ⟨⟨h1, h2⟩, hp, hq⟩
    exact ⟨⟨h1, h2⟩, (isPrime512_iff (by omega)).mp hp, (isPrime512_iff (by omega)).mp hq⟩

theorem Conjectures.Goldbach.AnfwCometTwofiftysixAndThreehundredninetyeightValleys : (by
  classical
  exact
    (((Finset.Icc 2 128).filter (fun p => p.Prime ∧ (256 - p).Prime)).card = 8) ∧
    (((Finset.Icc 2 199).filter (fun p => p.Prime ∧ (398 - p).Prime)).card = 7) ∧
    (((Finset.Icc 2 256).filter (fun p => p.Prime ∧ (512 - p).Prime)).card = 11)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact card_goldbach_eq (by decide) (by decide) (by decide)
  · exact card_goldbach_eq (by decide) (by decide) (by decide)
  · exact card_goldbach_eq (by decide) (by decide) (by decide)
