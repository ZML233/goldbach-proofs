import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExplorepDResidueTensorMass : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, T x y z) = P.card) := by
  classical
  intro N hEven hN24
  dsimp only
  let P : Finset ℕ := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
  let R : ℕ → Finset ℕ := fun m => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
  let X : Finset ℕ := R 5
  let Y : Finset ℕ := R 7
  let Z : Finset ℕ := R 11
  let T : ℕ → ℕ → ℕ → ℕ := fun x y z => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
  have hmain : (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, T x y z) = P.card := by
    have hRmem : ∀ m i, i ∈ R m ↔ i < m ∧ i ≠ 0 ∧ i ≠ N % m := by
      intro m i; dsimp only [R]; simp only [Finset.mem_filter, Finset.mem_range]
    have hres : ∀ p ∈ P, p % 5 ∈ X ∧ p % 7 ∈ Y ∧ p % 11 ∈ Z := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨hpRange, hpgt, hp2N, hpprime, hNpprime⟩
      have hpN : p < N := by omega
      have hNp_gt : 11 < N - p := by omega
      have hp_prime : Nat.Prime p := hpprime
      have hNp_prime : Nat.Prime (N - p) := hNpprime
      have hr5 : p % 5 ∈ X := by
        rw [hRmem]
        refine ⟨Nat.mod_lt p (by norm_num), ?_, ?_⟩
        · intro h0
          have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp_prime).mp hd
          omega
        · intro hmod
          have hZ : (p : ZMod 5) = (N : ZMod 5) := (ZMod.natCast_eq_natCast_iff' p N 5).mpr hmod
          have hZ0 : ((N - p : ℕ) : ZMod 5) = 0 := by
            rw [Nat.cast_sub (le_of_lt hpN), hZ, sub_self]
          have hd : 5 ∣ N - p := (ZMod.natCast_eq_zero_iff (N - p) 5).mp hZ0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hNp_prime).mp hd
          omega
      have hr7 : p % 7 ∈ Y := by
        rw [hRmem]
        refine ⟨Nat.mod_lt p (by norm_num), ?_, ?_⟩
        · intro h0
          have hd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp_prime).mp hd
          omega
        · intro hmod
          have hZ : (p : ZMod 7) = (N : ZMod 7) := (ZMod.natCast_eq_natCast_iff' p N 7).mpr hmod
          have hZ0 : ((N - p : ℕ) : ZMod 7) = 0 := by
            rw [Nat.cast_sub (le_of_lt hpN), hZ, sub_self]
          have hd : 7 ∣ N - p := (ZMod.natCast_eq_zero_iff (N - p) 7).mp hZ0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hNp_prime).mp hd
          omega
      have hr11 : p % 11 ∈ Z := by
        rw [hRmem]
        refine ⟨Nat.mod_lt p (by norm_num), ?_, ?_⟩
        · intro h0
          have hd : 11 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp_prime).mp hd
          omega
        · intro hmod
          have hZ : (p : ZMod 11) = (N : ZMod 11) := (ZMod.natCast_eq_natCast_iff' p N 11).mpr hmod
          have hZ0 : ((N - p : ℕ) : ZMod 11) = 0 := by
            rw [Nat.cast_sub (le_of_lt hpN), hZ, sub_self]
          have hd : 11 ∣ N - p := (ZMod.natCast_eq_zero_iff (N - p) 11).mp hZ0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hNp_prime).mp hd
          omega
      exact ⟨hr5, hr7, hr11⟩
    have hinner : ∀ p ∈ P,
        (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
          if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then (1:ℕ) else 0) = 1 := by
      intro p hp
      rcases hres p hp with ⟨haX, hbY, hcZ⟩
      rw [Finset.sum_eq_single (p % 5)]
      · rw [Finset.sum_eq_single (p % 7)]
        · rw [Finset.sum_eq_single (p % 11)]
          · simp
          · intro z hz hne
            have hne3 : p % 11 ≠ z := by
              intro h
              apply hne
              exact h.symm
            simp [hne3]
          · intro hnot
            exact False.elim (hnot hcZ)
        · intro y hy hne
          have hne2 : p % 7 ≠ y := by
            intro h
            apply hne
            exact h.symm
          simp [hne2]
        · intro hnot
          exact False.elim (hnot hbY)
      · intro x hx hne
        have hne1 : p % 5 ≠ x := by
          intro h
          apply hne
          exact h.symm
        simp [hne1]
      · intro hnot
        exact False.elim (hnot haX)
    calc
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, T x y z)
          = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ p ∈ P,
              (if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            apply Finset.sum_congr rfl
            intro z hz
            dsimp only [T]
            rw [Finset.card_filter]
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ p ∈ P, ∑ z ∈ Z,
              (if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.sum_comm]
      _ = ∑ x ∈ X, ∑ p ∈ P, ∑ y ∈ Y, ∑ z ∈ Z,
              (if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.sum_comm]
      _ = ∑ p ∈ P, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
              (if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then (1:ℕ) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ p ∈ P, (1:ℕ) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact hinner p hp
      _ = P.card := by simp
  exact hmain
