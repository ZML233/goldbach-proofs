import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz38vSeparate : (by
  classical
  exact
    ∀ (P Q M : Finset ℕ) (t D : ℕ),
      (∀ x ∈ P, ∀ y ∈ Q, Nat.dist (x+y) t ≤ D) →
      (∀ m ∈ M, 0 < m) →
      (∀ m ∈ M, ∀ n ∈ M, m ≠ n → D < Nat.lcm m n) →
      ∀ x ∈ P, ∀ y ∈ Q, x+y ≠ t →
        (M.filter (fun m => (x+y) % m = t % m)).card ≤ 1) := by
  classical
  intro P Q M t D hdist hmpos hlcm x hx y hy hne
  have hdistxy : Nat.dist (x + y) t ≤ D := hdist x hx y hy
  have hdistpos : 0 < Nat.dist (x + y) t := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact hne (Nat.eq_of_dist_eq_zero h0)
  have hmod_dvd : ∀ m : ℕ, 0 < m → (x + y) % m = t % m → m ∣ Nat.dist (x + y) t := by
    intro m hm hmod
    have hme : (x + y) ≡ t [MOD m] := hmod
    by_cases hle : x + y ≤ t
    · rw [Nat.dist_eq_sub_of_le hle]
      exact (Nat.modEq_iff_dvd' hle).1 hme
    · have hge : t ≤ x + y := le_of_not_ge hle
      rw [Nat.dist_eq_sub_of_le_right hge]
      exact (Nat.modEq_iff_dvd' hge).1 hme.symm
  by_contra hgt
  have hgt' : 1 < (M.filter (fun m => (x + y) % m = t % m)).card := by omega
  obtain ⟨m, hm, n, hn, hmn⟩ := Finset.one_lt_card.mp hgt'
  have hmM : m ∈ M := (Finset.mem_filter.1 hm).1
  have hnM : n ∈ M := (Finset.mem_filter.1 hn).1
  have hmodm : (x + y) % m = t % m := (Finset.mem_filter.1 hm).2
  have hmodn : (x + y) % n = t % n := (Finset.mem_filter.1 hn).2
  have hmpos' : 0 < m := hmpos m hmM
  have hnpos' : 0 < n := hmpos n hnM
  have hmdvd : m ∣ Nat.dist (x + y) t := hmod_dvd m hmpos' hmodm
  have hndvd : n ∣ Nat.dist (x + y) t := hmod_dvd n hnpos' hmodn
  have hlcm_dvd : Nat.lcm m n ∣ Nat.dist (x + y) t := Nat.lcm_dvd hmdvd hndvd
  have hlcm_le : Nat.lcm m n ≤ Nat.dist (x + y) t :=
    Nat.le_of_dvd hdistpos hlcm_dvd
  have hDlt : D < Nat.lcm m n := hlcm m hmM n hnM hmn
  omega
