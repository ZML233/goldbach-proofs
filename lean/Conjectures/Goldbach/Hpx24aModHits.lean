import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

open scoped BigOperators

private lemma prod_dvd_of_pairwise_coprime (T : Finset ℕ) (d : ℕ)
    (hT : ∀ m ∈ T, ∀ n ∈ T, m ≠ n → Nat.Coprime m n)
    (h : ∀ m ∈ T, m ∣ d) : (∏ m ∈ T, m) ∣ d := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime a (∏ m ∈ s, m) := by
        rw [Nat.coprime_prod_right_iff]
        intro m hm
        exact hT a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm)
          (fun h => ha (h ▸ hm))
      have ihd : (∏ m ∈ s, m) ∣ d := ih
        (fun m hm n hn hne => hT m (Finset.mem_insert_of_mem hm) n (Finset.mem_insert_of_mem hn) hne)
        (fun m hm => h m (Finset.mem_insert_of_mem hm))
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s)) ihd

theorem Conjectures.Goldbach.Hpx24aModHits : (by
  classical
  exact
    ∀ (E Q : Finset ℕ) (B r : ℕ), 0 < B →
      (∀ q ∈ Q, B ≤ q) →
      (∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p) →
      (∀ i ∈ E, ∀ j ∈ E, Nat.dist i j < B^(r+1)) →
      ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
        (Q.filter (fun q => i % q = j % q)).card ≤ r) := by
  classical
  intro E Q B r hB hqB hcop hdist i hi j hj hij
  let T : Finset ℕ := Q.filter (fun q => i % q = j % q)
  have hTsub : T ⊆ Q := Finset.filter_subset _ _
  have hdivT : ∀ q ∈ T, q ∣ Nat.dist i j := by
    intro q hq
    have hmod : i % q = j % q := (Finset.mem_filter.1 hq).2
    have hmodEq : i ≡ j [MOD q] := hmod
    by_cases hle : i ≤ j
    · rw [Nat.dist_eq_sub_of_le hle]
      exact (Nat.modEq_iff_dvd' hle).1 hmodEq
    · have hji : j ≤ i := le_of_not_ge hle
      rw [Nat.dist_eq_sub_of_le_right hji]
      exact (Nat.modEq_iff_dvd' hji).1 hmodEq.symm
  have hTcop : ∀ q ∈ T, ∀ p ∈ T, q ≠ p → Nat.Coprime q p := by
    intro q hq p hp hne
    exact hcop q (hTsub hq) p (hTsub hp) hne
  have hprod_dvd : (∏ q ∈ T, q) ∣ Nat.dist i j :=
    prod_dvd_of_pairwise_coprime T (Nat.dist i j) hTcop hdivT
  have hprod_ge : B ^ T.card ≤ ∏ q ∈ T, q := by
    calc
      B ^ T.card = ∏ q ∈ T, B := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T, q := by
            apply Finset.prod_le_prod
            intro q hq
            exact hqB q (hTsub hq)
  have hdistpos : 0 < Nat.dist i j := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact hij (Nat.eq_of_dist_eq_zero h0)
  have hprod_le : (∏ q ∈ T, q) ≤ Nat.dist i j :=
    Nat.le_of_dvd hdistpos hprod_dvd
  have hB2 : 2 ≤ B := by
    by_contra hlt
    have hB1 : B = 1 := by omega
    have hp1 : B ^ (r+1) = 1 := by rw [hB1]; simp
    have h := hdist i hi j hj
    rw [hp1] at h
    omega
  have hpowlt : B ^ T.card < B ^ (r + 1) := by
    exact lt_of_le_of_lt hprod_ge (lt_of_le_of_lt hprod_le (hdist i hi j hj))
  by_contra hgt
  have hcard : r + 1 ≤ T.card := Nat.succ_le_of_lt (not_le.mp hgt)
  have hpowle : B ^ (r + 1) ≤ B ^ T.card := Nat.pow_le_pow_right (by omega : 0 < B) hcard
  omega
