import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

private theorem spaced (S : Finset ℕ) (A B Q a p : ℕ) (hAB : A ≤ B) (hQ : 0 < Q)
    (ha : Nat.Coprime a Q) (hp : Nat.Prime p)
    (hS : ∀ n ∈ S, A ≤ n ∧ n ≤ B ∧ n % Q = a % Q) :
    (S.filter (fun n => p ∣ n)).card ≤ 1 + (B-A)/(Q*p) := by
  classical
  let T := S.filter (fun n => p ∣ n)
  change T.card ≤ _
  by_cases h : T.Nonempty
  · obtain ⟨n,hn⟩ := h
    have hpc : Nat.Coprime Q p := by
      apply (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hD
      have hna : n ≡ a [MOD Q] := (hS n (Finset.mem_filter.mp hn).1).2.2
      have hh := hna.of_dvd hD
      change n % p = a % p at hh
      rw [Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hn).2] at hh
      have hpa := Nat.dvd_of_mod_eq_zero hh.symm
      have one := Nat.dvd_gcd hpa hD
      rw [ha.gcd_eq_one] at one
      have := Nat.le_of_dvd (by decide : 0 < 1) one
      have := hp.two_le
      omega
    let M := Q*p
    have hM : 0 < M := Nat.mul_pos hQ hp.pos
    let bucket (i : ℕ) := (i-A)/M
    have hmapped :
        ∀ x ∈ T, bucket x ∈ Finset.range (1 + (B-A)/M) := by
      intro x hx
      have hxb := (hS x (Finset.mem_filter.mp hx).1).2.1
      have hdiv := Nat.div_le_div_right (c := M) (show x-A ≤ B-A from Nat.sub_le_sub_right hxb _)
      exact Finset.mem_range.mpr (by dsimp [bucket] at *; omega)
    have hsep (x y : ℕ) (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y) :
        bucket x ≠ bucket y := by
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hmod : x ≡ y [MOD Q] := (hS x hx'.1).2.2.trans (hS y hy'.1).2.2.symm
      have hqd : Q ∣ y-x := (Nat.modEq_iff_dvd' hxy.le).mp hmod
      have hd : M ∣ y-x := hpc.mul_dvd_of_dvd_of_dvd hqd (Nat.dvd_sub hy'.2 hx'.2)
      have hml : M ≤ y-x := Nat.le_of_dvd (by omega) hd
      intro hB
      have xmod := Nat.mod_lt (x-A) hM
      have ymod := Nat.mod_lt (y-A) hM
      have xe := Nat.mod_add_div (x-A) M
      have ye := Nat.mod_add_div (y-A) M
      change (x-A)/M = (y-A)/M at hB
      rw [hB] at xe
      have := (hS x hx'.1).1
      have := (hS y hy'.1).1
      omega
    have hj : Set.InjOn bucket (↑T : Set ℕ) := by
      intro x hx y hy hh
      by_contra hn'
      rcases lt_or_gt_of_ne hn' with hh'|hh'
      · exact hsep x y hx hy hh' hh
      · exact hsep y x hy hx hh' hh.symm
    simpa [M] using Finset.card_le_card_of_injOn bucket hmapped hj
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem Conjectures.Goldbach.Hpz61vSpacing : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B Q a p : ℕ), A ≤ B → 0 < Q → Nat.Coprime a Q →
      Nat.Prime p → (∀ n ∈ S, A ≤ n ∧ n ≤ B ∧ n % Q = a % Q) →
      (S.filter (fun n => p ∣ n)).card ≤ 1 + (B-A)/(Q*p)) := by
  classical
  exact spaced

