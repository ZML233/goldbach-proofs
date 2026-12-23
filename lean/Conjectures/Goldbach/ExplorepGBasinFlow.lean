import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

theorem Conjectures.Goldbach.ExplorepGBasinFlow : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ w : ℕ → ℕ, (∑ q ∈ V, ∑ p ∈ V.filter (fun x => f x = q), w p) < (∑ p ∈ V, w p) → ∃ p ∈ V, 0 < w p ∧ Nat.Prime (N - p)) := by
  classical
  intro N hN hEven
  let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
  let f := fun p : ℕ => Nat.minFac (N - p)
  change ∀ w : ℕ → ℕ, (∑ q ∈ V, ∑ p ∈ V.filter (fun x => f x = q), w p) <
    (∑ p ∈ V, w p) → ∃ p ∈ V, 0 < w p ∧ Nat.Prime (N - p)
  intro w h
  by_contra hn
  have hclose (p : ℕ) (hpV : p ∈ V) (hwp : 0 < w p) : f p ∈ V := by
    have hcomp : ¬Nat.Prime (N-p) := fun hprime => hn ⟨p, hpV, hwp, hprime⟩
    obtain ⟨_, hp, hpsq, hnp⟩ := Finset.mem_filter.mp hpV
    have htwo := hp.two_le
    have hmul : 2*p ≤ p^2 := by
      simpa only [pow_two] using (Nat.mul_le_mul_right p htwo)
    have hsub : 2 ≤ N-p := by omega
    have hq : Nat.Prime (f p) := Nat.minFac_prime (by omega)
    have hqdiv : f p ∣ N-p := Nat.minFac_dvd _
    have hqsq : (f p)^2 ≤ N := (Nat.minFac_sq_le_self (by omega) hcomp).trans (Nat.sub_le _ _)
    have hqle : f p ≤ N := (Nat.le_of_dvd (by omega) hqdiv).trans (Nat.sub_le _ _)
    have hqndvd : ¬ f p ∣ N := by
      intro hd
      have hsum : N-p+p=N := Nat.sub_add_cancel (by omega)
      have hadd : f p ∣ (N-p)+p := by simpa only [hsum] using hd
      have hpdiv : f p ∣ p := (Nat.dvd_add_iff_right hqdiv).mpr hadd
      have heq : p = f p := (hp.dvd_iff_eq hq.ne_one).mp hpdiv
      exact hnp (heq.symm ▸ hd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hqsq, hqndvd⟩
  have he : (∑ p ∈ V, if f p ∈ V then w p else 0) = ∑ p ∈ V, w p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hw : 0 < w p
    · simp [hclose p hp hw]
    · have hwp : w p = 0 := by omega
      simp [hwp]
  rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_filter, he] at h
  exact (lt_irrefl _) h

