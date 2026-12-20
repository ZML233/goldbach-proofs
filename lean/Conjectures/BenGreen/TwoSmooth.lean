import Mathlib
import Conjectures.Erdos.P334

-- The bound for each large target is P334 by a-cold-bird, commit 096f69c82.
-- See also Howe, Huffman, Kohlmeyer and Kruer, Hexagon 2611.00787, Theorem 1.1.

open Filter

theorem Conjectures.BenGreen.TwoSmooth : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ n ∈ Finset.Icc 2 N, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=n ∧ (∀ p ∈ a.primeFactors, (p : ℝ) ≤ (N : ℝ)^ε) ∧ ∀ p ∈ b.primeFactors, (p : ℝ) ≤ (N : ℝ)^ε) := by
  classical
  intro ε hε
  let smooth := fun a y : ℕ => ∀ p : ℕ, p.Prime → p ∣ a → p ≤ y
  let levels := fun n : ℕ => {y : ℕ | ∃ a b : ℕ, n = a + b ∧ smooth a y ∧ smooth b y}
  have hlarge : ∀ᶠ n : ℕ in atTop, (sInf (levels n) : ℕ) ≤ (n : ℝ) ^ ε :=
    Conjectures.Erdos.P334 ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlarge
  have hgrow : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hgrow.eventually (eventually_ge_atTop (M : ℝ))] with N hN
  intro n hn
  obtain ⟨h2, hnN⟩ := Finset.mem_Icc.mp hn
  have mem : n ∈ levels n := by
    refine ⟨1, n - 1, by omega, ?_, ?_⟩
    · exact fun _ _ h => (Nat.le_of_dvd zero_lt_one h).trans (by omega)
    · exact fun _ _ h => (Nat.le_of_dvd (show 0 < n-1 by omega) h).trans (Nat.sub_le _ _)
  have bound : (sInf (levels n) : ℕ) ≤ (N : ℝ) ^ ε := by
    rcases le_total M n with h | h
    · exact (hM n h).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hnN) hε.le)
    · exact (Nat.cast_le.mpr ((Nat.sInf_le mem).trans h)).trans hN
  obtain ⟨a,b,hab,ha,hb⟩ := Nat.sInf_mem (show (levels n).Nonempty from ⟨n,mem⟩)
  have positive (v : ℕ) (hv : smooth v (sInf (levels n))) : 0 < v := by
    by_contra! h
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (sInf (levels n)+1)
    have le := hv p prime (by rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)
    omega
  have factors (v : ℕ) (hv : smooth v (sInf (levels n))) :
      ∀ p ∈ v.primeFactors, (p : ℝ) ≤ (N : ℝ)^ε := by
    intro p hp
    exact (Nat.cast_le.mpr (hv p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).trans bound
  exact ⟨a,b,positive a ha,positive b hb,hab.symm,factors a ha,factors b hb⟩
