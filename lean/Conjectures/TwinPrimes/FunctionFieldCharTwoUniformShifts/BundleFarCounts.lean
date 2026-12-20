import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarGood
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarData
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarParts
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleNearGcd
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeDiscard
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeResidue

/- FarCounts -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

variable {F : Type*} [Field F] [Finite F] [CharP F 2] {n m : ℕ}

set_option maxHeartbeats 4000000 in
lemma far_many_hits {h A D : F[X]} (hh : h.natDegree ≤ n)
    (hn : 100000000 ≤ n) (hm : 31 * n ≤ 1000 * m)
    {q : ℝ} (hq : (Nat.card F : ℝ) = q) (hq_ge : (2 : ℝ) ^ 19 ≤ q)
    {S : Finset F[X]} (hS : ∀ B ∈ S, B ∈ Bset' F m) :
    ((S.filter fun B => n / 10000 < farHits h A D B).card : ℝ) ≤
       ((n : ℝ) + 1) * q ^ ((↑(m / 2 : ℕ) : ℝ) - 1 / 20000000 * n) := by
  let k := n / 10000 + 1
  let d := m / 2 + 1
  have hk : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hkd : k ≤ d := by omega
  have hr : n ≤ 10000 * k := by omega
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq_ge
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let U := {p : F[X] | p.degree < (d : ℕ) ∧ k ≤ farHits h A D p}
  have hU : U.Finite := (finite_degree_lt d).subset fun _ hx => hx.1
  have hsub : ((S.filter (fun B => n / 10000 < farHits h A D B) : Finset F[X]) : Set F[X]) ⊆ U := by
    intro B hB
    obtain ⟨hB,hits⟩ := Finset.mem_filter.mp hB
    refine ⟨?_,hits⟩
    have hmB := hS B hB
    by_cases he : Even m
    · have hlt : B.degree < ((m/2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hmB
      exact hlt.trans (Nat.cast_lt.mpr (by omega))
    · have hmon : B ∈ monicOfDegree F ((m-1)/2) := by simpa [Bset', he] using hmB
      rw [Polynomial.degree_eq_natDegree hmon.1.ne_zero, hmon.2, Nat.cast_lt]
      omega
  have hmds : U.ncard ≤ Nat.card F ^ (d-k) * Nat.choose (farRoots h).card k :=
    ncard_degreeLT_many_hits_le (F := F) (farRoots h) (farTarget A D) d k
  have hc := (Set.ncard_le_ncard hsub hU).trans hmds
  rw [Set.ncard_coe_finset] at hc
  have hcR := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul, Nat.cast_pow, hq] at hcR
  have hch := sum3_collisions_choose_algebra hq_ge hk hkn le_rfl
    ((farRoots_card h).trans hh) hr
  refine hcR.trans ((mul_le_mul_of_nonneg_left hch (by positivity)).trans ?_)
  rw [mul_left_comm, ← Real.rpow_natCast q (d-k), ← Real.rpow_add hqpos]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
  have hhr : (n:ℝ) ≤ 10000 * (k:ℝ) := by exact_mod_cast hr
  have hhn : (100000000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub hkd, show d = m/2 + 1 by rfl, Nat.cast_add, Nat.cast_one]
  linarith only [hhr, hhn]

omit [CharP F 2] in
set_option maxHeartbeats 4000000 in
lemma far_low_shift (E : F[X]) (hn : 100000000 ≤ n) (hm : 31 * n ≤ 1000 * m)
    {q : ℝ} (hq : (Nat.card F : ℝ) = q) (hq1 : 1 ≤ q) (S : Finset F[X]) :
    ((S.filter fun B => (E+B).degree < ((m/2-m/40000:ℕ) : WithBot ℕ)).card : ℝ) ≤
       ((n : ℝ) + 1) * q ^ ((↑(m / 2 : ℕ) : ℝ) - 1 / 20000000 * n) := by
  let r := m/40000
  let t := m/2-r
  have hrc : n ≤ 20000000 * r := by omega
  have hc : (S.filter fun B => (E+B).degree < (t : WithBot ℕ)).card ≤
      (finite_degree_lt (F := F) t).toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun B => E+B) ?_ ?_
    · intro B hB
      exact (finite_degree_lt (F := F) t).mem_toFinset.mpr (Finset.mem_filter.mp hB).2
    · intro B _ B' _ hBB
      exact add_left_cancel hBB
  rw [← Set.ncard_coe_finset (finite_degree_lt (F := F) t).toFinset,
      Set.Finite.coe_toFinset, ncard_degree_lt] at hc
  have hcR := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_pow, hq, ← Real.rpow_natCast q t] at hcR
  refine hcR.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith : 0 ≤ q) _)
    (show (1:ℝ) ≤ (n:ℝ) + 1 by simp) |>.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
  have hrcR : (n:ℝ) ≤ 20000000 * (r:ℝ) := by exact_mod_cast hrc
  rw [show t = m/2-r from rfl, Nat.cast_sub (by omega)]
  linarith only [hrcR]

end ChowlaAndTwinPrimeOverFqT
end

/- FarBatch -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

variable {F : Type*} [Field F] [Finite F] [CharP F 2] {n m : ℕ}

set_option maxHeartbeats 4000000 in
/-- Sum the good coefficients and both exceptional sets. The first exception
is a coincidence at a finite pole, the second is cancellation at infinity. -/
lemma far_batch_bound {h : F[X]} (A D E : F[X]) (hh : h.natDegree ≤ n)
    (hn : 100000000 ≤ n) (hm : 31 * n ≤ 1000 * m)
    {q : ℝ} (hq : (Nat.card F : ℝ) = q) (hq_ge : (2 : ℝ) ^ 19 ≤ q)
    {S : Finset F[X]} (hS : ∀ B ∈ S, B ∈ Bset' F m)
    {x : ℕ} {w : F[X] → ℝ}
    (htriv : ∀ B ∈ S, w B ≤ q ^ x)
    (hmain : ∀ B ∈ S, farHits h A D B ≤ n / 10000 → E + B ≠ 0 →
      m / 2 - m / 40000 ≤ (E+B).natDegree →
      w B ≤ (1 + q) * ((n : ℝ) + 1) * q ^ ((x:ℝ) - 1 / 20000000 * n)) :
    ∑ B ∈ S, w B ≤ q ^ (m / 2) *
      ((3 + q) * ((n:ℝ) + 1) * q ^ ((x:ℝ) - 1 / 20000000 * n)) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq_ge
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have hS_card : (S.card : ℝ) ≤ q ^ (m / 2) := by
    have hS' : S ⊆ (Bset'_finite (F := F) m).toFinset :=
      fun B hB => (Bset'_finite _).mem_toFinset.mpr (hS B hB)
    have hc := Finset.card_le_card hS'
    rw [← Set.ncard_coe_finset (Bset'_finite (F := F) m).toFinset,
      Set.Finite.coe_toFinset, ncard_Bset'] at hc
    have he : (if Even m then m / 2 else (m - 1)/2) = m / 2 := by
      split_ifs with he
      · rfl
      · rcases Nat.not_even_iff_odd.mp he with ⟨i, hi⟩; omega
    rw [he] at hc
    rw [← hq]; exact_mod_cast hc
  let P (B : F[X]) := n / 10000 < farHits h A D B
  let R (B : F[X]) := (E+B).degree < ((m/2-m/40000 : ℕ) : WithBot ℕ)
  let M := ((n:ℝ) + 1) * q ^ ((↑(m / 2 : ℕ) : ℝ) - 1 / 20000000 * n)
  let Y := (1 + q) * ((n:ℝ) + 1) * q ^ ((x:ℝ) - 1 / 20000000 * n)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hP : ((S.filter P).card : ℝ) ≤ M :=
    far_many_hits (A := A) (D := D) hh hn hm hq hq_ge hS
  have hR : ((S.filter R).card : ℝ) ≤ M :=
    far_low_shift E hn hm hq hq1 S
  calc
    _ ≤ ∑ B ∈ S, (Y + (if P B then q ^ x else 0) + (if R B then q ^ x else 0)) := by
      refine Finset.sum_le_sum fun B hB => ?_
      have htb := htriv B hB
      have hq0 : 0 ≤ q ^ x := by positivity
      split_ifs with hp hr hr
      · linarith only [htb, hY, hq0]
      · linarith only [htb, hY]
      · linarith only [htb, hY]
      · have hge : ((m/2-m/40000:ℕ) : WithBot ℕ) ≤ (E+B).degree := not_lt.mp hr
        have hne : E+B ≠ 0 := by
          intro he
          rw [he, Polynomial.degree_zero] at hge
          exact (WithBot.bot_lt_coe _).not_ge hge
        rw [Polynomial.degree_eq_natDegree hne, Nat.cast_le] at hge
        rw [add_zero, add_zero]
        exact hmain B hB (not_lt.mp hp) hne hge
    _ = S.card * Y + ((S.filter P).card:ℝ) * q ^ x +
        ((S.filter R).card:ℝ) * q ^ x := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp
    _ ≤ q ^ (m / 2) * Y + M * q ^ x + M * q ^ x :=
      by exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hS_card hY)
        (mul_le_mul_of_nonneg_right hP (by positivity))) (mul_le_mul_of_nonneg_right hR (by positivity))
    _ = _ := by
      have hM : M * q ^ x = q ^ (m/2) * (((n:ℝ) + 1) * q ^ ((x:ℝ) - 1 / 20000000 * n)) := by
        unfold M
        rw [← Real.rpow_natCast q x, ← Real.rpow_natCast q (m/2), mul_assoc,
          ← Real.rpow_add hqpos, mul_left_comm (q ^ (↑(m/2:ℕ):ℝ)), ← Real.rpow_add hqpos]
        congr 2; ring
      rw [hM]
      unfold Y
      ring

end ChowlaAndTwinPrimeOverFqT
end

/- FarQuads -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 4000000 in
/-- Input to the far-region assembly, instantiated by the large-prime
exceptional estimate in the final theorem. -/
def FarLargeInput (a : ℕ) : Prop :=
    let F := GaloisField 2 a
    let : Fintype F := Fintype.ofFinite F
    ∃ C_h : ℝ, 0 < C_h ∧
      ∀ (h : F[X]), h ≠ 0 → ∀ (n d_b d_d : ℕ), h.natDegree < n →
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
        (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
          C_h * ((n : ℝ) + 1) ^ 5 * (Fintype.card F : ℝ) ^ ((1 - (1 / 1000000 : ℝ)) * (n : ℝ))

set_option maxHeartbeats 4000000 in
/-- The far-region bound is uniform in the shift after accounting for
the number of its monic divisors. -/
lemma sum3_quads_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    (hlarge : FarLargeInput a) :
    let F := GaloisField 2 a
    let : Fintype F := Fintype.ofFinite F
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    ∃ C_h > (0 : ℝ),
      ∀ (h : F[X]), h ≠ 0 → ∀ n d_b d_d : ℕ,
        h.degree < (n : WithBot ℕ) →
        100000000 ≤ n →
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
          |(∑ q ∈ (sum3Quads_finite (F := F) h n d_b d_d).toFinset,
              (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ))| ≤
            (C_h + 10 * ((monicDivisors h).card : ℝ)) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  have hcardF : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, hcard]
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcardF]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))

  obtain ⟨C_L1, hCL1_pos, hL1⟩ := hlarge
  set C_h : ℝ := C_L1 + q + 12
  refine ⟨C_h, by positivity, fun h hh n d_b d_d hh_deg hn_large hbd hdd hsumR ↦ ?_⟩
  have hn_big : 100000000 ≤ n := hn_large
  have hh_nat : h.natDegree < n := by
    rwa [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith only [hsumR]
    exact_mod_cast this
  have hsum_lt : d_b + d_d < n := by omega
  set m := n - d_b - d_d
  have hm_lo : 31 * n ≤ 1000 * m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  set r_cut := m / 40000
  have hrc_ge4 : 4 ≤ r_cut := by omega
  -- Define the good triple predicate on `(b, d, B)`!
  let isGoodTriple (b d B : F[X]) : Prop :=
    let a₀ := (h * polyInvMod d b) %ₘ d
    let c₀ := (a₀ * b + h) / d
    (powPart d).natDegree < r_cut ∧
    (powPart b).natDegree < r_cut / 4 ∧
    B ≠ 0 ∧ m / 2 - r_cut ≤ B.natDegree ∧
    ((powPart (wronskianSqrt d (a₀ + d * fibreRep' m B 0))).natDegree : ℝ) < (1 / 500 : ℝ) * ((m : ℝ) / 4) ∧
    (powPart (wronskianSqrt b (c₀ + b * fibreRep' m B 0))).natDegree < r_cut
  -- Biject `sum3Quads F h n d_b d_d` onto `((BD_cop).sigma fun _ ↦ (monicOfDegree_finite m).toFinset)`!
  set BD_cop := ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
    (monicOfDegree_finite (F := F) d_d).toFinset).filter (fun bd ↦ IsCoprime bd.1 bd.2)
  set Qfin := (sum3Quads_finite (F := F) h n d_b d_d).toFinset
  let isGoodQ (q : F[X] × F[X] × F[X] × F[X]) : Prop :=
    isGoodTriple q.2.1 q.2.2.2 (oddPart (q.1 /ₘ q.2.2.2))
  -- Split `Qfin` into `Qfin.filter isGoodQ` and `Qfin.filter (¬ isGoodQ)`!
  have hsplit :
      |∑ q ∈ Qfin, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| ≤
      |∑ q ∈ Qfin.filter isGoodQ, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| +
      ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Qfin isGoodQ]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    calc |∑ q ∈ Qfin.filter (fun q ↦ ¬ isGoodQ q), (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)|
        ≤ ∑ q ∈ Qfin.filter (fun q ↦ ¬ isGoodQ q), |(moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Qfin.filter (fun q ↦ ¬ isGoodQ q), (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (abs_moebius_le_one _) (abs_moebius_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      _ = ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) := by simp
  -- 1. Bound the exceptional quadruples `Qfin.filter (¬ isGoodQ)` by `E_Q1 ∪ E_d ∪ E_b ∪ E_Q2 ∪ E_even_B`!
  have hExc_le : ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) ≤
      (C_L1 + 10 * ((monicDivisors h).card : ℝ) + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
    let E_d := {q ∈ sum3Quads F h n d_b d_d | r_cut ≤ (powPart q.2.2.2).natDegree}
    let E_b := {q ∈ sum3Quads F h n d_b d_d | r_cut / 4 ≤ (powPart q.2.1).natDegree}
    let E_Q1 := {q ∈ sum3Quads F h n d_b d_d |
      (1 / 500 : ℝ) * ((m : ℝ) / 4) ≤ ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)}
    let E_Q2 := {q ∈ sum3Quads F h n d_b d_d |
      (powPart q.2.1).natDegree < r_cut / 4 ∧ r_cut ≤ (powPart (wronskianSqrt q.2.1 q.2.2.1)).natDegree}
    let E_even := {q ∈ sum3Quads F h n d_b d_d |
      Even m ∧ (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))}
    have hcov : ((Qfin.filter (fun q ↦ ¬ isGoodQ q) : Finset _) : Set _) ⊆
        E_d ∪ E_b ∪ E_Q1 ∪ E_Q2 ∪ E_even := by
      rintro ⟨a_p, b, c_p, d⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_filter, Qfin, Set.Finite.mem_toFinset] at hmem
      obtain ⟨hqm, hnot⟩ := hmem
      have ⟨ha_m, hb_m, hc_m, hd_m, heq_p, hcop_bd⟩ := hqm
      by_cases hd_bad : r_cut ≤ (powPart d).natDegree
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hqm, hd_bad⟩)))
      have hd_ok : (powPart d).natDegree < r_cut := Nat.lt_of_not_ge hd_bad
      by_cases hb_bad : r_cut / 4 ≤ (powPart b).natDegree
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hqm, hb_bad⟩)))
      have hb_ok : (powPart b).natDegree < r_cut / 4 := Nat.lt_of_not_ge hb_bad
      -- Express `a_p, c_p` via `u = a_p /ₘ d ∈ monicOfDegree F m`!
      set data := mkSum3BDData hh hh_deg hsum_lt hb_m hd_m hcop_bd
      set u := a_p /ₘ d
      have ha_rem : a_p %ₘ d = data.a₀ := by
        have hd_dvd : d ∣ a_p - data.a₀ := by
          have hd_mul : d ∣ (a_p - data.a₀) * b := by
            refine ⟨c_p - data.c₀, ?_⟩; linear_combination heq_p - data.hbase_eq
          exact hcop_bd.symm.dvd_of_dvd_mul_right hd_mul
        have hdeg : (a_p %ₘ d - data.a₀).degree < d.degree := by
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (Polynomial.degree_modByMonic_lt _ hd_m.1) ?_)
          rw [Polynomial.degree_eq_natDegree hd_m.1.ne_zero, hd_m.2]; exact data.ha₀_lt
        have hdvd_r : d ∣ a_p %ₘ d - data.a₀ := by
          have hdiv := Polynomial.modByMonic_add_div a_p d
          have heq : a_p %ₘ d - data.a₀ = (a_p - data.a₀) - d * u := by linear_combination hdiv
          rw [heq]; exact dvd_sub hd_dvd (dvd_mul_right d u)
        exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_r hdeg)
      have ha_eq : a_p = data.a₀ + d * u := by rw [← ha_rem, Polynomial.modByMonic_add_div a_p d]
      have hc_eq : c_p = data.c₀ + b * u := by
        apply mul_right_cancel₀ hd_m.1.ne_zero
        calc c_p * d = a_p * b + h := heq_p.symm
          _ = (data.a₀ * b + h) + d * b * u := by rw [ha_eq]; ring
          _ = data.c₀ * d + d * b * u := by rw [data.hbase_eq]
          _ = (data.c₀ + b * u) * d := by ring
      have hu_mem : u ∈ monicOfDegree F m := by
        refine ⟨?_, by rw [Polynomial.natDegree_divByMonic a_p hd_m.1, ha_m.2, hd_m.2]⟩
        have hrem_lt : data.a₀.degree < a_p.degree := by
          rw [Polynomial.degree_eq_natDegree ha_m.1.ne_zero, ha_m.2]
          exact lt_of_lt_of_le data.ha₀_lt (Nat.cast_le.mpr (by omega))
        have hdu_mon : (d * u).Monic := by
          have h1 : d * u = a_p - data.a₀ := eq_sub_of_add_eq' ha_eq.symm
          rw [h1]; exact ha_m.1.sub_of_left hrem_lt
        have hlc := Polynomial.leadingCoeff_mul d u
        rw [hd_m.1.leadingCoeff, one_mul] at hlc
        exact hlc.symm.trans hdu_mon.leadingCoeff
      set B := oddPart u
      have hB_ok_or_even : (B ≠ 0 ∧ m / 2 - r_cut ≤ B.natDegree) ∨
          (Even m ∧ B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))) := by
        by_cases hB0 : B = 0
        · right
          by_cases he : Even m
          · exact ⟨he, by rw [hB0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _⟩
          · exfalso
            -- For odd `m`, `u.coeff m = 1` so `B.coeff (m / 2) = 1 ≠ 0`!
            have hodd := Nat.not_even_iff_odd.mp he
            rcases hodd with ⟨k, hk⟩
            have h1 : B.coeff k = 1 := by
              rw [show B = oddPart u from rfl, coeff_oddPart, show 2 * k + 1 = m by omega, ← hu_mem.2]
              exact hu_mem.1.leadingCoeff
            rw [hB0, Polynomial.coeff_zero] at h1; exact zero_ne_one h1
        · by_cases hge : m / 2 - r_cut ≤ B.natDegree
          · exact Or.inl ⟨hB0, hge⟩
          · right
            have hlt : B.natDegree < m / 2 - r_cut := Nat.lt_of_not_ge hge
            by_cases he : Even m
            · exact ⟨he, by rw [Polynomial.degree_eq_natDegree hB0]; exact_mod_cast hlt⟩
            · exfalso
              rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩
              have h1 : B.coeff k = 1 := by
                rw [show B = oddPart u from rfl, coeff_oddPart, show 2 * k + 1 = m by omega, ← hu_mem.2]
                exact hu_mem.1.leadingCoeff
              have hle : k ≤ B.natDegree := Polynomial.le_natDegree_of_ne_zero (h1 ▸ one_ne_zero)
              omega
      rcases hB_ok_or_even with ⟨hB_ne, hB_ge⟩ | hEv
      swap
      · exact Or.inr ⟨hqm, hEv⟩
      -- Show `wronskianSqrt d a_p = wronskianSqrt d (data.a₀ + d * fibreRep' m B 0)` and same for `(b, c_p)`!
      have hW1_eq : wronskianSqrt d a_p = wronskianSqrt d (data.a₀ + d * fibreRep' m B 0) := by
        apply poly_sq_injective
        have hd1 : Polynomial.derivative (d ^ 2 * u) = d ^ 2 * Polynomial.derivative u := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        have hd2 : Polynomial.derivative (d ^ 2 * fibreRep' m B 0) = d ^ 2 * Polynomial.derivative (fibreRep' m B 0) := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        rw [wronskianSqrt_sq, wronskianSqrt_sq, wronskian_eq_derivative_mul, wronskian_eq_derivative_mul,
          ha_eq, mul_add, mul_add, map_add, map_add, show d * (d * u) = d ^ 2 * u by ring,
          show d * (d * fibreRep' m B 0) = d ^ 2 * fibreRep' m B 0 by ring, hd1, hd2,
          derivative_eq_oddPart_comp_sq u, derivative_eq_oddPart_comp_sq (fibreRep' m B 0), oddPart_fibreRep']
      have hW2_eq : wronskianSqrt b c_p = wronskianSqrt b (data.c₀ + b * fibreRep' m B 0) := by
        apply poly_sq_injective
        have hb1 : Polynomial.derivative (b ^ 2 * u) = b ^ 2 * Polynomial.derivative u := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        have hb2 : Polynomial.derivative (b ^ 2 * fibreRep' m B 0) = b ^ 2 * Polynomial.derivative (fibreRep' m B 0) := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        rw [wronskianSqrt_sq, wronskianSqrt_sq, wronskian_eq_derivative_mul, wronskian_eq_derivative_mul,
          hc_eq, mul_add, mul_add, map_add, map_add, show b * (b * u) = b ^ 2 * u by ring,
          show b * (b * fibreRep' m B 0) = b ^ 2 * fibreRep' m B 0 by ring, hb1, hb2,
          derivative_eq_oddPart_comp_sq u, derivative_eq_oddPart_comp_sq (fibreRep' m B 0), oddPart_fibreRep']
      by_cases hQ1_bad : (1 / 500 : ℝ) * ((m : ℝ) / 4) ≤ ((powPart (wronskianSqrt d a_p)).natDegree : ℝ)
      · exact Or.inl (Or.inl (Or.inr ⟨hqm, hQ1_bad⟩))
      · have hQ1_ok : ((powPart (wronskianSqrt d (data.a₀ + d * fibreRep' m B 0))).natDegree : ℝ) <
            (1 / 500 : ℝ) * ((m : ℝ) / 4) := by
          rw [← hW1_eq]; exact lt_of_not_ge hQ1_bad
        by_cases hQ2_bad : r_cut ≤ (powPart (wronskianSqrt b c_p)).natDegree
        · exact Or.inl (Or.inr ⟨hqm, hb_ok, hQ2_bad⟩)
        · exfalso
          have hQ2_ok : (powPart (wronskianSqrt b (data.c₀ + b * fibreRep' m B 0))).natDegree < r_cut := by
            rw [← hW2_eq]; exact Nat.lt_of_not_ge hQ2_bad
          exact hnot ⟨hd_ok, hb_ok, hB_ne, hB_ge, by simpa [data.ha₀_def] using hQ1_ok,
            by simpa [data.ha₀_def, data.hc₀_def] using hQ2_ok⟩
    have hfin_u : (E_d ∪ E_b ∪ E_Q1 ∪ E_Q2 ∪ E_even).Finite :=
      (sum3Quads_finite h n d_b d_d).subset (by
        intro x hx
        rcases hx with (((hx | hx) | hx) | hx) | hx <;> exact hx.1)
    have hcard_le : ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) ≤
        (Set.ncard E_d : ℝ) + (Set.ncard E_b : ℝ) + (Set.ncard E_Q1 : ℝ) +
        (Set.ncard E_Q2 : ℝ) + (Set.ncard E_even : ℝ) := by
      have h1 : (Qfin.filter (fun q ↦ ¬ isGoodQ q)).card ≤
          Set.ncard E_d + Set.ncard E_b + Set.ncard E_Q1 + Set.ncard E_Q2 + Set.ncard E_even := by
        rw [← Set.ncard_coe_finset]
        calc Set.ncard ((Qfin.filter (fun q ↦ ¬ isGoodQ q) : Finset _) : Set _)
            ≤ Set.ncard (E_d ∪ E_b ∪ E_Q1 ∪ E_Q2 ∪ E_even) := Set.ncard_le_ncard hcov hfin_u
          _ ≤ Set.ncard (E_d ∪ E_b ∪ E_Q1 ∪ E_Q2) + Set.ncard E_even := Set.ncard_union_le _ _
          _ ≤ Set.ncard (E_d ∪ E_b ∪ E_Q1) + Set.ncard E_Q2 + Set.ncard E_even := by
              have := Set.ncard_union_le (E_d ∪ E_b ∪ E_Q1) E_Q2; omega
          _ ≤ Set.ncard (E_d ∪ E_b) + Set.ncard E_Q1 + Set.ncard E_Q2 + Set.ncard E_even := by
              have := Set.ncard_union_le (E_d ∪ E_b) E_Q1; omega
          _ ≤ Set.ncard E_d + Set.ncard E_b + Set.ncard E_Q1 + Set.ncard E_Q2 + Set.ncard E_even := by
              have := Set.ncard_union_le E_d E_b; omega
      exact_mod_cast h1
    have hq_exp : q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) ≥ 0 := Real.rpow_nonneg hqpos.le _
    have hpoly5 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrc_lo : (1 / 10000000 : ℝ) * (n : ℝ) ≤ ((r_cut / 4 : ℕ) : ℝ) := by
      have : n ≤ 10000000 * (r_cut / 4) := by omega
      have hR : (n : ℝ) ≤ 10000000 * ((r_cut / 4 : ℕ) : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hrc_ge_4 : 4 * ((r_cut / 4 : ℕ) : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast Nat.mul_div_le r_cut 4
    have hEd : (Set.ncard E_d : ℝ) ≤ 4 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_d_ge_le (F := F) (h := h) hq4 hsum_lt.le r_cut
      rw [show (Fintype.card F : ℝ) = q by simp [hcardF, q]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hrc_lo, hrc_ge_4])) (by norm_num))
    have hEb : (Set.ncard E_b : ℝ) ≤ 4 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_b_ge_le (F := F) (h := h) hq4 hsum_lt.le (r_cut / 4)
      rw [show (Fintype.card F : ℝ) = q by simp [hcardF, q]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hrc_lo])) (by norm_num))
    have hEQ1 : (Set.ncard E_Q1 : ℝ) ≤ C_L1 * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := hL1 h hh n d_b d_d hh_nat hbd hdd hsumR
      rw [show (Fintype.card F : ℝ) = q by simp [hcardF, q]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
        (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity))
    have hEQ2 : (Set.ncard E_Q2 : ℝ) ≤ 10 * ((monicDivisors h).card : ℝ) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_Q2_ge_le ha hh (n := n) hbd hsum_lt.le hrc_ge4
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
        (by linarith only [hrc_lo, hrc_ge_4])) (by positivity))
    have hEev : (Set.ncard E_even : ℝ) ≤ q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      by_cases he : Even m
      · have hsub : E_even ⊆ {q ∈ sum3Quads F h n d_b d_d |
            (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))} :=
          fun _ hx ↦ ⟨hx.1, hx.2.2⟩
        have h1 : Set.ncard E_even ≤ (2 ^ a) ^ (n - r_cut) := by
          have h2 := ncard_sum3_even_B_small_le (F := F) (h := h) hsum_lt he (by omega : r_cut ≤ m / 2)
          rw [hcard] at h2
          exact (Set.ncard_le_ncard hsub ((sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1)).trans h2
        have h1R : (Set.ncard E_even : ℝ) ≤ q ^ ((n - r_cut : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; simp only [q]; exact_mod_cast h1
        refine h1R.trans (Real.rpow_le_rpow_of_exponent_le hq1 ?_)
        rw [Nat.cast_sub (by omega : r_cut ≤ n)]; linarith only [hrc_lo, hrc_ge_4]
      · have hemp : E_even = ∅ := by ext x; simp [E_even, he]
        rw [hemp, Set.ncard_empty, Nat.cast_zero]; exact hq_exp
    have hsum_all : (Set.ncard E_d : ℝ) + (Set.ncard E_b : ℝ) + (Set.ncard E_Q1 : ℝ) +
        (Set.ncard E_Q2 : ℝ) + (Set.ncard E_even : ℝ) ≤
        (C_L1 * ((n : ℝ) + 1) ^ 5 + (10 * ((monicDivisors h).card : ℝ) + 9)) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      linarith only [hEd, hEb, hEQ1, hEQ2, hEev]
    calc ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ)
        ≤ (C_L1 * ((n : ℝ) + 1) ^ 5 + (10 * ((monicDivisors h).card : ℝ) + 9)) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
          hcard_le.trans hsum_all
      _ ≤ (C_L1 + 10 * ((monicDivisors h).card : ℝ) + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hq_exp
          have h1 : (10 * ((monicDivisors h).card : ℝ) + 9) * 1 ≤ (10 * ((monicDivisors h).card : ℝ) + 9) * ((n : ℝ) + 1) ^ 5 :=
            mul_le_mul_of_nonneg_left hpoly5 (by positivity)
          linarith only [h1]
  -- 2. Bound the good sum `Qfin.filter isGoodQ` via `(b, d) ∈ BD_cop` and good `B ∈ Bfin` using `sum3_fixed_bd_B_bound`!
  have hGood_le : |∑ q ∈ Qfin.filter isGoodQ, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| ≤
      (3 + q) * ((n : ℝ) + 1) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
    set Bfin := (Bset'_finite (F := F) m).toFinset
    set Afin := (A1set'_finite (F := F) m).toFinset
    set Wfin := (Wset'_finite (F := F) m).toFinset
    have hnest := sum3_quads_filter_eq_nested_sum (F := F) hh hh_deg hsum_lt isGoodTriple
    dsimp only at hnest
    have hsum_eq : (∑ q ∈ Qfin.filter isGoodQ, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)) =
        ∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ isGoodTriple bd.1 bd.2 B),
          ∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
            let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
            let c₀ := (a₀ * bd.1 + h) / bd.2
            let u := fibreRep' m B a₁ + fourPowComp w
            (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ) := by
      convert hnest
    rw [hsum_eq]
    have hBD_card : (BD_cop.card : ℝ) ≤ q ^ (d_b + d_d) := by
      have h1 : BD_cop.card ≤ ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
          (monicOfDegree_finite (F := F) d_d).toFinset).card := Finset.card_filter_le _ _
      have h2 : ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
          (monicOfDegree_finite (F := F) d_d).toFinset).card = (2 ^ a) ^ (d_b + d_d) := by
        rw [Finset.card_product,
          ← Set.ncard_coe_finset (monicOfDegree_finite (F := F) d_b).toFinset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          ← Set.ncard_coe_finset (monicOfDegree_finite (F := F) d_d).toFinset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          hcard, ← pow_add]
      have h1R : (BD_cop.card : ℝ) ≤ (((2 ^ a) ^ (d_b + d_d) : ℕ) : ℝ) := by exact_mod_cast (h1.trans_eq h2)
      simpa only [q, Nat.cast_pow] using h1R
    set K_u := m / 2
    have hKu_sum : d_b + d_d + K_u + ((m + 1) / 4 + (m + 3) / 4) = n := by omega
    have hq_ge : ((2 : ℝ) ^ 19) ≤ q := by
      simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    have hqcard : (Nat.card F : ℝ) = q := by rw [hcard]
    have htriv : ∀ (b d B : F[X]), |∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
          let a₀ := (h * polyInvMod d b) %ₘ d
          let c₀ := (a₀ * b + h) / d
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ)| ≤
            q ^ ((m+1)/4 + (m+3)/4) := by
      intro b d B
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ Afin, ∑ _w ∈ Wfin, (1:ℝ) := by
          refine Finset.sum_le_sum fun a₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_mul]
          exact (mul_le_mul (abs_moebius_le_one _) (abs_moebius_le_one _)
            (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
            ← Set.ncard_coe_finset Afin, ← Set.ncard_coe_finset Wfin, Set.Finite.coe_toFinset,
            Set.Finite.coe_toFinset, ncard_A1set', ncard_Wset', Nat.cast_pow,
            Nat.cast_pow, hqcard, pow_add]
    calc |∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ isGoodTriple bd.1 bd.2 B), _|
        ≤ ∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ isGoodTriple bd.1 bd.2 B),
            |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, _| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun bd _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _bd ∈ BD_cop, q ^ K_u * ((3 + q) * ((n : ℝ) + 1) *
            q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by
          refine Finset.sum_le_sum fun bd hbd_m ↦ ?_
          obtain ⟨hbd_p, hcop_bd⟩ := Finset.mem_filter.mp hbd_m
          have hb_m : bd.1 ∈ monicOfDegree F d_b := (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hbd_p).1
          have hd_m : bd.2 ∈ monicOfDegree F d_d := (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hbd_p).2

          let data := mkSum3BDData hh hh_deg hsum_lt hb_m hd_m hcop_bd
          have hh'_deg : data.h'.natDegree ≤ n :=
            (Polynomial.natDegree_le_of_dvd
              (show data.h' ∣ h from ⟨data.g_ad * data.g_cb, by rw [mul_comm, data.hh_eq]⟩)
              hh).trans hh_nat.le
          refine far_batch_bound data.a₀' data.d' (oddPart (data.c₀' /ₘ data.b')) hh'_deg hn_big hm_lo
            hqcard hq_ge (fun B hB => (Bset'_finite _).mem_toFinset.mp (Finset.mem_filter.mp hB).1)
            (fun B _ => htriv bd.1 bd.2 B) ?_
          intro B hB_f hHits hBc_ne hBc_ge
          obtain ⟨hB_m0, hd_p, hb_p, hB_ne, hB_ge, hQ1_p, hQ2_p⟩ := Finset.mem_filter.mp hB_f
          have hB_m : B ∈ Bset' F m := (Bset'_finite _).mem_toFinset.mp hB_m0
          exact sum3_fixed_bd_B_bound ha hAS hh hh_deg hn_large hbd hdd hsumR hb_m hd_m hcop_bd

            data hHits hBc_ne hBc_ge hB_m hB_ne hB_ge hd_p hb_p hQ1_p hQ2_p
      _ ≤ q ^ (d_b + d_d) * (q ^ K_u * ((3 + q) * ((n : ℝ) + 1) *
            q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hBD_card (by positivity)
      _ = (3 + q) * ((n : ℝ) + 1) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
          rw [← Real.rpow_natCast q (d_b + d_d), ← Real.rpow_natCast q K_u]
          have h1 : q ^ ((d_b + d_d : ℕ) : ℝ) * (q ^ (K_u : ℝ) * ((3 + q) * ((n : ℝ) + 1) *
              q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)))) =
              (3 + q) * ((n : ℝ) + 1) *
                (q ^ ((d_b + d_d : ℕ) : ℝ) * q ^ (K_u : ℝ) *
                  q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by ring
          rw [h1, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          congr 2
          have hsumR' : ((d_b + d_d : ℕ) : ℝ) + (K_u : ℝ) + (((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast hKu_sum
          linarith only [hsumR']
  have hpoly15 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 5 := by
    simpa [pow_one] using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
      (by decide : 1 ≤ 5)
  calc |∑ q ∈ Qfin, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)|
      ≤ (3 + q) * ((n : ℝ) + 1) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) +
        (C_L1 + 10 * ((monicDivisors h).card : ℝ) + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
        hsplit.trans (add_le_add hGood_le hExc_le)
    _ ≤ (3 + q) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) +
        (C_L1 + 10 * ((monicDivisors h).card : ℝ) + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
        by exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly15 (by positivity)) (Real.rpow_nonneg hqpos.le _)) le_rfl

    _ = (C_h + 10 * ((monicDivisors h).card : ℝ)) * ((n : ℝ) + 1) ^ 5 *
        q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by unfold C_h; ring

end ChowlaAndTwinPrimeOverFqT
end

/- FarRegion -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 4000000 in
/-- **Region 4C bound on `rawQuadSum`** (obtained by summing `sum3_quads_bound` over `g ∈ monicDivisors h`). -/
lemma rawQuadSum_region4C_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    (hlarge : FarLargeInput a) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    ∃ C_4C > (0 : ℝ),
      ∀ (h : F[X]), h ≠ 0 → ∀ n d_b d_d : ℕ,
        h.degree < (n : WithBot ℕ) →
        200000000 ≤ n →
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
          |(rawQuadSum F h n d_b d_d : ℝ)| ≤
            C_4C * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))

  obtain ⟨C₃, hC₃, hquads⟩ := sum3_quads_bound ha hAS hlarge
  let ε : ℝ := 1 / 200000000
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨T, hT, hdiv⟩ := monicDivisors_bound F hε
  have hqEq : (Nat.card F : ℝ) = q := by rw [GaloisField.card 2 a (by omega)]
  rw [hqEq] at hdiv
  refine ⟨T * (C₃ + 10 * T), by positivity, fun h hh n d_b d_d hh_deg hn_large hbd hdd hsumR ↦ ?_⟩
  have hτ := hdiv n h hh (by
    rw [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
    exact hh_deg.le)
  let E := q ^ (ε * (n:ℝ))
  have hE : 1 ≤ E := Real.one_le_rpow hq1 (by positivity)
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith only [hsumR]
    exact_mod_cast this
  have hsum_lt : d_b + d_d < n := by omega
  rw [rawQuadSum_eq_sum_gcd_bd hh hbd hsum_lt]
  push_cast
  calc |∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b),
          ∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
            (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)|
      ≤ ∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b),
          |∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
            (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _

    _ ≤ ∑ _g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b),
          (C₃ + 10 * T) * E * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
          refine Finset.sum_le_sum fun g hg_f ↦ ?_
          obtain ⟨hg_m, hg_le⟩ := Finset.mem_filter.mp hg_f
          obtain ⟨hg_mon, hg_dvd⟩ := (mem_monicDivisors hh).mp hg_m
          have hdg_le_h : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd hh
          have hhg_ne : h / g ≠ 0 := fun h0 ↦ hh (by
            have := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd
            rw [h0, mul_zero] at this; exact this.symm)
          have hhg_deg : (h / g).natDegree = h.natDegree - g.natDegree :=
            natDegree_div_of_dvd hh hg_mon.ne_zero hg_dvd
          have hh_nat : h.natDegree < n := by rwa [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
          have hdeg' : (h / g).degree < ((n - g.natDegree : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hhg_ne, hhg_deg, Nat.cast_lt]; omega
          have hn'_large : 100000000 ≤ n - g.natDegree := by omega
          have hdd' : ((d_d - g.natDegree : ℕ) : ℝ) ≤ (55 / 100 : ℝ) * ((n - g.natDegree : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have hdg0 : (0 : ℝ) ≤ (g.natDegree : ℝ) := Nat.cast_nonneg _
            linarith only [hdd, hdg0]
          have hsum' : ((d_b - g.natDegree : ℕ) : ℝ) + ((d_d - g.natDegree : ℕ) : ℝ) ≤
              (969 / 1000 : ℝ) * ((n - g.natDegree : ℕ) : ℝ) := by
            rw [Nat.cast_sub hg_le, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have hdg0 : (0 : ℝ) ≤ (g.natDegree : ℝ) := Nat.cast_nonneg _
            linarith only [hsumR, hdg0]
          have hbd_g := hquads (h/g) hhg_ne (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)
            hdeg' hn'_large (by omega) hdd' hsum'
          have hn'_le : ((n - g.natDegree : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n g.natDegree
          have hpoly_le : (((n - g.natDegree : ℕ) : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 1) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hn'_le]) 5
          have hq_le : q ^ ((1 - 1 / 20000000 : ℝ) * ((n - g.natDegree : ℕ) : ℝ)) ≤
              q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hn'_le])

          have hc : C₃ + 10 * ((monicDivisors (h / g)).card : ℝ) ≤ (C₃ + 10 * T) * E := by
            have hτg : ((monicDivisors (h/g)).card : ℝ) ≤ T * E :=
              hdiv n (h/g) hhg_ne (by omega)
            have hC₃E : C₃ ≤ C₃ * E := le_mul_of_one_le_right hC₃.le hE
            linarith only [hτg,hC₃E]
          exact hbd_g.trans (mul_le_mul (mul_le_mul hc hpoly_le (by positivity) (by positivity))
            hq_le (Real.rpow_nonneg hqpos.le _) (by positivity))
    _ ≤ T * E * ((C₃ + 10 * T) * E * ((n : ℝ) + 1) ^ 5 *
          q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hτ)
          (by positivity)
    _ = _ := by
      have he : E * E * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) =
          q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) := by
        unfold E ε
        rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        congr 1; ring
      rw [← he]
      ring

end ChowlaAndTwinPrimeOverFqT
end

/- FarAssembly -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial


lemma far_small_bound (F : Type*) [Field F] [Finite F] (N₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n < N₀ → ∀ h : F[X], h.degree < (n : WithBot ℕ) →
        |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤ C := by
  let small (k : ℕ) := ∑ u ∈ (finite_degree_lt (F := F) k).toFinset,
    |(region4BTerm (F := F) (9 * k / 20) k u : ℝ)|
  have hsmall (k : ℕ) : 0 ≤ small k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C_small := (∑ k ∈ Finset.range N₀, small k) + 1
  have hCsmall_pos : 0 < C_small :=
    by exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ hsmall k) zero_lt_one
  refine ⟨C_small, hCsmall_pos, fun n hn_lt h hh_deg => ?_⟩
  have h0 : |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤ small n :=
    Finset.single_le_sum (f := fun u ↦ |(region4BTerm (F := F) (9 * n / 20) n u : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) ((finite_degree_lt (F := F) n).mem_toFinset.mpr hh_deg)
  have h1 := Finset.single_le_sum (f := small) (fun k _ ↦ hsmall k) (Finset.mem_range.mpr hn_lt)
  exact (h0.trans h1).trans (le_add_of_nonneg_right zero_le_one)

set_option maxHeartbeats 4000000 in
/-- **Uniform Region-4B saving for `region4BTerm (9 * n / 20) n h`** with `δ_4B = 1 / 50000000`:
combines `sum2_rawQuads_bound` (Region 4B) and `rawQuadSum_region4C_bound` (Region 4C) via
char-2 symmetry `rawQuadSum_symm`, absorbing all polynomial prefactors via `exists_poly_pow_exp_bound`. -/
theorem region4BTerm_bound_of_vandermonde_bound {a : ℕ} (ha : 19 ≤ a)
    (hAS : VandermondeASBound a) :

    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ h : (GaloisField 2 a)[X], h ≠ 0 → h.natDegree < n →
        |(region4BTerm (F := GaloisField 2 a) (9 * n / 20) n h : ℝ)| ≤
          C * ((2 ^ a : ℕ) : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  let F := GaloisField 2 a
  set q : ℝ := ((2 : ℕ) ^ a : ℝ)
  have hq_eq : ((2 ^ a : ℕ) : ℝ) = q := by simp only [q, Nat.cast_pow, Nat.cast_ofNat]
  have hq_gt1 : (1 : ℝ) < q := by
    have : 2 ^ 19 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    have hR : ((2 ^ 19 : ℕ) : ℝ) ≤ q := by simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr this
    linarith [show (1 : ℝ) < ((2 ^ 19 : ℕ) : ℝ) by norm_num]
  have hqpos : (0 : ℝ) < q := by linarith only [hq_gt1]
  have hq1 : (1 : ℝ) ≤ q := hq_gt1.le

  have hlarge : FarLargeInput a := by
    let : Fintype F := Fintype.ofFinite F
    have ha0 : a ≠ 0 := by omega
    have hcard : Fintype.card F = 2 ^ a := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a ha0]
    exact sum3_large_prime_exceptional_uniform hcard ha
      (asVandermondeBoundMax2_of_vandermondeASBound ha0 hAS)
  obtain ⟨C_4C, hC4C_pos, h4C⟩ := rawQuadSum_region4C_bound ha hAS hlarge
  obtain ⟨B, hB, hnear⟩ := sum2_rawQuads_bound ha hAS
  set N₀ : ℕ := 200000000
  set C_pair : ℝ := max B C_4C
  have hCpair_pos : 0 < C_pair := lt_of_lt_of_le hC4C_pos (le_max_right _ _)
  obtain ⟨K_poly, hKpoly_pos, hKpoly⟩ :=
    exists_poly_pow_exp_bound hq_gt1 (by norm_num : (0 : ℝ) < 1 / 50000000) 9

  obtain ⟨C_small, hCsmall_pos, hsmall⟩ := far_small_bound F N₀
  set C_4B : ℝ := max (C_pair * K_poly) C_small
  refine ⟨1 / 50000000, C_4B, by norm_num, lt_of_lt_of_le hCsmall_pos (le_max_right _ _),
    fun n _hn h hh hhd ↦ ?_⟩
  have hh_deg : h.degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hh, Nat.cast_lt]; exact hhd
  rw [hq_eq]
  by_cases hn_lt : n < N₀
  · have hle_sum : |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤ C_small := by
      exact hsmall n hn_lt h hh_deg
    have hq_ge1 : (1 : ℝ) ≤ q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ)) := by
      conv_lhs => rw [← Real.rpow_zero q]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by positivity)
    calc |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)|
        ≤ C_small := hle_sum
      _ ≤ C_4B := le_max_right _ _
      _ = C_4B * 1 := (mul_one _).symm
      _ ≤ C_4B * q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_ge1 (lt_of_lt_of_le hCsmall_pos (le_max_right _ _)).le
  · have hn_ge : N₀ ≤ n := Nat.le_of_not_lt hn_lt
    have hL_lt : 9 * n / 20 < n := by omega
    rw [region4BTerm_eq_sum_rawQuads hL_lt hh_deg]
    push_cast
    -- Bound every `(d_b, d_d)` pair in `range (n - 9*n/20) × range (n - 9*n/20)` with `d_b + d_d < n`!
    have hpair_bd : ∀ d_b d_d : ℕ, d_b < n - 9 * n / 20 → d_d < n - 9 * n / 20 → d_b + d_d < n →
        |(rawQuadSum F h n d_b d_d : ℝ)| ≤
          C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) := by
      intro d_b d_d hdb_lt hdd_lt hsum_lt
      have hsub_le55 : ∀ d : ℕ, d < n - 9 * n / 20 → (d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) := fun d hd ↦ by
        have h1 : 20 * d ≤ 11 * n := by omega
        have h1R : 20 * (d : ℝ) ≤ 11 * (n : ℝ) := by exact_mod_cast h1
        linarith only [h1R]
      have hsum2_wrap : ∀ x y : ℕ, y ≤ x → x < n - 9 * n / 20 →
          (969 / 1000 : ℝ) * (n : ℝ) < (x : ℝ) + (y : ℝ) → x + y < n →
          |(rawQuadSum F h n x y : ℝ)| ≤
            C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) := by
        intro x y hyx hx_lt hgt hlt

        have h1 := hnear hh hh_deg (by omega) hyx hx_lt hgt hlt
        rw [hq_eq] at h1
        have hpoly : (1:ℝ) ≤ ((n:ℝ)+1)^5 := one_le_pow₀ (by simp)
        have hcoeff : B ≤ C_pair * ((n:ℝ)+1)^5 :=
          (le_max_left _ _).trans (le_mul_of_one_le_right hCpair_pos.le hpoly)
        have hexp_le : q ^ ((1 - 1 / 40000 : ℝ) * (n : ℝ)) ≤ q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact h1.trans (mul_le_mul hcoeff hexp_le (Real.rpow_nonneg hqpos.le _) (by positivity))
      have hsum3_wrap : ∀ x y : ℕ, x ≤ y → y < n - 9 * n / 20 →
          (x : ℝ) + (y : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
          |(rawQuadSum F h n x y : ℝ)| ≤
            C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) := by
        intro x y hxy hy_lt hle
        have h1 := h4C h hh n x y hh_deg hn_ge hxy (hsub_le55 y hy_lt) hle
        rw [hq_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.rpow_nonneg hqpos.le _))
      by_cases hle_bd : d_d ≤ d_b
      · by_cases hgt : (969 / 1000 : ℝ) * (n : ℝ) < (d_b : ℝ) + (d_d : ℝ)
        · exact hsum2_wrap d_b d_d hle_bd hdb_lt hgt hsum_lt
        · rw [rawQuadSum_symm]
          exact hsum3_wrap d_d d_b hle_bd hdb_lt (by linarith [not_lt.mp hgt])
      · have hbd' : d_b ≤ d_d := le_of_not_ge hle_bd
        by_cases hgt : (969 / 1000 : ℝ) * (n : ℝ) < (d_b : ℝ) + (d_d : ℝ)
        · rw [rawQuadSum_symm]
          exact hsum2_wrap d_d d_b hbd' hdd_lt (by linarith only [hgt]) (by omega)
        · exact hsum3_wrap d_b d_d hbd' hdd_lt (not_lt.mp hgt)
    have hsum_bd :
        |∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20),
          if d_b + d_d < n then (d_b : ℝ) * (d_d : ℝ) * (rawQuadSum F h n d_b d_d : ℝ) else 0| ≤
        C_pair * ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) := by
      have hcard_r : ((Finset.range (n - 9 * n / 20)).card : ℝ) ≤ (n : ℝ) + 1 := by
        rw [Finset.card_range]; exact_mod_cast (by omega : n - 9 * n / 20 ≤ n + 1)
      calc |∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20), _|
          ≤ ∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20),
              |if d_b + d_d < n then (d_b : ℝ) * (d_d : ℝ) * (rawQuadSum F h n d_b d_d : ℝ) else 0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _d_b ∈ Finset.range (n - 9 * n / 20), ∑ _d_d ∈ Finset.range (n - 9 * n / 20),
              ((n : ℝ) + 1) ^ 2 * (C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ))) := by
            refine Finset.sum_le_sum fun d_b hdb ↦ Finset.sum_le_sum fun d_d hdd ↦ ?_
            have hdb_lt := Finset.mem_range.mp hdb
            have hdd_lt := Finset.mem_range.mp hdd
            split_ifs with hsum_lt
            · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d_b), abs_of_nonneg (Nat.cast_nonneg d_d)]
              have hdbR : (d_b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : d_b ≤ n + 1)
              have hddR : (d_d : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : d_d ≤ n + 1)
              have hprod : (d_b : ℝ) * (d_d : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
                rw [sq]; exact mul_le_mul hdbR hddR (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul hprod (hpair_bd d_b d_d hdb_lt hdd_lt hsum_lt) (abs_nonneg _) (by positivity)
            · rw [abs_zero]
              exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _))
        _ = ((Finset.range (n - 9 * n / 20)).card : ℝ) *
            (((Finset.range (n - 9 * n / 20)).card : ℝ) *
              (((n : ℝ) + 1) ^ 2 * (C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ))))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) *
              (((n : ℝ) + 1) ^ 2 * (C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ))))) := by
            exact mul_le_mul hcard_r (mul_le_mul_of_nonneg_right hcard_r (by positivity)) (by positivity) (by positivity)
        _ = C_pair * ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) := by ring
    have habs_poly : ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ)) ≤
        K_poly * q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ)) := by
      have h1 := hKpoly n
      calc ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ))
          = (((n : ℝ) + 1) ^ 9 * q ^ (-(1 / 50000000 : ℝ) * (n : ℝ))) *
              q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hqpos]; congr 2; ring
        _ ≤ K_poly * q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hqpos.le _)
    calc |∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20), _|
        ≤ C_pair * (((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 25000000 : ℝ) * (n : ℝ))) := by
          simpa [mul_assoc] using hsum_bd
      _ ≤ C_pair * (K_poly * q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left habs_poly hCpair_pos.le
      _ = (C_pair * K_poly) * q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ C_4B * q ^ ((1 - 1 / 50000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hqpos.le _)

end ChowlaAndTwinPrimeOverFqT
end
