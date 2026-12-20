import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarSub
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarParts

/- FarGood -/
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
/-- Pure real-algebra step combining the `q ^ k_fr` coset count with the per-coset
`betaTwo (1294 / 10)` bound in Sum 3 (`sum3_rate_of_le_slack`). -/
lemma sum3_coset_rate_algebra {q : ℝ} (hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    {n D_u D' k_fr : ℕ} (hsum_D : k_fr + D' = D_u) (hD'_le_n : (D' : ℝ) ≤ (n : ℝ))
    (hD'_lo : (77313 / 10000000 : ℝ) * (n : ℝ) ≤ (D' : ℝ)) :
    q ^ k_fr * (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2)) ≤
      q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hrate := sum3_rate_of_le_slack hq_ge (by norm_num : (1 : ℝ) < 1294 / 10) le_rfl
  calc q ^ k_fr * (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2))
      = q ^ (1 / 2 : ℝ) * ((D' : ℝ) + 1) * (betaTwo (1294 / 10) * q ^ (-(1 / 2 : ℝ))) ^ D' * q ^ (D_u : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast q k_fr,
            ← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))) D', ← Real.rpow_mul hqpos.le]
          have h1 : q ^ (k_fr : ℝ) *
              (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2)) =
              ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' *
                (q ^ (k_fr : ℝ) * q ^ (((D' : ℝ) + 1) / 2)) := by ring
          have h2 : q ^ (1 / 2 : ℝ) * ((D' : ℝ) + 1) * ((betaTwo (1294 / 10)) ^ D' *
              q ^ (-(1 / 2 : ℝ) * (D' : ℝ))) * q ^ (D_u : ℝ) =
              ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' *
                (q ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ) * (D' : ℝ)) * q ^ (D_u : ℝ)) := by ring
          rw [h1, h2, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          congr 2
          have hsumR : (k_fr : ℝ) + (D' : ℝ) = (D_u : ℝ) := by exact_mod_cast hsum_D
          linarith only [hsumR]
    _ ≤ q * ((n : ℝ) + 1) * (q ^ (-(1 / 1000 : ℝ))) ^ D' * q ^ (D_u : ℝ) := by
          have hqhalf : q ^ (1 / 2 : ℝ) ≤ q := by
            conv_rhs => rw [← Real.rpow_one q]
            exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
          have hpow_r : (betaTwo (1294 / 10) * q ^ (-(1 / 2 : ℝ))) ^ D' ≤ (q ^ (-(1 / 1000 : ℝ))) ^ D' :=
            pow_le_pow_left₀ (mul_nonneg (betaTwo_pos (by norm_num)).le (Real.rpow_nonneg hqpos.le _)) hrate D'
          have hA : q ^ (1 / 2 : ℝ) * ((D' : ℝ) + 1) ≤ q * ((n : ℝ) + 1) :=
            mul_le_mul hqhalf (by linarith only [hD'_le_n]) (by positivity) hqpos.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hA hpow_r (pow_nonneg (mul_nonneg (betaTwo_pos (by norm_num)).le
              (Real.rpow_nonneg hqpos.le _)) _) (by positivity))
            (Real.rpow_nonneg hqpos.le _)
    _ = q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (D' : ℝ) / 1000) := by
          rw [mul_assoc, ← Real.rpow_natCast (q ^ (-(1 / 1000 : ℝ))) D', ← Real.rpow_mul hqpos.le,
            ← Real.rpow_add hqpos]; congr 2; ring
    _ ≤ q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hD'_lo]))
            (by positivity)

set_option maxHeartbeats 4000000 in
/-- **Per-good-`a₁` Sum 3 coset-summed cancellation bound**: partitions `Wset' F m` into `Q_fr`-cosets,
applies `sum3_single_coset_bound` on every coset, and combines via `sum3_coset_rate_algebra`. -/
lemma sum3_goodA1_inner_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    {n m h_deg e_inf D' : ℕ} (hm : 1 ≤ m)
    {r_a r_c d' b' g_ad g_cb h' : (GaloisField 2 a)[X]}
    (hra_mon : r_a.Monic) (hra_deg : r_a.natDegree = d'.natDegree + m)
    (hrc_mon : r_c.Monic) (hrc_deg : r_c.natDegree = b'.natDegree + m)
    (hd'_mon : d'.Monic) (hb'_mon : b'.Monic)
    (hcop_ad : IsCoprime r_a d') (hcop_cb : IsCoprime r_c b')
    (hgad_mon : g_ad.Monic) (hgad_sqf : Squarefree g_ad)
    (hgcb_mon : g_cb.Monic) (hgcb_sqf : Squarefree g_cb)
    (hcross : r_a * b' + r_c * d' = h')
    (hQu_a_ne : evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a) ≠ 0)
    (hQu_c_ne : evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c) ≠ 0)
    (heinf_a : (if Even (r_a.natDegree - d'.natDegree) then
        (r_a.natDegree + d'.natDegree) / 2 - 1 -
          (evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)).natDegree + 1
        else 0) ≤ e_inf)
    (heinf_c : (if Even (r_c.natDegree - b'.natDegree) then
        (r_c.natDegree + b'.natDegree) / 2 - 1 -
          (evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)).natDegree + 1
        else 0) ≤ e_inf)
    (hD'_pos : 1 ≤ D') (hD'_le_n : (D' : ℝ) ≤ (n : ℝ))
    (hD'_lo : (77313 / 10000000 : ℝ) * (n : ℝ) ≤ (D' : ℝ))
    (hhR_n : 10000 * (h_deg : ℝ) ≤ (n : ℝ))
    (hsum_D :
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)) (evenPart ((powPart d') ^ 2)))
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      (Q_bad_a * Q_bad_c).natDegree + e_inf + D' = (m + 3) / 4)
    (hKmax_le :
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
      let Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
      let Q_good_a := Q_sqf_a / normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
      let Q_good_c := Q_sqf_c / normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
      Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ≤ n + h_deg)
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
      let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
      let Q_good_a := Q_sqf_a / g_a
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      let Q_fr := Q_bad_a * Q_bad_c
      let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
      D' - 1 ≤ (rootsGa_free.filter fun β ↦
        h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 r_a d').eval₂ ι (sqrtL β) ≠ 0).card) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    |∑ w ∈ (Wset'_finite (F := F) m).toFinset,
        if IsCoprime (r_a + d' * fourPowComp w) g_ad ∧ IsCoprime (r_c + b' * fourPowComp w) g_cb then
          (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ)
        else 0| ≤
      q * ((n : ℝ) + 1) * q ^ ((((m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q := by
    simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  set Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
  set Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
  set Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
  set Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
  set g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
  set g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
  set Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
  set Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
  set Q_fr := Q_bad_a * Q_bad_c
  have hQfr_mon : Q_fr.Monic :=
    (isCoprime_Q_good_M_props hd'_mon hcop_ad hQu_a_ne).2.2.1.mul
      (isCoprime_Q_good_M_props hb'_mon hcop_cb hQu_c_ne).2.2.1
  let wterm (w : F[X]) : ℝ :=
    if IsCoprime (r_a + d' * fourPowComp w) g_ad ∧ IsCoprime (r_c + b' * fourPowComp w) g_cb then
      (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ)
    else 0
  have hsum_D' : Q_fr.natDegree + e_inf + D' = (m + 3) / 4 := hsum_D
  have hW_eq : (Wset'_finite (F := F) m).toFinset = (finite_degree_lt (F := F) ((m + 3) / 4)).toFinset := by
    ext w; simp [Wset']
  rw [hW_eq]
  change |∑ w ∈ (finite_degree_lt (F := F) ((m + 3) / 4)).toFinset, wterm w| ≤ _
  rw [sum_degree_lt_eq_coset_sum' hQfr_mon hsum_D' wterm]
  set Cosets := (finite_degree_lt (F := F) Q_fr.natDegree).toFinset ×ˢ
    (finite_degree_lt (F := F) e_inf).toFinset
  have hCos_card : (Cosets.card : ℝ) = q ^ (Q_fr.natDegree + e_inf) := by
    have h1 : Cosets.card = (2 ^ a) ^ (Q_fr.natDegree + e_inf) := by
      rw [Finset.card_product,
        ← Set.ncard_coe_finset (finite_degree_lt (F := F) Q_fr.natDegree).toFinset, Set.Finite.coe_toFinset, ncard_degree_lt,
        ← Set.ncard_coe_finset (finite_degree_lt (F := F) e_inf).toFinset, Set.Finite.coe_toFinset, ncard_degree_lt,
        hcard, ← pow_add]
    rw [h1]; simp only [q, Nat.cast_pow]
  have hperCos : ∀ p ∈ Cosets,
      |∑ v ∈ (finite_degree_lt (F := F) D').toFinset, wterm (cosetBase' Q_fr D' p + Q_fr * v)| ≤
      ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hw0 : (cosetBase' Q_fr D' p).degree < (((m + 3) / 4 : ℕ) : WithBot ℕ) :=
      degree_cosetBase'_lt hQfr_mon hsum_D'
        ((finite_degree_lt (F := F) _).mem_toFinset.mp hp1)
        ((finite_degree_lt (F := F) _).mem_toFinset.mp hp2)
    obtain ⟨K, hK_le, hcos⟩ := sum3_single_coset_bound ha0 hAS hm hra_mon hra_deg
      hrc_mon hrc_deg hd'_mon hb'_mon hcop_ad hcop_cb
      hgad_mon hgad_sqf hgcb_mon hgcb_sqf hcross hQu_a_ne hQu_c_ne
      heinf_a heinf_c hD'_pos hw0 hsum_D ha₁_good
    have hKD_le : (K : ℝ) / (D' : ℝ) ≤ 1294 / 10 := by
      rw [div_le_iff₀ (by exact_mod_cast hD'_pos)]
      have hKR : (K : ℝ) ≤ (n : ℝ) + (h_deg : ℝ) := by exact_mod_cast (hK_le.trans hKmax_le)
      linarith only [hKR, hhR_n, hD'_lo]
    have hbinom := sum_two_pow_mul_choose_le_betaTwo_of_le hD'_pos (by norm_num : (2 : ℝ) ≤ 1294 / 10) hKD_le
    exact hcos.trans (mul_le_mul_of_nonneg_right hbinom (Real.rpow_nonneg hqpos.le _))
  calc |∑ p ∈ Cosets, ∑ v ∈ (finite_degree_lt (F := F) D').toFinset, wterm (cosetBase' Q_fr D' p + Q_fr * v)|
      ≤ ∑ p ∈ Cosets, |∑ v ∈ (finite_degree_lt (F := F) D').toFinset, wterm (cosetBase' Q_fr D' p + Q_fr * v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ Cosets, ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2) :=
        Finset.sum_le_sum hperCos
    _ = q ^ (Q_fr.natDegree + e_inf) * (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hCos_card]
    _ ≤ q * ((n : ℝ) + 1) * q ^ ((((m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
        sum3_coset_rate_algebra hq_ge hsum_D' hD'_le_n hD'_lo

end ChowlaAndTwinPrimeOverFqT
end

/- FarFixed -/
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
/-- **Per-`(b, d, B)` Sum 3 main-term cancellation bound** on any non-exceptional triple `(b, d, B)`:
combines `sum3_single_coset_bound` (`α = 1294 / 10` via `sum3_rate_of_le_slack`) and
`sum3_badA1_ncard_le` (`betaTwo 135 < 2 ^ 10 ≤ q ^ (10 / 19)`). -/
lemma sum3_fixed_bd_B_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    {h b d B : (GaloisField 2 a)[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (_hh_deg : h.degree < (n : WithBot ℕ))
    (hn_large : 100000000 ≤ n)
    (_hbd : d_b ≤ d_d) (_hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ))
    (hb : b ∈ monicOfDegree (GaloisField 2 a) d_b)
    (hd : d ∈ monicOfDegree (GaloisField 2 a) d_d)
    (_hcop : IsCoprime b d)

    (data : Sum3BDData h b d n d_b d_d)
    (hHits : farHits data.h' data.a₀' data.d' B ≤ n / 10000)
    (hBc_ne : oddPart (data.c₀' /ₘ data.b') + B ≠ 0)
    (hBc_ge : (n - d_b - d_d) / 2 - (n - d_b - d_d) / 40000 ≤
        (oddPart (data.c₀' /ₘ data.b') + B).natDegree)
    (hB_mem : B ∈ Bset' (GaloisField 2 a) (n - d_b - d_d))
    (hB_ne : B ≠ 0)
    (hB_ge : (n - d_b - d_d) / 2 - (n - d_b - d_d) / 40000 ≤ B.natDegree)
    (hd_pow : (powPart d).natDegree < (n - d_b - d_d) / 40000)
    (hb_pow : (powPart b).natDegree < ((n - d_b - d_d) / 40000) / 4)
    (hQ1_pow :
      let a₀ := (h * polyInvMod d b) %ₘ d
      ((powPart (wronskianSqrt d (a₀ + d * fibreRep' (n - d_b - d_d) B 0))).natDegree : ℝ) <
        (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4))
    (hQ2_pow :
      let a₀ := (h * polyInvMod d b) %ₘ d
      let c₀ := (a₀ * b + h) / d
      (powPart (wronskianSqrt b (c₀ + b * fibreRep' (n - d_b - d_d) B 0))).natDegree <
        (n - d_b - d_d) / 40000) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    let m := n - d_b - d_d
    let a₀ := (h * polyInvMod d b) %ₘ d
    let c₀ := (a₀ * b + h) / d
    |(∑ a₁ ∈ (A1set'_finite (F := F) m).toFinset,
        ∑ w ∈ (Wset'_finite (F := F) m).toFinset,
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ))| ≤
      (1 + q) * ((n : ℝ) + 1) *
        q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q := by
    simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hn_big : 100000000 ≤ n := hn_large
  set T := n / 10000
  have hn_h : 10000 * T ≤ n := by omega
  have hhR_n : 10000 * (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_h
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith only [hsumR]
    exact_mod_cast this
  set m := n - d_b - d_d
  have hm_lo : 31 * n ≤ 1000 * m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  set r_cut := m / 40000
  set D_v := (m + 1) / 4
  set D_u := (m + 3) / 4
  obtain ⟨a₀, c₀, g_ad, g_cb, a₀', d', c₀', b', h',
    ha₀_def, hc₀_def, _ha₀_lt, _hbase_eq, _hc₀_lt, hgad_mon, hgcb_mon, _hgg_dvd_h,
    ha₀_eq, hd_eq, hc₀_eq, hb_eq, hh_eq, hd'_mon, hb'_mon, hcop_a'd', hcop_c'b',
    heq', ha₀'_lt, hc₀'_lt_m, _hc₀'_deg_bound⟩ :=
    data
  dsimp only at hHits hBc_ne hBc_ge
  set Bc := oddPart (c₀' /ₘ b') + B
  have hBc_mem : Bc ∈ Bset' (GaloisField 2 a) m := far_shift_mem hm_ge1 hb'_mon hB_mem hc₀'_lt_m
  have ha₀_eq_def : (h * polyInvMod d b) %ₘ d = a₀ := ha₀_def.symm
  have hc₀_eq_def : (a₀ * b + h) / d = c₀ := hc₀_def.symm
  rw [ha₀_eq_def, hc₀_eq_def]
  have hh'_ne : h' ≠ 0 := fun h0 ↦ hh (by rw [← hh_eq, h0, mul_zero])
  -- If either `g_ad` or `g_cb` is not squarefree, every term vanishes!
  by_cases hgg_sqf : Squarefree g_ad ∧ Squarefree g_cb
  swap
  · have hsum0 : (∑ a₁ ∈ (A1set'_finite (F := F) m).toFinset,
        ∑ w ∈ (Wset'_finite (F := F) m).toFinset,
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      dsimp only
      have ha_fac : a₀ + d * (fibreRep' m B a₁ + fourPowComp w) = g_ad * (a₀' + d' * (fibreRep' m B a₁ + fourPowComp w)) := by
        rw [← ha₀_eq, ← hd_eq]; ring
      have hc_fac : c₀ + b * (fibreRep' m B a₁ + fourPowComp w) = g_cb * (c₀' + b' * (fibreRep' m B a₁ + fourPowComp w)) := by
        rw [← hc₀_eq, ← hb_eq]; ring
      by_cases h1 : Squarefree g_ad
      · have h2 : ¬ Squarefree g_cb := fun h2 ↦ hgg_sqf ⟨h1, h2⟩
        have hnc : ¬ Squarefree (c₀ + b * (fibreRep' m B a₁ + fourPowComp w)) := fun hsc ↦
          h2 (hsc.squarefree_of_dvd ⟨c₀' + b' * (fibreRep' m B a₁ + fourPowComp w), hc_fac⟩)
        rw [moebius_of_not_squarefree hnc]; simp
      · have hna : ¬ Squarefree (a₀ + d * (fibreRep' m B a₁ + fourPowComp w)) := fun hsa ↦
          h1 (hsa.squarefree_of_dvd ⟨a₀' + d' * (fibreRep' m B a₁ + fourPowComp w), ha_fac⟩)
        rw [moebius_of_not_squarefree hna]; simp
    rw [hsum0, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg hqpos.le _)
  obtain ⟨hgad_sqf, hgcb_sqf⟩ := hgg_sqf
  -- Rewrite `(moebius (a₀ + d * u)) * (moebius (c₀ + b * u))` by pulling out `±1 = moebius g_ad * moebius g_cb`!
  have hmoeb_pull : ∀ u : F[X],
      (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ) =
      ((moebius g_ad * moebius g_cb : ℤ) : ℝ) *
        (if IsCoprime (a₀' + d' * u) g_ad ∧ IsCoprime (c₀' + b' * u) g_cb then
          (moebius (a₀' + d' * u) : ℝ) * (moebius (c₀' + b' * u) : ℝ)
        else 0) := fun u ↦ by
    have ha_fac : a₀ + d * u = g_ad * (a₀' + d' * u) := by rw [← ha₀_eq, ← hd_eq]; ring
    have hc_fac : c₀ + b * u = g_cb * (c₀' + b' * u) := by rw [← hc₀_eq, ← hb_eq]; ring
    rw [ha_fac, hc_fac]
    split_ifs with hcop_gg
    · rw [hcop_gg.1.symm.isRelPrime.moebius_mul, hcop_gg.2.symm.isRelPrime.moebius_mul]
      push_cast; ring
    · rw [mul_zero]
      by_cases h1 : IsCoprime (a₀' + d' * u) g_ad
      · have h2 : ¬ IsCoprime (c₀' + b' * u) g_cb := fun h2 ↦ hcop_gg ⟨h1, h2⟩
        have hnot_sqf : ¬ Squarefree (g_cb * (c₀' + b' * u)) := fun hsq ↦ by
          have hrel := (squarefree_mul_iff.mp hsq).1
          apply h2
          set g := EuclideanDomain.gcd (c₀' + b' * u) g_cb
          obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
            (hrel (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
          exact ⟨EuclideanDomain.gcdA _ _ * v, EuclideanDomain.gcdB _ _ * v, by
            linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab (c₀' + b' * u) g_cb).symm + hv⟩
        rw [moebius_of_not_squarefree hnot_sqf]; simp
      · have hnot_sqf : ¬ Squarefree (g_ad * (a₀' + d' * u)) := fun hsq ↦ by
          have hrel := (squarefree_mul_iff.mp hsq).1
          apply h1
          obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
            (hrel (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
          exact ⟨EuclideanDomain.gcdA _ _ * v, EuclideanDomain.gcdB _ _ * v, by
            linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab (a₀' + d' * u) g_ad).symm + hv⟩
        rw [moebius_of_not_squarefree hnot_sqf]; simp
  have hε_gg : |((moebius g_ad * moebius g_cb : ℤ) : ℝ)| = 1 := by
    push_cast; rw [abs_mul]
    rcases moebius_eq_one_or_neg_one_of_squarefree hgad_mon hgad_sqf with h1 | h1 <;>
    rcases moebius_eq_one_or_neg_one_of_squarefree hgcb_mon hgcb_sqf with h2 | h2 <;>
    (rw [h1, h2]; norm_num)
  -- Extract `a₁`-independent `Q_u_a, Q_u_c, Q_good_a, Q_bad_a, Q_good_c, Q_bad_c, Q_fr, e_inf, D'`!
  have h0_mem : (0 : F[X]) ∈ A1set' F m := by
    simp only [A1set', Set.mem_ofPred_eq, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _

  have ha₀'_bound : oddPart (a₀' /ₘ d') + B = B := by
    rw [(Polynomial.divByMonic_eq_zero_iff hd'_mon).mpr ha₀'_lt]
    suffices oddPart (0 : F[X]) = 0 by rw [this, zero_add]
    ext i; simp [coeff_oddPart]
  have ha₀'_lt_m : a₀'.degree < ((d'.natDegree + m : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le ha₀'_lt (by rw [Polynomial.degree_eq_natDegree hd'_mon.ne_zero]; exact Nat.cast_le.mpr (by omega))
  set r_a0 := a₀' + d' * fibreRep' m B 0
  set r_c0 := c₀' + b' * fibreRep' m B 0
  have hQT2_a0 := sum3_QT2_props hm_ge1 hd'_mon hB_mem h0_mem hB_ne ha₀'_lt_m hB_mem ha₀'_bound
  have hQT2_c0 := sum3_QT2_props hm_ge1 hb'_mon hBc_mem h0_mem hBc_ne hc₀'_lt_m hB_mem rfl
  set Q_u_a := evenPart (d' * Polynomial.derivative r_a0 + Polynomial.derivative d' * r_a0)
  set Q_u_c := evenPart (b' * Polynomial.derivative r_c0 + Polynomial.derivative b' * r_c0)
  have hQu_a_ne : Q_u_a ≠ 0 := hQT2_a0.2.2.2.1
  have hQu_c_ne : Q_u_c ≠ 0 := hQT2_c0.2.2.2.1
  set Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
  set Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
  set g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
  set g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
  set Q_good_a := Q_sqf_a / g_a
  set Q_good_c := Q_sqf_c / g_c
  set Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
  set Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
  set Q_fr := Q_bad_a * Q_bad_c
  let e_inf := r_cut
  have heinf_a : (if Even m then m / 2 - B.natDegree else 0) ≤ e_inf := by
    split_ifs <;> omega
  have heinf_c : (if Even m then m / 2 - Bc.natDegree else 0) ≤ e_inf := by
    split_ifs <;> omega
  have hcop_ra0 : IsCoprime r_a0 d' := isCoprime_of_dvd_sub hcop_a'd' ⟨fibreRep' m B 0, by simp [r_a0]⟩
  have hcop_rc0 : IsCoprime r_c0 b' := isCoprime_of_dvd_sub hcop_c'b' ⟨fibreRep' m B 0, by simp [r_c0]⟩
  have hprops_a := isCoprime_Q_good_M_props hd'_mon hcop_ra0 hQu_a_ne
  have hprops_c := isCoprime_Q_good_M_props hb'_mon hcop_rc0 hQu_c_ne
  have hQfr_mon : Q_fr.Monic := hprops_a.2.2.1.mul hprops_c.2.2.1
  -- Certify freezing degree budget: `Q_fr.natDegree + e_inf < (24 / 10000) * (m / 4)`!
  dsimp only at hQ1_pow hQ2_pow
  have hQba_pow_le : ((powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree : ℝ) < (1 / 500 : ℝ) * ((m : ℝ) / 4) := by
    have h1 := natDegree_powPart_Qu_le_wronskianSqrt hgad_mon.ne_zero hQu_a_ne
    have hmul_a : g_ad * r_a0 = a₀ + d * fibreRep' m B 0 := by rw [← ha₀_eq, ← hd_eq]; simp [r_a0]; ring
    rw [hd_eq, hmul_a] at h1
    rw [ha₀_eq_def] at hQ1_pow
    exact lt_of_le_of_lt (by exact_mod_cast h1) hQ1_pow
  have hQbc_pow_lt : (powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree < r_cut := by
    have h1 := natDegree_powPart_Qu_le_wronskianSqrt hgcb_mon.ne_zero hQu_c_ne
    have hmul_c : g_cb * r_c0 = c₀ + b * fibreRep' m B 0 := by rw [← hc₀_eq, ← hb_eq]; simp [r_c0]; ring
    rw [hb_eq, hmul_c] at h1
    rw [ha₀_eq_def, hc₀_eq_def] at hQ2_pow
    exact lt_of_le_of_lt h1 hQ2_pow
  have hga_lt : g_a.natDegree < r_cut := by
    have hdvd1 : g_a ∣ evenPart ((powPart d') ^ 2) := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hev_eq : evenPart ((powPart d') ^ 2) = (powPart d').map (frobeniusEquiv F 2).toRingHom :=
      evenPart_sq_eq_map_frobenius _
    have hne : evenPart ((powPart d') ^ 2) ≠ 0 := by
      rw [hev_eq]; exact (Polynomial.map_ne_zero_iff (frobeniusEquiv F 2).injective).mpr (powPart_monic d').ne_zero
    have h1 := Polynomial.natDegree_le_of_dvd hdvd1 hne
    rw [hev_eq, Polynomial.natDegree_map_eq_of_injective (show Function.Injective (frobeniusEquiv F 2).toRingHom from
      (frobeniusEquiv F 2).injective)] at h1
    have h2 : (powPart d').natDegree ≤ (powPart d).natDegree :=
      natDegree_powPart_le_of_dvd hd'_mon.ne_zero hd.1.ne_zero ⟨g_ad, by rw [mul_comm, hd_eq]⟩
    omega
  have hgc_lt : g_c.natDegree < r_cut := by
    have hdvd1 : g_c ∣ evenPart ((powPart b') ^ 2) := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hev_eq : evenPart ((powPart b') ^ 2) = (powPart b').map (frobeniusEquiv F 2).toRingHom :=
      evenPart_sq_eq_map_frobenius _
    have hne : evenPart ((powPart b') ^ 2) ≠ 0 := by
      rw [hev_eq]; exact (Polynomial.map_ne_zero_iff (frobeniusEquiv F 2).injective).mpr (powPart_monic b').ne_zero
    have h1 := Polynomial.natDegree_le_of_dvd hdvd1 hne
    rw [hev_eq, Polynomial.natDegree_map_eq_of_injective (show Function.Injective (frobeniusEquiv F 2).toRingHom from
      (frobeniusEquiv F 2).injective)] at h1
    have h2 : (powPart b').natDegree ≤ (powPart b).natDegree :=
      natDegree_powPart_le_of_dvd hb'_mon.ne_zero hb.1.ne_zero ⟨g_cb, by rw [mul_comm, hb_eq]⟩
    omega
  have heinf_le : e_inf ≤ r_cut := le_rfl
  have hQfr_le_sum : Q_fr.natDegree + e_inf ≤
      (powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree + g_a.natDegree +
      (powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree + g_c.natDegree + e_inf := by
    have h1 : Q_fr.natDegree ≤ Q_bad_a.natDegree + Q_bad_c.natDegree := Polynomial.natDegree_mul_le
    have h2 : Q_bad_a.natDegree ≤ (powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree + g_a.natDegree :=
      Polynomial.natDegree_mul_le
    have h3 : Q_bad_c.natDegree ≤ (powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree + g_c.natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hfreeze_R : ((Q_fr.natDegree + e_inf : ℕ) : ℝ) < (24 / 10000 : ℝ) * ((m : ℝ) / 4) := by
    have h1 : ((Q_fr.natDegree + e_inf : ℕ) : ℝ) ≤
        ((powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree : ℝ) + (g_a.natDegree : ℝ) +
        ((powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree : ℝ) + (g_c.natDegree : ℝ) + (e_inf : ℝ) := by
      exact_mod_cast hQfr_le_sum
    have hrc_R : (r_cut : ℝ) ≤ (m : ℝ) / 40000 := by
      have : 40000 * r_cut ≤ m := Nat.mul_div_le m 40000
      have hR : 40000 * (r_cut : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hga_R : (g_a.natDegree : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast hga_lt.le
    have hQbc_R : ((powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree : ℝ) ≤ (r_cut : ℝ) := by
      exact_mod_cast hQbc_pow_lt.le
    have hgc_R : (g_c.natDegree : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast hgc_lt.le
    have he_R : (e_inf : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast heinf_le
    linarith only [h1, hQba_pow_le, hga_R, hQbc_R, hgc_R, he_R, hrc_R]
  have hD'_lt : Q_fr.natDegree + e_inf < D_u := by
    have hDu_R : (m : ℝ) / 4 ≤ (D_u : ℝ) := by
      have : m ≤ 4 * D_u := by omega
      have hR : (m : ℝ) ≤ 4 * (D_u : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have h1 : ((Q_fr.natDegree + e_inf : ℕ) : ℝ) < (D_u : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
      linarith only [hfreeze_R, hDu_R, hm_pos]
    exact_mod_cast h1
  set D' := D_u - (Q_fr.natDegree + e_inf)
  have hD'_pos : 1 ≤ D' := by omega
  have hD'_le_n : (D' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : D' ≤ n)
  have hsum_D : Q_fr.natDegree + e_inf + D' = D_u := by omega
  have hD'_lo : (77313 / 10000000 : ℝ) * (n : ℝ) ≤ (D' : ℝ) := by
    have hDu_R : (m : ℝ) / 4 ≤ (D_u : ℝ) := by
      have : m ≤ 4 * D_u := by omega
      have hR : (m : ℝ) ≤ 4 * (D_u : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hm_R : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
      have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_lo
      linarith only [this]
    have hD'_eq : (D' : ℝ) = (D_u : ℝ) - ((Q_fr.natDegree + e_inf : ℕ) : ℝ) := by
      simp only [D']; rw [Nat.cast_sub hD'_lt.le]
    have hn_R : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    linarith only [hD'_eq, hDu_R, hfreeze_R, hm_R, hn_R]
  -- Bound total pole count `K_max := Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree`!
  have hKmax_le : Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ≤ n + T := by
    have hQa_le : Q_good_a.natDegree ≤ d'.natDegree + B.natDegree := by
      have h1 : Q_good_a.natDegree + Q_bad_a.natDegree = Q_u_a.natDegree := by
        have := congrArg Polynomial.natDegree hprops_a.1
        rw [Polynomial.natDegree_mul hprops_a.2.1.ne_zero hprops_a.2.2.1.ne_zero,
          Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQu_a_ne))] at this
        exact this
      have h2 : Q_u_a.natDegree = d'.natDegree + B.natDegree := hQT2_a0.2.2.2.2.1; omega
    have hQc_le : Q_good_c.natDegree ≤ b'.natDegree + Bc.natDegree := by
      have h1 : Q_good_c.natDegree + Q_bad_c.natDegree = Q_u_c.natDegree := by
        have := congrArg Polynomial.natDegree hprops_c.1
        rw [Polynomial.natDegree_mul hprops_c.2.1.ne_zero hprops_c.2.2.1.ne_zero,
          Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQu_c_ne))] at this
        exact this
      have h2 : Q_u_c.natDegree = b'.natDegree + Bc.natDegree := hQT2_c0.2.2.2.2.1; omega
    have hB_le : 2 * B.natDegree ≤ m := by
      by_cases he : Even m
      · have hlt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB_mem
        rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hlt; omega
      · have hBm : B ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hB_mem
        have := hBm.2; omega
    have hBc_le : 2 * Bc.natDegree ≤ m := by
      by_cases he : Even m
      · have hlt : Bc.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hBc_mem
        rw [Polynomial.degree_eq_natDegree hBc_ne, Nat.cast_lt] at hlt; omega
      · have hBm : Bc ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hBc_mem
        have := hBm.2; omega

    have hd' : g_ad.natDegree + d'.natDegree = d_d := by
      rw [← hd.2, ← hd_eq, Polynomial.natDegree_mul hgad_mon.ne_zero hd'_mon.ne_zero]
    have hb' : g_cb.natDegree + b'.natDegree = d_b := by
      rw [← hb.2, ← hb_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hb'_mon.ne_zero]
    omega
  -- Split `a₁ ∈ Afin` into `Agood` and `Abad`!
  set Afin := (A1set'_finite (F := F) m).toFinset
  set Wfin := (Wset'_finite (F := F) m).toFinset
  have hAfin_card : (Afin.card : ℝ) = q ^ D_v := by
    have h1 : Afin.card = (2 ^ a) ^ D_v := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_A1set', hcard]
    rw [h1]; simp only [q, Nat.cast_pow]
  have hWfin_card : (Wfin.card : ℝ) = q ^ D_u := by
    have h1 : Wfin.card = (2 ^ a) ^ D_u := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Wset', hcard]
    rw [h1]; simp only [q, Nat.cast_pow]
  set rootsGa := (Q_good_a.map ι).roots.toFinset
  set rootsGa_free := rootsGa.filter fun β ↦ Q_fr.eval₂ ι β ≠ 0
  let isGoodA1 (a₁ : F[X]) : Prop :=
    D' - 1 ≤ (rootsGa_free.filter fun β ↦
      h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card
  let innerSum (a₁ : F[X]) : ℝ :=
    ∑ w ∈ Wfin,
      let u := fibreRep' m B a₁ + fourPowComp w
      if IsCoprime (a₀' + d' * u) g_ad ∧ IsCoprime (c₀' + b' * u) g_cb then
        (moebius (a₀' + d' * u) : ℝ) * (moebius (c₀' + b' * u) : ℝ)
      else 0
  have hpull_eq :
      |(∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ))| =
      |∑ a₁ ∈ Afin, innerSum a₁| := by
    have heq : (∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
        let u := fibreRep' m B a₁ + fourPowComp w
        (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ)) =
        ((moebius g_ad * moebius g_cb : ℤ) : ℝ) * ∑ a₁ ∈ Afin, innerSum a₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ hmoeb_pull _
    rw [heq, abs_mul, hε_gg, one_mul]
  rw [hpull_eq]
  -- 1. Bad `a₁` contribution via `sum3_badA1_ncard_le`!
  have hAbad_le : |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁| ≤
      1 * ((n : ℝ) + 1) *
        q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
    have htriv : ∀ a₁, |innerSum a₁| ≤ q ^ D_u := fun a₁ ↦ by
      calc |innerSum a₁|
          ≤ ∑ w ∈ Wfin, |(let u := fibreRep' m B a₁ + fourPowComp w
              if IsCoprime (a₀' + d' * u) g_ad ∧ IsCoprime (c₀' + b' * u) g_cb then
                (moebius (a₀' + d' * u) : ℝ) * (moebius (c₀' + b' * u) : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ Wfin, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ by
            dsimp only; split_ifs
            · rw [abs_mul]
              exact (mul_le_mul (abs_moebius_le_one _) (abs_moebius_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            · simp
        _ = q ^ D_u := by simp [hWfin_card]
    -- Apply `sum3_badA1_ncard_le`!
    have hd'_ne_Ga : ∀ β ∈ rootsGa, d'.eval₂ ι (sqrtL β) ≠ 0 := by
      intro β hβ hd0
      obtain ⟨u, v, huv⟩ := hprops_a.2.2.2.2.2.1
      have hev := congrArg (Polynomial.eval₂ ι (sqrtL β)) huv
      have hQg0 : (Q_good_a.comp (Polynomial.X ^ 2)).eval₂ ι (sqrtL β) = 0 := by
        rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq, ← Polynomial.eval_map]
        exact (Polynomial.mem_roots (hprops_a.2.1.map ι).ne_zero).mp (Multiset.mem_toFinset.mp hβ)
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hQg0, hd0,
        mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
      exact zero_ne_one hev
    have hQga_deg : Q_good_a.natDegree + Q_bad_a.natDegree = d'.natDegree + B.natDegree := by
      have h1 := congrArg Polynomial.natDegree hprops_a.1
      rw [Polynomial.natDegree_mul hprops_a.2.1.ne_zero hprops_a.2.2.1.ne_zero,
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQu_a_ne))] at h1
      exact h1.trans hQT2_a0.2.2.2.2.1
    have hQT : Q_u_a.comp (Polynomial.X ^ 2) =
        Polynomial.derivative (d' * a₀') + d' ^ 2 * B.comp (Polynomial.X ^ 2) := by
      rw [show Q_u_a.comp (Polynomial.X ^ 2) =
          d' * Polynomial.derivative r_a0 + Polynomial.derivative d' * r_a0 from
        (Q_T2_eq_evenPart_comp_X_sq r_a0 d').symm, hQT2_a0.2.2.1,
        (Polynomial.modByMonic_eq_self_iff hd'_mon).mpr ha₀'_lt]
    have hcoll := (far_collision_count (T := Q_fr) hh'_ne hprops_a.2.1
        hQu_a_ne hprops_a.1 hQT hd'_ne_Ga).trans hHits
    have hs : Q_fr.natDegree + (if Even m then m / 2 - B.natDegree else 0) + D' ≤ D_u := by
      omega
    have hh_le_Dv : T ≤ D_v := by omega
    have hbad_mds := sum3_badA1_ncard_le (a₀' := a₀') hm_ge1 hd'_mon hB_mem hB_ne hh'_ne
      hprops_a.2.1 hprops_a.2.2.2.1 hprops_a.2.2.1 hprops_c.2.2.1 hprops_a.2.2.2.2.1
      hQga_deg hd'_ne_Ga hD'_pos hh_le_Dv hs hcoll
    set S_cand := rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) ≠ 0
    set m_hit := D_v - T
    have hbad_card : ((Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁)).card : ℝ) ≤
        q ^ T * (Nat.choose S_cand.card m_hit : ℝ) := by
      have hset_eq : ((Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁) : Finset F[X]) : Set F[X]) =
          {a₁ ∈ A1set' F m | ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} := by
        ext a₁; simp [Afin, isGoodA1]
      rw [← Set.ncard_coe_finset, hset_eq]
      have h1N : Set.ncard {a₁ ∈ A1set' F m | ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} ≤
          (2 ^ a) ^ T * Nat.choose S_cand.card m_hit := by
        rw [← hcard]; exact hbad_mds
      have h1R : (Set.ncard {a₁ ∈ A1set' F m | ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} : ℝ) ≤
          (((2 ^ a) ^ T * Nat.choose S_cand.card m_hit : ℕ) : ℝ) := by
        exact_mod_cast h1N
      rw [Nat.cast_mul, Nat.cast_pow] at h1R
      exact h1R
    -- Bound `Nat.choose S_cand.card m_hit ≤ (n + 1) * q ^ ((10 / 19) * D_v)`!
    have hm_hit_pos : 1 ≤ m_hit := by omega
    have hScand_le_n : S_cand.card ≤ n := by
      have h1 : S_cand.card ≤ rootsGa.card :=
        (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
      have h2 : rootsGa.card = Q_good_a.natDegree :=
        (monic_squarefree_splits_finset (L := L) hprops_a.2.1 hprops_a.2.2.2.1).2
      have h3 : Q_good_a.natDegree ≤ n := by
        have hB_le : 2 * B.natDegree ≤ m := by
          by_cases he : Even m
          · have hlt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB_mem
            rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hlt; omega
          · have hBm : B ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hB_mem
            have := hBm.2; omega
        have hd'_le : d'.natDegree ≤ d_d := by
          have h4 : g_ad.natDegree + d'.natDegree = d_d := by
            rw [← hd.2, ← hd_eq, Polynomial.natDegree_mul hgad_mon.ne_zero hd'_mon.ne_zero]
          omega
        omega
      omega
    have hchoose_le : (Nat.choose S_cand.card m_hit : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) :=
      sum3_badA1_choose_algebra hq_ge hm_hit_pos (by omega) (by omega) hScand_le_n (by omega)
    have hDv_lo : (1 / 1000 : ℝ) * (n : ℝ) ≤ (D_v : ℝ) := by
      have : n ≤ 1000 * D_v := by omega
      have hR : (n : ℝ) ≤ 1000 * (D_v : ℝ) := by exact_mod_cast this
      linarith only [hR]
    calc |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁|
        ≤ ∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), |innerSum a₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), q ^ D_u := Finset.sum_le_sum fun a₁ _ ↦ htriv a₁
      _ = ((Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁)).card : ℝ) * q ^ D_u := by simp
      _ ≤ (q ^ T * (((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)))) * q ^ D_u :=
          mul_le_mul_of_nonneg_right
            (hbad_card.trans (mul_le_mul_of_nonneg_left hchoose_le (by positivity))) (by positivity)
      _ = q ^ T * ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ) + (D_u : ℝ)) := by
          rw [← Real.rpow_natCast q D_u]
          have h1 : (q ^ T * (((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)))) * q ^ (D_u : ℝ) =
              q ^ T * ((n : ℝ) + 1) * (q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) * q ^ (D_u : ℝ)) := by ring
          rw [h1, ← Real.rpow_add hqpos]
      _ = 1 * ((n : ℝ) + 1) * q ^ ((T:ℝ) + ((10 / 19 : ℝ) * (D_v : ℝ) + (D_u : ℝ))) := by
          rw [Real.rpow_add hqpos (T : ℝ), Real.rpow_natCast]; ring
      _ ≤ 1 * ((n : ℝ) + 1) *
            q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
          rw [Nat.cast_add]; linarith only [hDv_lo, hhR_n]
  -- 2. Good `a₁` contribution via coset partition + `sum3_single_coset_bound` + `sum3_rate_of_le_slack`!
  have hAgood_le : |∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁| ≤
      q * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
    have hper_a₁ : ∀ a₁ ∈ Afin.filter isGoodA1,
        |innerSum a₁| ≤ q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
      intro a₁ ha₁_f
      obtain ⟨ha₁_m0, ha₁_g⟩ := Finset.mem_filter.mp ha₁_f
      have ha₁_m : a₁ ∈ A1set' F m := (A1set'_finite (F := F) m).mem_toFinset.mp ha₁_m0
      set r_a := a₀' + d' * fibreRep' m B a₁
      set r_c := c₀' + b' * fibreRep' m B a₁
      have hQT2_a := sum3_QT2_props hm_ge1 hd'_mon hB_mem ha₁_m hB_ne ha₀'_lt_m hB_mem ha₀'_bound
      have hQT2_c := sum3_QT2_props hm_ge1 hb'_mon hBc_mem ha₁_m hBc_ne hc₀'_lt_m hB_mem rfl
      -- Notice `Q_T2(r_a, d') = Q_T2(r_a0, d')` and `Q_T2(r_c, b') = Q_T2(r_c0, b')`!
      have hQT2_a_eq : d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a =
          d' * Polynomial.derivative r_a0 + Polynomial.derivative d' * r_a0 :=
        hQT2_a.2.2.1.trans hQT2_a0.2.2.1.symm
      have hQT2_c_eq : b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c =
          b' * Polynomial.derivative r_c0 + Polynomial.derivative b' * r_c0 :=
        hQT2_c.2.2.1.trans hQT2_c0.2.2.1.symm
      have hcop_ra : IsCoprime r_a d' :=
        isCoprime_of_dvd_sub hcop_a'd' ⟨fibreRep' m B a₁, by simp [r_a]⟩
      have hcop_rc : IsCoprime r_c b' :=
        isCoprime_of_dvd_sub hcop_c'b' ⟨fibreRep' m B a₁, by simp [r_c]⟩
      have hcross_a₁ : r_a * b' + r_c * d' = h' := by
        have h1 : r_a * b' + r_c * d' = a₀' * b' + c₀' * d' + (d' * b' * fibreRep' m B a₁ + d' * b' * fibreRep' m B a₁) := by
          simp only [r_a, r_c]; ring
        rw [h1, CharTwo.add_self_eq_zero, add_zero, ← heq', ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hinner_eq : innerSum a₁ = ∑ w ∈ Wfin,
          if IsCoprime (r_a + d' * fourPowComp w) g_ad ∧ IsCoprime (r_c + b' * fourPowComp w) g_cb then
            (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ)
          else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have h1 : a₀' + d' * (fibreRep' m B a₁ + fourPowComp w) = r_a + d' * fourPowComp w := by
          simp only [r_a]; ring
        have h2 : c₀' + b' * (fibreRep' m B a₁ + fourPowComp w) = r_c + b' * fourPowComp w := by
          simp only [r_c]; ring
        simp only [h1, h2]
      rw [hinner_eq]
      have hQu_a_ne' : evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a) ≠ 0 := by
        rw [hQT2_a_eq]; exact hQu_a_ne
      have hQu_c_ne' : evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c) ≠ 0 := by
        rw [hQT2_c_eq]; exact hQu_c_ne
      have hsum_D' :
          (let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
           let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
           let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) *
             normalize (EuclideanDomain.gcd (sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)) (evenPart ((powPart d') ^ 2)))
           let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
             normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
           (Q_bad_a * Q_bad_c).natDegree + e_inf + D' = (m + 3) / 4) := by
        dsimp only; rw [hQT2_a_eq, hQT2_c_eq]
        simpa only [Q_fr, Q_bad_a, Q_bad_c, g_a, g_c, Q_sqf_a, Q_sqf_c, Q_u_a, Q_u_c, D_u] using hsum_D
      have hKmax_le' :
          (let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
           let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
           let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
           let Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
           let Q_good_a := Q_sqf_a / normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
           let Q_good_c := Q_sqf_c / normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
           Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ≤ n + T) := by
        dsimp only; rw [hQT2_a_eq, hQT2_c_eq]
        simpa only [Q_good_a, Q_good_c, g_a, g_c, Q_sqf_a, Q_sqf_c, Q_u_a, Q_u_c] using hKmax_le
      have ha₁_g' :
          (let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
           let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
           let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
           let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
           let Q_good_a := Q_sqf_a / g_a
           let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
           let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
             normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
           let Q_fr := Q_bad_a * Q_bad_c
           let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
           D' - 1 ≤ (rootsGa_free.filter fun β ↦
             h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 r_a d').eval₂ ι (sqrtL β) ≠ 0).card) := by
        dsimp only; rw [hQT2_a_eq, hQT2_c_eq]
        simpa only [isGoodA1, rootsGa_free, rootsGa, Q_fr, Q_bad_a, Q_bad_c, Q_good_a,
          g_a, g_c, Q_sqf_a, Q_sqf_c, Q_u_a, Q_u_c] using ha₁_g
      exact sum3_goodA1_inner_bound ha hAS hm_ge1 hQT2_a.1 hQT2_a.2.1 hQT2_c.1 hQT2_c.2.1
        hd'_mon hb'_mon hcop_ra hcop_rc hgad_mon hgad_sqf hgcb_mon hgcb_sqf
        hcross_a₁ hQu_a_ne' hQu_c_ne' (hQT2_a.2.2.2.2.2.trans_le heinf_a) (hQT2_c.2.2.2.2.2.trans_le heinf_c)
        hD'_pos hD'_le_n hD'_lo hhR_n hsum_D' hKmax_le' ha₁_g'
    have hgood_card : ((Afin.filter isGoodA1).card : ℝ) ≤ q ^ D_v := by
      rw [← hAfin_card]; exact_mod_cast Finset.card_filter_le _ _
    calc |∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁|
        ≤ ∑ a₁ ∈ Afin.filter isGoodA1, |innerSum a₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a₁ ∈ Afin.filter isGoodA1, q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum hper_a₁
      _ = ((Afin.filter isGoodA1).card : ℝ) * (q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by simp
      _ ≤ q ^ D_v * (q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hgood_card (mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _))
      _ = q * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
          rw [← Real.rpow_natCast q D_v]
          have h1 : q ^ (D_v : ℝ) * (q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) =
              q * ((n : ℝ) + 1) * (q ^ (D_v : ℝ) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by ring
          rw [h1, ← Real.rpow_add hqpos, Nat.cast_add]; congr 2; ring
  calc |∑ a₁ ∈ Afin, innerSum a₁|
      = |(∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁) + (∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁)| := by
        rw [Finset.sum_filter_add_sum_filter_not]
    _ ≤ |∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁| + |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁| :=
        abs_add_le _ _
    _ ≤ q * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) +
        1 * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
        by exact add_le_add hAgood_le hAbad_le
    _ = (1 + q) * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by ring

end ChowlaAndTwinPrimeOverFqT
end
