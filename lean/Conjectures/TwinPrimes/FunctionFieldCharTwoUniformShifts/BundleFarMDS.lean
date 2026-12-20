import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarCosets
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeThreshold
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarData

/- FarMDS -/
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
/-- Over a finite field of char 2, `fourPowComp (p.map frob⁻¹) = p.comp (X ^ 4)`. -/
lemma fourPowComp_map_frobInv {F : Type*} [Field F] [Finite F] [CharP F 2] (p : F[X]) :
    fourPowComp (p.map (frobeniusEquiv F 2).symm.toRingHom) = p.comp (Polynomial.X ^ 4) := by
  ext k
  rw [coeff_comp_X_pow_four']
  by_cases h4 : 4 ∣ k
  · rcases h4 with ⟨j, rfl⟩
    simp only [dvd_mul_right 4 j, ↓reduceIte]
    rw [Nat.mul_div_right j (by decide : 0 < 4), coeff_fourPowComp_four_mul, Polynomial.coeff_map]
    exact (frobeniusEquiv F 2).apply_symm_apply (p.coeff j)
  · simp only [h4, ↓reduceIte]
    exact coeff_fourPowComp_of_not_dvd _ h4

set_option maxHeartbeats 4000000 in
/-- **Inactive `a₁` MDS count bound for Sum 3** (using `W2_shift_fourPowComp` + `ncard_degreeLT_many_hits_le`):
for fixed `(b, d, B_u)` with `S_cand := rootsGa_free.filter (h'(sqrtL β) ≠ 0)`, at most
`|F| ^ h_deg * Nat.choose S_cand.card (D_v - h_deg)` polynomials `a₁ ∈ A1set' F m`
fail to have `D' - 1` active roots in `S_cand`. -/
lemma sum3_badA1_ncard_le {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (_hm : 1 ≤ m)
    {a₀' d' h' B Q_good_a Q_bad_a Q_bad_c : F[X]}
    (_hd'_mon : d'.Monic) (hB_mem : B ∈ Bset' F m) (hB_ne : B ≠ 0) (_hh'_ne : h' ≠ 0)
    (hQg_mon : Q_good_a.Monic) (hQg_sqf : Squarefree Q_good_a)
    (hQb_a_mon : Q_bad_a.Monic) (hQb_c_mon : Q_bad_c.Monic) (hcop_ag : IsCoprime Q_good_a Q_bad_a)
    (hQga_deg : Q_good_a.natDegree + Q_bad_a.natDegree = d'.natDegree + B.natDegree)
    (hd'_ne_Ga : ∀ β ∈ (Q_good_a.map (algebraMap F (AlgebraicClosure F))).roots.toFinset,
      d'.eval₂ (algebraMap F (AlgebraicClosure F)) (sqrtL β) ≠ 0)
    {h_deg D' : ℕ} (hD'_pos : 1 ≤ D') (hh_le_Dv : h_deg ≤ (m + 1) / 4)
    (hsum_D : (Q_bad_a * Q_bad_c).natDegree + (if Even m then m / 2 - B.natDegree else 0) + D' ≤ (m + 3) / 4)
    (hcoll : let ι := algebraMap F (AlgebraicClosure F)
             (((Q_good_a.map ι).roots.toFinset.filter fun β ↦
               (Q_bad_a * Q_bad_c).eval₂ ι β ≠ 0).filter fun β ↦
               h'.eval₂ ι (sqrtL β) = 0).card ≤ h_deg) :
    let L := AlgebraicClosure F
    let ι : F →+* L := algebraMap F L
    let Q_fr := Q_bad_a * Q_bad_c
    let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
    let S_cand := rootsGa_free.filter (fun β ↦ h'.eval₂ ι (sqrtL β) ≠ 0)
    let D_v := (m + 1) / 4
    Set.ncard {a₁ ∈ A1set' F m |
        ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧
            (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} ≤
      Nat.card F ^ h_deg * Nat.choose S_cand.card (D_v - h_deg) := by
  dsimp only
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  set Q_fr := Q_bad_a * Q_bad_c
  set rootsGa := (Q_good_a.map ι).roots.toFinset
  set rootsGa_free := rootsGa.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
  set S_cand := rootsGa_free.filter (fun β ↦ h'.eval₂ ι (sqrtL β) ≠ 0)
  set D_v := (m + 1) / 4
  set m_hit := D_v - h_deg
  -- Lower bound `S_cand.card ≥ (D' - 1) + m_hit` (both odd and even `m`, cancelling `Q_fr.natDegree` and `e_inf`!)
  have hScand_ge : (D' - 1) + m_hit ≤ S_cand.card := by
    have hGa_card : rootsGa.card = Q_good_a.natDegree :=
      (monic_squarefree_splits_finset (L := L) hQg_mon hQg_sqf).2
    -- Number of `β ∈ rootsGa` with `Q_fr(β) = 0` is at most `Q_bad_c.natDegree`!
    have hfix_card : (rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0).card ≤ Q_bad_c.natDegree := by
      have hsub : rootsGa.filter (fun β ↦ Q_fr.eval₂ ι β = 0) ⊆ (Q_bad_c.map ι).roots.toFinset := by
        intro β hβ
        obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
        have hQa_ne : Q_bad_a.eval₂ ι β ≠ 0 := by
          intro h0
          obtain ⟨u, v, huv⟩ := hcop_ag
          have hev := congrArg (Polynomial.eval₂ ι β) huv
          have hQg0 : Q_good_a.eval₂ ι β = 0 := by
            rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots (hQg_mon.map ι).ne_zero).mp (Multiset.mem_toFinset.mp hβG)
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hQg0, h0,
            mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
          exact zero_ne_one hev
        rw [show Q_fr = Q_bad_a * Q_bad_c from rfl, Polynomial.eval₂_mul, mul_eq_zero] at hQ0
        have hQc0 : Q_bad_c.eval₂ ι β = 0 := hQ0.resolve_left hQa_ne
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hQb_c_mon.map ι).ne_zero,
          Polynomial.IsRoot.def, Polynomial.eval_map]
        exact hQc0
      calc (rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0).card
          ≤ (Q_bad_c.map ι).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (Q_bad_c.map ι).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q_bad_c.map ι).natDegree := Polynomial.card_roots' _
        _ = Q_bad_c.natDegree := hQb_c_mon.natDegree_map ι
    -- Number of `β ∈ rootsGa_free` with `h'(sqrtL β) = 0` is at most `h_deg`!
    have hcoll_card : (rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) = 0).card ≤ h_deg := hcoll
    have hsplit1 : (rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0).card + rootsGa_free.card = rootsGa.card := by
      simpa [rootsGa_free] using Finset.card_filter_add_card_filter_not (s := rootsGa) (fun β ↦ Q_fr.eval₂ ι β = 0)
    have hsplit2 : (rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) = 0).card + S_cand.card = rootsGa_free.card := by
      simpa [S_cand] using Finset.card_filter_add_card_filter_not (s := rootsGa_free) (fun β ↦ h'.eval₂ ι (sqrtL β) = 0)
    have hQfr_eq : Q_fr.natDegree = Q_bad_a.natDegree + Q_bad_c.natDegree :=
      Polynomial.natDegree_mul hQb_a_mon.ne_zero hQb_c_mon.ne_zero
    change Q_fr.natDegree + (if Even m then m / 2 - B.natDegree else 0) + D' ≤ (m + 3) / 4 at hsum_D
    by_cases he : Even m
    · rcases he with ⟨k, hk⟩
      have hB_lt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', show Even m from ⟨k, hk⟩] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      simp only [show Even m from ⟨k, hk⟩, ↓reduceIte] at hsum_D
      omega
    · have hB_m : B ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hB_mem
      have hB_deg := hB_m.2
      simp only [he, ↓reduceIte] at hsum_D
      rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩
      omega
  -- Map `S_cand` injectively by `β ↦ β ^ 2` to apply `ncard_degreeLT_many_hits_le`!
  set S_sq : Finset L := S_cand.image (fun β ↦ β ^ 2)
  have hsq_inj : Function.Injective (fun β : L ↦ β ^ 2) := fun _ _ h ↦ sq_injective_char2 h
  have hSsq_card : S_sq.card = S_cand.card := Finset.card_image_of_injective _ hsq_inj
  set r_a0 : F[X] := a₀' + d' * fibreRep' m B 0
  let c_targ : L → L := fun z ↦
    (W2 r_a0 d').eval₂ ι (sqrtL (sqrtL z)) / (d'.eval₂ ι (sqrtL (sqrtL z))) ^ 2
  have hsub : {a₁ ∈ A1set' F m |
        ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧
            (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} ⊆
      {a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
        m_hit ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z = c_targ z).card} := by
    intro a₁ ⟨ha₁_deg, ha₁_bad⟩
    refine ⟨ha₁_deg, ?_⟩
    have hW2_eq : W2 (a₀' + d' * fibreRep' m B a₁) d' = W2 r_a0 d' + d' ^ 2 * a₁.comp (Polynomial.X ^ 4) := by
      have hra_shift : a₀' + d' * fibreRep' m B a₁ =
          r_a0 + d' * Polynomial.X ^ 2 * fourPowComp (a₁.map (frobeniusEquiv F 2).symm.toRingHom) := by
        rw [fibreRep'_eq_zero_add, fourPowComp_map_frobInv]; simp only [r_a0]; ring
      rw [hra_shift, W2_shift_fourPowComp, fourPowComp_map_frobInv]
    have hhit_iff : ∀ β ∈ S_cand,
        (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0 ↔
        a₁.eval₂ ι (β ^ 2) = c_targ (β ^ 2) := by
      intro β hβ
      have hβGa : β ∈ rootsGa := (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).1
      have hdne : d'.eval₂ ι (sqrtL β) ≠ 0 := hd'_ne_Ga β hβGa
      have hsqrt_sq : sqrtL (β ^ 2) = β := sq_injective_char2 (sqrtL_sq (β ^ 2))
      have ht4 : (sqrtL β) ^ 4 = β ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrtL_sq]
      rw [hW2_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_comp,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, ht4]
      simp only [c_targ, hsqrt_sq]
      have hd2_ne : (d'.eval₂ ι (sqrtL β)) ^ 2 ≠ 0 := pow_ne_zero 2 hdne
      constructor
      · intro h0
        apply mul_left_cancel₀ hd2_ne
        rw [mul_div_cancel₀ _ hd2_ne]
        calc (d'.eval₂ ι (sqrtL β)) ^ 2 * a₁.eval₂ ι (β ^ 2)
            = ((W2 r_a0 d').eval₂ ι (sqrtL β) + (W2 r_a0 d').eval₂ ι (sqrtL β)) +
                (d'.eval₂ ι (sqrtL β)) ^ 2 * a₁.eval₂ ι (β ^ 2) := by rw [CharTwo.add_self_eq_zero, zero_add]
          _ = (W2 r_a0 d').eval₂ ι (sqrtL β) +
                ((W2 r_a0 d').eval₂ ι (sqrtL β) + (d'.eval₂ ι (sqrtL β)) ^ 2 * a₁.eval₂ ι (β ^ 2)) := by ring
          _ = (W2 r_a0 d').eval₂ ι (sqrtL β) := by rw [h0, add_zero]
      · intro heq
        rw [heq, mul_div_cancel₀ _ hd2_ne, CharTwo.add_self_eq_zero]
    have hact_eq : (rootsGa_free.filter fun β ↦
        h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0) =
        S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0 := by
      ext β; simp only [S_cand, Finset.mem_filter]; tauto
    have hcomp := Finset.card_filter_add_card_filter_not (s := S_cand)
      (fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0)
    have hbad_lt : (S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card < D' - 1 := by
      rw [← hact_eq]; exact Nat.lt_of_not_ge ha₁_bad
    have hcard_hits : (S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0).card =
        (S_sq.filter fun z ↦ a₁.eval₂ ι z = c_targ z).card := by
      rw [← Finset.card_image_of_injective _ hsq_inj]
      congr 1; ext z
      simp only [S_sq, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨β, ⟨hβ, h0⟩, rfl⟩
        exact ⟨⟨β, hβ, rfl⟩, (hhit_iff β hβ).mp h0⟩
      · rintro ⟨⟨β, hβ, rfl⟩, heq⟩
        exact ⟨β, ⟨hβ, (hhit_iff β hβ).mpr heq⟩, rfl⟩
    have hne_eq : (S_cand.filter fun β ↦ ¬ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0) =
        (S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0) := rfl
    rw [hne_eq] at hcomp
    rw [← hcard_hits]; omega
  have hfin : ({a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
      m_hit ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z = c_targ z).card}).Finite :=
    (finite_degree_lt D_v).subset fun _ hx ↦ hx.1
  have hmds := ncard_degreeLT_many_hits_le (F := F) S_sq c_targ D_v m_hit
  rw [hSsq_card, show D_v - m_hit = h_deg by omega] at hmds
  exact (Set.ncard_le_ncard hsub hfin).trans hmds

set_option maxHeartbeats 4000000 in
/-- Pure real-algebra step bounding `Nat.choose S_card m_hit` via `betaTwo 135 < 2 ^ 10 ≤ q ^ (10 / 19)`
for the inactive-`a₁` MDS count in Sum 3. -/
lemma sum3_badA1_choose_algebra {q : ℝ} (hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    {n D_v S_card m_hit : ℕ} (hm_hit_pos : 1 ≤ m_hit) (hmhit_le_n : m_hit ≤ n)
    (hmhit_le_Dv : m_hit ≤ D_v) (hScand_le_n : S_card ≤ n) (hmhit_lo : n ≤ 135 * m_hit) :
    (Nat.choose S_card m_hit : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hratio_bad : (S_card : ℝ) / (m_hit : ℝ) ≤ 135 := by
    rw [div_le_iff₀ (by exact_mod_cast hm_hit_pos)]
    have hSc_R : (S_card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hScand_le_n
    have hmhit_R : (n : ℝ) ≤ 135 * (m_hit : ℝ) := by exact_mod_cast hmhit_lo
    linarith only [hSc_R, hmhit_R]
  have hbeta135_lt : betaTwo 135 < (2 : ℝ) ^ (10 : ℕ) := by
    have h1 := betaTwo_lt_two_mul_exp (by norm_num : (1 : ℝ) < 135)
    have h2 := Real.exp_one_lt_d9
    nlinarith only [h1, h2]
  have hbeta135_q : betaTwo 135 ≤ q ^ (10 / 19 : ℝ) := by
    have h2_le : (2 : ℝ) ≤ q ^ (1 / 19 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq_ge (by norm_num : (0 : ℝ) ≤ 1 / 19)
      rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (19 : ℕ) * (1 / 19 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    calc betaTwo 135 ≤ (2 : ℝ) ^ (10 : ℕ) := hbeta135_lt.le
      _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
      _ ≤ (q ^ (1 / 19 : ℝ)) ^ (10 : ℝ) := Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
      _ = q ^ (10 / 19 : ℝ) := by rw [← Real.rpow_mul hqpos.le]; norm_num
  have hch1 : (Nat.choose S_card m_hit : ℝ) ≤
      ∑ j ∈ Finset.range (m_hit + 1), (2 : ℝ) ^ j * (Nat.choose S_card j : ℝ) := by
    have hmem : m_hit ∈ Finset.range (m_hit + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hterm : (Nat.choose S_card m_hit : ℝ) ≤ (2 : ℝ) ^ m_hit * (Nat.choose S_card m_hit : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
    exact hterm.trans (Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ j * (Nat.choose S_card j : ℝ))
      (fun j _ ↦ by positivity) hmem)
  have hch2 := sum_two_pow_mul_choose_le_betaTwo_of_le hm_hit_pos (by norm_num : (2 : ℝ) ≤ 135) hratio_bad
  have hmhit_le_nR : (m_hit : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmhit_le_n
  have hmhit_le_DvR : (m_hit : ℝ) ≤ (D_v : ℝ) := by exact_mod_cast hmhit_le_Dv
  have hpow_le : (betaTwo 135) ^ m_hit ≤ q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) := by
    calc (betaTwo 135) ^ m_hit
        ≤ (q ^ (10 / 19 : ℝ)) ^ m_hit := pow_le_pow_left₀ (betaTwo_pos (by norm_num)).le hbeta135_q m_hit
      _ = q ^ ((10 / 19 : ℝ) * (m_hit : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ (10 / 19 : ℝ)) m_hit, ← Real.rpow_mul hqpos.le]
      _ ≤ q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hmhit_le_DvR])
  calc (Nat.choose S_card m_hit : ℝ)
      ≤ ((m_hit : ℝ) + 1) * (betaTwo 135) ^ m_hit := hch1.trans hch2
    _ ≤ ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) :=
        mul_le_mul (by linarith only [hmhit_le_nR]) hpow_le
          (pow_nonneg (betaTwo_pos (by norm_num)).le _) (by positivity)

set_option maxHeartbeats 4000000 in
/-- Pure real-algebra step bounding `Nat.choose S_card m_hit` via `betaTwo 10000 < 2 ^ 16 ≤ q ^ (16 / 19)`
for the inactive-`a₁` MDS count in Sum 3. -/
lemma sum3_collisions_choose_algebra {q : ℝ} (hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    {n D_v S_card m_hit : ℕ} (hm_hit_pos : 1 ≤ m_hit) (hmhit_le_n : m_hit ≤ n)
    (hmhit_le_Dv : m_hit ≤ D_v) (hScand_le_n : S_card ≤ n) (hmhit_lo : n ≤ 10000 * m_hit) :
    (Nat.choose S_card m_hit : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((16 / 19 : ℝ) * (D_v : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hratio_bad : (S_card : ℝ) / (m_hit : ℝ) ≤ 10000 := by
    rw [div_le_iff₀ (by exact_mod_cast hm_hit_pos)]
    have hSc_R : (S_card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hScand_le_n
    have hmhit_R : (n : ℝ) ≤ 10000 * (m_hit : ℝ) := by exact_mod_cast hmhit_lo
    linarith only [hSc_R, hmhit_R]
  have hbeta10000_lt : betaTwo 10000 < (2 : ℝ) ^ (16 : ℕ) := by
    have h1 := betaTwo_lt_two_mul_exp (by norm_num : (1 : ℝ) < 10000)
    have h2 := Real.exp_one_lt_d9
    nlinarith only [h1, h2]
  have hbeta10000_q : betaTwo 10000 ≤ q ^ (16 / 19 : ℝ) := by
    have h2_le : (2 : ℝ) ≤ q ^ (1 / 19 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq_ge (by norm_num : (0 : ℝ) ≤ 1 / 19)
      rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (19 : ℕ) * (1 / 19 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    calc betaTwo 10000 ≤ (2 : ℝ) ^ (16 : ℕ) := hbeta10000_lt.le
      _ = (2 : ℝ) ^ (16 : ℝ) := (Real.rpow_natCast 2 16).symm
      _ ≤ (q ^ (1 / 19 : ℝ)) ^ (16 : ℝ) := Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
      _ = q ^ (16 / 19 : ℝ) := by rw [← Real.rpow_mul hqpos.le]; norm_num
  have hch1 : (Nat.choose S_card m_hit : ℝ) ≤
      ∑ j ∈ Finset.range (m_hit + 1), (2 : ℝ) ^ j * (Nat.choose S_card j : ℝ) := by
    have hmem : m_hit ∈ Finset.range (m_hit + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hterm : (Nat.choose S_card m_hit : ℝ) ≤ (2 : ℝ) ^ m_hit * (Nat.choose S_card m_hit : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
    exact hterm.trans (Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ j * (Nat.choose S_card j : ℝ))
      (fun j _ ↦ by positivity) hmem)
  have hch2 := sum_two_pow_mul_choose_le_betaTwo_of_le hm_hit_pos (by norm_num : (2 : ℝ) ≤ 10000) hratio_bad
  have hmhit_le_nR : (m_hit : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmhit_le_n
  have hmhit_le_DvR : (m_hit : ℝ) ≤ (D_v : ℝ) := by exact_mod_cast hmhit_le_Dv
  have hpow_le : (betaTwo 10000) ^ m_hit ≤ q ^ ((16 / 19 : ℝ) * (D_v : ℝ)) := by
    calc (betaTwo 10000) ^ m_hit
        ≤ (q ^ (16 / 19 : ℝ)) ^ m_hit := pow_le_pow_left₀ (betaTwo_pos (by norm_num)).le hbeta10000_q m_hit
      _ = q ^ ((16 / 19 : ℝ) * (m_hit : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ (16 / 19 : ℝ)) m_hit, ← Real.rpow_mul hqpos.le]
      _ ≤ q ^ ((16 / 19 : ℝ) * (D_v : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hmhit_le_DvR])
  calc (Nat.choose S_card m_hit : ℝ)
      ≤ ((m_hit : ℝ) + 1) * (betaTwo 10000) ^ m_hit := hch1.trans hch2
    _ ≤ ((n : ℝ) + 1) * q ^ ((16 / 19 : ℝ) * (D_v : ℝ)) :=
        mul_le_mul (by linarith only [hmhit_le_nR]) hpow_le
          (pow_nonneg (betaTwo_pos (by norm_num)).le _) (by positivity)

end ChowlaAndTwinPrimeOverFqT
end

/- FarQT -/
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
/-- The odd part of a shift can translate the derivative coefficient at
infinity. This change of variable is a translation within the original
coefficient space, also for shifts of degree approaching n. -/
lemma far_shift_mem {F : Type*} [Field F] [CharP F 2]
    {m : ℕ} (hm : 1 ≤ m) {r₀ M B : F[X]} (hM : M.Monic)
    (hB : B ∈ Bset' F m) (hr₀ : r₀.degree < ((M.natDegree + m : ℕ) : WithBot ℕ)) :
    oddPart (r₀ /ₘ M) + B ∈ Bset' F m := by
  have hq : (r₀ /ₘ M).natDegree < m := by
    rw [Polynomial.natDegree_divByMonic _ hM]
    by_cases he : r₀ = 0
    · rw [he, Polynomial.natDegree_zero]; omega
    rw [Polynomial.degree_eq_natDegree he, Nat.cast_lt] at hr₀
    omega
  have hodd : (oddPart (r₀ /ₘ M)).degree < ((m / 2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_oddPart]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  by_cases he : Even m
  · have hb : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB
    simp only [Bset', he, ↓reduceIte, Set.mem_ofPred_eq]
    exact Polynomial.degree_add_le _ _ |>.trans_lt (max_lt hodd hb)
  · have hb : B ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hB
    have hk : m / 2 = (m-1) / 2 := by
      rcases Nat.not_even_iff_odd.mp he with ⟨i, hi⟩; omega
    have hlt : (oddPart (r₀ /ₘ M)).degree < B.degree := by
      rw [Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2, ← hk]; exact hodd
    simp only [Bset', he, ↓reduceIte]
    exact ⟨hb.1.add_of_right hlt, (Polynomial.natDegree_add_eq_right_of_degree_lt hlt).trans hb.2⟩

set_option maxHeartbeats 4000000 in
lemma sum3_QT2_props {F : Type*} [Field F] [CharP F 2]
    {m : ℕ} (hm : 1 ≤ m) {r₀ M B a₁ Bsrc : F[X]}
    (hM : M.Monic) (hB : B ∈ Bset' F m) (ha₁ : a₁ ∈ A1set' F m)
    (hB_ne : B ≠ 0)
    (hr₀_lt_m : r₀.degree < ((M.natDegree + m : ℕ) : WithBot ℕ))
    (hBsrc : Bsrc ∈ Bset' F m)
    (hshift : oddPart (r₀ /ₘ M) + Bsrc = B) :
    let r := r₀ + M * fibreRep' m Bsrc a₁
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    r.Monic ∧ r.natDegree = M.natDegree + m ∧
    Q_T2 = Polynomial.derivative (M * (r₀ %ₘ M)) + M ^ 2 * B.comp (Polynomial.X ^ 2) ∧
    Q_u ≠ 0 ∧
    Q_u.natDegree = M.natDegree + B.natDegree ∧
    (if Even (r.natDegree - M.natDegree) then
        (r.natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree + 1 else 0) =
      (if Even m then m / 2 - B.natDegree else 0) := by
  dsimp only
  set u := fibreRep' m Bsrc a₁
  have hu_mem : u ∈ monicOfDegree F m := fibreRep'_mem_monicOfDegree hm hBsrc ha₁
  have hMu_mem : M * u ∈ monicOfDegree F (M.natDegree + m) :=
    ⟨hM.mul hu_mem.1, by rw [Polynomial.natDegree_mul hM.ne_zero hu_mem.1.ne_zero, hu_mem.2]⟩
  have hr₀_lt_Mu : r₀.degree < (M * u).degree := by
    rw [Polynomial.degree_eq_natDegree hMu_mem.1.ne_zero, hMu_mem.2]; exact hr₀_lt_m
  have hr_mon : (r₀ + M * u).Monic := hMu_mem.1.add_of_right hr₀_lt_Mu
  have hr_deg : (r₀ + M * u).natDegree = M.natDegree + m := by
    rw [Polynomial.natDegree_add_eq_right_of_degree_lt hr₀_lt_Mu, hMu_mem.2]
  have hQT2_eq : M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u) =
      Polynomial.derivative (M * (r₀ %ₘ M)) + M ^ 2 * B.comp (Polynomial.X ^ 2) := by
    have h1 : M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u) =
        Polynomial.derivative (M * (r₀ + M * u)) := by
      rw [Polynomial.derivative_mul]; ring
    have hder (v : F[X]) : Polynomial.derivative (M ^ 2 * v) = M ^ 2 * Polynomial.derivative v := by
      rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
    have hsplit : r₀ + M * u = r₀ %ₘ M + M * (r₀ /ₘ M + u) := by
      rw [mul_add, ← add_assoc, Polynomial.modByMonic_add_div]
    rw [h1, hsplit, mul_add, map_add,
      show M * (M * (r₀ /ₘ M + u)) = M ^ 2 * (r₀ /ₘ M + u) by ring, hder,
      derivative_eq_oddPart_comp_sq (r₀ /ₘ M + u), oddPart_add, oddPart_fibreRep', hshift]
  -- Compute degree of `M ^ 2 * B.comp (X ^ 2)` vs `derivative (M * (r₀ %ₘ M))`!
  have hBcomp_ne : B.comp (Polynomial.X ^ 2) ≠ 0 := by
    intro h0
    have := congrArg (fun p : F[X] ↦ p.coeff (2 * B.natDegree)) h0
    rw [coeff_comp_X_sq, Polynomial.coeff_zero] at this
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)] at this
    exact Polynomial.leadingCoeff_ne_zero.mpr hB_ne (Polynomial.coeff_natDegree.symm.trans this)
  have hBcomp_deg : (B.comp (Polynomial.X ^ 2)).natDegree = 2 * B.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]; ring
  have hmain_ne : M ^ 2 * B.comp (Polynomial.X ^ 2) ≠ 0 :=
    mul_ne_zero (hM.pow 2).ne_zero hBcomp_ne
  have hmain_deg : (M ^ 2 * B.comp (Polynomial.X ^ 2)).natDegree = 2 * (M.natDegree + B.natDegree) := by
    rw [Polynomial.natDegree_mul (hM.pow 2).ne_zero hBcomp_ne, hM.natDegree_pow, hBcomp_deg]; ring
  have hrem_lt : (Polynomial.derivative (M * (r₀ %ₘ M))).degree < (M ^ 2 * B.comp (Polynomial.X ^ 2)).degree := by
    rw [Polynomial.degree_eq_natDegree hmain_ne, hmain_deg]
    by_cases hd0 : Polynomial.derivative (M * (r₀ %ₘ M)) = 0
    · rw [hd0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hMr_ne : M * (r₀ %ₘ M) ≠ 0 := fun h0 ↦ hd0 (by rw [h0, map_zero])
      have hr₀_ne : (r₀ %ₘ M) ≠ 0 := fun h0 ↦ hMr_ne (by rw [h0, mul_zero])
      have hMr_deg_ne : (M * (r₀ %ₘ M)).natDegree ≠ 0 := by
        intro h0
        apply hd0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      have hlt1 := Polynomial.natDegree_derivative_lt hMr_deg_ne
      rw [Polynomial.natDegree_mul hM.ne_zero hr₀_ne] at hlt1
      rw [Polynomial.degree_eq_natDegree hd0, Nat.cast_lt]
      have hrem := Polynomial.degree_modByMonic_lt r₀ hM
      rw [Polynomial.degree_eq_natDegree hr₀_ne, Polynomial.degree_eq_natDegree hM.ne_zero, Nat.cast_lt] at hrem
      omega
  have hQT2_ne : (M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u)) ≠ 0 := by
    rw [hQT2_eq]
    intro h0
    have hdeg := Polynomial.degree_add_eq_right_of_degree_lt hrem_lt
    rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hmain_ne] at hdeg
    exact absurd hdeg (WithBot.bot_ne_coe)
  have hQT2_natDeg : (M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u)).natDegree =
      2 * (M.natDegree + B.natDegree) := by
    rw [hQT2_eq, Polynomial.natDegree_add_eq_right_of_degree_lt hrem_lt, hmain_deg]
  set Q_u := evenPart (M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u))
  have hQu_comp : Q_u.comp (Polynomial.X ^ 2) =
      M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u) :=
    (Q_T2_eq_evenPart_comp_X_sq (r₀ + M * u) M).symm
  have hQu_ne : Q_u ≠ 0 := fun h0 ↦ hQT2_ne (by rw [← hQu_comp, h0, Polynomial.zero_comp])
  have hQu_deg : Q_u.natDegree = M.natDegree + B.natDegree := by
    have h1 : (Q_u.comp (Polynomial.X ^ 2)).natDegree = 2 * Q_u.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]; ring
    rw [hQu_comp, hQT2_natDeg] at h1; omega
  have heinf_eq : (if Even ((r₀ + M * u).natDegree - M.natDegree) then
        ((r₀ + M * u).natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree + 1 else 0) =
      (if Even m then m / 2 - B.natDegree else 0) := by
    rw [hr_deg, Nat.add_sub_cancel_left, hQu_deg]
    by_cases he : Even m
    · simp only [he, ↓reduceIte]
      have hB_lt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      rcases he with ⟨k, hk⟩; omega
    · simp only [he, ↓reduceIte]
  exact ⟨hr_mon, hr_deg, hQT2_eq, hQu_ne, hQu_deg, heinf_eq⟩

end ChowlaAndTwinPrimeOverFqT
end

/- FarCollision -/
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

variable {F : Type*} [Field F] [CharP F 2]

set_option maxHeartbeats 4000000 in
noncomputable def farRoots (h : F[X]) : Finset (AlgebraicClosure F) :=
  ((h.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.image fun t => t ^ 2)

set_option maxHeartbeats 4000000 in
noncomputable def farTarget (A D : F[X]) (β : AlgebraicClosure F) : AlgebraicClosure F :=
  let ι := algebraMap F (AlgebraicClosure F)
  (Polynomial.derivative (D * A)).eval₂ ι (sqrtL β) / (D.eval₂ ι (sqrtL β)) ^ 2

set_option maxHeartbeats 4000000 in
noncomputable def farHits (h A D B : F[X]) : ℕ :=
  ((farRoots h).filter fun β =>
    B.eval₂ (algebraMap F (AlgebraicClosure F)) β = farTarget A D β).card

set_option maxHeartbeats 4000000 in
/-- A pole that is also a zero of the shift forces a prescribed value on
the variable derivative coefficient. Count only the actual coincidences. -/
lemma far_collision_count {h A D B Q G R T : F[X]}
    (hh : h ≠ 0) (hG : G.Monic) (hQ : Q ≠ 0)
    (hfac : G * R = Polynomial.C Q.leadingCoeff⁻¹ * Q)
    (hQT : Q.comp (Polynomial.X ^ 2) =
        Polynomial.derivative (D * A) + D ^ 2 * B.comp (Polynomial.X ^ 2))
    (hnz : ∀ β ∈ (G.map (algebraMap F (AlgebraicClosure F))).roots.toFinset,
        D.eval₂ (algebraMap F (AlgebraicClosure F)) (sqrtL β) ≠ 0) :
    let ι := algebraMap F (AlgebraicClosure F)
    (((G.map ι).roots.toFinset.filter fun β => T.eval₂ ι β ≠ 0).filter
      fun β => h.eval₂ ι (sqrtL β) = 0).card ≤ farHits h A D B := by
  let ι := algebraMap F (AlgebraicClosure F)
  refine Finset.card_le_card ?_
  intro β hβ
  obtain ⟨hβ',hhβ⟩ := Finset.mem_filter.mp hβ
  have hβG := (Finset.mem_filter.mp hβ').1
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · refine Finset.mem_image.mpr ⟨sqrtL β, ?_, sqrtL_sq β⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff ι.injective).mpr hh)).mpr
    rw [Polynomial.IsRoot, Polynomial.eval_map]; exact hhβ
  · have heG : G.eval₂ ι β = 0 := by
      rw [← Polynomial.eval_map]
      exact (Polynomial.mem_roots (hG.map ι).ne_zero).mp (Multiset.mem_toFinset.mp hβG)
    have heQ : Q.eval₂ ι β = 0 := by
      have he := congrArg (Polynomial.eval₂ ι β) hfac
      rw [Polynomial.eval₂_mul, heG, zero_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C] at he
      exact (mul_eq_zero.mp he.symm).resolve_left
        ((map_ne_zero_iff ι ι.injective).mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ)))
    have he := congrArg (Polynomial.eval₂ ι (sqrtL β)) hQT
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq, heQ,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_comp,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq] at he
    apply (eq_div_iff (pow_ne_zero 2 (hnz β hβG))).mpr
    rw [mul_comm]
    exact (CharTwo.add_eq_zero.mp he.symm).symm

set_option maxHeartbeats 4000000 in
omit [CharP F 2] in
lemma farRoots_card (h : F[X]) : (farRoots h).card ≤ h.natDegree := by
  unfold farRoots
  exact (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)

end ChowlaAndTwinPrimeOverFqT
end
