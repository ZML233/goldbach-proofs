import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedM1
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedDivisor
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarAP
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedT3
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarCounts

/- RedCost -/
section
/-!
The shift can change only the Euler factors at primes dividing it. At radius
`√q` these exceptional factors each cost at most two, and there are at most
`deg h` of them. The field-size threshold absorbs this into the power saving.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Filter UniqueFactorizationMonoid
open scoped Classical Polynomial

variable {F : Type} [Field F]

private lemma exceptional_card {h : F[X]} (hh : h ≠ 0) (s : Finset (primes F)) :
    (s.filter (fun P : primes F => (P : F[X]) ∣ h)).card ≤ h.natDegree := by
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (normalizedFactors_card_le hh))
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro P hp
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_normalizedFactors_of_dvd hh P.2.2 (Finset.mem_filter.mp hp).2
  have he := Polynomial.eq_of_monic_of_associated P.2.1 (monic_of_mem_normalizedFactors hQ) hPQ
  rw [Finset.mem_coe, Multiset.mem_toFinset, he]
  exact hQ

theorem redCost_two (F : Type) [Field F] [Finite F] (hq : 4 ≤ Nat.card F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : F[X], h ≠ 0 →
      redCost h (Real.sqrt (Nat.card F)) ≤ C * 2^h.natDegree := by
  let q : ℝ := Nat.card F
  let r := Real.sqrt q
  have hq4 : 4 ≤ q := by dsimp [q]; exact_mod_cast hq
  have hr0 : 0 ≤ r := Real.sqrt_nonneg q
  have hr2 : 2 ≤ r := by
    calc (2:ℝ) = Real.sqrt 4 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num), Real.sqrt_nonneg 4]
      _ ≤ r := Real.sqrt_le_sqrt hq4
  have hr_sq : r ^ 2 = q := Real.sq_sqrt (by linarith)
  have hrq : r < Nat.card F := by
    change r < q
    nlinarith
  have hdiff (P : primes F) :
      r ^ (P : F[X]).natDegree ≤ ‖P‖ - r ^ (P : F[X]).natDegree := by
    have hrP : 2 ≤ r ^ (P : F[X]).natDegree := hr2.trans
      (le_self_pow₀ (by linarith) (primes_natDegree_pos P).ne')
    change _ ≤ ‖(P : F[X])‖ - _
    rw [norm_eq_pow_natDegree (primes_ne_zero P)]
    change _ ≤ q ^ (P : F[X]).natDegree - _
    rw [← hr_sq, ← pow_mul, mul_comm 2, pow_mul]
    nlinarith
  have hpos (P : primes F) : 0 < ‖P‖ - r ^ (P : F[X]).natDegree :=
    lt_of_lt_of_le (pow_pos (by linarith : 0 < r) _) (hdiff P)
  have hnn (h : F[X]) (P : primes F) : 0 ≤ eulerTail h r P := by
    have hp := hpos P
    have hp1 : 0 < ‖P‖ - 1 := sub_pos.mpr (one_lt_norm_primes P)
    unfold eulerTail
    split <;> positivity
  let e := eulerTail (1 : F[X]) r
  have hsum : Summable e := summable_eulerTail one_ne_zero hr0 hrq
  refine ⟨Real.exp (∑' P, e P), Real.exp_pos _, fun h hh => ?_⟩
  have hmul : Multipliable (fun P : primes F => 1 + eulerTail h r P) :=
    multipliable_one_add_of_summable (summable_eulerTail hh hr0 hrq).norm
  have hlim := hmul.hasProd
  rw [HasProd, SummationFilter.unconditional_filter] at hlim
  refine le_of_tendsto hlim (Eventually.of_forall fun s => ?_)
  have hpoint (P : primes F) :
      1 + eulerTail h r P ≤ Real.exp (e P) * (if (P : F[X]) ∣ h then 2 else 1) := by
    have hbase : 1 + e P ≤ Real.exp (e P) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    have hbase' : 0 ≤ e P := hnn _ _
    by_cases hd : (P : F[X]) ∣ h
    · rw [ite_eq_left hd, eulerTail, ite_eq_left hd]
      have ht := (div_le_one (hpos P)).mpr (hdiff P)
      linarith
    · have he : ¬ (P : F[X]) ∣ 1 := fun h1 => P.2.2.not_isUnit (isUnit_of_dvd_one h1)
      have ht : eulerTail h r P = e P := by simp [e, eulerTail, hd, he]
      rw [ite_eq_right hd, mul_one, ht]; exact hbase
  calc (∏ P ∈ s, (1 + eulerTail h r P))
      ≤ ∏ P ∈ s, (Real.exp (e P) * (if (P : F[X]) ∣ h then 2 else 1)) :=
        Finset.prod_le_prod₀ (fun P _ => by linarith [hnn h P]) (fun P _ => hpoint P)
    _ = Real.exp (∑ P ∈ s, e P) * 2^(s.filter fun P : primes F => (P : F[X]) ∣ h).card := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.prod_filter, Finset.prod_const]
    _ ≤ Real.exp (∑' P, e P) * 2^h.natDegree :=
      mul_le_mul (Real.exp_le_exp.mpr (hsum.sum_le_tsum s (fun P _ => hnn _ _)))
        (pow_le_pow_right₀ (by norm_num) (exceptional_card hh s)) (by positivity) (by positivity)

lemma absorb_two_power {q : ℝ} (hq : 2^19 ≤ q) (n : ℕ) :
    2 ^ n * q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) ≤ q ^ ((1 - 1/25 : ℝ) * (n : ℝ)) := by
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h2 : 2 ≤ q ^ (1 / 19 : ℝ) := by
    calc (2:ℝ) = ((2:ℝ)^19) ^ (1/19 : ℝ) := by
          rw [← Real.rpow_natCast_mul (by norm_num)]
          norm_num
      _ ≤ q ^ (1 / 19 : ℝ) := Real.rpow_le_rpow (by positivity) hq (by norm_num)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 n)
    (Real.rpow_nonneg hq0.le _)).trans ?_
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
  exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])

end ChowlaAndTwinPrimeOverFqT
end

/- RedVaughanI -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/VaughanT1T2.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for the pinned compiler and library, with bounds uniform in the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial



/-! ## §1. Type-I sums `T₁` and `T₂` versus `M₁` -/

section TypeISums

private lemma vaughan_moebius_norm {F : Type*} [Field F] {a : F[X]} (ha : a.Monic) :
    |(moebius a : ℝ)| ≤ 1 := by
  by_cases h : ∃ s : Finset (primes F), a = ∏ P ∈ s, (P : F[X])
  · obtain ⟨s, rfl⟩ := h
    rw [moebius_prod_primes s]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [moebius_eq_zero_of_not_prod_primes ha h, Int.cast_zero, abs_zero]
    exact zero_le_one

/-- Reindexing `T₁`: swapping summation over `f ∈ ℳ_n` and low-degree divisors `a ∣ f`
(`deg a ≤ L`), then shifting `g = f + h`. -/
private lemma T1_eq_sum_ap {F : Type*} [Field F] [Finite F]
    {h : F[X]} {n L : ℕ} (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (vonMangoldt (f + h) : ℤ) =
      ∑ da ∈ Finset.range (L + 1),
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          moebius a * ((n - da : ℕ) : ℤ) *
            ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
              (vonMangoldt g : ℤ) := by
  have h1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (vonMangoldt (f + h) : ℤ) =
      ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        ∑ da ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f),
            moebius a * ((n - da : ℕ) : ℤ) * (vonMangoldt (f + h) : ℤ) := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Set.Finite.mem_toFinset] at hf
    rw [vonMangoldtLe, Finset.sum_mul]
    have hbiU : (monicDivisors f).filter (fun a ↦ a.natDegree ≤ L) =
        (Finset.range (L + 1)).biUnion
          (fun da ↦ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f)) := by
      ext a
      simp only [Finset.mem_filter, mem_monicDivisors hf.1.ne_zero, Finset.mem_biUnion,
        Finset.mem_range, Set.Finite.mem_toFinset, monicOfDegree, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨ha_m, ha_dvd⟩, ha_le⟩
        exact ⟨a.natDegree, Nat.lt_succ_of_le ha_le, ⟨ha_m, rfl⟩, ha_dvd⟩
      · rintro ⟨da, hda, ⟨ha_m, rfl⟩, ha_dvd⟩
        exact ⟨⟨ha_m, ha_dvd⟩, Nat.lt_succ_iff.mp hda⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (L + 1)) : Set ℕ)
        (fun da ↦ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f)) := by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
        Set.mem_ofPred_eq] at ha₁ ha₂
      exact hne (ha₁.1.2.symm.trans ha₂.1.2)
    rw [hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun da _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree, Set.mem_ofPred_eq] at ha
    rw [natDegree_div_of_dvd hf.1.ne_zero ha.1.1.ne_zero ha.2, hf.2, ha.1.2]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun da _ ↦ ?_
  have hswap : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f),
          moebius a * ((n - da : ℕ) : ℤ) * (vonMangoldt (f + h) : ℤ) =
      ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ f),
          moebius a * ((n - da : ℕ) : ℤ) * (vonMangoldt (f + h) : ℤ) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij (fun f ↦ f + h) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro f hf
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hf ⊢
    exact ⟨add_mem_monicOfDegree_aux hf.1 hh, by simpa using hf.2⟩
  · intro f₁ _ f₂ _ hEq
    exact add_right_cancel hEq
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hg
    have hneg : (-h).degree < n := by rwa [Polynomial.degree_neg]
    refine ⟨g - h, ?_, sub_add_cancel g h⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    rw [sub_eq_add_neg]
    exact ⟨add_mem_monicOfDegree_aux hg.1 hneg, by rw [← sub_eq_add_neg]; exact hg.2⟩

set_option maxHeartbeats 750000 in
/-- **Type-I bound for `T₁`**: for any finite field `F`, any `h : F[X]`, and any `n, L : ℕ` with
`1 ≤ n`, `L ≤ n`, and `h.degree < n`,
`|T₁ - M₁| ≤ (n + 1)^3 * |F|^(n / 2 + L)`. -/
theorem T1_sub_M1Term_le {F : Type} [Field F] [Fintype F]
    {h : F[X]} {n L : ℕ} (hn : 1 ≤ n) (hL : L ≤ n) (hh : h.degree < n) :
    |((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (vonMangoldt (f + h) : ℤ) : ℤ) : ℝ) -
      M1Term (F := F) L n h| ≤
      ((n + 1 : ℕ) : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2 + (L : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)) : 1 ≤ Fintype.card F)
  have hq_rpow_ge1 : (1 : ℝ) ≤ q ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow hq_ge1 (by positivity)
  have hT1_cast : ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (vonMangoldt (f + h) : ℤ) : ℤ) : ℝ) =
      ∑ da ∈ Finset.range (L + 1),
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
            ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
              (vonMangoldt g : ℝ) := by
    rw [T1_eq_sum_ap hh, Int.cast_sum]
    refine Finset.sum_congr rfl fun da hda ↦ ?_
    have hda_le : da ≤ n := by
      have := Finset.mem_range.mp hda
      omega
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    rw [Nat.cast_sub hda_le]
  rw [hT1_cast, M1Term, ← Finset.sum_sub_distrib]
  have hdiff_eq :
      ∑ da ∈ Finset.range (L + 1),
        ((∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (vonMangoldt g : ℝ)) -
         (∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            if IsCoprime a h then
              (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) / (polyTotient a : ℝ) * (Nat.card F : ℝ) ^ n
            else 0)) =
      ∑ da ∈ Finset.range (L + 1),
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
            ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (vonMangoldt g : ℝ)) -
              if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun da _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcardF : (Nat.card F : ℝ) = q := by
      simp only [q, Nat.card_eq_fintype_card]
    rw [hcardF]
    split_ifs <;> ring
  rw [hdiff_eq]
  have hterm_le : ∀ da ∈ Finset.range (L + 1),
      ∀ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
        |(moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
            ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (vonMangoldt g : ℝ)) -
              if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)| ≤
          (n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2) := by
    intro da hda a ha
    rw [Finset.mem_range] at hda
    rw [Set.Finite.mem_toFinset] at ha
    by_cases hsq : Squarefree a
    · have hmu : |(moebius a : ℝ)| ≤ 1 := vaughan_moebius_norm ha.1
      have hnda_nn : (0 : ℝ) ≤ (n : ℝ) - (da : ℝ) := by
        have : (da : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : da ≤ n)
        linarith
      have hnda_le : |(n : ℝ) - (da : ℝ)| ≤ (n : ℝ) := by
        rw [abs_of_nonneg hnda_nn]
        linarith [Nat.cast_nonneg (α := ℝ) da]
      have hinner :
          |(∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
              (vonMangoldt g : ℝ)) -
            if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0| ≤
          (n : ℝ) * q ^ ((n : ℝ) / 2) := by
        by_cases hcop : IsCoprime a h
        · simp only [hcop, ↓reduceIte]
          have hweil := abs_sum_vonMangoldt_ap_sub_le (F := F) ha.1 hsq hcop n hn
          have hda_le_n : (a.natDegree : ℝ) ≤ (n : ℝ) := by
            rw [ha.2]
            exact_mod_cast (by omega : da ≤ n)
          refine hweil.trans ?_
          exact mul_le_mul_of_nonneg_right hda_le_n (Real.rpow_nonneg hq_pos.le _)
        · simp only [hcop, ↓reduceIte, sub_zero]
          have hsum_nn : 0 ≤ ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter
              (fun g ↦ a ∣ (g - h)), (vonMangoldt g : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          rw [abs_of_nonneg hsum_nn]
          have hnc := sum_vonMangoldt_ap_of_not_isCoprime_le (F := F) ha.1 hcop n hn
          calc ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (vonMangoldt g : ℝ)
              ≤ min (a.natDegree : ℝ) (n : ℝ) := hnc
            _ ≤ (n : ℝ) := min_le_right _ _
            _ = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * q ^ ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hq_rpow_ge1 (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul]
      calc |(moebius a : ℝ)| * |(n : ℝ) - (da : ℝ)| *
              |(∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (vonMangoldt g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0|
          ≤ 1 * (n : ℝ) * ((n : ℝ) * q ^ ((n : ℝ) / 2)) := by
            have h1 : |(moebius a : ℝ)| * |(n : ℝ) - (da : ℝ)| ≤ 1 * (n : ℝ) :=
              mul_le_mul hmu hnda_le (abs_nonneg _) zero_le_one
            exact mul_le_mul h1 hinner (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2) := by ring
    · rw [moebius_of_not_squarefree hsq, Int.cast_zero, zero_mul, zero_mul, abs_zero]
      positivity
  calc |∑ da ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (vonMangoldt g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)|
      ≤ ∑ da ∈ Finset.range (L + 1),
          |∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (vonMangoldt g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ da ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            |(moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (vonMangoldt g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ da ∈ Finset.range (L + 1),
          ∑ _a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2) :=
        Finset.sum_le_sum fun da hda ↦ Finset.sum_le_sum fun a ha ↦ hterm_le da hda a ha
    _ ≤ ∑ _da ∈ Finset.range (L + 1), q ^ L * ((n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun da hda ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
          Nat.card_eq_fintype_card, Nat.cast_pow]
        have hda_le : da ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hda)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq_ge1 hda_le) (by positivity)
    _ = ((L + 1 : ℕ) : ℝ) * (q ^ L * ((n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + (L : ℝ)) := by
        have hpow_eq : q ^ ((n : ℝ) / 2) * q ^ L = q ^ ((n : ℝ) / 2 + (L : ℝ)) := by
          rw [← Real.rpow_natCast q L, ← Real.rpow_add hq_pos]
        have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L + 1 ≤ n + 1)
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
        have hpoly : ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
          have hsq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le 2
          calc ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2
              ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 :=
                mul_le_mul hL1_le hsq (sq_nonneg _) (Nat.cast_nonneg _)
            _ = ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
        calc ((L + 1 : ℕ) : ℝ) * (q ^ L * ((n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2)))
            = (((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2) * (q ^ ((n : ℝ) / 2) * q ^ L) := by ring
          _ = (((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2) * q ^ ((n : ℝ) / 2 + (L : ℝ)) := by rw [hpow_eq]
          _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hq_pos.le _)

/-- Symmetry between `T₂(h)` and `T₁(-h)` via the bijection `g = f + h` on `ℳ_n`. -/
lemma T2_eq_T1_neg {F : Type*} [Field F] [Finite F]
    (L n : ℕ) {h : F[X]} (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (vonMangoldt f : ℤ) * vonMangoldtLe L (f + h) =
      ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L g * (vonMangoldt (g + (-h)) : ℤ) := by
  refine Finset.sum_nbij (fun f ↦ f + h) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Set.Finite.mem_toFinset] at hf ⊢
    exact add_mem_monicOfDegree_aux hf hh
  · intro f₁ _ f₂ _ hEq
    exact add_right_cancel hEq
  · intro g hg
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hg
    have hneg : (-h).degree < n := by rwa [Polynomial.degree_neg]
    refine ⟨g + (-h), ?_, neg_add_cancel_right g h⟩
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact add_mem_monicOfDegree_aux hg hneg
  · intro f _
    rw [add_neg_cancel_right, mul_comm]

/-- Sign invariance of `M1Term`: `M1Term L n (-h) = M1Term L n h`. -/
lemma M1Term_neg {F : Type*} [Field F] [Finite F] (L n : ℕ) (h : F[X]) :
    M1Term (F := F) L n (-h) = M1Term (F := F) L n h := by
  unfold M1Term
  refine Finset.sum_congr rfl fun da _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hiff : IsCoprime a (-h) ↔ IsCoprime a h :=
    ⟨fun ⟨s, t, hst⟩ ↦ ⟨s, -t, by linear_combination hst⟩,
     fun ⟨s, t, hst⟩ ↦ ⟨s, -t, by linear_combination hst⟩⟩
  simp only [hiff]

/-- **Type-I bound for `T₂`**: for any finite field `F`, any `h : F[X]`, and any `n, L : ℕ` with
`1 ≤ n`, `L ≤ n`, and `h.degree < n`,
`|T₂ - M₁| ≤ (n + 1)^3 * |F|^(n / 2 + L)`. -/
theorem T2_sub_M1Term_le {F : Type} [Field F] [Fintype F]
    {h : F[X]} {n L : ℕ} (hn : 1 ≤ n) (hL : L ≤ n) (hh : h.degree < n) :
    |((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (vonMangoldt f : ℤ) * vonMangoldtLe L (f + h) : ℤ) : ℝ) -
      M1Term (F := F) L n h| ≤
      ((n + 1 : ℕ) : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2 + (L : ℝ)) := by
  rw [T2_eq_T1_neg L n hh, ← M1Term_neg L n h]
  exact T1_sub_M1Term_le hn hL (by rwa [Polynomial.degree_neg])

end TypeISums

/-! ## §2. Master Symmetric Vaughan reduction at `L = 9 * n / 20` -/

section VaughanReduction

/-- For any `b > 1`, there exists `C ≥ 0` such that `(n + 1)^3 ≤ C * b^n` for all `n : ℕ`. -/
private lemma exists_cube_le_mul_pow {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 ≤ C * b ^ n := by
  have hb0 : 0 ≤ b := by linarith
  have hsqrt_gt : 1 < Real.sqrt b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hb
  obtain ⟨C₀, hC₀, hpow⟩ := exists_sq_le_mul_pow hsqrt_gt
  refine ⟨C₀ ^ 2, sq_nonneg C₀, fun n ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  have hpow_sq : ((Real.sqrt b) ^ n) ^ 2 = b ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb0]
  calc ((n : ℝ) + 1) ^ 3
      ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ h1 (by decide : 3 ≤ 4)
    _ = (((n : ℝ) + 1) ^ 2) ^ 2 := by ring
    _ ≤ (C₀ * (Real.sqrt b) ^ n) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hpow n) 2
    _ = C₀ ^ 2 * ((Real.sqrt b) ^ n) ^ 2 := mul_pow _ _ 2
    _ = C₀ ^ 2 * b ^ n := by rw [hpow_sq]

/-- At `L = 9 * n / 20`, `(n + 1)^3 * q^(n / 2 + L) ≤ C * q^((1 - 1 / 25) * n)` for `q > 1`. -/
lemma cube_mul_rpow_nine_twentieths_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ)) ≤
        C * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
  have hqpos : 0 < q := by linarith
  have hb : 1 < q ^ (1 / 100 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  obtain ⟨C₀, hC₀, hcube⟩ := exists_cube_le_mul_pow hb
  refine ⟨C₀, hC₀, fun n ↦ ?_⟩
  have hdiv_le : ((9 * n / 20 : ℕ) : ℝ) ≤ (9 * (n : ℝ)) / 20 := by
    have hnat : 20 * (9 * n / 20) ≤ 9 * n := Nat.mul_div_le (9 * n) 20
    have hreal : 20 * ((9 * n / 20 : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_le : (n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ) ≤
      (1 - (1 / 25 : ℝ)) * (n : ℝ) - (1 / 100 : ℝ) * (n : ℝ) := by
    linarith
  have hrpow_le : q ^ ((n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ)) ≤
      q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ) - (1 / 100 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le hexp_le
  have hsplit : q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ) - (1 / 100 : ℝ) * (n : ℝ)) =
      q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) * q ^ (-(1 / 100 : ℝ) * (n : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hqpos, neg_mul]
  have hcancel : (q ^ (1 / 100 : ℝ)) ^ n * q ^ (-(1 / 100 : ℝ) * (n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (q ^ (1 / 100 : ℝ)) n, ← Real.rpow_mul hqpos.le,
      ← Real.rpow_add hqpos]
    have : (1 / 100 : ℝ) * (n : ℝ) + -(1 / 100 : ℝ) * (n : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ))
      ≤ (C₀ * (q ^ (1 / 100 : ℝ)) ^ n) *
          (q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) * q ^ (-(1 / 100 : ℝ) * (n : ℝ))) :=
        mul_le_mul (hcube n) (hsplit ▸ hrpow_le) (Real.rpow_nonneg hqpos.le _) (by positivity)
    _ = C₀ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) *
          ((q ^ (1 / 100 : ℝ)) ^ n * q ^ (-(1 / 100 : ℝ) * (n : ℝ))) := by ring
    _ = C₀ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by rw [hcancel, mul_one]

end VaughanReduction

end ChowlaAndTwinPrimeOverFqT
end

/- RedUniform -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/VaughanT1T2.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for the pinned compiler and library, with bounds uniform in the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial



private lemma jointRemainder {F : Type} [Field F] [Finite F] (hq : 2^19 ≤ Nat.card F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.degree < n →
      |(2 * M1Term (F := F) (9 * n / 20) n h -
          ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * (Nat.card F : ℝ) ^ ((1 - 1 / 25 : ℝ) * (n : ℝ)) ∧
      |(region4ATerm (F := F) (9 * n / 20) n h : ℝ)| ≤
        C * (Nat.card F : ℝ) ^ ((1 - 1 / 25 : ℝ) * (n : ℝ)) := by
  let q : ℝ := Nat.card F
  have hq' : 2^19 ≤ q := by dsimp [q]; exact_mod_cast hq
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num) hq'
  have hq0 := zero_lt_one.trans hq1
  obtain ⟨C, hC, hcost⟩ := redCost_two F (by omega)
  obtain ⟨D, hD, hsq⟩ := sq_mul_rpow_nine_twentieths_le hq1
  refine ⟨7*C*D, by positivity, fun n h hh hn => ?_⟩
  obtain ⟨M, hM, heM, hmain⟩ := main_term_sub_singularSeries_le_general hh
  obtain ⟨A, hA, heA, h4A⟩ := region4A_bound hh
  have hMA : A ≤ M := by rw [heM, heA]; rw [heA] at hA; linarith
  have hd : h.natDegree ≤ n := by
    rw [Polynomial.degree_eq_natDegree hh] at hn
    exact (WithBot.coe_lt_coe.mp hn).le
  have hM' : M ≤ 7 * C * 2^n := by
    rw [heM, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hcost h hh).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) hC.le)) (by norm_num)
  have htotal :
      M * ((n : ℝ) + 1)^2 * q ^ ((n : ℝ) - ((9*n/20:ℕ):ℝ) / 2) ≤
        7*C*D * q ^ ((1 - 1/25 : ℝ) * n) := by
    calc _ = M * (((n : ℝ) + 1)^2 * q ^ ((n : ℝ) - ((9*n/20:ℕ):ℝ) / 2)) := by ring
      _ ≤ (7*C*2^n) * (D * q ^ ((1-1/10:ℝ) * n)) :=
        mul_le_mul hM' (hsq n) (by positivity) (by positivity)
      _ = 7*C*D * (2^n * q ^ ((1-1/10:ℝ) * n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_two_power hq' n) (by positivity)
  refine ⟨(hmain n _ (by omega) hn).trans htotal, (h4A n _ hn).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMA (sq_nonneg _))
    (Real.rpow_nonneg hq0.le _)).trans htotal

/-- **Master Symmetric Vaughan Reduction**: for any finite field `F` with `2^19 ≤ |F|` and any nonzero
`h : F[X]`, the twin-prime correlation minus its Hardy–Littlewood main term equals
`region4BTerm (9 * n / 20) n h` up to `O(|F|^((1 - 1 / 25) * n))`. -/
theorem twin_primes_vaughan_reduction {F : Type} [Field F] [Fintype F]
    (hq : 2^19 ≤ Fintype.card F) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.degree < n →
      |((∑' f : monicOfDegree F n,
            (vonMangoldt (f : F[X]) : ℝ) * (vonMangoldt ((f : F[X]) + h) : ℝ)) -
          𝔖_q h * (Fintype.card F : ℝ) ^ n) -
        (region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤
        C * (Fintype.card F : ℝ) ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    simp only [q]
    exact_mod_cast (by omega : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hcard_eq : (Nat.card F : ℝ) = q := by
    simp only [q, Nat.card_eq_fintype_card]
  obtain ⟨C₁, hC₁, hcube⟩ := cube_mul_rpow_nine_twentieths_le hq_gt1
  obtain ⟨C₂, hC₂, hp⟩ := jointRemainder (F := F) (by rwa [Nat.card_eq_fintype_card])
  refine ⟨2 * C₁ + C₂ + C₂ + 1, by linarith, fun n h hh hhdeg ↦ ?_⟩
  obtain ⟨hmain, h4A⟩ := hp n h hh hhdeg
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h0le : (0 : WithBot ℕ) ≤ h.degree := Polynomial.zero_le_degree_iff.mpr hh
    exact not_lt_of_ge h0le hhdeg
  have hL : 9 * n / 20 ≤ n := by omega
  -- Rewrite the `tsum` over `monicOfDegree F n` as the finite sum over `.toFinset`.
  have htsum : (∑' f : monicOfDegree F n, (vonMangoldt (f : F[X]) : ℝ) * (vonMangoldt ((f : F[X]) + h) : ℝ)) =
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldt f : ℤ) * (vonMangoldt (f + h) : ℤ) : ℤ) : ℝ) := by
    let : Fintype (monicOfDegree F n) := (monicOfDegree_finite (F := F) n).fintype
    rw [tsum_fintype]
    have hfin : (∑ f : monicOfDegree F n, (vonMangoldt (f : F[X]) : ℝ) * (vonMangoldt ((f : F[X]) + h) : ℝ)) =
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (vonMangoldt f : ℝ) * (vonMangoldt (f + h) : ℝ) := by
      refine Finset.sum_nbij (fun f : monicOfDegree F n ↦ (f : F[X])) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro f _; exact (Set.Finite.mem_toFinset _).mpr f.2
      · intro f₁ _ f₂ _ hEq; exact Subtype.ext hEq
      · intro f hf
        exact ⟨⟨f, (Set.Finite.mem_toFinset _).mp hf⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    rw [hfin]
    push_cast
    rfl
  -- Apply the Symmetric Vaughan identity and split `T₄ = region4ATerm + region4BTerm`.
  have hvaughan := symmetric_vaughan_identity (F := F) n (9 * n / 20) hhdeg
  rw [T4_eq_region4A_add_region4B (F := F) n (9 * n / 20) h] at hvaughan
  have hvaughanR :
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldt f : ℤ) * (vonMangoldt (f + h) : ℤ) : ℤ) : ℝ) =
        ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            vonMangoldtLe (9 * n / 20) f * (vonMangoldt (f + h) : ℤ) : ℤ) : ℝ) +
        ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldt f : ℤ) * vonMangoldtLe (9 * n / 20) (f + h) : ℤ) : ℝ) -
        (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ)) +
        (region4ATerm (F := F) (9 * n / 20) n h : ℝ) +
        (region4BTerm (F := F) (9 * n / 20) n h : ℝ) := by
    have hc := congrArg (Int.cast (R := ℝ)) hvaughan
    simp only [Int.cast_add, Int.cast_sub] at hc
    rw [hc]
    have hT3cast : ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe (9 * n / 20) f * vonMangoldtLe (9 * n / 20) (f + h) : ℤ) : ℝ) =
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ) := by
      push_cast; rfl
    rw [hT3cast]
    ring
  -- Regroup into the four bounded pieces: `(T₁ - M₁) + (T₂ - M₁) + ((2 M₁ - T₃) - 𝔖_q q^n) + 4A`.
  set E₁ : ℝ := ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      vonMangoldtLe (9 * n / 20) f * (vonMangoldt (f + h) : ℤ) : ℤ) : ℝ) -
    M1Term (F := F) (9 * n / 20) n h
  set E₂ : ℝ := ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (vonMangoldt f : ℤ) * vonMangoldtLe (9 * n / 20) (f + h) : ℤ) : ℝ) -
    M1Term (F := F) (9 * n / 20) n h
  set E₃ : ℝ := (2 * M1Term (F := F) (9 * n / 20) n h -
      ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ)) -
    𝔖_q h * (Nat.card F : ℝ) ^ n
  set E₄ : ℝ := (region4ATerm (F := F) (9 * n / 20) n h : ℝ)
  have hregroup :
      ((∑' f : monicOfDegree F n, (vonMangoldt (f : F[X]) : ℝ) * (vonMangoldt ((f : F[X]) + h) : ℝ)) -
          𝔖_q h * q ^ n) - (region4BTerm (F := F) (9 * n / 20) n h : ℝ) =
        E₁ + E₂ + E₃ + E₄ := by
    rw [htsum, hvaughanR]
    simp only [E₁, E₂, E₃, E₄, hcard_eq]
    ring
  rw [hregroup]
  have hE₁ : |E₁| ≤ C₁ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) :=
    (T1_sub_M1Term_le hn1 hL hhdeg).trans (hcube n)
  have hE₂ : |E₂| ≤ C₁ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) :=
    (T2_sub_M1Term_le hn1 hL hhdeg).trans (hcube n)
  have hE₃ : |E₃| ≤ C₂ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
    simpa only [E₃, hcard_eq] using hmain
  have hE₄ : |E₄| ≤ C₂ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
    simpa only [E₄, hcard_eq] using h4A
  have htri : |E₁ + E₂ + E₃ + E₄| ≤ |E₁| + |E₂| + |E₃| + |E₄| := by
    have h1 := abs_add_le (E₁ + E₂ + E₃) E₄
    have h2 := abs_add_le (E₁ + E₂) E₃
    have h3 := abs_add_le E₁ E₂
    linarith
  have hrpow_nn : 0 ≤ q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := Real.rpow_nonneg hq_pos.le _
  nlinarith



end ChowlaAndTwinPrimeOverFqT
end

/- RedReduction -/
section
namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial



/-- A uniform power saving in the over-diagonal region suffices for the
full weighted estimate with the constants quantified before both the degree
and the shift. -/
theorem twin_primes_of_region4B_bound {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hq : 2^19 ≤ Fintype.card F)
    (h4B : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ h : F[X], h ≠ 0 → h.natDegree < n →
        |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤
          C * (Fintype.card F : ℝ) ^ ((1-δ)*(n : ℝ))) :
    let q := Fintype.card F
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ h : Polynomial F, h ≠ 0 → h.natDegree < n →
        |(∑ f ∈ M n, L f * L (f+h)) - (q : ℝ)^n * S h| ≤
          C * (q : ℝ)^((1-δ)*(n : ℝ)) := by
  intro q M L S
  have he (f : F[X]) : L f = (vonMangoldt f : ℝ) := by
    dsimp only [L]
    split
    · rename_i u
      obtain ⟨k, hp, hi, hk, he⟩ := u.choose_spec
      exact congrArg (Nat.cast (R := ℝ)) ((congrArg vonMangoldt he).trans
        (vonMangoldt_prime_pow ⟨hp, hi⟩ hk)).symm
    · rename_i u
      rw [vonMangoldt_eq_zero, Nat.cast_zero]
      rintro ⟨P, ⟨hp,hi⟩, k, hk, he⟩
      exact u ⟨P, k, hp, hi, hk, he⟩
  have hm (n : ℕ) : M n = (monicOfDegree_finite (F := F) n).toFinset := by
    have hx : M n = FqtBezoutUnitsAndProgressionAvgAux.mon (F := F) n := by
      simp only [M, FqtBezoutUnitsAndProgressionAvgAux.mon, FqtBezoutUnitsAndProgressionAvgAux.low,
        Finset.image_image, Function.comp_def, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hx]
    ext f
    rw [FqtBezoutUnitsAndProgressionAvgAux.mem_mon_iff, Set.Finite.mem_toFinset]
    rfl
  have hs (D : F[X]) : S D = 𝔖_q D := by
    let φ := fun p : F[X] => if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    have hu : Function.mulSupport φ ⊆ primes F := by
      intro P hp
      by_contra h
      exact hp (ite_eq_right h)
    change (∏' p : F[X], φ p) = _
    rw [← tprod_subtype_eq_of_mulSupport_subset hu, 𝔖_q]
    refine tprod_congr fun P => ?_
    have hn : ‖P‖ = (q:ℝ) ^ (P : F[X]).natDegree := by
      change ‖(P : F[X])‖ = _
      rw [norm_eq_pow_natDegree (primes_ne_zero P), Nat.card_eq_fintype_card]
    have hx := one_lt_norm_primes P
    dsimp only [φ]
    rw [ite_eq_left (show (P : F[X]).Monic ∧ Irreducible (P : F[X]) from P.2), ← hn]
    by_cases hd : (P : F[X]) ∣ D
    · rw [ite_eq_left hd, eulerFactor_of_dvd hx (not_not.mpr hd)]
      have h0 : ‖P‖ ≠ 0 := (zero_lt_one.trans hx).ne'
      rw [show 1 - 1 / ‖P‖ = (‖P‖ - 1) / ‖P‖ by rw [sub_div, div_self h0], inv_div]
    · rw [ite_eq_right hd, eulerFactor_of_not_dvd hx hd]
  obtain ⟨δ', C₂, hδ', hC₂, hb⟩ := h4B
  obtain ⟨C₁, hC₁, ha⟩ := twin_primes_vaughan_reduction hq
  let δ := min (1/25 : ℝ) δ'
  have hq1 : 1 ≤ (q:ℝ) := by dsimp [q]; exact_mod_cast (show 1 ≤ Fintype.card F by omega)
  refine ⟨δ, C₁+C₂, lt_min (by norm_num) hδ', add_pos hC₁ hC₂, ?_⟩
  intro n hn h hh hhdeg
  have h₁ := ha n h hh (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hhdeg))
  have h₂ := hb n hn h hh hhdeg
  let E := (region4BTerm (F := F) (9 * n / 20) n h : ℝ)
  have hadj : (∑ f ∈ M n, L f * L (f+h)) =
      ∑' f : monicOfDegree F n, (vonMangoldt (f : F[X]) : ℝ) * (vonMangoldt ((f : F[X])+h) : ℝ) := by
    let : Fintype (monicOfDegree F n) := (monicOfDegree_finite (F := F) n).fintype
    rw [tsum_fintype, hm]
    simp_rw [he]
    exact Finset.sum_subtype _ (fun _ => (Set.Finite.mem_toFinset _))
      (fun f : F[X] => (vonMangoldt f : ℝ) * (vonMangoldt (f+h) : ℝ))
  rw [hadj, hs, mul_comm ((q:ℝ)^n)]
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left (1/25:ℝ) δ') 1) (Nat.cast_nonneg (α:=ℝ) n))) hC₁.le)
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_right (1/25:ℝ) δ') 1) (Nat.cast_nonneg (α:=ℝ) n))) hC₂.le)
  rw [add_mul]
  refine le_trans ?_ (add_le_add h₁' h₂')
  simpa only [sub_zero] using abs_sub_le
    ((∑' f : monicOfDegree F n, (vonMangoldt (f : F[X]) : ℝ) *
      (vonMangoldt ((f : F[X])+h) : ℝ)) - 𝔖_q h * (q:ℝ)^n) E 0

end ChowlaAndTwinPrimeOverFqT
end

/- RedTransport -/
section
/-!
The sum over complementary divisors commutes with a field isomorphism.
This transfers the remaining estimate from the standard Galois fields to
arbitrary finite fields of characteristic two.
-/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Classical Polynomial

section Transport

variable {F K : Type} [Field F] [Field K]

private lemma transport_product (e : F ≃+* K) (s : Finset (primes F)) :
    ∃ t : Finset (primes K), Polynomial.mapEquiv e (∏ P ∈ s, (P : F[X])) =
      (∏ P ∈ t, (P : K[X])) ∧ t.card = s.card := by
  let ι : primes F ↪ primes K :=
    ⟨fun P => ⟨Polynomial.mapEquiv e (P : F[X]),
      (Polynomial.monic_map_iff.mpr P.2.1), P.2.2.map _⟩,
      fun P Q h => Subtype.ext ((Polynomial.mapEquiv e).injective (congrArg Subtype.val h))⟩
  refine ⟨s.map ι, ?_, Finset.card_map ι⟩
  rw [map_prod, Finset.prod_map]
  rfl

private lemma transport_moebius (e : F ≃+* K) {f : F[X]} (hf : f.Monic) :
    moebius f = moebius (Polynomial.mapEquiv e f) := by
  by_cases h : ∃ s : Finset (primes F), f = ∏ P ∈ s, (P : F[X])
  · obtain ⟨s, rfl⟩ := h
    obtain ⟨t, he, hc⟩ := transport_product e s
    rw [he, moebius_prod_primes, moebius_prod_primes, hc]
  · have hm : (Polynomial.mapEquiv e f).Monic := hf.map _
    rw [moebius_eq_zero_of_not_prod_primes hf h, moebius_eq_zero_of_not_prod_primes hm]
    rintro ⟨t, ht⟩
    obtain ⟨s, he, _⟩ := transport_product e.symm t
    refine h ⟨s, ?_⟩
    rw [← he, ← ht]
    exact ((Polynomial.mapEquiv e).symm_apply_apply f).symm

private lemma transport_divisor (e : F ≃+* K) (d f : F[X]) :
    d ∈ monicDivisors f ↔
      Polynomial.mapEquiv e d ∈ monicDivisors (Polynomial.mapEquiv e f) := by
  by_cases hf : f = 0
  · simp [hf, monicDivisors]
  have he := (map_ne_zero_iff _ (Polynomial.mapEquiv e).injective).mpr hf
  rw [mem_monicDivisors hf, mem_monicDivisors he, map_dvd_iff]
  exact and_congr Polynomial.monic_map_iff.symm Iff.rfl

private lemma transport_weight (e : F ≃+* K) {d f : F[X]} (hd : d ∈ monicDivisors f) :
    moebius d * ((f/d).natDegree : ℤ) =
      moebius (Polynomial.mapEquiv e d) *
        (((Polynomial.mapEquiv e f)/(Polynomial.mapEquiv e d)).natDegree : ℤ) := by
  have hf : f ≠ 0 := by
    intro hz
    simp [hz, monicDivisors] at hd
  obtain ⟨hm,hdiv⟩ := (mem_monicDivisors hf).mp hd
  have he := (map_ne_zero_iff _ (Polynomial.mapEquiv e).injective).mpr hf
  have he' := (map_ne_zero_iff _ (Polynomial.mapEquiv e).injective).mpr hm.ne_zero
  rw [transport_moebius e hm, natDegree_div_of_dvd hf hm.ne_zero hdiv,
    natDegree_div_of_dvd he he' ((map_dvd_iff _).mpr hdiv)]
  simp only [Polynomial.mapEquiv_apply, Polynomial.natDegree_map]

theorem region4BTerm_map [Finite F] [Finite K] (e : F ≃+* K) (L n : ℕ) (h : F[X]) :
    region4BTerm L n h = region4BTerm L n (Polynomial.mapEquiv e h) := by
  have hdeg (p : F[X]) : (Polynomial.mapEquiv e p).natDegree = p.natDegree :=
    Polynomial.natDegree_map _
  unfold region4BTerm
  refine Finset.sum_equiv (Polynomial.mapEquiv e).toEquiv ?_ ?_
  · intro f
    simp only [Set.Finite.mem_toFinset, monicOfDegree, Set.mem_ofPred_eq,
      RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hdeg]
    exact and_congr Polynomial.monic_map_iff.symm Iff.rfl
  intro f _
  change _ = ∑ a ∈ (monicDivisors (Polynomial.mapEquiv e f)).filter (fun a => L < a.natDegree),
    ∑ c ∈ (monicDivisors (Polynomial.mapEquiv e f + Polynomial.mapEquiv e h)).filter
        (fun c => L < c.natDegree ∧ n < a.natDegree + c.natDegree),
      moebius a * (((Polynomial.mapEquiv e f) / a).natDegree : ℤ) *
        (moebius c * (((Polynomial.mapEquiv e f + Polynomial.mapEquiv e h) / c).natDegree : ℤ))
  rw [← map_add]
  refine Finset.sum_equiv (Polynomial.mapEquiv e).toEquiv ?_ ?_
  · intro a
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr (transport_divisor e a f) (by rw [← hdeg a]; rfl)
  intro a ha
  refine Finset.sum_equiv (Polynomial.mapEquiv e).toEquiv ?_ ?_
  · intro c
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr (transport_divisor e c (f+h)) ?_
    change _ ↔ L < (Polynomial.mapEquiv e c).natDegree ∧
      n < (Polynomial.mapEquiv e a).natDegree + (Polynomial.mapEquiv e c).natDegree
    rw [hdeg, hdeg]
  intro c hc
  exact congrArg₂ (· * ·) (transport_weight e (Finset.mem_filter.mp ha).1)
    (transport_weight e (Finset.mem_filter.mp hc).1)

end Transport

/-- Transfer the estimate from the standard Galois field at each exponent to
the required statement over every finite field of characteristic two. -/
theorem twin_primes_uniform_transfer
    (hAS : ∀ a : ℕ, 19 ≤ a → VandermondeASBound a)
    (h4B : ∀ {a : ℕ}, 19 ≤ a → VandermondeASBound a →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        ∀ h : (GaloisField 2 a)[X], h ≠ 0 → h.natDegree < n →
          |(region4BTerm (9*n/20) n h : ℝ)| ≤ C * ((2^a:ℕ):ℝ)^((1-δ)*(n:ℝ))) :
    (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 2],
    let q := Fintype.card F
    2^19 ≤ q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ h : Polynomial F, h ≠ 0 → h.natDegree < n →
        |(∑ f ∈ M n, L f * L (f+h)) - (q : ℝ)^n * S h| ≤
          C * (q : ℝ)^((1-δ)*(n : ℝ))) := by
  intro F _ _ _ q hq
  obtain ⟨a, _, ha⟩ := FiniteField.card F 2
  have h19 : 19 ≤ (a:ℕ) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hq.trans_eq ha)
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  let e := (GaloisField.algEquivGaloisFieldOfFintype 2 (a:ℕ) ha).toRingEquiv
  obtain ⟨δ,C,hδ,hC,hbound⟩ := h4B h19 (hAS _ h19)
  refine twin_primes_of_region4B_bound (F := F) hq ⟨δ,C,hδ,hC,?_⟩
  intro n hn h hh hd
  rw [region4BTerm_map e, ha]
  exact hbound n hn _ ((map_ne_zero_iff _ (Polynomial.mapEquiv e).injective).mpr hh)
    ((Polynomial.natDegree_map _).trans_lt hd)

end ChowlaAndTwinPrimeOverFqT
end

/- Conditional -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

theorem uniform_of_pole_estimate
    (hAS : ∀ a : ℕ, 19 ≤ a → VandermondeASBound a) : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 2],
    let q := Fintype.card F
    2^19 ≤ q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ h : Polynomial F, h ≠ 0 → h.natDegree < n →
        |(∑ f ∈ M n, L f * L (f+h)) - (q : ℝ)^n * S h| ≤
          C * (q : ℝ)^((1-δ)*(n : ℝ))) := by
  exact twin_primes_uniform_transfer hAS (@region4BTerm_bound_of_vandermonde_bound)

end ChowlaAndTwinPrimeOverFqT
end
