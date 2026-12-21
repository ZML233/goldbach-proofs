import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import Conjectures.TwinPrimes.OddtwinBoxMinimumTube

/-!
Uniform vanishing of the high-factor-count tail (`2 ^ ω(X) > κ⁻¹ ^ 96`) in rough
squarefree affine polynomial sums over odd-order finite fields, via `TubeSieve.two_bound`.
-/

namespace OddtwinEightTail

open Finset Polynomial UniqueFactorizationMonoid FqtShort TubeSieve
open scoped Classical

noncomputable section

/-! ## Section 1: Pure Integer-Power Bound & Double-Counting Pigeonhole -/

lemma two_pow_le_eight_mul_pow {κ : ℝ} (hκ : 0 < κ) {w : ℕ}
    (hbig : (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ w) :
    (2 : ℝ) ^ w ≤ 8 * κ ^ 12 * (8 : ℝ) ^ ((3 * w) / 8) := by
  have h1 : (1 : ℝ) ≤ (κ ^ 12) ^ 8 * (2 : ℝ) ^ w := by
    have hinv : (κ ^ 12) ^ 8 * (κ⁻¹ ^ 12) ^ 8 = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hκ.ne', one_pow, one_pow]
    have hpos : 0 < (κ ^ 12) ^ 8 := pow_pos (pow_pos hκ 12) 8
    have hlt := mul_lt_mul_of_pos_left hbig hpos
    linarith
  have hdeg : 3 * w ≤ 8 * ((3 * w) / 8 + 1) := by omega
  have hpow : ((2 : ℝ) ^ w) ^ 8 ≤ (8 * κ ^ 12 * (8 : ℝ) ^ ((3 * w) / 8)) ^ 8 := by
    calc
      ((2 : ℝ) ^ w) ^ 8 = 1 * ((2 : ℝ) ^ w) ^ 8 := (one_mul _).symm
      _ ≤ ((κ ^ 12) ^ 8 * (2 : ℝ) ^ w) * ((2 : ℝ) ^ w) ^ 8 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (κ ^ 12) ^ 8 * (2 : ℝ) ^ (9 * w) := by
            rw [mul_assoc]
            congr 1
            rw [← pow_mul, ← pow_add, show w + w * 8 = 9 * w by ring]
      _ = (κ ^ 12) ^ 8 * (8 : ℝ) ^ (3 * w) := by
            congr 1
            rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul,
              show 3 * (3 * w) = 9 * w by ring]
      _ ≤ (κ ^ 12) ^ 8 * (8 : ℝ) ^ (8 * ((3 * w) / 8 + 1)) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hdeg) (by positivity)
      _ = (8 * κ ^ 12 * (8 : ℝ) ^ ((3 * w) / 8)) ^ 8 := by
            rw [mul_add, mul_one, pow_add, mul_comm 8 ((3 * w) / 8), pow_mul, mul_pow, mul_pow]
            ring
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) hpow

lemma exists_small_subset {α : Type*} [DecidableEq α] (s : Finset α) (deg : α → ℕ)
    (r : ℕ) (hr : r ≤ s.card) :
    ∃ t ∈ s.powersetCard r, s.card * (∑ x ∈ t, deg x) ≤ r * (∑ x ∈ s, deg x) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩, by simp⟩
  have hscard_pos : 1 ≤ s.card := hrpos.trans_le hr
  have hne : (s.powersetCard r).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact Nat.choose_pos hr
  have hfib : ∀ x ∈ s, ((s.powersetCard r).filter fun t => x ∈ t).card =
      (s.card - 1).choose (r - 1) := by
    intro x hx
    rw [← card_erase_of_mem hx, ← card_powersetCard]
    refine card_bij (fun t _ => t.erase x) ?_ ?_ ?_
    · intro t ht
      obtain ⟨htp, hxt⟩ := mem_filter.mp ht
      obtain ⟨hts, htc⟩ := mem_powersetCard.mp htp
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨hne_y, hyt⟩ := mem_erase.mp hy
        exact mem_erase.mpr ⟨hne_y, hts hyt⟩
      · rw [card_erase_of_mem hxt, htc]
    · intro t₁ ht₁ t₂ ht₂ heq
      have hx1 : x ∈ t₁ := (mem_filter.mp ht₁).2
      have hx2 : x ∈ t₂ := (mem_filter.mp ht₂).2
      rw [← insert_erase hx1, ← insert_erase hx2, heq]
    · intro u hu
      obtain ⟨hus, huc⟩ := mem_powersetCard.mp hu
      have hxu : x ∉ u := fun hmem => (mem_erase.mp (hus hmem)).1 rfl
      refine ⟨insert x u, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self x u⟩,
        erase_insert hxu⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hyu
        · exact hx
        · exact (mem_erase.mp (hus hyu)).2
      · rw [card_insert_of_notMem hxu, huc]
        omega
  have hdouble :
      (∑ t ∈ s.powersetCard r, ∑ x ∈ t, deg x) =
      (s.card - 1).choose (r - 1) * (∑ x ∈ s, deg x) := by
    have h1 : ∀ t ∈ s.powersetCard r, (∑ x ∈ t, deg x) =
        ∑ x ∈ s, if x ∈ t then deg x else 0 := fun t ht => by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp ht).1]
    rw [sum_congr rfl h1, sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, hfib x hx]
  have hchoose : s.card * (s.card - 1).choose (r - 1) = r * (s.powersetCard r).card := by
    have h1 : (∑ t ∈ s.powersetCard r, ∑ _x ∈ t, (1 : ℕ)) = r * (s.powersetCard r).card := by
      have ht : ∀ t ∈ s.powersetCard r, (∑ _x ∈ t, (1 : ℕ)) = r := fun t ht => by
        rw [sum_const, smul_eq_mul, mul_one, (mem_powersetCard.mp ht).2]
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ t ∈ s.powersetCard r, ∑ _x ∈ t, (1 : ℕ)) = s.card * (s.card - 1).choose (r - 1) := by
      have ha : ∀ t ∈ s.powersetCard r, (∑ _x ∈ t, (1 : ℕ)) = ∑ x ∈ s, if x ∈ t then 1 else 0 := fun t ht => by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp ht).1]
      rw [sum_congr rfl ha, sum_comm]
      have hb : ∀ x ∈ s, (∑ t ∈ s.powersetCard r, if x ∈ t then 1 else 0) = (s.card - 1).choose (r - 1) :=
        fun x hx => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one, hfib x hx]
      rw [sum_congr rfl hb, sum_const, smul_eq_mul]
    exact h2.symm.trans h1
  have htot :
      (∑ t ∈ s.powersetCard r, s.card * (∑ x ∈ t, deg x)) =
      ∑ t ∈ s.powersetCard r, r * (∑ x ∈ s, deg x) := by
    rw [← mul_sum, hdouble, ← mul_assoc, hchoose, sum_const, smul_eq_mul]
    ring
  by_contra! hall
  have hlt := sum_lt_sum_of_nonempty hne hall
  omega

/-! ## Section 2: Squarefree Monic Rough Divisors -/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def goodDivs (F : Type) [Field F] [Fintype F] [DecidableEq F] (y m : ℕ) : Finset F[X] :=
  (upto F m).filter fun E => Squarefree E ∧ free y E

lemma prod_irred_monic {S : Finset F[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (∏ P ∈ S, P).Monic ∧ (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := by
  have hd : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert P T hPT ih =>
      have hPm := (hS P (mem_insert_self P T)).1
      have hTm : (∏ Q ∈ T, Q).Monic :=
        Polynomial.monic_prod_of_monic T id fun Q hQ => (hS Q (mem_insert_of_mem hQ)).1
      rw [prod_insert hPT, natDegree_mul hPm.ne_zero hTm.ne_zero, sum_insert hPT,
        ih fun Q hQ => hS Q (mem_insert_of_mem hQ)]
  exact ⟨Polynomial.monic_prod_of_monic S id fun P hP => (hS P hP).1, hd⟩

lemma prod_irred_squarefree_and_pr {S : Finset F[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    Squarefree (∏ P ∈ S, P) ∧ pr (∏ P ∈ S, P) = S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    ext Q
    simp [pr]
  | @insert P T hPT ih =>
    have hPm := (hS P (mem_insert_self P T)).1
    have hPi := (hS P (mem_insert_self P T)).2
    have hT : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q := fun Q hQ => hS Q (mem_insert_of_mem hQ)
    obtain ⟨hTsq, hTpr⟩ := ih hT
    have hTm : (∏ Q ∈ T, Q).Monic := (prod_irred_monic hT).1
    have hnotdvd : ¬ P ∣ ∏ Q ∈ T, Q := by
      intro hdvd
      have hmem : P ∈ pr (∏ Q ∈ T, Q) := (mem_pr hTm.ne_zero).mpr ⟨⟨hPm, hPi⟩, hdvd⟩
      rw [hTpr] at hmem
      exact hPT hmem
    have hcop : IsCoprime P (∏ Q ∈ T, Q) := hPi.coprime_iff_not_dvd.mpr hnotdvd
    have hsq : Squarefree (P * ∏ Q ∈ T, Q) :=
      squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hPi.squarefree, hTsq⟩
    rw [prod_insert hPT]
    refine ⟨hsq, ?_⟩
    ext Q
    rw [mem_pr (mul_ne_zero hPm.ne_zero hTm.ne_zero), mem_insert]
    constructor
    · rintro ⟨⟨hQm, hQi⟩, hQdvd⟩
      have hQp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
      rcases hQp.dvd_or_dvd hQdvd with hQP | hQT
      · left
        exact Polynomial.eq_of_monic_of_associated hQm hPm (hQi.associated_of_dvd hPi hQP)
      · right
        rw [← hTpr]
        exact (mem_pr hTm.ne_zero).mpr ⟨⟨hQm, hQi⟩, hQT⟩
    · rintro (rfl | hQT)
      · exact ⟨⟨hPm, hPi⟩, dvd_mul_right _ _⟩
      · rw [← hTpr] at hQT
        obtain ⟨hQmi, hQdvd⟩ := (mem_pr hTm.ne_zero).mp hQT
        exact ⟨hQmi, dvd_mul_of_dvd_right hQdvd _⟩

lemma prod_irred_dvd {X : F[X]} (hX : X.Monic) {S : Finset F[X]} (hS : S ⊆ pr X) :
    (∏ P ∈ S, P) ∣ X := by
  have hcop : (S : Set F[X]).Pairwise IsCoprime := by
    intro P hP Q hQ hne
    have h1 := ((mem_pr hX.ne_zero).mp (hS (Finset.mem_coe.mp hP))).1
    have h2 := ((mem_pr hX.ne_zero).mp (hS (Finset.mem_coe.mp hQ))).1
    exact h1.2.coprime_iff_not_dvd.mpr fun hd =>
      hne (Polynomial.eq_of_monic_of_associated h1.1 h2.1 (h1.2.associated_of_dvd h2.2 hd))
  exact Finset.prod_dvd_of_coprime hcop fun P hP => ((mem_pr hX.ne_zero).mp (hS hP)).2

lemma sqfree_pr_card_and_deg {X : F[X]} {n : ℕ} (hX : X ∈ mon F n) (hsq : Squarefree X) :
    (pr X).card = (shape X).card ∧ (∑ P ∈ pr X, P.natDegree) = n := by
  obtain ⟨hXm, hXd⟩ := mem_mon.mp hX
  have hnodup : (normalizedFactors X).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hXm.ne_zero).mp hsq
  have hval : (pr X).val = normalizedFactors X := by
    change (normalizedFactors X).toFinset.val = normalizedFactors X
    exact Multiset.dedup_eq_self.mpr hnodup
  have hcard : (pr X).card = (shape X).card := by
    rw [shape, Multiset.card_map, ← hval]
    rfl
  have hdeg : (∑ P ∈ pr X, P.natDegree) = n := by
    have hsum := shape_sum hXm
    rw [hXd, shape, ← hval] at hsum
    exact hsum
  exact ⟨hcard, hdeg⟩

lemma pow_eight_le_sum_goodDivs {X : F[X]} {y n : ℕ}
    (hX : X ∈ mon F n) (hsq : Squarefree X) (hf : free y X) :
    (8 : ℝ) ^ ((3 * (shape X).card) / 8) ≤
      ∑ E ∈ goodDivs F y (3 * n / 8), if E ∣ X then (8 : ℝ) ^ (pr E).card else 0 := by
  obtain ⟨hXm, _⟩ := mem_mon.mp hX
  obtain ⟨hcard, hdeg⟩ := sqfree_pr_card_and_deg hX hsq
  set r := (3 * (shape X).card) / 8
  have hrle : r ≤ (pr X).card := by omega
  obtain ⟨S, hSp, hSdeg⟩ := exists_small_subset (pr X) Polynomial.natDegree r hrle
  obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hSp
  have hSdeg_le : (∑ P ∈ S, P.natDegree) ≤ 3 * n / 8 := by
    rw [hdeg] at hSdeg
    rcases Nat.eq_zero_or_pos (pr X).card with hc0 | hcpos
    · have hS0 : S = ∅ := card_eq_zero.mp (by omega)
      simp [hS0]
    · have h1 : 8 * (pr X).card * (∑ P ∈ S, P.natDegree) ≤ (pr X).card * (3 * n) := by
        calc
          8 * (pr X).card * (∑ P ∈ S, P.natDegree)
              = 8 * ((pr X).card * (∑ P ∈ S, P.natDegree)) := by ring
          _ ≤ 8 * (r * n) := Nat.mul_le_mul_left 8 hSdeg
          _ = (8 * r) * n := by ring
          _ ≤ (3 * (pr X).card) * n := Nat.mul_le_mul_right n (by omega)
          _ = (pr X).card * (3 * n) := by ring
      have h2 : 8 * (∑ P ∈ S, P.natDegree) ≤ 3 * n := by
        have h1' : (pr X).card * (8 * (∑ P ∈ S, P.natDegree)) ≤ (pr X).card * (3 * n) := by
          linarith
        exact Nat.le_of_mul_le_mul_left h1' hcpos
      omega
  have hSinfo : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP =>
    ((mem_pr hXm.ne_zero).mp (hSsub hP)).1
  let E := ∏ P ∈ S, P
  have hEdvd : E ∣ X := prod_irred_dvd hXm hSsub
  obtain ⟨hEm, hEdeg⟩ := prod_irred_monic hSinfo
  obtain ⟨hEsq, hEpr⟩ := prod_irred_squarefree_and_pr hSinfo
  have hEfree : free y E := fun P hP hPE => hf P hP (hPE.trans hEdvd)
  have hEmem : E ∈ goodDivs F y (3 * n / 8) :=
    mem_filter.mpr ⟨mem_upto.mpr ⟨hEm, hEdeg.le.trans hSdeg_le⟩, hEsq, hEfree⟩
  have hterm : (8 : ℝ) ^ r = if E ∣ X then (8 : ℝ) ^ (pr E).card else 0 := by
    rw [ite_eq_left hEdvd, hEpr, hScard]
  rw [hterm]
  exact single_le_sum (f := fun D => if D ∣ X then (8 : ℝ) ^ (pr D).card else 0)
    (fun D _ => by split_ifs <;> positivity) hEmem

lemma two_pow_le_two_mul_sum_goodDivs {Y : F[X]} {y n : ℕ}
    (hY : Y ∈ mon F n) (hsq : Squarefree Y) (hf : free y Y) :
    (2 : ℝ) ^ (shape Y).card ≤
      2 * ∑ D ∈ goodDivs F y (n / 2), if D ∣ Y then (1 : ℝ) else 0 := by
  obtain ⟨hYm, _⟩ := mem_mon.mp hY
  obtain ⟨hcard, hdeg⟩ := sqfree_pr_card_and_deg hY hsq
  let H := (pr Y).powerset.filter fun S => (∑ P ∈ S, P.natDegree) ≤ n / 2
  have hcov : (pr Y).powerset ⊆ H ∪ H.image (fun S => pr Y \ S) := by
    intro S hS
    have hSsub : S ⊆ pr Y := mem_powerset.mp hS
    have hsplit : (∑ P ∈ S, P.natDegree) + (∑ P ∈ pr Y \ S, P.natDegree) = n := by
      rw [← hdeg, add_comm, Finset.sum_sdiff hSsub]
    by_cases hle : (∑ P ∈ S, P.natDegree) ≤ n / 2
    · exact mem_union_left _ (mem_filter.mpr ⟨hS, hle⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨pr Y \ S, ?_, Finset.sdiff_sdiff_eq_self hSsub⟩)
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, by omega⟩
  have hpow_le : 2 ^ (pr Y).card ≤ 2 * H.card := by
    rw [← card_powerset]
    have h1 := (card_le_card hcov).trans (card_union_le _ _)
    have h2 := card_image_le (f := fun S => pr Y \ S) (s := H)
    omega
  have hH_le : H.card ≤ ((goodDivs F y (n / 2)).filter (· ∣ Y)).card := by
    refine card_le_card_of_injOn (fun S => ∏ P ∈ S, P) ?_ ?_
    · intro S hS
      obtain ⟨hSp, hSdeg⟩ := mem_filter.mp (Finset.mem_coe.mp hS)
      have hSsub : S ⊆ pr Y := mem_powerset.mp hSp
      have hSinfo : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP =>
        ((mem_pr hYm.ne_zero).mp (hSsub hP)).1
      obtain ⟨hDm, hDdeg⟩ := prod_irred_monic hSinfo
      obtain ⟨hDsq, _⟩ := prod_irred_squarefree_and_pr hSinfo
      have hDdvd : (∏ P ∈ S, P) ∣ Y := prod_irred_dvd hYm hSsub
      have hDfree : free y (∏ P ∈ S, P) := fun P hP hPD => hf P hP (hPD.trans hDdvd)
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_upto.mpr ⟨hDm, hDdeg.le.trans hSdeg⟩, hDsq, hDfree⟩, hDdvd⟩)
    · intro S₁ hS₁ S₂ hS₂ heq
      have hS1sub : S₁ ⊆ pr Y := mem_powerset.mp (mem_filter.mp (Finset.mem_coe.mp hS₁)).1
      have hS2sub : S₂ ⊆ pr Y := mem_powerset.mp (mem_filter.mp (Finset.mem_coe.mp hS₂)).1
      have h1 := (prod_irred_squarefree_and_pr fun P hP => ((mem_pr hYm.ne_zero).mp (hS1sub hP)).1).2
      have h2 := (prod_irred_squarefree_and_pr fun P hP => ((mem_pr hYm.ne_zero).mp (hS2sub hP)).1).2
      dsimp only at heq
      rw [← h1, ← h2, heq]
  have hsum_eq : (((goodDivs F y (n / 2)).filter (· ∣ Y)).card : ℝ) =
      ∑ D ∈ goodDivs F y (n / 2), if D ∣ Y then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [← hcard, ← hsum_eq]
  have hnat : 2 ^ (pr Y).card ≤ 2 * ((goodDivs F y (n / 2)).filter (· ∣ Y)).card :=
    hpow_le.trans (Nat.mul_le_mul_left 2 hH_le)
  exact_mod_cast hnat

/-! ## Section 3: Euler Product Bound via `TubeSieve.avg_size` -/

private lemma abel_harmonic (A : ℕ → ℝ) (y n : ℕ) (_hy : 1 ≤ y) (hyn : y + 1 ≤ n) :
    (∑ d ∈ Ioc y n, (1 / (d : ℝ)) * (A d - A (d - 1))) =
      A n / (n : ℝ) - A y / ((y + 1 : ℕ) : ℝ) +
      ∑ d ∈ Ico (y + 1) n, A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) := by
  induction n, hyn using Nat.le_induction with
  | base =>
    have h1 : Ioc y (y + 1) = {y + 1} := by
      ext d; simp only [mem_Ioc, mem_singleton]; omega
    rw [h1, sum_singleton, Ico_self, sum_empty, add_zero, Nat.add_sub_cancel]
    ring
  | succ m hm ih =>
    have hIoc : Ioc y (m + 1) = insert (m + 1) (Ioc y m) := by
      ext d; simp only [mem_Ioc, mem_insert]; omega
    have hnot1 : m + 1 ∉ Ioc y m := by simp
    have hIco : Ico (y + 1) (m + 1) = insert m (Ico (y + 1) m) := by
      ext d; simp only [mem_Ico, mem_insert]; omega
    have hnot2 : m ∉ Ico (y + 1) m := by simp
    rw [hIoc, sum_insert hnot1, ih, hIco, sum_insert hnot2, Nat.add_sub_cancel]
    ring

private lemma telescope_ratio (y n : ℕ) (hy : 1 ≤ y) (hyn : y + 1 ≤ n) :
    (∏ d ∈ Ico (y + 1) n, ((d + 1 : ℕ) : ℝ) / (d : ℝ)) = (n : ℝ) / ((y + 1 : ℕ) : ℝ) := by
  induction n, hyn using Nat.le_induction with
  | base =>
    rw [Ico_self, prod_empty, div_self (by positivity)]
  | succ m hm ih =>
    have hIco : Ico (y + 1) (m + 1) = insert m (Ico (y + 1) m) := by
      ext d; simp only [mem_Ico, mem_insert]; omega
    have hnot : m ∉ Ico (y + 1) m := by simp
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [hIco, prod_insert hnot, ih]
    field_simp

lemma exp_sum_inv_primes_le {y n : ℕ} (hy : 1 ≤ y) (hyn : y < n) :
    Real.exp (∑ P ∈ (upto F n).filter (fun P => Irreducible P ∧ y < P.natDegree), p₁ P) ≤
      3 * ((n : ℝ) / ((y : ℝ) + 1)) := by
  let P_set := (upto F n).filter (fun P => Irreducible P ∧ y < P.natDegree)
  let A : ℕ → ℝ := fun m => ∑ P ∈ primes F m, p₁ P * (P.natDegree : ℝ)
  have hA_nn : ∀ m, 0 ≤ A m := fun m => sum_nonneg fun P _ => by
    unfold p₁ normP
    have hq : 0 < orderF F := order_pos
    positivity
  have hA_le : ∀ m, A m ≤ (m : ℝ) := fun m => avg_size F m
  have hdiff : ∀ d : ℕ, 1 ≤ d →
      A d - A (d - 1) = ∑ P ∈ (mon F d).filter Irreducible, p₁ P * (d : ℝ) := by
    intro d hd
    have hsplit : primes F d = primes F (d - 1) ∪ (mon F d).filter Irreducible := by
      ext P
      simp only [primes, mem_union, mem_filter, mem_upto, mem_mon]
      constructor
      · rintro ⟨⟨hPm, hPd⟩, hPi⟩
        by_cases hlt : P.natDegree ≤ d - 1
        · exact Or.inl ⟨⟨hPm, hlt⟩, hPi⟩
        · exact Or.inr ⟨⟨hPm, by omega⟩, hPi⟩
      · rintro (⟨⟨hPm, hPd⟩, hPi⟩ | ⟨⟨hPm, hPd⟩, hPi⟩)
        · exact ⟨⟨hPm, by omega⟩, hPi⟩
        · exact ⟨⟨hPm, by omega⟩, hPi⟩
    have hdisj : Disjoint (primes F (d - 1)) ((mon F d).filter Irreducible) := by
      rw [disjoint_left]
      intro P h1 h2
      have hd1 := (mem_upto.mp (mem_filter.mp h1).1).2
      have hd2 := (mem_mon.mp (mem_filter.mp h2).1).2
      omega
    have hsum : A d = A (d - 1) + ∑ P ∈ (mon F d).filter Irreducible, p₁ P * (P.natDegree : ℝ) := by
      dsimp only [A]
      rw [hsplit, sum_union hdisj]
    rw [hsum, add_sub_cancel_left]
    exact sum_congr rfl fun P hP => by rw [(mem_mon.mp (mem_filter.mp hP).1).2]
  have hP_sum : (∑ P ∈ P_set, p₁ P) = ∑ d ∈ Ioc y n, (1 / (d : ℝ)) * (A d - A (d - 1)) := by
    have hmaps : ∀ P ∈ P_set, P.natDegree ∈ Ioc y n := fun P hP => by
      obtain ⟨hu, _, hlt⟩ := mem_filter.mp hP
      exact mem_Ioc.mpr ⟨hlt, (mem_upto.mp hu).2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := by have := (mem_Ioc.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hfib : P_set.filter (fun P => P.natDegree = d) = (mon F d).filter Irreducible := by
      ext P
      simp only [P_set, mem_filter, mem_upto, mem_mon]
      have hd_mem := mem_Ioc.mp hd
      constructor
      · rintro ⟨⟨⟨hPm, _⟩, hPi, _⟩, hPd⟩
        exact ⟨⟨hPm, hPd⟩, hPi⟩
      · rintro ⟨⟨hPm, hPd⟩, hPi⟩
        exact ⟨⟨⟨hPm, by omega⟩, hPi, by omega⟩, hPd⟩
    rw [hfib, hdiff d hd1, mul_sum]
    refine sum_congr rfl fun P _ => ?_
    field_simp
  have hsum_le : (∑ P ∈ P_set, p₁ P) ≤ 1 + ∑ d ∈ Ico (y + 1) n, (1 / ((d + 1 : ℕ) : ℝ)) := by
    rw [hP_sum, abel_harmonic A y n hy (by omega)]
    have h1 : A n / (n : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)).mpr (hA_le n)
    have h2 : 0 ≤ A y / ((y + 1 : ℕ) : ℝ) := div_nonneg (hA_nn y) (by positivity)
    have h3 : (∑ d ∈ Ico (y + 1) n, A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))) ≤
        ∑ d ∈ Ico (y + 1) n, 1 / ((d + 1 : ℕ) : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := by have := (mem_Ico.mp hd).1; omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdiff_nn : 0 ≤ 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hd_pos (by push_cast; linarith)
      calc
        A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))
            ≤ (d : ℝ) * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (hA_le d) hdiff_nn
        _ = 1 / ((d + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    linarith
  have hexp_term : ∀ d ∈ Ico (y + 1) n,
      Real.exp (1 / ((d + 1 : ℕ) : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (mem_Ico.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hadd := Real.add_one_le_exp (-(1 / ((d + 1 : ℕ) : ℝ)))
    rw [Real.exp_neg] at hadd
    have hfrac : -(1 / ((d + 1 : ℕ) : ℝ)) + 1 = (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [hfrac] at hadd
    rw [le_div_iff₀ hd_pos]
    have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (1 / ((d + 1 : ℕ) : ℝ))).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul hd1_pos.le
    have hsimp : ((d + 1 : ℕ) : ℝ) * ((d : ℝ) / ((d + 1 : ℕ) : ℝ) * Real.exp (1 / ((d + 1 : ℕ) : ℝ))) =
        Real.exp (1 / ((d + 1 : ℕ) : ℝ)) * (d : ℝ) := by field_simp
    linarith
  have hprod_le :
      (∏ d ∈ Ico (y + 1) n, Real.exp (1 / ((d + 1 : ℕ) : ℝ))) ≤ (n : ℝ) / ((y : ℝ) + 1) := by
    have h1 := prod_le_prod₀ (fun d _ => (Real.exp_pos _).le) hexp_term
    rw [telescope_ratio y n hy (by omega)] at h1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hlt := Real.exp_one_lt_d9
    linarith
  calc
    Real.exp (∑ P ∈ P_set, p₁ P)
        ≤ Real.exp (1 + ∑ d ∈ Ico (y + 1) n, (1 / ((d + 1 : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr hsum_le
    _ = Real.exp 1 * ∏ d ∈ Ico (y + 1) n, Real.exp (1 / ((d + 1 : ℕ) : ℝ)) := by
          rw [Real.exp_add, Real.exp_sum]
    _ ≤ 3 * ((n : ℝ) / ((y : ℝ) + 1)) :=
          mul_le_mul hexp1 hprod_le (prod_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)

lemma sum_goodDivs_pow_le {y m n k : ℕ} (hy : 1 ≤ y) (hyn : y < n) (hmn : m ≤ n) :
    (∑ E ∈ goodDivs F y m, ((k : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) ≤
      (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ k := by
  let P_set := (upto F n).filter (fun P => Irreducible P ∧ y < P.natDegree)
  let w : F[X] → ℝ := fun P => (k : ℝ) * p₁ P
  have hw_nn : ∀ P ∈ P_set, 0 ≤ w P := fun P _ => by
    dsimp only [w]
    unfold p₁ normP
    have hq : 0 < orderF F := order_pos
    positivity
  have hsub :
      (∑ E ∈ goodDivs F y m, ((k : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) ≤
      ∑ S ∈ P_set.powerset, ∏ P ∈ S, w P := by
    have hmaps : ∀ E ∈ goodDivs F y m, pr E ∈ P_set.powerset := by
      intro E hE
      obtain ⟨hEu, _, hEf⟩ := mem_filter.mp hE
      obtain ⟨hEm, hEdeg⟩ := mem_upto.mp hEu
      refine mem_powerset.mpr fun P hP => ?_
      obtain ⟨⟨hPm, hPi⟩, hPdvd⟩ := (mem_pr hEm.ne_zero).mp hP
      have hPdeg : P.natDegree ≤ n := (natDegree_le_of_dvd hPdvd hEm.ne_zero).trans (hEdeg.trans hmn)
      have hPy : y < P.natDegree := by
        by_contra hle
        exact hEf P (mem_filter.mpr ⟨mem_upto.mpr ⟨hPm, by omega⟩, hPi⟩) hPdvd
      exact mem_filter.mpr ⟨mem_upto.mpr ⟨hPm, hPdeg⟩, hPi, hPy⟩
    have hinj : Set.InjOn (pr (F := F)) ↑(goodDivs F y m) := by
      intro E₁ hE₁ E₂ hE₂ heq
      obtain ⟨h1u, h1sq, _⟩ := mem_filter.mp (Finset.mem_coe.mp hE₁)
      obtain ⟨h2u, h2sq, _⟩ := mem_filter.mp (Finset.mem_coe.mp hE₂)
      have h1m := (mem_upto.mp h1u).1
      have h2m := (mem_upto.mp h2u).1
      have h1val : (pr E₁).val = normalizedFactors E₁ :=
        Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors h1m.ne_zero).mp h1sq)
      have h2val : (pr E₂).val = normalizedFactors E₂ :=
        Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors h2m.ne_zero).mp h2sq)
      have hnf : normalizedFactors E₁ = normalizedFactors E₂ := by
        rw [← h1val, ← h2val, heq]
      have hassoc : Associated E₁ E₂ :=
        (prod_normalizedFactors h1m.ne_zero).symm.trans (hnf ▸ prod_normalizedFactors h2m.ne_zero)
      exact Polynomial.eq_of_monic_of_associated h1m h2m hassoc
    have hterm : ∀ E ∈ goodDivs F y m,
        ((k : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹ = ∏ P ∈ pr E, w P := by
      intro E hE
      obtain ⟨hEu, hEsq, _⟩ := mem_filter.mp hE
      obtain ⟨hEm, _⟩ := mem_upto.mp hEu
      have hdegE : (∑ P ∈ pr E, P.natDegree) = E.natDegree :=
        (sqfree_pr_card_and_deg (mem_mon.mpr ⟨hEm, rfl⟩) hEsq).2
      dsimp only [w]
      rw [prod_mul_distrib, prod_const]
      congr 1
      simp only [p₁, normP, prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hdegE]
    calc
      (∑ E ∈ goodDivs F y m, ((k : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹)
          = ∑ E ∈ goodDivs F y m, ∏ P ∈ pr E, w P := sum_congr rfl hterm
      _ = ∑ S ∈ (goodDivs F y m).image pr, ∏ P ∈ S, w P :=
            (sum_image (f := fun S => ∏ P ∈ S, w P) hinj).symm
      _ ≤ ∑ S ∈ P_set.powerset, ∏ P ∈ S, w P :=
            sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun S hS _ =>
              prod_nonneg fun P hP => hw_nn P (mem_powerset.mp hS hP)
  have heuler : (∑ S ∈ P_set.powerset, ∏ P ∈ S, w P) ≤ Real.exp (∑ P ∈ P_set, w P) := by
    rw [← prod_one_add, Real.exp_sum]
    refine prod_le_prod₀ (fun P hP => by linarith [hw_nn P hP]) fun P _ => ?_
    linarith [Real.add_one_le_exp (w P)]
  have hexp_eq : Real.exp (∑ P ∈ P_set, w P) = (Real.exp (∑ P ∈ P_set, p₁ P)) ^ k := by
    dsimp only [w]
    rw [← mul_sum, Real.exp_nat_mul]
  exact hsub.trans (heuler.trans (by
    rw [hexp_eq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_sum_inv_primes_le hy hyn) k))

/-! ## Section 4: Main High-Factor-Count Tail Theorem -/

theorem high_omega_tail_vanish (ho : Odd (Fintype.card F))
    {C_f : ℝ} (hCf : 0 ≤ C_f)
    {f g : ℕ → Multiset ℕ → ℝ}
    (hf : ∀ n m, |f n m| ≤ C_f * (2 : ℝ) ^ m.card)
    (hg : ∀ n m, |g n m| ≤ (2 : ℝ) ^ m.card)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), h ≠ 0 →
        (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
          (∑ X ∈ mon F n,
            let Y := C (s : F) * X + h
            if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
                (∀ j ∈ shape X, cutoff κ n < j) ∧ (∀ j ∈ shape Y, cutoff κ n < j) ∧
                (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (shape X).card
            then |f n (shape X) * g n (shape Y)| else 0) ≤ ε := by
  have hs1 : 0 < sing (1 : F[X]) := sing_pos ho one_ne_zero
  have hq_pos : 0 < orderF F := order_pos
  let K_const : ℝ := 32 * C_f * 3 ^ 9 / sing (1 : F[X])
  have hK_nn : 0 ≤ K_const := by unfold K_const; positivity
  let k : ℝ := min (1 / 64) (ε / (K_const + 1))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ64 : κ ≤ 1 / 64 := hκk.trans (min_le_left _ _)
  have hκe : κ ≤ ε / (K_const + 1) := hκk.trans (min_le_right _ _)
  have hKκ : K_const * κ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < K_const + 1)).mp hκe
    nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / κ)
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 100)] with n hn
  have hn_N0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have h2kn : 2 / κ ≤ (n : ℝ) := hN₀.le.trans (by exact_mod_cast hn_N0)
  have hkn2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h2kn
  have hy_floor_le : 64 * ⌊κ * (n : ℝ)⌋₊ ≤ n := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : 64 * (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h2
  have hcut : cutoff κ n = ⌊κ * (n : ℝ)⌋₊ := min_eq_left (by omega)
  set y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy1 : 1 ≤ y := Nat.le_floor (by push_cast; linarith)
  have hyn : y < n := by omega
  have hny_inv : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one (κ * (n : ℝ))
    rw [div_le_div_iff₀ (by positivity) hκ0, one_mul]
    linarith
  intro s h hh
  have hsh : 0 < sing h := sing_pos ho hh
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (orderF F ^ n * sing h) := by positivity
  rw [hcut]
  -- Pointwise majorant by double divisor sum
  have hpt : ∀ X ∈ mon F n,
      (let Y := C (s : F) * X + h
       if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
           (∀ j ∈ shape X, y < j) ∧ (∀ j ∈ shape Y, y < j) ∧
           (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (shape X).card
       then |f n (shape X) * g n (shape Y)| else 0) ≤
      (16 * C_f * κ ^ 12) *
        ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
          if X ∈ sliced y n (translate s h) E D then (8 : ℝ) ^ (pr E).card else 0 := by
    intro X hX
    dsimp only
    split_ifs with hcond
    · obtain ⟨hYm, hYd, hsqXY, hroughX, hroughY, hbig⟩ := hcond
      obtain ⟨hXm, _⟩ := mem_mon.mp hX
      obtain ⟨hrelXY, hsqX, hsqY⟩ := squarefree_mul_iff.mp hsqXY
      have hfX : free y X := shape_free hXm hroughX
      have hfY : free y (C (s : F) * X + h) := shape_free hYm hroughY
      have hfXtrans : free y (X - translate s h) := fun P hP hPdvd =>
        hfY P hP ((trans_dvd s h X P).mp hPdvd)
      have hYmon : C (s : F) * X + h ∈ mon F n := mem_mon.mpr ⟨hYm, hYd⟩
      have h2X := two_pow_le_eight_mul_pow hκ0 hbig
      have h8r := pow_eight_le_sum_goodDivs hX hsqX hfX
      have h2Y := two_pow_le_two_mul_sum_goodDivs hYmon hsqY hfY
      have hfg : |f n (shape X) * g n (shape (C (s : F) * X + h))| ≤
          (16 * C_f * κ ^ 12) *
          (∑ E ∈ goodDivs F y (3 * n / 8), if E ∣ X then (8 : ℝ) ^ (pr E).card else 0) *
          (∑ D ∈ goodDivs F y (n / 2), if D ∣ C (s : F) * X + h then (1 : ℝ) else 0) := by
        rw [abs_mul]
        have hf1 : |f n (shape X)| ≤ C_f * (8 * κ ^ 12 *
            ∑ E ∈ goodDivs F y (3 * n / 8), if E ∣ X then (8 : ℝ) ^ (pr E).card else 0) :=
          (hf n _).trans (mul_le_mul_of_nonneg_left (h2X.trans
            (mul_le_mul_of_nonneg_left h8r (by positivity))) hCf)
        have hg1 : |g n (shape (C (s : F) * X + h))| ≤
            2 * ∑ D ∈ goodDivs F y (n / 2), if D ∣ C (s : F) * X + h then (1 : ℝ) else 0 :=
          (hg n _).trans h2Y
        exact (mul_le_mul hf1 hg1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      refine hfg.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_mul]
      refine sum_le_sum fun E _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun D _ => ?_
      by_cases hEX : E ∣ X
      · by_cases hDY : D ∣ C (s : F) * X + h
        · have hcopED : IsCoprime E D :=
            IsRelPrime.isCoprime fun R hRE hRD => hrelXY (hRE.trans hEX) (hRD.trans hDY)
          have hDtr : D ∣ X - translate s h := (trans_dvd s h X D).mpr hDY
          have hmem : X ∈ sliced y n (translate s h) E D :=
            mem_filter.mpr ⟨hX, hcopED, hEX, hDtr, hfX, hfXtrans⟩
          rw [if_pos hEX, if_pos hDY, if_pos hmem, mul_one]
        · rw [if_pos hEX, if_neg hDY, mul_zero]
          split_ifs <;> positivity
      · rw [if_neg hEX, zero_mul]
        split_ifs <;> positivity
    · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        by split_ifs <;> positivity)
  have hsum_swap :
      (∑ X ∈ mon F n,
        ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
          if X ∈ sliced y n (translate s h) E D then (8 : ℝ) ^ (pr E).card else 0) =
      ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
        ((sliced y n (translate s h) E D).card : ℝ) * (8 : ℝ) ^ (pr E).card := by
    rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun D _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hfilt : (mon F n).filter (fun X => X ∈ sliced y n (translate s h) E D) =
        sliced y n (translate s h) E D := by
      ext X
      simp only [mem_filter, sliced, and_iff_right_iff_imp]
      exact fun hx => hx.1
    rw [hfilt]
  have hcell : ∀ E ∈ goodDivs F y (3 * n / 8), ∀ D ∈ goodDivs F y (n / 2),
      ((sliced y n (translate s h) E D).card : ℝ) * (8 : ℝ) ^ (pr E).card ≤
      (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
        (((8 : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) *
        (((1 : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹) := by
    intro E hE D hD
    obtain ⟨hEu, _, hEf⟩ := mem_filter.mp hE
    obtain ⟨hEm, hEdeg⟩ := mem_upto.mp hEu
    obtain ⟨hDu, _, hDf⟩ := mem_filter.mp hD
    obtain ⟨hDm, hDdeg⟩ := mem_upto.mp hDu
    have hEal : E ∈ allowed F y E.natDegree := mem_filter.mpr ⟨mem_mon.mpr ⟨hEm, rfl⟩, hEf⟩
    have hDal : D ∈ allowed F y D.natDegree := mem_filter.mpr ⟨mem_mon.mpr ⟨hDm, rfl⟩, hDf⟩
    have hdeg_ok : E.natDegree + D.natDegree + 8 * y ≤ n := by omega
    have htb := two_bound ho (trans_ne s hh) (by omega : 0 < y) hdeg_ok hEal hDal
    rw [trans_sing] at htb
    have hcard_le : ((sliced y n (translate s h) E D).card : ℝ) ≤
        2 * orderF F ^ (n - (E.natDegree + D.natDegree)) * (sing h / sing (1 : F[X])) /
          ((y : ℝ) + 1) ^ 2 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < ((y : ℝ) + 1) ^ 2)).mpr htb
    have hpow_eq : orderF F ^ (n - (E.natDegree + D.natDegree)) =
        orderF F ^ n * (orderF F ^ E.natDegree)⁻¹ * (orderF F ^ D.natDegree)⁻¹ := by
      have h1 : orderF F ^ (n - (E.natDegree + D.natDegree)) *
          (orderF F ^ E.natDegree * orderF F ^ D.natDegree) = orderF F ^ n := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hne1 : orderF F ^ E.natDegree ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hne2 : orderF F ^ D.natDegree ≠ 0 := pow_ne_zero _ hq_pos.ne'
      rw [← h1]
      field_simp
    refine (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq ?_
    rw [hpow_eq, one_pow, one_mul]
    ring
  have hsum_bound :
      (∑ X ∈ mon F n,
        let Y := C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ shape X, y < j) ∧ (∀ j ∈ shape Y, y < j) ∧
            (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (shape X).card
        then |f n (shape X) * g n (shape Y)| else 0) ≤
      (16 * C_f * κ ^ 12) *
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 8 *
        (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1 := by
    have h1 := sum_le_sum hpt
    rw [← mul_sum, hsum_swap] at h1
    have h2 :
        (∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
          ((sliced y n (translate s h) E D).card : ℝ) * (8 : ℝ) ^ (pr E).card) ≤
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
          (∑ E ∈ goodDivs F y (3 * n / 8), (((8 : ℕ) : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) *
          (∑ D ∈ goodDivs F y (n / 2), (((1 : ℕ) : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹) := by
      refine (sum_le_sum fun E hE => sum_le_sum fun D hD => hcell E hE D hD).trans_eq ?_
      simp only [Nat.cast_ofNat, Nat.cast_one]
      symm
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [sum_comm]
    have hEsum := sum_goodDivs_pow_le (F := F) (k := 8) hy1 hyn (by omega : 3 * n / 8 ≤ n)
    have hDsum := sum_goodDivs_pow_le (F := F) (k := 1) hy1 hyn (by omega : n / 2 ≤ n)
    have h3 :
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
          (∑ E ∈ goodDivs F y (3 * n / 8), (((8 : ℕ) : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) *
          (∑ D ∈ goodDivs F y (n / 2), (((1 : ℕ) : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹) ≤
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
          (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 8 *
          (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1 := by
      have hsumE_nn : 0 ≤ ∑ E ∈ goodDivs F y (3 * n / 8),
          (((8 : ℕ) : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹ :=
        sum_nonneg fun _ _ => by positivity
      have hsumD_nn : 0 ≤ ∑ D ∈ goodDivs F y (n / 2),
          (((1 : ℕ) : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹ :=
        sum_nonneg fun _ _ => by positivity
      have hc_nn : 0 ≤ 2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2 := by
        positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hEsum hc_nn) hDsum hsumD_nn (by positivity)
    calc
      _ ≤ (16 * C_f * κ ^ 12) *
            ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
              ((sliced y n (translate s h) E D).card : ℝ) * (8 : ℝ) ^ (pr E).card := h1
      _ ≤ (16 * C_f * κ ^ 12) *
            ((2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 8 *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = _ := by ring
  calc
    (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
        (∑ X ∈ mon F n,
          let Y := C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ shape X, y < j) ∧ (∀ j ∈ shape Y, y < j) ∧
              (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (shape X).card
          then |f n (shape X) * g n (shape Y)| else 0)
        ≤ (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
            ((16 * C_f * κ ^ 12) *
              (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 8 *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1) :=
          mul_le_mul_of_nonneg_left hsum_bound hpre_nn
    _ = K_const * κ ^ 12 * ((n : ℝ) / ((y : ℝ) + 1)) ^ 11 := by
          unfold K_const
          have hqne : orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
          field_simp
          ring
    _ ≤ K_const * κ ^ 12 * (1 / κ) ^ 11 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hny_inv 11) (by positivity)
    _ = K_const * κ := by field_simp
    _ ≤ ε := hKκ

end

end OddtwinEightTail
