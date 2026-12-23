import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.TriangleLogSaving.Fb09.Primorial
import Conjectures.TriangleLogSaving.Fb09.Constants
import Conjectures.TriangleLogSaving.Fb09.Hoeffding
import Conjectures.TriangleLogSaving.Fb09.Rebalance
import Conjectures.TriangleLogSaving.Fb09.ContinuousEndpointsCore
import Conjectures.TriangleLogSaving.Fb09.ContinuousEndpoints
import Conjectures.TriangleLogSaving.Fb09.ExpectationsCore
import Conjectures.TriangleLogSaving.Fb09.AssemblyCore

noncomputable section

namespace Fb09

open scoped Classical

private lemma X_cast_pos (k : ℕ) : (0 : ℝ) < (X k : ℝ) := by
  unfold X
  positivity

private lemma card_le_X_of_subset_JW {k : ℕ} {A : Finset ℕ}
    (hhi : hi k < (X k : ℝ)) (hA : A ⊆ JW k) :
    (A.card : ℝ) ≤ (X k : ℝ) := by
  have hsub : A ⊆ Finset.range (X k) := by
    intro q hq
    have hqJ : q ∈ J k := JW_subset_J k (hA hq)
    have hqhi : (q : ℝ) ≤ hi k := (Finset.mem_filter.mp hqJ).2.2.2
    have hqlt : (q : ℝ) < (X k : ℝ) := lt_of_le_of_lt hqhi hhi
    exact Finset.mem_range.mpr (by exact_mod_cast hqlt)
  have hcard : A.card ≤ X k := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  exact_mod_cast hcard

private lemma hoeffding_two_sided_lt {U A : Finset ℕ} (hAU : A ⊆ U) {p : ℕ → ℝ}
    (hp : ∀ q ∈ U, 0 ≤ p q ∧ p q ≤ 1) {t : ℝ} (ht : 0 < t)
    {N : ℝ} (hN : 0 < N) (hAN : (A.card : ℝ) ≤ N) :
    (∑ Q ∈ U.powerset with t < |((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q|, prodWeight U p Q) ≤
      2 * Real.exp (-2 * t ^ 2 / N) := by
  have hsub :
      (U.powerset.filter fun Q => t < |((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q|) ⊆
        (U.powerset.filter fun Q => t ≤ |((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q|) := by
    intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨hQU, hlt⟩
    exact Finset.mem_filter.mpr ⟨hQU, le_of_lt hlt⟩
  have hmono :
      (∑ Q ∈ U.powerset with t < |((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q|, prodWeight U p Q) ≤
        ∑ Q ∈ U.powerset with t ≤ |((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q|, prodWeight U p Q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro Q hQ _
    exact prodWeight_nonneg hp (Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1)
  exact le_trans hmono (hoeffding_two_sided hAU hp ht hN hAN)

private def badDisc (k d a m : ℕ) (Q : Finset ℕ) : Prop :=
  Nat.Coprime a d ∧
    ((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2 <
      |((Q ∩ prefixSet k d a m).card : ℝ) - ∑ q ∈ prefixSet k d a m, pPrime k q|

private def badZero (k : ℕ) (Q : Finset ℕ) : Prop :=
  ((1 : ℝ) / 1000) * scale (X k) <
    |((Q ∩ B0 k).card : ℝ) - ∑ q ∈ B0 k, pPrime k q|

private def badP (k h : ℕ) (Q : Finset ℕ) : Prop :=
  let n := center k h
  let P_all := Pset n (JW k ∩ win n)
  ((1 : ℝ) / 1000) * scale (X k) <
    |((Q ∩ P_all).card : ℝ) - ∑ q ∈ P_all, pPrime k q|

private def badA (k h : ℕ) (Q : Finset ℕ) : Prop :=
  let n := center k h
  let A_all := Aset n (JW k ∩ win n)
  ((1 : ℝ) / 1000) * scale (X k) <
    |((Q ∩ A_all).card : ℝ) - ∑ q ∈ A_all, pPrime k q|

private def badD (k h : ℕ) (Q : Finset ℕ) : Prop :=
  let n := center k h
  let D_all := Dset n (JW k ∩ win n)
  ((1 : ℝ) / 1000) * scale (X k) <
    |((Q ∩ D_all).card : ℝ) - ∑ q ∈ D_all, pPrime k q|

private def badEvent (k : ℕ) : EventIdx → Finset ℕ → Prop :=
  packBadEvents (badDisc k) (badZero k) (badP k) (badA k) (badD k)

private def badWeight (k : ℕ) (i : EventIdx) : ℝ :=
  ∑ Q ∈ (JW k).powerset with badEvent k i Q, prodWeight (JW k) (pPrime k) Q

private lemma eventually_badWeight_disc_le :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
        badWeight k (discIdx d a m) ≤ 2 * Real.exp (-(((1 : ℝ) / 8) * (L k) ^ 4)) := by
  filter_upwards [eventually_params, rebalance_eventually 1 (by norm_num),
    tendsto_L.eventually_ge_atTop 1] with k hpar hreb hL1 d _hd a _ha m _hm
  rcases hpar with ⟨_, _, _, _, _, hhi, _, _⟩
  rcases hreb with ⟨hp01, _⟩
  by_cases hcop : Nat.Coprime a d
  · have hsum_eq :
        badWeight k (discIdx d a m) =
          ∑ Q ∈ (JW k).powerset with
            ((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2 <
              |((Q ∩ prefixSet k d a m).card : ℝ) - ∑ q ∈ prefixSet k d a m, pPrime k q|,
            prodWeight (JW k) (pPrime k) Q := by
      unfold badWeight
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext Q
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [badEvent, packBadEvents_discIdx, badDisc]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hcop, h2⟩⟩
    rw [hsum_eq]
    have hXpos : (0 : ℝ) < (X k : ℝ) := X_cast_pos k
    have hLpos : 0 < L k := by linarith only [hL1]
    have htpos : 0 < ((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2 := by positivity
    have hcard : ((prefixSet k d a m).card : ℝ) ≤ (X k : ℝ) :=
      card_le_X_of_subset_JW hhi (prefixSet_subset_JW k d a m)
    have hH := hoeffding_two_sided_lt (prefixSet_subset_JW k d a m) hp01 htpos hXpos hcard
    have hexp :
        -2 * (((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) ^ 2 / (X k : ℝ) =
          -(((1 : ℝ) / 8) * (L k) ^ 4) := by
      have hsq : Real.sqrt (X k) ^ 2 = (X k : ℝ) := Real.sq_sqrt hXpos.le
      have hXne : (X k : ℝ) ≠ 0 := hXpos.ne'
      calc
        -2 * (((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) ^ 2 / (X k : ℝ)
            = -2 * (((1 : ℝ) / 16) * Real.sqrt (X k) ^ 2 * (L k) ^ 4) / (X k : ℝ) := by ring
        _ = -2 * (((1 : ℝ) / 16) * (X k : ℝ) * (L k) ^ 4) / (X k : ℝ) := by rw [hsq]
        _ = -(((1 : ℝ) / 8) * (L k) ^ 4) := by field_simp [hXne]; ring
    rw [hexp] at hH
    exact hH
  · have hsum_zero : badWeight k (discIdx d a m) = 0 := by
      unfold badWeight
      have hemp : ((JW k).powerset.filter fun Q => badEvent k (discIdx d a m) Q) = ∅ := by
        ext Q
        simp only [Finset.mem_filter, Finset.notMem_empty, badEvent, packBadEvents_discIdx,
          badDisc, hcop, false_and, and_false]
      rw [hemp, Finset.sum_empty]
    rw [hsum_zero]
    positivity

private lemma center_tail_bound {k : ℕ} {A : Finset ℕ}
    (hhi : hi k < (X k : ℝ))
    (hp01 : ∀ q ∈ JW k, 0 ≤ pPrime k q ∧ pPrime k q ≤ 1)
    (hL500k : 500000 ≤ L k)
    (hL7 : (L k) ^ (7 : ℝ) ≤ (X k : ℝ) ^ (1 : ℝ))
    (hA : A ⊆ JW k) :
    (∑ Q ∈ (JW k).powerset with
      ((1 : ℝ) / 1000) * scale (X k) < |((Q ∩ A).card : ℝ) - ∑ q ∈ A, pPrime k q|,
      prodWeight (JW k) (pPrime k) Q) ≤
      2 * Real.exp (-(1 * (L k) ^ 2)) := by
  have hXpos : (0 : ℝ) < (X k : ℝ) := X_cast_pos k
  have hXne : (X k : ℝ) ≠ 0 := hXpos.ne'
  have hLpos : 0 < L k := by linarith only [hL500k]
  have hLne : L k ≠ 0 := hLpos.ne'
  have hsc_eq : scale (X k) = (X k : ℝ) / (L k) ^ 2 := rfl
  have htpos : 0 < ((1 : ℝ) / 1000) * scale (X k) := by
    rw [hsc_eq]
    positivity
  have hcard : (A.card : ℝ) ≤ (X k : ℝ) := card_le_X_of_subset_JW hhi hA
  have hH := hoeffding_two_sided_lt hA hp01 htpos hXpos hcard
  have hL7_nat : (L k) ^ 7 ≤ (X k : ℝ) := by
    have h7 : (L k) ^ (7 : ℝ) = (L k) ^ (7 : ℕ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : (X k : ℝ) ^ (1 : ℝ) = (X k : ℝ) := Real.rpow_one _
    rw [h7, h1] at hL7
    exact hL7
  have h500k : 500000 * (L k) ^ 6 ≤ (X k : ℝ) := by
    have hL6_nn : 0 ≤ (L k) ^ 6 := pow_nonneg hLpos.le 6
    have hmul : 500000 * (L k) ^ 6 ≤ L k * (L k) ^ 6 :=
      mul_le_mul_of_nonneg_right hL500k hL6_nn
    have hpow : L k * (L k) ^ 6 = (L k) ^ 7 := by ring
    linarith only [hmul, hpow, hL7_nat]
  have hexp_eq :
      -2 * (((1 : ℝ) / 1000) * scale (X k)) ^ 2 / (X k : ℝ) =
        -((X k : ℝ) / (500000 * (L k) ^ 4)) := by
    rw [hsc_eq]
    field_simp [hXne, hLne]
    ring
  have hexp_le :
      -2 * (((1 : ℝ) / 1000) * scale (X k)) ^ 2 / (X k : ℝ) ≤ -(1 * (L k) ^ 2) := by
    rw [hexp_eq]
    have hden_pos : 0 < 500000 * (L k) ^ 4 := by positivity
    have hdiv : (L k) ^ 2 ≤ (X k : ℝ) / (500000 * (L k) ^ 4) := by
      rw [le_div_iff₀ hden_pos]
      have hmul : (L k) ^ 2 * (500000 * (L k) ^ 4) = 500000 * (L k) ^ 6 := by ring
      linarith only [hmul, h500k]
    linarith only [hdiv]
  have hmono : Real.exp (-2 * (((1 : ℝ) / 1000) * scale (X k)) ^ 2 / (X k : ℝ)) ≤
      Real.exp (-(1 * (L k) ^ 2)) := Real.exp_le_exp.mpr hexp_le
  linarith only [hH, hmono]

private lemma eventually_badWeight_zero_le :
    ∀ᶠ k : ℕ in Filter.atTop,
      badWeight k zeroCenterIdx ≤ 2 * Real.exp (-(1 * (L k) ^ 2)) := by
  filter_upwards [eventually_params, rebalance_eventually 1 (by norm_num),
    tendsto_L.eventually_ge_atTop 500000, log_pow_le_X_rpow 7 1 (by norm_num)] with
    k hpar hreb hL500k hL7
  rcases hpar with ⟨_, _, _, _, _, hhi, _, _⟩
  rcases hreb with ⟨hp01, _⟩
  simp only [badWeight, badEvent, packBadEvents_zeroCenterIdx]
  exact center_tail_bound hhi hp01 hL500k hL7 (B0_subset_JW k)

private lemma eventually_badWeight_pos_le :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.Icc 1 (H k), ∀ j : Fin 3,
        badWeight k (posCenterIdx h j) ≤ 2 * Real.exp (-(1 * (L k) ^ 2)) := by
  filter_upwards [eventually_params, rebalance_eventually 1 (by norm_num),
    tendsto_L.eventually_ge_atTop 500000, log_pow_le_X_rpow 7 1 (by norm_num)] with
    k hpar hreb hL500k hL7 h _hh j
  rcases hpar with ⟨_, _, _, _, _, hhi, _, _⟩
  rcases hreb with ⟨hp01, _⟩
  fin_cases j
  · simp only [badWeight, badEvent]
    exact center_tail_bound hhi hp01 hL500k hL7
      ((Pset_subset (center k h) (JW k ∩ win (center k h))).trans Finset.inter_subset_left)
  · simp only [badWeight, badEvent]
    exact center_tail_bound hhi hp01 hL500k hL7
      ((Aset_subset (center k h) (JW k ∩ win (center k h))).trans Finset.inter_subset_left)
  · simp only [badWeight, badEvent]
    exact center_tail_bound hhi hp01 hL500k hL7
      ((Dset_subset (center k h) (JW k ∩ win (center k h))).trans Finset.inter_subset_left)

private lemma eventually_sum_badWeight_lt_one :
    ∀ᶠ k : ℕ in Filter.atTop, ∑ i ∈ eventIndexSet k, badWeight k i < 1 :=
  eventually_sum_badWeight_lt_one_of_L4_bounds badWeight ((1 : ℝ) / 8) 1 1
    (by norm_num) (by norm_num) (by norm_num)
    eventually_badWeight_disc_le
    eventually_badWeight_zero_le
    eventually_badWeight_pos_le

theorem fb09_of_expectations
    (hExp : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ Q : Finset ℕ, Q ⊆ JW k → Disjoint Q (Z0 k) →
        |((Q ∩ B0 k).card : ℝ) - ∑ q ∈ B0 k, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
        let S := Q ∩ win (X k)
        ((1 : ℝ) / 50) * scale (X k) ≤ r (X k) S ∧
        ((1 : ℝ) / 50) * scale (X k) ≤ margin (X k) S ∧
        gap (X k) S ≤ -(((1 : ℝ) / 50) * scale (X k))) ∧
      (∀ h ∈ Finset.Icc 1 (H k),
        let n := center k h
        let P_all := Pset n (JW k ∩ win n)
        let A_all := Aset n (JW k ∩ win n)
        let D_all := Dset n (JW k ∩ win n)
        ∀ Q : Finset ℕ, Q ⊆ JW k →
          |((Q ∩ P_all).card : ℝ) - ∑ q ∈ P_all, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
          |((Q ∩ A_all).card : ℝ) - ∑ q ∈ A_all, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
          |((Q ∩ D_all).card : ℝ) - ∑ q ∈ D_all, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
          let S := Q ∩ win n
          ((1 : ℝ) / 50) * scale n ≤ r n S ∧
          ((1 : ℝ) / 50) * scale n ≤ margin n S ∧
          ((1 : ℝ) / 50) * scale n ≤ gap n S)) :
    (open scoped Classical in
    let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
    let rough := fun n x : ℕ =>
     ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
    let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
     Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
    let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
    let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
    let r := fun n S => ((keep n S).card:ℝ)
    let hits := fun n S => (keep n S).filter (hit n)
    let margin := fun n S => r n S - 4*((hits n S).card:ℝ)
    let gap := fun n S =>
     let a := ((hits n S).card:ℝ)
     let d := (((keep n S).filter fun q => ¬ Nat.Prime (n-q)).card:ℝ)
     r n S + 30*a - 10*d
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
     let X : ℕ := 2^k
     let L := Real.log X
     let H := ⌈L^2⌉₊
     let lo := (X:ℝ)/2
     let hi := 3*((X:ℝ)+2*H)/4
     let J : Finset ℕ := (Finset.range (X+2*H)).filter fun (q : ℕ) => Odd q ∧ lo < (q:ℝ) ∧ (q:ℝ) ≤ hi
     ∃ Q ∈ J.powerset,
      (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
       ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
        let V := Q.filter fun q => q % d = a ∧
         (l < (q:ℝ) ∨ (e = true ∧ l = q)) ∧ ((q:ℝ) < t ∨ (f = true ∧ (q:ℝ) = t))
        let main := if Nat.Coprime a d then (∫ y in l..t, 1/Real.log y)/(Nat.totient d:ℝ) else 0
        |(V.card:ℝ)-main| ≤ Real.sqrt X * L^2) ∧
      ∀ h ∈ Finset.range (H+1),
       let n := X+2*h
       let S := Q ∩ win n
       c*scale n ≤ r n S ∧ c*scale n ≤ margin n S ∧
        (if h = 0 then gap n S ≤ -(c*scale n) else c*scale n ≤ gap n S)) := by
  apply fb09_of_eventually_good ((1 : ℝ) / 50) (by norm_num)
  filter_upwards [hExp, rebalance_eventually 1 (by norm_num),
    sum_prefixSet_pPrime_eventually, condition1_of_disc_concentration,
    eventually_sum_badWeight_lt_one] with k hkExp hreb hPref hCond1 hBadLt
  rcases hreb with ⟨hp01, hBlock⟩
  have hPrefSum :
      ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, Nat.Coprime a d → ∀ m ≤ numBlks k,
        (∑ q ∈ prefixSet k d a m, pPrime k q) =
          (∫ y in lo k..blkEndR k m, 1 / Real.log y) / (d.totient : ℝ) :=
    hPref (fun j hj b hb hcop => (hBlock j hj b hb hcop).2.2.2)
  obtain ⟨Q, hQmem, hpNe, hGood⟩ :=
    exists_good_of_sum_bad_lt_one hp01 (eventIndexSet k) (badEvent k) hBadLt
  have hQJW : Q ⊆ JW k := Finset.mem_powerset.mp hQmem
  have hQJ : Q ∈ (J k).powerset := Finset.mem_powerset.mpr (hQJW.trans (JW_subset_J k))
  have hDisjZ0 : Disjoint Q (Z0 k) := disjoint_Z0_of_pPrime_ne_zero hpNe
  rcases (forall_not_packBadEvents_iff k (badDisc k) (badZero k) (badP k) (badA k) (badD k) Q).mp
    hGood with ⟨hGoodDisc, hGoodZero, hGoodPos⟩
  refine ⟨Q, hQJ, ?_, ?_⟩
  · apply hCond1 Q hQJW
    intro d hd a ha hcop m hm
    have hmR : m ∈ Finset.range (numBlks k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hnb := hGoodDisc d hd a ha m hmR
    have hle :
        |((Q ∩ prefixSet k d a m).card : ℝ) - ∑ q ∈ prefixSet k d a m, pPrime k q| ≤
          ((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2 := by
      apply not_lt.mp
      intro hlt
      exact hnb ⟨hcop, hlt⟩
    rw [hPrefSum d hd a ha hcop m hm] at hle
    exact hle
  · apply forall_centers_good_of_zero_and_pos
    · have hcn : center k 0 = X k := by simp [center]
      have hB0 : |((Q ∩ B0 k).card : ℝ) - ∑ q ∈ B0 k, pPrime k q| ≤
          ((1 : ℝ) / 1000) * scale (X k) := not_lt.mp hGoodZero
      dsimp only
      rw [hcn]
      exact hkExp.1 Q hQJW hDisjZ0 hB0
    · intro h hh
      rcases hGoodPos h hh with ⟨hGP, hGA, hGD⟩
      exact hkExp.2 h hh Q hQJW (not_lt.mp hGP) (not_lt.mp hGA) (not_lt.mp hGD)

end Fb09
