import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.TriangleLogSaving.Fb09.Primorial
import Conjectures.TriangleLogSaving.Fb09.CrtCount
import Conjectures.TriangleLogSaving.Fb09.Blocks
import Conjectures.TriangleLogSaving.Fb09.ContinuousEndpointsCore

noncomputable section

namespace Fb09

open scoped Classical

private lemma three_le_lo_of_eleven_le {k : ℕ} (hk : 11 ≤ k) : 3 ≤ lo k := by
  have hpow : 6 ≤ X k := by
    unfold X
    have h11 : 6 ≤ 2 ^ 11 := by norm_num
    exact le_trans h11 (Nat.pow_le_pow_right (by norm_num) hk)
  have hreal : (6 : ℝ) ≤ (X k : ℝ) := by exact_mod_cast hpow
  unfold lo
  linarith only [hreal]

private lemma blkStep_le_sqrt_X (k : ℕ) : (blkStep k : ℝ) ≤ Real.sqrt (X k) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnat : (blkStep k) ^ 2 ≤ X k := by
    unfold blkStep
    rw [sq]
    exact Nat.sqrt_le (X k)
  exact_mod_cast hnat

private lemma one_le_sqrt_X (k : ℕ) : (1 : ℝ) ≤ Real.sqrt (X k) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnat : 1 ≤ X k := by
    unfold X
    exact Nat.one_le_two_pow
  have hreal : (1 : ℝ) ≤ (X k : ℝ) := by exact_mod_cast hnat
  linarith only [hreal]

private lemma error_budget_le {k : ℕ} (hL : 8 ≤ L k) :
    2 * (((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) + 12 * (blkStep k : ℝ) + 12 ≤
      Real.sqrt (X k) * (L k) ^ 2 := by
  have hstep : (blkStep k : ℝ) ≤ Real.sqrt (X k) := blkStep_le_sqrt_X k
  have hone : (1 : ℝ) ≤ Real.sqrt (X k) := one_le_sqrt_X k
  have hS0 : 0 ≤ Real.sqrt (X k) := Real.sqrt_nonneg _
  have hLsq : (48 : ℝ) ≤ (L k) ^ 2 := by nlinarith only [hL]
  have hprod : 24 * Real.sqrt (X k) ≤ ((1 : ℝ) / 2) * Real.sqrt (X k) * (L k) ^ 2 := by
    nlinarith only [hS0, hLsq]
  linarith only [hstep, hone, hprod]

theorem sum_prefixSet_pPrime_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      (∀ j < numBlks k, ∀ b < W k, Nat.Coprime b (W k) →
        (∑ q ∈ Bja k j b, pPrime k q) =
          (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ)) →
      ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, Nat.Coprime a d → ∀ m ≤ numBlks k,
        (∑ q ∈ prefixSet k d a m, pPrime k q) =
          (∫ y in lo k..blkEndR k m, 1 / Real.log y) / (d.totient : ℝ) := by
  filter_upwards [eventually_params, two_dvd_W] with k hpar h2W
  rcases hpar with ⟨hk11, _, hstep4, hnum2, _, hhi_lt_X, _, _⟩
  have hstep1 : 1 ≤ blkStep k := by omega
  have hnum1 : 1 ≤ numBlks k := by omega
  have hlo3 : 3 ≤ lo k := three_le_lo_of_eleven_le hk11
  have hPart : JW k = (Finset.range (numBlks k)).biUnion (B k) :=
    JW_eq_biUnion_B hk11 hhi_lt_X h2W hstep1 hnum1
  have hDisj : Set.PairwiseDisjoint ↑(Finset.range (numBlks k)) (B k) :=
    pairwiseDisjoint_B k hstep1 hnum1
  have hBsub : ∀ j < numBlks k, ∀ q ∈ B k j, blkLo k j < q ∧ q ≤ blkHi k j :=
    fun _ _ _ hq => (Finset.mem_filter.mp hq).2
  have hMono : ∀ j < numBlks k, blkHi k j ≤ blkEnd k (j + 1) ∧ blkEnd k j = blkLo k j :=
    blkHi_le_blkEnd_succ k
  intro hBlockSum d hdIcc a ha hcop m hm
  have hd_mem := Finset.mem_Icc.mp hdIcc
  have hd : d ∣ W k := dvd_W_of_le_w hd_mem.1 hd_mem.2
  have hFiber :
      ((Finset.range (W k)).filter fun b => b % d = a ∧ Nat.Coprime b (W k)).card * d.totient =
        (W k).totient := by
    convert card_modEq_coprime_fiber (W_pos k) hd ha hcop using 2
  have hIntTel :
      (∑ j ∈ Finset.range m, ∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) =
        ∫ y in lo k..blkEndR k m, 1 / Real.log y :=
    integral_sum_blks_eq_blkEndR hlo3 hm
  exact sum_prefixSet_pPrime hm hd ha hcop hPart hDisj hBsub hMono hBlockSum hFiber hIntTel

theorem condition1_of_disc_concentration :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ Q : Finset ℕ, Q ⊆ JW k →
        (∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, Nat.Coprime a d → ∀ m ≤ numBlks k,
          |((Q ∩ prefixSet k d a m).card : ℝ) -
            (∫ y in lo k..blkEndR k m, 1 / Real.log y) / (d.totient : ℝ)| ≤
            ((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) →
        ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d,
          ∀ l t : ℝ, lo k ≤ l → l ≤ t → t ≤ hi k → ∀ e f : Bool,
            |((intervalFilter Q d a l t e f).card : ℝ) - mainTerm d a l t| ≤
              Real.sqrt (X k) * (L k) ^ 2 := by
  filter_upwards [Filter.eventually_ge_atTop 11, tendsto_L.eventually_ge_atTop 8] with k hk11 hL8
  have hlo3 : 3 ≤ lo k := three_le_lo_of_eleven_le hk11
  have hE : (0 : ℝ) ≤ ((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2 := by positivity
  have hBudget := error_budget_le hL8
  intro Q hQ hConc d hd a ha l t hl hlt ht e f
  have hBound := continuous_endpoints_all hQ hlo3 hE hConc d hd a ha l t hl hlt ht e f
  exact le_trans hBound hBudget

end Fb09
