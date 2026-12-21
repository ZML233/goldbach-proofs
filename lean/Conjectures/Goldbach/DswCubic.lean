import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure05
import Conjectures.Goldbach.DswCubic.Prop26Bridge
import Conjectures.Goldbach.DswCubic.Prop33Bridge
import Conjectures.Goldbach.DswCubic.MinPrimeBridge
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3UnsignedAndGrid DswCubicOT.Char3ConcreteUnsigned
open DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open Conjectures.Goldbach.DswCubic.Prop33Bridge
open Conjectures.Goldbach.DswCubic.MinPrimeBridge

namespace Conjectures.Goldbach.DswCubicAssembly

noncomputable section

/-- Unconditional assembly of all 6 analytic fields of `ConcreteChar3AnalyticCore F`
over every finite field `F` of characteristic 3. -/
theorem concreteChar3AnalyticCore_proof (F : Type) [Field F] [Fintype F] [CharP F 3] :
    ConcreteChar3AnalyticCore F := by
  refine ⟨concrete_unsigned_vanish_unconditional (char3_two_lt_card F), ?_, ?_, ?_, ?_, ?_⟩
  · -- Field #9: Proposition 3.3 single-row cancellation
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      have h := concrete_prop33_single_row_proof (F := F) 0 (79 / 200) 0 (17 / 50) δ
        (Set.Ioc 0 (79 / 200)) (Set.Ioc 0 (17 / 50)) (fun _ => -1) id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun _ _ => by norm_num)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
      refine vanishes_congr' (fun κ n slope h => ?_) h
      change directedRoughDiscrepancy F κ n slope h (signedCutoffType n (79 / 200)) (char3ZL1aType n) = _
      rw [signedCutoffType_eq_ZRawType, char3ZL1aType_eq_ZRawType]
    · intro δ hδ hM
      exact concrete_prop33_single_row_proof (F := F) 0 (10 / 27) 0 (10 / 27) δ
        (Set.Ioc 0 (10 / 27)) (Set.Ioc 0 (10 / 27)) id id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #10: zero-sign single-row vanishing
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      exact concrete_zero_sign_vanish (F := F) concrete_prop33_single_row_proof hδ
        (Set.Ioc 0 (17 / 50)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
    · intro δ hδ hM
      exact concrete_zero_sign_vanish (F := F) concrete_prop33_single_row_proof hδ
        (Set.Ioc (17 / 50) (10 / 27)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #11: minimal-prime deletion (`minDeleted1a` and `minDeleted1b`)
    exact char3_min_prime_deletion_proof F
  · -- Field #12: Proposition 2.6 reflection estimate `(signedTHigh, signedZL1b)`
    intro δ hδ hM
    have h := prop26_weighted_vanish (F := F) (17 / 50) (10 / 27) (1 / 2) (11 / 20) δ
      (Set.Ioc (17 / 50) (10 / 27)) (Set.Ico (1 / 2) (11 / 20)) id tieWeight hδ
      (by norm_num) (by norm_num)
      (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
      (fun t ht => by norm_num; exact ⟨ht.1, ht.2.le⟩)
      (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
      (fun t _ => by unfold tieWeight; split_ifs <;> norm_num) hM
    refine vanishes_congr' (fun κ n slope h => ?_) h
    change directedRoughDiscrepancy F κ n slope h (char3THighType n) (char3ZL1bType n) = _
    rw [char3THighType_eq_ZRawType, char3ZL1bType_eq_ZRawType]
  · -- Field #13: high triangle `(signedZH, signedZH)` via 12x12 grid dichotomy
    intro _ _ _ _ _ _
    have hcell_bounds : ∀ k : Fin highGridN, ∀ t ∈ highCellInterval k.val,
        ((highGridPt k.val : ℚ) : ℝ) ≤ t ∧ t ≤ ((highGridPt (k.val + 1) : ℚ) : ℝ) := by
      intro k t ht
      unfold highCellInterval at ht
      split_ifs at ht with hk0
      · rw [hk0]; exact ⟨ht.1.le, ht.2.le⟩
      · exact ⟨ht.1, ht.2.le⟩
    have hcell_hi : ∀ k : Fin highGridN, highGridPt (k.val + 1) ≤ 3 / 4 := fun k =>
      (highGridPt_mono (Nat.succ_le_of_lt k.isLt)).trans
        (highGridPt_end.le.trans (by norm_num))
    have hid_le : ∀ k : Fin highGridN, ∀ t ∈ highCellInterval k.val, |id t| ≤ 1 := by
      intro k t ht
      have hb := hcell_bounds k t ht
      have h0 : (0 : ℝ) ≤ ((highGridPt k.val : ℚ) : ℝ) := by
        have : (0 : ℚ) ≤ highGridPt k.val :=
          (by unfold highGridPt; norm_num : (0 : ℚ) ≤ highGridPt 0).trans (highGridPt_mono (Nat.zero_le _))
        exact_mod_cast this
      have h1 : ((highGridPt (k.val + 1) : ℚ) : ℝ) ≤ 1 := by
        have : highGridPt (k.val + 1) ≤ 1 := (hcell_hi k).trans (by norm_num)
        exact_mod_cast this
      rw [id_eq, abs_le]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hgrid : ∀ κ n slope h,
        tagDDir F κ n slope h .signedZH .signedZH =
          ∑ i : Fin highGridN, ∑ j : Fin highGridN,
            directedRoughDiscrepancy F κ n slope h
              (ZRawType n (highCellInterval i.val) id)
              (ZRawType n (highCellInterval j.val) id) := by
      intro κ n slope h
      change directedRoughDiscrepancy F κ n slope h (char3ZHType n) (char3ZHType n) = _
      have hZH : char3ZHType n = fun m => ∑ i : Fin highGridN, ZRawType n (highCellInterval i.val) id m := by
        funext m
        exact char3ZH_eq_sum_highCells (partWeight n m)
      rw [hZH, directedRoughDiscrepancy_finset_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact directedRoughDiscrepancy_finset_sum_right _ κ n slope h _ _
    have hcell_le : ∀ i j : Fin highGridN, i ≤ j →
        VanishesUniformly (F := F) (fun κ n slope h =>
          directedRoughDiscrepancy F κ n slope h
            (ZRawType n (highCellInterval i.val) id)
            (ZRawType n (highCellInterval j.val) id)) := by
      intro i j hij
      rcases highGrid_box_dichotomy i j hij with hlo | hhi
      · exact concrete_prop33_single_row_proof (F := F) _ _ _ _ (1 / 4000)
          (highCellInterval i.val) (highCellInterval j.val) id id
          (by norm_num) (hcell_bounds i) (hcell_bounds j) (hid_le i) (hid_le j) hlo
      · exact vanishesUniformly_directed_swap <|
          prop26_weighted_vanish (F := F) _ _ _ _ (1 / 600)
            (highCellInterval i.val) (highCellInterval j.val) id id
            (by norm_num) (hcell_hi i) (hcell_hi j)
            (hcell_bounds i) (hcell_bounds j) (hid_le i) (hid_le j) hhi
    have hcell : ∀ i j : Fin highGridN,
        VanishesUniformly (F := F) (fun κ n slope h =>
          directedRoughDiscrepancy F κ n slope h
            (ZRawType n (highCellInterval i.val) id)
            (ZRawType n (highCellInterval j.val) id)) := by
      intro i j
      rcases le_total i j with hij | hji
      · exact hcell_le i j hij
      · exact vanishesUniformly_directed_swap (hcell_le j i hji)
    exact vanishes_congr' hgrid
      (vanishes_finset_sum Finset.univ _ fun i _ => vanishes_finset_sum Finset.univ _ fun j _ => hcell i j)

end

end Conjectures.Goldbach.DswCubicAssembly

theorem Conjectures.Goldbach.DswCubic : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    (ringChar K = 3) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ 0 + ε) := by
  classical
  intro K _ _ q S prime count hchar3 ε hε
  have : CharP K 3 := ringChar.of_eq hchar3
  have H := Conjectures.Goldbach.DswCubicAssembly.concreteChar3AnalyticCore_proof K
  obtain ⟨κ₀, hκ₀, hvan⟩ := concrete_char3_prime_discrepancy_vanish H (ε / 2) (by linarith)
  have hev : ∀ᶠ n in atTop, ∀ (slope : Kˣ) (h : K[X]), h ∈ admissibleShift K n slope →
      relativeError K n slope h ≤ ε := by
    filter_upwards [char3_tagD_prime_pair_bridge K κ₀ hκ₀ (ε / 2) (by linarith),
      hvan κ₀ hκ₀ le_rfl] with n hbr hv slope h hh
    have h1 := hbr slope h hh
    have h2 := hv slope h hh
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₀ 1, fun n hn a ha h hh0 hdeg => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  let slope : Kˣ := Units.mk0 a ha
  have hadm : h ∈ admissibleShift K n slope := by
    refine ⟨hh0, ?_⟩
    simp only [DswCubicOT.V, Polynomial.mem_degreeLT, slope, Units.val_mk0]
    by_cases h0 : h - Polynomial.C (1 - a) * Polynomial.X ^ n = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast hdeg
  have hrel := hN₀ n hn0 slope h hadm
  have hS_eq : S h = singularSeries K h := by
    dsimp only [S]
    unfold singularSeries singularLocalFactor polyNorm
    refine tprod_congr fun P => ?_
    have hne : P.val ≠ 0 := P.property.1.ne_zero
    simp only [hne, ite_false, Nat.cast_pow, one_div, inv_pow]
    rfl
  have hcount_eq : count n a h = pairCount K n slope h := by
    dsimp only [count]
    unfold pairCount
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
    simp only [Set.mem_setOf_eq, prime, DswCubicOT.P, DswCubicOT.M, DswCubicOT.affine, slope, Units.val_mk0]
    tauto
  rw [hS_eq, hcount_eq, zero_add]
  exact hrel
