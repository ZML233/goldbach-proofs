import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryProgressionHyp.Audit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfLocal

open BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar

private lemma getLastD_eq_getD_sub_one {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getD (l.length - 1) d := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons b ys =>
      have h1 : (a :: b :: ys).getLastD d = (b :: ys).getLastD d := rfl
      rw [h1, ih (List.cons_ne_nil b ys)]
      simp

private lemma div_ordS18_eq_mul_zpow (x : ℝ) :
    x / (OrdS18 : ℝ) = x * (10 : ℝ) ^ (-18 : ℤ) := by
  have h18 : (OrdS18 : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by
    unfold OrdS18; norm_num
  rw [div_eq_mul_inv, h18, zpow_neg]; norm_cast

private theorem headProfValid_of_exact_cover
    (stepInv foldPrime : ℕ) (prim : Bool) (prof0 prof1 : List (ℤ × ℤ))
    (h3 : ∀ q ∈ (ordFoldBlock stepInv foldPrime).2, 3 ≤ q.1)
    (hnod : ((ordFoldBlock stepInv foldPrime).2.map Prod.fst).Nodup)
    (h0_len : 0 < prof0.length) (h1_len : 0 < prof1.length)
    (hmax0 : (maxThreshUB (ordFoldBlock stepInv foldPrime).2).1 ≤ prof0.length - 1)
    (hmax1 : (maxThreshUB (ordFoldBlock stepInv foldPrime).2).2 ≤ prof1.length - 1)
    (hcov0 : ∀ k, 0 ≤ k → k ≤ prof0.length - 1 →
      prof0.getD k (0, 0) = evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 0 prim k)
    (hcov1 : ∀ k, 0 ≤ k → k ≤ prof1.length - 1 →
      prof1.getD k (0, 0) = evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 1 prim k) :
    ∀ cap, HeadProfValid stepInv foldPrime prim cap prof0 prof1 := by
  have h0_ne : prof0 ≠ [] := List.ne_nil_of_length_pos h0_len
  have h1_ne : prof1 ≠ [] := List.ne_nil_of_length_pos h1_len
  intro cap
  refine ⟨h0_ne, h1_ne, ?_, ?_⟩
  · intro k _
    have hpr : (if k < prof0.length then prof0.getD k (0, 0) else prof0.getLastD (0, 0)) =
        evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 0 prim k := by
      split_ifs with hk
      · exact hcov0 k (Nat.zero_le k) (by lia)
      · rw [getLastD_eq_getD_sub_one prof0 (0, 0) h0_ne,
          hcov0 (prof0.length - 1) (Nat.zero_le _) le_rfl]
        exact BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.evalHeadProfileAt_saturate _ h3 0 prim (prof0.length - 1) k (by simpa using hmax0) (by lia)
    dsimp only
    rw [hpr]
    have hs := evalHeadProfileAt_sound (ordFoldBlock stepInv foldPrime).2 hnod h3 false prim k
    simpa [div_ordS18_eq_mul_zpow] using hs
  · intro k _
    have hpr : (if k < prof1.length then prof1.getD k (0, 0) else prof1.getLastD (0, 0)) =
        evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 1 prim k := by
      split_ifs with hk
      · exact hcov1 k (Nat.zero_le k) (by lia)
      · rw [getLastD_eq_getD_sub_one prof1 (0, 0) h1_ne,
          hcov1 (prof1.length - 1) (Nat.zero_le _) le_rfl]
        exact BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.evalHeadProfileAt_saturate _ h3 1 prim (prof1.length - 1) k (by simpa using hmax1) (by lia)
    dsimp only
    rw [hpr]
    have hs := evalHeadProfileAt_sound (ordFoldBlock stepInv foldPrime).2 hnod h3 true prim k
    simpa [div_ordS18_eq_mul_zpow] using hs

theorem headProfiles18Sound_local :
    (∀ cap, HeadProfValid 16 47 false cap (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2) ∧
    (∀ cap, HeadProfValid 16 47 true cap (headProf18 16 47 true).2.1 (headProf18 16 47 true).2.2) ∧
    (∀ cap, HeadProfValid 8 47 false cap (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2) ∧
    (∀ cap, HeadProfValid 8 47 true cap (headProf18 8 47 true).2.1 (headProf18 8 47 true).2.2) ∧
    (∀ cap, HeadProfValid 8 19 false cap (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2) ∧
    (∀ cap, HeadProfValid 8 19 true cap (headProf18 8 19 true).2.1 (headProf18 8 19 true).2.2) := by
  have h3_16 : ∀ q ∈ blk_16_47, 3 ≤ q.1 := by decide
  have hnod_16 : (blk_16_47.map Prod.fst).Nodup := by decide
  have coverage_16 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47
  have h3_8 : ∀ q ∈ blk_8_47, 3 ≤ q.1 := by decide
  have hnod_8 : (blk_8_47.map Prod.fst).Nodup := by decide
  have coverage_8 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47
  have h3_19 : ∀ q ∈ blk_8_19, 3 ≤ q.1 := by decide
  have hnod_19 : (blk_8_19.map Prod.fst).Nodup := by decide
  have coverage_19 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact headProfValid_of_exact_cover 16 47 false _ _ h3_16 hnod_16
      (by rw [hp18_16_47_s0_len.1]; decide) (by rw [hp18_16_47_s1_len.1]; decide)
      (by rw [hp18_16_47_s0_len.1]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.1]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (coverage_16.1 k h0 (by rw [hp18_16_47_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (coverage_16.2 k h0 (by rw [hp18_16_47_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 16 47 true _ _ h3_16 hnod_16
      (by rw [hp18_16_47_s0_len.2]; decide) (by rw [hp18_16_47_s1_len.2]; decide)
      (by rw [hp18_16_47_s0_len.2]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.2]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (coverage_16.1 k h0 (by rw [hp18_16_47_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (coverage_16.2 k h0 (by rw [hp18_16_47_s1_len.2] at hk; exact hk)).2)
  · exact headProfValid_of_exact_cover 8 47 false _ _ h3_8 hnod_8
      (by rw [hp18_8_47_s0_len.1]; decide) (by rw [hp18_8_47_s1_len.1]; decide)
      (by rw [hp18_8_47_s0_len.1]; change (maxThreshUB blk_8_47).1 ≤ _; rw [maxThreshUB_8_47])
      (by rw [hp18_8_47_s1_len.1]; change (maxThreshUB blk_8_47).2 ≤ _; rw [maxThreshUB_8_47])
      (fun k h0 hk => (coverage_8.1 k h0 (by rw [hp18_8_47_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (coverage_8.2 k h0 (by rw [hp18_8_47_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 8 47 true _ _ h3_8 hnod_8
      (by rw [hp18_8_47_s0_len.2]; decide) (by rw [hp18_8_47_s1_len.2]; decide)
      (by rw [hp18_8_47_s0_len.2]; change (maxThreshUB blk_8_47).1 ≤ _; rw [maxThreshUB_8_47])
      (by rw [hp18_8_47_s1_len.2]; change (maxThreshUB blk_8_47).2 ≤ _; rw [maxThreshUB_8_47])
      (fun k h0 hk => (coverage_8.1 k h0 (by rw [hp18_8_47_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (coverage_8.2 k h0 (by rw [hp18_8_47_s1_len.2] at hk; exact hk)).2)
  · exact headProfValid_of_exact_cover 8 19 false _ _ h3_19 hnod_19
      (by rw [hp18_8_19_s0_len.1]; decide) (by rw [hp18_8_19_s1_len.1]; decide)
      (by rw [hp18_8_19_s0_len.1]; change (maxThreshUB blk_8_19).1 ≤ _; rw [maxThreshUB_8_19])
      (by rw [hp18_8_19_s1_len.1]; change (maxThreshUB blk_8_19).2 ≤ _; rw [maxThreshUB_8_19])
      (fun k h0 hk => (coverage_19.1 k h0 (by rw [hp18_8_19_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (coverage_19.2 k h0 (by rw [hp18_8_19_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 8 19 true _ _ h3_19 hnod_19
      (by rw [hp18_8_19_s0_len.2]; decide) (by rw [hp18_8_19_s1_len.2]; decide)
      (by rw [hp18_8_19_s0_len.2]; change (maxThreshUB blk_8_19).1 ≤ _; rw [maxThreshUB_8_19])
      (by rw [hp18_8_19_s1_len.2]; change (maxThreshUB blk_8_19).2 ≤ _; rw [maxThreshUB_8_19])
      (fun k h0 hk => (coverage_19.1 k h0 (by rw [hp18_8_19_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (coverage_19.2 k h0 (by rw [hp18_8_19_s1_len.2] at hk; exact hk)).2)

end BuchstabSwitchingK2.FiniteSlabs.HeadProfLocal
