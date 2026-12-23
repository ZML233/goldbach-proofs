import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalMeanSlices
import Conjectures.Goldbach.DswCubic.RoughDiscrepancy

/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
   Adapted from xiao-qiu-qiu's OddtwinSignedSieveProducts/Even.lean,
   commit 17e32bd8b4538ac3c0867bbf017eb38c4cfea56f.
   The center may be chosen anywhere in the unit interval. -/

section
/- The two marks use the labelled expansion of OddtwinFourMarginCell.Model
   in CGandGameEngineLearner/goldbach-proofs, Apache License 2.0.
   The complement is the factor A of X = E A. Only its degrees are cut. -/

namespace PortalMean

open scoped Classical
open Finset OddtwinFourMarginCellProof FruitG1.Average

noncomputable section

def weight (l e center : ℝ) (n : ℕ) (d : Multiset ℕ) : ℝ :=
  let t := (d.sum : ℝ) / n
  if t ∈ Set.Ico l e then t - center else 0

def plain (l e center : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  mMark m (fun d _ => weight l e center n d)

def dropped (r l e center : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  mMark m (fun d c => weight l e center n d * ((-1:ℝ)^c.card + 1 - 2 * parityCut r n c))

lemma label_sum (m : Multiset ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) :
    mMark m f = ∑ S : Finset ↥(mLabels m),
      f (S.val.map fun x => x.1.1) ((univ \ S).val.map fun x => x.1.1) := by
  have h := as_fin (fun x : ↥(mLabels m) => x.1.1) univ f
  rw [mLabels_map_fst, powerset_univ] at h
  exact h.symm

lemma balance (center : ℝ) {e : ℝ} (he : e < 1/2) (r l : ℝ) (n : ℕ) (m : Multiset ℕ) :
    ZcBox n l e center m + plain l e center n m =
      dropped r l e center n m + 2 * PortalMean.evenMark r n l e center m := by
  rw [Zc_eq_mMark n center l e he]
  unfold plain dropped PortalMean.evenMark
  simp only [label_sum, weight]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

lemma dropped_zero (center r l e : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ j ∈ m, r * (n : ℝ) ≤ (j : ℝ)) : dropped r l e center n m = 0 := by
  have hzero (d : Multiset ℕ) : weight l e center n d *
      ((-1:ℝ)^(m-d).card + 1 - 2 * parityCut r n (m-d)) = 0 := by
    have hc : ∀ j ∈ m-d, r * (n : ℝ) ≤ (j : ℝ) :=
      fun j hj => hm j (Multiset.mem_of_le (Multiset.sub_le_self _ _) hj)
    unfold parityCut
    rcases Nat.even_or_odd (m-d).card with h | h
    · rw [ite_eq_left ⟨h, hc⟩, h.neg_one_pow]
      ring
    · rw [ite_eq_right (fun hk => Nat.not_even_iff_odd.mpr h hk.1), h.neg_one_pow]
      ring
  simp only [dropped, mMark, hzero]
  simp

lemma weight_bound (center : ℝ) (hcenter : center ∈ Set.Icc (0:ℝ) 1) {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (n : ℕ) (m : Multiset ℕ) :
    |weight l e center n m| ≤ 1 := by
  unfold weight
  dsimp only
  split
  next ht =>
    rw [abs_le]
    constructor <;> linarith only [hl, he, ht.1, ht.2, hcenter.1, hcenter.2]
  next => norm_num

private lemma mark_bound {C : ℝ} (m : Multiset ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ)
    (hf : ∀ d c, |f d c| ≤ C) : |mMark m f| ≤ C * 2^m.card := by
  have hc : Fintype.card ↥(mLabels m) = m.card := by
    have h := congrArg Multiset.card (mLabels_map_fst m)
    rw [Multiset.card_map] at h
    exact (Finset.card_univ (α := ↥(mLabels m))).symm.trans h
  rw [label_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => C) fun _ _ => hf _ _).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_finset, hc, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm]

lemma plain_bound (center : ℝ) (hcenter : center ∈ Set.Icc (0:ℝ) 1) {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (n : ℕ) (m : Multiset ℕ) :
    |plain l e center n m| ≤ (2:ℝ)^m.card := by
  exact (mark_bound m (fun d _ => weight l e center n d)
    (fun d _ => weight_bound center hcenter hl he n d)).trans_eq (one_mul _)

lemma dropped_bound (center : ℝ) (hcenter : center ∈ Set.Icc (0:ℝ) 1) {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (r : ℝ)
    (n : ℕ) (m : Multiset ℕ) : |dropped r l e center n m| ≤ 6 * (2:ℝ)^m.card := by
  unfold dropped
  apply mark_bound
  intro d c
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_bound center hcenter hl he n d)).trans ?_
  have hs : |(-1:ℝ)^c.card| ≤ 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [abs_le] at hs ⊢
  unfold parityCut
  split <;> constructor <;> linarith only [hs.1, hs.2]

end
end PortalMean
end

section
/- Based on OddtwinLowUnsignedFourSquare.Mark, OddtwinFourMarginCell.Model
   and DswCubic.RoughDiscrepancy in CGandGameEngineLearner/goldbach-proofs,
   Apache License 2.0. -/

namespace PortalMean

open scoped Classical
open Finset OddtwinFourMarginCellProof FruitG1.Average
open DswCubicOT.Mark DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy

noncomputable section

/- The divisor sign cancels the sign in the weighted sum, leaving plain. -/
def signedHead (l e center : ℝ) (n : ℕ) (d : Multiset ℕ) : ℝ :=
  (-1:ℝ)^d.card * weight l e center n d

lemma signedHead_bound (center : ℝ) (hcenter : center ∈ Set.Icc (0:ℝ) 1) {l e : ℝ} (hl : 0 < l) (he : e < 1/2)
    (n : ℕ) (m : Multiset ℕ) (k : ℕ) : |signedHead l e center n m| ≤ 1 * (8:ℝ)^k := by
  rw [signedHead, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
  exact (weight_bound center hcenter hl he n m).trans (one_le_pow₀ (by norm_num))

lemma plain_expansion (center l e : ℝ) (n : ℕ) (m : Multiset ℕ) :
    (∑ S : Finset ↥(partLabels m), if mass (partWeight n m) S ≤ e then
      mobiusSign S * signedHead l e center n (S.val.map fun x => x.1.1) else 0) =
    plain l e center n m := by
  rw [plain, label_sum]
  refine sum_congr rfl fun S _ => ?_
  let d := S.val.map (fun x : ↥(partLabels m) => x.1.1)
  have ht : mass (partWeight n m) S = (d.sum : ℝ) / n := by
    unfold mass partWeight d
    rw [← Finset.sum_div]
    congr 1
    change (S.val.map (Nat.cast (R := ℝ) ∘ fun x : ↥(partLabels m) => x.1.1)).sum = _
    rw [← Multiset.map_map, Nat.cast_multiset_sum]
  have hc : d.card = S.card := Multiset.card_map _ _
  change (if mass (partWeight n m) S ≤ e then
    (-1:ℝ)^S.card * ((-1:ℝ)^d.card * weight l e center n d) else 0) = weight l e center n d
  rw [ht, hc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  by_cases h : (d.sum : ℝ) / n ≤ e
  · exact ite_eq_left h
  · have hn : (d.sum : ℝ) / n ∉ Set.Ico l e := fun ht' => h ht'.2.le
    rw [ite_eq_right h]
    simp only [weight, ite_eq_right hn]

private lemma combine_bound {x u d v m t ε : ℝ} (h : x + u = d + 2*v)
    (hd : |d| ≤ ε/6) (hv : |v| ≤ ε/6) (hu : |u - t| ≤ ε/6)
    (hm : |m| ≤ ε/6) (ht : |t| ≤ ε/6) :
    |x - m| ≤ ε := by
  rw [abs_le] at hd hv hu hm ht ⊢
  constructor <;> linarith only [h, hd.1, hd.2, hv.1, hv.2, hu.1, hu.2, hm.1, hm.2, ht.1, ht.2]

set_option maxHeartbeats 1800000 in
theorem combine (center : ℝ) (F : Type) [Field F] [Fintype F] {r l e : ℝ} (he : e < 1/2)
    (g : ℕ → Multiset ℕ → ℝ)
    (hd : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (dropped r l e center n) (g n)))
    (hv : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (PortalMean.evenMark r n l e center) (g n)))
    (hu : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (plain l e center n) (g n)))
    (hm : VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (ZcBox n l e center) * modelMeasure κ n (g n)))
    (ht : VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (plain l e center n) * modelMeasure κ n (g n))) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (ZcBox n l e center) (g n)) := by
  refine vanishesUniformly_roughDiscrepancy_of_directed F
    (fun n => ZcBox n l e center) g ?_
  intro ε hε
  have hε' : 0 < ε/6 := by positivity
  obtain ⟨kd, hkd, D⟩ := hd _ hε'
  obtain ⟨kv, hkv, V⟩ := hv _ hε'
  obtain ⟨ku, hku, U⟩ := hu _ hε'
  obtain ⟨km, hkm, M⟩ := hm _ hε'
  obtain ⟨kt, hkt, T⟩ := ht _ hε'
  refine ⟨min (min kd kv) (min ku (min km kt)), by positivity, fun κ hκ hk => ?_⟩
  simp only [le_min_iff] at hk
  filter_upwards [D κ hκ hk.1.1, V κ hκ hk.1.2, U κ hκ hk.2.1,
    M κ hκ hk.2.2.1, T κ hκ hk.2.2.2] with n hd' hv' hu' hm' ht' s h hh
  have hsum : (fun m => ZcBox n l e center m + plain l e center n m) =
      (fun m => dropped r l e center n m + 2 * PortalMean.evenMark r n l e center m) :=
    funext (balance center he r l n)
  have hpair := congrArg (fun f => empiricalPairMeasure F κ n s h f (g n)) hsum
  rw [empiricalPairMeasure_add_left, empiricalPairMeasure_add_left,
    empiricalPairMeasure_const_mul_left] at hpair
  exact combine_bound hpair (hd' s h hh) (hv' s h hh) (hu' s h hh) (hm' s h hh) (ht' s h hh)

end
end PortalMean
end
