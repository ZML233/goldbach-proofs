import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalMeanMarks
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalMeanEmp
import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Even

/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
   Adapted from xiao-qiu-qiu's OddtwinSignedSieveProducts/Even.lean
   and RectBound.lean, commit 17e32bd8b4538ac3c0867bbf017eb38c4cfea56f.
   The two centers are independent parameters in the unit interval. -/

section
/- Based on OddtwinMinimalPrimeCell.Bridge, OddtwinLowUnsignedFourSquare.Limit
   and OddtwinLowUnsignedCounts.Far in CGandGameEngineLearner/goldbach-proofs,
   Apache License 2.0. The second mark stays signed throughout. -/

namespace PortalMean
open FruitG1 FruitG1.PrimeBand

open scoped Classical
open OddtwinFourMarginCellProof
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.WeightedBox

noncomputable section

lemma rect_affine (n : ℕ) (a b center : ℝ) :
    Zc n center (Set.Ico a b) = ZcBox n a b center := by
  funext m
  dsimp only [Zc, ZcBox, DswCubicOT.RoughDiscrepancy.partLabels,
    DswCubicOT.RoughDiscrepancy.partWeight, mLabels]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hm : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b
  · simp only [hm, ↓reduceIte]
    by_cases ht : (∑ x ∈ S, (x.1.1 : ℝ) / n) = 1/2 <;> (simp only [ht, ↓reduceIte]; rfl)
  · simp only [hm, ↓reduceIte]

private lemma z_scaled (n : ℕ) (a b d : ℝ) :
    ZcBox n a b d = MinimalCell.scaledA a b d n := by
  funext m
  simp only [ZcBox, MinimalCell.scaledA, div_one]
  rfl

private lemma z_bound {a b d : ℝ} (ha : 0 < a) (hb : b < 1/2) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (m : Multiset ℕ) : |ZcBox n a b d m| ≤ (2:ℝ)^m.card := by
  rw [z_scaled]
  exact MinimalCell.scaled_A_bound a b ha hb n d hd.1 hd.2 m

private lemma head_eq (l e c : ℝ) (n : ℕ) :
    multiMark n e (signedHead l e c n) = plain l e c n :=
  funext (plain_expansion c l e n)

private theorem unsigned (F : Type) [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F)
    {a b l e c d : ℝ} (ha : 0 < a) (hb : b < 1/2) (hl : 0 < l) (hle : l < e)
    (he : e < 1/2) (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (plain l e c n) (ZcBox n a b d)) := by
  have h := vanishes_weighted (F := F) hq (B := 1) (C₁ := 0) (C₂ := 1)
    (hl.trans hle).le he zero_le_one le_rfl zero_le_one
    (fun _ => signedHead l e c)
    (fun _ n m => signedHead_bound c hc hl he n m _)
    (fun _ n m => signedHead_bound c hc hl he n m _)
    (fun n => ZcBox n a b d)
    (fun n _ m _ _ => by rw [zero_add, one_mul]; exact z_bound ha hb hd n m)
  simpa only [head_eq] using h

/- The unsigned head may have a large model. Third-order decay on the
   second variable compensates its inverse square bound. -/
private theorem model_product (F : Type) [Field F] [Fintype F]
    {a b d : ℝ} (ha : 0 < a) (hb : b < 1/2) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (T : ℕ → Multiset ℕ → ℝ) (hT : ∀ n m, |T n m| ≤ (2:ℝ)^m.card) :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (T n) * modelMeasure κ n (ZcBox n a b d)) := by
  intro ε hε
  obtain ⟨C, hC, k, hk, H⟩ :=
    Conjectures.Goldbach.DswCubic.ModelDecay.abs_modelMeasure_ZRawType_le
      (by norm_num : (0:ℝ) < 1/4) (Set.Ico a b) (MinimalCell.w d)
      (fun _ ht => by linarith only [hb, ht.2])
      (fun _ ht => MinimalCell.w_le ha hb hd.1 hd.2 ht) 3
  refine ⟨min k (min (1/2) (ε/(3*C))), by positivity, fun κ hκ hκk => ?_⟩
  simp only [le_min_iff] at hκk
  have hκ1 : κ < 1 := lt_of_le_of_lt hκk.2.1 (by norm_num)
  filter_upwards [H κ hκ hκk.1, Filter.eventually_ge_atTop (1:ℕ)] with n hn hn' _ _ _
  have hg : |modelMeasure κ n (ZcBox n a b d)| ≤ C * κ^3 := by
    rw [z_scaled, MinimalCell.aeq]
    exact hn
  rw [abs_mul]
  refine (mul_le_mul (MovingLow.model_bound hκ hκ1 hn' (T n) (hT n)) hg
    (abs_nonneg _) (by positivity)).trans ?_
  calc
    3 * (κ⁻¹)^2 * (C * κ^3) = κ * (3*C) := by
      field_simp
    _ ≤ ε := (le_div_iff₀ (by positivity : 0 < 3*C)).mp hκk.2.2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem rectangle (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    {r a b l e c d : ℝ} (ha : 1/3 ≤ a) (hab : a<b) (hbl : b≤l)
    (hle : l<e) (he : e≤19/40) (hr : 0<r) (hra : r<a) (hrb : r+2*b<1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (ready : FruitG1.Average.MeanReady F r a b l e) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h (PrimeBand.Zc n c (Set.Ico l e))
        (PrimeBand.Zc n d (Set.Ico a b))) := by
  have ho : Odd (Fintype.card F) := by
    apply Nat.odd_iff.mpr
    apply FiniteField.odd_card_of_char_ne_two
    intro h
    have hz := CharP.cast_eq_zero F (ringChar F)
    rw [h] at hz
    exact h2 (by simpa using hz)
  have hq : 3 ≤ Fintype.card F := by
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have ho' := Nat.odd_iff.mp ho
    omega
  have ha₀ : 0 < a := hr.trans hra
  have hl : 1/3 < l := (ha.trans_lt hab).trans_le hbl
  have hl₀ : 0 < l := (ha₀.trans hab).trans_le hbl
  have he₂ : e < 1/2 := by linarith only [he]
  have hb₂ : b < 1/2 := (hbl.trans_lt hle).trans he₂
  have hr4 : 4*r < 1+a := by linarith only [ha,hab,hrb]
  let g := fun n => ZcBox n a b d
  have hdrop : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (dropped r l e c n) (g n)) := by
    simp only [g, z_scaled, ← MinimalCell.raw_bridge]
    exact FruitG1.Even.low_emp F ho a b r ha₀ hab hb₂ hr hr4 hrb (dropped r l e c)
      (dropped_bound c hc hl₀ he₂ r) (dropped_zero c r l e) d hd.1 hd.2
  have hv : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (evenMark r n l e c) (g n)) := by
    refine FruitG1.Even.normalize hq (fun n => evenMark r n l e c) g ?_
    intro ε hε
    exact emp_bound F hq ha ((hbl.trans hle.le).trans he) hl he hc hd ready hε
  simp only [HalfIntermediate.hat_D, rect_affine]
  exact combine c F he₂ g hdrop hv (unsigned F hq ha₀ hb₂ hl₀ hle he₂ hc hd)
    (model_product F ha₀ hb₂ hd (fun n => ZcBox n l e c) (z_bound hl₀ he₂ hc))
    (model_product F ha₀ hb₂ hd (plain l e c) (plain_bound c hc hl₀ he₂))

end
end PortalMean
end
