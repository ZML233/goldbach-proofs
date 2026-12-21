import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Columns
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Dyadic
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Ordinary

/-
SPDX-License-Identifier: Apache-2.0
The stronger dyadic payments and the total at two.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Dyadic readings on a sheet with a distinguished sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma dy3_wingPN (hd : (-1/2) ≤ δ) (hl : (5/16)*1 ≤ x) (hu : x ≤ (5/16)*(5/4)) :
    (13/16) + 0*x ≤ wingPay 2 x (5/4) δ := by
  have he : wingPay 2 x (5/4) δ =
      previousPN 2 x (5/4) δ - x/2 + joint (1/2) (2*x) (5/4) δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy3_risePN (hd : (-1/2) ≤ δ) (hl : (5/16)*(5/4) ≤ x) (hu : x ≤ (5/16)*(10/7)) :
    (1/4) + (1/2)*x ≤ risePay 2 x (5/4) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma dy3_doublePN (hd : (-1/2) ≤ δ) (hl : (5/16)*(10/7) ≤ x) (hu : x ≤ (5/16)*(9/5)) :
    (1/4) + 0*x ≤ doublePay 2 x (5/4) δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy3_threePN (hd : (-1/2) ≤ δ) (hl : (5/16)*(9/5) ≤ x) (hu : x ≤ (5/16)*2) :
    0 + (1/2)*x ≤ joint (1/2) x (5/4) δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Dyadic readings on a sheet with a distinguished sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma dy4_wingPN (hd : 0 ≤ δ) (hl : (3/8)*1 ≤ x) (hu : x ≤ (3/8)*(5/4)) :
    (9/8) + 0*x ≤ wingPay 2 x (3/2) δ := by
  have he : wingPay 2 x (3/2) δ =
      previousPN 2 x (3/2) δ - x/2 + joint (1/2) (2*x) (3/2) δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy4_risePN (hd : 0 ≤ δ) (hl : (3/8)*(5/4) ≤ x) (hu : x ≤ (3/8)*(10/7)) :
    (1/2) + (1/2)*x ≤ risePay 2 x (3/2) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma dy4_doublePN (hd : 0 ≤ δ) (hl : (3/8)*(10/7) ≤ x) (hu : x ≤ (3/8)*(9/5)) :
    1 + 0*x ≤ doublePay 2 x (3/2) δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy4_threePN (hd : 0 ≤ δ) (hl : (3/8)*(9/5) ≤ x) (hu : x ≤ (3/8)*2) :
    (1/2) + (1/2)*x ≤ joint (1/2) x (3/2) δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Joint payments using the extra dyadic contact on the preferred sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma pay2_dy3 (hp : p.val = 2) (hs : VBound p s (5/4)) (hδ : DerivAt F s (5/4) δ)
    (he : (-1/2) ≤ δ) :
    PayPN F s .D (5/16) (11/9*0.1951057 + fee true*(5/16)) := by
  have hh := fee_short
  refine envelope_deep hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (13/16) 0 (5/16))
    (r:=linearRead (1/4) (1/2) (5/16))
    (u:=linearRead (1/4) 0 (5/16))
    (v:=linearRead 0 (1/2) (5/16))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy3_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy3_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy3_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy3_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_dy3 (hp : p.val = 2) : Bid p (fee true) (5/4) (-1/2) 0.1951057 := by
  intro t hj _ _
  refine ⟨(5/16),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (5/4)
  exact pay2_dy3 hp hj.val.coe hδ he

lemma pay2_dy4 (hp : p.val = 2) (hs : VBound p s (3/2)) (hδ : DerivAt F s (3/2) δ)
    (he : 0 ≤ δ) :
    PayPN F s .D (3/8) (11/9*0.3804905 + fee true*(3/8)) := by
  have hh := fee_short
  refine envelope_deep hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (9/8) 0 (3/8))
    (r:=linearRead (1/2) (1/2) (3/8))
    (u:=linearRead 1 0 (3/8))
    (v:=linearRead (1/2) (1/2) (3/8))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy4_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy4_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy4_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy4_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_dy4 (hp : p.val = 2) : Bid p (fee true) (3/2) 0 0.3804905 := by
  intro t hj _ _
  refine ⟨(3/8),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (3/2)
  exact pay2_dy4 hp hj.val.coe hδ he

end Neighbours
end

/-
Dyadic readings on a sheet with a distinguished sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma dy5_wingPN (hd : (1/2) ≤ δ) (hl : (3/8)*1 ≤ x) (hu : x ≤ (3/8)*(5/4)) :
    (9/8) + 0*x ≤ wingPay 2 x (3/2) δ := by
  have he : wingPay 2 x (3/2) δ =
      previousPN 2 x (3/2) δ - x/2 + joint (1/2) (2*x) (3/2) δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy5_risePN (hd : (1/2) ≤ δ) (hl : (3/8)*(5/4) ≤ x) (hu : x ≤ (3/8)*(10/7)) :
    (3/4) + (1/2)*x ≤ risePay 2 x (3/2) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma dy5_doublePN (hd : (1/2) ≤ δ) (hl : (3/8)*(10/7) ≤ x) (hu : x ≤ (3/8)*(9/5)) :
    (3/4) + (1/2)*x ≤ doublePay 2 x (3/2) δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy5_threePN (hd : (1/2) ≤ δ) (hl : (3/8)*(9/5) ≤ x) (hu : x ≤ (3/8)*2) :
    (3/4) + (1/2)*x ≤ joint (1/2) x (3/2) δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Dyadic readings on a sheet with a distinguished sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma dy6_wingPN (hd : 1 ≤ δ) (hl : (1/2)*1 ≤ x) (hu : x ≤ (1/2)*(5/4)) :
    (3/2) + 0*x ≤ wingPay 2 x 2 δ := by
  have he : wingPay 2 x 2 δ =
      previousPN 2 x 2 δ - x/2 + joint (1/2) (2*x) 2 δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy6_risePN (hd : 1 ≤ δ) (hl : (1/2)*(5/4) ≤ x) (hu : x ≤ (1/2)*(10/7)) :
    1 + (1/2)*x ≤ risePay 2 x 2 δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma dy6_doublePN (hd : 1 ≤ δ) (hl : (1/2)*(10/7) ≤ x) (hu : x ≤ (1/2)*(9/5)) :
    (3/2) + 0*x ≤ doublePay 2 x 2 δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

lemma dy6_threePN (hd : 1 ≤ δ) (hl : (1/2)*(9/5) ≤ x) (hu : x ≤ (1/2)*2) :
    1 + (1/2)*x ≤ joint (1/2) x 2 δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Joint payments using the extra dyadic contact on the preferred sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma pay2_dy5 (hp : p.val = 2) (hs : VBound p s (3/2)) (hδ : DerivAt F s (3/2) δ)
    (he : (1/2) ≤ δ) :
    PayPN F s .D (3/8) (11/9*0.4182178 + fee true*(3/8)) := by
  have hh := fee_short
  refine envelope_deep hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (9/8) 0 (3/8))
    (r:=linearRead (3/4) (1/2) (3/8))
    (u:=linearRead (3/4) (1/2) (3/8))
    (v:=linearRead (3/4) (1/2) (3/8))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy5_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy5_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy5_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy5_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_dy5 (hp : p.val = 2) : Bid p (fee true) (3/2) (1/2) 0.4182178 := by
  intro t hj _ _
  refine ⟨(3/8),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (3/2)
  exact pay2_dy5 hp hj.val.coe hδ he

lemma pay2_dy6 (hp : p.val = 2) (hs : VBound p s 2) (hδ : DerivAt F s 2 δ)
    (he : 1 ≤ δ) :
    PayPN F s .D (1/2) (11/9*0.5694418 + fee true*(1/2)) := by
  have hh := fee_short
  refine envelope_deep hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (3/2) 0 (1/2))
    (r:=linearRead 1 (1/2) (1/2))
    (u:=linearRead (3/2) 0 (1/2))
    (v:=linearRead 1 (1/2) (1/2))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy6_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy6_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy6_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact dy6_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_dy6 (hp : p.val = 2) : Bid p (fee true) 2 1 0.5694418 := by
  intro t hj _ _
  refine ⟨(1/2),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) 2
  exact pay2_dy6 hp hj.val.coe hδ he

end Neighbours
end

/-
Dyadic readings on a sheet with a distinguished sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma long5_wingPN (hd : (1/2) ≤ δ) (hl : 0*1 ≤ x) (hu : x ≤ 0*(5/4)) :
    (7/8) + 0*x ≤ wingPay 2 x (3/2) δ := by
  have he : wingPay 2 x (3/2) δ =
      previousPN 2 x (3/2) δ - x/2 + joint (1/2) (2*x) (3/2) δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

lemma long5_risePN (hd : (1/2) ≤ δ) (hl : 0*(5/4) ≤ x) (hu : x ≤ 0*(10/7)) :
    (1/2) + 0*x ≤ risePay 2 x (3/2) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma long5_doublePN (hd : (1/2) ≤ δ) (hl : 0*(10/7) ≤ x) (hu : x ≤ 0*(9/5)) :
    (3/4) + 0*x ≤ doublePay 2 x (3/2) δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

lemma long5_threePN (hd : (1/2) ≤ δ) (hl : 0*(9/5) ≤ x) (hu : x ≤ 0*2) :
    (3/4) + 0*x ≤ joint (1/2) x (3/2) δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Dyadic readings on a sheet with a distinguished sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma long6_wingPN (hd : 1 ≤ δ) (hl : 0*1 ≤ x) (hu : x ≤ 0*(5/4)) :
    1 + 0*x ≤ wingPay 2 x 2 δ := by
  have he : wingPay 2 x 2 δ =
      previousPN 2 x 2 δ - x/2 + joint (1/2) (2*x) 2 δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

lemma long6_risePN (hd : 1 ≤ δ) (hl : 0*(5/4) ≤ x) (hu : x ≤ 0*(10/7)) :
    (1/2) + 0*x ≤ risePay 2 x 2 δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma long6_doublePN (hd : 1 ≤ δ) (hl : 0*(10/7) ≤ x) (hu : x ≤ 0*(9/5)) :
    1 + 0*x ≤ doublePay 2 x 2 δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

lemma long6_threePN (hd : 1 ≤ δ) (hl : 0*(9/5) ≤ x) (hu : x ≤ 0*2) :
    1 + 0*x ≤ joint (1/2) x 2 δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Joint payments using the extra dyadic contact on the preferred sign.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma pay2_long5 (hp : p.val = 2) (hs : VBound p s (3/2)) (hδ : DerivAt F s (3/2) δ)
    (he : (1/2) ≤ δ) :
    PayPN F s .D 0 (11/9*(27/88) + fee false*0) := by
  refine envelope_deep hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (7/8) 0 0)
    (r:=linearRead (1/2) 0 0)
    (u:=linearRead (3/4) 0 0)
    (v:=linearRead (3/4) 0 0)
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long5_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long5_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long5_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long5_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num

lemma bid2_long5 (hp : p.val = 2) : Bid p (fee false) (3/2) (1/2) (27/88) := by
  intro t hj _ _
  refine ⟨0,by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (3/2)
  exact pay2_long5 hp hj.val.coe hδ he

lemma pay2_long6 (hp : p.val = 2) (hs : VBound p s 2) (hδ : DerivAt F s 2 δ)
    (he : 1 ≤ δ) :
    PayPN F s .D 0 (11/9*(81/220) + fee false*0) := by
  refine envelope_deep hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead 1 0 0)
    (r:=linearRead (1/2) 0 0)
    (u:=linearRead 1 0 0)
    (v:=linearRead 1 0 0)
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long6_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long6_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long6_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact long6_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num

lemma bid2_long6 (hp : p.val = 2) : Bid p (fee false) 2 1 (81/220) := by
  intro t hj _ _
  refine ⟨0,by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) 2
  exact pay2_long6 hp hj.val.coe hδ he

end Neighbours
end

/-
The price in excess of the order at two.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : Nat.Primes} {w y : PadicAlgCl p.val}
  {t u : Sheet → PadicAlgCl p.val} {x : ℝ}

def dyBonus (a : ℕ) : ℝ :=
  if a = 0 then -0.07048 else if a = 3 then 1.53064 else if a = 4 then 3.91162 else
  if a = 5 then 3.70043 else if a = 6 then 5.25148 else 4.94636+0.35546*(a-7:ℝ)

lemma lease_dy5 (hp : p.val = 2) : Lease (Bid p) (3/2) (0.4182178+27/88) := by
  rw [Lease,show (3:ℝ)/2-1=1/2 by norm_num]
  exact ⟨_,_,bid2_dy5 hp,bid2_long5 hp,le_rfl⟩

lemma lease_dy6 (hp : p.val = 2) : Lease (Bid p) 2 (0.5694418+81/220) := by
  rw [Lease,show (2:ℝ)-1=1 by norm_num]
  exact ⟨_,_,bid2_dy6 hp,bid2_long6 hp,le_rfl⟩

lemma lease_dy7 (a : ℕ) (ha : 7 ≤ a) :
    Lease (Bid p) (a-4) ((a+dyBonus a-9*(0.5694418+81/220))/3) := by
  simp only [dyBonus,ite_eq_right (by omega : a ≠ 0),ite_eq_right (by omega : a ≠ 3),
    ite_eq_right (by omega : a ≠ 4),ite_eq_right (by omega : a ≠ 5),ite_eq_right (by omega : a ≠ 6)]
  rcases show a = 7 ∨ a = 8 ∨ 9 ≤ a by omega with h|h|h
  · subst a
    rw [Nat.cast_ofNat,show (7:ℝ)-4=3 by norm_num]
    exact lease_three (by norm_num)
  · subst a
    rw [Nat.cast_ofNat,show (8:ℝ)-4=4 by norm_num]
    exact lease_four (by norm_num)
  have he : (9:ℝ) ≤ a := by exact_mod_cast h
  exact lease_five (by linarith) (by linarith)

lemma earn_two (hp : p.val = 2) (hw : hex.Root w) (f : Family y t u)
    {a : ℕ} (ha : a = 0 ∨ 3 ≤ a) (e : Entry y x a) :
    Earn (Bid p) w u (a+dyBonus a) := by
  rcases show a=0 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7 ≤ a by omega with h|h|h|h|h|h
  · subst a
    rw [Nat.cast_zero] at e
    exact f.two_zero hw hp e (bid2_zero hp) (by norm_num [dyBonus])
  · subst a
    rw [Nat.cast_ofNat] at e
    exact f.two_preferred hw hp e le_rfl (by norm_num)
      (by rw [show ((6:ℝ)+3)/4-1=5/4 by norm_num,show (3:ℝ)/2-2= -1/2 by norm_num]
          exact bid2_dy3 hp)
      (by rw [show (3:ℝ)/2-2= -1/2 by norm_num]; exact bid2_half hp)
      (by norm_num [dyBonus])
  · subst a
    rw [Nat.cast_ofNat] at e
    exact f.two_preferred hw hp e (by norm_num) le_rfl
      (by rw [show ((6:ℝ)+4)/4-1=3/2 by norm_num,show (4:ℝ)/2-2=0 by norm_num]
          exact bid2_dy4 hp)
      (by rw [show (4:ℝ)/2-2=0 by norm_num]; exact bid2_unit hp)
      (by norm_num [dyBonus])
  · subst a
    rw [Nat.cast_ofNat] at e
    exact f.two_five hw hp e (lease_dy5 hp) (by norm_num [dyBonus])
  · subst a
    rw [Nat.cast_ofNat] at e
    exact f.two_six hw hp e (lease_dy6 hp) (by norm_num [dyBonus])
  exact f.two_full hw hp e (by exact_mod_cast h) (lease_dy6 hp) (lease_dy7 a h) (by linarith)

end Neighbours
end
