import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Model

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dango1997, Goldbach Conjectures.Cuts.Refute95d5d7f9e06a48230a28a516
-- (commit d4664dbc5488150a6a9c23c28d1ebe03d209e3f7), based on the construction
-- of Jie Ma and Ziyuan Zhao. The color on a loop is kept for cloning.
namespace ScarLift
open Finset
open scoped Classical

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_0 (x : Fin (size 0)) :
    (rawNbr ⟨(0 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 0 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 0 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 0 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 0 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 0 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 0 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 0 3 x.val y.val)).card = 182399000000 := by
    have hp (y : Fin (size 3)) : blockR 0 3 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 0 4 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 4)) : blockR 0 4 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 0 5 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 5)) : blockR 0 5 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 0 6 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 6)) : blockR 0 6 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 0 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 0 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 0 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 0 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 0 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 0 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 0 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 0 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 0 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 0 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 0 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 0 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_1 (x : Fin (size 1)) :
    (rawNbr ⟨(1 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 1 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 1 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 1 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 1 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 1 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 1 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 1 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 1 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 1 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 1 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 1 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 1 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 1 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 1 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 1 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 1 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 1 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 1 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 1 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 1 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 1 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 1 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 1 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 1 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 1 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 1 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_2 (x : Fin (size 2)) :
    (rawNbr ⟨(2 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 2 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 2 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 2 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 2 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 2 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 2 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 2 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 2 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 2 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 2 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 2 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 2 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 2 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 2 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 2 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 2 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 2 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 2 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 2 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 2 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 2 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 2 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 2 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 2 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 2 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 2 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_3 (x : Fin (size 3)) :
    (rawNbr ⟨(3 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 3 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 3 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 3 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 3 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 3 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 3 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 3 3 x.val y.val)).card = 182399000000 := by
    have hp (y : Fin (size 3)) : blockR 3 3 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 3 4 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 4)) : blockR 3 4 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 3 5 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 5)) : blockR 3 5 x.val y.val ↔ slot 182399 91200 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact YQrow x.val
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 3 6 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 6)) : blockR 3 6 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 3 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 3 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 3 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 3 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 3 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 3 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 3 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 3 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 3 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 3 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 3 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 3 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_4 (x : Fin (size 4)) :
    (rawNbr ⟨(4 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 4 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 4 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 4 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 4 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 4 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 4 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 4 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 4 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 4 4 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 4)) : blockR 4 4 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 4 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 4 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 4 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 4 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 4 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 4 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 4 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 4 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 4 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 4 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 4 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 4 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 4 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 4 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 4 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 4 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_5 (x : Fin (size 5)) :
    (rawNbr ⟨(5 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 5 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 5 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 5 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 5 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 5 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 5 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 5 3 x.val y.val)).card = 91200000000 := by
    have hp (y : Fin (size 3)) : blockR 5 3 x.val y.val ↔ slot 182399 91200 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact YQcol x
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 5 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 5 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 5 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 5 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 5 6 x.val y.val)).card = 91198624401 := by
    have hp (y : Fin (size 6)) : blockR 5 6 x.val y.val ↔ slot 182398715601 91198624401 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact QSrow x.val
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 5 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 5 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 5 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 5 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 5 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 5 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 5 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 5 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 5 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 5 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 5 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 5 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_6 (x : Fin (size 6)) :
    (rawNbr ⟨(6 : Cls),x⟩).card = 182399094799 + (if x.val < 139826738001 then 1 else 0) := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 6 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 6 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 6 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 6 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 6 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 6 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 6 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 6 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 6 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 6 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 6 5 x.val y.val)).card = 91198 + (if x.val < 139826738001 then 1 else 0) := by
    have hp (y : Fin (size 5)) : blockR 6 5 x.val y.val ↔ slot 182398715601 91198624401 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact QScol x
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 6 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 6 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 6 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 6 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 6 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 6 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 6 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 6 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 6 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 6 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 6 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 6 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 6 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 6 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]; (split <;> rfl)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_7 (x : Fin (size 7)) :
    (rawNbr ⟨(7 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 7 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 7 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 7 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 7 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 7 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 7 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 7 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 7 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 7 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 7 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 7 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 7 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 7 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 7 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 7 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 7 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 7 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 7 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 7 9 x.val y.val)).card = 25200 := by
    have hp (y : Fin (size 9)) : blockR 7 9 x.val y.val ↔ slot 42000 25200 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZrow x.val
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 7 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 7 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 7 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 7 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 7 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 7 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_8 (x : Fin (size 8)) :
    (rawNbr ⟨(8 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 8 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 8 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 8 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 8 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 8 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 8 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 8 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 8 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 8 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 8 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 8 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 8 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 8 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 8 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 8 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 8 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 8 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 8 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 8 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 8 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 8 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 8 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 8 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 8 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 8 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 8 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_9 (x : Fin (size 9)) :
    (rawNbr ⟨(9 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 9 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 9 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 9 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 9 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 9 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 9 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 9 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 9 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 9 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 9 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 9 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 9 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 9 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 9 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 9 7 x.val y.val)).card = 10800 := by
    have hp (y : Fin (size 7)) : blockR 9 7 x.val y.val ↔ slot 42000 25200 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZcol x
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 9 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 9 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 9 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 9 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 9 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 9 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 9 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 9 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 9 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 9 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_10 (x : Fin (size 10)) :
    (rawNbr ⟨(10 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 10 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 10 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 10 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 10 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 10 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 10 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 10 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 10 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 10 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 10 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 10 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 10 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 10 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 10 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 10 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 10 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 10 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 10 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 10 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 10 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 10 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 10 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 10 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 10 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 10 12 x.val y.val)).card = 25200 := by
    have hp (y : Fin (size 12)) : blockR 10 12 x.val y.val ↔ slot 42000 25200 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZrow x.val
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_11 (x : Fin (size 11)) :
    (rawNbr ⟨(11 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 11 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 11 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 11 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 11 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 11 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 11 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 11 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 11 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 11 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 11 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 11 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 11 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 11 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 11 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 11 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 11 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 11 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 11 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 11 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 11 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 11 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 11 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 11 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 11 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 11 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 11 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_12 (x : Fin (size 12)) :
    (rawNbr ⟨(12 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 12 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 12 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 12 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 12 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 12 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 12 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 12 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 12 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 12 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 12 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 12 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 12 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 12 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 12 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 12 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 12 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 12 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 12 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 12 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 12 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 12 10 x.val y.val)).card = 10800 := by
    have hp (y : Fin (size 10)) : blockR 12 10 x.val y.val ↔ slot 42000 25200 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZcol x
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 12 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 12 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 12 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 12 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]


theorem raw_degree (a : Tv) : (rawNbr a).card = if flaw a then halfOrder-1 else halfOrder := by
  obtain ⟨i,x⟩ := a
  rcases cls_cases i with h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; rw [raw_0]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_1]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_2]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_3]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_4]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_5]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_6]; by_cases h : x.val < 139826738001 <;> simp [flaw, halfOrder, h, show (139826738001 ≤ x.val) ↔ ¬ x.val < 139826738001 by omega]
  · subst i; rw [raw_7]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_8]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_9]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_10]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_11]; norm_num [flaw, halfOrder]
  · subst i; rw [raw_12]; norm_num [flaw, halfOrder]

end ScarLift
