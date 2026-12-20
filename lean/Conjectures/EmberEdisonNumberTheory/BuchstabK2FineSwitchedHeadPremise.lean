import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwFastCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwHeadInterface
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditData
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow09
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow10
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow11
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow13
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadPremise.RosserBridge

/-!
# Switched Folded Head-Seed Soundness Premise

Assembles the 17 pre-verified computational window checks (`BuchstabK2FineSwitchedHeadCheckWindow01..17`)
and the pure-kernel soundness bridge (`SwarCore` + `RosserBridge`) to discharge
`Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadPremise`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData
open BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

private lemma list_getLastD_eq_getElem {α : Type} :
    ∀ (l : List α) (d : α) (m : ℕ) (h : l.length = m + 1), l.getLastD d = l[m]'(by lia)
  | [], _, _, h => by simp at h
  | [_], _, m, h => by
    have hm : m = 0 := by simp at h; exact h
    subst hm; rfl
  | _ :: b :: rest, d, m, h => by
    cases m with
    | zero => simp at h
    | succ m' =>
      simpa [List.getLastD] using list_getLastD_eq_getElem (b :: rest) d m' (by simpa using h)

private lemma headRowAt_eq_of_ge {rows : List (SwSci18 × SwSci18)} {m k : ℕ}
    (hlen : rows.length = m + 1) (hk : m ≤ k) :
    headRowAt rows k = headRowAt rows m := by
  unfold headRowAt
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rfl
  · have hge : rows.length ≤ k := by lia
    have hlt : m < rows.length := by lia
    rw [List.getD_eq_default _ _ hge, List.getD_eq_getElem _ _ hlt,
      list_getLastD_eq_getElem rows _ m hlen]

private lemma arr_eq_of_list_eq {α : Type} {a b : List α} (h : a = b) : a.toArray = b.toArray :=
  congrArg List.toArray h

private lemma append_eq_append {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) :
    a ++ b = c ++ d := by
  rw [h1, h2]

private lemma list_ne_nil_of_size_pos {α : Type} {a : Array α} (h : 0 < a.size) :
    a.toList ≠ [] := by
  intro heq
  have hlen : a.toList.length = 0 := by rw [heq]; rfl
  simp only [Array.length_toList] at hlen
  lia

private lemma blk16_nd : (blk16_47.map Prod.fst).Nodup := by decide
private lemma blk16_pr : ∀ x ∈ blk16_47, x.1.Prime ∧ 3 ≤ x.1 := by decide
private lemma blk16_prod : (blk16_47.map Prod.fst).prod < 2 ^ 60 := by decide
private lemma blk16_sumC : (blk16_47.map Prod.snd).sum < 2 ^ 10 := by decide

private lemma blk8_nd : (blk8_47.map Prod.fst).Nodup := by decide
private lemma blk8_pr : ∀ x ∈ blk8_47, x.1.Prime ∧ 3 ≤ x.1 := by decide
private lemma blk8_prod : (blk8_47.map Prod.fst).prod < 2 ^ 60 := by decide
private lemma blk8_sumC : (blk8_47.map Prod.snd).sum < 2 ^ 10 := by decide

private lemma blk19_nd : (blk8_19.map Prod.fst).Nodup := by decide
private lemma blk19_pr : ∀ x ∈ blk8_19, x.1.Prime ∧ 3 ≤ x.1 := by decide
private lemma blk19_prod : (blk8_19.map Prod.fst).prod < 2 ^ 24 := by decide
private lemma blk19_sumC : (blk8_19.map Prod.snd).sum < 2 ^ 8 := by decide

private lemma maxCap_19_false : rosserMaxCap false blk8_19.reverse = 145 := by decide
private lemma maxCap_19_true : rosserMaxCap true blk8_19.reverse = 144 := by decide

private lemma weights_16T_lo (sn : ℕ) (hsn : sn ≤ 4) :
    checkHalfWeightList true sn MAX_HALF_W (blk16_47.take 7) (wPrimTLoOf sn) = true := by
  have h := weights_16_47_T_ok
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0L, _⟩, h1L⟩, _⟩, h2L⟩, _⟩, h3L⟩, _⟩, h4L⟩, _⟩
  match sn, hsn with
  | 0, _ => exact h0L
  | 1, _ => exact h1L
  | 2, _ => exact h2L
  | 3, _ => exact h3L
  | 4, _ => exact h4L
  | _ + 5, h => lia

private lemma weights_16T_hi (sn : ℕ) (hsn : sn ≤ 4) :
    checkHalfWeightList true sn MAX_HALF_W (blk16_47.drop 7) (wPrimTHiOf sn) = true := by
  have h := weights_16_47_T_ok
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h0H⟩, _⟩, h1H⟩, _⟩, h2H⟩, _⟩, h3H⟩, _⟩, h4H⟩
  match sn, hsn with
  | 0, _ => exact h0H
  | 1, _ => exact h1H
  | 2, _ => exact h2H
  | 3, _ => exact h3H
  | 4, _ => exact h4H
  | _ + 5, h => lia

private lemma weights_8T_lo (sn : ℕ) (hsn : sn ≤ 4) :
    checkHalfWeightList true sn MAX_HALF_W (blk8_47.take 7) (wPrimTLoOf sn) = true := by
  have h := weights_8_47_T_ok
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0L, _⟩, h1L⟩, _⟩, h2L⟩, _⟩, h3L⟩, _⟩, h4L⟩, _⟩
  match sn, hsn with
  | 0, _ => exact h0L
  | 1, _ => exact h1L
  | 2, _ => exact h2L
  | 3, _ => exact h3L
  | 4, _ => exact h4L
  | _ + 5, h => lia

private lemma weights_8T_hi (sn : ℕ) (hsn : sn ≤ 4) :
    checkHalfWeightList true sn MAX_HALF_W (blk8_47.drop 7) (wPrimTHiOf sn) = true := by
  have h := weights_8_47_T_ok
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h0H⟩, _⟩, h1H⟩, _⟩, h2H⟩, _⟩, h3H⟩, _⟩, h4H⟩
  match sn, hsn with
  | 0, _ => exact h0H
  | 1, _ => exact h1H
  | 2, _ => exact h2H
  | 3, _ => exact h3H
  | 4, _ => exact h4H
  | _ + 5, h => lia

private lemma weights_8F_lo (sn : ℕ) (hsn : sn ≤ 4) :
    checkHalfWeightList false sn MAX_HALF_W (blk8_47.take 7) (wPrimFLoOf sn) = true := by
  have h := weights_8_47_F_ok
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0L, _⟩, h1L⟩, _⟩, h2L⟩, _⟩, h3L⟩, _⟩, h4L⟩, _⟩
  match sn, hsn with
  | 0, _ => exact h0L
  | 1, _ => exact h1L
  | 2, _ => exact h2L
  | 3, _ => exact h3L
  | 4, _ => exact h4L
  | _ + 5, h => lia

private lemma weights_8F_hi (sn : ℕ) (hsn : sn ≤ 4) :
    checkHalfWeightList false sn MAX_HALF_W (blk8_47.drop 7) (wPrimFHiOf sn) = true := by
  have h := weights_8_47_F_ok
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h0H⟩, _⟩, h1H⟩, _⟩, h2H⟩, _⟩, h3H⟩, _⟩, h4H⟩
  match sn, hsn with
  | 0, _ => exact h0H
  | 1, _ => exact h1H
  | 2, _ => exact h2H
  | 3, _ => exact h3H
  | 4, _ => exact h4H
  | _ + 5, h => lia

private lemma weights_19F_ok (sn : ℕ) (hsn : sn ≤ 4) :
    checkHalfWeightList false sn MAX_HALF_W blk8_19 (wPrimFLoOf sn) = true := by
  have h := weights_8_19_F_ok
  simp only [Bool.and_eq_true] at h
  match sn, hsn with
  | 0, _ => exact h.1.1.1.1
  | 1, _ => exact h.1.1.1.2
  | 2, _ => exact h.1.1.2
  | 3, _ => exact h.1.2
  | 4, _ => exact h.2
  | _ + 5, h => lia

private lemma pw16T_at (sn : ℕ) (hsn : sn ≤ 4) :
    pwAt pw16T sn = buildFull14FromLists L14 blk16_47 (wPrimTLoOf sn) (wPrimTHiOf sn) := by
  match sn, hsn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [pwAt, pw16T, wPrimTLoOf, wPrimTHiOf]
  | _ + 5, h => lia

private lemma pw8T_at (sn : ℕ) (hsn : sn ≤ 4) :
    pwAt pw8T sn = buildFull14FromLists L14 blk8_47 (wPrimTLoOf sn) (wPrimTHiOf sn) := by
  match sn, hsn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [pwAt, pw8T, wPrimTLoOf, wPrimTHiOf]
  | _ + 5, h => lia

private lemma pw8F_at (sn : ℕ) (hsn : sn ≤ 4) :
    pwAt pw8F sn = buildFull14FromLists L14 blk8_47 (wPrimFLoOf sn) (wPrimFHiOf sn) := by
  match sn, hsn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [pwAt, pw8F, wPrimFLoOf, wPrimFHiOf]
  | _ + 5, h => lia

private lemma pw19F_at (sn : ℕ) (hsn : sn ≤ 4) :
    pwAt pw19F sn = packHalfRev L7 blk8_19 (wPrimFLoOf sn) := by
  match sn, hsn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [pwAt, pw19F, wPrimFLoOf]
  | _ + 5, h => lia

private lemma pr_16_47_T_eq :
    hd_16_47_T_1_pr = hd_16_47_T_0_pr ∧ hd_16_47_T_2_pr = hd_16_47_T_0_pr ∧
    hd_16_47_T_3_pr = hd_16_47_T_0_pr ∧ hd_16_47_T_4_pr = hd_16_47_T_0_pr := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hd_16_47_T_1_pr hd_16_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_16_47_T_2_pr hd_16_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_16_47_T_3_pr hd_16_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_16_47_T_4_pr hd_16_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide

private lemma pr_8_47_T_eq :
    hd_8_47_T_1_pr = hd_8_47_T_0_pr ∧ hd_8_47_T_2_pr = hd_8_47_T_0_pr ∧
    hd_8_47_T_3_pr = hd_8_47_T_0_pr ∧ hd_8_47_T_4_pr = hd_8_47_T_0_pr := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hd_8_47_T_1_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_47_T_2_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_47_T_3_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_47_T_4_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide

private lemma pr_8_47_F_eq :
    hd_8_47_F_0_pr = hd_8_47_T_0_pr ∧ hd_8_47_F_1_pr = hd_8_47_T_0_pr ∧
    hd_8_47_F_2_pr = hd_8_47_T_0_pr ∧ hd_8_47_F_3_pr = hd_8_47_T_0_pr ∧
    hd_8_47_F_4_pr = hd_8_47_T_0_pr := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold hd_8_47_F_0_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_47_F_1_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_47_F_2_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_47_F_3_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_47_F_4_pr hd_8_47_T_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide

private lemma pr_8_19_F_eq :
    hd_8_19_F_1_pr = hd_8_19_F_0_pr ∧ hd_8_19_F_2_pr = hd_8_19_F_0_pr ∧
    hd_8_19_F_3_pr = hd_8_19_F_0_pr ∧ hd_8_19_F_4_pr = hd_8_19_F_0_pr := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hd_8_19_F_1_pr hd_8_19_F_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_19_F_2_pr hd_8_19_F_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_19_F_3_pr hd_8_19_F_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide
  · unfold hd_8_19_F_4_pr hd_8_19_F_0_pr; apply arr_eq_of_list_eq; repeat apply append_eq_append
    all_goals decide

private lemma sizes_16_47_T :
    0 < hd_16_47_T_0_r0.size ∧ 0 < hd_16_47_T_1_r0.size ∧ 0 < hd_16_47_T_2_r0.size ∧
    0 < hd_16_47_T_3_r0.size ∧ 0 < hd_16_47_T_4_r0.size ∧
    0 < hd_16_47_T_0_r1.size ∧ 0 < hd_16_47_T_1_r1.size ∧ 0 < hd_16_47_T_2_r1.size ∧
    0 < hd_16_47_T_3_r1.size ∧ 0 < hd_16_47_T_4_r1.size ∧
    hd_16_47_T_0_pr.size = 688 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hd_16_47_T_0_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_1_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_2_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_3_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_4_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_0_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_1_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_2_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_3_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_4_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_16_47_T_0_pr; simp only [List.size_toArray, List.length_append]; decide

private lemma sizes_8_47_T :
    0 < hd_8_47_T_0_r0.size ∧ 0 < hd_8_47_T_1_r0.size ∧ 0 < hd_8_47_T_2_r0.size ∧
    0 < hd_8_47_T_3_r0.size ∧ 0 < hd_8_47_T_4_r0.size ∧
    0 < hd_8_47_T_0_r1.size ∧ 0 < hd_8_47_T_1_r1.size ∧ 0 < hd_8_47_T_2_r1.size ∧
    0 < hd_8_47_T_3_r1.size ∧ 0 < hd_8_47_T_4_r1.size ∧
    hd_8_47_T_0_pr.size = 347 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hd_8_47_T_0_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_1_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_2_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_3_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_4_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_0_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_1_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_2_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_3_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_4_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_T_0_pr; simp only [List.size_toArray, List.length_append]; decide

private lemma sizes_8_47_F :
    0 < hd_8_47_F_0_r0.size ∧ 0 < hd_8_47_F_1_r0.size ∧ 0 < hd_8_47_F_2_r0.size ∧
    0 < hd_8_47_F_3_r0.size ∧ 0 < hd_8_47_F_4_r0.size ∧
    0 < hd_8_47_F_0_r1.size ∧ 0 < hd_8_47_F_1_r1.size ∧ 0 < hd_8_47_F_2_r1.size ∧
    0 < hd_8_47_F_3_r1.size ∧ 0 < hd_8_47_F_4_r1.size ∧
    hd_8_47_F_0_pr.size = 347 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hd_8_47_F_0_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_1_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_2_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_3_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_4_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_0_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_1_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_2_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_3_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_4_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_47_F_0_pr; simp only [List.size_toArray, List.length_append]; decide

private lemma sizes_8_19_F :
    hd_8_19_F_0_r0.size = 146 ∧ hd_8_19_F_1_r0.size = 146 ∧ hd_8_19_F_2_r0.size = 146 ∧
    hd_8_19_F_3_r0.size = 146 ∧ hd_8_19_F_4_r0.size = 146 ∧
    hd_8_19_F_0_r1.size = 145 ∧ hd_8_19_F_1_r1.size = 145 ∧ hd_8_19_F_2_r1.size = 145 ∧
    hd_8_19_F_3_r1.size = 145 ∧ hd_8_19_F_4_r1.size = 145 ∧
    hd_8_19_F_0_pr.size = 146 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hd_8_19_F_0_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_1_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_2_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_3_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_4_r0; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_0_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_1_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_2_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_3_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_4_r1; simp only [List.size_toArray, List.length_append]; decide
  · unfold hd_8_19_F_0_pr; simp only [List.size_toArray, List.length_append]; decide

private def dLast (l : List (SwSci18 × SwSci18)) : SwSci18 × SwSci18 :=
  l.getLastD (SwSci18.one, SwSci18.zero)

private lemma step16T_r0_all (k : ℕ) (hk : k ≤ 290) :
    step16T false true k
      (headRowAt hd_16_47_T_0_r0.toList k) (headRowAt hd_16_47_T_1_r0.toList k)
      (headRowAt hd_16_47_T_2_r0.toList k) (headRowAt hd_16_47_T_3_r0.toList k)
      (headRowAt hd_16_47_T_4_r0.toList k) (hd_16_47_T_0_pr.toList.getD k 0) = true := by
  have w1 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow01
  have w2 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow02
  have w3 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow03
  unfold headRowAt
  by_cases h50 : k < 50
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 0 50 _ _ _ _ _ _ w1.1 k (by lia) h50
  · by_cases h75 : k < 75
    · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 50 25 _ _ _ _ _ _ w1.2.1 k (by lia) h75
    · by_cases h100 : k < 100
      · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 75 25 _ _ _ _ _ _ w1.2.2.1 k (by lia) h100
      · by_cases h125 : k < 125
        · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 100 25 _ _ _ _ _ _ w1.2.2.2.1 k (by lia) h125
        · by_cases h150 : k < 150
          · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 125 25 _ _ _ _ _ _ w1.2.2.2.2 k (by lia) h150
          · by_cases h166 : k < 166
            · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 150 16 _ _ _ _ _ _ w2.1 k (by lia) h166
            · by_cases h182 : k < 182
              · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 166 16 _ _ _ _ _ _ w2.2.1 k (by lia) h182
              · by_cases h198 : k < 198
                · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 182 16 _ _ _ _ _ _ w2.2.2.1 k (by lia) h198
                · by_cases h214 : k < 214
                  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 198 16 _ _ _ _ _ _ w2.2.2.2.1 k (by lia) h214
                  · by_cases h230 : k < 230
                    · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 214 16 _ _ _ _ _ _ w2.2.2.2.2 k (by lia) h230
                    · by_cases h245 : k < 245
                      · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 230 15 _ _ _ _ _ _ w3.1 k (by lia) h245
                      · by_cases h260 : k < 260
                        · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 245 15 _ _ _ _ _ _ w3.2.1 k (by lia) h260
                        · by_cases h275 : k < 275
                          · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 260 15 _ _ _ _ _ _ w3.2.2.1 k (by lia) h275
                          · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 275 16 _ _ _ _ _ _ w3.2.2.2 k (by lia) (by lia)

private lemma step16T_r1_all (k : ℕ) (hk : k ≤ 290) :
    step16T true false k
      (headRowAt hd_16_47_T_0_r1.toList k) (headRowAt hd_16_47_T_1_r1.toList k)
      (headRowAt hd_16_47_T_2_r1.toList k) (headRowAt hd_16_47_T_3_r1.toList k)
      (headRowAt hd_16_47_T_4_r1.toList k) (hd_16_47_T_0_pr.toList.getD k 0) = true := by
  have w4 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow04
  have w5 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow05
  have w6 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow06
  unfold headRowAt
  by_cases h50 : k < 50
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 0 50 _ _ _ _ _ _ w4.1 k (by lia) h50
  · by_cases h75 : k < 75
    · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 50 25 _ _ _ _ _ _ w4.2.1 k (by lia) h75
    · by_cases h100 : k < 100
      · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 75 25 _ _ _ _ _ _ w4.2.2.1 k (by lia) h100
      · by_cases h125 : k < 125
        · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 100 25 _ _ _ _ _ _ w4.2.2.2.1 k (by lia) h125
        · by_cases h150 : k < 150
          · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 125 25 _ _ _ _ _ _ w4.2.2.2.2 k (by lia) h150
          · by_cases h166 : k < 166
            · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 150 16 _ _ _ _ _ _ w5.1 k (by lia) h166
            · by_cases h182 : k < 182
              · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 166 16 _ _ _ _ _ _ w5.2.1 k (by lia) h182
              · by_cases h198 : k < 198
                · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 182 16 _ _ _ _ _ _ w5.2.2.1 k (by lia) h198
                · by_cases h214 : k < 214
                  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 198 16 _ _ _ _ _ _ w5.2.2.2.1 k (by lia) h214
                  · by_cases h230 : k < 230
                    · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 214 16 _ _ _ _ _ _ w5.2.2.2.2 k (by lia) h230
                    · by_cases h245 : k < 245
                      · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 230 15 _ _ _ _ _ _ w6.1 k (by lia) h245
                      · by_cases h260 : k < 260
                        · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 245 15 _ _ _ _ _ _ w6.2.1 k (by lia) h260
                        · by_cases h275 : k < 275
                          · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 260 15 _ _ _ _ _ _ w6.2.2.1 k (by lia) h275
                          · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 275 16 _ _ _ _ _ _ w6.2.2.2 k (by lia) (by lia)

private lemma step8Dual_r0_all (k : ℕ) (hk : k ≤ 270) :
    step8Dual false true k
      (headRowAt hd_8_47_T_0_r0.toList k) (headRowAt hd_8_47_T_1_r0.toList k)
      (headRowAt hd_8_47_T_2_r0.toList k) (headRowAt hd_8_47_T_3_r0.toList k)
      (headRowAt hd_8_47_T_4_r0.toList k)
      (headRowAt hd_8_47_F_0_r0.toList k) (headRowAt hd_8_47_F_1_r0.toList k)
      (headRowAt hd_8_47_F_2_r0.toList k) (headRowAt hd_8_47_F_3_r0.toList k)
      (headRowAt hd_8_47_F_4_r0.toList k) (hd_8_47_T_0_pr.toList.getD k 0) = true := by
  have w8 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow08
  have w9 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow09
  have w10 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow10
  have w11 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow11
  have w12 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow12
  unfold headRowAt
  by_cases h25 : k < 25
  · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 0 25 _ _ _ _ _ _ _ _ _ _ _ w8.1 k (by lia) h25
  · by_cases h50 : k < 50
    · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 25 25 _ _ _ _ _ _ _ _ _ _ _ w8.2.1 k (by lia) h50
    · by_cases h67 : k < 67
      · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 50 17 _ _ _ _ _ _ _ _ _ _ _ w8.2.2.1 k (by lia) h67
      · by_cases h84 : k < 84
        · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 67 17 _ _ _ _ _ _ _ _ _ _ _ w8.2.2.2.1 k (by lia) h84
        · by_cases h100 : k < 100
          · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 84 16 _ _ _ _ _ _ _ _ _ _ _ w8.2.2.2.2 k (by lia) h100
          · by_cases h112 : k < 112
            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 100 12 _ _ _ _ _ _ _ _ _ _ _ w9.1 k (by lia) h112
            · by_cases h124 : k < 124
              · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 112 12 _ _ _ _ _ _ _ _ _ _ _ w9.2.1 k (by lia) h124
              · by_cases h136 : k < 136
                · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 124 12 _ _ _ _ _ _ _ _ _ _ _ w9.2.2.1 k (by lia) h136
                · by_cases h148 : k < 148
                  · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 136 12 _ _ _ _ _ _ _ _ _ _ _ w9.2.2.2.1 k (by lia) h148
                  · by_cases h160 : k < 160
                    · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 148 12 _ _ _ _ _ _ _ _ _ _ _ w9.2.2.2.2 k (by lia) h160
                    · by_cases h170 : k < 170
                      · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 160 10 _ _ _ _ _ _ _ _ _ _ _ w10.1 k (by lia) h170
                      · by_cases h180 : k < 180
                        · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 170 10 _ _ _ _ _ _ _ _ _ _ _ w10.2.1 k (by lia) h180
                        · by_cases h190 : k < 190
                          · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 180 10 _ _ _ _ _ _ _ _ _ _ _ w10.2.2.1 k (by lia) h190
                          · by_cases h200 : k < 200
                            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 190 10 _ _ _ _ _ _ _ _ _ _ _ w10.2.2.2.1 k (by lia) h200
                            · by_cases h210 : k < 210
                              · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 200 10 _ _ _ _ _ _ _ _ _ _ _ w10.2.2.2.2 k (by lia) h210
                              · by_cases h218 : k < 218
                                · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 210 8 _ _ _ _ _ _ _ _ _ _ _ w11.1 k (by lia) h218
                                · by_cases h226 : k < 226
                                  · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 218 8 _ _ _ _ _ _ _ _ _ _ _ w11.2.1 k (by lia) h226
                                  · by_cases h234 : k < 234
                                    · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 226 8 _ _ _ _ _ _ _ _ _ _ _ w11.2.2.1 k (by lia) h234
                                    · by_cases h242 : k < 242
                                      · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 234 8 _ _ _ _ _ _ _ _ _ _ _ w11.2.2.2.1 k (by lia) h242
                                      · by_cases h250 : k < 250
                                        · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 242 8 _ _ _ _ _ _ _ _ _ _ _ w11.2.2.2.2 k (by lia) h250
                                        · by_cases h257 : k < 257
                                          · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 250 7 _ _ _ _ _ _ _ _ _ _ _ w12.1 k (by lia) h257
                                          · by_cases h264 : k < 264
                                            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 257 7 _ _ _ _ _ _ _ _ _ _ _ w12.2.1 k (by lia) h264
                                            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 264 7 _ _ _ _ _ _ _ _ _ _ _ w12.2.2.1 k (by lia) (by lia)

private lemma step8F_r0_tail (k : ℕ) (hlo : 271 ≤ k) (hhi : k ≤ 286) :
    step8F false true k
      (headRowAt hd_8_47_F_0_r0.toList k) (headRowAt hd_8_47_F_1_r0.toList k)
      (headRowAt hd_8_47_F_2_r0.toList k) (headRowAt hd_8_47_F_3_r0.toList k)
      (headRowAt hd_8_47_F_4_r0.toList k) (hd_8_47_F_0_pr.toList.getD k 0) = true := by
  have w12 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow12
  unfold headRowAt
  by_cases h279 : k < 279
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 271 8 _ _ _ _ _ _ w12.2.2.2.1 k hlo h279
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 279 8 _ _ _ _ _ _ w12.2.2.2.2 k (by lia) (by lia)

private lemma step8Dual_r1_all (k : ℕ) (hk : k ≤ 270) :
    step8Dual true false k
      (headRowAt hd_8_47_T_0_r1.toList k) (headRowAt hd_8_47_T_1_r1.toList k)
      (headRowAt hd_8_47_T_2_r1.toList k) (headRowAt hd_8_47_T_3_r1.toList k)
      (headRowAt hd_8_47_T_4_r1.toList k)
      (headRowAt hd_8_47_F_0_r1.toList k) (headRowAt hd_8_47_F_1_r1.toList k)
      (headRowAt hd_8_47_F_2_r1.toList k) (headRowAt hd_8_47_F_3_r1.toList k)
      (headRowAt hd_8_47_F_4_r1.toList k) (hd_8_47_T_0_pr.toList.getD k 0) = true := by
  have w13 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow13
  have w14 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow14
  have w15 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow15
  have w16 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow16
  have w17 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow17
  unfold headRowAt
  by_cases h25 : k < 25
  · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 0 25 _ _ _ _ _ _ _ _ _ _ _ w13.1 k (by lia) h25
  · by_cases h50 : k < 50
    · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 25 25 _ _ _ _ _ _ _ _ _ _ _ w13.2.1 k (by lia) h50
    · by_cases h67 : k < 67
      · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 50 17 _ _ _ _ _ _ _ _ _ _ _ w13.2.2.1 k (by lia) h67
      · by_cases h84 : k < 84
        · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 67 17 _ _ _ _ _ _ _ _ _ _ _ w13.2.2.2.1 k (by lia) h84
        · by_cases h100 : k < 100
          · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 84 16 _ _ _ _ _ _ _ _ _ _ _ w13.2.2.2.2 k (by lia) h100
          · by_cases h112 : k < 112
            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 100 12 _ _ _ _ _ _ _ _ _ _ _ w14.1 k (by lia) h112
            · by_cases h124 : k < 124
              · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 112 12 _ _ _ _ _ _ _ _ _ _ _ w14.2.1 k (by lia) h124
              · by_cases h136 : k < 136
                · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 124 12 _ _ _ _ _ _ _ _ _ _ _ w14.2.2.1 k (by lia) h136
                · by_cases h148 : k < 148
                  · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 136 12 _ _ _ _ _ _ _ _ _ _ _ w14.2.2.2.1 k (by lia) h148
                  · by_cases h160 : k < 160
                    · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 148 12 _ _ _ _ _ _ _ _ _ _ _ w14.2.2.2.2 k (by lia) h160
                    · by_cases h170 : k < 170
                      · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 160 10 _ _ _ _ _ _ _ _ _ _ _ w15.1 k (by lia) h170
                      · by_cases h180 : k < 180
                        · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 170 10 _ _ _ _ _ _ _ _ _ _ _ w15.2.1 k (by lia) h180
                        · by_cases h190 : k < 190
                          · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 180 10 _ _ _ _ _ _ _ _ _ _ _ w15.2.2.1 k (by lia) h190
                          · by_cases h200 : k < 200
                            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 190 10 _ _ _ _ _ _ _ _ _ _ _ w15.2.2.2.1 k (by lia) h200
                            · by_cases h210 : k < 210
                              · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 200 10 _ _ _ _ _ _ _ _ _ _ _ w15.2.2.2.2 k (by lia) h210
                              · by_cases h218 : k < 218
                                · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 210 8 _ _ _ _ _ _ _ _ _ _ _ w16.1 k (by lia) h218
                                · by_cases h226 : k < 226
                                  · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 218 8 _ _ _ _ _ _ _ _ _ _ _ w16.2.1 k (by lia) h226
                                  · by_cases h234 : k < 234
                                    · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 226 8 _ _ _ _ _ _ _ _ _ _ _ w16.2.2.1 k (by lia) h234
                                    · by_cases h242 : k < 242
                                      · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 234 8 _ _ _ _ _ _ _ _ _ _ _ w16.2.2.2.1 k (by lia) h242
                                      · by_cases h250 : k < 250
                                        · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 242 8 _ _ _ _ _ _ _ _ _ _ _ w16.2.2.2.2 k (by lia) h250
                                        · by_cases h257 : k < 257
                                          · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 250 7 _ _ _ _ _ _ _ _ _ _ _ w17.1 k (by lia) h257
                                          · by_cases h264 : k < 264
                                            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 257 7 _ _ _ _ _ _ _ _ _ _ _ w17.2.1 k (by lia) h264
                                            · exact checkWinDual_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 264 7 _ _ _ _ _ _ _ _ _ _ _ w17.2.2.1 k (by lia) (by lia)

private lemma step8F_r1_tail (k : ℕ) (hlo : 271 ≤ k) (hhi : k ≤ 286) :
    step8F true false k
      (headRowAt hd_8_47_F_0_r1.toList k) (headRowAt hd_8_47_F_1_r1.toList k)
      (headRowAt hd_8_47_F_2_r1.toList k) (headRowAt hd_8_47_F_3_r1.toList k)
      (headRowAt hd_8_47_F_4_r1.toList k) (hd_8_47_F_0_pr.toList.getD k 0) = true := by
  have w17 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow17
  unfold headRowAt
  by_cases h279 : k < 279
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 271 8 _ _ _ _ _ _ w17.2.2.2.1 k hlo h279
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 279 8 _ _ _ _ _ _ w17.2.2.2.2 k (by lia) (by lia)

private lemma step19F_r0_all (k : ℕ) (hk : k ≤ 145) :
    step19F false true k
      (headRowAt hd_8_19_F_0_r0.toList k) (headRowAt hd_8_19_F_1_r0.toList k)
      (headRowAt hd_8_19_F_2_r0.toList k) (headRowAt hd_8_19_F_3_r0.toList k)
      (headRowAt hd_8_19_F_4_r0.toList k) (hd_8_19_F_0_pr.toList.getD k 0) = true := by
  have w7 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow07
  unfold headRowAt
  by_cases h73 : k < 73
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 0 73 _ _ _ _ _ _ w7.1 k (by lia) h73
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 73 73 _ _ _ _ _ _ w7.2.1 k (by lia) (by lia)

private lemma step19F_r1_all (k : ℕ) (hk : k ≤ 144) :
    step19F true false k
      (headRowAt hd_8_19_F_0_r1.toList k) (headRowAt hd_8_19_F_1_r1.toList k)
      (headRowAt hd_8_19_F_2_r1.toList k) (headRowAt hd_8_19_F_3_r1.toList k)
      (headRowAt hd_8_19_F_4_r1.toList k) (hd_8_19_F_0_pr.toList.getD k 0) = true := by
  have w7 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckWindow07
  unfold headRowAt
  by_cases h73 : k < 73
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 0 73 _ _ _ _ _ _ w7.2.2.1 k (by lia) h73
  · exact checkWin5_spec _ (dLast _) (dLast _) (dLast _) (dLast _) (dLast _) 73 72 _ _ _ _ _ _ w7.2.2.2 k (by lia) (by lia)

private lemma cfg_16_47_T_valid :
    ∀ sn : ℕ, sn ≤ 4 →
      ∃ sd : SwHeadSeed, getSwHeadSeed 16 47 true sn 290 = some sd ∧
        SwHeadSeedValid 16 47 true sn 290 sd.rows0 sd.rows1
          (fun k => match getSwHeadSeed 16 47 true sn k with | none => SW18 | some seed => seed.princLo) := by
  have hget16 : ∀ s b c, c ≤ 290 →
      getMobLo16 s b c = mobiusUpFast masksLo7_14
        (buildRawDirect (denomOf (blk16_47.take 7)) b (blk16_47.take 7).reverse (L14 <<< 6) s c 1 true) := by
    intro s b c hc
    simpa [mobLo16, denom16Lo, blk16LoRev] using getMobLo16_eq s b c (by lia)
  have hsound_r0 : ∀ k ≤ 290,
      (0 ≤ hd_16_47_T_0_pr.toList.getD k 0 ∧
        (hd_16_47_T_0_pr.toList.getD k 0 : ℝ) / (SW18 : ℝ) ≤
          |upperConductorCoeff (headRosserCoeff 16 47 false k) ((headBlockFor 16 47).map Prod.fst).toFinset ∅|) ∧
      ∀ sn : ℕ, sn ≤ 4 →
        let E_h := ((headBlockFor 16 47).map Prod.fst).toFinset
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 16 47 false k) E_h)
            (effInterpWeight true ((sn : ℝ) / 4)) E_h)
          (rowAt5 (headRowAt hd_16_47_T_0_r0.toList k) (headRowAt hd_16_47_T_1_r0.toList k)
            (headRowAt hd_16_47_T_2_r0.toList k) (headRowAt hd_16_47_T_3_r0.toList k)
            (headRowAt hd_16_47_T_4_r0.toList k) sn).1 ∧
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 16 47 false k) E_h)
            (fun U => effInterpWeight true ((sn : ℝ) / 4) U * headDegOf (headBlockFor 16 47) U) E_h)
          (rowAt5 (headRowAt hd_16_47_T_0_r0.toList k) (headRowAt hd_16_47_T_1_r0.toList k)
            (headRowAt hd_16_47_T_2_r0.toList k) (headRowAt hd_16_47_T_3_r0.toList k)
            (headRowAt hd_16_47_T_4_r0.toList k) sn).2 := by
    intro k hk
    have hs := checkOne14_sound 16 47 blk16_47 rfl rfl blk16_nd blk16_pr blk16_prod blk16_sumC
      getMobLo16 290 hget16 true pw16T wPrimTLoOf wPrimTHiOf pw16T_at weights_16T_lo weights_16T_hi
      false true k hk _ _ _ _ _ _ (step16T_r0_all k hk)
    exact ⟨hs.1 rfl, hs.2⟩
  have hsound_r1 : ∀ k ≤ 290, ∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 16 47).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 16 47 true k) E_h)
          (effInterpWeight true ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_16_47_T_0_r1.toList k) (headRowAt hd_16_47_T_1_r1.toList k)
          (headRowAt hd_16_47_T_2_r1.toList k) (headRowAt hd_16_47_T_3_r1.toList k)
          (headRowAt hd_16_47_T_4_r1.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 16 47 true k) E_h)
          (fun U => effInterpWeight true ((sn : ℝ) / 4) U * headDegOf (headBlockFor 16 47) U) E_h)
        (rowAt5 (headRowAt hd_16_47_T_0_r1.toList k) (headRowAt hd_16_47_T_1_r1.toList k)
          (headRowAt hd_16_47_T_2_r1.toList k) (headRowAt hd_16_47_T_3_r1.toList k)
          (headRowAt hd_16_47_T_4_r1.toList k) sn).2 := by
    intro k hk
    exact (checkOne14_sound 16 47 blk16_47 rfl rfl blk16_nd blk16_pr blk16_prod blk16_sumC
      getMobLo16 290 hget16 true pw16T wPrimTLoOf wPrimTHiOf pw16T_at weights_16T_lo weights_16T_hi
      true false k hk _ _ _ _ _ _ (step16T_r1_all k hk)).2
  have hsz := sizes_16_47_T
  have hpr := pr_16_47_T_eq
  have hpr_at : ∀ sn : ℕ, sn ≤ 4 → ∀ k ≤ 290,
      (match getSwHeadSeed 16 47 true sn k with | none => SW18 | some seed => seed.princLo) =
        hd_16_47_T_0_pr.toList.getD k 0 := by
    intro sn hsn k hk
    have hmin : min k (hd_16_47_T_0_pr.size - 1) = k := by rw [hsz.2.2.2.2.2.2.2.2.2.2]; lia
    match sn, hsn with
    | 0, _ => simp [getSwHeadSeed, seed_16_47_T_0, hmin]
    | 1, _ => simp [getSwHeadSeed, seed_16_47_T_1, hpr.1, hmin]
    | 2, _ => simp [getSwHeadSeed, seed_16_47_T_2, hpr.2.1, hmin]
    | 3, _ => simp [getSwHeadSeed, seed_16_47_T_3, hpr.2.2.1, hmin]
    | 4, _ => simp [getSwHeadSeed, seed_16_47_T_4, hpr.2.2.2, hmin]
    | _ + 5, h => lia
  intro sn hsn
  match sn, hsn with
  | 0, _ =>
    refine ⟨seed_16_47_T_0 290, rfl,
      ⟨list_ne_nil_of_size_pos hsz.1, list_ne_nil_of_size_pos hsz.2.2.2.2.2.1,
       fun k hk => (hsound_r0 k hk).2 0 (by lia) |>.1,
       fun k hk => (hsound_r0 k hk).2 0 (by lia) |>.2,
       fun k hk => (hsound_r1 k hk 0 (by lia)).1,
       fun k hk => (hsound_r1 k hk 0 (by lia)).2,
       fun k hk => by rw [hpr_at 0 (by lia) k hk]; exact (hsound_r0 k hk).1.1,
       fun k hk => by rw [hpr_at 0 (by lia) k hk]; exact (hsound_r0 k hk).1.2⟩⟩
  | 1, _ =>
    refine ⟨seed_16_47_T_1 290, rfl,
      ⟨list_ne_nil_of_size_pos hsz.2.1, list_ne_nil_of_size_pos hsz.2.2.2.2.2.2.1,
       fun k hk => (hsound_r0 k hk).2 1 (by lia) |>.1,
       fun k hk => (hsound_r0 k hk).2 1 (by lia) |>.2,
       fun k hk => (hsound_r1 k hk 1 (by lia)).1,
       fun k hk => (hsound_r1 k hk 1 (by lia)).2,
       fun k hk => by rw [hpr_at 1 (by lia) k hk]; exact (hsound_r0 k hk).1.1,
       fun k hk => by rw [hpr_at 1 (by lia) k hk]; exact (hsound_r0 k hk).1.2⟩⟩
  | 2, _ =>
    refine ⟨seed_16_47_T_2 290, rfl,
      ⟨list_ne_nil_of_size_pos hsz.2.2.1, list_ne_nil_of_size_pos hsz.2.2.2.2.2.2.2.1,
       fun k hk => (hsound_r0 k hk).2 2 (by lia) |>.1,
       fun k hk => (hsound_r0 k hk).2 2 (by lia) |>.2,
       fun k hk => (hsound_r1 k hk 2 (by lia)).1,
       fun k hk => (hsound_r1 k hk 2 (by lia)).2,
       fun k hk => by rw [hpr_at 2 (by lia) k hk]; exact (hsound_r0 k hk).1.1,
       fun k hk => by rw [hpr_at 2 (by lia) k hk]; exact (hsound_r0 k hk).1.2⟩⟩
  | 3, _ =>
    refine ⟨seed_16_47_T_3 290, rfl,
      ⟨list_ne_nil_of_size_pos hsz.2.2.2.1, list_ne_nil_of_size_pos hsz.2.2.2.2.2.2.2.2.1,
       fun k hk => (hsound_r0 k hk).2 3 (by lia) |>.1,
       fun k hk => (hsound_r0 k hk).2 3 (by lia) |>.2,
       fun k hk => (hsound_r1 k hk 3 (by lia)).1,
       fun k hk => (hsound_r1 k hk 3 (by lia)).2,
       fun k hk => by rw [hpr_at 3 (by lia) k hk]; exact (hsound_r0 k hk).1.1,
       fun k hk => by rw [hpr_at 3 (by lia) k hk]; exact (hsound_r0 k hk).1.2⟩⟩
  | 4, _ =>
    refine ⟨seed_16_47_T_4 290, rfl,
      ⟨list_ne_nil_of_size_pos hsz.2.2.2.2.1, list_ne_nil_of_size_pos hsz.2.2.2.2.2.2.2.2.2.1,
       fun k hk => (hsound_r0 k hk).2 4 (by lia) |>.1,
       fun k hk => (hsound_r0 k hk).2 4 (by lia) |>.2,
       fun k hk => (hsound_r1 k hk 4 (by lia)).1,
       fun k hk => (hsound_r1 k hk 4 (by lia)).2,
       fun k hk => by rw [hpr_at 4 (by lia) k hk]; exact (hsound_r0 k hk).1.1,
       fun k hk => by rw [hpr_at 4 (by lia) k hk]; exact (hsound_r0 k hk).1.2⟩⟩
  | _ + 5, h => lia

private lemma hget8_eq : ∀ s b c, c ≤ 286 →
    getMobLo8 s b c = mobiusUpFast masksLo7_14
      (buildRawDirect (denomOf (blk8_47.take 7)) b (blk8_47.take 7).reverse (L14 <<< 6) s c 1 true) := by
  intro s b c hc
  simpa [mobLo8, denom8Lo, blk8LoRev] using getMobLo8_eq s b c (by lia)

private lemma hdual_8_47_r0 (k : ℕ) (hk : k ≤ 270) :
    (0 ≤ hd_8_47_T_0_pr.toList.getD k 0 ∧
      (hd_8_47_T_0_pr.toList.getD k 0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff 8 47 false k) ((headBlockFor 8 47).map Prod.fst).toFinset ∅|) ∧
    (∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 8 47).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 false k) E_h)
          (effInterpWeight true ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_8_47_T_0_r0.toList k) (headRowAt hd_8_47_T_1_r0.toList k)
          (headRowAt hd_8_47_T_2_r0.toList k) (headRowAt hd_8_47_T_3_r0.toList k)
          (headRowAt hd_8_47_T_4_r0.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 false k) E_h)
          (fun U => effInterpWeight true ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 47) U) E_h)
        (rowAt5 (headRowAt hd_8_47_T_0_r0.toList k) (headRowAt hd_8_47_T_1_r0.toList k)
          (headRowAt hd_8_47_T_2_r0.toList k) (headRowAt hd_8_47_T_3_r0.toList k)
          (headRowAt hd_8_47_T_4_r0.toList k) sn).2) ∧
    (∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 8 47).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 false k) E_h)
          (effInterpWeight false ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_8_47_F_0_r0.toList k) (headRowAt hd_8_47_F_1_r0.toList k)
          (headRowAt hd_8_47_F_2_r0.toList k) (headRowAt hd_8_47_F_3_r0.toList k)
          (headRowAt hd_8_47_F_4_r0.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 false k) E_h)
          (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 47) U) E_h)
        (rowAt5 (headRowAt hd_8_47_F_0_r0.toList k) (headRowAt hd_8_47_F_1_r0.toList k)
          (headRowAt hd_8_47_F_2_r0.toList k) (headRowAt hd_8_47_F_3_r0.toList k)
          (headRowAt hd_8_47_F_4_r0.toList k) sn).2) := by
  have hs := checkOne14Dual_sound 8 47 blk8_47 rfl rfl blk8_nd blk8_pr blk8_prod blk8_sumC
    getMobLo8 286 hget8_eq pw8T pw8F wPrimTLoOf wPrimTHiOf wPrimFLoOf wPrimFHiOf
    pw8T_at pw8F_at weights_8T_lo weights_8T_hi weights_8F_lo weights_8F_hi
    false true k (by lia) _ _ _ _ _ _ _ _ _ _ _ (step8Dual_r0_all k hk)
  exact ⟨hs.1 rfl, hs.2.1, hs.2.2⟩

private lemma hdual_8_47_r1 (k : ℕ) (hk : k ≤ 270) :
    (∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 8 47).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 true k) E_h)
          (effInterpWeight true ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_8_47_T_0_r1.toList k) (headRowAt hd_8_47_T_1_r1.toList k)
          (headRowAt hd_8_47_T_2_r1.toList k) (headRowAt hd_8_47_T_3_r1.toList k)
          (headRowAt hd_8_47_T_4_r1.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 true k) E_h)
          (fun U => effInterpWeight true ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 47) U) E_h)
        (rowAt5 (headRowAt hd_8_47_T_0_r1.toList k) (headRowAt hd_8_47_T_1_r1.toList k)
          (headRowAt hd_8_47_T_2_r1.toList k) (headRowAt hd_8_47_T_3_r1.toList k)
          (headRowAt hd_8_47_T_4_r1.toList k) sn).2) ∧
    (∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 8 47).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 true k) E_h)
          (effInterpWeight false ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_8_47_F_0_r1.toList k) (headRowAt hd_8_47_F_1_r1.toList k)
          (headRowAt hd_8_47_F_2_r1.toList k) (headRowAt hd_8_47_F_3_r1.toList k)
          (headRowAt hd_8_47_F_4_r1.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 true k) E_h)
          (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 47) U) E_h)
        (rowAt5 (headRowAt hd_8_47_F_0_r1.toList k) (headRowAt hd_8_47_F_1_r1.toList k)
          (headRowAt hd_8_47_F_2_r1.toList k) (headRowAt hd_8_47_F_3_r1.toList k)
          (headRowAt hd_8_47_F_4_r1.toList k) sn).2) := by
  have hs := checkOne14Dual_sound 8 47 blk8_47 rfl rfl blk8_nd blk8_pr blk8_prod blk8_sumC
    getMobLo8 286 hget8_eq pw8T pw8F wPrimTLoOf wPrimTHiOf wPrimFLoOf wPrimFHiOf
    pw8T_at pw8F_at weights_8T_lo weights_8T_hi weights_8F_lo weights_8F_hi
    true false k (by lia) _ _ _ _ _ _ _ _ _ _ _ (step8Dual_r1_all k hk)
  exact ⟨hs.2.1, hs.2.2⟩

private lemma cfg_8_47_T_valid :
    ∀ sn : ℕ, sn ≤ 4 →
      ∃ sd : SwHeadSeed, getSwHeadSeed 8 47 true sn 270 = some sd ∧
        SwHeadSeedValid 8 47 true sn 270 sd.rows0 sd.rows1
          (fun k => match getSwHeadSeed 8 47 true sn k with | none => SW18 | some seed => seed.princLo) := by
  have hszT := sizes_8_47_T
  have hprT := pr_8_47_T_eq
  have hprT_at : ∀ sn : ℕ, sn ≤ 4 → ∀ k ≤ 270,
      (match getSwHeadSeed 8 47 true sn k with | none => SW18 | some seed => seed.princLo) =
        hd_8_47_T_0_pr.toList.getD k 0 := by
    intro sn hsn k hk
    have hmin : min k (hd_8_47_T_0_pr.size - 1) = k := by rw [hszT.2.2.2.2.2.2.2.2.2.2]; lia
    match sn, hsn with
    | 0, _ => simp [getSwHeadSeed, seed_8_47_T_0, hmin]
    | 1, _ => simp [getSwHeadSeed, seed_8_47_T_1, hprT.1, hmin]
    | 2, _ => simp [getSwHeadSeed, seed_8_47_T_2, hprT.2.1, hmin]
    | 3, _ => simp [getSwHeadSeed, seed_8_47_T_3, hprT.2.2.1, hmin]
    | 4, _ => simp [getSwHeadSeed, seed_8_47_T_4, hprT.2.2.2, hmin]
    | _ + 5, h => lia
  intro sn hsn
  match sn, hsn with
  | 0, _ =>
    refine ⟨seed_8_47_T_0 270, rfl,
      ⟨list_ne_nil_of_size_pos hszT.1, list_ne_nil_of_size_pos hszT.2.2.2.2.2.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 0 (by lia) |>.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 0 (by lia) |>.2,
       fun k hk => (hdual_8_47_r1 k hk).1 0 (by lia) |>.1,
       fun k hk => (hdual_8_47_r1 k hk).1 0 (by lia) |>.2,
       fun k hk => by rw [hprT_at 0 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.1,
       fun k hk => by rw [hprT_at 0 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.2⟩⟩
  | 1, _ =>
    refine ⟨seed_8_47_T_1 270, rfl,
      ⟨list_ne_nil_of_size_pos hszT.2.1, list_ne_nil_of_size_pos hszT.2.2.2.2.2.2.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 1 (by lia) |>.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 1 (by lia) |>.2,
       fun k hk => (hdual_8_47_r1 k hk).1 1 (by lia) |>.1,
       fun k hk => (hdual_8_47_r1 k hk).1 1 (by lia) |>.2,
       fun k hk => by rw [hprT_at 1 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.1,
       fun k hk => by rw [hprT_at 1 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.2⟩⟩
  | 2, _ =>
    refine ⟨seed_8_47_T_2 270, rfl,
      ⟨list_ne_nil_of_size_pos hszT.2.2.1, list_ne_nil_of_size_pos hszT.2.2.2.2.2.2.2.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 2 (by lia) |>.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 2 (by lia) |>.2,
       fun k hk => (hdual_8_47_r1 k hk).1 2 (by lia) |>.1,
       fun k hk => (hdual_8_47_r1 k hk).1 2 (by lia) |>.2,
       fun k hk => by rw [hprT_at 2 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.1,
       fun k hk => by rw [hprT_at 2 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.2⟩⟩
  | 3, _ =>
    refine ⟨seed_8_47_T_3 270, rfl,
      ⟨list_ne_nil_of_size_pos hszT.2.2.2.1, list_ne_nil_of_size_pos hszT.2.2.2.2.2.2.2.2.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 3 (by lia) |>.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 3 (by lia) |>.2,
       fun k hk => (hdual_8_47_r1 k hk).1 3 (by lia) |>.1,
       fun k hk => (hdual_8_47_r1 k hk).1 3 (by lia) |>.2,
       fun k hk => by rw [hprT_at 3 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.1,
       fun k hk => by rw [hprT_at 3 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.2⟩⟩
  | 4, _ =>
    refine ⟨seed_8_47_T_4 270, rfl,
      ⟨list_ne_nil_of_size_pos hszT.2.2.2.2.1, list_ne_nil_of_size_pos hszT.2.2.2.2.2.2.2.2.2.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 4 (by lia) |>.1,
       fun k hk => (hdual_8_47_r0 k hk).2.1 4 (by lia) |>.2,
       fun k hk => (hdual_8_47_r1 k hk).1 4 (by lia) |>.1,
       fun k hk => (hdual_8_47_r1 k hk).1 4 (by lia) |>.2,
       fun k hk => by rw [hprT_at 4 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.1,
       fun k hk => by rw [hprT_at 4 (by lia) k hk]; exact (hdual_8_47_r0 k hk).1.2⟩⟩
  | _ + 5, h => lia

private lemma cfg_8_47_F_valid :
    ∀ sn : ℕ, sn ≤ 4 →
      ∃ sd : SwHeadSeed, getSwHeadSeed 8 47 false sn 286 = some sd ∧
        SwHeadSeedValid 8 47 false sn 286 sd.rows0 sd.rows1
          (fun k => match getSwHeadSeed 8 47 false sn k with | none => SW18 | some seed => seed.princLo) := by
  have h8F_r0 : ∀ k ≤ 286,
      (0 ≤ hd_8_47_T_0_pr.toList.getD k 0 ∧
        (hd_8_47_T_0_pr.toList.getD k 0 : ℝ) / (SW18 : ℝ) ≤
          |upperConductorCoeff (headRosserCoeff 8 47 false k) ((headBlockFor 8 47).map Prod.fst).toFinset ∅|) ∧
      ∀ sn : ℕ, sn ≤ 4 →
        let E_h := ((headBlockFor 8 47).map Prod.fst).toFinset
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 false k) E_h)
            (effInterpWeight false ((sn : ℝ) / 4)) E_h)
          (rowAt5 (headRowAt hd_8_47_F_0_r0.toList k) (headRowAt hd_8_47_F_1_r0.toList k)
            (headRowAt hd_8_47_F_2_r0.toList k) (headRowAt hd_8_47_F_3_r0.toList k)
            (headRowAt hd_8_47_F_4_r0.toList k) sn).1 ∧
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 false k) E_h)
            (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 47) U) E_h)
          (rowAt5 (headRowAt hd_8_47_F_0_r0.toList k) (headRowAt hd_8_47_F_1_r0.toList k)
            (headRowAt hd_8_47_F_2_r0.toList k) (headRowAt hd_8_47_F_3_r0.toList k)
            (headRowAt hd_8_47_F_4_r0.toList k) sn).2 := by
    intro k hk
    by_cases hk270 : k ≤ 270
    · exact ⟨(hdual_8_47_r0 k hk270).1, (hdual_8_47_r0 k hk270).2.2⟩
    · have hs := checkOne14_sound 8 47 blk8_47 rfl rfl blk8_nd blk8_pr blk8_prod blk8_sumC
        getMobLo8 286 hget8_eq false pw8F wPrimFLoOf wPrimFHiOf pw8F_at weights_8F_lo weights_8F_hi
        false true k hk _ _ _ _ _ _ (step8F_r0_tail k (by lia) hk)
      have hpr0 : hd_8_47_F_0_pr = hd_8_47_T_0_pr := pr_8_47_F_eq.1
      rw [hpr0] at hs
      exact ⟨hs.1 rfl, hs.2⟩
  have h8F_r1 : ∀ k ≤ 286, ∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 8 47).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 true k) E_h)
          (effInterpWeight false ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_8_47_F_0_r1.toList k) (headRowAt hd_8_47_F_1_r1.toList k)
          (headRowAt hd_8_47_F_2_r1.toList k) (headRowAt hd_8_47_F_3_r1.toList k)
          (headRowAt hd_8_47_F_4_r1.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 47 true k) E_h)
          (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 47) U) E_h)
        (rowAt5 (headRowAt hd_8_47_F_0_r1.toList k) (headRowAt hd_8_47_F_1_r1.toList k)
          (headRowAt hd_8_47_F_2_r1.toList k) (headRowAt hd_8_47_F_3_r1.toList k)
          (headRowAt hd_8_47_F_4_r1.toList k) sn).2 := by
    intro k hk
    by_cases hk270 : k ≤ 270
    · exact (hdual_8_47_r1 k hk270).2
    · exact (checkOne14_sound 8 47 blk8_47 rfl rfl blk8_nd blk8_pr blk8_prod blk8_sumC
        getMobLo8 286 hget8_eq false pw8F wPrimFLoOf wPrimFHiOf pw8F_at weights_8F_lo weights_8F_hi
        true false k hk _ _ _ _ _ _ (step8F_r1_tail k (by lia) hk)).2
  have hszT := sizes_8_47_T
  have hszF := sizes_8_47_F
  have hprF := pr_8_47_F_eq
  have hprF_at : ∀ sn : ℕ, sn ≤ 4 → ∀ k ≤ 286,
      (match getSwHeadSeed 8 47 false sn k with | none => SW18 | some seed => seed.princLo) =
        hd_8_47_T_0_pr.toList.getD k 0 := by
    intro sn hsn k hk
    have hmin : min k (hd_8_47_T_0_pr.size - 1) = k := by rw [hszT.2.2.2.2.2.2.2.2.2.2]; lia
    match sn, hsn with
    | 0, _ => simp [getSwHeadSeed, seed_8_47_F_0, hprF.1, hmin]
    | 1, _ => simp [getSwHeadSeed, seed_8_47_F_1, hprF.2.1, hmin]
    | 2, _ => simp [getSwHeadSeed, seed_8_47_F_2, hprF.2.2.1, hmin]
    | 3, _ => simp [getSwHeadSeed, seed_8_47_F_3, hprF.2.2.2.1, hmin]
    | 4, _ => simp [getSwHeadSeed, seed_8_47_F_4, hprF.2.2.2.2, hmin]
    | _ + 5, h => lia
  intro sn hsn
  match sn, hsn with
  | 0, _ =>
    refine ⟨seed_8_47_F_0 286, rfl,
      ⟨list_ne_nil_of_size_pos hszF.1, list_ne_nil_of_size_pos hszF.2.2.2.2.2.1,
       fun k hk => (h8F_r0 k hk).2 0 (by lia) |>.1,
       fun k hk => (h8F_r0 k hk).2 0 (by lia) |>.2,
       fun k hk => (h8F_r1 k hk 0 (by lia)).1,
       fun k hk => (h8F_r1 k hk 0 (by lia)).2,
       fun k hk => by rw [hprF_at 0 (by lia) k hk]; exact (h8F_r0 k hk).1.1,
       fun k hk => by rw [hprF_at 0 (by lia) k hk]; exact (h8F_r0 k hk).1.2⟩⟩
  | 1, _ =>
    refine ⟨seed_8_47_F_1 286, rfl,
      ⟨list_ne_nil_of_size_pos hszF.2.1, list_ne_nil_of_size_pos hszF.2.2.2.2.2.2.1,
       fun k hk => (h8F_r0 k hk).2 1 (by lia) |>.1,
       fun k hk => (h8F_r0 k hk).2 1 (by lia) |>.2,
       fun k hk => (h8F_r1 k hk 1 (by lia)).1,
       fun k hk => (h8F_r1 k hk 1 (by lia)).2,
       fun k hk => by rw [hprF_at 1 (by lia) k hk]; exact (h8F_r0 k hk).1.1,
       fun k hk => by rw [hprF_at 1 (by lia) k hk]; exact (h8F_r0 k hk).1.2⟩⟩
  | 2, _ =>
    refine ⟨seed_8_47_F_2 286, rfl,
      ⟨list_ne_nil_of_size_pos hszF.2.2.1, list_ne_nil_of_size_pos hszF.2.2.2.2.2.2.2.1,
       fun k hk => (h8F_r0 k hk).2 2 (by lia) |>.1,
       fun k hk => (h8F_r0 k hk).2 2 (by lia) |>.2,
       fun k hk => (h8F_r1 k hk 2 (by lia)).1,
       fun k hk => (h8F_r1 k hk 2 (by lia)).2,
       fun k hk => by rw [hprF_at 2 (by lia) k hk]; exact (h8F_r0 k hk).1.1,
       fun k hk => by rw [hprF_at 2 (by lia) k hk]; exact (h8F_r0 k hk).1.2⟩⟩
  | 3, _ =>
    refine ⟨seed_8_47_F_3 286, rfl,
      ⟨list_ne_nil_of_size_pos hszF.2.2.2.1, list_ne_nil_of_size_pos hszF.2.2.2.2.2.2.2.2.1,
       fun k hk => (h8F_r0 k hk).2 3 (by lia) |>.1,
       fun k hk => (h8F_r0 k hk).2 3 (by lia) |>.2,
       fun k hk => (h8F_r1 k hk 3 (by lia)).1,
       fun k hk => (h8F_r1 k hk 3 (by lia)).2,
       fun k hk => by rw [hprF_at 3 (by lia) k hk]; exact (h8F_r0 k hk).1.1,
       fun k hk => by rw [hprF_at 3 (by lia) k hk]; exact (h8F_r0 k hk).1.2⟩⟩
  | 4, _ =>
    refine ⟨seed_8_47_F_4 286, rfl,
      ⟨list_ne_nil_of_size_pos hszF.2.2.2.2.1, list_ne_nil_of_size_pos hszF.2.2.2.2.2.2.2.2.2.1,
       fun k hk => (h8F_r0 k hk).2 4 (by lia) |>.1,
       fun k hk => (h8F_r0 k hk).2 4 (by lia) |>.2,
       fun k hk => (h8F_r1 k hk 4 (by lia)).1,
       fun k hk => (h8F_r1 k hk 4 (by lia)).2,
       fun k hk => by rw [hprF_at 4 (by lia) k hk]; exact (h8F_r0 k hk).1.1,
       fun k hk => by rw [hprF_at 4 (by lia) k hk]; exact (h8F_r0 k hk).1.2⟩⟩
  | _ + 5, h => lia

private lemma cfg_8_19_F_valid :
    ∀ sn : ℕ, sn ≤ 4 →
      ∃ sd : SwHeadSeed, getSwHeadSeed 8 19 false sn 566 = some sd ∧
        SwHeadSeedValid 8 19 false sn 566 sd.rows0 sd.rows1
          (fun k => match getSwHeadSeed 8 19 false sn k with | none => SW18 | some seed => seed.princLo) := by
  have hsz := sizes_8_19_F
  have hpr := pr_8_19_F_eq
  have hcoeff_false_eq : ∀ k, 145 ≤ k → headRosserCoeff 8 19 false k = headRosserCoeff 8 19 false 145 := by
    intro k hk
    funext D
    unfold headRosserCoeff
    congr 1
    exact rosserSubsetWeight_eq_of_ge blk8_19.reverse false k 145 D
      (maxCap_19_false ▸ hk) (maxCap_19_false ▸ le_rfl)
  have hcoeff_true_eq : ∀ k, 144 ≤ k → headRosserCoeff 8 19 true k = headRosserCoeff 8 19 true 144 := by
    intro k hk
    funext D
    unfold headRosserCoeff
    congr 1
    exact rosserSubsetWeight_eq_of_ge blk8_19.reverse true k 144 D
      (maxCap_19_true ▸ hk) (maxCap_19_true ▸ le_rfl)
  have hsound_r0_base : ∀ k ≤ 145,
      (0 ≤ hd_8_19_F_0_pr.toList.getD k 0 ∧
        (hd_8_19_F_0_pr.toList.getD k 0 : ℝ) / (SW18 : ℝ) ≤
          |upperConductorCoeff (headRosserCoeff 8 19 false k) ((headBlockFor 8 19).map Prod.fst).toFinset ∅|) ∧
      ∀ sn : ℕ, sn ≤ 4 →
        let E_h := ((headBlockFor 8 19).map Prod.fst).toFinset
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 false k) E_h)
            (effInterpWeight false ((sn : ℝ) / 4)) E_h)
          (rowAt5 (headRowAt hd_8_19_F_0_r0.toList k) (headRowAt hd_8_19_F_1_r0.toList k)
            (headRowAt hd_8_19_F_2_r0.toList k) (headRowAt hd_8_19_F_3_r0.toList k)
            (headRowAt hd_8_19_F_4_r0.toList k) sn).1 ∧
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 false k) E_h)
            (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 19) U) E_h)
          (rowAt5 (headRowAt hd_8_19_F_0_r0.toList k) (headRowAt hd_8_19_F_1_r0.toList k)
            (headRowAt hd_8_19_F_2_r0.toList k) (headRowAt hd_8_19_F_3_r0.toList k)
            (headRowAt hd_8_19_F_4_r0.toList k) sn).2 := by
    intro k hk
    have hs := checkOne7_sound 8 19 blk8_19 rfl rfl blk19_nd blk19_pr blk19_prod blk19_sumC
      false pw19F wPrimFLoOf pw19F_at weights_19F_ok false true k _ _ _ _ _ _ (step19F_r0_all k hk)
    exact ⟨hs.1 rfl, hs.2⟩
  have hsound_r1_base : ∀ k ≤ 144, ∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 8 19).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 true k) E_h)
          (effInterpWeight false ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_8_19_F_0_r1.toList k) (headRowAt hd_8_19_F_1_r1.toList k)
          (headRowAt hd_8_19_F_2_r1.toList k) (headRowAt hd_8_19_F_3_r1.toList k)
          (headRowAt hd_8_19_F_4_r1.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 true k) E_h)
          (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 19) U) E_h)
        (rowAt5 (headRowAt hd_8_19_F_0_r1.toList k) (headRowAt hd_8_19_F_1_r1.toList k)
          (headRowAt hd_8_19_F_2_r1.toList k) (headRowAt hd_8_19_F_3_r1.toList k)
          (headRowAt hd_8_19_F_4_r1.toList k) sn).2 := by
    intro k hk
    exact (checkOne7_sound 8 19 blk8_19 rfl rfl blk19_nd blk19_pr blk19_prod blk19_sumC
      false pw19F wPrimFLoOf pw19F_at weights_19F_ok true false k _ _ _ _ _ _ (step19F_r1_all k hk)).2
  have hsound_r0 : ∀ k : ℕ,
      (0 ≤ hd_8_19_F_0_pr.toList.getD (min k 145) 0 ∧
        (hd_8_19_F_0_pr.toList.getD (min k 145) 0 : ℝ) / (SW18 : ℝ) ≤
          |upperConductorCoeff (headRosserCoeff 8 19 false k) ((headBlockFor 8 19).map Prod.fst).toFinset ∅|) ∧
      ∀ sn : ℕ, sn ≤ 4 →
        let E_h := ((headBlockFor 8 19).map Prod.fst).toFinset
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 false k) E_h)
            (effInterpWeight false ((sn : ℝ) / 4)) E_h)
          (rowAt5 (headRowAt hd_8_19_F_0_r0.toList k) (headRowAt hd_8_19_F_1_r0.toList k)
            (headRowAt hd_8_19_F_2_r0.toList k) (headRowAt hd_8_19_F_3_r0.toList k)
            (headRowAt hd_8_19_F_4_r0.toList k) sn).1 ∧
        SwSci18.MemUpper
          (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 false k) E_h)
            (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 19) U) E_h)
          (rowAt5 (headRowAt hd_8_19_F_0_r0.toList k) (headRowAt hd_8_19_F_1_r0.toList k)
            (headRowAt hd_8_19_F_2_r0.toList k) (headRowAt hd_8_19_F_3_r0.toList k)
            (headRowAt hd_8_19_F_4_r0.toList k) sn).2 := by
    intro k
    by_cases hk : k ≤ 145
    · rw [Nat.min_eq_left hk]; exact hsound_r0_base k hk
    · have hge : 145 ≤ k := by lia
      rw [Nat.min_eq_right hge, hcoeff_false_eq k hge,
        headRowAt_eq_of_ge (by simpa using hsz.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.2.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.2.2.1) hge]
      exact hsound_r0_base 145 le_rfl
  have hsound_r1 : ∀ k : ℕ, ∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor 8 19).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 true k) E_h)
          (effInterpWeight false ((sn : ℝ) / 4)) E_h)
        (rowAt5 (headRowAt hd_8_19_F_0_r1.toList k) (headRowAt hd_8_19_F_1_r1.toList k)
          (headRowAt hd_8_19_F_2_r1.toList k) (headRowAt hd_8_19_F_3_r1.toList k)
          (headRowAt hd_8_19_F_4_r1.toList k) sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff 8 19 true k) E_h)
          (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor 8 19) U) E_h)
        (rowAt5 (headRowAt hd_8_19_F_0_r1.toList k) (headRowAt hd_8_19_F_1_r1.toList k)
          (headRowAt hd_8_19_F_2_r1.toList k) (headRowAt hd_8_19_F_3_r1.toList k)
          (headRowAt hd_8_19_F_4_r1.toList k) sn).2 := by
    intro k
    by_cases hk : k ≤ 144
    · exact hsound_r1_base k hk
    · have hge : 144 ≤ k := by lia
      rw [hcoeff_true_eq k hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.2.2.2.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.2.2.2.2.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.2.2.2.2.2.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.2.2.2.2.2.2.1) hge,
        headRowAt_eq_of_ge (by simpa using hsz.2.2.2.2.2.2.2.2.2.1) hge]
      exact hsound_r1_base 144 le_rfl
  have hpr_at : ∀ sn : ℕ, sn ≤ 4 → ∀ k : ℕ,
      (match getSwHeadSeed 8 19 false sn k with | none => SW18 | some seed => seed.princLo) =
        hd_8_19_F_0_pr.toList.getD (min k 145) 0 := by
    intro sn hsn k
    have h145 : hd_8_19_F_0_pr.size - 1 = 145 := by rw [hsz.2.2.2.2.2.2.2.2.2.2]
    match sn, hsn with
    | 0, _ => simp [getSwHeadSeed, seed_8_19_F_0, h145]
    | 1, _ => simp [getSwHeadSeed, seed_8_19_F_1, hpr.1, h145]
    | 2, _ => simp [getSwHeadSeed, seed_8_19_F_2, hpr.2.1, h145]
    | 3, _ => simp [getSwHeadSeed, seed_8_19_F_3, hpr.2.2.1, h145]
    | 4, _ => simp [getSwHeadSeed, seed_8_19_F_4, hpr.2.2.2, h145]
    | _ + 5, h => lia
  intro sn hsn
  match sn, hsn with
  | 0, _ =>
    refine ⟨seed_8_19_F_0 566, rfl,
      ⟨list_ne_nil_of_size_pos (by rw [hsz.1]; decide), list_ne_nil_of_size_pos (by rw [hsz.2.2.2.2.2.1]; decide),
       fun k _ => (hsound_r0 k).2 0 (by lia) |>.1,
       fun k _ => (hsound_r0 k).2 0 (by lia) |>.2,
       fun k _ => (hsound_r1 k 0 (by lia)).1,
       fun k _ => (hsound_r1 k 0 (by lia)).2,
       fun k _ => by rw [hpr_at 0 (by lia) k]; exact (hsound_r0 k).1.1,
       fun k _ => by rw [hpr_at 0 (by lia) k]; exact (hsound_r0 k).1.2⟩⟩
  | 1, _ =>
    refine ⟨seed_8_19_F_1 566, rfl,
      ⟨list_ne_nil_of_size_pos (by rw [hsz.2.1]; decide), list_ne_nil_of_size_pos (by rw [hsz.2.2.2.2.2.2.1]; decide),
       fun k _ => (hsound_r0 k).2 1 (by lia) |>.1,
       fun k _ => (hsound_r0 k).2 1 (by lia) |>.2,
       fun k _ => (hsound_r1 k 1 (by lia)).1,
       fun k _ => (hsound_r1 k 1 (by lia)).2,
       fun k _ => by rw [hpr_at 1 (by lia) k]; exact (hsound_r0 k).1.1,
       fun k _ => by rw [hpr_at 1 (by lia) k]; exact (hsound_r0 k).1.2⟩⟩
  | 2, _ =>
    refine ⟨seed_8_19_F_2 566, rfl,
      ⟨list_ne_nil_of_size_pos (by rw [hsz.2.2.1]; decide), list_ne_nil_of_size_pos (by rw [hsz.2.2.2.2.2.2.2.1]; decide),
       fun k _ => (hsound_r0 k).2 2 (by lia) |>.1,
       fun k _ => (hsound_r0 k).2 2 (by lia) |>.2,
       fun k _ => (hsound_r1 k 2 (by lia)).1,
       fun k _ => (hsound_r1 k 2 (by lia)).2,
       fun k _ => by rw [hpr_at 2 (by lia) k]; exact (hsound_r0 k).1.1,
       fun k _ => by rw [hpr_at 2 (by lia) k]; exact (hsound_r0 k).1.2⟩⟩
  | 3, _ =>
    refine ⟨seed_8_19_F_3 566, rfl,
      ⟨list_ne_nil_of_size_pos (by rw [hsz.2.2.2.1]; decide), list_ne_nil_of_size_pos (by rw [hsz.2.2.2.2.2.2.2.2.1]; decide),
       fun k _ => (hsound_r0 k).2 3 (by lia) |>.1,
       fun k _ => (hsound_r0 k).2 3 (by lia) |>.2,
       fun k _ => (hsound_r1 k 3 (by lia)).1,
       fun k _ => (hsound_r1 k 3 (by lia)).2,
       fun k _ => by rw [hpr_at 3 (by lia) k]; exact (hsound_r0 k).1.1,
       fun k _ => by rw [hpr_at 3 (by lia) k]; exact (hsound_r0 k).1.2⟩⟩
  | 4, _ =>
    refine ⟨seed_8_19_F_4 566, rfl,
      ⟨list_ne_nil_of_size_pos (by rw [hsz.2.2.2.2.1]; decide), list_ne_nil_of_size_pos (by rw [hsz.2.2.2.2.2.2.2.2.2.1]; decide),
       fun k _ => (hsound_r0 k).2 4 (by lia) |>.1,
       fun k _ => (hsound_r0 k).2 4 (by lia) |>.2,
       fun k _ => (hsound_r1 k 4 (by lia)).1,
       fun k _ => (hsound_r1 k 4 (by lia)).2,
       fun k _ => by rw [hpr_at 4 (by lia) k]; exact (hsound_r0 k).1.1,
       fun k _ => by rw [hpr_at 4 (by lia) k]; exact (hsound_r0 k).1.2⟩⟩
  | _ + 5, h => lia

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadPremise : ((∀ sn : ℕ, sn ≤ 4 →
    ∃ sd : BuchstabSwitchingK2.FiniteSlabs.SwHeadSeed, BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 16 47 true sn 290 = some sd ∧
      BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadSeedValid 16 47 true sn 290 sd.rows0 sd.rows1
        (fun k => match BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 16 47 true sn k with
          | none => BuchstabSwitchingK2.FiniteSlabs.SW18
          | some seed => seed.princLo)) ∧
(∀ sn : ℕ, sn ≤ 4 →
    ∃ sd : BuchstabSwitchingK2.FiniteSlabs.SwHeadSeed, BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 8 47 true sn 270 = some sd ∧
      BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadSeedValid 8 47 true sn 270 sd.rows0 sd.rows1
        (fun k => match BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 8 47 true sn k with
          | none => BuchstabSwitchingK2.FiniteSlabs.SW18
          | some seed => seed.princLo)) ∧
(∀ sn : ℕ, sn ≤ 4 →
    ∃ sd : BuchstabSwitchingK2.FiniteSlabs.SwHeadSeed, BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 8 47 false sn 286 = some sd ∧
      BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadSeedValid 8 47 false sn 286 sd.rows0 sd.rows1
        (fun k => match BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 8 47 false sn k with
          | none => BuchstabSwitchingK2.FiniteSlabs.SW18
          | some seed => seed.princLo)) ∧
(∀ sn : ℕ, sn ≤ 4 →
    ∃ sd : BuchstabSwitchingK2.FiniteSlabs.SwHeadSeed, BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 8 19 false sn 566 = some sd ∧
      BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadSeedValid 8 19 false sn 566 sd.rows0 sd.rows1
        (fun k => match BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed 8 19 false sn k with
          | none => BuchstabSwitchingK2.FiniteSlabs.SW18
          | some seed => seed.princLo))) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge.cfg_16_47_T_valid,
   BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge.cfg_8_47_T_valid,
   BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge.cfg_8_47_F_valid,
   BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge.cfg_8_19_F_valid⟩
