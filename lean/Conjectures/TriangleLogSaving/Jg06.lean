import Conjectures.TriangleLogSaving.Jg01.FreezeFamily
import Conjectures.TriangleLogSaving.Jg01.Four
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Conjectures.TriangleLogSaving.Jg06Cert
open Finset Matrix
open scoped BigOperators
open Conjectures.TriangleLogSaving.Jg01Data

private def dPts : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,106,107,108,110,111,112,113,114,116,117,118,119,120,121,122,123,124,125,126,127,128,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174]
private def dPt (j : Fin 171) : ℕ := dPts[j.val]!

private def extraMasks : Array ℕ := #[
  1298074214633706916139823337046016,
  162259276829213363391578010288128,
  166153499473114484112975882535043072,
  332306998946228968225951765070086144
]

private def kMask (i : Fin 183) : ℕ :=
  if h : i.val < 179 then mask ⟨i.val, h⟩ else extraMasks[i.val - 179]!

private def kRow (i : Fin 183) : Finset ℕ :=
  D.filter fun x => (kMask i).testBit x = true

private def KFam : Finset (Finset ℕ) := Finset.univ.image kRow

private theorem kMask_bound : ∀ i : Fin 183, kMask i < 2 ^ 175 := by decide +kernel
private theorem kMask_gaps : ∀ i : Fin 183,
    (kMask i).testBit 105 = false ∧ (kMask i).testBit 109 = false ∧
    (kMask i).testBit 115 = false ∧ (kMask i).testBit 129 = false := by decide +kernel

private theorem kMask_of_not_mem {x : ℕ} (i : Fin 183) (h : x ∉ D) : (kMask i).testBit x = false := by
  by_cases hx : x < 175
  · simp [D, hx] at h
    have rhs : x = 105 ∨ x = 109 ∨ x = 115 ∨ x = 129 := by omega
    rcases rhs with rfl | rfl | rfl | rfl
    · exact (kMask_gaps i).1
    · exact (kMask_gaps i).2.1
    · exact (kMask_gaps i).2.2.1
    · exact (kMask_gaps i).2.2.2
  · exact Nat.testBit_lt_two_pow ((kMask_bound i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem kMask_ne : ∀ i : Fin 183, ∀ j : Fin 183, i ≠ j → kMask i ≠ kMask j := by decide +kernel

private theorem kRow_inj : Function.Injective kRow := by
  intro i j h
  by_contra hij
  apply kMask_ne i j hij
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x ∈ D
  · have e : x ∈ kRow i ↔ x ∈ kRow j := by rw [h]
    simpa [kRow, hx] using e
  · rw [kMask_of_not_mem i hx, kMask_of_not_mem j hx]

private theorem card_KFam : KFam.card = 183 := by
  classical
  simp [KFam, Finset.card_image_of_injective _ kRow_inj]

private theorem G_subset_KFam : G ⊆ KFam := by
  intro U hU
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
  refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
  simp [kRow, Jg01Data.row, kMask, i.isLt]

-- 1. fits baseS KFam
private theorem card_baseS : (decode sMask).card = 80 := by
  have h := intersect_card sMask sMask
  rw [Finset.inter_self] at h
  rw [h]
  decide +kernel

private theorem rawMask_bound : ∀ r : Fin 175, rawMask r.val < 2 ^ 175 := by decide +kernel
private theorem rawMask_gaps : ∀ r : Fin 175,
    (rawMask r.val).testBit 105 = false ∧ (rawMask r.val).testBit 109 = false ∧
    (rawMask r.val).testBit 115 = false ∧ (rawMask r.val).testBit 129 = false := by decide +kernel
private theorem rawMask_ne : ∀ r s : Fin 175, r ≠ s → rawMask r.val ≠ rawMask s.val := by decide +kernel

private theorem rawMask_of_not_mem {x : ℕ} (r : Fin 175) (h : x ∉ D) : (rawMask r.val).testBit x = false := by
  by_cases hx : x < 175
  · simp [D, hx] at h
    have rhs : x = 105 ∨ x = 109 ∨ x = 115 ∨ x = 129 := by omega
    rcases rhs with rfl | rfl | rfl | rfl
    · exact (rawMask_gaps r).1
    · exact (rawMask_gaps r).2.1
    · exact (rawMask_gaps r).2.2.1
    · exact (rawMask_gaps r).2.2.2
  · exact Nat.testBit_lt_two_pow ((rawMask_bound r).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem decode_raw_inj : Function.Injective (fun r : Fin 175 => decode (rawMask r.val)) := by
  intro r s h
  dsimp only at h
  by_contra hrs
  apply rawMask_ne r s hrs
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x ∈ D
  · have e : x ∈ decode (rawMask r.val) ↔ x ∈ decode (rawMask s.val) := by rw [h]
    simpa [decode, hx] using e
  · rw [rawMask_of_not_mem r hx, rawMask_of_not_mem s hx]

private theorem bad_card_eq : (open scoped Classical in
    let H := (Finset.range 175).image freezeRow
    (H.filter fun U => Odd (U ∩ decode sMask).card).card = 7) := by
  classical
  dsimp only
  have hImg : (Finset.range 175).image freezeRow = Finset.univ.image (fun r : Fin 175 => decode (rawMask r.val)) := by
    ext U
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, (freezeRow_eq hr).symm⟩
    · rintro ⟨r, rfl⟩; exact ⟨r.val, r.isLt, freezeRow_eq r.isLt⟩
  rw [hImg, Finset.filter_image, Finset.card_image_of_injective _ decode_raw_inj]
  have hFilt : (Finset.univ.filter fun r : Fin 175 => Odd (decode (rawMask r.val) ∩ decode sMask).card) =
      Finset.univ.filter fun r : Fin 175 => ordKeep r.val = false := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hk := keep_iff r.val
    rw [ordKeep_eq r.isLt] at hk
    cases h : ordKeep r.val <;> simp [h] at hk ⊢
    · exact hk
    · exact hk
  rw [hFilt]
  decide +kernel

private theorem kRow_even_check : ∀ i : Fin 183, cnt (kMask i &&& sMask) 175 % 2 = 0 := by decide +kernel

private theorem kRow_even (i : Fin 183) : Even (kRow i ∩ decode sMask).card := by
  have h : kRow i = decode (kMask i) := rfl
  rw [h, intersect_card, Nat.even_iff]
  exact kRow_even_check i

-- 2. noFour D KFam via K_4-freeness of straddling graph
private theorem kRow_card_le_check : ∀ i : Fin 183, cnt (kMask i) 175 ≤ 30 := by decide +kernel

private theorem kRow_card_le (i : Fin 183) : (kRow i).card ≤ 30 := by
  have h := intersect_card (kMask i) (kMask i)
  rw [Finset.inter_self, Nat.and_self] at h
  change (decode (kMask i)).card ≤ 30
  rw [h]
  exact kRow_card_le_check i

private theorem card_D : D.card = 171 := by decide +kernel

private def kMaskNat (i : ℕ) : ℕ :=
  if h : i < 183 then kMask ⟨i, h⟩ else 0

private def straddleNat (i j : ℕ) : Bool :=
  let a := kMaskNat i
  let b := kMaskNat j
  let ab := a &&& b
  (ab != 0) && (a ^^^ ab != 0) && (b ^^^ ab != 0)

private def noK4From (i : ℕ) : Bool :=
  let nb := (List.range 183).filter fun j => decide (i < j) && straddleNat i j
  nb.all fun j =>
    let nb2 := nb.filter fun k => decide (j < k) && straddleNat j k
    nb2.all fun k =>
      nb2.all fun l => !(decide (k < l) && straddleNat k l)

private def noK4Range (a n : ℕ) : Bool := (List.range n).all fun t => noK4From (a + t)
private theorem noK4_0 : noK4Range 0 31 = true := by decide +kernel
private theorem noK4_1 : noK4Range 31 31 = true := by decide +kernel
private theorem noK4_2 : noK4Range 62 31 = true := by decide +kernel
private theorem noK4_3 : noK4Range 93 30 = true := by decide +kernel
private theorem noK4_4 : noK4Range 123 30 = true := by decide +kernel
private theorem noK4_5 : noK4Range 153 30 = true := by decide +kernel

private theorem noK4_all (i : Fin 183) : noK4From i.val = true := by
  have h : ∀ a n, noK4Range a n = true → ∀ x, a ≤ x → x < a + n → noK4From x = true := by
    intro a n hn x hax hxn
    have := List.all_eq_true.mp hn (x - a) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_cancel' hax] at this
  by_cases h0 : i.val < 31
  · exact h 0 31 noK4_0 i.val (by omega) h0
  by_cases h1 : i.val < 62
  · exact h 31 31 noK4_1 i.val (by omega) h1
  by_cases h2 : i.val < 93
  · exact h 62 31 noK4_2 i.val (by omega) h2
  by_cases h3 : i.val < 123
  · exact h 93 30 noK4_3 i.val (by omega) h3
  by_cases h4 : i.val < 153
  · exact h 123 30 noK4_4 i.val (by omega) h4
  · exact h 153 30 noK4_5 i.val (by omega) (by have := i.isLt; omega)

private theorem noK4_quad {i j k l : Fin 183} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (sij : straddleNat i.val j.val = true) (sik : straddleNat i.val k.val = true)
    (sil : straddleNat i.val l.val = true) (sjk : straddleNat j.val k.val = true)
    (sjl : straddleNat j.val l.val = true) (skl : straddleNat k.val l.val = true) : False := by
  have hi := noK4_all i
  unfold noK4From at hi
  have hj_mem : j.val ∈ (List.range 183).filter (fun j => decide (i.val < j) && straddleNat i.val j) := by
    simp [List.mem_filter, List.mem_range, j.isLt, hij, sij]
  have hk_mem : k.val ∈ (List.range 183).filter (fun j => decide (i.val < j) && straddleNat i.val j) := by
    simp [List.mem_filter, List.mem_range, k.isLt, lt_trans hij hjk, sik]
  have hl_mem : l.val ∈ (List.range 183).filter (fun j => decide (i.val < j) && straddleNat i.val j) := by
    simp [List.mem_filter, List.mem_range, l.isLt, lt_trans (lt_trans hij hjk) hkl, sil]
  have h1 := List.all_eq_true.mp hi j.val hj_mem
  have hk2 : k.val ∈ ((List.range 183).filter (fun j => decide (i.val < j) && straddleNat i.val j)).filter (fun k => decide (j.val < k) && straddleNat j.val k) :=
    List.mem_filter.mpr ⟨hk_mem, by simp [hjk, sjk]⟩
  have hl2 : l.val ∈ ((List.range 183).filter (fun j => decide (i.val < j) && straddleNat i.val j)).filter (fun k => decide (j.val < k) && straddleNat j.val k) :=
    List.mem_filter.mpr ⟨hl_mem, by simp [lt_trans hjk hkl, sjl]⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 k.val hk2) l.val hl2
  simp [hkl, skl] at h2

private theorem strict_sum_gen {S A : Finset ℕ} {m : ℕ → ℝ}
    (hp : ∀ x ∈ S, 0 < m x) (hA : A ⊆ S) (hne : A ≠ S) :
    (∑ x ∈ A, m x) < ∑ x ∈ S, m x := by
  obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_not_ge fun h => hne (Finset.eq_of_subset_of_card_le hA h))
  have hpos : 0 < ∑ x ∈ S \ A, m x :=
    Finset.sum_pos (fun x hx => hp x (Finset.mem_sdiff.mp hx).1) ⟨a, Finset.mem_sdiff.mpr ha⟩
  exact lt_of_lt_of_eq (lt_add_of_pos_left _ hpos) (Finset.sum_sdiff hA)

private theorem sum_disj_lt_of_card {S A B : Finset ℕ} {m : ℕ → ℝ}
    (hp : ∀ x ∈ S, 0 < m x) (hA : A ⊆ S) (hB : B ⊆ S) (hd : Disjoint A B)
    (hcard : A.card + B.card < S.card) :
    (∑ x ∈ A, m x) + ∑ x ∈ B, m x < ∑ x ∈ S, m x := by
  have hsub : A ∪ B ⊆ S := Finset.union_subset hA hB
  have hne : A ∪ B ≠ S := by
    intro heq; have hc := Finset.card_union_le A B; rw [heq] at hc; omega
  have hlt := strict_sum_gen hp hsub hne
  rwa [Finset.sum_union hd] at hlt

set_option maxRecDepth 4096 in
private theorem straddle_of_bal {i j : Fin 183} (hij : i ≠ j) {m : ℕ → ℝ}
    (hp : ∀ x ∈ D, 0 < m x)
    (hi : 2 * (∑ x ∈ kRow i, m x) = ∑ x ∈ D, m x)
    (hj : 2 * (∑ x ∈ kRow j, m x) = ∑ x ∈ D, m x) :
    straddleNat i.val j.val = true := by
  have subi : kRow i ⊆ D := Finset.filter_subset _ _
  have subj : kRow j ⊆ D := Finset.filter_subset _ _
  have neRow : kRow i ≠ kRow j := fun e => hij (kRow_inj e)
  have hdiff (A B : Finset ℕ) (hB : B ⊆ D) (hne : A ≠ B)
      (hA : 2 * (∑ x ∈ A, m x) = ∑ x ∈ D, m x)
      (hB2 : 2 * (∑ x ∈ B, m x) = ∑ x ∈ D, m x) : (A \ B).Nonempty := by
    by_contra hne'
    have sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne')
    have hlt := strict_sum_gen (fun x hx => hp x (hB hx)) sub hne
    linarith only [hA, hB2, hlt]
  have h1 : (kRow i ∩ kRow j).Nonempty := by
    by_contra hne'
    have hdisj : Disjoint (kRow i) (kRow j) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne')
    have hlt := sum_disj_lt_of_card hp subi subj hdisj
      (by have ci := kRow_card_le i; have cj := kRow_card_le j; rw [card_D]; omega)
    linarith only [hi, hj, hlt]
  have h2 : (kRow i \ kRow j).Nonempty := hdiff _ _ subj neRow hi hj
  have h3 : (kRow j \ kRow i).Nonempty := hdiff _ _ subi neRow.symm hj hi
  have hki : kMaskNat i.val = kMask i := by simp [kMaskNat, i.isLt]
  have hkj : kMaskNat j.val = kMask j := by simp [kMaskNat, j.isLt]
  simp only [straddleNat, hki, hkj, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := h1
    simp only [Finset.mem_inter, kRow, Finset.mem_filter] at hx
    intro h0
    have hb : (kMask i &&& kMask j).testBit x = true := by rw [Nat.testBit_and, hx.1.2, hx.2.2]; rfl
    rw [h0] at hb; simp at hb
  · obtain ⟨x, hx⟩ := h2
    simp only [Finset.mem_sdiff, kRow, Finset.mem_filter] at hx
    have hxf : (kMask j).testBit x = false := by
      cases hjx : (kMask j).testBit x
      · rfl
      · exact absurd ⟨hx.1.1, hjx⟩ hx.2
    intro h0
    have hb : (kMask i ^^^ (kMask i &&& kMask j)).testBit x = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hx.1.2, hxf]; rfl
    rw [h0] at hb; simp at hb
  · obtain ⟨x, hx⟩ := h3
    simp only [Finset.mem_sdiff, kRow, Finset.mem_filter] at hx
    have hxf : (kMask i).testBit x = false := by
      cases hix : (kMask i).testBit x
      · rfl
      · exact absurd ⟨hx.1.1, hix⟩ hx.2
    intro h0
    have hb : (kMask j ^^^ (kMask i &&& kMask j)).testBit x = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hx.1.2, hxf]; rfl
    rw [h0] at hb; simp at hb

private theorem noFour_KFam :
    ¬ ∃ W ∈ KFam.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x := by
  classical
  rintro ⟨W, hW, hcard, m, hp, hbal⟩
  let S : Finset (Fin 183) := Finset.univ.filter fun i => kRow i ∈ W
  have hImg : S.image kRow = W := by
    ext U
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hU
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hW hU)
      exact ⟨i, hU, rfl⟩
  have hScard : S.card = 4 := by
    rw [← Finset.card_image_of_injective S kRow_inj, hImg, hcard]
  let e := S.orderEmbOfFin hScard
  have he (t : Fin 4) : kRow (e t) ∈ W := (Finset.mem_filter.mp (S.orderEmbOfFin_mem hScard t)).2
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  exact noK4_quad h01 h12 h23
    (straddle_of_bal h01.ne hp (hbal _ (he 0)) (hbal _ (he 1)))
    (straddle_of_bal (lt_trans h01 h12).ne hp (hbal _ (he 0)) (hbal _ (he 2)))
    (straddle_of_bal (lt_trans (lt_trans h01 h12) h23).ne hp (hbal _ (he 0)) (hbal _ (he 3)))
    (straddle_of_bal h12.ne hp (hbal _ (he 1)) (hbal _ (he 2)))
    (straddle_of_bal (lt_trans h12 h23).ne hp (hbal _ (he 1)) (hbal _ (he 3)))
    (straddle_of_bal h23.ne hp (hbal _ (he 2)) (hbal _ (he 3)))

-- 3. Q4 KFam from Jg01Four.four_point + kRow 179 = {53, 110}
private theorem kRow179_eq : kRow ⟨179, by decide⟩ = {53, 110} := by decide +kernel

private theorem Q4_KFam :
    ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      2 ≤ (KFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card := by
  intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
  have h4 := Conjectures.TriangleLogSaving.Jg01Four.four_point x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
  dsimp only at h4
  by_cases hlt : (G.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card < 2
  · obtain ⟨hxy145, hzw160⟩ := h4.1.mp hlt
    have hGeq : (G.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)) = {{56, 100, 110, 159, 174}} := h4.2 hlt
    have hU1_mem : ({56, 100, 110, 159, 174} : Finset ℕ) ∈ KFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U) := by
      have hmemG : ({56, 100, 110, 159, 174} : Finset ℕ) ∈ G.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U) := by
        rw [hGeq]; simp
      exact Finset.filter_subset_filter _ G_subset_KFam hmemG
    have hU2_inK : ({53, 110} : Finset ℕ) ∈ KFam := by
      rw [← kRow179_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hxy_cases : (x = 110 ∧ y = 145) ∨ (x = 145 ∧ y = 110) := by
      have h1 : x ∈ ({110, 145} : Finset ℕ) := hxy145 ▸ (by simp)
      have h2 : y ∈ ({110, 145} : Finset ℕ) := hxy145 ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    have hzw_cases : (z = 13 ∧ w = 160) ∨ (z = 160 ∧ w = 13) := by
      have h1 : z ∈ ({13, 160} : Finset ℕ) := hzw160 ▸ (by simp)
      have h2 : w ∈ ({13, 160} : Finset ℕ) := hzw160 ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    have hU2_mem : ({53, 110} : Finset ℕ) ∈ KFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U) := by
      refine Finset.mem_filter.mpr ⟨hU2_inK, ?_⟩
      rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hzw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hne12 : ({56, 100, 110, 159, 174} : Finset ℕ) ≠ {53, 110} := by decide
    have hsub : ({{56, 100, 110, 159, 174}, {53, 110}} : Finset (Finset ℕ)) ⊆
        KFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U) := by
      intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl; exact hU1_mem; exact hU2_mem
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne12] at hc; exact hc
  · exact (Nat.not_lt.mp hlt).trans (Finset.card_le_card (Finset.filter_subset_filter _ G_subset_KFam))

-- 4. Full rank after every 1 deletion: single all-nonzero w + bit-parallel ZMod 3 inverse
private def wArr : Array ℤ := #[120831,145287,283974,33243,144437,494393,448899,-121911,295713,-170037,-328557,-1170,113421,-172725,117708,473609,-120027,119172,-4222691,-132696,102198,-91386,103868,-19659,132696,-106683,-199050,390570,79371,98211,280533,6744,-66708,-92814,-330315,-227694,-181599,-64545,28353,-58830,-316884,88158,86292,-2766,-17691,319817,-205347,203691,-4333187,-105801,183615,223344,178787,24525,-256008,-29436,67656,528906,423978,253710,407196,262023,-286626,-136110,-442530,-224592,9135,-261279,70476,308276,271217,171402,-32991,36723,-81441,-51072,280818,-194202,-94731,106709,-174543,54243,-4220321,-79824,425781,373299,287219,-21543,63570,-249702,-217353,-7785,-59502,-223455,271509,-254421,357456,-22284,-154332,7104,145278,249300,443805,-4232507,-222285,4467848,182511,-207579,272372,456771,-142893,334614,218123,3,368217,-109986,334764,247365,9,305907,-59997,213977,-392637,-2,528888,-312255,312780,96186,230802,450561,63648,-58107,-171894,366417,277581,300420,-185628,-176025,-6516,326037,432417,387774,6,-37647,10284,-92028,274512,272883,350061,153749,305922,351909,-33510,-3,-2,257081,256095,-94479,359358,9,1,308574,67299,133482,125769,142935,6,-191511,200178,310421,-2,-28857,487836,249288,312330,-318300,460764,73992,-9,615960,76365,-502893,69228]
private def wVal (i : Fin 183) : ℤ := wArr[i.val]!

private theorem dPt_mem : ∀ j : Fin 171, dPt j ∈ D := by decide +kernel
private theorem dPt_inj : Function.Injective dPt := by decide +kernel
private theorem dPt_image : Finset.univ.image dPt = D := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact dPt_mem j
  · rw [Finset.card_image_of_injective _ dPt_inj, Finset.card_univ, Fintype.card_fin, card_D]

private def sgnInt (i : Fin 183) (j : Fin 171) : ℤ :=
  if (kMask i).testBit (dPt j) then -1 else 1

private theorem wVal_ne_zero : ∀ i : Fin 183, wVal i ≠ 0 := by decide +kernel

private def wOrthRow (j : Fin 171) : ℤ :=
  (List.finRange 183).foldl (fun acc i => acc + wVal i * sgnInt i j) 0

private theorem wOrth_check : ∀ j : Fin 171, wOrthRow j = 0 := by decide +kernel

private theorem sum_finRange_foldl {n : ℕ} (f : Fin n → ℤ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hfold : ∀ (L : List (Fin n)) (a : ℤ), L.foldl (fun acc i => acc + f i) a = a + (L.map f).sum := by
    intro L; induction L with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [List.foldl_cons, ih, add_assoc]
  rw [hfold, zero_add, Fin.sum_univ_def]

private theorem wOrth_sum (j : Fin 171) : (∑ i : Fin 183, wVal i * sgnInt i j) = 0 := by
  rw [← sum_finRange_foldl]; exact wOrth_check j

private theorem all_rows_zero_of_erase {e : Fin 183} {d : ℕ → ℝ}
    (hd : ∀ U ∈ KFam.erase (kRow e), (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) :
    ∀ i : Fin 183, (∑ j : Fin 171, (sgnInt i j : ℝ) * d (dPt j)) = 0 := by
  have hL (i : Fin 183) : (∑ x ∈ D, if x ∈ kRow i then -d x else d x) =
      ∑ j : Fin 171, (sgnInt i j : ℝ) * d (dPt j) := by
    rw [← dPt_image, Finset.sum_image (fun a _ b _ h => dPt_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kRow, Finset.mem_filter, dPt_mem j, true_and, sgnInt]
    cases (kMask i).testBit (dPt j) <;> simp
  have hother : ∀ i : Fin 183, i ≠ e → (∑ j : Fin 171, (sgnInt i j : ℝ) * d (dPt j)) = 0 := by
    intro i hi
    rw [← hL i]
    exact hd (kRow i) (Finset.mem_erase.mpr ⟨fun h => hi (kRow_inj h), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  have htot : (∑ i : Fin 183, (wVal i : ℝ) * (∑ j : Fin 171, (sgnInt i j : ℝ) * d (dPt j))) = 0 := by
    calc ∑ i : Fin 183, (wVal i : ℝ) * (∑ j : Fin 171, (sgnInt i j : ℝ) * d (dPt j))
        = ∑ i : Fin 183, ∑ j : Fin 171, ((wVal i * sgnInt i j : ℤ) : ℝ) * d (dPt j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      _ = ∑ j : Fin 171, (∑ i : Fin 183, ((wVal i * sgnInt i j : ℤ) : ℝ)) * d (dPt j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j : Fin 171, (((∑ i : Fin 183, wVal i * sgnInt i j : ℤ) : ℝ)) * d (dPt j) := by
          refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      _ = 0 := by simp [wOrth_sum]
  have hsingle : (∑ i : Fin 183, (wVal i : ℝ) * (∑ j : Fin 171, (sgnInt i j : ℝ) * d (dPt j))) =
      (wVal e : ℝ) * (∑ j : Fin 171, (sgnInt e j : ℝ) * d (dPt j)) := by
    rw [Finset.sum_eq_single e]
    · intro i _ hi; rw [hother i hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hsingle] at htot
  have hwe : (wVal e : ℝ) ≠ 0 := by exact_mod_cast wVal_ne_zero e
  have he0 : (∑ j : Fin 171, (sgnInt e j : ℝ) * d (dPt j)) = 0 := (mul_eq_zero.mp htot).resolve_left hwe
  intro i
  by_cases hi : i = e
  · exact hi ▸ he0
  · exact hother i hi

-- Bit-parallel ZMod 3 inverse certificate for the 171x171 half-shifted basis N_B
private def bIdxArr : Array ℕ := #[180,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,106,107,108,109,110,111,112,114,115,116,117,118,119,120,121,122,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,143,144,145,146,147,148,149,150,151,152,155,156,157,158,161,162,163,164,165,167,168,169,171,172,173,174,175,176,179,181,182]
private def bIdx (r : Fin 171) : Fin 183 := Fin.ofNat 183 (bIdxArr[r.val]!)

private def nInt (r j : Fin 171) : ℤ :=
  if r.val = 0 then sgnInt ⟨180, by decide⟩ j
  else (sgnInt ⟨180, by decide⟩ j - sgnInt (bIdx r) j) / 2

private theorem nInt_cast (r j : Fin 171) :
    (nInt r j : ℝ) = if r.val = 0 then (sgnInt ⟨180, by decide⟩ j : ℝ)
      else ((sgnInt ⟨180, by decide⟩ j : ℝ) - (sgnInt (bIdx r) j : ℝ)) / 2 := by
  unfold nInt
  split_ifs with h
  · rfl
  · unfold sgnInt
    cases (kMask ⟨180, by decide⟩).testBit (dPt j) <;> cases (kMask (bIdx r)).testBit (dPt j) <;> norm_num

private def xPosArr : Array ℕ := #[0x800000000000000000000000000000000,0x20000000000000000000000000000000000,0x800000000000000000000000000000000000,0x20000000000000000000000000000000000000,0x200000000000000000000000000000000000000,0x2000000000000000000000000000000000000000,0x1008800281040880c0416062826081c62a3417e8c63,0x800000000000000000000000000000000000000000,0x40000000000000000000000000,0x4200944b821720048295c6122088224245064090bb7,0x2000000000000000000000000000,0x15262004484145124147fc01786a021384005e402c,0x200000000000000000000000000000,0xc0e21022483a760110553082702aa8e025480e4d40,0x40000000000000000000000000000000,0x1000000000000000000000000000000000,0x40000000000000000000000000000000000,0x1000000000000000000000000000000000000,0x488380292ea061190988040cde18a60ec131011e53d,0x200000000000000000000000000004,0x4000000000000000000000000000000000000000,0x40000000000000000000000000000000000000000,0x344e6260c642d88ac0681000618890921101ea8850,0x20000000000000000000000000000,0x400000000000000000000000000000,0x4000000000000000000000000000000,0x80000000000000000000000000000000,0x2000000000000000000000000000000000,0x80000000000000000000000000000000000,0x2000000000000000000000000000000000000,0xac10029013ce0e2f64a0282790de89c2442a444d78,0x7028080015da0609ac280e16833244041cb608ba044,0x200000000000000000000000000008,0x80000000000000000000000000000000000000000,0x745762000050548050070296440b05256dccac6141,0x400200000000004000000010000000410,0x752c380012c007880910684986f204618a911cab280,0x400000200000000010000000040000001040,0x10000000200000000020000000080000002080,0x100000000200000000040000000100000004100,0x1000000000200000000080000000200000008200,0x24a61114189a43d020bc90187002553850092402012,0x400000000000200000000200000000800000020800,0x200010000400000001000000041000,0x19f6030414e8175978220dad5317c00d38b12b2e44a,0x200800001000000004000000104000,0x128d1125890b81208983840a40115cc2c4a43411050,0x24a61114189a415020bc90187002543850092012012,0x32709c38413c001e8a40283000090400c9004800235,0x10200000010000000040000001040000,0x19f6030414c8175978222dad5317c80d38b10b2c44a,0x8000200000080000000100000004100000,0x200000200000200000000200000008200000,0x36286082104f0a4240644da3204058d11ec4f8e1800,0x800000,0x800000000200008000000001000000041000000,0x10000000000200080000000002000000082000000,0x4031018410b40c341287239784031725ecd84461a9,0x204000040000008000000208000000,0x240000100000010000000410000000,0xa00000400000020000000820000000,0x8200001000000040000001040000000,0x100200004000000080000002080000000,0x4000200020000000100000004100000000,0x100000200200000000200000000200000010,0x752c380002c007880910684906f204618a911cab280,0x93a03128219962524005a050c512c183004205430,0x1000000000,0x8000000002200000000002000000002000000100,0x8a088c6aee03830b8068980021c4a8d21021038a14,0x400200000000004000000018000000400,0x10000200000000008000000030000000800,0x400000200000000010000000060000001000,0x100000002000000000200000000c0000002000,0x100000000200000000040000000180000004000,0x1000000000200000000080000000300000008000,0x24a61114189a43d020bc90187002553850092402012,0x400000000000200000000200000000c00000020000,0x200010000400000001800000040000,0x19f6030414e8175978220dad5317c01d38b12b2c44a,0x200800001000000006000000100000,0x128d1125890b81208983840a40115c82c4a43419050,0x128d1125890b83208983800a40115d42c4a43019050,0x32709c38413c001e8a40283000090500c9004800235,0x10200000010000000060000001000000,0x2002000000200000000c0000002000000,0x8000200000080000000180000004000000,0x200000200000200000000300000008000000,0x36286082104f0a4240644da3204058d11ec4f8e1800,0x36286082104f08c2406449a3204019d11ec4f8e1806,0x800000000200008000000001800000040000000,0x10000000000200080000000003000000080000000,0x4031018410b40c341287239784231725ecdc4461a9,0x20400004000000c000000200000000,0x240000100000018000000400000000,0xa00000400000030000000800000000,0x8200001000000060000001000000000,0x1002000040000000c0000002000000000,0x4000200020000000180000004000000000,0x100000200200000000300000000000000010,0x752c380002c007880910684904f204618a911cab280,0x93a03128219962524005a054c512c183004205430,0x93a03128219962524001a058c513c183004605432,0x8000000002200000000003000000000000000100,0x8a088c6aee03830b8068980021c4a8d21021038a14,0x57029e40f0e561d6a69e6420506c42288780948602a,0x200000000000000000000000000000,0x2020010ae09420ac7c1800e248a34051137bc4c0748,0x488380292ea061190988040cde18a60ec131011e53d,0x5d49464e9508a556590400a138258228902c01760,0x4864ea12051564c0848001bc491a001146c11019af3,0x10dc295b02830909721c0198844910f91f02042708,0x4dc4040922438612e4b2c422e000175466e08351004,0x18892d3c4c330c52410712480760c00688a60998c16,0x2000000000000200000000000000000000000000000,0x4000000000000200000000000000000000000000000,0x502b58808551500244000850400c5646a147050695c,0x31b74bb6020e3819212407a22620084326cc30100a0,0x2b4446442448401c743c8e108b9405a25897215a980,0x4245690211c101fa0084319c29e0fd0981c875d7e18,0x3ed2c401009568159020004521a55cec1c608548080,0x212a00202882056086264a443324b38e08c880608a1,0x69180c167184104a8a40617f020a875021a085a9500,0x505441028688ac0386680e0a453c822d009415c108a,0x49808cc4296850d0f91115210050c840a3014193020,0x12144a58003a10084042c338f84a3c039ed0842898,0x7b28008105474ce1271d96830f149067070572874a9,0x90240f70486526688c486212958e065002800e806c,0x8097800041166004c74b5868b58c50be4642239090,0x282e293620062d0380a54e024f9e21a5c0507a02000,0x20d98b0998732968e886691052061a2030591c3660c,0x7291e3a02b0a108c4c721050d90052010900403216,0x8240cae8c2da840cd0520de028de8ee2828900242a,0x16160831543408390a035229d149a040ca018276455,0xa96823cc92650231628c045e81fc88700632ee32a4,0x4008410a14b209ac602502a081906910b5a26e18013,0x4cfd1a884200535109d080050904685584d2242115,0x70e45e5b20330022620dc4500421c4614041480e44b,0x47721239c55aeae02644484b10e081e447070680c9,0x28509043acb848b043999da1e224c59211a80f3e586,0x488380212ea0611909880009de18860e8131051f53d,0x14d790061a98310cc802287e206b2d0850c2051a3c0,0x7080c44e84ec803c21c239c8279d3200c4421310870,0x3c8168259cbb67900c0945ec391a10e75c5201d1492,0x7284e10caa238823204040b0461f9360c608dc00025,0x1ce0100f00475200f3cb004c444d138a286424301c5,0x60920101704400a31211160aa252e84645215031ca0,0x25a41960291012a493ce0a51a0a0104803574f8f080,0x4049e60821c935067060ac9000445c7014bc7804220,0x26846ca6bbc20460600486b042b169ba31286009d08,0x59765332120261803a43916820811554931e0218601,0x3838081030cdc118209940258800e39410028589c72,0x54411e602a2a3015c005f2040a891488ac5942811ac,0x405f2141c70450362a1a6c58805e980a88308b31189,0x418808941006210e0c2632441c1a24076e50a0c8808,0x5c58e20d952c18972192b50b7c112c603306bd8d618,0xa022b0e208112058d19150076c832022d11682c042,0x55643a327021841064875a113381040cfd94e17415,0x480d0809d1024140c2aa672084b4212e0233aa51928,0x130371c3c3c4202cecd01550b83e842057eac562049,0x3628608e10070842406449a6600059d107c0f8e0c42,0x4d7a3061a983108c802287020632c0950c2051c346,0x2c71003427020403141d0214d140cc8f46206084385,0x100928b014498ae9132960004a06c084300b800b73,0xc15448d2694038010ab555000117140683800053c,0x90c0580c5000445388e974d44b2806c41a0c70ac,0x1005283c31dd559070aac6ba24524243201020d02a5,0x1c868114470a06206484441054a613820d604187043,0xf80810054048564abb88241040204a404b4980811a,0x28771062acb948b043098da1e024c19011a80f36586,0x30f080b2061d801b10b068222202882c8991c122260]
private def xNegArr : Array ℕ := #[0x400000000000004000000010000000400,0x10000000000000008000000020000000800,0x400000000000000010000000040000001000,0x10000000000000000020000000080000002000,0x100000000000000000040000000100000004000,0x1000000000000000000080000000200000008000,0x24a61114189a415020bc90187002543850092002010,0x400000000000000000000200000000800000020000,0x10000400000001000000040000,0x19f6030414e815d9782209ad5317c10d38b12f2c448,0x800001000000004000000100000,0x128d1125890b83208983800a40115dc2c4a43019050,0x80000004000000010000000400000,0x32709c38413c001e8a402c3000090500c9004800237,0x10000000010000000040000001000000,0x200000000020000000080000002000000,0x8000000000080000000100000004000000,0x200000000000200000000200000008000000,0x36286082104f08c2406449a3204059d11ec4f8e1802,0x80000004000000010000000400002,0x800000000000008000000001000000040000000,0x10000000000000080000000002000000080000000,0x4031018410b424341287639784030725ecdc0461ab,0x4000040000008000000200000000,0x40000100000010000000400000000,0x800000400000020000000800000000,0x8000001000000040000001000000000,0x100000004000000080000002000000000,0x4000000020000000100000004000000000,0x100000000200000000200000000000000010,0x752c380002c005080910684906f204618a9118ab282,0x93a03128219962524001a050c513c183004605432,0x80000004000000010000000400002,0x8000000002000000000002000000000000000100,0x8a088c6aee03a30b8068d80021c4a8d21021038a16,0x800080000004000000010000000400002,0xac10029213ce062f64a0682790de99c0442a044558,0x800000080000004000000010000000400002,0x20000000080000004000000010000000400002,0x200000000080000004000000010000000400002,0x2000000000080000004000000010000000400002,0x1008800281040800c0416462826080c62a3413e8861,0x800000000000080000004000000010000000400002,0x80040004000000010000000400002,0x4200944b821720048295c2122088224245064090bb5,0x82000004000000010000000400002,0x1526200448416d124147bc01786a021384001ec02e,0x1008800281040880c0416062826081c62a3417e8c61,0xc0e21022483a5e0110553082702aa8e025484c4d40,0x40080000004000000010000000400002,0x4200944b833720048295c2122088224245066010bb5,0x40000080000004000000010000000400002,0x1000000080000004000000010000000400002,0x488380292ea061190988000cde18a60ec131011e53d,0x4,0x4000000000080000004000000010000000400002,0x40000000000080000004000000010000000400002,0x344e6260c642f08ac0681000618880921105aa8850,0xa0000004000000010000000400002,0x480000004000000010000000400002,0x4080000004000000010000000400002,0x80080000004000000010000000400002,0x2000080000004000000010000000400002,0x80000080000004000000010000000400002,0x2000000080000004000000010000000400002,0xac10029013ce062f64a0682790de99c2402a044d78,0x7028080015da0489ac280a16833244041c3608ba044,0x8,0x80000000000080000004000000010000000400002,0x7457620000507c8050070296440b15252dccec6141,0x800080000004000000010000000400002,0x20000080000004000000010000000400002,0x800000080000004000000010000000400002,0x20000000080000004000000010000000400002,0x200000000080000004000000010000000400002,0x2000000000080000004000000010000000400002,0x1008800281040800c0416462826080c42a3413e8c61,0x800000000000080000004000000010000000400002,0x80040004000000010000000400002,0x4200944b821720048295c2122088224245064090bb5,0x82000004000000010000000400002,0x1526200448416d124147bc01786a061384001e402e,0x15262004484145124147fc01786a0a1384005e402e,0xc0e21022483a5e0110553082702aa8e025484e4d40,0x40080000004000000010000000400002,0x1000080000004000000010000000400002,0x40000080000004000000010000000400002,0x1000000080000004000000010000000400002,0x488380292ea061190988000cde18860ec131051e53d,0x488380292ea061190988040cde18e60ec131011e539,0x4000000000080000004000000010000000400002,0x40000000000080000004000000010000000400002,0x344e6260c642f08ac0681000618880921101aa8850,0xa0000004000000010000000400002,0x480000004000000010000000400002,0x4080000004000000010000000400002,0x80080000004000000010000000400002,0x2000080000004000000010000000400002,0x80000080000004000000010000000400002,0x2000000080000004000000010000000400002,0xac10029013ce062f64a06827b0de99c2442a044d78,0x7028080015da0489ac280a16833244041cb608ba044,0x7028080015da0609ac280e16833244041cb608ba04c,0x80000000000080000004000000010000000400002,0x7457620000507c8050070294440b15256dccec6141,0x20e441990718882940019a002e10a49600080109714,0x80000004000000010000000400002,0x712f45101410f4201e33414144c8dac4c040139004,0x26286082104f08c2406449a3204059d11ec4fce1802,0x15a2b481a120d650890290705e018869c64a417889b,0x59a01ac18ea993e514e2600b4e1b820b1068e22100,0xe0244a0cd70340289a368475ba687064038b888d3,0x302893b05d20214808403a940658e0a8181c240a492,0x415080810248d289bc18a9b5889517e064193665208,0x80000004000000010000000400002,0x80000004000000010000000400002,0x2984843b40a000e893a5f02f3f5309a00c88bae90a3,0x400a008557044e61ad8100d880b41185812494d306,0x82a1908ab7bb8080c010c700681a490700460106a,0x2180162d6c0260007e038860541300806a378820000,0x11fc2d4895aa4d9d0cb0d202a202a1952882e3a,0x5cd0e21f952c3a172190b10b4c110c6033063b8d71a,0x447d1a8842005b5109d0c00309040855a4d2242017,0xa1b620486342340112e1d188011d021103222e800,0x4772123d495ac2e02644084b10e101e447030680c9,0x128611006f100078496ac3c440025c1bc21062a8702,0x4d793061a98310cc8022874206b2d08d0c20118344,0x6428a90869580c086000298850a51a082a945a01581,0x31260399804098ee1183427044a028d4099989c2702,0x44c15448d661c2b8010ab175004116100683842053c,0x90400b647045086171912e82019e10a40800248951,0x60920101704404231310120aa242e84645615030ca0,0x370020006190173210705c015d420501125702c4101,0x4049e60821c1b784f070ac9000245c3015bc7c00222,0x75481c8234518010c9513d3815e00018898c4114d00,0x14548695ca0c30128b02e15d6e28804c000d9023380,0x69100c16718132ca8a40757f020a805021a091a9402,0x813a02417401a181de21803f9103914b58806901a0,0x49808cc461a85050f91191204050c140b3010593432,0x418a08941002210e0c26224c1c1a22056e50b0c0a08,0x3628608e104f0a4240644da6204058d11ec4f8e0840,0x6b28028105474ce1271d96810f14d0670705728542d,0xc71003023030603161d0615d040cc8f02206084387,0x4100918a0144982e9132920206a06c080320bc02b61,0xc2918d3100470581ba52b053020280f0082034631a,0x40110cb0e5108c90002493229012ec540601990d21a,0x7291e3a02b0a748c0c620450d88043010900042214,0x520b8619120944100801c08409150f02e4008040349,0x3616083154340a390a035329d109a100ca018372455,0x94181190428419212ba3107bd0814444e031f062d2,0x90c01c0c50004453c0a974d64a2806c41e4c70ae,0x7c176a506001ce190201c9a02220449a5983054181,0x220c019d51854da82d680cbaa076a81452040c78450,0x2880541810d1aa08d44192275981410045c85440016,0x28539043acb94a30438989a1e224c09011a80b36584,0x21a200302882056086044a440324928e08c800608a3,0x74fd50705b402d8222c280d600060c08526e1353e01,0x40a8bc4400bc629259238a5a68052a84200610a8b60,0x412477000808aae2c55101978005041208055a0210,0xd882381c389040120f0aae42404b9428042289000,0x488380212e28e199099804099e18860e8031011f13d,0x7b28008105474641271dd2830f1491660725f2834a9,0x5080c44200ed82bc21c239c8269d3300a0521711870,0x3c8168049c9b65102c0941ec391a11e79c5201d1480,0x202e293624062f0380b54a024f9e20a9c1547a02002,0x597653325a022b003a43116820910454939e0718603,0x48dac1c3c620aa2706043805d22c2420130a060294a,0x606e4b00d051ce8949b3098051e0456288b618c90,0x406c5412a2415a900041588c90b01153d20302806c1,0x418808941006210e2c2632441d1b24076e54b0c8818,0xa0c3a0d80a213a4c6449681d984715046201c9541e]
private def xPos (k : Fin 171) : ℕ := xPosArr[k.val]!
private def xNeg (k : Fin 171) : ℕ := xNegArr[k.val]!

private def trit (p : ℕ × ℕ) (c : ℕ) : ZMod 3 :=
  if p.1.testBit c then 1 else if p.2.testBit c then 2 else 0

private def add3 (a b : ℕ × ℕ) : ℕ × ℕ :=
  let s1 := (a.1 ^^^ b.1) ||| (a.2 &&& b.2)
  let s2 := (a.2 ^^^ b.2) ||| (a.1 &&& b.1)
  let both := s1 &&& s2
  (s1 ^^^ both, s2 ^^^ both)

private theorem add3_disj (a b : ℕ × ℕ) : (add3 a b).1 &&& (add3 a b).2 = 0 := by
  apply Nat.eq_of_testBit_eq; intro c
  simp only [add3, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.zero_testBit]
  cases a.1.testBit c <;> cases a.2.testBit c <;> cases b.1.testBit c <;> cases b.2.testBit c <;> rfl

private theorem add3_trit (a b : ℕ × ℕ) (ha : a.1 &&& a.2 = 0) (hb : b.1 &&& b.2 = 0) (c : ℕ) :
    trit (add3 a b) c = trit a c + trit b c := by
  have ha' : (a.1.testBit c && a.2.testBit c) = false := by
    rw [← Nat.testBit_and, ha, Nat.zero_testBit]
  have hb' : (b.1.testBit c && b.2.testBit c) = false := by
    rw [← Nat.testBit_and, hb, Nat.zero_testBit]
  simp only [trit, add3, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
  cases h1 : a.1.testBit c <;> cases h2 : a.2.testBit c <;>
    cases h3 : b.1.testBit c <;> cases h4 : b.2.testBit c <;>
    simp_all <;> decide

private theorem x_disj : ∀ k : Fin 171, xPos k &&& xNeg k = 0 := by decide +kernel

private def stepRow3 (r : Fin 171) (acc : ℕ × ℕ) (k : Fin 171) : ℕ × ℕ :=
  let e := nInt r k
  if e = 1 then add3 acc (xPos k, xNeg k)
  else if e = -1 then add3 acc (xNeg k, xPos k)
  else acc

private def mulRow3 (r : Fin 171) : ℕ × ℕ :=
  (List.finRange 171).foldl (stepRow3 r) (0, 0)

private theorem mulRow3_check : ∀ r : Fin 171, mulRow3 r = (2 ^ r.val, 0) := by decide +kernel

private theorem nInt_vals (r k : Fin 171) : nInt r k = 0 ∨ nInt r k = 1 ∨ nInt r k = -1 := by
  unfold nInt sgnInt
  split_ifs <;> cases (kMask ⟨180, by decide⟩).testBit (dPt k) <;> cases (kMask (bIdx r)).testBit (dPt k) <;> decide

private def X3 : Matrix (Fin 171) (Fin 171) (ZMod 3) :=
  fun k c => trit (xPos k, xNeg k) c.val

private theorem trit_swap (a b : ℕ) (h : a &&& b = 0) (c : ℕ) :
    trit (b, a) c = -trit (a, b) c := by
  have h' : (a.testBit c && b.testBit c) = false := by
    rw [← Nat.testBit_and, h, Nat.zero_testBit]
  simp only [trit]
  cases ha : a.testBit c <;> cases hb : b.testBit c <;> simp_all <;> decide

private theorem stepRow3_spec (r k : Fin 171) (acc : ℕ × ℕ) (hacc : acc.1 &&& acc.2 = 0) (c : Fin 171) :
    (stepRow3 r acc k).1 &&& (stepRow3 r acc k).2 = 0 ∧
    trit (stepRow3 r acc k) c.val = trit acc c.val + (nInt r k : ZMod 3) * X3 k c := by
  have hx := x_disj k
  have hxs : xNeg k &&& xPos k = 0 := by rw [Nat.and_comm]; exact hx
  rcases nInt_vals r k with h0 | h1 | hm1
  · simp [stepRow3, h0, hacc]
  · refine ⟨?_, ?_⟩
    · simp only [stepRow3, h1, ite_true]; exact add3_disj _ _
    · simp only [stepRow3, h1, ite_true, X3, Int.cast_one, one_mul]
      exact add3_trit acc (xPos k, xNeg k) hacc hx c.val
  · refine ⟨?_, ?_⟩
    · simp only [stepRow3, hm1, show (-1 : ℤ) ≠ 1 by decide, ite_false, ite_true]; exact add3_disj _ _
    · simp only [stepRow3, hm1, show (-1 : ℤ) ≠ 1 by decide, ite_false, ite_true, X3, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [add3_trit acc (xNeg k, xPos k) hacc hxs c.val, trit_swap (xPos k) (xNeg k) hx c.val]

private theorem foldl_stepRow3 (r : Fin 171) (c : Fin 171) (L : List (Fin 171)) (acc : ℕ × ℕ) (hacc : acc.1 &&& acc.2 = 0) :
    (L.foldl (stepRow3 r) acc).1 &&& (L.foldl (stepRow3 r) acc).2 = 0 ∧
    trit (L.foldl (stepRow3 r) acc) c.val = trit acc c.val + (L.map fun k => (nInt r k : ZMod 3) * X3 k c).sum := by
  induction L generalizing acc with
  | nil => simp [hacc]
  | cons k ks ih =>
    obtain ⟨hd, ht⟩ := stepRow3_spec r k acc hacc c
    obtain ⟨hd2, ht2⟩ := ih (stepRow3 r acc k) hd
    refine ⟨hd2, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ht2, ht, add_assoc]

private def NMatZ : Matrix (Fin 171) (Fin 171) ℤ := fun r j => nInt r j

private theorem NMat3_mul_X3 : NMatZ.map (Int.castRingHom (ZMod 3)) * X3 = 1 := by
  ext r c
  have h := (foldl_stepRow3 r c (List.finRange 171) (0, 0) (by decide)).2
  change trit (mulRow3 r) c.val = trit (0, 0) c.val + _ at h
  rw [mulRow3_check r] at h
  have hzero : trit (0, 0) c.val = 0 := by simp [trit]
  have hsum : ((List.finRange 171).map fun k => (nInt r k : ZMod 3) * X3 k c).sum =
      ∑ k : Fin 171, (nInt r k : ZMod 3) * X3 k c := by
    rw [Fin.sum_univ_def]
  rw [hzero, zero_add, hsum] at h
  change (∑ k : Fin 171, ((Int.castRingHom (ZMod 3)) (nInt r k)) * X3 k c) = (1 : Matrix (Fin 171) (Fin 171) (ZMod 3)) r c
  simp only [eq_intCast]
  rw [← h]
  simp only [trit, Nat.testBit_two_pow, Nat.zero_testBit, Bool.false_eq_true, ite_false, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : r.val ≠ c.val := fun e => hrc (Fin.ext e)
    simp [hrc, hne]

private theorem map_det_hom {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix n n R) :
    (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

private theorem det_NMatR_ne_zero : (NMatZ.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have h3 : (NMatZ.map (Int.castRingHom (ZMod 3))).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det NMat3_mul_X3
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hZ : NMatZ.det ≠ 0 := by
    intro h0
    apply h3
    rw [map_det_hom, h0, map_zero]
  rw [map_det_hom, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hZ

private theorem full_KFam_erase (E : Finset ℕ) (hE : E ∈ KFam) :
    ∀ d : ℕ → ℝ, (∀ U ∈ KFam.erase E, (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) →
      ∀ x ∈ D, d x = 0 := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hE
  intro d hd
  have hall := all_rows_zero_of_erase hd
  let v : Fin 171 → ℝ := fun j => d (dPt j)
  have hv : (NMatZ.map (Int.castRingHom ℝ)).mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, NMatZ, Pi.zero_apply, v, eq_intCast]
    have h1 := hall ⟨180, by decide⟩
    have h2 := hall (bIdx r)
    by_cases hr : r.val = 0
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      rw [nInt_cast]; simp [hr]
    · have h2x : 2 * (∑ j : Fin 171, (nInt r j : ℝ) * d (dPt j)) = 0 := by
        calc 2 * (∑ j : Fin 171, (nInt r j : ℝ) * d (dPt j))
            = ∑ j : Fin 171, (2 * ((nInt r j : ℝ) * d (dPt j))) := Finset.mul_sum _ _ _
          _ = ∑ j : Fin 171, ((sgnInt ⟨180, by decide⟩ j : ℝ) * d (dPt j) -
                (sgnInt (bIdx r) j : ℝ) * d (dPt j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [nInt_cast]; simp [hr]; ring
          _ = (∑ j : Fin 171, (sgnInt ⟨180, by decide⟩ j : ℝ) * d (dPt j)) -
                (∑ j : Fin 171, (sgnInt (bIdx r) j : ℝ) * d (dPt j)) := Finset.sum_sub_distrib _ _
          _ = 0 := by rw [h1, h2]; ring
      linarith only [h2x]
  have hv0 : v = 0 := by
    have hmul := congrArg (NMatZ.map (Int.castRingHom ℝ)).adjugate.mulVec hv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left det_NMatR_ne_zero
  intro x hx
  rw [← dPt_image] at hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact congrFun hv0 j

theorem jg06_main : (open scoped Classical in
    let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
      if i = 0 then {(0,0),(29,1),(34,2)} else
      if i = 1 then {(29,1),(21,3),(2,4)} else
      if i = 2 then {(34,2),(21,4),(12,3)} else
      if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
    let D0 := Finset.range 175 \ {105,109,115,129}
    let row0 := fun r : ℕ => D0.filter fun x =>
      ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
    let H0 := (Finset.range 175).image row0
    let bad0 := fun S : Finset ℕ => H0.filter fun U => Odd (U ∩ S).card
    let fixed0 := fun S : Finset ℕ => H0 \ bad0 S
    let baseS0 := D0.filter fun x => ((38893435900344661700296186410259609322176873792547392 : ℕ) / 2^x) % 2 = 1
    let ext0 : Finset ℕ := {4096, 524288, 4294967296, 69793218562, 140737488359488, 1125899906875904, 4835703278458516698830848, 618970019642690137450348544, 5070602400912917605993255272448, 46768096996079373520513934277965453341107370860544, 375617700476769005723571694573284762627786177266566}
    let G0 := fixed0 baseS0 ∪ ext0.image fun a => D0.filter fun x => (a / 2^x) % 2 = 1
    (baseS0 ∈ D0.powersetCard 80 ∧ (bad0 baseS0).card = 7 ∧ KFam ⊆ D0.powerset ∧
      fixed0 baseS0 ⊆ KFam ∧ (∀ U ∈ KFam, Even (U ∩ baseS0).card)) ∧
    G0 ⊆ KFam ∧ KFam.card = 183 ∧
    (¬ ∃ W ∈ KFam.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D0, 0 < m x) ∧
      ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D0, m x) ∧
    (∀ x ∈ D0, ∀ y ∈ D0, ∀ z ∈ D0, ∀ w ∈ D0, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      2 ≤ (KFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card) ∧
    (∀ E ∈ KFam, ∀ d : ℕ → ℝ, (∀ U ∈ KFam.erase E, (∑ x ∈ D0, if x ∈ U then -d x else d x) = 0) →
      ∀ x ∈ D0, d x = 0)) := by
  classical
  intro seeds D0 row0 H0 bad0 fixed0 baseS0 ext0 G0
  have hbase : baseS0 = decode sMask := divDecode sMask
  have eG : G0 = G := by
    change fixed0 baseS0 ∪ ext0.image (fun a => D.filter fun x => (a / 2 ^ x) % 2 = 1) = _
    rw [hbase]
    change (H0 \ H0.filter (fun U => Odd (U ∩ decode sMask).card)) ∪
      extMasks.image (fun a => D.filter fun x => (a / 2 ^ x) % 2 = 1) = _
    simp_rw [divDecode]
    exact frozenFamily_eq
  have hfix : fixed0 baseS0 ⊆ KFam := (Finset.subset_union_left.trans (eG ▸ G_subset_KFam))
  refine ⟨⟨?_, ?_, ?_, hfix, ?_⟩, eG ▸ G_subset_KFam, card_KFam, noFour_KFam, Q4_KFam, full_KFam_erase⟩
  · rw [hbase]; exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, card_baseS⟩
  · rw [hbase]; exact bad_card_eq
  · intro U hU; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU; exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro U hU; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU; rw [hbase]; exact kRow_even i

end Conjectures.TriangleLogSaving.Jg06Cert

theorem Conjectures.TriangleLogSaving.Jg06 : (open scoped Classical in
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,109,115,129}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let H := (Finset.range 175).image row
let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
let fixed := fun S : Finset ℕ => H \ bad S
let fits := fun (S : Finset ℕ) (K : Finset (Finset ℕ)) =>
  S ∈ D.powersetCard 80 ∧ (bad S).card = 7 ∧ K ⊆ D.powerset ∧
  fixed S ⊆ K ∧ (∀ U ∈ K, Even (U ∩ S).card)
let baseS := D.filter fun x => ((38893435900344661700296186410259609322176873792547392 : ℕ) / 2^x) % 2 = 1
let ext : Finset ℕ := {4096, 524288, 4294967296, 69793218562, 140737488359488, 1125899906875904, 4835703278458516698830848, 618970019642690137450348544, 5070602400912917605993255272448, 46768096996079373520513934277965453341107370860544, 375617700476769005723571694573284762627786177266566}
let G := fixed baseS ∪ ext.image fun a => D.filter fun x => (a / 2^x) % 2 = 1
let Q4 := fun K : Finset (Finset ℕ) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    2 ≤ (K.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
∃ K, fits baseS K ∧ G ⊆ K ∧ K.card = 183 ∧ noFour D K ∧ Q4 K ∧
  ∀ E ∈ K, full D (K.erase E)) := by
  exact ⟨Conjectures.TriangleLogSaving.Jg06Cert.KFam, Conjectures.TriangleLogSaving.Jg06Cert.jg06_main⟩
