import Mathlib
import Conjectures.TriangleLogSaving.Jy01
import Conjectures.TriangleLogSaving.Jz01
import Conjectures.TriangleLogSaving.Jg04.Fast

namespace Conjectures.TriangleLogSaving.Jg02Proof
open Finset Matrix JgFour
open scoped BigOperators Classical

-- Section 1: Explicit 179-cut witness for S0 and verification of fits, test3, Q4, noFour.

private def wMasks : Array ℕ := #[
  0x800000001, 0x1000000002, 0x2080000004, 0x4000000008, 0x8200000010, 0x10000000020, 0x20000000041, 0x40000000080,
  0x80000000100, 0x100000000200, 0x200000000400, 0x400000000800, 0x800000001000, 0x1000000002000, 0x2000000004000, 0x4000000008000,
  0x8000000010000, 0x10000000020000, 0x20000000040000, 0x40000000080000, 0x80000000100000, 0x100000000200000, 0x200000000400000, 0x400000000820000,
  0x800000001000000, 0x1000000002000000, 0x2000000004000000, 0x4000000008000000, 0x8000000010000000, 0x10000000020000000, 0x20000000040000000, 0x40000000080000000,
  0x80000000100000000, 0x100000000200000000, 0x200000000400000000, 0x400000000000000001, 0x800000000000000002, 0x1000000000000000004, 0x2000000000000000008, 0x4000000000000000018,
  0x8000000000000000020, 0x10000000000000000040, 0x20000000000000000080, 0x40000000000000000180, 0x80000000000000000200, 0x100000000000000000400, 0x200000000000000000800, 0x400000000000000001000,
  0x800000000000000002000, 0x1000000000000000004000, 0x2000000000000000008000, 0x4000000000000000010000, 0x8000000000000000020000, 0x10000000000000000040000, 0x20000000000000000080000, 0x40000000000000000100000,
  0x80000000000000000200000, 0x100000000000000000600000, 0x200000000000000000800000, 0x400000000000000001000000, 0x800000000000000002000000, 0x1000000000000000004000000, 0x2000000000000000008000000, 0x4000000000000000010000000,
  0x8000000000000000020000000, 0x10000000000000000040000000, 0x20000000000000000080000000, 0x40000000000000000100000000, 0x80000000000000000200000000, 0x100000000000000000400000000, 0x100020000000001000100000000000000000, 0x200040000400002000200000000000000000,
  0x400080000800004000000000000800000000, 0x800100001000008000000000001000000000, 0x1000000000000010000000000002000000000, 0x2000400004000020000000000004000000000, 0x4000800008000040000000000008000000000, 0x8001000010000080000000000010000000000, 0x10002000020000100000000000020000000000, 0x20004000040000200000000000040000000000,
  0x40008000000000400000000000080000000000, 0x80010000100000800000000000100000000000, 0x100020000200001000000000000200000000000, 0x200040000400002000000000000400000000000, 0x400080000800004000000000000800000000000, 0x800000001000008000000000001000000000000, 0x800100040000000000200000000002000000000, 0x1000000002000410000000000002000000000000,
  0x1000200080000000000400000000004000000000, 0x2000000004000820000000000004000000000000, 0x2000400100000000000800000000008000000000, 0x4000000008001040000000000008000000000000, 0x4000800000000000001000000000010000000000, 0x8000000010000080000000000010000000000000, 0x8001000400000000002000000000020000000000, 0x10000000020004100000000000020000000000000,
  0x10000100000008020000000000200000000000000, 0x10002000800000000004000000000040000000000, 0x10010102000028020100080000202020000004300, 0x20000000040008000000000400040000000000000, 0x20000200000010040000000000400000000000000, 0x20004001000000000008000000000080000000000, 0x20020204000050040200100000404040000008600, 0x40000000080010000000000800080000000000000,
  0x40000400000020080000000000800000000000000, 0x40008002000000000010000000000100000000000, 0x40040408000020080400200000808080000010c00, 0x80000000100020000000001000100000000000000, 0x80000800000040100000000001000000000000000, 0x80010004000000000020000000000200000000000, 0x80080810000140100800400001010100000021800, 0x80800100140020000400201010100002021800000,
  0x100000000000040000000002000200000000000000, 0x100001000000000000000000402000000000000000, 0x100020008000000000040000000000400000000000, 0x100101020000200001000800402020200000043000, 0x101000200080040000800402020200004043000000, 0x200000000400000000000004000400000000000000, 0x200002000000100000000000804000000000000000, 0x200040010000000000080000000000800000000000,
  0x200202040000500002001000804040400000086000, 0x202000400500000001000804040400008086000000, 0x400000000800100000000008000800000000000000, 0x400004000000200000000001008000000000000000, 0x400080020000000000100000000001000000000000, 0x400404080000a0000400200100808080000010c000, 0x40400080080010000200100808080001010c000000, 0x800000001000200000000010001000000000000000,
  0x800008000000400000000002010000000000000000, 0x800100040000000000200000000002000000000000, 0x800100140020000000201000900002020000000043, 0x800808000001400008004002010101000000218000, 0x808001001400200004002010101000020218000000, 0x1000000002000400000000020002000000000000000, 0x1000010000000800000000004020000000000000000, 0x1000200080000000000400000000004000000000000,
  0x1000200280040000400402001200004040000000086, 0x1001010000002800410008004020202000000430000, 0x1010002002800400008004020202000040430000000, 0x2000000004000800000000040004000000000000000, 0x2000020000001000000000008040000000000000000, 0x2000400000000000000800000000008000000000000, 0x200040040008000080080400200000808080000010c, 0x2002020000005000820010008040404000000860000,
  0x2020004005000800010008040004000080860000001, 0x4000000008001000000000080008000000000000000, 0x4000040000002000000000010080000000000000000, 0x4000800000000000401000000000010000000000000, 0x4000800800100001401008004000010101000000218, 0x400404000000a0010400200100808080000010c0000, 0x404000800a0010000200100800080001010c0000002, 0x40c080810a1410200204102810181001030e1800002,
  0x8000000010002000000000100010000000000000000, 0x8000080000004000000000020100000000000000000, 0x8001000000000000802000000000020000000000000, 0x8001001000000000802010008000020202000000430, 0x8008080000014000080040020101010000002180000, 0x8080010014002000040020100010000202180000004, 0xc0850c181000a1419428304180818383020010e1c30, 0x10000000020004000000000200020000000000000000,
  0x10000100000008000000000040200000000000000000, 0x10002000000000001004000000000040000000000000, 0x10002002000400005004020010000040404000000860, 0x10010100000028004100080040202020000004300000, 0x10100020028004000080040200020000404300000008, 0x20000000040008000000000400040000000000000000, 0x20000200000010000000000080000000000800000000, 0x20004000000000000008000000000080000000000000,
  0x200040040008000080080400200000808080000010c0, 0x20020200000050008000100080404040000808600000, 0x20200040050008000100080400040000808600000010, 0x3001410400082800c1080c00602020a08080043010c0, 0x40000000080010000000000800080000000000000000, 0x40000400000020000000000100000000001000000000, 0x40008000000000004010000000000100000000000000, 0x40008008001000014010080040000101010000002180,
  0x400404000000a0010000200100808080001010c00000, 0x404000800a0010000000100800480001010400000021, 0x430606042850e081041060a141a0c0840c1870c00087
]

private def wMask (i : Fin 179) : ℕ := wMasks[i.val]!
private def wMaskNat (i : ℕ) : ℕ := wMasks[i]!
private def wRow (i : Fin 179) : Finset ℕ := uD.filter fun x => (wMask i).testBit x = true
private def wRowNat (i : ℕ) : Finset ℕ := uD.filter fun x => (wMaskNat i).testBit x = true
private def wFam : Finset (Finset ℕ) := Finset.univ.image wRow

private def fixIdxArr : Array ℕ := #[130, 136, 142, 148, 155, 162, 168, 175, 98, 102, 106, 110, 115, 120, 125, 131, 137, 143, 149, 156, 163, 169, 176, 111, 116, 121, 126, 132, 138, 144, 150, 157, 164, 170, 177, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 0, 1, 0, 3, 0, 5, 36, 37, 38, 0, 40, 41, 42, 0, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 0, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 35, 129, 135, 141, 147, 154, 161, 167, 174, 96, 100, 104, 108, 113, 118, 123, 128, 134, 140, 146, 153, 160, 166, 173, 86, 88, 90, 92, 94, 97, 101, 105, 109, 114, 119, 124, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 91, 93, 95, 99, 103, 107, 112, 117, 122, 127, 133, 139, 145, 152, 159, 165, 172]

private theorem wMask_strict : StrictMono wMask := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

private theorem wMask_bound : ∀ i : Fin 179, wMask i < 2 ^ 175 := by decide +kernel
private theorem wMask_gaps : ∀ i : Fin 179,
    (wMask i).testBit 105 = false ∧ (wMask i).testBit 109 = false ∧
    (wMask i).testBit 115 = false ∧ (wMask i).testBit 129 = false := by decide +kernel

private theorem wMask_of_not_mem {x : ℕ} (i : Fin 179) (h : x ∉ uD) : (wMask i).testBit x = false := by
  by_cases hx : x < 175
  · simp [uD, hx] at h
    have rhs : x = 105 ∨ x = 109 ∨ x = 115 ∨ x = 129 := by omega
    rcases rhs with rfl | rfl | rfl | rfl
    · exact (wMask_gaps i).1
    · exact (wMask_gaps i).2.1
    · exact (wMask_gaps i).2.2.1
    · exact (wMask_gaps i).2.2.2
  · exact Nat.testBit_lt_two_pow ((wMask_bound i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem wRow_eq_uSet (i : Fin 179) : wRow i = uSet (wMask i) := by
  ext x
  simp only [wRow, mem_filter, uSetMem]
  by_cases hx : x ∈ uD
  · exact ⟨fun h => ⟨(uOKD.mp hx).1, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  · simp [hx, wMask_of_not_mem i hx]

private theorem wRow_inj : Function.Injective wRow := by
  intro i j h
  apply wMask_strict.injective
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x ∈ uD
  · have e : x ∈ wRow i ↔ x ∈ wRow j := by rw [h]
    simpa [wRow, hx] using e
  · rw [wMask_of_not_mem i hx, wMask_of_not_mem j hx]

private theorem wRowNat_eq {i : ℕ} (hi : i < 179) : wRowNat i = wRow ⟨i, hi⟩ := rfl
private theorem wRowNat_mem {i : ℕ} (hi : i < 179) : wRowNat i ∈ wFam :=
  wRowNat_eq hi ▸ mem_image_of_mem _ (mem_univ _)
private theorem wRowNat_inj {i j : ℕ} (hi : i < 179) (hj : j < 179) (h : wRowNat i = wRowNat j) : i = j := by
  rw [wRowNat_eq hi, wRowNat_eq hj] at h; exact congrArg Fin.val (wRow_inj h)

private theorem card_wFam : wFam.card = 179 := by
  simp [wFam, card_image_of_injective _ wRow_inj]

private theorem fixIdx_check : (List.range 175).all (fun r =>
    !cKeep oddRows0 r || (decide (fixIdxArr[r]! < 179) && (wMasks[fixIdxArr[r]!]! == uM r))) = true := by
  decide +kernel

private theorem fixed0_sub_wFam : cFamily oddRows0 ⊆ wFam := by
  intro U hU
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hU
  obtain ⟨rlt, rk⟩ := cKeepOK.mp hr
  have hc := List.all_eq_true.mp fixIdx_check r (List.mem_range.mpr rlt)
  simp only [rk, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  refine mem_image.mpr ⟨⟨fixIdxArr[r]!, hc.1⟩, mem_univ _, ?_⟩
  rw [wRow_eq_uSet]
  change uSet (wMasks[fixIdxArr[r]!]!) = uSet (uM r)
  rw [hc.2]

private theorem wRow_even_check : ∀ i : Fin 179, uCount 179 (wMask i &&& support0) % 2 = 0 := by
  decide +kernel

private theorem wRow_even (i : Fin 179) : Even (wRow i ∩ uSet support0).card := by
  rw [wRow_eq_uSet, ← uAnd, uSet, uCountCard, Nat.even_iff]
  exact wRow_even_check i

private theorem wRow_card_le_check : ∀ i : Fin 179, uCount 179 (wMask i) ≤ 45 := by
  decide +kernel

private theorem wRow_card_le (i : Fin 179) : (wRow i).card ≤ 45 := by
  rw [wRow_eq_uSet, uSet, uCountCard]
  exact wRow_card_le_check i

-- No four cuts in wFam have a common positive midpoint (straddling graph has no K4).
private def straddleNat (i j : ℕ) : Bool :=
  let a := wMaskNat i
  let b := wMaskNat j
  let ab := a &&& b
  (ab != 0) && (a ^^^ ab != 0) && (b ^^^ ab != 0)

private def noK4From (i : ℕ) : Bool :=
  let nb := (List.range 179).filter fun j => decide (i < j) && straddleNat i j
  nb.all fun j =>
    let nb2 := nb.filter fun k => decide (j < k) && straddleNat j k
    nb2.all fun k =>
      nb2.all fun l => !(decide (k < l) && straddleNat k l)

private def noK4Range (a n : ℕ) : Bool := (List.range n).all fun t => noK4From (a + t)
private theorem noK4_0 : noK4Range 0 30 = true := by decide +kernel
private theorem noK4_1 : noK4Range 30 30 = true := by decide +kernel
private theorem noK4_2 : noK4Range 60 30 = true := by decide +kernel
private theorem noK4_3 : noK4Range 90 30 = true := by decide +kernel
private theorem noK4_4 : noK4Range 120 30 = true := by decide +kernel
private theorem noK4_5 : noK4Range 150 29 = true := by decide +kernel

private theorem noK4_all (i : Fin 179) : noK4From i.val = true := by
  have h : ∀ a n, noK4Range a n = true → ∀ x, a ≤ x → x < a + n → noK4From x = true := by
    intro a n hn x hax hxn
    have := List.all_eq_true.mp hn (x - a) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_cancel' hax] at this
  by_cases h0 : i.val < 30; · exact h 0 30 noK4_0 i.val (by omega) h0
  by_cases h1 : i.val < 60; · exact h 30 30 noK4_1 i.val (by omega) h1
  by_cases h2 : i.val < 90; · exact h 60 30 noK4_2 i.val (by omega) h2
  by_cases h3 : i.val < 120; · exact h 90 30 noK4_3 i.val (by omega) h3
  by_cases h4 : i.val < 150; · exact h 120 30 noK4_4 i.val (by omega) h4
  exact h 150 29 noK4_5 i.val (by omega) (by have := i.isLt; omega)

private theorem noK4_quad {i j k l : Fin 179} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (sij : straddleNat i.val j.val = true) (sik : straddleNat i.val k.val = true)
    (sil : straddleNat i.val l.val = true) (sjk : straddleNat j.val k.val = true)
    (sjl : straddleNat j.val l.val = true) (skl : straddleNat k.val l.val = true) : False := by
  have hi := noK4_all i
  unfold noK4From at hi
  have hj_mem : j.val ∈ (List.range 179).filter (fun j => decide (i.val < j) && straddleNat i.val j) := by
    simp [List.mem_filter, List.mem_range, j.isLt, hij, sij]
  have hk_mem : k.val ∈ (List.range 179).filter (fun j => decide (i.val < j) && straddleNat i.val j) := by
    simp [List.mem_filter, List.mem_range, k.isLt, lt_trans hij hjk, sik]
  have hl_mem : l.val ∈ (List.range 179).filter (fun j => decide (i.val < j) && straddleNat i.val j) := by
    simp [List.mem_filter, List.mem_range, l.isLt, lt_trans (lt_trans hij hjk) hkl, sil]
  have h1 := List.all_eq_true.mp hi j.val hj_mem
  have hk2 : k.val ∈ ((List.range 179).filter (fun j => decide (i.val < j) && straddleNat i.val j)).filter (fun k => decide (j.val < k) && straddleNat j.val k) :=
    List.mem_filter.mpr ⟨hk_mem, by simp [hjk, sjk]⟩
  have hl2 : l.val ∈ ((List.range 179).filter (fun j => decide (i.val < j) && straddleNat i.val j)).filter (fun k => decide (j.val < k) && straddleNat j.val k) :=
    List.mem_filter.mpr ⟨hl_mem, by simp [lt_trans hjk hkl, sjl]⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 k.val hk2) l.val hl2
  simp [hkl, skl] at h2

private theorem strict_sum_gen {S A : Finset ℕ} {m : ℕ → ℝ}
    (hp : ∀ x ∈ S, 0 < m x) (hA : A ⊆ S) (hne : A ≠ S) :
    (∑ x ∈ A, m x) < ∑ x ∈ S, m x := by
  obtain ⟨a, ha⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_not_ge fun h => hne (eq_of_subset_of_card_le hA h))
  have hpos : 0 < ∑ x ∈ S \ A, m x :=
    sum_pos (fun x hx => hp x (mem_sdiff.mp hx).1) ⟨a, mem_sdiff.mpr ha⟩
  exact lt_of_lt_of_eq (lt_add_of_pos_left _ hpos) (sum_sdiff hA)

set_option maxRecDepth 4096 in
private theorem straddle_of_bal {i j : Fin 179} (hij : i ≠ j) {m : ℕ → ℝ}
    (hp : ∀ x ∈ uD, 0 < m x)
    (hi : 2 * (∑ x ∈ wRow i, m x) = ∑ x ∈ uD, m x)
    (hj : 2 * (∑ x ∈ wRow j, m x) = ∑ x ∈ uD, m x) :
    straddleNat i.val j.val = true := by
  have subi : wRow i ⊆ uD := filter_subset _ _
  have subj : wRow j ⊆ uD := filter_subset _ _
  have neRow : wRow i ≠ wRow j := fun e => hij (wRow_inj e)
  have hdiff (A B : Finset ℕ) (hB : B ⊆ uD) (hne : A ≠ B)
      (hA : 2 * (∑ x ∈ A, m x) = ∑ x ∈ uD, m x)
      (hB2 : 2 * (∑ x ∈ B, m x) = ∑ x ∈ uD, m x) : (A \ B).Nonempty := by
    by_contra hne'
    have sub := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hne')
    have hlt := strict_sum_gen (fun x hx => hp x (hB hx)) sub hne
    linarith only [hA, hB2, hlt]
  have h1 : (wRow i ∩ wRow j).Nonempty := by
    by_contra hne'
    have hdisj : Disjoint (wRow i) (wRow j) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne')
    have hsub : wRow i ∪ wRow j ⊆ uD := union_subset subi subj
    have hne : wRow i ∪ wRow j ≠ uD := by
      intro heq
      have hc := card_union_le (wRow i) (wRow j)
      have ci := wRow_card_le i; have cj := wRow_card_le j
      rw [heq, uDim] at hc; omega
    have hlt := strict_sum_gen hp hsub hne
    rw [sum_union hdisj] at hlt
    linarith only [hi, hj, hlt]
  have h2 := hdiff _ _ subj neRow hi hj
  have h3 := hdiff _ _ subi neRow.symm hj hi
  have hki : wMaskNat i.val = wMask i := rfl
  have hkj : wMaskNat j.val = wMask j := rfl
  simp only [straddleNat, hki, hkj, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := h1
    simp only [mem_inter, wRow, mem_filter] at hx
    intro h0
    have hb : (wMask i &&& wMask j).testBit x = true := by rw [Nat.testBit_and, hx.1.2, hx.2.2]; rfl
    rw [h0] at hb; simp at hb
  · obtain ⟨x, hx⟩ := h2
    simp only [mem_sdiff, wRow, mem_filter] at hx
    have hxf : (wMask j).testBit x = false := by
      cases hjx : (wMask j).testBit x
      · rfl
      · exact absurd ⟨hx.1.1, hjx⟩ hx.2
    intro h0
    have hb : (wMask i ^^^ (wMask i &&& wMask j)).testBit x = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hx.1.2, hxf]; rfl
    rw [h0] at hb; simp at hb
  · obtain ⟨x, hx⟩ := h3
    simp only [mem_sdiff, wRow, mem_filter] at hx
    have hxf : (wMask i).testBit x = false := by
      cases hix : (wMask i).testBit x
      · rfl
      · exact absurd ⟨hx.1.1, hix⟩ hx.2
    intro h0
    have hb : (wMask j ^^^ (wMask i &&& wMask j)).testBit x = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hx.1.2, hxf]; rfl
    rw [h0] at hb; simp at hb

private theorem noFour_wFam : cNo wFam := by
  rintro ⟨W, hW, hcard, m, hp, hbal⟩
  let S : Finset (Fin 179) := Finset.univ.filter fun i => wRow i ∈ W
  have hImg : S.image wRow = W := by
    ext U
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hU
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_powerset.mp hW hU)
      exact ⟨i, hU, rfl⟩
  have hScard : S.card = 4 := by
    rw [← card_image_of_injective S wRow_inj, hImg, hcard]
  let e := S.orderEmbOfFin hScard
  have he (t : Fin 4) : wRow (e t) ∈ W := (mem_filter.mp (S.orderEmbOfFin_mem hScard t)).2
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

-- Verification of test3 and Q4 on wFam via compact cut-index arrays.
private def inXArr : Array (List ℕ) := #[
  [0,35,6,130,144,177,178], [1,36,130,136,150,151,178], [37,2,142,136,157,178], [3,38,39,142,148,164],
  [4,39,155,148,170,158], [5,40,155,162,177,158], [41,6,130,168,162,171], [7,42,43,168,136,175,171,178],
  [8,43,142,98,175], [9,44,98,102,148], [10,45,155,106,102,158], [11,46,106,110,162,158],
  [12,47,115,168,110,171,158], [13,48,115,120,175], [14,49,98,120,125], [15,50,131,102,125],
  [16,51,106,131,137], [17,52,23,110,137,143,158], [18,53,115,143,149,158], [19,54,156,120,149,158],
  [20,55,156,125,163,171], [21,56,57,131,163,169,171], [22,57,137,169,176,178], [58,23,111,143,176,151,178],
  [24,59,116,111,149,151,158], [25,60,116,121,156], [26,61,121,126,163,171], [27,62,126,132,169],
  [28,63,132,138,176,178], [29,64,111,138,144,151,178], [30,65,116,144,150,151,178], [31,66,2,121,150,157,151],
  [32,67,126,157,164], [33,68,4,132,164,170], [34,69,138,170,177], [0,72,166,142,144,169,178],
  [1,73,173,148,150,176,151,178], [2,74,86,155,111,157,151,158], [3,75,88,116,162,164], [4,76,90,121,168,170,171],
  [5,92,77,126,175,177], [6,78,94,130,98,132], [7,79,97,102,136,138,178], [8,80,101,106,142,144,178],
  [9,81,105,110,148,150,151,158], [10,82,109,155,115,157,158], [11,83,114,120,162,164], [12,84,119,168,125,170,171],
  [13,85,124,131,175,177], [14,87,129,130,98,137], [15,89,135,102,136,143,178], [16,141,91,106,142,149,158],
  [17,93,147,156,110,148,158], [18,95,154,155,115,163,171,158], [19,99,161,120,162,169], [20,167,103,168,125,176,171,178],
  [21,107,174,131,111,175,151], [22,112,96,116,98,137], [23,117,100,121,102,143], [24,104,122,106,126,149,158],
  [25,108,127,156,110,132,158], [26,113,133,115,138,163,171], [27,118,139,120,144,169,178], [28,123,145,125,150,176,151,178],
  [29,128,152,131,111,157,151], [30,134,159,116,137,164], [31,140,165,121,143,170], [32,146,172,126,149,177,158],
  [33,70,153,130,156,132], [34,71,160,136,138,163,171,178], [35,113,99,115,169,177], [36,103,118,130,120,176,178],
  [37,107,123,111,125,136,151,178], [38,112,128,116,131,142], [39,117,134,121,137,148], [40,122,140,155,126,143,158],
  [41,127,146,132,149,162,158], [42,133,153,156,168,138,171], [43,139,160,144,163,175,171,178], [44,145,166,98,150,169,151],
  [45,152,173,102,157,176,178], [46,86,159,106,111,164,151], [47,88,165,116,110,170,158], [48,90,172,115,121,177],
  [49,70,92,126,130,120], [50,71,94,125,132,136,178], [51,72,97,131,142,138], [52,73,101,137,144,148,178],
  [53,74,105,155,143,150,151,158], [54,75,109,149,157,162,158], [55,76,114,156,168,164,171], [56,77,119,163,170,175,171],
  [57,78,124,98,169,177], [58,79,129,130,102,176,178], [59,80,135,106,111,136,151,178], [60,141,81,116,142,110,158],
  [61,82,147,115,121,148], [62,83,154,155,126,120,158], [63,84,161,125,132,162], [64,85,167,131,168,138,171],
  [65,87,174,137,144,175,178], [66,89,96,98,143,150,151], [67,91,100,102,149,157,158], [68,93,104,106,156,164],
  [69,95,108,110,163,170,171,158], [], [71,87,147,136,137,148,178], [72,89,154,155,142,143,158],
  [73,91,161,148,149,162,158], [], [75,95,174,162,163,175,171], [76,96,99,168,98,169,171],
  [77,100,103,102,175,176,178], [78,104,107,106,98,111,151], [112,79,108,116,102,110,158], [],
  [81,118,122,126,110,120,158], [82,123,127,115,125,132], [83,128,133,131,120,138], [84,134,139,125,137,144,178],
  [85,140,145,131,143,150,151], [87,146,152,137,149,157,158], [89,153,159,156,143,164], [91,160,165,149,163,170,171,158],
  [93,166,172,156,169,177], [70,95,173,130,163,176,171,178], [71,86,99,111,136,169,151,178], [72,88,103,116,142,176,178],
  [73,90,107,121,111,148,151], [], [117,75,94,121,132,162], [76,97,122,126,168,138,171],
  [77,101,127,132,144,175,178], [78,105,133,98,138,150,151], [79,109,139,102,144,157,178], [80,114,145,106,150,164,151],
  [81,119,152,110,157,170,158], [82,124,159,115,164,177], [83,129,165,130,120,170], [84,135,172,125,136,177,178],
  [70,86,96,130,98,111,151], [71,88,100,116,102,136,178], [72,90,104,106,121,142], [92,73,108,126,110,148,158],
  [74,113,94,155,115,132,158], [75,97,118,120,138,162], [76,101,123,168,125,144,171,178], [77,105,128,131,150,175,151],
  [78,109,134,98,137,157], [79,114,140,102,143,164], [80,119,146,106,149,170,158], [81,124,153,156,110,177,158],
  [82,129,160,115,130,163,171], [83,135,166,120,136,169,178], [141,84,173,142,125,176,178], [85,86,147,131,111,148,151],
  [87,88,154,155,116,137,158], [89,90,161,121,143,162], [92,167,91,126,168,149,171,158], [93,94,174,156,132,175],
  [95,96,97,98,138,163,171], [99,100,101,102,144,169,178], [103,104,105,106,150,176,151,178], [107,108,109,110,111,157,151,158],
  [112,113,114,115,116,164], [117,118,119,121,120,170], [122,123,124,126,125,177], [127,128,129,130,131,132],
  [133,134,135,136,137,138,178], [141,139,140,142,143,144,178], [145,146,147,148,149,150,151,158], [152,153,154,155,156,157,158],
  [159,160,161,162,163,164,171], [167,165,166,168,169,170,171], [172,173,174,175,176,177,178]
]
private def t3Extra : Array (List ℕ) := #[
  [], [176], [151], [], [], [126], [], [], [178], [150], [157], [], [170], [177], [130], [136],
  [142], [], [155], [162], [168], [], [], [], [106], [110], [115], [120], [125], [], [], [],
  [149], [], [163], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], []
]
private def t3List (x : ℕ) : List ℕ := inXArr[x]! ++ t3Extra[x]!

private def sepMask (x i : ℕ) : ℕ :=
  if (wMaskNat i).testBit x then uDiff gMask (wMaskNat i) else wMaskNat i

private def sepPt (x y z i : ℕ) : Bool :=
  (sepMask x i).testBit y && (sepMask x i).testBit z

private def coverT3 (x : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => true
  | [], _+1, s, t => s == 0 || t == 0 || (s == t && (s &&& (s - 1)) == 0)
  | i :: is, k+1, s, t =>
    if s == 0 || t == 0 || (s == t && (s &&& (s - 1)) == 0) then true
    else
      let m := sepMask x i
      let a := s &&& m; let b := t &&& m
      let a' := s ^^^ a; let b' := t ^^^ b
      coverT3 x is k a b && coverT3 x is (k+1) a b' &&
      coverT3 x is (k+1) a' b && coverT3 x is (k+1) a' b'

private theorem not_single_eq {s t y z : ℕ} (hy : s.testBit y = true) (hz : t.testBit z = true)
    (hne : y ≠ z) : (s == 0 || t == 0 || (s == t && (s &&& (s - 1)) == 0)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | ⟨rfl, h1⟩
  · simp at hy
  · simp at hz
  · have hpow : ∀ a b : ℕ, a < b → s.testBit a = true → s.testBit b = true → s &&& (s - 1) ≠ 0 := by
      intro a b hab ha hb h0
      have hbit := congrArg (fun n : ℕ => n.testBit b) h0
      rw [Nat.testBit_and, zNotLost hab ha, hb] at hbit
      simp at hbit
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpow y z hlt hy hz h1
    · exact hpow z y hgt hz hy h1

private theorem coverT3_sound {x y z : ℕ} (hne : y ≠ z)
    (is : List ℕ) (k s t : ℕ) (hy : s.testBit y = true) (hz : t.testBit z = true)
    (h : coverT3 x is k s t = true) : k ≤ (is.filter (sepPt x y z)).length := by
  induction is generalizing k s t with
  | nil =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => simp [coverT3, not_single_eq hy hz hne] at h
  | cons i is ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [coverT3, not_single_eq hy hz hne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      cases hi : (sepMask x i).testBit y <;> cases hj : (sepMask x i).testBit z
      · have u := ih (k+1) _ _ (by simp [Nat.testBit_xor, hy, hi]) (by simp [Nat.testBit_xor, hz, hj]) h.2
        simpa [sepPt, hi, hj, List.filter_cons] using u
      · have u := ih (k+1) _ _ (by simp [Nat.testBit_xor, hy, hi]) (by simp [hz, hj]) h.1.2
        simpa [sepPt, hi, hj, List.filter_cons] using u
      · have u := ih (k+1) _ _ (by simp [hy, hi]) (by simp [Nat.testBit_xor, hz, hj]) h.1.1.2
        simpa [sepPt, hi, hj, List.filter_cons] using u
      · have u := ih k _ _ (by simp [hy, hi]) (by simp [hz, hj]) h.1.1.1
        simpa [sepPt, hi, hj, List.filter_cons] using Nat.succ_le_succ u

private theorem gMask_bit {z : ℕ} (hz : z ∈ uD) : gMask.testBit z = true := by
  rw [← maskEq] at hz
  exact (uSetMem.mp hz).2

private theorem sepMask_iff {x y : ℕ} (hy : y ∈ uD) (i : ℕ) :
    (sepMask x i).testBit y = true ↔ ((wMaskNat i).testBit x = true ↔ (wMaskNat i).testBit y = false) := by
  unfold sepMask
  cases hx : (wMaskNat i).testBit x
  · simp
  · simp only [ite_true, uDiff, Nat.testBit_xor, Nat.testBit_and, gMask_bit hy, Bool.true_and]
    cases (wMaskNat i).testBit y <;> simp

private def checkT3 (x : ℕ) : Bool :=
  !uOK x || (let l := t3List x; l.all (fun i => decide (i < 179)) && decide l.Nodup && coverT3 x l 2 (gMask ^^^ 2 ^ x) (gMask ^^^ 2 ^ x))

private def checkT3Range (a n : ℕ) : Bool := (List.range n).all fun t => checkT3 (a + t)
set_option maxHeartbeats 10000000 in
private theorem t3_0 : checkT3Range 0 60 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem t3_1 : checkT3Range 60 60 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem t3_2 : checkT3Range 120 55 = true := by decide +kernel

private theorem test3_wFam : cTest wFam := by
  intro x hx y hy z hz hxy hxz hyz
  have hok := uOKD.mp hx
  have hx175 : x < 175 := by simp [uD] at hx; exact hx.1
  have hct : checkT3 x = true := by
    have step : ∀ a n, checkT3Range a n = true → a ≤ x → x < a + n → checkT3 x = true := by
      intro a n hn ha hb
      have := List.all_eq_true.mp hn (x - a) (List.mem_range.mpr (by omega))
      rwa [Nat.add_sub_cancel' ha] at this
    by_cases h0 : x < 60; · exact step 0 60 t3_0 (by omega) h0
    by_cases h1 : x < 120; · exact step 60 60 t3_1 (by omega) h1
    exact step 120 55 t3_2 (by omega) (by omega)
  simp only [checkT3, hok.2, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hct
  have hlt : ∀ i ∈ t3List x, i < 179 := fun i hi => of_decide_eq_true (List.all_eq_true.mp hct.1.1 i hi)
  have hyb : (gMask ^^^ 2 ^ x).testBit y = true := by
    simp [Nat.testBit_xor, gMask_bit hy, hxy]
  have hzb : (gMask ^^^ 2 ^ x).testBit z = true := by
    simp [Nat.testBit_xor, gMask_bit hz, hxz]
  let l := (t3List x).filter (sepPt x y z)
  have hlen : 2 ≤ l.length := coverT3_sound hyz _ 2 _ _ hyb hzb hct.2
  have hnd : l.Nodup := hct.1.2.filter _
  have hsub : l.toFinset.image wRowNat ⊆ wFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U) := by
    intro U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    obtain ⟨hil, hsp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    simp only [sepPt, Bool.and_eq_true] at hsp
    refine mem_filter.mpr ⟨wRowNat_mem (hlt i hil), ?_, ?_⟩
    · simp only [wRowNat, mem_filter, hx, hy, true_and]
      simpa [Bool.not_eq_true] using (sepMask_iff hy i).mp hsp.1
    · simp only [wRowNat, mem_filter, hx, hz, true_and]
      simpa [Bool.not_eq_true] using (sepMask_iff hz i).mp hsp.2
  have hinj : Set.InjOn wRowNat ↑l.toFinset := fun a ha b hb e =>
    wRowNat_inj (hlt a (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)
      (hlt b (List.mem_filter.mp (List.mem_toFinset.mp hb)).1) e
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd] at hc
  exact hlen.trans hc

-- Verification of Q4 on wFam via linear disjoint-4 scan plus bitmask cover fallback.
private def sameW (z w i : ℕ) : Bool := (wMaskNat i).testBit z == (wMaskNat i).testBit w

private def pickDisj (domxy acc : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _+1, [] => false
  | k+1, i :: is =>
    let m := wMaskNat i &&& domxy
    if acc &&& m == 0 then pickDisj domxy (acc ||| m) k is
    else pickDisj domxy acc (k+1) is

private def avail (b : Bool) : ℕ := if b then 0 else 1

private theorem pickDisj_sound {domxy z w : ℕ} (hz : domxy.testBit z = true) (hw : domxy.testBit w = true)
    (l : List ℕ) (k acc : ℕ) (h : pickDisj domxy acc k l = true) :
    k ≤ (l.filter (sameW z w)).length + avail (acc.testBit z) + avail (acc.testBit w) := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => simp [pickDisj] at h
  | cons i is ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [pickDisj] at h
      split at h
      · next h0 =>
        have hzero : acc &&& (wMaskNat i &&& domxy) = 0 := beq_iff_eq.mp h0
        have rec_h := ih k (acc ||| (wMaskNat i &&& domxy)) h
        have bz := congrArg (fun n : ℕ => n.testBit z) hzero
        have bw := congrArg (fun n : ℕ => n.testBit w) hzero
        simp only [Nat.testBit_and, hz, hw, Bool.and_true, Nat.zero_testBit] at bz bw
        simp only [Nat.testBit_or, Nat.testBit_and, hz, hw, Bool.and_true] at rec_h
        rw [List.filter_cons]
        cases haz : acc.testBit z <;> cases haw : acc.testBit w <;>
          cases hiz : (wMaskNat i).testBit z <;> cases hiw : (wMaskNat i).testBit w <;>
          simp_all [sameW, avail]
        omega
      · have rec_h := ih (k + 1) acc h
        rw [List.filter_cons]
        split <;> (try simp only [List.length_cons]) <;> omega

private def coverQ4 : List ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => true
  | [], _+1, s, t => s == 0 || t == 0
  | i :: is, k+1, s, t =>
    if s == 0 || t == 0 then true
    else
      let a := s &&& wMaskNat i; let b := t &&& wMaskNat i
      let a' := s ^^^ a; let b' := t ^^^ b
      coverQ4 is k a b && coverQ4 is k a' b' &&
      coverQ4 is (k+1) a b' && coverQ4 is (k+1) a' b

private theorem coverQ4_sound {z w : ℕ} (is : List ℕ) (k s t : ℕ)
    (hz : s.testBit z = true) (hw : t.testBit w = true) (h : coverQ4 is k s t = true) :
    k ≤ (is.filter (sameW z w)).length := by
  induction is generalizing k s t with
  | nil =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hne : (s == 0 || t == 0) = false := by
        apply Bool.eq_false_iff.mpr; intro e
        simp only [Bool.or_eq_true, beq_iff_eq] at e
        rcases e with rfl | rfl <;> simp at hz hw
      simp [coverQ4, hne] at h
  | cons i is ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hne : (s == 0 || t == 0) = false := by
        apply Bool.eq_false_iff.mpr; intro e
        simp only [Bool.or_eq_true, beq_iff_eq] at e
        rcases e with rfl | rfl <;> simp at hz hw
      simp only [coverQ4, hne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      cases hi : (wMaskNat i).testBit z <;> cases hj : (wMaskNat i).testBit w
      · have u := ih k _ _ (by simp [Nat.testBit_xor, hz, hi]) (by simp [Nat.testBit_xor, hw, hj]) h.1.1.2
        simpa [sameW, hi, hj, List.filter_cons] using Nat.succ_le_succ u
      · have u := ih (k+1) _ _ (by simp [Nat.testBit_xor, hz, hi]) (by simp [hw, hj]) h.2
        simpa [sameW, hi, hj, List.filter_cons] using u
      · have u := ih (k+1) _ _ (by simp [hz, hi]) (by simp [Nat.testBit_xor, hw, hj]) h.1.2
        simpa [sameW, hi, hj, List.filter_cons] using u
      · have u := ih k _ _ (by simp [hz, hi]) (by simp [hw, hj]) h.1.1.1
        simpa [sameW, hi, hj, List.filter_cons] using Nat.succ_le_succ u

private def sepsList (x y : ℕ) : List ℕ :=
  (inXArr[x]!.filter fun i => !(wMaskNat i).testBit y) ++
  (inXArr[y]!.filter fun i => !(wMaskNat i).testBit x)

private theorem inXArr_ok : ∀ x : Fin 175,
    (inXArr[x.val]!).Nodup ∧ ∀ i ∈ inXArr[x.val]!, i < 179 ∧ (wMaskNat i).testBit x.val = true := by
  decide +kernel

private theorem sepsList_nodup {x y : ℕ} (hx : x < 175) (hy : y < 175) : (sepsList x y).Nodup := by
  unfold sepsList
  rw [List.nodup_append]
  refine ⟨(inXArr_ok ⟨x, hx⟩).1.filter _, (inXArr_ok ⟨y, hy⟩).1.filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  have h1 := (List.mem_filter.mp ha).2
  have h2 := ((inXArr_ok ⟨y, hy⟩).2 a (List.mem_filter.mp hb).1).2
  simp [h2] at h1

private theorem sepsList_lt {x y : ℕ} (hx : x < 175) (hy : y < 175) {i : ℕ}
    (hi : i ∈ sepsList x y) : i < 179 := by
  unfold sepsList at hi
  rcases List.mem_append.mp hi with h1 | h2
  · exact ((inXArr_ok ⟨x, hx⟩).2 i (List.mem_filter.mp h1).1).1
  · exact ((inXArr_ok ⟨y, hy⟩).2 i (List.mem_filter.mp h2).1).1

private theorem sepsList_sep {x y : ℕ} (hx : x < 175) (hy : y < 175) {i : ℕ}
    (hi : i ∈ sepsList x y) : ((wMaskNat i).testBit x = true ↔ (wMaskNat i).testBit y = false) := by
  unfold sepsList at hi
  rcases List.mem_append.mp hi with h1 | h2
  · have a := ((inXArr_ok ⟨x, hx⟩).2 i (List.mem_filter.mp h1).1).2
    have b : (wMaskNat i).testBit y = false := by simpa using (List.mem_filter.mp h1).2
    simp [a, b]
  · have a := ((inXArr_ok ⟨y, hy⟩).2 i (List.mem_filter.mp h2).1).2
    have b : (wMaskNat i).testBit x = false := by simpa using (List.mem_filter.mp h2).2
    simp [a, b]

private def checkQ4Pair (x y : ℕ) : Bool :=
  if !(decide (x < y) && uOK x && uOK y) then true
  else
    let domxy := gMask ^^^ (2 ^ x ||| 2 ^ y)
    let l := sepsList x y
    pickDisj domxy 0 4 l || coverQ4 l 2 domxy domxy

private def checkQ4Range (a n : ℕ) : Bool :=
  (List.range n).all fun t => (List.range 175).all fun y => checkQ4Pair (a + t) y

set_option maxHeartbeats 20000000 in
private theorem q4_0 : checkQ4Range 0 30 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem q4_1 : checkQ4Range 30 30 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem q4_2 : checkQ4Range 60 30 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem q4_3 : checkQ4Range 90 30 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem q4_4 : checkQ4Range 120 30 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem q4_5 : checkQ4Range 150 25 = true := by decide +kernel

private theorem checkQ4Pair_all {x y : ℕ} (hx : x < 175) (hy : y < 175) : checkQ4Pair x y = true := by
  have step : ∀ a n, checkQ4Range a n = true → a ≤ x → x < a + n → checkQ4Pair x y = true := by
    intro a n hn ha hb
    have h1 := List.all_eq_true.mp hn (x - a) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr hy)
    rwa [Nat.add_sub_cancel' ha] at h2
  by_cases h0 : x < 30; · exact step 0 30 q4_0 (by omega) h0
  by_cases h1 : x < 60; · exact step 30 30 q4_1 (by omega) h1
  by_cases h2 : x < 90; · exact step 60 30 q4_2 (by omega) h2
  by_cases h3 : x < 120; · exact step 90 30 q4_3 (by omega) h3
  by_cases h4 : x < 150; · exact step 120 30 q4_4 (by omega) h4
  exact step 150 25 q4_5 (by omega) (by omega)

private theorem Q4_wFam_lt {x y z w : ℕ} (hx : x ∈ uD) (hy : y ∈ uD) (hz : z ∈ uD) (hw : w ∈ uD)
    (hxy : x < y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    2 ≤ (wFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card := by
  have hx175 : x < 175 := by simp [uD] at hx; exact hx.1
  have hy175 : y < 175 := by simp [uD] at hy; exact hy.1
  have hc := checkQ4Pair_all hx175 hy175
  simp only [checkQ4Pair, hxy, (uOKD.mp hx).2, (uOKD.mp hy).2, decide_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hc
  have hdom (u : ℕ) (hu : u ∈ uD) (hxu : x ≠ u) (hyu : y ≠ u) :
      (gMask ^^^ (2 ^ x ||| 2 ^ y)).testBit u = true := by
    simp [Nat.testBit_xor, Nat.testBit_or, gMask_bit hu, hxu, hyu]
  let l := (sepsList x y).filter (sameW z w)
  have hlen : 2 ≤ l.length := by
    rcases hc with hp | hcov
    · have hps := pickDisj_sound (hdom z hz hxz hyz) (hdom w hw hxw hyw) (sepsList x y) 4 0 hp
      simp [avail] at hps; omega
    · exact coverQ4_sound (sepsList x y) 2 _ _ (hdom z hz hxz hyz) (hdom w hw hxw hyw) hcov
  have hnd : l.Nodup := (sepsList_nodup hx175 hy175).filter _
  have hsub : l.toFinset.image wRowNat ⊆ wFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U) := by
    intro U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    obtain ⟨his, hsm⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    refine mem_filter.mpr ⟨wRowNat_mem (sepsList_lt hx175 hy175 his), ?_, ?_⟩
    · simp only [wRowNat, mem_filter, hx, hy, true_and]
      simpa [Bool.not_eq_true] using sepsList_sep hx175 hy175 his
    · simp only [wRowNat, mem_filter, hz, hw, true_and]
      simp only [sameW, beq_iff_eq] at hsm
      rw [hsm]
  have hinj : Set.InjOn wRowNat ↑l.toFinset := fun a ha b hb e =>
    wRowNat_inj (sepsList_lt hx175 hy175 (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)
      (sepsList_lt hx175 hy175 (List.mem_filter.mp (List.mem_toFinset.mp hb)).1) e
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd] at hcard
  exact hlen.trans hcard

private theorem Q4_wFam :
    ∀ x ∈ uD, ∀ y ∈ uD, ∀ z ∈ uD, ∀ w ∈ uD, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      2 ≤ (wFam.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card := by
  intro x hx y hy z hz w hw hxy hxz hxw hyz hyw _
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact Q4_wFam_lt hx hy hz hw hlt hxz hxw hyz hyw
  · have h := Q4_wFam_lt hy hx hz hw hgt hyz hyw hxz hxw
    refine h.trans_eq (congrArg Finset.card (Finset.filter_congr fun U _ => ?_))
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U <;> simp [hxU, hyU]

-- Section 2: Unified LP double-counting exclusion for supports k = 1..12 and eff >= 1 for k = 0.

private inductive Req where
  | t3 (x y z : ℕ)
  | q4 (x y z w : ℕ)
  | eff
  deriving DecidableEq

private def reqGood : Req → Bool
  | .t3 x y z => uOK x && uOK y && uOK z && (x != y) && (x != z) && (y != z)
  | .q4 x y z w => uOK x && uOK y && uOK z && uOK w && (x != y) && (x != z) && (x != w) && (y != z) && (y != w) && (z != w)
  | .eff => true

private def reqHitBasic (v : ℕ) : Req → Bool
  | .t3 x y z => (v.testBit x != v.testBit y) && (v.testBit x != v.testBit z)
  | .q4 x y z w => (v.testBit x != v.testBit y) && (v.testBit z == v.testBit w)
  | .eff => true

private def reqHitZero (z : ℕ) (B : Dict) (extraZ : List ℕ) (v : ℕ) : Req → Bool
  | .eff => !(B.has (uDiff v z) || extraZ.contains v)
  | r => reqHitBasic v r

private def reqHold (F : Fam) (U : Pt) : Req → Prop
  | .t3 x y z => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)
  | .q4 x y z w => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)
  | .eff => acts F U

private def cQ4 (K : Fam) : Prop :=
  ∀ x ∈ uD, ∀ y ∈ uD, ∀ z ∈ uD, ∀ w ∈ uD, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    2 ≤ (K.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card

private def oldHitCount (b : ℕ) (r : Req) : ℕ :=
  ((List.range 175).filter fun j => cKeep b j && reqHitBasic (uM j) r).length

private def checkReq (b : ℕ) (item : Req × ℕ × ℕ) : Bool :=
  match item.1 with
  | .eff => item.2.1 == 1
  | r => reqGood r && decide (oldHitCount b r + item.2.1 ≤ 2)

private def scoreReqs (hitFn : ℕ → Req → Bool) (v : ℕ) : List (Req × ℕ × ℕ) → ℕ
  | [] => 0
  | (r, _, w) :: rest => (if hitFn v r then w else 0) + scoreReqs hitFn v rest

private def reqLHS : List (Req × ℕ × ℕ) → ℕ
  | [] => 0
  | (_, need, w) :: rest => need * w + reqLHS rest

private lemma mem_uD_of_uOK {x : ℕ} (h : uOK x = true) : x ∈ uD := by
  refine uOKD.mpr ⟨?_, h⟩
  simp only [uOK, Bool.and_eq_true, decide_eq_true_eq] at h; omega

private lemma reqHold_iff_hitBasic {r : Req} (hg : reqGood r = true) (hne : r ≠ .eff)
    {v : ℕ} {U : Pt} (_hU : U ⊆ uD) (heq : uSet v = U ∨ uSet v = uD \ U) (F : Fam) :
    reqHold F U r ↔ reqHitBasic v r = true := by
  cases r with
  | eff => exact (hne rfl).elim
  | t3 x y z =>
    simp only [reqGood, Bool.and_eq_true] at hg
    have hx := mem_uD_of_uOK hg.1.1.1.1.1
    have hy := mem_uD_of_uOK hg.1.1.1.1.2
    have hz := mem_uD_of_uOK hg.1.1.1.2
    have hcomp : ((x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)) ↔ ((x ∈ uSet v ↔ y ∉ uSet v) ∧ (x ∈ uSet v ↔ z ∉ uSet v)) := by
      rcases heq with h | h <;> rw [h]
      simp only [mem_sdiff, hx, hy, hz, true_and]; tauto
    rw [reqHold, hcomp]
    simp only [uSetMem, (uOKD.mp hx).1, (uOKD.mp hy).1, (uOKD.mp hz).1, true_and, reqHitBasic, Bool.and_eq_true, bne_iff_ne]
    cases v.testBit x <;> cases v.testBit y <;> cases v.testBit z <;> simp
  | q4 x y z w =>
    simp only [reqGood, Bool.and_eq_true] at hg
    have hx := mem_uD_of_uOK hg.1.1.1.1.1.1.1.1.1
    have hy := mem_uD_of_uOK hg.1.1.1.1.1.1.1.1.2
    have hz := mem_uD_of_uOK hg.1.1.1.1.1.1.1.2
    have hw := mem_uD_of_uOK hg.1.1.1.1.1.1.2
    have hcomp : ((x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)) ↔ ((x ∈ uSet v ↔ y ∉ uSet v) ∧ (z ∈ uSet v ↔ w ∈ uSet v)) := by
      rcases heq with h | h <;> rw [h]
      simp only [mem_sdiff, hx, hy, hz, hw, true_and]; tauto
    rw [reqHold, hcomp]
    simp only [uSetMem, (uOKD.mp hx).1, (uOKD.mp hy).1, (uOKD.mp hz).1, (uOKD.mp hw).1, true_and, reqHitBasic, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    cases v.testBit x <;> cases v.testBit y <;> cases v.testBit z <;> cases v.testBit w <;> simp

private lemma reqHold_imp_hitZero {b z : ℕ} {L extraZ : List ℕ} {B : Dict}
    (hz : Zone b z L) (hB : B.toList = L) (hex : ∀ u ∈ extraZ, zeroSum b u)
    {r : Req} (hg : reqGood r = true) {v : ℕ} {U : Pt} (hU : U ⊆ uD)
    (heq : uSet v = U ∨ uSet v = uD \ U) (hh : reqHold (cFamily b) U r) :
    reqHitZero z B extraZ v r = true := by
  cases r with
  | eff =>
    simp only [reqHitZero, Bool.not_eq_true', Bool.or_eq_false_iff]
    constructor
    · apply Bool.eq_false_iff.mpr; intro hm
      exact ineffective (hz v (hB ▸ Dict.mem hm)) hU heq hh
    · apply Bool.eq_false_iff.mpr; intro hm
      exact ineffective (hex v (List.contains_iff_mem.mp hm)) hU heq hh
  | t3 x y z => exact (reqHold_iff_hitBasic hg (by simp) hU heq (cFamily b)).mp hh
  | q4 x y z w => exact (reqHold_iff_hitBasic hg (by simp) hU heq (cFamily b)).mp hh

private lemma oldHitCount_ge {b : ℕ} {r : Req} (hg : reqGood r = true) (hne : r ≠ .eff) :
    ((cFamily b).filter fun U => reqHold (cFamily b) U r).card ≤ oldHitCount b r := by
  let R := (List.range 175).filter fun j => cKeep b j && reqHitBasic (uM j) r
  refine le_trans (card_le_card (t := R.toFinset.image uRow) ?_)
    (card_image_le.trans (List.toFinset_card_le R))
  intro U hu
  obtain ⟨hm, hhold⟩ := mem_filter.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
  obtain ⟨jlt, jk⟩ := cKeepOK.mp hj
  apply mem_image_of_mem
  simp only [R, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true]
  exact ⟨jlt, jk, (reqHold_iff_hitBasic hg hne (uSub sites j jlt) (Or.inl rfl) (cFamily b)).mp hhold⟩

private lemma supply_req {b : ℕ} {K : Fam} (ht : cTest K) (hq : cQ4 K)
    {item : Req × ℕ × ℕ} (hc : checkReq b item = true)
    (heff_act : item.1 = .eff → 1 ≤ ((K \ cFamily b).filter (acts (cFamily b))).card) :
    item.2.1 ≤ ((K \ cFamily b).filter fun U => reqHold (cFamily b) U item.1).card := by
  rcases item with ⟨r, need, w⟩
  dsimp only
  cases r with
  | eff =>
    simp only [checkReq, beq_iff_eq] at hc
    rw [hc]; exact heff_act rfl
  | t3 x y z =>
    simp only [checkReq, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hg := hc.1
    simp only [reqGood, Bool.and_eq_true, bne_iff_ne] at hg
    have h2 : 2 ≤ (K.filter fun U => reqHold (cFamily b) U (.t3 x y z)).card :=
      (ht x (mem_uD_of_uOK hg.1.1.1.1.1) y (mem_uD_of_uOK hg.1.1.1.1.2) z (mem_uD_of_uOK hg.1.1.1.2)
        hg.1.1.2 hg.1.2 hg.2).trans_eq (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl))
    have ho := oldHitCount_ge (b := b) hc.1 (by simp)
    have hu : (K.filter fun U => reqHold (cFamily b) U (.t3 x y z)) ⊆
        ((K \ cFamily b).filter fun U => reqHold (cFamily b) U (.t3 x y z)) ∪
        ((cFamily b).filter fun U => reqHold (cFamily b) U (.t3 x y z)) := by
      intro U hU; obtain ⟨hk, hr⟩ := mem_filter.mp hU
      by_cases hf : U ∈ cFamily b
      · exact mem_union_right _ (mem_filter.mpr ⟨hf, hr⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk, hf⟩, hr⟩)
    have hd := (card_le_card hu).trans (card_union_le _ _)
    omega
  | q4 x y z wpt =>
    simp only [checkReq, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hg := hc.1
    simp only [reqGood, Bool.and_eq_true, bne_iff_ne] at hg
    have h2 : 2 ≤ (K.filter fun U => reqHold (cFamily b) U (.q4 x y z wpt)).card :=
      (hq x (mem_uD_of_uOK hg.1.1.1.1.1.1.1.1.1) y (mem_uD_of_uOK hg.1.1.1.1.1.1.1.1.2)
        z (mem_uD_of_uOK hg.1.1.1.1.1.1.1.2) wpt (mem_uD_of_uOK hg.1.1.1.1.1.1.2)
        hg.1.1.1.1.1.2 hg.1.1.1.1.2 hg.1.1.1.2 hg.1.1.2 hg.1.2 hg.2).trans_eq
        (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl))
    have ho := oldHitCount_ge (b := b) hc.1 (by simp)
    have hu : (K.filter fun U => reqHold (cFamily b) U (.q4 x y z wpt)) ⊆
        ((K \ cFamily b).filter fun U => reqHold (cFamily b) U (.q4 x y z wpt)) ∪
        ((cFamily b).filter fun U => reqHold (cFamily b) U (.q4 x y z wpt)) := by
      intro U hU; obtain ⟨hk, hr⟩ := mem_filter.mp hU
      by_cases hf : U ∈ cFamily b
      · exact mem_union_right _ (mem_filter.mpr ⟨hf, hr⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk, hf⟩, hr⟩)
    have hd := (card_le_card hu).trans (card_union_le _ _)
    omega

private noncomputable def holdScore (F : Fam) (U : Pt) : List (Req × ℕ × ℕ) → ℕ
  | [] => 0
  | (r, _, w) :: rest => (if reqHold F U r then w else 0) + holdScore F U rest

private lemma double_count (F G : Fam) (C : List (Req × ℕ × ℕ))
    (hneed : ∀ item ∈ C, item.2.1 ≤ (G.filter fun U => reqHold F U item.1).card) :
    reqLHS C ≤ ∑ U ∈ G, holdScore F U C := by
  induction C with
  | nil => simp [reqLHS, holdScore]
  | cons hd tl ih =>
    rcases hd with ⟨r, need, w⟩
    have ih' := ih (fun it hi => hneed it (List.mem_cons_of_mem _ hi))
    have h1 := hneed (r, need, w) (List.mem_cons_self ..)
    have hsum : ∑ U ∈ G, (if reqHold F U r then w else 0) = (G.filter fun U => reqHold F U r).card * w := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    calc reqLHS ((r, need, w) :: tl)
        = need * w + reqLHS tl := rfl
      _ ≤ (G.filter fun U => reqHold F U r).card * w + ∑ U ∈ G, holdScore F U tl :=
            Nat.add_le_add (Nat.mul_le_mul_right w h1) ih'
      _ = ∑ U ∈ G, ((if reqHold F U r then w else 0) + holdScore F U tl) := by
            rw [sum_add_distrib, hsum]
      _ = ∑ U ∈ G, holdScore F U ((r, need, w) :: tl) := rfl

private lemma lp_kill (F G : Fam) (C : List (Req × ℕ × ℕ)) (B : ℕ)
    (hneed : ∀ item ∈ C, item.2.1 ≤ (G.filter fun U => reqHold F U item.1).card)
    (hscore : ∀ U ∈ G, holdScore F U C ≤ B)
    (hlt : G.card * B < reqLHS C) : False := by
  have h1 := double_count F G C hneed
  have h2 : ∑ U ∈ G, holdScore F U C ≤ G.card * B :=
    (sum_le_sum hscore).trans (by rw [sum_const, smul_eq_mul])
  omega

private lemma holdScore_le_scoreReqs (F : Fam) (hitFn : ℕ → Req → Bool) (U : Pt) (v : ℕ)
    (C : List (Req × ℕ × ℕ))
    (himp : ∀ item ∈ C, reqHold F U item.1 → hitFn v item.1 = true) :
    holdScore F U C ≤ scoreReqs hitFn v C := by
  induction C with
  | nil => simp [holdScore, scoreReqs]
  | cons hd tl ih =>
    rcases hd with ⟨r, need, w⟩
    simp only [holdScore, scoreReqs]
    have h1 : (if reqHold F U r then w else 0) ≤ (if hitFn v r = true then w else 0) := by
      by_cases hr : reqHold F U r
      · simp [hr, himp (r, need, w) (List.mem_cons_self ..) hr]
      · simp [hr]
    exact Nat.add_le_add h1 (ih (fun it hi => himp it (List.mem_cons_of_mem _ hi)))

-- Soundness helper for pure-LP exclusion (used for supports k = 1..8, 10..12).
private lemma pure_lp_exclude (s b B : ℕ) (C : List (Req × ℕ × ℕ))
    (hvalid : cOk s b = true)
    (hnoeff : C.all (fun it => it.1 != .eff) = true)
    (hcheck : C.all (checkReq b) = true)
    (hclass : cClass s b (fun v => decide (scoreReqs reqHitBasic v C ≤ B) || cOdd 40 (v &&& s)) = true)
    (hlt : 11 * B < reqLHS C)
    {K : Fam} (hk : K ⊆ uD.powerset) (_hfix : cFamily b ⊆ K) (hcard : (K \ cFamily b).card = 11)
    (hev : ∀ U ∈ K, Even (U ∩ uSet s).card) (ht : cTest K) (hq : cQ4 K)
    (hform : ∀ U ∈ K \ cFamily b, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V) : False := by
  obtain ⟨_, hS, _, _⟩ := cValid maskEq oldCard hvalid
  obtain ⟨ss, sz⟩ := mem_powersetCard.mp hS
  apply lp_kill (cFamily b) (K \ cFamily b) C B
  · intro it hit
    have hne : it.1 ≠ .eff := bne_iff_ne.mp (List.all_eq_true.mp hnoeff it hit)
    exact supply_req ht hq (List.all_eq_true.mp hcheck it hit) (fun e => (hne e).elim)
  · intro U hU
    have hUK := (mem_sdiff.mp hU).1
    obtain ⟨v, hv, hT⟩ := represent hclass ss sz (hev U hUK) (hform U hU)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hT
    have hev_v : Even (uSet v ∩ uSet s).card := by
      rcases hv with h | h <;> rw [h]
      · exact hev U hUK
      · exact parityFlip ss sz (hev U hUK)
    have hsc : scoreReqs reqHitBasic v C ≤ B := hT.resolve_right fun ho => by
      have := cOddOk ho; rw [uAnd, Nat.even_iff.mp hev_v] at this; omega
    refine (holdScore_le_scoreReqs (cFamily b) reqHitBasic U v C ?_).trans hsc
    intro it hit hhold
    have hne : it.1 ≠ .eff := bne_iff_ne.mp (List.all_eq_true.mp hnoeff it hit)
    have hchk := List.all_eq_true.mp hcheck it hit
    have hg : reqGood it.1 = true := by
      rcases it with ⟨r, nd, wt⟩; cases r <;> simp_all [checkReq]
    exact (reqHold_iff_hitBasic hg hne (mem_powerset.mp (hk hUK)) hv (cFamily b)).mp hhold
  · rw [hcard]; exact hlt

private def cert1 : List (Req × ℕ × ℕ) := [(.t3 3 32 73, 1, 2), (.t3 7 1 77, 1, 2), (.t3 11 5 81, 1, 1), (.t3 11 81 89, 1, 1), (.t3 12 6 82, 1, 2), (.t3 31 30 66, 1, 2), (.t3 34 28 104, 1, 1), (.t3 38 46 156, 1, 1), (.t3 38 89 164, 1, 1), (.t3 42 69 134, 1, 1), (.t3 42 93 160, 1, 1), (.t3 46 90 145, 1, 1), (.t3 47 91 139, 1, 2), (.t3 69 141 160, 1, 1), (.t3 101 57 107, 1, 1), (.t3 101 57 157, 1, 1), (.t3 102 32 58, 1, 1), (.t3 123 150 152, 1, 1), (.q4 34 104 114 160, 1, 1), (.q4 108 157 18 128, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl1 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 365375409332725730818571808564097484404471889920 ⊆ K)
    (hcard : (K \ cFamily 365375409332725730818571808564097484404471889920).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 35344587272526901775543911082185167567481944160862306).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 365375409332725730818571808564097484404471889920, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 365375409332725730818571808564097484404471889920 V) : False :=
  pure_lp_exclude 35344587272526901775543911082185167567481944160862306 365375409332725730818571808564097484404471889920 2 cert1 ok1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert2 : List (Req × ℕ × ℕ) := [(.t3 0 34 35, 1, 2), (.t3 2 31 72, 1, 2), (.t3 7 1 77, 1, 2), (.t3 15 9 85, 1, 1), (.t3 15 85 134, 1, 1), (.t3 27 26 62, 1, 2), (.t3 37 88 155, 1, 1), (.t3 37 155 171, 1, 1), (.t3 42 50 131, 1, 1), (.t3 42 93 160, 1, 1), (.t3 50 94 107, 1, 1), (.t3 70 124 164, 1, 2), (.t3 97 53 116, 1, 1), (.t3 97 118 171, 1, 1), (.q4 21 56 110 126, 1, 2), (.q4 116 151 19 166, 1, 1), (.q4 121 171 19 156, 1, 1), (.q4 122 157 25 172, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl2 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 21267668295434360245468048735923601408 ⊆ K)
    (hcard : (K \ cFamily 21267668295434360245468048735923601408).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 29647108776370478801266806964643502401441345658421762).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 21267668295434360245468048735923601408, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 21267668295434360245468048735923601408 V) : False :=
  pure_lp_exclude 29647108776370478801266806964643502401441345658421762 21267668295434360245468048735923601408 2 cert2 ok2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert3 : List (Req × ℕ × ℕ) := [(.t3 7 1 77, 1, 2), (.t3 17 11 87, 1, 1), (.t3 27 21 97, 1, 2), (.t3 32 31 67, 1, 2), (.t3 42 93 168, 1, 2), (.t3 52 151 155, 2, 1), (.t3 62 78 153, 1, 1), (.t3 62 161 165, 1, 1), (.t3 97 53 116, 1, 1), (.t3 97 53 153, 1, 1), (.t3 102 51 141, 1, 1), (.t3 102 58 123, 1, 1), (.t3 166 59 139, 1, 1), (.q4 17 87 143 169, 1, 1), (.q4 124 153 19 139, 1, 1), (.q4 130 159 25 110, 1, 1), (.q4 136 151 34 171, 1, 1), (.q4 137 152 0 172, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl3 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 730751515563738915798344952320132798707715276800 ⊆ K)
    (hcard : (K \ cFamily 730751515563738915798344952320132798707715276800).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 42839433113822171203742645990392843395167239660898306).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 730751515563738915798344952320132798707715276800, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 730751515563738915798344952320132798707715276800 V) : False :=
  pure_lp_exclude 42839433113822171203742645990392843395167239660898306 730751515563738915798344952320132798707715276800 2 cert3 ok3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert4 : List (Req × ℕ × ℕ) := [(.t3 7 1 77, 1, 2), (.t3 12 11 47, 1, 2), (.t3 20 19 55, 1, 2), (.t3 22 21 57, 1, 1), (.t3 32 26 102, 1, 2), (.t3 42 69 134, 1, 1), (.t3 42 86 134, 1, 1), (.t3 67 83 150, 1, 2), (.t3 82 104 127, 1, 1), (.t3 82 114 138, 1, 1), (.t3 90 46 77, 1, 2), (.t3 92 70 148, 2, 1), (.t3 102 89 161, 1, 2), (.q4 22 57 111 127, 1, 1), (.q4 136 151 34 171, 1, 1), (.q4 137 172 5 152, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl4 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 696898287456620371641399813346278233866240 ⊆ K)
    (hcard : (K \ cFamily 696898287456620371641399813346278233866240).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 44803781142019786399865156155947277675078165329348610).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 696898287456620371641399813346278233866240, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 696898287456620371641399813346278233866240 V) : False :=
  pure_lp_exclude 44803781142019786399865156155947277675078165329348610 696898287456620371641399813346278233866240 2 cert4 ok4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert5 : List (Req × ℕ × ℕ) := [(.t3 0 34 35, 1, 2), (.t3 1 30 71, 1, 1), (.t3 1 71 147, 1, 1), (.t3 8 2 78, 1, 1), (.t3 9 3 79, 1, 2), (.t3 22 16 92, 1, 1), (.t3 22 92 100, 1, 1), (.t3 27 21 97, 1, 2), (.t3 32 26 102, 1, 2), (.t3 36 87 154, 1, 1), (.t3 43 35 135, 1, 1), (.t3 44 36 136, 1, 1), (.t3 44 95 162, 1, 1), (.t3 57 49 73, 1, 1), (.t3 62 119 145, 1, 2), (.t3 67 124 150, 1, 2), (.t3 70 83 111, 1, 2), (.q4 8 78 160 169, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl5 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 20282409603690944064910052556800 ⊆ K)
    (hcard : (K \ cFamily 20282409603690944064910052556800).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 44054591826859596904179252784514843385986885003313164).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 20282409603690944064910052556800, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 20282409603690944064910052556800 V) : False :=
  pure_lp_exclude 44054591826859596904179252784514843385986885003313164 20282409603690944064910052556800 2 cert5 ok5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert6 : List (Req × ℕ × ℕ) := [(.t3 5 4 40, 1, 2), (.t3 9 3 79, 1, 2), (.t3 11 10 46, 1, 2), (.t3 16 15 51, 1, 2), (.t3 24 18 94, 1, 2), (.t3 31 30 66, 1, 1), (.t3 44 95 162, 1, 1), (.t3 59 67 162, 1, 2), (.t3 75 59 88, 1, 1), (.t3 79 63 173, 1, 1), (.t3 79 101 124, 1, 1), (.t3 81 135 140, 1, 2), (.t3 86 118 127, 1, 2), (.t3 101 88 140, 1, 1), (.q4 31 66 120 136, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl6 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 1267690815901206526869475688448 ⊆ K)
    (hcard : (K \ cFamily 1267690815901206526869475688448).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 45870690388172684943334251107609349718518613179401496).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 1267690815901206526869475688448, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 1267690815901206526869475688448 V) : False :=
  pure_lp_exclude 45870690388172684943334251107609349718518613179401496 1267690815901206526869475688448 2 cert6 ok6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert7 : List (Req × ℕ × ℕ) := [(.t3 1 30 71, 1, 1), (.t3 2 31 72, 1, 2), (.t3 8 7 43, 1, 1), (.t3 9 3 79, 1, 2), (.t3 21 15 91, 1, 2), (.t3 22 16 92, 1, 1), (.t3 36 63 143, 1, 1), (.t3 37 126 171, 1, 1), (.t3 37 140 144, 1, 1), (.t3 44 36 151, 1, 1), (.t3 44 88 95, 1, 1), (.t3 56 155 159, 1, 2), (.t3 57 65 111, 1, 1), (.t3 78 69 100, 1, 1), (.t3 91 78 150, 1, 1), (.t3 91 132 150, 1, 1), (.q4 1 71 153 162, 1, 1), (.q4 8 43 113 132, 1, 1), (.q4 22 92 148 174, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl7 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 1238091265696674520401707008 ⊆ K)
    (hcard : (K \ cFamily 1238091265696674520401707008).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 7466603486611317928619530678471649462613501566615688).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 1238091265696674520401707008, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 1238091265696674520401707008 V) : False :=
  pure_lp_exclude 7466603486611317928619530678471649462613501566615688 1238091265696674520401707008 2 cert7 ok7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert8 : List (Req × ℕ × ℕ) := [(.t3 5 4 40, 1, 1), (.t3 5 40 144, 1, 1), (.t3 11 10 46, 1, 2), (.t3 16 15 51, 1, 2), (.t3 18 17 53, 1, 2), (.t3 33 32 68, 1, 1), (.t3 75 97 149, 1, 1), (.t3 81 37 103, 1, 1), (.t3 81 37 172, 1, 1), (.t3 86 35 42, 1, 2), (.t3 88 75 162, 1, 1), (.t3 88 101 144, 1, 1), (.t3 103 90 142, 1, 1), (.q4 33 68 122 138, 1, 1), (.q4 117 152 20 167, 1, 1), (.q4 118 167 28 138, 1, 1), (.q4 119 168 29 139, 1, 2), (.q4 123 158 26 173, 1, 1), (.q4 133 162 28 113, 1, 1), (.q4 157 172 26 122, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl8 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 374144419156753682361079231540160716350610223398912 ⊆ K)
    (hcard : (K \ cFamily 374144419156753682361079231540160716350610223398912).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 35672237587185650195505919785980556479739684333978640).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 374144419156753682361079231540160716350610223398912, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 374144419156753682361079231540160716350610223398912 V) : False :=
  pure_lp_exclude 35672237587185650195505919785980556479739684333978640 374144419156753682361079231540160716350610223398912 2 cert8 ok8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert10 : List (Req × ℕ × ℕ) := [(.t3 4 33 74, 1, 1), (.t3 12 11 47, 1, 1), (.t3 15 9 85, 1, 1), (.t3 19 18 54, 1, 1), (.t3 20 14 90, 1, 1), (.t3 22 16 92, 1, 1), (.t3 27 21 97, 1, 1), (.t3 39 90 157, 1, 1), (.t3 55 47 127, 1, 1), (.t3 62 71 78, 1, 1), (.t3 82 114 173, 1, 1), (.t3 89 76 134, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl10 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 311903156683369442418098176 ⊆ K)
    (hcard : (K \ cFamily 311903156683369442418098176).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 22912320834843553963590659913996925381145388416059904).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 311903156683369442418098176, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 311903156683369442418098176 V) : False :=
  pure_lp_exclude 22912320834843553963590659913996925381145388416059904 311903156683369442418098176 1 cert10 ok10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert11 : List (Req × ℕ × ℕ) := [(.t3 0 34 35, 1, 2), (.t3 16 15 51, 1, 2), (.t3 19 18 54, 1, 2), (.t3 29 28 64, 1, 1), (.t3 29 64 160, 1, 1), (.t3 31 30 66, 1, 2), (.t3 32 26 102, 1, 2), (.t3 67 76 124, 1, 2), (.t3 70 54 61, 1, 2), (.t3 86 42 127, 1, 1), (.t3 86 99 107, 1, 1), (.t3 89 130 163, 1, 2), (.t3 99 120 131, 1, 1), (.t3 101 107 133, 1, 2), (.q4 33 103 150 159, 1, 2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl11 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 21867321024579923718048086753280 ⊆ K)
    (hcard : (K \ cFamily 21867321024579923718048086753280).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 35636935418278908031175588015397974745461986727067648).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 21867321024579923718048086753280, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 21867321024579923718048086753280 V) : False :=
  pure_lp_exclude 35636935418278908031175588015397974745461986727067648 21867321024579923718048086753280 2 cert11 ok11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

private def cert12 : List (Req × ℕ × ℕ) := [(.t3 0 29 70, 1, 2), (.t3 1 30 71, 1, 2), (.t3 24 18 94, 1, 2), (.t3 25 19 95, 1, 2), (.t3 27 21 97, 1, 1), (.t3 33 32 68, 1, 2), (.t3 35 62 86, 1, 1), (.t3 35 127 153, 1, 1), (.t3 36 80 128, 1, 2), (.t3 59 103 158, 1, 2), (.t3 60 76 143, 1, 2), (.t3 62 78 145, 1, 1), (.t3 103 81 124, 1, 2), (.t3 131 59 111, 1, 1), (.q4 27 97 144 153, 1, 1), (.q4 130 145 28 165, 1, 1), (.q4 140 160 29 125, 1, 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem excl12 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily 10889035746540633231796344355216326393856 ⊆ K)
    (hcard : (K \ cFamily 10889035746540633231796344355216326393856).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 35908115420880079263667293582882296982800850370691072).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 10889035746540633231796344355216326393856, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 10889035746540633231796344355216326393856 V) : False :=
  pure_lp_exclude 35908115420880079263667293582882296982800850370691072 10889035746540633231796344355216326393856 2 cert12 ok12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hfix hcard hev ht hq hform

-- Support k = 9 (baseS): depth-1 split on triple (89, 108, 148) with 5 LP leaves.
private def remLHS (v : ℕ) : List (Req × ℕ × ℕ) → ℕ
  | [] => 0
  | (r, need, w) :: rest => (need - (if reqHitBasic v r then 1 else 0)) * w + remLHS v rest

private def adjustReqs (v : ℕ) : List (Req × ℕ × ℕ) → List (Req × ℕ × ℕ)
  | [] => []
  | (r, need, w) :: rest => (r, need - (if reqHitBasic v r then 1 else 0), w) :: adjustReqs v rest

private lemma reqLHS_adjust (v : ℕ) (C : List (Req × ℕ × ℕ)) : reqLHS (adjustReqs v C) = remLHS v C := by
  induction C with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨r, nd, wt⟩; simp [adjustReqs, reqLHS, remLHS, ih]

private lemma holdScore_adjust (F : Fam) (U : Pt) (v : ℕ) (C : List (Req × ℕ × ℕ)) :
    holdScore F U (adjustReqs v C) = holdScore F U C := by
  induction C with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨r, nd, wt⟩; simp [adjustReqs, holdScore, ih]

private def cert9_0 : List (Req × ℕ × ℕ) := [(.t3 1 30 71, 1, 2), (.t3 12 6 82, 1, 2), (.t3 19 18 54, 1, 1), (.t3 32 31 67, 1, 2), (.t3 36 63 128, 1, 2), (.t3 47 150 154, 1, 1), (.t3 47 154 165, 1, 1), (.t3 82 127 136, 1, 2), (.t3 89 130 134, 1, 1), (.t3 102 89 141, 1, 1), (.t3 102 134 158, 1, 1), (.t3 165 58 91, 1, 1), (.q4 15 85 141 167, 1, 2), (.q4 19 54 108 124, 1, 1), (.q4 110 145 13 160, 1, 1), (.q4 116 151 19 166, 1, 1)]
private def cert9_1 : List (Req × ℕ × ℕ) := [(.t3 1 30 71, 1, 2), (.t3 12 6 82, 1, 2), (.t3 19 18 54, 1, 2), (.t3 32 31 67, 1, 2), (.t3 36 44 174, 1, 2), (.t3 47 55 150, 1, 2), (.t3 82 114 138, 1, 2), (.t3 102 58 158, 1, 2), (.t3 165 47 58, 1, 1), (.q4 15 85 141 167, 1, 2), (.q4 110 145 13 160, 1, 1), (.q4 116 151 19 166, 1, 1)]
private def cert9_2 : List (Req × ℕ × ℕ) := [(.t3 1 30 71, 1, 2), (.t3 12 6 82, 1, 2), (.t3 19 18 54, 1, 2), (.t3 32 31 67, 1, 1), (.t3 32 67 163, 1, 1), (.t3 36 143 174, 1, 2), (.t3 47 154 173, 1, 2), (.t3 82 104 156, 1, 2), (.t3 89 102 110, 1, 1), (.t3 89 110 163, 1, 1), (.t3 102 108 134, 1, 1), (.q4 15 85 141 167, 1, 2), (.q4 116 166 14 151, 1, 2)]
private def cert9_3 : List (Req × ℕ × ℕ) := [(.t3 1 30 71, 1, 2), (.t3 12 6 82, 1, 2), (.t3 19 18 54, 1, 2), (.t3 32 31 67, 1, 1), (.t3 32 67 134, 1, 1), (.t3 36 44 125, 1, 2), (.t3 47 98 136, 1, 2), (.t3 82 66 114, 1, 2), (.t3 89 102 145, 1, 1), (.t3 89 134 145, 1, 1), (.t3 102 112 158, 1, 1), (.q4 15 85 141 167, 1, 2), (.q4 116 166 14 151, 1, 2)]
private def cert9_4 : List (Req × ℕ × ℕ) := [(.t3 1 30 71, 1, 2), (.t3 12 6 82, 1, 2), (.t3 19 18 54, 1, 1), (.t3 32 31 67, 1, 1), (.t3 32 45 67, 1, 1), (.t3 36 125 128, 1, 2), (.t3 47 146 165, 1, 1), (.t3 47 154 173, 1, 1), (.t3 82 38 66, 1, 1), (.t3 82 95 173, 1, 1), (.t3 89 38 102, 1, 1), (.t3 102 58 89, 1, 1), (.t3 165 74 91, 1, 1), (.q4 15 85 141 167, 1, 2), (.q4 19 54 108 124, 1, 1), (.q4 110 145 13 160, 1, 1), (.q4 116 166 14 151, 1, 1)]
private def k9Branches : List (ℕ × List (Req × ℕ × ℕ)) := [
  (2, cert9_0),
  (2, cert9_1),
  (2, cert9_2),
  (2, cert9_3),
  (2, cert9_4)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem k9_split_check : cClass 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 (fun v =>
    !reqHitBasic v (.t3 89 108 148) ||
    k9Branches.any (fun p => decide (10 * p.1 < remLHS v p.2)) || cOdd 40 (v &&& 38893435900344661700296186410259609322176873792547392)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem k9_br0_score : cClass 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 (fun v =>
    decide (scoreReqs reqHitBasic v cert9_0 ≤ 2) || cOdd 40 (v &&& 38893435900344661700296186410259609322176873792547392)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem k9_br1_score : cClass 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 (fun v =>
    decide (scoreReqs reqHitBasic v cert9_1 ≤ 2) || cOdd 40 (v &&& 38893435900344661700296186410259609322176873792547392)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem k9_br2_score : cClass 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 (fun v =>
    decide (scoreReqs reqHitBasic v cert9_2 ≤ 2) || cOdd 40 (v &&& 38893435900344661700296186410259609322176873792547392)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem k9_br3_score : cClass 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 (fun v =>
    decide (scoreReqs reqHitBasic v cert9_3 ≤ 2) || cOdd 40 (v &&& 38893435900344661700296186410259609322176873792547392)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem k9_br4_score : cClass 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 (fun v =>
    decide (scoreReqs reqHitBasic v cert9_4 ≤ 2) || cOdd 40 (v &&& 38893435900344661700296186410259609322176873792547392)) = true := by decide +kernel

private theorem k9_br_reqs : k9Branches.all (fun p => p.2.all (fun it => it.1 != .eff && checkReq 332309534559332323038837024179093504 it)) = true := by decide +kernel
private theorem k9_split_req : checkReq 332309534559332323038837024179093504 (.t3 89 108 148, 1, 1) = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem excl9 {K : Fam} (hk : K ⊆ uD.powerset) (_hfix : cFamily 332309534559332323038837024179093504 ⊆ K)
    (hcard : (K \ cFamily 332309534559332323038837024179093504).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet 38893435900344661700296186410259609322176873792547392).card)
    (ht : cTest K) (hq : cQ4 K) (hform : ∀ U ∈ K \ cFamily 332309534559332323038837024179093504, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed 332309534559332323038837024179093504 V) : False := by
  obtain ⟨_, hS, _, _⟩ := cValid maskEq oldCard ok9
  obtain ⟨ss, sz⟩ := mem_powersetCard.mp hS
  have hsup := supply_req ht hq k9_split_req (by intro h; cases h)
  dsimp only at hsup
  obtain ⟨U0, hU0f⟩ := card_pos.mp (by omega : 0 < ((K \ cFamily 332309534559332323038837024179093504).filter fun U => reqHold (cFamily 332309534559332323038837024179093504) U (.t3 89 108 148)).card)
  obtain ⟨hU0G, hU0hold⟩ := mem_filter.mp hU0f
  have hU0K := (mem_sdiff.mp hU0G).1
  obtain ⟨v0, hv0, hT0⟩ := represent k9_split_check ss sz (hev U0 hU0K) (hform U0 hU0G)
  have hev0 : Even (uSet v0 ∩ uSet 38893435900344661700296186410259609322176873792547392).card := by
    rcases hv0 with h | h <;> rw [h]; exact hev U0 hU0K; exact parityFlip ss sz (hev U0 hU0K)
  have hhit0 : reqHitBasic v0 (.t3 89 108 148) = true :=
    (reqHold_iff_hitBasic (by decide) (by simp) (mem_powerset.mp (hk hU0K)) hv0 (cFamily 332309534559332323038837024179093504)).mp hU0hold
  have hodd0 : cOdd 40 (v0 &&& 38893435900344661700296186410259609322176873792547392) = false := by
    apply Bool.eq_false_iff.mpr; intro ho
    have := cOddOk ho; rw [uAnd, Nat.even_iff.mp hev0] at this; omega
  simp only [hodd0, hhit0, Bool.not_true, Bool.false_or, Bool.or_false, List.any_eq_true, decide_eq_true_eq] at hT0
  obtain ⟨⟨B, C⟩, hmem, hlt⟩ := hT0
  have hBr := List.all_eq_true.mp k9_br_reqs (B, C) hmem
  have hClassC : cClass 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 (fun v => decide (scoreReqs reqHitBasic v C ≤ B) || cOdd 40 (v &&& 38893435900344661700296186410259609322176873792547392)) = true := by
    simp only [k9Branches, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact k9_br0_score
    · exact k9_br1_score
    · exact k9_br2_score
    · exact k9_br3_score
    · exact k9_br4_score
  let G' := (K \ cFamily 332309534559332323038837024179093504).erase U0
  have hG'card : G'.card = 10 := by rw [card_erase_of_mem hU0G, hcard]
  apply lp_kill (cFamily 332309534559332323038837024179093504) G' (adjustReqs v0 C) B
  · intro it hit
    have : ∃ orig ∈ C, it = (orig.1, orig.2.1 - (if reqHitBasic v0 orig.1 then 1 else 0), orig.2.2) := by
      clear hBr hClassC hlt hmem
      induction C with
      | nil => simp [adjustReqs] at hit
      | cons x xs ih =>
        rcases x with ⟨r, nd, wt⟩; simp only [adjustReqs, List.mem_cons] at hit
        rcases hit with rfl | hit
        · exact ⟨(r, nd, wt), List.mem_cons_self .., rfl⟩
        · obtain ⟨o, ho, eq⟩ := ih hit; exact ⟨o, List.mem_cons_of_mem _ ho, eq⟩
    obtain ⟨⟨r, nd, wt⟩, horig, rfl⟩ := this
    have h1 := List.all_eq_true.mp hBr (r, nd, wt) horig
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have hsup_r := supply_req ht hq h1.2 (fun e => (h1.1 e).elim)
    dsimp only at hsup_r
    have hsub : (K \ cFamily 332309534559332323038837024179093504).filter (fun U => reqHold (cFamily 332309534559332323038837024179093504) U r) ⊆
        (if reqHold (cFamily 332309534559332323038837024179093504) U0 r then {U0} else ∅) ∪ (G'.filter fun U => reqHold (cFamily 332309534559332323038837024179093504) U r) := by
      intro U hU; obtain ⟨hUG, hUr⟩ := mem_filter.mp hU
      by_cases hUU0 : U = U0
      · subst hUU0; exact mem_union_left _ (by simp [hUr])
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hUU0, hUG⟩, hUr⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hg : reqGood r = true := by cases r <;> simp_all [checkReq]
    have hiff := reqHold_iff_hitBasic hg h1.1 (mem_powerset.mp (hk hU0K)) hv0 (cFamily 332309534559332323038837024179093504)
    by_cases h0r : reqHold (cFamily 332309534559332323038837024179093504) U0 r
    · simp only [h0r, ite_true, card_singleton] at hc
      simp only [hiff.mp h0r, ite_true]; omega
    · simp only [h0r, ite_false, card_empty, zero_add] at hc
      have hf : reqHitBasic v0 r = false := Bool.eq_false_iff.mpr fun ht0 => h0r (hiff.mpr ht0)
      simp only [hf, Bool.false_eq_true, ite_false, Nat.sub_zero]; omega
  · intro U hU
    rw [holdScore_adjust]
    have hUG := (mem_erase.mp hU).2
    have hUK := (mem_sdiff.mp hUG).1
    obtain ⟨v, hv, hT⟩ := represent hClassC ss sz (hev U hUK) (hform U hUG)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hT
    have hev_v : Even (uSet v ∩ uSet 38893435900344661700296186410259609322176873792547392).card := by
      rcases hv with h | h <;> rw [h]; exact hev U hUK; exact parityFlip ss sz (hev U hUK)
    have hsc : scoreReqs reqHitBasic v C ≤ B := hT.resolve_right fun ho => by
      have := cOddOk ho; rw [uAnd, Nat.even_iff.mp hev_v] at this; omega
    refine (holdScore_le_scoreReqs (cFamily 332309534559332323038837024179093504) reqHitBasic U v C ?_).trans hsc
    intro it hit hhold
    have h1 := List.all_eq_true.mp hBr it hit
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have hg : reqGood it.1 = true := by rcases it with ⟨r, nd, wt⟩; cases r <;> simp_all [checkReq]
    exact (reqHold_iff_hitBasic hg h1.1 (mem_powerset.mp (hk hUK)) hv (cFamily 332309534559332323038837024179093504)).mp hhold
  · rw [hG'card, reqLHS_adjust]; exact hlt

-- Support k = 0 (S0): prove every extra cut is ineffective using zone0, 7 parent unions, and 12 noFour witnesses.
private def mkDictAux : ℕ → List ℕ → Dict × List ℕ
  | 0, xs => (.nil, xs)
  | n + 1, xs =>
    let leftN := n / 2
    let (l, rest) := mkDictAux leftN xs
    match rest with
    | [] => (l, [])
    | u :: rs =>
      let (r, rem) := mkDictAux (n - leftN) rs
      (.node u 0 l r, rem)
private def dict0 : Dict := (mkDictAux basis0.length basis0).1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem dict0_eq : dict0.toList = basis0 := by decide +kernel

private def extra7Ops : List (List ℕ) := [[3, 10], [3, 10, 24], [10, 17, 24, 31], [3, 10, 31], [3, 10, 24, 31], [12, 33], [12, 19, 33]]
private def extra7Masks : List ℕ := [1502470799119482831620713655734798736640551789071896, 1525946171956873771513375758349753199347185852943896, 3782642775168243958980934357854773534929877561969668, 4507318522392635423813223037090871496109374981606940, 4530793895230026363705885139705825958816009045478940, 12042780650755645575848543061670183276560379780804624, 15036669609323412200278611699272163170831396761251856]

private theorem extra7_piece_eq : extra7Ops.map (piece oddRows0) = extra7Masks := by decide +kernel

private theorem extra7_zero (u : ℕ) (hu : u ∈ extra7Masks) : zeroSum oddRows0 u := by
  rw [← extra7_piece_eq] at hu
  obtain ⟨ops, _, rfl⟩ := List.mem_map.mp hu
  exact pieceZero oddRows0 ops

private def viols0 : List (ℕ × ℕ × ℕ × ℕ × Array ℕ) := [
  (73786976844594020352, 17, 60, 173, #[2, 2, 28, 1, 7, 1, 1, 1, 28, 1, 1, 1, 1, 1, 1, 356]),
  (295147907378376081408, 19, 62, 140, #[3, 3, 39, 1, 13, 1, 1, 1, 39, 1, 1, 1, 1, 1, 1, 534]),
  (154761394376604012943245312, 29, 86, 143, #[2, 2, 28, 1, 7, 1, 1, 1, 28, 1, 1, 1, 1, 1, 1, 356]),
  (81129793176001058299801948389376, 1, 108, 156, #[2, 2, 7, 1, 7, 1, 1, 1, 14, 1, 1, 1, 1, 1, 1, 348]),
  (340282366920938482352840538910349066240, 23, 130, 143, #[2, 2, 7, 1, 7, 1, 1, 1, 28, 1, 1, 1, 1, 1, 1, 350]),
  (340282367000166644867104876503893016576, 12, 95, 108, #[4, 4, 52, 1, 13, 1, 1, 1, 26, 1, 1, 1, 1, 1, 1, 704]),
  (1393796574908163946345982392042721617379328, 23, 113, 140, #[6, 6, 21, 1, 28, 1, 1, 1, 84, 1, 1, 1, 1, 1, 1, 1056]),
  (1393796574908163946345982392605671570800640, 16, 43, 105, #[2, 2, 28, 1, 7, 1, 1, 1, 14, 1, 1, 1, 1, 1, 1, 354]),
  (46768052394588893382517914646921056629539597189120, 13, 138, 165, #[6, 6, 21, 1, 28, 1, 1, 1, 84, 1, 1, 1, 1, 1, 1, 1056]),
  (187072209578355573530071658587684226518158388756480, 15, 105, 167, #[4, 4, 13, 1, 13, 1, 1, 1, 52, 1, 1, 1, 1, 1, 1, 696]),
  (11972621413014756705924586149611790497021949147873280, 21, 111, 173, #[6, 6, 28, 1, 21, 1, 1, 1, 84, 1, 1, 1, 1, 1, 1, 1056]),
  (11972621413014756705924586149611790497162686636228608, 14, 41, 138, #[2, 2, 28, 1, 7, 1, 1, 1, 14, 1, 1, 1, 1, 1, 1, 354])
]

private def violMasks0 : List ℕ := viols0.map Prod.fst

private def patIdx (m0 m1 m2 m3 x : ℕ) : ℕ :=
  (if m0.testBit x then 1 else 0) + (if m1.testBit x then 2 else 0) +
  (if m2.testBit x then 4 else 0) + (if m3.testBit x then 8 else 0)

private def checkViol (item : ℕ × ℕ × ℕ × ℕ × Array ℕ) : Bool :=
  let (vm, r1, r2, r3, wts) := item
  decide (r1 < 175) && decide (r2 < 175) && decide (r3 < 175) &&
  (r1 != r2) && (r1 != r3) && (r2 != r3) &&
  cKeep oddRows0 r1 && cKeep oddRows0 r2 && cKeep oddRows0 r3 &&
  decide (wts.size == 16) && ((List.range 16).all fun p => decide (0 < wts[p]!)) &&
  let pts := (List.range 175).filter uOK
  let m0 := uM r1; let m1 := uM r2; let m2 := uM r3
  let tot := pts.foldl (fun acc x => acc + wts[patIdx m0 m1 m2 vm x]!) 0
  let s0 := pts.foldl (fun acc x => acc + if m0.testBit x then wts[patIdx m0 m1 m2 vm x]! else 0) 0
  let s1 := pts.foldl (fun acc x => acc + if m1.testBit x then wts[patIdx m0 m1 m2 vm x]! else 0) 0
  let s2 := pts.foldl (fun acc x => acc + if m2.testBit x then wts[patIdx m0 m1 m2 vm x]! else 0) 0
  let s3 := pts.foldl (fun acc x => acc + if vm.testBit x then wts[patIdx m0 m1 m2 vm x]! else 0) 0
  (2 * s0 == tot) && (2 * s1 == tot) && (2 * s2 == tot) && (2 * s3 == tot)

set_option maxHeartbeats 15000000 in
private theorem viols0_ok : viols0.all checkViol = true := by decide +kernel

private lemma foldl_pts_eq (f : ℕ → ℕ) :
    (((List.range 175).filter uOK).foldl (fun acc x => acc + f x) 0 : ℕ) = ∑ x ∈ uD, f x := by
  have hfold : ∀ (L : List ℕ) (a : ℕ), L.foldl (fun acc x => acc + f x) a = a + (L.map f).sum := by
    intro L; induction L with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfold, zero_add]
  have hnd : ((List.range 175).filter uOK).Nodup := List.nodup_range.filter _
  have hset : ((List.range 175).filter uOK).toFinset = uD := by
    ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => uOKD.mpr ⟨by omega, h2⟩, fun hx => ⟨mem_range.mp (sdiff_subset (show x ∈ range 175 \ {105,109,115,129} from hx)), (uOKD.mp hx).2⟩⟩
  rw [← hset, List.sum_toFinset _ hnd]

private lemma uRow_inj_local {i j : ℕ} (hi : i < 175) (hj : j < 175) (h : uRow i = uRow j) : i = j := by
  have hinj : Set.InjOn uRow ↑(range 175) := by
    apply card_image_iff.mp; rw [card_range]; exact oldCard
  exact hinj (mem_range.mpr hi) (mem_range.mpr hj) h

private lemma viol_contradicts_noFour {K : Fam} (hno : cNo K) (hfix : cFamily oddRows0 ⊆ K)
    {U : Pt} (hUG : U ∈ K \ cFamily oddRows0) (hUsub : U ⊆ uD)
    {vm : ℕ} (hvm : vm ∈ violMasks0) (heq : uSet vm = U ∨ uSet vm = uD \ U) : False := by
  obtain ⟨⟨v0, r1, r2, r3, wts⟩, hmem, hfst⟩ := List.mem_map.mp hvm
  dsimp only at hfst; rw [← hfst] at heq
  have hchk := List.all_eq_true.mp viols0_ok (v0, r1, r2, r3, wts) hmem
  simp only [checkViol, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hchk
  rcases hchk with ⟨hleft, hright⟩
  rcases hleft with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, h12⟩, h13⟩, h23⟩, hk1⟩, hk2⟩, hk3⟩, hsz⟩, hpos⟩
  rcases hright with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩
  have hU1 : uRow r1 ∈ cFamily oddRows0 := oldMem hr1 hk1
  have hU2 : uRow r2 ∈ cFamily oddRows0 := oldMem hr2 hk2
  have hU3 : uRow r3 ∈ cFamily oddRows0 := oldMem hr3 hk3
  have hUK := (mem_sdiff.mp hUG).1
  have hUnf := (mem_sdiff.mp hUG).2
  let W : Fam := {uRow r1, uRow r2, uRow r3, U}
  have hWsub : W ⊆ K := by
    intro X hX; simp only [W, mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hfix hU1
    · exact hfix hU2
    · exact hfix hU3
    · exact hUK
  have hWcard : W.card = 4 := by
    have n12 : uRow r1 ≠ uRow r2 := fun e => h12 (uRow_inj_local hr1 hr2 e)
    have n13 : uRow r1 ≠ uRow r3 := fun e => h13 (uRow_inj_local hr1 hr3 e)
    have n23 : uRow r2 ≠ uRow r3 := fun e => h23 (uRow_inj_local hr2 hr3 e)
    have n1U : uRow r1 ≠ U := fun e => hUnf (e ▸ hU1)
    have n2U : uRow r2 ≠ U := fun e => hUnf (e ▸ hU2)
    have n3U : uRow r3 ≠ U := fun e => hUnf (e ▸ hU3)
    simp [W, n12, n13, n23, n1U, n2U, n3U]
  let mf : ℕ → ℕ := fun x => wts[patIdx (uM r1) (uM r2) (uM r3) v0 x]!
  let m : ℕ → ℝ := fun x => (mf x : ℝ)
  have hmpos : ∀ x ∈ uD, 0 < m x := by
    intro x _
    have hp16 : patIdx (uM r1) (uM r2) (uM r3) v0 x < 16 := by
      unfold patIdx; split_ifs <;> omega
    have := List.all_eq_true.mp hpos _ (List.mem_range.mpr hp16)
    simp only [decide_eq_true_eq] at this
    exact Nat.cast_pos.mpr this
  have hbalNat (mask : ℕ) (hsub : uSet mask ⊆ uD)
      (heqN : 2 * (((List.range 175).filter uOK).foldl (fun acc x => acc + if mask.testBit x then mf x else 0) 0) =
              ((List.range 175).filter uOK).foldl (fun acc x => acc + mf x) 0) :
      2 * (∑ x ∈ uSet mask, m x) = ∑ x ∈ uD, m x := by
    rw [foldl_pts_eq, foldl_pts_eq] at heqN
    have hfilt : uD.filter (fun x => mask.testBit x = true) = uSet mask := by
      ext x; simp only [mem_filter, uSetMem]
      exact ⟨fun h => ⟨(uOKD.mp h.1).1, h.2⟩, fun h => ⟨hsub (uSetMem.mpr h), h.2⟩⟩
    have hsum : ∑ x ∈ uD, (if mask.testBit x = true then mf x else 0) = ∑ x ∈ uSet mask, mf x := by
      rw [← sum_filter, hfilt]
    rw [hsum] at heqN
    have hR : ((2 * ∑ x ∈ uSet mask, mf x : ℕ) : ℝ) = ((∑ x ∈ uD, mf x : ℕ) : ℝ) := congrArg Nat.cast heqN
    push_cast at hR
    exact hR
  apply hno
  refine ⟨W, mem_powerset.mpr hWsub, hWcard, m, hmpos, ?_⟩
  intro X hX; simp only [W, mem_insert, mem_singleton] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact hbalNat (uM r1) (uSub sites r1 hr1) hb0
  · exact hbalNat (uM r2) (uSub sites r2 hr2) hb1
  · exact hbalNat (uM r3) (uSub sites r3 hr3) hb2
  · have hv0Sub : uSet v0 ⊆ uD := by
      rcases heq with h | h <;> rw [h]; exact hUsub; exact sdiff_subset
    have hv0Bal := hbalNat v0 hv0Sub hb3
    rcases heq with h | h
    · rwa [← h]
    · rw [h] at hv0Bal
      have hsd := sum_sdiff hUsub (f := m)
      linarith only [hv0Bal, hsd]

private def cert0 : List (Req × ℕ × ℕ) := [(.t3 2 31 72, 1, 1), (.t3 4 3 39, 1, 3), (.t3 6 0 76, 1, 3), (.t3 8 7 43, 1, 1), (.t3 22 21 57, 1, 2), (.t3 23 17 93, 1, 2), (.t3 23 93 101, 1, 1), (.t3 37 88 140, 1, 1), (.t3 39 111 128, 1, 1), (.t3 39 131 142, 1, 1), (.t3 39 146 157, 1, 1), (.t3 41 92 130, 1, 1), (.t3 41 133 159, 1, 1), (.t3 41 144 148, 1, 1), (.t3 58 74 161, 1, 2), (.t3 74 58 148, 1, 1), (.t3 74 119 130, 1, 1), (.t3 74 165 168, 1, 1), (.t3 78 69 169, 1, 1), (.t3 92 41 70, 1, 2), (.q4 2 72 154 163, 1, 2), (.q4 8 43 113 132, 1, 2), (.q4 22 57 111 127, 1, 1), (.eff, 1, 1)]
private theorem cert0_reqs : cert0.all (checkReq oddRows0) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem cert0_class : cClass support0 oddRows0 (fun v =>
    decide (scoreReqs (reqHitZero clear0 dict0 extra7Masks) v cert0 ≤ 3) ||
    violMasks0.contains v || cOdd 40 (v &&& support0)) = true := by decide +kernel

private theorem s0_no_eff {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily oddRows0 ⊆ K)
    (hcard : (K \ cFamily oddRows0).card = 11) (hev : ∀ U ∈ K, Even (U ∩ uSet support0).card)
    (ht : cTest K) (hq : cQ4 K) (hno : cNo K)
    (hform : ∀ U ∈ K \ cFamily oddRows0, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed oddRows0 V) :
    ∀ U ∈ K \ cFamily oddRows0, ¬ acts (cFamily oddRows0) U := by
  intro U0 hU0 hact
  obtain ⟨_, hS, _, _⟩ := cValid maskEq oldCard ok0
  obtain ⟨ss, sz⟩ := mem_powersetCard.mp hS
  have heff1 : 1 ≤ ((K \ cFamily oddRows0).filter (acts (cFamily oddRows0))).card :=
    card_pos.mpr ⟨U0, mem_filter.mpr ⟨hU0, hact⟩⟩
  apply lp_kill (cFamily oddRows0) (K \ cFamily oddRows0) cert0 3
  · intro it hit
    exact supply_req ht hq (List.all_eq_true.mp cert0_reqs it hit) (fun _ => heff1)
  · intro U hU
    have hUK := (mem_sdiff.mp hU).1
    obtain ⟨v, hv, hT⟩ := represent cert0_class ss sz (hev U hUK) (hform U hU)
    have hev_v : Even (uSet v ∩ uSet support0).card := by
      rcases hv with h | h <;> rw [h]; exact hev U hUK; exact parityFlip ss sz (hev U hUK)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hT
    have hnotodd : cOdd 40 (v &&& support0) ≠ true := fun ho => by
      have := cOddOk ho; rw [uAnd, Nat.even_iff.mp hev_v] at this; omega
    have hnotviol : violMasks0.contains v ≠ true := fun hvm =>
      viol_contradicts_noFour hno hfix hU (mem_powerset.mp (hk hUK)) (List.contains_iff_mem.mp hvm) hv
    have hsc : scoreReqs (reqHitZero clear0 dict0 extra7Masks) v cert0 ≤ 3 := by
      rcases hT with (h1 | h2) | h3
      · exact h1
      · exact (hnotviol h2).elim
      · exact (hnotodd h3).elim
    refine (holdScore_le_scoreReqs (cFamily oddRows0) (reqHitZero clear0 dict0 extra7Masks) U v cert0 ?_).trans hsc
    intro it hit hhold
    have hchk := List.all_eq_true.mp cert0_reqs it hit
    have hg : reqGood it.1 = true := by rcases it with ⟨r, nd, wt⟩; cases r <;> simp_all [checkReq, reqGood]
    exact reqHold_imp_hitZero zone0 dict0_eq extra7_zero hg (mem_powerset.mp (hk hUK)) hv hhold
  · rw [hcard]; decide +kernel

-- Section 3: Exact rank 168 for fixed(S0) via a 168x168 mod-2 invertible submatrix.
private def fixed0Rows : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174]
private def keepCols : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 170, 172, 173]
private def a2Rows : Array ℕ := #[
  0x80010014004000000201000900002020000000043, 0x100020028008000200402001200004040000000086, 0x4004001000040080400200000808080000010c, 0x200080080020000a01008004000010101000000218, 0x100100000000402010008000020202000000430, 0x400200200040001804020010000040404000000860,
  0x8004004000800020080400200000808080000010c0, 0x800800100005010080040000101010000002180, 0x100101020000a020100080000202020000004300, 0x2002020400014040200100000404040000008600, 0x4004040800008080400200000808080000010c00, 0x8008081000030100800400001010100000021800,
  0x10010102000040001000800402020200000043000, 0x200202040000a0002001000804040400000086000, 0x4004040800014000400200100808080000010c000, 0x80080800000280008004002010101000000218000, 0x100101000000500210008004020202000000430000, 0x202000000a00420010008040404000000860000,
  0x2004040000014008400200100808080000010c0000, 0x808000002800080040020101010000002180000, 0x401010000005001100080040202020000004300000, 0x80202000000a002000100080404040000808600000, 0x4040000014004000200100808080001010c00000, 0x8080010028008000400201010100002021800000,
  0x10100020010010000800402020200004043000000, 0x20200040060000001000804040400008086000000, 0x4040008008002000200100808080001010c000000, 0x80800100140040004002010101000020218000000, 0x101000200280080008004020202000040430000000, 0x2000400500100010008040004000080860000001,
  0x204000800a002000200100800080001010c0000002, 0x8001001400400040020100010000202180000004, 0x410002002800800080040200020000404300000008, 0x820004005001000100080400040000808600000010, 0x4000800a002000000100800480001010400000021, 0x40000000080,
  0x80000000100, 0x100000000200, 0x200000000400, 0x400000000800, 0x800000001000, 0x1000000002000,
  0x2000000004000, 0x4000000008000, 0x8000000010000, 0x10000000020000, 0x20000000040000, 0x40000000080000,
  0x80000000100000, 0x100000000200000, 0x200000000400000, 0x800000001000000, 0x1000000002000000, 0x2000000004000000,
  0x4000000008000000, 0x8000000010000000, 0x10000000020000000, 0x20000000040000000, 0x40000000080000000, 0x80000000100000000,
  0x100000000200000000, 0x200000000400000000, 0x800000001, 0x1000000002, 0x4000000008, 0x10000000020,
  0x800000000000000002, 0x1000000000000000004, 0x2000000000000000008, 0x8000000000000000020, 0x10000000000000000040, 0x20000000000000000080,
  0x80000000000000000200, 0x100000000000000000400, 0x200000000000000000800, 0x400000000000000001000, 0x800000000000000002000, 0x1000000000000000004000,
  0x2000000000000000008000, 0x4000000000000000010000, 0x8000000000000000020000, 0x10000000000000000040000, 0x20000000000000000080000, 0x40000000000000000100000,
  0x80000000000000000200000, 0x200000000000000000800000, 0x400000000000000001000000, 0x800000000000000002000000, 0x1000000000000000004000000, 0x2000000000000000008000000,
  0x4000000000000000010000000, 0x8000000000000000020000000, 0x10000000000000000040000000, 0x20000000000000000080000000, 0x40000000000000000100000000, 0x80000000000000000200000000,
  0x100000000000000000400000000, 0x400000000000000001, 0x80010004000000000200000000002000000000000, 0x100020008000000000400000000004000000000000, 0x40000000000000800000000008000000000000, 0x200080000000000201000000000010000000000000,
  0x100000000000402000000000020000000000000, 0x400200000000000804000000000040000000000000, 0x800400000000000008000000000080000000000000, 0x800000000001010000000000100000000000000, 0x1000010000002020000000000200000000000000, 0x2000020000004040000000000400000000000000,
  0x4000040000008080000000000800000000000000, 0x8000080000010100000000001000000000000000, 0x10000100000000000000000402000000000000000, 0x20000200000020000000000804000000000000000, 0x40000400000040000000001008000000000000000, 0x80000800000080000000002010000000000000000,
  0x100001000000100000000004020000000000000000, 0x2000000200000000008040000000000000000, 0x200004000000400000000010080000000000000000, 0x8000000800000000020100000000000000000, 0x400010000001000000000040200000000000000000, 0x800020000002000000000080000000000800000000,
  0x40000004000000000100000000001000000000, 0x80010008000000000200000000002000000000, 0x100020010000000000400000000004000000000, 0x200040020000000000800000000008000000000, 0x400080000000000001000000000010000000000, 0x800100040000000002000000000020000000000,
  0x1000200080000000004000000000040000000000, 0x2000400100000000008000000000080000000000, 0x4000800200000000010000000000100000000000, 0x8001000400000000020000000000200000000000, 0x10002000800000000040000000000400000000000, 0x20004001000000000080000000000800000000000,
  0x40008002000000000100000000001000000000000, 0x10004000000001000100000000000000000, 0x20008000200002000200000000000000000, 0x40010000400004000000000000800000000, 0x80020000800008000000000001000000000, 0x100000000000010000000000002000000000,
  0x200040001000020000000000004000000000, 0x400080002000040000000000008000000000, 0x800100004000080000000000010000000000, 0x1000200008000100000000000020000000000, 0x2000400010000200000000000040000000000, 0x4000800000000400000000000080000000000,
  0x8001000020000800000000000100000000000, 0x10002000040001000000000000200000000000, 0x20004000080002000000000000400000000000, 0x40008000100004000000000000800000000000, 0x80000000200008000000000001000000000000, 0x100000000400210000000000002000000000000,
  0x200000000800420000000000004000000000000, 0x400000001000840000000000008000000000000, 0x800000002000080000000000010000000000000, 0x1000000004001100000000000020000000000000, 0x2000000008002000000000400040000000000000, 0x4000000010004000000000800080000000000000,
  0x8000000020008000000001000100000000000000, 0x10000000000010000000002000200000000000000, 0x20000000040000000000004000400000000000000, 0x40000000080020000000008000800000000000000, 0x80000000100040000000010001000000000000000, 0x100000000200080000000020002000000000000000,
  0x400100000000040004000000000000000, 0x200000000800200000000080008000000000000000, 0x1000400000000100010000000000000000, 0x400000002000800000000200020000000000000000, 0x800000004001000000000400040000000000000000, 0x8002000000000800080000000000000000
]
private def inv2Cols : Array ℕ := #[
  0x9f7523ff458101f6a018806014051006a280220080, 0xe506824c106de35280188000d00510029a00220003, 0x6302a25290e2fa020000806700041004600002008c, 0xa387b3c9d3c276ac8000006250000006ca00000089, 0x46720160068080f000180064000100048000200090, 0xfd6c9335969af68aa018800e14051001e280220028,
  0x7a691695b893528ca018807054051004aa802200c1, 0xadee2c2fee2a96e88018802650051006ca00220089, 0x4aeabac58cf2bfa0801880261005100cc200220188, 0x767a29c11648ca52800000e0100000148200000280, 0xa75c258c99071fe080188160500510268a00220481, 0x8dbf010860a8043e00008206400410424800020809,
  0xdc75318904b89d1e8018840610051080c200221008, 0xb30694aaea58994800000860400001060800002081, 0x7889a17d30f96ece20189000440512022880224001, 0x61d30d238a8a935680182060500104068a00208081, 0x35c2cb07b3d6e53a0018c000400518020800230001, 0x31ea1483ec1b992880188000500110028a00220001,
  0x2fd19ab216c865e000010060000020040000040080, 0xbf2adb1dd4a7172a01a000014014000a280280000, 0xb7e1887796ca7184a004000014008000a280100000, 0xd6ee8e689eebf0c200080000000100000000200000, 0xee87267fcdb39066a010000654020002ea80400009, 0x39888a83973271e280388000500110028a00a20001,
  0xb6fe8d5b02d822b8a040000054080002aa81000001, 0xa2f5d07f563d7d2420800006441000026882000009, 0x5289bea15e21e1ac8118006650210006ca04200089, 0x390aaaa4531968ce02188066404510064808220089, 0x14e006f0bd1bc7aa24008066448410066890020089, 0xd362558cdea711a281880000505100020a0220000,
  0x9076104ac3229dfa10008066020410044040020088, 0x2ba325b7cb63112e8000006010000004a200000080, 0xfb4dbb4b06a3af6ec0188060580510068b00220081, 0xe5f5b2a9d542f65c80180006500100024a00200009, 0xe30db2c8d38af61d00000066600000064c00000089, 0x35fb9285d5177f4c00180000c00100061800200003,
  0x840634b8f23ad34a000080674004100e680002008d, 0x87a094764798c9880000064100000148200000080, 0xe3fea34f9783fed280008002500410224a00020019, 0xc5aa4acf8dbff3a0000006e0000004540000000a8, 0x37e124833c28df6480008010500410808a00020041, 0x9e17a84c410803be00180026000101044000200088,
  0xe13922148912cdc801880201005120c8200220180, 0x680b386012f0ce4400188080000514100000220200, 0xed2455ab3a7917e880008160500418268a00020481, 0x11012087025080668000020650001042ca00000809, 0x712804878a1b807c8000840650043082ca00021009, 0x8406a82da1119f608000886610045104c200022088,
  0xa200b838b032f9a0a000106654008206ea80004089, 0xb52524cb8aab19a680182060500004068a00208081, 0xdab6310e08e859ea000c00614061800e280030008, 0xb59e933fd3a27e8e80198066100d3004c200260088, 0xe65f887b17c8e07ca002006054104006aa80080081, 0xaa180424492008f000048000402490020800120001,
  0x3ae10fb7c9921b86a010000654400002ea80000009, 0x64eb21e7b16a5fc480088060108710048200620080, 0x906d970dae43f1e48038800611011000c200a20008, 0xc59ca01c2d30ac5820408066060c10046081020088, 0x5ba17be603559c5e8098806654151006ca02220089, 0x33b00c619d28559281188000182510008204220000,
  0x9774121ac3fb1514a218000004410000a288200000, 0x1f690ce6f8b3cc0c04180006608100024810200009, 0xc6423f82cd32f68208008000010410000820020000, 0x44822105a19e9df210008066020410045040020088, 0xb505b34864caa10640008060480410064900020081, 0xa3f4a20696eb7a6300008006600410034c00020009,
  0xae8790fc3750e2ac20000060c40000042880000081, 0xada705a94bec087e00180007c0010002580020000b, 0x8ecd1998214982c60018800540051002680022000d, 0xfbe7829bd57bfa04a000000a140000006280000018, 0x1870a65f6b88a5f0a018801e54051003ea80220029, 0x77a2a7393c3587aa000805614041006e2800200c8,
  0x976d298a2d018fc6001880c04005100a0800220101, 0x74aaae621e4cab90800001e610000014c200000288, 0xdbd5131d97ee126e20008306040410206080020408, 0x1c420297e0ab14c8a000066054000046aa80000881, 0x5c8a214041c2910000180c66000100844000201088, 0x8f761d331ec264fa20189866040511046080222088,
  0x72bbdffbecbf98e20183000040102002080204000, 0x1e69b6039a227e648018e060100514048200228080, 0x9896fe0b3d35f84a0000c000000008000000010000, 0xb366bb3f7470e1aa80018060100010048200020080, 0x13230b8480cb12ba201b8066440530066880260089, 0x669a3c83cb4b97988006806610045004c2000a0088,
  0xb5f92ff708000bb6a00c000014008000a280100000, 0xe6e5b87fb69a78aca030000654020002ea80400009, 0x15390e5550804834a060000614040000e280800008, 0xf9a678ee9e67ce9280d8006650090006ca01200089, 0xed85e28dd7f6e5fc01988060401510060802220081, 0x878c95da5a41622623188006442510026884220009,
  0xa786abcc92db60c606008066404410064808020089, 0xb0333e26498036b60c180060008100040010200080, 0xee22185521206200b818800055051002aaa0220001, 0x42819e645d296dae30180066020100044040200088, 0xb1d72c3c0ec90a7e40180066000100046000200088, 0xb0c6b15c430324e8e00000004c0000022980000001,
  0xd710a7743600be7a0008000140410002280020000, 0xb70c8bed96d370738000800670041000c600020008, 0xe875a0ffb0da7fbca018006654010004ea80200089, 0xcea58769d916fa3c00188060800510041000220082, 0x18b179f023ac9ba68000806750041006ea0002008d, 0xedceb3a8903bfe8200180062400100064800200089,
  0xa385a30d90e37a2080000062500000064a00000099, 0x81e51aa564588bae80008068500410078a000200a1, 0xa6cab0b0c4b335a820180016440100006880200049, 0x7d03bac633d868c400180026400100064800200089, 0xadcf206fdf3a528c801880265005100eca00220189, 0xddc58bcfc3d2b8ae800000e650000016ca00000289,
  0x3e200e75fda6981020188100440510222880220401, 0x2d912eb5ee4a1e36a018020614010040e280200808, 0xc3fdbdbbf86a607ca000840654041082ea80021009, 0x84de98c964628a5880008860100411048200022080, 0x34339999b6abf13e20189006440512026880224009, 0x535084543bb1661a20182006040104006080208008,
  0xc10ce435995784200004060000008040000010080, 0x8f4cb50c9e2b7f4200180000400500020800200001, 0x874ea5afafbabd9ca001800054043002aa80060001, 0x74909136d522ff92201a80064405500268802a0009, 0xc1d829e4a1a31f3800040060400080060800100081, 0xcdbf225bc59390f6a010800614041000e280020008,
  0x773135254dfd84ee00100060400200060800400081, 0xfb194115c706ff4a038806014011004a280a20080, 0x60f184d2a583355e20588006440d10026881220009, 0xebac4d6b693c1d7800808060401410060802020081, 0xbfe5b3013231ef2481008000102410008204020000, 0x3b181da3afea9a948200806650441006ca08020089,
  0xbb7f0b39f613cd34a400806014841004a290020080, 0xed203241a1fb78ea8800006651000006ca20000089, 0xf6084d35b68ea40b018800616051000e2c0220008, 0x8f16b50b98527ffaa0180060540100068a80200081, 0x3a8905c4fae1df8440188066080510044100220088, 0x4a78084762f90e9880000000100000000200000000,
  0xa884a858f413f57320188006640510026c80220009, 0x4e69a7c6dd0bf2cc80188000100510028200220000, 0x98b629c962ac864800000000800000001000000002, 0xb32714bbcb421dae8000006110000004a200000084, 0xeec591dc3130622c20000004440000022880000001, 0x5be83a4506a18fc8a0180064540100062a80200091,
  0x652b92bf53a8ef04a018000814010001a280200020, 0xd6c5392852d0c48c00000010000000020000000040, 0x7b3141c75b141e80008020100410048200020080, 0xd78d2e3d35804c0ca018004614010008e280200108, 0x91834c1983a5cd2800080e650041016ca00020289, 0xa04ea47f97ce3f5820000106440000226880000409,
  0xb9542f1f4f5989b0a018826014051044a280220880, 0xdd4c031ac68a8de820180460040100842080201080, 0x83f41dbc785be01220188806040511006080222008, 0x9a8c298503f91be200189066000512044000224088, 0x19a393d00231056e20002000040004002080008000, 0x63b60e382ee080c00184000000108000000210000,
  0x438000721d8845080000000100400008200000000, 0x1e1a313706f80c4c80190060500120068a00240081, 0xd9058c5ffc4b7d04a002800014045000a2800a0000, 0xff4b1f148e0a963620040006040080006080100008, 0x9d673b7f27608bcea010806014041004a280020080, 0xe8ad991f3158602ca008000654030002ea80600009,
  0x3d9335824ae1053e00380000400500020800a00001, 0x69b2bfe60248af3000580006400900024801200009, 0x38a066f26fbc96f0a098800054151002aa82220001, 0x51ba9cd5ffea7d32a100800054241002aa84020001, 0x7489a0d31779e3c8a218000654410002ea88200009, 0x169106919e2343bca418006654810006ea90200089,
  0xd6e1a8e414a9894e08000006010000004020000008, 0x56a02f3639a9cda8301800064601000268c0200009, 0xb0c5b14e4329646420000000040000000080000000, 0xb1fd9348c308bcf640008066480410064900020089, 0xa207b8bff21af14ca0000066540000066a80000089, 0x2aab3f15a9f19a5fa000006074000006ae80000081
]

private def matZ168 : Matrix (Fin 168) (Fin 168) ℤ :=
  fun i j => if (a2Rows[i.val]!).testBit j.val then 1 else 0
private def inv2Mat : Matrix (Fin 168) (Fin 168) (ZMod 2) :=
  fun i j => if (inv2Cols[j.val]!).testBit i.val then 1 else 0

private def popOdd : ℕ → ℕ → Bool
  | 0, _ => false
  | d+1, n => if n == 0 then false else !popOdd d (zBit n)

private lemma popOdd_eq (d n : ℕ) (hlt : n < 2 ^ 168) (hc : (uSet n).card ≤ d) :
    popOdd d n = ((uSet n).card % 2 == 1) := by
  induction d generalizing n with
  | zero =>
    have hc0 : (uSet n).card = 0 := Nat.le_zero.mp hc
    simp [popOdd, hc0]
  | succ d ih =>
    have h179 : n < 2 ^ 179 := hlt.trans (by decide)
    by_cases h0 : n = 0
    · subst h0; simp [popOdd, mask0]
    · simp only [popOdd, beq_iff_eq, h0, ite_false]
      have hpos : 1 ≤ (uSet n).card := (zPos h179).mp h0
      have hzb_lt : zBit n < 2 ^ 168 := (Nat.and_le_left : n &&& (n - 1) ≤ n).trans_lt hlt
      have hzb_card : (uSet (zBit n)).card = (uSet n).card - 1 := zDec h179
      rw [ih (zBit n) hzb_lt (by omega), hzb_card]
      have hm : (uSet n).card % 2 = 0 ∨ (uSet n).card % 2 = 1 := by omega
      rcases hm with h0' | h1'
      · have h1'' : ((uSet n).card - 1) % 2 = 1 := by omega
        simp [h0', h1'']
      · have h0'' : ((uSet n).card - 1) % 2 = 0 := by omega
        simp [h1', h0'']

private theorem a2Rows_bound : ∀ i : Fin 168, a2Rows[i.val]! < 2 ^ 168 ∧ uCount 179 (a2Rows[i.val]!) ≤ 15 := by
  decide +kernel

private def zipIdxFrom : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | k, x :: xs => (k, x) :: zipIdxFrom (k + 1) xs

private lemma mem_zipIdxFrom {xs : List ℕ} {k i : ℕ} (hi : i < xs.length) :
    (k + i, xs[i]) ∈ zipIdxFrom k xs := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [zipIdxFrom]
    | succ i =>
      simp only [zipIdxFrom, List.mem_cons, List.getElem_cons_succ]
      right; have h := ih (k := k + 1) (i := i) (by simpa using hi)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at h

private lemma mem_zipIdxFrom_arr {arr : Array ℕ} {j : ℕ} (hj : j < arr.size) :
    (j, arr[j]!) ∈ zipIdxFrom 0 arr.toList := by
  have h : (0 + j, arr.toList[j]'(by simpa using hj)) ∈ zipIdxFrom 0 arr.toList := mem_zipIdxFrom (by simpa using hj)
  simpa [getElem!_pos, hj] using h

private def mul2CheckRow (invL : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  let a := a2Rows[i]!
  invL.all fun p => popOdd 16 (a &&& p.2) == (i == p.1)

private def mul2CheckRange (a n : ℕ) : Bool :=
  let invL := zipIdxFrom 0 inv2Cols.toList
  (List.range n).all fun t => mul2CheckRow invL (a + t)
set_option maxHeartbeats 20000000 in
private theorem gf2_0 : mul2CheckRange 0 42 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem gf2_1 : mul2CheckRange 42 42 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem gf2_2 : mul2CheckRange 84 42 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem gf2_3 : mul2CheckRange 126 42 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem gf2_all (i j : Fin 168) :
    (uCount 168 (a2Rows[i.val]! &&& inv2Cols[j.val]!) % 2 == 1) = (i.val == j.val) := by
  have hrow : mul2CheckRow (zipIdxFrom 0 inv2Cols.toList) i.val = true := by
    have step : ∀ a n, mul2CheckRange a n = true → a ≤ i.val → i.val < a + n → mul2CheckRow (zipIdxFrom 0 inv2Cols.toList) i.val = true := by
      intro a n hn ha hb
      have := List.all_eq_true.mp hn (i.val - a) (List.mem_range.mpr (by omega))
      rwa [Nat.add_sub_cancel' ha] at this
    by_cases h0 : i.val < 42; · exact step 0 42 gf2_0 (by omega) h0
    by_cases h1 : i.val < 84; · exact step 42 42 gf2_1 (by omega) h1
    by_cases h2 : i.val < 126; · exact step 84 42 gf2_2 (by omega) h2
    exact step 126 42 gf2_3 (by omega) (by have := i.isLt; omega)
  have hsz : inv2Cols.size = 168 := by decide +kernel
  have hmem : (j.val, inv2Cols[j.val]!) ∈ zipIdxFrom 0 inv2Cols.toList := mem_zipIdxFrom_arr (by omega)
  have hp := beq_iff_eq.mp (List.all_eq_true.mp hrow _ hmem)
  have hlt : a2Rows[i.val]! &&& inv2Cols[j.val]! < 2 ^ 168 :=
    (Nat.and_le_left : a2Rows[i.val]! &&& inv2Cols[j.val]! ≤ a2Rows[i.val]!).trans_lt (a2Rows_bound i).1
  have hsub : uSet (a2Rows[i.val]! &&& inv2Cols[j.val]!) ⊆ uSet (a2Rows[i.val]!) := by
    rw [uAnd]; exact inter_subset_left
  have hcle : (uSet (a2Rows[i.val]! &&& inv2Cols[j.val]!)).card ≤ 16 := by
    have hc1 := card_le_card hsub
    have hc2 : (uSet (a2Rows[i.val]!)).card = uCount 179 (a2Rows[i.val]!) := by rw [uSet, uCountCard]
    have hc3 := (a2Rows_bound i).2
    omega
  have huc : (uSet (a2Rows[i.val]! &&& inv2Cols[j.val]!)).card = uCount 168 (a2Rows[i.val]! &&& inv2Cols[j.val]!) := by
    rw [← uCountCard]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [uSetMem, mem_filter, mem_range]
    constructor
    · intro ⟨_, hx⟩
      refine ⟨?_, hx⟩
      by_contra hge
      have := Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
      simp [this] at hx
    · intro ⟨h168, hx⟩; exact ⟨by omega, hx⟩
  rw [← huc, ← popOdd_eq 16 _ hlt hcle, hp]

private theorem mat2_mul_inv : matZ168.map (Int.castRingHom (ZMod 2)) * inv2Mat = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin 168, (matZ168.map (Int.castRingHom (ZMod 2))) i k * inv2Mat k j =
      ((uCount 168 (a2Rows[i.val]! &&& inv2Cols[j.val]!) : ℕ) : ZMod 2) := by
    rw [← uCountCard, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [sum_filter]
    rw [← Fin.sum_univ_eq_sum_range (fun k => if (a2Rows[i.val]! &&& inv2Cols[j.val]!).testBit k = true then (1 : ZMod 2) else 0) 168]
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.map_apply, matZ168, inv2Mat, Nat.testBit_and, Bool.and_eq_true]
    cases (a2Rows[i.val]!).testBit k.val <;> cases (inv2Cols[j.val]!).testBit k.val <;> simp
  rw [hsum]
  have hmod := gf2_all i j
  have hcast : ((uCount 168 (a2Rows[i.val]! &&& inv2Cols[j.val]!) : ℕ) : ZMod 2) =
      ((uCount 168 (a2Rows[i.val]! &&& inv2Cols[j.val]!) % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [hcast]
  by_cases hij : i = j
  · subst hij; simp only [beq_self_eq_true, beq_iff_eq] at hmod; rw [hmod]; simp
  · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have h0 : uCount 168 (a2Rows[i.val]! &&& inv2Cols[j.val]!) % 2 = 0 := by
      have hlt : uCount 168 (a2Rows[i.val]! &&& inv2Cols[j.val]!) % 2 < 2 := Nat.mod_lt _ (by decide)
      simp [hne] at hmod; omega
    rw [h0]; simp [hij]

private theorem map_det_hom {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix n n R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

private theorem det_matR168_ne_zero : (matZ168.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have h2 : (matZ168.map (Int.castRingHom (ZMod 2))).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det mat2_mul_inv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hZ : matZ168.det ≠ 0 := by
    intro h0; apply h2; rw [map_det_hom, h0, map_zero]
  rw [map_det_hom, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hZ

private def checkA2Row (kcL : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  let a := a2Rows[i]!; let m := uM (fixed0Rows[i]!)
  kcL.all fun p => a.testBit p.1 == m.testBit p.2

private theorem fixed0_keepCols_part1 :
    (∀ i : Fin 168, fixed0Rows[i.val]! < 175 ∧ cKeep oddRows0 (fixed0Rows[i.val]!) = true) ∧
    (∀ j : Fin 168, uOK (keepCols[j.val]!) = true ∧ keepCols[j.val]! ≠ 169 ∧ keepCols[j.val]! ≠ 171 ∧ keepCols[j.val]! ≠ 174) ∧
    (∀ j1 j2 : Fin 168, j1 ≠ j2 → keepCols[j1.val]! ≠ keepCols[j2.val]!) := by
  decide +kernel

set_option maxHeartbeats 15000000 in
private theorem a2_matches_uM_check : (let kcL := zipIdxFrom 0 keepCols.toList; (List.range 168).all (checkA2Row kcL)) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem a2_matches_uM (i j : Fin 168) :
    (a2Rows[i.val]!).testBit j.val = (uM (fixed0Rows[i.val]!)).testBit (keepCols[j.val]!) := by
  have hr := List.all_eq_true.mp a2_matches_uM_check i.val (List.mem_range.mpr i.isLt)
  have hsz : keepCols.size = 168 := by decide +kernel
  have hm : (j.val, keepCols[j.val]!) ∈ zipIdxFrom 0 keepCols.toList := mem_zipIdxFrom_arr (by omega)
  exact beq_iff_eq.mp (List.all_eq_true.mp hr _ hm)

private theorem fixed0_keepCols_ok :
    (∀ i : Fin 168, fixed0Rows[i.val]! < 175 ∧ cKeep oddRows0 (fixed0Rows[i.val]!) = true) ∧
    (∀ j : Fin 168, uOK (keepCols[j.val]!) = true ∧ keepCols[j.val]! ≠ 169 ∧ keepCols[j.val]! ≠ 171 ∧ keepCols[j.val]! ≠ 174) ∧
    (∀ j1 j2 : Fin 168, j1 ≠ j2 → keepCols[j1.val]! ≠ keepCols[j2.val]!) ∧
    (∀ i j : Fin 168, (a2Rows[i.val]!).testBit j.val = (uM (fixed0Rows[i.val]!)).testBit (keepCols[j.val]!)) :=
  ⟨fixed0_keepCols_part1.1, fixed0_keepCols_part1.2.1, fixed0_keepCols_part1.2.2, a2_matches_uM⟩

private theorem keepCols_image :
    (Finset.univ : Finset (Fin 168)).image (fun j => keepCols[j.val]!) = uD \ {169, 171, 174} := by
  have hcard : (uD \ ({169, 171, 174} : Finset ℕ)).card = 168 := by decide +kernel
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    have h := fixed0_keepCols_ok.2.1 j
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨mem_uD_of_uOK h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · rw [card_image_of_injective _ (fun a b e => by by_contra h; exact fixed0_keepCols_ok.2.2.1 a b h e),
        card_univ, Fintype.card_fin, hcard]

private theorem rank_eq_168 {K : Fam} (hk : K ⊆ uD.powerset) (hfix : cFamily oddRows0 ⊆ K)
    (hnoeff : ∀ U ∈ K \ cFamily oddRows0, ¬ acts (cFamily oddRows0) U) :
    (Matrix.of (fun (U : ↥K) (x : ↥uD) => if x.val ∈ U.val then (-1 : ℝ) else 1)).rank = 168 := by
  let AK : Matrix (↥K) (↥uD) ℝ := Matrix.of fun U x => if x.val ∈ U.val then -1 else 1
  let AF : Matrix (↥(cFamily oddRows0)) (↥uD) ℝ := Matrix.of fun U x => if x.val ∈ U.val then -1 else 1
  have link (S : Fam) (v : ↥uD → ℝ) (U : ↥S) :
      signed U.val (fun i => if hi : i ∈ uD then v ⟨i, hi⟩ else 0) =
      (Matrix.of (fun (W : ↥S) (x : ↥uD) => if x.val ∈ W.val then (-1 : ℝ) else 1)).mulVecLin v U := by
    unfold signed
    rw [sum_subtype uD (p := fun i => i ∈ uD) (fun _ => Iff.rfl), Matrix.mulVecLin_apply]
    change _ = ∑ x : ↥uD, (if x.val ∈ U.val then (-1 : ℝ) else 1) * v x
    refine sum_congr rfl fun x _ => ?_
    simp only [dite_eq_left x.property, Subtype.coe_eta]
    split <;> ring
  have hker : LinearMap.ker AK.mulVecLin = LinearMap.ker AF.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv; ext U; exact congrFun hv ⟨U.val, hfix U.property⟩
    · intro hv
      let d : ℕ → ℝ := fun i => if hi : i ∈ uD then v ⟨i, hi⟩ else 0
      have hvan : van (cFamily oddRows0) d := fun U hU => (link _ v ⟨U, hU⟩).trans (congrFun hv ⟨U, hU⟩)
      ext U
      rw [← link K v U]
      by_cases hf : U.val ∈ cFamily oddRows0
      · exact hvan U.val hf
      · by_contra hne
        exact hnoeff U.val (mem_sdiff.mpr ⟨U.property, hf⟩) ⟨d, hvan, hne⟩
  have hrk_eq : AK.rank = AF.rank := by
    have h1 := AK.mulVecLin.finrank_range_add_finrank_ker
    have h2 := AF.mulVecLin.finrank_range_add_finrank_ker
    rw [hker] at h1
    change Module.finrank ℝ (LinearMap.range AK.mulVecLin) = Module.finrank ℝ (LinearMap.range AF.mulVecLin)
    omega
  rw [hrk_eq]
  have hFcard : (cFamily oddRows0).card = 168 := by
    obtain ⟨_, _, hbad, hfeq⟩ := cValid maskEq oldCard ok0
    change (cOldBad (uSet support0)).card = 7 at hbad
    change cOldFix (uSet support0) = cFamily oddRows0 at hfeq
    have hsub_bad : cOldBad (uSet support0) ⊆ gOld := filter_subset _ _
    rw [← hfeq, cOldFix, card_sdiff_of_subset hsub_bad, oldCard, hbad]
  have hle : AF.rank ≤ 168 := by
    have := Matrix.rank_le_card_height AF
    simpa [Fintype.card_coe, hFcard] using this
  have h169 : 169 ∈ uD := by decide +kernel
  have h171 : 171 ∈ uD := by decide +kernel
  have h174 : 174 ∈ uD := by decide +kernel
  let proj : LinearMap.ker AF.mulVecLin →ₗ[ℝ] (Fin 3 → ℝ) := {
    toFun := fun v => ![v.val ⟨169, h169⟩, v.val ⟨171, h171⟩, v.val ⟨174, h174⟩]
    map_add' := fun a b => by ext k; fin_cases k <;> rfl
    map_smul' := fun c a => by ext k; fin_cases k <;> rfl }
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv169 : v.val ⟨169, h169⟩ = 0 := congrFun hv 0
    have hv171 : v.val ⟨171, h171⟩ = 0 := congrFun hv 1
    have hv174 : v.val ⟨174, h174⟩ = 0 := congrFun hv 2
    let d : ℕ → ℝ := fun i => if hi : i ∈ uD then v.val ⟨i, hi⟩ else 0
    have hvan : van (cFamily oddRows0) d := fun U hU => (link _ v.val ⟨U, hU⟩).trans (congrFun v.property ⟨U, hU⟩)
    have hd_zero (r : ℕ) (hr : r < 175) (hk : cKeep oddRows0 r = true) : ∑ x ∈ uRow r, d x = 0 := by
      have hz := oldZero hr hk d hvan
      exact hz
    let w : Fin 168 → ℝ := fun j => d (keepCols[j.val]!)
    have hmw : (matZ168.map (Int.castRingHom ℝ)).mulVec w = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, matZ168, w]
      have hri := fixed0_keepCols_ok.1 i
      have hsum0 := hd_zero _ hri.1 hri.2
      have h1 : ∑ j : Fin 168, ((if (a2Rows[i.val]!).testBit j.val = true then 1 else 0 : ℤ) : ℝ) * d (keepCols[j.val]!) =
          ∑ x ∈ uD \ {169, 171, 174}, if (uM (fixed0Rows[i.val]!)).testBit x = true then d x else 0 := by
        rw [← keepCols_image, sum_image (fun a _ b _ e => by by_contra h; exact fixed0_keepCols_ok.2.2.1 a b h e)]
        refine sum_congr rfl fun j _ => ?_
        rw [fixed0_keepCols_ok.2.2.2 i j]
        split_ifs <;> simp
      have h2 : ∑ x ∈ uD \ {169, 171, 174}, (if (uM (fixed0Rows[i.val]!)).testBit x = true then d x else 0) =
          ∑ x ∈ uD, if (uM (fixed0Rows[i.val]!)).testBit x = true then d x else 0 := by
        have hsub3 : ({169, 171, 174} : Finset ℕ) ⊆ uD := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hsd := sum_sdiff hsub3 (f := fun x => if (uM (fixed0Rows[i.val]!)).testBit x = true then d x else 0)
        have h3 : ∑ x ∈ ({169, 171, 174} : Finset ℕ), (if (uM (fixed0Rows[i.val]!)).testBit x = true then d x else 0) = 0 := by
          apply sum_eq_zero; intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [d, h169, h171, h174, hv169, hv171, hv174]
        linarith only [hsd, h3]
      have h3 : ∑ x ∈ uD, (if (uM (fixed0Rows[i.val]!)).testBit x = true then d x else 0) = ∑ x ∈ uRow (fixed0Rows[i.val]!), d x := by
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [mem_filter, uRow, uSetMem]
        exact ⟨fun h => ⟨(uOKD.mp h.1).1, h.2⟩, fun h => ⟨uSub sites _ hri.1 (uSetMem.mpr h), h.2⟩⟩
      rw [Int.coe_castRingHom]; dsimp only
      rw [h1, h2, h3]; exact hsum0
    have hw0 : w = 0 := by
      have hmul := congrArg (matZ168.map (Int.castRingHom ℝ)).adjugate.mulVec hmw
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      exact (smul_eq_zero.mp hmul).resolve_left det_matR168_ne_zero
    apply Subtype.ext; ext x
    by_cases hx3 : x.val = 169 ∨ x.val = 171 ∨ x.val = 174
    · rcases hx3 with h | h | h
      · have : x = ⟨169, h169⟩ := Subtype.ext h; rw [this]; exact hv169
      · have : x = ⟨171, h171⟩ := Subtype.ext h; rw [this]; exact hv171
      · have : x = ⟨174, h174⟩ := Subtype.ext h; rw [this]; exact hv174
    · push Not at hx3
      have hxmem : x.val ∈ uD \ {169, 171, 174} := by simp [x.property, hx3]
      rw [← keepCols_image] at hxmem
      obtain ⟨j, _, hj⟩ := mem_image.mp hxmem
      have h0 := congrFun hw0 j
      simpa [w, d, hj, x.property] using h0
  have hker_le : Module.finrank ℝ (LinearMap.ker AF.mulVecLin) ≤ 3 := by
    have hi := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi, Fintype.card_fin] using hi
  have hn := AF.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_coe, uDim] at hn
  change Module.finrank ℝ (LinearMap.range AF.mulVecLin) = 168
  change Module.finrank ℝ (LinearMap.range AF.mulVecLin) ≤ 168 at hle
  omega

-- Bridge between frozen S0 and uSet support0.
private theorem s0_eq_uSet :
    (uD.filter fun x => ((37373519868779767957318002218601644600910383409135753 : ℕ) / 2 ^ x) % 2 = 1) =
    uSet support0 := by
  obtain ⟨_, hS, _, _⟩ := cValid maskEq oldCard ok0
  have hsub : uSet support0 ⊆ uD := (mem_powersetCard.mp hS).1
  ext x
  simp only [mem_filter, uSetMem, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨(uOKD.mp h.1).1, h.2⟩
  · intro h; exact ⟨hsub (uSetMem.mpr ⟨h.1, by simp [Nat.testBit_eq_decide_div_mod_eq, h.2]⟩), h.2⟩

end Conjectures.TriangleLogSaving.Jg02Proof

open Finset Matrix JgFour Conjectures.TriangleLogSaving.Jg02Proof in
open scoped BigOperators Classical in
theorem Conjectures.TriangleLogSaving.Jg02 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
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
let Q4 := fun K : Finset (Finset ℕ) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    2 ≤ (K.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card
let rankIs := fun (D : Finset ℕ) (K : Finset (Finset ℕ)) (n : ℕ) =>
  let A : Matrix (↥K) (↥D) ℝ := fun U x => if x.val ∈ U.val then -1 else 1
  A.rank = n
let S0 := D.filter fun x => ((37373519868779767957318002218601644600910383409135753 : ℕ) / 2^x) % 2 = 1
let ok := fun S K => fits S K ∧ K.card = 179 ∧ test3 D K ∧ Q4 K ∧ noFour D K
(∃ S K, ok S K) ∧ ∀ S K, ok S K → S = S0 ∧ rankIs D K 168) := by
  intro test3 noFour seeds D row H bad fixed fits Q4 rankIs S0 ok
  have hH : H = gOld := image_congr fun i hi => uSeedsEq sites i (mem_range.mp hi)
  have hS0 : S0 = uSet support0 := s0_eq_uSet
  constructor
  · refine ⟨uSet support0, wFam, ?_, card_wFam, test3_wFam, Q4_wFam, noFour_wFam⟩
    obtain ⟨_, hmem, hbad, hfeq⟩ := cValid maskEq oldCard ok0
    refine ⟨hmem, ?_, ?_, ?_, ?_⟩
    · change (H.filter fun U => Odd (U ∩ uSet support0).card).card = 7; rw [hH]; exact hbad
    · intro U hU; obtain ⟨i, _, rfl⟩ := mem_image.mp hU; exact mem_powerset.mpr (filter_subset _ _)
    · change H \ H.filter (fun U => Odd (U ∩ uSet support0).card) ⊆ wFam
      rw [hH]; change cOldFix (uSet support0) ⊆ wFam
      change cOldFix (uSet support0) = cFamily oddRows0 at hfeq
      rw [hfeq]; exact fixed0_sub_wFam
    · intro U hU; obtain ⟨i, _, rfl⟩ := mem_image.mp hU; exact wRow_even i
  · intro S K ⟨hfit, hKcard, htest, hQ4, hno4⟩
    obtain ⟨hS80, hbad7, hKsub, hfixK, hevK⟩ := hfit
    change (H.filter fun U => Odd (U ∩ S).card).card = 7 at hbad7
    change H \ H.filter (fun U => Odd (U ∩ S).card) ⊆ K at hfixK
    rw [hH] at hbad7 hfixK
    have hSmem : S ∈ cSups := (cFull maskEq oldCard okAll (cNum sites Conjectures.TriangleLogSaving.Jy01)).symm ▸
      (show S ∈ cBest from mem_filter.mpr ⟨hS80, hbad7⟩)
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hSmem
    obtain ⟨⟨s, b⟩, hsb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    obtain ⟨_, _, hbad_s, hfix_eq⟩ := cValid maskEq oldCard (okAll (s, b) hsb)
    change cOldFix (uSet s) = cFamily b at hfix_eq
    change cOldFix (uSet s) ⊆ K at hfixK
    rw [hfix_eq] at hfixK
    have hFcard : (cFamily b).card = 168 := by
      have hsub_bad : cOldBad (uSet s) ⊆ gOld := filter_subset _ _
      rw [← hfix_eq, cOldFix, card_sdiff_of_subset hsub_bad, oldCard, hbad_s]
    have hdiffCard : (K \ cFamily b).card = 11 := by
      rw [card_sdiff_of_subset hfixK, hKcard, hFcard]
    have hform : ∀ U ∈ K \ cFamily b, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V := by
      intro U hU
      have hUK := (mem_sdiff.mp hU).1
      apply cCover sites Conjectures.TriangleLogSaving.Jz01 b U (hKsub hUK)
      rintro ⟨W, hW, g⟩
      exact hno4 ⟨W, mem_powerset.mpr ((mem_powerset.mp hW).trans (insert_subset hUK hfixK)), g⟩
    simp only [cAll, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsb
    rcases hsb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hS0.symm, ?_⟩
      have hneff := s0_no_eff hKsub hfixK hdiffCard hevK htest hQ4 hno4 hform
      exact rank_eq_168 hKsub hfixK hneff
    · exact (excl1 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl2 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl3 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl4 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl5 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl6 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl7 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl8 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl9 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl10 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl11 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
    · exact (excl12 hKsub hfixK hdiffCard hevK htest hQ4 hform).elim
