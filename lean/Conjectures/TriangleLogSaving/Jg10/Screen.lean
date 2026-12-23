import Conjectures.TriangleLogSaving.Jg10.Inv

namespace Jg10
open Finset
open Puncture (I V pos normal vol)

def excList : List (ℕ × ℕ × ℕ × Finset ℕ × ℕ) :=
  [
  (0, 42, 23, {42}, 21),
  (109, 139, 164, {109, 139}, 27),
  (109, 141, 157, {109}, 33),
  (112, 18, 20, {112}, 108),
  (118, 14, 86, {118, 86}, 8),
  (118, 14, 86, {118, 86}, 114),
  (121, 152, 164, {121, 164}, 110),
  (38, 39, 26, {38}, 18),
  (8, 18, 172, {172}, 30),
  (128, 14, 25, {128}, 46),
  (128, 14, 25, {128}, 153),
  (9, 28, 29, {28, 29}, 35),
  (9, 28, 29, {28, 29}, 56)
  ]

def excSet : Finset (ℕ × ℕ × ℕ × Finset ℕ × ℕ) := excList.toFinset

lemma excSet_card : excSet.card = 13 := by decide +kernel

def excMask : ℕ → ℕ → ℕ → Bool → Bool → Bool → ℕ
  | 0, 42, 23, false, true, false => 2 ^ pos 21
  | 109, 139, 164, true, true, false => 2 ^ pos 27
  | 109, 141, 157, true, false, false => 2 ^ pos 33
  | 112, 18, 20, true, false, false => 2 ^ pos 108
  | 118, 14, 86, true, false, true => 2 ^ pos 8 ||| 2 ^ pos 114
  | 121, 152, 164, true, false, true => 2 ^ pos 110
  | 38, 39, 26, true, false, false => 2 ^ pos 18
  | 8, 18, 172, false, false, true => 2 ^ pos 30
  | 128, 14, 25, true, false, false => 2 ^ pos 46 ||| 2 ^ pos 153
  | 9, 28, 29, false, true, true => 2 ^ pos 35 ||| 2 ^ pos 56
  | _, _, _, _, _, _ => 0

lemma excMask_bit {i j k e : ℕ} {U : Finset ℕ}
    (h : (excMask i j k (decide (i ∈ U)) (decide (j ∈ U)) (decide (k ∈ U))).testBit (pos e) = true)
    (hU : U ⊆ {i, j, k}) :
    (i, j, k, U, e) ∈ excSet := by
  have inj : Function.Injective pos := by intro x y hxy; unfold pos at hxy; omega
  have hUeq : U = (if decide (i ∈ U) then {i} else ∅) ∪
      (if decide (j ∈ U) then {j} else ∅) ∪ (if decide (k ∈ U) then {k} else ∅) := by
    ext a
    simp only [mem_union, decide_eq_true_eq]
    constructor
    · intro ha
      have ha' := hU ha
      simp only [mem_insert, mem_singleton] at ha'
      rcases ha' with rfl | rfl | rfl <;> simp [ha]
    · intro ha
      by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> by_cases hk : k ∈ U <;>
        simp [hi, hj, hk] at ha <;> rcases ha with (rfl | rfl) | rfl <;> assumption
  rw [hUeq]
  generalize hu : decide (i ∈ U) = u at h ⊢
  generalize hv : decide (j ∈ U) = v at h ⊢
  generalize hw : decide (k ∈ U) = w at h ⊢
  unfold excMask at h
  split at h
  all_goals
    first
    | (simp at h; done)
    | (simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, inj.eq_iff] at h
       first | (subst h; decide) | (rcases h with rfl | rfl <;> decide))

def jgTcheck (i j k : ℕ) : Bool :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK (normal (bv i u) (bv j v) (bv k w))
      (token i u ||| token j v ||| token k w ||| excMask i j k u v w)

def jgRootTest (i : ℕ) : Bool :=
  let a := (List.range 175).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || jgTcheck i j k

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass0 : ∀ z : Fin 7, jgRootTest (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass1 : ∀ z : Fin 7, jgRootTest (7 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass2 : ∀ z : Fin 7, jgRootTest (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass3 : ∀ z : Fin 7, jgRootTest (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass4 : ∀ z : Fin 30, jgRootTest (28 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass5 : ∀ z : Fin 30, jgRootTest (58 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass6 : ∀ z : Fin 30, jgRootTest (88 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass7 : ∀ z : Fin 30, jgRootTest (118 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma jgPass8 : ∀ z : Fin 27, jgRootTest (148 + z.val) = true := by decide +kernel

lemma jgRootPass {a : ℕ} (ha : a < 175) : jgRootTest a = true := by
  by_cases h0 : a < 7
  · simpa using jgPass0 ⟨a, h0⟩
  by_cases h1 : a < 14
  · simpa [show 7 + (a - 7) = a by omega] using jgPass1 ⟨a - 7, by omega⟩
  by_cases h2 : a < 21
  · simpa [show 14 + (a - 14) = a by omega] using jgPass2 ⟨a - 14, by omega⟩
  by_cases h3 : a < 28
  · simpa [show 21 + (a - 21) = a by omega] using jgPass3 ⟨a - 21, by omega⟩
  by_cases h4 : a < 58
  · simpa [show 28 + (a - 28) = a by omega] using jgPass4 ⟨a - 28, by omega⟩
  by_cases h5 : a < 88
  · simpa [show 58 + (a - 58) = a by omega] using jgPass5 ⟨a - 58, by omega⟩
  by_cases h6 : a < 118
  · simpa [show 88 + (a - 88) = a by omega] using jgPass6 ⟨a - 88, by omega⟩
  by_cases h7 : a < 148
  · simpa [show 118 + (a - 118) = a by omega] using jgPass7 ⟨a - 118, by omega⟩
  simpa [show 148 + (a - 148) = a by omega] using jgPass8 ⟨a - 148, by omega⟩

lemma screen_ok {t : ℕ × ℕ × ℕ × Finset ℕ × ℕ} (hnot : t ∉ excSet) : ¬ jgFail ∅ t := by
  rcases t with ⟨i, j, k, U, e⟩
  rintro ⟨hR, hij, hjk, htouch, hU, hU28, he, d, ⟨x0, hx0, hdx0⟩, hzero, heqU, _⟩
  have hi : i ∈ I := hR (by simp)
  have hj : j ∈ I := hR (by simp)
  have hk : k ∈ I := hR (by simp)
  have hij' : label i < label j := by rwa [← jgP_eq hi, ← jgP_eq hj]
  have hjk' : label j < label k := by rwa [← jgP_eq hj, ← jgP_eq hk]
  have hne_ij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij'
  have hne_ik : i ≠ k := fun h => by subst h; exact lt_irrefl _ (hij'.trans hjk')
  have hne_jk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk'
  have ht_ij : ¬ Disjoint (R i) (R j) := by
    rw [not_disjoint_iff]
    obtain ⟨x, hx⟩ := htouch i (by simp) j (by simp) hne_ij
    rw [jgRow_eq hi, jgRow_eq hj, mem_inter] at hx
    exact ⟨x, hx.1, hx.2⟩
  have ht_ik : ¬ Disjoint (R i) (R k) := by
    rw [not_disjoint_iff]
    obtain ⟨x, hx⟩ := htouch i (by simp) k (by simp) hne_ik
    rw [jgRow_eq hi, jgRow_eq hk, mem_inter] at hx
    exact ⟨x, hx.1, hx.2⟩
  have ht_jk : ¬ Disjoint (R j) (R k) := by
    rw [not_disjoint_iff]
    obtain ⟨x, hx⟩ := htouch j (by simp) k (by simp) hne_jk
    rw [jgRow_eq hj, jgRow_eq hk, mem_inter] at hx
    exact ⟨x, hx.1, hx.2⟩
  have hused := used_eq_bundles hi hj hk hU
  rw [mem_sdiff] at he
  have heI : e ∈ I := he.1
  have heOut : e ∉ bundle i (decide (i ∈ U)) ∪ bundle j (decide (j ∈ U)) ∪ bundle k (decide (k ∈ U)) := by
    rw [← hused]; exact he.2
  have hvol : vol (bv i (decide (i ∈ U))) (bv j (decide (j ∈ U))) (bv k (decide (k ∈ U))) (vec e) ≠ 0 := by
    have p1 := later_ok hi hj hij' ht_ij
    have p2 := later_ok hi hk (hij'.trans hjk') ht_ik
    have p3 := later_ok hj hk hjk' ht_jk
    have ht : jgTcheck i j k = true := by
      have ha := jgRootPass (mem_range.mp hi)
      unfold jgRootTest at ha
      have he1 := List.all_eq_true.mp (List.all_eq_true.mp ha j
        (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj), p1⟩)) k
        (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk), p2⟩)
      simpa [p3] using he1
    have hline := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht
      (decide (i ∈ U)) (choice (fun h => hU28 i (of_decide_eq_true h))))
      (decide (j ∈ U)) (choice (fun h => hU28 j (of_decide_eq_true h))))
      (decide (k ∈ U)) (choice (fun h => hU28 k (of_decide_eq_true h)))
    simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hline
    intro h0
    have hbit := zero_bit heI hline.1 h0
    have htb := congrArg (fun z : ℕ => z.testBit (pos e) = true) hline.2
    simp only [Nat.testBit_or, Bool.or_eq_true, hbit, token_ok, true_or] at htb
    have hmem := (Iff.of_eq htb).mp trivial
    rcases hmem with ((h1 | h2) | h3) | h4
    · exact heOut (by simp [h1])
    · exact heOut (by simp [h2])
    · exact heOut (by simp [h3])
    · exact hnot (excMask_bit h4 hU)
  have hdz : ∀ x ∈ D, d x = 0 := elim_by_vol (annihilate d) hi hj hk hij' hjk' hU hU28 heI heOut
    (fun a ha => by
      have ha' : a ∈ I \ insert e ({i, j, k} ∪ U.image jgP) := by rwa [hused]
      rw [← jgVal_eq (mem_sdiff.mp ha).1]
      exact hzero a ha')
    (fun a ha => by
      have haI : a ∈ I := hR (hU ha)
      rw [← jgVal_eq haI, ← jgVal_eq (parent_in haI), ← jgP_eq haI]
      exact heqU a ha)
    hvol
  exact hdx0 (hdz x0 hx0)

end Jg10
