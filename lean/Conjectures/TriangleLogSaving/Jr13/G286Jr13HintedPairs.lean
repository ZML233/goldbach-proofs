import Conjectures.TriangleLogSaving.Jr13.G278Jr13PairCheck
import Conjectures.TriangleLogSaving.Jr13.G286Jr13PairHints

/- The partition witness follows the verified JE09 PairRules approach.
   A hint only selects candidates. The checker proves both choices work. -/

namespace JR13
open Finset

private def pairHint (word i j : ℕ) : ℕ :=
  let lo := min i j
  let hi := max i j
  (word >>> (8 * (hi * (hi - 1) / 2 + lo))) % 256

private def divideRows (t i : ℕ) : Bool := decide ((i * t) % 509 < 255)

private def pairGroup (x y t : ℕ) (b : Bool) : List ℕ :=
  (fullSet x y).filter fun i => divideRows t i == b

def hintedVerifyPair (t x y : ℕ) : Bool :=
  if t = 0 then verifyPair x y
  else acceptPair x y (pairGroup x y t true) && acceptPair x y (pairGroup x y t false)

lemma hintedPair_cert {t x y : ℕ} (h : hintedVerifyPair t x y = true) (e : ℕ) : PairCert x y e := by
  by_cases ht : t = 0
  · exact verify_cert (by simpa [hintedVerifyPair,ht] using h) e
  have both : (acceptPair x y (pairGroup x y t true) && acceptPair x y (pairGroup x y t false)) = true := by
    simpa [hintedVerifyPair,ht] using h
  let b := !(divideRows t e)
  have chosen : acceptPair x y (pairGroup x y t b) = true := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp both
    cases he : divideRows t e
    · simpa [b,he] using h1
    · simpa [b,he] using h2
  apply cert_of_choice chosen
  intro i hi
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hi
  have hne : i ≠ e := by
    rintro rfl
    cases he : divideRows t i <;> simp [b,he] at hb
  have row : i ∈ I ∧ (R i ∩ {x,y}).card = 1 := by
    rcases List.mem_append.mp hm with hm' | hm'
    · exact partner_ok (List.mem_filter.mp hm').2
    · exact invert_partner (List.mem_filter.mp hm').2
  exact ⟨row.1,hne,row.2⟩

private def checkIndexedPairs (word : ℕ) (first second : List (ℕ × ℕ)) : Bool :=
  first.all fun x => second.all fun y =>
    decide (y.1 ≤ x.1) || hintedVerifyPair (pairHint word x.2 y.2) x.1 y.1

def checkHintedPairs (p : ℕ) : Bool :=
  let indexed := (rowList p).zipIdx
  checkIndexedPairs (pairHintWords.getD p 0) indexed indexed

def checkHintedPairWindow (p lo hi : ℕ) : Bool :=
  let indexed := (rowList p).zipIdx
  checkIndexedPairs (pairHintWords.getD p 0)
    (indexed.filter fun x => decide (lo ≤ x.2 ∧ x.2 < hi)) indexed

lemma checkHintedPairs_of_windows {p : ℕ}
    (h : ∀ i < (rowList p).length, ∃ lo hi, lo ≤ i ∧ i < hi ∧ checkHintedPairWindow p lo hi = true) :
    checkHintedPairs p = true := by
  apply List.all_eq_true.mpr
  intro ⟨x,i⟩ hxi
  obtain ⟨lo,hi,hlo,hhi,hw⟩ := h i (List.mem_zipIdx' hxi).1
  exact List.all_eq_true.mp hw _ (List.mem_filter.mpr ⟨hxi,decide_eq_true ⟨hlo,hhi⟩⟩)

lemma hinted_pair_pass {p x y : ℕ} (h : checkHintedPairs p = true) (hx : x ∈ R p)
    (hy : y ∈ R p) (hxy : x < y) (e : ℕ) : PairCert x y e := by
  obtain ⟨i,hi,hxi⟩ := List.mem_iff_getElem.mp (rowList_mem.mpr hx)
  obtain ⟨j,hj,hyj⟩ := List.mem_iff_getElem.mp (rowList_mem.mpr hy)
  have hm : (x,i) ∈ (rowList p).zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hi,hxi])
  have hn : (y,j) ∈ (rowList p).zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hj,hyj])
  have hx' := List.all_eq_true.mp h (x,i) hm
  have hy' := List.all_eq_true.mp hx' (y,j) hn
  exact hintedPair_cert ((Bool.or_eq_true_iff.mp hy').resolve_left (by simpa using hxy)) e

end JR13
