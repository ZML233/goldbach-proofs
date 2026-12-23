import Conjectures.TriangleLogSaving.Jg04.Mass
namespace JgFour
open Finset
variable {b v w : ℕ} {d : ℕ → ℝ}
def merge (v w : ℕ) :=
  if v &&& w = 0 then v ||| w else if v &&& w = w then uDiff v w else 0
def piece (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::t => if i < 175 ∧ cKeep b i = true then merge (uM i) (piece b t) else 0
def nullPts (b z : ℕ) := ∀ d, van (cFamily b) d → ∀ i ∈ uSet z, d i = 0
abbrev Recipes := List (ℕ × List ℕ)
def recover (b : ℕ) : Recipes → ℕ
  | [] => 0
  | (i,T)::L =>
    let r := recover b L
    if i < 179 ∧ uDiff (piece b T) r = 2^i then r ||| 2^i else r

theorem mask0 : uSet 0 = ∅ := by simp [uSet]
theorem zs0 : zeroSum b 0 := by intro d _;rw [mask0,sum_empty]
theorem mergeZero (hv : zeroSum b v) (hw : zeroSum b w) : zeroSum b (merge v w) := by
  unfold merge
  split
  · next h =>
      have a : Disjoint (uSet v) (uSet w) := disjoint_iff_inter_eq_empty.mpr
        (by rw [← uAnd,h,mask0])
      intro d hd
      rw [uOr,sum_union a,hv d hd,hw d hd,zero_add]
  split
  · next h =>
      have a : uSet w ⊆ uSet v := by
        intro x hx
        have e := uAnd v w
        rw [h] at e
        exact (mem_inter.mp (e ▸ hx : x ∈ uSet v ∩ uSet w)).1
      intro d hd
      rw [uMinus]
      have f := sum_sdiff a (f:=d)
      rw [hv d hd,hw d hd,add_zero] at f
      exact f
  exact zs0
theorem pieceZero (b : ℕ) (L : List ℕ) : zeroSum b (piece b L) := by
  induction L with
  | nil => exact zs0
  | cons i t ih =>
    rw [piece]
    split
    · next h => exact mergeZero (oldZero h.1 h.2) ih
    exact zs0

theorem stripZero (hv : zeroSum b v) (hw : nullPts b w) : zeroSum b (uDiff v w) := by
  intro d hd
  have a : ∑ i ∈ uSet v ∩ uSet w, d i = 0 :=
    sum_eq_zero (fun i hi => hw d hd i (mem_inter.mp hi).2)
  have e := sum_inter_add_sum_sdiff (uSet v) (uSet w) d
  rw [a,zero_add,hv d hd] at e
  rw [uMinus]
  exact e

theorem recoverZero (b : ℕ) (L : Recipes) : nullPts b (recover b L) := by
  induction L with
  | nil => intro d hd i hi;rw [recover,mask0] at hi;exact False.elim (notMem_empty _ hi)
  | cons a L ih =>
    rcases a with ⟨i,T⟩
    simp only [recover]
    split
    · next e =>
      intro d hd x hx
      rw [uOr,uSingle e.1] at hx
      rcases mem_union.mp hx with h|h
      · exact ih d hd x h
      have f := stripZero (pieceZero b T) ih d hd
      rw [e.2,uSingle e.1,sum_singleton] at f
      rwa [mem_singleton.mp h]
    exact ih

theorem matchZero (hz : nullPts b w) {L : List ℕ}
    (e : uDiff v w = uDiff (piece b L) w) : zeroSum b v := by
  intro d hd
  have f := stripZero (pieceZero b L) hz d hd
  rw [← e,uMinus] at f
  have a : ∑ i ∈ uSet v ∩ uSet w, d i = 0 :=
    sum_eq_zero (fun i hi => hz d hd i (mem_inter.mp hi).2)
  rw [← sum_inter_add_sum_sdiff (uSet v) (uSet w) d,a,f,zero_add]
end JgFour
