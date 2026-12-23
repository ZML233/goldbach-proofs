import Conjectures.TriangleLogSaving.Jg04.Incidence
namespace JgFour
open Finset
open scoped Classical
def signed (U : Pt) (d : ℕ → ℝ) := ∑ x ∈ uD, if x ∈ U then -d x else d x
def van (F : Fam) (d : ℕ → ℝ) := ∀ U ∈ F, signed U d = 0
def acts (F : Fam) (U : Pt) := ∃ d, van F d ∧ signed U d ≠ 0
def zeroSum (b v : ℕ) := ∀ d, van (cFamily b) d → ∑ x ∈ uSet v, d x = (0:ℝ)
variable {b v w i x : ℕ} {d : ℕ → ℝ}

set_option maxHeartbeats 6000000 in
theorem parentsChecked :
    (List.range 175).all (fun j => !uOK j ||
     ((List.range 35).filter fun r => (uM r).testBit j).length == 3) = true := by
  decide +kernel

theorem parents (hx : x ∈ uD) :
    ((range 35).filter fun i => x ∈ uRow i).card = 3 := by
  have h := uOKD.mp hx
  have e := List.all_eq_true.mp parentsChecked x (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hx).1))
  simp only [h.2,Bool.not_true,Bool.false_or,beq_iff_eq] at e
  have a : (range 35).filter (fun i => x ∈ uRow i) =
      ((List.range 35).filter fun i => (uM i).testBit x).toFinset := by
    ext
    simp [uRow,uSetMem,h.1]
  rw [a,List.toFinset_card_of_nodup (List.nodup_range.filter _),e]

theorem oldMem (h : i < 175) (k : cKeep b i = true) : uRow i ∈ cFamily b :=
  mem_image_of_mem uRow (cKeepOK.mpr ⟨h,k⟩)

theorem allZero (hd : van (cFamily b) d) : ∑ x ∈ uD, d x = 0 := by
  have s : ∑ i ∈ range 35, signed (uRow i) d = 0 := by
    apply sum_eq_zero
    intro i hi
    exact hd _ (oldMem ((mem_range.mp hi).trans (by decide)) (by simp [cKeep,mem_range.mp hi]))
  unfold signed at s
  rw [sum_comm] at s
  have p (j : ℕ) (hj : j ∈ uD) :
      (∑ i ∈ range 35, if j ∈ uRow i then -d j else d j) = 29 * d j := by
    calc
      _ = ∑ i ∈ range 35, (d j - 2 * (if j ∈ uRow i then d j else 0)) := by
        apply sum_congr rfl
        intro i _
        split <;> ring
      _ = _ := by
        rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,parents hj,card_range]
        norm_num
        ring
  rw [sum_congr rfl p,← mul_sum] at s
  exact (mul_eq_zero.mp s).resolve_left (by norm_num)

theorem signedEq {U : Pt} (sub : U ⊆ uD) (hd : van (cFamily b) d) :
    signed U d = -2 * ∑ x ∈ U, d x := by
  have e : uD.filter (fun x => x ∈ U) = U := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  calc
    _ = ∑ i ∈ uD, (d i - 2 * (if i ∈ U then d i else 0)) := by
      apply sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,← sum_filter,e,allZero hd]
      ring

theorem oldZero (h : i < 175) (k : cKeep b i = true) : zeroSum b (uM i) := by
  intro d hd
  have f := hd _ (oldMem h k)
  rw [signedEq (uSub sites i h) hd] at f
  exact (mul_eq_zero.mp f).resolve_left (by norm_num)

theorem ineffective {U : Pt} (h : zeroSum b v) (s : U ⊆ uD)
    (e : uSet v = U ∨ uSet v = uD \ U) : ¬ acts (cFamily b) U := by
  rintro ⟨d,hd,ne⟩
  apply ne
  rw [signedEq s hd]
  have z := h d hd
  rcases e with e|e
  · rw [e] at z
    rw [z,mul_zero]
  rw [e] at z
  have a := sum_sdiff s (f:=d)
  rw [allZero hd,z,zero_add] at a
  rw [a,mul_zero]
end JgFour

