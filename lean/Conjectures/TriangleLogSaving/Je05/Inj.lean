import Conjectures.TriangleLogSaving.Je05.Basic

namespace Je05
open Finset

def chkInj : Bool := (List.range 173).all fun i => (List.range 173).all fun j =>
  i == j || (cl i).any (fun x => !(cl j).contains x)

def chkLen : Bool := (List.range 173).all fun i => decide ((cl i).length ≤ 3)

theorem chkInj_ok : chkInj = true := by decide +kernel
theorem chkLen_ok : chkLen = true := by decide +kernel

lemma cellT_inj {i j : ℕ} (hi : i < 173) (hj : j < 173) (h : cellT i = cellT j) : i = j := by
  have c := chkInj_ok
  unfold chkInj at c
  rw [List.all_eq_true] at c
  have c1 := c i (List.mem_range.2 hi)
  rw [List.all_eq_true] at c1
  have c2 := c1 j (List.mem_range.2 hj)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.not_eq_true'] at c2
  rcases c2 with c2 | ⟨x, hx, hxj⟩
  · exact c2
  · exfalso
    have hxj' : x ∈ cl j := by
      rw [← mem_cellT, ← h, mem_cellT]
      exact hx
    rw [← List.contains_iff_mem] at hxj'
    rw [hxj] at hxj'
    exact Bool.false_ne_true hxj'

lemma cellT_card {i : ℕ} (hi : i < 173) : (cellT i).card ≤ 3 := by
  have c := chkLen_ok
  unfold chkLen at c
  rw [List.all_eq_true] at c
  have c1 := c i (List.mem_range.2 hi)
  rw [decide_eq_true_eq] at c1
  exact (List.toFinset_card_le _).trans c1

end Je05
