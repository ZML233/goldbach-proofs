import Conjectures.TriangleLogSaving.Jg01.FourCore

namespace Conjectures.TriangleLogSaving.Jg01Four
def Slice (x : ℕ) (buf : Array ℕ) (start len : ℕ) : Prop :=
  ∀ j : Fin len, checkAt x (start+j.val) buf[start+j.val]! = true

theorem sliceJoin {x a n m : ℕ} {buf : Array ℕ} (h : Slice x buf a n)
    (h' : Slice x buf (a+n) m) : Slice x buf a (n+m) := by
  intro j
  by_cases hj : j.val < n
  · exact h ⟨j.val,hj⟩
  · let k : Fin m := ⟨j.val-n,by have := j.isLt; omega⟩
    have eq : a+n+k.val = a+j.val := by dsimp [k]; omega
    simpa only [eq] using h' k

theorem fullRow {x : ℕ} {buf : Array ℕ} (h : Slice x buf 0 175) : GoodBlock x 1 := by
  apply checkedBlock x 1 buf
  intro q j
  have eq : q.val = 0 := by omega
  simpa [eq] using h j

theorem blockJoin {x n m : ℕ} (h : GoodBlock x n)
    (h' : GoodBlock (x+n) m) : GoodBlock x (n+m) := by
  intro a l u
  if hc : a < x+n then exact h a l hc
  else exact h' a (by omega) (by omega)
end Conjectures.TriangleLogSaving.Jg01Four
