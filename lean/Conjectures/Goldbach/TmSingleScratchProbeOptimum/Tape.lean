import Conjectures.Goldbach.TmSingleScratchProbeOptimum.Trace

namespace Scratch

def tape (r : ℕ) (b : Bool) (t : ℕ) (i : ℤ) :=
  if i = 1 ∧ 1 < t ∧ t < 2*r then true else f r b i

variable {r k : ℕ} {b : Bool} {t : ℕ}

theorem tape_out (hr : 5 ≤ r) (ht : t < r) :
    (fun i : ℤ => if i = t then decide (t = 1) else tape r b t i) =
      tape r b (t+1) := by
  funext i
  unfold tape f
  by_cases z : t = 1
  · simp only [decide_eq_true z]
    split_ifs <;> first | rfl | omega
  · simp only [decide_eq_false z]
    split_ifs <;> first | rfl | omega

theorem tape_turn (hr : 5 ≤ r) :
    (fun i : ℤ => if i = r then b else tape r b r i) = tape r b (r+1) := by
  funext i; unfold tape f; split_ifs <;> first | rfl | omega

theorem tape_back (hr : 5 ≤ r) (ht : r < t) (hh : t < 2*r) :
    (fun i : ℤ => if i = (↑(2*r-t : ℕ) : ℤ) then false else tape r b t i) =
      tape r b (t+1) := by
  funext i; unfold tape f; split_ifs <;> first | rfl | omega

theorem step_rule {M : Machine k} {q p : Fin k} {x y : ℤ} {g j : ℤ → Bool} {w d : Bool}
    (a : read M q (g x) = some (w,d,p))
    (h : x + (if d then 1 else -1) = y)
    (u : (fun i => if i = x then w else g i) = j) :
    step M (q,x,g) = some (p,y,j) := by
  dsimp only [step]
  rw [a]; simp only [Option.map_some,h,u]

end Scratch
