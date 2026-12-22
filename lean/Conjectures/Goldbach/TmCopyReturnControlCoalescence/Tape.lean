import Conjectures.Goldbach.TmCopyReturnControlCoalescence.Trace

namespace CopyBack

def tape (r l : ℕ) (b : Bool) (t : ℕ) (i : ℤ) :=
  if i = l then (if 2*r-l < t then b else false)
  else if 0 < i ∧ i < r ∧ i < t ∧ i ≤ 2*(r : ℤ)-t then true else f r b i

variable {r k l : ℕ} {b : Bool} {t : ℕ}

theorem tape_start (hl : l < r) : tape r l b 0 = f r b := by
  funext i; unfold tape f; split_ifs <;> first | rfl | omega

theorem tape_end (hp : 1 ≤ l) (hl : l < r) : tape r l b (2*r) = g r l b := by
  funext i; unfold tape g; split_ifs <;> first | rfl | omega

theorem tape_out (hl : l < r) (ht : t < r) :
    (fun i : ℤ => if i = t then decide (0 < t ∧ t ≠ l) else tape r l b t i) =
      tape r l b (t+1) := by
  funext i
  unfold tape f
  by_cases z : 0 < t ∧ t ≠ l
  · simp only [decide_eq_true z]
    split_ifs <;> first | rfl | omega
  · simp only [decide_eq_false z]
    split_ifs <;> first | rfl | omega

theorem tape_turn (hl : l < r) :
    (fun i : ℤ => if i = r then b else tape r l b r i) =
      tape r l b (r+1) := by
  funext i; unfold tape f; split_ifs <;> first | rfl | omega

theorem tape_back (hl : l < r) (ht : r < t) (hh : t < 2*r) :
    (fun i : ℤ => if i = (↑(2*r-t : ℕ) : ℤ) then (if 2*r-t = l then b else false)
      else tape r l b t i) = tape r l b (t+1) := by
  funext i; unfold tape f; split_ifs <;> first | rfl | omega

theorem step_rule {M : Machine k} {q p : Fin k} {x y : ℤ} {g j : ℤ → Bool} {w d : Bool}
    (a : read M q (g x) = some (w,d,p))
    (h : x + (if d then 1 else -1) = y)
    (u : (fun i => if i = x then w else g i) = j) :
    step M (q,x,g) = some (p,y,j) := by
  dsimp only [step]
  rw [a]; simp only [Option.map_some,h,u]

end CopyBack
