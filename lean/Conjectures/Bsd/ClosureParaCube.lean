import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
theorem Conjectures.Bsd.ClosureParaCube : (by classical exact ∀ {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℝ V] {f : G → V} (h : ∀ x y : G, f (x + y) + f (x - y) = (2 : ℝ) • (f x + f y)) (x y z : G), f (x + y + z) = f (x + y) + f (x + z) + f (y + z) - f x - f y - f z) := by
  intro G V _ _ _ f h x y z
  have ha := h (x+y) z
  have hb := h (x+z) y
  have hc := h x (y-z)
  have hd := h y z
  rw [show x+z+y=x+y+z by abel] at hb
  rw [show x+(y-z)=x+y-z by abel,show x-(y-z)=x+z-y by abel] at hc
  calc
    _ = (1/2:ℝ) • ((f (x+y+z)+f (x+y-z)) + (f (x+y+z)+f (x+z-y)) -
          (f (x+y-z)+f (x+z-y))) + ((f (y+z)+f (y-z)) - (2:ℝ) • (f y + f z)) := by
        rw [hd, sub_self, add_zero]
        module
    _ = _ := by rw [ha,hb,hc]; module
