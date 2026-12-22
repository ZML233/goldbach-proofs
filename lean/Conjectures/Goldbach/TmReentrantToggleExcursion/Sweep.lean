import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.SplitIfs

namespace SweepTape

abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Machine (k : ℕ) := Fin k → Option (Move k) × Option (Move k)
variable {k r : ℕ} {ro : Bool}

def read (M : Machine k) (s : Fin k) (v : Bool) := if v then (M s).2 else (M s).1

def step (M : Machine k) (c : State k) : Option (State k) :=
  (read M c.1 (c.2.2 c.2.1)).map fun (w,d,q) =>
    (q,c.2.1 + (if d then 1 else -1),fun i => if i = c.2.1 then w else c.2.2 i)

theorem step_rule {M : Machine k} {i j : Fin k} {x y : ℤ} {f g : ℤ → Bool} {w d : Bool}
    (h : read M i (f x) = some (w,d,j)) (e : x + (if d then 1 else -1) = y)
    (a : (fun z => if z = x then w else f z) = g) :
    step M (i,x,f) = some (j,y,g) := by
  simp only [step,h,Option.map_some,e,a]

set_option maxHeartbeats 2000000 in
theorem sweep (hr : 0 < r) (M : Machine k) (F B : ℕ → Fin k) (f m g : ℤ → Bool)
    (h0 : m 0 = f 0) (h1 : g 0 = f 0)
    (he : ∀ x : ℤ, x < 0 ∨ r ≤ x → g x = f x)
    (ho : ∀ j : ℕ, j < r → read M (F j) (f j) = some (m j,true,F (j+1)))
    (ht : read M (F r) (f r) = some (f r,false,B (r-1)))
    (hb : ∀ j : ℕ, 0 < j → j < r → read M (B j) (m j) = some (g j,false,B (j-1)))
    (hf : ∀ j, 0 < j → j ≤ r → F j ≠ F 0)
    (hc : ∀ j, 0 < j → j < r → B j ≠ F 0) :
    ∃ z : ℕ → State k,
      z 0 = (F 0,0,f) ∧ z (2*r) = (B 0,0,g) ∧
      (∀ t, t < 2*r → step M (z t) = some (z (t+1))) ∧
      (∀ t, 0 < t → t < 2*r → (z t).1 ≠ F 0) ∧
      (∀ t, t ≤ 2*r → (z t).2.1 = if t ≤ r then (t : ℤ) else 2*(r : ℤ)-t) := by
  let u (t : ℕ) (x : ℤ) := if 0 ≤ x ∧ x < t then m x else f x
  let v (j : ℕ) (x : ℤ) := if 0 ≤ x ∧ x ≤ j then m x else g x
  let z (t : ℕ) : State k := if t ≤ r then (F t,t,u t) else (B (2*r-t),↑(2*r-t : ℕ),v (2*r-t))
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · have e : u 0 = f := by funext x; rw [show u 0 x = f x from if_neg (by omega)]
    simp [z,e]
  · have e : v 0 = g := by
      funext x; unfold v; split
      · have : x=0 := by omega
        subst x; exact h0.trans h1.symm
      · rfl
    simp [z,show ¬ 2*r ≤ r by omega,e]
  · intro t lt
    rcases lt_trichotomy t r with l|e|h
    · unfold z; rw [if_pos l.le,if_pos (by omega)]
      apply step_rule (w := m t) (d := true)
      · rw [show u t t = f t from if_neg (by omega)]; exact ho t l
      · simp
      · funext x; unfold u; split_ifs <;> first | rfl | omega | (subst x; rfl)
    · subst t
      unfold z; rw [if_pos le_rfl,if_neg (by omega),show 2*r-(r+1) = r-1 by omega]
      apply step_rule (w := f r) (d := false)
      · rw [show u r r = f r from if_neg (by omega)]; exact ht
      · simp only [Bool.false_eq_true,ite_false]; omega
      · funext x
        by_cases a : x = (r : ℤ)
        · subst x; unfold v; rw [if_pos rfl,if_neg (by omega),he _ (by omega)]
        rw [if_neg a]
        by_cases b : 0 ≤ x ∧ x < r
        · unfold u v; rw [if_pos b,if_pos (by omega)]
        · unfold u v; rw [if_neg b,if_neg (by omega),he _ (by omega)]
    · unfold z; rw [if_neg h.not_ge,if_neg (by omega),show 2*r-(t+1) = 2*r-t-1 by omega]
      apply step_rule (w := g ↑(2*r-t : ℕ)) (d := false)
      · rw [show v (2*r-t) ↑(2*r-t : ℕ) = m ↑(2*r-t : ℕ) from if_pos (by omega)]
        exact hb _ (by omega) (by omega)
      · simp only [Bool.false_eq_true,ite_false]; omega
      · funext x; unfold v; split_ifs <;> first | rfl | omega | (subst x; rfl)
  · intro t h lt; unfold z; split
    · exact hf _ h (by omega)
    · exact hc _ (by omega) (by omega)
  · intro t ht; unfold z; split <;> dsimp <;> omega
end SweepTape
