import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.ModEq
open Finset
namespace ShiftF
abbrev Tape := ℤ → Bool
abbrev Machine := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
abbrev Z := Fin 18 × ℤ × Tape
def act (v r : Bool) (p : Fin 18) := some (v,r,p)
def put (f : Tape) (x : ℤ) (v : Bool) : Tape := fun i => if i=x then v else f i
def tick (T : Machine) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (v,r,p) =>
    (p,z.2.1 + (if r then 1 else -1 : ℤ),put z.2.2 z.2.1 v)
def go (T : Machine) (z : Z) : ℕ → Z
  | 0 => z
  | i+1 => (tick T (go T z i)).getD z

def Runs (T : Machine) (w : ℕ → Z) :=
  ∀ i z, tick T (w i) = some z → w (i+1) = z
def Safe (T : Machine) (b : ℤ) (n : ℕ) (w : ℕ → Z) (i : ℕ) :=
  (tick T (w i) = some (w (i+1)) ∧ b ≤ (w i).2.1 ∧ (w i).2.1 ≤ b+n+1) ∧
  (w i).1 ≠ 14 ∧ ((w i).1 = 10 → (w i).2.2 (w i).2.1 = false)

def Path (T : Machine) (b : ℤ) (n : ℕ) (z z' : Z) (d : ℕ) :=
  ∀ w, Runs T w → ∀ t, w t = z →
    w (t+d) = z' ∧ ∀ i, t ≤ i → i < t+d → Safe T b n w i

variable {T : Machine} {b : ℤ} {n : ℕ}

theorem Path.thenP {x y z : Z} {d e : ℕ} (a : Path T b n x y d) (c : Path T b n y z e) :
    Path T b n x z (d+e) := by
  intro w hw t hx
  obtain ⟨hy,ok⟩ := a w hw t hx
  obtain ⟨hz,ok'⟩ := c w hw (t+d) hy
  refine ⟨by rw [← Nat.add_assoc];exact hz, ?_⟩
  intro i lo hi
  exact if h : i < t+d then ok i lo h else ok' i (by omega) (by omega)

theorem stay (x : Z) : Path T b n x x 0 := by
  intro w _ t h
  exact ⟨h, fun i hi hi' => by omega⟩

theorem one {p q : Fin 18} {x y : ℤ} {f g : Tape} {v r : Bool}
    (ha : T p (f x) = act v r q) (hy : y = x + (if r then 1 else -1 : ℤ))
    (hg : g = put f x v) (lo : b ≤ x) (hi : x ≤ b+n+1)
    (hp : p ≠ 14) (hc : p = 10 → f x = false) :
    Path T b n (p,x,f) (q,y,g) 1 := by
  intro w hw t h
  have step : tick T (w t) = some (q,y,g) := by
    rw [h]
    simp only [tick,ha,act,Option.map_some,hy,hg]
  have next := hw t _ step
  refine ⟨next,?_⟩
  intro i l u
  have : i=t := by omega
  subst i
  refine ⟨⟨by rw [next];exact step,?_⟩,?_⟩
  · rw [h];exact ⟨lo,hi⟩
  · rw [h];exact ⟨hp,hc⟩

theorem follow {z z' : Z} {d : ℕ} (w : ℕ → Z) (hw : w 0 = z) (he : w d = z')
    (ok : ∀ i < d, (tick T (w i) = some (w (i+1)) ∧ b ≤ (w i).2.1 ∧ (w i).2.1 ≤ b+n+1) ∧
         (w i).1 ≠ 14 ∧ (w i).1 ≠ 10) : Path T b n z z' d := by
  intro u hu t h
  have eu (i : ℕ) (hi : i ≤ d) : u (t+i) = w i := by
    induction i with
    | zero => rw [Nat.add_zero,h,hw]
    | succ i ih =>
      rw [← Nat.add_assoc]
      exact hu _ _ (by rw [ih (by omega)];exact (ok i hi).1.1)
  refine ⟨(eu d le_rfl).trans he,?_⟩
  intro j l r
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s,p,c⟩ := ok i (by omega)
  unfold Safe
  rw [Nat.add_assoc,eu i (by omega),eu (i+1) (by omega)]
  exact ⟨s,p,fun k => (c k).elim⟩

end ShiftF
