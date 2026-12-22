import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

namespace Inward
abbrev State := Fin 18
abbrev Tape := ℤ → Bool
abbrev Z := State × ℤ × Tape
abbrev Table := State → Bool → Option (Bool × Bool × State)
abbrev act (v r : Bool) (s : State) := some (v,r,s)
def mark (f : Tape) (x : ℤ) (v : Bool) : Tape := fun i => if i = x then v else f i
def paint (f : Tape) (a b : ℤ) (v : Bool) : Tape :=
  fun i => if a ≤ i ∧ i < b then v else f i
def tick (T : Table) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), mark z.2.2 z.2.1 v)

def Leg (T : Table) (P : Z → Prop) (n : ℕ) (x y : Z) : Prop :=
  ∃ v : ℕ → Z, v 0 = x ∧ v n = y ∧
    ∀ i < n, tick T (v i) = some (v (i+1)) ∧ P (v i)

variable {T : Table} {P : Z → Prop} {n m : ℕ} {x y z : Z}

theorem Leg.zero (T : Table) (P : Z → Prop) (x : Z) : Leg T P 0 x x :=
  ⟨fun _ => x, rfl, rfl, by simp⟩

theorem Leg.one (h : tick T x = some y) (hp : P x) : Leg T P 1 x y := by
  refine ⟨fun i => if i = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨h, hp⟩

theorem Leg.trans (h : Leg T P n x y) (g : Leg T P m y z) : Leg T P (n+m) x z := by
  obtain ⟨v,hx,hv,h⟩ := h
  obtain ⟨w,hw,hz,g⟩ := g
  let u := fun i => if i ≤ n then v i else w (i-n)
  have l (i : ℕ) (hi : i ≤ n) : u i = v i := ite_eq_left hi
  have r (i : ℕ) : u (n+i) = w i := by
    by_cases hi : i = 0
    · subst i; simpa [hw] using (l n le_rfl).trans hv
    · simp [u, show ¬ n+i ≤ n by omega]
  refine ⟨u,(l 0 (by omega)).trans hx,(r m).trans hz,?_⟩
  intro i hi
  by_cases a : i < n
  · rw [l i (by omega), l (i+1) (by omega)]
    exact h i a
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
    rw [r, Nat.add_assoc, r]
    exact g k (by omega)

theorem Leg.reduce {R : Z → Prop} (h : Leg T P n x y) (f : ∀ q, P q → R q) :
    Leg T R n x y := by
  obtain ⟨v,a,b,h⟩ := h
  exact ⟨v,a,b,fun i hi => ⟨(h i hi).1, f _ (h i hi).2⟩⟩

variable {s s' : State} {a b v d : Bool} {f : Tape} {i : ℤ}

theorem step (rule : T s a = act v d s') (read : f i = a) :
    tick T (s,i,f) = some (s',i + (if d then 1 else -1 : ℤ),mark f i v) := by
  simp only [tick,read,rule,act]
  rfl

theorem single (rule : T s a = act v d s') (read : f i = a) (ok : P (s,i,f)) :
    Leg T P 1 (s,i,f) (s',i + (if d then 1 else -1 : ℤ),mark f i v) :=
  Leg.one (step rule read) ok

theorem left (rule : T s a = act v false s) (f : Tape) (i : ℤ) (n : ℕ)
    (read : ∀ l, i - n < l → l ≤ i → f l = a)
    (ok : ∀ l (g : Tape), i - n < l → l ≤ i → g l = a → P (s,l,g)) :
    Leg T P n (s,i,f) (s,i-n,paint f (i-n+1) (i+1) v) := by
  induction n generalizing i f with
  | zero =>
    have eq : paint f (i-↑(0:ℕ)+1) (i+1) v = f := by funext l; simp [paint]
    rw [eq, Nat.cast_zero, sub_zero]
    exact Leg.zero _ _ _
  | succ n ih =>
    have h := read i (by omega) le_rfl
    have A := single rule h (ok i f (by omega) le_rfl h)
    have B := ih (mark f i v) (i + -1)
      (fun l hl hu => by rw [mark, ite_eq_right (show l ≠ i by omega)]; exact read _ (by omega) (by omega))
      (fun l g hl hu hg => ok _ _ (by omega) (by omega) hg)
    have eq : paint (mark f i v) (i + -1 - n + 1) (i + -1 + 1) v =
        paint f (i-↑(n+1)+1) (i+1) v := by
      funext l; unfold paint mark; split_ifs <;> first | rfl | omega
    rw [eq, show i + -1 - n = i-↑(n+1) by omega] at B
    have ab := A.trans B
    rw [Nat.add_comm 1 n] at ab
    exact ab

theorem right (rule : T s a = act v true s) (f : Tape) (i : ℤ) (n : ℕ)
    (read : ∀ l, i ≤ l → l < i+n → f l = a)
    (ok : ∀ l (g : Tape), i ≤ l → l < i+n → g l = a → P (s,l,g)) :
    Leg T P n (s,i,f) (s,i+n,paint f i (i+n) v) := by
  induction n generalizing i f with
  | zero =>
    have eq : paint f i (i+↑(0:ℕ)) v = f := by funext l; simp [paint]
    rw [eq, Nat.cast_zero, add_zero]
    exact Leg.zero _ _ _
  | succ n ih =>
    have h := read i le_rfl (by omega)
    have A := single rule h (ok i f le_rfl (by omega) h)
    have B := ih (mark f i v) (i + 1)
      (fun l hl hu => by rw [mark, ite_eq_right (show l ≠ i by omega)]; exact read _ (by omega) (by omega))
      (fun l g hl hu hg => ok _ _ (by omega) (by omega) hg)
    have eq : paint (mark f i v) (i+1) (i+1+n) v = paint f i (i+↑(n+1)) v := by
      funext l; unfold paint mark; split_ifs <;> first | rfl | omega
    rw [eq, show i + 1 + n = i+↑(n+1) by omega] at B
    have ab := A.trans B
    rw [Nat.add_comm 1 n] at ab
    exact ab

end Inward
