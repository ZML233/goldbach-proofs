import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.SplitIfs

namespace BitCache

abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Machine (k : ℕ) := Fin k → Option (Move k) × Option (Move k)
variable {k r : ℕ} {ro : Bool}

def read (M : Machine k) (s : Fin k) (v : Bool) := if v then (M s).2 else (M s).1

def step (M : Machine k) (c : State k) : Option (State k) :=
  (read M c.1 (c.2.2 c.2.1)).map fun (w,d,q) =>
    (q,c.2.1 + (if d then 1 else -1),fun i => if i = c.2.1 then w else c.2.2 i)

abbrev Word (m : ℕ) := Fin m → Bool
variable {m h d : ℕ}

def tape (d : ℕ) (v : Word m) (x : ℤ) :=
  decide (∃ i : Fin m, x = (d : ℤ) + 1 + (i.val : ℤ) ∧ v i = true)

theorem val (v : Word m) (i : Fin m) :
    tape d v (d + 1 + i.val : ℤ) = v i := by
  apply Bool.eq_iff_iff.mpr
  rw [tape,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,hv⟩
    exact (show i = j by omega).symm ▸ hv
  · intro h
    exact ⟨i,rfl,h⟩

def Works (h d k : ℕ) (M : Machine k) (start : Word m → Fin k)
    (ans : Fin k → Word m) (T : Word m → ℕ) :=
  (∃ (cache : Word m → Fin (2^h)) (init : Fin (2^h) → Fin k),
    ∀ v, start v = init (cache v)) ∧
  ∀ v : Word m, ∃ z : ℕ → State k,
    ((∀ t, t < T v → step M (z t) = some (z (t+1))) ∧ step M (z (T v)) = none) ∧
    z 0 = (start v,0,tape d v) ∧ (z (T v)).2 = (0,tape d v) ∧ ans (z (T v)).1 = v

theorem action {M : Machine k} {c d : State k} (e : step M c = some d) :
    ∃ v s, read M c.1 (c.2.2 c.2.1) = some (v,s,d.1) ∧
      d.2.1 = c.2.1 + (if s then 1 else -1) ∧
      ∀ i, i ≠ c.2.1 → d.2.2 i = c.2.2 i := by
  unfold step at e
  cases h : read M c.1 (c.2.2 c.2.1) with
  | none => rw [h] at e; contradiction
  | some p =>
    rcases p with ⟨v,s,j⟩
    rw [h] at e
    rw [← Option.some.inj e]
    exact ⟨v,s,rfl,rfl,fun i hi => if_neg hi⟩


theorem bound (M : Machine k) (z : ℕ → State k) (T : ℕ)
    (h : ∀ t, t < T → step M (z t) = some (z (t+1)))
    (h0 : (z 0).2.1 = 0) (he : (z T).2.1 = 0) (L : ℕ) (hT : T ≤ 2*L) :
    ∀ t, t ≤ T → (z t).2.1 ≤ L := by
  have move (t : ℕ) (ht : t < T) :
      (z (t+1)).2.1 = (z t).2.1 + 1 ∨ (z (t+1)).2.1 = (z t).2.1 - 1 := by
    obtain ⟨_,s,_,e,_⟩ := action (h t ht)
    cases s <;> simp at e <;> omega
  have fw (t : ℕ) (ht : t ≤ T) : (z t).2.1 ≤ t := by
    induction t with
    | zero => simp [h0]
    | succ t ih => specialize ih (by omega); have := move t ht; omega
  have bw (t : ℕ) (ht : t ≤ T) : (z t).2.1 ≤ (T : ℤ) - t := by
    induction ht using Nat.decreasingInduction with
    | self => simp [he]
    | of_succ t ht ih => have := move t ht; omega
  intro t ht; have := fw t ht; have := bw t ht; omega

end BitCache
