import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Order.Monotone.Basic

namespace Sweep

abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def tick {k : ℕ} (T : Fin k → Bool → Option (Bool × Bool × Fin k)) (z : Z k) :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s, z.2.1 + (if r then 1 else -1 : ℤ),
      fun i => if i = z.2.1 then b else z.2.2 i)

/-- Simulate one whole interval. A state change is harmless on the last copy. -/
theorem block {k : ℕ} {T : Fin k → Bool → Option (Bool × Bool × Fin k)}
    {q s : Fin k} {a b d : Bool} (rule : T q a = some (b,d,s))
    (R : ℕ → Option (Z k)) (step : ∀ j, R (j+1) = (R j).bind (tick T))
    (u m : ℕ) (l r : ℤ) (f : ℤ → Bool)
    (hm : (m : ℤ) = r-l) (hp : 0 < m) (same : 1 < m → s=q)
    (read : ∀ i, l ≤ i → i < r → f i = a)
    (start : R u = some (q,(if d then l else r-1),f)) :
    R (u+m) = some (s,(if d then r else l-1),
      fun i => if l ≤ i ∧ i < r then b else f i) := by
  classical
  let pos (j : ℕ) : ℤ := if d then l+j else r-1-j
  let written (j : ℕ) (i : ℤ) : Prop :=
    if d then l ≤ i ∧ i < l+j else r-j ≤ i ∧ i < r
  let tape (j : ℕ) (i : ℤ) := if written j i then b else f i
  have trace (j : ℕ) (hj : j ≤ m) :
      R (u+j) = some ((if j=0 then q else s),pos j,tape j) := by
    induction j with
    | zero =>
      have he : tape 0 = f := by
        funext i
        have hn : ¬ written 0 i := by unfold written; split <;> omega
        exact if_neg hn
      rw [he]
      simpa [pos] using start
    | succ j ih =>
      have hq : (if j=0 then q else s) = q := by split; rfl; exact same (by omega)
      have hi : l ≤ pos j ∧ pos j < r := by unfold pos; split <;> omega
      have hn : ¬ written j (pos j) := by
        unfold written pos
        cases d <;> simp <;> omega
      have ht : tape j (pos j) = a := (if_neg hn).trans (read _ hi.1 hi.2)
      have hnext : pos j + (if d then 1 else -1 : ℤ) = pos (j+1) := by
        unfold pos
        cases d <;> simp <;> omega
      have hw : (fun i => if i = pos j then b else tape j i) = tape (j+1) := by
        funext i
        have e : written (j+1) i ↔ i=pos j ∨ written j i := by
          unfold written pos
          cases d <;> simp <;> omega
        unfold tape
        simp only [e]
        by_cases hi : i = pos j <;> simp [hi]
      rw [Nat.add_succ,step,ih (by omega),hq]
      simp only [Option.bind_some,tick,ht,rule,Option.map_some,hnext,hw, Nat.succ_ne_zero, ite_false]
  have hp' : pos m = if d then r else l-1 := by unfold pos; cases d <;> simp <;> omega
  have hw : tape m = fun i => if l ≤ i ∧ i < r then b else f i := by
    funext i
    have e : written m i ↔ l ≤ i ∧ i < r := by unfold written; split <;> omega
    simp only [tape,e]
  simpa only [if_neg hp.ne',hp',hw] using trace m le_rfl

end Sweep
