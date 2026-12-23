import Mathlib
import Conjectures.Collatz.ResidueBlock0071Sharp

namespace CollatzInterval

/-- A predicate and a count measured together over a dyadic interval. -/
def survey (ok hit : ℕ → Bool) (k : ℕ) : ℕ → Bool × ℕ :=
  Nat.rec (motive := fun _ => ℕ → Bool × ℕ)
    (fun n => (ok n, if hit n then 1 else 0))
    (fun j t n =>
      let l := t n
      let r := t (n + 2 ^ j)
      (l.1 && r.1, l.2 + r.2)) k

theorem survey_spec (ok hit : ℕ → Bool) (k b : ℕ) :
    ((survey ok hit k b).1 = true ↔ ∀ n, b ≤ n → n < b + 2^k → ok n = true) ∧
    (survey ok hit k b).2 =
      ((List.range (2^k)).filter fun i => hit (b+i)).length := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero]
    change (ok b = true ↔ _) ∧ (if hit b then 1 else 0) = _
    constructor
    · exact ⟨fun h n hl hu => by rwa [show n = b by omega],fun h => h b le_rfl (by omega)⟩
    · rw [show List.range 1 = [0] from rfl]
      cases he : hit b <;> simp [he]
  | succ k ih =>
    change (( (survey ok hit k b).1 && (survey ok hit k (b + 2^k)).1 ) = true ↔ _) ∧
      (survey ok hit k b).2 + (survey ok hit k (b + 2^k)).2 = _
    rw [pow_succ, Nat.mul_two, Bool.and_eq_true, (ih b).1, (ih (b+2^k)).1,
        (ih b).2, (ih (b+2^k)).2, List.range_add, List.filter_append, List.length_append,
        List.filter_map, List.length_map]
    constructor
    · constructor
      · rintro ⟨l,r⟩ n hn ht
        by_cases h : n < b + 2^k
        · exact l n hn h
        · exact r n (by omega) (by omega)
      · exact fun h => ⟨fun n hn ht => h n hn (by omega), fun n hn ht => h n (by omega) (by omega)⟩
    · simp only [Function.comp_def,Nat.add_assoc]

theorem valid_count (ok hit : ℕ → Bool) (k b h z : ℕ)
    (upper : h + 1 = b + 2^k)
    (test : survey ok hit k b = (true,z)) :
    (∀ n, b ≤ n → n ≤ h → ok n = true) ∧
      ((List.range (2^k)).filter fun i => hit (b+i)).length = z := by
  have e := survey_spec ok hit k b
  rw [test] at e
  exact ⟨fun n hn ht => e.1.mp rfl n hn (by omega),e.2.symm⟩

end CollatzInterval

namespace CollatzInterval
open CollatzClock CollatzBlocks

def time (n : ℕ) : ℕ := (eval n).2.1 + (eval n).2.2

def within (rise fall n : ℕ) : Bool :=
  decide ((eval n).1 = 1 ∧ (eval (n+1)).1 = 1 ∧
    time (n+1) ≤ time n + rise ∧ time n ≤ time (n+1) + fall)

def equalTime (n : ℕ) : Bool := time n == time (n+1)

/-- The window includes its right endpoint as a start. The last comparison
uses the next integer, even when that integer belongs to another block. -/
theorem certify (k base top rise fall x y w t z : ℕ)
    (upper : top+1 = base + 2^k)
    (test : survey (within rise fall) equalTime k base = (true,z))
    (down : time x = time y + fall)
    (up : time w = time t + rise) :
    let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then
      (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
    let run := fun fuel n : Nat =>
      Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel
    let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2
    let A := fun n : Nat => H (n+1) ≤ H n + rise ∧ H n ≤ H (n+1) + fall
    (∀ n : Nat, base ≤ n → n ≤ top → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧
      H x = H y + fall ∧ H w = H t + rise ∧
      ((List.range (2^k)).filter (fun i => H (base+i) == H (base+i+1))).length = z := by
  have h := valid_count _ _ k base top z upper test
  have a := h.1
  have b := h.2
  simp only [within, equalTime, time, eval_eq, decide_eq_true_eq] at a b down up
  generalize (500 : ℕ) = fuel at a down up b ⊢
  exact ⟨a,down,up,b⟩

end CollatzInterval


theorem Conjectures.Collatz.AdjacentWindows0149Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 199 ∧ H n ≤ H (n+1) + 230; (∀ n : Nat, 305153 ≤ n → n ≤ 307200 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 305791 = H 305792 + 230 ∧ H 306919 = H 306918 + 199 ∧ ((List.range 2048).filter (fun i => H (305153+i) == H (305153+i+1))).length = 973) := by
  exact CollatzInterval.certify 11 305153 307200 199 230 305791 305792 306919 306918 973
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
