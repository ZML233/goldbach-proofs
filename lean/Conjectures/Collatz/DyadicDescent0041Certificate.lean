-- Affine orbit method of Polson and Sokolov, VadimSokolov/collatz,
-- lean/CollatzProved.lean. Independent proof by tracking both coefficients.
namespace Conjectures.Collatz.DyadicDescent0041Certificate_aux

def step (x : Nat) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def orbit (k n : Nat) : Nat := Nat.rec n (fun _ y => step y) k

-- An even slope fixes the parity for every parameter q.
theorem affine_step (a b q : Nat) :
    step (a + 2 * b * q) =
      step a + (if a % 2 = 0 then b else 3 * b) * q := by
  unfold step
  rw [Nat.mul_assoc]
  split <;> split <;> (try rw [Nat.mul_assoc]) <;> omega

-- Record the current affine value and exclude a strict drop at all earlier times.
def Trace (n q k a b : Nat) : Prop :=
  orbit k n = a + b * q ∧ ∀ i, i < k → n ≤ orbit i n

theorem Trace.advance {n q k a : Nat} (b : Nat) (h : Trace n q k a (2 * b))
    (lower : n ≤ a + 2 * b * q) :
    Trace n q (k + 1) (step a) (if a % 2 = 0 then b else 3 * b) := by
  constructor
  · exact (congrArg step h.1).trans (affine_step a b q)
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact h.2 i lt
    · exact Nat.le_trans lower (Nat.le_of_eq h.1.symm)

end Conjectures.Collatz.DyadicDescent0041Certificate_aux

open Conjectures.Collatz.DyadicDescent0041Certificate_aux in
theorem Conjectures.Collatz.DyadicDescent0041Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 2203+4096*q; F 12 n = 1177+2187*q ∧ F 12 n < n ∧ (∀ i : Nat, i < 12 → n ≤ F i n)) := by
  intro T F q n
  have h0 : Trace n q 0 2203 4096 := ⟨rfl, by intro i hi; omega⟩
  have h1 : Trace n q 1 3305 6144 := h0.advance 2048 (by omega)
  have h2 : Trace n q 2 4958 9216 := h1.advance 3072 (by omega)
  have h3 : Trace n q 3 2479 4608 := h2.advance 4608 (by omega)
  have h4 : Trace n q 4 3719 6912 := h3.advance 2304 (by omega)
  have h5 : Trace n q 5 5579 10368 := h4.advance 3456 (by omega)
  have h6 : Trace n q 6 8369 15552 := h5.advance 5184 (by omega)
  have h7 : Trace n q 7 12554 23328 := h6.advance 7776 (by omega)
  have h8 : Trace n q 8 6277 11664 := h7.advance 11664 (by omega)
  have h9 : Trace n q 9 9416 17496 := h8.advance 5832 (by omega)
  have h10 : Trace n q 10 4708 8748 := h9.advance 8748 (by omega)
  have h11 : Trace n q 11 2354 4374 := h10.advance 4374 (by omega)
  have h12 : Trace n q 12 1177 2187 := h11.advance 2187 (by omega)
  exact ⟨h12.1, Nat.lt_of_le_of_lt (Nat.le_of_eq h12.1) (by omega), h12.2⟩
