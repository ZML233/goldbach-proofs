import Mathlib.NumberTheory.Primorial

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Exact integer certificates for the spectral inequality. The
parameters e, f give a lower bound (e-f)/8 on the binary logarithm
of a ratio of products. The parameter b bounds the overhead in
eighths of a bit. All subsequent comparisons are scaled by 8000.
-/
namespace Neighbours.Sieve

def boost (p : ℕ) := cond ((p == 2) || (p == 3) || (p == 5) || (p == 7) ||
  (p == 11) || (p == 13) || (p == 17) || (Nat.gcd p 510510 == 1)) p 1

def costFast (m : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 1 (fun n w => Nat.mul (Nat.mul w (Nat.succ n)) (boost (Nat.succ n))) m

def factorD (m i : ℕ) := 64*(m^2+4*(m^2+4*i^2-4*m*i))

def radiusD (m k : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 1 (fun i w => Nat.mul w (factorD m i)) k

def baseBits (m : ℕ) : ℕ := if m+1 ≤ 28 then 30 else 19

def cardHi (m e : ℕ) := 16000*(m+1)+693*e
def cardLo (d f : ℕ) := 694*f+16000*(d-1)
def cardMass (m d : ℕ) := 27104*m+1125*d^2
def cardLoss (b : ℕ) := 8000+694*b
def cardH (m : ℕ) := 5544*baseBits m

def certified (m d e f b : ℕ) : Prop :=
  14 ≤ d ∧
  costFast m ^ 8 ≤ 2^b ∧
  2^e * (radiusD m (m+1))^8 ≤ 2^f * ((9*m*d^2)^(m+1))^8 ∧
  cardLo d f < cardHi m e ∧
  8000*(d-1) + cardLoss b < (m-1)*cardH m ∧
  cardMass m d * cardLoss b + 8000*(d-1)*(cardMass m d+11760*(2*m)) +
    cardH m * cardLo d f * (2*m) <
  cardH m * cardHi m e * (2*m) + 8000*31440*d*(2*m)

instance (m d e f b : ℕ) : Decidable (certified m d e f b) := by
  unfold certified
  infer_instance

def covered (m : ℕ) := ∃ d e f b : ℕ, certified m d e f b

end Neighbours.Sieve
