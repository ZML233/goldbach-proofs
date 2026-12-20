import Mathlib

namespace FNSBridge

def traceSum {q : ℕ} [NeZero q] (a b : ZMod q) : ℤ :=
  ∑ x : ZMod q, let t := x^3 + 3*b*x - 2*a
                 if t = 0 then 0 else if t^(q/2) = 1 then 1 else -1

def Allowed (q : ℕ) [NeZero q] (residues : List ℕ) (c : ℤ) : Prop :=
  (c : ZMod q).val ∈ residues

instance (q : ℕ) [NeZero q] (rs : List ℕ) (c : ℤ) : Decidable (Allowed q rs c) :=
  inferInstanceAs (Decidable ((c : ZMod q).val ∈ rs))

abbrev Row {q : ℕ} [NeZero q] (p : ℕ) [NeZero p] (k : ℕ)
    (rs : List ℕ) (x y : ZMod q) : Prop :=
  (traceSum x y : ZMod p)^2 = ((q : ZMod p)+1)^2 →
    ∀ z : ZMod q, (x^2 + y^3)^k = (z^p)^k → z.val ∈ rs

def Plane17 (q k : ℕ) [NeZero q] (rs : List ℕ) : Prop :=
  (∀ d : ZMod q, d ≠ 0 → (d^6)^k = 1) ∧
  (∀ t : ZMod q, Row 17 k rs t 0) ∧
  (∀ t : ZMod q, Row 17 k rs 0 t) ∧
  (∀ t : ZMod q, Row 17 k rs t t)

end FNSBridge
