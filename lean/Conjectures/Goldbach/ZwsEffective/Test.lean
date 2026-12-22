import Conjectures.Goldbach.ZwsAllSpectral.SmallTable

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Test -/
section
namespace ChenQuant
open ChenEarly
def ones (n : Nat) : Nat := (1 <<< n)-1
def testPrimes (a n p : Nat) : Bool :=
  (p &&& struck a n (candidates 13000)) == 0
def cat (n p q : Nat) : Nat := (p &&& ones n) ||| (q <<< n)
def qmask (a n : Nat) : Nat := ones n ^^^ (ones n &&& struck a n (candidates 499))
def thin (h m : Nat) : Nat := m &&& (m >>> h)
def spreadMask (w h m : Nat) : Nat :=
  let c := thin h m
  c ||| (c <<< (w*h))
def spreadStep (w h m x : Nat) : Nat :=
  (x ||| (x <<< ((w-1)*h))) &&& spreadMask w h m
def spreadAux (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | j+1, m, x =>
    let h := 2^j
    spreadAux w j (spreadMask w h m) (spreadStep w h m x)
def branch (w : Nat) : Nat → Nat → Nat
  | 0,x =>
    let m := ones 8192
    spreadAux w 13 m (x &&& m)
  | j+1,x =>
    let n := 2^(j+13)
    branch w j (x &&& ones n) ||| ((branch w j (x >>> n)) <<< (w*n))
def spread (w k x : Nat) : Nat := branch w (k-13) x
def grid (w start size : Nat) : Nat := stripe w size <<< (w*start)
def weighted (k t p q n v : Nat) : Bool :=
  let w := k+2
  let top := 2^(k+1)
  let d := grid w (2^k-1) n
  ((spread w k p * spread w t q + (top-v)*d) &&& (top*d)) == top*d
def test (k t a p l u v : Nat) : Bool :=
  weighted k t p (qmask (l-a-2^k) (2^t)) (u-l) v
def bounds (k t a l u v e : Nat) : Prop :=
  13 ≤ k ∧ k ≤ t ∧ u-l+2^k ≤ 2^t ∧
  0 < a ∧ 2*(a+2^k) ≤ l ∧ u ≤ 4*a ∧ u ≤ 659500001 ∧
  v ≤ 2^(k+1) ∧ 1 ≤ e ∧ 2^e ≤ 2*l ∧
  2000000*u < 74 * (693*e)^2 * v
instance (k t a l u v e : Nat) : Decidable (bounds k t a l u v e) := by
  unfold bounds
  infer_instance
end ChenQuant
end
