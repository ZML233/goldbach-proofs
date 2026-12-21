import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Adapted from L2c (d48a8dcf) for a fifth marked band and its reward.
-/
section
namespace LC4
def endpoints : Array ℕ := #[700, 1080, 1930, 2390, 3328, 3600, 10000]
def slots (v : List ℕ) := ([0,1,2,3,4,5] : List ℕ).flatMap fun i =>
  List.replicate (v[i]?.getD 0) i

end LC4
open LC4
namespace L4Occ.Pack
def bot (n j : ℕ) := n * (endpoints[j]?.getD 0) / 10000
def hi (n j : ℕ) := n * (endpoints[j+1]?.getD 0)
def code (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => code b f r + f r * b^r


def lowerCost (v : List ℕ) : ℕ :=
  700 * (v[0]?.getD 0) + 1080 * (v[1]?.getD 0) + 1930 * (v[2]?.getD 0) +
  2390 * (v[3]?.getD 0) + 3328 * (v[4]?.getD 0) + 3600 * (v[5]?.getD 0)

def gain (a b c d : ℕ) : ℕ :=
  48 + 30*a.choose 2 + 21*a*b + 15*a*c + 9*a*d + 12*b.choose 2 + 6*b*c

def loss (a b c d : ℕ) : ℕ :=
  39*a + 30*b + 24*c + 18*d + 21*a.choose 3 + 12*a.choose 2*b +
    8*a.choose 2*c + 6*a*b.choose 2

def coeff (v : List ℕ) : ℕ :=
  if lowerCost v < 10000 then
    let a := v[0]?.getD 0
    let b := v[1]?.getD 0
    let c := v[2]?.getD 0
    let d := v[3]?.getD 0
    gain a b c d - (loss a b c d + 9 * (v[4]?.getD 0))
  else 0

def fixed (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else
    if i = 3 then f 3 else if i = 4 then f 4 else if i = 5 then f 5 else f i

def comps : ℕ → ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (List ℕ))
    (fun t => if t = 0 then [[]] else [])
    (fun _ prev t => (List.range (t+1)).flatMap fun k => (prev (t-k)).map (k :: ·))


namespace Dense
def S : ℕ := 1000000000
def base (d : ℕ) := (2^64 : ℕ) ^ (d+1)
def w (n j k : ℕ) := if bot n j ≤ k ∧ k*10000 < hi n j then S / k + 1 else 0
def lastW (d n j k : ℕ) :=
  if bot n j ≤ k ∧ (k-d)*10000 < hi n j then n*S / max (bot n j) (k-d) + 1 else 0

def tree (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => code b (fun i => f (a+i)) n
  | k+1, a, n =>
    if n ≤ 1 then if n = 0 then 0 else f a else
      tree b f k a (n/2) + tree b f k (a+n/2) (n-n/2) * b^(n/2)


def trim (b : ℕ) (f : ℕ → ℕ) (n lo up : ℕ) :=
  let a := min lo n
  let k := min (n-a) (up-a)
  tree b f 16 a k * b^a

def block (d n j : ℕ) :=
  trim (base d) (w n j) n (bot n j) (hi n j / 10000 + 1)
def tailBlock (d n j : ℕ) :=
  trim (base d) (lastW d n j) (n+1) (bot n j) (hi n j / 10000 + d + 1)
def extract (d n p : ℕ) := (p / (base d)^n) % base d

def raw (d n : ℕ) (v : List ℕ) :=
  (((List.range d).map fun i => fixed (block d n) ((slots v)[i]?.getD 0)).prod) *
    fixed (tailBlock d n) ((slots v)[d]?.getD 0)

def mesh (d : ℕ) := if d = 2 then 30000 else 4000

def fee (d : ℕ) (v : List ℕ) :=
  if coeff v = 0 then 0 else
    (coeff v * extract d (mesh d) (raw d (mesh d) v) * S /
      (S^(d+1) * (v.map Nat.factorial).prod)) + 1

def cost (d : ℕ) := ((comps 6 (d+1)).map (fee d)).sum

end Dense
end L4Occ.Pack

end
