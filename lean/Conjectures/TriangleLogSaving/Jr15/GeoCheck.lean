import Conjectures.TriangleLogSaving.Jr15.Board
import Conjectures.TriangleLogSaving.Je09.Covers

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

/- Three rows of column `x` that meet only in `x`. -/
def triplet (x : ℕ) : Bool :=
  (cols x).any fun a => (cols x).any fun b => (rb a &&& rb b) == 2 ^ x &&
    (cols x).any fun c => (rb a &&& rb c) == 2 ^ x && (rb b &&& rb c) == 2 ^ x

def sepRule (x : ℕ) : Bool :=
  (2962 :: cols x).all fun e =>
    (cols x).any fun r => Nat.ble 5 r && (r != e && (cols x).any fun t =>
      Nat.ble 5 t && (t != e && ((rb r &&& rb t) == 2 ^ x)))

/- The points common to all rows of column `x` below the parent `p`, leaving out `e`. -/
def coreOf (e p : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun r w => if par r = p ∧ r ≠ e then rb r &&& w else w) (2^2958 - 1)
def core (x e p : ℕ) : ℕ := coreOf e p (cols x)

def parts (x e : ℕ) : Bool :=
  (cols x).all fun p => Nat.ble 287 p || (cols x).all fun q => Nat.ble 287 q ||
    (p == q || (core x e p &&& core x e q) == 2 ^ x)

def tiny (x e : ℕ) : Bool :=
  (cols x).any fun r => Nat.ble 5 r && (r != e && ((rows r).length == 2 &&
    (cols x).any fun t => Nat.ble 5 t && (t != e && ((rows t).length == 2 &&
      ((rb r &&& rb t) == 2 ^ x)))))

def freeRule (x : ℕ) : Bool :=
  (2962 :: cols x).all fun e => parts x e || (Nat.blt e 287 && tiny x e)

def geoRule (x : ℕ) : Bool := triplet x && (sepRule x && freeRule x)

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma geo_cert0 : Checked geoRule 0 700 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma geo_cert700 : Checked geoRule 700 1400 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma geo_cert1400 : Checked geoRule 1400 2100 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma geo_cert2100 : Checked geoRule 2100 2958 := by
  apply checked_range
  decide +kernel

lemma geo_all : Checked geoRule 0 2958 :=
  (Checked.merge (Checked.merge geo_cert0 geo_cert700) (Checked.merge geo_cert1400 geo_cert2100))

end TLS09.J15
