import Conjectures.TriangleLogSaving.Jr15.BoardRows
import Conjectures.TriangleLogSaving.Jr15.BoardCols
import Conjectures.TriangleLogSaving.Jr15.BoardAux

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (mask mark)

def D := range 2958
def I := range 2962
def priv := (range 2962) \ range 5
def R (i : ℕ) := (rows i).toFinset
def C (x : ℕ) := (cols x).toFinset
def rb (i : ℕ) := mask (rows i)
def cb (x : ℕ) := mask (cols x)

/- `par r` is the parent on top of row `r`, `up r` the next larger row. -/
def par (r : ℕ) := if r < 287 then r else pTable r
def up (r : ℕ) := if r < 287 then r else uTable r
def parents (x : ℕ) := (C x).filter (fun i => i < 287)

lemma bit (i x : ℕ) : (rb i).testBit x = true ↔ x ∈ R i := by
  rw [rb,mark,R,List.mem_toFinset]

lemma cbit (x i : ℕ) : (cb x).testBit i = true ↔ i ∈ C x := by
  rw [cb,mark,C,List.mem_toFinset]

lemma private_iff {i : ℕ} : i ∈ priv ↔ i ∈ I ∧ 5 ≤ i := by
  simp only [I,priv,mem_sdiff,mem_range,not_lt]

lemma parent_fixed {i : ℕ} (hi : i < 287) : par i = i := ite_eq_left hi

lemma up_fixed {i : ℕ} (hi : i < 287) : up i = i := ite_eq_left hi

lemma parent_valid {i : ℕ} (hi : i < 287) : i ∈ I := mem_range.mpr (by omega)

end TLS09.J15
