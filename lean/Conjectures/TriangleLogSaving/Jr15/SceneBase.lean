import Conjectures.TriangleLogSaving.Jr15.Readings

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

noncomputable section
open scoped Classical
def live (L : Layout) (m : Pos → ℝ) := (pts L).filter fun x => 0 < m x
def diff (L : Layout) (d : Pos → ℝ) := (pts L).filter fun x => d x ≠ 0
def Half (L : Layout) (m : Pos → ℝ) (B : Finset Pos) :=
  2 * ∑ x ∈ B, m x = ∑ x ∈ pts L, m x
def active (L : Layout) (e : Pos) (d : Pos → ℝ) :=
  ((readers L).erase e).filter fun i => score L d i ≠ 0
def light (L : Layout) (m d : Pos → ℝ) := (diff L d).filter fun x => ¬ Half L m {x}

structure Scene (L : Layout) (e : Pos) (m d : Pos → ℝ) : Prop where
  nn : ∀ x ∈ pts L, 0 ≤ m x
  incl : diff L d ⊆ live L m
  size : 3 ≤ (live L m).card
  bal : ∀ i ∈ active L e d, Half L m (region L i)

end

end TLS09.J15
