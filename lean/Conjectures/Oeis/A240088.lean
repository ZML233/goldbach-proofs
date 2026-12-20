import Conjectures.Oeis.A240088.PathBound
import Conjectures.Oeis.A240088.Transport
import Conjectures.Oeis.A240088.Primes
import Conjectures.Oeis.A240088.Small

-- SPDX-License-Identifier: Apache-2.0

/-! # Ordinary triangular, square and pentagonal numbers

Completing the squares turns the problem into finding an integer point on
x² + 3b² + 6y² = N, where N = 6n + 1, with a specified sign and residue.
Suppose no such point exists. Every solution normalized by x ≡ 1 mod 3
then lies in x > 3|b| + 1. The square-factor argument makes N squarefree.

* In the finite range, the cone forces modular exclusions via explicit
  rational isometries. The certificates and a periodic bit sieve are
  evaluated by kernel reduction.
* Above that range a smoothed character sum counts split primes below √N.
  This uses the L-function theorem from Main and the explicit formula,
  zero count and smoothing estimates from the cited community modules.
* Quaternion descent transports one three-square representation of 2N
  to two distinct oriented ternary points for every such prime.
* In the cone, the sequence of denominator-three rotations separates
  points by the time 3^(length+1) exceeds N. A finite graph with checked
  linear inequalities gives too few possible sequences.

All finite checks in this proof are on explicit data. The final argument
compares the two bounds and then uses the elementary counting equivalence.
-/

/-! The comparison rules out a counterexample above the finite range. -/

namespace Polygonal345
open PrimeSum

theorem large (n : ℕ) (hn : 100100000000 ≤ n) : Rep n := by
  by_contra h
  let N := 6*n+1
  have hN : 600600000000 ≤ N := by unfold N; omega
  have ho : Odd N := Nat.odd_iff.mpr (by unfold N; omega)
  obtain ⟨k,hl,hu⟩ := band hN
  let S := primes N (scale N)
  have hs (p : ℕ) (hp : p ∈ S) : Split N p := (mem_primes.mp hp).2
  have ht (p : ℕ) (hp : p ∈ S) : p^2 < N :=
    window_sq (mem_primes.mp hp).1 (hs p hp).2.1
  obtain ⟨f,hf,hi⟩ := Hamilton.many_points h S hs ht
  have hu' : 6*(n:ℤ)+1 < 3^(24+k+1) := by exact_mod_cast hu
  have hc := Plane.few_points h k hu' f hf hi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at hc
  exact incompatible (by omega) hl hu (many_primes ho (scale_big hN) (scale_sq N).le) hc

theorem universal (n : ℕ) : 0 < count n := by
  rcases lt_or_ge n 100100000000 with h|h
  · exact Plane.checkedRange n h
  · exact (count_pos_iff n).mpr (large n h)

end Polygonal345

theorem Conjectures.Oeis.A240088 : (
open scoped Classical in
open Finset in
letI := Classical.propDecidable;
let fcTriangular : ℕ → ℕ := fun n => n * (n + 1) / 2
let fcPolygonalNumber : ℕ → ℕ → ℕ := fun m x => (m - 2) * x * (x - 1) / 2 + x
let a (n : ℕ) : ℕ := ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
  if fcTriangular i + j ^ 2 + fcPolygonalNumber 5 k = n then 1 else 0
∀ (n : ℕ), 0 < a n
) := by
  change ∀ n : ℕ, 0 < Polygonal345.count n
  exact Polygonal345.universal
