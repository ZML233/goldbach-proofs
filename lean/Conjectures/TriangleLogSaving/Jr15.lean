import Conjectures.TriangleLogSaving.Jr15.Frame
import Conjectures.TriangleLogSaving.Jr15.CliqueRecovery
import Conjectures.TriangleLogSaving.Jr15.PairRecovery
import Conjectures.TriangleLogSaving.Jr15.Special

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

lemma recovers_all {L : Layout} (hU : Uniform L.K) (hu : L.u < 492) : Recovers L := by
  intro e he m d h
  by_cases hp : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j
  · exact clique_recovery hU hu he h hp
  push Not at hp
  obtain ⟨a,ha,b,hb,hn⟩ := hp
  have hs := (full h (region_sub L a) (region_sub L b) (h.bal a ha) (h.bal b hb)
    (not_not.mp hn)).trans (union_subset_union (parent_region L a) (parent_region L b))
  have h1 := act_in L e d ha
  have h2 := act_in L e d hb
  have hz := vacant h h1 h2 hs
  intro z hz'
  by_contra hne
  have hc := difference_ne hz ⟨z,mem_filter.mpr ⟨hz',hne⟩⟩
  rcases hc.eq_or_lt with hh|hh
  · exact no_two h hz hh.symm
  · exact no_many h hz hh h1 h2 (h.bal a ha) (h.bal b hb) (not_not.mp hn)

end TLS09.J15

open TLS09.J15 in
theorem Conjectures.TriangleLogSaving.Jr15 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let ok := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  H ⊆ D.powerset ∧ H.card = D.card + 4 ∧ robust D H
∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m →
  let D := Finset.range (6*m)
  ∃ H, ok D H ∧ ∀ U ∈ H, ∀ i ∈ Finset.range m,
    Even (U ∩ Finset.Ico (6*i) (6*i+6)).card) := by
  obtain ⟨N,hN⟩ := sufficiently_many
  exact jr15_of_recovers ⟨N,fun L hK hu => recovers_all (hN _ hK) hu⟩
