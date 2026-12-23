import Conjectures.TriangleLogSaving.Jr16.Encoding
import Conjectures.TriangleLogSaving.Jr16.CliqueRecovery
import Conjectures.TriangleLogSaving.Jr16.PairRecovery
import Conjectures.TriangleLogSaving.Jr16.LightRecovery
import Conjectures.TriangleLogSaving.Jr16.DenseAll

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

lemma tri_tests : TriTests := fun ha hb hc p q h1 h2 h3 =>
  tested ha hb hc p q h1 h2 h3 (rootTestPass _ (Nat.zero_le _) (mem_range.mp ha))

lemma recovers_all {L : Layout} (hU : Uniform L.K) (hu : L.u < 560) : Recovers L := by
  intro e he m d h
  by_cases hp : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j
  · exact clique_recovery tri_tests hU hu he h hp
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
  · exact no_many h hz hh h1 h2 hs

/- The statement follows from recovery on every chain that is long enough. -/
theorem jr16_of_recovers
    (hrec : ∃ N : ℕ, ∀ L : Layout, N ≤ L.K → L.u < 560 → Recovers L) : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let ok := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  H ⊆ D.powerset ∧ H.card = D.card + 4 ∧ robust D H
∃ N : ℕ, 6 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
  let D := Finset.range n
  ∃ H, ok D H ∧ ∀ U ∈ H, Even U.card ∧ min U.card (D \ U).card ≤ 48) := by
  classical
  intro good sq robust ok
  obtain ⟨N,hN⟩ := hrec
  refine ⟨threshold N,by unfold threshold; omega,?_⟩
  intro n hn he D0
  obtain ⟨L,hK,hu,hp⟩ := lengths he hn
  obtain ⟨f,hf,hD⟩ := relabel (P := pts L) (D := D0) (hp.trans (card_range n).symm)
  refine ⟨(readers L).image (code L f),⟨image_subset_iff.mpr (fun a _ => code_inside hD a),?_,?_⟩,?_⟩
  · rw [card_image_of_injOn (code_inj hf),card_readers,hp]
    exact congrArg (· + 4) (card_range n).symm
  · intro E hE w v hw hv' hh
    exact reconstruct (hN L hK hu) hf hD hE w v hw.1 hv'.1 hw.2 hh
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    exact ⟨code_even hf ha,(min_le_left _ _).trans (code_small ha)⟩

end TLS09.J16

open TLS09.J16 in
theorem Conjectures.TriangleLogSaving.Jr16 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let ok := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  H ⊆ D.powerset ∧ H.card = D.card + 4 ∧ robust D H
∃ N : ℕ, 6 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
  let D := Finset.range n
  ∃ H, ok D H ∧ ∀ U ∈ H, Even U.card ∧ min U.card (D \ U).card ≤ 48) := by
  obtain ⟨N,hN⟩ := sufficiently_many
  exact jr16_of_recovers ⟨N,fun L hK hu => recovers_all (hN _ hK) hu⟩
