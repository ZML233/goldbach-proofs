import Conjectures.TriangleLogSaving.Jr14.Encoding
import Conjectures.TriangleLogSaving.Jr14.CliqueRecovery
import Conjectures.TriangleLogSaving.Jr14.DenseAll
import Conjectures.TriangleLogSaving.Jr14.LightRecovery
import Conjectures.TriangleLogSaving.Jr14.PairRecovery

/- SPDX-License-Identifier: Apache-2.0
The chain construction, the recovery argument and the certificate scheme are adapted from the
community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs (itself adapted from
Conjectures.TriangleLogSaving.Je01, SHA256
2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365).
The nine-point gadget, the three classes and the relabelling onto three blocks are new. -/

namespace TLS14
open Finset


lemma recovers_all {L : Layout} (hU : Uniform L.K) (hv : L.v < 1120) :
    Recovers L := by
  intro e he m d h
  by_cases hp : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j
  · exact clique_recovery (fun r hr => rootTestPass r (Nat.zero_le r) (mem_range.mp hr))
      hU hv he h hp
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

end TLS14

open TLS14 Finset in
theorem Conjectures.TriangleLogSaving.Jr14 : (
open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let ok := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  H ⊆ D.powerset ∧ H.card = D.card + 4 ∧ robust D H
∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m → Odd m →
  let D := Finset.range (3*m)
  let A := Finset.range m
  let B := Finset.Ico m (2*m)
  let C := Finset.Ico (2*m) (3*m)
  ∃ H, ok D H ∧ ∀ U ∈ H,
    Even (U ∩ (A ∪ B)).card ∧ Even (U ∩ (B ∪ C)).card
) := by
  classical
  intro good sq robust ok
  obtain ⟨N,hN⟩ := sufficiently_many
  refine ⟨threshold N,by unfold threshold; omega,?_⟩
  intro m hm _ D0 A B C
  obtain ⟨L,hK,hv,k,hk,hs⟩ := lengths hm
  have hc : ∀ c < 3, (cls L c).card = m := fun c hc => (card_cls L hk hc).trans hs
  obtain ⟨f,hf,hD,h0,h1,h2⟩ := relabel L hc
  have hp : (pts L).card = 3*m := by
    rw [← card_image_of_injOn hf,hD,card_range]
  have dAB : Disjoint (range m) (Ico m (2*m)) :=
    disjoint_left.mpr (fun x h1 h2 => by have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega)
  have dBC : Disjoint (Ico m (2*m)) (Ico (2*m) (3*m)) :=
    disjoint_left.mpr (fun x h1 h2 => by have := (mem_Ico.mp h1).2; have := (mem_Ico.mp h2).1; omega)
  refine ⟨(readers L).image (code L f),⟨image_subset_iff.mpr (fun a _ => code_inside hD a),
    ?_,?_⟩,?_⟩
  · rw [card_image_of_injOn (code_inj hf),card_readers,hp,card_range]
  · intro E hE w v hw hv' hh
    exact reconstruct (recovers_all (hN _ hK) hv) hf hD hE w v hw.1 hv'.1 hw.2 hh
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    exact ⟨code_parity hf (by omega) (by omega) h0 h1 dAB ha,
      code_parity hf (by omega) (by omega) h1 h2 dBC ha⟩
