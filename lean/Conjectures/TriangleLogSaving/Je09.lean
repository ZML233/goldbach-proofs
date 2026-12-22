import Conjectures.TriangleLogSaving.Je09.Encoding
import Conjectures.TriangleLogSaving.Je09.CliqueRecovery
import Conjectures.TriangleLogSaving.Je09.DenseAll
import Conjectures.TriangleLogSaving.Je09.LightRecovery
import Conjectures.TriangleLogSaving.Je09.PairRecovery

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS09
open Finset


lemma recovers_all {L : Layout} (hU : Uniform L.K) (hu : L.u < 560) (hv : L.v < 1120) :
    Recovers L := by
  intro e he m d h
  by_cases hp : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j
  · exact clique_recovery (fun r hr => rootTestPass r (Nat.zero_le r) (mem_range.mp hr))
      hU hu hv he h hp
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

end TLS09

open TLS09 Finset in
theorem Conjectures.TriangleLogSaving.Je09 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
∃ r₀ : ℕ, 6 ≤ r₀ ∧ ∀ n : ℕ,
  let D := Finset.range n
  ∀ S : Finset ℕ, S ⊆ D → Even S.card → r₀ ≤ S.card →
    ∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = n+4 ∧
      (∀ U ∈ H, Even (U ∩ S).card) ∧ robust D H) := by
  classical
  intro good sq robust
  obtain ⟨N,hN⟩ := sufficiently_many
  refine ⟨threshold N,by unfold threshold; omega,?_⟩
  intro n D0 S hs he hbig
  have hle : S.card ≤ n := (card_le_card hs).trans_eq (card_range n)
  obtain ⟨L,hK,hu,hv,hp,m,hm⟩ := lengths he hbig hle
  obtain ⟨f,hf,hD,hS⟩ := relabel (mark_sub L m) hs (hp.trans (card_range n).symm) hm
  refine ⟨(readers L).image (code L f),image_subset_iff.mpr (fun a _ => code_inside hD a),
    ?_,?_,?_⟩
  · rw [card_image_of_injOn (code_inj hf),card_readers,hp]
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    exact code_even hf hS ha
  · intro E hE w v hw hv' hh
    exact reconstruct (recovers_all (hN _ hK) hu hv) hf hD hE w v hw.1 hv'.1 hw.2 hh
