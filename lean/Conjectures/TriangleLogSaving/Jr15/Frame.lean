import Conjectures.TriangleLogSaving.Jr15.Encoding

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

/- The statement follows from recovery on every chain that is long enough. -/
theorem jr15_of_recovers
    (hrec : ∃ N : ℕ, ∀ L : Layout, N ≤ L.K → L.u < 492 → Recovers L) : (open scoped Classical in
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
  classical
  intro good sq robust ok
  obtain ⟨N,hN⟩ := hrec
  refine ⟨threshold N,by unfold threshold; omega,?_⟩
  intro m hm D0
  obtain ⟨L,hK,hu,hp⟩ := lengths hm
  have hf := place_inj L
  have hD : (pts L).image (place L) = D0 := by rw [place_image,hp]
  have hc : (pts L).card = D0.card := by rw [← hD,card_image_of_injOn hf]
  refine ⟨(readers L).image (code L (place L)),
    ⟨image_subset_iff.mpr (fun a _ => code_inside hD a),?_,?_⟩,?_⟩
  · rw [card_image_of_injOn (code_inj hf),card_readers,hc]
  · intro E hE w v hw hv' hh
    exact reconstruct (hN L hK hu) hf hD hE w v hw.1 hv'.1 hw.2 hh
  · intro U hU i _
    obtain ⟨a,_,rfl⟩ := mem_image.mp hU
    exact code_even L a i

end TLS09.J15
