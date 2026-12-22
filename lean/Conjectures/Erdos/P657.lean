import Conjectures.Erdos.P657.Distances

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from ThVerg, open-math-agents PR 330503, Erdős 657.
https://github.com/ThVerg/open-math-agents/blob/a54e93325ec039af055f540cb08535eec0e81702/proofs/Erdos657.erdos_657.lean
Apache-2.0. Port to 4.36.0 by quietsmile with Codex. Changed module
boundaries, symbols, and the interface for isosceles triangles and distances.
-/
theorem Conjectures.Erdos.P657 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let distances (S : Finset Plane) := (S.offDiag.image (fun p => dist p.1 p.2)).card;
let noIsosceles (S : Finset Plane) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
  a ≠ b → a ≠ c → b ≠ c → dist a b ≠ dist a c;
∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧ ∀ n : ℕ, ∀ S : Finset Plane, S.card = n →
  noIsosceles S → f n * n ≤ (distances S : ℝ)
) := by
  obtain ⟨f, hf, h⟩ := Nr.Cr.ke.x
  refine ⟨f, hf, ?_⟩
  intro n S hn hs
  exact h n S hn (fun {_} ha {_} hb {_} hc ab ac bc => hs _ ha _ hb _ hc ab ac bc)
