import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Homogeneous

/- SPDX-License-Identifier: Apache-2.0

A counterexample to the first-countability question of A. V. Arhangelskii.
The statement is from Formal Conjectures, Paper/Homogenous.lean,
revision 3bc39c3ca064f803f3c959ece04039846e6b3b33.

The space X is over the ternary Cantor group, with compact fibers K
consisting of ordinal histories. The root of K has uncountable character.
Truncations of K and a parameter-dependent pairing determine the topology
between fibers. An ambiguity in a countable closure forces the parameter
to be recoverable from at most two labels of samples. The mixed case of
homogeneity uses an extra projection on each shell about the central fiber.
Here we transfer X along a homeomorphism to the required universe.
-/

open BranchSpace

theorem Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3 : ¬ (by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      (∀ x y : X, ∃ f : X ≃ₜ X, f x = y) →
      (∀ S : Set X, S.Countable → TopologicalSpace.MetrizableSpace (closure S)) →
      FirstCountableTopology X) := by
  intro h
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  have hh (x y : Shrink.{0} X) : ∃ f : Shrink.{0} X ≃ₜ Shrink.{0} X, f x = y := by
    obtain ⟨g,hg⟩ := X.homogeneous (e.symm x) (e.symm y)
    exact ⟨(e.symm.trans g).trans e,(congrArg e hg).trans (e.apply_symm_apply y)⟩
  have hm (s : Set (Shrink.{0} X)) (hs : s.Countable) :
      TopologicalSpace.MetrizableSpace (closure s) := by
    let v := (e.symm.image (closure s)).trans (Homeomorph.setCongr (e.symm.image_closure s))
    have := X.metric _ (hs.image e.symm)
    exact v.isEmbedding.metrizableSpace
  have := h (Shrink.{0} X) _ e.t2Space e.compactSpace hh hm
  exact X.not_first e.isEmbedding.firstCountableTopology
