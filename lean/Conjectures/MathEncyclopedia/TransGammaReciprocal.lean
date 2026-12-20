import Conjectures.MathEncyclopedia.TransGammaReciprocal.Reflection
import Conjectures.MathEncyclopedia.TransGammaReciprocal.Tate

-- SPDX-License-Identifier: Apache-2.0
/-!
# Transcendence of Γ(1/n) for every n ≥ 2

D. Goel, *The Rohrlich–Lang Conjecture Holds* (hexagon 2612.01638,
§§4–5), motivates using beta periods of cyclic curves. For this
special case we work directly on the punctured Fermat curve.
The complementary normalized integrals are conjugate on every
loop. We exploit this by specializing twice, with conjugate embeddings
of the 2-adic integers, and telescoping the two sets of beta values.

We use the verified OpenAI/math Hoffman development (Apache-2.0,
0a7d702ba75db81ba09de7600adeefcd637588c1) for comparison and
qualitative specialization. See Primitive, Transfer and Tate for
the adaptations, including the related Goldbach TransCatalan argument.
-/

open OAI.NumberTheory.Transcendence Curves
open GammaReciprocal

theorem Conjectures.MathEncyclopedia.TransGammaReciprocal : (by
  classical
  exact
    ∀ n : ℕ, 2 ≤ n → Transcendental ℚ (1 / n : ℝ).Gamma) := by
  classical
  have : Curves.Perfect := Curves.Perfect.assembled
  have : FreeCover := FreeCover.assembled
  have : ProGalois := ProGalois.assembled
  have : CoverReadyQual := CoverReadyQual.assembled
  intro n hn h
  have hn0 : 0 < n := by omega
  obtain ⟨K,ζ,hK,hζ,hz,hi,hr,hs,hg⟩ := common_field hn0 h
  obtain ⟨L,A,⟨m⟩⟩ := model_exists K hn0
  have : ConnectedSpace (A.Pt (algebraMap K ℂ)) := m.connected hn0
  obtain ⟨α,hα,⟨B⟩,-,-⟩ := FreeCover.basis_card A (algebraMap K ℂ)
  let := Fintype.ofFinite α
  obtain ⟨ω,hw⟩ := B.exists_isFormBasis
  obtain ⟨x,hx,hx'⟩ := m.basepoint hn0 hr
  let F : PathFrame K A α := ⟨x,x,B,ω,hw⟩
  have hF : (F.vertex 1).Ready False := CoverReady.ready (dense_of_I_mem hi) A F 1
  obtain ⟨s,D,G,H,hD,hG,hH,aG,aH,ht⟩ :=
    joint_dilation hi _ hF (F.continuous_gal 1) (Arith.Local.stdEmbInt 2)
  refine GammaReciprocal.contradiction hn hD hG hH hi hs hg ht ?_
  intro j hj hjn
  exact paired_beta B hw m hζ hz hx hx' (F.vertex 1) rfl hG hH aG aH Nat.one_pos hn hj hjn
