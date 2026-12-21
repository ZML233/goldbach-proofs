import Conjectures.Bsd.EulerProductRational
import Conjectures.Bsd.LfunctionRational

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Combines Conjectures.Bsd.LfunctionRational with Conjectures.Bsd.EulerProductRational.
-/

theorem Conjectures.Bsd.EntireContinuationRational : (by
  classical
  exact
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) := by
  intro E hE
  obtain ⟨L, ⟨hdiff, hprod⟩, _⟩ := Conjectures.Bsd.LfunctionRational E
  refine ⟨L, hdiff, fun s hs => ?_⟩
  exact (hprod s hs).unique (Conjectures.Bsd.EulerProductRational E s hs)
