import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A114Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A115Bipartition

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Bipartition.Final
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # The common two-step graph from linked edges -/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Terminal

open Levels Direct MarkedGraph Real


theorem localProjection (s d : ℕ) : LocalProjection s d := by
  intro h u v p q G A T Q r he F hF hh hq hp hs hsr hd
  exact he.raw F hF hh hq hp hs hsr hd

theorem eventually_projected {a b B C : ℝ} {j : ℕ} (s d k l : ℕ)
    (hs : 2 ≤ s) (hl : 1 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {α : Type*} [Fintype α]
      {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G},
      ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis (log (boost D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1/boost D.x k) → Links D G z T E l →
      0 < D.U.card → Symmetric D G z f T E F (projectionCost k l) :=
  projected_of_local s d k l hs hl (localProjection s d)

end ArrayChowla.Terminal
end
end
