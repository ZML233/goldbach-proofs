import Conjectures.MathEncyclopedia.TransCatalan.Frames
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part114HoffmanBasis

-- SPDX-License-Identifier: Apache-2.0
/-!
Transcendence of Catalan's constant.

The fourth-root character calculation and the ordinary path viewpoint
are inspired by D. Goel, *Catalan's Constant and Its Cousins Are
Transcendental*, §3 (hexagon:2612.01631v1), and *Grothendieck's (1966)
Period Conjecture Holds for Mixed Tate Motives over Every Number Field*,
§2 (hexagon:2612.01575). We use the verified OpenAI Hoffman library
for qualitative period specialization. The commutator on √(1+i)
avoids any appeal to motivic extension groups.
-/

open OAI.NumberTheory.Transcendence

theorem Conjectures.MathEncyclopedia.TransCatalan : (by
  classical
  exact
    Transcendental ℚ (∑' n : ℕ, (-1 : ℝ)^n / (2*(n : ℝ) + 1)^2)) := by
  have hπ : Transcendental qbar (Real.pi : ℂ) :=
    MixedTate.Hoffman.PiOddIndependent.assembled.transcendental none
  exact CatalanProof.combine Curves.CurveTopo.assembled Curves.Perfect.assembled
    Curves.FreeLine.assembled Curves.ProGalois.assembled Drive.Closure.assembled
    Curves.CoverReadyQual.assembled LoopD.DQual.assembled
    (CatalanProof.tate_trans (hπ.restrictScalars (algebraMap ℚ qbar).injective))
