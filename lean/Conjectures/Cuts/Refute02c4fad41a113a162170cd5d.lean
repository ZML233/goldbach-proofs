import Mathlib
import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Final

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

theorem Conjectures.Cuts.Refute02c4fad41a113a162170cd5d : ¬ (by
  classical
  exact
    ComputablePred (fun P : List (List Bool × List Bool) => P.length = 3 ∧ ∃ I : List ℕ, I ≠ [] ∧
     (∀ i ∈ I, i < P.length) ∧ (I.flatMap fun i => (P.getD i ([],[])).1) = (I.flatMap fun i => (P.getD i ([],[])).2))) := by
  exact ThreePCP.undecidable
