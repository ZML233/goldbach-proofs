import Mathlib
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.OuterMain
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.InnerMain

/-
SPDX-License-Identifier: Apache-2.0
Statement adapted from Formal Conjectures, Singmaster.singmaster (Apache-2.0).
Reuses the verified Singmaster bound `Singmaster.singmaster_of_inner Singmaster.mrstt`
from `Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.{OuterMain, InnerMain}`.
-/

theorem Conjectures.MathEncyclopedia.SingmasterUniform : (by
  classical
  exact
    ∃ C : ℕ, ∀ t : ℕ, 1 < t → let S := {(n,k) : ℕ × ℕ | 1 ≤ k ∧ k<n ∧ Nat.choose n k = t}
     S.Finite ∧ S.ncard ≤ C) := by
  obtain ⟨C, hC⟩ := Singmaster.singmaster_of_inner Singmaster.mrstt
  refine ⟨C, fun t ht => ?_⟩
  have h := hC t ht
  have hS : {(n, k) : ℕ × ℕ | 1 ≤ k ∧ k < n ∧ Nat.choose n k = t} = Singmaster.solutions t := by
    ext ⟨n, k⟩
    rfl
  simpa only [hS] using h
