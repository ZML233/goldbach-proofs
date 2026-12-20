import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeColumnRestrictions.ColumnRestrictions

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ColumnRestrictions.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeColumnRestrictions : (∀ {σ I Alt Row Col Col' R K : Type*}
      [Fintype Row] [Fintype Col] [DecidableEq Col] [DecidableEq Col']
      [Semiring R] [Field K] {p s : ℕ} [Fact p.Prime]
      (reduce : R →+* K) {z : I → σ → OAI.NumberTheory.ABC.Witt.W p s K}
      {first : Alt} {target : I} {degree radius : ℝ}
      {S : I → Alt → Matrix Row Col R} {S' : I → Alt → Matrix Row Col' R}
      (j : Col' → Col), Function.Injective j →
      (∀ a, S' target a = (S target a).submatrix id j) →
      (∀ i ≠ target, ∃ m : Matrix Col Col' R, ∀ a, S' i a = S i a * m) →
      OAI.NumberTheory.ABC.HasCert z (fun i a ↦ (S i a).map reduce) first target degree radius →
      OAI.NumberTheory.ABC.HasCert z (fun i a ↦ (S' i a).map reduce) first target degree radius) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.cert_columns
