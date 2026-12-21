import Conjectures.Erdos.P945.Beal

/-
SPDX-License-Identifier: Apache-2.0
Erdos Problem 945 (Conjectures.Erdos.P945): F(x) <= (log x)^O(1).

Adapted from:
- adkn-ox/erdos-number-theory-preprints (branch erdos-945-lean,
  commit 55b0df7fe15195a4302e24d91bdf1a61ada5054b, Apache-2.0),
  Copyright Adam Henriksson.
- OpenAI openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
  Apache-2.0), referenced via Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
  and Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace{,2}.
- google-deepmind/formal-conjectures (commit 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6,
  FormalConjectures/ErdosProblems/945.lean, Apache-2.0),
  Copyright 2025, 2026 The Formal Conjectures Authors.
- jkleid/erdos945-equivalence (commit a8ec707e749946646455ecd749afd45169098840,
  Apache-2.0), Copyright 2026 Jonathan Kleid.

Ported to v4.36.0 for Goldbach Proofs.
-/

theorem Conjectures.Erdos.P945 : (letI := Classical.propDecidable;
open Filter Real in
let τ  := fun (n : ℕ) => n.divisors.card;
let F (x : ℝ) : ℕ :=
  sSup {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ};
let Erdos945Prop : Prop := ∃ O : ℝ → ℝ, O =O[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop, F x ≤ log x ^ O x;
Erdos945Prop) := by
  exact Erdos945.erdos_945
