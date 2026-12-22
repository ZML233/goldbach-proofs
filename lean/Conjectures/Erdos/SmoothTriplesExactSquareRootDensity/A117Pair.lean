import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A111Pair
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A116Minimax

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Pair.Comparison
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

/-- The conjugated product construction has all the quantitative and
equivariance properties required by the comparison. -/
theorem products (s : ℕ) : ∃ a : ℕ, 2 ≤ a ∧ Products s a := by
  obtain ⟨a,ha,hcost⟩ := exists_productNiltestBudget_bound
  refine ⟨a,ha,?_⟩
  intro d G r A D hr hA hD hA' hD'
  obtain ⟨T,hT,_,horb,hev,hobs⟩ := Joint.exists_cross G hr A D hA hD hA' hD'
  refine ⟨T,Joint.view (fun _ : Bool => G),hT.mono (hcost r (by linarith)),?_,hobs,hev,?_⟩
  · exact productProjection_smul (fun _ : Bool => G.model)
  · intro i
    rw [horb]
    exact NilpotentLieFiltration.piRealOrbit_project_log (fun _ : Bool => G.model.filtration)
      (fun j => if j then D.orbit else A.orbit) i

/-- Full smallness, avoidance and splitting before using verticality. -/
theorem factorization {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact factor_of_products ha hprod hc h

/-- Nonabelian comparison on one edge with prescribed subgroup criterion. -/
theorem comparison {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact of_products ha hprod hc h

end ArrayChowla.Pair
end
end

-- Chowla.Minimax.Comparison
/-! # Native local comparison gives the two uniform raising estimates -/

noncomputable section

namespace ArrayChowla.Minimax
open Direct Wave

def ComparisonBound : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, 2 ≤ C ∧ LocalLift.Comparison s k C

theorem comparisons (h : ComparisonBound) (s : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    Comparisons s q := by
  intro k _
  obtain ⟨C,_,hc⟩ := h (max k s) ⌈q⌉₊
  exact ⟨C,bundle_comparison (s:=k) (s₀:=s) hc hq⟩

theorem intrinsic_estimates (h : ComparisonBound) {s : ℕ} {q : ℝ} {A : Source}
    (hs : 1 ≤ s) (hq : 0 ≤ q) (hA : SourceBounds s A) (hu : NativeSource s q A)
    (hi : InverseFamily NativeWord) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  estimates_of_intrinsic_source hs hA hu hi (comparisons h s q hq)

end ArrayChowla.Minimax
end

-- Chowla.Minimax.Complete
/-! # Product comparisons at every order and precision

The geometric comparison applies with the number of witness tracks
determined by the precision of separation. Only the dimension of the
original source factor enters the kernel bound. The same statement
therefore applies both to a fixed auxiliary accuracy and to the varying
accuracy of the walk.
-/

noncomputable section

namespace ArrayChowla.Minimax

theorem all_comparisons (s : ℕ) (q : ℝ) (hq : 0 ≤ q) : Comparisons s q :=
  comparisons LocalLift.comparison s q hq

end ArrayChowla.Minimax
end
