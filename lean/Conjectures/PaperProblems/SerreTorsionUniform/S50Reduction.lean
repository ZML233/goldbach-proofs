import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S28TorsionRepresentation
import Conjectures.PaperProblems.SerreTorsionUniform.S42Conjugates

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Reduction.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Modular NumberField IsDedekindDomain Module
open WeierstrassCurve
open scoped Classical MatrixGroups Nat

namespace Serre

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

def HasLargeImage (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ W.GeometricPoint, IsTorsionBasis e ∧
    GeneralLinearGroup.det.ker ≤ torsionImage e ∧ (¬(p : ℤ) ∣ discr F → torsionImage e = ⊤)

theorem exists_smallImagePoint {W : WeierstrassCurve F} [W.IsElliptic] (five_le : 5 ≤ p)
    (hF : 2 * finrank ℚ F < p) (hW : ¬W.HasComplexMultiplication) (small : ¬HasLargeImage W p) :
    ∃ S : SmallImagePoint p, S.conjugates.card ≤ finrank ℚ F := by

  let _ : Algebra F ℂ := (Classical.arbitrary (F →+* ℂ)).toAlgebra
  obtain ⟨τ, j_eq⟩ := jInvariant_surjective (algebraMap F ℂ W.j)
  obtain ⟨hτ, e, he, galois⟩ := exists_torsionRep hW j_eq p
  have misses : ¬GeneralLinearGroup.det.ker ≤ torsionImage e := fun contains ↦
    small ⟨e, he, contains, eq_top_of_ker_det_le galois contains⟩

  obtain ⟨P, A, hA, isCentral⟩ :=
    hτ.exists_isCentral (j_eq ▸ (IsAlgebraic.of_finite ℚ W.j).algebraMap)
  obtain ⟨j, hj⟩ : ∃ j, algebraMap F ℂ j = jInvariant P :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun σ ↦
      isCentral.map_eq (σ := σ.toRingEquiv) hA.isIsogenousInDegree (by simp [j_eq])
  let S : SmallImagePoint p :=
    { five_le, P, isCentral
      nonCM := hτ.of_isIsogeny hA
      isAlgebraic := hj ▸ (IsAlgebraic.of_finite ℚ j).algebraMap
      not_ker_det_le := mt (ker_det_le_of_isIsogeny galois hτ hF hA) misses }
  exact ⟨S, S.card_conjugates_le hj⟩

end Serre
