import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 200000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau590TripleSegments129To152 : (
  ∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 128 12 = 42377770026) ∧
  (check 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 140 12 = 44463905027))) := by
  intro check hcheck
  subst check
  simp only [← Landau.weightedTripleChunkCompact_eq]
  constructor <;> decide +kernel
