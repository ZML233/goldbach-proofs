import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveProof
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SiegelBoundProof

/- Analytic inputs from the public OAI.Ostmann interfaces. The progression
   parameter is restricted to match the low-height real zero estimate. -/
namespace E432
open OAI.Ostmann

theorem analysis_inputs :
    ∃ P0 : PublishedProgressionInput, Nonempty (PublishedRealZeroInput P0) ∧
      PublishedBonamiBound ∧ PublishedSiegelBound ∧ PublishedQuadraticLargeSieve ∧
      ∃ CM CH : ℝ, MertensEstimate CM ∧ MertensHarmonicEstimate CH := by
  obtain ⟨κ, hκ, hr⟩ := exists_actual_real_low_height_region
  let P := progressionInput_of_actual_theta actualProgressionTheta
  let P₀ := P.restrictKappa (min κ P.kappa) (lt_min hκ P.kappa_pos) (min_le_right _ _)
  have hsmall : P₀.kappa ≤ κ := min_le_left _ _
  exact ⟨P₀, ⟨actualPublishedRealZeroInput P₀ (hr P₀ hsmall)⟩, publishedBonamiBound,
    publishedSiegelBound, publishedQuadraticLargeSieve, P₀.mertensConstant, _, P₀.mertens, P₀.mertens.harmonic⟩

end E432
