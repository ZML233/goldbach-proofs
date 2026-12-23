import Conjectures.Erdos.EpsOai007TruncatedSiteWeight
import Conjectures.Erdos.EpsOai007DeletedEnvelope
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor018
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor014
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor015
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor016
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor017

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.Oai007CutAndSiteBridge =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Community.Oai007CutAndSiteBridge with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Community

noncomputable section

theorem proved_oai007_truncated_site_weight : CommunityOAI007TruncatedSiteWeightStmt :=
  Conjectures.Erdos.EpsOai007TruncatedSiteWeight

theorem proved_oai007_deleted_envelope : CommunityOAI007DeletedEnvelopeStmt :=
  Conjectures.Erdos.EpsOai007DeletedEnvelope

theorem oai007Input_of_wordwiseTrace
    (hTrace : CommunityOAI007WordwiseTraceStmt) :
    OpenAI007WordwiseTraceAndCutInput :=
  oai007Input_of_community hTrace proved_oai007_deleted_envelope proved_oai007_truncated_site_weight

end
end AllScalesEPSElliott.Community

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.DischargedInputs =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/Community/DischargedInputs.lean to the community modules.


/-!
Central re-export of all unconditionally discharged pure-Mathlib literature interfaces:
1. `proved_mertens_input : MertensInput`
2. `classical_pnt_prime_sum_of_mod_five : ModFiveThetaInput → ClassicalPNTPrimeSumInput`
3. `proved_fundamental_sieve_input : FundamentalSieveLemmaInput`
4. `proved_smooth_number_tail_input : SmoothNumberTailInput`
5. `proved_oai007_deleted_envelope : Community.CommunityOAI007DeletedEnvelopeStmt` (G2)
6. `proved_oai007_truncated_site_weight : Community.CommunityOAI007TruncatedSiteWeightStmt` (G3)
7. `Community.oai007Input_of_wordwiseTrace : Community.CommunityOAI007WordwiseTraceStmt → OpenAI007WordwiseTraceAndCutInput`

With these discharges verified in pure Mathlib (0 GRH, 0 custom axioms), Stage 2 depends on only
3 further inputs (`ModFiveThetaInput`, `MRTShortExponentialInput`, and G1 wordwise trace)
and Stage 1 + all two-point applications depend on only 4 (adding `ColemanVKPrimeSumInput`).
-/
