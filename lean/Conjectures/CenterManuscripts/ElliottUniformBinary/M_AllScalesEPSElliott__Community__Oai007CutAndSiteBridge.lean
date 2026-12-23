import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Community__GoldbachProofs__EpsOai007DeletedEnvelope
import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Community__HarvestGlue
import Conjectures.Erdos.EpsOai007TruncatedSiteWeight
import Mathlib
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
