import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Community__HarvestGlue
import Conjectures.Erdos.EpsMrtShortExponential
import Mathlib
namespace AllScalesEPSElliott.Community

noncomputable section

 
theorem proved_mrt_short_exp_stmt : CommunityMRTShortExpStmt :=
  Conjectures.Erdos.EpsMrtShortExponential

 
theorem proved_mrt_short_exp_input : MRTShortExponentialInput :=
  mrtShortExponentialInput_of_community proved_mrt_short_exp_stmt

end
end AllScalesEPSElliott.Community
