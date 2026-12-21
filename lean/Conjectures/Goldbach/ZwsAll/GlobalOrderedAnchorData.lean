import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorDataPart01
import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorDataPart02
import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorDataPart03
import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorDataPart04
import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorDataPart05
import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorDataPart06
import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorDataPart07

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedAnchorData -/
section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem data : Cert 32 203109741210938 1048573 53471078492085 :=
  (.join (.join anchorDataBlock01 (.join anchorDataBlock02 anchorDataBlock03)) (.join (.join anchorDataBlock04 anchorDataBlock05) (.join anchorDataBlock06 anchorDataBlock07)))

end SpectralChen.Intervals.Rows.Ordered.Anchor
end
