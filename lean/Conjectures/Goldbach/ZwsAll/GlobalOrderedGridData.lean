import Conjectures.Goldbach.ZwsAll.GlobalOrderedGridDataPart01
import Conjectures.Goldbach.ZwsAll.GlobalOrderedGridDataPart02
import Conjectures.Goldbach.ZwsAll.GlobalOrderedGridDataPart03
import Conjectures.Goldbach.ZwsAll.GlobalOrderedGridDataPart04
import Conjectures.Goldbach.ZwsAll.GlobalOrderedGridDataPart05

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedGridData -/
section
namespace SpectralChen.Intervals.Rows.Ordered.Grid

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem data : Cert 18999 98550000000 0 439999 129974470013 903952 :=
  (.join (.join gridDataBlock01 gridDataBlock02) (.join gridDataBlock03 (.join gridDataBlock04 gridDataBlock05)))

end SpectralChen.Intervals.Rows.Ordered.Grid
end
