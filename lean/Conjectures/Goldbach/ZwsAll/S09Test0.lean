import Conjectures.Goldbach.ZwsAll.Batch28

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Intervals.S09.S09Test0 -/
section
namespace SignedReflection.Reciprocal.S09

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem cert0 : Verify 0 = true := by decide +kernel

end SignedReflection.Reciprocal.S09
end
