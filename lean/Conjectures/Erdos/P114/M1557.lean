import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1408
open Inclusion
namespace EHP.QuarticCertificates.S2P107
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 107) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16321639) 24) (Dyadic.ofIntWithPrec (-15975363) 24)), (.Icc (Dyadic.ofIntWithPrec (-4690185) 24) (Dyadic.ofIntWithPrec (-4417011) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19952401 24) (Dyadic.ofIntWithPrec 20543871 24)), (.Icc (Dyadic.ofIntWithPrec 3133310 24) (Dyadic.ofIntWithPrec 3661956 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8866549 24) (Dyadic.ofIntWithPrec 9248540 24)), (.Icc (Dyadic.ofIntWithPrec 240145 24) (Dyadic.ofIntWithPrec 622713 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20459784) 24) (Dyadic.ofIntWithPrec (-20356379) 24)), (.Icc (Dyadic.ofIntWithPrec (-2288140) 24) (Dyadic.ofIntWithPrec (-2160995) 24))⟩
  F := (20587335 / 16777216)
  G := (9146255 / 16777216)
  gamma := (3390837 / 4194304)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S2P107
