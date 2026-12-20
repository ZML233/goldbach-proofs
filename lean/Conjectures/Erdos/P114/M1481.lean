import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1408
open Inclusion
namespace EHP.QuarticCertificates.S1P108
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 108) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16972192) 24) (Dyadic.ofIntWithPrec (-16584480) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 25826094 24) (Dyadic.ofIntWithPrec 26650953 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11546341 24) (Dyadic.ofIntWithPrec 12082133 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-26344791) 24) (Dyadic.ofIntWithPrec (-26126227) 24)), (.singleton 0)⟩
  F := (26344791 / 16777216)
  G := (1492917 / 2097152)
  gamma := (12276575 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S1P108
