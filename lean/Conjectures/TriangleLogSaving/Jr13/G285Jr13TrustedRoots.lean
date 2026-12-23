import Conjectures.TriangleLogSaving.Je09.DenseAll
import Conjectures.TriangleLogSaving.Jr13.G286Jr13AdjacencyChecksPart01
import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart08

namespace JR13

open Finset

def certifiedPackets : PacketCertificates :=
  packetsFromCertifiedRoots (fun i hi =>
    TLS09.rootTestPass i (Nat.zero_le i) (mem_range.mp hi)) certifiedAdjacency

end JR13
