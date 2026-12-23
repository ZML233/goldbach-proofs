import Conjectures.TriangleLogSaving.Jr13.G276Jr13Uniform
import Conjectures.TriangleLogSaving.Jr13.G278Jr13Clique

namespace JR13
open Finset Filter

noncomputable section
variable [TableGeometry] [PacketCertificates]

theorem eventual_recovery [DisjointCertificates] :
    ∃ N : ℕ, ∀ L : Layout, N ≤ L.K → L.v < 1120 → recovers L :=
  eventual_recovery_from_stability (stable_cases_of_events PacketCase.eventually_stable)

end
end JR13
