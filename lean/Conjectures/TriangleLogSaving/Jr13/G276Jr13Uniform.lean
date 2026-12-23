import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketCase
import Conjectures.TriangleLogSaving.Je09.Five

/- The asymptotic packet argument is from the verified JE09 community proof,
   Conjectures.TriangleLogSaving.Je09.Five, commit
   cf84d48d5d1f055a50680fc29f5047e97f87b230.
   This interface permits a finite family of row types and initial offsets. -/

namespace JR13

open Filter
open Puncture (V)
open TLS09 (Clear rate shift system4 tailValue)

theorem PacketCase.eventually_stable (g : PacketCase) :
    ∀ᶠ K : ℕ in atTop, g.stable K := by
  exact TLS09.eventually_unique g.a g.b g.c g.d g.global g.p g.q g.r g.t
    g.initial g.terminal

theorem uniform_packet_cases {ι : Type} [Finite ι] (cases : ι → PacketCase) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → ∀ i : ι, (cases i).stable K := by
  apply eventually_atTop.mp
  simp only [eventually_all]
  intro i
  exact (cases i).eventually_stable

end JR13
