import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Defs
import Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal
import Conjectures.TwinPrimes.OddtwinSmallBandElimination
import Conjectures.TwinPrimes.OddtwinUpperBandElimination
import Conjectures.TwinPrimes.OddtwinLowerBandCompression
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation

namespace ElementaryKernelTransport

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma inputs (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) : Good F := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal F h2
  · exact Conjectures.TwinPrimes.OddtwinSmallBandElimination F h2
  · exact Conjectures.TwinPrimes.OddtwinUpperBandElimination F h2
  · exact Conjectures.TwinPrimes.OddtwinLowerBandCompression F h2
  · exact Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation F h2

end ElementaryKernelTransport
