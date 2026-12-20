import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row15BankA

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row15
noncomputable section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def bankCache1 : {x : ℕ // x =
    Store.valueBundle m (Store.listOf (pageBank m viaSeed blockFace.code) ((allOuts.drop 106).take 106))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def bankCache2 : {x : ℕ // x =
    Store.valueBundle m (Store.listOf (pageBank m viaSeed blockFace.code) (allOuts.drop 212))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

def cache : Cache m (evaluateBank m viaSeed blockFace.gates) allOuts :=
  Cache.ordinary blockFace (Outer186OrderTwo.Trim.cacheFromThree 106 106 bankCache0 bankCache1 bankCache2)

theorem bank_eq : evaluateBank m viaSeed blockFace.gates = directBank m (pData.packedAtoms inputs) blockFace := by
  rw [viaSeed_eq]
  unfold init directBank
  rw [storage_eq]
  rfl

end
end Outer186OrderTwo.Row15
