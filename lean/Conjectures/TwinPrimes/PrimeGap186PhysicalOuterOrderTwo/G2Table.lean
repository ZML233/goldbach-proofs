import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FastProfile

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.G2
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def g2Full : {v : ℕ // v = Swift.mulN N 138 69 69 FiberTable.directGUp FiberTable.directGUp} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

def profG2Raw (raw first len : ℕ) : Row :=
  let g2 := Swift.between first len g2Full.val
  let u := Swift.mulN len (138 + 226) 138 226 g2 (Swift.between first len raw)
  let a := Swift.fullQuotient len (u <<< 72)
  ⟨a, digitSum lanes a, len⟩

def profG2 (f : Family) (k first len : ℕ) : Row :=
  profG2Raw (f.raw k) first len

theorem g2Between_eq {first len : ℕ} (hn : first + len ≤ N) :
    Swift.between first len g2Full.val =
      Swift.mulN len 138 69 69 (Swift.between first len FiberTable.directGUp)
        (Swift.between first len FiberTable.directGUp) := by
  have hq : ∀ i < N, get lanes FiberTable.directGUp i < 2 ^ 69 := by
    intro i hi
    rw [show lanes = 480 by decide, FiberTable.directGUp_get hi]
    exact (Nat.add_le_add_right (FiberTable.G_le hi) 1).trans_lt (by decide)
  have hq_sub : ∀ i < len, get lanes (Swift.between first len FiberTable.directGUp) i < 2 ^ 69 := by
    intro i hi
    rw [Swift.between_get first len _ hi]
    exact hq (first + i) (by omega)
  rw [g2Full.property,
    Swift.mulN_eq (by decide) (by decide) le_rfl hq hq,
    Swift.mulN_eq (by decide) (by decide) le_rfl hq_sub hq_sub]
  have hfit : ∀ j < N, get lanes FiberTable.directGUp j * get lanes FiberTable.directGUp j < 2 ^ lanes :=
    fun j hj => (Nat.mul_lt_mul_of_lt_of_lt (hq j hj) (hq j hj)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
  rw [Swift.between, lowField_pack]
  conv_lhs => rw [pack]
  conv_rhs => rw [pack]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [get_shiftRight, get_pack (by omega : first + i < N) _ hfit,
    Swift.between_get first len _ hi']

theorem profG2Raw_eq (raw : ℕ) {first len : ℕ} (hn : first + len ≤ N) :
    profG2Raw raw first len =
      let a := Swift.profileFast len 226 72 (Swift.between first len raw)
        (Swift.between first len FiberTable.directGUp)
      ⟨a, digitSum lanes a, len⟩ := by
  unfold profG2Raw Swift.profileFast
  rw [g2Between_eq hn]

theorem profG2_eq (f : Family) (k : ℕ) {first len : ℕ} (hn : first + len ≤ N) :
    profG2 f k first len = Outer186OrderTwo.Trim.prof f k first len :=
  profG2Raw_eq (f.raw k) hn

end
end Outer186OrderTwo.G2
