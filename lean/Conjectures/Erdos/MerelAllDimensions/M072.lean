import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M071

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Vojta.TangentVectors.AuxiliaryPolynomial
section
open MvPolynomial WittJet JetCount Fintype Real
open ENNReal (ofReal)
namespace JetCount
variable {p m l y B : ℕ} [Fact p.Prime] (hm : m = 2 ^ l) (hB : 0 < B)
include hm hB
theorem meanDeficit_le_div {c : ℕ} (hc : c + 2 * p ^ m + (y + 1) * B ≤ l * B) :
    meanDeficit p m (log 2 / B) c ≤ B / 2 ^ 2 ^ y := by
  have le : y + 1 ≤ l := le_of_mul_le_mul_right (le_of_add_le_right hc) hB
  obtain ⟨t, rfl⟩ := exists_add_of_le le
  have below : c + 2 * p ^ m ≤ t * B := by lia
  have m_eq : m = 2 * (2 ^ y * 2 ^ t) := hm.trans (by ring)
  calc _ ≤ ofReal (17 / 32 * ((1 / 2) ^ 2 ^ y * B)) :=
        meanDeficit_le_pow_mul hB below (by positivity) (by simp [m_eq])
    _ ≤ ofReal (B / 2 ^ 2 ^ y) := by
        grw [one_div_pow, one_div_mul_eq_div, show (17 / 32 : ℝ) ≤ 1 by norm_num, one_mul]
    _ = _ := by simp [ENNReal.ofReal_div_of_pos]
theorem le_meanDeficit : B ≤ meanDeficit p m (log 2 / B) ((l + 3) * B) := by
  grw [← meanDeficit_add_le (n := 1) (y := B) hm hB le_rfl (by lia)]
  simp
end JetCount
namespace LogTangent.ShortTangentParameters
variable {ι ν : Type} [Fintype ι] [Fintype ν] (P : ShortTangentParameters (ν ⊕ ι)) {p : ℕ}
  [Fact p.Prime]
theorem mul_meanDeficit_add_le (s : Bool) :
    (card (ν ⊕ ι)) * ((meanDeficit p P.jetOrder (log 2 / ((degreeUnit P * p ^ jetOrder P) : ℕ))
      ((P.leastDegree + P.degreeUnit) * p ^ P.jetOrder + 1) + 4 * ((degreeUnit P * p ^ jetOrder P) : ℕ) *
      tailBound P.jetOrder (log 2 / ((degreeUnit P * p ^ jetOrder P) : ℕ)) (P.degree s * p ^ P.jetOrder : ℕ)) *
        (4 * ((degreeUnit P * p ^ jetOrder P) : ℕ) + P.degree s * p ^ P.jetOrder) ^ ((card (ν ⊕ ι)) - 1)) ≤ ((degreeUnit P * p ^ jetOrder P) : ℕ) ^ (card (ν ⊕ ι)) / 4 := by
  set T := P.degreeInUnits s
  set β := log 2 / ((degreeUnit P * p ^ jetOrder P) : ℕ)
  set c := (P.leastDegree + P.degreeUnit) * p ^ P.jetOrder + 1
  obtain ⟨ϖ, le_pow : ϖ ≤ 2 ^ P.tailExponent, le_T : P.logJetOrder + ϖ ≤ T, count_le⟩ :=
    P.exists_mul_pow_le_two_pow s
  have le_B : p ^ P.jetOrder ≤ (degreeUnit P * p ^ jetOrder P) := Nat.le_mul_of_pos_left _ P.degreeUnit_pos
  have hB : 0 < (degreeUnit P * p ^ jetOrder P) := (NeZero.pos _).trans_le le_B
  have least : P.leastDegree * p ^ P.jetOrder + P.degreeGap * (degreeUnit P * p ^ jetOrder P) = P.logJetOrder * (degreeUnit P * p ^ jetOrder P) := by
    grind [P.leastDegree_add_eq, M_eq]
  have room : c + 2 * p ^ P.jetOrder + (P.tailExponent + 1) * (degreeUnit P * p ^ jetOrder P) ≤ P.logJetOrder * (degreeUnit P * p ^ jetOrder P) := by lia
  have one_le : 1 ≤ T := (P.degreeInUnits_mem s).1.trans' (by lia)
  set b : ENNReal := Nat.cast (degreeUnit P * p ^ jetOrder P)
  have lower_tail : meanDeficit p P.jetOrder β c ≤ T * b / 2 ^ ϖ :=
    calc _ ≤ b / 2 ^ 2 ^ P.tailExponent := meanDeficit_le_div rfl hB room
      _ ≤ T * b / 2 ^ ϖ := by
          gcongr
          exacts [le_mul_of_one_le_left' (mod_cast one_le), one_le_two]
  have upper_tail : tailBound P.jetOrder β (P.degree s * p ^ P.jetOrder : ℕ) ≤ 1 / 2 ^ ϖ :=
    tailBound_le_one_div_two_pow rfl hB (by grw [le_T, ← mul_assoc, degree])
  have degree_eq : (P.degree s * p ^ P.jetOrder : ENNReal) = T * ((degreeUnit P * p ^ jetOrder P) : ℕ) := mod_cast mul_assoc ..
  replace count_le : (4 * ((card (ν ⊕ ι)) * (4 + T) ^ (card (ν ⊕ ι))) : ENNReal) ≤ 2 ^ ϖ := mod_cast count_le
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  calc _ ≤ (card (ν ⊕ ι)) * ((T * b / 2 ^ ϖ + 4 * b / 2 ^ ϖ) * (4 * b + T * b) ^ ((card (ν ⊕ ι)) - 1)) * 4 := by
        grw [lower_tail, upper_tail, mul_one_div, degree_eq]
    _ = b ^ (card (ν ⊕ ι)) * (4 * ((card (ν ⊕ ι)) * (4 + T) ^ (card (ν ⊕ ι))) / 2 ^ ϖ) := by
        rw [← add_mul 4, mul_pow]
        cases (card (ν ⊕ ι)) <;> simp [div_eq_mul_inv]
        ring
    _ ≤ b ^ (card (ν ⊕ ι)) := by grw [count_le, ENNReal.div_self_le_one, mul_one]
theorem exists_isAuxiliary {K : Type} [Field K] [CharP K p]
    {c : Bool → ν ⊕ ι → MvPolynomial ι (WittVector p K)} (origin : c false = 0)
    (hc : ∀ l, (c true l).totalDegree ≤ P.H) : ∃ Q : JetRing K _ (P.jetOrder + 1), Q ≠ 0 ∧
      ∀ s, IsAuxiliary p (P.degree s) (P.poleOrder s) (pullback _ (graphShear (c s)) Q) := by
  classical
  set C := P.degreeUnit
  let d := (P.logJetOrder + 3) * C
  have hC : 0 < C := P.degreeUnit_pos
  have lt_M : d + C < P.M := by
    rw [M_eq]
    lia
  have degree_lt (s j) : d * ∑ l, (graphShear (c s) l).degreeOf j + C < P.degree s := by
    cases s with
    | false =>
      simpa [origin, graphShear, degreeOf_X] using lt_M
    | true =>
      have shear_le (l) : (graphShear (c true) l).totalDegree ≤ P.H :=
        totalDegree_graphShear_le P.H_pos hc l
      have pos : 0 < ((card (ν ⊕ ι)) + 1) * P.H := by positivity [P.H_pos]
      calc _ ≤ (d + C) * (((card (ν ⊕ ι)) + 1) * P.H) := by
            grw [degreeOf_le_totalDegree, shear_le, add_mul d, ← Nat.le_mul_of_pos_right C pos]
            gcongr
            simp [add_one_mul]
        _ < P.M * (((card (ν ⊕ ι)) + 1) * P.H) := by gcongr
        _ = P.H * (((card (ν ⊕ ι)) + 1) * (P.logJetOrder + P.degreeGap)) * C := by
            rw [M_eq]
            ring
        _ ≤ P.degree true := by
            grw [P.mul_add_degreeGap_le_jetOrder]
            rfl
  have hB : 0 < (degreeUnit P * p ^ jetOrder P) := mul_pos hC (NeZero.pos _)
  refine WittJet.exists_isAuxiliary hB (NeZero.ne _) (margin := by lia) degree_lt (few := ?_)
  calc _ ≤ ∑' _ : Bool, (((degreeUnit P * p ^ jetOrder P) : ℕ) : ENNReal) ^ (card (ν ⊕ ι)) / 4 := tsum_le_tsum P.mul_meanDeficit_add_le
    _ < (((degreeUnit P * p ^ jetOrder P) : ℕ) : ENNReal) ^ (card (ν ⊕ ι)) := by
        rw [tsum_bool, ← ENNReal.add_div, ENNReal.div_lt_iff (by simp) (by simp)]
        exact mod_cast by linarith [pow_pos hB (card (ν ⊕ ι))]
    _ ≤ meanDeficit p P.jetOrder (log 2 / ((degreeUnit P * p ^ jetOrder P) : ℕ)) (d * p ^ P.jetOrder) ^ (card (ν ⊕ ι)) := by
        grw [mul_assoc, ← le_meanDeficit rfl hB]
end LogTangent.ShortTangentParameters
end
