import Conjectures.Erdos.P114.M0289
namespace EHP.Certificates
def ConditionalDescentStep.radialCheck (s : ConditionalDescentStep) (n : ℕ)
    (old : Array ℕ) (line : ℚ) (r : RadialSamplingRow) : Prop :=
  2 ≤ s.k ∧ s.k+3 ≤ n ∧ n-s.k ≤ 17 ∧ 0 ≤ s.sample ∧ 0 < s.gain ∧
  r.valid n s.k s.sample ∧ s.gain ≤ samplingFactorLower s.k ∧ s.after.size = n-s.k+1 ∧
  descentRadiusCover n (n-s.k) old s.after line s.sample s.gain 0 s.bands = true
instance (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) (r : RadialSamplingRow) : Decidable (s.radialCheck n old line r) := by
  unfold ConditionalDescentStep.radialCheck
  infer_instance
end EHP.Certificates
