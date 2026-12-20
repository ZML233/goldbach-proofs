import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRegularityLoss

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SingleSieveRemainder.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem single_coefficient_remainder_power {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, ∀ H : ℝ, Real.exp (δ * B) ≤ H →
      singleCoefficientRemainder B (sieveCutoff (δ / 8) B) ≤ H / (B : ℝ)^10 := by
  have hlim : Tendsto (fun B : ℕ => 4 * ((B : ℝ)^11 / Real.exp ((3 * δ / 4) * B)))
      atTop (𝓝 0) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 11 (by linarith : 0 < 3 * δ / 4)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, mul_zero] using (h.comp tendsto_natCast_atTop_atTop).const_mul 4
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    coefficientScale_eventually_le, sieveCutoff_eventually (by linarith : 0 < δ / 8),
    eventually_gt_atTop 0] with B hsmall hscale hcut hB
  intro H hH
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hF : 1 ≤ Real.exp ((δ / 8) * B) := Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hB0.le)
  have hZ0 : (0 : ℝ) ≤ sieveCutoff (δ / 8) B := Nat.cast_nonneg _
  have hZplus : (sieveCutoff (δ / 8) B + 1 : ℝ) ≤ 2 * Real.exp ((δ / 8) * B) := by
    linarith only [hcut.2.2.2, hF]
  have hbound : singleCoefficientRemainder B (sieveCutoff (δ / 8) B) ≤
      4 * (B : ℝ) * Real.exp ((δ / 4) * B) := by
    calc
      _ ≤ (B : ℝ) * (2 * (2 * Real.exp ((δ / 8) * B)) * Real.exp ((δ / 8) * B)) := by
        unfold singleCoefficientRemainder
        apply mul_le_mul hscale _ (by positivity) hB0.le
        gcongr
        exact hcut.2.2.2
      _ = _ := by
        rw [show (δ / 4) * (B : ℝ) = (δ / 8) * B + (δ / 8) * B by ring, Real.exp_add]
        ring
  have hsmall' : 4 * (B : ℝ)^11 ≤ Real.exp ((3 * δ / 4) * B) := by
    apply (div_le_one (Real.exp_pos _)).mp
    convert hsmall using 1
    ring
  have htotal : (4 * (B : ℝ) * Real.exp ((δ / 4) * B)) * (B : ℝ)^10 ≤ Real.exp (δ * B) := by
    calc
      _ = (4 * (B : ℝ)^11) * Real.exp ((δ / 4) * B) := by ring
      _ ≤ Real.exp ((3 * δ / 4) * B) * Real.exp ((δ / 4) * B) :=
        mul_le_mul_of_nonneg_right hsmall' (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (le_div_iff₀ (pow_pos hB0 10)).mpr
  exact ((mul_le_mul_of_nonneg_right hbound (pow_nonneg hB0.le 10)).trans htotal).trans hH

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SingleSieveMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem single_coefficient_mean_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ u v : ℕ, u ≤ v →
      Real.exp (δ * B) ≤ (v : ℝ) - u →
      (∑ n ∈ Ico u v, coefficientWeight B n) ≤ C * ((v : ℝ) - u) := by
  obtain ⟨C, hC, hbound⟩ := single_coefficient_exp_moment hFord hM (by linarith : 0 < δ / 16)
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  filter_upwards [sieveCutoff_eventually (by linarith : 0 < δ / 8),
    single_coefficient_remainder_power hδ, eventually_gt_atTop 1] with B hcut hrem hB
  intro u v huv hlen
  have hb := hbound B (sieveCutoff (δ / 8) B) u v hB hcut.1 hcut.2.1
    (by linarith only [hcut.2.2.1]) huv ∅ 0 (by norm_num)
  have hm : (∑ n ∈ Ico u v, coefficientWeight B n) ≤ C * ((v : ℝ) - u) +
      singleCoefficientRemainder B (sieveCutoff (δ / 8) B) := by
    simpa [tiltedCoefficientWeight, singleCoefficientRemainder] using hb
  have hH : 0 ≤ (v : ℝ) - u := (Real.exp_pos _).le.trans hlen
  have hp : (1 : ℝ) ≤ (B : ℝ)^10 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ B))
  have he := (hrem _ hlen).trans (div_le_self hH hp)
  nlinarith only [hm, he]

end JointDickman

end OAI

end
