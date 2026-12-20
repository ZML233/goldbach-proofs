import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstFormMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinLabels
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.NumericSieveError
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinLabelAmplification.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem binLabel_auxiliary_multipliers {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (B : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ (auxiliaryPrimes B).powerset, ∀ m : ℕ,
      binLabel (fun i => primeBin x J (k i)) z ((∏ p ∈ A, p)*m) =
        binLabel (fun i => primeBin x J (k i)) z m := by
  apply (eventually_all_finset (auxiliaryPrimes B).powerset).mpr
  intro A hA
  have ha : 0 < ∏ p ∈ A, p := prod_pos (fun p hp =>
    (auxiliaryPrimes_prime B p (mem_powerset.mp hA hp)).pos)
  exact binLabel_eventually_mul_invariant J hJ k hk z (ne_of_gt ha)


theorem binLabel_amplification_first_form {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i) (z : ι → ℂ)
    (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (H : ℕ → ℕ → ℂ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range N, (star (binLabel (fun i => primeBin (N : ℝ) J (k i)) z n) * H N n) *
        (arithmeticSubsetAmplification B L τ C (fun a c => u c * v a c) n : ℂ)) / (N : ℂ) =
      (1 / (B : ℂ)) * firstDivisorForm B L τ C u v
        (binLabel (fun i => primeBin (N : ℝ) J (k i)) z) (H N) N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (binLabel_auxiliary_multipliers J hJ k hk z B)] with N hN
  rw [arithmeticAmplification_reindex]
  have h := amplification_first_form B L τ C u v
    (binLabel (fun i => primeBin (N : ℝ) J (k i)) z) (H N) N hN
  rw [mul_div_assoc, h]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RampDensityIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory Set

open Classical in
theorem clippedIntervalIntegral_eq_indicator (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (θ : ℝ) :
    clippedIntervalIntegral f θ a b 0 = ∫ s in a..b, if θ < s then f s else 0 := by
  have heq : (fun s => if θ < s then f s else 0) = (Ioi θ).indicator f := by
    funext s
    rfl
  rw [heq, intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi]
  unfold clippedIntervalIntegral
  simp only [sub_zero]
  by_cases h : max θ a ≤ b
  · rw [ite_eq_left h, intervalIntegral.integral_of_le h, max_comm]
  · rw [ite_eq_right h]
    have hempty : Ioc (max a θ) b = ∅ := Ioc_eq_empty_of_le (by simpa [max_comm] using (le_of_not_ge h))
    rw [hempty]
    simp

open Classical in
theorem indicator_density_rectangle_integrable (f : ℝ → ℝ) (hf : Continuous f)
    (lo hi a b : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => if p.1 < p.2 then f p.2 else 0)
      (uIoc lo hi ×ˢ uIoc a b) := by
  have hbase : IntegrableOn (fun p : ℝ × ℝ => f p.2) (uIcc lo hi ×ˢ uIcc a b) :=
    (hf.comp continuous_snd).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have hsmall := hbase.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have h := hsmall.indicator hset
  convert h using 1
  funext p
  rfl

open Classical in

theorem rampIntervalIntegral_eq_density (f : ℝ → ℝ) (hf : Continuous f)
    {lo hi a b : ℝ} (hlohi : lo < hi) (hab : a ≤ b) :
    rampIntervalIntegral f lo hi a b 0 =
      ∫ s in a..b, averagingRamp lo hi s * f s := by
  unfold rampIntervalIntegral
  have hsharp : (fun θ => clippedIntervalIntegral f θ a b 0) =
      (fun θ => ∫ s in a..b, if θ < s then f s else 0) := by
    funext θ
    exact clippedIntervalIntegral_eq_indicator f hab θ
  rw [hsharp, intervalIntegral_intervalIntegral_swap (F := fun θ s => if θ < s then f s else 0)
    (a := lo) (b := hi) (c := a) (d := b) (indicator_density_rectangle_integrable f hf lo hi a b)]
  have hin (s : ℝ) : (∫ θ in lo..hi, if θ < s then f s else 0) =
      (hi - lo) * (averagingRamp lo hi s * f s) := by
    have heq : (fun θ => if θ < s then f s else 0) =
        (fun θ => (if θ < s then (1 : ℝ) else 0) * f s) := by
      funext θ
      split_ifs <;> simp
    rw [heq, intervalIntegral.integral_mul_const, integral_strict_cutoff hlohi.le]
    unfold averagingRamp
    field_simp [(sub_pos.mpr hlohi).ne']
  simp_rw [hin]
  rw [intervalIntegral.integral_const_mul]
  exact mul_div_cancel_left₀ _ (sub_pos.mpr hlohi).ne'

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RampDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped NNReal

noncomputable def rampDensity (f : ℝ → ℝ) (lo hi x : ℝ) : ℝ :=
  averagingRamp lo hi x * f (max lo x)

theorem rampDensity_zero (f : ℝ → ℝ) {lo hi x : ℝ} (hlohi : lo < hi) (hx : x ≤ lo) :
    rampDensity f lo hi x = 0 := by
  simp only [rampDensity, averagingRamp_zero hlohi hx, zero_mul]

theorem rampDensity_eq (f : ℝ → ℝ) {lo hi x : ℝ} (hx : lo ≤ x) :
    rampDensity f lo hi x = averagingRamp lo hi x * f x := by
  simp only [rampDensity, max_eq_right hx]

theorem rampDensity_bound (f : ℝ → ℝ) {lo hi M : ℝ} (hlohi : lo < hi)
    (hbound : ∀ x ∈ Set.Ici lo, |f x| ≤ M) (x : ℝ) :
    |rampDensity f lo hi x| ≤ M := by
  have hr := averagingRamp_bounds hlohi x
  have hf := hbound (max lo x) (Set.mem_Ici.mpr (le_max_left _ _))
  rw [rampDensity, abs_mul, abs_of_nonneg hr.1]
  exact (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)).trans (by simpa using hf)

theorem clampedDensity_lipschitz (f : ℝ → ℝ) {lo : ℝ} {L : ℝ≥0}
    (hLip : LipschitzOnWith L f (Set.Ici lo)) :
    LipschitzWith L (fun x => f (max lo x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hLip.dist_le_mul (max lo x) (Set.mem_Ici.mpr (le_max_left lo x))
    (max lo y) (Set.mem_Ici.mpr (le_max_left lo y))
  have hm : dist (max lo x) (max lo y) ≤ dist x y := by
    simpa only [id_eq, NNReal.coe_one, one_mul] using (LipschitzWith.id.const_max lo).dist_le_mul x y
  exact h.trans (mul_le_mul_of_nonneg_left hm L.coe_nonneg)

theorem rampDensity_lipschitz (f : ℝ → ℝ) {lo hi : ℝ} {M L : ℝ≥0}
    (hlohi : lo < hi) (hbound : ∀ x ∈ Set.Ici lo, |f x| ≤ M)
    (hLip : LipschitzOnWith L f (Set.Ici lo)) :
    LipschitzWith ⟨(L : ℝ) + (1 / (hi - lo)) * (M : ℝ), by positivity⟩ (rampDensity f lo hi) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hrx := averagingRamp_bounds hlohi x
  have hrd := (averagingRamp_lipschitz hlohi).dist_le_mul x y
  have hfd := (clampedDensity_lipschitz f hLip).dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hrd hfd
  have hfy := hbound (max lo y) (Set.mem_Ici.mpr (le_max_left _ _))
  change |rampDensity f lo hi x - rampDensity f lo hi y| ≤
    ((L : ℝ) + (1 / (hi - lo)) * (M : ℝ)) * |x - y|
  calc
    _ = |averagingRamp lo hi x * (f (max lo x) - f (max lo y)) +
      (averagingRamp lo hi x - averagingRamp lo hi y) * f (max lo y)| := by
        unfold rampDensity
        congr 1
        ring
    _ ≤ |averagingRamp lo hi x * (f (max lo x) - f (max lo y))| +
      |(averagingRamp lo hi x - averagingRamp lo hi y) * f (max lo y)| := abs_add_le _ _
    _ ≤ (L : ℝ) * |x - y| + ((1 / (hi - lo)) * |x - y|) * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hrx.1]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_right hrx.2 (abs_nonneg _)).trans (by simpa using hfd)
      · exact mul_le_mul hrd hfy (abs_nonneg _) (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RampProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory Set
open scoped NNReal

open Classical in
theorem clippedIntervalIntegral_congr_above (f g : ℝ → ℝ) {lo θ : ℝ}
    (hθ : lo ≤ θ) (hfg : ∀ s ∈ Ici lo, f s = g s) (a b t : ℝ) :
    clippedIntervalIntegral f θ a b t = clippedIntervalIntegral g θ a b t := by
  unfold clippedIntervalIntegral
  split_ifs with hab
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact hfg s (hθ.trans ((le_max_left _ _).trans hs.1))
  · rfl

open Classical in
theorem rampIntervalIntegral_eq_rampDensity (f : ℝ → ℝ) {lo hi : ℝ} {L : ℝ≥0}
    (hlohi : lo < hi) (hLip : LipschitzOnWith L f (Ici lo))
    {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    rampIntervalIntegral f lo hi a b t =
      ∫ x in a..b, rampDensity f lo hi (x - t) := by
  let g : ℝ → ℝ := fun s => f (max lo s)
  have hg : Continuous g := (clampedDensity_lipschitz f hLip).continuous
  have heq : rampIntervalIntegral f lo hi a b t =
      rampIntervalIntegral g lo hi (a - t) (b - t) 0 := by
    unfold rampIntervalIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hlohi.le] at hθ
    have hc := clippedIntervalIntegral_congr_above f g hθ.1
      (fun s hs => by simp only [g, max_eq_right (Set.mem_Ici.mp hs)]) a b t
    simpa only [clippedIntervalIntegral, sub_zero] using hc
  rw [heq, rampIntervalIntegral_eq_density g hg hlohi (sub_le_sub_right hab t)]
  rw [intervalIntegral.integral_comp_sub_right]
  rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CellAverageProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory
open scoped NNReal

theorem cellAverage_profile_error {f : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L f)
    {a b : ℝ} (hab : a < b) (t : ℝ) :
    |(∫ x in a..b, f (x - t)) / (b - a) - f (a - t)| ≤ L * (b - a) := by
  have hint : IntervalIntegrable (fun x => f (x - t)) volume a b :=
    (hLip.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have heq : (∫ x in a..b, f (x - t)) / (b - a) - f (a - t) =
      (∫ x in a..b, f (x - t) - f (a - t)) / (b - a) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [(sub_pos.mpr hab).ne']
  rw [heq, abs_div, abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun x => f (x - t) - f (a - t))
    (C := (L : ℝ) * (b - a)) (fun x hx => by
      rw [Set.uIoc_of_le hab.le] at hx
      rcases hx with ⟨hxa, hxb⟩
      have hh := hLip.dist_le_mul (x - t) (a - t)
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, abs_of_nonneg (by linarith : 0 ≤ x - a)] at hh
      rw [Real.norm_eq_abs]
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith : x - a ≤ b - a) L.coe_nonneg))
  simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] using h


theorem normalizedCell_profile_error {f : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L f)
    {a b P φ ε : ℝ} (hab : a < b) (hφ : 0 < φ) (t : ℝ)
    (hlocal : |P - (∫ x in a..b, f (x - t)) / φ| ≤ ε) :
    |P / ((b - a) / φ) - f (a - t)| ≤ ε / ((b - a) / φ) + L * (b - a) := by
  have hm : 0 < (b - a) / φ := div_pos (sub_pos.mpr hab) hφ
  have heq : P / ((b - a) / φ) - f (a - t) =
      (P - (∫ x in a..b, f (x - t)) / φ) / ((b - a) / φ) +
      ((∫ x in a..b, f (x - t)) / (b - a) - f (a - t)) := by
    field_simp [hφ.ne', (sub_pos.mpr hab).ne']
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div, abs_of_pos hm]
    exact div_le_div_of_nonneg_right hlocal hm.le
  · exact cellAverage_profile_error hLip hab t

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PublishedRampProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter MeasureTheory
open scoped Topology NNReal

open Classical in
noncomputable def primeRampCell {D : Type*} [DecidableEq D]
    (B q : ℕ) (lower upper : D → ℝ) (lo hi : ℝ)
    (c : auxiliaryPrimes B → Bool) (a : D × (ZMod q)ˣ) : ℝ :=
  optionCellMass
    (fun e => quarterPrimeMass (auxiliaryPrimes B) e *
      averagingRamp lo hi (Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B))
    (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper) c) a

open Classical in

theorem primeRampProfile_from_published
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ v : ℕ → ℝ, v 0 = squarefreeLeadingConstant (1 / 4) ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ lo hi : ℝ, 0 < lo → lo < hi →
      ∃ M L : ℝ≥0, ∀ᶠ B : ℕ in atTop,
        (∀ x, |rampDensity (scaledRoughDensity v (1 / 4) H B) lo hi x| ≤ M) ∧
        LipschitzWith L (rampDensity (scaledRoughDensity v (1 / 4) H B) lo hi) ∧
        ∀ (D : Type*) [DecidableEq D], ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ lower upper : D → ℝ,
        (∀ d e s, s ∈ Set.Ioc (lower d) (upper d) → s ∈ Set.Ioc (lower e) (upper e) → d = e) →
        (∀ d, lower d < upper d) → (∀ d, upper d ≤ 16 / 5) →
        ∀ c : auxiliaryPrimes B → Bool, ∀ d : D, ∀ r : (ZMod q)ˣ,
        |primeRampCell B q lower upper lo hi c (d, r) -
          (∫ x in lower d..upper d,
            rampDensity (scaledRoughDensity v (1 / 4) H B) lo hi
              (x - Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B)) / q.totient| ≤
          C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨v, hv, _, H, C, hC, hlocal⟩ := primeRampCell_local_law hSD hSW hM
  refine ⟨v, hv, H, C, hC, ?_⟩
  intro lo hi hlo hlohi
  obtain ⟨M, hM0, L, hbound⟩ := scaledRoughDensity_bounded_lipschitz hM hMP v hv
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hlo H
  let M₀ : ℝ≥0 := ⟨M, hM0⟩
  let L₀ : ℝ≥0 := ⟨(L : ℝ) + (1 / (hi - lo)) * (M₀ : ℝ), by positivity⟩
  refine ⟨M₀, L₀, ?_⟩
  have hsmall : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ lo := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually (eventually_lt_nhds hlo)).mono (fun _ h => h.le)
  filter_upwards [hlocal, hbound, hsmall] with B hlocalB hboundB hsmallB
  refine ⟨rampDensity_bound _ hlohi hboundB.1,
    rampDensity_lipschitz _ hlohi hboundB.1 hboundB.2, ?_⟩
  intro D _ q _ hq lower upper hdisjoint horder hupper c d r
  have hh := hlocalB D q hq lo hi hsmallB hlohi lower upper hdisjoint hupper c d r
  rw [rampIntervalIntegral_eq_rampDensity _ hlohi hboundB.2 (horder d).le] at hh
  exact hh


theorem primeRampCell_normalized_error {D : Type*} [DecidableEq D]
    {v : ℕ → ℝ} {H B q : ℕ} {lower upper : D → ℝ} {lo hi : ℝ} {L : ℝ≥0} {ε : ℝ}
    (hφ : 0 < (q.totient : ℝ))
    (hLip : LipschitzWith L (rampDensity (scaledRoughDensity v (1 / 4) H B) lo hi))
    (c : auxiliaryPrimes B → Bool) (d : D) (r : (ZMod q)ˣ)
    (horder : lower d < upper d)
    (hlocal : |primeRampCell B q lower upper lo hi c (d, r) -
      (∫ x in lower d..upper d,
        rampDensity (scaledRoughDensity v (1 / 4) H B) lo hi
          (x - Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B)) / q.totient| ≤ ε) :
    |primeRampCell B q lower upper lo hi c (d, r) / ((upper d - lower d) / q.totient) -
      rampDensity (scaledRoughDensity v (1 / 4) H B) lo hi
        (lower d - Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B)| ≤
      ε / ((upper d - lower d) / q.totient) + L * (upper d - lower d) :=
  normalizedCell_profile_error hLip horder hφ _ hlocal

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeNumericAddition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def largeAdditionExponent (g Δ δ τ ε ℓ : ℝ) (d : ℕ) : ℝ :=
  g*(halfRankinExponent (min ((d : ℝ)/(g*ℓ)) (1/2))-1-weightBaseExponent)+
    3*Δ+δ+τ*Real.log 2+ε


theorem large_numeric_addition_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g κ Δ δ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hκ : 0 < κ) (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (τ C : ℝ) (e j b d : ℕ) (W : ℝ), 0 ≤ τ → τ ≤ 1 →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e*b : ℕ) ≤ Real.exp (κ*B) → (j : ℝ) ≤ (B : ℝ)^2 →
        2*(j : ℝ) ≤ W → Real.exp ((B : ℝ)^(g-Δ))/4 ≤ W →
        (∑ Z ∈ numericAdditionClass B L τ C e j b d W,
          (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
          K/(j : ℝ)*Real.exp
            (largeAdditionExponent g Δ δ τ ε (auxiliaryLogLength B) d*auxiliaryLogLength B) := by
  have hγ : 0 < g-2*Δ := by linarith
  have hγ1 : g-2*Δ < 1 := by linarith
  have ha : 0 < g-Δ := by linarith
  have hγa : g-2*Δ < g-Δ := by linarith
  obtain ⟨K,hK,hbound⟩ := numeric_addition_class_bound hFord hM hκ hγ hγ1 hε
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hbound,numeric_sieve_remainder_small ha hγa 10,
    auxiliaryLogLength_tendsto.eventually_gt_atTop 0,
    auxiliaryLogLength_between,eventually_gt_atTop 1] with B hB herr hℓ hℓB hB1
  intro τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ := auxiliaryLogLength B
  let x := (d : ℝ)/(g*ℓ)
  let r := min x (1/2)
  let q := max δ r
  let A := largeAdditionExponent g Δ δ τ ε ℓ d
  let P := ((1/2 : ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hBr : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le
  have hr : 0 ≤ r := le_min hx (by norm_num)
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hq : 0 < q := hδ.trans_le (le_max_left _ _)
  have hq1 : q ≤ 1/2 := max_le hδ1 hr1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPsmall : P ≤ Real.exp (3*ℓ) := numeric_rankin_prefactor_bound hg hg1 hℓ hτ1 hδ hδ1
  have hclass := hB L k τ C e j b d q W hk (by rw [hkg]; linarith)
    he hb hj hcut hej hsize hq (by linarith) hW
  rw [hkg] at hclass
  change (∑ Z ∈ numericAdditionClass B L τ C e j b d W,
    (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
      P*(K/(j : ℝ)*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ)+_) at hclass
  have hmain : P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ) ≤ Real.exp (A*ℓ) := by
    have hpow : ((1/2 : ℝ)/q)^d = Real.exp ((d : ℝ)*Real.log ((1/2 : ℝ)/q)) := by
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    have hxid : g*ℓ*x = (d : ℝ) := by dsimp only [x]; field_simp [hg.ne',show ℓ ≠ 0 from hℓ.ne']
    have hexp := numeric_rankin_exponent_bound (τ := τ) hg.le (by linarith : g-2*Δ ≤ g) hx hδ hδ1
    change -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2 ≤ _ at hexp
    have hgδ := mul_le_mul_of_nonneg_right hg1 hδ.le
    have hcoef : -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε ≤ A := by
      dsimp only [A,largeAdditionExponent,r] at *
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hℓ.le
    dsimp only [P]
    rw [hpow,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hexact : (d : ℝ)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
        (-(3/2-q)*(g-2*Δ)+ε)*ℓ =
        (-(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε)*ℓ := by
      calc
        _ = (g*ℓ*x)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
          (-(3/2-q)*(g-2*Δ)+ε)*ℓ := by rw [hxid]
        _ = _ := by ring
    rwa [hexact]
  have hA : -2 ≤ A := by
    have hF := halfRankinExponent_nonneg hr hr1
    have hbase : weightBaseExponent ≤ 1/2 := by
      unfold weightBaseExponent
      have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have hlog : 0 ≤ τ*Real.log 2 := mul_nonneg hτ (Real.log_nonneg (by norm_num))
    have hh : -2 ≤ g*(halfRankinExponent r-1-weightBaseExponent) := by
      have hp := mul_nonneg hg.le hF
      have hb' : g*weightBaseExponent ≤ g*(1/2) := mul_le_mul_of_nonneg_left hbase hg.le
      nlinarith
    dsimp only [A,largeAdditionExponent]
    change -2 ≤ g*(halfRankinExponent r-1-weightBaseExponent)+3*Δ+δ+τ*Real.log 2+ε
    linarith
  have hW0 : 0 < W := by linarith
  have herr' := herr j W hj hjB hWlarge
  have herrfinal : P*(4*(numericAdditionSieveCutoff B (g-2*Δ)+1 : ℝ)*
      (numericAdditionSieveCutoff B (g-2*Δ) : ℝ)^2/W) ≤ Real.exp (A*ℓ)/(j : ℝ) := by
    calc
      _ ≤ Real.exp (3*ℓ)*((B : ℝ)^(-(10 : ℝ))/(j : ℝ)) :=
        mul_le_mul hPsmall herr' (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3*ℓ-10*Real.log B)/(j : ℝ) := by
        rw [Real.rpow_def_of_pos hBr,← mul_div_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hjr.le
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hA hℓ.le
        have hupper : ℓ ≤ Real.log B := hℓB.2
        linarith
  refine hclass.trans ?_
  rw [mul_add]
  calc
    _ = K/(j : ℝ)*(P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ))+
        P*(4*(numericAdditionSieveCutoff B (g-2*Δ)+1 : ℝ)*
          (numericAdditionSieveCutoff B (g-2*Δ) : ℝ)^2/W) := by ring
    _ ≤ K/(j : ℝ)*Real.exp (A*ℓ)+Real.exp (A*ℓ)/(j : ℝ) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hmain (by positivity)) herrfinal
    _ = _ := by dsimp only [A,ℓ]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeLowNumericAddition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology


theorem large_low_numeric_addition_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g κ Δ δ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hκ : 0 < κ) (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (τ C : ℝ) (e j b d : ℕ) (W : ℝ), 0 ≤ τ → τ ≤ 1 →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e*b : ℕ) ≤ Real.exp (κ*B) → (j : ℝ) ≤ (B : ℝ)^2 →
        2*(j : ℝ) ≤ W → Real.exp ((B : ℝ)^(g-Δ))/4 ≤ W →
        (∑ Z ∈ lowNumericAdditionClass B L τ C e j b d W,
          (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
          K/(j : ℝ)*Real.exp
            (largeAdditionExponent g Δ δ τ ε (auxiliaryLogLength B) d*auxiliaryLogLength B) := by
  have hγ : 0 < g-2*Δ := by linarith
  have hγ1 : g-2*Δ < 1 := by linarith
  have ha : 0 < g-Δ := by linarith
  have hγa : g-2*Δ < g-Δ := by linarith
  obtain ⟨K,hK,hbound⟩ := low_numeric_addition_class_bound hFord hM hκ hγ hγ1 hε
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hbound,numeric_sieve_remainder_small ha hγa 10,
    auxiliaryLogLength_tendsto.eventually_gt_atTop 0,
    auxiliaryLogLength_between,eventually_gt_atTop 1] with B hB herr hℓ hℓB hB1
  intro τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ := auxiliaryLogLength B
  let x := (d : ℝ)/(g*ℓ)
  let r := min x (1/2)
  let q := max δ r
  let A := largeAdditionExponent g Δ δ τ ε ℓ d
  let P := ((1/2 : ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hBr : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le
  have hr : 0 ≤ r := le_min hx (by norm_num)
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hq : 0 < q := hδ.trans_le (le_max_left _ _)
  have hq1 : q ≤ 1/2 := max_le hδ1 hr1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPsmall : P ≤ Real.exp (3*ℓ) := numeric_rankin_prefactor_bound hg hg1 hℓ hτ1 hδ hδ1
  have hclass := hB L k τ C e j b d q W hk (by rw [hkg]; linarith)
    he hb hj hcut hej hsize hq (by linarith) hW
  rw [hkg] at hclass
  change (∑ Z ∈ lowNumericAdditionClass B L τ C e j b d W,
    (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
      P*(K/(j : ℝ)*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ)+_) at hclass
  have hmain : P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ) ≤ Real.exp (A*ℓ) := by
    have hpow : ((1/2 : ℝ)/q)^d = Real.exp ((d : ℝ)*Real.log ((1/2 : ℝ)/q)) := by
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    have hxid : g*ℓ*x = (d : ℝ) := by dsimp only [x]; field_simp [hg.ne',show ℓ ≠ 0 from hℓ.ne']
    have hexp := numeric_rankin_exponent_bound (τ := τ) hg.le (by linarith : g-2*Δ ≤ g) hx hδ hδ1
    change -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2 ≤ _ at hexp
    have hgδ := mul_le_mul_of_nonneg_right hg1 hδ.le
    have hcoef : -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε ≤ A := by
      dsimp only [A,largeAdditionExponent,r] at *
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hℓ.le
    dsimp only [P]
    rw [hpow,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hexact : (d : ℝ)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
        (-(3/2-q)*(g-2*Δ)+ε)*ℓ =
        (-(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε)*ℓ := by
      calc
        _ = (g*ℓ*x)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
          (-(3/2-q)*(g-2*Δ)+ε)*ℓ := by rw [hxid]
        _ = _ := by ring
    rwa [hexact]
  have hA : -2 ≤ A := by
    have hF := halfRankinExponent_nonneg hr hr1
    have hbase : weightBaseExponent ≤ 1/2 := by
      unfold weightBaseExponent
      have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have hlog : 0 ≤ τ*Real.log 2 := mul_nonneg hτ (Real.log_nonneg (by norm_num))
    have hh : -2 ≤ g*(halfRankinExponent r-1-weightBaseExponent) := by
      have hp := mul_nonneg hg.le hF
      have hb' : g*weightBaseExponent ≤ g*(1/2) := mul_le_mul_of_nonneg_left hbase hg.le
      nlinarith
    dsimp only [A,largeAdditionExponent]
    change -2 ≤ g*(halfRankinExponent r-1-weightBaseExponent)+3*Δ+δ+τ*Real.log 2+ε
    linarith
  have hW0 : 0 < W := by linarith
  have herr' := herr j W hj hjB hWlarge
  have herrfinal : P*(4*(numericAdditionSieveCutoff B (g-2*Δ)+1 : ℝ)*
      (numericAdditionSieveCutoff B (g-2*Δ) : ℝ)^2/W) ≤ Real.exp (A*ℓ)/(j : ℝ) := by
    calc
      _ ≤ Real.exp (3*ℓ)*((B : ℝ)^(-(10 : ℝ))/(j : ℝ)) :=
        mul_le_mul hPsmall herr' (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3*ℓ-10*Real.log B)/(j : ℝ) := by
        rw [Real.rpow_def_of_pos hBr,← mul_div_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hjr.le
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hA hℓ.le
        have hupper : ℓ ≤ Real.log B := hℓB.2
        linarith
  refine hclass.trans ?_
  rw [mul_add]
  calc
    _ = K/(j : ℝ)*(P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ))+
        P*(4*(numericAdditionSieveCutoff B (g-2*Δ)+1 : ℝ)*
          (numericAdditionSieveCutoff B (g-2*Δ) : ℝ)^2/W) := by ring
    _ ≤ K/(j : ℝ)*Real.exp (A*ℓ)+Real.exp (A*ℓ)/(j : ℝ) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hmain (by positivity)) herrfinal
    _ = _ := by dsimp only [A,ℓ]; ring

end JointDickman

end OAI

end
