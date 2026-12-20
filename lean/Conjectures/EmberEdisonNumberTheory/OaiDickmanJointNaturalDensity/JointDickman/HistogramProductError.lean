import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.NumericSieveError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeAdditionWindow
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/PublishedResidueChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def residueChannelError (M C T : ℝ) (B : ℕ) (m mass : ℝ) : ℝ :=
  8 * (T * ((B : ℝ) ^ (-(1 / 10 : ℝ)) + 1 / auxiliaryRatio B) ^ (1 / 4 : ℝ)) *
      (M + (C * (B : ℝ) ^ (-(80 : ℝ)) + 9 / (8 * (auxiliaryCutoff B : ℝ))) / m) +
    4 * ((2 * (C * (B : ℝ) ^ (-(80 : ℝ))) + (C * (B : ℝ) ^ (-(80 : ℝ))) ^ 2 +
      9 / (8 * (auxiliaryCutoff B : ℝ))) / (m * m)) * mass

open Classical in

theorem primeResidueChannel_from_published
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ M C T : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 < T ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (D : Type*) [Fintype D] [DecidableEq D],
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
      ∀ lower upper : D → ℝ,
      (∀ d e s, s ∈ Set.Ioc (lower d) (upper d) → s ∈ Set.Ioc (lower e) (upper e) → d = e) →
      (∀ d, 1 / 2 ≤ lower d) → (∀ d, lower d ≤ upper d) → (∀ d, upper d ≤ 16 / 5) →
      ∀ δ : ℝ, 0 < δ → (∀ d, upper d - lower d = δ) →
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      let m := δ / (q.totient : ℝ)
      let U := finiteChannel (fullPrimeMass (auxiliaryPrimes B)) (fun _ => m)
        (partialFairPrimeTransition (auxiliaryPrimes B) (logResidueCell B q lower upper)) f
      (∑ a : D × (ZMod q)ˣ, m * (U a - finiteResidueAverage (fun r => U (a.1, r))) ^ 2) ≤
        residueChannelError M C T B m (∑ _a : D × (ZMod q)ˣ, m) *
          ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨v, _, _, H, C₀, hC₀, hhigh⟩ := highExclusiveLogCell_local_law hSD hSW hM
  obtain ⟨M₁, C₁, hM₁, hC₁, hcommon⟩ := primeCommonLogCell_upper hSD hSW hM hMP
  obtain ⟨M₂, C₂, hM₂, hC₂, hmarginal⟩ := primeChannelMarginal_upper hSD hSW hM hMP
  obtain ⟨T, hT, htail⟩ := quarterPrimeMass_small_log_tail hM
  let M := M₁ + M₂
  let C := C₀ + C₁ + C₂
  have hM0 : 0 ≤ M := add_nonneg hM₁ hM₂
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
      (fun _ h => h.le)
  refine ⟨M, C, T, hM0, hC, hT, ?_⟩
  filter_upwards [hhigh, hcommon, hmarginal, htail, hsmall, eventually_ge_atTop 2]
    with B hhighB hcommonB hmarginalB htailB hsmallB hB
  intro D _ _ q _ hq lower upper hdisjoint hlower horder hupper δ hδ hwidth f
  let m := δ / (q.totient : ℝ)
  let E := C * (B : ℝ) ^ (-(80 : ℝ))
  let κ := 9 / (8 * (auxiliaryCutoff B : ℝ))
  let A := M + (E + κ) / m
  let low := lowPrimeLog (auxiliaryPrimes B) B ((B : ℝ) ^ (-(1 / 10 : ℝ)))
  let profile (c : auxiliaryPrimes B → Bool) (d : D) :=
    clippedIntervalIntegral (scaledRoughDensity v (1 / 4) H B)
      ((B : ℝ) ^ (-(1 / 10 : ℝ))) (lower d) (upper d)
      (Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B) / q.totient
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hm : 0 < m := div_pos hδ hφ
  have hE : 0 ≤ E := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg B) _)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hA : 0 ≤ A := add_nonneg hM0 (div_nonneg (add_nonneg hE hκ) hm.le)
  have hAM : A * m = M * m + E + κ := by dsimp [A]; field_simp; ring
  have hN : auxiliaryCutoff B ≠ 0 := pow_ne_zero _ (by omega)
  have hcut : ∀ p ∈ auxiliaryPrimes B, auxiliaryCutoff B < p := by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have hmar : ∀ a : D × (ZMod q)ˣ,
      independentCellMarginal (quarterPrimeMass (auxiliaryPrimes B))
        (quarterPrimeMass (auxiliaryPrimes B))
        (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper)) a ≤ A * m := by
    rintro ⟨d, r⟩
    have hb := hmarginalB D q hq lower upper hdisjoint (fun d => by linarith [hlower d])
      horder hupper d r
    rw [hwidth d] at hb
    have hMC : M₂ * δ / (q.totient : ℝ) ≤ M * m := by
      have hle : M₂ ≤ M := by dsimp [M]; linarith
      simpa only [m, mul_div_assoc] using
        mul_le_mul_of_nonneg_right hle (div_nonneg hδ.le hφ.le)
    have hEC : C₂ * (B : ℝ) ^ (-(80 : ℝ)) ≤ E := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
      dsimp [C]
      linarith
    rw [hAM]
    linarith
  have hcom : ∀ e, low e → ∀ a : D × (ZMod q)ˣ,
      optionCellMass (quarterPrimeMass (auxiliaryPrimes B))
        (fun c => primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper) c e) a ≤ A * m := by
    intro e he
    rintro ⟨d, r⟩
    have he' : lowPrimeLog (auxiliaryPrimes B) B (1 / 4) e := le_trans he hsmallB
    have hb := hcommonB D q hq lower upper hdisjoint hlower horder hupper e he' d r
    rw [hwidth d] at hb
    have hMC : M₁ * δ / (q.totient : ℝ) ≤ M * m := by
      have hle : M₁ ≤ M := by dsimp [M]; linarith
      simpa only [m, mul_div_assoc] using
        mul_le_mul_of_nonneg_right hle (div_nonneg hδ.le hφ.le)
    have hEC : C₁ * (B : ℝ) ^ (-(80 : ℝ)) ≤ E := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
      dsimp [C]
      linarith
    rw [hAM]
    linarith
  have hloc : ∀ c d r,
      |highExclusiveCell (quarterPrimeMass (auxiliaryPrimes B))
          (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper)) low c (d, r) -
        profile c d| ≤ E := by
    intro c d r
    refine (hhighB D q hq lower upper hdisjoint hupper c d r).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    dsimp [C]
    linarith
  have hout := partialFairPrimeResidueChannel_square_bound (auxiliaryPrimes B)
    (auxiliaryPrimes_prime B) hN hcut (logResidueCell B q lower upper) low profile hm hA hE
    hmar hcom hloc f
  have hσ : lowExclusiveProbability (quarterPrimeMass (auxiliaryPrimes B)) low ≤
      T * ((B : ℝ) ^ (-(1 / 10 : ℝ)) + 1 / auxiliaryRatio B) ^ (1 / 4 : ℝ) :=
    htailB _ (Real.rpow_nonneg (Nat.cast_nonneg B) _) (hsmallB.trans (by norm_num))
  have hin : 0 ≤ ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 :=
    sum_nonneg (fun x _ => mul_nonneg (fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B) x) (sq_nonneg _))
  refine hout.trans (mul_le_mul_of_nonneg_right ?_ hin)
  change 8 * lowExclusiveProbability (quarterPrimeMass (auxiliaryPrimes B)) low * A + _ ≤ _
  dsimp only [residueChannelError]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ (by norm_num : (0 : ℝ) ≤ 8)) hA) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueChannelDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

noncomputable def residueDecayEnvelope (M C T : ℝ) (B : ℕ) : ℝ :=
  8 * (T * ((B : ℝ) ^ (-(1 / 10 : ℝ)) + 1 / auxiliaryRatio B) ^ (1 / 4 : ℝ)) *
    (M + C * (B : ℝ) ^ (-(77 : ℝ)) + (9 / 8 : ℝ) * (B : ℝ) ^ (-(997 : ℝ))) +
  12 * (2 * C * (B : ℝ) ^ (-(74 : ℝ)) + C ^ 2 * (B : ℝ) ^ (-(154 : ℝ)) +
    (9 / 8 : ℝ) * (B : ℝ) ^ (-(994 : ℝ)))

theorem primeComparisonError_power {B : ℕ} (hB : 0 < B) :
    9 / (8 * (auxiliaryCutoff B : ℝ)) = (9 / 8 : ℝ) * (B : ℝ) ^ (-(1000 : ℝ)) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  rw [Real.rpow_neg hB0.le]
  norm_num [auxiliaryCutoff, Real.rpow_natCast]
  ring

theorem residueChannelError_at_min (M C T : ℝ) {B : ℕ} (hB : 0 < B) :
    residueChannelError M C T B ((B : ℝ) ^ (-(3 : ℝ))) 3 =
      residueDecayEnvelope M C T B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hdiv (a b : ℝ) : (B : ℝ) ^ a / (B : ℝ) ^ b = (B : ℝ) ^ (a - b) :=
    (Real.rpow_sub hB0 a b).symm
  have hfirst : (C * (B : ℝ) ^ (-(80 : ℝ)) + 9 / (8 * (auxiliaryCutoff B : ℝ))) /
      (B : ℝ) ^ (-(3 : ℝ)) = C * (B : ℝ) ^ (-(77 : ℝ)) +
        (9 / 8 : ℝ) * (B : ℝ) ^ (-(997 : ℝ)) := by
    rw [primeComparisonError_power hB, add_div, mul_div_assoc, mul_div_assoc, hdiv, hdiv]
    norm_num only [show (-(80 : ℝ)) - -3 = -77 by norm_num,
      show (-(1000 : ℝ)) - -3 = -997 by norm_num]
  have hs : ((B : ℝ) ^ (-(3 : ℝ))) * (B : ℝ) ^ (-(3 : ℝ)) =
      (B : ℝ) ^ (-(6 : ℝ)) := by rw [← Real.rpow_add hB0]; congr 1; norm_num
  have hp : (C * (B : ℝ) ^ (-(80 : ℝ))) ^ 2 = C ^ 2 * (B : ℝ) ^ (-(160 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hB0.le]
    congr 2
    norm_num
  have hsecond : (2 * (C * (B : ℝ) ^ (-(80 : ℝ))) +
      (C * (B : ℝ) ^ (-(80 : ℝ))) ^ 2 + 9 / (8 * (auxiliaryCutoff B : ℝ))) /
      ((B : ℝ) ^ (-(3 : ℝ)) * (B : ℝ) ^ (-(3 : ℝ))) =
      2 * C * (B : ℝ) ^ (-(74 : ℝ)) + C ^ 2 * (B : ℝ) ^ (-(154 : ℝ)) +
        (9 / 8 : ℝ) * (B : ℝ) ^ (-(994 : ℝ)) := by
    rw [hs, hp, primeComparisonError_power hB, add_div, add_div, ← mul_assoc]
    simp only [mul_div_assoc, hdiv]
    norm_num only [show (-(80 : ℝ)) - -6 = -74 by norm_num,
      show (-(160 : ℝ)) - -6 = -154 by norm_num,
      show (-(1000 : ℝ)) - -6 = -994 by norm_num]
  unfold residueChannelError residueDecayEnvelope
  rw [hfirst, hsecond]
  ring

theorem residueChannelError_le_envelope {M C T m mass : ℝ} {B : ℕ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hB : 0 < B)
    (hm : (B : ℝ) ^ (-(3 : ℝ)) ≤ m) (hmass0 : 0 ≤ mass) (hmass : mass ≤ 3) :
    residueChannelError M C T B m mass ≤ residueDecayEnvelope M C T B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hm0 : 0 < (B : ℝ) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hmpos : 0 < m := hm0.trans_le hm
  have hE : 0 ≤ C * (B : ℝ) ^ (-(80 : ℝ)) := by positivity
  have hκ : 0 ≤ 9 / (8 * (auxiliaryCutoff B : ℝ)) := by positivity
  have h1 := div_le_div_of_nonneg_left (add_nonneg hE hκ) hm0 hm
  have hnum : 0 ≤ 2 * (C * (B : ℝ) ^ (-(80 : ℝ))) +
      (C * (B : ℝ) ^ (-(80 : ℝ))) ^ 2 + 9 / (8 * (auxiliaryCutoff B : ℝ)) := by positivity
  have h2 := div_le_div_of_nonneg_left hnum
    (mul_pos hm0 hm0) (mul_self_le_mul_self hm0.le hm)
  have hR : 0 ≤ 1 / auxiliaryRatio B := one_div_nonneg.mpr
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B)))
  have hbase : 0 ≤ (B : ℝ) ^ (-(1 / 10 : ℝ)) + 1 / auxiliaryRatio B :=
    (add_nonneg) (Real.rpow_nonneg hB0.le _) hR
  have htail : 0 ≤ 8 * (T * ((B : ℝ) ^ (-(1 / 10 : ℝ)) +
      1 / auxiliaryRatio B) ^ (1 / 4 : ℝ)) :=
    mul_nonneg (by norm_num) (mul_nonneg hT (Real.rpow_nonneg hbase _))
  rw [← residueChannelError_at_min M C T hB]
  unfold residueChannelError
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) htail
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left h2 (by norm_num)) hmass
      hmass0
      (mul_nonneg (by norm_num) (div_nonneg hnum (mul_nonneg hm0.le hm0.le)))

theorem residueDecayEnvelope_tendsto (M C T : ℝ) :
    Tendsto (residueDecayEnvelope M C T) atTop (𝓝 0) := by
  have hpow (p : ℝ) (hp : 0 < p) :
      Tendsto (fun B : ℕ => (B : ℝ) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun B => 1 / auxiliaryRatio B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop auxiliaryRatio_tendsto
  have hbase : Tendsto (fun B : ℕ => (B : ℝ) ^ (-(1 / 10 : ℝ)) +
      1 / auxiliaryRatio B) atTop (𝓝 0) := by
    simpa only [add_zero] using (hpow (1 / 10) (by norm_num)).add hinv
  have htail := hbase.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)
  have hfirst := ((htail.const_mul T).const_mul 8).mul
    (((hpow 77 (by norm_num)).const_mul C).const_add M |>.add
      ((hpow 997 (by norm_num)).const_mul (9 / 8)))
  have hsecond := ((((hpow 74 (by norm_num)).const_mul (2 * C)).add
      ((hpow 154 (by norm_num)).const_mul (C ^ 2))).add
      ((hpow 994 (by norm_num)).const_mul (9 / 8))).const_mul 12
  convert hfirst.add hsecond using 1
  · funext B
    unfold residueDecayEnvelope
    ring
  · norm_num

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ChannelGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def channelFineCount (m₁ B : ℕ) : ℕ :=
  m₁ * ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m₁⌉₊

noncomputable def channelMesh (n : ℕ) : ℝ := (5 / 2 : ℝ) / n

noncomputable def channelLower (n : ℕ) (i : Fin n) : ℝ :=
  1 / 2 + (i.val : ℝ) * channelMesh n

noncomputable def channelUpper (n : ℕ) (i : Fin n) : ℝ :=
  1 / 2 + ((i.val : ℝ) + 1) * channelMesh n

theorem channelFineCount_pos {m₁ B : ℕ} (hm : 0 < m₁) (hB : 0 < B) :
    0 < channelFineCount m₁ B := by
  apply Nat.mul_pos hm
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hB) _))
    (by exact_mod_cast hm)

theorem channelFineCount_upper {m₁ : ℕ} (hm : 0 < m₁) (B : ℕ) :
    (channelFineCount m₁ B : ℝ) ≤ (5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ) + m₁ := by
  have hm0 : (0 : ℝ) < m₁ := by exact_mod_cast hm
  have h := (Nat.ceil_lt_add_one (show 0 ≤ ((5 / 2 : ℝ) *
      (B : ℝ) ^ (11 / 10 : ℝ)) / m₁ by positivity)).le
  have h' := mul_le_mul_of_nonneg_left h hm0.le
  simpa only [channelFineCount, Nat.cast_mul, mul_add, mul_one,
    mul_div_cancel₀ _ hm0.ne'] using h'

theorem channelFineCount_eventually_le_square {m₁ : ℕ} (hm : 0 < m₁) :
    ∀ᶠ B : ℕ in atTop, (channelFineCount m₁ B : ℝ) ≤ (B : ℝ) ^ 2 := by
  have hsmall : Tendsto (fun B : ℕ =>
      ((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ) + m₁) / (B : ℝ) ^ 2) atTop (𝓝 0) := by
    have h₁ := ((power_div_power_tendsto_zero (by norm_num : (11 / 10 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (5 / 2 : ℝ)
    have h₂ : Tendsto (fun B : ℕ => (m₁ : ℝ) / (B : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.rpow_two, add_div, mul_div_assoc, add_zero, mul_zero] using h₁.add h₂
  filter_upwards [hsmall.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 0] with B hsmallB hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  exact (channelFineCount_upper hm B).trans
    ((div_lt_one (by positivity : (0 : ℝ) < (B : ℝ) ^ 2)).mp hsmallB).le

theorem channelMesh_pos {n : ℕ} (hn : 0 < n) : 0 < channelMesh n :=
  div_pos (by norm_num) (by exact_mod_cast hn)

theorem channel_width (n : ℕ) (i : Fin n) : channelUpper n i - channelLower n i = channelMesh n := by
  unfold channelUpper channelLower
  ring

theorem channelLower_ge (n : ℕ) (i : Fin n) : 1 / 2 ≤ channelLower n i := by
  unfold channelLower channelMesh
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by positivity))

theorem channelUpper_le {n : ℕ} (hn : 0 < n) (i : Fin n) : channelUpper n i ≤ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_right hi (channelMesh_pos hn).le
  have heq : (n : ℝ) * channelMesh n = 5 / 2 := by
    unfold channelMesh
    field_simp
  unfold channelUpper
  linarith

theorem channelCells_disjoint {n : ℕ} (hn : 0 < n) (i j : Fin n) (s : ℝ)
    (hi : s ∈ Set.Ioc (channelLower n i) (channelUpper n i))
    (hj : s ∈ Set.Ioc (channelLower n j) (channelUpper n j)) : i = j := by
  apply Fin.ext
  have hmesh := channelMesh_pos hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    have hle : channelUpper n i ≤ channelLower n j := by
      unfold channelUpper channelLower
      nlinarith
    exact (not_lt_of_ge (hi.2.trans hle)) hj.1
  · have hji : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
    have hle : channelUpper n j ≤ channelLower n i := by
      unfold channelUpper channelLower
      nlinarith
    exact (not_lt_of_ge (hj.2.trans hle)) hi.1

theorem channel_total_mass {n q : ℕ} [NeZero q] (hn : 0 < n) :
    (∑ _a : Fin n × (ZMod q)ˣ, channelMesh n / (q.totient : ℝ)) = 5 / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq0 : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ZMod.card_units_eq_totient, Nat.cast_mul, channelMesh]
  field_simp

theorem channel_atom_lower {n q B : ℕ} [NeZero q] (hB : 0 < B)
    (hn : 0 < n) (hnB : (n : ℝ) ≤ (B : ℝ) ^ 2) (hqB : q ≤ B) :
    (B : ℝ) ^ (-(3 : ℝ)) ≤ channelMesh n / (q.totient : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ : (q.totient : ℝ) ≤ B := by exact_mod_cast (Nat.totient_le q).trans hqB
  have hprod : (n : ℝ) * q.totient ≤ (B : ℝ) ^ 3 := by
    calc
      _ ≤ (B : ℝ) ^ 2 * B := mul_le_mul hnB hφ hq0.le (by positivity)
      _ = _ := by ring
  rw [Real.rpow_neg hB0.le]
  rw [Real.rpow_ofNat]
  unfold channelMesh
  rw [div_div, ← one_div]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ 3)
    (mul_pos hn0 hq0)).mpr
  nlinarith [pow_pos hB0 3]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/UniformResidueChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def manuscriptChannel (m₁ B q : ℕ)
    (f : (auxiliaryPrimes B → Bool) → ℝ) :
    Fin (channelFineCount m₁ B) × (ZMod q)ˣ → ℝ :=
  finiteChannel (fullPrimeMass (auxiliaryPrimes B))
    (fun _ => channelMesh (channelFineCount m₁ B) / (q.totient : ℝ))
    (partialFairPrimeTransition (auxiliaryPrimes B)
      (logResidueCell B q (channelLower (channelFineCount m₁ B))
        (channelUpper (channelFineCount m₁ B)))) f

open Classical in

theorem manuscriptChannel_residue_envelope
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ M C T : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 < T ∧
      ∀ m₁ : ℕ, 0 < m₁ → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      (∑ a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ,
        (channelMesh (channelFineCount m₁ B) / (q.totient : ℝ)) *
          (manuscriptChannel m₁ B q f a -
            finiteResidueAverage (fun r => manuscriptChannel m₁ B q f (a.1, r))) ^ 2) ≤
        residueDecayEnvelope M C T B * ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨M, C, T, hM0, hC, hT, hbound⟩ := primeResidueChannel_from_published hSD hSW hM hMP
  refine ⟨M, C, T, hM0, hC, hT, ?_⟩
  intro m₁ hm₁
  filter_upwards [hbound, channelFineCount_eventually_le_square hm₁, eventually_ge_atTop 1]
    with B hboundB hnB hB
  intro q _ hq f
  have hBpos : 0 < B := by omega
  have hn := channelFineCount_pos hm₁ hBpos
  have hqB : (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) := by
    have hreal : (1 : ℝ) ≤ B := by exact_mod_cast hB
    calc
      (q : ℝ) ≤ B := by exact_mod_cast hq
      _ = (B : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hreal (by norm_num)
  have hδ := channelMesh_pos hn
  have hmain := hboundB (Fin (channelFineCount m₁ B)) q hqB
    (channelLower (channelFineCount m₁ B)) (channelUpper (channelFineCount m₁ B))
    (channelCells_disjoint hn) (channelLower_ge _)
    (fun i => by linarith [channel_width _ i])
    (fun i => (channelUpper_le hn i).trans (by norm_num))
    (channelMesh (channelFineCount m₁ B)) hδ (channel_width _) f
  have hmass := channel_total_mass (q := q) hn
  have herr := residueChannelError_le_envelope (M := M) hC.le hT.le hBpos
    (channel_atom_lower hBpos hn hnB hq)
    (show 0 ≤ ∑ _a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ,
      channelMesh (channelFineCount m₁ B) / (q.totient : ℝ) by rw [hmass]; norm_num)
    (show (∑ _a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ,
      channelMesh (channelFineCount m₁ B) / (q.totient : ℝ)) ≤ 3 by rw [hmass]; norm_num)
  have hin : 0 ≤ ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 :=
    sum_nonneg (fun x _ => mul_nonneg (fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B) x) (sq_nonneg _))
  exact hmain.trans (mul_le_mul_of_nonneg_right herr hin)

open Classical in
theorem manuscriptChannel_residue_attenuation
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ m₁ : ℕ, 0 < m₁ → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      (∑ a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ,
        (channelMesh (channelFineCount m₁ B) / (q.totient : ℝ)) *
          (manuscriptChannel m₁ B q f a -
            finiteResidueAverage (fun r => manuscriptChannel m₁ B q f (a.1, r))) ^ 2) ≤
        ε B * ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨M, C, T, _, _, _, hbound⟩ := manuscriptChannel_residue_envelope hSD hSW hM hMP
  exact ⟨residueDecayEnvelope M C T, residueDecayEnvelope_tendsto M C T, hbound⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ChannelNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
theorem manuscriptChannel_square_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ m₁ : ℕ, 0 < m₁ → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      (∑ a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ,
        (channelMesh (channelFineCount m₁ B) / (q.totient : ℝ)) *
          manuscriptChannel m₁ B q f a ^ 2) ≤
        K * ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨M, C, hM0, hC, hbound⟩ := primeSite_interval_upper hSD hSW hM hMP
    (Or.inr rfl : (1 / 2 : ℝ) = 1 / 4 ∨ (1 / 2 : ℝ) = 1 / 2)
  refine ⟨M + C + 1, by positivity, ?_⟩
  intro m₁ hm₁
  filter_upwards [hbound, channelFineCount_eventually_le_square hm₁, eventually_ge_atTop 1]
    with B hboundB hnB hB
  intro q _ hq f
  have hBpos : 0 < B := by omega
  have hn := channelFineCount_pos hm₁ hBpos
  let n := channelFineCount m₁ B
  let m := channelMesh n / (q.totient : ℝ)
  let cell := logResidueCell B q (channelLower n) (channelUpper n)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hm : 0 < m := div_pos (channelMesh_pos hn) hφ
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hqB : (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) := by
    calc
      (q : ℝ) ≤ B := by exact_mod_cast hq
      _ = (B : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hmin := channel_atom_lower hBpos hn hnB hq
  have hE : C * (B : ℝ) ^ (-(80 : ℝ)) ≤ C * m := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : (-(80 : ℝ)) ≤ -3)).trans hmin
  have hmar (a : Fin n × (ZMod q)ˣ) :
      (∑ x, fullPrimeMass (auxiliaryPrimes B) x *
        partialFairPrimeTransition (auxiliaryPrimes B) cell x a) ≤ (M + C + 1) * m := by
    rcases a with ⟨d, r⟩
    rw [partialFairPrimeTransition_marginal]
    have hw : (fun p : auxiliaryPrimes B => (1 / (p.val : ℝ)) / 2) =
        (fun p : auxiliaryPrimes B => (1 / 2 : ℝ) / p.val) := by funext p; ring
    rw [hw]
    change optionCellMass _ (fun x => logResidueCell B q (channelLower n) (channelUpper n)
      (retainedPrimeProduct (auxiliaryPrimes B) x)) (d, r) ≤ _
    rw [primeLogCell_eq _ B q _ _ (channelCells_disjoint hn)]
    have hb := hboundB (channelLower n d) (channelUpper n d)
      ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (channelLower_ge n d))
      (by linarith [channel_width n d, channelMesh_pos hn])
      ((channelUpper_le hn d).trans (by norm_num)) q hqB r
    rw [channel_width] at hb
    have heq : M * channelMesh n / (q.totient : ℝ) = M * m := by dsimp [m]; ring
    rw [heq] at hb
    nlinarith
  exact finiteChannel_square_bound (fullPrimeMass (auxiliaryPrimes B)) (fun _ => m)
    (partialFairPrimeTransition (auxiliaryPrimes B) cell)
    (fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B)) (fun _ => hm)
    (partialFairPrimeTransition_nonneg _ cell) (by positivity) hmar
    (partialFairPrimeTransition_sum_le _ cell) f

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SignedChannelMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def primeSplitProductSupport (P : Finset ℕ) : Finset ℕ :=
  P.powerset.image (fun A => ∏ p ∈ A, p)

noncomputable def subsetSiteTest (P : Finset ℕ) (g : (P → Bool) → ℝ)
    (S : Finset ℕ) : ℝ := g (fun p => decide (p.val ∈ S))

theorem retainedPrimeProduct_subset (P : Finset ℕ) (S : P.powerset) :
    retainedPrimeProduct P (subsetHitEquiv P S) = ∏ p ∈ S.val, p := by
  rw [retainedPrimeProduct_selected]
  congr 1
  ext p
  by_cases hp : p ∈ P
  · simp [selectedPrimeSubset, subsetHitEquiv, hp]
  · have hs : p ∉ S.val := fun hs => hp (mem_powerset.mp S.property hs)
    simp [selectedPrimeSubset, hp, hs]

theorem fullPrimeMass_subset (P : Finset ℕ) (S : P.powerset) :
    fullPrimeMass P (subsetHitEquiv P S) =
      bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S.val :=
by
  simpa only [fullPrimeMass, bernoulliSiteMass] using
    bernoulliSubsetMass_eq_product P (fun p : ℕ => 1/(p : ℝ)) S

theorem signedSplitProductMass_sum (P : Finset ℕ) (g : Finset ℕ → ℝ) (F : ℕ → ℝ) :
    (∑ n ∈ primeSplitProductSupport P, signedSplitProductMass P g n * F n) =
      ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S * g S *
        ∑ A ∈ P.powerset, subsetRetentionMass S A * F (∏ p ∈ A, p) := by
  classical
  unfold signedSplitProductMass splitProductMass
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  rw [sum_eq_single (∏ p ∈ A, p)]
  · simp
    ring
  · intro n _ hn
    simp [Ne.symm hn]
  · intro hn
    exact False.elim (hn (mem_image.mpr ⟨A, hA, rfl⟩))

theorem signedSplitProductMass_expectation (P : Finset ℕ)
    (g : (P → Bool) → ℝ) (F : ℕ → ℝ) :
    (∑ n ∈ primeSplitProductSupport P,
      signedSplitProductMass P (subsetSiteTest P g) n * F n) =
      ∑ x : P → Bool, fullPrimeMass P x * g x *
        ∑ y : P → Bool, fairRetentionMass x y * F (retainedPrimeProduct P y) := by
  classical
  rw [signedSplitProductMass_sum]
  rw [← (subsetHitEquiv P).sum_comp]
  simp_rw [← (subsetHitEquiv P).sum_comp
    (fun y => fairRetentionMass _ y * F (retainedPrimeProduct P y))]
  simp_rw [fullPrimeMass_subset, fairRetentionMass_subsets, retainedPrimeProduct_subset]
  rw [← sum_coe_sort P.powerset]
  apply sum_congr rfl
  intro S _
  rw [sum_coe_sort P.powerset
    (fun A => subsetRetentionMass S.val A * F (∏ p ∈ A, p))]
  rfl

theorem signedSplitProductMass_channel {A : Type*} [Fintype A] [DecidableEq A]
    (P : Finset ℕ) (g : (P → Bool) → ℝ) (cell : ℕ → Option A)
    (μ : A → ℝ) (a : A) (hμ : μ a ≠ 0) :
    (∑ n ∈ primeSplitProductSupport P, if cell n = some a then
      signedSplitProductMass P (subsetSiteTest P g) n else 0) =
      μ a * finiteChannel (fullPrimeMass P) μ (partialFairPrimeTransition P cell) g a := by
  classical
  have h := signedSplitProductMass_expectation P g
    (fun n => if cell n = some a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, finiteChannel, mul_div_cancel₀ _ hμ]
  apply sum_congr rfl
  intro x _
  unfold partialFairPrimeTransition optionCellMass
  ring

theorem manuscriptChannel_cell_mass {m₁ B q : ℕ} [NeZero q]
    (hm : 0 < m₁) (hB : 0 < B) (g : (auxiliaryPrimes B → Bool) → ℝ)
    (a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ) :
    (∑ n ∈ primeSplitProductSupport (auxiliaryPrimes B),
      if logResidueCell B q (channelLower (channelFineCount m₁ B))
        (channelUpper (channelFineCount m₁ B)) n = some a then
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) n
      else 0) =
      (channelMesh (channelFineCount m₁ B)/(q.totient : ℝ))*
        manuscriptChannel m₁ B q g a := by
  apply signedSplitProductMass_channel
  exact (div_pos (channelMesh_pos (channelFineCount_pos hm hB))
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).ne'

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SignedHistogramError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory


theorem signedSplitProductMass_cell_error {A : Type*} [DecidableEq A]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (g : Finset ℕ → ℝ) (hg : ∀ S ⊆ P, |g S| ≤ 1)
    (cell : ℕ → Option A) (a : A) (F : ℕ → ℂ) (c : ℂ) (E : ℝ)
    (hosc : ∀ n ∈ primeSplitProductSupport P, cell n = some a → ‖F n-c‖ ≤ E) :
    ‖(∑ n ∈ primeSplitProductSupport P, if cell n = some a then
        (signedSplitProductMass P g n : ℂ)*F n else 0) -
      ((∑ n ∈ primeSplitProductSupport P, if cell n = some a then
        signedSplitProductMass P g n else 0) : ℝ)*c‖ ≤
      E * ∑ n ∈ primeSplitProductSupport P, if cell n = some a then
        primeProductMass P (1/2) n else 0 := by
  classical
  have he : (∑ n ∈ primeSplitProductSupport P, if cell n = some a then
        (signedSplitProductMass P g n : ℂ)*F n else 0) -
      ((∑ n ∈ primeSplitProductSupport P, if cell n = some a then
        signedSplitProductMass P g n else 0) : ℝ)*c =
      ∑ n ∈ primeSplitProductSupport P, if cell n = some a then
        (signedSplitProductMass P g n : ℂ)*(F n-c) else 0 := by
    simp only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero,
      sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hn : cell n = some a
    · simp only [hn,ite_true]
      ring
    · simp only [hn,ite_false,zero_mul,sub_self]
  rw [he,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  by_cases hcell : cell n = some a
  · simp only [hcell,ite_true,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (signedSplitProductMass_abs_le hP hg n) (hosc n hn hcell)
      (norm_nonneg _) ((abs_nonneg _).trans (signedSplitProductMass_abs_le hP hg n))).trans_eq
        (mul_comm _ _)
  · simp [hcell]

theorem manuscriptChannel_cell_average_error {m₁ B q : ℕ} [NeZero q]
    (hm : 0 < m₁) (hB : 0 < B)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ)
    (F : ℝ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hF : IntervalIntegrable F volume (channelLower (channelFineCount m₁ B) a.1)
      (channelUpper (channelFineCount m₁ B) a.1))
    (hLip : ∀ u ∈ Set.Icc (channelLower (channelFineCount m₁ B) a.1)
        (channelUpper (channelFineCount m₁ B) a.1),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m₁ B) a.1)
        (channelUpper (channelFineCount m₁ B) a.1), ‖F u-F v‖ ≤ L*|u-v|) :
    let n := channelFineCount m₁ B
    let cell := logResidueCell B q (channelLower n) (channelUpper n)
    let μ := channelMesh n/(q.totient : ℝ)
    ‖(∑ k ∈ primeSplitProductSupport (auxiliaryPrimes B), if cell k = some a then
        (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) k : ℂ)*
          F (Real.log k/B) else 0) -
      (μ*manuscriptChannel m₁ B q g a : ℝ)*
        complexCellAverage (channelLower n a.1) (channelUpper n a.1) F‖ ≤
      (L*channelMesh n)*μ*manuscriptChannel m₁ B q (fun _ => 1) a := by
  classical
  dsimp only
  let n := channelFineCount m₁ B
  let cell := logResidueCell B q (channelLower n) (channelUpper n)
  have hn := channelFineCount_pos hm hB
  have hwidth := channel_width n a.1
  have hab : channelLower n a.1 < channelUpper n a.1 := by
    linarith [channelMesh_pos hn]
  have h := signedSplitProductMass_cell_error (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (subsetSiteTest (auxiliaryPrimes B) g) (fun S _ => hg _) cell a
    (fun k => F (Real.log k/B))
    (complexCellAverage (channelLower n a.1) (channelUpper n a.1) F)
    (L*channelMesh n) (by
      intro k _ hk
      have hx := (logResidueCell_eq_some B q (channelLower n) (channelUpper n)
        (channelCells_disjoint hn) k a.1 a.2).mp hk
      have herr := complexCellAverage_lipschitz_error hab hL hF
        (Set.Ioc_subset_Icc_self hx.1) hLip
      rwa [hwidth] at herr)
  rw [manuscriptChannel_cell_mass hm hB] at h
  have hone : (∑ k ∈ primeSplitProductSupport (auxiliaryPrimes B), if cell k = some a then
      primeProductMass (auxiliaryPrimes B) (1/2) k else 0) =
      (channelMesh n/(q.totient : ℝ))*manuscriptChannel m₁ B q (fun _ => 1) a := by
    have hh := manuscriptChannel_cell_mass hm hB (fun _ => 1) a
    have he : subsetSiteTest (auxiliaryPrimes B) (fun _ => 1) = (fun _ => 1) := rfl
    rw [he] at hh
    simpa only [signedSplitProductMass_one] using hh
  rw [hone] at h
  exact h.trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ManuscriptHistogramFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

noncomputable def manuscriptCellSum (m B q : ℕ) [NeZero q]
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ)
    (i : Fin (channelFineCount m B)) (r : (ZMod q)ˣ) : ℂ :=
  ∑ k ∈ primeSplitProductSupport (auxiliaryPrimes B),
    if logResidueCell B q (channelLower (channelFineCount m B))
      (channelUpper (channelFineCount m B)) k = some (i,r) then
      (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) k : ℂ)*
        F (Real.log k/B) else 0

noncomputable def manuscriptCellApprox (m B q : ℕ) [NeZero q]
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ)
    (i : Fin (channelFineCount m B)) (r : (ZMod q)ˣ) : ℂ :=
  ((channelMesh (channelFineCount m B)/(q.totient : ℝ))*manuscriptChannel m B q g (i,r) : ℝ)*
    complexCellAverage (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i) F


theorem manuscript_histogram_fourier_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B)
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : ℝ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ i ∈ J, IntervalIntegrable F volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip : ∀ i ∈ J, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F u-F v‖ ≤ L*|u-v|) :
    (∑ h : ZMod q, ‖unitResidueFourier
      (fun r => ∑ i ∈ J, manuscriptCellSum m B q g F i r) h -
        unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellApprox m B q g F i r) h‖^2) ≤
      ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*
        (L*channelMesh (channelFineCount m B))^2*
        (∑ i ∈ J, ∑ r : (ZMod q)ˣ,
          (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
            manuscriptChannel m B q (fun _ => 1) (i,r)^2) := by
  classical
  let δ := channelMesh (channelFineCount m B)
  let U := fun i r => manuscriptChannel m B q (fun _ => 1) (i,r)
  let e := fun r => (q.totient : ℂ)*
    (∑ i ∈ J, (manuscriptCellSum m B q g F i r-manuscriptCellApprox m B q g F i r))
  have hδ : 0 < δ := channelMesh_pos (channelFineCount_pos hm hB)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have he (r : (ZMod q)ˣ) : ‖e r‖ ≤ δ*(L*δ)*(∑ i ∈ J, U i r) := by
    have hlocal (i : Fin (channelFineCount m B)) (hi : i ∈ J) :
        ‖manuscriptCellSum m B q g F i r-manuscriptCellApprox m B q g F i r‖ ≤
          (L*δ)*(δ/(q.totient : ℝ))*U i r :=
      manuscriptChannel_cell_average_error hm hB g hg (i,r) F hL (hF i hi) (hLip i hi)
    calc
      ‖e r‖ = (q.totient : ℝ)*‖∑ i ∈ J,
          (manuscriptCellSum m B q g F i r-manuscriptCellApprox m B q g F i r)‖ := by
        simp only [e,norm_mul,Complex.norm_natCast]
      _ ≤ (q.totient : ℝ)*∑ i ∈ J,
          ‖manuscriptCellSum m B q g F i r-manuscriptCellApprox m B q g F i r‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ.le
      _ ≤ (q.totient : ℝ)*∑ i ∈ J, (L*δ)*(δ/(q.totient : ℝ))*U i r :=
        mul_le_mul_of_nonneg_left (sum_le_sum hlocal) hφ.le
      _ = δ*(L*δ)*(∑ i ∈ J, U i r) := by
        rw [← mul_sum]
        field_simp
  have hb := finite_histogram_fourier_bound J hδ.le (mul_nonneg hL hδ.le) U e he
  have hid (h : ZMod q) : unitResidueFourier e h/(q.totient : ℂ) =
      unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellSum m B q g F i r) h -
      unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellApprox m B q g F i r) h := by
    have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    unfold unitResidueFourier
    simp only [e,sum_sub_distrib,mul_sub]
    rw [← sum_sub_distrib,sum_div]
    conv_rhs => rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    field_simp
  simpa only [hid,δ,U] using hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramAmplitudeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem manuscriptCellSum_norm_le {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (g : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (F : ℝ → ℂ) (M : ℝ)
    (i : Fin (channelFineCount m B)) (r : (ZMod q)ˣ)
    (hF : ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F x‖ ≤ M) :
    ‖manuscriptCellSum m B q g F i r‖ ≤
      M*(channelMesh (channelFineCount m B)/(q.totient : ℝ))*
        manuscriptChannel m B q (fun _ => 1) (i,r) := by
  let n := channelFineCount m B
  let cell := logResidueCell B q (channelLower n) (channelUpper n)
  have hh := signedSplitProductMass_cell_error (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (subsetSiteTest (auxiliaryPrimes B) g) (fun _ _ => hg _) cell (i,r)
    (fun k => F (Real.log k/B)) 0 M (by
      intro k _ hk
      have hx := (logResidueCell_eq_some B q (channelLower n) (channelUpper n)
        (channelCells_disjoint (channelFineCount_pos hm hB)) k i r).mp hk
      simpa only [sub_zero] using hF _ (Set.Ioc_subset_Icc_self hx.1))
  have hone := manuscriptChannel_cell_mass hm hB (fun _ => 1) (i,r)
  change (∑ k ∈ primeSplitProductSupport (auxiliaryPrimes B), if cell k = some (i,r) then
    signedSplitProductMass (auxiliaryPrimes B) (fun _ => 1) k else 0) = _ at hone
  simp only [signedSplitProductMass_one] at hone
  rw [hone] at hh
  simpa only [mul_zero,sub_zero,manuscriptCellSum,n,cell,mul_assoc] using hh

theorem manuscriptCellApprox_norm_le {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (g : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (F : ℝ → ℂ) (M : ℝ)
    (i : Fin (channelFineCount m B)) (r : (ZMod q)ˣ)
    (hF : ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F x‖ ≤ M) :
    ‖manuscriptCellApprox m B q g F i r‖ ≤
      M*(channelMesh (channelFineCount m B)/(q.totient : ℝ))*
        manuscriptChannel m B q (fun _ => 1) (i,r) := by
  let A := complexCellAverage (channelLower (channelFineCount m B) i)
    (channelUpper (channelFineCount m B) i) F
  have hwidth := channel_width (channelFineCount m B) i
  have hi : channelLower (channelFineCount m B) i < channelUpper (channelFineCount m B) i := by
    linarith [channelMesh_pos (channelFineCount_pos hm hB)]
  have hA : ‖A‖ ≤ M := complexCellAverage_norm_le hi hF
  have he : manuscriptCellSum m B q g (fun _ => A) i r = manuscriptCellApprox m B q g F i r := by
    unfold manuscriptCellSum manuscriptCellApprox
    rw [← manuscriptChannel_cell_mass hm hB g (i,r)]
    simp only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero,sum_mul]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp [A]
  rw [← he]
  exact manuscriptCellSum_norm_le hm hB g hg (fun _ => A) M i r (fun _ _ => hA)

theorem cellAmplitude_fourier_bound {ι : Type*} [DecidableEq ι] {q : ℕ} [NeZero q]
    (J : Finset ι) {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (U : ι → (ZMod q)ˣ → ℝ) (A : ι → (ZMod q)ˣ → ℂ)
    (hA : ∀ i ∈ J, ∀ r, ‖A i r‖ ≤ M*(δ/(q.totient : ℝ))*U i r) :
    (∑ h : ZMod q, ‖unitResidueFourier (fun r => ∑ i ∈ J, A i r) h‖^2) ≤
      ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*δ)*M^2*
        (∑ i ∈ J, ∑ r : (ZMod q)ˣ, (δ/(q.totient : ℝ))*U i r^2) := by
  let v := fun r => (q.totient : ℂ)*(∑ i ∈ J, A i r)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hv (r : (ZMod q)ˣ) : ‖v r‖ ≤ δ*M*(∑ i ∈ J, U i r) := by
    calc
      _ = (q.totient : ℝ)*‖∑ i ∈ J, A i r‖ := by simp only [v,norm_mul,Complex.norm_natCast]
      _ ≤ (q.totient : ℝ)*(∑ i ∈ J, ‖A i r‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ.le
      _ ≤ (q.totient : ℝ)*(∑ i ∈ J, M*(δ/(q.totient : ℝ))*U i r) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => hA i hi r)) hφ.le
      _ = _ := by rw [← mul_sum]; field_simp
  have hh := finite_histogram_fourier_bound J hδ hM U v hv
  have hid (h : ZMod q) : unitResidueFourier v h/(q.totient : ℂ) =
      unitResidueFourier (fun r => ∑ i ∈ J, A i r) h := by
    unfold unitResidueFourier
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    dsimp [v]
    have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    field_simp
  simpa only [hid] using hh

theorem manuscript_amplitude_fourier_bounds {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i ∈ J, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F x‖ ≤ M) :
    let bound := ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*M^2*
      (∑ i ∈ J, ∑ r : (ZMod q)ˣ, (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
        manuscriptChannel m B q (fun _ => 1) (i,r)^2)
    (∑ h : ZMod q, ‖unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellSum m B q g F i r) h‖^2) ≤ bound ∧
    (∑ h : ZMod q, ‖unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellApprox m B q g F i r) h‖^2) ≤ bound := by
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  exact ⟨cellAmplitude_fourier_bound J hδ hM _ _
    (fun i hi r => manuscriptCellSum_norm_le hm hB g hg F M i r (hF i hi)),
    cellAmplitude_fourier_bound J hδ hM _ _
    (fun i hi r => manuscriptCellApprox_norm_le hm hB g hg F M i r (hF i hi))⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CyclicKernelPartialSums.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma cyclicGeometricKernel_zero {q : ℕ} [NeZero q] (N : ℕ) :
    cyclicGeometricKernel N (0:ZMod q) = (N:ℝ)^2 := by
  simp [cyclicGeometricKernel]

theorem cyclic_kernel_nonzero_partial_bound {q : ℕ} [NeZero q]
    (N L : ℕ) (u : (ZMod q)ˣ) :
    (∑ n ∈ Icc 1 L, if q ∣ n then 0 else
      cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q))) ≤
      (N:ℝ)*((L:ℝ)+2*q) := by
  classical
  let g : ZMod q → ℝ := fun x => if x=0 then 0 else cyclicGeometricKernel N x
  let f : ZMod q → ℝ := fun x => g (u.mulRight x)
  have hg (x : ZMod q) : 0 ≤ g x := by
    dsimp [g]
    split_ifs
    · exact le_rfl
    · exact cyclicGeometricKernel_nonneg _ _
  have hperiodg : (∑ x : ZMod q, g x) ≤ (q:ℝ)*N := by
    calc
      _ ≤ ∑ x : ZMod q, cyclicGeometricKernel (N % q) x := by
        apply sum_le_sum
        intro x hx
        by_cases hx0 : x=0
        · simpa only [g,ite_eq_left hx0] using cyclicGeometricKernel_nonneg (N % q) x
        · simp only [g,ite_eq_right hx0,cyclicGeometricKernel_mod N x hx0]
          exact le_rfl
      _ = (q:ℝ)*((N % q:ℕ):ℝ) := cyclicGeometricKernel_complete (Nat.mod_lt N (NeZero.pos q)).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mod_le N q) (Nat.cast_nonneg q)
  have hperiod : (∑ x : ZMod q, f x) ≤ (q:ℝ)*N := by
    have he : (∑ x : ZMod q, f x) = ∑ x : ZMod q, g x :=
      Fintype.sum_equiv u.mulRight _ _ (fun _ => rfl)
    rw [he]
    exact hperiodg
  have hvalue (n : ℕ) : f (n:ZMod q) = if q ∣ n then 0 else
      cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q)) := by
    have hz : ((n:ZMod q)*(u:ZMod q)=0) ↔ (n:ZMod q)=0 := by
      constructor
      · intro hn
        apply u.mulRight.injective
        simpa only [Units.mulRight_apply,zero_mul] using hn
      · intro hn
        simp [hn]
    change (if (n:ZMod q)*(u:ZMod q)=0 then 0 else _) = _
    simp only [hz,ZMod.natCast_eq_zero_iff,Units.mulRight_apply]
  have hpre := periodic_nonnegative_prefix_bound f (fun x => hg _) (Nat.cast_nonneg N)
    hperiod (L+1)
  have hsub : Icc 1 L ⊆ range (L+1) := by
    intro n hn
    simp only [mem_Icc,mem_range] at hn ⊢
    omega
  have hsum : (∑ n ∈ Icc 1 L, f (n:ZMod q)) ≤
      ∑ n ∈ range (L+1), f (n:ZMod q) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg _)
  simp_rw [←hvalue]
  refine hsum.trans (hpre.trans ?_)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  push_cast
  nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CyclicKernelSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_positive_multiples (L q : ℕ) :
    (∑ n ∈ Icc 1 L, if q ∣ n then (1:ℝ) else 0) = ((L/q:ℕ):ℝ) := by
  have hi : Icc 1 L = Ico 1 (L+1) := by
    ext n
    simp only [mem_Icc,mem_Ico]
    omega
  have hs : (∑ n ∈ Icc 1 L, if q ∣ n then (1:ℝ) else 0) =
      ∑ n ∈ range L, if q ∣ n+1 then (1:ℝ) else 0 := by
    rw [hi]
    symm
    simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using
      sum_Ico_add' (fun n => if q ∣ n then (1:ℝ) else 0) 0 L 1
  rw [hs,sum_boole,Nat.card_multiples]

theorem cyclic_kernel_sum_bound {q : ℕ} [NeZero q] (N L : ℕ) (u : (ZMod q)ˣ) :
    (∑ n ∈ Icc 1 L, cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q))) ≤
      (N:ℝ)^2*(L:ℝ)/q + (N:ℝ)*((L:ℝ)+2*q) := by
  have hzero (n : ℕ) (hn : q ∣ n) :
      cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q)) = (N:ℝ)^2 := by
    have hz := (ZMod.natCast_eq_zero_iff n q).mpr hn
    rw [hz,zero_mul,cyclicGeometricKernel_zero]
  have hsplit (n : ℕ) : cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q)) =
      (if q ∣ n then (N:ℝ)^2 else 0) +
      (if q ∣ n then 0 else cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q))) := by
    by_cases hn : q ∣ n <;> simp [hn,hzero]
  have hpeak : (∑ n ∈ Icc 1 L, if q ∣ n then (N:ℝ)^2 else 0) =
      (N:ℝ)^2*((L/q:ℕ):ℝ) := by
    calc
      _ = (N:ℝ)^2*(∑ n ∈ Icc 1 L, if q ∣ n then (1:ℝ) else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        split_ifs <;> simp
      _ = _ := by rw [sum_positive_multiples]
  have hsum : (∑ n ∈ Icc 1 L, cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q))) =
      (N:ℝ)^2*((L/q:ℕ):ℝ) +
      ∑ n ∈ Icc 1 L, if q ∣ n then 0 else cyclicGeometricKernel N ((n:ZMod q)*(u:ZMod q)) := by
    have ht := sum_congr rfl (fun n (_ : n ∈ Icc 1 L) => hsplit n)
    rw [ht,sum_add_distrib,hpeak]
  have hdiv : ((L/q:ℕ):ℝ) ≤ (L:ℝ)/q := by
    apply (le_div_iff₀ (by exact_mod_cast NeZero.pos q : (0:ℝ) < q)).mpr
    exact_mod_cast Nat.div_mul_le_self L q
  rw [hsum]
  exact add_le_add (by simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left hdiv (sq_nonneg (N:ℝ)))
    (cyclic_kernel_nonzero_partial_bound N L u)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueChannelRate.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem auxiliary_inv_ratio_eventually_le :
    ∀ᶠ B : ℕ in atTop, 1 / auxiliaryRatio B ≤ (B : ℝ) ^ (-(1 / 10 : ℝ)) := by
  have ht : Tendsto (fun B : ℕ => 1000 * (Real.log B / (B : ℝ) ^ (9 / 10 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def, mul_zero] using
      ((log_power_div_power_tendsto_zero 1 (by norm_num : (0 : ℝ) < 9 / 10)).comp
        tendsto_natCast_atTop_atTop).const_mul 1000
  filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hlim hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hp : (B : ℝ) ^ (9 / 10 : ℝ) = B * (B : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [show (9 / 10 : ℝ) = 1 + -(1 / 10 : ℝ) by norm_num, Real.rpow_add hB0, Real.rpow_one]
  have heq : (1 / auxiliaryRatio B) / (B : ℝ) ^ (-(1 / 10 : ℝ)) =
      1000 * (Real.log B / (B : ℝ) ^ (9 / 10 : ℝ)) := by
    rw [hp]
    simp only [auxiliaryRatio, one_div, inv_div]
    ring
  apply (div_le_one (Real.rpow_pos_of_pos hB0 _)).mp
  rw [heq]
  exact hlim.le

theorem residueDecayEnvelope_power_bound {M C T : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      residueDecayEnvelope M C T B ≤ K * (B : ℝ) ^ (-(1 / 40 : ℝ)) := by
  let K := 8 * T * (2 : ℝ) ^ (1 / 4 : ℝ) * (M + C + 9 / 8) +
    12 * (2 * C + C ^ 2 + 9 / 8)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [auxiliary_inv_ratio_eventually_le, eventually_ge_atTop 1] with B hR hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
  have hp1 (p : ℝ) (hp : 0 ≤ p) : (B : ℝ) ^ (-p) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB1 (neg_nonpos.mpr hp)
  have hpdec (p : ℝ) (hp : 1 / 40 ≤ p) :
      (B : ℝ) ^ (-p) ≤ (B : ℝ) ^ (-(1 / 40 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (neg_le_neg hp)
  have hR0 : 0 ≤ 1 / auxiliaryRatio B := one_div_nonneg.mpr
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B)))
  have htail : ((B : ℝ) ^ (-(1 / 10 : ℝ)) + 1 / auxiliaryRatio B) ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (-(1 / 40 : ℝ)) := by
    calc
      _ ≤ (2 * (B : ℝ) ^ (-(1 / 10 : ℝ))) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hB0.le _), ← Real.rpow_mul hB0.le]
        congr 2
        norm_num
  have hsecond : M + C * (B : ℝ) ^ (-(77 : ℝ)) +
      (9 / 8 : ℝ) * (B : ℝ) ^ (-(997 : ℝ)) ≤ M + C + 9 / 8 := by
    have h77 := mul_le_mul_of_nonneg_left (hp1 77 (by norm_num)) hC
    have h997 := mul_le_mul_of_nonneg_left (hp1 997 (by norm_num)) (by norm_num : (0 : ℝ) ≤ 9 / 8)
    linarith
  have hfirst := mul_le_mul htail hsecond (by positivity : (0 : ℝ) ≤
      M + C * (B : ℝ) ^ (-(77 : ℝ)) + (9 / 8 : ℝ) * (B : ℝ) ^ (-(997 : ℝ))) (by positivity)
  have h74 := mul_le_mul_of_nonneg_left (hpdec 74 (by norm_num)) (by positivity : 0 ≤ 2 * C)
  have h154 := mul_le_mul_of_nonneg_left (hpdec 154 (by norm_num)) (sq_nonneg C)
  have h994 := mul_le_mul_of_nonneg_left (hpdec 994 (by norm_num)) (by norm_num : (0 : ℝ) ≤ 9 / 8)
  unfold residueDecayEnvelope
  have hscaled := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 8 * T)
  dsimp [K]
  nlinarith

open Classical in

theorem manuscriptChannel_residue_rate
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ m₁ : ℕ, 0 < m₁ → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      (∑ a : Fin (channelFineCount m₁ B) × (ZMod q)ˣ,
        (channelMesh (channelFineCount m₁ B) / (q.totient : ℝ)) *
          (manuscriptChannel m₁ B q f a -
            finiteResidueAverage (fun r => manuscriptChannel m₁ B q f (a.1, r))) ^ 2) ≤
        (K * (B : ℝ) ^ (-(1 / 40 : ℝ))) *
          ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨M, C, T, hM0, hC, hT, hbound⟩ := manuscriptChannel_residue_envelope hSD hSW hM hMP
  obtain ⟨K, hK, hrate⟩ := residueDecayEnvelope_power_bound hM0 hC.le hT.le
  refine ⟨K, hK, ?_⟩
  intro m₁ hm₁
  filter_upwards [hbound m₁ hm₁, hrate] with B hboundB hrateB
  intro q _ hq f
  exact (hboundB q hq f).trans (mul_le_mul_of_nonneg_right hrateB
    (Finset.sum_nonneg (fun x _ => mul_nonneg
      (fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B) x) (sq_nonneg _))))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramResidueProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem histogram_cell_vector_bound {ι : Type*} [DecidableEq ι]
    {q : ℕ} [NeZero q] (J : Finset ι) {δ M : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (U : ι → (ZMod q)ˣ → ℝ)
    (F : ι → ℂ) (hF : ∀ i ∈ J, ‖F i‖ ≤ M) :
    (∑ h : ZMod q, ‖unitResidueFourier
      (fun r => ∑ i ∈ J, (δ : ℂ)*(U i r : ℂ)*F i) h/(q.totient : ℂ)‖^2) ≤
      ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*δ)*M^2*
        (∑ i ∈ J, ∑ r : (ZMod q)ˣ, (δ/(q.totient : ℝ))*U i r^2) := by
  have hv (r : (ZMod q)ˣ) : ‖∑ i ∈ J, (δ : ℂ)*(U i r : ℂ)*F i‖ ≤
      δ*M*(∑ i ∈ J, |U i r|) := by
    calc
      _ ≤ ∑ i ∈ J, ‖(δ : ℂ)*(U i r : ℂ)*F i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ J, δ*M*|U i r| := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hδ]
        exact (mul_le_mul_of_nonneg_left (hF i hi) (mul_nonneg hδ (abs_nonneg _))).trans_eq (by ring)
      _ = _ := (mul_sum _ _ _).symm
  simpa only [sq_abs] using finite_histogram_fourier_bound J hδ hM
    (fun i r => |U i r|) _ hv


theorem manuscript_histogram_residue_projection {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : Fin (channelFineCount m B) → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ i ∈ J, ‖F i‖ ≤ M) :
    (∑ h : ZMod q, ‖unitResidueFourier
      (fun r => ∑ i ∈ J, (channelMesh (channelFineCount m B) : ℂ)*
        ((manuscriptChannel m B q g (i,r)-
          finiteResidueAverage (fun s => manuscriptChannel m B q g (i,s))) : ℝ)*F i)
      h/(q.totient : ℂ)‖^2) ≤
      ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*M^2*
        (∑ i ∈ J, ∑ r : (ZMod q)ˣ,
          (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
            (manuscriptChannel m B q g (i,r)-
              finiteResidueAverage (fun s => manuscriptChannel m B q g (i,s)))^2) :=
  histogram_cell_vector_bound J (channelMesh_pos (channelFineCount_pos hm hB)).le hM _ F hF


theorem manuscript_histogram_residue_projection_rate
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in Filter.atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ J : Finset (Fin (channelFineCount m B)),
      ∀ g : (auxiliaryPrimes B → Bool) → ℝ,
      ∀ (F : Fin (channelFineCount m B) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ i ∈ J, ‖F i‖ ≤ M) →
      (∑ h : ZMod q, ‖unitResidueFourier
        (fun r => ∑ i ∈ J, (channelMesh (channelFineCount m B) : ℂ)*
          ((manuscriptChannel m B q g (i,r)-
            finiteResidueAverage (fun s => manuscriptChannel m B q g (i,s))) : ℝ)*F i)
        h/(q.totient : ℂ)‖^2) ≤
        ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*M^2*
          (K*(B : ℝ)^(-(1/40 : ℝ)))*
            (∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x^2) := by
  obtain ⟨K,hK,hbound⟩ := manuscriptChannel_residue_rate hSD hSW hM hMP
  refine ⟨K,hK,?_⟩
  intro m hm
  filter_upwards [hbound m hm,Filter.eventually_gt_atTop 0] with B hboundB hB
  intro q _ hq J g F M hM0 hF
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  have hlocal := manuscript_histogram_residue_projection (q := q) hm hB J g F hM0 hF
  have hrestrict : (∑ i ∈ J, ∑ r : (ZMod q)ˣ,
      (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
        (manuscriptChannel m B q g (i,r)-
          finiteResidueAverage (fun s => manuscriptChannel m B q g (i,s)))^2) ≤
      (∑ a : Fin (channelFineCount m B) × (ZMod q)ˣ,
        (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
          (manuscriptChannel m B q g a-
            finiteResidueAverage (fun s => manuscriptChannel m B q g (a.1,s)))^2) := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ J)
    intro i _ _
    apply sum_nonneg
    intro r _
    positivity
  calc
    _ ≤ _ := hlocal
    _ ≤ _ := by
      have hh := hrestrict.trans (hboundB q hq g)
      have hc : 0 ≤ ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*M^2 := by positivity
      exact (mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueProductError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem restricted_residue_product_error {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (A B C D : ι → ℂ) :
    ‖∑ r, if P r then A r*B r-C r*D r else 0‖ ≤
      Real.sqrt (∑ r, ‖A r-C r‖^2)*Real.sqrt (∑ r, ‖B r‖^2)+
        Real.sqrt (∑ r, ‖C r‖^2)*Real.sqrt (∑ r, ‖B r-D r‖^2) := by
  classical
  have hp (r : ι) : ‖A r*B r-C r*D r‖ ≤
      ‖A r-C r‖*‖B r‖+‖C r‖*‖B r-D r‖ := by
    calc
      _ = ‖(A r-C r)*B r+C r*(B r-D r)‖ := by congr 1; ring
      _ ≤ ‖(A r-C r)*B r‖+‖C r*(B r-D r)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul,norm_mul]
  calc
    _ ≤ ∑ r, ‖if P r then A r*B r-C r*D r else 0‖ := norm_sum_le _ _
    _ ≤ ∑ r, (‖A r-C r‖*‖B r‖+‖C r‖*‖B r-D r‖) := by
      apply sum_le_sum
      intro r _
      split_ifs
      · exact hp r
      · simpa using add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ r, ‖A r-C r‖*‖B r‖)+(∑ r, ‖C r‖*‖B r-D r‖) := sum_add_distrib
    _ ≤ _ := add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
      (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

theorem restricted_residue_product_error_bound {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (A B C D : ι → ℂ)
    {e₁ e₂ u v : ℝ}
    (h₁ : (∑ r, ‖A r-C r‖^2) ≤ e₁) (h₂ : (∑ r, ‖B r-D r‖^2) ≤ e₂)
    (hC : (∑ r, ‖C r‖^2) ≤ u) (hB : (∑ r, ‖B r‖^2) ≤ v) :
    ‖∑ r, if P r then A r*B r-C r*D r else 0‖ ≤
      Real.sqrt e₁*Real.sqrt v+Real.sqrt u*Real.sqrt e₂ := by
  refine (restricted_residue_product_error P A B C D).trans ?_
  apply add_le_add
  · exact mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt hB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact mul_le_mul (Real.sqrt_le_sqrt hC) (Real.sqrt_le_sqrt h₂)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramProductError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

noncomputable def manuscriptFourier (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) (h : ZMod q) : ℂ :=
  unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellSum m B q g F i r) h

noncomputable def manuscriptApproxFourier (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) (h : ZMod q) : ℂ :=
  unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellApprox m B q g F i r) h

noncomputable def manuscriptAmplitudeEnergy (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B))) : ℝ :=
  ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*
    (∑ i ∈ J, ∑ r : (ZMod q)ˣ, (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
      manuscriptChannel m B q (fun _ => 1) (i,r)^2)

theorem manuscriptAmplitudeEnergy_nonneg {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B))) :
    0 ≤ manuscriptAmplitudeEnergy m B q J := by
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  unfold manuscriptAmplitudeEnergy
  positivity

theorem manuscriptFourier_square_bounds {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : ℝ → ℂ) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hF : ∀ i ∈ J, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F x‖ ≤ M)
    (hI : ∀ i ∈ J, IntervalIntegrable F volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip : ∀ i ∈ J, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F u-F v‖ ≤ L*|u-v|) :
    (∑ h : ZMod q, ‖manuscriptFourier m B q J g F h‖^2) ≤ manuscriptAmplitudeEnergy m B q J*M^2 ∧
    (∑ h : ZMod q, ‖manuscriptApproxFourier m B q J g F h‖^2) ≤ manuscriptAmplitudeEnergy m B q J*M^2 ∧
    (∑ h : ZMod q, ‖manuscriptFourier m B q J g F h-manuscriptApproxFourier m B q J g F h‖^2) ≤
      manuscriptAmplitudeEnergy m B q J*(L*channelMesh (channelFineCount m B))^2 := by
  obtain ⟨ha,hc⟩ := manuscript_amplitude_fourier_bounds (q := q) hm hB J g hg F hM hF
  have he := manuscript_histogram_fourier_error (q := q) hm hB J g hg F hL hI hLip
  have hb (x : ℝ) :
      ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*x*
        (∑ i ∈ J, ∑ r : (ZMod q)ˣ,
          (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
            manuscriptChannel m B q (fun _ => 1) (i,r)^2) =
      manuscriptAmplitudeEnergy m B q J*x := by unfold manuscriptAmplitudeEnergy; ring
  exact ⟨ha.trans_eq (hb _),hc.trans_eq (hb _),he.trans_eq (hb _)⟩

theorem manuscript_histogram_product_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℂ) {M₁ M₂ L₁ L₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hF₁ : ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ x‖ ≤ M₁)
    (hF₂ : ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ x‖ ≤ M₂)
    (hI₁ : ∀ i ∈ J₁, IntervalIntegrable F₁ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hI₂ : ∀ i ∈ J₂, IntervalIntegrable F₂ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip₁ : ∀ i ∈ J₁, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₁ u-F₁ v‖ ≤ L₁*|u-v|)
    (hLip₂ : ∀ i ∈ J₂, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₂ u-F₂ v‖ ≤ L₂*|u-v|)
    (P : ZMod q → Prop) [DecidablePred P] :
    ‖∑ h : ZMod q, if P h then
      manuscriptFourier m B q J₁ g₁ F₁ h*manuscriptFourier m B q J₂ g₂ F₂ h-
      manuscriptApproxFourier m B q J₁ g₁ F₁ h*manuscriptApproxFourier m B q J₂ g₂ F₂ h else 0‖ ≤
      Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)*
        channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂) := by
  obtain ⟨_,hc₁,he₁⟩ := manuscriptFourier_square_bounds (q := q) hm hB J₁ g₁ hg₁ F₁ hM₁ hL₁ hF₁ hI₁ hLip₁
  obtain ⟨ha₂,_,he₂⟩ := manuscriptFourier_square_bounds (q := q) hm hB J₂ g₂ hg₂ F₂ hM₂ hL₂ hF₂ hI₂ hLip₂
  have hh := restricted_residue_product_error_bound P _ _ _ _ he₁ he₂ hc₁ ha₂
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  rw [Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_sq (mul_nonneg hL₁ hδ),Real.sqrt_sq (mul_nonneg hL₂ hδ),
    Real.sqrt_sq hM₁,Real.sqrt_sq hM₂] at hh
  exact hh.trans_eq (by ring)

end JointDickman

end OAI

end
