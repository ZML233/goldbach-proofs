import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sort

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangRefinedExcludedSemiprimeUpper.
Source modules: BrickAuxHighPoint, BrickAuxHighFrame, BrickAuxHighRatio, BrickAuxHighPrice.
-/

section
/- BrickAuxHighPoint -/
section

/-! Upper sieve after the small-prime convolution. This uses the disjoint
prime supports argument in PortWangSieveS1BaseCountLowerPremise.SieveBlocks
and the coefficient estimate from WeakChenLi2026S2SieveLower.Packet
(Goldbach-Proofs contributors, Apache-2.0). -/

open Finset WangSieve Dyadic2k.RI
open Wang2.Pack (Small)
open private Dyadic2k.RI.sieveSetIndicator_union from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks

namespace EXBrick.SW613.High

private theorem indicator_nonneg (P : Finset ℕ) (n : ℕ) :
    0 ≤ sieveSetIndicator P n := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem upper_point {L k : ℕ} {η : ℝ} (hs : BB.Blocks.Site k L)
    (hη : 0 < η) (hη' : η < 1/10^10)
    (hf : Sort.Frame 0.613 k (level L) (inner η L))
    (hL : ∀ p ∈ inner η L, p < level L) {aU aL : ArithmeticFunction ℝ}
    (hp : SeedPair η (1/10^7) L aL aU) (test : Multiset ℝ → Prop) :
    let w := aU * Sort.outer test k (level L) (inner η L)
    (∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum w n) ∧ w 1 = 1 ∧ Small 1 w := by
  let b := Sort.outer test k (level L) (inner η L)
  have hband : η ∈ Set.Ioo 0 zInner := ⟨hη, hη'.trans (by norm_num [zInner])⟩
  have hpr : HasPrimeSupport (inner η L) b := by
    intro n hn
    exact (Cut.weight_support (Sort.allow k test) (inner η L) (level L)
      (fun _ h => band_info h) hn).2.2.2
  have hcop (x y : ℕ) : aU x ≠ 0 → b y ≠ 0 → x.Coprime y :=
    coprime_of_disjoint_prime_support (band_disjoint η zInner L) hp.upper.prime hpr
  have hmajor (n : ℕ) (hn : n ≠ 0) :
      sieveSetIndicator (primeSet zInner L) n ≤ divisorSum (aU*b : ArithmeticFunction ℝ) n := by
    rw [divisorSum_convolution_of_coprime hcop hn, ← band_union hs.pos hband.2.le,
      ← Dyadic2k.RI.sieveSetIndicator_union]
    exact vector_sieve_upper (indicator_nonneg _ _) (indicator_nonneg _ _)
      (hp.pointwise n hn).2
      (Cut.divisor_sum (Sort.allow k test) _ _ hn hf.prime hL hf.level₂)
  have hsmall : Small 1 (aU*b) := by
    apply Small.times (J := 0)
    · intro n
      rw [pow_zero]
      exact hp.upper.bounded n
    · intro n
      rw [pow_zero]
      exact Sort.outer_bound hf n
  refine ⟨fun n hn => (indicator_nonneg _ _).trans (hmajor n hn), ?_, hsmall⟩
  have h₁ := hmajor 1 one_ne_zero
  rw [sieveSetIndicator, ite_eq_left (fun p h => (primeSet_mem.mp h).1.not_dvd_one),
    divisorSum, Nat.divisors_one, sum_singleton] at h₁
  exact le_antisymm ((le_abs_self _).trans (by simpa using hsmall 1)) h₁

end EXBrick.SW613.High

end
end

section
/- BrickAuxHighFrame -/
section

/-! Dyadic frame, roughness and level bounds for the high band, adapted from
Goldbach-Proofs contributors, PortWangSieveSbbSameBandPairLowerPremise
and WeakChenLi2026S2SieveLower.CutReady (Apache-2.0), based on
PortWangSieveS1BaseCountLowerPremise (Density and Expansion) and
logtrusoul, RoughSemiprimeJointTenth.SieveWeights (Apache-2.0). -/

open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open WangS1.Split (block_half rough_cut)
noncomputable section
namespace EXBrick.SW613.High

theorem frame {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ L : ℕ, BB.Blocks.Site k L →
      EXBrick.Sort.Frame 0.613 k (level L) (inner η L) ∧
      (∀ p ∈ inner η L, p ∉ Goldbach.Dyadic2k.HighModulus.r3Primes (2^k)) ∧
      (∀ p ∈ inner η L, p < level L) ∧
      WangSieve.smallLevel L * level L ≤ 2^k := by
  filter_upwards [rough_cut (half_pos hη),
    eventually_on_block ((floor_power_tendsto (by unfold θ; norm_num : (0:ℝ) < θ)).eventually_ge_atTop 2),
    eventually_on_block (cut_level (by unfold zInner; norm_num : (0:ℝ) ≤ zInner) zero_lt_one
      (by unfold zInner θ; norm_num : zInner * 1 < θ))] with k hr hlev hcut L s
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast s.high
  have ht : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hD : (level L : ℝ) ≤ (2^k:ℝ)^θ :=
    (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^θ)).trans
      (Real.rpow_le_rpow (by positivity) hm (by unfold θ; norm_num))
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have hp (p : ℕ) (h : p ∈ inner η L) : (p:ℝ) ≤ (2^k:ℝ)^(201/1000 : ℝ) :=
    ((band_mem.mp h).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) hm (by unfold zInner; norm_num))).trans
      (Real.rpow_le_rpow_of_exponent_le ht (by unfold zInner; norm_num))
  refine ⟨⟨hlev L s.low,
    hD.trans (Real.rpow_le_rpow_of_exponent_le ht (by unfold θ; norm_num)),
    Nat.cast_le.mp (hD.trans (hs (by unfold θ; norm_num))),
    fun _ h => (band_mem.mp h).1,
    hp,
    fun p h => Nat.cast_le.mp ((hp p h).trans (hs (by norm_num)))⟩, ?_, ?_, ?_⟩
  · intro p h he
    have h2 : 2 ≤ L := le_trans (by decide) s.big
    have hx := (block_half h2 s.low hη.le).trans_lt (band_mem.mp h).2.2.2.1
    exact (hr.trans_lt hx).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro p h
    have hu := hcut L s.low
    rw [div_one, Real.rpow_one] at hu
    exact (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp h).2.2.2.2.trans_lt hu)
  · have h1 : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 8) s.big)
    have h0 : (0:ℝ) < (L:ℝ) := zero_lt_one.trans_le h1
    have hmul : ((WangSieve.smallLevel L * level L : ℕ) : ℝ) ≤ (L:ℝ) := by
      rw [Nat.cast_mul]
      calc (WangSieve.smallLevel L : ℝ) * (level L : ℝ)
        _ ≤ (L:ℝ)^(1/100000 : ℝ) * (L:ℝ)^θ :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
        _ = (L:ℝ)^((1/100000 : ℝ) + θ) := (Real.rpow_add h0 _ _).symm
        _ ≤ (L:ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold θ; norm_num)
        _ = (L:ℝ) := Real.rpow_one _
    exact (Nat.cast_le.mp hmul).trans s.high

end EXBrick.SW613.High
end

end
end

section
/- BrickAuxHighRatio -/
section

/-! Limiting cost ratio for the high-band Rosser sieve at `z = 0.204316`.
Adapted from `EXBrick.upper_ratio` in `LowCert.lean`, using `WangSieve.densityRatio_tendsto`
and Euler-constant cancellation from `PortWangSieveS1BaseCountLowerPremise/Density.lean`
(Goldbach-Proofs). -/

open Filter WangSieve
noncomputable section

namespace EXBrick.SW613.High

theorem cost_ratio :
    ∀ᶠ L : ℕ in Filter.atTop,
      WangSieve.densityRatio z L * Real.exp (1/10^7) *
        (WangSieve.upperThree + 1/10^7 + 0.0747 / WangSieve.densityLimit z) ≤ 6.6008 := by
  apply (((densityRatio_tendsto (by norm_num [z]) (by norm_num [z])).mul_const
    (Real.exp (1/10^7))).mul_const
    (upperThree + 1/10^7 + 0.0747 / densityLimit z)).eventually_le_const
  have hdpos : 0 < densityLimit z := by
    rw [densityLimit, z]
    positivity
  have hprod : densityLimit z * upperThree = 4 / (3 * 0.204316) := by
    rw [densityLimit, upperThree, z, Real.exp_neg]
    field_simp
    norm_num
  have he : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hd : densityLimit z ≤ 11 := by
    rw [densityLimit, z, div_le_iff₀ (by norm_num)]
    linarith only [he]
  have hmain : densityLimit z * (upperThree + 1/10^7 + 0.0747 / densityLimit z) ≤ 6.6007 := by
    have hcancel : densityLimit z * (0.0747 / densityLimit z) = 0.0747 :=
      mul_div_cancel₀ _ hdpos.ne'
    have hsplit : densityLimit z * (upperThree + 1/10^7 + 0.0747 / densityLimit z) =
        densityLimit z * upperThree + densityLimit z * (1/10^7) +
          densityLimit z * (0.0747 / densityLimit z) := by ring
    rw [hsplit, hprod, hcancel]
    linarith
  have hnonneg : 0 ≤ densityLimit z * (upperThree + 1/10^7 + 0.0747 / densityLimit z) := by
    have hu := upperThree_pos
    positivity
  have hexp : Real.exp (1/10^7) ≤ 1 / (1 - 1/10^7) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  calc
    densityLimit z * Real.exp (1/10^7) * (upperThree + 1/10^7 + 0.0747 / densityLimit z)
      = Real.exp (1/10^7) * (densityLimit z * (upperThree + 1/10^7 + 0.0747 / densityLimit z)) := by
          ring
    _ ≤ (1 / (1 - 1/10^7)) * 6.6007 :=
          mul_le_mul hexp hmain hnonneg (by norm_num)
    _ < 6.6008 := by norm_num

end EXBrick.SW613.High
end

end
end

section
/- BrickAuxHighPrice -/
section

/-! Combining the Brun weight and the truncated upper Rosser weight.
The convolution and density comparison follow WangSieve.repairWeight_mass_eq
and WangSieve.repairWeight_density from the Goldbach-Proofs contributors,
PortWangSieveS1BaseCountLowerPremise/MainTerm.lean (Apache-2.0). -/

open Finset Filter Dyadic2k.RI WangSieve
noncomputable section

namespace EXBrick.SW613.High

private lemma factor_price {k L : ℕ} {η : ℝ} {aU : ArithmeticFunction ℝ}
    (hD : smallLevel L * level L ≤ 2^k) (hs : Seed η L aU) (test : Multiset ℝ → Prop) :
    BB.Count.Price k (aU * Sort.outer test k (level L) (ps η L)) =
      oddTotientMass (smallLevel L) aU *
        oddTotientMass (level L) (Sort.outer test k (level L) (ps η L)) := by
  let w := Sort.outer test k (level L) (ps η L)
  have hp (p : ℕ) (h : p ∈ ps η L) : p.Prime ∧ Odd p := band_info h
  have hprime : HasPrimeSupport (ps η L) w := fun _ hn =>
    (Cut.weight_support (Sort.allow k test) (ps η L) (level L) hp hn).2.2.2
  have hw (n : ℕ) (h : ¬ (Odd n ∧ n ≤ level L)) : w n = 0 := by
    by_contra hn
    obtain ⟨_, ho, hlt, _⟩ := Cut.weight_support (Sort.allow k test) (ps η L) (level L) hp hn
    exact h ⟨ho,hlt.le⟩
  exact oddTotientMass_convolution hD hs.support hw (fun _ _ =>
    coprime_of_disjoint_prime_support (band_disjoint η z L) hs.prime hprime)

private lemma outer_price :
    ∀ᶠ L : ℕ in atTop, ∀ {η : ℝ} {k : ℕ} {test : Multiset ℝ → Prop}, FeeOK k L η test →
      oddTotientMass (level L) (Sort.outer test k (level L) (ps η L)) ≤
        rosserDensityProduct (ps η L) * (upperThree + 1/10^7 + 0.0747 / densityLimit z) := by
  filter_upwards [band_upper_mass (by norm_num [z] : 0 < z)
    (by norm_num [θ,z] : z*3 < θ) (by norm_num : (0:ℝ) < 1/10^7)] with L h η k test hf
  have hd : 0 < densityLimit z := by unfold densityLimit z; positivity
  have he : oddTotientMass (level L) (Sort.outer test k (level L) (ps η L)) -
      oddTotientMass (level L) (rosserArithmeticWeight (ps η L) (level L) true) =
        ∑ F ∈ stops k L η test, Cut.lost (ps η L) (level L) F :=
    Cut.mass_eq (Sort.allow k test) (ps η L) (level L) (fun _ hp => band_info hp)
  rw [mul_add, ← mul_div_assoc, ← sub_le_iff_le_add']
  refine (sub_le_sub_left (h η) _).trans ?_
  exact he.le.trans ((le_div_iff₀ hd).mpr hf)

theorem price : ∀ᶠ L : ℕ in atTop, ∀ {η : ℝ}, 0 < η → η < 1/10^10 →
    ∀ {k : ℕ}, smallLevel L * level L ≤ 2^k →
    ∀ {aU aL : ArithmeticFunction ℝ}, SeedPair η (1/10^7) L aL aU →
    ∀ {test : Multiset ℝ → Prop}, FeeOK k L η test →
      BB.Count.Price k (aU * Sort.outer test k (level L) (ps η L)) ≤ 6.6008 * brPrice L := by
  filter_upwards [outer_price, cost_ratio, eventually_gt_atTop 1] with
    L hu hr hL η _ hη k hD aU aL hs test hf
  have hd : 0 < densityLimit z := by unfold densityLimit z; positivity
  have hc : 0 ≤ upperThree + 1/10^7 + 0.0747 / densityLimit z := by
    have := upperThree_pos
    positivity
  have hx : 0 ≤ rosserDensityProduct (ps η L) := density_band_nonneg η z L
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hsing : 0 < sing L := by linarith [sing_half L]
  have he : densityRatio z L * brPrice L = rosserDensityProduct (primeSet z L) := by
    unfold densityRatio brPrice
    field_simp
  have hsplit : rosserDensityProduct (primeSet η L) * rosserDensityProduct (ps η L) =
      rosserDensityProduct (primeSet z L) :=
    density_split hL.le (hη.le.trans (by norm_num [z]))
  rw [factor_price hD hs.upper]
  refine (mul_le_mul_of_nonneg_left (hu hf) ((density_nonneg η L).trans hs.massV)).trans ?_
  refine (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hx hc)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr (div_nonneg hsing.le hlog.le))
  rw [← he] at hsplit
  rw [mul_right_comm (densityRatio z L * _), mul_right_comm (densityRatio z L),
    ← hsplit]
  ring

end EXBrick.SW613.High
end

end
end
