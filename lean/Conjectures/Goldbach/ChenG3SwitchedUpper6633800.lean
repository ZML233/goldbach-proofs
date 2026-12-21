import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Estimate
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Seventh
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger0
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger1
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger2
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger3
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger4
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger5
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger6
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger7
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Ledger8
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealBase
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafRosser
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Tail

/- SPDX-License-Identifier: Apache-2.0
Switched upper bound with coefficient 6.633800.
-/

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/WindowRate.lean, source SHA-256
cf902bec51b54a6e159923e9ab2a226c115e086d194665a7b9db832382eec077.

The comparison integral also uses local work by astra_gb_sniper_1797493070_15_r3
in ChenG3SwitchedUpper6633800/Price.lean, source SHA-256
350f4e7e4a9246ad6dc1871bbc1d38e42eb0ecfefd855bf98fc40b2cc4143b07.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxHighPrice.lean
  BrickAuxHighRatio.lean
tazocin at 179912877bbcea1146409ff2eb00f3fa9d2e7521
SynthLichtman2023TwfGoldbachUpperBound33907/WuIdealBase.lean, WuLeafRosser.lean
-/

open Filter WangSieve Dyadic2k.RI MathlibNt.SieveTheory
open MeasureTheory
noncomputable section
namespace EXBrick.WHigh
def factor : ℝ := suzukiContinuousUpperFactor (0.611027 / z)

private theorem bound_factor : 0 ≤ densityLimit z * factor ∧ densityLimit z * factor ≤ 6.5772 := by
  have hz : 0 < z := by norm_num [z]
  have ht : 3*z ≤ 0.611027 := by norm_num [z]
  have he : densityLimit z * factor = WuChen.Ideal.plus 0.611027 z := by
    rw [WuChen.Ideal.plus_large hz ht,rosserSieveAmplitude_eq,densityLimit,Real.exp_neg,factor]
    field_simp
    ring
  rw [he,WuChen.Ideal.plus_second hz ht (by norm_num [z])]
  let b : ℝ := 0.611027/z-1
  have hb : 2 ≤ b := by norm_num [b,z]
  have hp : 0 ≤ ∫ t in (2:ℝ)..b, Real.log (t-1) / t := by
    refine intervalIntegral.integral_nonneg hb ?_
    intro t ht
    exact div_nonneg (Real.log_nonneg (by linarith [ht.1])) (by linarith [ht.1])
  have hf : IntervalIntegrable (fun t : ℝ => Real.log (t-1)/t) volume 2 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    apply ContinuousOn.div
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      exact ne_of_gt (by linarith [ht.1])
    · fun_prop
    · intro t ht
      exact ne_of_gt (by linarith [ht.1])
  have aux {t : ℝ} (ht : t ∈ Set.Icc 2 b) :
      Real.log (t-1)/t ≤ (t-2)/2 - 0.5*(t-2)^2 + 0.5*(t-2)^3 := by
    have hp : 0 < t-1 := by linarith [ht.1]
    have hh := Real.self_le_sinh_iff.mpr (Real.log_nonneg (show 1 ≤ t-1 by linarith [ht.1]))
    rw [Real.sinh_eq,Real.exp_neg,Real.exp_log hp] at hh
    have ht' : 0 < t := by linarith [ht.1]
    refine (div_le_div_of_nonneg_right hh ht'.le).trans ?_
    rw [show ((t-1)-(t-1)⁻¹)/2/t = (t-2)/(2*(t-1)) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg ((t-2)^2)]
  have hg : IntervalIntegrable (fun t : ℝ => (t-2)/2 - 0.5*(t-2)^2 + 0.5*(t-2)^3) volume 2 b :=
    (by fun_prop : Continuous (fun t : ℝ => (t-2)/2 - 0.5*(t-2)^2 + 0.5*(t-2)^3)).intervalIntegrable ..
  have hl := intervalIntegral.integral_mono_on hb hf hg (fun _ ht => aux ht)
  have he : (∫ t in (2:ℝ)..b, (t-2)^2) =
      ∫ t in (0:ℝ)..(b-2), t^2 := by
    simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => x^2) (2:ℝ) (a:=2) (b:=b)
  have he₃ : (∫ t in (2:ℝ)..b, (t-2)^3) =
      ∫ t in (0:ℝ)..(b-2), t^3 := by
    simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => x^3) (2:ℝ) (a:=2) (b:=b)
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t : ℝ => (t-2)/2 - 0.5*(t-2)^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => 0.5*(t-2)^3)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,he₃,integral_pow,
    intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t : ℝ => (t-2)/2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => 0.5*(t-2)^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,he,integral_pow,
    intervalIntegral.integral_div,intervalIntegral.integral_sub
    (by exact continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const] at hl
  constructor
  · change 0 ≤ 4 / (0.611027:ℝ) * (1 + ∫ t in (2 : ℝ)..b, Real.log (t - 1) / t)
    positivity
  · refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hl _) (by norm_num : (0:ℝ) ≤ 4/0.611027)) ?_
    norm_num [b,z]

theorem factor_pos : 0 ≤ factor := by
  exact nonneg_of_mul_nonneg_right bound_factor.1 (by unfold densityLimit z; positivity)

theorem mass_bound : ∀ᶠ L : ℕ in atTop, ∀ η : ℝ,
    oddTotientMass (level L) (rosserArithmeticWeight (ps η L) (level L) true) ≤
      rosserDensityProduct (ps η L) * (factor + 1/10^7) := by
  filter_upwards [band_cut (by norm_num [z] : 0 ≤ z) (by norm_num [z] : 0 < 0.611027/z)
    (by norm_num [z,θ] : z*(0.611027/z) < θ),
    (floor_power_tendsto (by norm_num [θ] : 0 < θ)).eventually
      (WuChen.Leaf.rosser_upper_density_wide (by norm_num [z] : 3/2 ≤ 0.611027/z)
        (by norm_num : (0:ℝ) < 1/10^7))] with L hc hr η
  exact hr _ (fun _ hp => band_gt hp) (hc η)
end EXBrick.WHigh
end

section

open Filter WangSieve
noncomputable section

namespace EXBrick.WHigh

theorem cost_ratio :
    ∀ᶠ L : ℕ in Filter.atTop,
      WangSieve.densityRatio z L * Real.exp (1/10^7) *
        (factor + 1/10^7 + 0.05498 / WangSieve.densityLimit z) ≤ 6.6322 := by
  apply (((densityRatio_tendsto (by norm_num [z]) (by norm_num [z])).mul_const
    (Real.exp (1/10^7))).mul_const
    (factor + 1/10^7 + 0.05498 / densityLimit z)).eventually_le_const
  have hdpos : 0 < densityLimit z := by
    rw [densityLimit, z]
    positivity
  have hprod := bound_factor.2
  have he : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hd : densityLimit z ≤ 11 := by
    rw [densityLimit, z, div_le_iff₀ (by norm_num)]
    linarith only [he]
  have hmain : densityLimit z * (factor + 1/10^7 + 0.05498 / densityLimit z) ≤ 6.63219 := by
    have hcancel : densityLimit z * (0.05498 / densityLimit z) = 0.05498 :=
      mul_div_cancel₀ _ hdpos.ne'
    have hsplit : densityLimit z * (factor + 1/10^7 + 0.05498 / densityLimit z) =
        densityLimit z * factor + densityLimit z * (1/10^7) +
          densityLimit z * (0.05498 / densityLimit z) := by ring
    rw [hsplit, hcancel]
    linarith
  have hnonneg : 0 ≤ densityLimit z * (factor + 1/10^7 + 0.05498 / densityLimit z) := by
    have hu := factor_pos
    positivity
  have hexp : Real.exp (1/10^7) ≤ 1 / (1 - 1/10^7) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  calc
    densityLimit z * Real.exp (1/10^7) * (factor + 1/10^7 + 0.05498 / densityLimit z)
      = Real.exp (1/10^7) * (densityLimit z * (factor + 1/10^7 + 0.05498 / densityLimit z)) := by
          ring
    _ ≤ (1 / (1 - 1/10^7)) * 6.63219 :=
          mul_le_mul hexp hmain hnonneg (by norm_num)
    _ < 6.6322 := by norm_num

end EXBrick.WHigh
end

end

section

open Finset Filter Dyadic2k.RI WangSieve
noncomputable section

namespace EXBrick.WHigh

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
        rosserDensityProduct (ps η L) * (factor + 1/10^7 + 0.05498 / densityLimit z) := by
  filter_upwards [mass_bound] with L h η k test hf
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
      BB.Count.Price k (aU * Sort.outer test k (level L) (ps η L)) ≤ 6.6322 * brPrice L := by
  filter_upwards [outer_price, cost_ratio, eventually_gt_atTop 1] with
    L hu hr hL η _ hη k hD aU aL hs test hf
  have hd : 0 < densityLimit z := by unfold densityLimit z; positivity
  have hc : 0 ≤ factor + 1/10^7 + 0.05498 / densityLimit z := by
    have := factor_pos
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

end EXBrick.WHigh
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/WindowApply.lean, source SHA-256
30b3d406ec862393236c837dfcc3433077c77bd32c1b4bae36bb567df8ba3598.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Wide.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section

open Filter WangSieve
open Wang2.Pack (Weight)
open private Wang2.Layer.tiny_seed_pair from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates

namespace GThree
def WindowCertificate (test : Multiset ℝ → Prop) : Prop :=
  (∀ ν : ℝ, 0.014 ≤ ν → ν ≤ 0.3345 → EXBrick.WSort.CanPack test 0.611038 ν) ∧
  ∀ η : ℝ, 0 < η → η < 1/10^10 → ∀ᶠ k : ℕ in atTop,
    ∀ L, BB.Blocks.Site k L → EXBrick.WHigh.FeeOK k L η test

theorem build (test : Multiset ℝ → Prop) (cert : WindowCertificate test) : Sieve := by
  obtain ⟨hpack,hfee⟩ := cert
  obtain ⟨η,hη,hη',hseed⟩ :=
    Wang2.Layer.tiny_seed_pair (show (0:ℝ) < 1/10^7 by norm_num)
  obtain ⟨J,hJ,hsort⟩ := EXBrick.WSort.both_ready hη
  refine ⟨J,?_⟩
  filter_upwards [hsort,EXBrick.WHigh.frame hη,hfee η hη hη',EXBrick.WHigh.point_hit,
    eventually_on_block hseed,eventually_on_block EXBrick.WHigh.price] with
    k hsort' hf ht hh hs hc L s
  obtain ⟨f,hrough,hp,hlevel⟩ := hf L s
  obtain ⟨aL,aU,hpair⟩ := hs L s.low
  have packets := fun (ν : ℝ) (hν : 0.014 ≤ ν) (hν' : ν ≤ 0.3345) =>
    hsort' L (le_trans (by decide) s.big) s.low s.high
      (by norm_num : (0.51:ℝ) ≤ 0.611038) (by norm_num) f hrough
      (fun _ h => (band_mem.mp h).2.2.2.1.le) (fun _ h => (band_mem.mp h).2.2.1)
      (hpack ν hν hν') hpair.upper
  obtain ⟨hu,hsm,hb,_,hu',htiny,hb'⟩ := packets 0.014 le_rfl (by norm_num)
  obtain ⟨hunit,hcap⟩ := EXBrick.WHigh.sum_data hu hb hu' hb'
  refine ⟨_,_,?_,⟨hu,hsm,hb,fun ν hn hn' => (packets ν hn hn').2.2.2.1⟩,hu',htiny,hb'⟩
  rw [EXBrick.WSort.line_eq] at hunit hcap ⊢
  obtain ⟨hdiv,h1,hsmall⟩ := EXBrick.WHigh.upper_point s hη hη' f hp hpair test
  obtain ⟨hpoint,hhit⟩ := hh L s _ hcap hdiv h1
  exact ⟨hunit,hsmall,hpoint,hhit,hc L s.low hη hη' hlevel hpair (ht L s)⟩

end GThree
end

end

section

/-
The tail estimate adapts Goldbach-Proofs contributors,
BuchstabD1aMultibandL2c/Switch/Tail.lean at 3cb47ec6d,
using the narrower strip from the one-step placement.
-/
namespace EXBrick.SW613.Star.Long.Scaled

def delta (b : Nat) : Nat := 1000001*b-18312000000

def billNum (a b : Nat) : Nat :=
  1000000000000 * smallMass a b * 111 * extract a * (2006*delta b+9*1000000*b) * delta b * 2

def billDen (b : Nat) : Nat :=
  100 * 5040 * 1000000^7 * 2000 * (1000000*b)^2 * (1262624-8*b)

def bill (a b : Nat) : Nat := billNum a b / billDen b + 1

def good (a b : Nat) : Bool :=
  decide (18312 ≤ a) && decide (18312 ≤ b) && decide (a ≤ b) && decide (b ≤ 57000) &&
    decide (packed (coeff a) 1 202 ≤ 2600000)

def check : Nat → Nat → Nat → Bool
  | 0, a, v => decide (55730 ≤ a) && decide (v ≤ 791000000)
  | k+1, a, v =>
    let b := a + a / 50
    good a b && check k b (v + bill a b)

end EXBrick.SW613.Star.Long.Scaled

end

section

/-
The tail estimate adapts Goldbach-Proofs contributors,
BuchstabD1aMultibandL2c/Switch/Tail.lean at 3cb47ec6d,
using the narrower strip from the one-step placement.
-/
namespace EXBrick.SW613.Star.Long.Scaled

theorem checked : check 57 18312 0 = true := by decide +kernel

end EXBrick.SW613.Star.Long.Scaled

end

section

/-
The tail estimate adapts Goldbach-Proofs contributors,
BuchstabD1aMultibandL2c/Switch/Tail.lean at 3cb47ec6d,
using the narrower strip from the one-step placement.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star.Long.Scaled

def major (a b : ℕ) : ℝ :=
  (1.11 * (extract a : ℝ) / (5040 * 1000000^7)) *
    charge (width (0.036624-coord b) (coord b)) / (0.631312 - 4*coord b)

variable {a b : ℕ}

theorem good_bounds (hg : good a b = true) :
    18312 ≤ a ∧ 18312 ≤ b ∧ a ≤ b ∧ b ≤ 57000 := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hg
  exact ⟨hg.1.1.1.1,hg.1.1.1.2,hg.1.1.2,hg.1.2⟩

theorem good_coord (hg : good a b = true) :
    0.018312 ≤ coord a ∧ 0.036624 ≤ 2*coord b ∧ coord b ≤ 0.057 := by
  obtain ⟨ha,hb,_,hc⟩ := good_bounds hg
  have ha' : 18312 ≤ (a:ℝ) := by exact_mod_cast ha
  have hb' : 18312 ≤ (b:ℝ) := by exact_mod_cast hb
  have hc' : (b:ℝ) ≤ 57000 := by exact_mod_cast hc
  unfold coord
  exact ⟨by linarith only [ha'],by linarith only [hb'],by linarith only [hc']⟩

theorem major_nonneg (hg : good a b = true) : 0 ≤ major a b := by
  obtain ⟨_,hb,hc⟩ := good_coord hg
  have hd : 0 < 0.631312 - 4*coord b := by linarith
  have hp := charge_nonneg (width_nonneg (by linarith : 0 ≤ coord b)
    (by linarith : 0.036624 - coord b ≤ coord b))
  unfold major
  positivity

theorem delta_eq (hb : 18312 ≤ b) :
    (delta b : ℝ) = 1000001 * (b:ℝ) - 18312000000 := by
  have h : 18312000000 ≤ 1000001*b := by omega
  exact (Nat.cast_sub h).trans (by rw [Nat.cast_mul]; norm_num)

theorem bill_bound (hg : good a b = true) :
    (smallMass a b : ℝ)/1000000 * major a b ≤ (bill a b : ℝ)/1000000000000 := by
  obtain ⟨_,hb,_,hc⟩ := good_bounds hg
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hc' : 0 < 1262624 - 8*(b:ℝ) := by
    linarith only [show (b:ℝ) ≤ 57000 by exact_mod_cast hc]
  have hd : 0 < billDen b := by
    have h1 : 0 < b := by omega
    have h2 : 0 < 1262624 - 8*b := by omega
    unfold billDen
    positivity
  have hdiv : (billNum a b : ℝ) / billDen b ≤ (bill a b : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
    exact_mod_cast div_round (billNum a b) (billDen b) hd
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hdiv
    (by norm_num : (0:ℝ) ≤ 1000000000000))
  clear hdiv
  have hw : width (0.036624-coord b) (coord b) =
      (delta b : ℝ) / (1000000*(b:ℝ)) := by
    rw [delta_eq hb]
    unfold width coord
    field_simp
    ring
  have he : 0.631312 - 4*coord b = (1262624 - 8*(b:ℝ))/2000000 := by
    unfold coord
    ring
  unfold major
  rw [hw,he]
  unfold billNum billDen charge
  generalize extract a = c
  generalize smallMass a b = m
  generalize delta b = d
  rw [Nat.cast_mul (100*5040*1000000^7*2000*(1000000*b)^2) (1262624-8*b),
      Nat.cast_sub (show 8*b ≤ 1262624 by omega)]
  push_cast
  field_simp
  ring

end EXBrick.SW613.Star.Long.Scaled
end

end

section

/-
The tail estimate adapts Goldbach-Proofs contributors,
BuchstabD1aMultibandL2c/Switch/Tail.lean at 3cb47ec6d,
using the narrower strip from the one-step placement.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star.Long.Scaled
variable {P A : Finset ℕ} {x w : ℕ → ℝ} {a b : ℕ} {Z t : ℝ}

def slack (t : ℝ) (x : ℕ → ℝ) (s : Finset ℕ) := 0.613 - 3*t - ∑ p ∈ s, x p

def stems (t : ℝ) (x : ℕ → ℝ) (A : Finset ℕ) :=
  A.powerset.filter fun s => 8 ≤ s.card ∧ Odd (s.card - 1) ∧
    0 ≤ slack t x s ∧ 2 * slack t x s ≤ t - (0.036624-t)

def stemValue (t : ℝ) (x w : ℕ → ℝ) (s : Finset ℕ) :=
  (∏ q ∈ s, w q) * Wang2.Tail.fee t (slack t x s)

def stemSum (t : ℝ) (x w : ℕ → ℝ) (A : Finset ℕ) :=
  ∑ s ∈ stems t x A, stemValue t x w s

private theorem slack_erase {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    slack t x (s.erase p) - x p = slack t x s := by
  unfold slack
  rw [← add_sum_erase s x hp]
  ring

theorem stem_nonneg (hw : ∀ i ∈ A, 0 ≤ w i) (ht : 0 ≤ t) :
    0 ≤ stemSum t x w A := by
  refine sum_nonneg fun s hs => ?_
  obtain ⟨hs',_,_,h,_⟩ := mem_filter.mp hs
  exact mul_nonneg (prod_nonneg fun i hi => hw i (mem_powerset.mp hs' hi))
    (Wang2.Tail.fee_nonneg ht h)

private theorem stem_mark (hm : Measure P x w 0.195) (hA : A ⊆ P) (hh : ∀ i ∈ A, t ≤ x i)
    (ht : 0.036624 ≤ 2*t) (ha : coord a ≤ t) :
    (0.631312 - 4*t) * stemSum t x w A ≤
      (∑ s ∈ keep A (bucket x) (cap a), ∏ i ∈ s, w i) * charge (width (0.036624-t) t) := by
  let B (s : Finset ℕ) := A.filter fun i =>
    0 ≤ slack t x s - x i ∧ 2*(slack t x s - x i) ≤ t - (0.036624-t)
  let f (s : Finset ℕ) (i : ℕ) :=
    (∏ j ∈ s, w j) * (w i * x i * Wang2.Tail.fee t (slack t x s - x i))
  have hw : ∀ i ∈ A, 0 ≤ w i := fun i hi => hm.nn i (hA hi)
  have ht' : 0 ≤ t := by linarith
  have hu : ∀ s ∈ keep A (bucket x) (cap a), s ⊆ A :=
    fun _ hs => mem_powerset.mp (mem_filter.mp hs).1
  calc
    _ ≤ ∑ s ∈ stems t x A, ∑ i ∈ s, f (s.erase i) i := by
      unfold stemSum
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hs', _, _, h1, h2⟩ := mem_filter.mp hs
      have hsum : 0.631312 - 4*t ≤ ∑ i ∈ s, x i := by unfold slack at h2; linarith
      have hv : 0 ≤ stemValue t x w s :=
        mul_nonneg (prod_nonneg fun i hi => hw i (mem_powerset.mp hs' hi))
          (Wang2.Tail.fee_nonneg ht' h1)
      refine (mul_le_mul_of_nonneg_right hsum hv).trans_eq ?_
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      unfold stemValue f
      rw [slack_erase hi, ← mul_prod_erase s w hi]
      ring
    _ ≤ ∑ s ∈ keep A (bucket x) (cap a), ∑ i ∈ B s, f s i := by
      refine sum_marked B ?_ f ?_
      · intro s hs i hi
        obtain ⟨hs', h8, hE, h1, h2⟩ := mem_filter.mp hs
        have ha' := mem_powerset.mp hs'
        refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ha'), ?_⟩,
          mem_filter.mpr ⟨ha' hi, ?_⟩⟩
        · rw [card_erase_of_mem hi]
          refine ⟨by omega,hE,bucket_score ha ?_ ?_⟩
          · exact fun j hj => ht'.trans (hh j (ha' (mem_of_mem_erase hj)))
          · unfold slack at h1
            rw [← add_sum_erase s x hi] at h1
            linarith only [h1,hh i (ha' hi)]
        · rw [slack_erase hi]
          exact ⟨h1,h2⟩
      · intro s hs i hi
        obtain ⟨hi', h1, _⟩ := mem_filter.mp hi
        exact mul_nonneg (prod_nonneg fun j hj => hw j (hu s hs hj))
          (mul_nonneg (mul_nonneg (hw i hi') (ht'.trans (hh i hi')))
            (Wang2.Tail.fee_nonneg ht' h1))
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun s hs => ?_
      unfold f
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i hi => hw i (hu s hs hi))
      refine marked_fee hm ((filter_subset _ A).trans hA) (by linarith : 0.01 ≤ t)
        (by linarith : 0.036624-t ≤ t) ?_ ?_
      · have : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => ht'.trans (hh i (hu s hs hi))
        unfold slack
        linarith
      · exact fun i hi => ⟨hh i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

def firsts (P : Finset ℕ) (x : ℕ → ℝ) (a : ℕ) :=
  P.filter fun p => coord a ≤ x p ∧ 0.036624 ≤ 2*x p ∧ x p < 0.05573

def price (P : Finset ℕ) (x w : ℕ → ℝ) (p : ℕ) :=
  w p * stemSum (x p) x w (upper P x (x p))

theorem price_nonneg (hm : Measure P x w 0.195) {p : ℕ} (hp : p ∈ firsts P x a) :
    0 ≤ price P x w p := by
  obtain ⟨hp',_,ht,_⟩ := mem_filter.mp hp
  exact mul_nonneg (hm.nn p hp') (stem_nonneg
    (fun i hi => hm.nn i (mem_filter.mp hi).1) (by linarith))

theorem price_le (hm : Measure P x w 0.195) {p : ℕ} (hp : p ∈ firsts P x a)
    (ht' : x p ≤ coord b) (hg : good a b = true) :
    price P x w p ≤ w p * major a b := by
  obtain ⟨hp',ha,ht,_⟩ := mem_filter.mp hp
  have hb := (good_coord hg).2.2
  have ht0 : 0 < x p := by linarith
  have hb0 : 0 < coord b := ht0.trans_le ht'
  let A := upper P x (x p)
  have hh : ∀ i ∈ A, x p ≤ x i := fun _ hi => (mem_filter.mp hi).2.1
  have hA : A ⊆ P := filter_subset _ _
  have hw : ∀ i ∈ A, 0 ≤ w i := fun i hi => hm.nn i (hA hi)
  have hg' : EXBrick.SW613.Star.Long.good a b = true := by
    simp only [good,EXBrick.SW613.Star.Long.good,Bool.and_eq_true,decide_eq_true_eq] at hg ⊢
    omega
  have he := bucket_bound hm hA (fun i hi => ⟨ha.trans (hh i hi),(mem_filter.mp hi).2.2⟩) hg'
  have hwid : width (0.036624-x p) (x p) ≤ width (0.036624-coord b) (coord b) := by
    unfold width
    refine add_le_add ?_ le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hy := width_nonneg ht0.le (by linarith : 0.036624-x p ≤ x p)
  have hc := charge_mono hy hwid
  apply mul_le_mul_of_nonneg_left _ (hm.nn p hp')
  unfold major
  rw [le_div_iff₀ (by linarith),mul_comm]
  refine (mul_le_mul_of_nonneg_right (by linarith : 0.631312 - 4*coord b ≤ 0.631312 - 4*x p)
    (stem_nonneg hw ht0.le)).trans ?_
  refine (stem_mark hm hA hh ht ha).trans ?_
  exact mul_le_mul he hc (charge_nonneg hy) (by positivity)

private theorem select_one (hm : Measure P x w 0.195) {F : Finset ℕ → ℝ} {s : Finset ℕ}
    (hs : EXBrick.Motion.Lane.Hit P x w F s) (h9 : 9 ≤ s.card) :
    ∃ p ∈ firsts P x 18312, p ∈ s ∧ s.erase p ∈ stems (x p) x (upper P x (x p)) ∧
      F s ≤ w p * stemValue (x p) x w (s.erase p) := by
  let p := s.min' hs.ne
  have hp : p ∈ s := min'_mem s hs.ne
  have hmin : ∀ i ∈ s, x p ≤ x i :=
    fun i hi => hs.ordered p hp i hi (min'_le _ _ hi)
  have h1 : 0 ≤ gap x s p := hs.gap
  have h2 : gap x s p < x p - 0.018312 := by
    have hg := (hs.narrow (by omega) (by omega)).1
    rw [← sum_eq_multiset_sum] at hg
    exact hg
  have hx : 0.036624 ≤ 2*x p := by linarith only [h1,h2]
  have ht : 0 < x p := by linarith only [hx]
  have hsum : 9*x p ≤ ∑ i ∈ s, x i := by
    calc
      _ ≤ (s.card:ℝ)*x p := mul_le_mul_of_nonneg_right (by exact_mod_cast h9) ht.le
      _ = ∑ _i ∈ s, x p := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hmin
  have eq : slack (x p) x (s.erase p) = gap x s p := by
    unfold slack gap
    rw [← add_sum_erase s x hp]
    ring
  have hx' : x p < 0.05573 := by unfold gap at h1; linarith only [hsum,h1]
  refine ⟨p,mem_filter.mpr ⟨hs.sub hp,by unfold coord; norm_num; linarith only [hx],hx,hx'⟩,
    hp,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩
  · intro i hi
    have his := mem_of_mem_erase hi
    exact mem_filter.mpr ⟨hs.sub his,hmin i his,
      (hm.cap i (hs.sub his)).trans (by norm_num)⟩
  · rw [card_erase_of_mem hp,eq]
    refine ⟨by omega,?_,h1,by linarith only [h2]⟩
    have he := hs.odd
    rw [Nat.odd_iff] at he ⊢
    omega
  · unfold stemValue
    rw [eq,← mul_assoc,mul_prod_erase s w hp]
    exact hs.cost.2.1

theorem select_sum (hm : Measure P x w 0.195)
    {F : Finset ℕ → ℝ} {Fs : Finset (Finset ℕ)}
    (h : ∀ s ∈ Fs, EXBrick.Motion.Lane.Hit P x w F s) (hc : ∀ s ∈ Fs, 9 ≤ s.card) :
    (∑ s ∈ Fs, F s) ≤ ∑ p ∈ firsts P x 18312, price P x w p := by
  let j (s : Finset ℕ) := if hs : s ∈ Fs then
    (select_one hm (h s hs) (hc s hs)).choose else 0
  have hj : ∀ s ∈ Fs, j s ∈ firsts P x 18312 ∧ j s ∈ s ∧
      s.erase (j s) ∈ stems (x (j s)) x (upper P x (x (j s))) ∧
      F s ≤ w (j s) * stemValue (x (j s)) x w (s.erase (j s)) := by
    intro s hs
    dsimp only [j]
    rw [dite_eq_left hs]
    exact (select_one hm (h s hs) (hc s hs)).choose_spec
  unfold price stemSum
  simp_rw [mul_sum]
  rw [sum_sigma' (firsts P x 18312) (fun p => stems (x p) x (upper P x (x p)))]
  refine sum_inj_le (S := Fs) (f := F)
    (g := fun e : Σ _p : ℕ, Finset ℕ => w e.1 * stemValue (x e.1) x w e.2)
    (fun s => ⟨j s, s.erase (j s)⟩)
    (fun s hs => mem_sigma.mpr ⟨(hj s hs).1,(hj s hs).2.2.1⟩) ?_ ?_ ?_
  · intro s hs u hu he
    simp only [Sigma.mk.injEq,heq_eq_eq] at he
    obtain ⟨he,heu⟩ := he
    calc
      s = insert (j s) (s.erase (j s)) := (insert_erase (hj s hs).2.1).symm
      _ = _ := by rw [heu,he,insert_erase (hj u hu).2.1]
  · rintro ⟨p,s⟩ hps
    obtain ⟨hp,hs⟩ := mem_sigma.mp hps
    obtain ⟨hp',_,ht,_⟩ := mem_filter.mp hp
    obtain ⟨hs',_,_,hgap,_⟩ := mem_filter.mp hs
    exact mul_nonneg (hm.nn p hp') (mul_nonneg (prod_nonneg fun i hi =>
      hm.nn i (mem_filter.mp (mem_powerset.mp hs' hi)).1)
      (Wang2.Tail.fee_nonneg (by linarith only [ht] : 0 ≤ x p) hgap))
  · exact fun s hs => (hj s hs).2.2.2

theorem one_cell (hm : Measure P x w 0.195) (hg : good a b = true) :
    (∑ p ∈ firsts P x a, price P x w p) ≤
      (bill a b : ℝ)/1000000000000 + ∑ p ∈ firsts P x b, price P x w p := by
  let S := (firsts P x a).filter (fun p => x p < coord b)
  have hs : ∀ p ∈ S, coord a ≤ x p ∧ x p ≤ coord b := by
    intro p hp
    obtain ⟨hp',hu⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp').2.1,hu.le⟩
  obtain ⟨ha,_,_,hb⟩ := good_bounds hg
  have hx : S ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
  have hmass := mass_bound hm hx (by omega : 10000 ≤ a) (by omega : b ≤ 1000000) hs
  have hsum : (∑ p ∈ S, w p) ≤ (smallMass a b : ℝ)/1000000 := by
    rw [← mul_sum] at hmass
    linarith only [hmass]
  rw [← sum_filter_add_sum_filter_not (firsts P x a) (fun p => x p < coord b)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (bill_bound hg)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (major_nonneg hg))
    rw [sum_mul]
    exact sum_le_sum fun p hp => price_le hm (mem_filter.mp hp).1 (hs p hp).2 hg
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hp _ => price_nonneg hm hp)
    intro p hp
    obtain ⟨hp',hu⟩ := mem_filter.mp hp
    obtain ⟨hP,_,h1,h2⟩ := mem_filter.mp hp'
    exact mem_filter.mpr ⟨hP,le_of_not_gt hu,h1,h2⟩

theorem sum_from_check (hm : Measure P x w 0.195) {k v : ℕ} (h : check k a v = true) :
    (v:ℝ)/1000000000000 + (∑ p ∈ firsts P x a, price P x w p) ≤ 0.000791 := by
  induction k generalizing a v with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have hempty : firsts P x a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨_,hl,_,hu⟩ := mem_filter.mp hp
      unfold coord at hl
      linarith only [hl,hu,show (55730:ℝ) ≤ a by exact_mod_cast h.1]
    rw [hempty,sum_empty]
    linarith only [show (v:ℝ) ≤ 791000000 by exact_mod_cast h.2]
  | succ k ih =>
    rw [check,Bool.and_eq_true] at h
    have h1 := one_cell hm h.1
    have h2 := ih h.2
    rw [Nat.cast_add] at h2
    linarith only [h1,h2]

end EXBrick.SW613.Star.Long.Scaled
end

end

section

/-
Sum by cardinality as in the local LogBudget.lean and Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/BrickAuxStarSum.lean
by gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
-/
open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Motion.Lane
open Charts WHigh

def Bill (n : ℕ) (v : ℝ) : Prop :=
  ∀ {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ},
    Wang2.Tail.Measure P x w 0.195 →
    (∀ s ∈ Fs, s.card = n ∧ Hit P x w f s) → (∑ s ∈ Fs, f s) ≤ v

theorem combine {n : ℕ} {Y Z : Zone n} {rs qs : List SW613.Cones.Row} {v w : ℕ}
    (h : Covers Y rs v) (g : Covers Z qs w) :
    Covers (fun u => Inside Y rs u ∨ Inside Z qs u) [] (v+w) := by
  obtain ⟨L,hl,hc,hx⟩ := h
  obtain ⟨M,hm,hd,hy⟩ := g
  refine ⟨L++M,?_,?_,?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (hl p) (hm p)
  · rw [List.map_append,List.sum_append]
    exact Nat.add_le_add hc hd
  intro u X hu hs he _
  rcases hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨p,hp,hg⟩ := hx u X h₁ hs he h₂
    exact ⟨p,List.mem_append_left _ hp,hg⟩
  obtain ⟨p,hp,hg⟩ := hy u X h₁ hs he h₂
  exact ⟨p,List.mem_append_right _ hp,hg⟩

theorem bill_one : Bill 1 0 := by
  intro P Fs x w f hm hf
  apply sum_nonpos
  intro s hs
  obtain ⟨hc,h⟩ := hf s hs
  let p := s.min' h.ne
  have hp : p ∈ s := min'_mem ..
  have hu := hm.cap p (h.sub hp)
  have he : s = {p} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by simp [hc])).symm
  have hn : ¬ Fits (s.val.map x) (x p) := (h.narrow (by omega) (by omega)).2.2
  rw [he,singleton_val,Multiset.map_singleton] at hn
  exact (hn (fits_single hu)).elim

theorem three_of_cover {v : ℕ} (h : Covers Three (encode start3) v) :
    Bill 3 ((v:ℝ)/10^18) := by
  intro P Fs x w f hm hf
  exact priced (by decide) h Fs hm (fun s hs => (hf s hs).2.raw hm)
    (fun s hs => (hf s hs).1) (fun s hs => inside3 ((hf s hs).2.three hm (hf s hs).1))

theorem five_of_cover {v d e : ℕ} (h : Covers Five (encode start5) v)
    (hd : Covers Extra (encode startE) d) (he : Covers Extra (encode startF) e) :
    Bill 5 (((v+(d+e):ℕ):ℝ)/10^18) := by
  intro P Fs x w f hm hf
  refine priced (by decide) (combine h (combine hd he)) Fs hm
    (fun s hs => (hf s hs).2.raw hm) (fun s hs => (hf s hs).1) ?_
  intro s hs
  refine ⟨?_,by simp⟩
  rcases (hf s hs).2.five hm (hf s hs).1 with hv|hv
  · exact .inl (inside5 hv)
  exact .inr ⟨insideExtra hv,by simp⟩

theorem seven_of_cover {v w : ℕ} (h : Covers Seven (encode startT) v)
    (g : Covers Seven (encode startX) w) : Bill 7 (((v+w:ℕ):ℝ)/10^18) := by
  intro P Fs x w f hm hf
  refine priced (by decide) (combine h g) Fs hm
    (fun s hs => (hf s hs).2.raw hm) (fun s hs => (hf s hs).1) ?_
  exact fun s hs => ⟨insideSeven ((hf s hs).2.seven hm (hf s hs).1),by simp⟩

variable {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}
    {a b c : ℝ}
theorem step {n : ℕ} (hn : Bill n b) (hm : Wang2.Tail.Measure P x w 0.195)
    (h : ∀ s ∈ Fs, Hit P x w f s)
    (hr : (∑ s ∈ Fs with ¬ s.card = n, f s) ≤ c) :
    (∑ s ∈ Fs, f s) ≤ b + c := by
  rw [← sum_filter_add_sum_filter_not _ (fun s => s.card = n)]
  exact add_le_add (hn hm fun s hs => ⟨(mem_filter.mp hs).2,h s (mem_filter.mp hs).1⟩) hr

theorem settle (hs : a+(b+(c+(0.000791))) ≤ 0.0548)
    (h₃ : Bill 3 a) (h₅ : Bill 5 b) (h₇ : Bill 7 c)
    (hm : Wang2.Tail.Measure P x w 0.195) (h : ∀ s ∈ Fs, Hit P x w f s) :
    (∑ s ∈ Fs, f s) ≤ 0.0548 := by
  rw [← zero_add (a+_)] at hs
  refine le_trans (step bill_one hm h (step h₃ hm ?_ (step h₅ hm ?_ (step h₇ hm ?_ ?_)))) hs
  · exact fun s h' => h s (mem_filter.mp h').1
  · exact fun s h' => h s (mem_filter.mp (mem_filter.mp h').1).1
  · simp only [mem_filter];exact fun s h' => h s h'.1.1.1
  refine le_trans (SW613.Star.Long.Scaled.select_sum hm ?_ ?_) ?_
  · simp only [mem_filter];exact fun s h' => h s h'.1.1.1.1
  · simp only [mem_filter]
    rintro s ⟨⟨⟨⟨hf,h1⟩,h3⟩,h5⟩,h7⟩
    have ho := Nat.odd_iff.mp (h s hf).odd
    omega
  simpa only [Nat.cast_zero,zero_div,zero_add] using
    SW613.Star.Long.Scaled.sum_from_check hm SW613.Star.Long.Scaled.checked

theorem sieve (hs : a+(b+(c+(0.000791))) ≤ 0.0548)
    (h₃ : Bill 3 a) (h₅ : Bill 5 b) (h₇ : Bill 7 c) : GThree.Sieve := by
  refine GThree.build scaledTest ⟨can_pack,fun η hη hη' => ?_⟩
  filter_upwards [EXBrick.Motion.measure_star, hit hη hη'] with k hm hb L hL
  have hv : 0 < rosserDensityProduct (ps η L) := by
    refine prod_pos fun p h => sub_pos.mpr ?_
    have h2 : (2:ℝ) < p := by exact_mod_cast (band_gt h).2
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h := settle hs h₃ h₅ h₇ (hm L hL η) (hb L hL)
  rw [← sum_div, ← sum_div, ← sum_mul, div_le_iff₀ (by norm_num : (0:ℝ) < 1.00321),
    div_le_iff₀ hv,mul_comm _ (rosserDensityProduct _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by norm_num) hv.le)

end EXBrick.Motion.Lane
end

end

section

/-
Exact cone certificates built with the projective simplex and row
formats from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch at 3cb47ec6d.
Costs are rounded up in units of 10^(-18).
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Lane

private def proofThree_000 : Certificate :=
 (.divide (openCut 3 0x23305f370)
(.discardCell 0 0x2010001)
(.divide (openCut 3 0x46560f4df8)
(.divide (openCut 3 0x23103bec3)
(.divide (openCut 3 0x441205f370)
(.divide (openCut 3 0x232051798)
(.discardCell 1 0x100400040008100010c00047600040002180008e800080004120002000411000100010c00147400040002190001)
(.divide (openCut 3 0x46370f4bd8)
(.divide (openCut 3 0x13051688)
(.discardCell 2 0x10200041000045600020008100008800042b000100020800044000115800080010400022a00010002108000800100400040004120002000c100020800042b0001)
(.region 0x2030407010006
(0x11b22d1b33d1b96081e25cfbf5e23645a3689a370a103c5198614cd45a1d483a9483aa07399028bb08d9168d99e8d99ec0c2b1361b835179751797526d081cd124566023663036630366310356099c0067d1e63d6ae3d6ae2071efbf4e21a8bcba8bcba8bcbc0c00085ca8102114008,0xf0ce9962370d,0x311110111330111013199111101119,0x2141f200011b0c4828368025489800024450115228f0c0c023818000970805)
⟨0x81040c3,0x2db9520e7258d3708912408,0x1eaa32d11034a10a0a0000284⟩))
(.region 0x20306010005
(0x35179751797526cd81cd03273fc46c7486cfcc6ec9a07de32d0f09f4bd7f4bd7f4bd781aafc53dc27d1e57d6afbd6afa071f0ff1bc3517975179752d3081ed2274ff27d37e3d37e3d37e206f4216638081114006,0x3cc9736b,0xd5457,0x3512104406a1210c8422480b8240023201890462231002)
⟨0x50c30c3,0x32549862409609,0x8d07003030c4⟩)))
(.divide (openCut 3 0x423891820)
(.divide (openCut 3 0x110182b8)
(.region 0x20304060a05
(0x130570687e176ffc2d19437a9c982b832c7ebe6e2152afc71a8982b834fa9bb7fd0c05269010a60ae0d0fc2f9b8860d710b07a5f36ed3ea6f9b842999fd8c312f9b76ce377cdc217b74cef50081093006,0x3ccab357,0x41856,0x8905588890ca848704022227223408044820802)
⟨0x50c30c3,0x323126622c900a,0x9096d2083102⟩)
(.region 0x20304060a0006
(0x23056e343f25dc030b462bf17023056e34fad5dc02860290ba6788c15b8cb2117cdc42a55e48584460adc687ecbe6e21835b43ebc4622526706eb89190c175a51e44635d9635d9b89188611ca6894630f33b0f33df37042a88110b60462a2062a20be6e21874c05b7e0c10d4008,0xf0aec85d3307,0x806124c,0x4644b424216090801110a5800011494c84440898522214008844490858200001290c05)
⟨0x81040c3,0x29b851cd639103308912009,0x3d4221a2b0610e940814202⟩))
(.divide (openCut 3 0x42388febc)
(.divide (openCut 3 0x110182b8)
(.region 0x20304050b0006
(0x230570311285dbff07f20c406b230570305705e7b7079010bf14230570305705f37107f86b958c230570343f25dbff0b46719c2a23057032c805f3710a959fd1e945f36e639c2be6e107210fa2c88c0a06c0a077cdc1072b6dcd3f45f36e69f56be6e10a669f919c0400d4008,0xf8c619952f62,0x0,0xc8c241320022215300000016002148492008a48452322212008a444908582001110a0c05)
⟨0x60c40c3,0x21a57d0b3208b1240d,0x2d6c84e1000542144⟩)
(.region 0x2030405070b0007
(0x860adc3112a2ee0183f8f4f024843056e182b7179efc1e3f3251142182b70d0fd0bb806168c995db610c15b860adc5f37107f7dfca220860adc32c862f9b8854acd5d1b0430b4c185a617411c215381cae043112719c1d971242182eb2737f10c6bb0635d85c4910c2397779d4861e6830f342f9b88551138fa2192b51295a8987fc44303eda6b3c0c20d500a,0x3e0c40aea640d18957,0x20144928806124c,0x190858251252320525108c89440000002c10d0881a40086202888c890199000046228000110860046243064480c00988080001310c09)
⟨0xc1050c4,0x8c9733695611590512491415244196111090011,0x5c84c50569240186780d7003c505010a08206⟩))
(.divide (openCut 3 0x110182b8)
(.region 0x203050b0005
(0x4c15c188955dbff07f22eacdd4c15c182b85e7b9079022997b4c15c182b85dbff072721922097cdbb1ce3be6e107213172bc4c0a0981415f371072b90c6e397cdbaf9b7be6e104c3ca230e040093006,0x38dad1db,0x0,0x236120920000442d23222120088444888501001110a0c02)
⟨0x40c30c3,0x15085a44980a,0x1c4cb302084⟩)
(.region 0x203050004
(0x4c15b988965dc0307f20c4ca04c15b982b75e7c1078fde6e8f4c15b982b75dc030726ba2357985a6b0b4dba089085513ba34040093004,0xedb7,0x0,0x224282f010d128a0a040234080008d0801)
⟨0x20820c2,0x111286,0x2c41⟩)))))
(.divide (openCut 3 0x423891820)
(.region 0x20304080105
(0x89dc5d419b571232021db96f5b897e954777d7cdc1fb8d4c9017cd4e4e29b4a29b49eff900fcf2cc92be3b4a23b4a1e56f221bfe44d6bca244cbe6e2007b7416ceccc1a23b4a23b4a1e9aa38a1ae081094006,0x3ccab5cd,0x41956,0x8842563208840691148500c002208844863111090822031002)
⟨0x50c30c3,0x32749862409409,0x8d17023030c4⟩)
(.divide (openCut 3 0x42388febc)
(.region 0x2030405090106
(0x8a41ed3b42557bf204e9f310db673f7f01cf501cf4fdbae5d993624641537435f3707c27cb2cd81985a5c7694476943b85eb102c144ee2ca0cdcb8922021d98133b66a72114db114db0f7fc3f1896512fd328eef2f9b87ee36e416a99925847694476943cadefd8a4c082094008,0xf00faacc3355,0x4195641477,0x1c194888192000088462481406008a444958c8912a09030c03)
⟨0x91040c3,0xc769192a0864d4e4289213008,0x11151074c01824a601851a04105⟩)
(.divide (openCut 3 0x42388e170)
(.divide (openCut 3 0x110153d8)
(.region 0x203040607080b0108
(0x454f609c4049d39a05924b4bda22a7b04d5d44f5fb02c718e97f1153d826aea2811481a2d729b999fbd1baf593af5940a0d700a0188d2b55235d77001e7559fc016660adf1940119400eb8d280ac711483d276852af80813a77066e59cfde40740407403f6eacda2b9448c84a6e84be6e1f09f9caaef2207885f3705f370ee17db2e5b6234ad548d75f3707a3644f628997cdbc7694476943ab6bfdaad808209400c,0xe00dc003c6aab300c300f155,0x4195641477,0x4a4846a8000908942129210a8266434070200000058000011cac000011142000021248cc4640c440000948600002290a2581406008c464009c9091109030c0b)
⟨0xd105104,0x26af21988d3c8d870b1950a2454e4261219b0848228010,0xc7a5935130b6037320877564060407450004251301030605⟩)
(.region 0x203060704
(0x4a9eba6aeb4f5ff02c6e316ec4a9eba71044e9cd02c8f048204a9eba6aeb502310345a16a96956e3ccfbd9d3990368d12538040093004,0xedb7,0x0,0x1110902f8321202008440489848100001190c01)
⟨0x20820c2,0x111286,0x2c41⟩))
(.divide (openCut 3 0x42388c618)
(.divide (openCut 3 0x110153d8)
(.region 0x203040708090107
(0x1153d826aea26aea80ba2007e608a9ec1388013a7440b24ea56e8cfee21d5ba1d5ba2055ba972b222a7b04d5d44f5fd02c72dc7142234ad548d75a55078ee979b9348857696954169543b3ddca503d45224c9d8bc9d8bdfc3fe45fc267ef40ebd70ebd7102833ae77c2234ad548d75dc0279d57041369982b746501c6501bae3465b16008209400a,0x3c00e1479a9840ce9d,0x4195641477,0x10c80e0004240744008c85420000002c1988881a40022206640118908c45412062c00009086a4814064c4640400988c92209030c09)
⟨0xa1050c4,0x7426285975133b3316291211121094010,0x273d66455c0062572432003051a00185⟩)
(.region 0x20407080105
(0x12a7ae9c40d3a7440b2414e00c953d74d5d69ec02058defe8d8dfdc2f56eeeaddd02adb46511a54f5d3575a6aeb80b9fb25c192adc699f7d3a7440da3304139c11b2e5529caa520718992af2081093006,0x3cc97acd,0xc5457,0x23222156644140690044233844300f08848180001210c02)
⟨0x50c30c3,0x323126622c900a,0x9086d1043101⟩))
(.region 0x206080104
(0x88d2b55235d69549e3ba80b3eb4522509d8b89d8b9fc407f6134cc831a1dfee1dfedd9eecd67d488d2b55235d5235ddd5f92c64e081094004,0xedb7,0x41956,0x11a0903fa38140646c48048d888091a09030c01)
⟨0x20820c2,0x111286,0x2c41⟩))))))
(.divide (openCut 3 0x463207a6fc)
(.divide (openCut 3 0x46370f4bd8)
(.divide (openCut 3 0x13051688)
(.divide (openCut 3 0x23103bec3)
(.divide (openCut 3 0x441205f370)
(.discardCell 2 0x1010004100004560006000a0000086000823000500010c001044000a000201000100020480008001044000400043200020004210001)
(.divide (openCut 3 0x423891820)
(.divide (openCut 3 0x110182b8)
(.region 0x20408090d05
(0x982b83671abb7fe1af9053c004c15c1a7d45dbff0c05165fb7a60ae0d3ea2f9b8866d1fa822260ae0d0fbef9b84306b46a90d2f9b76ce357cdc217b72d7294081093005,0x1ecd567,0x41856,0x232059002120562342204008846710848100119020c02)
⟨0x30830c3,0x842489609,0x1458443⟩)
(.region 0x203040708090d07
(0x10c15b869f585dc030c0511448ac43056e1b38d17700c35f0f17eec10c15b869f585f3710cda157bf70860adc343f52f9b84306b26cec74319dc997c1d6cc950ca8ed8c35843112819c1c17123c305d247a4c4319dc98f0d5712390c235f675754f49b8881c173bb9c3b00488a5053d26e206271dc1310d96cdbffe218a002c60f9be6e0430e8a2f10c0c211500a,0x3c00e3340bd86964c3,0x805024a85a44930806124c,0x24109600020c44b200000130a4000844048400651191a000008c2448c211010600098442252208c986e1104000002611007)
⟨0xa1050c4,0x7c16a76134b24183943141b4116090010,0x13a2bc32d08ac6cb50810618b0b0010286⟩))
(.region 0x203060804
(0x4633b865f0cb664e19520e4d9346224c67078b8926182e900c544633b863c34b89261846c41b5ad2ac952c60a2100e1823d53a100c1094004,0xedb7,0x2169124c,0x1120903f6322203048240c8d860221911020c01)
⟨0x20820c2,0x111286,0x2c41⟩)))
(.divide (openCut 3 0x463105f370)
(.discardCell 5 0x402000200180800306000c43000500010c800080028000021a0003)
(.divide (openCut 3 0x423891820)
(.divide (openCut 3 0x110182b8)
(.region 0x20305080105
(0x4c15c23c0a4a7db0fcb6a7d214c15c23c0a4cb051161399eeb982b848ff791fef0fd13ceca14c15c250c64a18d11725cf1f14b891a4d9f4ee2f0cfbb890c24b891a625b4c4b70d0ba00ba0040093006,0x3caf25cd,0x0,0x3a488d045008e0b911a08024448046850802)
⟨0x50c30c3,0x3251065a24920c,0x8ca712084103⟩)
(.region 0x2030507080106
(0x10c15b88f02c4a7df0fcb4590880860adc48ffa247fd87e88c3a35443056e23c0b132c1c4583f148302182b71286389431e22e43f24d64319dca31d3d1fc05112c7410204319dca38aa31c55188973cde5614f49b8b14ee5f223449ec900bb4a7a4dc5be4d2df26a25193e149c081115008,0xf0ccaa0f3355,0x85456,0x104215900000128a4a4112020900094422e43120204883112000002511003)
⟨0x70c40c3,0xa621464d4e428911340b,0x35b1390b9580c5344105⟩))
(.divide (openCut 3 0x42388febc)
(.divide (openCut 3 0x110182b8)
(.region 0x2030406090106
(0xb05711e05478150d9474a974b05711e054a7dd0fcb81d726b057123fe48ff90fd154c16eaaf7f3381d20f705f71f6fedb026f1ec5c7b170d3ba61ffcaaf7f3ddfcf77f06056615c4ae24926cf4ee2d0cfbfb4f87ae249312d4c4b50d0be2dbb1040052008,0xe01c63da17ad,0x0,0x21207000011b1000001612a3411a010a08700920a951204025448048850805)
⟨0x81040c3,0x29b9360e6414d4249012809,0x3d56459004a681051808104⟩)
(.region 0x2040506080106
(0x10c15b88f02c4a7e10fcb5cea760860adc48ffb247fdc3f44c1249610c15b88f02c478170d9439d83904319dc231d411fc1444b211413010c67708e2ac47157112e8a5a08192b0d2d202369e07442d1064c2910c50a88d2b44695b0f3d1f4cc032561a5a5c31d2e18c42d1fb02f80c2115008,0xe0d807b61d6b,0x40920928807524e,0x210806800090c2910004621360c8214042aa3b0b030700114482e310b03046c210b000002511005)
⟨0x81040c3,0x29c9360e7218936c8d12009,0x3d5661a024404a8b0410105⟩))
(.divide (openCut 3 0x42388e170)
(.divide (openCut 3 0x110153d8)
(.region 0x203070a0b0106
(0x4a9ec271004e9cf02c92584494a9ec272f3ce5e78164a32f5712a7b09aba94089c0d166679e4953d84d5d4a518a09a161f7084a9ec27fa64ff4d04debb4bc9254a2d3a73a74e781419bf45c37d073d5037e83ac0b80ec7d7e9467f519fea33fe01925e3c10081093008,0xf8c4321ba74d,0xe5457,0x2321104e63208480718008a21160c441103282512080899110440c651208080025118988822061005)
⟨0x81040c3,0x29b92a0e7258c3688d12408,0x3c5665a814a04a8b0410283⟩)
(.region 0x20304070a0b0107
(0x2a9ebce5eb397ac0b2443397354f5e71039d39e0591e04d2caa7af3575d022f03458cb5be553d79abae946382683272ed2a9ebcff4f3fd3c1379bc9b2158fae5ad796b5e0bd7b5c5b8aadc733efce9cf0368b6f1e0557c099c0a907a82fbb52079ac09c47b151ec5434ef85a30955f027bbe9eefa0c0b61ecbc08105200a,0x3e0c60073786562233,0x85456,0x12a34368000113413254149000002c00004ca401191a48022410d01991a1b3654103009912931c05263408000990809)
⟨0xb1050c4,0x8c0735623598514342296213193111093017,0x569acc4c55606338001972532400800c14305⟩))
(.divide (openCut 3 0x110153d8)
(.region 0x2030b0104
(0xaa7b1387fce9d302c93a73fcaa7b1397a4e5e902c95b80edaa7b13926ce49b02adc6a045aa5153a74ce9d3028316cd5b040052004,0xedb7,0x0,0x42403f91204806c310900cc622108988822031001)
⟨0x20820c2,0x111286,0x2c41⟩)
(.region 0x203070b0105
(0x12a7ae9c4093a74c0b2414597d2a7ae9cbd7397ae05924be1154a9eba724f4e49f02ada64c0a4ab71667dfce9d281b458ee6692c7d896b592d6b417b07db7fc95b3b4c70e98e1e071869999e081093006,0x38d87b5b,0x85456,0x46890d4c88606b01111a8f14051e2408000910802)
⟨0x50c30c3,0x3254b862409609,0x9106c13030c4⟩)))))))
(.region 0x203050104
(0x4d9169b44c370a303c5193ee8cd9169b64eb6c9d81e2b06ab093645a6d68cdad1c0e72cf5329d17dea3c77478ee071ec60f46081093004,0xedb7,0xd5457,0x42403f0010c442c270c0244662309800002331001)
⟨0x20820c2,0x111286,0x2c41⟩))
(.divide (openCut 3 0x42389450c)
(.divide (openCut 3 0x1101a5e0)
(.region 0x20305010005
(0x4d2f01a5e055b1715193302de4d2f01a5e056ab915ba3a7f839a5e04536b8a6d7185a0112f54d2f022d9e45b3d1924344d904cf0799e0f5999f136de8a0584cf07a356f46adf178e80a994040093006,0x3cad7372,0x0,0x3ca42321430023422c8464288c888080119110c02)
⟨0x40c30c3,0x1506922c920c,0x1c213000103⟩)
(.region 0x203050d010006
(0x234bbe34bbe55b1f1518ff45c308d2ef914db914dbc6167a314e2234bbe34bbe56abf15b9f132e408d2ef916cf916cfc6490064800b28a1728a1728a171ae386318048d9c60d9c61462c465ce2d202c23671843fe443fe51bbddef36108ef740ef740ef74475cd2d90000c20d4008,0xf0c836075bad,0x4092092a924824d,0x4664248160b1800012960000000a90502c14b00252324902c1400948080001290c05)
⟨0x81040c3,0x2da9520d72d8e3648c12c08,0x1eac32918044a00a8c0010284⟩))
(.divide (openCut 3 0x423892f90)
(.divide (openCut 3 0x1101a5e0)
(.region 0x20304060b010007
(0x11a5e021ef7a1ef7c58a720274e46978069780a603e26adca63b0234bc034bc055b19151947b4d311a5e0229b6229b68c2d0d7faa88c4499257592575c4b51ea74ca46224c67078be6e21b8b1076a08c6baec6baf7cdc10dd1db62be119e1019e102cccc89b71aeb2b88cf0811ab711ab745e3ad6f4c4d2b5112b5123b4a21d685fac3e0810d400a,0x3c0ce0c60dc199898d,0x85456,0x90c8234220710000000b02522608a60d08819445632141a989485030025432cc4a42894898200129190c07)
⟨0xc1050c4,0x8487216966124b2414390311290213121096015,0xb90d111ad200067ac94810a14e831c14286⟩)
(.region 0x20304010005
(0x234bbe34bbe530271356b47213234bbe43df243df31629b17376234bbe34bbe55b21151913f79546977c8a6de8a6df185a02b184b25f1f25f1f25f1f1853df838023b5383b5383b5391ae3a4b6000400d4006,0x3cc8d5eb,0x0,0x238160b30000002c00442224702c1400908080001210c02)
⟨0x40c30c3,0x1506922c920c,0x1c2c3403100⟩))
(.divide (openCut 3 0x423891820)
(.divide (openCut 3 0x1101a5e0)
(.region 0x203040607080c010009
(0x21a5e01099fc84cff13befdd4498434bc01a5e01404fc4578a4c2a410d2f0087be043df11629e244ab8434bc01a5e014c0844d5be9b1f4218cee11c5548e2ab112e71c179c4319dc18f0e17123c308d7d100d10c6bb0635d85c48f0c2384df27043112824aea1257544b52d8c75210c44a0670705f3710dc5aec05d0431aec18d7617cdc43747f892c910c3af89307c4983f128c930cf30430ebe19e8617cdc4365b17a2408627ffb183fef9b810c3a289865218a87ec543fbe6e0430e93b18b810211500e,0x3c00ce00c700c3806c060c037a921491,0x821110111820111011121001411114,0x9cca920000004c3101398c40908131884090400000002c00009448a900008c444840021508a600008c4444800000462212298d4501833088c0811939950300a22b91434065409c424030009588a6813884846226040004a245100f)
⟨0x12146104,0x1c6a64f181954c94184c4d1224054e20345cc1124c48141c486100ce421b0458013,0x22ef56228ce43172a4e020873a0da20103ad802014ba140a073315080040301850160201c1006⟩)
(.region 0x20304010005
(0x234bbe34bbe50147115dfbdfdb234bbe426824268313bee928ab234bbe34bbe530291356c9ac9246977c87be687be71629cbae39b2303f2303f2303f15889e0b8023aca03aca03aca11853fe08000400d4006,0x3cc8d5eb,0x0,0x238160b30000002c00442224702c1400908080001210c02)
⟨0x40c30c3,0x1506922c920c,0x1c2c3403100⟩))
(.divide (openCut 3 0x42388febc)
(.divide (openCut 3 0x1101a5e0)
(.region 0x203040709010007
(0x21a5e010346c81a37111752729b8434bc01a5e01339dc3ca9a4e68010d2f0084d004268113bf18679d8434bc01a5e01405044578fc272c10c9a386559c55eff0bb73247e4443268e2227311139c3dbb2f2c3410c9e7864f3c55eff0bb756a84e10c676e63c375c4924308d87a9608633b747156e38ab7112e825ec910c6bae635d75c4924308e1e16240c211500a,0x3c0ce0c70d82da4949,0x40920928806124c,0x94c69204a621024400000002c00000110899298d030194c251090300190464661288484822302000482341006)
⟨0xa1050c4,0x7c66385944a1414320293212124097011,0x135daa22cd1410cd4d024a6c1851c10286⟩)
(.region 0x20304010005
(0x234bbe34bbe4ce7f0f2a3fda21234bbe40d1e40d1f11173fe8cd234bbe34bbe50149115e11b8d646977c84d0684d0713bf03bbe9b1fd771fd771fd771281c1c98023a3403a3403a3411588bc90000400d4006,0x3cc8d5eb,0x0,0x238160b30000002c00442224702c1400908080001210c02)
⟨0x40c30c3,0x1506922c920c,0x1c2c3403100⟩))
(.divide (openCut 3 0x42388e170)
(.divide (openCut 3 0x1101a5e0)
(.region 0x20304080a010007
(0x21a5e00fbf3c7df9f0dfa9033198434bc01a5e0124f7c32214153a810d2f0081a3840d1d11176d69638434bc01a5e01339e43ca9ff2aac10cd4d0672e84e9cf0acc2243444866a68411a1208d0c34a0c3c20c10cd91066c884e9cf0acc453c4e10c9a366559b55f0242edce0d84c864d1b444e7e2273f0f6ede741410c9e7664f3b55f0242edd725a240c211500a,0x3c0ce0c70d82da4949,0x40920928806124c,0x94c69204a621024400000002c00000110899298d030194c251090300190464661288484822302000482341006)
⟨0xa1050c4,0x7c66385944a1414320293212124097011,0x135daa22cd1410cd4d024a6c1851c10286⟩)
(.region 0x20304010005
(0x234bbe34bbe493e70c882bd46f234bbe3efd23efd30dfa803281234bbe34bbe4ce810f2a566b0346977c81a3e81a3f11175adf7fb1c2df1c2df1c2df0f03aff38023991839918399191281e04e000400d4006,0x3cc8d5eb,0x0,0x238160b30000002c00442224702c1400908080001210c02)
⟨0x40c30c3,0x1506922c920c,0x1c2c3403100⟩))
(.divide (openCut 3 0x42388c618)
(.divide (openCut 3 0x1101a5e0)
(.region 0x20304090b010007
(0x21a5e00f51dc7a8ef0b0648d8568434bc01a5e01174bc27e97d31e010d2f007dfa03efd10dfaaba1968434bc01a5e0124f8432219f2fa410d0b8068e4047c6f097757698608685c03e1c71f0e3c2b15815ca010d0fc0687e047c6f097779151e10cd4ce672e74e9d242b30b1e945866a67411a2e08d170d2846129d10cd90e66c874e9d242b313dcd9c0c211500a,0x3c0ce0c70d82da4949,0x40920928806124c,0x94c69204a621024400000002c00000110899298d030194c251090300190464661288484822302000482341006)
⟨0xb1050c4,0x845727698536491410324297211123096010,0xad114909a200bb64641034c702861c10286⟩)
(.region 0x20304010005
(0x234bbe34bbe45d3709fa3fb1dd234bbe3d47a3d47b0b063b49ac234bbe34bbe493e90c88434b4246977c7dfa67dfa70dfa9ba0e7b18c2f18c2f18c2f0bc138e780238d6038d6038d610f03ce78000400d4006,0x3cc8d5eb,0x0,0x238160b30000002c00442224702c1400908080001210c02)
⟨0x40c30c3,0x1506922c920c,0x1c2c3403100⟩))
(.divide (openCut 3 0x1101a5e0)
(.region 0x203090b010006
(0x11a5e01a80021ab784295fb4820234bc03d4783d4790b0664bbaf88d2f00f0adcf0ade12291c943808d2f00d2f01174c427e9deb64c11a5e01a5e021ef7843c8dfdfd08d0b7ed1c7f1f1c90977663bc96342dfbe1c8fe1c8e158aefcf3c2343efb43efc7c72425de1f9db40c2114008,0xf857a68d6219,0x40920928806124c,0x3218d3832188409a00000221264a631090d25118848300190464e51188484822302000482341005)
⟨0x81040c3,0x29f77189521093248d1200b,0x3c32219aa42081852a10284⟩)
(.region 0x203090b010006
(0x9a5df3d47b7a8f70b06572ceea6977cd2efa2e9c84fd2c0964134bbe69ffd0d5fc214c20e22c9a5df3c2be7857e1229e648d04d2ef9a5df43dff08796319f92704e0e09c1c13885e0abb60013653e6d2fcda5fc0e3db41899d19fda33fb467f606f3ff7daa081093008,0xf8c4322b974d,0x85456,0x63714066611405813180000851600085100a8000008849001144822280b0240025100800002511005)
⟨0x91040c3,0xc6a5d839cc62d494309012c09,0x11519278c54010810e821a0c185⟩)))))))))
(.divide (openCut 3 0x42389450c)
(.divide (openCut 3 0x110153d8)
(.region 0x2030c090105
(0x8a9ec15260d5260e15a480aaf5454f6093f2cbe6e213f31efe4a454f60abe00abe021903f24e16454f6099520be6e217c2021ad8cd466e3b4a23b4a1f5845480eecd9c623b4a23b4a1fd16e9cafc081094006,0x3cc8d5eb,0x85456,0x222140730000002c2281406c846409908c8491a09030c02)
⟨0x50c30c3,0x32549862409609,0x8d07003030c4⟩)
(.divide (openCut 3 0x110182b8)
(.region 0x203040d0a0106
(0x982b84bce3979c713f3adacd2a60ae0e195af9b8881e11a9f99305709a4c1349845796ae0f6a982b83b150be6e2258f6729224a9ebaa4c3549870ad2044bdb254f5d27e72f9b884fcae286f254f5d57c0eaf81c3206ef21e0953d74ca96be6e217c196236e081093008,0xf00fcc3355aa,0x85456,0x1c000000999112083011113951a0b2a3428000910803)
⟨0x70c40c3,0xa6a14739504309313409,0x35890ac801d0003420c5⟩)
(.divide (openCut 3 0x1101a5e0)
(.region 0x20305060e0b010008
(0x234bc0468e8468e91a83d7de9088d2f00d2f015aadc56e897f5744697808b6768b67719241a7d1f08d2f00d2f01618445b41b883e023056e4bce64bce713f385f66c88c15b8e19717cdc440f04f8530460adc9a4c69a4c715e5824c1e08c15b8ec5597cdc44b1e7ef0d4233c2033c2059997136e2229dd119e102356da356dc5e3a71b3188c96a6c96a77cdc110bb99793048cc1a0cc1a17cdc44e8df6cd780c20d400c,0xf000f00ce60c931053aa450b,0x40920928806124c,0xe00000121a023622090800004a54094898220800000128000027230cac441051988c8503439210a0300462328e4842894898200001310c0a)
⟨0x11145104,0x32a972ab0c4cda425112808b889a32c134992064e2a6151998860220010,0x20ee5521c460f330805a8c1580000c044ba0000073395886030281c4e13010100e05⟩)
(.region 0x2060e010005
(0x134bbe6977d5aaf456e772c36c9a5df34bbeb0c322da06f13a09a5df45b3d8b67b1923e7c1a0cd2efa3475c68eb8d41def17713671a6ce35462a465cedd0c193671a87fc30ff86377be5c81c081093006,0x3cad7372,0x85456,0x3ca38221430044222c68442800908080001210c02)
⟨0x50c30c3,0x3231265a30900a,0x9096d0003103⟩))))
(.divide (openCut 3 0x423892f90)
(.divide (openCut 3 0x110153d8)
(.region 0x203040a0105
(0x8a9ec14d01d4d01e123cf411b9454f608e93cbe6e21007ad07f2454f60a9308a930a15a4a90a5e454f6093f30be6e213f34d0408ccf07e3b4a23b4a1edde63eeea446cd0be6e0be6e1f584af2c36081094006,0x3cc8d5eb,0x85456,0x222140730000002c2281406c846409908c8491a09030c02)
⟨0x50c30c3,0x32549862409609,0x8d07003030c4⟩)
(.divide (openCut 3 0x110182b8)
(.region 0x20304050b0106
(0x982b84a76794ecf11fc74e3cca60ae0d6d7af9b886cbb0c7f5930570979c92f3944fcf13e41a982b838658be6e220788471a04a9eba9a055340b091e3f59bf254f5d1d292f9b88401d3258a254f5d5261ea4c3c2b4861ee00953d749f9ebe6e213f2e6a736081093008,0xf00fcc3355aa,0x85456,0x1c000000999112083011113951a0b2a3428000910803)
⟨0x70c40c3,0xa6a14739504309313409,0x35890ac801d0003420c5⟩)
(.region 0x20405060b010007
(0x460adc94ed494ed623f89d6c5b460adc6b6c8be6e21b2eadb4ec460adc70cbcbe6e22078658be68c15b92f39d2f39e27e73a851f8c44a12574d2574e25a93c70614622506706cbe6e21b8b1a785e46784467844b332226dcdebe88464b5464b54be6e221777846948cf0891ab651ab662f1da3000cd2b50d2b50e3b4a21d68030fbe08109400a,0x3c0cc0ce0ed959880d,0x85456,0x94c8232240704000000b08322406849188821c66242141a128c8503004624288c64288c890180001310c07)
⟨0xc1050c4,0x8477256986144b3414390311225196111090012,0xbb0d088ad280867ac94810a14f140a18203⟩)))
(.divide (openCut 3 0x423891820)
(.divide (openCut 3 0x110153d8)
(.region 0x20304070b0106
(0x8a9ec14725d4725e0e7c7f88a3454f608e940b891e0cbd6fa566454f60a6810a6812123d1cd4d7454f608e940be6e21007dc6f708a9ec1174bd7cdc20dd7a06edc446f6cb891cb891deff892dc54ccf0823b4a23b4a1eddebf89388881157cdc17cdc1e9aa0a9180081094008,0xf8c4324d1ba7,0x85456,0xc84480e523214071800000160008885240044428c2381406ca4840b1488851130a060c05)
⟨0x70c40c3,0xa69de635494309012c09,0x358d16c9a047403430c5⟩)
(.divide (openCut 3 0x110182b8)
(.region 0x203040507080c0108
(0x4c15c253b44a76911fc8c704e9305706b6c17cdc4365e06be58982b84a18b94317117245539493057069f4d7cdc433687b57184a9eba8e4d51c9b073e0695dc92a7ae8e94d7123c197a1f9a64953d75340ba6817091e53bb3e12a7ae8e94d7cdc4200ef7fab8953d745d35be6e106eba1adea65c491312ce6259c342f3127d44b8921e26c5c48f0aa3b77e7a25f372d9c52f9b842f6e91262408209300c,0xf000f80c6c3030704b519aa4,0x8545641856,0xe000008da086890d080002552000000980044862200013a30011218533654102e64882030119231d1a0a3a342800099080a)
⟨0x11145104,0x30a9629a8d5062445116808b4c5830b105092084e26610199086422a015,0x1076aa8cc4307a3840004632c800064ba04e0000381cac41028184e16020100a07⟩)
(.region 0x205070c0105
(0x260add29dae53b5c47f1990a6f3056e9431b2863622e40fe83b4c15b9adb35f3710d9776f9e6260adcd3eaaf9b8866cfa80d2a62255257464ae8c4b536731cc9889533832be6e21b8b6780f6081093006,0x3cad7372,0x85456,0x3cc88d04301111b0f120a1e2428000910802)
⟨0x50c30c3,0x3231365230900a,0x909690003103⟩)))
(.divide (openCut 3 0x42388febc)
(.divide (openCut 3 0x110153d8)
(.region 0x20304080105
(0x4a9ec253b455eff04eb921579953d850333a06670530246e324a9ec23a4f5c493065ec4a8d34a9ec28e4c51c99073e545dbe49a9faaf7f55efefdbab7a02048ded2e2495c492f7fc0807ec040093006,0x3cc8dad7,0x0,0x31884807300000002c9120480664118808c822108988822031002)
⟨0x50c30c3,0x323126622c900a,0x90a6d1043101⟩)
(.region 0x2030407080106
(0x4a9eba53b755eff04eb5f6e67254f5d40cda819b8297f6744e52a7ae8e9497124c197a52f35d2a7aea39374726e0e7c365e734abe0247fc55eff05ac75720f4abe027bbdcf77b8302cdee1a92e24a789a17124c2a8f68ea412e24a98963312c61a181e334e081093008,0xf0cc330faa55,0x85456,0x12190000000b0cac84083004523286c440a0d888480001290c03)
⟨0x91040c3,0xc6e9493a0d6414c4249213008,0x11559078c40844a640851a0c205⟩))
(.divide (openCut 3 0x110153d8)
(.region 0x20307080105
(0x12a7b094ecd57c0c13ae8a1568953d850334a066a0a60728bf94a9ec2579c54f5f04aa3d40b54a9ec27fa5cff4b826f53351d126a7cabe0557c0bf6ea14bb8928cffa33f9467f201928680b8081093006,0x3cc8dad7,0x85456,0x3120540d300000482c91a0480644110808c82310898c822031002)
⟨0x40c30c3,0x15069a28920c,0x1c2c3403101⟩)
(.region 0x20307080105
(0x4a9eba53b655f0304eb6fde614a9eba57a054f5b04a9f9329d953d750337a066f053001c055953d74ff4d9fe9b04de5a45474abe0a47f855f0305acb593a3957c14f7799eef30605e6bc6e040093006,0x3cad7c8d,0x0,0x3cc4622043004423286c440a0d888480001210c02)
⟨0x40c30c3,0x15069a28920c,0x1c252041103⟩)))))))))

theorem pieceThree_000 : Covers Three (encode start3) 34296433921031109 :=
  Dense.covers_of_tally (t:=proofThree_000) block3 (by decide +kernel)

end EXBrick.Motion.Charts
end

end

section

/-
Exact cone certificates built with the projective simplex and row
formats from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch at 3cb47ec6d.
Costs are rounded up in units of 10^(-18).
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Lane

theorem billFive : Covers Five (encode start5) 6534074338405196 := by
  have h := (Covers.split (r:=openCut 5 0x8cc0005f371)
 (Covers.split (r:=openCut 5 0x120001307a4c8)
 (Covers.split (r:=openCut 5 0x8c63205f370)
 (Covers.split (r:=openCut 5 0x8c64005f370)
 pieceFive_000
 pieceFive_001)
 (Covers.split (r:=openCut 5 0x110023305f370)
 pieceFive_002
 (Covers.split (r:=openCut 5 0x1194a550f4df8)
 (Covers.split (r:=openCut 5 0x8c41305f370)
 pieceFive_003
 (Covers.split (r:=⟨0x5bcf68,0x900000000000000000a00000000000000001000000000000000000a000000000000000017000000000000000000⟩)
 (Covers.split (r:=openCut 5 0x8823305f370)
 pieceFive_004
 pieceFive_005)
 pieceFive_006))
 (Covers.split (r:=openCut 5 0x1208641028600)
 (Covers.split (r:=openCut 5 0x8823305f370)
 pieceFive_007
 (Covers.split (r:=openCut 5 0x1290421028600)
 pieceFive_008
 pieceFive_009))
 pieceFive_010))))
 (Covers.split (r:=openCut 5 0x8c63305f370)
 pieceFive_011
 (Covers.split (r:=openCut 5 0x110463205f370)
 pieceFive_012
 (Covers.split (r:=openCut 5 0x110441305f370)
 pieceFive_013
 (Covers.split (r:=openCut 5 0x110023305f370)
 (Covers.split (r:=openCut 5 0x128ca360f4df8)
 pieceFive_014
 pieceFive_015)
 (Covers.split (r:=openCut 5 0x119482107a4c8)
 (Covers.split (r:=openCut 5 0x128c6560f4df8)
 (Covers.split (r:=openCut 5 0x150025916f2c0)
 pieceFive_016
 (Covers.split (r:=openCut 5 0x110464005f370)
 (Covers.split (r:=openCut 5 0x14880120f4df8)
 (Covers.split (r:=⟨0x5bcf68,0xd000000000000000009000000000000000000000000000000000007000000000000000027000000000000000000⟩)
 pieceFive_017
 pieceFive_018)
 pieceFive_019)
 (Covers.split (r:=openCut 5 0x14882310f4df8)
 pieceFive_020
 pieceFive_021)))
 (Covers.split (r:=openCut 5 0x9023407a4c8)
 (Covers.split (r:=openCut 5 0x110464005f370)
 pieceFive_022
 (Covers.split (r:=openCut 5 0x9025307a4c8)
 (Covers.split (r:=openCut 5 0x110441205f370)
 (Covers.split (r:=openCut 5 0x119065107a4c8)
 pieceFive_023
 (Covers.split (r:=openCut 5 0x119000005f370)
 pieceFive_024
 pieceFive_025))
 pieceFive_026)
 (Covers.split (r:=openCut 5 0x12a46310f4df8)
 (Covers.split (r:=openCut 5 0x8ca5107a4c8)
 (Covers.split (r:=openCut 5 0x12946350f4df8)
 (Covers.split (r:=openCut 5 0x4a5307a4c8)
 (Covers.split (r:=openCut 5 0x14882310f4df8)
 (Covers.split (r:=⟨0x5bcf68,0xd000000000000000010000000000000000000000000000000000009000000000000000017000000000000000000⟩)
 pieceFive_027
 pieceFive_028)
 pieceFive_029)
 pieceFive_030)
 pieceFive_031)
 pieceFive_032)
 pieceFive_033)))
 (Covers.split (r:=openCut 5 0x119000005f370)
 (Covers.split (r:=openCut 5 0x118801205f370)
 pieceFive_034
 pieceFive_035)
 (Covers.split (r:=openCut 5 0x1194a560f4df8)
 pieceFive_036
 pieceFive_037))))
 pieceFive_038))))))
 (Covers.split (r:=openCut 5 0x118d00009a211)
 (Covers.split (r:=openCut 5 0x110441305f370)
 pieceFive_039
 (Covers.split (r:=openCut 5 0x128ca360f4df8)
 pieceFive_040
 pieceFive_041))
 (Covers.split (r:=openCut 5 0x8c40003bec4)
 (Covers.split (r:=openCut 5 0x11958000f4df9)
 (Covers.split (r:=openCut 5 0x8c800051799)
 (Covers.split (r:=openCut 5 0x110480005f371)
 (Covers.split (r:=openCut 5 0x8c64005f370)
 (Covers.split (r:=openCut 5 0x8c63205f370)
 (Covers.split (r:=openCut 5 0x120001307a4c8)
 pieceFive_042
 (Covers.split (r:=openCut 5 0x8c63305f370)
 pieceFive_043
 (Covers.split (r:=openCut 5 0x110023305f370)
 (Covers.split (r:=openCut 5 0x119482107a4c8)
 pieceFive_044
 (Covers.split (r:=openCut 5 0x110441305f370)
 pieceFive_045
 (Covers.split (r:=openCut 5 0x128ca360f4df8)
 pieceFive_046
 (Covers.split (r:=openCut 5 0x9023407a4c8)
 (Covers.split (r:=openCut 5 0x1194a560f4df8)
 pieceFive_047
 pieceFive_048)
 pieceFive_049))))
 (Covers.split (r:=openCut 5 0x128c6560f4df8)
 pieceFive_050
 pieceFive_051))))
 (Covers.split (r:=openCut 5 0x110441305f370)
 pieceFive_052
 (Covers.split (r:=openCut 5 0x8c41305f370)
 (Covers.split (r:=openCut 5 0x128ca360f4df8)
 pieceFive_053
 (Covers.split (r:=openCut 5 0x120025107a4c8)
 pieceFive_054
 (Covers.split (r:=openCut 5 0x110023305f370)
 pieceFive_055
 (Covers.split (r:=⟨0x5bcf68,0x1000000000000000000300000000000000000300000000000000001000000000000000001e000000000000000000⟩)
 pieceFive_056
 pieceFive_057))))
 pieceFive_058)))
 (Covers.split (r:=openCut 5 0x190641028600)
 (Covers.split (r:=openCut 5 0x110441305f370)
 pieceFive_059
 pieceFive_060)
 (Covers.split (r:=openCut 5 0x1194a910f4df8)
 (Covers.split (r:=openCut 5 0xacab416f2c0)
 pieceFive_061
 pieceFive_062)
 pieceFive_063)))
 pieceFive_064)
 pieceFive_065)
 (Covers.split (r:=openCut 5 0x118dc000f4bd9)
 (Covers.split (r:=openCut 5 0x118c80007a6fd)
 (Covers.split (r:=openCut 5 0x110480005f371)
 (Covers.split (r:=openCut 5 0x4c00051689)
 (Covers.split (r:=openCut 5 0x110441305f370)
 (Covers.split (r:=openCut 5 0x9464107a4c8)
 pieceFive_066
 (Covers.split (r:=openCut 5 0x118801305f370)
 pieceFive_067
 pieceFive_068))
 (Covers.split (r:=openCut 5 0x128ca360f4df8)
 (Covers.split (r:=openCut 5 0x129d41616f2c0)
 pieceFive_069
 pieceFive_070)
 (Covers.split (r:=openCut 5 0x8c63205f370)
 pieceFive_071
 pieceFive_072)))
 pieceFive_073)
 pieceFive_074)
 pieceFive_075)
 pieceFive_076))
 pieceFive_077)))
  exact h

end EXBrick.Motion.Charts
end

end

section

/-
Exact cone certificates built with the projective simplex and row
formats from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch at 3cb47ec6d.
Costs are rounded up in units of 10^(-18).
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Lane

theorem billThree : Covers Three (encode start3) 34296433921031109 := by
  have h := pieceThree_000
  exact h

end EXBrick.Motion.Charts
end

end

section

/-
Exact cone certificates built with the projective simplex and row
formats from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch at 3cb47ec6d.
Costs are rounded up in units of 10^(-18).
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Lane

theorem billDeferred : Covers Extra (encode startF) 729041826139477 := by
  have h := pieceDeferred_000
  exact h

end EXBrick.Motion.Charts
end

end

section

/-
Exact cone certificates built with the projective simplex and row
formats from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch at 3cb47ec6d.
Costs are rounded up in units of 10^(-18).
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Lane

theorem billEarly : Covers Extra (encode startE) 1544683722052559 := by
  have h := pieceEarly_000
  exact h

end EXBrick.Motion.Charts
end

end

section

/-
Exact cone certificates built with the projective simplex and row
formats from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch at 3cb47ec6d.
Costs are rounded up in units of 10^(-18).
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Lane

theorem billSide : Covers Seven (encode startX) 1952633088723095 := by
  have h := pieceSide_000
  exact h

end EXBrick.Motion.Charts
end

end

section

/-
Exact cone certificates built with the projective simplex and row
formats from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch at 3cb47ec6d.
Costs are rounded up in units of 10^(-18).
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Lane

theorem billSeven : Covers Seven (encode startT) 8739231489645224 := by
  have h := (Covers.split (r:=openCut 7 0x11006b6c)
 pieceSeven_000
 (Covers.split (r:=openCut 7 0x110084d0)
 pieceSeven_001
 (Covers.split (r:=openCut 7 0x1100a7f8)
 pieceSeven_002
 pieceSeven_003)))
  exact h

end EXBrick.Motion.Charts
end

end


open EXBrick.Motion.Lane EXBrick.Motion.Charts

theorem GThree.complete : GThree.Sieve := by
  refine sieve ?_ (three_of_cover billThree)
    (five_of_cover billFive billEarly billDeferred)
    (seven_of_cover billSeven billSide)
  norm_num

theorem Conjectures.Goldbach.ChenG3SwitchedUpper6633800 : (letI := Classical.propDecidable
let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1
let Θ : ℕ → ℝ := fun N => (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (((Finset.Ico (2 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < (1 - ε) * (N : ℝ) ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤ ((6633800 / 1000000 : ℝ) * Real.log ((1 - τ) / τ) + η) * Θ N) :=
  GThree.finish GThree.complete
