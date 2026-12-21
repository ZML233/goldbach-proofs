import Conjectures.Goldbach.BuchstabD1aMultibandL4.Switch.Singleton
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Switch.Windows3
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Windows
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Tail
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Bills
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Ready
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Stop

/- SPDX-License-Identifier: Apache-2.0
The fixed positive sieve, short frequency and support lemmas are the
accepted L2c results. The sum, price and bill arguments are adapted from
Goldbach-Proofs contributors, L2c Switch.FinalBound, Switch.Bricks,
Switch.Bills, Switch.Stop, Switch.Ready and Switch.Price, in turn drawing
on PortWangRefinedExcludedSemiprimeUpper. Here the central price is a
parameter. The third rank uses smaller full-cover intervals.
-/
open Finset Filter WangSieve Dyadic2k.RI
open Wang2.Pack (Weight save Capped)
open private Wang2.Layer.tiny_seed_pair from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
open scoped Classical ENNReal
noncomputable section
namespace EXBrick.SW613.L4
open EXBrick.SW613.High EXBrick.SW613.Star

namespace Tile

def PerBrick (c : ℝ) (k L r : ℕ) : Prop :=
  ∀ b : Brick r, b.Valid70 (2^k) →
    ((b.candidates L).card:ℝ) ≤ (c + (if b.Central (2^k) L then 0 else 9-c)) *
      brPrice L * ((b.points L).card:ℝ) + Wang2.Pack.save (2^k) 30

end Tile

def centralReady (c : ℝ) : Prop :=
  ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ ν : ℝ, 0.0699 ≤ ν → ν ≤ 0.33334 →
    ∃ h l : Weight, Cert k L (h+l) (c - 0.0001) ∧
      Wang2.Pack.Unit L h ∧ BB.SW613.Pack.Expansion k J ν h ((1+(k:ℝ))^J) ∧
      Wang2.Pack.Unit L l ∧ Wang2.Pack.Small 1 l ∧ Wang2.Pack.Capped (2^k) 0.49501 l

def brickReady (c : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ r : ℕ, 3 ≤ r → r ≤ 11 → Tile.PerBrick c k L r

def FeeOK (v : ℝ) (k L : ℕ) (η : ℝ) (test : Multiset ℝ → Prop) : Prop :=
  (∑ F ∈ stops k L η test, Cut.lost (ps η L) (level L) F) * densityLimit z ≤
    rosserDensityProduct (ps η L) * v

def Feasible (v : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/10^10 → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, BB.Blocks.Site k L → ∀ ν : ℝ, 0.0699 ≤ ν → ν ≤ 0.33334 →
    ∃ test : Multiset ℝ → Prop, Sort.CanPack613 test 0.613 ν ∧ Gate test ∧ FeeOK v k L η test

def Certificate (v : ℝ) : Prop :=
  ∀ ν : ℝ, 0.0699 ≤ ν → ν ≤ 0.33334 →
    ∀ {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ},
    Wang2.Tail.Measure P x w 0.204318 → (∀ s ∈ Fs, Bad ν P x w f s) →
    (∑ s ∈ Fs, f s) ≤ v

private theorem positive_density (η : ℝ) (L : ℕ) : 0 < rosserDensityProduct (ps η L) := by
  refine prod_pos fun p h => sub_pos.mpr ?_
  have h2 : (2:ℝ) < p := by exact_mod_cast (band_gt h).2
  rw [div_lt_iff₀ (by linarith)]
  linarith

private theorem feasible {v : ℝ} (hc : Certificate v) : Feasible v := by
  intro η hη hη'
  filter_upwards [measure_star,stop hη hη'] with k hm hb L hs ν hν hν'
  refine ⟨pass ν,can_pack ν hν hν',gate ν,?_⟩
  have h := hc ν hν hν' (hm L hs η) (hb L hs ν hν hν')
  rw [← sum_div,← sum_mul,div_le_iff₀ (positive_density η L),mul_comm v] at h
  exact h

section
open MeasureTheory

private theorem split_stops {Fs : Finset (Finset ℕ)} {f : Finset ℕ → ℝ}
    (ho : ∀ s ∈ Fs, Odd s.card) :
    (∑ s ∈ Fs, f s) = (∑ s ∈ Fs with s.card = 1, f s) +
      (∑ s ∈ Fs with s.card = 3, f s) + (∑ s ∈ Fs with s.card = 5, f s) +
      (∑ s ∈ Fs with s.card = 7, f s) + (∑ s ∈ Fs with 9 ≤ s.card, f s) := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨k,hk⟩ := ho s hs
  have he : s.card = 1 ∨ s.card = 3 ∨ s.card = 5 ∨ s.card = 7 ∨ 9 ≤ s.card := by omega
  rcases he with h|h|h|h|h
  · norm_num [h]
  · norm_num [h]
  · norm_num [h]
  · norm_num [h]
  · simp [h,show s.card ≠ 1 by omega,show s.card ≠ 3 by omega,
      show s.card ≠ 5 by omega,show s.card ≠ 7 by omega]

private theorem pull_price {a b : ℝ} (hb : 0 ≤ b)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal b) : a ≤ b :=
  (ENNReal.ofReal_le_ofReal_iff hb).mp h

def seventh (u : ℝ) : Prop :=
  ∀ {ν : ℝ}, 0.0699 ≤ ν → ν ≤ 0.33334 →
    ((7+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 7) ≤ ENNReal.ofReal u

private theorem new_bound {u : ℝ} (h7 : seventh u) (hu : 0 ≤ u) :
    Certificate (0.053276 + u) := by
  intro ν hν hν' P Fs x w f hm hs
  have hs' (g : Finset ℕ → Prop) [DecidablePred g] :
      ∀ s ∈ Fs.filter g, Bad ν P x w f s :=
    fun s h => hs s (mem_filter.mp h).1
  have h₁ := Star.L4.one_pay _ hm.nn hm.cap hm.moment (hs' (fun s => s.card = 1))
    (fun s h => (mem_filter.mp h).2)
  have he (m : ℕ) := Pyramid.rank_bound _ hm (hs' (fun s => s.card = m))
    (fun s h => (mem_filter.mp h).2)
  have h₃ := pull_price (b := if middle ν then 0.0019 else 0.0345)
    (by split <;> norm_num) ((he 3).trans (Cones.L4.windows3 hν hν'))
  have h₅ := pull_price (b := if middle ν then 0.003 else 0.009)
    (by split <;> norm_num) ((he 5).trans (Cones.windows5 hν hν'))
  have h₇ := pull_price (b := u) hu ((he 7).trans (h7 hν hν'))
  have h₉ := tail_bound_strong hm (hs' (fun s => 9 ≤ s.card))
    (fun s h => (mem_filter.mp h).2)
  rw [split_stops (fun s h => (hs s h).odd)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₃) h₅) h₇) h₉).trans ?_
  by_cases hc : middle ν <;> simp only [Star.L4.priceOne, hc, ite_true, ite_false] <;> linarith

end

private theorem cost_ratio {v c : ℝ} (hv : 0 ≤ v)
    (hcost : 4/(3*0.204316) + 11/10^7 + v ≤ c - 0.000105)
    (hc' : c ≤ 7) :
    ∀ᶠ L : ℕ in Filter.atTop,
      WangSieve.densityRatio z L * Real.exp (1/10^7) *
        (WangSieve.upperThree + 1/10^7 + v / WangSieve.densityLimit z) ≤ (c - 0.0001) := by
  apply (((densityRatio_tendsto (by norm_num [z]) (by norm_num [z])).mul_const
    (Real.exp (1/10^7))).mul_const
    (upperThree + 1/10^7 + v / densityLimit z)).eventually_le_const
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
  have hmain : densityLimit z * (upperThree + 1/10^7 + v / densityLimit z) ≤ (c - 0.000105) := by
    have hcancel : densityLimit z * (v / densityLimit z) = v :=
      mul_div_cancel₀ _ hdpos.ne'
    have hsplit : densityLimit z * (upperThree + 1/10^7 + v / densityLimit z) =
        densityLimit z * upperThree + densityLimit z * (1/10^7) +
          densityLimit z * (v / densityLimit z) := by ring
    rw [hsplit, hprod, hcancel]
    linarith
  have hnonneg : 0 ≤ densityLimit z * (upperThree + 1/10^7 + v / densityLimit z) := by
    have hu := upperThree_pos
    positivity
  have hexp : Real.exp (1/10^7) ≤ 1 / (1 - 1/10^7) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  calc
    densityLimit z * Real.exp (1/10^7) * (upperThree + 1/10^7 + v / densityLimit z)
      = Real.exp (1/10^7) * (densityLimit z * (upperThree + 1/10^7 + v / densityLimit z)) := by
          ring
    _ ≤ (1 / (1 - 1/10^7)) * (c - 0.000105) :=
          mul_le_mul hexp hmain hnonneg (by norm_num)
    _ < (c - 0.0001) := by norm_num; linarith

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

private lemma outer_price (v : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ {η : ℝ} {k : ℕ} {test : Multiset ℝ → Prop}, FeeOK v k L η test →
      oddTotientMass (level L) (Sort.outer test k (level L) (ps η L)) ≤
        rosserDensityProduct (ps η L) * (upperThree + 1/10^7 + v / densityLimit z) := by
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

private theorem price {v c : ℝ} (hv : 0 ≤ v)
    (hcost : 4/(3*0.204316) + 11/10^7 + v ≤ c - 0.000105)
    (hc' : c ≤ 7) : ∀ᶠ L : ℕ in atTop, ∀ {η : ℝ}, 0 < η → η < 1/10^10 →
    ∀ {k : ℕ}, smallLevel L * level L ≤ 2^k →
    ∀ {aU aL : ArithmeticFunction ℝ}, SeedPair η (1/10^7) L aL aU →
    ∀ {test : Multiset ℝ → Prop}, FeeOK v k L η test →
      BB.Count.Price k (aU * Sort.outer test k (level L) (ps η L)) ≤ (c - 0.0001) * brPrice L := by
  filter_upwards [outer_price v, cost_ratio hv hcost hc', eventually_gt_atTop 1] with
    L hu hr hL η _ hη k hD aU aL hs test hf
  have hd : 0 < densityLimit z := by unfold densityLimit z; positivity
  have hc : 0 ≤ upperThree + 1/10^7 + v / densityLimit z := by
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

private theorem sum_data {k L : ℕ} {hi lo : Weight}
    (hu : Wang2.Pack.Unit L hi) (hb : Capped (2^k) 0.613 hi)
    (hu' : Wang2.Pack.Unit L lo) (hb' : Capped (2^k) 0.49501 lo) :
    Wang2.Pack.Unit L (hi+lo) ∧ Capped (2^k) 0.613 (hi+lo) := by
  have he (d : ℕ) (hd : (hi+lo) d ≠ 0) : hi d ≠ 0 ∨ lo d ≠ 0 := by
    by_contra! h
    exact hd (by rw [add_apply,h.1,h.2,add_zero])
  constructor
  · intro d hd
    exact (he d hd).elim (hu d) (hu' d)
  intro d hd
  rcases he d hd with h|h
  · exact hb d h
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) (n:=k)
  exact ⟨by positivity,(hb' d h).le.trans
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))⟩

private theorem ready {v c : ℝ} (hv : 0 ≤ v)
    (hcost : 4/(3*0.204316) + 11/10^7 + v ≤ c - 0.000105)
    (hc' : c ≤ 7) (h : Feasible v) : centralReady c := by
  obtain ⟨η,hη,hη',hseed⟩ :=
    Wang2.Layer.tiny_seed_pair (show (0:ℝ) < 1/10^7 by norm_num)
  obtain ⟨J,_,hsort⟩ := Sort.both_ready613 hη
  refine ⟨J,?_⟩
  filter_upwards [eventually_ge_atTop 1000000,hsort,frame hη,h η hη hη',point_hit,
    eventually_on_block hseed,eventually_on_block (price hv hcost hc')] with
    k hk hsort' hf ht hh hs hc L s ν hν hν'
  obtain ⟨f,hrough,hp,hlevel⟩ := hf L s
  obtain ⟨test,hpack,hgate,hfee⟩ := ht L s ν hν hν'
  obtain ⟨aL,aU,hpair⟩ := hs L s.low
  obtain ⟨hu,_,hb,he,hu',htiny,hb'⟩ :=
    hsort' L (le_trans (by decide) s.big) s.low s.high
      (by norm_num : (0.51:ℝ) ≤ 0.613) (by norm_num) f hrough
      (fun _ hp => (band_mem.mp hp).2.2.2.1.le) (fun _ hp => (band_mem.mp hp).2.2.1)
      hpack hpair.upper
  have ⟨hunit,hcap⟩ := sum_data hu hb hu' hb'
  refine ⟨_,_,?_,hu,he,hu',htiny,hb'⟩
  rw [Sort.line_eq] at hunit hcap ⊢
  obtain ⟨hdiv,h1,hsmall⟩ := upper_point s hη hη' f hp hpair test
  obtain ⟨hpoint,hhit⟩ := hh L s _ hcap hdiv h1
  refine ⟨hunit,hsmall,hpoint,hhit,?_⟩
  rw [← outer_eq hk s hgate]
  exact hc L s.low hη hη' hlevel hpair hfee

private lemma bill_add {r H L : ℕ} (b : Brick r) (w₁ w₂ : Weight) :
    b.bill H L (w₁ + w₂) = b.bill H L w₁ + b.bill H L w₂ := by
  simp only [Brick.bill, Wang2.Pack.assess, add_apply, add_mul, sum_add_distrib]

private lemma two_save_le {H : ℕ} (hlog : 2 ≤ Real.log H) :
    2 * save H 31 ≤ save H 30 := by
  have hl : 0 < Real.log H := by linarith
  have hp : 0 < (Real.log H) ^ 30 := pow_pos hl 30
  rw [save, save, pow_succ, ← div_div, mul_div_assoc', div_le_iff₀ hl]
  have h0 : 0 ≤ (H : ℝ) / (Real.log H) ^ 30 := div_nonneg (Nat.cast_nonneg H) hp.le
  nlinarith

private lemma brPrice_nonneg {k L : ℕ} (s : BB.Blocks.Site k L) : 0 ≤ brPrice L := by
  have hL : (1 : ℝ) < L := by
    have := s.big
    exact_mod_cast (show 1 < L by omega)
  exact div_nonneg (by linarith [WangSieve.sing_half L]) (Real.log_pos hL).le

private theorem by_price {c : ℝ} (h : centralReady c) : brickReady c := by
  obtain ⟨J, hcent⟩ := h
  filter_upwards [hcent, low_cert, Brick.choose_short613, Brick.defect_le613,
    Brick.mid_bill613 J 31, Brick.low_bill613 31, BB.Blocks.logs.eventually_ge_atTop 2]
    with k hcent hlow hshort hdef hmid hlb hlog L s r hr hr' b hb
  have hlog' : 2 ≤ Real.log ((2^k : ℕ) : ℝ) := hlog
  have hsave : 2 * save (2^k) 31 ≤ save (2^k) 30 := two_save_le hlog'
  have hterm : 0 ≤ brPrice L * ((b.points L).card : ℝ) :=
    mul_nonneg (brPrice_nonneg s) (Nat.cast_nonneg _)
  by_cases hc : b.Central (2^k) L
  · rw [ite_eq_left hc, add_zero]
    obtain ⟨i, hlo, hhi⟩ := hshort hr b hb
    obtain ⟨wh, wl, hcert, huh, hexp, hul, hsl, hcap⟩ :=
      hcent L s (Goldbach.Dyadic2k.HighModulus.r6Log (2^k) (b.lo i)) hlo hhi
    have hmi : BB.SW613.Pack.middle (2^k) (b.lo i) := ⟨by linarith, by linarith⟩
    have hbh := hmid L s hr hr' b hb hc i hmi wh huh hexp
    have hbl := hlb L s hr' b hb wl hul hsl hcap
    have hbill : |b.bill (2^k) L (wh + wl)| ≤ save (2^k) 30 := by
      rw [bill_add]
      exact (abs_add_le _ _).trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr' b hb (wh + wl) hcert.tiny) 30 hbill
    linarith
  · rw [ite_eq_right hc]
    obtain ⟨w, hcert, hcap⟩ := hlow L s
    have hbw := hlb L s hr' b hb w hcert.unit hcert.tiny hcap
    have hsave0 : 0 ≤ save (2^k) 31 :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 31)
    have hbill : |b.bill (2^k) L w| ≤ save (2^k) 30 := hbw.trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr' b hb w hcert.tiny) 30 hbill
    linarith


theorem lift {u c : ℝ} (h7 : seventh u) (hu : 0 ≤ u)
    (hcost : 4/(3*0.204316) + 11/10^7 + (0.053276+u) ≤ c - 0.000105)
    (hc : c ≤ 7) : brickReady c :=
  by_price (ready (by positivity) hcost hc (feasible (new_bound h7 hu)))

theorem brick_ready : brickReady 6.594 :=
  lift (u := 0.0147) Cones.windows7 (by norm_num) (by norm_num) (by norm_num)

end EXBrick.SW613.L4
end
