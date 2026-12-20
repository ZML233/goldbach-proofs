import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Bricks
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickFinish

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangRefinedExcludedSemiprimeUpper.
Source modules: BrickAuxBrickChar, BrickAuxBrickLow, BrickAuxBrickDefect, BrickAuxBrickShort, BrickAuxBrickShortChoice, BrickAuxBrickMidAction, BrickAuxBrickMid, BrickAuxBrickFinish.
The lower endpoint is 0.0699. The ramified-prime defect is absorbed
using the budget exponent 0.087375, which gives Q^8 = H^0.0699.
-/

section
/- BrickAuxBrickChar -/
section

/-!
The lift of the character to the product modulus and logarithm comparison
follow BB.Count in PortWangSieveSbbSameBandPairLowerPremise.HBCharacter and
JointTenth.Pairs in RoughSemiprimeJointTenth.ProductCount, using logtrusoul's
character estimates in Dyadic2kLitHighModulusGhClosure.Part007 (Apache-2.0).
The full product of side lengths is controlled before taking the square root.
-/
open Finset Filter Goldbach.Dyadic2k.HighModulus BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick

variable {k L d H r : ℕ}

private lemma segment_lift (L u v : ℕ) (χ : DirichletCharacter ℂ d) :
    (∑ p ∈ segment L u v, χ (p : ZMod d)) =
      ∑ p ∈ Dyadic2k.P3star.primeInterval u v,
        χ.changeLevel (dvd_mul_right d L) (p : ZMod (d*L)) := by
  rw [segment, Dyadic2k.P3star.primeInterval, sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> simp [hp, changeLevel_natCast_mul_level, Nat.coprime_comm (m := p)]

private lemma log_lift {v : ℕ} (hd : 0 < d) (hl : 0 < L)
    (hdH : d ≤ H) (hlH : L ≤ H) (hv : 2 ≤ v) (hvH : v ≤ H) :
    Real.log (2 * ((d*L:ℕ):ℝ) * v)^2 ≤ (4 * Real.log H)^2 := by
  rw [Nat.cast_mul]
  have hH : 2 ≤ (H:ℝ) := by exact_mod_cast hv.trans hvH
  have hm : 1 ≤ 2*(d*L:ℝ)*v := by
    have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have h₂ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
    have h₃ : 1 ≤ (v:ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le h₁ h₂)) h₃
  have hu : 2*(d*L:ℝ)*v ≤ (H:ℝ)^4 := by
    rw [show (H:ℝ)^4 = H*(H*H:ℝ)*H by ring]
    gcongr
  have hu' := Real.log_le_log (zero_lt_one.trans_le hm) hu
  rw [Real.log_pow, Nat.cast_ofNat] at hu'
  exact pow_le_pow_left₀ (Real.log_nonneg hm) hu' _

private lemma prod_bound {b : Brick r} (hb : b.Valid70 H) (hr : r ≤ 11)
    (hlog : 1 ≤ Real.log H) {D : ℝ} (hD : 1 ≤ D) :
    (∏ i, D * Real.log H ^ 2 * Real.sqrt (b.hi i : ℝ)) ≤
      2 * D ^ 11 * Real.sqrt H * Real.log H ^ 22 := by
  have hh : 0 ≤ Real.log H := by linarith
  have hprod : (∏ i, Real.sqrt (b.hi i : ℝ)) ≤ 2 * Real.sqrt H := by
    rw [← Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (b.hi i)), ← Nat.cast_prod]
    have hs : (val b.hi : ℝ) ≤ 2 * H := by exact_mod_cast hb.size
    refine (Real.sqrt_le_sqrt hs).trans ?_
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hD' : 1 ≤ D * Real.log H ^ 2 :=
    one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hlog)
  refine (mul_le_mul (pow_le_pow_right₀ hD' hr) hprod
    (by positivity) (by have := zero_le_one.trans hD'; positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul]
  ring

private theorem char_bound_grh (hgrh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ {L r : ℕ} {b : Brick r},
      Site k L → r ≤ 11 → b.Valid70 (2^k) → ∀ (d : ℕ) [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤
        C * Real.sqrt ((2^k:ℕ):ℝ) * Real.log ((2^k:ℕ):ℝ)^22 := by
  obtain ⟨C,hC,htwist⟩ := Dyadic2k.P3star.grh_prime_interval_nonprincipal hgrh
  let D := 16*C + 1
  have hD : 1 ≤ D := by unfold D; linarith
  refine ⟨2 * D^11, by unfold D; positivity, ?_⟩
  filter_upwards [logs.eventually_ge_atTop 1, casting.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0699)).eventually_ge_atTop 2)]
    with k hlog hge L r b s hr hb d _ hd χ hχ
  have hprod : (∑ q ∈ b.points L, χ (val q : ZMod d)) =
      ∏ i, ∑ p ∈ b.side L i, χ (p : ZMod d) := by
    rw [prod_univ_sum (b.side L) (fun _ n => χ (n : ZMod d))]
    simp only [points, val, Nat.cast_prod, map_prod]
  rw [hprod, norm_prod]
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (prod_bound hb hr hlog hD)
  intro i _
  have hlo : 2 ≤ b.lo i := by exact_mod_cast hge.trans (hb.ge i)
  let _ : NeZero (d*L) := ⟨(Nat.mul_pos (NeZero.pos d) s.pos).ne'⟩
  have hχ' := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right d L)).mp hχ
  rw [side, segment_lift]
  refine (htwist _ _ hχ' _ _ hlo (hb.ord i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (log_lift (NeZero.pos d) s.pos hd s.high
    (hlo.trans (hb.ord i)) (hb.le i)) (by positivity)).trans ?_
  show _ ≤ (16*C+1) * _ * _
  nlinarith only [show 0 ≤ Real.log ((2^k:ℕ):ℝ)^2 * Real.sqrt (b.hi i:ℝ) by positivity]

theorem char_bound613 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ {L r : ℕ} {b : Brick r},
      Site k L → r ≤ 11 → b.Valid70 (2^k) → ∀ (d : ℕ) [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤
        C * Real.sqrt ((2^k:ℕ):ℝ) * Real.log ((2^k:ℕ):ℝ)^22 :=
  char_bound_grh LFunction_eq_zero_re

theorem low_character613 (hgrh : DirichletGRH) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ {r : ℕ}, r ≤ 11 →
      ∀ b : Brick r, b.Valid70 (2^k) → ∀ {d : ℕ} [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤ ((2^k : ℕ):ℝ)^(0.501:ℝ) := by
  obtain ⟨C,hC,h⟩ := char_bound_grh hgrh
  filter_upwards [h, casting.eventually (abl_eventually_logPower_mul_le_rpow
    22 hC (η:=0.001) (by norm_num))] with k h₁ h₂ L s r hr b hb d _ hd χ hχ
  refine (h₁ s hr hb d hd χ hχ).trans ?_
  rw [mul_right_comm, show (0.501:ℝ) = 0.001 + 1/2 by norm_num,
    Real.rpow_add (by positivity), Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end EXBrick.Brick
end

end
end

section
/- BrickAuxBrickLow -/
section

/-!
Small moduli for a full prime rectangle. The orthogonality calculation and
the summation over the modulus support adapt our previous
PortWangSieveSbbSameBandPairLowerPremise.HBLow (HBCharacter and HBLow).
The former follows logtrusoul's
Dyadic2kLitHighModulusRemainingFreqBound.SubrootBilinear, the latter
WeakChenLi2026S2SieveLower.LongFactors, goldbach-proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
The kernel is evaluated at the product of every tuple, without imposing
an upper bound by the target.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight Small Capped save)
open BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick

private lemma kernel_sum {H r : ℕ} [NeZero r] (hcop : H.Coprime r) (x : ℕ) :
    (hbKernel H r x : ℂ) =
      ((r.totient : ℂ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => 1 < χ.conductor),
          χ ((H : ZMod r)⁻¹) * χ (x : ZMod r) := by
  have ha : IsUnit (H : ZMod r) := (ZMod.isUnit_iff_coprime H r).mpr hcop
  have hφ : (r.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  rw [nonprincipal_character_sum ha (x : ZMod r)]
  have hmod : ((H : ZMod r) = (x : ZMod r)) ↔ (x % r = H % r) := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
  have hunit : IsUnit (x : ZMod r) ↔ x.Coprime r := ZMod.isUnit_iff_coprime x r
  unfold hbKernel
  simp only [hmod, hunit]
  split_ifs <;> push_cast <;> field_simp [hφ] <;> ring

private theorem err_le {r L d : ℕ} [NeZero d] (z : Brick r) (hc : L.Coprime d)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ z.points L, χ (val q : ZMod d)‖ ≤ b) :
    |z.err L d| ≤ b := by
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor)
  have he : (z.err L d : ℂ) = (d.totient : ℂ)⁻¹ *
      ∑ χ ∈ S, χ ((L : ZMod d)⁻¹) * ∑ q ∈ z.points L, χ (val q : ZMod d) := by
    simp only [err,Complex.ofReal_sum,kernel_sum hc,mul_sum]
    rw [sum_comm (s:=S)]
  have hc' : S.card ≤ d.totient := by
    apply (card_le_univ S).trans
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hφ).mpr
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => b) ?_).trans ?_)
  · intro χ hχ
    have hn : χ ≠ 1 := by
      intro ht
      have ht' := (mem_filter.mp hχ).2
      simp [ht,DirichletCharacter.conductor_one] at ht'
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
      (h χ hn)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hb

theorem low_sum613 (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid70 (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
        (∑ d ∈ Icc 1 (2^k), |w d * b.err L d|) ≤ save (2^k) a := by
  filter_upwards [low_character613 LFunction_eq_zero_re, dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,
    casting.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1)
      (by norm_num) (η:=0.001) (by norm_num))]
    with k hχ hh hs hl hap L s r hr b hb w hu hz hw
  let H := (2^k:ℕ)
  have : R6Large H := hh
  have he : 0 < Real.log H := zero_lt_one.trans_le hl
  have hv : R6Up H (Real.log H ^ a) 0.001 := ⟨by positivity,by simpa only [one_mul] using hap⟩
  let S := (Icc 1 H).filter fun d => w d ≠ 0
  let f (d : ℕ) := |w d * b.err L d|
  have heq : (∑ d ∈ Icc 1 H, f d) = ∑ d ∈ S, f d := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd hn => ?_)
    have h0 : w d = 0 := not_not.mp (fun h' => hn (mem_filter.mpr ⟨hd,h'⟩))
    simp [f,h0]
  have hm : R6Up H S.card 0.49501 :=
    mass_card (fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hw i (mem_filter.mp hi).2⟩)
  have hf (i : ℕ) (hi : i ∈ S) : R6Up H |f i| (r6ι+0.501) := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    have : NeZero i := ⟨Nat.one_le_iff_ne_zero.mp hi₀⟩
    unfold f
    rw [abs_abs,abs_mul]
    exact ((tau_bound hs hi₀ hi₁).of_le (abs_nonneg _) (by simpa using hz i)).times
      ⟨abs_nonneg _,err_le b (hu _ hn) (by positivity) (hχ L s hr b hb hi₁)⟩
  change (∑ d ∈ Icc 1 H, f d) ≤ _
  rw [heq]
  apply le_of_abs_le
  exact (le_div_iff₀ (by positivity)).mpr
    ((((sum_up hm hf).times hv).raise (b:=1) (by norm_num [r6ι])).le.trans_eq
      (Real.rpow_one _))

theorem low_bill613 (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid70 (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
        |b.bill (2^k) L w| ≤ save (2^k) a := by
  filter_upwards [low_sum613 a] with k h L s r hr b hb w hu hz hw
  rw [bill,Wang2.Pack.assess]
  exact (Finset.abs_sum_le_sum_abs ..).trans (h L s hr b hb w hu hz hw)

end EXBrick.Brick
end

end
end

section
/- BrickAuxBrickDefect -/
section

/-! A bad modulus shares a large prime with the product of the marked primes.
Use the harmonic common-divisor estimate from Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise.DualZeroBase and the simultaneous
logarithm and divisor bound in SelSlow. -/

open Finset Filter BB.Second BB.Spectrum.Sel
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Wang2.Pack (Weight Small)

namespace EXBrick.Brick

private lemma cost_le {w : Weight} (hw : Small 1 w) {Q : ℝ} {d : ℕ} (hd : 0 < d)
    (ht : (d.divisors.card : ℝ) ≤ Q) : |w d| / (d.totient : ℝ) ≤ Q^2 / (d:ℝ) := by
  have hw' := hw d
  rw [pow_one] at hw'
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : (d:ℝ) ≤ (d.totient:ℝ) * d.divisors.card := by
    exact_mod_cast (fouvryTau_two d ▸ le_totient_mul_fouvryTau_two d)
  rw [div_le_div_iff₀ hφ hd']
  calc
    _ ≤ (d.divisors.card:ℝ) * ((d.totient:ℝ) * d.divisors.card) :=
      mul_le_mul hw' hc hd'.le (by positivity)
    _ = (d.divisors.card:ℝ)^2 * d.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) hφ.le

private lemma large_common {r L H d : ℕ} {b : Brick r} (hb : b.Valid70 H)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) (hv : 0 < val q) (h : ¬(val q).Coprime d) :
    (H:ℝ)^(0.0699:ℝ) ≤ ramCap 1 (val q) d := by
  have hp (j : Fin r) := mem_filter.mp (Fintype.mem_piFinset.mp hq j)
  obtain ⟨j,hj⟩ : ∃ j, q j ∣ d := by
    by_contra! hh
    exact h (Nat.Coprime.prod_left fun j _ => (hp j).2.1.coprime_iff_not_dvd.mpr (hh j))
  have hmem : q j ∈ (val q).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem q (mem_univ j), hv.ne'⟩
  unfold ramCap
  refine le_trans ?_ (single_le_sum (f := fun l => if l ∣ 1 * d then (l:ℝ) else 0)
    (fun i _ => by split <;> positivity) hmem)
  rw [one_mul, ite_eq_left hj]
  exact (hb.ge j).trans (by exact_mod_cast (mem_Ioc.mp (hp j).1).1.le)

private lemma defect_bound {r H L : ℕ} {Q : ℝ} (hH : 0 < H)
    (hQ : Budget (H^10) Q) (hpow : Q^8 = (H:ℝ)^(0.0699:ℝ))
    {b : Brick r} (hb : b.Valid70 H) {w : Weight} (hw : Small 1 w)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    defectSum H (val q) w * Q^8 ≤ Q^4 := by
  have hp (j : Fin r) := mem_filter.mp (Fintype.mem_piFinset.mp hq j)
  have hv : 0 < val q := prod_pos fun j _ => (hp j).2.1.pos
  have hu : val q ≤ 2 * H :=
    le_trans (prod_le_prod fun j _ => (mem_Ioc.mp (hp j).1).2) hb.size
  have hu' : 2*H ≤ 4 * (H^10)^2 :=
    Nat.mul_le_mul (by decide) ((Nat.le_self_pow (by decide : 10 ≠ 0) H).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ.const
  have hh : (∑ d ∈ Ioc 0 H, ramCap 1 (val q) d / d) ≤ Q*Q := by
    have ht := ramCap_harm 1 H hv
    rw [Nat.gcd_one_right, Nat.cast_one, mul_one] at ht
    have h1 : 1 + Real.log H ≤ Q := by
      have hle : H ≤ 2 * H^10 := by have := Nat.le_self_pow (by decide : 10 ≠ 0) H; omega
      exact le_trans (add_le_add_right (Real.log_le_log
        (by exact_mod_cast hH) (by exact_mod_cast hle)) 1) hQ.log
    exact ht.trans (mul_le_mul (hQ.tau _ (hu.trans hu')) h1
      (add_nonneg zero_le_one (Real.log_natCast_nonneg H)) hpos.le)
  calc
    _ ≤ ∑ d ∈ Icc 1 H with ¬(val q).Coprime d, Q^2 * (ramCap 1 (val q) d / d) := by
      rw [defectSum,sum_mul]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
      have ht := cost_le hw hd₁ (hQ.tau d ((show d ≤ 2*H by omega).trans hu'))
      rw [hpow]
      exact (mul_le_mul ht (large_common hb hq hv hd') (by positivity) (by positivity)).trans_eq
        (by ring)
    _ ≤ ∑ d ∈ Ioc 0 H, Q^2 * (ramCap 1 (val q) d / d) :=
      sum_le_sum_of_subset_of_nonneg
        (fun d hd => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hd).1))
        (fun d _ _ => mul_nonneg (sq_nonneg _) (div_nonneg (ramCap_nonneg _ _ _) (by positivity)))
    _ ≤ Q^2 * (Q*Q) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by ring

private lemma absorb {H L : ℕ} {Q : ℝ} (hL : 1 < L) (hu : L ≤ H)
    (hQ : Budget (H^10) Q) (hbig : 32 ≤ Q) {z : ℝ} (hz : z * Q^8 ≤ Q^4) :
    z ≤ 0.0001 * brPrice L := by
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos hL'
  have hl : Real.log L ≤ Q := by
    have hle : L ≤ 2 * H^10 := by have := Nat.le_self_pow (by decide : 10 ≠ 0) H; omega
    have ht := Real.log_le_log (zero_lt_one.trans hL') (show (L:ℝ) ≤ (2*H^10:ℕ) by
      exact_mod_cast hle)
    linarith only [ht,hQ.log]
  have hp : 0 < Q := by linarith
  have hpow : 1 ≤ 0.0001 * WangSieve.sing L * Q^3 := by
    have h1 := mul_le_mul_of_nonneg_left (WangSieve.sing_half L) (by norm_num : (0:ℝ) ≤ 0.0001)
    exact le_trans (by norm_num : (1:ℝ) ≤ 0.0001*(1/2)*32^3)
      (mul_le_mul h1 (pow_le_pow_left₀ (by norm_num) hbig 3) (by norm_num)
        (le_trans (by norm_num) h1))
  rw [brPrice, ← mul_div_assoc, le_div_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (show 0 < Q^8 by positivity)
  calc
    _ = z * Q^8 * Real.log L := by ring
    _ ≤ Q^4 * Q := mul_le_mul hz hl hlog.le (by positivity)
    _ = 1 * Q^5 := by ring
    _ ≤ (0.0001 * WangSieve.sing L * Q^3) * Q^5 :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

theorem defect_le613 : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid70 (2^k) →
    ∀ w : Wang2.Pack.Weight, Wang2.Pack.Small 1 w → ∀ q ∈ b.points L,
    defectSum (2^k) (val q) w ≤ 0.0001 * brPrice L := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.087375/10)).comp BB.Blocks.casting
  filter_upwards [BB.Blocks.dyadic.eventually (budget_eventually 0.087375 (by norm_num)),
    ht.eventually_ge_atTop 32] with k hd hbig L s r _ b hb w hw q hq
  have hL : 1 < L := by have := s.big; omega
  apply absorb hL s.high hd hbig
  apply defect_bound (by positivity) hd _ hb hw hq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

end EXBrick.Brick

end
end

section
/- BrickAuxBrickShort -/
section

/-!
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.ProductCount
(Goldbach-Proofs, Apache-2.0). The nonprincipal character estimate is applied down
to H ^ 0.02, so the logarithmic losses must fit under H ^ 0.01. A brick specifies
its endpoints directly and supplies the lower bound H ^ 0.0699.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick

open Dyadic2k.P3star
variable {H u q j a b : ℕ} {C : ℝ}

private lemma price_character (hC : 0 < C) (hH : 2 ≤ (H:ℝ)) (hl : 0 < Real.log H)
    (hq : 0 < q) (hj : 0 < j) (hb : 2 ≤ b) (hq' : (q:ℝ) ≤ H)
    (hj' : (j:ℝ) ≤ (H:ℝ)^3) (hb' : b ≤ H) (ht : (H:ℝ)^(20/1000:ℝ) ≤ b)
    (hc : (72*C)*(Real.log H)^(u+2) ≤ (H:ℝ)^(10/1000:ℝ)) :
    C * Real.sqrt (b:ℝ) * Real.log (2 * ((q*j:ℕ):ℝ) * b) ^ 2 ≤
      (b:ℝ)/(2*(Real.log H)^u) := by
  have h₁ : 1 ≤ 2*((q*j:ℕ):ℝ)*b := by exact_mod_cast
    (show 1 ≤ 2*(q*j)*b from Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hq hj))
      (by omega))
  have h₂ : 2*((q*j:ℕ):ℝ)*b ≤ (H:ℝ)^6 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul (mul_le_mul hH (mul_le_mul hq' hj' (by positivity) (by positivity))
      (by positivity) (by positivity)) (Nat.cast_le.mpr hb') (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₃ := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  rw [Real.log_pow,Nat.cast_ofNat] at h₃
  have h₄ : (72*C)*(Real.log H)^(u+2) ≤ Real.sqrt (b:ℝ) := by
    apply hc.trans
    rw [Real.sqrt_eq_rpow,show (10/1000:ℝ)=(20/1000)*(1/2) by norm_num,
      Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ht (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * Real.sqrt (b:ℝ) * (6*Real.log H)^2 * (2*(Real.log H)^u) := by
      have := Real.log_nonneg h₁
      gcongr
    _ = (72*C)*(Real.log H)^(u+2) * Real.sqrt (b:ℝ) := by rw [pow_add];ring
    _ ≤ Real.sqrt (b:ℝ)*Real.sqrt (b:ℝ) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)

lemma cancelling_primes613 (hgrh : DirichletGRH) (u : ℕ) :
    ∀ᶠ k : ℕ in atTop, Cancel (2^k) u chiPrime := by
  obtain ⟨C,hC,h⟩ := grh_prime_interval_nonprincipal hgrh
  filter_upwards [casting.eventually_ge_atTop 2,logs.eventually_gt_atTop 0,
    casting.eventually ((tendsto_rpow_atTop (by norm_num : 0 < (20/1000:ℝ))).eventually_ge_atTop 2),
    casting.eventually (abl_eventually_logPower_mul_le_rpow u (C:=1) (by norm_num)
      (η:=1) (by norm_num)),casting.eventually (abl_eventually_logPower_mul_le_rpow
      (u+2) (C:=72*C) (by positivity) (η:=10/1000) (by norm_num))]
    with k hh hl ht hr hs q _ χ hχ hq j a b hj hj' ha hab hb
  have h₂ : 2 ≤ a := by exact_mod_cast ht.trans ha
  have hu : (q:ℝ) ≤ ((2^k:ℕ):ℝ) := hq.trans (by simpa only [one_mul,Real.rpow_one] using hr)
  have : NeZero (q*j) := ⟨(Nat.mul_pos (NeZero.pos q) hj).ne'⟩
  have hc := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right q j)).mp hχ
  rw [← sum_changeLevel_natCast]
  simp only [chiPrime,ite_mul,one_mul,zero_mul,← sum_filter]
  exact (h _ _ hc a b h₂ hab).trans (price_character hC hh hl (NeZero.pos q) hj
    (h₂.trans hab) hu hj' hb (ha.trans (Nat.cast_le.mpr hab)) hs)

private lemma tiny_prime_bound [R6Large H] (hl : 1000 ≤ Real.log (Real.log H)) :
    (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
  refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff;positivity)).trans ?_
  rw [ablRoughCutoff,Real.rpow_def_of_pos r6_pos,Real.exp_le_exp]
  have hh : 0 < Real.log (Real.log H) := by linarith
  rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
  refine le_mul_of_one_le_right (Real.log_natCast_nonneg _) ?_
  nlinarith

lemma A_interval613 {r : ℕ} (b : Brick r) (L : ℕ) (i : Fin r) :
    Interval L (b.lo i) (b.hi i) (b.A L i) chiPrime := by
  intro n
  simp only [A_apply, side, segment, mem_filter, hbMasked, chiPrime,
    Nat.coprime_comm (m := n)]
  split_ifs <;> simp_all only [and_false, Complex.ofReal_one, Complex.ofReal_zero] <;> tauto

lemma A_tame613 {r : ℕ} (b : Brick r) (L : ℕ) (i : Fin r) (hl : 1 ≤ Real.log H) :
    Tame H 1 0 (b.A L i) := by
  intro n _
  rw [A_apply]
  split <;> simp [hl, Real.log_natCast_nonneg]

theorem short613 : ∀ᶠ k : ℕ in atTop, ∀ {r L : ℕ}, Site k L → ∀ b : Brick r,
    b.Valid70 (2^k) → ∀ i : Fin r, BB.Pack.middle (2^k) (b.lo i) →
      Short (2^k) L (b.lo i) (b.A L i) chiPrime := by
  filter_upwards [logs.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp logs).eventually_ge_atTop 1000,
    dyadic.eventually r6_large] with k hl ht hh r L _ b hb i hm
  have : R6Large (2^k) := hh
  have hn : 0 < b.lo i := by
    have hc := lt_of_lt_of_le (by positivity) (hb.ge i)
    exact_mod_cast hc
  have he := r6_log_eq (H := 2^k) hn
  obtain ⟨h₁,h₂,_⟩ := middle_range ((r6_mono hm.1).trans_eq he) (he.symm.le.trans (r6_mono hm.2))
  refine ⟨h₁, h₂, hm, ⟨_, hb.twice i, b.A_interval613 L i⟩, ?_, b.A_tame613 L i hl⟩
  intro n h p hp hd
  obtain ⟨hi, hp', _⟩ := mem_filter.mp ((b.A_ne L i n).mp h)
  have heq := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesLE.mp hp).2 hp').mp hd
  have hc := (((Nat.cast_le (α:=ℝ)).mpr (Nat.mem_primesLE.mp hp).1).trans
    (tiny_prime_bound ht)).trans ((r6_mono (by norm_num : (1:ℝ)/1000000 ≤ 0.0699)).trans (hb.ge i))
  rw [heq] at hc
  exact (mem_Ioc.mp hi).1.not_ge (Nat.cast_le.mp hc)

end EXBrick.Brick
end

end
end

section
/- BrickAuxBrickShortChoice -/
section

/-! A brick of rank at least three always has a short613 coordinate. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus

namespace EXBrick.Brick

theorem choose_short613 :
    ∀ᶠ k : ℕ in atTop, ∀ {r : ℕ}, 3 ≤ r → ∀ b : Brick r, b.Valid70 (2^k) →
      ∃ i : Fin r, 0.0699 ≤ r6Log (2^k) (b.lo i) ∧ r6Log (2^k) (b.lo i) ≤ 0.33334 := by
  filter_upwards [BB.Blocks.logs.eventually_ge_atTop 100000] with k hk r hr b hv
  let H := (2^k : ℕ)
  change 100000 ≤ Real.log H at hk
  have hlog : 0 < Real.log H := by linarith
  have hH : 0 < (H : ℝ) := by unfold H; positivity
  have hp (i : Fin r) : 0 < (b.lo i : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hH _) (hv.ge i)
  have hlo (i : Fin r) : 0.0699 ≤ r6Log H (b.lo i) := by
    apply (le_div_iff₀ hlog).mpr
    have he := Real.log_le_log (Real.rpow_pos_of_pos hH _) (hv.ge i)
    rwa [Real.log_rpow hH] at he
  by_contra hn
  have hhi (i : Fin r) : 0.33334 * Real.log H ≤ Real.log (b.lo i) := by
    apply (le_div_iff₀ hlog).mp
    exact le_of_not_ge (fun h => hn ⟨i, hlo i, h⟩)
  have hs : 3 * (0.33334 * Real.log H) ≤ Real.log (2 * (H:ℝ)) := by
    calc
      _ ≤ (r:ℝ) * (0.33334 * Real.log H) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ = ∑ _ : Fin r, (0.33334 * Real.log H) := by simp
      _ ≤ ∑ i, Real.log (b.lo i) := sum_le_sum (fun i _ => hhi i)
      _ = Real.log (∏ i, (b.lo i : ℝ)) := (Real.log_prod fun i _ => (hp i).ne').symm
      _ ≤ _ := by
        apply Real.log_le_log (prod_pos (fun i _ => hp i))
        have h : val b.lo ≤ val b.hi := prod_le_prod fun i _ => hv.ord i
        exact_mod_cast h.trans hv.size
  rw [Real.log_mul (by norm_num) hH.ne'] at hs
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end EXBrick.Brick

end
end

section
/- BrickAuxBrickMidAction -/
section

/-!
The packet estimate needs only the expansion at the selected factor's
logarithmic size. Adapted from BB.Blocks.medium_save in HBMedium and
BB.SW613.Pack.medium in PackMedium of PortWangSieveSbbSameBandPairLowerPremise.
The underlying estimates follow the goldbach-proofs contributors'
WeakChenLi2026S2SieveLower.MediumFactors (64cc7901a8629e7d3865e45143b165b6924d9e6c)
and logtrusoul's RoughSemiprimeJointTenth.MediumFactors
(535756d182695a46dcc52db63def774131db933d), Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open BB.Blocks
open Wang2.Pack (Weight save loss)
open scoped Classical
noncomputable section
namespace EXBrick.Brick

theorem mid_action613 (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L →
      ∀ (N : ℕ) (A B : Weight) (g : ℕ → ℂ), Short H L N A g → r6Log H N ≤ 0.334 →
      Cancel H (fee J a) g → Body H L B A →
      ∀ w : Weight, Wang2.Pack.Unit L w →
      BB.SW613.Pack.Expansion k J (r6Log H N) w ((1+(k:ℝ))^J) →
      |action H L w (A*B)| ≤ save H a := by
  filter_upwards [BB.SW613.Pack.packet_estimate BB.SW613.First.good J 2 (loss J (a+2)),
    Wang2.Pack.absorb J (a+2), budget (Wang2.Pack.Index J) (Wang2.Pack.pay J (a+2)),
    logs.eventually_ge_atTop 1000,Wang2.Pack.k_log,dyadic.eventually r6_large]
    with k hp hab hq hl hc hh H L h N A B g hs hhi hg hb w hunit hw
  have : R6Large H := hh
  have h₁ : 1000 ≤ Real.log H := hl
  by_cases ha : Wang2.Pack.Active A
  · have hu := hq L N h A g hs hg
    have hv : ((Wang2.Pack.slabs k).card:ℝ) ≤ (Real.log H)^2 := by
      rw [Wang2.Pack.slabs,card_range]
      push_cast
      exact hc
    rw [slice_action h.high]
    refine sum_save _ _ (by linarith) hv fun i _ => ?_
    by_cases hv' : Wang2.Pack.Active (Wang2.Pack.slice i B)
    · have h' := body_slice hb i
      obtain ⟨M,hm⟩ := Body.rect h rfl h₁ hs h' (Wang2.Pack.slice_thin i B) ha hv'
      obtain ⟨M',hm',hsize,hfit⟩ := active_rect h₁ hs.lower hs.square hm ha hv'
        (Wang2.Pack.slice_thin i B) h'.live
      have ht : BB.SW613.Pack.Tested k L J (r6Log H N)
          (fun d => hbCentered L d (Wang2.Pack.slice i B * A)) (save H (loss J (a+2))) :=
        hp L h.even h.low h.high M' N (Wang2.Pack.slice i B) A hm'
          (fun n m hn hm => (h'.live n m hn hm).2.1) (fun n hn => (hs.support n hn).2)
          hsize hfit hu ⟨hs.mid.1,hhi⟩
      exact (ht.transfer (save_nonneg _ _) hw hunit).trans hab
    exact inactive hv'
  exact inactive ha

end EXBrick.Brick
end

end
end

section
/- BrickAuxBrickMid -/
section

/-! A single medium factor suffices to estimate the bill of a central brick. -/

open Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight)
namespace EXBrick.Brick

theorem mid_bill613 (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
      ∀ {r : ℕ}, 3 ≤ r → r ≤ 11 →
      ∀ b : Brick r, b.Valid70 (2^k) → b.Central (2^k) L →
      ∀ i : Fin r, BB.SW613.Pack.middle (2^k) (b.lo i) →
      ∀ w : Weight, Wang2.Pack.Unit L w →
      BB.SW613.Pack.Expansion k J (r6Log (2^k) (b.lo i)) w ((1+(k:ℝ))^J) →
      |b.bill (2^k) L w| ≤ Wang2.Pack.save (2^k) a := by
  filter_upwards [mid_action613 J a, short613,
    cancelling_primes613 LFunction_eq_zero_re (BB.Blocks.fee J a), BB.Blocks.logs.eventually_ge_atTop 1000]
    with k hact hs hcan hlog L hL r _hr hr' b hv hc i hi w hunit hw
  obtain ⟨B,hbody,heq⟩ := body_bill hL hlog hr' hc i
  rw [heq w]
  exact hact L hL (b.lo i) (b.A L i) B chiPrime (hs hL b hv i ⟨hi.1,by linarith [hi.2]⟩) hi.2 hcan hbody w hunit hw

end EXBrick.Brick

end
end

section
/- BrickAuxBrickFinish -/
section

/-! Assemble per-brick upper bounds for central and noncentral bricks. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section

namespace EXBrick.SW613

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

theorem brick_ready (h : centralReady) : brickReady := by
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
      hcent L s (r6Log (2^k) (b.lo i)) hlo hhi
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

end EXBrick.SW613
end

end
end
