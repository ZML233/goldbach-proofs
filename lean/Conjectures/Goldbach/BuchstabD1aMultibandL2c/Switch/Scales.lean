import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Open

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangSieveSbbSameBandPairLowerPremise.
Source modules: MZero, FirstFull.
Short variable at most 0.334, combined exponent at most 0.613071,
dual exponent at most 0.24979. The profile construction and spectral
estimates are reused through the verified module.
-/

section
/- MZeroSample -/
section

/-! Sampling bound for the quadratic rolloff cap on multiples of `a`. -/

open Finset Filter
noncomputable section
namespace BB.SW613.First

def roll (B : ℝ) (h : ℤ) : ℝ := 1 + |(h : ℝ) / B|

def cap (B : ℝ) (h : ℤ) : ℝ := if h = 0 then 0 else ((roll B h)⁻¹) ^ 2

theorem cap_sample {B : ℝ} (hB : 0 < B) {a : ℕ} (ha : 0 < a) :
    Summable (fun h : ℤ => if (a : ℤ) ∣ h then cap B h else 0) ∧
      (∑' h : ℤ, if (a : ℤ) ∣ h then cap B h else 0) ≤ 2 * B / a := by
  let f : ℤ → ℝ := fun h => if (a : ℤ) ∣ h then cap B h else 0
  have hcap_nonneg : ∀ h : ℤ, 0 ≤ cap B h := by
    intro h
    unfold cap
    split_ifs <;> positivity
  have hf_le_cap : ∀ h : ℤ, f h ≤ cap B h := by
    intro h
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact hcap_nonneg h
  have hf_nonneg : ∀ h : ℤ, 0 ≤ f h := by
    intro h
    dsimp only [f]
    split_ifs
    · exact hcap_nonneg h
    · exact le_rfl
  set δ : ℝ := (a : ℝ) / B
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have haZ : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hδ : 0 < δ := div_pos haR hB
  let g : ℕ → ℝ := fun n => (1 + (n : ℝ) * δ)⁻¹
  have hstep : ∀ n : ℕ, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 ≤ δ⁻¹ * (g n - g (n + 1)) := by
    intro n
    dsimp only [g]
    have hx : 0 < 1 + (n : ℝ) * δ := by positivity
    have hy : 0 < 1 + ((n + 1 : ℕ) : ℝ) * δ := by positivity
    have hxy : 1 + (n : ℝ) * δ ≤ 1 + ((n + 1 : ℕ) : ℝ) * δ := by
      push_cast
      linarith
    have hdiff : δ⁻¹ * ((1 + (n : ℝ) * δ)⁻¹ - (1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) =
        ((1 + (n : ℝ) * δ) * (1 + ((n + 1 : ℕ) : ℝ) * δ))⁻¹ := by
      field_simp
      push_cast
      ring
    rw [hdiff, inv_pow]
    exact inv_anti₀ (mul_pos hx hy) (by nlinarith)
  have hrange_bound : ∀ N : ℕ,
      ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 ≤ B / a := by
    intro N
    calc
      ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2
          ≤ ∑ n ∈ range N, δ⁻¹ * (g n - g (n + 1)) := sum_le_sum fun n _ => hstep n
      _ = δ⁻¹ * ∑ n ∈ range N, (g n - g (n + 1)) := by rw [← mul_sum]
      _ = δ⁻¹ * (g 0 - g N) := by rw [sum_range_sub']
      _ ≤ δ⁻¹ * 1 := by
        gcongr
        have hgN : 0 ≤ g N := by dsimp only [g]; positivity
        have hg0 : g 0 = 1 := by simp [g]
        linarith
      _ = B / a := by simp [δ]
  have hcap_pos : ∀ n : ℕ, cap B ((a : ℤ) * (n + 1 : ℕ)) =
      ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 := by
    intro n
    have hne : (a : ℤ) * (n + 1 : ℕ) ≠ 0 := by positivity
    rw [cap, ite_eq_right hne, roll]
    congr 3
    have hval : (((a : ℤ) * (n + 1 : ℕ) : ℤ) : ℝ) / B = ((n + 1 : ℕ) : ℝ) * δ := by
      simp only [δ]
      push_cast
      ring
    rw [hval, abs_of_nonneg (by positivity)]
  have hcap_neg : ∀ n : ℕ, cap B (-((a : ℤ) * (n + 1 : ℕ))) =
      ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 := by
    intro n
    have hne : -((a : ℤ) * (n + 1 : ℕ)) ≠ 0 := by
      have : (a : ℤ) * (n + 1 : ℕ) ≠ 0 := by positivity
      exact neg_ne_zero.mpr this
    rw [cap, ite_eq_right hne, roll]
    congr 3
    have hval : ((-((a : ℤ) * (n + 1 : ℕ)) : ℤ) : ℝ) / B = -(((n + 1 : ℕ) : ℝ) * δ) := by
      simp only [δ]
      push_cast
      ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)]
  have hpos_inj : Function.Injective (fun n : ℕ => (a : ℤ) * (n + 1 : ℕ)) := by
    intro i j hij
    have h' : ((i + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) :=
      mul_left_cancel₀ (ne_of_gt haZ) hij
    omega
  have hfin : ∀ s : Finset ℤ, ∑ h ∈ s, f h ≤ 2 * B / a := by
    intro s
    let N : ℕ := s.sup Int.natAbs
    let posS : Finset ℤ := (range N).image fun n : ℕ => (a : ℤ) * (n + 1 : ℕ)
    let negS : Finset ℤ := (range N).image fun n : ℕ => -((a : ℤ) * (n + 1 : ℕ))
    have hdisj : Disjoint posS negS := by
      rw [disjoint_left]
      intro h hp hn
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      rcases mem_image.mp hn with ⟨j, _, hj⟩
      have h1 : (0 : ℤ) < (a : ℤ) * (i + 1 : ℕ) := by positivity
      have h2 : (0 : ℤ) < (a : ℤ) * (j + 1 : ℕ) := by positivity
      omega
    have hsub : s.filter (fun h => f h ≠ 0) ⊆ posS ∪ negS := by
      intro h hh
      rw [mem_filter] at hh
      obtain ⟨hs, hnz⟩ := hh
      have hdiv : (a : ℤ) ∣ h := by
        by_contra hnd
        exact hnz (by simp [f, hnd])
      have hh0 : h ≠ 0 := by
        intro h0
        exact hnz (by simp [f, cap, h0])
      obtain ⟨k, rfl⟩ := hdiv
      have hk0 : k ≠ 0 := fun hk => hh0 (by simp [hk])
      have hleN : ((a : ℤ) * k).natAbs ≤ N := le_sup (f := Int.natAbs) hs
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hleN
      have hk_le : k.natAbs ≤ N := le_trans (Nat.le_mul_of_pos_left k.natAbs ha) hleN
      have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hmem : k.natAbs - 1 ∈ range N := mem_range.mpr (by omega)
      rw [mem_union]
      by_cases hkn : 0 ≤ k
      · left
        refine mem_image.mpr ⟨k.natAbs - 1, hmem, ?_⟩
        have : ((k.natAbs - 1 + 1 : ℕ) : ℤ) = k := by omega
        rw [this]
      · right
        refine mem_image.mpr ⟨k.natAbs - 1, hmem, ?_⟩
        have : -((k.natAbs - 1 + 1 : ℕ) : ℤ) = k := by omega
        rw [← mul_neg, this]
    have hpos : ∑ h ∈ posS, f h ≤ B / a := by
      calc
        ∑ h ∈ posS, f h
            = ∑ n ∈ range N, f ((a : ℤ) * (n + 1 : ℕ)) :=
              sum_image (fun i _ j _ hij => hpos_inj hij)
        _ ≤ ∑ n ∈ range N, cap B ((a : ℤ) * (n + 1 : ℕ)) :=
              sum_le_sum fun n _ => hf_le_cap _
        _ = ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 :=
              sum_congr rfl fun n _ => hcap_pos n
        _ ≤ B / a := hrange_bound N
    have hneg : ∑ h ∈ negS, f h ≤ B / a := by
      calc
        ∑ h ∈ negS, f h
            = ∑ n ∈ range N, f (-((a : ℤ) * (n + 1 : ℕ))) :=
              sum_image (fun i _ j _ hij => hpos_inj (neg_inj.mp hij))
        _ ≤ ∑ n ∈ range N, cap B (-((a : ℤ) * (n + 1 : ℕ))) :=
              sum_le_sum fun n _ => hf_le_cap _
        _ = ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 :=
              sum_congr rfl fun n _ => hcap_neg n
        _ ≤ B / a := hrange_bound N
    calc
      ∑ h ∈ s, f h
          = ∑ h ∈ s.filter (fun h => f h ≠ 0), f h := (sum_filter_ne_zero s).symm
      _ ≤ ∑ h ∈ posS ∪ negS, f h := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nonneg _
      _ = ∑ h ∈ posS, f h + ∑ h ∈ negS, f h := sum_union hdisj
      _ ≤ B / a + B / a := add_le_add hpos hneg
      _ = 2 * B / a := by ring
  have hsum : Summable f := summable_of_sum_le hf_nonneg hfin
  exact ⟨hsum, le_of_tendsto hsum.hasSum (Eventually.of_forall hfin)⟩

end BB.SW613.First
end

end

/- MZeroKernel -/
section

/-!
The product of the two characters is a Ramanujan character of frequency
n(d'h - dh'). Using the entire product dd' in the unit avoids any
squarefreeness condition. We pass through finite frequency sets so that
the arithmetic estimates are independent of the Fourier tails.
-/

open Finset Filter Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.WideZero
open scoped ComplexConjugate Topology FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

def mWave {c : ℕ} [NeZero c] (n : ℤ) (x : (ZMod c)ˣ) (d : ℕ) (h : ℤ) :=
  Second.phase c (n*h) ((x.val.val:ℤ)*d)

private lemma mWave_unit {c d : ℕ} [NeZero c] (hd : d.Coprime c)
    (n : ℤ) (x : (ZMod c)ˣ) (h : ℤ) :
    mWave n x d h = ZMod.stdAddChar ((n:ZMod c) * (h:ZMod c) *
      ((↑(ZMod.unitOfCoprime d hd)⁻¹ : ZMod c) * (↑x⁻¹:ZMod c))) := by
  rw [mWave,Second.phase_eq]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hd]
  rw [← Units.val_mul, ZMod.inv_coe_unit, mul_inv_rev, Units.val_mul]

private lemma combine {c d d' : ℕ} [NeZero c] (hd : d.Coprime c) (hd' : d'.Coprime c)
    (n : ℤ) (x : (ZMod c)ˣ) (h h' : ℤ) :
    mWave n x d h * conj (mWave n x d' h') =
      ZMod.stdAddChar
        (((n*((d':ℤ)*h-(d:ℤ)*h'):ℤ):ZMod c) *
          (↑((ZMod.unitOfCoprime d hd * ZMod.unitOfCoprime d' hd')⁻¹) : ZMod c) * (↑x⁻¹:ZMod c)) := by
  rw [mWave_unit hd,mWave_unit hd',← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  congr 1
  let u := ZMod.unitOfCoprime d hd
  let v := ZMod.unitOfCoprime d' hd'
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ← ZMod.coe_unitOfCoprime d hd,
    ← ZMod.coe_unitOfCoprime d' hd', mul_inv_rev, Units.val_mul]
  linear_combination
    -((n : ZMod c)*(h:ZMod c)*(↑u⁻¹ : ZMod c)*(↑x⁻¹ : ZMod c)) * v.mul_inv +
      ((n : ZMod c)*(h':ZMod c)*(↑v⁻¹ : ZMod c)*(↑x⁻¹ : ZMod c)) * u.mul_inv

def mKernel (c d d' : ℕ) (n h h' : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, mWave n x d h * conj (mWave n x d' h')
  else 0

theorem norm_mKernel (c d d' : ℕ) (n h h' : ℤ) :
    ‖mKernel c d d' n h h'‖ ≤ (c:ℝ) := by
  by_cases hc : c = 0
  · simp [hc,mKernel]
  let : NeZero c := ⟨hc⟩
  rw [mKernel, dite_eq_left hc]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj, mWave, Second.phase_eq, AddChar.norm_apply,
    sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one]
  exact_mod_cast Nat.totient_le c

theorem norm_mKernel_le {c d d' : ℕ} (hc : 0 < c) (hcop : c.Coprime (d*d'))
    {n h h' : ℤ} (hne : n*((d':ℤ)*h-(d:ℤ)*h') ≠ 0) :
    ‖mKernel c d d' n h h'‖ ≤ Second.ramCap 1 (n*((d':ℤ)*h-(d:ℤ)*h')).natAbs c := by
  let : NeZero c := ⟨hc.ne'⟩
  obtain ⟨hd,hd'⟩ := Nat.coprime_mul_iff_left.mp hcop.symm
  have he := hbWide_zero_majorant hne
    (ZMod.unitOfCoprime d hd * ZMod.unitOfCoprime d' hd')⁻¹
  simp only [kloostermanSum,zero_mul,zero_add] at he
  simp only [mKernel,dite_eq_left hc.ne',combine hd hd',Second.ramCap,one_mul]
  exact he

def mCoeff (G : 𝓢(ℝ,ℂ)) (B : ℝ) (h : ℤ) :=
  if h = 0 then 0 else 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B)

def mPart (U V : ℤ → ℂ) (d d' : ℕ) (n : ℤ) (c : ℕ) (S : Finset ℤ) :=
  ∑ h ∈ S, ∑ h' ∈ S, U h * conj (V h') * mKernel c d d' n h h'

private lemma mPart_eq (U V : ℤ → ℂ) (d d' : ℕ) (n : ℤ) (c : ℕ) [NeZero c] (S : Finset ℤ) :
    mPart U V d d' n c S =
      ∑ x : (ZMod c)ˣ,
        (∑ h ∈ S, U h * mWave n x d h) * star (∑ h ∈ S, V h * mWave n x d' h) := by
  simp only [mPart, mKernel, dite_eq_left (NeZero.ne c), Complex.star_def, map_sum, map_mul,
    sum_mul, mul_sum]
  conv_rhs => arg 2; ext x; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h _
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h' _ => sum_congr rfl fun x _ => ?_
  ring

private lemma mCoeff_lim (G : 𝓢(ℝ,ℂ)) (B : ℝ)
    (hs : Summable (fun h : ℤ => ‖mCoeff G B h‖))
    {c : ℕ} [NeZero c] (x : (ZMod c)ˣ) (n : ℤ) (d : ℕ) :
    Tendsto (fun S : Finset ℤ => ∑ h ∈ S, mCoeff G B h * mWave n x d h)
      atTop (𝓝 (hSum G B n c x d)) := by
  have h : Summable (fun h => mCoeff G B h * mWave n x d h) := by
    apply Summable.of_norm
    simpa only [norm_mul, mWave, Second.phase_eq,AddChar.norm_apply,mul_one] using hs
  have he : hSum G B n c x d = ∑' h, mCoeff G B h * mWave n x d h := by
    refine tsum_congr fun h => ?_
    by_cases hh : h = 0 <;> simp [mCoeff,mWave,hh]
  rw [he]
  exact h.hasSum

theorem mPart_lim (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) (hc : 0 < c)
    (hs : Summable (fun h : ℤ => ‖mCoeff (Separate.test (v*((d:ℝ)/K))) B h‖))
    (hs' : Summable (fun h : ℤ => ‖mCoeff (Separate.test (v*((d':ℝ)/K))) B h‖)) :
    Tendsto (mPart (mCoeff (Separate.test (v*((d:ℝ)/K))) B)
      (mCoeff (Separate.test (v*((d':ℝ)/K))) B) d d' ((L:ℤ)*t*f) c)
      atTop (𝓝 (inner L K t v B f c d d' 0)) := by
  let : NeZero c := ⟨hc.ne'⟩
  rw [inner_eq]
  simp only [Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul]
  conv => arg 1; ext S; rw [mPart_eq]
  exact tendsto_finsetSum _ fun x _ =>
    (mCoeff_lim _ _ hs x _ _).mul (mCoeff_lim _ _ hs' x _ _).star

end BB.SW613.First
end

end

/- MZeroDiv -/
section

/-! Common-divisor harmonic bound for the zero frequency in the first completion,
using `BB.Second.ramCap_harm` (`DualZeroBase`), `BB.Spectrum.Sel.budget_eventually`
(`SelSlow`), and `Goldbach.Dyadic2k.HighModulus.card_divisors_le_rpow`
(`Dyadic2kLitHighModulusGhClosure.Part005`). -/

open Finset Filter Goldbach.Dyadic2k.HighModulus BB.Second BB.Spectrum.Sel

noncomputable section
namespace BB.SW613.First

theorem ram_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {n Y : ℕ} {R S : ℝ},
      0 < n → Y ≤ H^10 → 1 ≤ R → 1 ≤ S → (n:ℝ) ≤ (H:ℝ)^50 * R * S →
      (∑ c ∈ Finset.Ioc 0 Y, BB.Second.ramCap 1 n c / c) ≤ (H:ℝ)^δ * R * S := by
  let η : ℝ := min 1 (δ / 100)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηδ : η ≤ δ / 100 := min_le_right _ _
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / η)
  have hBp' : (0 : ℝ) < B := lt_trans (by positivity) hB
  have hBp : 0 < B := by exact_mod_cast hBp'
  have hBinv : 1 / (B : ℝ) ≤ η :=
    (one_div_le_one_div_of_le (by positivity : 0 < 1 / η) hB.le).trans_eq (one_div_one_div η)
  let C : ℝ := (B : ℝ) ^ (2 ^ B : ℕ)
  have hC0 : 0 ≤ C := by positivity
  have hτ : ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (card_divisors_le_rpow B n hBp hn.ne').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hBinv) hC0)
  have ht : Tendsto (fun H : ℕ => (H : ℝ) ^ (2 * δ / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 * δ / 5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, budget_eventually δ hδ,
    ht.eventually (eventually_ge_atTop C)] with H hH1_nat hbud hCH
  intro n Y R S hn hY hR hS hn_le
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1_nat
  have hH0 : (0 : ℝ) < H := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hlog_nonneg : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have := Real.log_natCast_nonneg Y
    linarith
  have hlog : 1 + Real.log (Y : ℝ) ≤ (H : ℝ) ^ (δ / 10 : ℝ) := by
    rcases (Nat.zero_le Y).eq_or_lt with hY0 | hYp
    · rw [← hY0, Nat.cast_zero, Real.log_zero]
      linarith [hbud.const]
    · refine le_trans ?_ hbud.log
      have hY2 : Y ≤ 2 * H^10 := by omega
      gcongr
  have hn_rpow : (n : ℝ) ^ η ≤ (H : ℝ) ^ (δ / 2 : ℝ) * R * S := by
    have h1 : (n : ℝ) ^ η ≤ ((H : ℝ)^50 * R * S) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le hη.le
    rw [Real.mul_rpow (by positivity) hS0, Real.mul_rpow (by positivity) hR0] at h1
    have hH_pow : ((H : ℝ)^50) ^ η ≤ (H : ℝ) ^ (δ / 2 : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg H)]
      apply Real.rpow_le_rpow_of_exponent_le hH1
      push_cast
      linarith
    have hR_pow : R ^ η ≤ R :=
      (Real.rpow_le_rpow_of_exponent_le hR hη1).trans_eq (Real.rpow_one R)
    have hS_pow : S ^ η ≤ S :=
      (Real.rpow_le_rpow_of_exponent_le hS hη1).trans_eq (Real.rpow_one S)
    exact h1.trans (mul_le_mul (mul_le_mul hH_pow hR_pow (by positivity) (by positivity))
      hS_pow (by positivity) (by positivity))
  have hdiv : (n.divisors.card : ℝ) ≤ (H : ℝ) ^ (2 * δ / 5 : ℝ) * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S) := by
    calc
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := hτ hn
      _ ≤ C * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S) :=
        mul_le_mul_of_nonneg_left hn_rpow hC0
      _ ≤ (H : ℝ) ^ (2 * δ / 5 : ℝ) * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S) :=
        mul_le_mul_of_nonneg_right hCH (by positivity)
  have harm := ramCap_harm 1 Y hn
  rw [Nat.gcd_one_right, Nat.cast_one, mul_one] at harm
  refine harm.trans ?_
  calc
    (n.divisors.card : ℝ) * (1 + Real.log (Y : ℝ))
      ≤ ((H : ℝ) ^ (2 * δ / 5 : ℝ) * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S)) * (H : ℝ) ^ (δ / 10 : ℝ) :=
        mul_le_mul hdiv hlog hlog_nonneg (by positivity)
    _ = ((H : ℝ) ^ (2 * δ / 5 : ℝ) * (H : ℝ) ^ (δ / 2 : ℝ) * (H : ℝ) ^ (δ / 10 : ℝ)) * R * S := by
        ring
    _ = (H : ℝ) ^ δ * R * S := by
        rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]
        congr 2
        congr 1
        ring

end BB.SW613.First
end

end

/- MZeroArith -/
section

/-! The diagonal frequencies are multiples of d / gcd(d,d').
Off the diagonal, the extra cubic power of decay pays for the size of
each signed frequency in the divisor estimate. -/

open Finset Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace BB.SW613.First

lemma roll_lower (B : ℝ) (h : ℤ) : 1 ≤ roll B h :=
  le_add_of_nonneg_right (abs_nonneg _)

lemma cap_nonneg (B : ℝ) (h : ℤ) : 0 ≤ cap B h := by
  unfold cap
  split <;> positivity

private lemma cap_upper (B : ℝ) (h : ℤ) : cap B h ≤ 1 := by
  rw [cap]
  split
  · exact zero_le_one
  have hr := roll_lower B h
  simpa using (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ hr) 2)

lemma caps {B : ℝ} (hB : 0 < B) : Summable (cap B) ∧ ∑' h, cap B h ≤ 2*B := by
  simpa using cap_sample hB (a:=1) one_pos

private lemma diag_dvd {d d' : ℕ} (hd : 0 < d) {h h' : ℤ}
    (he : (d':ℤ)*h = (d:ℤ)*h') : ((d / d.gcd d' : ℕ) : ℤ) ∣ h := by
  have hg := Nat.gcd_pos_of_pos_left d' hd
  rw [Int.natCast_dvd]
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d d'), Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')]
  exact ⟨h'.natAbs, by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using (congrArg Int.natAbs he)⟩

private lemma diag_bound {d d' : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B)
    (S : Finset ℤ) :
    (∑ h ∈ S, ∑ h' ∈ S, if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0) ≤
      2 * B * (d.gcd d' : ℝ) / d := by
  have hg := Nat.gcd_pos_of_pos_left d' hd
  have hdiv : 0 < d / d.gcd d' := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hg
  have hr : ((d / d.gcd d' : ℕ) : ℝ) * (d.gcd d' : ℝ) = d := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left d d')
  have hlim := cap_sample hB hdiv
  have he : 2 * B * (d.gcd d' : ℝ) / d = 2 * B / ((d / d.gcd d' : ℕ) : ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * B * hr
  rw [he]
  refine le_trans (sum_le_sum ?_) ((hlim.1.sum_le_tsum S (fun h _ => ?_)).trans hlim.2)
  · intro h _
    by_cases ht : ∃ h' ∈ S, (d':ℤ)*h = (d:ℤ)*h'
    · obtain ⟨k,hk,hk'⟩ := ht
      rw [sum_eq_single_of_mem k hk,ite_eq_left hk',ite_eq_left (diag_dvd hd hk')]
      intro l _ hne
      exact ite_eq_right (fun h₁ => hne (mul_left_cancel₀
        (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0) (h₁.symm.trans hk')))
    · rw [sum_eq_zero (fun h' hh => ite_eq_right (fun e => ht ⟨h',hh,e⟩))]
      split
      · exact cap_nonneg _ _
      exact le_rfl
  · split
    · exact cap_nonneg _ _
    exact le_rfl

private lemma size_bound {H L f d d' : ℕ} {t h h' : ℤ} {B : ℝ}
    (hH : 2 ≤ H) (hL : L ≤ H) (hf : f ≤ H^2)
    (hd : d ≤ 2*H^2) (hd' : d' ≤ 2*H^2) (ht : t = 1 ∨ t = -1)
    (hB : 0 < B) (hb : B ≤ (H:ℝ)^2) :
    (((L:ℤ)*t*f*((d':ℤ)*h-(d:ℤ)*h')).natAbs:ℝ) ≤
      (H:ℝ)^50 * roll B h * roll B h' := by
  have ht₁ : t.natAbs = 1 := by rcases ht with rfl|rfl <;> rfl
  have hp (z : ℤ) : (z.natAbs:ℝ) ≤ (H:ℝ)^2 * roll B z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans (roll_lower B z)))
    rw [roll,abs_div,abs_of_pos hB,mul_add,mul_div_cancel₀ _ hB.ne',mul_one]
    simpa using le_add_of_nonneg_left (a := |(z:ℝ)|) hB.le
  have hpow : 4 * (H:ℝ)^7 ≤ (H:ℝ)^50 := by
    have hh : 2 ≤ (H:ℝ) := by exact_mod_cast hH
    calc
      _ ≤ (H:ℝ)^2 * (H:ℝ)^7 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (H:ℝ)^9 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hcomb : (d':ℝ) * h.natAbs + (d:ℝ) * h'.natAbs ≤
      (2*(H:ℝ)^2) * ((H:ℝ)^2 * roll B h * roll B h') +
      (2*(H:ℝ)^2) * ((H:ℝ)^2 * roll B h * roll B h') := by
    have hs := roll_lower B h
    have hs' := roll_lower B h'
    refine add_le_add (mul_le_mul (by exact_mod_cast hd') ((hp h).trans ?_)
      (by positivity) (by positivity))
      (mul_le_mul (by exact_mod_cast hd) ((hp h').trans ?_) (by positivity) (by positivity))
    · exact le_mul_of_one_le_right (by positivity) hs'
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) hs
  have hl : (L:ℝ) ≤ H := by exact_mod_cast hL
  have hf' : (f:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hf
  simp only [Int.natAbs_mul,ht₁,Int.natAbs_natCast,mul_one,Nat.cast_mul]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (Int.natAbs_sub_le ((d':ℤ)*h) ((d:ℤ)*h'))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,Nat.cast_add] at he
  have := roll_lower B h
  have := roll_lower B h'
  refine le_trans (mul_le_mul (mul_le_mul hl hf' (by positivity) (by positivity))
    (he.trans hcomb) (by positivity) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity))
  exact le_of_eq (by ring)

private def levelSet (C d d' : ℕ) := (Icc 1 (8*C)).filter (fun c => c.Coprime (d*d'))

private def CorrBound (H : ℕ) (δ : ℝ) : Prop :=
  ∀ {n Y : ℕ} {R S : ℝ},
    0 < n → Y ≤ H^10 → 1 ≤ R → 1 ≤ S → (n:ℝ) ≤ (H:ℝ)^50 * R * S →
      (∑ c ∈ Ioc 0 Y, Second.ramCap 1 n c / c) ≤ (H:ℝ)^δ * R * S

private lemma kernel_sum {H L f C d d' : ℕ} {t : ℤ} {B δ : ℝ}
    (hc : CorrBound H δ) (hH : 2 ≤ H) (hL₀ : 0 < L) (hL : L ≤ H)
    (hf₀ : 0 < f) (hf : f ≤ H^2) (hC : C ≤ H^2)
    (hd : d ≤ 2*H^2) (hd' : d' ≤ 2*H^2) (ht : t = 1 ∨ t = -1)
    (hB : 0 < B) (hb : B ≤ (H:ℝ)^2) (h h' : ℤ) :
    (∑ c ∈ levelSet C d d', ‖mKernel c d d' ((L:ℤ)*t*f) h h'‖ / c) ≤
      (H:ℝ)^δ * roll B h * roll B h' +
        (if (d':ℤ)*h = (d:ℤ)*h' then 8*(C:ℝ) else 0) := by
  by_cases he : (d':ℤ)*h = (d:ℤ)*h'
  · rw [ite_eq_left he]
    have hsub : (levelSet C d d').card ≤ 8*C := by
      have := card_filter_le (Icc 1 (8*C)) (fun c => c.Coprime (d*d'))
      simpa [levelSet, Nat.card_Icc] using this
    have hd₁ := roll_lower B h
    have hd₂ := roll_lower B h'
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ ∑ _c ∈ levelSet C d d', (1:ℝ) := sum_le_sum fun c hc' =>
        div_le_one_of_le₀ (norm_mKernel _ _ _ _ _ _) (by positivity)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hsub
  rw [ite_eq_right he,add_zero]
  have hn : (L:ℤ)*t*f*((d':ℤ)*h-(d:ℤ)*h') ≠ 0 := by
    have ht₁ : t ≠ 0 := by omega
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr he)
  have hy : 8*C ≤ H^10 :=
    calc
      _ ≤ H^3 * H^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hH 3) hC
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hl := hc (Int.natAbs_pos.mpr hn) hy (roll_lower B h) (roll_lower B h')
    (size_bound hH hL hf hd hd' ht hB hb)
  refine le_trans (sum_le_sum fun c hc' =>
    div_le_div_of_nonneg_right (norm_mKernel_le
      (mem_Icc.mp (mem_filter.mp hc').1).1 (mem_filter.mp hc').2 hn)
      (by positivity)) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hl
  · exact fun c hc' => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hc').1)
  exact fun c _ _ => div_nonneg (Second.ramCap_nonneg ..) (by positivity)

private lemma diag_finite {d d' K : ℕ} {B : ℝ} (hB : 0 < B) (hK : 0 < K) (hd : K ≤ d)
    (S : Finset ℤ) :
    (∑ h ∈ S, ∑ h' ∈ S, if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0) ≤
      2 * B * (d.gcd d' : ℝ) / K :=
  (diag_bound (hK.trans_le hd) hB S).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd))

private lemma row {M δ B : ℝ} {H C d d' : ℕ} (hM : 0 ≤ M)
    (U V : ℤ → ℂ) (hu : ∀ h, ‖U h‖ * roll B h ≤ M * cap B h)
    (hv : ∀ h, ‖V h‖ * roll B h ≤ M * cap B h) (h h' : ℤ) :
    ‖U h‖ * ‖V h'‖ * ((H:ℝ)^δ * roll B h * roll B h' +
      (if (d':ℤ)*h = (d:ℤ)*h' then 8*(C:ℝ) else 0)) ≤
    M^2 * ((H:ℝ)^δ * (cap B h * cap B h') +
      (8*(C:ℝ)) * (if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0)) := by
  rw [mul_add,mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ = (H:ℝ)^δ * ((‖U h‖ * roll B h) * (‖V h'‖ * roll B h')) := by ring
      _ ≤ (H:ℝ)^δ * ((M * cap B h) * (M * cap B h')) := by
        have := cap_nonneg B h
        have := roll_lower B h'
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hu h) (hv h') (by positivity)
          (by positivity)) (by positivity)
      _ = _ := by ring
  split
  · have huu := (le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h)).trans (hu h)
    have hvv := ((le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h')).trans
      (hv h')).trans (mul_le_of_le_one_right hM (cap_upper B h'))
    have := cap_nonneg B h
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul huu hvv (by positivity) (by positivity)) (by positivity)) ?_
    exact le_of_eq (by ring)
  simp

private lemma finite_reorder (U V : ℤ → ℂ) (C d d' : ℕ) (n : ℤ) (S : Finset ℤ) :
    (∑ c ∈ levelSet C d d', ‖mPart U V d d' n c S‖ / c) ≤
    ∑ h ∈ S, ∑ h' ∈ S,
      ‖U h‖ * ‖V h'‖ * (∑ c ∈ levelSet C d d', ‖mKernel c d d' n h h'‖ / c) := by
  simp only [mul_sum,mul_div_assoc']
  conv_rhs =>
    arg 2
    ext h
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [mPart]
  simp only [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,RCLike.norm_conj]

private lemma finite_sum {H K C d d' : ℕ} {δ M B : ℝ}
    (hK : 0 < K) (hd : K ≤ d) (hB : 0 < B) (S : Finset ℤ) :
    (∑ h ∈ S, ∑ h' ∈ S, M^2 * ((H:ℝ)^δ * (cap B h * cap B h') +
      (8*(C:ℝ)) * (if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0))) ≤
      M^2 * ((H:ℝ)^δ * ((2*B)*(2*B)) + 8*(C:ℝ)*(2*B*(d.gcd d':ℝ)/K)) := by
  have hcap : (∑ h ∈ S, cap B h) ≤ 2*B :=
    ((caps hB).1.sum_le_tsum _ (fun h _ => cap_nonneg _ _)).trans (caps hB).2
  have hnn : 0 ≤ ∑ h ∈ S, cap B h := sum_nonneg fun h _ => cap_nonneg _ _
  have hdiag := diag_finite (d':=d') hB hK hd S
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul hcap hcap hnn (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hdiag (by positivity))) (sq_nonneg _)

theorem m_finite (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L f C K d d' : ℕ} {t : ℤ} {B M : ℝ},
      0 < L → L ≤ H → 0 < f → f ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → d' ≤ 2*K → 0 ≤ M →
      ∀ U V : ℤ → ℂ, (∀ h, ‖U h‖ * roll B h ≤ M * cap B h) →
        (∀ h, ‖V h‖ * roll B h ≤ M * cap B h) →
        ∀ S : Finset ℤ, (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
          ‖mPart U V d d' ((L:ℤ)*t*f) c S‖ / c) ≤
            16 * M^2 * (H:ℝ)^δ * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  filter_upwards [ram_bound δ hδ,eventually_ge_atTop 2] with H hc hH
  intro L f C K d d' t B M hL₀ hL hf₀ hf hC hK₀ hK ht hB hb hd hd₁ hd₂ hM U V hu hv S
  refine (finite_reorder U V C d d' ((L:ℤ)*t*f) S).trans ?_
  refine le_trans ?_ (le_trans (finite_sum (d':=d') (C:=C) (H:=H) (δ:=δ) (M:=M) hK₀ hd hB S) ?_)
  · refine sum_le_sum fun h _ => sum_le_sum fun h' _ => ?_
    exact (mul_le_mul_of_nonneg_left
      (kernel_sum hc hH hL₀ hL hf₀ hf hC (hd₁.trans (Nat.mul_le_mul_left _ hK))
        (hd₂.trans (Nat.mul_le_mul_left _ hK)) ht hB hb h h') (by positivity)).trans
        (row hM U V hu hv h h')
  have hx := Real.one_le_rpow (show 1 ≤ (H:ℝ) by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have he := le_mul_of_one_le_left (by positivity : 0 ≤ M^2*(C:ℝ)*B*(d.gcd d':ℝ)/K) hx
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he, (by positivity : 0 ≤ M^2 * (H:ℝ)^δ * B^2)]

end BB.SW613.First
end

end

/- MZero -/
section

/-!
The zero dual frequency of the x completion. All signed frequencies of the
two inner Fourier transforms are retained except zero. The bound is valid
at every positive width B, even if B times the common divisor is below K.
-/

open Finset Filter
open scoped ComplexConjugate Topology FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

private lemma test_budget :
    ∃ D : ℝ, 0 < D ∧ ∀ (v B : ℝ) (K d : ℕ), 0 < K → K ≤ d → d ≤ 2*K →
      ∀ h : ℤ, ‖mCoeff (Separate.test (v*((d:ℝ)/K))) B h‖ * roll B h ≤
        D*(1+|v|)^3 * cap B h := by
  obtain ⟨D,hD,h⟩ := BB.First.test_decay 3
  refine ⟨D,hD,?_⟩
  intro v B K d hK hd hd' j
  by_cases hj : j = 0
  · simp [mCoeff,cap,hj]
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have he := h v ((d:ℝ)/K) ((one_le_div hk).mpr (by exact_mod_cast hd))
    ((div_le_iff₀ hk).mpr (by exact_mod_cast hd')) ((j:ℝ)/B)
  rw [mCoeff,ite_eq_right hj,cap,ite_eq_right hj,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by have := roll_lower B j; positivity),mul_assoc,← pow_succ']
  exact he

private lemma coeff_sum {B D : ℝ} (hB : 0 < B) {U : ℤ → ℂ}
    (hu : ∀ h, ‖U h‖ * roll B h ≤ D * cap B h) :
    Summable fun h => ‖U h‖ :=
  ((caps hB).1.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun h => (le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h)).trans (hu h))

private theorem zero_one (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L f C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → 0 < f → f ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t v B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  obtain ⟨D,hD,h⟩ := test_budget
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [m_finite (δ/2) hh,ht.eventually_ge_atTop (16 * D^2),
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L f C K t v B d d' hl hL hf hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  have hu := h v B K d hk hd hd₁
  have hv := h v B K d' hk hd' hd₂
  have hfin := h₁ hl hL hf hF hC hk hK hsign hB hb hd hd₁ hd₂
    (by positivity : 0 ≤ D*(1+|v|)^3) _ _ hu hv
  let U := mCoeff (Separate.test (v*((d:ℝ)/K))) B
  let V := mCoeff (Separate.test (v*((d':ℝ)/K))) B
  have hlim : Tendsto (fun S => ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
      ‖mPart U V d d' ((L:ℤ)*t*f) c S‖ / c) atTop
      (𝓝 (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t v B f c d d' 0‖ / c)) :=
    tendsto_finsetSum _ fun c hc => (mPart_lim L K t v B f c d d'
      (mem_Icc.mp (mem_filter.mp hc).1).1 (coeff_sum hB hu) (coeff_sum hB hv)).norm.div_const _
  refine le_trans (le_of_tendsto hlim (Eventually.of_forall hfin))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change 16 * D^2 ≤ (H:ℝ)^(δ/2) at h₂
  calc
    _ = (16 * D^2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by ring
    _ ≤ (H:ℝ)^(δ/2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by gcongr
    _ = _ := by
      rw [mul_comm _ ((1+|v|)^6),mul_assoc,← Real.rpow_add (by positivity : 0 < (H:ℝ)), add_halves]

theorem m_zero_inner (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → F ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t v B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * F * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  filter_upwards [zero_one δ hδ] with H hh
  intro L F C K t v B d d' hl hL hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  refine le_trans (sum_le_sum (s:=Icc 1 F) (fun f hf =>
    hh (v:=v) hl hL (mem_Icc.mp hf).1 ((mem_Icc.mp hf).2.trans hF)
      hC hk hK hsign hB hb hd hd₁ hd' hd₂)) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

theorem m_zero (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → F ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      ‖∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((0:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' 0)‖ ≤
          (1+|v|)^6 * (H:ℝ)^δ * ((C:ℝ)/K) * F * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  let D := ‖𝓕 (g₀:ℝ→ℂ) 0‖
  have hD : 0 ≤ D := norm_nonneg _
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [m_zero_inner (δ/2) hh,ht.eventually_ge_atTop D,
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L F C K t v B d d' hl hL hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  have hlim := h₁ (v:=v) hl hL hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hlim
    (by positivity : 0 ≤ (C:ℝ)/K * D)) ?_)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (w_norm_le_one _)).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      zero_mul, zero_div]
    unfold D
    exact le_of_eq (by ring)
  change D ≤ (H:ℝ)^(δ/2) at h₂
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (C:ℝ)/K)) (by positivity)) ?_
  rw [show (H:ℝ)^δ = (H:ℝ)^(δ/2) * (H:ℝ)^(δ/2) by
    rw [← Real.rpow_add (by positivity : 0 < (H:ℝ)),add_halves]]
  exact le_of_eq (by ring)

end BB.SW613.First
end

end
end

section
/- FirstScale -/
section

/-!
The scales of the first completion. The inequalities use the integer
frequency length F and the full factor 10^7 in the physical comparison.
-/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.SW613.First
open BB.SW613.Rates

structure Scales (H L F C K : ℕ) (B : ℝ) : Prop where
  lp : 0 < L
  lh : L ≤ H
  fp : 0 < F
  fh : F ≤ H
  kp : 0 < K
  kh : K ≤ H
  cp : 0 < C
  ch : C ≤ H
  bp : 0 < B
  bk : B ≤ K
  lo : (L:ℝ)*F*B ≤ 10^7*(C:ℝ)^2
  hi : (C:ℝ)^2 ≤ 2*10^8*L*F*B
  eb : 1 ≤ ((H:ℝ)^(1/10^9:ℝ))^100 * B
  mh : (⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K
  level : (2*(K:ℝ))^2 ≤ (H:ℝ)^(1/2:ℝ)
  diag : (H:ℝ)^(0.00014:ℝ)*F*B ≤ K
  dual : (K:ℝ)*Real.sqrt F ≤ (H:ℝ)^(0.24979:ℝ)
  cov : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C
  clo : (H:ℝ)^(0.4998:ℝ) ≤ C

private theorem balance {H M N Q R A K L : ℕ}
    (h : Fit H M N Q R A K) (hl : H ≤ 2*L) (hf : 0 < N/Q) :
    (H:ℝ)*(N/Q:ℕ)*((Q:ℝ)*R^2/M) ≤ 10^7*((N*R:ℕ):ℝ)^2 ∧
    ((N*R:ℕ):ℝ)^2 ≤ 2*10^8*L*(N/Q:ℕ)*((Q:ℝ)*R^2/M) := by
  have hm : (0:ℝ) < M := by exact_mod_cast h.mp
  have hf₁ : ((N/Q:ℕ):ℝ)*Q ≤ N := by exact_mod_cast Nat.div_mul_le_self N Q
  have hf₂ : (N:ℝ) ≤ 2*(N/Q:ℕ)*Q := by
    have h' := Nat.le_mul_of_pos_left Q hf
    have h'' := Nat.lt_div_mul_add (a:=N) h.qp
    exact_mod_cast (show N ≤ 2*(N/Q)*Q by rw [mul_assoc]; omega)
  have hl₁ : (H:ℝ) ≤ 10^7*M*N := by exact_mod_cast h.ml
  have hl₂ : (M:ℝ)*N ≤ 2*L := by exact_mod_cast h.mu.trans hl
  rw [← mul_div_assoc,div_le_iff₀ hm,← mul_div_assoc,le_div_iff₀ hm]
  push_cast
  constructor
  · calc
      _ = (H:ℝ)*(((N/Q:ℕ):ℝ)*Q)*(R:ℝ)^2 := by ring
      _ ≤ (10^7*(M:ℝ)*N)*N*(R:ℝ)^2 := by gcongr
      _ = _ := by ring
  · calc
      _ = ((M:ℝ)*N)*N*(R:ℝ)^2 := by ring
      _ ≤ (2*(L:ℝ))*(2*(N/Q:ℕ)*Q)*(R:ℝ)^2 := by gcongr
      _ = 4 * L * (N/Q:ℕ) * ((Q:ℝ)*R^2) := by ring
      _ ≤ _ := by gcongr; norm_num

private theorem diag_gain {H M N Q R A K : ℕ} [R6Large H]
    (h : Fit H M N Q R A K) {F : ℕ} {B : ℝ} (hb : 0 < B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*((N*R:ℕ):ℝ)^2) :
    (H:ℝ)^(0.00014:ℝ)*F*B ≤ K := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hc := (r6_up (H:=H) h.np).times (r6_up h.rp)
  have hu := (ht.times (hc.power 2)).of_le (show (0:ℝ) ≤ H*F*B by positivity)
    (by simpa only [Nat.cast_mul] using hbal)
  have hq : (H:ℝ)^(1:ℝ) ≤ H := by simp
  have ht' := ((r6_exact H 0.00014).times (hu.over hq)).raise
    (b:=r6Log H K) (by norm_num [r6ι]; linarith only [h.diag])
  have hpos : (0:ℝ) < H := r6_pos
  calc
    _ = (H:ℝ)^((0.00014:ℝ))*((H:ℝ)*F*B/H) := by field_simp
    _ ≤ _ := ht'.le.trans_eq (r6_log_eq h.kp)

private theorem cov_gain {H C F : ℕ} [R6Large H] {B : ℝ} (hb : 0 < B)
    (hf : 0 < F) (hmin : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*(C:ℝ)^2) :
    (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C ∧ (H:ℝ)^(0.4998:ℝ) ≤ C := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hs : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 10^7)
    have hu := (ht.times ((r6_exact H 0.4999).power 2)).raise
      (b:=1) (by norm_num [r6ι])
    calc
      _ = (10^7*((H:ℝ)^(0.4999:ℝ))^2) * (F*B) := by ring
      _ ≤ (H:ℝ) * (F*B) := mul_le_mul_of_nonneg_right
        (hu.le.trans_eq (Real.rpow_one _)) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact hbal
  have hmin' : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (F:ℝ)*B :=
    hmin.trans (le_mul_of_one_le_left hb.le (by exact_mod_cast hf))
  have hrt : (H:ℝ)^(-(0.0001:ℝ)) ≤ Real.sqrt ((F:ℝ)*B) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,← Real.rpow_add r6_pos]
    exact (r6_mono (by norm_num : -(0.0001:ℝ)+ -0.0001 ≤ -(1/10000000))).trans hmin'
  refine ⟨hs,le_trans ?_ hs⟩
  rw [show (0.4998:ℝ) = 0.4999 + -0.0001 by norm_num,Real.rpow_add r6_pos]
  exact mul_le_mul_of_nonneg_left hrt (by positivity)

theorem scales {H M N Q R A K L : ℕ} [hH : R6Large H]
    (h : Fit H M N Q R A K) (hl : H ≤ 2*L) (hu : L ≤ H)
    (hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M) :
    Scales H L (N/Q) (N*R) K ((Q:ℝ)*R^2/M) := by
  have hpos : (0:ℝ) < H := r6_pos
  have h₀ : 0 < H := by exact_mod_cast hpos
  have hKN := h.kp
  have hq : Q ≤ N := by
    have hq' := r6_mono (H:=H) (show r6Log H Q ≤ r6Log H N by linarith only [h.qhi])
    rw [r6_log_eq h.qp,r6_log_eq h.np] at hq'
    exact_mod_cast hq'
  have hf := Nat.div_pos hq h.qp
  have hb : 0 < (Q:ℝ)*R^2/M := (Real.rpow_pos_of_pos hpos _).trans_le hB
  obtain ⟨hbal,hhi⟩ := balance h hl hf
  have hdiag := diag_gain h hb hbal
  have hcov := cov_gain hb hf hB hbal
  have hBK : (Q:ℝ)*R^2/M ≤ K := by
    apply le_trans _ hdiag
    exact le_mul_of_one_le_left hb.le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hH.large.le (by norm_num)) (by exact_mod_cast hf))
  have hlev : r6Log H K ≤ 0.24979 := by linarith only [h.qhi,h.dual]
  have hku := (r6_up h.kp).raise (H:=H) hlev
  have hfu : R6Up H (N/Q:ℕ) (r6Log H N - r6Log H Q) := by
    refine ((r6_up h.np).over (r6_log_eq h.qp).le).of_le (by positivity) ?_
    rw [le_div_iff₀ (by exact_mod_cast h.qp : 0 < (Q:ℝ))]
    exact_mod_cast Nat.div_mul_le_self N Q
  have ht := (r6_up h.np).times (H:=H) (r6_up h.rp)
  refine ⟨by omega,hu,hf,(Nat.div_le_self _ _).trans
      ((Nat.le_mul_of_pos_left _ h.mp).trans h.mu),h.kp,?_,Nat.mul_pos h.np h.rp,?_,
      hb,hBK,?_,hhi,?_,?_,?_,hdiag,?_,hcov.1,hcov.2⟩
  · exact_mod_cast (hku.raise (b:=1) (by norm_num)).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast (ht.raise (b:=1) (by linarith only [h.total])).le.trans_eq (Real.rpow_one _)
  · exact le_trans (by gcongr) hbal
  · rw [Real.rpow_neg hpos.le,inv_le_iff_one_le_mul₀' (by positivity)] at hB
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num at hB ⊢
    exact hB
  · have h₁ : 1 ≤ (H:ℝ)^(1/10^9:ℝ) * K :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hH.large.le (by norm_num))
        (by exact_mod_cast h.kp)
    have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
    linarith only [h₁,h₂]
  · have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    exact (((htwo.times hku).power 2).raise (by norm_num [r6ι])).le
  · exact (((r6_up h.kp).times hfu.root).raise (by linarith only [h.dual])).le

namespace Scales
variable {H L F C K : ℕ} {B : ℝ} (s : Scales H L F C K B)
include s

theorem pos : 0 < H := s.lp.trans_le s.lh

theorem fh₂ : F ≤ H^2 := s.fh.trans (Nat.le_self_pow (by decide) _)

theorem kh₂ : K ≤ H^2 := s.kh.trans (Nat.le_self_pow (by decide) _)

theorem ch₂ : C ≤ H^2 := s.ch.trans (Nat.le_self_pow (by decide) _)

theorem bh₂ : B ≤ (H:ℝ)^2 := s.bk.trans (by exact_mod_cast s.kh₂)

theorem ch₃ : (C:ℝ) ≤ (H:ℝ)^3 := by
  exact_mod_cast s.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem level_of {r t : ℕ} (h : r*t ≤ (2*K)^2) :
    ((r*t:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := (by exact_mod_cast h : ((r*t:ℕ):ℝ) ≤
      (2*(K:ℝ))^2).trans s.level

end Scales
end BB.SW613.First
end

end

/- FirstPrice -/
section

/-! Uniform estimates for the separate terms in the first completion.
The factor C/K is outside each term except for the absolute tail. -/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.SW613.First

structure Price (H F C K γ : ℕ) (B : ℝ) : Prop where
  zero : (H:ℝ)^(1/100000:ℝ)*F*((C:ℝ)*B*γ/K+B^2) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  mixed : (H:ℝ)^(1/4+3/100000:ℝ)*Real.sqrt K*F*B ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  both : (H:ℝ)^(1/10^8:ℝ)*F*K ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ
  full : (H:ℝ)^(1/4+7/100000:ℝ)*F*K*Real.sqrt B*Real.sqrt γ ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  ram : (H:ℝ)^(7/100000:ℝ)*F*(B^2*γ/K+B) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  ram_plain : (H:ℝ)^(7/100000:ℝ)*F*B ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ
  tail : (H:ℝ)^(-(10:ℝ)) ≤ (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ)

variable {H L F C K : ℕ} {B : ℝ} [R6Large H]


private theorem small_terms (s : Scales H L F C K B) {γ : ℕ} {D δ : ℝ}
    (hδ : δ ≤ 7/100000)
    (h : D ≤ (C:ℝ)*B*γ/K + 2*((K:ℝ)^2*γ)) :
    (H:ℝ)^δ*F*D ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ := by
  have hk : (0:ℝ) < K := by exact_mod_cast s.kp
  have hd : (H:ℝ)^(0.00014:ℝ)*F*((C:ℝ)*B*γ/K) ≤ (C:ℝ)*γ := by
    rw [← mul_div_assoc,div_le_iff₀ hk]
    calc
      _ = ((H:ℝ)^(0.00014:ℝ)*F*B) * ((C:ℝ)*γ) := by ring
      _ ≤ (K:ℝ) * ((C:ℝ)*γ) := mul_le_mul_of_nonneg_right s.diag (by positivity)
      _ = _ := by ring
  have hsq : (H:ℝ)^(0.00014:ℝ)*F*((K:ℝ)^2*γ) ≤ (C:ℝ)*γ := by
    have ht := ((r6_exact H 0.00014).times ((r6_exact H 0.24979).power 2)).raise
      (b:=0.4998) (by norm_num)
    calc
      _ = (H:ℝ)^(0.00014:ℝ)*((K:ℝ)*Real.sqrt F)^2*γ := by
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        ring
      _ ≤ (H:ℝ)^(0.00014:ℝ)*((H:ℝ)^(0.24979:ℝ))^2*γ := by
        have := s.dual
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (ht.le.trans s.clo) (by positivity)
  have hsum : (H:ℝ)^(0.00014:ℝ)*F*D ≤ 3*((C:ℝ)*γ) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (H:ℝ)^(0.00014:ℝ)*F)).trans ?_
    linarith only [hd,hsq]
  have ht := ((r6_exact H (δ-0.00014)).times
    (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num))).raise
    (b:= -(3/100000:ℝ)) (by unfold r6ι; linarith only [hδ])
  calc
    _ = (H:ℝ)^(δ-0.00014) * ((H:ℝ)^(0.00014:ℝ)*F*D) := by
      rw [← mul_assoc,← mul_assoc,← Real.rpow_add r6_pos,sub_add_cancel]
    _ ≤ (H:ℝ)^(δ-0.00014) * (3*((C:ℝ)*γ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le (by positivity))
        (by positivity)

private theorem root_term (s : Scales H L F C K B) :
    (H:ℝ)^(1/4+7/100000:ℝ)*F*K*Real.sqrt B ≤ (H:ℝ)^(-(3/100000:ℝ))*C := by
  have ht := ((r6_exact H (1/4+7/100000)).times (r6_exact H 0.24979)).raise
    (b:= -(3/100000:ℝ)+0.4999) (by norm_num)
  calc
    _ = (H:ℝ)^(1/4+7/100000:ℝ)*((K:ℝ)*Real.sqrt F)*Real.sqrt ((F:ℝ)*B) := by
      rw [Real.sqrt_mul (by positivity)]
      rw [show ∀ u x y z : ℝ, u*(x*y)*(y*z) = u*y^2*x*z from
        fun _ _ _ _ => by ring,Real.sq_sqrt (by positivity)]
    _ ≤ (H:ℝ)^(1/4+7/100000:ℝ)*(H:ℝ)^(0.24979:ℝ)*Real.sqrt ((F:ℝ)*B) := by
      have := s.dual
      gcongr
    _ ≤ (H:ℝ)^(-(3/100000:ℝ)+0.4999)*Real.sqrt ((F:ℝ)*B) :=
      mul_le_mul_of_nonneg_right ht.le (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_add r6_pos,mul_assoc]
      exact mul_le_mul_of_nonneg_left s.cov (by positivity)

private theorem price_tail (s : Scales H L F C K B) (γ : ℕ) (hg : 0 < γ) :
    (H:ℝ)^(-(10:ℝ)) ≤ (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ) := by
  have hK : (0:ℝ) < K := by exact_mod_cast s.kp
  have hC : (1:ℝ) ≤ C := by exact_mod_cast s.cp
  have hG : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hp : (0:ℝ) < H := r6_pos
  have h₁ : (H:ℝ)^(-(1:ℝ)) ≤ (C:ℝ)/K := by
    rw [Real.rpow_neg hp.le,Real.rpow_one,← one_div]
    exact (one_div_le_one_div_of_le hK (by exact_mod_cast s.kh)).trans
      (div_le_div_of_nonneg_right hC hK.le)
  calc
    _ ≤ (H:ℝ)^(-(1:ℝ)+ -(3/100000)) := r6_mono (by norm_num)
    _ = (H:ℝ)^(-(1:ℝ))*((H:ℝ)^(-(3/100000:ℝ))*1*1) := by
      rw [Real.rpow_add hp,mul_one,mul_one]
    _ ≤ _ := by gcongr

theorem Scales.price (s : Scales H L F C K B) (γ : ℕ) (hg : 0 < γ) :
    Price H F C K γ B := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast s.kp
  have hγ : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hb := s.bp
  have hbk := s.bk
  have hpow : (K:ℝ) ≤ (K:ℝ)^2 :=
    le_self_pow₀ hk (by decide)
  have hbig : (K:ℝ)^2 ≤ (K:ℝ)^2*γ := le_mul_of_one_le_right (by positivity) hγ
  have hB₂ : B^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ hb.le hbk _
  have hfirst : (0:ℝ) ≤ C*B*γ/K := by positivity
  have hsecond : (0:ℝ) ≤ (K:ℝ)^2*γ := by positivity
  have hroot := root_term s
  refine ⟨small_terms s (by norm_num) ?_,?_,small_terms s (by norm_num) ?_,?_,
    small_terms s le_rfl ?_,small_terms s le_rfl ?_,price_tail s γ hg⟩
  · linarith only [hB₂,hbig,hsecond]
  · have hrt : Real.sqrt K*B ≤ (K:ℝ)*Real.sqrt B := by
      calc
        _ = Real.sqrt K * Real.sqrt B * Real.sqrt B := by
          rw [mul_assoc,Real.mul_self_sqrt hb.le]
        _ ≤ Real.sqrt K * Real.sqrt K * Real.sqrt B := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
    have hh := r6_mono (H:=H)
      (show (1/4+3/100000:ℝ) ≤ 1/4+7/100000 by norm_num)
    calc
      _ = (H:ℝ)^(1/4+3/100000:ℝ)*F*(Real.sqrt K*B) := by ring
      _ ≤ (H:ℝ)^(1/4+7/100000:ℝ)*F*((K:ℝ)*Real.sqrt B) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        exact hroot.trans (le_mul_of_one_le_right (by positivity) hγ)
  · linarith only [hpow,hbig,hfirst,hsecond]
  · have hrt : Real.sqrt γ ≤ γ :=
      (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ hγ (by decide))
    exact mul_le_mul hroot hrt (by positivity) (by positivity)
  · have hu : B^2*γ/K ≤ (K:ℝ)^2*γ := by
      exact (div_le_self (by positivity) hk).trans (mul_le_mul_of_nonneg_right hB₂
        (by positivity))
    linarith only [hu,hbk,hpow,hbig,hfirst]
  · linarith only [hbk,hpow,hbig,hfirst,hsecond]

end BB.SW613.First
end

end

/- ProfilePair -/
section

/-! Arithmetic and scale conditions when two odd squarefree factors are split
at their common divisor. -/
open Finset BB.Second BB.SW613.First
noncomputable section
namespace BB.Profile

variable {H A F C K : ℕ} {B : ℝ}

theorem pair_lengths613 (hH : 100 ≤ H) (h : Scales H A F C K B) :
    8*C ≤ H^3 ∧ ⌈10^10*(C:ℝ)/B⌉₊ ≤ H^10 ∧
      ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ ≤ H^10 := by
  have h₀ : 100 ≤ (H:ℝ) := by exact_mod_cast hH
  have h₁ : 1 ≤ (H:ℝ) := by linarith
  have hb := h.bp
  have hk : (K:ℝ) ≤ H := by exact_mod_cast h.kh
  have hc : (C:ℝ) ≤ H := by exact_mod_cast h.ch
  have hE : ((H:ℝ)^(1/10^9:ℝ))^100 ≤ (H:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le h₁
      (show (1/10^9:ℝ) * ↑(100:ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  refine ⟨?_, Nat.ceil_le.mpr ?_, Nat.ceil_le.mpr ?_⟩
  · calc
      8*C ≤ H*H := Nat.mul_le_mul (by omega) h.ch
      _ = H^2 := by ring
      _ ≤ H^3 := Nat.pow_le_pow_right (by omega) (by decide)
  · have hten : (10:ℝ)^10 ≤ (H:ℝ)^5 := by
      calc
        _ = (100:ℝ)^5 := by norm_num
        _ ≤ _ := by gcongr
    rw [Nat.cast_pow]
    calc
      _ ≤ 10^10*(C:ℝ)*((H:ℝ)^(1/10^9:ℝ))^100 := by
        rw [div_le_iff₀ hb,mul_assoc (10^10*(C:ℝ))]
        exact le_mul_of_one_le_right (by positivity) h.eb
      _ ≤ (H:ℝ)^5*H*H := by gcongr
      _ = (H:ℝ)^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  · rw [Nat.cast_pow]
    have he : (H:ℝ)^(1/10^9:ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le h₁
        (show (1/10^9:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    calc
      _ ≤ (H:ℝ)*H := by gcongr
      _ = (H:ℝ)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

theorem PacketData.of_pair613 {γ a b e u J : ℕ} (hH : 100 ≤ H)
    (h : Scales H A F C K B) (hg : 0 < γ) (hh : Odd (γ*a*b))
    (hc : A.Coprime (γ*a*b)) (hab : a.Coprime b) (hag : a.Coprime γ)
    (hsq : Squarefree a)
    (ha : K ≤ γ*a) (ha' : γ*a ≤ 2*K) (hb : K ≤ γ*b) (hb' : γ*b ≤ 2*K)
    (he : e ∈ Icc 1 (8*C)) (hu : u ∈ Icc 1 (8*C))
    (hcop : (e*u).Coprime (γ*a*b)) (hj : J ∈ a.divisors) :
    PacketData H A F ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ γ a b e u J (a/J) (γ*b*J)
      ⌈10^10*(C:ℝ)/B⌉₊ B C K := by
  have hd := (Nat.mem_divisors.mp hj).1
  have hj' := Nat.pos_of_mem_divisors hj
  have hr : a/J*J = a := Nat.div_mul_cancel hd
  have hp : a/J*(γ*b*J) = γ*a*b := by
    calc
      _ = γ*(a/J*J)*b := by ring
      _ = _ := by rw [hr]
  have hodd : Odd (a/J*(γ*b*J)) := hp.symm ▸ hh
  have hdiv : a/J ∣ a := Nat.div_dvd_of_dvd hd
  have hrc : (a/J).Coprime (γ*b*J) :=
    (((hag.mul_right hab).of_dvd_left hdiv).mul_right
      (Nat.coprime_of_squarefree_mul (by rw [hr]; exact hsq)))
  have hrecp : (a/J).Coprime e := by
    rw [←hp] at hcop
    exact (Nat.coprime_mul_iff_left.mp (hcop.coprime_mul_right.symm)).1
  have hl : ((γ*a*b:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
    refine le_trans ?_ h.level
    have hbb : b ≤ 2*K := (Nat.le_mul_of_pos_left _ hg).trans hb'
    rw [sq]
    exact_mod_cast Nat.mul_le_mul ha' hbb
  refine ⟨h.lp,h.lh,h.fp,h.fh,?_,?_,(mem_Icc.mp he).1,
    (mem_Icc.mp he).2.trans (pair_lengths613 hH h).1,(mem_Icc.mp hu).1,hj',hg,h.bp,
    h.bk,?_,?_,h.lo,h.hi,(Nat.odd_mul.mp hodd).1,(Nat.odd_mul.mp hodd).2,
    hrc,by rwa [hp],hrecp,by rwa [hp],hr,rfl,?_,?_,?_,?_,h.eb,h.mh,Nat.le_ceil _⟩
  · exact_mod_cast h.kp
  · exact_mod_cast h.kh
  · exact_mod_cast h.cp
  · exact_mod_cast h.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) H)
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb
  · exact_mod_cast hb'

theorem pair_scale613 {H A F C K d d' : ℕ} {B : ℝ} (hH : 100 ≤ H)
    (hSc : Scales H A F C K B)
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ A.Coprime d ∧ Squarefree d)
    (hd' : K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ A.Coprime d' ∧ Squarefree d') :
    let M := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
    ∃ γ a b Ymax : ℕ, γ = d.gcd d' ∧ γ*a = d ∧ γ*b = d' ∧
      Ymax = ⌈10^10*(C:ℝ)/B⌉₊ ∧
      0 < γ ∧ 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < F ∧ 0 < B ∧ 0 < (C:ℝ) ∧ 0 < (K:ℝ) ∧
      a.Coprime b ∧ a.Coprime γ ∧ Squarefree a ∧
      A ≤ H ∧ a ≤ H ∧ 8*C ≤ H^10 ∧ Ymax ≤ H^10 ∧ M ≤ H^10 ∧
      8*(C:ℝ) ≤ (↑(8*C:ℕ):ℝ) ∧ 10^10*(C:ℝ)/B ≤ Ymax ∧
      (∀ e ∈ Icc 1 (8*C), ∀ u ∈ Icc 1 (8*C), Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
          PacketData H A F M γ a b e u J (a/J) (γ*b*J) Ymax B C K) := by
  let γ := d.gcd d'
  let a := d / γ
  let b := d' / γ
  have hg : 0 < γ := Nat.gcd_pos_of_pos_left d' (hSc.kp.trans_le hd.1)
  have ha : γ*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')
  have hb : γ*b = d' := Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')
  have had : a ∣ d := ⟨γ,by rw [mul_comm,ha]⟩
  have hbd : b ∣ d' := ⟨γ,by rw [mul_comm,hb]⟩
  have hγa : a.Coprime γ :=
    (Nat.coprime_of_squarefree_mul (show Squarefree (γ*a) from ha.symm ▸ hd.2.2.2.2)).symm
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hsq : Squarefree a := Squarefree.squarefree_of_dvd had hd.2.2.2.2
  have hodd : Odd (γ*a*b) := by
    rw [ha]
    exact hd.2.2.1.mul (hd'.2.2.1.of_dvd_nat hbd)
  have hcop : A.Coprime (γ*a*b) := by
    rw [ha]
    exact hd.2.2.2.1.mul_right (hd'.2.2.2.1.of_dvd_right hbd)
  have hm : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hL : (2*K)^2 ≤ H := by
    have h := hSc.level.trans ((Real.rpow_le_rpow_of_exponent_le hm
      (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hdp := hSc.kp.trans_le hd.1
  have hdp' := hSc.kp.trans_le hd'.1
  have haH : a ≤ H :=
    (Nat.le_of_dvd hdp had).trans (hd.2.1.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) (2*K)).trans hL))
  obtain ⟨hc,hy,hm'⟩ := pair_lengths613 hH hSc
  dsimp only
  refine ⟨γ, a, b, ⌈10^10*(C:ℝ)/B⌉₊,rfl,ha,hb,rfl,hg,Nat.pos_of_dvd_of_pos had hdp,
    Nat.pos_of_dvd_of_pos hbd hdp',hSc.lp,hSc.fp,hSc.bp,?_,?_,hab,hγa,hsq,hSc.lh,haH,
    hc.trans (Nat.pow_le_pow_right (by omega) (by decide)),hy,hm',?_,Nat.le_ceil _,?_⟩
  · exact_mod_cast hSc.cp
  · exact_mod_cast hSc.kp
  · exact_mod_cast (le_refl (8*C))
  · intro e he u hu heu _ _ J hJ
    exact PacketData.of_pair613 hH hSc hg hodd hcop hab hγa hsq
      (by rw [ha]; exact hd.1) (by rw [ha]; exact hd.2.1)
      (by rw [hb]; exact hd'.1) (by rw [hb]; exact hd'.2.1) he hu heu hJ

end BB.Profile
end

end

/- FirstFull -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

open Filter
namespace BB.SW613.First


private theorem factor_cost {K d d' : ℕ} (hK : 0 < K) (hd : d ≤ 2*K) (hd' : d' ≤ 2*K)
    (v : ℝ) (n : ℕ) :
    (1 + |v * ((d:ℝ)/K)| + |v * ((d':ℝ)/K)|)^n ≤ 4^n * (1+|v|)^n := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [abs_mul,abs_mul v,abs_of_nonneg (show 0 ≤ (d:ℝ)/K by positivity),
    abs_of_nonneg (show 0 ≤ (d':ℝ)/K by positivity)]
  have hh : (d:ℝ)/K ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast hd)
  have hh' : (d':ℝ)/K ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast hd')
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg v),
    mul_le_mul_of_nonneg_left hh' (abs_nonneg v)]

theorem full_bound :
    ∃ n : ℕ, ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖fullOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
      4^n*((1+|v|)^n * ((H:ℝ)^(1/4+7/100000:ℝ) * F * K * Real.sqrt B * Real.sqrt (d.gcd d':ℕ))) := by
  obtain ⟨n,hn⟩ := Second.before_profile w (𝓕 g₀) w_support
  refine ⟨n,?_⟩
  filter_upwards [hn, eventually_ge_atTop 100] with H hh hH L F C K B t d d' s ht hd hd' v
  obtain ⟨γ,a,b,Ymax,hg,ha,hb,_,hγ,haP,hbP,hA,hF,hB,hC,hK,
    hab,hag,hsq,hAH,haH,hCH,hYH,hMH,h8,h10,hpacket⟩ := Profile.pair_scale613 hH s hd hd'
  have hY : 10^9 * ((8*C:ℕ):ℝ) / B ≤ Ymax :=
    (div_le_div_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) C]) hB.le).trans h10
  have hz := hh hγ haP hbP hA hF hB hC hK ht hab hag hsq hAH haH hCH hYH hMH h8 h10 hpacket
    (v*((d:ℝ)/K)) (v*((d':ℝ)/K))
  have hx := fullOpen_before L F C K t v hB γ a b ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊ Ymax hY
  rw [ha,hb] at hx
  rw [hx,← hg]
  refine hz.trans ?_
  have hcost := factor_cost s.kp hd.2.1 hd'.2.1 v n
  rw [show (0.00007:ℝ)=7/100000 by norm_num]
  apply le_trans _ (le_of_eq (show ((H:ℝ)^(1/4+7/100000:ℝ)*(4^n*(1+|v|)^n)*F*K*Real.sqrt B*Real.sqrt γ) = _ by ring))
  gcongr

end BB.SW613.First
end

end
end
