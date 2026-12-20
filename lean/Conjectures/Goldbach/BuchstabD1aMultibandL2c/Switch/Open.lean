import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.First

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangSieveSbbSameBandPairLowerPremise.
Source modules: MZeroZeroPair, HFullOpen.
Short variable at most 0.334, combined exponent at most 0.613071,
dual exponent at most 0.24979. The profile construction and spectral
estimates are reused through the verified module.
-/

section
/- MCutInner -/
section

/-! Uniform majorants in the first completion. No growth in the fixed phases is needed. -/

open Finset Filter
open scoped SchwartzMap FourierTransform
noncomputable section
namespace BB.SW613.First

private theorem hsum_bound : ∃ A : ℝ, 0 < A ∧ ∀ {c : ℕ} [NeZero c] {B : ℝ}, 0 < B →
    ∀ (x : (ZMod c)ˣ) (n : ℤ) (d : ℕ) (v w : ℝ), 1 ≤ w → w ≤ 2 →
      ‖hSum (Separate.test (v*w)) B n c x d‖ ≤ A*(1+|v|)^2*(1+B)^2 := by
  obtain ⟨A,hA,h⟩ := BB.First.test_l1
  refine ⟨A,hA,?_⟩
  intro c _ B hB x n d v w hw hw'
  obtain ⟨hs,hle⟩ := h w hw hw' v B hB
  let F := fun h : ℤ => if h = 0 then (0 : ℂ) else
    𝓕 (Separate.test (v*w) : ℝ → ℂ) ((h:ℝ)/B) * Second.phase c (n*h) ((x.val.val:ℤ)*d)
  have hf (m : ℤ) : ‖F m‖ ≤ ‖𝓕 (Separate.test (v*w) : ℝ → ℂ) ((m:ℝ)/B)‖ := by
    unfold F
    split
    · simp
    · simp [Second.phase_eq, ZMod.stdAddChar_apply]
  have hsum := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hf
  exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hf hs).trans hle)

theorem inner_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ {K : ℕ} {B : ℝ} {d d' : ℕ},
      0 < K → 0 < B → K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      ∀ (L : ℕ) (t : ℤ) (v : ℝ) (f c : ℕ) (m : ℤ),
        ‖inner L K t v B f c d d' m‖ ≤ (c:ℝ) * (A*(1+|v|)^4*(1+B)^4) := by
  obtain ⟨A,hA,h⟩ := hsum_bound
  refine ⟨A^2, by positivity, ?_⟩
  intro K B d d' hK hB hd hd₁ hd' hd₁' L t v f c m
  by_cases hc : c = 0
  · simp [inner, hc]
  have : NeZero c := ⟨hc⟩
  have hr (n : ℕ) (hl : K ≤ n) (hu : n ≤ 2*K) : (1:ℝ) ≤ (n:ℝ)/K ∧ (n:ℝ)/K ≤ 2 := by
    rw [one_le_div (by positivity : (0:ℝ)<K), div_le_iff₀ (by positivity : (0:ℝ)<K)]
    exact_mod_cast And.intro hl hu
  have hh := hr d hd hd₁
  have hh' := hr d' hd' hd₁'
  rw [inner_eq]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => A^2*(1+|v|)^4*(1+B)^4) ?_).trans ?_)
  · intro x _
    rw [norm_mul, norm_mul, norm_star]
    have hn (z : ZMod c) : ‖ZMod.stdAddChar z‖ = 1 := by simp [ZMod.stdAddChar_apply]
    rw [hn, one_mul]
    exact (mul_le_mul (h hB x _ d v _ hh.1 hh.2) (h hB x _ d' v _ hh'.1 hh'.2)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) (by positivity)

def mode (L C K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) (m : ℤ) : ℂ :=
  (((C:ℝ)/K/c:ℝ):ℂ) * 𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) *
    inner L K t v B f c d d' m

theorem mode_tail (a : ℕ) : ∃ A : ℝ, 0 < A ∧
    ∀ {C K c M : ℕ} {R B : ℝ} {d d' : ℕ}, 0 < C → 0 < K → 0 < c → c ≤ 8*C →
      0 < R → R ≤ (M:ℝ)*((C:ℝ)/K/c) → 0 < B →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      ∀ (L : ℕ) (t : ℤ) (v : ℝ) (f : ℕ),
        ‖(∑' m, mode L C K t v B f c d d' m) -
          ∑ m ∈ Icc (-(M:ℤ)) M, mode L C K t v B f c d d' m‖ ≤
          A*(1+|v|)^4*(1+B)^4*C*K/R^a := by
  obtain ⟨A,hA,h⟩ := inner_bound
  obtain ⟨E,hE,he⟩ := BB.First.schwartz_decay g₀ (a+2)
  obtain ⟨G,hG,hg⟩ := BB.First.truncate_tsum
  refine ⟨G * E * A * 64, by positivity, ?_⟩
  intro C K c M R B d d' hC hK hc hc' hR hM hB hd hd₁ hd' hd₁' L t v f
  let u := (C:ℝ)/K/c
  let W := A*(1+|v|)^4*(1+B)^4
  have hu : 0 < u := by unfold u; positivity
  have hw : 0 < W := by unfold W; positivity
  have hf (m : ℤ) (_ : m ≠ 0) :
      ‖mode L C K t v B f c d d' m‖ * |(m:ℝ)*u|^(a+2) ≤ u * E * (c*W) := by
    rw [mode, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu,
      mul_div_assoc (m:ℝ) ((C:ℝ)/K) c]
    have h1 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) (a+2))
      (norm_nonneg _)).trans (he ((m:ℝ)*u))
    rw [mul_right_comm _ _ (|_ * u|^_), mul_assoc u]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hu.le)
      (h hK hB hd hd₁ hd' hd₁' L t v f c m) (norm_nonneg _) (by positivity)
  refine (hg a M u R (u * E * (c*W)) _ hu hR hM (by positivity) hf).2.trans ?_
  have hscale : (c:ℝ)/u ≤ 64*(C:ℝ)*K := by
    have hh : (c:ℝ)^2 ≤ (8*(C:ℝ))^2 := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hc') 2
    unfold u
    field_simp
    nlinarith
  calc
    _ = G*E*W*((c:ℝ)/u)/R^a := by field_simp
    _ ≤ G*E*W*(64*C*K)/R^a := by gcongr
    _ = _ := by unfold W; ring

end BB.SW613.First
end

end

/- MCut -/
section

/-! Truncate the first Poisson completion and separate its zero frequency. -/

open Finset Filter
open scoped SchwartzMap FourierTransform
noncomputable section
namespace BB.SW613.First

private theorem cut_price {a : ℕ} (ha : (1/10^9:ℝ) * (a:ℝ) = ((27:ℕ):ℝ))
    {X F C K B A : ℝ} (hX : 1 ≤ X) (hA : 0 ≤ A) (hAX : 128*A*8^a ≤ X)
    (hf' : F ≤ X^2) (hc : 0 ≤ C) (hc' : C ≤ X^2)
    (hk : 0 ≤ K) (hk' : K ≤ X^2) (hb : 0 ≤ B) (hb' : B ≤ X^2) (v : ℝ) :
    F * (8*C * (A*(1+|v|)^4*(1+B)^4*C*K/(X^(1/10^9:ℝ)/8)^a)) ≤
      (1+|v|)^4 * X^(-(10:ℝ)) := by
  have hx : 0 < X := by linarith
  have hh : 1 + B ≤ 2*X^2 := by linarith [one_le_pow₀ hX (n:=2)]
  rw [div_pow, ← Real.rpow_mul_natCast hx.le, ha, Real.rpow_natCast, Real.rpow_neg hx.le,
    show X^(10:ℝ) = X^(10:ℕ) by exact_mod_cast Real.rpow_natCast X 10]
  calc
    _ ≤ X^2 * (8*X^2 * (A*(1+|v|)^4*(2*X^2)^4*X^2*X^2/(X^27/8^a))) := by gcongr
    _ = 128*A*8^a * ((1+|v|)^4/X^11) := by field_simp; ring
    _ ≤ X * ((1+|v|)^4/X^11) := by gcongr
    _ = _ := by field_simp

private theorem cut_scale {K C c : ℕ} (hK : 0 < K) (hc : 0 < c) (hc' : c ≤ 8*C)
    {X : ℝ} (hX : 0 ≤ X) :
    X/8 ≤ (⌈X * (K:ℝ)⌉₊ : ℝ)*((C:ℝ)/K/c) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have h : (c:ℝ) ≤ 8 * C := by exact_mod_cast hc'
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hX]

private theorem cut_split (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ : ℕ) :
    (∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
      w ((c:ℝ)/C) * ∑ m ∈ Icc (-(M₀:ℤ)) M₀, mode L C K t v B f c d d' m) =
      (∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((0:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' 0)) +
      ((C:ℂ)/K) * ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C),
        if c.Coprime d ∧ c.Coprime d' then
          ∑ m ∈ Second.nz M₀, Wc C K c m * inner L K t v B f c d d' m
        else 0 := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have h0 : (0:ℤ) ∈ Icc (-(M₀:ℤ)) M₀ := by simp
  simp only [Nat.coprime_mul_iff_right]
  split
  · rw [← add_sum_erase _ _ h0, mul_add, Second.nz]
    congr 1
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mode, Wc, show ((m:ℝ)*((C:ℝ)/K)/c) = (m:ℝ)*C/(K*c) by
      simp only [div_eq_mul_inv, mul_inv]; ring]
    push_cast
    ring
  · simp

theorem pair_cut :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      F ≤ H^2 → 0 < C → C ≤ H^2 → 0 < K → K ≤ H^2 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      ‖pair L F C K t v B d d' -
        ((∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
          w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
            𝓕 (g₀:ℝ→ℂ) ((0:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' 0)) +
        ((C:ℂ)/K) * ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C),
          if c.Coprime d ∧ c.Coprime d' then
            ∑ m ∈ Second.nz M₀, Wc C K c m * inner L K t v B f c d d' m
          else 0)‖ ≤ (1+|v|)^4 * (H:ℝ)^(-(10:ℝ)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (1/10^9:ℝ) * (a:ℝ) = ((27:ℕ):ℝ) :=
    ⟨27000000000, by norm_num⟩
  obtain ⟨A,hA,h⟩ := mode_tail a
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (128*A*8^a))]
    with H hH hAH
  intro L F C K t v B d d' hF hC hCH hK hKH hB hBH hd hdk hd' hdk' M₀
  rw [pair_poisson L F C K t v B d d' hC hK, ← cut_split]
  let R := (H:ℝ)^(1/10^9:ℝ)/8
  have hR : 0 < R := by unfold R; positivity
  let cost := A*(1+|v|)^4*(1+B)^4*C*K/R^a
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have hprice : (F:ℝ) * (8*C * cost) ≤ (1+|v|)^4*(H:ℝ)^(-(10:ℝ)) :=
    cut_price ha (by exact_mod_cast hH) hA.le hAH (by exact_mod_cast hF)
      (Nat.cast_nonneg C) (by exact_mod_cast hCH)
      (Nat.cast_nonneg K) (by exact_mod_cast hKH) hB.le hBH v
  refine le_trans ?_ hprice
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => 8*(C:ℝ)*cost) ?_).trans ?_)
  · intro f _
    rw [← sum_sub_distrib]
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => cost) ?_).trans ?_)
    · intro c hc
      obtain ⟨hc₀,hc₈⟩ := mem_Icc.mp (mem_filter.mp hc).1
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (w_norm_le_one _)).trans
        (h hC hK hc₀ hc₈ hR (cut_scale hK hc₀ hc₈ (by positivity)) hB hd hdk hd' hdk' L t v f)
    · rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hcost
      have hcard : (Icc 1 (8*C)).card = 8*C := by simp
      exact (Nat.cast_le.mpr (card_filter_le ..)).trans_eq (by rw [hcard]; push_cast; rfl)
  · simp

end BB.SW613.First
end

end

/- MZeroZeroDefs -/
section

/-! Restoring the constant modes after the nonzero Poisson cut. -/

open Finset BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

def hConst (K : ℕ) (v : ℝ) (d : ℕ) : ℂ :=
  𝓕 (Separate.test (v*((d:ℝ)/K)) : ℝ → ℂ) 0

def fullOpen (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C), if c.Coprime d ∧ c.Coprime d' then
    ∑ m ∈ nz M₀, Wc C K c m *
      hBoth (Separate.test (v*((d:ℝ)/K))) (Separate.test (v*((d':ℝ)/K)))
        B ((L:ℤ)*t*f) m c d d'
  else 0

def ram (m : ℤ) (c : ℕ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c)*x.val)
  else 0

def doubleZero (F C K : ℕ) (v : ℝ) (d d' M₀ : ℕ) : ℂ :=
  ∑ _f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C), if c.Coprime d ∧ c.Coprime d' then
    ∑ m ∈ nz M₀, Wc C K c m * (ram m c * hConst K v d * star (hConst K v d'))
  else 0

theorem hConst_bound : ∃ D : ℝ, 0 < D ∧ ∀ (K : ℕ) (v : ℝ) (d : ℕ), ‖hConst K v d‖ ≤ D := by
  obtain ⟨D,hD,h⟩ := Separate.weight_bound Separate.ψ 0
  refine ⟨D,hD,fun K v d => ?_⟩
  rw [hConst,Separate.test_fourier]
  simpa using h 1 (by norm_num) (0-v*((d:ℝ)/K))

end BB.SW613.First
end

end

/- MZeroZero -/
section

/-! Complete the two inner sums, reflect one mixed term and bound the
constant-constant term on the punctured interval by a Ramanujan sum. -/

open Finset BB.Second Filter MeasureTheory
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.WideZero
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

private theorem g₀_reflect (u : ℝ) :
    star (𝓕 (g₀ : ℝ → ℂ) (-u)) = 𝓕 (g₀ : ℝ → ℂ) u := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul,g₀_apply,map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I]
  simp

theorem Wc_reflect (C K c : ℕ) (m : ℤ) : star (Wc C K c (-m)) = Wc C K c m := by
  rw [Wc,Wc,Int.cast_neg,neg_mul,neg_div,star_div₀,star_natCast,star_mul,g₀_reflect,
    w_apply,Complex.star_def,Complex.conj_ofReal,mul_comm]

private theorem nz_reflect (M : ℕ) (f : ℤ → ℂ) :
    (∑ m ∈ nz M, f m) = ∑ m ∈ nz M, f (-m) := by
  have h : ∀ m ∈ nz M, -m ∈ nz M := by
    simp only [nz,mem_erase,mem_Icc]
    omega
  exact sum_bij' (fun m _ => -m) (fun m _ => -m) h h
    (fun m _ => neg_neg m) (fun m _ => neg_neg m) (fun m _ => by simp)

private theorem phase_reflect {c : ℕ} [NeZero c] (x : ZMod c) (m : ℤ) :
    star (ZMod.stdAddChar (((-m:ℤ):ZMod c)*x)) = ZMod.stdAddChar ((m:ZMod c)*x) := by
  rw [← starRingEnd_apply,← AddChar.map_neg_eq_conj,Int.cast_neg,neg_mul,neg_neg]

private theorem inner_full (L K : ℕ) (t : ℤ) (v : ℝ) {B : ℝ} (hB : 0 < B)
    (f c d d' : ℕ) [NeZero c] (m : ℤ) :
    inner L K t v B f c d d' m =
    hBoth (Separate.test (v*((d:ℝ)/K))) (Separate.test (v*((d':ℝ)/K)))
      B ((L:ℤ)*t*f) m c d d' -
      star (hConst K v d') * mixInner L K t v B f c d m -
      hConst K v d * star (mixInner L K t v B f c d' (-m)) -
      ram m c * hConst K v d * star (hConst K v d') := by
  simp only [inner_eq,hBoth,mixInner,ram,dite_eq_left (NeZero.ne c),star_sum,mul_sum,
    sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [hFull_eq _ hB,star_mul,phase_reflect,star_add,hConst]
  ring

theorem complete (L F C K : ℕ) (t : ℤ) (v : ℝ) {B : ℝ} (hB : 0 < B) (d d' M₀ : ℕ) :
    (∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C), if c.Coprime d ∧ c.Coprime d' then
      ∑ m ∈ nz M₀, Wc C K c m * inner L K t v B f c d d' m else 0) =
    fullOpen L F C K t v B d d' M₀ -
      star (hConst K v d') * mixOpen L F C K t v B d d' M₀ -
      hConst K v d * star (mixOpen L F C K t v B d' d M₀) -
      doubleZero F C K v d d' M₀ := by
  simp only [fullOpen,mixOpen,doubleZero,star_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro c hc
  have : NeZero c := ⟨(Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hc).1)⟩
  simp only [show c.Coprime d' ∧ c.Coprime d ↔ c.Coprime d ∧ c.Coprime d' from and_comm]
  by_cases h : c.Coprime d ∧ c.Coprime d'
  · simp only [ite_eq_left h]
    rw [nz_reflect M₀ (fun m => Wc C K c m * mixInner L K t v B f c d' m)]
    simp only [mul_sum,star_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    rw [inner_full L K t v hB,star_mul,Wc_reflect]
    ring
  simp [h]

private theorem ram_bound {m : ℤ} (hm : m ≠ 0) (c : ℕ) [NeZero c] :
    ‖ram m c‖ ≤ ramCap 1 m.natAbs c := by
  have he : ram m c = kloostermanSum c (m:ZMod c) 0 := by
    simp only [ram,dite_eq_left (NeZero.ne c),kloostermanSum,zero_mul,add_zero]
  rw [he,kloostermanSum_zero_eq_sum_natAbs_divisors c hm,ramCap]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [one_mul]
  by_cases hl : l ∣ c
  · simp only [ite_eq_left hl,norm_mul,Complex.norm_natCast,Complex.norm_intCast]
    have h : |(ArithmeticFunction.moebius (c/l):ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact mul_le_of_le_one_right (by positivity) h
  simp [hl]

theorem Wc_norm_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (C K c : ℕ) (m : ℤ), ‖Wc C K c m‖ ≤ D / c := by
  obtain ⟨D,hD,h⟩ := Separate.weight_bound g₀ 0
  refine ⟨D,hD,fun C K c m => ?_⟩
  rw [Wc,norm_div,norm_mul,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_left (norm_nonneg _) (w_norm_le_one _)).trans
    (by simpa using h 1 (by norm_num) ((m:ℝ)*C/(K*c)))

private theorem doubleZero_sum (F C K : ℕ) (v : ℝ) (d d' M : ℕ)
    {T U Q : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hW : ∀ c m, ‖Wc C K c m‖ ≤ T / c)
    (hξ : ∀ u, ‖hConst K v u‖ ≤ U)
    (hτ : ∀ i : ℕ, i ≤ M → (i.divisors.card:ℝ) ≤ Q)
    (hl : 1 + Real.log ((8*C:ℕ):ℝ) ≤ Q) :
    ‖doubleZero F C K v d d' M‖ ≤ F * ((T*U*U) * (2*(M:ℝ)*(Q*Q))) := by
  have he : (∑ m ∈ nz M, ∑ c ∈ Icc 1 (8*C), ramCap 1 m.natAbs c / (c:ℝ)) ≤
      2*(M:ℝ)*(Q*Q) := by
    rw [nz_abs_sum M (fun n => ∑ c ∈ Icc 1 (8*C), ramCap 1 n c / (c:ℝ)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (show (∑ _i ∈ Ioc 0 M, Q*Q) ≤ (M:ℝ)*(Q*Q) by simp)
    apply sum_le_sum
    intro i hi
    rw [show Icc 1 (8*C) = Ioc 0 (8*C) from Icc_succ_left_eq_Ioc 0 _]
    refine (ramCap_harm 1 (8*C) (mem_Ioc.mp hi).1).trans ?_
    rw [Nat.gcd_one_right,Nat.cast_one,mul_one]
    have ht := hτ i (mem_Ioc.mp hi).2
    have hq := le_trans (Nat.cast_nonneg _) ht
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ht hq)
  rw [sum_comm] at he
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((T*U*U) * (2*(M:ℝ)*(Q*Q))) ?_).trans_eq ?_
  · intro f _
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    rw [mul_sum]
    have : NeZero c := ⟨Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hc).1⟩
    by_cases h : c.Coprime d ∧ c.Coprime d'
    · rw [ite_eq_left h]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      rw [norm_mul,norm_mul,norm_mul,norm_star]
      have hg := ram_bound (mem_erase.mp hm).1 c
      calc
        _ ≤ T/c * (ramCap 1 m.natAbs c * U * U) :=
          mul_le_mul (hW c m) (mul_le_mul (mul_le_mul hg (hξ d)
            (norm_nonneg _) ((norm_nonneg _).trans hg)) (hξ d')
            (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hg) hU.le))
            (by positivity) (by positivity)
        _ = _ := by ring
    rw [ite_eq_right h,norm_zero]
    exact sum_nonneg fun m _ => mul_nonneg (by positivity)
      (div_nonneg (ramCap_nonneg ..) (Nat.cast_nonneg _))
  simp

theorem doubleZero_bound : ∀ᶠ H : ℕ in atTop,
    ∀ {C K : ℕ}, 1 ≤ C → C ≤ H^2 → 1 ≤ K → K ≤ H^2 →
    ∀ (F : ℕ) (v : ℝ) (d d' : ℕ),
    ‖doubleZero F C K v d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
      (H:ℝ)^(1/10^8:ℝ)*F*K := by
  obtain ⟨T,hT,hW⟩ := Wc_norm_bound
  obtain ⟨U,hU,hξ⟩ := hConst_bound
  have hQ : Tendsto (fun H : ℕ => (H:ℝ)^(1/10^9:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10^9)).comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ H : ℕ in atTop, Spectrum.Sel.Budget (H^10) ((H:ℝ)^(1/10^9:ℝ)) := by
    have h := Spectrum.Sel.budget_eventually (1/10^8) (by norm_num)
    have he : (1/10^8:ℝ)/10 = 1/10^9 := by norm_num
    rw [he] at h
    exact h
  filter_upwards [eventually_ge_atTop 4,hb,hQ.eventually (eventually_ge_atTop (4*T*U*U))]
    with H hh hx ha C K hc hc' hk hk' F v d d'
  let Q := (H:ℝ)^(1/10^9:ℝ)
  let M := ⌈Q*K⌉₊
  have hh₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hq : 1 ≤ Q := le_trans (by norm_num : (1:ℝ) ≤ 8) hx.const
  have hq' : Q ≤ (H:ℝ) := by
    exact (Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num : (1:ℝ)/10^9 ≤ 1)).trans_eq (Real.rpow_one _)
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hm : (M:ℝ) ≤ 2*Q*K := by
    have h₁ := one_le_mul_of_one_le_of_one_le hq hk₁
    have h₂ : (M:ℝ) < Q*K+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hτ : ∀ i : ℕ, i ≤ M → (i.divisors.card:ℝ) ≤ Q := by
    intro i hi
    apply hx.tau
    have hm' : M ≤ 2*H*K := by
      exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq' (by positivity)) (Nat.cast_nonneg K))
    refine hi.trans (hm'.trans ?_)
    calc
      _ ≤ 2*H*H^2 := Nat.mul_le_mul_left _ hk'
      _ = 2*H^3 := by ring
      _ ≤ 4*H^(10*2) := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right (by omega) (by decide))
      _ = _ := by rw [pow_mul]
  have hl : 1 + Real.log ((8*C:ℕ):ℝ) ≤ Q := by
    refine le_trans (add_le_add_right (Real.log_le_log ?_ (Nat.cast_le.mpr ?_)) _) hx.log
    · positivity
    calc
      _ ≤ 2*H*H^2 := Nat.mul_le_mul (by omega) hc'
      _ = 2*H^3 := by ring
      _ ≤ 2*H^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have ht : Q^10 = (H:ℝ)^(1/10^8:ℝ) := by
    unfold Q
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine (doubleZero_sum F C K v d d' M hT hU (hW C K) (hξ K v) hτ hl).trans ?_
  calc
    _ ≤ (F:ℝ) * ((T*U*U) * (2*(2*Q*K)*(Q*Q))) := by gcongr
    _ = (4*T*U*U) * Q^3 * F * K := by ring
    _ ≤ Q * Q^3 * F * K := by gcongr
    _ = Q^4 * F * K := by ring
    _ ≤ Q^10 * F * K := by gcongr; norm_num
    _ = _ := by rw [ht]

end BB.SW613.First
end

end

/- MZeroZeroPair -/
section

/-! The first completion with both zero modes restored on the nonzero range. -/

open Finset Filter
open scoped FourierTransform
noncomputable section
namespace BB.SW613.First

theorem pair_complete :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      F ≤ H^2 → 0 < C → C ≤ H^2 → 0 < K → K ≤ H^2 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      ‖pair L F C K t v B d d' -
        ((∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
          w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
            𝓕 (g₀:ℝ→ℂ) ((0:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' 0)) +
        ((C:ℂ)/K) * (fullOpen L F C K t v B d d' M₀ -
          star (hConst K v d') * mixOpen L F C K t v B d d' M₀ -
          hConst K v d * star (mixOpen L F C K t v B d' d M₀) -
          doubleZero F C K v d d' M₀))‖ ≤ (1+|v|)^4 * (H:ℝ)^(-(10:ℝ)) := by
  filter_upwards [pair_cut] with H he L F C K t v B d d' hF hC hC' hK hK' hB hB' hd hd' hu hu'
  intro M₀
  rw [← complete L F C K t v hB d d' M₀]
  exact he hF hC hC' hK hK' hB hB' hd hd' hu hu'

end BB.SW613.First
end

end
end

section
/- HFullLattice -/
section

/-! Full-frequency Poisson inversion on one congruence class. -/

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap
noncomputable section

namespace BB.SW613.First
open BB.Second

private def residue {c : ℕ} (z : ZMod c) (t : ℤ) : ℂ :=
  if (t : ZMod c) = z then 1 else 0

private theorem residue_transform {c : ℕ} [NeZero c] (z : ZMod c) (h : ℤ) :
    (∑ a ∈ range c, residue z a * crossCuspExp ((h:ℝ)*a/c)) =
      ZMod.stdAddChar ((h:ZMod c)*z) := by
  rw [sum_eq_single_of_mem z.val (mem_range.mpr (ZMod.val_lt _))]
  · simp only [residue, Int.cast_natCast, ZMod.natCast_zmod_val, ite_true, one_mul]
    have ha (j : ℤ) : ZMod.stdAddChar (j : ZMod c) = crossCuspExp ((j:ℝ)/c) := by
      rw [ZMod.stdAddChar_coe, crossCuspExp, Complex.ofReal_div, Complex.ofReal_intCast,
        Complex.ofReal_natCast, ← mul_div_assoc]
    have hchar := ha (h*z.val)
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
      Int.cast_natCast] at hchar
    exact hchar.symm
  · intro a ha hn
    have he : (a : ZMod c) ≠ z := by
      intro h
      exact hn ((ZMod.val_natCast_of_lt (mem_range.mp ha)).symm.trans (congrArg ZMod.val h))
    simp [residue, he]

theorem hfull_lattice {c L : ℕ} [NeZero c] {B : ℝ} (hB : 0 < B)
    (hL : 10^9 * (c:ℝ) / B ≤ L) (G : 𝓢(ℝ,ℂ))
    (hs : Function.support (G : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (z : ZMod c) :
    (∑' h : ℤ, 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * ZMod.stdAddChar ((h:ZMod c)*z)) =
      (B:ℂ) * ∑ Y ∈ Icc (-(L:ℤ)) L, if (Y:ZMod c)=z then G (B*Y/c) else 0 := by
  have hc : 0 < c := NeZero.pos c
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have hper : Function.Periodic (residue z) (c:ℤ) := by
    intro t
    simp [residue]
  have hzero (Y : ℤ) (h : Y ∉ Icc (-(L:ℤ)) L) : G (B*Y/c) = 0 := by
    by_contra he
    obtain ⟨h₁,h₂⟩ := hs he
    have h₃ := (le_div_iff₀ hc').1 h₁
    have h₄ := (div_le_iff₀ hc').1 h₂
    have h₅ := (div_le_iff₀ hB).1 hL
    apply h
    rw [mem_Icc]
    have hy₁ : -(L:ℝ) ≤ Y := by apply le_of_mul_le_mul_left _ hB; linarith
    have hy₂ : (Y:ℝ) ≤ 0 := by apply le_of_mul_le_mul_left _ hB; linarith
    exact_mod_cast And.intro hy₁ (hy₂.trans (Nat.cast_nonneg (α := ℝ) L))
  have hsc (Y : ℤ) : (Y:ℝ) / (c/B) = B*Y/c := by field_simp
  have hz (Y : ℤ) (h : Y ∉ Icc (-(L:ℤ)) L) :
      G ((Y:ℝ)/(c/B)) * residue z Y = 0 := by rw [hsc, hzero Y h, zero_mul]
  have he := poisson_periodic G hc (div_pos hc' hB) _ hper (summable_of_ne_finset_zero hz)
  rw [tsum_eq_sum hz] at he
  have ha (h : ℤ) : (h:ℝ)*(c/B)/c = h/B := by field_simp
  simp only [hsc, ha, residue_transform, show ((c:ℝ)/B)/c = B⁻¹ by field_simp] at he
  calc
    _ = (B:ℂ) * ∑' h : ℤ, ((B⁻¹:ℝ):ℂ) * 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) *
        ZMod.stdAddChar ((h:ZMod c)*z) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun h => ?_
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hB.ne',
        Complex.ofReal_one, one_mul]
    _ = _ := by
      rw [← he]
      simp [residue]

end BB.SW613.First
end

end

/- HFull -/
section

/-! Both frequency completions, with neither zero frequency discarded. -/

open Finset
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First
open BB.Second

theorem hfull_unit {c d L : ℕ} [NeZero c] (hcd : c.Coprime d)
    {B : ℝ} (hB : 0 < B) (hL : 10^9 * (c:ℝ) / B ≤ L) (G : 𝓢(ℝ,ℂ))
    (hs : Function.support (G : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (n : ℤ) (x : (ZMod c)ˣ) :
    hFull G B n c x d =
      (B:ℂ) * ∑ Z ∈ Icc (-(L:ℤ)) L,
        if (d:ZMod c)*(Z:ZMod c)*(x:ZMod c)=(n:ZMod c) then G (B*Z/c) else 0 := by

  let D := (x:ZMod c) * (d:ZMod c)
  have hD : IsUnit D := x.isUnit.mul ((ZMod.isUnit_iff_coprime _ _).mpr hcd.symm)
  have hi := ZMod.mul_inv_of_unit _ hD
  have hp (h : ℤ) : phase c (n*h) ((x.val.val:ℤ)*d) =
      ZMod.stdAddChar ((h:ZMod c)*((n:ZMod c)*D⁻¹)) := by
    rw [phase_eq, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    change ZMod.stdAddChar ((n:ZMod c)*(h:ZMod c)*D⁻¹) = _
    rw [mul_comm (n:ZMod c), mul_assoc]
  have he (Z : ℤ) : (Z:ZMod c) = (n:ZMod c)*D⁻¹ ↔
      (d:ZMod c)*(Z:ZMod c)*(x:ZMod c)=(n:ZMod c) := by
    rw [show (d:ZMod c)*(Z:ZMod c)*(x:ZMod c)=(Z:ZMod c)*D by unfold D; ring]
    constructor
    · intro h
      rw [h, mul_assoc, mul_comm D⁻¹, hi, mul_one]
    · intro h
      rw [← h, mul_assoc, hi, mul_one]
  unfold hFull
  simp_rw [hp]
  rw [hfull_lattice hB hL G hs]
  simp_rw [he]

private theorem sum_rotate {α β : Type} (I : Finset α) (J : Finset β)
    (f : β → β → α → ℂ) :
    (∑ y ∈ J, ∑ z ∈ J, ∑ x ∈ I, f y z x) =
      ∑ x ∈ I, ∑ y ∈ J, ∑ z ∈ J, f y z x := by
  rw [sum_comm (s := I)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem hfull_cell {γ a b c L : ℕ} (hc : 0 < c) (hcop : c.Coprime (γ*a*b))
    {B : ℝ} (hB : 0 < B) (hL : 10^9 * (c:ℝ) / B ≤ L) (G₁ G₂ : 𝓢(ℝ,ℂ))
    (hs₁ : Function.support (G₁ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (hs₂ : Function.support (G₂ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (n m : ℤ) :
    hBoth G₁ G₂ B n m c (γ*a) (γ*b) =
      (B:ℂ)^2 * ∑ Y ∈ Icc (-(L:ℤ)) L, ∑ Z ∈ Icc (-(L:ℤ)) L,
        G₁ (B*Z/c) * star (G₂ (B*Y/c)) * cell γ a b c n m Y Z := by

  let : NeZero c := ⟨hc.ne'⟩
  have h₁ := (Nat.coprime_mul_iff_right.mp hcop).1
  have h₂ : c.Coprime (γ*b) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_right.mp h₁).1,(Nat.coprime_mul_iff_right.mp hcop).2⟩
  simp only [hBoth, cell, dite_eq_left hc.ne', mul_sum]
  rw [sum_rotate univ (Icc (-(L:ℤ)) L)]
  refine sum_congr rfl fun x _ => ?_
  rw [hfull_unit h₁ hB hL G₁ hs₁, hfull_unit h₂ hB hL G₂ hs₂]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun Z _ => ?_
  split_ifs <;> simp_all
  ring

theorem hfull_before (γ a b C₀ L : ℕ) {B : ℝ} (hB : 0 < B)
    (hL : 10^9 * (C₀:ℝ) / B ≤ L) (G₁ G₂ : 𝓢(ℝ,ℂ))
    (hs₁ : Function.support (G₁ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (hs₂ : Function.support (G₂ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (w g : ℝ → ℂ) (C K : ℝ) (f : ℕ) (n m : ℤ) :
    (∑ c ∈ Icc 1 C₀, if c.Coprime (γ*a*b) then
      w (c/C) * g (m*C/(K*c)) / (c:ℂ) * hBoth G₁ G₂ B n m c (γ*a) (γ*b)
    else 0) = (B:ℂ)^2 * before γ a b C₀ L n m (dualWeight w g G₁ G₂ B C K f m) := by
  rw [before, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  split
  next hcop =>
    have hc₁ : 0 < c := (mem_Icc.mp hc).1
    have hc₂ : (c:ℝ) ≤ C₀ := by exact_mod_cast (mem_Icc.mp hc).2
    have hly : 10^9 * (c:ℝ) / B ≤ L := le_trans (by gcongr) hL
    rw [hfull_cell hc₁ hcop hB hly G₁ G₂ hs₁ hs₂]
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [dualWeight]
    ring
  next => rw [mul_zero]

end BB.SW613.First
end

end

/- HFullOpen -/
section

/-! Exchange the finite modulus sum and the nonzero dual modes.
This gives the input for the second modulus switch. -/

open Finset BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

theorem fullOpen_before (L F C K : ℕ) (t : ℤ) (v : ℝ) {B : ℝ} (hB : 0 < B)
    (γ a b M₀ Y₀ : ℕ) (hY : 10^9 * ((8*C:ℕ):ℝ) / B ≤ Y₀) :
    fullOpen L F C K t v B (γ*a) (γ*b) M₀ =
      (B:ℂ)^2 * ∑ f ∈ Icc 1 F, ∑ m ∈ nz M₀,
        before γ a b (8*C) Y₀ (t*L*f) m
          (dualWeight w (𝓕 (g₀ : ℝ → ℂ))
            (Separate.test (v*(((γ*a:ℕ):ℝ)/K))) (Separate.test (v*(((γ*b:ℕ):ℝ)/K)))
            B C K f m) := by
  unfold fullOpen
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum]
  simp_rw [← hfull_before γ a b (8*C) Y₀ hB hY _ _
    (Separate.test_support _) (Separate.test_support _) w (𝓕 (g₀ : ℝ → ℂ)) C K f]
  rw [sum_comm (s := nz M₀)]
  refine sum_congr rfl fun c _ => ?_
  have hc : (c.Coprime (γ*a) ∧ c.Coprime (γ*b)) ↔ c.Coprime (γ*a*b) := by
    simp only [Nat.coprime_mul_iff_right]
    tauto
  simp only [hc, mul_comm (L:ℤ) t]
  simp [Wc]

end BB.SW613.First
end

end
end
