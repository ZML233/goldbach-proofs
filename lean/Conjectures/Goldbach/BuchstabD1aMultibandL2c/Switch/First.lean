import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Rates

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangSieveSbbSameBandPairLowerPremise.
Source modules: FirstLarge, FirstPoisson, HFullZero, MixDefs.
Short variable at most 0.334, combined exponent at most 0.613071,
dual exponent at most 0.24979. The profile construction and spectral
estimates are reused through the verified module.
-/

section
/- FirstDefs -/
section

/-!
Two fixed nonnegative smoothing functions for the first completion.
The construction adapts the test in Dyadic2kLitHighModulusGhClosure.Part012
(Goldbach-Proofs, revision 64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0).
-/

open Finset
open scoped ContDiff SchwartzMap
noncomputable section
namespace BB.SW613.First
open BB.SW613.Rates

section
open Set
def wReal (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (8 - x)

theorem wReal_mem_unit (x : ℝ) : wReal x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem wReal_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 4) : wReal x = 1 := by
  rw [wReal, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem wReal_support : Function.support wReal ⊆ Icc (1 / 2 : ℝ) 8 := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [wReal, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [wReal, Real.smoothTransition.zero_of_nonpos (by linarith : 8 - x ≤ 0), mul_zero])

theorem wReal_contDiff : ContDiff ℝ ∞ wReal :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

def w : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x => (wReal x : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hx => wReal_support (fun h => hx (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp wReal_contDiff)

theorem w_apply (x : ℝ) :
    w x = (wReal x : ℂ) := rfl

theorem w_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 4) : w x = 1 := by
  rw [w_apply, wReal_eq_one hx, Complex.ofReal_one]

theorem w_support : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8 :=
  fun _ hx => wReal_support (fun h => hx (by simp [w_apply, h]))

theorem w_norm_le_one (x : ℝ) : ‖w x‖ ≤ 1 := by
  rw [w_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wReal_mem_unit x).1]
  exact (wReal_mem_unit x).2

def gReal (x : ℝ) : ℝ :=
  Real.smoothTransition (8 * x - 1) * Real.smoothTransition (16 - x)

theorem gReal_mem_unit (x : ℝ) : gReal x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem gReal_eq_one {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 8) : gReal x = 1 := by
  rw [gReal, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem gReal_support : Function.support gReal ⊆ Icc (1 / 8 : ℝ) 16 := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [gReal, Real.smoothTransition.zero_of_nonpos (by linarith : 8 * x - 1 ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [gReal, Real.smoothTransition.zero_of_nonpos (by linarith : 16 - x ≤ 0), mul_zero])

theorem gReal_contDiff : ContDiff ℝ ∞ gReal :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

def g₀ : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x => (gReal x : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hx => gReal_support (fun h => hx (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp gReal_contDiff)

theorem g₀_apply (x : ℝ) :
    g₀ x = (gReal x : ℂ) := rfl

theorem g₀_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 8) : g₀ x = 1 := by
  rw [g₀_apply, gReal_eq_one hx, Complex.ofReal_one]

theorem g₀_support : Function.support (g₀ : ℝ → ℂ) ⊆ Set.Icc (1/8:ℝ) 16 :=
  fun _ hx => gReal_support (fun h => hx (by simp [g₀_apply, h]))

theorem g₀_norm_le_one (x : ℝ) : ‖g₀ x‖ ≤ 1 := by
  rw [g₀_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gReal_mem_unit x).1]
  exact (gReal_mem_unit x).2

end

def pair (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C), ∑ x ∈ Icc 1 (16*C),
    w ((c:ℝ)/C) * (g₀ ((x:ℝ)*K/C) *
      (pulse L K t v B f x c d * star (pulse L K t v B f x c d')))

def PairAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (d d' : ℕ),
    (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
    ‖pair L (N/Q) (N*R) K t v ((Q:ℝ)*R^2/M) d d'‖ ≤
      (1+|v|)^m * (H:ℝ)^(-(1/50000:ℝ)) *
        (((N*R:ℕ):ℝ)/K) * (N*R:ℕ) * (Nat.gcd d d':ℝ)

end BB.SW613.First
end

end

/- FirstLarge -/
section

/-!
Smoothing, the exact finite Gram expansion, and summation over the two
marked factors. The argument retains the gcd of the marked factors until
the last step.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section
namespace BB.SW613.First
open BB.SW613.Rates

private def smooth (L F C K : ℕ) (t : ℤ) (v B : ℝ) (S : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C), ∑ x ∈ Icc 1 (16*C),
    wReal ((c:ℝ)/C) * (gReal ((x:ℝ)*K/C) *
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2)

private theorem enlarge {L F V C K : ℕ} {t : ℤ} {v B : ℝ} {S : Finset ℕ} {b : ℕ → ℂ}
    (hC : 0 < C) (hK : 0 < K) (h₁ : C ≤ 4*V*K) (h₂ : V*K ≤ 2*C) :
    moment L F V C K t v B S b ≤ smooth L F C K t v B S b := by
  unfold moment smooth
  refine sum_le_sum fun f _ => ?_
  rw [sum_comm]
  have hc : (0:ℝ) < C := by positivity
  have hX : Ioc V (4*V) ⊆ Icc 1 (16*C) := by
    intro x hx
    rw [mem_Ioc] at hx
    have := Nat.le_mul_of_pos_right V hK
    rw [mem_Icc]
    omega
  refine le_trans (b := ∑ c ∈ Icc C (4*C), ∑ x ∈ Icc 1 (16*C),
    wReal ((c:ℝ)/C) * (gReal ((x:ℝ)*K/C) *
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2)) ?_ ?_
  · refine sum_le_sum fun c hc' => ?_
    have hw : wReal ((c:ℝ)/C) = 1 := by
      obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc'
      exact wReal_eq_one ⟨(one_le_div hc).mpr (by exact_mod_cast hc₁),
        (div_le_iff₀ hc).mpr (by exact_mod_cast hc₂)⟩
    simp only [hw,one_mul]
    refine le_trans (b := ∑ x ∈ Ioc V (4*V), gReal ((x:ℝ)*K/C) *
        ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2) ?_
      (sum_le_sum_of_subset_of_nonneg hX fun _ _ _ =>
        mul_nonneg (gReal_mem_unit _).1 (sq_nonneg _))
    apply le_of_eq
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxl,hxu⟩ := mem_Ioc.mp hx
    have hl : C ≤ 4*(x*K) := h₁.trans (by rw [mul_assoc]; gcongr)
    have hu : x*K ≤ 8*C := (Nat.mul_le_mul_right _ hxu).trans (by
      rw [mul_assoc]
      omega)
    have hg : gReal ((x:ℝ)*K/C) = 1 := by
      apply gReal_eq_one
      have hle : (C:ℝ) ≤ 4*((x:ℝ)*K) := by exact_mod_cast hl
      exact ⟨(le_div_iff₀ hc).mpr (by linarith), (div_le_iff₀ hc).mpr (by exact_mod_cast hu)⟩
    rw [hg,one_mul]
  · refine sum_le_sum_of_subset_of_nonneg (fun c hc' => ?_) (fun _ _ _ => ?_)
    · rw [mem_Icc] at hc' ⊢
      omega
    · exact sum_nonneg fun _ _ => mul_nonneg (wReal_mem_unit _).1
        (mul_nonneg (gReal_mem_unit _).1 (sq_nonneg _))

private theorem gram_point (S : Finset ℕ) (b p : ℕ → ℂ) (u z : ℝ) :
    ((wReal u * (gReal z * ‖∑ d ∈ S, b d * p d‖^2) : ℝ) : ℂ) =
      ∑ d ∈ S, ∑ d' ∈ S, b d * star (b d') *
        (w u * (g₀ z * (p d * star (p d')))) := by
  have hsq (y : ℂ) : ((‖y‖^2:ℝ):ℂ) = y * star y := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul,Complex.ofReal_mul,hsq,star_sum,sum_mul,← w_apply,← g₀_apply]
  simp only [mul_sum,star_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem collect (U S : Finset ℕ) (z : ℕ → ℕ → ℕ → ℂ) :
    (∑ x ∈ U, ∑ d ∈ S, ∑ e ∈ S, z x d e) =
      ∑ d ∈ S, ∑ e ∈ S, ∑ x ∈ U, z x d e := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem smooth_eq (L F C K : ℕ) (t : ℤ) (v B : ℝ) (S : Finset ℕ) (b : ℕ → ℂ) :
    (smooth L F C K t v B S b : ℂ) =
      ∑ d ∈ S, ∑ d' ∈ S, b d * star (b d') * pair L F C K t v B d d' := by
  unfold smooth
  simp only [Complex.ofReal_sum,gram_point]
  simp_rw [collect (Icc 1 (16*C)) S,collect (Icc 1 (8*C)) S,collect (Icc 1 F) S]
  simp only [pair,mul_sum]

theorem moment_le_pairs {L F V C K : ℕ} {t : ℤ} {v B : ℝ} {S : Finset ℕ} {b : ℕ → ℂ}
    (hC : 0 < C) (hK : 0 < K) (h₁ : C ≤ 4*V*K) (h₂ : V*K ≤ 2*C)
    (hb : ∀ d ∈ S, ‖b d‖ ≤ 1) :
    moment L F V C K t v B S b ≤ ∑ d ∈ S, ∑ d' ∈ S, ‖pair L F C K t v B d d'‖ := by
  refine (enlarge hC hK h₁ h₂).trans ?_
  rw [← Complex.ofReal_re (smooth ..),smooth_eq]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun d hd => (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  rw [norm_mul,norm_mul,norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hb d hd)).trans (hb e he))

private theorem gcd_total {K : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 (2*K)) :
    (∑ d ∈ S, ∑ e ∈ S, (Nat.gcd d e:ℝ)) ≤
      (2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ))) := by
  have h₀ : (∑ d ∈ Icc 1 (2*K), ∑ e ∈ Icc 1 (2*K), (Nat.gcd d e:ℝ)) ≤
      (2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ))) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sum_gcd_Icc_le_log (2*K)
  exact le_trans (sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _)
    ((sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      sum_nonneg fun _ _ => Nat.cast_nonneg _).trans h₀)

private theorem absorb :
    ∀ᶠ H : ℕ in atTop, ∀ K : ℕ, 0 < K → K ≤ H →
      16 * (1 + Real.log (2*(K:ℝ))) ≤ (H:ℝ)^(1/100000:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).bound
    (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [r6_large,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h]
    with H hH hlog K hK hk
  have h₁ : (64:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) := hH.small.trans
    (r6_mono (by norm_num [r6ι]))
  have h₂ : Real.log (K:ℝ) ≤ Real.log (H:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hk)
  have h₃ : Real.log (2:ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change ‖Real.log (H:ℝ)‖ ≤ (1/32:ℝ) * ‖(H:ℝ)^(1/100000:ℝ)‖ at hlog
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hlog
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith only [h₁,h₂,h₃,hlog]

private theorem combine {H K V C : ℕ} {Z : ℝ} (hH : 0 < (H:ℝ)) (hK : 0 < K)
    (hC : C ≤ 4*V*K) (hZ : 0 ≤ Z)
    (hlog : 16 * (1 + Real.log (2*(K:ℝ))) ≤ (H:ℝ)^(1/100000:ℝ)) :
    Z * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C *
        ((2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ)))) ≤
      Z * (H:ℝ)^(-(1/100000:ℝ)) * V * C * (K:ℝ)^2 := by
  have h' : (C:ℝ)/K ≤ 4*V :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hC)
  have hL : 0 ≤ 1 + Real.log (2*(K:ℝ)) := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*K)))
  calc
    _ ≤ Z * (H:ℝ)^(-(1/50000:ℝ)) * (4*V) * C *
        ((2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ)))) := by gcongr
    _ = Z * (H:ℝ)^(-(1/50000:ℝ)) * (16*(1 + Real.log (2*(K:ℝ)))) * V * C * (K:ℝ)^2 := by ring
    _ ≤ Z * (H:ℝ)^(-(1/50000:ℝ)) * (H:ℝ)^(1/100000:ℝ) * V * C * (K:ℝ)^2 := by gcongr
    _ = _ := by rw [mul_assoc Z,← Real.rpow_add hH]; norm_num

theorem large_of_pair : ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, PairAt H m → LargeAt H m := by
  filter_upwards [r6_large,absorb] with H hH hlog m hp
  intro M N Q R A K L h hl hu hB t ht v S b hs hb
  have hk : K ≤ H := by
    have hu' : R6Up H K 1 := (r6_up h.kp).raise (by linarith only [h.dual,h.qhi])
    exact_mod_cast hu'.le.trans_eq (Real.rpow_one _)
  have h₁ : N*R ≤ 4*(N*A)*K :=
    (Nat.mul_le_mul_left N h.ad.1).trans_eq (by ring)
  have h₂ : N*A*K ≤ 2*(N*R) := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left N h.ad.2).trans_eq (by ring)
  refine (moment_le_pairs (Nat.mul_pos h.np h.rp) h.kp h₁ h₂ hb).trans ?_
  refine (sum_le_sum fun d hd => sum_le_sum fun e he =>
    hp h hl hu hB t ht v d e (hs d hd) (hs e he)).trans ?_
  simp only [← mul_sum]
  have hs' : S ⊆ Icc 1 (2*K) :=
    fun d hd => mem_Icc.mpr ⟨h.kp.trans_le (hs d hd).1,(hs d hd).2.1⟩
  exact (mul_le_mul_of_nonneg_left (gcd_total hs') (by positivity)).trans
    (combine r6_pos h.kp h₁ (by positivity) (hlog K h.kp hk))

end BB.SW613.First
end

end
end

section
/- FirstPoissonDefs -/
section

/-! The two independent nonzero frequency factors of the first completion. -/

open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

def hSum (G : 𝓢(ℝ,ℂ)) (B : ℝ) (n : ℤ) (c : ℕ) [NeZero c] (x : (ZMod c)ˣ) (d : ℕ) : ℂ :=
  ∑' h : ℤ, if h = 0 then 0 else
    𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * Second.phase c (n*h) ((x.val.val:ℤ)*d)

def inner (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) (m : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      (hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c x d *
        star (hSum (Separate.test (v*((d':ℝ)/K))) B ((L:ℤ)*t*f) c x d'))
  else 0

theorem inner_eq (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) (m : ℤ) [NeZero c] :
    inner L K t v B f c d d' m =
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      (hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c x d *
        star (hSum (Separate.test (v*((d':ℝ)/K))) B ((L:ℤ)*t*f) c x d')) := by
  simp only [inner, dite_eq_left (NeZero.ne c)]

end BB.SW613.First
end

end

/- FirstPoissonSum -/
section

/-! The discrete transform of the unit-supported periodic weight and its summability. -/

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical
noncomputable section
namespace BB.SW613.First

def unitPair (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) [NeZero c] (x : ZMod c) : ℂ :=
  if hx : IsUnit x then
    hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c hx.unit d *
      star (hSum (Separate.test (v*((d':ℝ)/K))) B ((L:ℤ)*t*f) c hx.unit d')
  else 0

open private Goldbach.Dyadic2k.HighModulus.hbWide_stdAddChar_intCast from
  Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part013

private theorem sum_on_units {c : ℕ} [NeZero c] (U : ZMod c → ℂ)
    (hU : ∀ x, ¬ IsUnit x → U x = 0) (m : ℤ) :
    (∑ a ∈ range c, U a * crossCuspExp ((m:ℝ)*a/c)) =
      ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) * U x.val := by
  symm
  calc
    _ = ∑ a ∈ (range c).filter (fun a : ℕ => IsUnit (a:ZMod c)),
        U (a:ZMod c) * crossCuspExp ((m:ℝ)*a/c) := by
      refine sum_bij (fun x _ => x.val.val) ?_ ?_ ?_ ?_
      · intro x _
        exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), by
          rw [ZMod.natCast_zmod_val]
          exact x.isUnit⟩
      · intro x _ y _ h
        exact Units.ext (ZMod.val_injective c h)
      · intro a ha
        obtain ⟨ha,hu⟩ := mem_filter.mp ha
        exact ⟨hu.unit, mem_univ _, by rw [hu.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp ha)]⟩
      · intro x _
        have hχ := Goldbach.Dyadic2k.HighModulus.hbWide_stdAddChar_intCast c (m * (x.val.val:ℤ))
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
          Int.cast_natCast] at hχ
        rw [ZMod.natCast_zmod_val, hχ, mul_comm]
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro a ha h
      rw [hU _ (fun hu => h (mem_filter.mpr ⟨ha,hu⟩)), zero_mul]

theorem inner_transform (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) [NeZero c] (m : ℤ) :
    (∑ a ∈ range c, unitPair L K t v B f c d d' a * crossCuspExp ((m:ℝ)*a/c)) =
      inner L K t v B f c d d' m := by
  rw [sum_on_units _ (fun x hx => by simp [unitPair, hx]), inner_eq]
  refine sum_congr rfl fun x _ => ?_
  have hx : x.isUnit.unit = x := Units.ext x.isUnit.unit_spec
  simp only [unitPair, dite_eq_left x.isUnit, hx]

theorem summable_inner (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ)
    (hc : 0 < c) {V : ℝ} (hV : 0 < V) :
    Summable fun m : ℤ => ((V/c:ℝ):ℂ) * 𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*V/c) *
      inner L K t v B f c d d' m := by
  let : NeZero c := ⟨hc.ne'⟩
  simp_rw [← inner_transform, mul_sum]
  exact summable_sum fun a _ => Second.summable_lattice g₀ hc hV a (unitPair L K t v B f c d d' a)

end BB.SW613.First
end

end

/- FirstPoisson -/
section

/-! Poisson summation in the first variable, with separate nonzero frequency factors. -/

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical
noncomputable section
namespace BB.SW613.First

private theorem pulse_hSum (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d : ℕ) [NeZero c]
    (hx : IsUnit (x:ZMod c)) (hd : d.Coprime c) :
    Rates.pulse L K t v B f x c d =
      hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c hx.unit d := by
  have hxd : (x*d).Coprime c :=
    Nat.coprime_mul_iff_left.mpr ⟨(ZMod.isUnit_iff_coprime x c).mp hx,hd⟩
  simp only [Rates.pulse, ite_eq_left hxd, hSum, dispersionInversePhase_of_neZero, Second.phase_eq,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, IsUnit.unit_spec, Nat.cast_mul]

private theorem pulse_pair (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d d' : ℕ) [NeZero c]
    (hd : c.Coprime (d*d')) :
    Rates.pulse L K t v B f x c d * star (Rates.pulse L K t v B f x c d') =
      unitPair L K t v B f c d d' x := by
  by_cases hx : IsUnit (x:ZMod c)
  · obtain ⟨hd,hd'⟩ := Nat.coprime_mul_iff_left.mp hd.symm
    rw [unitPair, dite_eq_left hx, pulse_hSum L K t v B f x c d hx hd,
      pulse_hSum L K t v B f x c d' hx hd']
  · have hn : ¬ (x*d).Coprime c :=
      fun h => hx ((ZMod.isUnit_iff_coprime x c).mpr (Nat.coprime_mul_iff_left.mp h).1)
    rw [unitPair, dite_eq_right hx, Rates.pulse, ite_eq_right hn, zero_mul]

private theorem pulse_pair_zero (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d d' : ℕ)
    (hd : ¬ c.Coprime (d*d')) :
    Rates.pulse L K t v B f x c d * star (Rates.pulse L K t v B f x c d') = 0 := by
  by_cases hx : (x*d).Coprime c
  · have hx' : ¬ (x*d').Coprime c := by
      intro h
      exact hd (Nat.coprime_mul_iff_left.mpr
        ⟨(Nat.coprime_mul_iff_left.mp hx).2,(Nat.coprime_mul_iff_left.mp h).2⟩).symm
    simp only [Rates.pulse, ite_eq_right hx', star_zero, mul_zero]
  · rw [Rates.pulse, ite_eq_right hx, zero_mul]

private theorem g₀_zero_outside {C K : ℕ} (hC : 0 < C) (hK : 0 < K)
    (x : ℤ) (hx : x ∉ (Icc 1 (16*C)).image (Nat.cast : ℕ → ℤ)) :
    g₀ ((x:ℝ)/((C:ℝ)/K)) = 0 := by
  by_contra hn
  obtain ⟨hl,hu⟩ := g₀_support hn
  have hv : 0 < (C:ℝ)/K := by positivity
  have hlo := (le_div_iff₀ hv).mp hl
  have hi := (div_le_iff₀ hv).mp hu
  have hpos : (0:ℝ) < x := lt_of_lt_of_le (by positivity) hlo
  have hupp : (x:ℝ) ≤ 16 * C :=
    hi.trans (mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) (by exact_mod_cast hK)) (by norm_num))
  have hx₁ : (0 : ℤ) < x := by exact_mod_cast hpos
  have hx₂ : x ≤ (16:ℤ) * C := by exact_mod_cast hupp
  apply hx
  exact mem_image.mpr ⟨x.toNat, mem_Icc.mpr ⟨by omega,by omega⟩, Int.toNat_of_nonneg hx₁.le⟩

private theorem poisson_cell (L C K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ)
    (hC : 0 < C) (hK : 0 < K) (hc : 0 < c) (hd : c.Coprime (d*d')) :
    (∑ x ∈ Icc 1 (16*C), g₀ ((x:ℝ)*K/C) *
      (Rates.pulse L K t v B f x c d * star (Rates.pulse L K t v B f x c d'))) =
    ∑' m : ℤ, (((C:ℝ)/K/c:ℝ):ℂ) *
      𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' m := by
  let : NeZero c := ⟨hc.ne'⟩
  let U : ℤ → ℂ := fun x => unitPair L K t v B f c d d' (x:ZMod c)
  have hper : Function.Periodic U (c:ℤ) := by
    intro x
    simp [U]
  have hz (x : ℤ) (hx : x ∉ (Icc 1 (16*C)).image (Nat.cast : ℕ → ℤ)) :
      g₀ ((x:ℝ)/((C:ℝ)/K)) * U x = 0 := by
    rw [g₀_zero_outside hC hK x hx, zero_mul]
  have he := Second.poisson_periodic g₀ hc (by positivity : 0 < (C:ℝ)/K) U hper
    (summable_of_ne_finset_zero hz)
  rw [tsum_eq_sum hz, sum_image (Nat.cast_injective (R := ℤ)).injOn] at he
  simp only [U, Int.cast_natCast, div_div_eq_mul_div, inner_transform] at he
  simp_rw [pulse_pair L K t v B f _ c d d' hd]
  exact he

theorem pair_poisson (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' : ℕ) (hC : 0 < C) (hK : 0 < K) :
    pair L F C K t v B d d' =
      ∑ f ∈ Icc 1 F, ∑ c ∈ (Icc 1 (8*C)).filter (fun c => c.Coprime (d*d')),
        w ((c:ℝ)/C) * ∑' m : ℤ, (((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' m := by
  unfold pair
  refine sum_congr rfl fun f _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun c hc => ?_
  by_cases hd : c.Coprime (d*d')
  · rw [ite_eq_left hd, ← mul_sum, poisson_cell L C K t v B f c d d' hC hK (mem_Icc.mp hc).1 hd]
  · simp_rw [ite_eq_right hd, pulse_pair_zero L K t v B f _ c d d' hd, mul_zero, sum_const_zero]

theorem pair_poisson_outer (L F C K : ℕ) (t : ℤ) (v B : ℝ) (γ a b : ℕ) (hC : 0 < C) (hK : 0 < K) :
    pair L F C K t v B (γ*a) (γ*b) =
      ∑' m : ℤ, ∑ f ∈ Icc 1 F, ∑ c ∈ (Icc 1 (8*C)).filter (fun c => c.Coprime (γ*a*b)),
        w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c (γ*a) (γ*b) m) := by
  have hcop (c : ℕ) : c.Coprime (γ*a*(γ*b)) ↔ c.Coprime (γ*a*b) := by
    simp only [Nat.coprime_mul_iff_right]
    tauto
  rw [pair_poisson L F C K t v B (γ*a) (γ*b) hC hK]
  simp_rw [hcop]
  let S := (Icc 1 (8*C)).filter (fun c => c.Coprime (γ*a*b))
  let φ : ℕ → ℕ → ℤ → ℂ := fun f c m =>
    (((C:ℝ)/K/c:ℝ):ℂ) * 𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) *
      inner L K t v B f c (γ*a) (γ*b) m
  have hs (f c : ℕ) (hc : c ∈ S) :
      Summable (fun m => w ((c:ℝ)/C) * φ f c m) :=
    (summable_inner L K t v B f c (γ*a) (γ*b) (mem_Icc.mp (mem_filter.mp hc).1).1
      (by positivity : 0 < (C:ℝ)/K)).mul_left _
  have hf (f : ℕ) : Summable (fun m => ∑ c ∈ S, w ((c:ℝ)/C) * φ f c m) :=
    summable_sum (hs f)
  rw [Summable.tsum_finsetSum (fun f _ => hf f)]
  refine sum_congr rfl fun f _ => ?_
  rw [Summable.tsum_finsetSum (hs f)]
  exact sum_congr rfl fun _ _ => tsum_mul_left.symm

end BB.SW613.First
end

end
end

section
/- HFullDefs -/
section

/-! All frequencies, including the zero frequency in each factor. -/
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First
open BB.Second

def hFull (G : 𝓢(ℝ,ℂ)) (B : ℝ) (n : ℤ) (c : ℕ) [NeZero c] (x : (ZMod c)ˣ) (d : ℕ) : ℂ :=
  ∑' h : ℤ, 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * phase c (n*h) ((x.val.val:ℤ) * d)

def hBoth (G₁ G₂ : 𝓢(ℝ,ℂ)) (B : ℝ) (n m : ℤ) (c d d' : ℕ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c)*(x:ZMod c)) *
      hFull G₁ B n c x d * star (hFull G₂ B n c x d')
  else 0

end BB.SW613.First
end

end

/- HFullZero -/
section

/-! Restoring the missing zero frequency in one factor. -/

open Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First
open BB.Second

theorem hFull_summable (G : 𝓢(ℝ,ℂ)) {B : ℝ} (hB : 0 < B) (n : ℤ) (c : ℕ) [NeZero c]
    (x : (ZMod c)ˣ) (d : ℕ) :
    Summable (fun h : ℤ => 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * phase c (n*h) ((x.val.val:ℤ) * d)) := by
  have hscaled := (summable_schwartz_fourier_scaled G hB).mul_left (B:ℂ)
  simp only [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hB.ne', Complex.ofReal_one,
    one_mul] at hscaled
  apply Summable.of_norm_bounded hscaled.norm
  intro h
  have hu (z : ZMod c) : ‖ZMod.stdAddChar z‖ = 1 := (ZMod.toCircle _).norm_coe
  simp [phase_eq, hu]

theorem hFull_eq (G : 𝓢(ℝ,ℂ)) {B : ℝ} (hB : 0 < B) (n : ℤ) (c : ℕ) [NeZero c]
    (x : (ZMod c)ˣ) (d : ℕ) :
    hFull G B n c x d = hSum G B n c x d + 𝓕 (G : ℝ → ℂ) 0 := by
  let F (h : ℤ) := 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * phase c (n*h) ((x.val.val:ℤ)*d)
  let z (h : ℤ) := if h = 0 then 𝓕 (G : ℝ → ℂ) 0 else 0
  have hs : Summable z := summable_of_ne_finset_zero (s := {0}) (by simp [z]; tauto)
  have ht : (∑' h : ℤ, z h) = 𝓕 (G : ℝ → ℂ) 0 := by
    rw [tsum_eq_sum (s := {0}) (by simp [z]; tauto)]
    simp [z]
  have hz : F 0 = 𝓕 (G : ℝ → ℂ) 0 := by simp [F, phase_eq]
  have he : hSum G B n c x d = ∑' h : ℤ, (F h - z h) := by
    unfold hSum
    refine tsum_congr fun h => ?_
    by_cases hh : h = 0
    · simp only [hh, z, hz, ite_true, sub_self]
    · simp [F,z,hh]
  have hf : Summable F := hFull_summable G hB n c x d
  rw [he, hf.tsum_sub hs, ht, sub_add_cancel]
  rfl

end BB.SW613.First
end

end
end

section
/- MixDefs -/
section

/-! The mixed term, keeping the first nonzero frequency and setting
the second one to zero. Neither the factor C/K nor the Fourier value at
zero of the second test is included in these definitions. -/

open Finset BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

def Wc (C K c : ℕ) (m : ℤ) : ℂ :=
  w ((c:ℝ)/C) * 𝓕 (g₀ : ℝ → ℂ) ((m:ℝ)*C/(K*c)) / (c:ℂ)

def mixInner (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d : ℕ) (m : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c x d
  else 0

def mixOpen (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C),
    if c.Coprime d ∧ c.Coprime d' then
      ∑ m ∈ nz M₀, Wc C K c m * mixInner L K t v B f c d m
    else 0

def mixKlo (d c : ℕ) (m n : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      Second.phase c n ((x.val.val:ℤ)*d)
  else 0

def mixHat (K : ℕ) (v B : ℝ) (d : ℕ) (h : ℤ) : ℂ :=
  𝓕 (Separate.test (v*((d:ℝ)/K)) : ℝ → ℂ) ((h:ℝ)/B)

def mixCut (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ Y₀ : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C),
    if c.Coprime d ∧ c.Coprime d' then
      ∑ m ∈ nz M₀, Wc C K c m * ∑ h ∈ nz Y₀,
        mixHat K v B d h * mixKlo d c m ((L:ℤ)*t*f*h)
    else 0

def mixLine (C K d s : ℕ) (m n : ℤ) : ℂ :=
  ∑ y ∈ Icc 1 (8*C),
    if (s*y).Coprime d then Wc C K (s*y) m * mixKlo d (s*y) m n else 0

def mixCoeff (F K Y₀ d : ℕ) (v B : ℝ) (σ : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1*z.2 = n),
    mixHat K v B d (σ*z.2)

def mixPiece (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ) (τ σ : ℤ) : ℂ :=
  ∑ m ∈ Icc 1 M₀, ∑ n ∈ Icc 1 (F*Y₀),
    mixCoeff F K Y₀ d v B σ n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)

def mixDir (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
    mixHat K v B d h * mixLine C K d s m ((L:ℤ)*t*f*h)

def mixWeight (x μ h : ℝ) : ℂ :=
  w (x * Real.exp (-h)) * 𝓕 (g₀ : ℝ → ℂ) (μ / (x * Real.exp (-h)))

end BB.SW613.First

end

end
end
