import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.First

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangSieveSbbSameBandPairLowerPremise.
Source modules: MixRange, MixBox, MixBound.
Short variable at most 0.334, combined exponent at most 0.613071,
dual exponent at most 0.24979. The profile construction and spectral
estimates are reused through the verified module.
-/

section
/- MixGeom -/
section

/-! Convert a single signed modulus sum to the spectral normalization.
The support of w makes the upper cutoff automatic. -/

open Finset BB.Second BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped FourierTransform
noncomputable section
namespace BB.SW613.First

def MixKloId : Prop :=
  ∀ {d s y : ℕ}, 0 < d → 0 < s → 0 < y →
    ∀ {τ : ℤ}, |τ| = 1 → ∀ (ε : ℤ) (m n : ℕ),
    (if (s*y).Coprime d then
       mixKlo d (s*y) (τ*m) (ε*n) / ((s*y:ℕ):ℂ) else 0) =
      (Real.sqrt d : ℂ) * geomTerm d s y (τ*ε) (fun _ => 1) m n

def mixTest (K : ℕ) (τ : ℤ) (M N : ℝ) (a : ℕ → ℂ) (m n : ℕ) (x : ℝ) :=
  a n * mixWeight (logRatio 1 m n M N) (((τ*m:ℤ):ℝ)/K) x

variable {C K d s L m n : ℕ} {τ ε : ℤ} {M N : ℝ}

private lemma mix_term (hkl : MixKloId) (hC : 0 < C) (hK : 0 < K)
    (hd : 0 < d) (hs : 0 < s) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hN : 0 < N) (hτ : |τ| = 1) (ε : ℤ)
    (a : ℕ → ℂ) {y : ℕ} (hy : 0 < y) :
    (Real.sqrt d:ℂ) * geomTerm d s y (τ*ε)
      (logTest (scaleD d s L M N ((C:ℝ)/s)) (mixTest K τ M N a m n)) m (L*n) =
      a n * (if (s*y).Coprime d then
        Wc C K (s*y) (τ*m) * mixKlo d (s*y) (τ*m) (ε*((L*n:ℕ):ℤ)) else 0) := by
  have hY : 0 < (C:ℝ)/s := by positivity
  have ht := ratio_exp hd hs hL hm hn hM hN hY hy 1
  rw [Int.cast_one,one_mul,div_div_eq_mul_div, mul_comm (y:ℝ), ← Nat.cast_mul] at ht
  rw [geomTerm_split,logTest,
    ite_eq_left (show 0 < argument d s y m (L*n) by unfold argument; positivity)]
  dsimp only [mixTest, mixWeight]
  rw [ht, mul_left_comm (Real.sqrt d:ℂ), ← hkl hd hs hy hτ]
  have hh : (((τ*m:ℤ):ℝ)/K)/(((s*y:ℕ):ℝ)/C) =
      ((τ*m:ℤ):ℝ)*C/(K*((s*y:ℕ):ℝ)) := by field_simp
  rw [hh]
  unfold Wc
  split <;> ring

lemma mix_geom (hkl : MixKloId) (hC : 0 < C) (hK : 0 < K)
    (hd : 0 < d) (hs : 0 < s) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hN : 0 < N) (hτ : |τ| = 1) (t σ : ℤ)
    (a : ℕ → ℂ) :
    a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n) =
      (Real.sqrt d:ℂ) * geom d s (τ*(t*σ))
        (logTest (scaleD d s L M N ((C:ℝ)/s)) (mixTest K τ M N a m n)) m (L*n) := by
  let Φ := logTest (scaleD d s L M N ((C:ℝ)/s)) (mixTest K τ M N a m n)
  have hx {y : ℕ} (hy : 0 < y) := mix_term hkl hC hK hd hs hL hm hn hM hN hτ (t*σ) a hy
  have he (y : ℕ) (hy : y ∉ Icc 1 (8*C)) :
      geomTerm d s y (τ*(t*σ)) Φ m (L*n) = 0 := by
    rcases y.eq_zero_or_pos with rfl | hy'
    · simp [geomTerm]
    have hys : 8*C < s*y :=
      (lt_of_not_ge fun h => hy (mem_Icc.mpr ⟨hy',h⟩)).trans_le (Nat.le_mul_of_pos_left _ hs)
    have hw : w (((s*y:ℕ):ℝ)/C) = 0 := by
      by_contra hh
      apply hys.not_ge
      exact_mod_cast (div_le_iff₀ (by positivity : 0 < (C:ℝ))).mp (w_support hh).2
    have hd' : (Real.sqrt d : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show 0 < (d:ℝ) by positivity)).ne'
    exact (mul_eq_zero.mp (show (Real.sqrt d:ℂ) * geomTerm d s y (τ*(t*σ)) Φ m (L*n) = 0
      from (hx hy').trans (by simp only [Wc,hw,zero_mul,zero_div,ite_self,mul_zero]))).resolve_left hd'
  rw [geom,tsum_eq_sum he,mul_sum,mixLine,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [hx (mem_Icc.mp hy).1,show (L:ℤ)*t*σ*n = t*σ*((L*n:ℕ):ℤ) by push_cast; ring]

end BB.SW613.First

end

end

/- MixArray -/
section

/-! Weighted arrays on the two nonzero frequency axes. -/

open Finset BB.Second BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped FourierTransform ContDiff
noncomputable section
namespace BB.SW613.First

def MixRegular (R : ℝ) : Prop :=
  ∀ x μ : ℝ, 1/100 ≤ |x| → |x| ≤ 100 → Regular (mixWeight x μ) R

variable {C K H F Y d s L m n : ℕ} {t τ σ : ℤ} {M N δ R Z : ℝ} {S T : Finset ℕ}

lemma mix_coeff_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (F K Y d : ℕ) (v B : ℝ) (σ : ℤ) (n : ℕ), 0 < K → K ≤ d → d ≤ 2*K → 0 < n →
    ‖mixCoeff F K Y d v B σ n‖ ≤ C * (n.divisors.card:ℝ) := by
  obtain ⟨A,hA,h⟩ := BB.First.test_decay 0
  refine ⟨A,hA,?_⟩
  intro F K Y d v B σ n hK h₁ h₂ hn
  let I := ((Icc 1 F) ×ˢ (Icc 1 Y)).filter (fun z => z.1*z.2 = n)
  have hc := fiber_card hn I (fun _ hx => (mem_filter.mp hx).2)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  unfold mixCoeff
  refine (norm_sum_le ..).trans ?_
  refine le_trans (b:=∑ _ ∈ I, A) (sum_le_sum ?_) ?_
  · intro z _
    simpa only [mixHat,pow_zero,mul_one] using h v ((d:ℝ)/K)
      ((one_le_div hk).mpr (by exact_mod_cast h₁))
      ((div_le_iff₀ hk).mpr (by exact_mod_cast h₂)) (((σ*z.2:ℤ):ℝ)/B)
  · rw [sum_const,nsmul_eq_mul,mul_comm]
    gcongr

private lemma mix_regular (h : MixRegular R) (hS : freqBox S M) (hT : freqBox T N)
    {a : ℕ → ℂ} (ha : ∀ n ∈ T, ‖a n‖ ≤ Z) (hZ : 0 ≤ Z)
    (K : ℕ) (τ : ℤ) (hm : m ∈ S) (hn : n ∈ T) :
    Regular (mixTest K τ M N a m n) (Z*R) := by
  obtain ⟨hl,hu⟩ := ratio_bounds (by norm_num : |(1:ℤ)| = 1) hS hT hm hn
  have hx := h _ (((τ*m:ℤ):ℝ)/K) hl hu
  unfold mixTest
  refine ⟨contDiff_const.mul hx.smooth,?_,mul_nonneg hZ hx.nn,?_⟩
  · intro x he
    apply hx.supp
    exact fun h => he (by dsimp only; rw [show mixWeight _ _ x = 0 from h,mul_zero])
  · intro x k hk
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact mul_le_mul (ha n hn) (hx.bound _ _ hk) (norm_nonneg _) hZ

private lemma mix_card (hS : freqBox S M) : coeffSq S (fun _ => 1) ≤ 2*M := by
  have hM : 0 < M := by linarith [hS.1]
  have hs : S ⊆ Icc 1 ⌊2*M⌋₊ := by
    intro m hm
    exact mem_Icc.mpr ⟨by exact_mod_cast hM.trans (hS.2 m hm).1,
      Nat.le_floor (hS.2 m hm).2⟩
  have hc := card_le_card hs
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  simpa [coeffSq] using (Nat.cast_le (α:=ℝ)).mpr hc |>.trans (Nat.floor_le (by positivity))

def mixD (L C d : ℕ) (M N : ℝ) := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)

lemma mix_array (hkl : MixKloId) (hreg : MixRegular R) (hR : 0 ≤ R)
    (hsp : ArrayAt H δ) (hC : 0 < C) (hK : 0 < K)
    (hd : Odd d) (hs : Odd s) (hds : d.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hp : ((d*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hc : L.Coprime (d*s)) (ht : |t| = 1) (hτ : |τ| = 1) (hσ : |σ| = 1)
    (hD : (H:ℝ)^(-(9:ℝ)) ≤ mixD L C d M N)
    (hD' : mixD L C d M N ≤ (H:ℝ)^(δ/80:ℝ))
    (hM : M ≤ (H:ℝ)^10) (hN : N ≤ (H:ℝ)^10) (hS : freqBox S M) (hT : freqBox T N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ T, ‖a n‖ ≤ Z) (hZ : 0 ≤ Z) :
    ‖∑ m ∈ S, ∑ n ∈ T, a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)‖ ≤
      Z * R * (H:ℝ)^(1/4+δ:ℝ) * (Real.sqrt d *
        (max 1 (mixD L C d M N)⁻¹ * Real.sqrt (M*N/((d:ℝ)*s)) *
          (1 + Real.sqrt (N/((d:ℝ)*s)) * Real.sqrt (2*M)))) := by
  have hm : 0 < M := by linarith [hS.1]
  have hn : 0 < N := by linarith [hT.1]
  have heps : |τ*(t*σ)| = 1 := by rw [abs_mul,abs_mul,hτ,ht,hσ,mul_one,mul_one]
  let G := mixTest K τ M N a
  have he : scaleD d s L M N ((C:ℝ)/s) = mixD L C d M N := by
    have hh := hs.pos
    rw [scaleD,mixD,mul_div_cancel₀ _ (by positivity)]
  have hi : (∑ m ∈ S, ∑ n ∈ T, a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)) =
      (Real.sqrt d:ℂ) * ∑ m ∈ S, ∑ n ∈ T, (1:ℂ) *
        geom d s (τ*(t*σ)) (logTest (mixD L C d M N) (G m n)) m (L*n) := by
    simp only [mul_sum,one_mul]
    refine sum_congr rfl fun m h₁ => sum_congr rfl fun n h₂ => ?_
    rw [← he]
    exact mix_geom hkl hC hK hd.pos hs.pos hL
      (by exact_mod_cast hm.trans (hS.2 m h₁).1) (by exact_mod_cast hn.trans (hT.2 n h₂).1)
      hm hn hτ t σ a
  have h := hsp d s L hd hs hds hL hLH hp hc _ heps _ M N hD hD' hM hN S T hS hT
    G _ (mul_nonneg hZ hR) (fun _ h₁ _ h₂ => mix_regular hreg hS hT ha hZ _ _ h₁ h₂)
    (fun _ => 1) 1 one_pos.le (by simp)
  rw [hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans ?_
  rw [Nat.cast_mul]
  refine le_trans (b:=Real.sqrt d * (Z * R * max 1 (mixD L C d M N)⁻¹ *
    (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((d:ℝ)*s)) *
    (1 + Real.sqrt (N/((d:ℝ)*s)) * Real.sqrt (2*M)))) ?_ (by exact le_of_eq (by ring))
  gcongr
  exact mix_card hS

end BB.SW613.First

end

end

/- MixWeight -/
section

/-! Uniform regularity of the mixed-term weight `mixWeight x μ` in the
logarithmic coordinate, independent of `μ`. -/

open scoped ContDiff FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

private def euler (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) (SchwartzMap.derivCLM ℝ ℂ f)

private theorem euler_apply (f : 𝓢(ℝ, ℂ)) (z : ℝ) :
    euler f z = z • deriv f z := by
  have hid : Function.HasTemperateGrowth (id : ℝ → ℝ) := by fun_prop
  rw [euler, SchwartzMap.smulLeftCLM_apply_apply hid, SchwartzMap.derivCLM_apply]
  rfl

private def prodExp (f g : 𝓢(ℝ, ℂ)) (a b h : ℝ) : ℂ :=
  f (a * Real.exp (-h)) * g (b * Real.exp h)

private theorem prodExp_contDiff (f g : 𝓢(ℝ, ℂ)) (a b : ℝ) :
    ContDiff ℝ ∞ (prodExp f g a b) := by
  unfold prodExp
  have hf : ContDiff ℝ ∞ (fun h : ℝ => f (a * Real.exp (-h))) :=
    (f.smooth ⊤).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
  have hg : ContDiff ℝ ∞ (fun h : ℝ => g (b * Real.exp h)) :=
    (g.smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp)
  exact hf.mul hg

private theorem deriv_prodExp (f g : 𝓢(ℝ, ℂ)) (a b : ℝ) :
    deriv (prodExp f g a b) =
      fun h => prodExp f (euler g) a b h - prodExp (euler f) g a b h := by
  funext h
  have hu : HasDerivAt (fun t : ℝ => a * Real.exp (-t)) (-(a * Real.exp (-h))) h := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-h) * (-1)) h :=
      (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_id h).neg
    convert h1.const_mul a using 1
    ring
  have hv : HasDerivAt (fun t : ℝ => b * Real.exp t) (b * Real.exp h) h :=
    (Real.hasDerivAt_exp h).const_mul b
  have hf : HasDerivAt (fun t : ℝ => f (a * Real.exp (-t))) (-(euler f (a * Real.exp (-h)))) h := by
    have h1 := (f.hasDerivAt (a * Real.exp (-h))).scomp h hu
    simpa only [Function.comp_def, euler_apply, neg_smul] using h1
  have hg : HasDerivAt (fun t : ℝ => g (b * Real.exp t)) (euler g (b * Real.exp h)) h := by
    have h1 := (g.hasDerivAt (b * Real.exp h)).scomp h hv
    simpa only [Function.comp_def, euler_apply] using h1
  have hmul : HasDerivAt (prodExp f g a b)
      (-(euler f (a * Real.exp (-h))) * g (b * Real.exp h) +
        f (a * Real.exp (-h)) * euler g (b * Real.exp h)) h :=
    hf.mul hg
  rw [hmul.deriv]
  unfold prodExp
  ring

private theorem prodExp_iteratedDeriv_bound :
    ∀ n : ℕ, ∀ f g : 𝓢(ℝ, ℂ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a b h : ℝ, ‖iteratedDeriv n (prodExp f g a b) h‖ ≤ C := by
  intro n
  induction n with
  | zero =>
    intro f g
    let cf := SchwartzMap.seminorm ℝ 0 0 f
    let cg := SchwartzMap.seminorm ℝ 0 0 g
    have hcf : 0 ≤ cf := (norm_nonneg _).trans (f.norm_le_seminorm ℝ 0)
    have hcg : 0 ≤ cg := (norm_nonneg _).trans (g.norm_le_seminorm ℝ 0)
    refine ⟨cf * cg, mul_nonneg hcf hcg, fun a b h => ?_⟩
    rw [iteratedDeriv_zero, prodExp, norm_mul]
    exact mul_le_mul (f.norm_le_seminorm ℝ _) (g.norm_le_seminorm ℝ _) (norm_nonneg _) hcf
  | succ n ih =>
    intro f g
    obtain ⟨C₁, hC₁, h₁⟩ := ih f (euler g)
    obtain ⟨C₂, hC₂, h₂⟩ := ih (euler f) g
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun a b h => ?_⟩
    rw [iteratedDeriv_succ', deriv_prodExp]
    have hsub :
        iteratedDeriv n (fun t => prodExp f (euler g) a b t - prodExp (euler f) g a b t) h =
          iteratedDeriv n (prodExp f (euler g) a b) h -
            iteratedDeriv n (prodExp (euler f) g a b) h := by
      have hcd₁ : ContDiffAt ℝ n (prodExp f (euler g) a b) h :=
        ((prodExp_contDiff f (euler g) a b).of_le (by exact_mod_cast le_top)).contDiffAt
      have hcd₂ : ContDiffAt ℝ n (prodExp (euler f) g a b) h :=
        ((prodExp_contDiff (euler f) g a b).of_le (by exact_mod_cast le_top)).contDiffAt
      exact iteratedDeriv_sub hcd₁ hcd₂
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ a b h) (h₂ a b h))

private theorem mixWeight_eq_prodExp (x μ : ℝ) :
    mixWeight x μ = prodExp w (𝓕 g₀) x (μ / x) := by
  funext h
  simp only [mixWeight, prodExp, SchwartzMap.fourier_coe]
  rw [div_mul_eq_div_div, Real.exp_neg, div_inv_eq_mul]

private theorem exp_sixty : (10 : ℝ) ^ 6 ≤ Real.exp 60 := by
  calc
    (10 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 60 := by norm_num
    _ ≤ Real.exp 1 ^ 60 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ = Real.exp 60 := by rw [← Real.exp_nat_mul]; norm_num

private theorem mixWeight_supp {x μ : ℝ} (hx₁ : 1 / 100 ≤ |x|) (hx₂ : |x| ≤ 100) :
    Function.support (mixWeight x μ) ⊆ Set.Icc (-60 : ℝ) 60 := by
  intro h hh
  have hw : w (x * Real.exp (-h)) ≠ 0 := by
    intro h0
    apply hh
    simp [mixWeight, h0]
  obtain ⟨hl, hu⟩ := w_support hw
  have hexp : 0 < Real.exp (-h) := Real.exp_pos (-h)
  have hxpos : 0 < x := by
    by_contra! hxle
    have : x * Real.exp (-h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxle hexp.le
    linarith
  rw [abs_of_pos hxpos] at hx₁ hx₂
  constructor
  · have h1 : Real.exp (-h) ≤ 10 ^ 6 := by
      have : (1 / 100 : ℝ) * Real.exp (-h) ≤ x * Real.exp (-h) :=
        mul_le_mul_of_nonneg_right hx₁ hexp.le
      linarith
    exact neg_le.mp (Real.exp_le_exp.mp (h1.trans exp_sixty))
  · have h2 : Real.exp h ≤ 10 ^ 6 := by
      have hpos : 0 < Real.exp h := Real.exp_pos h
      have hle : 1 / 2 ≤ 100 / Real.exp h := by
        calc
          (1 / 2 : ℝ) ≤ x * Real.exp (-h) := hl
          _ ≤ 100 * Real.exp (-h) := mul_le_mul_of_nonneg_right hx₂ hexp.le
          _ = 100 / Real.exp h := by rw [Real.exp_neg, div_eq_mul_inv]
      have hmul : (1 / 2 : ℝ) * Real.exp h ≤ 100 := (le_div_iff₀ hpos).mp hle
      linarith
    exact Real.exp_le_exp.mp (h2.trans exp_sixty)

theorem mix_weight_regular :
    ∃ C : ℝ, 0 < C ∧ ∀ x μ : ℝ, 1/100 ≤ |x| → |x| ≤ 100 →
      BB.Profile.Regular (mixWeight x μ) C := by
  have hbound : ∀ n : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ a b h : ℝ,
      ‖iteratedDeriv n (prodExp w (𝓕 g₀) a b) h‖ ≤ c :=
    fun n => prodExp_iteratedDeriv_bound n w (𝓕 g₀)
  choose c hc_nn hc using hbound
  let C : ℝ := 1 + ∑ n ∈ Finset.range 7, c n
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range 7, c n :=
    Finset.sum_nonneg fun n _ => hc_nn n
  have hC : 0 < C := by
    dsimp only [C]
    linarith
  refine ⟨C, hC, fun x μ hx₁ hx₂ => ?_⟩
  refine ⟨?_, mixWeight_supp hx₁ hx₂, hC.le, ?_⟩
  · rw [mixWeight_eq_prodExp]
    exact prodExp_contDiff w (𝓕 g₀) x (μ / x)
  · intro h n hn
    rw [mixWeight_eq_prodExp]
    have hmem : n ∈ Finset.range 7 := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : c n ≤ ∑ k ∈ Finset.range 7, c k :=
      Finset.single_le_sum (fun k _ => hc_nn k) hmem
    calc
      ‖iteratedDeriv n (prodExp w (𝓕 g₀) x (μ / x)) h‖ ≤ c n := hc n x (μ / x) h
      _ ≤ C := by dsimp only [C]; linarith

end BB.SW613.First
end

end

/- MixRange -/
section

/-! Rounding the two frequency intervals and absorbing the divisor counts. -/

open Finset Filter BB.Second BB.Spectrum BB.Profile
noncomputable section
namespace BB.SW613.First

def mixE (H : ℕ) : ℝ := (H:ℝ)^(1/10^9:ℝ)

structure MixAmbient (H : ℕ) : Prop where
  big : 2 ≤ H
  large : 10^20 ≤ mixE H
  small : mixE H ≤ H
  budget : Sel.Budget (H^10) (mixE H)
  reg : MixRegular (mixE H)
  coeff : ∀ (F K Y d : ℕ) (v B : ℝ) (σ : ℤ) (n : ℕ), 0 < K → K ≤ d → d ≤ 2*K →
    0 < n → n ≤ H^10 → ‖mixCoeff F K Y d v B σ n‖ ≤ mixE H ^ 2

variable {H L F C K d d' M₀ Y₀ : ℕ} {B : ℝ}

lemma MixAmbient.one (h : MixAmbient H) : 1 ≤ mixE H :=
  le_trans (by norm_num) h.large

lemma MixAmbient.pos (h : MixAmbient H) : 0 < mixE H :=
  zero_lt_one.trans_le h.one

lemma MixAmbient.divisors (h : MixAmbient H) (hk : K ≤ H^2) (hd' : d' ≤ 2*K) :
    (d'.divisors.card:ℝ) ≤ mixE H := by
  apply h.budget.tau
  rw [← pow_mul]
  exact hd'.trans (Nat.mul_le_mul (by decide) (hk.trans
    (Nat.pow_le_pow_right (by have := h.big; omega) (by decide))))

lemma mix_ambient : ∀ᶠ H : ℕ in atTop, MixAmbient H := by
  obtain ⟨R,hR,hr⟩ := mix_weight_regular
  obtain ⟨A,hA,ha⟩ := mix_coeff_bound
  have ht : Tendsto mixE atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/10^9 by positivity)).comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ H : ℕ in atTop, Sel.Budget (H^10) (mixE H) := by
    simp only [mixE,show (1/10^9:ℝ) = (1/10^8:ℝ)/10 by norm_num]
    exact Sel.budget_eventually _ (by positivity)
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop (10^20),
    ht.eventually_ge_atTop A,ht.eventually_ge_atTop R,hb] with H hH hE h₁ h₂ h
  refine ⟨hH,hE,?_,h,?_,?_⟩
  · exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ H by omega))
      (by norm_num)
  · intro x μ hl hu
    have hx := hr x μ hl hu
    exact ⟨hx.smooth,hx.supp,hR.le.trans h₂,fun z k hk => (hx.bound z k hk).trans h₂⟩
  · intro F K Y d v B σ n hK hd hd' hn hu
    have h' : n ≤ 4*(H^10)^2 := hu.trans (by nlinarith [h.big])
    rw [sq]
    exact (ha F K Y d v B σ n hK hd hd' hn).trans
      (mul_le_mul h₁ (h.tau _ h') (by positivity) (hA.le.trans h₁))

lemma mixB_one (hH : 0 < H) (hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B) :
    1 ≤ mixE H ^ 100 * B := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  rw [mixE,← Real.rpow_mul_natCast hp.le,show (1/10^9:ℝ)*(100:ℕ) = 1/10000000 by norm_num]
  rw [Real.rpow_neg hp.le] at hB
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mp hB

lemma mixD_le (hH : 0 < H) :
    mixE H ^ 125 ≤ (H:ℝ)^((1/100000:ℝ)/80) := by
  rw [mixE,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ H)]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ H by omega)) (by norm_num)

structure MixRange (H L F C K d M₀ Y₀ : ℕ) (B : ℝ) : Prop where
  HL : H ≤ 2*L
  LH : L ≤ H
  Fp : 0 < F
  Cp : 0 < C
  Ch : C ≤ H^2
  Kp : 0 < K
  Kh : K ≤ H^2
  Bp : 0 < B
  Bo : 1 ≤ mixE H ^ 100 * B
  lo : (C:ℝ)^2 ≤ 10^9*(L:ℝ)*F*B
  hi : (L:ℝ)*F*B ≤ 10^9*(C:ℝ)^2
  lev : 4*(K:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ)
  kl : K ≤ d
  ku : d ≤ 2*K
  odd : Odd d
  cop : L.Coprime d
  m : M₀ ≤ H^10
  n : F*Y₀ ≤ H^10
  m' : (M₀:ℝ) ≤ 2*mixE H*K
  n' : ((F*Y₀:ℕ):ℝ) ≤ 2*mixE H^100*F*B

lemma mix_range (h : MixAmbient H)
    (hHL : H ≤ 2*L) (hLH : L ≤ H) (hF : 0 < F) (hf : F ≤ H^2)
    (hC : 0 < C) (hc : C ≤ H^2) (hK : 0 < K) (hk : K ≤ H^2)
    (hl : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B) (hu : B ≤ (H:ℝ)^2)
    (hlo : (C:ℝ)^2 ≤ 10^9*(L:ℝ)*F*B) (hhi : (L:ℝ)*F*B ≤ 10^9*(C:ℝ)^2)
    (hlev : 4*(K:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ))
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) :
    MixRange H L F C K d ⌈mixE H*K⌉₊ ⌈mixE H*B⌉₊ B := by
  have hH : 0 < H := by have := h.big; omega
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hl
  have hB := mixB_one hH hl
  have he := h.pos
  have round {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ (H:ℝ)^2) : ⌈mixE H*t⌉₊ ≤ H^3 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow,pow_succ']
    exact mul_le_mul h.small ht hp (by positivity)
  refine ⟨hHL,hLH,hF,hC,hc,hK,hk,hb,hB,hlo,hhi,hlev,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,
    ?_,?_,?_,?_⟩
  · exact (round (by positivity) (by exact_mod_cast hk)).trans
      (Nat.pow_le_pow_right hH (by decide))
  · refine (Nat.mul_le_mul hf (round hb.le hu)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hH (by decide)
  · have hk' : 1 ≤ mixE H * K :=
      one_le_mul_of_one_le_of_one_le h.one (by exact_mod_cast hK)
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ mixE H*K)).le.trans (by linarith)
  · have hh : mixE H * B ≤ mixE H^100 * B := by
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by decide)) hb.le
    have h' : (⌈mixE H * B⌉₊:ℝ) ≤ 2*mixE H^100 * B :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ mixE H*B)).le.trans (by linarith)
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ F)).trans_eq (by ring)

end BB.SW613.First

end

end
end

section
/- MixScale -/
section

/-!
Analytic scale bounds and dyadic box weight comparison for the mixed term
of the first completion, adapting the scalar comparison pattern of
`Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelDyad`
and `SelDyadScale`.
-/

noncomputable section
namespace BB.SW613.First
open Real

private theorem mix_scale_low {H E L C K d M N : ℝ}
    (hE : 10^20 ≤ E) (he : E ≤ H)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hc : C ≤ H^2)
    (hK : 1 ≤ K) (hk : K ≤ H^2)
    (hd : K ≤ d) (hd' : d ≤ 2*K)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) :
    H^(-(9:ℝ)) ≤ 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d) := by
  have hH2 : 2 ≤ H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hd1 : 1 ≤ d := hK.trans hd
  have hL0 : 0 < L := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hmn : (1/2:ℝ) ≤ Real.sqrt (M*L*N) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    calc
      (1/2:ℝ)^2 = 1/2 * 1 * (1/2) := by norm_num
      _ ≤ M * L * N := by gcongr
  have hnum : 1 ≤ 4*Real.pi*Real.sqrt (M*L*N) := by
    nlinarith [hmn, Real.pi_gt_three]
  have hsqd : Real.sqrt d ≤ d :=
    Real.sqrt_le_iff.mpr ⟨hd0.le, by nlinarith [hd1]⟩
  have hdH : d ≤ H^3 := by
    calc
      d ≤ 2 * K := hd'
      _ ≤ H * H^2 := mul_le_mul hH2 hk (by positivity) (by positivity)
      _ = H^3 := by ring
  have hden : C * Real.sqrt d ≤ H^9 := by
    calc
      C * Real.sqrt d ≤ H^2 * H^3 :=
        mul_le_mul hc (hsqd.trans hdH) (by positivity) (by positivity)
      _ = H^5 := by ring
      _ ≤ H^9 := pow_le_pow_right₀ hH1 (by norm_num)
  rw [Real.rpow_neg (by positivity : 0 ≤ H), Real.rpow_ofNat, ← one_div]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

private theorem mix_scale_high {E L F C K B d M N : ℝ}
    (hE : 10^20 ≤ E) (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hB : 0 < B) (hd : K ≤ d)
    (hhi : L*F*B ≤ 10^9*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d) ≤ E^125 := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hL0 : 0 < L := by linarith
  have hF0 : 0 < F := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hπ : 4*Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow (4*Real.pi), Real.sq_sqrt (by positivity),
    mul_pow C, Real.sq_sqrt hd0.le]
  calc
    (4 * Real.pi) ^ 2 * (M * L * N) / (C ^ 2 * d)
      ≤ 16 ^ 2 * ((2 * E * K) * L * (2 * E ^ 100 * F * B)) / (C ^ 2 * K) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    _ = 4 * 16 ^ 2 * E ^ 101 * (L * F * B) / C ^ 2 := by
        field_simp; ring
    _ ≤ 4 * 16 ^ 2 * E ^ 101 * (10 ^ 9 * C ^ 2) / C ^ 2 := by gcongr
    _ = (4 * 16 ^ 2 * 10 ^ 9) * E ^ 101 := by
        field_simp
    _ ≤ E * E ^ 101 := by
        have hc : (4 * 16 ^ 2 * 10 ^ 9 : ℝ) ≤ E := by linarith
        gcongr
    _ = E ^ 102 := by ring
    _ ≤ E ^ 250 := pow_le_pow_right₀ hE1 (by norm_num)
    _ = (E ^ 125) ^ 2 := by ring

private theorem mix_scale_factor1 {E L F C K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hB : 0 < B)
    (hd : K ≤ d) (hd' : d ≤ 2*K) (hs : 1 ≤ s)
    (hlo : C^2 ≤ 10^9*L*F*B)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    let D := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)
    Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s))) ≤
      E^52 * Real.sqrt (K*F*B) := by
  intro D
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hL0 : 0 < L := by linarith
  have hF0 : 0 < F := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hrew : Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s))) =
      max 1 D⁻¹ * (Real.sqrt d * Real.sqrt (M*N/(d*s))) := by ring
  rw [hrew, max_mul_of_nonneg _ _ (by positivity), one_mul]
  refine max_le ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hd0.le, Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : 4 * E ^ 101 ≤ (E ^ 52) ^ 2 := by
      have hc : (4 : ℝ) ≤ E := by linarith
      calc
        4 * E ^ 101 ≤ E * E ^ 101 := by gcongr
        _ = E ^ 102 := by ring
        _ ≤ E ^ 104 := pow_le_pow_right₀ hE1 (by norm_num)
        _ = (E ^ 52) ^ 2 := by ring
    calc
      d * (M * N / (d * s)) = M * N / s := by field_simp
      _ ≤ M * N := div_le_self (by positivity) hs
      _ ≤ (2 * E * K) * (2 * E ^ 100 * F * B) := by gcongr
      _ = (4 * E ^ 101) * (K * F * B) := by ring
      _ ≤ (E ^ 52) ^ 2 * (K * F * B) := by gcongr
  · apply le_of_sq_le_sq _ (by positivity)
    dsimp only [D]
    rw [inv_div, mul_pow, div_pow, mul_pow C, Real.sq_sqrt hd0.le,
      mul_pow (4 * Real.pi), Real.sq_sqrt (by positivity),
      mul_pow (Real.sqrt d), Real.sq_sqrt hd0.le, Real.sq_sqrt (by positivity),
      mul_pow (E ^ 52), Real.sq_sqrt (by positivity)]
    have hden : L ≤ (4 * Real.pi) ^ 2 * L * s := by
      have hπ1 : 1 ≤ (4 * Real.pi) ^ 2 :=
        one_le_pow₀ (by linarith [Real.pi_gt_three])
      calc
        L = 1 * L * 1 := by ring
        _ ≤ (4 * Real.pi) ^ 2 * L * s := by gcongr
    have h2 : (2 * 10 ^ 9 : ℝ) ≤ (E ^ 52) ^ 2 := by
      calc
        (2 * 10 ^ 9 : ℝ) ≤ E := by linarith
        _ = E ^ 1 := by ring
        _ ≤ E ^ 104 := pow_le_pow_right₀ hE1 (by norm_num)
        _ = (E ^ 52) ^ 2 := by ring
    calc
      C ^ 2 * d / ((4 * Real.pi) ^ 2 * (M * L * N)) * (d * (M * N / (d * s)))
        = C ^ 2 * d / ((4 * Real.pi) ^ 2 * L * s) := by field_simp
      _ ≤ (10 ^ 9 * L * F * B) * (2 * K) / L :=
          div_le_div₀ (by positivity) (by gcongr) hL0 hden
      _ = (2 * 10 ^ 9) * (K * F * B) := by field_simp
      _ ≤ (E ^ 52) ^ 2 * (K * F * B) := by gcongr

private theorem mix_scale_factor2 {E F K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (hF : 1 ≤ F) (hK : 1 ≤ K)
    (hB : 0 < B) (hb : 1 ≤ E^100*B)
    (hd : K ≤ d) (hs : 1 ≤ s)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M) ≤ E^53 * Real.sqrt (F*B) := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : 1 ≤ (E ^ 53 / 2) * Real.sqrt (F * B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hE6 : 1 ≤ E ^ 6 / 4 := by
      have h4 : (4 : ℝ) ≤ E ^ 6 := by
        calc
          (4 : ℝ) ≤ E := by linarith
          _ = E ^ 1 := by ring
          _ ≤ E ^ 6 := pow_le_pow_right₀ hE1 (by norm_num)
      linarith
    calc
      (1 : ℝ) ≤ (E ^ 6 / 4) * (E ^ 100 * B) * F :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE6 hb) hF
      _ = (E ^ 53 / 2) ^ 2 * (F * B) := by ring
  have h2 : Real.sqrt (N / (d * s)) * Real.sqrt (2 * M) ≤
      (E ^ 53 / 2) * Real.sqrt (F * B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    have hds : K ≤ d * s := by
      calc
        K = K * 1 := by ring
        _ ≤ d * s := mul_le_mul hd hs zero_le_one hd0.le
    have hE5 : 8 * E ^ 101 ≤ (E ^ 53 / 2) ^ 2 := by
      have h32 : (32 : ℝ) ≤ E ^ 5 := by
        calc
          (32 : ℝ) ≤ E := by linarith
          _ = E ^ 1 := by ring
          _ ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
      calc
        8 * E ^ 101 = (32 / 4) * E ^ 101 := by ring
        _ ≤ (E ^ 5 / 4) * E ^ 101 := by gcongr
        _ = (E ^ 53 / 2) ^ 2 := by ring
    calc
      N / (d * s) * (2 * M)
        ≤ (2 * E ^ 100 * F * B) / K * (2 * (2 * E * K)) :=
          mul_le_mul (div_le_div₀ (by positivity) hn hK0 hds)
            (by linarith [hm]) (by positivity) (by positivity)
      _ = (8 * E ^ 101) * (F * B) := by field_simp; ring
      _ ≤ (E ^ 53 / 2) ^ 2 * (F * B) := by gcongr
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem mix_scale {H E L F C K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (he : E ≤ H)
    (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C) (hc : C ≤ H^2)
    (hK : 1 ≤ K) (hk : K ≤ H^2) (hB : 0 < B) (hb : 1 ≤ E^100*B)
    (hd : K ≤ d) (hd' : d ≤ 2*K) (hs : 1 ≤ s)
    (hlo : C^2 ≤ 10^9*L*F*B) (hhi : L*F*B ≤ 10^9*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    let D := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)
    H^(-(9:ℝ)) ≤ D ∧ D ≤ E^125 ∧
    Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s)) *
      (1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M))) ≤
      E^200 * Real.sqrt K * F * B := by
  intro D
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨mix_scale_low hE he hL hC hc hK hk hd hd' hM hN,
    mix_scale_high hE hL hF hC hK hB hd hhi hM hN hm hn, ?_⟩
  have hf1 : Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s))) ≤
      E^52 * Real.sqrt (K*F*B) :=
    mix_scale_factor1 hE hL hF hC hK hB hd hd' hs hlo hM hN hm hn
  have hf2 : 1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M) ≤
      E^53 * Real.sqrt (F*B) :=
    mix_scale_factor2 hE hF hK hB hb hd hs hM hN hm hn
  have hsqrt : Real.sqrt (K * F * B) * Real.sqrt (F * B) = Real.sqrt K * F * B := by
    rw [show K * F * B = K * (F * B) by ring, Real.sqrt_mul hK0.le,
      mul_assoc, Real.mul_self_sqrt (by positivity : 0 ≤ F * B), ← mul_assoc]
  rw [← mul_assoc (Real.sqrt d)]
  calc
    (Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M * N / (d * s)))) *
        (1 + Real.sqrt (N / (d * s)) * Real.sqrt (2 * M))
      ≤ (E ^ 52 * Real.sqrt (K * F * B)) * (E ^ 53 * Real.sqrt (F * B)) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = E ^ 105 * (Real.sqrt (K * F * B) * Real.sqrt (F * B)) := by ring
    _ = E ^ 105 * (Real.sqrt K * F * B) := by rw [hsqrt]
    _ ≤ E ^ 200 * (Real.sqrt K * F * B) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 (by norm_num)) (by positivity)
    _ = E ^ 200 * Real.sqrt K * F * B := by ring

end BB.SW613.First
end

end

/- MixKlo -/
section

/-! Identification of the mixed-term Kloosterman sum `mixKlo` with the
normalized geometric term `geomTerm` from `Dyadic2kLitHighModulusGhClosure.Part003`. -/

open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.SW613.First

private lemma zmod_inv_unit {q : ℕ} (w : (ZMod q)ˣ) :
    ((w : ZMod q)⁻¹) = (↑w⁻¹ : ZMod q) := by
  have h := ZMod.mul_inv_of_unit (w : ZMod q) w.isUnit
  calc
    (w : ZMod q)⁻¹ = 1 * (w : ZMod q)⁻¹ := (one_mul _).symm
    _ = ((↑w⁻¹ : ZMod q) * (w : ZMod q)) * (w : ZMod q)⁻¹ := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = (↑w⁻¹ : ZMod q) * ((w : ZMod q) * (w : ZMod q)⁻¹) := mul_assoc _ _ _
    _ = (↑w⁻¹ : ZMod q) := by rw [h, mul_one]

theorem mix_klo {d s y : ℕ} (hd : 0 < d) (hs : 0 < s) (hy : 0 < y)
    {τ : ℤ} (hτ : |τ| = 1) (ε : ℤ) (m n : ℕ) :
    (if (s*y).Coprime d then
       mixKlo d (s*y) (τ*m) (ε*n) / ((s*y:ℕ):ℂ) else 0) =
      (Real.sqrt d : ℂ) * geomTerm d s y (τ*ε) (fun _ => 1) m n := by
  by_cases hcop : (s * y).Coprime d
  · have hsy : s * y ≠ 0 := Nat.mul_ne_zero hs.ne' hy.ne'
    have : NeZero (s * y) := ⟨hsy⟩
    have hd_cop : d.Coprime (s * y) := hcop.symm
    have hsqrt : (Real.sqrt d : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    rw [ite_eq_left hcop, geomTerm, dite_eq_left ⟨hd_cop, hsy⟩]
    dsimp only
    rw [one_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← mul_div_assoc, mul_comm (Real.sqrt d : ℂ), mul_div_mul_right _ _ hsqrt]
    congr 1
    let u_d : (ZMod (s * y))ˣ := ZMod.unitOfCoprime d hd_cop
    have hmix : mixKlo d (s * y) (τ * m) (ε * n) =
        kloostermanSum (s * y) ((τ * m : ℤ) : ZMod (s * y))
          ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) := by
      unfold mixKlo kloostermanSum
      rw [dite_eq_left hsy]
      refine sum_congr rfl fun x _ => ?_
      rw [BB.Second.phase_eq]
      have harg : (((x.val.val : ℤ) * d : ℤ) : ZMod (s * y)) =
          ((x * u_d : (ZMod (s * y))ˣ) : ZMod (s * y)) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
      rw [harg, zmod_inv_unit (x * u_d), mul_inv_rev, Units.val_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hmix]
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hτ with rfl | rfl
    · congr 1 <;> push_cast <;> ring
    · let negOne : (ZMod (s * y))ˣ := ⟨-1, -1, by ring, by ring⟩
      have htr := kloostermanSum_transfer_unit (s * y) (m : ZMod (s * y))
        ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) negOne
      have hm_eq : (((-1 : ℤ) * (m : ℤ) : ℤ) : ZMod (s * y)) =
          (negOne : ZMod (s * y)) * (m : ZMod (s * y)) := by
        change (((-1 : ℤ) * (m : ℤ) : ℤ) : ZMod (s * y)) = (-1 : ZMod (s * y)) * (m : ZMod (s * y))
        push_cast
        ring
      have hn_eq : (negOne : ZMod (s * y)) *
            ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) =
          (↑u_d⁻¹ : ZMod (s * y)) * ((((-1 : ℤ) * ε : ℤ) : ZMod (s * y)) * (n : ZMod (s * y))) := by
        change (-1 : ZMod (s * y)) * ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) = _
        push_cast
        ring
      rw [hm_eq, ← htr, hn_eq]
  · have hcop' : ¬ (d.Coprime (s * y) ∧ s * y ≠ 0) := fun h => hcop h.1.symm
    rw [ite_eq_right hcop, geomTerm, dite_eq_right hcop', mul_zero]

end BB.SW613.First
end

end

/- MixBox -/
section

/-! Apply the spectral inequality before summing the dyadic boxes. -/
open Finset Filter BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.SW613.First

variable {H L F C K d s M₀ Y₀ : ℕ} {B v : ℝ} {t τ σ : ℤ}

lemma mix_level (h : MixRange H L F C K d M₀ Y₀ B) (hs : s ≤ 2*K) :
    ((d*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
  refine le_trans ?_ h.lev
  have h' : d*s ≤ 4*K^2 := (Nat.mul_le_mul h.ku hs).trans_eq (by ring)
  exact_mod_cast h'

lemma mix_box (he : MixAmbient H) (hsp : ArrayAt H (1/100000:ℝ))
    (h : MixRange H L F C K d M₀ Y₀ B) (hs : s ≤ 2*K) (ho : Odd s)
    (hc : L.Coprime s) (hd : d.Coprime s) (ht : |t| = 1) (hτ : |τ| = 1) (hσ : |σ| = 1)
    {S T : Finset ℕ} (hh : T ⊆ Icc 1 (F*Y₀)) {M N : ℝ}
    (hm : M ≤ (M₀:ℝ)) (hn : N ≤ ((F*Y₀:ℕ):ℝ))
    (hS : freqBox S M) (hT : freqBox T N) :
    ‖∑ m ∈ S, ∑ n ∈ T,
      mixCoeff F K Y₀ d v B σ n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)‖ ≤
      mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
        (mixE H^200 * Real.sqrt K * F * B) := by
  have hH : 0 < H := by have := he.big; omega
  have hL : 0 < L := by have := h.HL; omega
  have hz := mix_scale (d:=(d:ℝ)) (s:=(s:ℝ)) he.large he.small
    (by exact_mod_cast hL) (by exact_mod_cast h.Fp) (by exact_mod_cast h.Cp)
    (by exact_mod_cast h.Ch) (by exact_mod_cast h.Kp) (by exact_mod_cast h.Kh)
    h.Bp h.Bo (by exact_mod_cast h.kl) (by exact_mod_cast h.ku) (by exact_mod_cast ho.pos)
    h.lo h.hi hS.1 hT.1 (hm.trans h.m') (hn.trans h.n')
  have hm' : M ≤ (H:ℝ)^10 := hm.trans (by exact_mod_cast h.m)
  have hn' : N ≤ (H:ℝ)^10 := hn.trans (by exact_mod_cast h.n)
  have hcoeff (n : ℕ) (hn : n ∈ T) : ‖mixCoeff F K Y₀ d v B σ n‖ ≤ mixE H ^ 2 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hh hn)
    exact he.coeff _ _ _ _ _ _ _ _ h.Kp h.kl h.ku hl (hu.trans h.n)
  refine (mix_array (Z:=mixE H ^ 2) (@mix_klo) he.reg he.pos.le hsp h.Cp h.Kp
    h.odd ho hd hL h.LH (mix_level h hs) (h.cop.mul_right hc) ht hτ hσ hz.1
    (hz.2.1.trans (mixD_le hH)) hm' hn' hS hT _ hcoeff (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left hz.2.2 (by have := he.pos; positivity)

lemma mix_piece :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d s M₀ Y₀ : ℕ} {B v : ℝ} {t τ σ : ℤ},
    MixRange H L F C K d M₀ Y₀ B → s ≤ 2*K → Odd s → L.Coprime s → d.Coprime s →
    |t| = 1 → |τ| = 1 → |σ| = 1 →
    ‖mixPiece L F C K t v B d s M₀ Y₀ τ σ‖ ≤
      mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,array_input (1/100000) (by norm_num),
    dyad_Icc (1/10^9) (by positivity)] with H he hsp hdy
  intro L F C K d s M₀ Y₀ B v t τ σ h hs ho hc hd ht hτ hσ
  rw [mixPiece]
  have he' := he.pos
  have hb := h.Bp
  refine le_trans (hdy (E:=mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
    (mixE H^200 * Real.sqrt K * F * B)) h.m h.n (by positivity) ?_) ?_
  · exact fun S _ T hh _ _ hm hn hS hT =>
      mix_box he hsp h hs ho hc hd ht hτ hσ hh hm hn hS hT
  · exact le_of_eq (by rw [← mixE]; ring)

end BB.SW613.First

end

end
end

section
/- MixCut -/
section

/-!
Frequency truncation of the second completion inside the mixed term.
The single-mode truncation adapts `BB.SW613.First.mode_tail` from `MCutInner`.
-/

open Filter Finset BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.First

private def hMode (K : ℕ) (v B : ℝ) (n : ℤ) (c : ℕ) [NeZero c] (x : (ZMod c)ˣ)
    (d : ℕ) (h : ℤ) : ℂ :=
  if h = 0 then 0
  else mixHat K v B d h * Second.phase c (n * h) ((x.val.val : ℤ) * d)

private theorem hMode_sum_Icc (K : ℕ) (v B : ℝ) (n : ℤ) (c : ℕ) [NeZero c]
    (x : (ZMod c)ˣ) (d Y₀ : ℕ) :
    (∑ h ∈ Icc (-(Y₀ : ℤ)) Y₀, hMode K v B n c x d h) =
      ∑ h ∈ nz Y₀, mixHat K v B d h * Second.phase c (n * h) ((x.val.val : ℤ) * d) := by
  have h0 : (0 : ℤ) ∈ Icc (-(Y₀ : ℤ)) Y₀ := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← sum_erase_add _ _ h0, show (Icc (-(Y₀ : ℤ)) Y₀).erase 0 = nz Y₀ from rfl]
  have hz : hMode K v B n c x d 0 = 0 := by simp [hMode]
  rw [hz, add_zero]
  refine sum_congr rfl fun h hh => ?_
  have hne : h ≠ 0 := ne_of_mem_erase hh
  simp [hMode, hne]

private theorem hSum_tail (a : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K c Y₀ d : ℕ} [NeZero c] {v B R : ℝ},
      0 < K → 0 < B → K ≤ d → d ≤ 2 * K →
      0 < R → R ≤ (Y₀ : ℝ) * (1 / B) →
      ∀ (n : ℤ) (x : (ZMod c)ˣ),
        ‖hSum (Separate.test (v * ((d : ℝ) / K))) B n c x d -
          ∑ h ∈ nz Y₀, mixHat K v B d h * Second.phase c (n * h) ((x.val.val : ℤ) * d)‖ ≤
          A * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a := by
  obtain ⟨Ct, hCt, hdecay⟩ := BB.First.test_decay (a + 2)
  obtain ⟨Cg, hCg, htrunc⟩ := BB.First.truncate_tsum
  refine ⟨Cg * Ct, by positivity, ?_⟩
  intro K c Y₀ d _ v B R hK hB hd1 hd2 hR hY n x
  have hw1 : (1 : ℝ) ≤ (d : ℝ) / K :=
    (one_le_div (by positivity : (0 : ℝ) < K)).mpr (by exact_mod_cast hd1)
  have hw2 : (d : ℝ) / K ≤ 2 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by exact_mod_cast hd2)
  let D := Ct * (1 + |v|) ^ (a + 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hf (h : ℤ) (hh : h ≠ 0) :
      ‖hMode K v B n c x d h‖ * |(h : ℝ) * (1 / B)| ^ (a + 2) ≤ D := by
    have hnorm : ‖hMode K v B n c x d h‖ = ‖mixHat K v B d h‖ := by
      simp [hMode, hh, Second.phase_eq, ZMod.stdAddChar_apply]
    rw [hnorm, mul_one_div]
    have hpow : |(h : ℝ) / B| ^ (a + 2) ≤ (1 + |(h : ℝ) / B|) ^ (a + 2) :=
      pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) (a + 2)
    exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans
      (hdecay v ((d : ℝ) / K) hw1 hw2 ((h : ℝ) / B))
  have ht := (htrunc a Y₀ (1 / B) R D (hMode K v B n c x d)
    (by positivity) hR hY hD hf).2
  rw [hMode_sum_Icc] at ht
  change ‖(∑' h : ℤ, hMode K v B n c x d h) - _‖ ≤ _
  refine ht.trans_eq ?_
  rw [one_div_one_div]
  dsimp [D]
  ring

private theorem mixInner_tail (a : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K c Y₀ d : ℕ} {v B R : ℝ},
      0 < K → 0 < B → K ≤ d → d ≤ 2 * K →
      0 < R → R ≤ (Y₀ : ℝ) * (1 / B) →
      ∀ (L : ℕ) (t : ℤ) (f : ℕ) (m : ℤ),
        ‖mixInner L K t v B f c d m -
          ∑ h ∈ nz Y₀, mixHat K v B d h * mixKlo d c m ((L : ℤ) * t * f * h)‖ ≤
          (c : ℝ) * (A * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a) := by
  obtain ⟨A, hA, htail⟩ := hSum_tail a
  refine ⟨A, hA, ?_⟩
  intro K c Y₀ d v B R hK hB hd1 hd2 hR hY L t f m
  by_cases hc : c = 0
  · simp [mixInner, mixKlo, hc]
  have : NeZero c := ⟨hc⟩
  have hklo :
      (∑ h ∈ nz Y₀, mixHat K v B d h * mixKlo d c m ((L : ℤ) * t * f * h)) =
        ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m : ZMod c) * x.val) *
          ∑ h ∈ nz Y₀, mixHat K v B d h *
            Second.phase c (((L : ℤ) * t * f) * h) ((x.val.val : ℤ) * d) := by
    simp only [mixKlo, dite_eq_left hc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
    ring
  simp only [mixInner, dite_eq_left hc]
  rw [hklo, ← sum_sub_distrib]
  let E := A * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a
  have hE : 0 ≤ E := by unfold E; positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => E) ?_).trans ?_)
  · intro x _
    rw [← mul_sub, norm_mul]
    have hchar : ‖ZMod.stdAddChar ((m : ZMod c) * x.val)‖ = 1 := by
      simp [ZMod.stdAddChar_apply]
    rw [hchar, one_mul]
    exact htail hK hB hd1 hd2 hR hY ((L : ℤ) * t * f) x
  · rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) hE

private theorem Wc_bound :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ (C K c : ℕ) (m : ℤ), ‖Wc C K c m‖ ≤ Cg / (c : ℝ) := by
  obtain ⟨Cg, hCg, hg⟩ := BB.First.schwartz_decay g₀ 0
  refine ⟨Cg, hCg, fun C K c m => ?_⟩
  rw [Wc, norm_div, norm_mul, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg c)
  have h1 := w_norm_le_one ((c : ℝ) / C)
  have h2 : ‖𝓕 (g₀ : ℝ → ℂ) ((m : ℝ) * C / (K * c))‖ ≤ Cg := by
    simpa using hg ((m : ℝ) * C / (K * c))
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa only [one_mul] using h2)

private theorem card_nz (M : ℕ) : (nz M).card = 2 * M := by
  rw [nz, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
  omega

private theorem mix_diff_bound (a : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L F C K : ℕ} {t : ℤ} {v B R : ℝ} {d d' M₀ Y₀ : ℕ},
      0 < K → 0 < B → K ≤ d → d ≤ 2 * K →
      0 < R → R ≤ (Y₀ : ℝ) * (1 / B) →
      ‖mixOpen L F C K t v B d d' M₀ - mixCut L F C K t v B d d' M₀ Y₀‖ ≤
        A * (1 + |v|) ^ (a + 2) * ((F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2 / R ^ a) := by
  obtain ⟨Ai, hAi, hinner⟩ := mixInner_tail a
  obtain ⟨Cg, hCg, hWc⟩ := Wc_bound
  refine ⟨16 * Cg * Ai, by positivity, ?_⟩
  intro L F C K t v B R d d' M₀ Y₀ hK hB hd1 hd2 hR hY
  let E := Ai * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a
  have hE : 0 ≤ E := by unfold E; positivity
  have hCgE : 0 ≤ Cg * E := mul_nonneg hCg.le hE
  unfold mixOpen mixCut
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
      (8 * (C : ℝ)) * ((2 * (M₀ : ℝ)) * (Cg * E))) ?_).trans ?_)
  · intro f _
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
        (2 * (M₀ : ℝ)) * (Cg * E)) ?_).trans ?_)
    · intro c hc
      have hc0 : c ≠ 0 := by
        have := (mem_Icc.mp hc).1
        omega
      split_ifs
      · rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => Cg * E) ?_).trans ?_)
        · intro m _
          rw [← mul_sub, norm_mul]
          refine (mul_le_mul (hWc C K c m) (hinner hK hB hd1 hd2 hR hY L t f m)
            (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hc0)]
        · rw [sum_const, nsmul_eq_mul, card_nz, Nat.cast_mul, Nat.cast_ofNat]
      · rw [sub_zero, norm_zero]
        positivity
    · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    dsimp [E]
    ring_nf
    exact le_rfl

private theorem mix_cut_of_exp (a k : ℕ) (hk : a + 2 = k)
    (ha : (1 / 10^9 : ℝ) * (a : ℝ) = 40) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      F ≤ H^2 → 0 < C → C ≤ H^2 → 0 < K → K ≤ H^2 →
      0 < B → B ≤ (H:ℝ)^2 → K ≤ d → d ≤ 2*K →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      let Y₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*B⌉₊
      ‖mixOpen L F C K t v B d d' M₀ - mixCut L F C K t v B d d' M₀ Y₀‖ ≤
        (1+|v|)^k * (H:ℝ)^(-(10:ℝ)) := by
  obtain ⟨A, hA, hdiff⟩ := mix_diff_bound a
  refine eventually_atTop.mpr ⟨max 1 ⌈A⌉₊, fun H hH => ?_⟩
  intro L F C K t v B d d' hF _ hC hK hKH hB hBH hd1 hd2 M₀ Y₀
  have hH1_nat : 1 ≤ H := le_of_max_le_left hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1_nat
  have hHpos : (0 : ℝ) < (H : ℝ) := zero_lt_one.trans_le hH1
  have hAH : A ≤ (H : ℝ) ^ (19 : ℝ) := by
    have hA1 : A ≤ (H : ℝ) :=
      (Nat.le_ceil A).trans (by exact_mod_cast le_of_max_le_right hH)
    exact hA1.trans ((Real.rpow_one (H : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)))
  let R := (H : ℝ) ^ (1 / 10^9 : ℝ)
  have hRpos : 0 < R := Real.rpow_pos_of_pos hHpos _
  have hRH : R ≤ (H : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hRa : R ^ a = (H : ℝ) ^ (40 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le, ha]
  have hRY : R ≤ (Y₀ : ℝ) * (1 / B) := by
    have hceil : R * B ≤ (Y₀ : ℝ) := Nat.le_ceil (R * B)
    calc
      R = (R * B) * (1 / B) := by rw [mul_assoc, mul_one_div_cancel hB.ne', mul_one]
      _ ≤ (Y₀ : ℝ) * (1 / B) := mul_le_mul_of_nonneg_right hceil (by positivity)
  have hM₀ : (M₀ : ℝ) ≤ (H : ℝ) ^ 3 := by
    have hMK : R * (K : ℝ) ≤ ((H ^ 3 : ℕ) : ℝ) := by
      have hKr : (K : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hKH
      calc
        R * (K : ℝ) ≤ (H : ℝ) * (H : ℝ) ^ 2 :=
          mul_le_mul hRH hKr (Nat.cast_nonneg _) hHpos.le
        _ = ((H ^ 3 : ℕ) : ℝ) := by push_cast; ring
    have hm : M₀ ≤ H ^ 3 := Nat.ceil_le.mpr hMK
    exact_mod_cast hm
  have hnum : (F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2 ≤ (H : ℝ) ^ (11 : ℝ) := by
    have hFr : (F : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hF
    have hCr : (C : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hC
    have hBr : B ^ 2 ≤ ((H : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hB.le hBH 2
    calc
      (F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2
        ≤ (H : ℝ) ^ 2 * (H : ℝ) ^ 2 * (H : ℝ) ^ 3 * ((H : ℝ) ^ 2) ^ 2 := by gcongr
      _ = (H : ℝ) ^ (11 : ℕ) := by ring
      _ = (H : ℝ) ^ (11 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hb := hdiff (L := L) (F := F) (C := C) (t := t) (v := v) (d' := d') (M₀ := M₀)
    hK hB hd1 hd2 hRpos hRY
  rw [hk, hRa] at hb
  let V := (1 + |v|) ^ k
  have hV : 0 ≤ V := by unfold V; positivity
  refine hb.trans ?_
  calc
    A * V * ((F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2 / (H : ℝ) ^ (40 : ℝ))
      = V * (A * ((F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2) / (H : ℝ) ^ (40 : ℝ)) := by ring
    _ ≤ V * ((H : ℝ) ^ (19 : ℝ) * (H : ℝ) ^ (11 : ℝ) / (H : ℝ) ^ (40 : ℝ)) := by gcongr
    _ = V * (H : ℝ) ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_add hHpos, ← Real.rpow_sub hHpos]
      norm_num

theorem mix_cut :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      F ≤ H^2 → 0 < C → C ≤ H^2 → 0 < K → K ≤ H^2 →
      0 < B → B ≤ (H:ℝ)^2 → K ≤ d → d ≤ 2*K →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      let Y₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*B⌉₊
      ‖mixOpen L F C K t v B d d' M₀ - mixCut L F C K t v B d d' M₀ Y₀‖ ≤
        (1+|v|)^(40000000002 : ℕ) * (H:ℝ)^(-(10:ℝ)) :=
  mix_cut_of_exp 40000000000 40000000002 (by norm_num) (by norm_num)

end BB.SW613.First
end

end

/- MixMobius -/
section

/-!
Möbius inversion removing the second coprimality condition `c.Coprime d'`
from `mixCut`, reducing it to divisor-indexed sums `mixDir`.
The Möbius indicator sum and norm bound adapt `UnitFiberSieve` and `SecondOuter`
from `Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise`.
-/

open Finset BB.Second
noncomputable section
namespace BB.SW613.First

private theorem w_zero_of_gt {C c : ℕ} (hC : 0 < C) (hc : 8 * C < c) :
    w ((c : ℝ) / C) = 0 := by
  by_contra hn
  have hu := (div_le_iff₀ (by positivity : (0 : ℝ) < C)).mp (w_support hn).2
  have hlt : 8 * (C : ℝ) < (c : ℝ) := by exact_mod_cast hc
  linarith

private theorem Wc_zero_of_gt {C K c : ℕ} (m : ℤ) (hC : 0 < C) (hc : 8 * C < c) :
    Wc C K c m = 0 := by
  rw [Wc, w_zero_of_gt hC hc, zero_mul, zero_div]

private theorem moebius_coprime {d' : ℕ} (hd' : 0 < d') (c : ℕ) :
    (∑ s ∈ d'.divisors.filter (· ∣ c), (ArithmeticFunction.moebius s : ℂ)) =
      if c.Coprime d' then 1 else 0 := by
  have hs : d'.divisors.filter (· ∣ c) = (c.gcd d').divisors := by
    ext s
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hd'.ne',
      (Nat.gcd_pos_of_pos_right c hd').ne', ne_eq, not_false_eq_true, true_and, and_comm]
  rw [hs, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp only [Nat.coprime_iff_gcd_eq_one, Int.cast_ite, Int.cast_zero, Int.cast_one]

private theorem sum_div_reindex {N s : ℕ} (hs : 0 < s) (A : ℕ → ℂ)
    (hA : ∀ c, N < c → A c = 0) :
    (∑ c ∈ (Icc 1 N).filter (s ∣ ·), A c) = ∑ y ∈ Icc 1 N, A (s * y) := by
  have hrhs : (∑ y ∈ (Icc 1 N).filter (fun y => s * y ≤ N), A (s * y)) =
      ∑ y ∈ Icc 1 N, A (s * y) := by
    refine sum_subset (filter_subset _ _) fun y hy hnot => ?_
    rw [mem_filter] at hnot
    exact hA (s * y) (lt_of_not_ge fun hle => hnot ⟨hy, hle⟩)
  rw [← hrhs]
  symm
  refine sum_bij (fun y _ => s * y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨hyI, hle⟩ := mem_filter.mp hy
    obtain ⟨hy1, _⟩ := mem_Icc.mp hyI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs hy1, hle⟩, dvd_mul_right s y⟩
  · intro y₁ _ y₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hs h
  · intro c hc
    obtain ⟨hcI, hdvd⟩ := mem_filter.mp hc
    obtain ⟨hc1, hcN⟩ := mem_Icc.mp hcI
    have hmul : s * (c / s) = c := Nat.mul_div_cancel' hdvd
    have hq1 : 1 ≤ c / s := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul
      omega
    exact ⟨c / s, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, (Nat.div_le_self c s).trans hcN⟩,
      hmul.le.trans hcN⟩, hmul⟩

private theorem mixLine_eq_zero_of_not_coprime (C K d s : ℕ) (m n : ℤ)
    (hns : ¬ d.Coprime s) :
    mixLine C K d s m n = 0 := by
  unfold mixLine
  refine sum_eq_zero fun y _ => ite_eq_right fun hcop => ?_
  exact hns (Nat.coprime_mul_iff_left.mp hcop).1.symm

private theorem c_sum_moebius (C K d d' : ℕ) (m n : ℤ) (hC : 0 < C) (hd' : 0 < d') :
    (∑ c ∈ Icc 1 (8 * C),
      if c.Coprime d ∧ c.Coprime d' then Wc C K c m * mixKlo d c m n else 0) =
      ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
        (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m n := by
  let A : ℕ → ℂ := fun c => if c.Coprime d then Wc C K c m * mixKlo d c m n else 0
  have hA : ∀ c, 8 * C < c → A c = 0 := by
    intro c hc
    simp only [A, Wc_zero_of_gt m hC hc, zero_mul, ite_self]
  have hsplit (c : ℕ) :
      (if c.Coprime d ∧ c.Coprime d' then Wc C K c m * mixKlo d c m n else 0) =
        (if c.Coprime d' then (1 : ℂ) else 0) * A c := by
    dsimp only [A]
    split_ifs <;> first | tauto | simp only [one_mul, zero_mul]
  simp_rw [hsplit, ← moebius_coprime hd']
  calc
    (∑ c ∈ Icc 1 (8 * C),
        (∑ s ∈ d'.divisors.filter (· ∣ c), (ArithmeticFunction.moebius s : ℂ)) * A c)
      = ∑ c ∈ Icc 1 (8 * C), ∑ s ∈ d'.divisors,
          if s ∣ c then (ArithmeticFunction.moebius s : ℂ) * A c else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_filter, sum_mul]
        exact sum_congr rfl fun s _ => by split_ifs <;> simp
    _ = ∑ s ∈ d'.divisors,
          (ArithmeticFunction.moebius s : ℂ) * ∑ c ∈ (Icc 1 (8 * C)).filter (s ∣ ·), A c := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_filter, mul_sum]
        exact sum_congr rfl fun c _ => by split_ifs <;> simp
    _ = ∑ s ∈ d'.divisors,
          (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m n := by
        refine sum_congr rfl fun s hs => ?_
        rw [sum_div_reindex (Nat.pos_of_mem_divisors hs) A hA]
        rfl
    _ = ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
          (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m n := by
        symm
        refine sum_subset (filter_subset _ _) fun s hs hnot => ?_
        rw [mem_filter] at hnot
        have hns : ¬ d.Coprime s := fun hcop => hnot ⟨hs, hcop⟩
        rw [mixLine_eq_zero_of_not_coprime C K d s m n hns, mul_zero]

private theorem mixCut_eq_moebius (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ Y₀ : ℕ)
    (hC : 0 < C) (hd' : 0 < d') :
    mixCut L F C K t v B d d' M₀ Y₀ =
      ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
        (ArithmeticFunction.moebius s : ℂ) * mixDir L F C K t v B d s M₀ Y₀ := by
  have hcell (f c : ℕ) :
      (if c.Coprime d ∧ c.Coprime d' then
        ∑ m ∈ nz M₀, Wc C K c m * ∑ h ∈ nz Y₀,
          mixHat K v B d h * mixKlo d c m ((L : ℤ) * t * f * h)
      else 0) =
        ∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
          mixHat K v B d h *
            (if c.Coprime d ∧ c.Coprime d' then
              Wc C K c m * mixKlo d c m ((L : ℤ) * t * f * h)
            else 0) := by
    by_cases hcop : c.Coprime d ∧ c.Coprime d'
    · simp only [ite_eq_left hcop, mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun h _ => ?_
      ring
    · simp only [ite_eq_right hcop, mul_zero, sum_const_zero]
  have hlhs :
      mixCut L F C K t v B d d' M₀ Y₀ =
        ∑ f ∈ Icc 1 F, ∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
          mixHat K v B d h *
            ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
              (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m ((L : ℤ) * t * f * h) := by
    unfold mixCut
    refine sum_congr rfl fun f _ => ?_
    simp_rw [hcell f]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [← mul_sum, c_sum_moebius C K d d' m ((L : ℤ) * t * f * h) hC hd']
  rw [hlhs]
  symm
  unfold mixDir
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  exact sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem mix_mobius (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ Y₀ : ℕ)
    (hC : 0 < C) (hd' : 0 < d') :
    ‖mixCut L F C K t v B d d' M₀ Y₀‖ ≤
      ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
        ‖mixDir L F C K t v B d s M₀ Y₀‖ := by
  rw [mixCut_eq_moebius L F C K t v B d d' M₀ Y₀ hC hd']
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)

end BB.SW613.First
end

end

/- MixSigns -/
section

/-! Sign splitting for the mixed frequency sum `mixDir` into the four signed
pieces `mixPiece` with `τ, σ ∈ {1, -1}`. The `nz` splitting follows the pattern
of `BB.Second.nz_abs_sum` in
`Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualZeroBase`. -/

open Finset BB.Second
noncomputable section
namespace BB.SW613.First

private theorem nz_sum_eq (M : ℕ) (g : ℤ → ℂ) :
    (∑ i ∈ nz M, g i) =
      (∑ i ∈ Icc 1 M, g (1 * (i : ℤ))) + (∑ i ∈ Icc 1 M, g ((-1) * (i : ℤ))) := by
  let pos : ℕ → ℤ := fun n => 1 * (n : ℤ)
  let neg : ℕ → ℤ := fun n => (-1) * (n : ℤ)
  have he : nz M = (Icc 1 M).image pos ∪ (Icc 1 M).image neg := by
    ext z
    simp only [nz, mem_erase, mem_Icc, mem_union, mem_image, pos, neg]
    constructor
    · rintro ⟨hz, hl, hu⟩
      by_cases h : 0 < z
      · exact Or.inl ⟨z.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-z).toNat, by omega, by omega⟩
    · rintro (⟨i, ⟨hi, hi'⟩, rfl⟩ | ⟨i, ⟨hi, hi'⟩, rfl⟩) <;> omega
  have hd : Disjoint ((Icc 1 M).image pos) ((Icc 1 M).image neg) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, h⟩ := mem_image.mp hz'
    dsimp [pos, neg] at h
    have hi1 := (mem_Icc.mp hi).1
    have hj1 := (mem_Icc.mp hj).1
    omega
  rw [he, sum_union hd, sum_image, sum_image]
  · intro i _ j _ h
    dsimp [neg] at h
    omega
  · intro i _ j _ h
    dsimp [pos] at h
    omega

private theorem mixPiece_eq (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ) (τ σ : ℤ) :
    mixPiece L F C K t v B d s M₀ Y₀ τ σ =
      ∑ f ∈ Icc 1 F, ∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
        mixHat K v B d (σ * (h : ℤ)) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (σ * (h : ℤ))) := by
  unfold mixPiece mixCoeff
  have hinner : ∀ m ∈ Icc 1 M₀,
      (∑ n ∈ Icc 1 (F * Y₀),
        (∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1 * z.2 = n),
          mixHat K v B d (σ * (z.2 : ℤ))) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * σ * (n : ℤ))) =
      ∑ f ∈ Icc 1 F, ∑ h ∈ Icc 1 Y₀,
        mixHat K v B d (σ * (h : ℤ)) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (σ * (h : ℤ))) := by
    intro m _
    have hmul : ∀ n ∈ Icc 1 (F * Y₀),
        (∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1 * z.2 = n),
          mixHat K v B d (σ * (z.2 : ℤ))) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * σ * (n : ℤ)) =
        ∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1 * z.2 = n),
          mixHat K v B d (σ * (z.2 : ℤ)) *
            mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * (z.1 : ℤ) * (σ * (z.2 : ℤ))) := by
      intro n _
      rw [sum_mul]
      refine sum_congr rfl fun z hz => ?_
      have hzn : z.1 * z.2 = n := (mem_filter.mp hz).2
      have harg : (L : ℤ) * t * σ * (n : ℤ) = (L : ℤ) * t * (z.1 : ℤ) * (σ * (z.2 : ℤ)) := by
        rw [← hzn, Nat.cast_mul]
        ring
      rw [harg]
    rw [sum_congr rfl hmul]
    rw [sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1 * z.2)]
    · rw [sum_product]
    · intro z hz
      rw [mem_product, mem_Icc, mem_Icc] at hz
      rw [mem_Icc]
      exact ⟨Nat.mul_le_mul hz.1.1 hz.2.1, Nat.mul_le_mul hz.1.2 hz.2.2⟩
  rw [sum_congr rfl hinner, sum_comm]

theorem mix_signs (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ)
    {E : ℝ} (h : ∀ τ σ : ℤ, |τ| = 1 → |σ| = 1 →
      ‖mixPiece L F C K t v B d s M₀ Y₀ τ σ‖ ≤ E) :
    ‖mixDir L F C K t v B d s M₀ Y₀‖ ≤ 4*E := by
  have hsplit : mixDir L F C K t v B d s M₀ Y₀ =
      (mixPiece L F C K t v B d s M₀ Y₀ 1 1 + mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)) +
      (mixPiece L F C K t v B d s M₀ Y₀ (-1) 1 + mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1)) := by
    rw [mixDir]
    have h1 : ∀ f ∈ Icc 1 F,
        (∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
          mixHat K v B d h * mixLine C K d s m ((L : ℤ) * t * (f : ℤ) * h)) =
        ((∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d (1 * (h : ℤ)) *
              mixLine C K d s (1 * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (1 * (h : ℤ)))) +
          (∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d ((-1) * (h : ℤ)) *
              mixLine C K d s (1 * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * ((-1) * (h : ℤ))))) +
        ((∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d (1 * (h : ℤ)) *
              mixLine C K d s ((-1) * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (1 * (h : ℤ)))) +
          (∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d ((-1) * (h : ℤ)) *
              mixLine C K d s ((-1) * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * ((-1) * (h : ℤ))))) := by
      intro f _
      rw [nz_sum_eq M₀]
      simp_rw [nz_sum_eq Y₀, sum_add_distrib]
    rw [sum_congr rfl h1]
    simp_rw [sum_add_distrib, ← mixPiece_eq]
  rw [hsplit]
  have h11 := h 1 1 (by norm_num) (by norm_num)
  have h1m := h 1 (-1) (by norm_num) (by norm_num)
  have hm1 := h (-1) 1 (by norm_num) (by norm_num)
  have hmm := h (-1) (-1) (by norm_num) (by norm_num)
  calc
    ‖(mixPiece L F C K t v B d s M₀ Y₀ 1 1 + mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)) +
        (mixPiece L F C K t v B d s M₀ Y₀ (-1) 1 + mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1))‖
      ≤ ‖mixPiece L F C K t v B d s M₀ Y₀ 1 1 + mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)‖ +
        ‖mixPiece L F C K t v B d s M₀ Y₀ (-1) 1 + mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1)‖ :=
        norm_add_le _ _
    _ ≤ (‖mixPiece L F C K t v B d s M₀ Y₀ 1 1‖ + ‖mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)‖) +
        (‖mixPiece L F C K t v B d s M₀ Y₀ (-1) 1‖ + ‖mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1)‖) :=
        by exact add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ 4 * E := by linarith

end BB.SW613.First
end

end

/- MixBound -/
section

/-! The mixed term with one vanishing frequency. The second coprimality
condition is expanded over divisors before we apply the spectral estimate. -/
open Filter Finset
noncomputable section
namespace BB.SW613.First

lemma mix_finite :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d d' M₀ Y₀ : ℕ} {B v : ℝ} {t : ℤ},
    MixRange H L F C K d M₀ Y₀ B → d' ≤ 2*K → Odd d' → L.Coprime d' →
    |t| = 1 → ‖mixCut L F C K t v B d d' M₀ Y₀‖ ≤
      mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,mix_piece] with H he hpiece
  intro L F C K d d' M₀ Y₀ B v t h hku ho hc ht
  let S := d'.divisors.filter (fun s => d.Coprime s)
  have hs : (S.card:ℝ) ≤ mixE H :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (he.divisors h.Kh hku)
  let Z := mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B
  have hz : 0 ≤ Z := by have := h.Bp; unfold Z; positivity
  refine (mix_mobius L F C K t v B d d' M₀ Y₀ h.Cp ho.pos).trans ?_
  refine le_trans (b:=∑ _ ∈ S, 4*Z) (sum_le_sum ?_) ?_
  · intro s hs
    obtain ⟨hd,hdc⟩ := mem_filter.mp hs
    have hv := (Nat.mem_divisors.mp hd).1
    have hsl := (Nat.le_of_dvd ho.pos hv).trans hku
    have hcs := hc.of_dvd_right hv
    have hos : Odd s := by
      obtain ⟨u,hu⟩ := hv
      rw [hu] at ho
      exact (Nat.odd_mul.mp ho).1
    exact mix_signs _ _ _ _ _ _ _ _ _ _ _ fun _ _ hτ hσ =>
      hpiece h hsl hos hcs hdc ht hτ hσ
  · rw [sum_const,nsmul_eq_mul]
    have h4 : 4 ≤ mixE H := le_trans (by norm_num) he.large
    exact (mul_le_mul hs (mul_le_mul_of_nonneg_right h4 hz) (by positivity)
      he.pos.le).trans_eq (by unfold Z; ring)

private lemma mix_absorb {H K F : ℕ} {B X : ℝ}
    (h : MixAmbient H) (hK : 0 < K) (hF : 0 < F) (hb : 0 < B)
    (hB : 1 ≤ mixE H ^ 100 * B) (hX : 1 ≤ X) :
    X * (H:ℝ)^(-(10:ℝ)) +
      mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B ≤
        X * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by have := h.big; omega)
  have hH0 : (0:ℝ) < H := zero_lt_one.trans_le hH
  have hE : 2 ≤ mixE H := le_trans (by norm_num) h.large
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let Z := mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B
  have hz : 1 ≤ Z := by
    have hk : 1 ≤ Real.sqrt (K:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hK)
    have hf : 1 ≤ (F:ℝ) := by exact_mod_cast hF
    have hz := Real.one_le_rpow hH (by norm_num : (0:ℝ) ≤ 1/4+1/100000)
    refine hB.trans (mul_le_mul_of_nonneg_right ?_ hb.le)
    exact (pow_le_pow_right₀ h.one (by decide : 100 ≤ 206)).trans
      (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hz hk) hf) |>.trans_eq
          (by ring))
  have hz' : (H:ℝ)^(-(10:ℝ)) ≤ Z :=
    (Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)).trans hz
  have hpow : mixE H ^ 207 * (H:ℝ)^(1/4+1/100000:ℝ) ≤ (H:ℝ)^(1/4+3/100000:ℝ) := by
    rw [mixE,← Real.rpow_mul_natCast hH0.le,← Real.rpow_add hH0]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  calc
    _ ≤ X*Z + X*Z := add_le_add (mul_le_mul_of_nonneg_left hz' hX0.le)
      (le_mul_of_one_le_left (zero_le_one.trans hz) hX)
    _ = 2*(X*Z) := by ring
    _ ≤ mixE H*(X*Z) := mul_le_mul_of_nonneg_right hE
      (mul_nonneg hX0.le (zero_le_one.trans hz))
    _ = X * (mixE H ^ 207 * (H:ℝ)^(1/4+1/100000:ℝ)) * Real.sqrt K * F * B := by
      unfold Z
      ring
    _ ≤ _ := by gcongr

theorem mix_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      H ≤ 2*L → L ≤ H → 0 < F → F ≤ H^2 → 0 < C → C ≤ H^2 →
      0 < K → K ≤ H^2 → (H:ℝ)^(-(1/10000000:ℝ)) ≤ B → B ≤ (H:ℝ)^2 →
      (C:ℝ)^2 ≤ 10^9*(L:ℝ)*F*B → (L:ℝ)*F*B ≤ 10^9*(C:ℝ)^2 →
      4*(K:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ) → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      ‖mixOpen L F C K t v B d d' M₀‖ ≤
        (1+|v|)^(40000000002:ℕ) * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,mix_finite,mix_cut] with H he hf hcut
  intro L F C K t v B d d' hhl hl hF hF' hC hC' hK hK' hb hb' hlo hhi hlev ht hd hd'
  let M₀ := ⌈mixE H * K⌉₊
  let Y₀ := ⌈mixE H * B⌉₊
  have hr := mix_range he hhl hl hF hF' hC hC' hK hK' hb hb' hlo hhi hlev hd
  have h₁ := hcut (L:=L) (d':=d') (v:=v) (t:=t) hF' hC hC' hK hK' hr.Bp hb' hd.1 hd.2.1
  have h₂ := hf (v:=v) hr hd'.2.1 hd'.2.2.1 hd'.2.2.2.1 ht
  have hX : 1 ≤ (1+|v|)^(40000000002 : ℕ) :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  exact (norm_le_norm_sub_add (mixOpen L F C K t v B d d' M₀)
    (mixCut L F C K t v B d d' M₀ Y₀)).trans
    ((add_le_add h₁ h₂).trans (mix_absorb he hK hF hr.Bp hr.Bo hX))

end BB.SW613.First

end

end
end
