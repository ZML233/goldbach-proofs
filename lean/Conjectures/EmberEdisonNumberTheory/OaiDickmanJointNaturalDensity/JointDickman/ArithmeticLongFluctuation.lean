import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateSquareMoment

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryScalarBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

lemma auxiliary_threshold_bounds {v : ℝ} (hv : 1 ≤ v) :
    ((v^10)⁻¹)^2 ≤ 1 ∧ ((v^10)⁻¹)^2 ≤ 1/v^4 := by
  have hv0 : 0 < v := by linarith
  have hp : v^2 ≤ v^10 := pow_le_pow_right₀ hv (by norm_num)
  have hi : (v^10)⁻¹ ≤ (v^2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr hp
  constructor
  · have h10 : 1 ≤ v^10 := one_le_pow₀ hv
    have h1 : (v^10)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr h10
    nlinarith [inv_nonneg.mpr (pow_nonneg hv0.le 10)]
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (v^10)⁻¹) hi 2
    simpa only [← inv_pow,← pow_mul,one_div] using hh

lemma auxiliary_frequency_log {X T : ℝ} (hX : 1 ≤ Real.log X)
    (hX0 : 0 < X) (hT : 0 ≤ T) (hTX : T ≤ X) :
    2*(1+Real.log (2*T+1)) ≤ 8*Real.log X := by
  have hX1 : 1 ≤ X := by
    have hh := Real.log_le_sub_one_of_pos hX0
    linarith
  have hl := Real.log_le_log (by linarith : 0<2*T+1)
    (show 2*T+1 ≤ 3*X by linarith)
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hX0.ne'] at hl
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  nlinarith

lemma auxiliary_exceptional_power {X a β : ℝ} (hX : 0 < X) (ha : 0 ≤ a)
    (hab : a ≤ X^β) :
    X^(5/12:ℝ)*Real.sqrt (2*X)*a/X ≤ 2*X^(β-1/12) := by
  have hs : Real.sqrt (2*X) ≤ 2*X^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hX.le]
  have hb := mul_le_mul
    (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hX.le _)) hab ha
    (by positivity : 0 ≤ X^(5/12:ℝ)*(2*X^(1/2:ℝ)))
  apply (div_le_div_of_nonneg_right hb hX.le).trans_eq
  calc
    _ = 2*(X^(5/12:ℝ)*X^(1/2:ℝ)*X^β/X) := by ring
    _ = 2*X^(β-1/12) := by
      rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_sub_one hX.ne']
      congr 2
      ring

lemma eventually_auxiliary_log_lower {α : ℝ} (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ a : ℝ, Real.exp (-1)*X^α ≤ a →
      1 ≤ Real.log a ∧ (α/2)*Real.log X ≤ Real.log a := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4/α)),
    eventually_gt_atTop (0:ℝ)] with X hlog hX a ha
  have hprod : 0 < Real.exp (-1)*X^α := by positivity
  have hh := Real.log_le_log hprod ha
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hX _).ne',
    Real.log_exp,Real.log_rpow hX] at hh
  have hlarge := (div_le_iff₀ hα).mp hlog
  constructor <;> nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryLogWeights.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

lemma auxiliary_threshold_log_weight {k L c u v : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ L*u) (hc : 0 < c) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hcv : c*u ≤ v) :
    k^2*((v^10)⁻¹)^2*u ≤ L^2/c^4/u := by
  have hu0 : 0 < u := by linarith
  have hcu : 0 < c*u := mul_pos hc hu0
  have ht := (auxiliary_threshold_bounds hv).2.trans
    (one_div_le_one_div_of_le (pow_pos hcu 4)
      (pow_le_pow_left₀ hcu.le hcv 4))
  calc
    _ ≤ (L*u)^2*(1/(c*u)^4)*u := by gcongr
    _ = _ := by field_simp

lemma auxiliary_cofactor_log_weight {k L c u v : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ L*u) (hc : 0 < c) (hu : 1 ≤ u)
    (hcv : c*u ≤ v) : k^2/v^2 ≤ L^2/c^2 := by
  have hu0 : 0 < u := by linarith
  have hcu : 0 < c*u := mul_pos hc hu0
  calc
    _ ≤ (L*u)^2/(c*u)^2 := by gcongr
    _ = _ := by field_simp

lemma auxiliary_cross_log_weight {k L u v H : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ L*u) (hu : 1 ≤ u) (hv : 1 ≤ v) (hH : 0 ≤ H) :
    k^2*((v^10)⁻¹)^2*(H*u^2+1) ≤ L^2*(H+1)*u^4 := by
  have hhu : H*u^2+1 ≤ (H+1)*u^2 := by nlinarith
  calc
    _ ≤ (L*u)^2*1*((H+1)*u^2) := by
      gcongr
      exact (auxiliary_threshold_bounds hv).1
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryCostBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem auxiliary_cost_bound {N : ℕ} {T a b C H L c β k : ℝ}
    (hN : 0 < (N:ℝ)) (hlog : 1 ≤ Real.log (N:ℝ))
    (hT : 0 ≤ T) (hTN : T ≤ N) (ha : 0 ≤ a) (haβ : a ≤ (N:ℝ)^β)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hc : 0 < c)
    (hv : 1 ≤ Real.log a) (hcv : c*Real.log (N:ℝ) ≤ Real.log a)
    (hk0 : 0 ≤ k) (hk : k ≤ L*Real.log (N:ℝ)) :
    k^2*auxiliarySampleCost C H N N T a b ≤
      48000*(8*L^2/c^4/Real.log (N:ℝ)+
        2*L^2*(H+1)*(Real.log (N:ℝ))^4*(N:ℝ)^(β-1/12))+
      L^2*b^2*C/c^2 := by
  let u := Real.log (N:ℝ)
  let v := Real.log a
  let τ := ((v^10)⁻¹)^2
  have hu : 1 ≤ u := hlog
  have ht0 : 0 ≤ τ := by dsimp [τ]; positivity
  have hfreq := auxiliary_frequency_log hlog hN hT hTN
  have hfirst : k^2*τ*(2*(1+Real.log (2*T+1))) ≤ 8*L^2/c^4/u := by
    calc
      _ ≤ k^2*τ*(8*u) := mul_le_mul_of_nonneg_left hfreq (by positivity)
      _ = 8*(k^2*τ*u) := by ring
      _ ≤ 8*(L^2/c^4/u) := mul_le_mul_of_nonneg_left
        (auxiliary_threshold_log_weight hk0 hk hc hu hv hcv) (by norm_num)
      _ = _ := by ring
  have hscale : (N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N ≤ 2*(N:ℝ)^(β-1/12) := by
    apply le_trans _ (auxiliary_exceptional_power hN ha haβ)
    gcongr
  have hsecond : k^2*τ*((H*u^2+1)*(N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N) ≤
      2*L^2*(H+1)*u^4*(N:ℝ)^(β-1/12) := by
    calc
      _ = (k^2*τ*(H*u^2+1))*((N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N) := by ring
      _ ≤ (L^2*(H+1)*u^4)*(2*(N:ℝ)^(β-1/12)) := by
        apply mul_le_mul (auxiliary_cross_log_weight hk0 hk hu hv hH) hscale
        · positivity
        · positivity
      _ = _ := by ring
  have hthird : k^2*(b^2*(C/v^2)) ≤ L^2*b^2*C/c^2 := by
    calc
      _ = b^2*C*(k^2/v^2) := by ring
      _ ≤ b^2*C*(L^2/c^2) := mul_le_mul_of_nonneg_left
        (auxiliary_cofactor_log_weight hk0 hk hc hu hcv) (by positivity)
      _ = _ := by ring
  calc
    _ = 48000*(k^2*τ*(2*(1+Real.log (2*T+1)))+
      k^2*τ*((H*u^2+1)*(N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N))+
      k^2*(b^2*(C/v^2)) := by dsimp [auxiliarySampleCost,u,v,τ]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
      (by norm_num)) hthird

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryCostLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

noncomputable def auxiliaryVanishingCost (H L c β X : ℝ) : ℝ :=
  48000*(8*L^2/c^4/Real.log X+
    2*L^2*(H+1)*(Real.log X)^4*X^(β-1/12))

lemma auxiliaryVanishingCost_nonneg {H L c β X : ℝ} (hH : 0 ≤ H)
    (hX : 1 ≤ X) : 0 ≤ auxiliaryVanishingCost H L c β X := by
  unfold auxiliaryVanishingCost
  have hl := Real.log_nonneg hX
  positivity

theorem auxiliaryVanishingCost_tendsto (H L c : ℝ) {β : ℝ} (hβ : β < 1/12) :
    Tendsto (auxiliaryVanishingCost H L c β) atTop (𝓝 0) := by
  have hlog := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hp := log_power_div_power_tendsto_zero 4 (show 0 < 1/12-β by linarith)
  have hp' : Tendsto (fun X : ℝ => (Real.log X)^4*X^(β-1/12)) atTop (𝓝 0) := by
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show β-1/12=-(1/12-β) by ring,Real.rpow_neg hX.le]
    norm_num [div_eq_mul_inv]
  have h1 := hlog.const_mul (8*L^2/c^4)
  have h2 := hp'.const_mul (2*L^2*(H+1))
  have hh := (h1.add h2).const_mul 48000
  unfold auxiliaryVanishingCost
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_assoc,mul_zero,add_zero] using hh

theorem auxiliary_cost_eventually_bound (C H L : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    {α β : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ T a b k : ℝ,
      0 ≤ T → T ≤ N → Real.exp (-1)*(N:ℝ)^α ≤ a → a ≤ (N:ℝ)^β →
      0 ≤ k → k ≤ L*Real.log (N:ℝ) →
      k^2*auxiliarySampleCost C H N N T a b ≤
        auxiliaryVanishingCost H L (α/2) β N+L^2*b^2*C/(α/2)^2 := by
  have hlow := (eventually_auxiliary_log_lower hα).filter_mono tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hlow,hlog,eventually_gt_atTop (0:ℕ)] with N hlow hlog hN
  intro T a b k hT hTN ha haβ hk0 hk
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hh := hlow a ha
  have ha0 : 0 ≤ a := le_trans (by positivity : 0 ≤ Real.exp (-1)*(N:ℝ)^α) ha
  exact auxiliary_cost_bound hn hlog hT hTN ha0 haβ hC hH
    (by positivity : 0<α/2) hh.1 hh.2 hk0 hk

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryCostSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Classical Topology

lemma card_mul_sum_le_of_square {ι : Type*} (K : Finset ι) (F : ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hF : ∀ k ∈ K, (K.card:ℝ)^2*F k ≤ R) :
    (K.card:ℝ)*(∑ k ∈ K,F k) ≤ R := by
  by_cases hK : K.Nonempty
  · have hc : (0:ℝ)<K.card := by exact_mod_cast hK.card_pos
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      _ = ∑ k ∈ K,(K.card:ℝ)^2*F k := by rw [← mul_sum]; ring
      _ ≤ ∑ _k ∈ K,R := sum_le_sum hF
      _ = _ := by simp
  · have he : K=∅ := not_nonempty_iff_eq_empty.mp hK
    simpa only [he,card_empty,Nat.cast_zero,zero_mul] using hR

theorem auxiliary_cost_sum_bound (C H L : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    {α β : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ (K : Finset ℕ) (a : ℕ → ℝ) (T b : ℝ),
      (K.card:ℝ) ≤ L*Real.log (N:ℝ) → 0 ≤ T → T ≤ N →
      (∀ k ∈ K, Real.exp (-1)*(N:ℝ)^α ≤ a k ∧ a k ≤ (N:ℝ)^β) →
      (K.card:ℝ)*(∑ k ∈ K,auxiliarySampleCost C H N N T (a k) b) ≤
        auxiliaryVanishingCost H L (α/2) β N+L^2*b^2*C/(α/2)^2 := by
  filter_upwards [auxiliary_cost_eventually_bound C H L hC hH hα,
    eventually_ge_atTop (1:ℕ)] with N hN hN1
  intro K a T b hK hT hTN ha
  apply card_mul_sum_le_of_square K _
  · exact add_nonneg (auxiliaryVanishingCost_nonneg hH (by exact_mod_cast hN1))
      (by positivity)
  · intro k hk
    exact hN T (a k) b K.card hT hTN (ha k hk).1 (ha k hk).2 (by positivity) hK

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryLogBins.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical

noncomputable def auxiliaryLogBins (H α β X : ℝ) : Finset ℕ :=
  Icc ⌊H*Real.log (X^α)⌋₊ ⌊H*Real.log (X^β)⌋₊

lemma auxiliary_log_bins_card {H α β X : ℝ} (hH : 0 ≤ H)
    (hβ : 0 ≤ β) (hX : 0 < X) (hlog : 1 ≤ Real.log X) :
    ((auxiliaryLogBins H α β X).card:ℝ) ≤ (H*β+1)*Real.log X := by
  have hX1 : 1 ≤ X := by linarith [Real.log_le_sub_one_of_pos hX]
  have hQ : 1 ≤ X^β := Real.one_le_rpow hX1 hβ
  have hh := mrt_log_bin_card (P := X^α) hH hQ
  change ((auxiliaryLogBins H α β X).card:ℝ) ≤ _ at hh
  rw [Real.log_rpow hX] at hh
  nlinarith

lemma auxiliary_log_bins_endpoints {H α β X : ℝ} (hH : 1 ≤ H)
    (hβ : 0 ≤ β) (hX : 1 ≤ X) {k : ℕ} (hk : k ∈ auxiliaryLogBins H α β X) :
    Real.exp (-1)*X^α ≤ mrtPrimeLogLower H k ∧ mrtPrimeLogLower H k ≤ X^β := by
  exact mrt_log_bin_endpoints hH (Real.rpow_pos_of_pos (by linarith) _)
    (Real.one_le_rpow hX hβ) hk

lemma auxiliary_log_bins_mem {H α β X : ℝ} (hH : 0 ≤ H) (hX : 0 < X)
    {p : ℕ} (hp : p ∈ mrtPrimeBand (X^α) (X^β)) :
    mrtPrimeLogBin H p ∈ auxiliaryLogBins H α β X := by
  have ha := Real.rpow_pos_of_pos hX α
  have hb := Real.rpow_pos_of_pos hX β
  have hh := mrtPrimeBand_bounds ha.le hb.le hp
  exact mrt_prime_log_bin_range hH ha hh.1.le hh.2

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryRangeScales.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem auxiliary_range_scales (A : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℝ,
      Real.exp (-1)*(N:ℝ)^α ≤ a → a ≤ (N:ℝ)^β →
      A ≤ a ∧ 1 ≤ a ∧ 2 ≤ (N:ℝ)/a ∧ 2*(N:ℝ) ≤ a^(4/α) := by
  have hgrow := ((tendsto_rpow_atTop hα).const_mul_atTop (Real.exp_pos (-1))).comp
    tendsto_natCast_atTop_atTop
  have hratio := (tendsto_rpow_atTop (show 0<1-β by linarith)).comp
    tendsto_natCast_atTop_atTop
  have hlog := (eventually_auxiliary_log_lower hα).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hgrow.eventually (eventually_ge_atTop (max A 1)),
    hratio.eventually (eventually_ge_atTop 2),hlog,eventually_ge_atTop (2:ℕ)] with
    N hA hr hlog hN a ha haβ
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<2) hN
  have ha1 : 1 ≤ a := (le_max_right A 1).trans (hA.trans ha)
  have ha0 : 0 < a := by linarith
  have htwo : 2*(N:ℝ)^β ≤ N := by
    calc
      _ ≤ (N:ℝ)^(1-β)*(N:ℝ)^β := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  have hlogA := (hlog a ha).2
  have hpow : (N:ℝ)^2 ≤ a^(4/α) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos ha0]
    apply Real.exp_le_exp.mpr
    calc
      _ = (4/α)*((α/2)*Real.log (N:ℝ)) := by field_simp; ring
      _ ≤ (4/α)*Real.log a := mul_le_mul_of_nonneg_left hlogA (by positivity)
      _ = _ := mul_comm _ _
  refine ⟨(le_max_left A 1).trans (hA.trans ha),ha1,?_,?_⟩
  · apply (le_div_iff₀ ha0).mpr
    linarith
  · apply le_trans _ hpow
    have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
    nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryCofactorScales.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem auxiliary_cofactor_floor_scales :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℝ, 1 ≤ a → a ≤ (N:ℝ)^(1/4:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ) ∧
      (N:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 ∧
      (⌊(2*N:ℝ)/a⌋₊:ℝ) ≤ 2*(N:ℝ) := by
  have hg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with N hquarter hN a ha haN
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<1) hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have ha0 : 0<a := by linarith
  have hs : 1 ≤ (N:ℝ)^(1/2:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hidentity : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/4:ℝ)=N := by
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    norm_num
  have hx : 2*(N:ℝ)^(1/2:ℝ) ≤ (N:ℝ)/a := by
    apply (le_div_iff₀ ha0).mpr
    calc
      _ ≤ 2*(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ) := by gcongr
      _ ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/4:ℝ) := by
        change 2 ≤ (N:ℝ)^(1/4:ℝ) at hquarter
        nlinarith only [hquarter,show 0 ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ) by positivity]
      _ = _ := hidentity
  have hfloor := Nat.lt_floor_add_one ((N:ℝ)/a)
  have hm : (N:ℝ)^(1/2:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ) := by nlinarith
  have hmn : ⌊(N:ℝ)/a⌋₊ ≤ ⌊(2*N:ℝ)/a⌋₊ := by
    apply Nat.floor_mono
    gcongr
    linarith
  have hns : (N:ℝ)^(1/2:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ) :=
    hm.trans (by exact_mod_cast hmn)
  refine ⟨hm,?_,?_⟩
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)^(1/2:ℝ)) hns 2
    have he : ((N:ℝ)^(1/2:ℝ))^2=N := by rw [← Real.rpow_mul_natCast hn.le]; norm_num
    rwa [he] at hh
  · have hf := Nat.floor_le (by positivity : 0 ≤ (2*N:ℝ)/a)
    apply hf.trans
    apply (div_le_iff₀ ha0).mpr
    nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryPowerSeparation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

lemma eventually_scaled_power_lt {c d A B : ℝ} (hcd : c < d)
    (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, (A*X)^c < (X/B)^d := by
  have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hcd)).const_mul (A^c*B^d)
  simp only [mul_zero] at hh
  filter_upwards [hh.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (0:ℝ)] with X hsmall hX
  have he : (A*X)^c/(X/B)^d=(A^c*B^d)*X^(-(d-c)) := by
    rw [Real.mul_rpow hA.le hX.le,Real.div_rpow hX.le hB.le,
      show -(d-c)=c-d by ring,Real.rpow_sub hX]
    field_simp
  rw [← he] at hsmall
  exact (div_lt_one (Real.rpow_pos_of_pos (div_pos hX hB) d)).mp hsmall

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticLongFluctuation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem actual_candidate_long_mean_small
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → T ≤ auxiliaryCutoff B →
        0 < M → M ≤ B^2 → (M : ℝ) ≤ Real.exp B →
        ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          (∑ u ∈ range N, actualCandidateCutError B L T H M τ C χ u)/(N : ℝ) < E B+ε := by
  obtain ⟨E,hE,hbound⟩ := actual_arithmetic_fluctuation_decay hFord hMertens hL hτ hτsmall
  refine ⟨E,hE,?_⟩
  filter_upwards [hbound] with B hbound
  intro C T H M hT hTs hTP hM0 hM hMexp χ hχ ε hε
  have hb := hbound C T H M hT hTs hTP hM0 hM hMexp χ hχ
  have ht := actualCandidateCutError_mean_tendsto (L := L) (H := H) (τ := τ) (C := C) hTP χ
  exact ht.eventually (Iio_mem_nhds (lt_add_of_le_of_pos hb hε))

end JointDickman

end OAI

end
