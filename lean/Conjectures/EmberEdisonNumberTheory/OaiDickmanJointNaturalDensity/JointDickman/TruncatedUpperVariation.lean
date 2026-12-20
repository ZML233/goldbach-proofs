import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseShiftedShort
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticLongFluctuation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteWeightCofactorComplete.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology

lemma finite_weight_cofactor_logarithmic_overlap : ∃ K : ℕ, 2 ≤ K ∧
    ∀ m : ℕ, K ≤ m → ∀ n : ℕ, m ≤ n → n ≤ 3*m →
      2*(Real.log (n:ℝ))^8 ≤ 3*(Real.log (m:ℝ))^8 := by
  have hh := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (31*Real.log 3))
  obtain ⟨K,hK⟩ := eventually_atTop.mp hh
  refine ⟨max K 2,le_max_right _ _,?_⟩
  intro m hm n hmn hn
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnr : 0 < (n:ℝ) := hmr.trans_le (by exact_mod_cast hmn)
  have hlogm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hlm := hK m ((le_max_left _ _).trans hm)
  change 31 * Real.log 3 ≤ Real.log (m:ℝ) at hlm
  have hln : Real.log (n:ℝ) ≤ (32/31:ℝ)*Real.log m := by
    have hs : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast hn
    have hb := Real.log_le_log hnr hs
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hmr.ne'] at hb
    linarith
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hp := pow_le_pow_left₀ hlogn hln 8
  rw [mul_pow] at hp
  have he : 2*(32/31:ℝ)^8 ≤ 3 := by norm_num
  nlinarith [pow_nonneg hlogm 8]

theorem finite_weight_count_window_away_zero {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∃ K : ℕ, 0 < T ∧ 2 ≤ K ∧
    ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c →
        p^k ≤ ⌊(2*N:ℝ)/a⌋₊ → f (p^k) = 1) →
      (∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n → f ((∏ p ∈ D,p)*n) = f n) →
      ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧
        (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) → Disjoint E P →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
        ‖mrtCofactorPolynomial P (finiteWeightedCoefficient f E w) N a t‖ ≤ ε := by
  obtain ⟨T,K₁,hT,hK₁,hsmall⟩ := finite_weight_count_window_logarithmic hc hc1 E hE hε
  obtain ⟨K₂,_,hlarge⟩ := high_frequency_count_window hc hc1 E hε
  obtain ⟨K₃,_,hoverlap⟩ := finite_weight_cofactor_logarithmic_overlap
  refine ⟨T,max K₁ (max K₂ K₃),hT,hK₁.trans (le_max_left _ _),?_⟩
  intro N a ha hm f hf hfb hlocal hinv P hP hdis w hw t htlo hthi
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hm₁ : K₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : K₂ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm₃ : K₃ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  by_cases ht : |t| ≤ 3*(Real.log (m:ℝ))^8
  · exact hsmall N a ha hm₁ f hf hfb hlocal hinv P hP hdis w hw t htlo ht
  have hm2 : 2 ≤ m := hK₁.trans hm₁
  have hm2r : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hx : 2 ≤ (N:ℝ)/a := hm2r.trans (Nat.floor_le (by positivity))
  obtain ⟨_,hmn,hnm⟩ := mrt_cofactor_window_ratio N (by linarith : 0 < a) hx
  change m ≤ n at hmn
  change n ≤ 3*m at hnm
  have ho := hoverlap m hm₃ n hmn hnm
  have hlo : 2*(Real.log (n:ℝ))^8 ≤ |t| := ho.trans (le_of_not_ge ht)
  have heq : ∀ p : ℕ, p.Prime → p ∉ E → (p:ℝ) ≤ (n:ℝ)^c → finiteWeightedCoefficient f E w p = 1 := by
    intro p hp hpE hpc
    rw [finiteWeightedCoefficient_prime_outside hE w hp hpE]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hpn : (p:ℝ) ≤ n := hpc.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hc1)
    have hpcast : p ≤ n := by exact_mod_cast hpn
    have hpow : p^1 ≤ ⌊(2*N:ℝ)/a⌋₊ := by
      simpa only [pow_one] using hpcast
    have hh := hlocal p 1 hp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpc)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpow)
    simpa only [pow_one] using hh
  have hb := hlarge N a ha hm₂ (finiteWeightedCoefficient f E w)
    (finiteWeightedCoefficient_multiplicative f hf hE w)
    (finiteWeightedCoefficient_norm f hfb hw) heq ∅ P (by simp) (fun p hp => (hP p hp).1) t hlo hthi
  have he : mrtMissingCoefficient (finiteWeightedCoefficient f E w) ∅ =
      (finiteWeightedCoefficient f E w : ℕ → ℂ) := by
    funext n
    simp [mrtMissingCoefficient,mrtPrimeMask,mrtPrimeAvoids]
  rwa [he] at hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinCofactorBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

lemma bin_prime_above_first_root {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : 1 ≤ x)
    (i : Fin (J-1)) {p : ℕ} (hp : p ∈ primeBin x J (i.val+1)) :
    p.Prime ∧ x^((1:ℝ)/J) < (p:ℝ) := by
  have hh := (mem_primeBin_iff (by linarith : 0 ≤ x) J (i.val+1) p).mp hp
  refine ⟨hh.1,lt_of_le_of_lt ?_ hh.2.1⟩
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hJr : (0:ℝ) ≤ J := by exact_mod_cast hJ.le
  apply div_le_div_of_nonneg_right _ hJr
  push_cast
  linarith [show (0:ℝ) ≤ i.val by positivity]

lemma binLabel_small_prime_power {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : 1 ≤ x)
    (ζ : Fin (J-1) → ℂ) {p : ℕ} (hp : p.Prime)
    (hpx : (p:ℝ) ≤ x^((1:ℝ)/J)) (k : ℕ) :
    binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ (p^k) = 1 := by
  apply binLabel_eq_one_of_no_factor _ _ (pow_ne_zero _ hp.ne_zero)
  intro i q hq hqp
  obtain ⟨hqprime,hqx⟩ := bin_prime_above_first_root hJ hx i hq
  have heq : q=p := ((Nat.dvd_prime hp).mp (hqprime.dvd_of_dvd_pow hqp)).resolve_left hqprime.ne_one
  subst q
  linarith

lemma binLabel_fixed_product_invariant {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : 1 ≤ x)
    (ζ : Fin (J-1) → ℂ) (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime)
    (hEx : ∀ p ∈ E, (p:ℝ) ≤ x^((1:ℝ)/J)) :
    ∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n →
      binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ ((∏ p ∈ D,p)*n) =
      binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n := by
  intro D hD n _
  apply binLabel_mul_invariant _ _
    (ne_of_gt (prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)))
  intro i q hq hqd
  obtain ⟨hqprime,hqx⟩ := bin_prime_above_first_root hJ hx i hq
  obtain ⟨p,hp,hqp⟩ := (hqprime.prime.dvd_finsetProd_iff id).mp hqd
  have heq : q=p := ((Nat.dvd_prime (hE p (mem_powerset.mp hD hp))).mp hqp).resolve_left hqprime.ne_one
  have hpx := hEx p (mem_powerset.mp hD hp)
  subst q
  linarith


theorem bin_cofactor_away_zero {J : ℕ} (hJ : 0 < J) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∃ K : ℕ, 0 < T ∧ 2 ≤ K ∧
    ∀ (N : ℕ) (a x : ℝ), 1 ≤ a → 1 ≤ x → K ≤ ⌊(N:ℝ)/a⌋₊ →
      (⌊(2*N:ℝ)/a⌋₊:ℝ)^c ≤ x^((1:ℝ)/J) →
      (∀ p ∈ E, (p:ℝ) ≤ x^((1:ℝ)/J)) →
      ∀ (ζ : Fin (J-1) → ℂ), (∀ i, ‖ζ i‖ ≤ 1) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧
        (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) →
      Disjoint E P → ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
      ‖mrtCofactorPolynomial P
        (finiteWeightedCoefficient
          (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E w) N a t‖ ≤ ε := by
  obtain ⟨T,K,hT,hK,hbound⟩ := finite_weight_count_window_away_zero hc hc1 E hE hε
  refine ⟨T,K,hT,hK,?_⟩
  intro N a x ha hx hm hcut hEx ζ hζ P hP hdis w hw t htlo hthi
  apply hbound N a ha hm _ (binLabel_isMultiplicative _ _)
    (norm_binLabel_le_one_of_norm_le _ ζ hζ) ?_
    (binLabel_fixed_product_invariant hJ hx ζ E hE hEx) P hP hdis w hw t htlo hthi
  intro p k hp hpc _
  exact binLabel_small_prime_power hJ hx ζ hp (hpc.trans hcut) k

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinAuxiliaryCofactor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem bin_auxiliary_cofactor {J : ℕ} (hJ : 0 < J)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {A H α β : ℝ}
    (hA : 0 < A) (hH : 2 ≤ H) (hα : 0 < α) (hαβ : α ≤ β)
    (hαJ : α ≤ (1:ℝ)/J) (hβ : β < 1/12) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ ζ : Fin (J-1) → ℂ, (∀ i, ‖ζ i‖ ≤ 1) →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ k ∈ auxiliaryLogBins H α β N, ∀ t : ℝ, T ≤ |t| → |t| ≤ N →
      ‖mrtCofactorPolynomial (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β))
        (finiteWeightedCoefficient
          (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E w)
        N (mrtPrimeLogLower H k) t‖ ≤ ε := by
  have hc : 0 < α/4 := by positivity
  have hc1 : α/4 ≤ 1 := by linarith
  have hroot : 0 < (1:ℝ)/J := by positivity
  obtain ⟨T,K,hT,_hK,hbound⟩ := bin_cofactor_away_zero hJ hc hc1 E hE hε
  refine ⟨T,hT,?_⟩
  have hdiv : Tendsto (fun N : ℕ => (N:ℝ)/A) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hA
  have hcut := (eventually_scaled_power_lt (show α/4<α by linarith)
    (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1)).filter_mono tendsto_natCast_atTop_atTop
  have hscale := (eventually_scaled_power_lt (show α/4<(1:ℝ)/J by linarith)
    (by norm_num : (0:ℝ)<2) hA).filter_mono tendsto_natCast_atTop_atTop
  have hfinite : ∀ᶠ N : ℕ in atTop, ∀ p ∈ E,
      (p:ℝ) ≤ (N:ℝ)^α ∧ (p:ℝ) ≤ ((N:ℝ)/A)^((1:ℝ)/J) := by
    apply (eventually_all_finset E).mpr
    intro p _
    exact (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (p:ℝ))).and
      (((tendsto_rpow_atTop hroot).comp hdiv).eventually (eventually_ge_atTop (p:ℝ)))
  filter_upwards [hcut,hscale,hfinite,auxiliary_cofactor_floor_scales,
    auxiliary_range_scales 1 hα (show β<1 by linarith),
    hdiv.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (K:ℝ)),eventually_ge_atTop (1:ℕ)] with
    N hcut hscale hfinite hfloor hrange hdiv1 hKroot hN
  intro x hx ζ hζ w hw k hk t htlo hthi
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<1) hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hx1 : 1 ≤ x := hdiv1.trans hx
  have hends := auxiliary_log_bins_endpoints (show 1≤H by linarith)
    (show 0≤β by linarith) hn1 hk
  have ha := (hrange _ hends.1 hends.2).2.1
  have haQuarter : mrtPrimeLogLower H k ≤ (N:ℝ)^(1/4:ℝ) := hends.2.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  obtain ⟨hm,hnorm,hnupper⟩ := hfloor _ ha haQuarter
  have hmK : K ≤ ⌊(N:ℝ)/mrtPrimeLogLower H k⌋₊ := by exact_mod_cast hKroot.trans hm
  have hcupper : (⌊(2*N:ℝ)/mrtPrimeLogLower H k⌋₊:ℝ)^(α/4) ≤ (2*(N:ℝ))^(α/4) :=
    Real.rpow_le_rpow (by positivity) hnupper hc.le
  have hrootx : ((N:ℝ)/A)^((1:ℝ)/J) ≤ x^((1:ℝ)/J) :=
    Real.rpow_le_rpow (by positivity) hx hroot.le
  apply hbound N (mrtPrimeLogLower H k) x ha hx1 hmK
    (hcupper.trans ((show (2*(N:ℝ))^(α/4)<((N:ℝ)/A)^((1:ℝ)/J) from hscale).le.trans hrootx))
    (fun p hp => (hfinite p hp).2.trans hrootx) ζ hζ _ ?_ ?_ w hw t htlo (hthi.trans hnorm)
  · intro p hp
    have hb := mrtPrimeBand_bounds (Real.rpow_nonneg hn.le α) (Real.rpow_nonneg hn.le β) hp
    refine ⟨mrtPrimeBand_prime hp,?_,?_⟩
    · exact lt_of_le_of_lt hcupper ((show (2*(N:ℝ))^(α/4)<(N:ℝ)^α by simpa using hcut).trans hb.1)
    · exact hb.2.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : β≤1/2)).trans hm)
  · apply disjoint_left.mpr
    intro p hpE hpP
    have hb := mrtPrimeBand_bounds (Real.rpow_nonneg hn.le α) (Real.rpow_nonneg hn.le β) hpP
    exact (not_lt_of_ge (hfinite p hpE).1) hb.1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TruncatedUpperVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem cutLagWeight_upper_variation (H U T : ℕ) (w : ℕ → ℝ) {A L : ℝ}
    (hT : 0 < T) (hU : 0 < U) (hUT : U ≤ T) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : ∀ j, H < j → j < U → |w j| ≤ A/(T : ℝ))
    (hd : ∀ j, H < j → j+1 < U → |w j-w (j+1)| ≤ L/(T : ℝ)^2) :
    finiteCoefficientVariation (cutLagWeight H U w) T ≤ (2*A+L)/T := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hstep (j : ℕ) :
      |cutLagWeight H U w j-cutLagWeight H U w (j+1)| ≤
        L/(T : ℝ)^2+(if j=H then A/(T : ℝ) else 0)+
          (if j+1=U then A/(T : ℝ) else 0) := by
    have hleft : 0 ≤ (if j=H then A/(T : ℝ) else 0) := by positivity
    have hright : 0 ≤ (if j+1=U then A/(T : ℝ) else 0) := by positivity
    have hder : 0 ≤ L/(T : ℝ)^2 := by positivity
    unfold cutLagWeight
    by_cases hj : H < j ∧ j < U <;> by_cases hj' : H < j+1 ∧ j+1 < U
    · rw [ite_eq_left hj,ite_eq_left hj']
      exact (hd j hj.1 hj'.2).trans (by linarith)
    · rw [ite_eq_left hj,ite_eq_right hj',sub_zero]
      have he : j+1=U := by omega
      rw [ite_eq_left he]
      exact (hw j hj.1 hj.2).trans (by linarith)
    · rw [ite_eq_right hj,ite_eq_left hj',zero_sub,abs_neg]
      have he : j=H := by omega
      rw [ite_eq_left he]
      exact (hw (j+1) hj'.1 hj'.2).trans (by linarith)
    · rw [ite_eq_right hj,ite_eq_right hj',sub_self,abs_zero]
      positivity
  have hsumH : (∑ j ∈ range T, if j=H then A/(T : ℝ) else 0) ≤ A/T := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have hsumT : (∑ j ∈ range T, if j+1=U then A/(T : ℝ) else 0) ≤ A/T := by
    have he (j : ℕ) : j+1=U ↔ j=U-1 := by omega
    simp only [he,sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have hsum := (sum_le_sum (fun j (_ : j ∈ range T) => hstep j)).trans
    (show (∑ j ∈ range T, (L/(T : ℝ)^2+(if j=H then A/(T : ℝ) else 0)+
      (if j+1=U then A/(T : ℝ) else 0))) ≤ (T : ℝ)*(L/(T : ℝ)^2)+A/T+A/T by
        rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
        exact add_le_add (add_le_add le_rfl hsumH) hsumT)
  have h0 : cutLagWeight H U w 0 = 0 := by simp [cutLagWeight]
  have hTT : cutLagWeight H U w T = 0 := by simp [cutLagWeight,not_lt_of_ge hUT]
  rw [finiteCoefficientVariation,h0,hTT,abs_zero,zero_add,zero_add]
  apply hsum.trans_eq
  field_simp
  ring

end JointDickman

end OAI

end
