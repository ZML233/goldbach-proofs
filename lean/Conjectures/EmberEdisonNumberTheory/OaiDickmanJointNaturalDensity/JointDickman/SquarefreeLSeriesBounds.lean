import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronLeftDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LatentRowSquareMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeWindowError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeProductLocalLaw
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateSquareMoment
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramProductError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DampedPrimeMass.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset

lemma dampedPrimeMass_le_log_zeta {σ : ℝ} (hσ : 1 < σ) :
    (∑' p : Nat.Primes, (p.val:ℝ)^(-σ)) ≤
      Real.log ‖riemannZeta (σ:ℂ)‖+primeEulerRemainderConstant := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hs : 1 < (σ:ℂ).re := hσ
  have hlin : (primeCharacterLinearSum χ (σ:ℂ)).re =
      ∑' p : Nat.Primes, (p.val:ℝ)^(-σ) := by
    rw [primeCharacterLinearSum,Complex.re_tsum (primeCharacterLinearSum_summable χ hs)]
    apply tsum_congr
    intro p
    have hp := characterPrimePower_eq_phase χ σ 0 p
    have hpone : (p.val:ZMod 1) = 1 := Subsingleton.elim _ _
    simpa [characterPrimePhase,χ,hpone] using congrArg Complex.re hp
  have h := (abs_le.mp (primeCharacterLinearSum_re_error χ hs)).2
  rw [hlin] at h
  simpa using (show (∑' p : Nat.Primes, (p.val:ℝ)^(-σ)) ≤
    Real.log ‖χ.LFunction (σ:ℂ)‖+primeEulerRemainderConstant by linarith)

lemma dampedPrimeMass_log_bound : ∃ C : ℝ, ∀ X : ℝ, Real.exp 1 ≤ X →
    (∑' p : Nat.Primes, (p.val:ℝ)^(-(1+1/Real.log X))) ≤
      Real.log (Real.log X)+C := by
  obtain ⟨K,hK,hbound⟩ := zetaPole_compact_bound
  refine ⟨Real.log K+primeEulerRemainderConstant,?_⟩
  intro X hX
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hlog1 : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog : 0 < Real.log X := by linarith
  let σ : ℝ := 1+1/Real.log X
  have hσ : 1 < σ := by dsimp [σ]; linarith [one_div_pos.mpr hlog]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have := (div_le_one hlog).mpr hlog1
    linarith
  have hsne : (σ:ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.one_re] at this
    linarith
  have hζ := hbound (σ:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<σ)]; linarith) hsne
  have hnorm : ‖(σ:ℂ)-1‖ = 1/Real.log X := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by dsimp [σ]; positivity : 0<σ-1)]
    dsimp [σ]
    ring
  rw [hnorm] at hζ
  have hζ' : ‖riemannZeta (σ:ℂ)‖ ≤ K*Real.log X := by
    convert hζ using 1; field_simp
  have hz0 : 0 < ‖riemannZeta (σ:ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ)
  have hlogbound := Real.log_le_log hz0 hζ'
  rw [Real.log_mul hK.ne' hlog.ne'] at hlogbound
  have h := dampedPrimeMass_le_log_zeta hσ
  dsimp [σ] at h hlogbound
  linarith

lemma primeCutoff_mass_lower : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    Real.log (Real.log X)-C ≤ ∑ p ∈ primeCutoff X, (p.val:ℝ)⁻¹ := by
  obtain ⟨C,hC⟩ := Erdos970.Mertens.sum_prime_div_eq_log_log
  refine ⟨C,?_⟩
  intro X hX
  have h := (abs_le.mp (hC X hX)).1
  rw [primeCutoff_sum (fun p : ℕ => (p:ℝ)⁻¹),prime_filter_Icc_eq_Ioc]
  simp only [one_div] at h
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughCountPrefix.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology ComplexConjugate

lemma halaszPowerPhase_eq_conj_twist (t : ℝ) (n : ℕ) :
    halaszPowerPhase t n = conj (mrtArchimedeanTwist t n) := by
  simp only [halaszPowerPhase,mrtArchimedeanTwist,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]


theorem rough_count_prefix_away_zero {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 0 < T ∧
    ∀ᶠ N : ℕ in atTop, ∀ (f : ArithmeticFunction ℂ) (P : Finset ℕ),
      f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ N) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (f n*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  obtain ⟨C,hC,hnear⟩ := near_zero_count_prefix
  obtain ⟨D,hD,hzero⟩ := prime_agreement_zero_distance_bounded hc hc1 ∅
  let M : ℝ := -Real.log c+1
  let T : ℝ := max 1 (4/ε)
  have hT : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)
  refine ⟨T,hT,?_⟩
  have hn : Tendsto (fun N : ℕ => (Real.log N)^(-(1:ℝ)/16)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/16)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,neg_div] using hh
  have herror : ∀ᶠ N : ℕ in atTop, C*(Real.log N)^(-(1:ℝ)/16) ≤ ε/2 :=
    (hn.const_mul C).eventually (eventually_le_nhds (by simpa using (show 0<ε/2 by positivity)))
  have hloglog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hnear,middle_frequency_count_prefix hc hc1 hε,herror,
    tendsto_natCast_atTop_atTop.eventually hzero,
    tendsto_natCast_atTop_atTop.eventually (rough_prime_mass_bounded hc hc1),
    hloglog.eventually (eventually_ge_atTop (8*(D+M))),eventually_ge_atTop 1]
    with N hnearN hmiddleN herrorN hzeroN hmassN hlogN hN1
  intro f P hf hfb hsmall hP t htlo hthi
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hFm : Multiplicative (f : ℕ → ℂ) := fun x y _ _ hxy => hf.2 hxy
  have hFb : OneBounded (f : ℕ → ℂ) := fun n _ => hfb n
  by_cases ht : |t| ≤ (Real.log N)^((1:ℝ)/16)
  · have hpow : (N:ℝ)^c ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1 : (1:ℝ)≤N) hc1
    have hdist : squaredDistance f (mrtArchimedeanTwist 0) N ≤ D := by
      rw [halasz_distance_eq]
      apply hzeroN f hfb
      intro p hp _ hpc
      simpa only [pow_one] using hsmall p 1 hp hpc (by rw [pow_one]; exact_mod_cast hpc.trans hpow)
    have hmass : (∑ p ∈ P, 1/(p:ℝ)) ≤ M := hmassN P hP
    change 8*(D+M) ≤ Real.log (Real.log (N:ℝ)) at hlogN
    have hd : squaredDistance f (mrtArchimedeanTwist 0) N +
        (∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log (Real.log N)/8 := by linarith
    have hh := hnearN f hf.1 hFm hFb ∅ P (by simp) (fun p hp => (hP p hp).1)
      (by simp) hd t ht
    have he : mrtMissingCoefficient f ∅ = (f : ℕ → ℂ) := by
      funext n
      simp [mrtMissingCoefficient,mrtPrimeMask,mrtPrimeAvoids]
    rw [he] at hh
    simp_rw [← halaszPowerPhase_eq_conj_twist] at hh
    apply (div_le_iff₀ hNp).mpr
    apply hh.trans
    have hmain : 2/(1+|t|) ≤ ε/2 := by
      apply (div_le_iff₀ (by positivity : 0<1+|t|)).mpr
      have hlow : 4/ε ≤ |t| := (le_max_right _ _).trans htlo
      have hm := (div_le_iff₀ hε).mp hlow
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) hNp.le
  · exact hmiddleN f P hf.1 hFm hFb hsmall (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
      t (le_of_not_ge ht) hthi

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughCountTruncation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

lemma finitePrimeDivisorCount_truncate (P : Finset ℕ) (N n : ℕ)
    (hn : 0 < n) (hnN : n ≤ N) :
    finitePrimeDivisorCount (P.filter (fun p => p ≤ N)) n =
      finitePrimeDivisorCount P n := by
  unfold finitePrimeDivisorCount
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hd : p ∣ n
  · simp [hd,Nat.le_of_dvd hn hd |>.trans hnN]
  · simp [hd]

theorem rough_count_prefix_unrestricted {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 0 < T ∧
    ∀ᶠ N : ℕ in atTop, ∀ (f : ArithmeticFunction ℂ) (P : Finset ℕ),
      f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ)) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (f n*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  obtain ⟨T,hT,hprefix⟩ := rough_count_prefix_away_zero hc hc1 hε
  refine ⟨T,hT,?_⟩
  filter_upwards [hprefix] with N hN
  intro f P hf hfb hlocal hP t htlo hthi
  have hh := hN f (P.filter (fun p => p ≤ N)) hf hfb hlocal
    (fun p hp => ⟨(hP p (mem_filter.mp hp).1).1,
      (hP p (mem_filter.mp hp).1).2,by exact_mod_cast (mem_filter.mp hp).2⟩) t htlo hthi
  convert hh using 1
  congr 2
  apply sum_congr rfl
  intro n hn
  rw [finitePrimeDivisorCount_truncate P N n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/FixedDivisorLogScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

lemma fixed_divisor_logarithmic_window {d : ℕ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N/d ∧
      3*(Real.log (N:ℝ))^8 ≤ 4*(Real.log (N/d:ℕ))^8 := by
  have hdiv := Nat.tendsto_div_const_atTop hd.ne'
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hdiv)
  filter_upwards [hdiv.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (31*Real.log (2*d:ℝ)))] with N hk hlogk
  refine ⟨hk,?_⟩
  change 31*Real.log (2*d:ℝ) ≤ Real.log (N/d:ℕ) at hlogk
  have hN1 : 1 ≤ N := hk.trans (Nat.div_le_self N d)
  have hkr : 0 < (N/d:ℕ) := by omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hbound : (N:ℝ) ≤ (2*d:ℝ)*(N/d:ℕ) := by
    have he := Nat.div_add_mod N d
    have hm := Nat.mod_lt N hd
    have hs : N ≤ 2*d*(N/d) := by nlinarith
    exact_mod_cast hs
  have hlogN : Real.log (N:ℝ) ≤ (32/31:ℝ)*Real.log (N/d:ℕ) := by
    have hh := Real.log_le_log hNr hbound
    rw [Real.log_mul (by positivity : (2*d:ℝ)≠0) (by exact_mod_cast hkr.ne')] at hh
    linarith
  have hnlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hklog : 0 ≤ Real.log (N/d:ℕ) := Real.log_nonneg (by exact_mod_cast hk)
  have hp := pow_le_pow_left₀ hnlog hlogN 8
  rw [mul_pow] at hp
  have hnum : 3*(32/31:ℝ)^8 ≤ 4 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hnum (pow_nonneg hklog 8)
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeFeatureShortError.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

noncomputable def primeSiteWeight (Q : Finset ℕ) (F : (Q → Bool) → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else F (fun p => decide (p.val ∣ n)),by simp⟩

@[simp] theorem primeSiteWeight_apply (Q : Finset ℕ) (F : (Q → Bool) → ℝ)
    {n : ℕ} (hn : n ≠ 0) : primeSiteWeight Q F n = F (fun p => decide (p.val ∣ n)) := by
  simp [primeSiteWeight,hn]

theorem primeSiteWeight_laplace (Q : Finset ℕ) (B : ℝ) (V : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    primeSiteWeight Q (fun x => ∑ v ∈ V, a v*primeLaplaceFeature Q B v x) n =
      ∑ v ∈ V, a v*finitePrimeWeight Q (fun p => (1+(p : ℝ)^(-(v : ℝ)/B))/2) n := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [primeSiteWeight_apply Q _ hn]
    apply sum_congr rfl
    intro v _
    rw [primeLaplaceFeature_at_integer Q B v hn]

theorem unit_prime_feature_error
    {ι : Type*} [Fintype ι] (ζ : ι → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F G : (Q → Bool) → ℝ) {H A : ℝ} (hH : 1 ≤ H) (hA : 0 < A)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    {q : ℕ} [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (E : ι → Finset ℕ) (r : (ZMod q)ˣ),
      (1/(A*scale n))*(∫ z in (A*scale n)..2*(A*scale n),
        ‖unitProgressionBinAverage E ζ μ (primeSiteWeight Q F) r H z-
          unitProgressionBinAverage E ζ μ (primeSiteWeight Q G) r H z‖^2) <
      24*(∑ x, fullPrimeMass Q x*(F x-G x)^2)+ε := by
  have hh := prime_site_window_energy_bound Q hQ (fun x => 4*(F x-G x)^2)
    hH hA scale hscale hε
  filter_upwards [hh] with n hn
  intro E r
  let f : ArithmeticFunction ℂ := ⟨fun k => if (k : ZMod q) = r then
    (binLabel E ζ k-μ)*((primeSiteWeight Q F k : ℂ)-(primeSiteWeight Q G k : ℂ)) else 0,
    by split_ifs <;> simp⟩
  have hf k : ‖f k‖^2 ≤ 4*(F (fun p => decide (p.val ∣ k))-G (fun p => decide (p.val ∣ k)))^2 := by
    by_cases hk : k = 0
    · subst k
      rw [ArithmeticFunction.map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    by_cases hr : (k : ZMod q) = r
    · simp only [f,ArithmeticFunction.coe_mk,hr,ite_true,primeSiteWeight_apply Q _ hk,
        ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      have hc := pow_le_pow_left₀ (norm_nonneg _) (norm_centered_binLabel_le_two E ζ hζ μ hμ k) 2
      exact mul_le_mul_of_nonneg_right (by norm_num at hc ⊢; exact hc) (sq_nonneg _)
    · have hz : f k = 0 := by simp [f,hr]
      rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hshort z : complexShortAverage f H z =
      unitProgressionBinAverage E ζ μ (primeSiteWeight Q F) r H z-
        unitProgressionBinAverage E ζ μ (primeSiteWeight Q G) r H z := by
    unfold complexShortAverage unitProgressionBinAverage
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [f,ArithmeticFunction.coe_mk]
    split_ifs <;> ring
  have he := hn f hf
  simp only [hshort] at he
  have hid : (∑ x, fullPrimeMass Q x*(4*(F x-G x)^2)) =
      4*∑ x, fullPrimeMass Q x*(F x-G x)^2 := by rw [mul_sum]; congr 1; ext x; ring
  rw [hid] at he
  convert he using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeFeatureInvariance.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical

theorem primeSiteWeight_mul_fixed (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F : (Q → Bool) → ℝ) {d : ℕ} (hd : d ≠ 0)
    (hno : ∀ p ∈ Q, ¬p ∣ d) (k : ℕ) :
    primeSiteWeight Q F (d*k) = primeSiteWeight Q F k := by
  by_cases hk : k = 0
  · simp [hk]
  rw [primeSiteWeight_apply Q F (mul_ne_zero hd hk),primeSiteWeight_apply Q F hk]
  congr 1
  funext p
  simp only [(hQ p p.property).dvd_mul,hno p p.property,false_or]

theorem auxiliaryPrimes_eventually_no_factor {d : ℕ} (hd : d ≠ 0) :
    ∀ᶠ B in atTop, ∀ p ∈ auxiliaryPrimes B, ¬p ∣ d := by
  filter_upwards [auxiliaryCutoff_tendsto.eventually_ge_atTop d] with B hB
  intro p hp hpd
  have hlarge : (auxiliaryCutoff B : ℝ) < p := (mem_filter.mp hp).2
  have hle : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd
  have hh : (p : ℝ) ≤ auxiliaryCutoff B := by exact_mod_cast hle.trans hB
  exact (not_lt_of_ge hh) hlarge

theorem auxiliaryPrimeFeature_eventually_mul_fixed {d : ℕ} (hd : d ≠ 0)
    (F : ∀ B, (auxiliaryPrimes B → Bool) → ℝ) :
    ∀ᶠ B in atTop, ∀ k, primeSiteWeight (auxiliaryPrimes B) (F B) (d*k) =
      primeSiteWeight (auxiliaryPrimes B) (F B) k := by
  filter_upwards [auxiliaryPrimes_eventually_no_factor hd] with B hB
  exact primeSiteWeight_mul_fixed _ (auxiliaryPrimes_prime B) _ hd hB

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/ResidueDivisorRepresentation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem residue_fixed_divisor_representation {q : ℕ} [NeZero q] (r : ZMod q) :
    ∃ d e a : ℕ, 0 < d ∧ 0 < e ∧ q = d*e ∧
      r = ((d*a : ℕ) : ZMod q) ∧ a.Coprime e := by
  let d := r.val.gcd q
  let e := q/d
  let a := r.val/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right r.val (NeZero.pos q)
  have he : 0 < e := Nat.div_gcd_pos_of_pos_right r.val (NeZero.pos q)
  have hq : d*e = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right r.val q)
  have ha : d*a = r.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left r.val q)
  refine ⟨d,e,a,hd,he,hq.symm,?_,?_⟩
  · rw [ha]
    exact (ZMod.natCast_zmod_val r).symm
  · exact Nat.gcd_div_gcd_div_gcd_of_pos_right (NeZero.pos q)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SubsetPrimeModel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def subsetPrimeModel (B : ℕ)
    (K : (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ)
    (S R : Finset ℕ) : ℝ :=
  K (fun p => decide (p.val ∈ S)) (fun p => decide (p.val ∈ R))

theorem subsetKernelBilinear_primeModel (B : ℕ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (K : (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ) :
    subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h) (subsetPrimeModel B K) =
      ∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
        g x*h y*K x y := by
  rw [← (subsetHitEquiv (auxiliaryPrimes B)).sum_comp]
  simp_rw [← (subsetHitEquiv (auxiliaryPrimes B)).sum_comp
    (fun y => fullPrimeMass (auxiliaryPrimes B) _*fullPrimeMass (auxiliaryPrimes B) y*
      g _*h y*K _ y)]
  simp_rw [fullPrimeMass_subset]
  let F (S R : Finset ℕ) :=
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
    subsetSiteTest (auxiliaryPrimes B) g S*subsetSiteTest (auxiliaryPrimes B) h R*
    subsetPrimeModel B K S R
  change (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset, F S R) =
    ∑ S : (auxiliaryPrimes B).powerset, ∑ R : (auxiliaryPrimes B).powerset, F S.val R.val
  symm
  exact (sum_coe_sort (auxiliaryPrimes B).powerset
    (fun S => ∑ R : (auxiliaryPrimes B).powerset, F S R.val)).trans
    (sum_congr rfl (fun S _ => sum_coe_sort (auxiliaryPrimes B).powerset (F S)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeLSeriesBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem squarefreeLSeries_norm {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) s‖ =
      ‖squarefreeAnalyticFactor z s‖*‖riemannZeta s‖^z := by
  rw [squarefreeDirichletSeries_factorization hz hz1 hs,norm_mul,
    norm_exp_real_mul_of_exp_eq z (primeZetaLog_exp hs)]

theorem squarefreeLSeries_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 3 < |s.im| →
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) s‖ ≤ C*|s.im|^(1/2:ℝ) := by
  obtain ⟨G,hG,hGb⟩ := squarefreeAnalyticFactor_uniform_bound hz hz1 (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨A,C,hA,hC,hCb⟩ := zeta_fractional_power_high_bound
  refine ⟨G*C,mul_pos hG hC,?_⟩
  intro s hs hs2 ht
  have hlog : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have hlow : 1-A/Real.log |s.im| ≤ s.re := by
    have hp := div_pos hA.1 hlog
    linarith
  have hζ := hCb z s.re s.im hz hz1 ht ⟨hlow,hs2⟩
  rw [Complex.re_add_im] at hζ
  rw [squarefreeLSeries_norm hz hz1 hs]
  calc
    _ ≤ G*(C*|s.im|^(1/2:ℝ)) := mul_le_mul (hGb s hs.le) hζ
      (Real.rpow_nonneg (norm_nonneg _) _) hG.le
    _ = _ := by ring

end JointDickman

end OAI

end
