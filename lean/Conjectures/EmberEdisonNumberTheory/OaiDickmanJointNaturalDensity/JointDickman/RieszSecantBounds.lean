import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeHankelExpansion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszHingeBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinRealScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Finset TwoPointCorrelations
open scoped Topology

lemma floor_rpow_eventually_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, x^a ≤ (⌊x^b⌋₊:ℝ) := by
  have hg := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1:ℝ),hg] with x hx hg
  have hx0 : 0 < x := by linarith
  have ha1 : 1 ≤ x^a := Real.one_le_rpow hx ha.le
  have he : x^b = x^a*x^(b-a) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hf := Nat.lt_floor_add_one (x^b)
  have hh : 2*x^a ≤ x^b := by rw [he]; nlinarith
  nlinarith

lemma mellin_real_scale_eventually : ∀ᶠ x : ℝ in atTop,
    let q := ⌊x^((1:ℝ)/10)⌋₊
    2 ≤ q ∧ (q:ℝ)^10 ≤ x ∧ x ≤ (q:ℝ)^11 ∧ x^((1:ℝ)/20) ≤ (q:ℝ) := by
  have h11 := floor_rpow_eventually_lower (a := (1:ℝ)/11) (b := 1/10)
    (by norm_num) (by norm_num)
  have h20 := floor_rpow_eventually_lower (a := (1:ℝ)/20) (b := 1/10)
    (by norm_num) (by norm_num)
  have hg := (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1:ℝ),h11,h20,hg] with x hx h11 h20 hg
  dsimp only
  have hx0 : 0 < x := by linarith
  refine ⟨hg,?_,?_,h20⟩
  · have hf := Nat.floor_le (Real.rpow_nonneg hx0.le ((1:ℝ)/10))
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg ⌊x^((1:ℝ)/10)⌋₊) hf 10
    have he : (x^((1:ℝ)/10))^10=x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rwa [he] at hh
  · have hh := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le ((1:ℝ)/11)) h11 11
    have he : (x^((1:ℝ)/11))^11=x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rwa [he] at hh


theorem sparse_prime_reciprocal_real (B : ℝ) (hB : 1 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ᶠ N : ℝ in atTop, ∀ (Q : Finset ℕ) (S : Finset ℝ),
      (∀ p ∈ Q, p.Prime ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ N^B) →
      (S.card:ℝ) ≤ N^γ →
      ∀ f : ℕ → ℂ, OneBounded f →
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun n => -Real.log (n:ℝ)) t‖^2) ≤ C/(Real.log N)^2 := by
  obtain ⟨C,κ,hC,hκ,hbound⟩ := sparse_prime_reciprocal_sampling (20*B) (by linarith)
  refine ⟨C,κ/20,hC,by positivity,?_⟩
  have hscale : Tendsto (fun x : ℝ => ⌊x^((1:ℝ)/10)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num))
  filter_upwards [mellin_real_scale_eventually,hscale.eventually hbound,
    eventually_ge_atTop (1:ℝ)] with N hscale hbound hN
  let q := ⌊N^((1:ℝ)/10)⌋₊
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hN0 : 0 < N := by linarith
  intro Q S hQ hsep hdiam hcard f hf
  apply hbound N Q S hscale.2.1 hscale.2.2.1 hQ hsep _ _ f hf
  · intro x hx y hy
    apply (hdiam x hx y hy).trans
    calc
      N^B = (N^((1:ℝ)/20))^(20*B) := by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring
      _ ≤ (q:ℝ)^(20*B) := Real.rpow_le_rpow (by positivity) hscale.2.2.2 (by linarith)
  · apply hcard.trans
    calc
      N^(κ/20) = (N^((1:ℝ)/20))^κ := by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring
      _ ≤ (q:ℝ)^κ := Real.rpow_le_rpow (by positivity) hscale.2.2.2 hκ.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CanonicalMellinEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations

lemma canonical_initialCost_nonneg (P Q η : ℝ) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ (canonicalMellinBands P Q η).initialCost N T := by
  unfold MellinPrimeBands.initialCost canonicalMellinBands mrtPrimeLogLower
  positivity

theorem canonical_small_cost_sum_le {P Q η : ℝ} (J N : ℕ) (hJ : 0 < J) {T : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/12) (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < (N : ℝ)) (hT : 0 ≤ T) :
    (∑ j ∈ range J, if j = 0 then (canonicalMellinBands P Q η).initialCost N T
      else (canonicalMellinBands P Q η).laterCost j N T) ≤
      1024 * Real.exp 2 * (T*Q/N+1) * (mrtBaseResolution P Q η)⁻¹ +
        2*(T/N+1)/P := by
  let D := canonicalMellinBands P Q η
  let C : ℝ := (T/N+1)*P⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (j : ℕ) : (if j = 0 then D.initialCost N T else D.laterCost j N T) ≤
      (if j = 0 then D.initialCost N T else 0) + C * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      exact le_add_of_nonneg_right (mul_nonneg hC (by positivity))
    · simp only [hj, ite_false, zero_add]
      have hh := canonical_laterCost_le (j-1) N hη (by linarith) hP0 hP hQ
        (Real.log_le_log hP0 hPQ) hbudget hH hT
      have hn : j-1+1 = j := by omega
      have he : ((j-1 : ℕ) : ℝ)+2 = (j+1 : ℕ) := by
        have hh : j-1+2 = j+1 := by omega
        exact_mod_cast hh
      simpa only [hn, he, C, D] using hh
  have hP1 : 1 ≤ P := by
    have hh := Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hmain := canonical_initialCost_le N hη.le hη' hP1 (hP0.trans_le hPQ)
    hQ hH hN hT
  calc
    _ ≤ ∑ j ∈ range J, ((if j = 0 then D.initialCost N T else 0) +
        C * (((j+1 : ℕ) : ℝ)^2)⁻¹) := sum_le_sum (fun j _ => hterm j)
    _ = D.initialCost N T + C * ∑ j ∈ range J, (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_ite_eq', mem_range, hJ, ite_true]
    _ ≤ D.initialCost N T + C * 2 :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (sum_range_succ_inv_sq_le J) hC)
    _ ≤ _ := by
      change D.initialCost N T ≤ _ at hmain
      dsimp only [C]
      linarith [show (T/N+1)*P⁻¹*2 = 2*(T/N+1)/P by ring]


theorem canonical_mellin_energy_bound {P Q η : ℝ} {J N : ℕ} (hJ : 0 < J)
    (hPbig : 2*Real.exp 1 ≤ P) (hP : 2 ≤ Real.log P) (hPQ : P ≤ Q)
    (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < N)
    (hupper : ∀ j ∈ range J, 2*mrtBandUpper Q (j+1) ≤ N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes f) t‖^2) ≤
    (∫ t in S ∩ mrtNoSmallBand (canonicalMellinBands P Q η).bins
        ((canonicalMellinBands P Q η).polynomial f) (canonicalMellinBands P Q η).threshold J,
      ‖angularMellinPolynomial (Ioc N (2*N))
        (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes f) t‖^2) +
    2816*Real.exp 1*(T/N+1)*(8/P+4/(mrtBaseResolution P Q η)) +
    1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ + 2*(T/N+1)/P := by
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPbig
  have hQ : 1 ≤ Real.log Q :=
    (show 1 ≤ Real.log P by linarith).trans (Real.log_le_log hP0 hPQ)
  have hd := canonicalMellinBands_valid hPbig hPQ (by linarith) hH hupper
  have hh := (canonicalMellinBands P Q η).partition_energy_le hd hN f hf hb hT hSm hS
  rw [sum_add_distrib] at hh
  have he := canonical_extraction_sum_le (η := η) J N hP0 hP hQ hPQ hH hT.le
  have hc := canonical_small_cost_sum_le J N hJ hη hη' hP0 hP hQ hPQ hbudget hH
    (by exact_mod_cast hN) hT.le
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinApplicationScales.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology

noncomputable def mellinFirstPrime (H : ℝ) : ℝ := (Real.log H)^(300000 : ℝ)
noncomputable def mellinLastPrime (H : ℝ) : ℝ := H^(1/2 : ℝ)
noncomputable def mellinResolution (H : ℝ) : ℝ :=
  mrtBaseResolution (mellinFirstPrime H) (mellinLastPrime H) (1/12)

lemma mellinFirstPrime_tendsto : Tendsto mellinFirstPrime atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 300000)).comp Real.tendsto_log_atTop

lemma mellinLastPrime_tendsto : Tendsto mellinLastPrime atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)

lemma mellinFirstPrime_div_last_tendsto :
    Tendsto (fun H => mellinFirstPrime H / mellinLastPrime H) atTop (𝓝 0) :=
  log_power_div_power_tendsto_zero 300000 (by norm_num)

lemma mellinLastPrime_div_length_tendsto :
    Tendsto (fun H => mellinLastPrime H / H) atTop (𝓝 0) := by
  have hh := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  dsimp [mellinLastPrime]
  have he : H^(1/2 : ℝ)/H = H^(-1/2 : ℝ) := by
    calc
      _ = H^(1/2 : ℝ)/H^(1 : ℝ) := by rw [Real.rpow_one]
      _ = H^((1/2 : ℝ)-1) := (Real.rpow_sub hH _ _).symm
      _ = _ := by norm_num
  simpa only [neg_div] using he.symm

lemma mellinResolution_eventually :
    ∀ᶠ H : ℝ in atTop, mellinResolution H =
      Real.exp ((74999/3 : ℝ)*Real.log (Real.log H) - (1/3 : ℝ)*Real.log (1/2 : ℝ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with H hH hH0
  unfold mellinResolution mrtBaseResolution mellinFirstPrime mellinLastPrime
  rw [Real.log_rpow hH, Real.log_rpow hH0,
    Real.log_mul (by norm_num : (1/2 : ℝ) ≠ 0) hH.ne']
  congr 1
  ring

lemma mellinResolution_tendsto : Tendsto mellinResolution atTop atTop := by
  have hm := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (by norm_num : (0 : ℝ) < 74999/3)
  have hl : Tendsto (fun H : ℝ => (74999/3 : ℝ)*Real.log (Real.log H) -
      (1/3 : ℝ)*Real.log (1/2 : ℝ)) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (-((1/3 : ℝ)*Real.log (1/2 : ℝ))) hm
  have hh := Real.tendsto_exp_atTop.comp hl
  exact hh.congr' (mellinResolution_eventually.mono fun _ h => h.symm)


theorem eventually_mellin_application_scales :
    ∀ᶠ H : ℝ in atTop,
      2*Real.exp 1 ≤ mellinFirstPrime H ∧
      mellinFirstPrime H ≤ mellinLastPrime H ∧
      2 ≤ Real.log (mellinFirstPrime H) ∧ 1 ≤ Real.log (mellinLastPrime H) ∧
      8192*(Real.log (Real.log (mellinLastPrime H))+1) ≤
        (1/12 : ℝ)*Real.log (mellinFirstPrime H) ∧
      2 ≤ mellinResolution H := by
  have hPlog := Real.tendsto_log_atTop.comp mellinFirstPrime_tendsto
  have hQlog := Real.tendsto_log_atTop.comp mellinLastPrime_tendsto
  filter_upwards [mellinFirstPrime_tendsto.eventually (eventually_ge_atTop (2*Real.exp 1)),
    mellinFirstPrime_div_last_tendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hPlog.eventually (eventually_ge_atTop 2), hQlog.eventually (eventually_ge_atTop 1),
    mellinResolution_tendsto.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1 : ℝ)] with H hP hPQ hLP hLQ hR hLL hH
  have hH0 : 0 < H := by linarith
  have hlogH : 0 < Real.log H := Real.log_pos hH
  refine ⟨hP, (div_le_one (Real.rpow_pos_of_pos hH0 _)).mp hPQ, hLP, hLQ, ?_, hR⟩
  rw [mellinFirstPrime, mellinLastPrime, Real.log_rpow hlogH, Real.log_rpow hH0,
    Real.log_mul (by norm_num : (1/2 : ℝ) ≠ 0) hlogH.ne']
  simp only [Function.comp_apply] at hLL
  have hhalf : Real.log (1/2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  nlinarith

theorem mellin_typical_cost_tendsto_zero :
    Tendsto (fun H => Real.log (mellinFirstPrime H) / Real.log (mellinLastPrime H))
      atTop (𝓝 0) := by
  have hh := (log_power_div_power_tendsto_zero 1 (by norm_num : (0 : ℝ) < 1)).comp
    Real.tendsto_log_atTop
  simp only [Real.rpow_one] at hh
  have hs := hh.const_mul 600000
  simp only [mul_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
  have hH0 : 0 < H := by linarith
  have hlog : 0 < Real.log H := Real.log_pos hH
  rw [mellinFirstPrime, mellinLastPrime, Real.log_rpow hlog, Real.log_rpow hH0]
  dsimp only [Function.comp_apply]
  ring

noncomputable def mellinWindowCost (H : ℝ) : ℝ :=
  2816*Real.exp 1*(H⁻¹+1)*(8/(mellinFirstPrime H)+4/(mellinResolution H)) +
  1024*Real.exp 2*(mellinLastPrime H/H+1)/(mellinResolution H) +
  2*(H⁻¹+1)/(mellinFirstPrime H)

theorem mellinWindowCost_tendsto_zero : Tendsto mellinWindowCost atTop (𝓝 0) := by
  have hH : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hP := tendsto_inv_atTop_zero.comp mellinFirstPrime_tendsto
  have hR := tendsto_inv_atTop_zero.comp mellinResolution_tendsto
  have hQ := mellinLastPrime_div_length_tendsto
  have h1 := ((hH.add_const 1).const_mul (2816*Real.exp 1)).mul
    ((hP.const_mul 8).add (hR.const_mul 4))
  have h2 := ((hQ.add_const 1).const_mul (1024*Real.exp 2)).mul hR
  have h3 := ((hH.add_const 1).const_mul 2).mul hP
  unfold mellinWindowCost
  simpa only [Function.comp_apply, mul_zero, add_zero, div_eq_mul_inv, mul_assoc]
    using (h1.add h2).add h3

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszHankelExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology

theorem squarefreeRiesz_local_hankel_expansion_below {z : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (r : ℝ) (hr : 0 < r) :
    ∃ c : ℕ → ℂ, c 0 = ((squarefreeLeadingConstant z / 2:ℝ):ℂ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ r ∧
        (fun L : ℝ => (Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j)
          =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,h⟩ := squarefreeRieszSingularFactor_laplace_expansion_below hz hz1 r hr
  refine ⟨fun j => a j/(Real.Gamma (z-j):ℂ),?_,fun H => ?_⟩
  · dsimp only
    rw [Nat.cast_zero,sub_zero,ha]
    have hG : (Real.Gamma z:ℂ) ≠ 0 := by exact_mod_cast (Real.Gamma_pos_of_pos hz).ne'
    push_cast
    field_simp
  · obtain ⟨η,hη,hηr,he⟩ := h H
    refine ⟨η,hη,hηr,?_⟩
    have hh := he.const_smul_left (Real.sin (Real.pi*z)/Real.pi)
    apply hh.congr_left
    intro L
    change (Real.sin (Real.pi*z)/Real.pi) •
      ((∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
        squarefreeRieszSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • (a j*(-1:ℂ)^j)) = _
    rw [smul_sub,smul_sum]
    congr 1
    exact sum_congr rfl (fun j _ => hankel_monomial_coefficient hz hz1 j (a j))

theorem squarefreeRiesz_local_hankel_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℂ, c 0 = ((squarefreeLeadingConstant z / 2:ℝ):ℂ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j)
          =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨c,hc,h⟩ := squarefreeRiesz_local_hankel_expansion_below hz hz1 1 zero_lt_one
  refine ⟨c,hc,fun H => ?_⟩
  obtain ⟨η,hη,_,he⟩ := h H
  exact ⟨η,hη,he⟩

noncomputable def squarefreeRieszLocalHankel (z η L : ℝ) : ℝ :=
  ((Real.sin (Real.pi*z)/Real.pi) •
    (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      squarefreeRieszSingularFactor z (1-(t:ℂ)))).re

theorem squarefreeRiesz_local_hankel_real_expansion_below {z : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (r : ℝ) (hr : 0 < r) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ r ∧
        (fun L : ℝ => squarefreeRieszLocalHankel z η L -
          ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨c,hc,h⟩ := squarefreeRiesz_local_hankel_expansion_below hz hz1 r hr
  refine ⟨fun j => (c j).re,?_,?_,fun H => ?_⟩
  · dsimp only
    rw [hc,Complex.ofReal_re]
  · dsimp only
    rw [hc,Complex.ofReal_re]
    exact div_pos (squarefreeLeadingConstant_pos hz hz1.le) (by norm_num)
  · obtain ⟨η,hη,hηr,he⟩ := h H
    refine ⟨η,hη,hηr,?_⟩
    have hr : (fun L : ℝ => ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), L^(z-j-1) • c j).re) =O[atTop]
          (fun L => L^(z-H-2)) := by
      apply IsBigO.trans _ he
      apply isBigO_of_le atTop
      intro L
      simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm
        ((Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j))
    have hsum (L : ℝ) : (∑ j ∈ range (H+1), L^(z-j-1) • c j).re =
        ∑ j ∈ range (H+1), L^(z-j-1)*(c j).re := by
      change Complex.reCLM (∑ j ∈ range (H+1), L^(z-j-1) • c j) = _
      rw [map_sum]
      simp only [Complex.reCLM_apply,Complex.smul_re,smul_eq_mul]
    have hr' : (fun L : ℝ => squarefreeRieszLocalHankel z η L -
        ∑ j ∈ range (H+1), (c j).re*L^(z-1-j)) =O[atTop] (fun L => L^(z-H-2)) := by
      apply hr.congr_left
      intro L
      rw [Complex.sub_re,hsum]
      change squarefreeRieszLocalHankel z η L - _ = squarefreeRieszLocalHankel z η L - _
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show z-j-1 = z-1-j by ring,mul_comm]
    simpa only [show z-H-2 = z-2-H by ring] using hr'

theorem squarefreeRiesz_local_hankel_real_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => squarefreeRieszLocalHankel z η L -
          ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨c,hc,hpos,h⟩ := squarefreeRiesz_local_hankel_real_expansion_below hz hz1 1 zero_lt_one
  refine ⟨c,hc,hpos,fun H => ?_⟩
  obtain ⟨η,hη,_,he⟩ := h H
  exact ⟨η,hη,he⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszMovingHankel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Filter MeasureTheory Asymptotics Finset
open scoped Topology

theorem squarefreeRiesz_moving_hankel_expansion {z a α : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (ha : 0 < a) (hα : 0 < α)
    {η : ℝ → ℝ} (hη : ∀ᶠ L in atTop, 0 ≤ η L)
    (hηlim : Tendsto η atTop (𝓝 0))
    (hgrowth : ∀ᶠ L in atTop, a*L^α ≤ L*η L/2) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun L : ℝ => squarefreeRieszLocalHankel z (η L) L -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨r,C,hr,hC,hcont,hbound⟩ := squarefreeRieszSingularFactor_local_bound hz.le hz1.le
  obtain ⟨c,hc,hcpos,hexp⟩ := squarefreeRiesz_local_hankel_real_expansion_below hz hz1 r hr
  refine ⟨c,hc,hcpos,fun H => ?_⟩
  obtain ⟨r₀,hr₀,hr₀r,hfixed⟩ := hexp H
  have hsub : Ioc (0:ℝ) r₀ ⊆ Icc 0 r := fun _ ht => ⟨ht.1.le,ht.2.trans hr₀r⟩
  have hsmall : ∀ᶠ L in atTop, η L < r₀ := hηlim.eventually (gt_mem_nhds hr₀)
  have hmove := laplace_moving_local_isLittleO hz1 hC ha hα
    (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ)))
    ((hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => hbound t (hsub ht))
    (hη.and (hsmall.mono fun _ h => h.le)) hgrowth (z-2-H)
  have hcplx := hmove.const_smul_left (Real.sin (Real.pi*z)/Real.pi)
  have hreal : (fun L : ℝ => squarefreeRieszLocalHankel z r₀ L -
      squarefreeRieszLocalHankel z (η L) L) =o[atTop] (fun L => L^(z-2-H)) := by
    apply IsBigO.trans_isLittleO _ hcplx
    apply isBigO_of_le atTop
    intro L
    change ‖((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 r₀, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ)))).re -
      ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 (η L), (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ)))).re‖ ≤ _
    rw [←Complex.sub_re,←smul_sub]
    exact Complex.abs_re_le_norm _
  apply (hfixed.sub hreal.isBigO).congr_left
  intro L
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ComplexRieszDifference.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem complex_hinge_error_norm {a : ℂ} {x y t : ℝ}
    (ha : ‖a‖ ≤ 1) (hxy : x ≤ y) :
    ‖a*((max (y-t) 0-max (x-t) 0):ℝ) -
      ((y-x):ℂ)*(if t ≤ x then a else 0)‖ ≤
      if x < t ∧ t ≤ y then y-x else 0 := by
  by_cases htx : t ≤ x
  · have hty : t ≤ y := htx.trans hxy
    rw [ite_eq_left htx, ite_eq_right (by exact fun h => (not_lt_of_ge htx) h.1),
      max_eq_left (by linarith : 0 ≤ y-t), max_eq_left (by linarith : 0 ≤ x-t)]
    have he : ((y-t-(x-t):ℝ):ℂ) = (y-x:ℂ) := by push_cast; ring
    rw [he, mul_comm a, sub_self, norm_zero]
  · have hxt : x < t := lt_of_not_ge htx
    by_cases hty : t ≤ y
    · rw [ite_eq_right htx, ite_eq_left ⟨hxt,hty⟩, mul_zero, sub_zero,
        max_eq_left (by linarith : 0 ≤ y-t), max_eq_right (by linarith : x-t ≤ 0), sub_zero,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ y-t)]
      calc
        _ ≤ 1*(y-t) := mul_le_mul_of_nonneg_right ha (by linarith)
        _ ≤ _ := by linarith
    · rw [ite_eq_right htx, ite_eq_right (by exact fun h => hty h.2), mul_zero, sub_zero,
        max_eq_right (by linarith : y-t ≤ 0), max_eq_right (by linarith : x-t ≤ 0), sub_self]
      simp

theorem finite_complex_riesz_difference_bound {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (t : ι → ℝ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) {x y : ℝ} (hxy : x ≤ y) :
    ‖(∑ i ∈ s, a i*(max (y-t i) 0:ℝ)) -
       (∑ i ∈ s, a i*(max (x-t i) 0:ℝ)) -
       ((y-x):ℂ)*(∑ i ∈ s, if t i ≤ x then a i else 0)‖ ≤
      (s.filter (fun i => x < t i ∧ t i ≤ y)).card * (y-x) := by
  have he : (∑ i ∈ s, a i*(max (y-t i) 0:ℝ)) -
       (∑ i ∈ s, a i*(max (x-t i) 0:ℝ)) -
       ((y-x):ℂ)*(∑ i ∈ s, if t i ≤ x then a i else 0) =
      ∑ i ∈ s, (a i*((max (y-t i) 0-max (x-t i) 0):ℝ) -
        ((y-x):ℂ)*(if t i ≤ x then a i else 0)) := by
    simp only [sum_sub_distrib, mul_sum, Complex.ofReal_sub, mul_sub]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s, ‖a i*((max (y-t i) 0-max (x-t i) 0):ℝ) -
        ((y-x):ℂ)*(if t i ≤ x then a i else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, if x < t i ∧ t i ≤ y then y-x else 0 :=
      sum_le_sum (fun i hi => complex_hinge_error_norm (ha i hi) hxy)
    _ = _ := by rw [←sum_filter]; simp; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/RieszSecantBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set

theorem secant_error_of_second_derivative {f g g' : ℝ → ℝ} {a b x M : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Icc a b, |g' t| ≤ M) :
    |f b-f a-g x*(b-a)| ≤ M*(b-a)^2 := by
  have hconv : Convex ℝ (Icc a b) := convex_Icc a b
  have hvar : ∀ t ∈ Icc a b, ‖g t-g x‖ ≤ M*(b-a) := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hg u hu).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using hbound u hu) hconv hx ht
    have hdist : ‖t-x‖ ≤ b-a := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.2,ht.1],by linarith [hx.1,ht.2]⟩
    exact h.trans (mul_le_mul_of_nonneg_left hdist hM)
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun u => f u-g x*u) (g t-g x) t := by
    intro t ht
    convert (hf t ht).sub ((hasDerivAt_id t).const_mul (g x)) using 1 <;>
      first | rfl | simp only [mul_one]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hvar hconv
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have heq : (f b-g x*b)-(f a-g x*a) = f b-f a-g x*(b-a) := by ring
  rw [heq] at h
  nlinarith

theorem unsmooth_from_secants {F S : ℝ → ℝ} {A g x h E M : ℝ}
    (hh : 0 < h)
    (hminus : F x-F (x-h) ≤ h*A)
    (hplus : h*A ≤ F (x+h)-F x)
    (he₀ : |F x-S x| ≤ E)
    (heMinus : |F (x-h)-S (x-h)| ≤ E)
    (hePlus : |F (x+h)-S (x+h)| ≤ E)
    (hsMinus : |S x-S (x-h)-g*h| ≤ M*h^2)
    (hsPlus : |S (x+h)-S x-g*h| ≤ M*h^2) :
    |A-g| ≤ M*h+2*E/h := by
  have e₀ := abs_le.mp he₀
  have eMinus := abs_le.mp heMinus
  have ePlus := abs_le.mp hePlus
  have sMinus := abs_le.mp hsMinus
  have sPlus := abs_le.mp hsPlus
  have hhi : h*(A-g) ≤ M*h^2+2*E := by linarith [e₀.1,ePlus.2,sPlus.2]
  have hlo : -(M*h^2+2*E) ≤ h*(A-g) := by linarith [e₀.2,eMinus.1,sMinus.1]
  have heq : h*(M*h+2*E/h) = M*h^2+2*E := by field_simp
  rw [←heq] at hhi hlo
  apply abs_le.mpr
  constructor <;> nlinarith

end JointDickman

end OAI

end
