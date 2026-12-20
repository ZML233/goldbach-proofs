import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueNormalization
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RationalPrimeHyperbola
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientRationalArc
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFourierReflection
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFullArcLaw

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticGraphBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem arithmeticGraphPairWeight_nonneg (B L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (hu : ∀ c, 0 ≤ u c)
    (hv : ∀ a c, 0 ≤ v a c) (a b c : ℕ) (j : ℤ) (n : ℕ) :
    0 ≤ arithmeticGraphPairWeight B L τ C u v a b c j n := by
  have hA (d l : ℕ) : 0 ≤ regularCoefficientWeight B L τ C d *
      arithmeticResidueWeight B L τ C l * v d c :=
    mul_nonneg (mul_nonneg (regularCoefficientWeight_nonneg B L τ C d)
      (regularResidueWeight_nonneg B L τ C _)) (hv d c)
  have hC : 0 ≤ u c * regularCoefficientWeight B L τ C c *
      arithmeticResidueWeight B L τ C (divisorEdgeInverse a b c n) :=
    mul_nonneg (mul_nonneg (hu c) (regularCoefficientWeight_nonneg B L τ C c))
      (regularResidueWeight_nonneg B L τ C _)
  exact mul_nonneg (mul_nonneg hC (hA a (n/b))) (hA b (((n : ℤ)+j).toNat/a))

theorem rawArithmeticGraphKernel_nonneg (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (j : ℤ) (n : ℕ) : 0 ≤ rawArithmeticGraphKernel B L τ C T N j n := by
  classical
  apply sum_nonneg
  intro i _
  split_ifs
  · exact arithmeticGraphPairWeight_nonneg B L τ C (amplificationOuterWeight B)
      (amplificationInnerWeight T) (fun _ => (amplificationBump_bounds _).1)
      (fun _ _ => (amplificationBump_bounds _).1) _ _ _ _ _
  · rfl

theorem rawArithmeticGraphKernel_zero_lag (B L : ℕ) (τ C : ℝ) (T N n : ℕ) :
    rawArithmeticGraphKernel B L τ C T N 0 n = 0 := by
  classical
  apply sum_eq_zero
  intro i hi
  have hne := (mem_filter.mp hi).2.2.1
  change coefficientPairLag i.1 i.2.1 i.2.2 ≠ 0 at hne
  have hn : ¬ (graphTripleLag i = 0 ∧ n ∈ graphTripleEdges N i) := fun h => hne h.1
  exact ite_eq_right hn

theorem rawArithmeticGraphKernel_large_lag (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (j : ℤ) (n : ℕ) (hj : T ≤ j.natAbs) :
    rawArithmeticGraphKernel B L τ C T N j n = 0 := by
  classical
  apply sum_eq_zero
  intro i hi
  have hlt := (mem_filter.mp hi).2.2.2.1
  have hn : ¬ (graphTripleLag i = j ∧ n ∈ graphTripleEdges N i) := by
    intro h
    change (graphTripleLag i).natAbs < T at hlt
    rw [h.1] at hlt
    omega
  exact ite_eq_right hn

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateWeightCap.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem six_regular_weights_small {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (a b c : ℕ) (S₀ S₁ S₂ : Finset ℕ),
      (regularCoefficientWeight B L τ C a * regularResidueWeight B L τ C S₀ *
        (regularCoefficientWeight B L τ C b * regularResidueWeight B L τ C S₁) *
        (regularCoefficientWeight B L τ C c * regularResidueWeight B L τ C S₂))/(B : ℝ) ≤
          (B : ℝ)^(-(7/100 : ℝ)) := by
  let ε := (1-6*weightExponent τ-(7/100 : ℝ))/12
  have hm := (weight_margins_of_le_samplingTau hτsmall).2.1
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hexp : 6*(weightExponent τ+ε)-1 ≤ -(7/100 : ℝ) := by dsimp [ε]; linarith
  filter_upwards [regular_weights_cap hL hτ hε,eventually_gt_atTop 1] with B hcap hB
  intro C a b c S₀ S₁ S₂
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.le
  let Q := (B : ℝ)^(weightExponent τ+ε)
  have hQ : 0 ≤ Q := Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpair (n : ℕ) (S : Finset ℕ) :
      regularCoefficientWeight B L τ C n * regularResidueWeight B L τ C S ≤ Q*Q :=
    mul_le_mul ((hcap C).2 n) ((hcap C).1 S)
      (regularResidueWeight_nonneg B L τ C S) hQ
  have hprod : regularCoefficientWeight B L τ C a * regularResidueWeight B L τ C S₀ *
      (regularCoefficientWeight B L τ C b * regularResidueWeight B L τ C S₁) *
      (regularCoefficientWeight B L τ C c * regularResidueWeight B L τ C S₂) ≤ Q^6 := by
    have h := mul_le_mul (mul_le_mul (hpair a S₀) (hpair b S₁)
      (mul_nonneg (regularCoefficientWeight_nonneg B L τ C b)
        (regularResidueWeight_nonneg B L τ C S₁)) (mul_nonneg hQ hQ)) (hpair c S₂)
      (mul_nonneg (regularCoefficientWeight_nonneg B L τ C c)
        (regularResidueWeight_nonneg B L τ C S₂)) (by positivity)
    convert h using 1; ring
  calc
    _ ≤ Q^6/(B : ℝ) := div_le_div_of_nonneg_right hprod hBpos.le
    _ = (B : ℝ)^(6*(weightExponent τ+ε)-1) := by
      dsimp [Q]
      rw [Real.rpow_sub hBpos,Real.rpow_one,
        show 6*(weightExponent τ+ε) = (weightExponent τ+ε)*(6 : ℝ) by ring,
        Real.rpow_mul hBpos.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB1 hexp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseCompactness.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem exists_small_coarse_cutoff (A T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 8 * T * (2 * θ) ^ (1 / 4 : ℝ) * A < ε := by
  let θ : ℕ → ℝ := fun n => (1 / 8) * (1 / ((n : ℝ) + 1))
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 8 : ℝ)
  have ht : Tendsto (fun n => 8 * T * (2 * θ n) ^ (1 / 4 : ℝ) * A) atTop (𝓝 0) := by
    have hh := (hθ.const_mul 2).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
    simpa using (hh.const_mul (8 * T)).mul_const A
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
  refine ⟨θ n, ?_, ?_, hn⟩
  · dsimp [θ]
    positivity
  · have hinv : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [θ]
    linarith

open Classical in

theorem groupedManuscriptChannel_coarse_compactness
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      (∑ a : Fin m × Fin (channelBlockCount m B), channelMesh (channelFineCount m B) *
        (groupedManuscriptChannel m B f a -
          finiteResidueAverage (fun r => groupedManuscriptChannel m B f (a.1, r))) ^ 2) ≤
        ε * ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨A, C, T, _, hC, _, hbound⟩ := groupedManuscriptChannel_coarse_bound hSD hSW hM hMP
  obtain ⟨θ, hθ, hθmax, htail⟩ := exists_small_coarse_cutoff A T (half_pos hε)
  obtain ⟨M, L, hbound⟩ := hbound θ hθ hθmax
  have hmesh : Tendsto (fun m : ℕ => 20 * (M : ℝ) * L * channelMesh m) atTop (𝓝 0) := by
    have hh : Tendsto (fun m : ℕ => (5 / 2 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [channelMesh, mul_zero] using hh.const_mul (20 * (M : ℝ) * L)
  obtain ⟨m, hm, hsmall⟩ := ((eventually_gt_atTop 0).and
    (hmesh.eventually (eventually_lt_nhds (half_pos hε)))).exists
  refine ⟨m, hm, ?_⟩
  have hlim := coarseChannelError_fine_tendsto A T M L θ (channelMesh m) hC.le hm
  have hlimit : 8 * T * (2 * θ) ^ (1 / 4 : ℝ) * A + 20 * (M : ℝ) * L * channelMesh m < ε := by
    linarith
  filter_upwards [hbound m hm, hlim.eventually (eventually_lt_nhds hlimit)] with B hb he
  intro f
  have hin : 0 ≤ ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 :=
    sum_nonneg (fun x _ => mul_nonneg (fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B) x) (sq_nonneg _))
  exact (hb f).trans (mul_le_mul_of_nonneg_right he.le hin)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PolylogHyperbolaBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

lemma rational_hyperbola_polylog_budget (N B : ℝ) (q : ℕ)
    (hN : 0 < N) (hB : 2 ≤ B) (hq : 0 < q)
    (hlog : Real.log N ≤ 3*B) (hqlo : B^12 ≤ q) (hqhi : (q:ℝ) ≤ N/B^8) :
    rationalHyperbolaBudget N (B^20) (Real.log (2*N)) q ≤ 64/B^6 := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hpow8 : 1 ≤ B^8 := one_le_pow₀ hB1
  have hqN : (q:ℝ) ≤ N := hqhi.trans (div_le_self hN.le hpow8)
  have hlq : Real.log q ≤ 3*B := (Real.log_le_log hq0 hqN).trans hlog
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hL : Real.log (2*N) ≤ 4*B := by
    rw [Real.log_mul (by norm_num) hN.ne']
    linarith
  have hL0 : 0 ≤ Real.log (2*N) := by
    have hN1 : 1 ≤ N := by
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      exact hq1.trans hqN
    apply Real.log_nonneg
    linarith
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hpower (k : ℕ) (hk : 6 ≤ k) (c : ℝ) (hc : 0 ≤ c) : c/B^k ≤ c/B^6 := by
    apply div_le_div_of_nonneg_left hc (pow_pos hB0 6)
    exact pow_le_pow_right₀ hB1 hk
  have h1 : 2*Real.log (2*N)/B^20 ≤ 8/B^6 := by
    calc
      _ ≤ 2*(4*B)/B^20 := by gcongr
      _ = 8/B^19 := by field_simp; ring
      _ ≤ _ := hpower 19 (by norm_num) 8 (by norm_num)
  have h2 : 4*(1+Real.log q)/(q:ℝ) ≤ 16/B^6 := by
    calc
      _ ≤ 4*(1+3*B)/B^12 := by gcongr
      _ ≤ 16*B/B^12 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hB0.le 12)
        linarith
      _ = 16/B^11 := by field_simp
      _ ≤ _ := hpower 11 (by norm_num) 16 (by norm_num)
  have h3 : 4/B^20 ≤ 4/B^6 := hpower 20 (by norm_num) 4 (by norm_num)
  have h4 : 2*(q:ℝ)*(1+Real.log (2*N))/N ≤ 10/B^6 := by
    calc
      _ ≤ 2*(N/B^8)*(5*B)/N := by gcongr; linarith
      _ = 10/B^7 := by field_simp; ring
      _ ≤ _ := hpower 7 (by norm_num) 10 (by norm_num)
  unfold rationalHyperbolaBudget
  calc
    _ ≤ 8/B^6+16/B^6+4/B^6+10/B^6 := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = 38/B^6 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hB0.le 6)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogFrequencyBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem logOscillatoryTest_frequency_bounds {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {a b N M D : ℝ} (hb : 0 < b) (hN : 0 < N) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (w w' : ℝ → ℝ) (hw : ∀ t, HasDerivAt w (w' t) t)
    (hwb : ∀ t, |w t| ≤ M) (hw'b : ∀ t, |w' t| ≤ D) (β : ℝ) :
    let J := histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
    let F := fun ξ => logOscillatoryTest w B N (β*ξ)
    let L := (D+2*Real.pi*|β| * M)*((B : ℝ)*(b*Real.exp 1))
    (∀ ξ, ∀ i ∈ J, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F ξ x‖ ≤ M) ∧
    (∀ ξ, ∀ i ∈ J, IntervalIntegrable (F ξ) volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i)) ∧
    (∀ ξ, ∀ i ∈ J, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F ξ u-F ξ v‖ ≤ (L*(1+|ξ|))*|u-v|) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro ξ i _ x _
    rw [logOscillatoryTest_norm]
    exact hwb _
  · intro ξ i _
    exact (logOscillatoryTest_continuous B N (β*ξ) hw).intervalIntegrable _ _
  · intro ξ i hi u hu v hv
    have hh := logOscillatoryTest_lipschitz (ω := β*ξ) (Nat.cast_nonneg B) hN hM hD hw
      (fun x hx => endpoint_histogram_window_scale hm hB hb hN hi hx) hwb hw'b hu hv
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [abs_mul]
    have he : D+2*Real.pi*(|β| * |ξ|)*M ≤ (D+2*Real.pi*|β| * M)*(1+|ξ|) := by
      have hc : 0 ≤ 2*Real.pi*|β| * M := by positivity
      nlinarith [mul_nonneg hD (abs_nonneg ξ)]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricBoxErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem geometric_box_count {B : ℕ} (hB : 1 ≤ B) {t : ℝ} (ht : 0 < t)
    (S : Finset ℤ)
    (hS : ∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) :
    (S.card : ℝ) ≤ (8/(5*t)+1)*(B : ℝ) := by
  have hcount := integer_interval_card_le S
    (div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B] : (9/10 : ℝ)*B ≤ (5/2 : ℝ)*B) ht.le)
    (by
      intro k hk
      exact ⟨(div_le_iff₀ ht).mpr (hS k hk).1,(le_div_iff₀ ht).mpr (hS k hk).2⟩)
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine hcount.trans ?_
  have he : ((5/2 : ℝ)*B)/t-((9/10 : ℝ)*B)/t = (8/(5*t))*(B : ℝ) := by ring
  rw [he]
  nlinarith

theorem geometric_box_error_sum {B : ℕ} (hB : 1 ≤ B) {t : ℝ} (ht : 0 < t)
    (S : Finset ℤ)
    (hS : ∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B))
    (E : ℤ → ℂ) {T C r : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hE : ∀ k ∈ S, T*‖E k‖ ≤ C*(B : ℝ)^r) :
    T*‖∑ k ∈ S, E k‖ ≤ ((8/(5*t)+1)*C)*(B : ℝ)^(r+1) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  calc
    _ ≤ T*∑ k ∈ S, ‖E k‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hT
    _ = ∑ k ∈ S, T*‖E k‖ := mul_sum _ _ _
    _ ≤ ∑ _k ∈ S, C*(B : ℝ)^r := sum_le_sum hE
    _ = (S.card : ℝ)*(C*(B : ℝ)^r) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((8/(5*t)+1)*(B : ℝ))*(C*(B : ℝ)^r) :=
      mul_le_mul_of_nonneg_right (geometric_box_count hB ht S hS) (by positivity)
    _ = _ := by rw [Real.rpow_add hBr,Real.rpow_one]; ring

theorem geometric_box_error_vanishing {t r C : ℝ} (_ht : 0 < t) (hr : r < -1) :
    Tendsto (fun B : ℕ => ((8/(5*t)+1)*C)*(B : ℝ)^(r+1)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < -(r+1))).comp
    tendsto_natCast_atTop_atTop).const_mul ((8/(5*t)+1)*C)
  simpa only [neg_neg,mul_zero,Function.comp_def] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedBoxErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem geometric_weighted_box_error_sum {B : ℕ} (hB : 1 ≤ B) {t : ℝ} (ht : 0 < t)
    (S : Finset ℤ)
    (hS : ∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B))
    (E r : ℤ → ℂ) {T C R p : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hr : ∀ k ∈ S, ‖r k‖ ≤ R) (hE : ∀ k ∈ S, T*‖E k‖ ≤ C*(B : ℝ)^p) :
    T*‖∑ k ∈ S, r k*E k‖ ≤ ((8/(5*t)+1)*(R*C))*(B : ℝ)^(p+1) := by
  apply geometric_box_error_sum hB ht S hS (fun k => r k*E k) hT (mul_nonneg hR hC)
  intro k hk
  rw [norm_mul]
  calc
    _ = ‖r k‖*(T*‖E k‖) := by ring
    _ ≤ R*(C*(B : ℝ)^p) := mul_le_mul (hr k hk) (hE k hk) (by positivity) hR
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeMajorBoxBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Finset
open scoped Topology

theorem largeMajorArc_box_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b c d ε : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hε : 0 < ε) :
    ∃ C D K : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ K ∧
      ∀ᶠ B : ℕ in atTop, ∀ T X : ℝ, 0 < T → 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      Real.log (T*X) ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) →
      ∀ Q : ℕ, (B : ℝ)^(2/5 : ℝ) ≤ Q → ∀ j : ℕ,
      ∀ g h : Finset ℕ → ℝ,
      (∀ S ⊆ auxiliaryPrimes B, |g S| ≤ 1) →
      (∀ S ⊆ auxiliaryPrimes B, |h S| ≤ 1) →
      ∀ (w₁ w₂ w₃ w₃' : ℝ → ℝ) (M M₃ N₃ : ℝ),
      0 ≤ M → 0 ≤ M₃ → 0 ≤ N₃ →
      (∀ t, |w₁ t| ≤ M) → (∀ t, |w₂ t| ≤ M) →
      (∀ t, HasDerivAt w₃ (w₃' t) t) → Continuous w₃' →
      (∀ t, |w₃ t| ≤ M₃) → (∀ t, |w₃' t| ≤ N₃) →
      (∀ t, t ≤ c ∨ d < t → w₃ t = 0) →
      ‖(B : ℂ)*(∫ θ in largeMajorArcRegion B j X Q,
        endpointFourierSum B a b (T*X) g w₁ θ *
        endpointFourierSum B a b (T*X) h w₂ (-θ) *
        smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w₃)‖ ≤
      C*M^2*(D*M₃*(d-c)+K*d*(2*M₃+(N₃+2*Real.pi*M₃)*(d-c)))*
        (B : ℝ)^(-23/20+ε)/T := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hmom⟩ := endpoint_fourier_moments hSD hM hMP ha hab (half_pos hε)
  obtain ⟨D,K,hD,hK,hcoeff⟩ := coefficient_on_large_rational_arc hSD hSW hM hMP
  refine ⟨C₂,D,K,hC₂,hD,hK,?_⟩
  filter_upwards [hmom,hcoeff c d (ε/2) hc hcd (half_pos hε),eventually_ge_atTop 1]
    with B hmomB hcoeffB hB
  intro T X hT hX hlogX hlogTX Q hQ j g h hg hh w₁ w₂ w₃ w₃' M M₃ N₃
    hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hbw₃ hbw₃' hsupp
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
  let P := C₂*M^2*(B : ℝ)^(-7/4+ε/2)/(T*X)
  let R := (D*M₃*(d-c)+K*d*(2*M₃+(N₃+2*Real.pi*M₃)*(d-c)))*X*
    (B : ℝ)^(-2/5+ε/2)
  have hR : 0 ≤ R := by dsimp [R]; have hd := hc.trans_le hcd; positivity
  have hF := (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 g hg w₁ M hM0 hw₁).2
  have hG : (∫ θ in (0 : ℝ)..1, ‖endpointFourierSum B a b (T*X) h w₂ (-θ)‖^2) ≤ P := by
    simpa only [endpointFourierSum_neg_norm] using
      (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 h hh w₂ M hM0 hw₂).2
  have hint := discarded_region_integral_bound
    (H := fun θ => smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w₃)
    (largeMajorArcRegion_measurable B j X Q) (fun _ hx => hx.1.1) hR
    (endpointFourierSum_continuous B a b (T*X) g w₁)
    ((endpointFourierSum_continuous B a b (T*X) h w₂).comp continuous_neg)
    (fun θ hθ => by
      obtain ⟨r,hrQ,hrB,hnear⟩ := largeMajorArcRegion_witness hθ
      have hr15 : r.den ≤ B^15 := by
        have hr12 : r.den ≤ B^12 := by exact_mod_cast hrB
        exact hr12.trans (pow_le_pow_right₀ hB (by norm_num : 12 ≤ 15))
      have hrlo : (B : ℝ)^(2/5 : ℝ) ≤ r.den :=
        hQ.trans (by exact_mod_cast hrQ.le)
      exact hcoeffB X (-(j : ℝ)*θ) hX hlogX r hr15 hrlo hnear
        w₃ w₃' M₃ N₃ hM₃ hN₃ hw₃ hw₃' hbw₃ hbw₃' hsupp)
  rw [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (B : ℝ)*(R/2*(P+P)) := mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left (add_le_add hF hG) (div_nonneg hR (by norm_num)))) hB0.le
    _ = _ := by
      have hp : (B : ℝ)^(-23/20+ε) =
          (B : ℝ)*(B : ℝ)^(-2/5+ε/2)*(B : ℝ)^(-7/4+ε/2) := by
        calc
          _ = (B : ℝ)^((1+(-2/5+ε/2))+(-7/4+ε/2)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hB0,Real.rpow_add hB0,Real.rpow_one]
      rw [hp]
      dsimp [R,P]
      field_simp
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MinorArcBoxBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset MeasureTheory
open scoped Topology

theorem minorArc_box_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (hMV : PublishedInputs.MultiplicativeExponentialInput)
    {a b c d ε : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ T X : ℝ, 0 < T → 0 < X →
      (9/10 : ℝ)*B ≤ Real.log X →
      Real.log (T*X) ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) →
      ∀ j : ℕ, ∀ g h : Finset ℕ → ℝ,
      (∀ S ⊆ auxiliaryPrimes B, |g S| ≤ 1) →
      (∀ S ⊆ auxiliaryPrimes B, |h S| ≤ 1) →
      ∀ (w₁ w₂ w₃ w₃' : ℝ → ℝ) (M M₃ N₃ : ℝ),
      0 ≤ M → 0 ≤ M₃ → 0 ≤ N₃ →
      (∀ t, |w₁ t| ≤ M) → (∀ t, |w₂ t| ≤ M) →
      (∀ t, HasDerivAt w₃ (w₃' t) t) → Continuous w₃' →
      (∀ t, |w₃ t| ≤ M₃) → (∀ t, |w₃' t| ≤ N₃) →
      (∀ t, t ≤ c ∨ d < t → w₃ t = 0) →
      ‖(B : ℂ)*(∫ θ in minorArcRegion B j X,
        endpointFourierSum B a b (T*X) g w₁ θ *
        endpointFourierSum B a b (T*X) h w₂ (-θ) *
        smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w₃)‖ ≤
      K*M^2*(2*M₃+N₃*(d-c))*(B : ℝ)^(-5/4+ε)/T := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hmom⟩ := endpoint_fourier_moments hSD hM hMP ha hab (half_pos hε)
  obtain ⟨C₃,hC₃,hminor⟩ := smooth_coefficient_minorArc_bound hMV hc hcd (half_pos hε)
  have hd : 0 < d := hc.trans_le hcd
  refine ⟨C₂*C₃*d,by positivity,?_⟩
  filter_upwards [hmom,hminor,eventually_gt_atTop 0] with B hmomB hminorB hB
  intro T X hT hX hlogX hlogTX j g h hg hh w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃
    hw₁ hw₂ hw₃ hw₃' hbw₃ hbw₃' hsupp
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let Q := C₂*M^2*(B : ℝ)^(-7/4+ε/2)/(T*X)
  let D := C₃*d*(2*M₃+N₃*(d-c))*X*(B : ℝ)^(-1/2+ε/2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF := (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 g hg w₁ M hM0 hw₁).2
  have hG : (∫ θ in (0 : ℝ)..1, ‖endpointFourierSum B a b (T*X) h w₂ (-θ)‖^2) ≤ Q := by
    simpa only [endpointFourierSum_neg_norm] using
      (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 h hh w₂ M hM0 hw₂).2
  have hint := discarded_region_integral_bound
    (H := fun θ => smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w₃)
    (minorArcRegion_measurable B j X) (minorArcRegion_subset B j X) hD
    (endpointFourierSum_continuous B a b (T*X) g w₁)
    ((endpointFourierSum_continuous B a b (T*X) h w₂).comp continuous_neg)
    (fun θ hθ => hminorB X (-(j : ℝ)*θ) hX hlogX hθ.2 w₃ w₃' M₃ N₃
      hM₃ hN₃ hw₃ hw₃' hbw₃ hbw₃' hsupp)
  rw [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (B : ℝ)*(D/2*(Q+Q)) := mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left (add_le_add hF hG) (div_nonneg hD (by norm_num)))) hB0.le
    _ = _ := by
      have hp : (B : ℝ)^(-5/4+ε) =
          (B : ℝ)*(B : ℝ)^(-1/2+ε/2)*(B : ℝ)^(-7/4+ε/2) := by
        calc
          _ = (B : ℝ)^((1+(-1/2+ε/2))+(-7/4+ε/2)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hB0,Real.rpow_add hB0,Real.rpow_one]
      rw [hp]
      dsimp [D,Q]
      field_simp
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphEdgeMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def graphGoodPrimes (B a b c : ℕ) : Finset ℕ :=
  (auxiliaryPrimes B).filter (fun p => ¬p ∣ a ∧ ¬p ∣ b ∧ ¬p ∣ c)

noncomputable def graphResidueEnvelope (B a b c : ℕ) (j : ℤ) (n : ℕ) : ℝ :=
  (auxiliaryRatio B^(1/2 : ℝ))^3 * ∏ p ∈ graphGoodPrimes B a b c,
    residueWeight (1/2) (0 : ZMod p) (n : ZMod p) *
    residueWeight (1/2) (-(j : ZMod p)) (n : ZMod p) *
    residueWeight (1/2) ((b : ZMod p)*(c : ZMod p)⁻¹) (n : ZMod p)

theorem divisorEdge_residue_majorant {a b c N : ℕ} {j : ℤ}
    (B : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    {n : ℕ} (hn : n ∈ divisorEdgeNew a b c N j) :
    baseArithmeticResidueWeight B (divisorEdgeInverse a b c n) *
      baseArithmeticResidueWeight B (n/b) *
      baseArithmeticResidueWeight B (((n : ℤ)+j).toNat/a) ≤
      graphResidueEnvelope B a b c j n := by
  obtain ⟨hm,hback⟩ := divisorEdge_inverse_mem ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩ := mem_filter.mp hm
  obtain ⟨hqa,hqb⟩ := divisorEdge_new_quotients ha hb hc he hcop hn
  have hnb : n = b*(n/b) := (Nat.mul_div_cancel' (mem_filter.mp hn).2.1).symm
  have hend : (n : ℤ)+j = ((a*((b*divisorEdgeInverse a b c n+1)/c) : ℕ) : ℤ) := by
    have h := natural_divisor_edge_endpoints hc hca hcb he
    rwa [hback] at h
  have hcn : c*n = a*b*divisorEdgeInverse a b c n+b := by
    calc
      c*n = c*(b*((a*divisorEdgeInverse a b c n+1)/c)) :=
        congrArg (fun x : ℕ => c*x) hback.symm
      _ = b*(c*((a*divisorEdgeInverse a b c n+1)/c)) := by ring
      _ = b*(a*divisorEdgeInverse a b c n+1) := by rw [Nat.mul_div_cancel' hca]
      _ = _ := by ring
  have hend' : (n : ℤ)+j = (a : ℤ)*(((n : ℤ)+j).toNat/a : ℕ) := by
    rw [← hqb]
    exact hend
  exact graph_quotient_residue_majorant B (graphGoodPrimes B a b c)
    (filter_subset _ _) a b c _ _ _ n j
    (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => (mem_filter.mp hp).2.2.1)
    (fun p hp => (mem_filter.mp hp).2.2.2) hnb hend' hcn

theorem arithmeticGraphPairWeight_le_base (B L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (hu : ∀ c, u c ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ a c, v a c ∈ Set.Icc (0 : ℝ) 1)
    (a b c : ℕ) (j : ℤ) (n : ℕ) :
    arithmeticGraphPairWeight B L τ C u v a b c j n ≤
      (coefficientWeight B c * coefficientWeight B a * coefficientWeight B b) *
        (baseArithmeticResidueWeight B (divisorEdgeInverse a b c n) *
          baseArithmeticResidueWeight B (n/b) *
          baseArithmeticResidueWeight B (((n : ℤ)+j).toNat/a)) := by
  have hfac (d l : ℕ) (w : ℝ) (hw : w ≤ 1) :
      (regularCoefficientWeight B L τ C d * arithmeticResidueWeight B L τ C l)*w ≤
        coefficientWeight B d * baseArithmeticResidueWeight B l := by
    apply (mul_le_of_le_one_right (mul_nonneg (regularCoefficientWeight_nonneg B L τ C d)
      (regularResidueWeight_nonneg B L τ C _)) hw).trans
    exact mul_le_mul (regularCoefficientWeight_le B L τ C d)
      (arithmeticResidueWeight_le_base B L τ C l)
      (regularResidueWeight_nonneg B L τ C _) (coefficientWeight_nonneg B d)
  have hC := hfac c (divisorEdgeInverse a b c n) (u c) (hu c).2
  have hA := hfac a (n/b) (v a c) (hv a c).2
  have hB := hfac b (((n : ℤ)+j).toNat/a) (v b c) (hv b c).2
  have hleft : 0 ≤ (u c * regularCoefficientWeight B L τ C c *
      arithmeticResidueWeight B L τ C (divisorEdgeInverse a b c n)) *
      (regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C (n/b) * v a c) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hu c).1 (regularCoefficientWeight_nonneg B L τ C c))
      (regularResidueWeight_nonneg B L τ C _))
      (mul_nonneg (mul_nonneg (regularCoefficientWeight_nonneg B L τ C a)
        (regularResidueWeight_nonneg B L τ C _)) (hv a c).1)
  have hA0 := mul_nonneg (mul_nonneg (regularCoefficientWeight_nonneg B L τ C a)
    (regularResidueWeight_nonneg B L τ C (coefficientPrimeSet B (n/b)))) (hv a c).1
  have hC0 := mul_nonneg (coefficientWeight_nonneg B c)
    (baseArithmeticResidueWeight_nonneg B (divisorEdgeInverse a b c n))
  have hB0 := mul_nonneg (coefficientWeight_nonneg B b)
    (baseArithmeticResidueWeight_nonneg B (((n : ℤ)+j).toNat/a))
  have hCA := mul_le_mul hC hA hA0 hC0
  have hCAB := mul_le_mul_of_nonneg_right hCA hB0
  unfold arithmeticGraphPairWeight
  calc
    _ ≤ ((regularCoefficientWeight B L τ C c *
        arithmeticResidueWeight B L τ C (divisorEdgeInverse a b c n))*u c) *
      (regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C (n/b)*v a c) *
        (coefficientWeight B b * baseArithmeticResidueWeight B (((n : ℤ)+j).toNat/a)) := by
      have hh := mul_le_mul_of_nonneg_left hB hleft
      convert hh using 1; ring
    _ ≤ _ := by convert hCAB using 1; ring

theorem arithmeticGraphPairWeight_residue_bound {B L a b c N : ℕ} (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (hu : ∀ c, u c ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ a c, v a c ∈ Set.Icc (0 : ℝ) 1)
    {j : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    {n : ℕ} (hn : n ∈ divisorEdgeNew a b c N j) :
    arithmeticGraphPairWeight B L τ C u v a b c j n ≤
      (coefficientWeight B c * coefficientWeight B a * coefficientWeight B b) *
        graphResidueEnvelope B a b c j n :=
  (arithmeticGraphPairWeight_le_base B L τ C u v hu hv a b c j n).trans
    (mul_le_mul_of_nonneg_left (divisorEdge_residue_majorant B ha hb hc he hcop hn)
      (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B c) (coefficientWeight_nonneg B a))
        (coefficientWeight_nonneg B b)))

theorem divisorEdge_small_endpoint {a b c T N : ℕ} {j : ℤ}
    (ha : 0 < a) (hc : 0 < c) (he : (a : ℤ)-b = j*c)
    (hcop : a.Coprime j.natAbs) (hbT : b < 2*(T*c))
    {n : ℕ} (hn : n ∈ divisorEdgeNew a b c N j) : n < 2*T*N := by
  obtain ⟨hm,hback⟩ := divisorEdge_inverse_mem ha hc he hcop hn
  obtain ⟨hmN,ham,_,hca,_⟩ := mem_filter.mp hm
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h] at hmN)
  have hcn : c*n = b*(a*divisorEdgeInverse a b c n+1) := by
    calc
      c*n = c*(b*((a*divisorEdgeInverse a b c n+1)/c)) :=
        congrArg (fun x : ℕ => c*x) hback.symm
      _ = b*(c*((a*divisorEdgeInverse a b c n+1)/c)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hca]
  have h1 : c*n ≤ b*N := by rw [hcn]; exact Nat.mul_le_mul_left b (by omega)
  have h2 : b*N < (2*(T*c))*N := Nat.mul_lt_mul_of_pos_right hbT hN
  have hh : c*n < c*(2*T*N) := by nlinarith [h1.trans_lt h2]
  exact Nat.lt_of_mul_lt_mul_left hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphEndpointDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def graphEndpointResidue (a b : ℕ) (j : ℤ) (hab : a.Coprime b) :
    ZMod (a*b) :=
  (ZMod.chineseRemainder hab).symm (-(j : ZMod a), 0)

theorem graph_endpoint_congruence {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) (j : ℤ) (n : ℕ) :
    (b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j) ↔
      (n : ZMod (a*b)) = graphEndpointResidue a b j hab := by
  have hn : (ZMod.chineseRemainder hab) (n : ZMod (a*b)) =
      ((n : ZMod a), (n : ZMod b)) := map_natCast _ _
  rw [graphEndpointResidue, ← (ZMod.chineseRemainder hab).apply_eq_iff_eq]
  change _ ↔ (ZMod.chineseRemainder hab) (n : ZMod (a*b)) =
    (ZMod.chineseRemainder hab) ((ZMod.chineseRemainder hab).symm (-(j : ZMod a), 0))
  rw [(ZMod.chineseRemainder hab).apply_symm_apply, hn, Prod.mk.injEq]
  rw [ZMod.natCast_eq_zero_iff, ← add_eq_zero_iff_eq_neg]
  have he : (n : ZMod a)+(j : ZMod a) = ((n : ℤ)+j : ℤ) := by
    simp only [Int.cast_add, Int.cast_natCast]
  rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact and_comm

open Classical in

theorem graph_endpoint_three_root_mean {a b c : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    [NeZero (∏ p ∈ P, p)] [∀ p : P, NeZero p.val]
    (hcop : (a*b).Coprime (∏ p ∈ P, p)) (j : ℤ)
    (ha : ∀ p ∈ P, ¬p ∣ a) (hb : ∀ p ∈ P, ¬p ∣ b) (hc : ∀ p ∈ P, ¬p ∣ c)
    (hj : ∀ p ∈ P, (j : ZMod p) ≠ 0) (he : (a : ℤ) = b+j*c) :
    (∑ x : ZMod (a*b*∏ p ∈ P, p),
      (if b ∣ x.val ∧ (a : ℤ) ∣ (x.val : ℤ)+j then (1 : ℝ) else 0) *
      ∏ p : P, residueWeight (1/2) (0 : ZMod p.val) (x.val : ZMod p.val) *
        residueWeight (1/2) (-(j : ZMod p.val)) (x.val : ZMod p.val) *
        residueWeight (1/2) ((b : ZMod p.val)*(c : ZMod p.val)⁻¹) (x.val : ZMod p.val)) /
        ((a : ℝ)*b*∏ p ∈ P, (p : ℝ)) =
      (1/((a : ℝ)*b)) * ∏ p ∈ P, (1-3/(2*(p : ℝ))) := by
  have hdist (p : P) :
      (0 : ZMod p.val) ≠ -(j : ZMod p.val) ∧
      (0 : ZMod p.val) ≠ (b : ZMod p.val)*(c : ZMod p.val)⁻¹ ∧
      -(j : ZMod p.val) ≠ (b : ZMod p.val)*(c : ZMod p.val)⁻¹ := by
    let : Fact p.val.Prime := ⟨hP p p.property⟩
    have hne (x : ℕ) (hx : ¬p.val ∣ x) : (x : ZMod p.val) ≠ 0 :=
      fun h => hx ((ZMod.natCast_eq_zero_iff x p.val).mp h)
    have he' : (a : ZMod p.val) = (b : ZMod p.val)+(j : ZMod p.val)*(c : ZMod p.val) := by
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul] using
        congrArg (fun x : ℤ => (x : ZMod p.val)) he
    simpa only [div_eq_mul_inv] using graph_roots_distinct (a : ZMod p.val) b c j
      (hne a (ha p p.property)) (hne b (hb p p.property)) (hne c (hc p p.property))
      (hj p p.property) he'
  have h := congruence_three_root_mean P hP hcop (graphEndpointResidue a b j hab)
    (fun p => (0 : ZMod p.val)) (fun p => -(j : ZMod p.val))
    (fun p => (b : ZMod p.val)*(c : ZMod p.val)⁻¹)
    (fun p => (hdist p).1) (fun p => (hdist p).2.1) (fun p => (hdist p).2.2)
  simp_rw [← graph_endpoint_congruence hab j] at h
  simpa only [Nat.cast_mul] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphEdgePeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def graphEdgeEnvelope (B a b c : ℕ) (j : ℤ) (n : ℕ) : ℝ :=
  if b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j then graphResidueEnvelope B a b c j n else 0

noncomputable def graphEdgePeriod (B a b c : ℕ) : ℕ :=
  a*b*∏ p ∈ graphGoodPrimes B a b c, p

noncomputable def graphEdgeMean (B a b c : ℕ) : ℝ :=
  (auxiliaryRatio B^(1/2 : ℝ))^3 *
    ((1/((a : ℝ)*b)) * ∏ p ∈ graphGoodPrimes B a b c, (1-3/(2*(p : ℝ))))

theorem zmod_representative_reduce {d q : ℕ} [NeZero q] (hd : d ∣ q) (n : ℕ) :
    (((n : ZMod q).val : ℕ) : ZMod d) = (n : ZMod d) := by
  rw [ZMod.val_natCast]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact Nat.mod_mod_of_dvd n hd

theorem graphEdgePeriod_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (B c : ℕ) :
    0 < graphEdgePeriod B a b c := by
  unfold graphEdgePeriod
  exact Nat.mul_pos (Nat.mul_pos ha hb)
    (prod_pos (fun p hp => (auxiliaryPrimes_prime B p (mem_filter.mp hp).1).pos))

theorem graphGoodPrimes_coprime (B a b c : ℕ) :
    (a*b).Coprime (∏ p ∈ graphGoodPrimes B a b c, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have h := (mem_filter.mp hp).2
  have hprime := auxiliaryPrimes_prime B p (mem_filter.mp hp).1
  exact Nat.Coprime.mul_left (hprime.coprime_iff_not_dvd.mpr h.1).symm
    (hprime.coprime_iff_not_dvd.mpr h.2.1).symm

theorem graphEdgeEnvelope_natCast {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) (B c : ℕ) (j : ℤ) (n : ℕ) :
    graphEdgeEnvelope B a b c j (n : ZMod (graphEdgePeriod B a b c)).val =
      graphEdgeEnvelope B a b c j n := by
  classical
  let : NeZero (graphEdgePeriod B a b c) :=
    ⟨(graphEdgePeriod_pos (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
  have habd : a*b ∣ graphEdgePeriod B a b c := dvd_mul_right _ _
  have hind := zmod_representative_reduce habd n
  have hiff : (b ∣ (n : ZMod (graphEdgePeriod B a b c)).val ∧
      (a : ℤ) ∣ ((n : ZMod (graphEdgePeriod B a b c)).val : ℤ)+j) ↔
      (b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j) := by
    rw [graph_endpoint_congruence hab, graph_endpoint_congruence hab, hind]
  unfold graphEdgeEnvelope
  rw [if_congr hiff rfl rfl]
  split_ifs
  · unfold graphResidueEnvelope
    congr 1
    apply prod_congr rfl
    intro p hp
    have hpd : p ∣ graphEdgePeriod B a b c :=
      (dvd_prod_of_mem id hp).trans (dvd_mul_left _ _)
    rw [zmod_representative_reduce hpd]
  · rfl

theorem graphEdgeEnvelope_mean {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) (B c : ℕ) (j : ℤ)
    (hj : ∀ p ∈ graphGoodPrimes B a b c, (j : ZMod p) ≠ 0)
    (he : (a : ℤ) = b+j*c) :
    letI : NeZero (graphEdgePeriod B a b c) :=
      ⟨(graphEdgePeriod_pos (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
    (∑ x : ZMod (graphEdgePeriod B a b c), graphEdgeEnvelope B a b c j x.val) /
      (graphEdgePeriod B a b c : ℝ) = graphEdgeMean B a b c := by
  classical
  let G := graphGoodPrimes B a b c
  have hG : ∀ p ∈ G, p.Prime := fun p hp => auxiliaryPrimes_prime B p (mem_filter.mp hp).1
  let : NeZero (∏ p ∈ G, p) := ⟨prod_ne_zero_iff.mpr (fun p hp => (hG p hp).ne_zero)⟩
  let : ∀ p : G, NeZero p.val := fun p => ⟨(hG p p.property).ne_zero⟩
  have hm := graph_endpoint_three_root_mean hab G hG (graphGoodPrimes_coprime B a b c) j
    (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => (mem_filter.mp hp).2.2.1)
    (fun p hp => (mem_filter.mp hp).2.2.2) hj he
  have hprod (n : ℕ) :
      (∏ p : G, residueWeight (1/2) (0 : ZMod p.val) (n : ZMod p.val) *
        residueWeight (1/2) (-(j : ZMod p.val)) (n : ZMod p.val) *
        residueWeight (1/2) ((b : ZMod p.val)*(c : ZMod p.val)⁻¹) (n : ZMod p.val)) =
      ∏ p ∈ G, residueWeight (1/2) (0 : ZMod p) (n : ZMod p) *
        residueWeight (1/2) (-(j : ZMod p)) (n : ZMod p) *
        residueWeight (1/2) ((b : ZMod p)*(c : ZMod p)⁻¹) (n : ZMod p) :=
    G.prod_coe_sort (fun p : ℕ => residueWeight (1/2) (0 : ZMod p) (n : ZMod p) *
      residueWeight (1/2) (-(j : ZMod p)) (n : ZMod p) *
      residueWeight (1/2) ((b : ZMod p)*(c : ZMod p)⁻¹) (n : ZMod p))
  simp_rw [hprod] at hm
  unfold graphEdgeEnvelope graphResidueEnvelope graphEdgePeriod graphEdgeMean
  have hid (n : ℕ) :
      (if b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j then
        (auxiliaryRatio B^(1/2 : ℝ))^3 *
          ∏ p ∈ G, residueWeight (1/2) (0 : ZMod p) (n : ZMod p) *
            residueWeight (1/2) (-(j : ZMod p)) (n : ZMod p) *
            residueWeight (1/2) ((b : ZMod p)*(c : ZMod p)⁻¹) (n : ZMod p)
        else 0) =
      (auxiliaryRatio B^(1/2 : ℝ))^3 *
        ((if b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j then (1 : ℝ) else 0) *
          ∏ p ∈ G, residueWeight (1/2) (0 : ZMod p) (n : ZMod p) *
            residueWeight (1/2) (-(j : ZMod p)) (n : ZMod p) *
            residueWeight (1/2) ((b : ZMod p)*(c : ZMod p)⁻¹) (n : ZMod p)) := by
    split_ifs <;> simp
  simp_rw [show graphGoodPrimes B a b c = G from rfl, hid]
  rw [← mul_sum, mul_div_assoc]
  simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg
    (fun t : ℝ => (auxiliaryRatio B^(1/2 : ℝ))^3*t) hm

theorem graphEdgeEnvelope_average_tendsto {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) (B c : ℕ) (j : ℤ)
    (hj : ∀ p ∈ graphGoodPrimes B a b c, (j : ZMod p) ≠ 0)
    (he : (a : ℤ) = b+j*c) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, graphEdgeEnvelope B a b c j n)/(N : ℝ))
      atTop (𝓝 (graphEdgeMean B a b c)) := by
  let : NeZero (graphEdgePeriod B a b c) :=
    ⟨(graphEdgePeriod_pos (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
  have h := real_periodic_moment_tendsto
    (fun x : ZMod (graphEdgePeriod B a b c) => graphEdgeEnvelope B a b c j x.val) 1
  simpa only [pow_one, graphEdgeEnvelope_natCast hab,
    graphEdgeEnvelope_mean hab B c j hj he] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphEdgeMeanBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem graph_good_lag_ne_zero {B a b c : ℕ} {j : ℤ}
    (hj : j ≠ 0) (hsmall : j.natAbs ≤ auxiliaryCutoff B) :
    ∀ p ∈ graphGoodPrimes B a b c, (j : ZMod p) ≠ 0 := by
  intro p hp hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd j p).mp hz
  have hnat : p ∣ j.natAbs := Int.natCast_dvd.mp hdiv
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hj) hnat
  have hpgt : auxiliaryCutoff B < p := by
    exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
  omega

theorem graph_bad_primes_product_le {B a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∏ p ∈ auxiliaryPrimes B\graphGoodPrimes B a b c, p) ≤ a*b*c := by
  have hprime : ∀ p ∈ auxiliaryPrimes B\graphGoodPrimes B a b c, p.Prime :=
    fun p hp => auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  apply (primeProduct_dvd_iff _ hprime _).mpr
  intro p hp
  have hnot := (mem_sdiff.mp hp).2
  by_cases hpa : p ∣ a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) c
  by_cases hpb : p ∣ b
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb a) c
  by_cases hpc : p ∣ c
  · exact dvd_mul_of_dvd_right hpc (a*b)
  exact False.elim (hnot (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hpa,hpb,hpc⟩))

theorem graphEdgeMean_bound (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      (a : ℝ)*b*c ≤ Real.exp (10*(B : ℝ)) →
        graphEdgeMean B a b c ≤ K/((a : ℝ)*b) := by
  obtain ⟨K,hK,hbound⟩ := graph_three_root_normalization hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro a b c ha hb hc hsize
  let S := auxiliaryPrimes B\graphGoodPrimes B a b c
  have hS : S ⊆ auxiliaryPrimes B := sdiff_subset
  have hprod : (∏ p ∈ S, p : ℕ) ≤ Real.exp (10*(B : ℝ)) := by
    have h := graph_bad_primes_product_le (B := B) ha hb hc
    have h' : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (a : ℝ)*b*c := by exact_mod_cast h
    exact h'.trans hsize
  have hSG : auxiliaryPrimes B\S = graphGoodPrimes B a b c :=
    Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have h := hB S hS hprod
  rw [hSG] at h
  unfold graphEdgeMean
  calc
    _ = ((auxiliaryRatio B^(1/2 : ℝ))^3 *
        ∏ p ∈ graphGoodPrimes B a b c, (1-3/(2*(p : ℝ))))/((a : ℝ)*b) := by ring
    _ ≤ K/((a : ℝ)*b) := div_le_div_of_nonneg_right h (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PositiveArithmeticGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem nonzero_binLabel_correlation_forces_graph
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J₁ : ℕ) (hJ₁ : 0 < J₁) (k₁ : ι → ℕ) (hk₁ : ∀ i, 1 ≤ k₁ i)
    (z₁ : ι → ℂ) (hz₁ : ∀ i, ‖z₁ i‖ = 1)
    (J₂ : ℕ) (hJ₂ : 0 < J₂) (k₂ : κ → ℕ) (hk₂ : ∀ i, 1 ≤ k₂ i)
    (z₂ : κ → ℂ) (hz₂ : ∀ i, ‖z₂ i‖ = 1) (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    {β : ℂ} (hβ : β ≠ 0)
    (hmean : Tendsto (fun N => (∑ n ∈ range N,
      star (movingBinLabel J₁ k₁ z₁ N n) * (movingBinLabel J₂ k₂ z₂ N (n+1)-μ)) /
        (N : ℂ)) atTop (nhds β)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ e : ℝ, 0 < e ∧
      ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ → τ ≤ samplingTau →
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
          ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
            e ≤ arithmeticOffDiagonalGraph B L τ C (amplificationMultiplier B) (s N)
              (fun n => movingBinLabel J₂ k₂ z₂ (s N) n-μ) /
                ((B : ℝ)*amplificationMultiplier B) := by
  let H : ℕ → ℕ → ℂ := fun N n => movingBinLabel J₂ k₂ z₂ N (n+1)-μ
  have hH : ∀ N n, ‖H N n‖ ≤ 2 := fun N n =>
    norm_centered_binLabel_le_two (fun i => primeBin (N : ℝ) J₂ (k₂ i)) z₂ hz₂ μ hμ (n+1)
  obtain ⟨s,hs,e,he,hE⟩ := nonzero_binLabel_correlation_forces_energy
    hFord hSD hM hMP J₁ hJ₁ k₁ hk₁ z₁ hz₁ H hH hβ hmean
  refine ⟨s,hs,e/2,half_pos he,?_⟩
  intro L τ hL hτ hτsmall
  obtain ⟨C₀,hC₀,hC⟩ := hE L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hCC
  have hOff := positive_offDiagonal_of_energy hFord hM hL hτ.le hτsmall C H hH s hs he (hC C hCC)
  filter_upwards [hOff,amplificationMultiplier_le_cutoff] with B hB hT
  have hgraph := centered_binLabel_offDiagonal_graph J₂ hJ₂ k₂ hk₂ z₂ μ B L τ C
    (amplificationMultiplier B) hT
  filter_upwards [hB,hs.tendsto_atTop.eventually hgraph] with N hN hGN
  change e/2 ≤ firstFormOffDiagonal B L τ C (amplificationOuterWeight B)
    (amplificationInnerWeight (amplificationMultiplier B))
    (fun m => movingBinLabel J₂ k₂ z₂ (s N) (m+1)-μ) (s N) / _ at hN
  rwa [hGN] at hN

end JointDickman

end OAI

end
