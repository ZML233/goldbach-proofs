import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterEuler
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseFeatureBounds

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/WeightedGeometricCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ArithmeticFunction.Moebius

theorem weighted_geometric_coefficient_law_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) {M M₀ D₀ R : ℝ}
    (hR : 0 ≤ R)
    (hM0 : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, |w₁ x| ≤ M) (hw₂ : ∀ x, |w₂ x| ≤ M)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℝ, 0 < T → η*T ≤ B → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      T*‖weightedGeometricSmallArcSum B j Q a b T t S r g h w₁ w₂ w-
        geometricFullArcSum B j Q a b T t S (fun k => r k*d k) g h w₁ w₂ w‖ ≤ ε B := by
  obtain ⟨c,hc,hcpos,H,K,C,C₁,C₂,hK,hC,hC₁,hC₂,he⟩ :=
    endpoint_fullArc_coefficient_law hSD hSW hM hMP ha hab hl hlu
  obtain ⟨D,L,hD,_,hden⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  let A := K*u*(2*M₀+(D₀+2*Real.pi*M₀)*(u-l))
  let G := D*(∫ ξ : ℝ, |ξ|^10*‖testFourierTransform w ξ‖)
  let Cerror := (C₂*M^2)*(A+C*M₀)+2*(C₁*M)^2*G/η
  have hA : 0 ≤ A := by dsimp [A]; have hu := hl.trans_le hlu; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hCerror : 0 ≤ Cerror := by dsimp [Cerror]; positivity
  let ε := fun B : ℕ => ((8/(5*t)+1)*(R*Cerror))*(B : ℝ)^((-(3/2 : ℝ))+1)
  refine ⟨c,hc,hcpos,H,ε,geometric_box_error_vanishing ht (by norm_num),?_⟩
  filter_upwards [he,hden,eventually_ge_atTop 1] with B heB hdenB hB
  intro T hT hscale S hbox hlog r hr j _ Q g h hg hh
  dsimp only
  let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
  let I := fun k : ℤ => ∫ θ in smallMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ
  let P := fun k : ℤ => fullSmallMajorArcModel B j (Real.exp ((k : ℝ)*t)/T) Q
    (fun θ => endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
      endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ))
    (fun ξ => (d k : ℂ)*testFourierTransform w ξ) (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))
  let E := fun k : ℤ => (B : ℂ)*(I k-P k)
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hBr
  have hN (k : ℤ) : T*(Real.exp ((k : ℝ)*t)/T) = Real.exp ((k : ℝ)*t) := by field_simp
  have hlocal : ∀ k ∈ S, T*‖E k‖ ≤ Cerror*(B : ℝ)^(-(3/2 : ℝ)) := by
    intro k hk
    have hdk : |d k| ≤ D := by
      apply hdenB.1
      apply (le_div_iff₀ hBpos).mpr
      nlinarith [(hlog k hk).1]
    have hNk : Real.log (T*(Real.exp ((k : ℝ)*t)/T)) ∈
        Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) := by
      rw [hN,Real.log_exp]
      exact hbox k hk
    have hh := heB T (Real.exp ((k : ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk) hNk j Q g h hg hh w₁ w₂ w w' M M₀ D₀ hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
    simp only [hN,Nat.cast_pow] at hh
    have hraw : ‖I k-P k‖ ≤ (Real.exp ((k : ℝ)*t)/T)*
        (A*(B : ℝ)^(-50 : ℝ)+(C*M₀)/B)*((C₂*M^2)*(B : ℝ)^(-(3/2 : ℝ))/(T*(Real.exp ((k : ℝ)*t)/T)))+
        (B : ℝ)^12*((B : ℝ)^12+1)*((C₁*M/B)^2*(((B : ℝ)^13)^10)⁻¹*G) := by
      rw [hN]
      refine hh.trans ?_
      apply add_le_add le_rfl
      have hmul := mul_le_mul_of_nonneg_left hdk (show 0 ≤
        (B : ℝ)^12*((B : ℝ)^12+1)*(C₁*M/B)^2*(((B : ℝ)^13)^10)⁻¹*
          (∫ ξ : ℝ, |ξ|^10*‖testFourierTransform w ξ‖) by positivity)
      convert hmul using 1 <;> dsimp [d,G] <;> ring
    have hh' := coefficient_arc_error_scale hBr hT (div_pos (Real.exp_pos _) hT) hη hscale
      hA (mul_nonneg hC hM₀) (mul_nonneg hC₂ (sq_nonneg M)) (mul_nonneg hC₁ hM0) hG hraw
    simpa only [E,norm_mul,Complex.norm_natCast,mul_assoc,Cerror] using hh'
  have hweighted : ∀ k ∈ S, T*‖(r k : ℂ)*E k‖ ≤ (R*Cerror)*(B : ℝ)^(-(3/2 : ℝ)) := by
    intro k hk
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ = |r k| *(T*‖E k‖) := by ring
      _ ≤ R*(Cerror*(B : ℝ)^(-(3/2 : ℝ))) :=
        mul_le_mul (hr k hk) (hlocal k hk) (by positivity) hR
      _ = _ := by ring
  have hsum := geometric_box_error_sum hB ht S hbox (fun k => (r k : ℂ)*E k)
    hT.le (mul_nonneg hR hCerror) hweighted
  rw [weightedGeometricSmallArcSum_sub_model]
  exact hsum

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortLengthComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs

lemma norm_short_sum_le (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ ≤ H + 1 := by
  calc
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => hf n)
    _ = ((Ioc ⌊x⌋₊ ⌊x + H⌋₊).card : ℝ) := by simp
    _ ≤ _ := mellin_short_interval_card_le hx hH

lemma norm_short_sum_length_difference (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H K : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) (hHK : H ≤ K) :
    ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊x + K⌋₊, f n) -
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ ≤ K - H + 1 := by
  have hab : ⌊x⌋₊ ≤ ⌊x + H⌋₊ := Nat.floor_mono (by linarith)
  have hbc : ⌊x + H⌋₊ ≤ ⌊x + K⌋₊ := Nat.floor_mono (by linarith)
  have hsub : Ioc ⌊x⌋₊ ⌊x + H⌋₊ ⊆ Ioc ⌊x⌋₊ ⌊x + K⌋₊ :=
    fun _ hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hbc⟩
  have hset : Ioc ⌊x⌋₊ ⌊x + K⌋₊ \ Ioc ⌊x⌋₊ ⌊x + H⌋₊ =
      Ioc ⌊x + H⌋₊ ⌊x + K⌋₊ := by
    ext n
    simp only [mem_sdiff, mem_Ioc]
    omega
  rw [← sum_sdiff hsub, add_sub_cancel_right, hset]
  have he : x + H + (K - H) = x + K := by ring
  simpa only [he] using norm_short_sum_le f hf (by linarith : 0 ≤ x + H)
    (sub_nonneg.mpr hHK)

lemma norm_shortAverage_le_two (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 1 ≤ H) : ‖complexShortAverage f H x‖ ≤ 2 := by
  have hH0 : 0 < H := by linarith
  rw [complexShortAverage, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH0]
  apply (div_le_iff₀ hH0).mpr
  exact (norm_short_sum_le f hf hx hH0.le).trans (by linarith)

theorem shortAverage_length_difference (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H K : ℝ} (hx : 0 ≤ x) (hH : 1 ≤ H) (hHK : H ≤ K) :
    ‖complexShortAverage f H x - complexShortAverage f K x‖ ≤
      3 * (K - H + 1) / H := by
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := hH0.trans_le hHK
  let S := ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n
  let T := ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + K⌋₊, f n
  have he : complexShortAverage f H x - complexShortAverage f K x =
      (S - T) / (H : ℂ) + (((K - H) / H : ℝ) : ℂ) * complexShortAverage f K x := by
    dsimp [S, T, complexShortAverage]
    push_cast
    field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hH0.ne',
      show (K : ℂ) ≠ 0 by exact_mod_cast hK0.ne']
    ring
  have htail : ‖S - T‖ ≤ K - H + 1 := by
    rw [norm_sub_rev]
    exact norm_short_sum_length_difference f hf hx hH0.le hHK
  have hcoef : 0 ≤ (K - H) / H := div_nonneg (sub_nonneg.mpr hHK) hH0.le
  rw [he]
  calc
    _ ≤ ‖(S - T) / (H : ℂ)‖ +
        ‖(((K - H) / H : ℝ) : ℂ) * complexShortAverage f K x‖ := norm_add_le _ _
    _ = ‖S - T‖ / H + ((K - H) / H) * ‖complexShortAverage f K x‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hH0, Real.norm_eq_abs, abs_of_nonneg hcoef]
    _ ≤ (K - H + 1) / H + ((K - H) / H) * 2 :=
      (add_le_add) (div_le_div_of_nonneg_right htail hH0.le)
        (mul_le_mul_of_nonneg_left (norm_shortAverage_le_two f hf hx (hH.trans hHK)) hcoef)
    _ = (3 * (K - H) + 1) / H := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hH0.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseCoefficientVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem primeCoarseCoefficient_sub (m B : ℕ)
    (K L : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (a b : Fin m) :
    primeCoarseCoefficient m B K a b-primeCoarseCoefficient m B L a b =
      primeCoarseCoefficient m B (fun i j => K i j-L i j) a b := by
  simp only [primeCoarseCoefficient,groupedKernelCoefficient,sum_sub_distrib,mul_sub]

theorem geometricWindowKernel_sub (m B : ℕ) (t L U : ℝ) (S : Finset ℤ)
    (V W : ℤ → Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (i j : Fin (channelFineCount m B)) :
    geometricWindowKernel m B t L U S V i j-geometricWindowKernel m B t L U S W i j =
      geometricWindowKernel m B t L U S (fun k i j => V k i j-W k i j) i j := by
  unfold geometricWindowKernel
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  split_ifs <;> ring

theorem geometric_coarseCoefficient_bound {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {t L U D : ℝ} (ht : 0 < t) (hLU : L ≤ U) (hD : 0 ≤ D)
    (S : Finset ℤ)
    (V : ℤ → Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (hV : ∀ k ∈ S, ∀ i j, |V k i j| ≤ D) (a b : Fin m) :
    |primeCoarseCoefficient m B (geometricWindowKernel m B t L U S V) a b| ≤
      channelMesh m*(2*(((1+U-L)/t+1)*D)*(U-L+2)) := by
  have hBpos : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hwidth : 0 ≤ U-L+1 := by linarith
  have hoverlap : 0 ≤ (1+U-L)/t+1 := by
    apply add_nonneg _ zero_le_one
    exact div_nonneg (by linarith) ht.le
  have hM : 0 ≤ ((1+U-L)/t+1)*D := mul_nonneg hoverlap hD
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 :=
    (channelMesh_scale_bound hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : -(1/10 : ℝ) ≤ 0))
  obtain ⟨hheight,hsupp⟩ := geometricWindowKernel_bounds hm hB ht hLU hD S V hV
  have hr := (fineGridKernel_schur (channelFineCount_pos hm hBpos) _ hBr hwidth hM hmesh hheight hsupp).1
  apply primeCoarseCoefficient_bound hm hBpos _ _ a b
  intro i
  convert hr i using 1
  ring

theorem geometric_coarseCoefficient_difference {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {t L U D : ℝ} (ht : 0 < t) (hLU : L ≤ U) (hD : 0 ≤ D)
    (S : Finset ℤ)
    (V W : ℤ → Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (hV : ∀ k ∈ S, ∀ i j, i ∈ geometricHistogramWindow m B t L U k →
      j ∈ geometricHistogramWindow m B t L U k → |V k i j-W k i j| ≤ D)
    (a b : Fin m) :
    |primeCoarseCoefficient m B (geometricWindowKernel m B t L U S V) a b-
      primeCoarseCoefficient m B (geometricWindowKernel m B t L U S W) a b| ≤
      channelMesh m*(2*(((1+U-L)/t+1)*D)*(U-L+2)) := by
  let Z := fun k i j => if i ∈ geometricHistogramWindow m B t L U k ∧
    j ∈ geometricHistogramWindow m B t L U k then V k i j-W k i j else 0
  have hZ : ∀ k ∈ S, ∀ i j, |Z k i j| ≤ D := by
    intro k hk i j
    by_cases hh : i ∈ geometricHistogramWindow m B t L U k ∧ j ∈ geometricHistogramWindow m B t L U k
    · simpa [Z,hh] using hV k hk i j hh.1 hh.2
    · simpa [Z,hh] using hD
  rw [primeCoarseCoefficient_sub]
  have he : (fun i j => geometricWindowKernel m B t L U S V i j-
      geometricWindowKernel m B t L U S W i j) = geometricWindowKernel m B t L U S Z := by
    funext i j
    rw [geometricWindowKernel_sub]
    unfold geometricWindowKernel
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [Z]
    split_ifs <;> rfl
  rw [he]
  exact geometric_coarseCoefficient_bound hm hB ht hLU hD S Z hZ a b

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/GraphLagMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def arithmeticLagMass (B L : ℕ) (τ C : ℝ) (T N : ℕ) (j : ℤ) : ℝ :=
  (∑ i ∈ arithmeticGraphTriples B T, if graphTripleLag i = j then
    ∑ n ∈ graphTripleEdges N i, graphTripleWeight B L τ C T i n else 0)/(N : ℝ)

noncomputable def graphLagMajorant (B T N : ℕ) (j : ℤ) : ℝ :=
  (∑ i ∈ coprimeGraphTriples B T j,
    (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
      coefficientWeight B (∏ p ∈ i.2.2, p)) *
    ∑ n ∈ range (2*T*N), graphEdgeEnvelope B (∏ p ∈ i.2.1, p)
      (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p) j n)/(N : ℝ)

theorem arithmeticLagMass_supported {B L T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (τ C : ℝ) (N : ℕ) (j : ℤ) :
    arithmeticLagMass B L τ C T N j =
      (∑ i ∈ coprimeGraphTriples B T j, ∑ n ∈ graphTripleEdges N i,
        graphTripleWeight B L τ C T i n)/(N : ℝ) := by
  classical
  unfold arithmeticLagMass
  congr 1
  have hsub : coprimeGraphTriples B T j ⊆ arithmeticGraphTriples B T :=
    (filter_subset _ _).trans (filter_subset _ _)
  calc
    _ = ∑ i ∈ coprimeGraphTriples B T j, if graphTripleLag i = j then
        ∑ n ∈ graphTripleEdges N i, graphTripleWeight B L τ C T i n else 0 := by
      symm
      apply sum_subset hsub
      intro i hi hni
      by_cases hj : graphTripleLag i = j
      · rw [ite_eq_left hj]
        apply sum_eq_zero
        intro n hn
        by_contra hw
        exact hni (mem_filter.mpr ⟨graphTripleWeight_nonzero_supported hB hT τ C hi hj hw,
          graphTriple_edge_coprime hi hn⟩)
      · exact ite_eq_right hj
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      exact ite_eq_left (mem_filter.mp (mem_filter.mp hi).1).2.1

theorem arithmeticLagMass_le_majorant {B L T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (τ C : ℝ) (N : ℕ) (j : ℤ) :
    arithmeticLagMass B L τ C T N j ≤ graphLagMajorant B T N j := by
  classical
  rw [arithmeticLagMass_supported hB hT]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply sum_le_sum
  intro i hi
  have hi' := (mem_filter.mp (mem_filter.mp hi).1).1
  have hlag := (mem_filter.mp (mem_filter.mp hi).1).2.1
  have hs := graphTriple_subsets hi'
  have hp (D : Finset ℕ) (hD : D ⊆ auxiliaryPrimes B) : 0 < ∏ p ∈ D, p :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hD hp)).pos)
  have hg := (mem_filter.mp hi').2
  have he := hg.2.2.2.1
  have hcop := hg.2.2.2.2
  change ((∏ p ∈ i.2.1, p : ℕ) : ℤ)-(∏ p ∈ i.2.2, p : ℕ) =
    graphTripleLag i*(∏ p ∈ i.1, p : ℕ) at he
  change (∏ p ∈ i.2.1, p).Coprime (graphTripleLag i).natAbs at hcop
  rw [hlag] at he hcop
  have h := graphPair_mass_le_prefix (B := B) (L := L) (T := T) τ C
    (amplificationOuterWeight B) (fun _ => amplificationBump_bounds _)
    (hp _ hs.2.1) (hp _ hs.2.2) (hp _ hs.1) he hcop N
  simpa only [graphTripleWeight, graphTripleEdges, hlag] using h

noncomputable def graphLagMean (B T : ℕ) (j : ℤ) : ℝ :=
  ∑ i ∈ coprimeGraphTriples B T j,
    (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
      coefficientWeight B (∏ p ∈ i.2.2, p)) * (2*(T : ℝ)) *
    graphEdgeMean B (∏ p ∈ i.2.1, p) (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p)

theorem graphLagMajorant_tendsto {B T : ℕ} (hT : 0 < T) {j : ℤ}
    (hj : j ≠ 0) (hsmall : j.natAbs ≤ auxiliaryCutoff B) :
    Tendsto (fun N => graphLagMajorant B T N j) atTop (𝓝 (graphLagMean B T j)) := by
  classical
  simp only [graphLagMajorant, sum_div, graphLagMean]
  apply tendsto_finsetSum
  intro i hi
  have hi' := (mem_filter.mp (mem_filter.mp hi).1).1
  have hlag := (mem_filter.mp (mem_filter.mp hi).1).2.1
  have hs := graphTriple_subsets hi'
  have hp (D : Finset ℕ) (hD : D ⊆ auxiliaryPrimes B) : 0 < ∏ p ∈ D, p :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hD hp)).pos)
  let : NeZero (∏ p ∈ i.2.1, p) := ⟨(hp _ hs.2.1).ne'⟩
  let : NeZero (∏ p ∈ i.2.2, p) := ⟨(hp _ hs.2.2).ne'⟩
  have hg := (mem_filter.mp hi').2
  have he := hg.2.2.2.1
  have hcop := hg.2.2.2.2
  change ((∏ p ∈ i.2.1, p : ℕ) : ℤ)-(∏ p ∈ i.2.2, p : ℕ) =
    graphTripleLag i*(∏ p ∈ i.1, p : ℕ) at he
  change (∏ p ∈ i.2.1, p).Coprime (graphTripleLag i).natAbs at hcop
  rw [hlag] at he hcop
  have hab := divisor_edge_coprime (mem_filter.mp hi).2 hcop he
  have he' : ((∏ p ∈ i.2.1, p : ℕ) : ℤ) =
      (∏ p ∈ i.2.2, p : ℕ)+j*(∏ p ∈ i.1, p : ℕ) := by linarith
  exact graphPair_majorant_tendsto hT hab B _ j (graph_good_lag_ne_zero hj hsmall) he'

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PositiveLagMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem graphLagMean_positive_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T j : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      graphLagMean B T (j : ℤ) ≤ K*(B : ℝ)*singularFactor 24 j := by
  obtain ⟨K₁,hK₁,hmean⟩ := graphEdgeMean_bound hM
  obtain ⟨K₂,hK₂,hcoeff⟩ := graphTriple_harmonic_bound hFord hM
  refine ⟨2*K₁*K₂, by positivity, ?_⟩
  filter_upwards [hmean,hcoeff,graphTriple_size_bound] with B hB hC hsize
  intro T j hT hTs hj
  let w (i : GraphCoefficientTriple) :=
    (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
      coefficientWeight B (∏ p ∈ i.2.2, p)) /
        (((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ))
  have hw (i : GraphCoefficientTriple) : 0 ≤ w i := by
    dsimp [w]
    exact div_nonneg (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B _)
      (coefficientWeight_nonneg B _)) (coefficientWeight_nonneg B _)) (by positivity)
  have hsum : (∑ i ∈ coprimeGraphTriples B T (j : ℤ), w i) ≤
      K₂*(B : ℝ)/(T : ℝ)*singularFactor 24 j := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans
    exact hC T j hT hTs hj
  calc
    _ ≤ ∑ i ∈ coprimeGraphTriples B T (j : ℤ), (2*(T : ℝ)*K₁)*w i := by
      apply sum_le_sum
      intro i hi
      have his := (mem_filter.mp hi).1
      have hs := graphTriple_subsets (mem_filter.mp his).1
      have hp (D : Finset ℕ) (hD : D ⊆ auxiliaryPrimes B) : 0 < ∏ p ∈ D, p :=
        prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hD hp)).pos)
      have he := hB _ _ _ (hp _ hs.2.1) (hp _ hs.2.2) (hp _ hs.1)
        (hsize T hT hTs (j : ℤ) i his)
      have hmul := mul_le_mul_of_nonneg_left he
        (show 0 ≤ (coefficientWeight B (∏ p ∈ i.1, p) *
          coefficientWeight B (∏ p ∈ i.2.1, p) * coefficientWeight B (∏ p ∈ i.2.2, p)) *
            (2*(T : ℝ)) from mul_nonneg
              (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B _)
                (coefficientWeight_nonneg B _)) (coefficientWeight_nonneg B _)) (by positivity))
      convert hmul using 1; dsimp [w]; ring
    _ = (2*(T : ℝ)*K₁) * ∑ i ∈ coprimeGraphTriples B T (j : ℤ), w i := (mul_sum _ _ _).symm
    _ ≤ (2*(T : ℝ)*K₁) * (K₂*(B : ℝ)/(T : ℝ)*singularFactor 24 j) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2*K₁*K₂)*(B : ℝ)*singularFactor 24 j := by
      have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp


theorem arithmeticLagMass_positive_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T j : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      j ≤ auxiliaryCutoff B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, ∀ τ C : ℝ,
        arithmeticLagMass B L τ C T N (j : ℤ) ≤
          K*(B : ℝ)*singularFactor 24 j+ε := by
  obtain ⟨K,hK,hmean⟩ := graphLagMean_positive_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hmean,eventually_gt_atTop 0] with B hB hB0
  intro T j hT hTs hj hjB ε hε
  have ht := graphLagMajorant_tendsto (B := B) hT
    (by exact_mod_cast hj : (j : ℤ) ≠ 0) (by simpa only [Int.natAbs_natCast] using hjB)
  have hb := hB T j hT hTs hj
  filter_upwards [ht.eventually (Iio_mem_nhds (show graphLagMean B T (j : ℤ) <
    K*(B : ℝ)*singularFactor 24 j+ε by linarith))] with N hN
  intro L τ C
  exact (arithmeticLagMass_le_majorant hB0 hT τ C N (j : ℤ)).trans hN.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/GraphLagSwap.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

def graphTripleSwap (i : GraphCoefficientTriple) : GraphCoefficientTriple :=
  (i.1,i.2.2,i.2.1)

theorem graphTripleSwap_involutive : Function.Involutive graphTripleSwap := fun _ => rfl

theorem divisor_lag_coprime_swap {a b c : ℕ} {j : ℤ}
    (he : (a : ℤ)-b = j*c) (ha : a.Coprime j.natAbs) : b.Coprime j.natAbs := by
  apply Nat.coprime_of_dvd'
  intro p _ hpb hpj
  have hpj' : (p : ℤ) ∣ j := Int.natCast_dvd.mpr hpj
  have hpb' : (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hpb
  have hd := dvd_add hpb' (dvd_mul_of_dvd_left hpj' (c : ℤ))
  have hpa' : (p : ℤ) ∣ (a : ℤ) := by
    have hae : (a : ℤ) = b+j*c := by linarith
    rwa [← hae] at hd
  have hpa : p ∣ a := by exact_mod_cast hpa'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes ha hpa hpj)

theorem graphTripleSwap_lag {B T : ℕ} {i : GraphCoefficientTriple}
    (hi : i ∈ arithmeticGraphTriples B T) :
    graphTripleLag (graphTripleSwap i) = -graphTripleLag i := by
  classical
  have hs := graphTriple_subsets hi
  have hc : (∏ p ∈ i.1, p : ℕ) ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => (auxiliaryPrimes_prime B p (hs.1 hp)).ne_zero)
  have he := (mem_filter.mp hi).2.2.2.2.1
  change ((∏ p ∈ i.2.1, p : ℕ) : ℤ)-(∏ p ∈ i.2.2, p : ℕ) =
    graphTripleLag i*(∏ p ∈ i.1, p : ℕ) at he
  have hflip : ((∏ p ∈ i.2.2, p : ℕ) : ℤ)-(∏ p ∈ i.2.1, p : ℕ) =
      (-graphTripleLag i)*(∏ p ∈ i.1, p : ℕ) := by linarith
  change (((∏ p ∈ i.2.2, p : ℕ) : ℤ)-(∏ p ∈ i.2.1, p : ℕ)) /
      (∏ p ∈ i.1, p : ℕ) = -graphTripleLag i
  rw [hflip, Int.mul_ediv_cancel _ (by exact_mod_cast hc)]

theorem graphTripleSwap_mem {B T : ℕ} {i : GraphCoefficientTriple}
    (hi : i ∈ arithmeticGraphTriples B T) : graphTripleSwap i ∈ arithmeticGraphTriples B T := by
  classical
  have hs := graphTriple_subsets hi
  have hg := (mem_filter.mp hi).2
  have hlag := graphTripleSwap_lag hi
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powerset.mpr hs.1,
    mem_product.mpr ⟨mem_powerset.mpr hs.2.2,mem_powerset.mpr hs.2.1⟩⟩,?_⟩
  change i.2.2 ≠ i.2.1 ∧ graphTripleLag (graphTripleSwap i) ≠ 0 ∧
    (graphTripleLag (graphTripleSwap i)).natAbs < T ∧
    ((∏ p ∈ i.2.2, p : ℕ) : ℤ)-(∏ p ∈ i.2.1, p : ℕ) =
      graphTripleLag (graphTripleSwap i)*(∏ p ∈ i.1, p : ℕ) ∧
    (∏ p ∈ i.2.2, p).Coprime (graphTripleLag (graphTripleSwap i)).natAbs
  rw [hlag, Int.natAbs_neg, neg_ne_zero]
  refine ⟨Ne.symm hg.1,hg.2.1,hg.2.2.1,?_,?_⟩
  · have he := hg.2.2.2.1
    change ((∏ p ∈ i.2.1, p : ℕ) : ℤ)-(∏ p ∈ i.2.2, p : ℕ) =
      graphTripleLag i*(∏ p ∈ i.1, p : ℕ) at he
    linarith
  · exact divisor_lag_coprime_swap hg.2.2.2.1 hg.2.2.2.2

theorem graphTripleSwap_supported {B T : ℕ} {i : GraphCoefficientTriple} {j : ℤ}
    (hi : i ∈ supportedGraphTriples B T j) :
    graphTripleSwap i ∈ supportedGraphTriples B T (-j) := by
  classical
  have h := mem_filter.mp hi
  apply mem_filter.mpr
  refine ⟨graphTripleSwap_mem h.1,?_,h.2.2.2,h.2.2.1⟩
  rw [graphTripleSwap_lag h.1,h.2.1]

theorem graphTriple_harmonic_neg (B T : ℕ) (j : ℤ) :
    (∑ i ∈ supportedGraphTriples B T (-j),
      (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
        coefficientWeight B (∏ p ∈ i.2.2, p)) /
          (((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ))) =
    (∑ i ∈ supportedGraphTriples B T j,
      (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
        coefficientWeight B (∏ p ∈ i.2.2, p)) /
          (((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ))) := by
  classical
  apply sum_bij (fun i _ => graphTripleSwap i)
  · intro i hi
    simpa only [neg_neg] using graphTripleSwap_supported hi
  · intro i _ k _ hik
    exact graphTripleSwap_involutive.injective hik
  · intro i hi
    exact ⟨graphTripleSwap i,graphTripleSwap_supported hi,graphTripleSwap_involutive i⟩
  · intro i _
    simp only [graphTripleSwap]
    ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SignedLagMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem graphTriple_harmonic_signed_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℕ, ∀ j : ℤ, 0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      (∑ i ∈ supportedGraphTriples B T j,
        (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
          coefficientWeight B (∏ p ∈ i.2.2, p)) /
            (((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ))) ≤
        C*(B : ℝ)/(T : ℝ)*singularFactor 24 j.natAbs := by
  obtain ⟨C,hC,hbound⟩ := graphTriple_harmonic_bound hFord hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hB
  intro T j hT hTs hj
  have h := hB T j.natAbs hT hTs (Int.natAbs_ne_zero.mpr hj)
  by_cases hj0 : 0 ≤ j
  · have he : (j.natAbs : ℤ) = j := by rw [Int.natCast_natAbs, abs_of_nonneg hj0]
    simpa only [he] using h
  · have he : -(j.natAbs : ℤ) = j := by
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hj0), neg_neg]
    simpa only [he] using (graphTriple_harmonic_neg B T (j.natAbs : ℤ)).trans_le h

theorem graphLagMean_signed_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ, ∀ j : ℤ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      graphLagMean B T j ≤ K*(B : ℝ)*singularFactor 24 j.natAbs := by
  obtain ⟨K₁,hK₁,hmean⟩ := graphEdgeMean_bound hM
  obtain ⟨K₂,hK₂,hcoeff⟩ := graphTriple_harmonic_signed_bound hFord hM
  refine ⟨2*K₁*K₂, by positivity, ?_⟩
  filter_upwards [hmean,hcoeff,graphTriple_size_bound] with B hB hC hsize
  intro T j hT hTs hj
  let w (i : GraphCoefficientTriple) :=
    (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
      coefficientWeight B (∏ p ∈ i.2.2, p)) /
        (((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ))
  have hw (i : GraphCoefficientTriple) : 0 ≤ w i := by
    dsimp [w]
    exact div_nonneg (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B _)
      (coefficientWeight_nonneg B _)) (coefficientWeight_nonneg B _)) (by positivity)
  have hsum : (∑ i ∈ coprimeGraphTriples B T j, w i) ≤
      K₂*(B : ℝ)/(T : ℝ)*singularFactor 24 j.natAbs := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans
    exact hC T j hT hTs hj
  calc
    _ ≤ ∑ i ∈ coprimeGraphTriples B T j, (2*(T : ℝ)*K₁)*w i := by
      apply sum_le_sum
      intro i hi
      have his := (mem_filter.mp hi).1
      have hs := graphTriple_subsets (mem_filter.mp his).1
      have hp (D : Finset ℕ) (hD : D ⊆ auxiliaryPrimes B) : 0 < ∏ p ∈ D, p :=
        prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hD hp)).pos)
      have he := hB _ _ _ (hp _ hs.2.1) (hp _ hs.2.2) (hp _ hs.1)
        (hsize T hT hTs j i his)
      have hmul := mul_le_mul_of_nonneg_left he
        (show 0 ≤ (coefficientWeight B (∏ p ∈ i.1, p) *
          coefficientWeight B (∏ p ∈ i.2.1, p) * coefficientWeight B (∏ p ∈ i.2.2, p)) *
            (2*(T : ℝ)) from mul_nonneg
              (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B _)
                (coefficientWeight_nonneg B _)) (coefficientWeight_nonneg B _)) (by positivity))
      convert hmul using 1; dsimp [w]; ring
    _ = (2*(T : ℝ)*K₁) * ∑ i ∈ coprimeGraphTriples B T j, w i := (mul_sum _ _ _).symm
    _ ≤ (2*(T : ℝ)*K₁) * (K₂*(B : ℝ)/(T : ℝ)*singularFactor 24 j.natAbs) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2*K₁*K₂)*(B : ℝ)*singularFactor 24 j.natAbs := by
      have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp


theorem arithmeticLagMass_signed_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ, ∀ j : ℤ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      j.natAbs ≤ auxiliaryCutoff B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, ∀ τ C : ℝ,
        arithmeticLagMass B L τ C T N j ≤
          K*(B : ℝ)*singularFactor 24 j.natAbs+ε := by
  obtain ⟨K,hK,hmean⟩ := graphLagMean_signed_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hmean,eventually_gt_atTop 0] with B hB hB0
  intro T j hT hTs hj hjB ε hε
  have ht := graphLagMajorant_tendsto (B := B) hT
    hj hjB
  have hb := hB T j hT hTs hj
  filter_upwards [ht.eventually (Iio_mem_nhds (show graphLagMean B T j <
    K*(B : ℝ)*singularFactor 24 j.natAbs+ε by linarith))] with N hN
  intro L τ C
  exact (arithmeticLagMass_le_majorant hB0 hT τ C N j).trans hN.le

end JointDickman

end OAI

end
