import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingLagSmoothing
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BaseCandidateMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteSmoothedMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingOriginParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseCountingRows.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem coarse_counting_row_energy
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) (b₀ : Fin m) {η : ℝ} (hη : 0 < η)
    {q : ℕ} [NeZero q] (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (a b : Fin m) (σ : ℕ → ℝ) (U : ℕ → ℕ), (∀ u, |σ u| ≤ 3) →
      (∀ u, 0 < U u ∧ U u ≤ T B) → ∀ v : ℕ, v ≤ M B →
      let g := fun k =>
        (binLabel (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ k-μ)*
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b₀) k : ℂ)
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖∑ j ∈ range (T B+1),
          ((cutLagWeight (H B) (U u) (fun k =>
            countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ)) j : ℝ) : ℂ)*
              (F (j : ZMod q) : ℂ)*g (u+v+j)‖^2) < ε := by
  obtain ⟨C,hC,hsmooth⟩ := counting_lag_upper_smoothing hM hMP P d hm c hc D hη
  obtain ⟨V,hV,hweight⟩ := counting_lag_upper_weight_bound hM hMP P d hm c hc D hη
  let G : ℝ := 2/channelMesh m
  have hG : 0 < G := div_pos (by norm_num) (channelMesh_pos hm)
  have hW : 0 ≤ W := (abs_nonneg (F 0)).trans (hF 0)
  let err := fun B => (W*G*C*(q : ℝ))*((R B : ℝ)/(T B : ℝ))
  have herr : Tendsto err atTop (𝓝 0) := by simpa only [mul_zero] using hRT.const_mul (W*G*C*(q : ℝ))
  have herrsq : Tendsto (fun B => 4*(err B)^2) atTop (𝓝 0) := by
    simpa using (herr.pow 2).const_mul 4
  intro ε hε
  let ν := ε/(16*(V*W)^2+1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνsmall : 8*(V*W)^2*ν < ε/2 := by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 16*(V*W)^2+1)).mpr
    nlinarith
  have hshort := coarse_residue_smoothing_energy hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b₀ (q := q) A scale R (fun B => M B+T B) hA hscale hR ν hν
  filter_upwards [hsmooth,hweight,hshort,hvalid,hR.eventually_gt_atTop 0,
    herrsq.eventually (eventually_lt_nhds (half_pos hε))]
    with B hsm hwt hshort hvalidB hRB herrB
  filter_upwards [hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro a b σ U hσ hU v hv g
  let X := A B*scale n
  let I := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let S := range (T B+1)
  let K := fun u => cutLagWeight (H B) (U u) (fun k =>
    countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ))
  let α := fun u j => (K u j : ℂ)*(F (j : ZMod q) : ℂ)
  let β := fun u j => residueSmoothed g q (R B) (u+v+j)
  let f := fun u => ∑ j ∈ S, α u j*g (u+v+j)
  have hg : ∀ k, ‖g k‖ ≤ G := fun k => norm_centered_coarse_weight_le _ ζ hζ μ hμ hm B b₀ k
  have happrox (u : ℕ) (_ : u ∈ I) : ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ err B := by
    have hh := hsm (T B) (H B) (U u) (σ u) hvalidB.1 (hU u).1 (hU u).2 hvalidB.2.1 hvalidB.2.2 (hσ u) a b q (R B) (u+v) F g G W hRB hg hF
    change ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ _ at hh
    exact hh.trans_eq (by dsimp [err]; push_cast; ring)
  have hα (u : ℕ) (_ : u ∈ I) (j : ℕ) (_ : j ∈ S) : ‖α u j‖ ≤ V*W/(T B : ℝ) := by
    dsimp only [α]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul (hwt (T B) (H B) (U u) (σ u) hvalidB.1 hvalidB.2.1 hvalidB.2.2 (hσ u) a b j)
      (hF (j : ZMod q)) (abs_nonneg _) (by positivity : 0 ≤ V/(T B : ℝ))
    exact hh.trans_eq (by ring)
  have hβ (j : ℕ) (hj : j ∈ S) : (1/X)*(∑ u ∈ I, ‖β u j‖^2) ≤ ν := by
    simpa only [β,I,X,Nat.add_assoc] using
      (hn (v+j) (by have hh := mem_range.mp hj; omega)).le
  have hcard : (I.card : ℝ) ≤ 2*X := by
    dsimp only [I]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hh := finite_approximation_square_mean I S f α β hX hcard happrox hα hβ
  change (1/X)*(∑ u ∈ I, ‖f u‖^2) < ε
  apply hh.trans_lt
  have hfac : (S.card : ℝ)^2*(V*W/(T B : ℝ))^2 ≤ 4*(V*W)^2 := by
    simpa only [S,card_range,Nat.cast_add,Nat.cast_one] using succ_card_scaled_square hvalidB.1 (V*W)
  have hmul := mul_le_mul_of_nonneg_right hfac hν.le
  have hbound : 4*(err B)^2+2*(S.card : ℝ)^2*(V*W/(T B : ℝ))^2*ν ≤
      4*(err B)^2+8*(V*W)^2*ν := by nlinarith
  exact hbound.trans_lt (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingForwardRows.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def countingForwardRow (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (z : ℕ → ℂ) (i : Fin M) : ℂ :=
  ∑ k : Fin M, if i < k then
    (countingSiteWithSeries F P m B L T H M τ C c D σ i k
      ⟨coefficientPrimeSet B (u+(i.val+1)),by simp [coefficientPrimeSet]⟩
      ⟨coefficientPrimeSet B (u+(k.val+1)),by simp [coefficientPrimeSet]⟩ : ℂ)*
      star (z (u+(i.val+1)))*z (u+(k.val+1)) else 0

noncomputable def countingTermRow (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (d : Fin 4 →₀ ℕ) (m B T H M u : ℕ) (c : ℕ → ℝ) (D : ℕ) (σ : ℝ)
    (z : ℕ → ℂ) (i : Fin M) (a b : Fin m) : ℂ :=
  ∑ j ∈ range (T+1),
    ((cutLagWeight H (min T (M-i.val)) (fun k =>
      countingTermCoefficient P d m B k c D T σ a b/(k : ℝ)) j : ℝ) : ℂ)*(F j : ℂ)*
    (z (u+(i.val+1)+j)*
      (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B a) (u+(i.val+1)+j) : ℂ))

theorem countingForwardRow_lag (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (z : ℕ → ℂ) (i : Fin M) :
    countingForwardRow F P m B L T H M u τ C c D σ z i =
      ∑ j ∈ range (T+1), if H < j ∧ j < min T (M-i.val) then
        (countingCandidateWithSeries F P m B L j τ C c D T σ
          (coefficientPrimeSet B (u+(i.val+1)))
          (coefficientPrimeSet B (u+(i.val+1)+j)) : ℂ)*
          star (z (u+(i.val+1)))*z (u+(i.val+1)+j) else 0 := by
  rw [← sum_fin_forward_lags i H T]
  unfold countingForwardRow
  apply sum_congr rfl
  intro k _
  by_cases hik : i < k
  · have hn : u+(i.val+1)+(k.val-i.val) = u+(k.val+1) := by
      have hh : i.val < k.val := hik
      omega
    simp only [ite_eq_left hik,countingSiteWithSeries,hn]
    by_cases hj : H < k.val-i.val ∧ k.val-i.val < T
    · simp [hik,hj.1,hj.2]
    · simp [hj]
  · simp [hik]

theorem countingForwardRow_features (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (z : ℕ → ℂ) (i : Fin M) :
    countingForwardRow F P m B L T H M u τ C c D σ z i =
      (independentRootMean B L τ C : ℂ)*
        ∑ d ∈ P.support, ∑ a, ∑ b,
          ((primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m d) B b)
            (u+(i.val+1)) : ℝ) : ℂ)*star (z (u+(i.val+1)))*
            countingTermRow F P d (m d) B T H M u (c d) (D d) σ z i a b := by
  rw [countingForwardRow_lag]
  have hpoint (j : ℕ) :
      (if H < j ∧ j < min T (M-i.val) then
        (countingCandidateWithSeries F P m B L j τ C c D T σ
          (coefficientPrimeSet B (u+(i.val+1)))
          (coefficientPrimeSet B (u+(i.val+1)+j)) : ℂ)*
          star (z (u+(i.val+1)))*z (u+(i.val+1)+j) else 0) =
      (independentRootMean B L τ C : ℂ)*
        ∑ d ∈ P.support, ∑ a, ∑ b,
          ((primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m d) B b)
            (u+(i.val+1)) : ℝ) : ℂ)*star (z (u+(i.val+1)))*
          (((cutLagWeight H (min T (M-i.val)) (fun k =>
            countingTermCoefficient P d (m d) B k (c d) (D d) T σ a b/(k : ℝ)) j : ℝ) : ℂ)*
            (F j : ℂ)*(z (u+(i.val+1)+j)*
              (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m d) B a)
                (u+(i.val+1)+j) : ℂ))) := by
    by_cases hj : H < j ∧ j < min T (M-i.val)
    · rw [ite_eq_left hj,countingCandidateWithSeries_arithmetic F P m B L j τ C c D T σ
        (by omega) (by omega)]
      simp only [cutLagWeight,ite_eq_left hj]
      push_cast
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    · simp only [cutLagWeight,ite_eq_right hj,Complex.ofReal_zero,zero_mul,mul_zero,sum_const_zero]
  simp_rw [hpoint]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← mul_sum]
  rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingFeatureRows.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

abbrev CountingFeatureIndex (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) :=
  Σ d : P.support, Fin (m d.val) × Fin (m d.val)

theorem countingForwardRow_features_flat (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (z : ℕ → ℂ) (i : Fin M) :
    countingForwardRow F P m B L T H M u τ C c D σ z i =
      ∑ e : CountingFeatureIndex P m,
        ((independentRootMean B L τ C : ℂ)*
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m e.1.val) B e.2.2)
            (u+(i.val+1)) : ℂ)*star (z (u+(i.val+1))))*
          countingTermRow F P e.1.val (m e.1.val) B T H M u
            (c e.1.val) (D e.1.val) σ z i e.2.1 e.2.2 := by
  rw [countingForwardRow_features]
  simp only [CountingFeatureIndex,Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [sum_coe_sort P.support (fun d => ∑ a : Fin (m d), ∑ b : Fin (m d),
    ((independentRootMean B L τ C : ℂ)*
      (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m d) B b)
        (u+(i.val+1)) : ℂ)*star (z (u+(i.val+1))))*
      countingTermRow F P d (m d) B T H M u (c d) (D d) σ z i a b)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingForwardEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem counting_forward_row_energy
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η : ℝ} (hη : 0 < η) {q : ℕ} [NeZero q]
    (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hA : ∀ B, 0 < A B) (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    {V : ℝ} (hV : 0 ≤ V) (hroot : ∀ᶠ B in atTop, independentRootMean B L τ C ≤ V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) → ∀ i : Fin (M B),
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖countingForwardRow (fun j => F (j : ZMod q)) P m B L (T B) (H B) (M B) u
          τ C c D (σ u) z i‖^2) < ε := by
  let I := CountingFeatureIndex P m
  let K : ℝ := ∑ e : I, V*(2/channelMesh (m e.1.val))
  have hK : 0 ≤ K := sum_nonneg (fun e _ => mul_nonneg hV (by
    exact div_nonneg (by norm_num) (channelMesh_pos (hm e.1.val)).le))
  intro ε hε
  let ν := ε/((Fintype.card I : ℝ)^2*K^2+1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hsmall : (Fintype.card I : ℝ)^2*K^2*ν < ε := by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card I : ℝ)^2*K^2+1)).mpr
    nlinarith
  have hshort (e : I) := coarse_counting_row_energy hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean P e.1.val (hm e.1.val) (c e.1.val) (hc e.1.val)
    (D e.1.val) e.2.1 hη (q := q) F W hF A scale T H R M hA hscale hR hRT hvalid ν hν
  filter_upwards [eventually_all.mpr hshort,hroot,hvalid] with B hshort hrootB hvalidB
  filter_upwards [eventually_all.mpr hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0]
    with n hn hX
  intro σ hσ i z
  let X := A B*scale n
  let S := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let α := fun u (e : I) => (independentRootMean B L τ C : ℂ)*
    (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m e.1.val) B e.2.2)
      (u+(i.val+1)) : ℂ)*star (z (u+(i.val+1)))
  let β := fun u (e : I) => countingTermRow (fun j => F (j : ZMod q)) P e.1.val
    (m e.1.val) B (T B) (H B) (M B) u (c e.1.val) (D e.1.val) (σ u) z i e.2.1 e.2.2
  have hα (u : ℕ) (_ : u ∈ S) (e : I) (_ : e ∈ univ) : ‖α u e‖ ≤ K := by
    have hb := norm_centered_coarse_weight_le
      (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ hζ μ hμ
      (hm e.1.val) B e.2.2 (u+(i.val+1))
    change ‖z (u+(i.val+1))*
      (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m e.1.val) B e.2.2)
        (u+(i.val+1)) : ℂ)‖ ≤ _ at hb
    rw [norm_mul] at hb
    have hn : ‖α u e‖ ≤ V*(2/channelMesh (m e.1.val)) := by
      dsimp only [α]
      rw [mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (independentRootMean_nonneg B L τ C),norm_mul,norm_star,mul_comm _ ‖z _‖]
      exact mul_le_mul hrootB hb (by positivity) hV
    exact hn.trans (single_le_sum (fun f _ => mul_nonneg hV
      (div_nonneg (by norm_num) (channelMesh_pos (hm f.1.val)).le)) (mem_univ e))
  have hβ (e : I) (_ : e ∈ univ) : (1/X)*(∑ u ∈ S, ‖β u e‖^2) ≤ ν := by
    have hU : 0 < min (T B) (M B-i.val) ∧ min (T B) (M B-i.val) ≤ T B :=
      ⟨lt_min hvalidB.1 (by omega),min_le_left _ _⟩
    simpa only [X,S,β,countingTermRow,Nat.add_assoc] using
      (hn e e.2.1 e.2.2 σ (fun _ => min (T B) (M B-i.val)) hσ (fun _ => hU)
        (i.val+1) (by omega)).le
  have hh := finite_weighted_square_mean S (univ : Finset I) α β hX hα hβ
  simp only [card_univ] at hh
  have heq (u : ℕ) : countingForwardRow (fun j => F (j : ZMod q)) P m B L
      (T B) (H B) (M B) u τ C c D (σ u) z i = ∑ e : I, α u e*β u e :=
    countingForwardRow_features_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp_rw [heq]
  exact hh.trans_lt hsmall

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ForwardQuadraticEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def forwardKernelRow {M : ℕ} (K : Fin M → Fin M → ℝ)
    (z : Fin M → ℂ) (i : Fin M) : ℂ :=
  ∑ k, if i < k then (K i k : ℂ)*star (z i)*z k else 0

theorem complexEnergy_eq_forward_add_star {M : ℕ} (K : Fin M → Fin M → ℝ)
    (hK : ∀ i k, K i k = K k i) (hdiag : ∀ i, K i i = 0) (z : Fin M → ℂ) :
    complexEnergy K z = (∑ i, forwardKernelRow K z i)+star (∑ i, forwardKernelRow K z i) := by
  have hback : star (∑ i, forwardKernelRow K z i) =
      ∑ i, ∑ k, if k < i then (K i k : ℂ)*star (z i)*z k else 0 := by
    simp only [forwardKernelRow,star_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    by_cases h : k < i
    · simp only [ite_eq_left h,star_mul,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
      rw [hK k i]
      ring
    · simp only [ite_eq_right h,star_zero]
  rw [hback]
  simp only [complexEnergy,forwardKernelRow,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h,not_lt_of_ge h.le]
  · simp [hdiag]
  · simp [h,not_lt_of_ge h.le]

theorem normalized_complexEnergy_sq_le_forward {M : ℕ} (hM : 0 < M)
    (K : Fin M → Fin M → ℝ) (hK : ∀ i k, K i k = K k i)
    (hdiag : ∀ i, K i i = 0) (z : Fin M → ℂ) :
    (‖complexEnergy K z‖/(M : ℝ))^2 ≤
      (4/(M : ℝ))*(∑ i, ‖forwardKernelRow K z i‖^2) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : ‖complexEnergy K z‖ ≤ 2*‖∑ i, forwardKernelRow K z i‖ := by
    rw [complexEnergy_eq_forward_add_star K hK hdiag]
    exact (norm_add_le _ _).trans_eq (by rw [norm_star]; ring)
  have hs := finite_weighted_square_bound (univ : Finset (Fin M))
    (fun _ => (1 : ℂ)) (forwardKernelRow K z) (C := 1) (by simp)
  simp only [one_mul,card_univ,Fintype.card_fin,one_pow,mul_one] at hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hMr)).mpr
  field_simp
  nlinarith

theorem symmetric_energy_square_mean {M : ℕ} (hM : 0 < M) (S : Finset ℕ)
    (K : ℕ → Fin M → Fin M → ℝ) (z : ℕ → Fin M → ℂ)
    (hK : ∀ u i k, K u i k = K u k i) (hdiag : ∀ u i, K u i i = 0)
    {X δ : ℝ} (hX : 0 < X)
    (hrow : ∀ i, (1/X)*(∑ u ∈ S, ‖forwardKernelRow (K u) (z u) i‖^2) ≤ δ) :
    (1/X)*(∑ u ∈ S, (‖complexEnergy (K u) (z u)‖/(M : ℝ))^2) ≤ 4*δ := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  calc
    _ ≤ (1/X)*(∑ u ∈ S, (4/(M : ℝ))*∑ i, ‖forwardKernelRow (K u) (z u) i‖^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ =>
        normalized_complexEnergy_sq_le_forward hM (K u) (hK u) (hdiag u) (z u))) (by positivity)
    _ = (4/(M : ℝ))*∑ i, (1/X)*(∑ u ∈ S, ‖forwardKernelRow (K u) (z u) i‖^2) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ (4/(M : ℝ))*∑ _i : Fin M, δ :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hrow i)) (by positivity)
    _ = _ := by simp; field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingPeriodicEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

noncomputable def countingArithmeticKernel (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) : ℝ :=
  countingSiteWithSeries F P m B L T H M τ C c D σ i k
    ⟨coefficientPrimeSet B (u+(i.val+1)),by simp [coefficientPrimeSet]⟩
    ⟨coefficientPrimeSet B (u+(k.val+1)),by simp [coefficientPrimeSet]⟩

theorem countingArithmeticKernel_diag (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ) (i : Fin M) :
    countingArithmeticKernel F P m B L T H M u τ C c D σ i i = 0 := by
  simp only [countingArithmeticKernel,countingSiteWithSeries,lt_self_iff_false,ite_false]

theorem countingArithmeticKernel_symm (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ) (i k : Fin M) :
    countingArithmeticKernel F P m B L T H M u τ C c D σ i k =
      countingArithmeticKernel F P m B L T H M u τ C c D σ k i := by
  rcases lt_trichotomy i k with h | rfl | h
  · simp only [countingArithmeticKernel,countingSiteWithSeries,h,not_lt_of_ge h.le,ite_true,ite_false]
  · rfl
  · simp only [countingArithmeticKernel,countingSiteWithSeries,h,not_lt_of_ge h.le,ite_true,ite_false]

theorem counting_periodic_energy
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η : ℝ} (hη : 0 < η) {q : ℕ} [NeZero q]
    (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hA : ∀ B, 0 < A B) (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop, 0 < M B)
    {V : ℝ} (hV : 0 ≤ V) (hroot : ∀ᶠ B in atTop, independentRootMean B L τ C ≤ V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        (‖complexEnergy (countingArithmeticKernel (fun j => F (j : ZMod q)) P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))‖/(M B : ℝ))^2) < ε := by
  intro ε hε
  have hrows := counting_forward_row_energy hMR hMRT hKMT hM hSD hSW hMP hJ ζ hζ μ hμ
    hmean P m hm c hc D hη F W hF A scale T H R M L τ C hA hscale hR hRT hvalid hV hroot
    (ε/8) (by positivity)
  filter_upwards [hrows,hMpos] with B hB hMB
  filter_upwards [hB,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro σ hσ z
  let S := Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊
  apply (symmetric_energy_square_mean hMB S
    (fun u => countingArithmeticKernel (fun j => F (j : ZMod q)) P m B L
      (T B) (H B) (M B) u τ C c D (σ u))
    (fun u i => z (u+(i.val+1)))
    (fun u i k => countingArithmeticKernel_symm ..)
    (fun u i => countingArithmeticKernel_diag ..) hX
    (fun i => (hn σ hσ i).le)).trans_lt
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/EnergyMeanComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem complexEnergy_sub {ι : Type*} [Fintype ι]
    (K J : ι → ι → ℝ) (z : ι → ℂ) :
    complexEnergy (fun i k => K i k-J i k) z = complexEnergy K z-complexEnergy J z := by
  simp only [complexEnergy,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem normalized_energy_comparison {M : ℕ} (hM : 0 < M)
    (K J : Fin M → Fin M → ℝ) (z : Fin M → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    |(complexEnergy K z).re|/(M : ℝ) ≤ |(complexEnergy J z).re|/(M : ℝ)+
      16*kernelCutNorm (fun i k => K i k-J i k) := by
  have h := complexEnergy_re_cutNorm_le M (fun i k => K i k-J i k) z hz
  rw [complexEnergy_sub,Complex.sub_re] at h
  have ht : |(complexEnergy K z).re| ≤
      |(complexEnergy K z).re-(complexEnergy J z).re|+|(complexEnergy J z).re| := by
    simpa only [sub_add_cancel] using abs_add_le
      ((complexEnergy K z).re-(complexEnergy J z).re) (complexEnergy J z).re
  apply (div_le_div_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ M)).trans
  rw [add_div]
  linarith

theorem finite_norm_mean_of_square {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    {X t δ : ℝ} (hX : 0 < X) (ht : 0 < t) (hcard : (S.card : ℝ) ≤ 2*X)
    (hsquare : (1/X)*(∑ i ∈ S, ‖f i‖^2) ≤ δ) :
    (1/X)*(∑ i ∈ S, ‖f i‖) ≤ 2*t+δ/(4*t) := by
  have hp (i : ι) : ‖f i‖ ≤ t+‖f i‖^2/(4*t) := by
    have hh : ‖f i‖*(4*t) ≤ t*(4*t)+‖f i‖^2 := by
      nlinarith [sq_nonneg (‖f i‖-2*t)]
    have hd := (le_div_iff₀ (by positivity : 0 < 4*t)).mpr hh
    exact hd.trans_eq (by field_simp)
  calc
    _ ≤ (1/X)*(∑ i ∈ S, (t+‖f i‖^2/(4*t))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hp i)) (by positivity)
    _ = ((S.card : ℝ)/X)*t+((1/X)*(∑ i ∈ S, ‖f i‖^2))/(4*t) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
      ring
    _ ≤ 2*t+δ/(4*t) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ ht.le
        exact (div_le_iff₀ hX).mpr hcard
      · exact div_le_div_of_nonneg_right hsquare (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingModelMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem counting_model_energy_mean
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η : ℝ} (hη : 0 < η)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hA : ∀ B, 0 < A B) (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop, 0 < M B)
    {V : ℝ} (hV : 0 ≤ V) (hroot : ∀ᶠ B in atTop, independentRootMean B L τ C ≤ V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        (|(complexEnergy (countingArithmeticKernel singularSeries P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))).re|/(M B : ℝ))) < ε := by
  obtain ⟨K,hK,hbound⟩ := countingPrimeKernel_bounded hM hMP P m hm c hc D
  intro ε hε
  let δ := ε/128
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q,hq,F,happrox⟩ := countingSiteModel_periodic_approximation hMP hV hK hη hδ
  let : NeZero q := hq
  let W := ∑ r : ZMod q, |F r|
  have hF (r : ZMod q) : |F r| ≤ W := single_le_sum (fun s _ => abs_nonneg (F s)) (mem_univ r)
  let t := ε/8
  have ht : 0 < t := by dsimp [t]; positivity
  have henergy := counting_periodic_energy hMR hMRT hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
    P m hm c hc D hη F W hF A scale T H R M L τ C hA hscale hR hRT hvalid hMpos hV hroot
    (t^2) (sq_pos_of_pos ht)
  filter_upwards [henergy,hbound,hvalid,hMpos,hroot] with B henergy hbound hvalidB hMB hrootB
  filter_upwards [henergy,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro σ hσ z
  let X := A B*scale n
  let S := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let K₁ := fun u => countingArithmeticKernel singularSeries P m B L (T B) (H B) (M B) u τ C c D (σ u)
  let K₂ := fun u => countingArithmeticKernel (fun j => F (j : ZMod q)) P m B L (T B) (H B) (M B) u τ C c D (σ u)
  let zs := fun u (i : Fin (M B)) => z (u+(i.val+1))
  let f := fun u => complexEnergy (K₂ u) (zs u)/(M B : ℂ)
  have hcard : (S.card : ℝ) ≤ 2*X := by
    dsimp only [S]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hf : (1/X)*(∑ u ∈ S, ‖f u‖^2) ≤ t^2 := by
    simpa only [f,K₂,zs,norm_div,Complex.norm_natCast] using (hn σ hσ).le
  have hfmean := finite_norm_mean_of_square S f hX ht hcard hf
  have hcut (u : ℕ) : kernelCutNorm (fun i k => K₁ u i k-K₂ u i k) ≤ δ := by
    have hh := happrox P m B L (T B) (H B) (M B) τ C c D (σ u) hvalidB.1 hMB hrootB
      hvalidB.2.2 (fun j _ _ => hbound j (T B) (σ u) (by exact_mod_cast hvalidB.1)
        hvalidB.2.1 (hσ u))
      (fun i => ⟨coefficientPrimeSet B (u+(i.val+1)),by simp [coefficientPrimeSet]⟩)
    exact hh
  have hpoint (u : ℕ) : |(complexEnergy (K₁ u) (zs u)).re|/(M B : ℝ) ≤ ‖f u‖+16*δ := by
    apply (normalized_energy_comparison hMB (K₁ u) (K₂ u) (zs u)
      (fun i => norm_centered_binLabel_le_two _ ζ hζ μ hμ _)).trans
    apply add_le_add
    · simpa only [f,norm_div,Complex.norm_natCast] using
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm (complexEnergy (K₂ u) (zs u))) (Nat.cast_nonneg (M B))
    · exact mul_le_mul_of_nonneg_left (hcut u) (by norm_num)
  change (1/X)*(∑ u ∈ S, |(complexEnergy (K₁ u) (zs u)).re|/(M B : ℝ)) < ε
  calc
    _ ≤ (1/X)*(∑ u ∈ S, (‖f u‖+16*δ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => hpoint u)) (by positivity)
    _ = (1/X)*(∑ u ∈ S, ‖f u‖)+(S.card : ℝ)/X*(16*δ) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ 2*t+(t^2)/(4*t)+2*(16*δ) := by
      apply add_le_add hfmean
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hX).mpr hcard) (by positivity)
    _ < ε := by
      have hdiv : t^2/(4*t) = t/4 := by field_simp
      rw [hdiv]
      dsimp [t,δ]
      linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingEnergyBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem kernelCutNorm_le_of_lagEnvelope {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {D : ℝ} (hD : 0 ≤ D) (K : Fin M → Fin M → ℝ)
    (hK : ∀ i k, |K i k| ≤ lagEnvelope T D i k) :
    kernelCutNorm K ≤ 2*D*Real.exp 24 := by
  apply (kernelCutNorm_le_absolute_mass K).trans
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold kernelAbsoluteMass
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  calc
    _ ≤ ∑ i : Fin M, ∑ k : Fin M, lagEnvelope T D i k :=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => hK i k))
    _ ≤ ∑ _i : Fin M, 2*D*Real.exp 24 := sum_le_sum (fun i _ => lagEnvelope_row_sum hT hD i)
    _ = _ := by simp; ring

theorem counting_model_uniform_energy_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (D : (Fin 4 →₀ ℕ) → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M u : ℕ) (τ C σ : ℝ),
      0 < T → 0 < M → Real.log (T : ℝ) ≤ (B : ℝ)/10 → η*T ≤ H → |σ| ≤ 3 →
      ∀ z : Fin M → ℂ, (∀ i, ‖z i‖ ≤ 2) →
      |(complexEnergy (countingArithmeticKernel singularSeries P m B L T H M u τ C c D σ) z).re|/(M : ℝ) ≤ K := by
  obtain ⟨V,hV,hbound⟩ := countingPrimeKernel_bounded hM hMP P m hm c hc D
  obtain ⟨R,hR,hroot⟩ := independentRootMean_bounded hM
  let E := R*V/η
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨32*E*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound,hroot] with B hb hr
  intro L T H M u τ C σ hT hMp hlog hH hσ z hz
  apply (complexEnergy_re_cutNorm_le M _ z hz).trans
  have hcut : kernelCutNorm (countingArithmeticKernel singularSeries P m B L T H M u τ C c D σ) ≤
      2*E*Real.exp 24 := by
    apply kernelCutNorm_le_of_lagEnvelope hMp hT hE
    intro i k
    exact countingSiteModel_uniform_envelope hMP P m B L T H M τ C c D hT hη hV
      (hr L τ C) hH (fun j _ _ => hb j T σ (by exact_mod_cast hT) hlog hσ) i k _ _
  exact (mul_le_mul_of_nonneg_left hcut (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseCountingConvolution.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem coarse_counting_convolution_energy
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) (b₀ : Fin m) {η : ℝ} (hη : 0 < η)
    {q : ℕ} [NeZero q] (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R : ℕ → ℕ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (a b : Fin m) (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let g := fun k =>
        (binLabel (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ k-μ)*
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b₀) k : ℂ)
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖∑ j ∈ range (T B+1),
          ((cutLagWeight (H B) (T B) (fun k =>
            countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ)) j : ℝ) : ℂ)*
              (F (j : ZMod q) : ℂ)*g (u+j)‖^2) < ε := by
  obtain ⟨C,hC,hsmooth⟩ := counting_lag_smoothing hM hMP P d hm c hc D hη
  obtain ⟨V,hV,hweight⟩ := counting_lag_weight_bound hM hMP P d hm c hc D hη
  let G : ℝ := 2/channelMesh m
  have hG : 0 < G := div_pos (by norm_num) (channelMesh_pos hm)
  have hW : 0 ≤ W := (abs_nonneg (F 0)).trans (hF 0)
  let err := fun B => (W*G*C*(q : ℝ))*((R B : ℝ)/(T B : ℝ))
  have herr : Tendsto err atTop (𝓝 0) := by simpa only [mul_zero] using hRT.const_mul (W*G*C*(q : ℝ))
  have herrsq : Tendsto (fun B => 4*(err B)^2) atTop (𝓝 0) := by
    simpa using (herr.pow 2).const_mul 4
  intro ε hε
  let ν := ε/(16*(V*W)^2+1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνsmall : 8*(V*W)^2*ν < ε/2 := by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 16*(V*W)^2+1)).mpr
    nlinarith
  have hshort := coarse_residue_smoothing_energy hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b₀ (q := q) A scale R T hA hscale hR ν hν
  filter_upwards [hsmooth,hweight,hshort,hvalid,hR.eventually_gt_atTop 0,
    herrsq.eventually (eventually_lt_nhds (half_pos hε))]
    with B hsm hwt hshort hv hRB herrB
  filter_upwards [hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro a b σ hσ g
  let X := A B*scale n
  let I := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let S := range (T B+1)
  let K := fun u => cutLagWeight (H B) (T B) (fun k =>
    countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ))
  let α := fun u j => (K u j : ℂ)*(F (j : ZMod q) : ℂ)
  let β := fun u j => residueSmoothed g q (R B) (u+j)
  let f := fun u => ∑ j ∈ S, α u j*g (u+j)
  have hg : ∀ k, ‖g k‖ ≤ G := fun k => norm_centered_coarse_weight_le _ ζ hζ μ hμ hm B b₀ k
  have happrox (u : ℕ) (_ : u ∈ I) : ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ err B := by
    have hh := hsm (T B) (H B) (σ u) hv.1 hv.2.1 hv.2.2 (hσ u) a b q (R B) u F g G W hRB hg hF
    change ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ _ at hh
    exact hh.trans_eq (by dsimp [err]; push_cast; ring)
  have hα (u : ℕ) (_ : u ∈ I) (j : ℕ) (_ : j ∈ S) : ‖α u j‖ ≤ V*W/(T B : ℝ) := by
    dsimp only [α]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul (hwt (T B) (H B) (σ u) hv.1 hv.2.1 hv.2.2 (hσ u) a b j)
      (hF (j : ZMod q)) (abs_nonneg _) (by positivity : 0 ≤ V/(T B : ℝ))
    exact hh.trans_eq (by ring)
  have hβ (j : ℕ) (hj : j ∈ S) : (1/X)*(∑ u ∈ I, ‖β u j‖^2) ≤ ν :=
    (hn j (by have hh := mem_range.mp hj; omega)).le
  have hcard : (I.card : ℝ) ≤ 2*X := by
    dsimp only [I]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hh := finite_approximation_square_mean I S f α β hX hcard happrox hα hβ
  change (1/X)*(∑ u ∈ I, ‖f u‖^2) < ε
  apply hh.trans_lt
  have hfac : (S.card : ℝ)^2*(V*W/(T B : ℝ))^2 ≤ 4*(V*W)^2 := by
    simpa only [S,card_range,Nat.cast_add,Nat.cast_one] using succ_card_scaled_square hv.1 (V*W)
  have hmul := mul_le_mul_of_nonneg_right hfac hν.le
  have hbound : 4*(err B)^2+2*(S.card : ℝ)^2*(V*W/(T B : ℝ))^2*ν ≤
      4*(err B)^2+8*(V*W)^2*ν := by nlinarith
  exact hbound.trans_lt (by linarith)

end JointDickman

end OAI

end
