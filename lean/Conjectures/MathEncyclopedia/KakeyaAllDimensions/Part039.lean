import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part029
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part030
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part031

noncomputable section WrapFile0097
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def maximalLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal ((5 : ℝ) ^ n * p / (p - 1)) ^ (1 / p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def squareMaximalLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def convolutionEnvelopeConstant (n : ℕ) (p q C : ℝ)
    (B₂ Bₚ : ℝ≥0∞) (L : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C L) * maximalLpConstant n p +
    (cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
      (squareMaximalLpConstant n p * Bₚ) +
    (B₂ * cubeBallRatio n ^ (1 / 2 : ℝ)) * squareMaximalLpConstant n p +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L) * maximalLpConstant n p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ofReal_norm_sq {H : Type*} [NormedAddCommGroup H] (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_vector_middle_envelope {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i)) {p : ℝ} (hp : 2 < p)
    {B : ℝ≥0∞} (hB : ∀ i, eLpNorm (u i) (ENNReal.ofReal p) volume ≤
      B * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (∑ i, ballMaximal volume (fun y => ‖u i y‖ₑ ^ (2 : ℝ)) x ^
      (p / 2)) ^ (1 / p)) (ENNReal.ofReal p) volume ≤
      (squareMaximalLpConstant n p * B) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have h := eLpNorm_middle_envelope_le Finset.univ (fun i x => ‖u i x‖) (fun i x => ‖f i x‖)
    (fun i _ => (hu i).norm) (fun i _ x => norm_nonneg _) (fun i _ => (hf i).norm)
    (fun i _ x => norm_nonneg _) hp (B := B) (fun i _ => ?_)
  · simp only [ofReal_norm_sq, ofReal_norm, ← ofReal_vectorNorm] at h
    rwa [eLpNorm_ofReal_eq volume (measurable_vectorNorm f hf) (fun x => vectorNorm_nonneg _)] at h
  · rw [eLpNorm_norm _ (hu i).aestronglyMeasurable, eLpNorm_norm _ (hf i).aestronglyMeasurable]
    exact hB i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_convolutionEnvelope {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (p q C : ℝ) (B : ℝ≥0∞) (L : ℤ) :
    Measurable (convolutionEnvelope s K f p q C B L) := by
  have hm := measurable_ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y)))
  have hmid : Measurable (fun z => (∑ i,
      ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum _ (fun i _ => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hhi : Measurable (fun z => B * (cubeBallRatio n *
      ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ)) :=
    (((measurable_ballMaximal volume _).const_mul _).pow_const _).const_mul _
  exact (((hm.const_mul _).add (hmid.const_mul _)).add hhi).add (hm.const_mul _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_convolutionEnvelope_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (hu : ∀ i, Measurable (convolveKernel (K i) (f i))) (hf : ∀ i, Measurable (f i))
    {p : ℝ} (hp : 2 < p) (q C : ℝ) (B₂ Bₚ : ℝ≥0∞) (L : ℤ)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (convolutionEnvelope s K f p q C B₂ L) (ENNReal.ofReal p) volume ≤
      convolutionEnvelopeConstant n p q C B₂ Bₚ L *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  let W := fun x => vectorNorm (fun i => f i x)
  let M := ballMaximal volume (fun y => ENNReal.ofReal (W y))
  let F := fun x => (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) x ^
    (p / 2)) ^ (1 / p)
  let V := fun x => ballMaximal volume (fun y => ENNReal.ofReal ((W y) ^ 2)) x ^ (1 / 2 : ℝ)
  let A := ENNReal.ofReal (scaleKernelConstant n q q C L)
  let D := cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)
  let E := B₂ * cubeBallRatio n ^ (1 / 2 : ℝ)
  let T := ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L)
  have hW : Measurable W := measurable_vectorNorm f hf
  have hM : Measurable M := measurable_ballMaximal volume _
  have hF : Measurable F :=
    (Finset.measurable_sum _ (fun i _ => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hV : Measurable V := (measurable_ballMaximal volume _).pow_const _
  have hMl := eLpNorm_euclidean_ballMaximal_le hW (fun x => vectorNorm_nonneg _) (by linarith : 1 < p)
  have hFl := eLpNorm_vector_middle_envelope (fun i => convolveKernel (K i) (f i)) f hu hf hp hBₚ
  have hVl := eLpNorm_square_maximal_le hW (fun x => vectorNorm_nonneg _) hp
  have hw₂ (y : Space n) : ENNReal.ofReal ((vectorNorm (fun i => f i y)) ^ 2) =
      ∑ i, ‖f i y‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_pow (vectorNorm_nonneg _), ← ENNReal.rpow_two, enorm_vectorNorm_sq]
  have he : convolutionEnvelope s K f p q C B₂ L = fun x => A * M x + D * F x + E * V x + T * M x := by
    funext x
    dsimp only [convolutionEnvelope, A, M, D, F, E, V, T, W]
    simp_rw [hw₂]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    ac_rfl
  rw [he]
  apply (eLpNorm_ennreal_four_add_le volume _ _ _ _ hp1).trans
  rw [eLpNorm_ennreal_const_mul volume hM A hp0, eLpNorm_ennreal_const_mul volume hF D hp0,
    eLpNorm_ennreal_const_mul volume hV E hp0, eLpNorm_ennreal_const_mul volume hM T hp0]
  calc
    _ ≤ A * (maximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) +
        D * ((squareMaximalLpConstant n p * Bₚ) * eLpNorm W (ENNReal.ofReal p) volume) +
        E * (squareMaximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) +
        T * (maximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_right hMl _) (mul_le_mul_right hFl _))
        (mul_le_mul_right hVl _)) (mul_le_mul_right hMl _)
    _ = _ := by dsimp only [convolutionEnvelopeConstant, A, D, E, T, W]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolutionEnvelope_ne_top {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hub : ∀ i, BddAbove (range fun x => ‖convolveKernel (K i) (f i) x‖))
    {p : ℝ} (hp : 2 < p) (q C : ℝ) {B : ℝ≥0∞} (hB : B ≠ ∞) (L : ℤ) (z : Space n) :
    convolutionEnvelope s K f p q C B L z ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hm : ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞ :=
    ballMaximal_ofReal_ne_top_of_bounded (bounded_vectorNorm f hfb) z
  have hmid : (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^
      (p / 2)) ^ (1 / p) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.sum_ne_top.mpr
    intro i hi
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ballMaximal_enorm_sq_ne_top (hub i) z)
  have hWb : BddAbove (range fun y => ‖vectorNorm (fun i => f i y)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)] using bounded_vectorNorm f hfb
  have hm₂ : ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z ≠ ∞ := by
    have h := ballMaximal_enorm_sq_ne_top hWb z
    simpa only [Real.enorm_eq_ofReal (vectorNorm_nonneg _), enorm_vectorNorm_sq] using h
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  unfold convolutionEnvelope
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.add_ne_top.mpr
      constructor
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne)
          (ENNReal.rpow_ne_top_of_nonneg hθ (by simp))) hmid
    · exact ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (cubeBallRatio_lt_top n).ne hm₂))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0097

noncomputable section WrapFile0098
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def sharpParameter (n : ℕ) (p : ℝ) : ℝ :=
  (2 * (((2 : ℝ) ^ n + 1) ^ p))⁻¹

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def sharpLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ((ENNReal.ofReal (1 / (1 - sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
    ENNReal.ofReal (((2 : ℝ) ^ n + 1) / sharpParameter n p))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sharpParameter_pos (n : ℕ) (p : ℝ) : 0 < sharpParameter n p := by
  unfold sharpParameter
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sharpParameter_small (n : ℕ) (p : ℝ) :
    sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p < 1 := by
  have ha : 0 < ((2 : ℝ) ^ n + 1) ^ p := by positivity
  have he : sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p = 1 / 2 := by
    unfold sharpParameter
    field_simp
  rw [he]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combining_scale_family {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B₂ Bₚ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B₂ * eLpNorm g 2 volume)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume)
    {L : ℤ} (hL : 0 < L) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
      (ENNReal.ofReal p) volume ≤
      (sharpLpConstant n p * convolutionEnvelopeConstant n p q C B₂ Bₚ L) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKb (i : s) : ∀ x, ‖K i x‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n :=
    bounded_of_polynomial_decay (by positivity) hq0 hC (hK i)
  have hKB (i : s) : BddAbove (range fun x => ‖K i x‖) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hKb i x⟩
  have hKi (i : s) : Integrable (K i) := integrable_of_polynomial_decay
    (by positivity) (by linarith : (n : ℝ) < q) (hKd i).continuous.aestronglyMeasurable (hK i)
  have huc (i : s) : Continuous (convolveKernel (K i) (f i)) :=
    continuous_convolveKernel (hfi i) (hKd i).continuous (hKB i)
  have hui (i : s) : Integrable (convolveKernel (K i) (f i)) := integrable_convolveKernel (hfi i) (hKi i)
  have hub (i : s) : BddAbove (range fun x => ‖convolveKernel (K i) (f i) x‖) := by
    refine ⟨(∫ y, ‖f i y‖) * (C * ((2 : ℝ) ^ i.val) ^ n), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact norm_convolveKernel_le (hfi i) (hKd i).continuous (hKb i) x
  have hM (z : Space n) : ballMaximal volume
      (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞ :=
    ballMaximal_ofReal_ne_top_of_bounded (bounded_vectorNorm f hfb) z
  have hos := convolution_cube_oscillation s K f hp.le hq hC hKd hK hK' hfm hfi hf2 h2 hL hM
  have hsharp := eLpNorm_le_of_centered_envelope
    (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
    (convolutionEnvelope s K f p q C B₂ L) (fun x => vectorNorm_nonneg _)
    (continuous_vectorNorm _ huc) (integrable_vectorNorm volume _ huc hui)
    (measurable_convolutionEnvelope s K f p q C B₂ L)
    (convolutionEnvelope_ne_top s K f hfb hub hp q C hB₂ L)
    (by linarith : 1 < p) (sharpParameter_pos n p) (sharpParameter_small n p) hos
  have hnorm := eLpNorm_convolutionEnvelope_le s K f (fun i => (huc i).measurable) hfm
    hp q C B₂ Bₚ L hBₚ
  exact hsharp.trans (by
    change sharpLpConstant n p * _ ≤ _
    simpa only [mul_assoc] using mul_le_mul_right hnorm (sharpLpConstant n p))

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0098

noncomputable section WrapFile0100
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open scoped ENNReal
open MeasureTheory Set

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaleKernelConstant_small {n : ℕ} {q r C δ : ℝ} {L : ℤ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hL : (2 : ℝ) ^ (-L) ≤ δ ^ (q + 1)) :
    scaleKernelConstant n q r (C * δ ^ (-q)) L ≤
      scaleKernelConstant n q r 1 0 * (C * δ) := by
  have hprod : δ ^ (-q) * δ ^ (q + 1) = δ := by
    rw [← Real.rpow_add hδ, show -q + (q + 1) = 1 by ring, Real.rpow_one]
  have hs : C * δ ^ (-q) * (2 : ℝ) ^ (-L) ≤ C * δ := by
    calc
      _ ≤ C * δ ^ (-q) * δ ^ (q + 1) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by rw [mul_assoc, hprod]
  calc
    _ = (Real.sqrt (4 / 3) * 2 ^ q * (polynomialKernelMass n r).toReal) *
        (C * δ ^ (-q) * (2 : ℝ) ^ (-L)) := by unfold scaleKernelConstant; ring
    _ ≤ (Real.sqrt (4 / 3) * 2 ^ q * (polynomialKernelMass n r).toReal) * (C * δ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by simp only [scaleKernelConstant, neg_zero, zpow_zero, mul_one, one_mul]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ennreal_four_linear_le (a b c d x y z : ℝ≥0∞) :
    a * x + b * y + c * z + d * x ≤ (a + b + c + d) * (x + y + z) := by
  have hx : x ≤ x + y + z := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hy : y ≤ x + y + z := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hz : z ≤ x + y + z := le_add_left le_rfl
  calc
    _ ≤ a * (x + y + z) + b * (x + y + z) + c * (x + y + z) + d * (x + y + z) := add_le_add (add_le_add (add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _))
        (mul_le_mul_right hz _)) (mul_le_mul_right hx _)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def combiningLogConstant (n : ℕ) (p q : ℝ) : ℝ≥0∞ :=
  sharpLpConstant n p *
    (ENNReal.ofReal (scaleKernelConstant n q q 1 0) * maximalLpConstant n p +
      (cubeBallRatio n ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p)) * squareMaximalLpConstant n p +
      cubeBallRatio n ^ (1 / 2 : ℝ) * squareMaximalLpConstant n p +
      ENNReal.ofReal (scaleKernelConstant n q (q - 1) 1 0) * maximalLpConstant n p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolutionEnvelopeConstant_log_bound {n : ℕ} {p q C δ : ℝ} {L : ℤ}
    (hp : 2 < p) (hq : 0 ≤ q) (hC : 0 ≤ C) (hδ : 0 < δ) (_ : δ ≤ 1)
    (hL : (2 : ℝ) ^ (-L) ≤ δ ^ (q + 1))
    (hcard : ((2 * L).toNat : ℝ) ≤
      (2 * (q + 1) / Real.log 2 + 4) * (1 + Real.log (1 / δ)))
    (B₂ Bₚ : ℝ≥0∞) :
    sharpLpConstant n p * convolutionEnvelopeConstant n p q (C * δ ^ (-q)) B₂ Bₚ L ≤
      combiningLogConstant n p q *
        (ENNReal.ofReal (C * δ) +
          ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) * Bₚ + B₂) := by
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  have hk : 0 ≤ 2 * (q + 1) / Real.log 2 + 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hc : ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p) ≤
      ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p) *
        ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) := by
    have hh := ENNReal.ofReal_le_ofReal hcard
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hk] at hh
    exact (ENNReal.rpow_le_rpow hh hθ).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hθ)
  have hlo := ENNReal.ofReal_le_ofReal (scaleKernelConstant_small (n := n) (r := q) hC hδ hL)
  have hhi := ENNReal.ofReal_le_ofReal (scaleKernelConstant_small (n := n) (r := q - 1) hC hδ hL)
  rw [ENNReal.ofReal_mul (scaleKernelConstant_nonneg (by norm_num))] at hlo hhi
  apply le_trans (mul_le_mul_right (show convolutionEnvelopeConstant n p q (C * δ ^ (-q)) B₂ Bₚ L ≤
    (ENNReal.ofReal (scaleKernelConstant n q q 1 0) * maximalLpConstant n p) * ENNReal.ofReal (C * δ) +
      ((cubeBallRatio n ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^
          (1 / 2 - 1 / p)) * squareMaximalLpConstant n p) *
        (ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) * Bₚ) +
      (cubeBallRatio n ^ (1 / 2 : ℝ) * squareMaximalLpConstant n p) * B₂ +
      (ENNReal.ofReal (scaleKernelConstant n q (q - 1) 1 0) * maximalLpConstant n p) * ENNReal.ofReal (C * δ) from ?_) _)
  · unfold combiningLogConstant
    conv_rhs => rw [mul_assoc]
    exact mul_le_mul_right (ennreal_four_linear_le _ _ _ _ _ _ _) _
  · unfold convolutionEnvelopeConstant
    apply add_le_add
    · apply add_le_add
      · apply add_le_add
        · exact (mul_le_mul_left hlo _).trans_eq (by ring)
        · exact (mul_le_mul_left (mul_le_mul_right hc _) _).trans_eq (by ring)
      · apply le_of_eq
        ring
    · exact (mul_le_mul_left hhi _).trans_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combiningLogConstant_ne_top {n : ℕ} {p q : ℝ} (hp : 2 < p) :
    combiningLogConstant n p q ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  have hm : maximalLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hs : squareMaximalLpConstant n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) ENNReal.ofReal_ne_top)
  have hd : cubeBallRatio n ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne
  have hk : ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ ENNReal.ofReal_ne_top
  have ht : sharpLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hd hk) hs⟩, ENNReal.mul_ne_top hd hs⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combining_dyadic_kernels {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C δ : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ (C * δ ^ (-q)) * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ (C * δ ^ (-q)) *
      (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) * ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B₂ Bₚ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B₂ * eLpNorm g 2 volume)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
      (ENNReal.ofReal p) volume ≤
      (combiningLogConstant n p q *
        (ENNReal.ofReal (C * δ) + ENNReal.ofReal (1 + Real.log (1 / δ)) ^
          (1 / 2 - 1 / p) * Bₚ + B₂)) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨L, hL, hpow, hcard⟩ := exists_logarithmic_window hq0 hδ hδ1
  have h := combining_scale_family s K f hp hq (by positivity : 0 ≤ C * δ ^ (-q))
    hKd hK hK' hfm hfi hfb hf2 hB₂ h2 hBₚ hL
  exact h.trans (mul_le_mul_left
    (convolutionEnvelopeConstant_log_bound hp hq0 hC hδ hδ1 hpow hcard B₂ Bₚ) _)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0100

noncomputable section WrapFile0102
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (a : ℝ) (x : Space n) : H :=
  ((a ^ n : ℝ) : ℂ) • K (a • x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiable_dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} (hK : Differentiable ℝ K) (a : ℝ) :
    Differentiable ℝ (dilatedKernel K a) :=
  (hK.comp (differentiable_id.const_smul a)).const_smul ((a ^ n : ℝ) : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedKernel_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} {a q C : ℝ} (ha : 0 < a)
    (hK : ∀ u, ‖K u‖ ≤ C * (‖u‖ + 1) ^ (-q)) (x : Space n) :
    ‖dilatedKernel K a x‖ ≤ C * a ^ n * (a * ‖x‖ + 1) ^ (-q) := by
  unfold dilatedKernel
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  have h := mul_le_mul_of_nonneg_left (hK (a • x)) (pow_nonneg ha.le n)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_left_comm, mul_assoc] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedKernel_derivative_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} {a q C : ℝ} (ha : 0 < a)
    (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (‖u‖ + 1) ^ (-q)) (x : Space n) :
    ‖fderiv ℝ (dilatedKernel K a) x‖ ≤ C * (a ^ n * a) * (a * ‖x‖ + 1) ^ (-q) := by
  let A : Space n →L[ℝ] Space n := a • ContinuousLinearMap.id ℝ (Space n)
  have hA : ‖A‖ ≤ a := by
    apply ContinuousLinearMap.opNorm_le_bound _ ha.le
    intro u
    simp only [A, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos ha, le_refl]
  have hd := ((hKd (a • x)).hasFDerivAt.comp x A.hasFDerivAt).const_smul ((a ^ n : ℝ) : ℂ)
  have hde : fderiv ℝ (dilatedKernel K a) x =
      ((a ^ n : ℝ) : ℂ) • ((fderiv ℝ K (a • x)).comp A) := hd.fderiv
  rw [hde, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  calc
    _ ≤ a ^ n * (‖fderiv ℝ K (a • x)‖ * ‖A‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (pow_nonneg ha.le _)
    _ ≤ a ^ n * (‖fderiv ℝ K (a • x)‖ * a) := by gcongr
    _ ≤ a ^ n * ((C * (‖a • x‖ + 1) ^ (-q)) * a) := by gcongr; exact hK _
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolve_dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : Space n → H) (f : Space n → ℂ) {a : ℝ} (ha : 0 < a) (x : Space n) :
    convolveKernel (dilatedKernel K a) f x =
      convolveKernel K (fun y => f (a⁻¹ • y)) (a • x) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun y => f (a⁻¹ • y) • K (a • x - y)) a (hR := ha.le)
  simp only [Space, finrank_euclideanSpace_fin, inv_smul_smul₀ ha.ne'] at hchange
  have hscale : ((a ^ n : ℝ) : ℂ) •
      (∫ y, f y • K (a • x - a • y)) =
      ∫ y, f (a⁻¹ • y) • K (a • x - y) := by
    rw [hchange]
    change (a ^ n : ℝ) • ((a ^ n)⁻¹ • (∫ y, f (a⁻¹ • y) • K (a • x - y))) = _
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n ha.ne'), one_smul]
  calc
    _ = ((a ^ n : ℝ) : ℂ) • (∫ y, f y • K (a • x - a • y)) := by
      rw [convolveKernel, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [dilatedKernel, smul_sub]
      exact smul_comm _ _ _
    _ = _ := hscale

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0102

noncomputable section WrapFile0114
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_unit_nonneg {r : ℝ} (hr : 0 ≤ r) :
    vectorNorm (fun _ : Unit => r) = r := by
  simp only [vectorNorm_eq_sqrt, Finset.univ_unique, Finset.sum_singleton]
  rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hr]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localized_common_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (Q : BoxIntegral.Box (Fin n)) {d : ℝ} (hd : 0 < d)
    (hside : ∀ i, Q.upper i - Q.lower i = d)
    (u : I → Space n → H) (f : Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : Measurable f) {B : ℝ≥0∞}
    (h2 : eLpNorm (fun x => vectorNorm (fun i => u i x)) 2 volume ≤ B * eLpNorm
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d))).indicator f) 2 volume)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) /
      volume (euclideanBox Q) ≤ B * (cubeBallRatio n * ballMaximal volume
        (fun x => ‖f x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  have hh := localized_cube_vector_average Q hd hside
    (fun _ : Unit => fun x => vectorNorm (fun i => u i x)) (fun _ : Unit => f)
    (fun _ => measurable_vectorNorm u hu) (fun _ => hf) (fun _ => h2) hz
  simpa only [vectorNorm_unit_nonneg (vectorNorm_nonneg _),
    Finset.univ_unique, Finset.sum_singleton] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def commonInputEnvelope {n : ℕ} (f : Space n → ℂ)
    (q C : ℝ) (B : ℝ≥0∞) (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C 0) * ballMaximal volume (fun y => ‖f y‖ₑ) z +
    B * (cubeBallRatio n * ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1) * ballMaximal volume (fun y => ‖f y‖ₑ) z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem common_input_cube_oscillation {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : Space n → ℂ)
    {q C : ℝ} (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f) (hfi : Integrable f) (hf2 : MemLp f 2 volume) {B : ℝ≥0∞}
    (h2 : ∀ (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) g x)) 2 volume ≤ B * eLpNorm g 2 volume)
    (hM : ∀ z, ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞)
    (Q : BoxIntegral.Box (Fin n)) (hQ : IsCubeBox Q) :
    ∃ c : ℝ, ∀ z ∈ euclideanBox Q,
      (∫⁻ x in euclideanBox Q, ‖vectorNorm (fun i => convolveKernel (K i) f x) - c‖ₑ) /
        volume (euclideanBox Q) ≤ commonInputEnvelope f q C B z := by
  classical
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  let d := Q.upper i₀ - Q.lower i₀
  have hd : 0 < d := sub_pos.mpr (Q.lower_lt_upper i₀)
  have hside : ∀ i, Q.upper i - Q.lower i = d := fun i => hQ i i₀
  obtain ⟨j, hjlo, hjhi⟩ := exists_dyadic_reference
    (show 0 < 2 * (((n : ℝ) + 1) * d) by positivity)
  let P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d))
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB (i : s) : BddAbove (range fun x => ‖K i x‖) := by
    refine ⟨C * ((2 : ℝ) ^ i.val) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK i) x
  let u := fun i x => convolveKernel (K i) f x
  let a := fun i x => lowScaleDifference Subtype.val j 0 (fun i => u i x)
    (fun i => u i (cubeCorner Q)) i
  let c := fun i x => highScaleTerm Subtype.val j 1
    (fun i => convolveKernel (K i) (P.indicator f) x) i
  let t := fun i x => highScaleTerm Subtype.val j 1
    (fun i => convolveKernel (K i) (Pᶜ.indicator f) x) i
  let w := lowScaleCenter Subtype.val j 0 (fun i => u i (cubeCorner Q))
  have hu (i : s) : Measurable (u i) :=
    (continuous_convolveKernel hfi (hKd i).continuous (hB i)).measurable
  have ha (i : s) : Measurable (a i) := by
    dsimp only [a, lowScaleDifference]
    split_ifs
    · exact (hu i).sub measurable_const
    · exact measurable_const
  have hc (i : s) : Measurable (c i) := by
    dsimp only [c, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel (hfi.indicator hP) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have ht (i : s) : Measurable (t i) := by
    dsimp only [t, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel (hfi.indicator hP.compl) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have hdecomp (x : Space n) (i : s) : u i x - w i = a i x + 0 + c i x + t i x := by
    by_cases hi : i.val ≤ j
    · have hi' : ¬j + 1 ≤ i.val := by omega
      simp only [w, a, c, t, lowScaleCenter, lowScaleDifference, highScaleTerm,
        sub_zero, hi, hi', ite_true, ite_false, add_zero]
    · have hi' : j + 1 ≤ i.val := by omega
      simpa only [u, w, a, c, t, lowScaleCenter, lowScaleDifference, highScaleTerm,
        sub_zero, hi, hi', ite_false, ite_true, add_zero, zero_add] using
        convolveKernel_indicator_add_compl hfi (hKd i).continuous (hB i) hP x
  refine ⟨vectorNorm w, ?_⟩
  intro z hz
  have havg := centered_vector_average_le_four volume (measurable_euclideanBox Q)
    u a (fun _ _ => (0 : H)) c t w ha (fun _ => measurable_const) hc ht (fun x _ => hdecomp x)
  have hzero : (∫⁻ x in euclideanBox Q,
      ENNReal.ofReal (vectorNorm (fun _ : s => (0 : H)))) / volume (euclideanBox Q) = 0 := by
    simp [vectorNorm_eq_sqrt]
  rw [hzero, add_zero] at havg
  apply havg.trans
  unfold commonInputEnvelope
  apply add_le_add
  · apply add_le_add
    · apply set_average_le_const volume (measurable_euclideanBox Q)
        (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
        (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
      intro x hx
      have hh := ENNReal.ofReal_le_ofReal (low_cube_common_input s Q hd hside
        (by linarith : (n : ℝ) < q) hC K f hKd hK' hB hfm hfi (L := 0)
        (by norm_num) hjhi hx hz (hM z))
      simpa only [ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC), ENNReal.ofReal_toReal (hM z)] using hh
    · apply localized_common_vector_average Q hd hside c f hc hfm (z := z) (hz := hz)
      apply le_trans _ (h2 _ (hfi.indicator hP) (hf2.indicator hP.nullMeasurableSet))
      apply eLpNorm_mono (measurable_vectorNorm c hc).aestronglyMeasurable
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)]
      apply vectorNorm_mono
      intro i
      dsimp only [c, highScaleTerm]
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (convolveKernel (K i) (P.indicator f) x)
  · apply set_average_le_const volume (measurable_euclideanBox Q)
      (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
      (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    intro x hx
    have hh := ENNReal.ofReal_le_ofReal (high_cube_common_input s Q hd hside hq hC K f hK hfm
      hjlo (L := 1) hx hz (hM z))
    simpa only [ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC), ENNReal.ofReal_toReal (hM z)] using hh

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0114

noncomputable section WrapFile0103
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schwartz_kernel_decay {n : ℕ} (K : SchwartzMap (Space n) ℂ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖K x‖ ≤ C * (‖x‖ + 1) ^ (-q) ∧
      ‖fderiv ℝ K x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
  obtain ⟨N, hN⟩ := exists_nat_gt q
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) K
  have hB : 0 ≤ B := by positivity
  refine ⟨B + 1, by positivity, ?_⟩
  have hd (j : ℕ) (hj : j ≤ 1) (x : Space n) :
      ‖iteratedFDeriv ℝ j K x‖ ≤ (B + 1) * (‖x‖ + 1) ^ (-q) := by
    have hb : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ j K x‖ ≤ B :=
      SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (N, 1)) (k := N) (n := j) le_rfl hj K x
    have ht : 0 < 1 + ‖x‖ := by positivity
    have hb' : ‖iteratedFDeriv ℝ j K x‖ ≤ (B + 1) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos ht N)).mpr
      nlinarith
    apply hb'.trans
    rw [add_comm ‖x‖ 1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)
  intro x
  constructor
  · simpa using hd 0 (by omega) x
  · simpa only [norm_iteratedFDeriv_one] using hd 1 le_rfl x

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0103

noncomputable section WrapFile0115
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def commonInputEnvelopeConstant (n : ℕ) (p q C : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C 0) * maximalLpConstant n p +
    (B * cubeBallRatio n ^ (1 / 2 : ℝ)) * squareMaximalLpConstant n p +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1) * maximalLpConstant n p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def commonInputLpConstant (n : ℕ) (p q C : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  sharpLpConstant n p * commonInputEnvelopeConstant n p q C B

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem commonInputLpConstant_ne_top {n : ℕ} {p q C : ℝ} {B : ℝ≥0∞}
    (hp : 2 < p) (hB : B ≠ ∞) : commonInputLpConstant n p q C B ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hm : maximalLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hs : squareMaximalLpConstant n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) ENNReal.ofReal_ne_top)
  have hd : cubeBallRatio n ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne
  have ht : sharpLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm, ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hd) hs⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_commonInputEnvelope {n : ℕ} (f : Space n → ℂ) (q C : ℝ) (B : ℝ≥0∞) :
    Measurable (commonInputEnvelope f q C B) := by
  have hm := measurable_ballMaximal volume (fun y => ‖f y‖ₑ)
  have hs : Measurable (fun z => B * (cubeBallRatio n *
      ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ)) :=
    (((measurable_ballMaximal volume _).const_mul _).pow_const _).const_mul _
  exact ((hm.const_mul _).add hs).add (hm.const_mul _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem commonInputEnvelope_ne_top {n : ℕ} (f : Space n → ℂ)
    (hfb : BddAbove (range fun x => ‖f x‖)) (q C : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (z : Space n) : commonInputEnvelope f q C B z ≠ ∞ := by
  have hm : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞ := by
    simpa only [ofReal_norm] using ballMaximal_ofReal_ne_top_of_bounded hfb z
  have hs := ballMaximal_enorm_sq_ne_top hfb z
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
      ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (cubeBallRatio_lt_top n).ne hs))⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_commonInputEnvelope_le {n : ℕ} (f : Space n → ℂ)
    (hf : Measurable f) {p : ℝ} (hp : 2 < p) (q C : ℝ) (B : ℝ≥0∞) :
    eLpNorm (commonInputEnvelope f q C B) (ENNReal.ofReal p) volume ≤
      commonInputEnvelopeConstant n p q C B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  let M := ballMaximal volume (fun y => ‖f y‖ₑ)
  let V := fun x => ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) x ^ (1 / 2 : ℝ)
  let A := ENNReal.ofReal (scaleKernelConstant n q q C 0)
  let E := B * cubeBallRatio n ^ (1 / 2 : ℝ)
  let T := ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1)
  have hM : Measurable M := measurable_ballMaximal volume _
  have hV : Measurable V := (measurable_ballMaximal volume _).pow_const _
  have hMl : eLpNorm M (ENNReal.ofReal p) volume ≤
      maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume := by
    simpa only [M, maximalLpConstant, ofReal_norm, eLpNorm_norm f hf.aestronglyMeasurable] using
      eLpNorm_euclidean_ballMaximal_le (n := n) hf.norm (fun x => norm_nonneg (f x)) (by linarith : 1 < p)
  have hVl : eLpNorm V (ENNReal.ofReal p) volume ≤
      squareMaximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume := by
    simpa only [V, squareMaximalLpConstant, ofReal_norm_sq, eLpNorm_norm f hf.aestronglyMeasurable] using
      eLpNorm_square_maximal_le (n := n) hf.norm (fun x => norm_nonneg (f x)) hp
  have he : commonInputEnvelope f q C B = fun x => A * M x + 0 + E * V x + T * M x := by
    funext x
    dsimp only [commonInputEnvelope, A, M, E, V, T]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [add_zero, mul_assoc]
  rw [he]
  apply (eLpNorm_ennreal_four_add_le volume _ _ _ _ hp1).trans
  rw [eLpNorm_ennreal_const_mul volume hM A hp0,
    eLpNorm_ennreal_const_mul volume hV E hp0, eLpNorm_ennreal_const_mul volume hM T hp0]
  have hz : eLpNorm (fun _ : Space n => (0 : ℝ≥0∞)) (ENNReal.ofReal p) volume = 0 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      measurable_const.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self,
      ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
  rw [hz, add_zero]
  calc
    _ ≤ A * (maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) +
        E * (squareMaximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) +
        T * (maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) := add_le_add (add_le_add (mul_le_mul_right hMl _) (mul_le_mul_right hVl _)) (mul_le_mul_right hMl _)
    _ = _ := by dsimp only [commonInputEnvelopeConstant, A, E, T]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem littlewoodPaley_kernel_family {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : Space n → ℂ)
    {p q C : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f) (hfi : Integrable f) (hfb : BddAbove (range fun x => ‖f x‖))
    (hf2 : MemLp f 2 volume) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h2 : ∀ (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) g x)) 2 volume ≤ B * eLpNorm g 2 volume) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) f x)) (ENNReal.ofReal p) volume ≤
      commonInputLpConstant n p q C B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKB (i : s) : BddAbove (range fun x => ‖K i x‖) := by
    refine ⟨C * ((2 : ℝ) ^ i.val) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK i) x
  have hKi (i : s) : Integrable (K i) := integrable_of_polynomial_decay
    (by positivity) (by linarith : (n : ℝ) < q) (hKd i).continuous.aestronglyMeasurable (hK i)
  have huc (i : s) : Continuous (convolveKernel (K i) f) :=
    continuous_convolveKernel hfi (hKd i).continuous (hKB i)
  have hui (i : s) : Integrable (convolveKernel (K i) f) := integrable_convolveKernel hfi (hKi i)
  have hM (z : Space n) : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞ := by
    simpa only [ofReal_norm] using ballMaximal_ofReal_ne_top_of_bounded hfb z
  have hos := common_input_cube_oscillation s K f hq hC hKd hK hK' hfm hfi hf2 h2 hM
  have hsharp := eLpNorm_le_of_centered_envelope
    (fun x => vectorNorm (fun i => convolveKernel (K i) f x))
    (commonInputEnvelope f q C B) (fun _ => vectorNorm_nonneg _)
    (continuous_vectorNorm _ huc) (integrable_vectorNorm volume _ huc hui)
    (measurable_commonInputEnvelope f q C B) (commonInputEnvelope_ne_top f hfb q C hB)
    (by linarith : 1 < p) (sharpParameter_pos n p) (sharpParameter_small n p) hos
  have hnorm := eLpNorm_commonInputEnvelope_le f hfm hp q C B
  exact hsharp.trans (by
    change sharpLpConstant n p * _ ≤ _
    simpa only [commonInputLpConstant, mul_assoc] using mul_le_mul_right hnorm (sharpLpConstant n p))

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0115

noncomputable section WrapFile0198
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_dilate_any {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (f : Space n → H) (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x => f (a • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hm : MeasurableEmbedding (fun x : Space n => a • x) :=
    (OAI.Analysis.Fourier.BochnerRiesz.realDilationEquiv n a ha.ne').toHomeomorph.measurableEmbedding
  have hh := (hm.eLpNorm_map_measure (g := f) (p := p) (μ := volume)).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) ha.ne'] at hh
  simp only [Space, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha n))] at hh
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at hh
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilation_norm_factor_cancel {n : ℕ} (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) *
      ENNReal.ofReal (((a⁻¹) ^ n)⁻¹) ^ (1 / p.toReal) = 1 := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ha.le n)), inv_pow, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero n ha.ne'), ENNReal.ofReal_one, ENNReal.one_rpow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolve_dilatedKernel_bound {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : Space n → H) (f : Space n → ℂ) {p B : ℝ≥0∞}
    (hfi : Integrable f) (hfp : MemLp f p volume)
    (hB : ∀ (g : Space n → ℂ), Integrable g → MemLp g p volume →
      eLpNorm (convolveKernel K g) p volume ≤ B * eLpNorm g p volume)
    {a : ℝ} (ha : 0 < a) :
    eLpNorm (convolveKernel (dilatedKernel K a) f) p volume ≤ B * eLpNorm f p volume := by
  let g := fun x => f (a⁻¹ • x)
  have hgi : Integrable g := hfi.comp_smul (inv_ne_zero ha.ne')
  have hgp : MemLp g p volume := by
    change eLpNorm g p volume < ∞
    rw [show g = fun x => f (a⁻¹ • x) from rfl, eLpNorm_dilate_any f p (inv_pos.mpr ha)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      hfp.eLpNorm_lt_top
  have he : convolveKernel (dilatedKernel K a) f = fun x => convolveKernel K g (a • x) :=
    funext (convolve_dilatedKernel K f ha)
  rw [he, eLpNorm_dilate_any _ p ha]
  calc
    _ ≤ ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * (B * eLpNorm g p volume) :=
      mul_le_mul_right (hB g hgi hgp) _
    _ = B * eLpNorm f p volume := by
      rw [show g = fun x => f (a⁻¹ • x) from rfl, eLpNorm_dilate_any f p (inv_pos.mpr ha)]
      calc
        _ = (ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) *
            ENNReal.ofReal (((a⁻¹) ^ n)⁻¹) ^ (1 / p.toReal)) * (B * eLpNorm f p volume) := by ac_rfl
        _ = _ := by rw [dilation_norm_factor_cancel p ha, one_mul]

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0198

noncomputable section WrapFile1320
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 3 f (g x)) (hg : ContDiffAt ℝ 3 g x) (q v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x q v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)
        (fderiv ℝ g x q) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ (fderiv ℝ g) x q v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x v) (fderiv ℝ (fderiv ℝ g) x q w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x q) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x q v w) := by
  have hfd : DifferentiableAt ℝ f (g x) := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf₁ : ContDiffAt ℝ 2 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have ha := (hf₂.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd.hasFDerivAt
  have hb := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hc := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hd := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd.hasFDerivAt
  have he := ((hg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hright := ((ha.clm_apply hb).clm_apply hc).add (hd.clm_apply he)
  have hfg : ContDiffAt ℝ 3 (fun y => f (g y)) x := hf.comp x hg
  have hfg₁ : ContDiffAt ℝ 2 (fderiv ℝ (fun y => f (g y))) x :=
    hfg.fderiv_right (by norm_num)
  have hfg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hfg₁.fderiv_right (by norm_num)
  have hleft := ((hfg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fun z => f (g z))) y v w) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ g) y v w)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))]
      with y hgy hfy
    exact second_fderiv_comp (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w
  have hder := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hval := congrArg (fun L => L q) hder
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, add_assoc, add_left_comm, add_comm] using hval

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1320

noncomputable section WrapFile1809
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainFFirstGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainFFirstSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainFSecondGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainFSecondSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainFThirdGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainFThirdSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainGFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainGFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainGSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainGSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainGThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainGThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainCFirstGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainCFirstSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainCSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainCSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainCThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthChainCThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourthChainValue
    (f1 : F →L[ℝ] G)
    (f2 : F →L[ℝ] F →L[ℝ] G)
    (f3 : F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (f4 : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (g1 : E →L[ℝ] F)
    (g2 : E →L[ℝ] E →L[ℝ] F)
    (g3 : E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (g4 : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (q v w z : E) : G :=
      f4 (g1 q) (g1 v) (g1 w) (g1 z) +
      f3 (g2 q v) (g1 w) (g1 z) +
      f3 (g1 v) (g2 q w) (g1 z) +
      f3 (g1 v) (g1 w) (g2 q z) +
      f3 (g1 q) (g2 v w) (g1 z) +
      f2 (g3 q v w) (g1 z) +
      f2 (g2 v w) (g2 q z) +
      f3 (g1 q) (g1 w) (g2 v z) +
      f2 (g2 q w) (g2 v z) +
      f2 (g1 w) (g3 q v z) +
      f3 (g1 q) (g1 v) (g2 w z) +
      f2 (g2 q v) (g2 w z) +
      f2 (g1 v) (g3 q w z) +
      f2 (g1 q) (g3 v w z) +
      f1 (g4 q v w z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def thirdChainFunction (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private def thirdChainTerm1 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem thirdChainTerm1_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm1 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm1 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := ((hF₃.clm_apply (hG₁ v)).clm_apply (hG₁ w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm1, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, add_assoc, add_left_comm, add_comm] using hval

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private def thirdChainTerm2 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem thirdChainTerm2_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm2 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm2 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₂ v w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm2, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, add_assoc, add_left_comm, add_comm] using hval

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private def thirdChainTerm3 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem thirdChainTerm3_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm3 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm3 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ w)).clm_apply (hG₂ v z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm3, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, add_assoc, add_left_comm, add_comm] using hval

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private def thirdChainTerm4 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem thirdChainTerm4_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm4 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm4 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ v)).clm_apply (hG₂ w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm4, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, add_assoc, add_left_comm, add_comm] using hval

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private def thirdChainTerm5 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem thirdChainTerm5_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm5 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm5 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) v w z) +
        (fderiv ℝ f (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := hF₁.clm_apply (hG₃ v w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm5, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, add_assoc, add_left_comm, add_comm] using hval

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_thirdChainFunction {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (thirdChainFunction f g v w z) x q = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  obtain ⟨h1, d1⟩ := thirdChainTerm1_derivative hf hg v w z
  obtain ⟨h2, d2⟩ := thirdChainTerm2_derivative hf hg v w z
  obtain ⟨h3, d3⟩ := thirdChainTerm3_derivative hf hg v w z
  obtain ⟨h4, d4⟩ := thirdChainTerm4_derivative hf hg v w z
  obtain ⟨h5, d5⟩ := thirdChainTerm5_derivative hf hg v w z
  change fderiv ℝ (thirdChainTerm1 f g v w z + thirdChainTerm2 f g v w z +
    thirdChainTerm3 f g v w z + thirdChainTerm4 f g v w z + thirdChainTerm5 f g v w z) x q = _
  rw [fderiv_add (((h1.add h2).add h3).add h4) h5, fderiv_add ((h1.add h2).add h3) h4,
    fderiv_add (h1.add h2) h3, fderiv_add h1 h2]
  simp only [add_apply, d1, d2, d3, d4, d5, fourthChainValue]
  abel

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_fderiv_comp {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  have hc₁ : ContDiffAt ℝ 3 (fderiv ℝ (fun y => f (g y))) x :=
    (hf.comp x hg).fderiv_right (by norm_num)
  have hc₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hc₁.fderiv_right (by norm_num)
  have hc₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x :=
    hc₂.fderiv_right (by norm_num)
  have hleft := (((hc₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const z x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) =ᶠ[𝓝 x]
      (fun y =>
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact third_fderiv_comp (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w z
  have hleftval := congrArg (fun L => L q) hleft.fderiv
  have hleftid : fderiv ℝ
      (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) x q =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero] using hleftval
  rw [← hleftid]
  exact (congrArg (fun L : E →L[ℝ] G => L q) (heq.fderiv_eq (𝕜 := ℝ))).trans
    (fderiv_thirdChainFunction hf hg q v w z)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1809

noncomputable section WrapFile1054
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

open OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f : E → F)
    (hp : ContinuousOn f {x | 0 ≤ ℓ x}) (hm : ContinuousOn f {x | ℓ x ≤ 0}) :
    Continuous f := by
  have hu : {x | 0 ≤ ℓ x} ∪ {x | ℓ x ≤ 0} = univ := by
    ext x
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have h := (continuousOn_union_iff_of_isClosed
    (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) hℓ) (isClosed_le hℓ continuous_const)).mpr ⟨hp, hm⟩
  simpa only [hu, continuousOn_univ] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f : E → F) (D : E → E →L[ℝ] F)
    (hp : ∀ x, 0 ≤ ℓ x → HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x)
    (hm : ∀ x, ℓ x ≤ 0 → HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x)
    (x : E) : HasFDerivAt f (D x) x := by
  have hpos : HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x := by
    by_cases hx : 0 ≤ ℓ x
    · exact hp x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) hℓ).closure_eq, Set.mem_ofPred_eq] using hx
  have hneg : HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x := by
    by_cases hx : ℓ x ≤ 0
    · exact hm x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le hℓ continuous_const).closure_eq, Set.mem_ofPred_eq] using hx
  have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = univ := by
    ext y
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  simpa only [hu, hasFDerivWithinAt_univ] using hpos.union hneg

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_levelGlue_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f g : E → F) (hf : ContinuousOn f {x | 0 ≤ ℓ x})
    (hg : ContinuousOn g {x | ℓ x ≤ 0})
    (heq : ∀ x, ℓ x = 0 → f x = g x) : Continuous (OAI.Analysis.PDE.Schauder.levelGlue ℓ f g) := by
  apply continuous_of_closed_halves ℓ hℓ
  · apply hf.congr
    intro x hx
    exact ite_eq_left hx
  · apply hg.congr
    intro x hx
    by_cases hp : 0 ≤ ℓ x
    · exact (ite_eq_left hp).trans (heq x (le_antisymm hx hp))
    · exact ite_eq_right hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFTaylorSeriesUpTo_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    {N : ℕ} (f g : E → F) (p q : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x})
    (hq : HasFTaylorSeriesUpToOn N g q {x | ℓ x ≤ 0})
    (heq : ∀ m ≤ N, ∀ x, ℓ x = 0 → p x m = q x m) :
    HasFTaylorSeriesUpTo N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f g)
      (fun x m => OAI.Analysis.PDE.Schauder.levelGlue ℓ (fun y => p y m) (fun y => q y m) x) := by
  constructor
  · intro x
    by_cases hx : 0 ≤ ℓ x
    · simpa only [OAI.Analysis.PDE.Schauder.levelGlue, ite_eq_left hx] using hp.zero_eq x hx
    · simpa only [OAI.Analysis.PDE.Schauder.levelGlue, ite_eq_right hx] using hq.zero_eq x (le_of_not_ge hx)
  · intro m hm
    have hmN : m < N := by exact_mod_cast hm
    apply hasFDerivAt_of_closed_halves ℓ hℓ
    · intro x hx
      simp only [OAI.Analysis.PDE.Schauder.levelGlue, ite_eq_left hx]
      apply (hp.fderivWithin m hm x hx).congr'
      · intro y hy
        exact ite_eq_left hy
      · exact hx
    · intro x hx
      have hd : OAI.Analysis.PDE.Schauder.levelGlue ℓ (fun y => p y m.succ) (fun y => q y m.succ) x = q x m.succ := by
        by_cases hp0 : 0 ≤ ℓ x
        · exact (ite_eq_left hp0).trans (heq _ (by omega) x (le_antisymm hx hp0))
        · exact ite_eq_right hp0
      rw [hd]
      apply (hq.fderivWithin m hm x hx).congr'
      · intro y hy
        by_cases hp0 : 0 ≤ ℓ y
        · exact (ite_eq_left hp0).trans (heq m (by omega) y (le_antisymm hy hp0))
        · exact ite_eq_right hp0
      · exact hx
  · intro m hm
    apply continuous_levelGlue_of_closed_halves ℓ hℓ _ _ (hp.cont m hm) (hq.cont m hm)
    exact heq m (by exact_mod_cast hm)

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1054

noncomputable section WrapFile1058
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

open OAI.Analysis.Normed.Function.Sobolev OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem taylor_zero (N : ℕ) (s : Set E) :
    HasFTaylorSeriesUpToOn N (fun _ : E => (0 : F))
      (fun _ : E => (0 : FormalMultilinearSeries ℝ E F)) s := by
  constructor
  · intro x hx
    rfl
  · intro m hm x hx
    convert (hasFDerivAt_const (𝕜 := ℝ)
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) x).hasFDerivWithinAt using 1
    ext v w
    rfl
  · intro m hm
    exact continuousOn_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem taylor_const_smul {N : ℕ} {s : Set E} {f : E → F}
    {p : E → FormalMultilinearSeries ℝ E F}
    (hp : HasFTaylorSeriesUpToOn N f p s) (c : ℝ) :
    HasFTaylorSeriesUpToOn N (fun x => c • f x) (fun x m => c • p x m) s := by
  constructor
  · intro x hx
    change c • (p x 0).curry0 = c • f x
    rw [hp.zero_eq x hx]
  · intro m hm x hx
    convert (hp.fderivWithin m hm x hx).const_smul c using 1
    ext v w
    rfl
  · intro m hm
    exact (hp.cont m hm).const_smul c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem taylor_finset_sum {N : ℕ} {s : Set E} {ι : Type*} (t : Finset ι)
    (f : ι → E → F) (p : ι → E → FormalMultilinearSeries ℝ E F)
    (hp : ∀ i ∈ t, HasFTaylorSeriesUpToOn N (f i) (p i) s) :
    HasFTaylorSeriesUpToOn N (fun x => ∑ i ∈ t, f i x)
      (fun x m => ∑ i ∈ t, p i x m) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine (taylor_zero (F := F) N s).congr_series ?_ |>.congr ?_
    · intro m hm x hx
      simp
    · intro x hx
      simp
  | @insert i t hi ih =>
    have hh := (hp i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
    refine (hh.congr ?_).congr_series ?_
    · intro x hx
      simp only [Finset.sum_insert hi, Pi.add_apply]
    · intro m hm x hx
      simp [Finset.sum_insert hi]
      rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectedValue (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j • f (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectedTaylor (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (p : E → FormalMultilinearSeries ℝ E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m => ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
    (p (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x) m).compContinuousLinearMap
      (fun _ => reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectedTaylor_boundary {N m : ℕ} (hm : m < N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (p : E → FormalMultilinearSeries ℝ E F)
    {x : E} (hx : ℓ x = 0) : reflectedTaylor N ℓ ν p x m = p x m := by
  unfold reflectedTaylor
  simp_rw [reflectionLinear_boundary ℓ ν _ hx]
  exact reflectionLinear_jet_moments hm ℓ ν (p x m)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectedTaylor_hasFTaylor {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    HasFTaylorSeriesUpToOn N (reflectedValue (N+1) ℓ ν f)
      (reflectedTaylor (N+1) ℓ ν p) {x | ℓ x ≤ 0} := by
  apply taylor_finset_sum
  intro j hj
  apply taylor_const_smul
  apply (hp.compContinuousLinearMap (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))).mono
  exact reflectionLinear_maps_negative ℓ ν hν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode_negative j).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_finite_reflection {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) := by
  apply HasFTaylorSeriesUpTo.contDiff
  apply hasFTaylorSeriesUpTo_levelGlue ℓ ℓ.continuous f _ p _ hp
    (reflectedTaylor_hasFTaylor ℓ ν hν f p hp)
  intro m hm x hx
  exact (reflectedTaylor_boundary (by omega) ℓ ν p hx).symm

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1058

noncomputable section WrapFile1059
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

open OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniqueDiffOn_positive_halfspace (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) :
    UniqueDiffOn ℝ {x | 0 ≤ ℓ x} := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge
      (show IsLinearMap ℝ (fun x => ℓ x) from ⟨ℓ.map_add, ℓ.map_smul⟩) 0
  · refine ⟨ν, ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hopen : IsOpen {x : E | (0 : ℝ) < ℓ x} :=
      isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) ℓ.continuous
    have hmem : ν ∈ {x : E | (0 : ℝ) < ℓ x} := by
      simpa only [Set.mem_ofPred_eq, hν] using (zero_lt_one : (0 : ℝ) < 1)
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    intro x hx
    change 0 ≤ ℓ x
    exact le_of_lt hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_extension_of_contDiffOn_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) ∧
      EqOn (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) f {x | 0 ≤ ℓ x} := by
  refine ⟨contDiff_finite_reflection ℓ ν hν f _
    (hf.ftaylorSeriesWithin (uniqueDiffOn_positive_halfspace ℓ ν hν)), ?_⟩
  intro x hx
  exact ite_eq_left hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_of_contDiffOn_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ∃ g : E → F, ContDiff ℝ N g ∧ EqOn g f {x | 0 ≤ ℓ x} :=
  ⟨_, contDiff_extension_of_contDiffOn_halfspace ℓ ν hν f hf⟩

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1059

noncomputable section WrapFile1060
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_cutoff_smul {N : ℕ} {s U : Set E} (hU : IsOpen U)
    (f : E → F) (hf : ContDiffOn ℝ N f (s ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ContDiffOn ℝ N (fun x => η x • f x) s := by
  intro x hx
  by_cases hxU : x ∈ U
  · have hfx : ContDiffWithinAt ℝ N f s x :=
      (contDiffWithinAt_inter (hU.mem_nhds hxU)).mp (hf x ⟨hx, hxU⟩)
    exact hη.contDiffAt.contDiffWithinAt.smul hfx
  · have hnot : x ∉ tsupport η := fun h => hxU (hsupport h)
    have he : (fun y => η y • f y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_of_local_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ∃ g : E → F, ContDiff ℝ N g ∧
      ∀ x, 0 ≤ ℓ x → η x = 1 → g x = f x := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_of_contDiffOn_halfspace ℓ ν hν
    (fun x => η x • f x) (contDiffOn_cutoff_smul hU f hf η hη hsupport)
  refine ⟨g, hg, ?_⟩
  intro x hx hηx
  simpa only [hηx, one_smul] using heq hx

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1060

noncomputable section WrapFile1061
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_halfball
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/2)) := by
  let b : ContDiffBump (0 : (EuclideanSpace ℝ (Fin m))) := ⟨R/2, 3*R/4, by positivity, by linarith⟩
  have hb : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ ball 0 R := by
    have hs : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (3*R/4) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      change b x ≠ 0 at hx
      by_contra hn
      have hdist : 3*R/4 ≤ dist x 0 := (lt_of_not_ge hn).le
      exact hx (b.zero_of_le_dist hdist)
    exact hs.trans (closedBall_subset_ball (by linarith))
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_of_local_halfspace ℓ ν hν
    isOpen_ball f hf b b.contDiff hb
  refine ⟨g, hg, ?_⟩
  intro x hx
  exact heq x hx.1 (b.one_of_mem_closedBall hx.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_coordinate_halfball
    (k : Fin m) {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ x k} ∩ ball 0 R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ x k} ∩ closedBall 0 (R/2)) := by
  exact exists_contDiff_extension_halfball (EuclideanSpace.proj k)
    (EuclideanSpace.single k 1) (by simp) hR f hf

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1061

noncomputable section WrapFile1062
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_in_chart
    (k : Fin m) (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0})
    (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ N G) (hP : ContDiff ℝ N P)
    {a : (EuclideanSpace ℝ (Fin m))} (hPa : P a = 0) {U V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (h0U : 0 ∈ U) (hV : IsOpen V) (haV : a ∈ V)
    (hGP : ∀ x ∈ V, G (P x) = x)
    (hside : ∀ z ∈ U, r (G z) ≤ 0 ↔ 0 ≤ z k) :
    ∃ W : Set (EuclideanSpace ℝ (Fin m)), IsOpen W ∧ a ∈ W ∧
      ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧ ∀ x ∈ W, r x ≤ 0 → g x = f x := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  have hfg : ContDiffOn ℝ N (fun z => f (G z))
      ({z | 0 ≤ z k} ∩ ball 0 R) := by
    exact hf.comp hG.contDiffOn (fun z hz => (hside z (hRU hz.2)).mpr hz.1)
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_extension_coordinate_halfball k hR
    (fun z => f (G z)) hfg
  refine ⟨V ∩ P ⁻¹' ball 0 (R/2), hV.inter (isOpen_ball.preimage hP.continuous),
    ⟨haV, ?_⟩, fun x => g (P x), hg.comp hP, ?_⟩
  · simpa only [mem_preimage, hPa, mem_ball, dist_self] using (show 0 < R/2 by positivity)
  · intro x hx hxr
    have hxU : P x ∈ U := hRU (ball_subset_ball (by linarith : R / 2 ≤ R) hx.2)
    have hpos : 0 ≤ P x k := (hside (P x) hxU).mp (by simpa only [hGP x hx.1] using hxr)
    exact (hgeq ⟨hpos, ball_subset_closedBall hx.2⟩).trans (congrArg f (hGP x hx.1))

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1062

noncomputable section WrapFile1949
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.Calculus.FiniteExtension OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyTerm_iteratedFDeriv {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (i : ReflectionIndex) (x : E) :
    iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x =
      seeleyWeight i • (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).compContinuousLinearMap
        (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)) := by
  have hc : ContDiff ℝ q (fun y => f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) :=
    (hf.of_le (by exact_mod_cast hq)).comp (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).contDiff
  rw [iteratedFDeriv_const_smul_apply' (a := seeleyWeight i) hc.contDiffAt]
  exact congrArg (fun A => seeleyWeight i • A)
    ((OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).iteratedFDeriv_comp_right hf x (by exact_mod_cast hq))

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyTerm_jet_bound {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B)
    (i : ReflectionIndex) (x : E) :
    ‖iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x‖ ≤
      (B*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
        (|seeleyWeight i| * |seeleyNode i|^q) := by
  rw [seeleyTerm_iteratedFDeriv hq ℓ ν hf i x,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |seeleyWeight i| * (‖iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)‖ *
        ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).norm_compContinuousLinearMap_le
        (fun _ : Fin q => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))
    _ ≤ |seeleyWeight i| * (B *
        ((‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |seeleyNode i|)^q) := by
      gcongr
      · exact hb _
      · exact reflectionLinear_norm_le ℓ ν i
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyReflection_contDiff_and_jet {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (seeleyReflection ℓ ν f) ∧
      ∀ q ≤ N, ∀ x,
        iteratedFDeriv ℝ q (seeleyReflection ℓ ν f) x =
          ∑' i : ReflectionIndex, seeleyWeight i •
            (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).compContinuousLinearMap
              (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)) := by
  let v (q : ℕ) (i : ReflectionIndex) :=
    (B q*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
      (|seeleyWeight i| * |seeleyNode i|^q)
  have hv (q : ℕ) (_ : (q : ℕ∞) ≤ N) : Summable (v q) :=
    (seeley_abs_moment_summable q).mul_left _
  have hs (i : ReflectionIndex) : ContDiff ℝ N
      (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) :=
    (hf.comp (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).contDiff).const_smul _
  have hd (q : ℕ) (i : ReflectionIndex) (x : E) (hq : (q : ℕ∞) ≤ N) :
      ‖iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x‖ ≤ v q i := by
    have hqn : q ≤ N := by exact_mod_cast hq
    exact seeleyTerm_jet_bound hqn ℓ ν hf (B q) (hB q hqn) (hb q hqn) i x
  constructor
  · exact contDiff_tsum (N := (N : ℕ∞)) hs hv hd
  · intro q hq x
    unfold seeleyReflection
    rw [iteratedFDeriv_tsum_apply (N := (N : ℕ∞)) hs hv hd (by exact_mod_cast hq)]
    apply tsum_congr
    intro i
    exact seeleyTerm_iteratedFDeriv hq ℓ ν hf i x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyExtension_contDiff_of_bounded_jets {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  obtain ⟨hs,hjet⟩ := seeleyReflection_contDiff_and_jet ℓ ν hf B hB hb
  apply HasFTaylorSeriesUpTo.contDiff
  apply OAI.Analysis.Calculus.FiniteExtension.hasFTaylorSeriesUpTo_levelGlue ℓ ℓ.continuous f (seeleyReflection ℓ ν f)
    (ftaylorSeries ℝ f) (ftaylorSeries ℝ (seeleyReflection ℓ ν f))
    (hf.ftaylorSeries.hasFTaylorSeriesUpToOn _) (hs.ftaylorSeries.hasFTaylorSeriesUpToOn _)
  intro q hq x hx
  change iteratedFDeriv ℝ q f x = iteratedFDeriv ℝ q (seeleyReflection ℓ ν f) x
  rw [hjet q hq x]
  simp_rw [OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_boundary ℓ ν _ hx]
  exact (seeley_jet_moments ℓ ν (iteratedFDeriv ℝ q f x)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyExtension_contDiff_of_compact {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (hc : HasCompactSupport f) : ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  have hb (q : ℕ) (hq : q ≤ N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast hq)).bounded_above_of_compact_support
      (hc.iteratedFDeriv q)
    exact ⟨max 0 B,le_max_left _ _,fun x => (hB x).trans (le_max_right _ _)⟩
  choose B hB0 hB using hb
  let C (q : ℕ) := if hq : q ≤ N then B q hq else 0
  apply seeleyExtension_contDiff_of_bounded_jets ℓ ν hf C
  · intro q hq
    simpa only [C,dite_eq_left hq] using hB0 q hq
  · intro q hq x
    simpa only [C,dite_eq_left hq] using hB q hq x

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1949
