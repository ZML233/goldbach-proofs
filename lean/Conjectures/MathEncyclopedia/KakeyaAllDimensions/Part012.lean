import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part001
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part002

noncomputable section WrapFile0299
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def movingEmbed (e c : ℂ) : Quaternion ℝ :=
  (c.re : Quaternion ℝ) + (complexK e * qi) * (c.im : Quaternion ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingEmbed_star (e c : ℂ) : star (movingEmbed e c) = movingEmbed e (star c) := by
  ext <;> simp [movingEmbed, complexK, qi] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingEmbed_multiply (e : ℂ) (he : Complex.normSq e = 1) (c d : ℂ) :
    movingEmbed e c * movingEmbed e d = movingEmbed e (c * d) :=
  movingEmbedding_mul e he c d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingUnit_normSq {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    Complex.normSq (movingUnit z) = 1 := by
  have hh := congrArg Complex.re (movingUnit_mul_star z hY)
  simpa [Complex.normSq_apply, Complex.mul_re, Complex.star_def] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def modeCovector {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (a : Index d) : ℝ :=
  κ * realPhaseRow v a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseComplex {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℂ :=
  ⟨phaseF cR cI L x, phaseG cR cI L x⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def crossReal (cR cI dR dI : ℝ) : ℝ := cR * dR + cI * dI
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def crossImag (cR cI dR dI : ℝ) : ℝ := cR * dI - cI * dR

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseArgument_difference {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) :
    phaseArgument (phaseDifference κ κ' v v') x =
      phaseArgument (modeCovector κ' v') x - phaseArgument (modeCovector κ v) x := by
  simp [phaseArgument, phaseDifference, modeCovector, sub_mul, Finset.sum_sub_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseComplex_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) :
    star (phaseComplex cR cI (modeCovector κ v) x) *
        phaseComplex dR dI (modeCovector κ' v') x =
      phaseComplex (crossReal cR cI dR dI) (crossImag cR cI dR dI)
        (phaseDifference κ κ' v v') x := by
  apply Complex.ext <;> simp only [phaseComplex, phaseF, phaseG, crossReal, crossImag,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, phaseArgument_difference, Real.cos_sub, Real.sin_sub] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  Real.exp (-(d : ℝ) / 2 * Real.log ‖z none‖ -
    κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem modeEnvelope_product {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    modeEnvelope κ v z * modeEnvelope κ' v' z = gaussianField κ κ' v v' z := by
  unfold modeEnvelope gaussianField gaussianPair gaussianLog
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  movingEmbed (movingUnit z)
    ((modeEnvelope κ v z : ℂ) * phaseComplex cR cI (modeCovector κ v) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_amplitude_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    star ((modeEnvelope κ v z : ℂ) * phaseComplex cR cI (modeCovector κ v) x) *
        ((modeEnvelope κ' v' z : ℂ) * phaseComplex dR dI (modeCovector κ' v') x) =
      (gaussianField κ κ' v v' z : ℂ) *
        phaseComplex (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x := by
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← modeEnvelope_product κ κ' v v' z, Complex.ofReal_mul,
    ← phaseComplex_cross κ κ' cR cI dR dI v v' x]
  simp only [Complex.star_def]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem modeAmplitude_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z =
      ((gaussianField κ κ' v v' z *
        phaseF (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x : ℝ) : Quaternion ℝ) +
      ((gaussianField κ κ' v v' z *
        phaseG (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x : ℝ) : Quaternion ℝ) * complexK (movingUnit z) * qi := by
  unfold modeAmplitude
  rw [movingEmbed_star, movingEmbed_multiply _ (movingUnit_normSq z hY),
    complex_amplitude_cross]
  ext <;> simp [movingEmbed, phaseComplex, complexK, qi] <;> ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0299

noncomputable section WrapFile0300
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def modeCurrentTerm {d : ℕ} (κ κ' cR cI dR dI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : Quaternion ℝ :=
  complexK (tangentField v z a) *
    (star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z) *
      star (complexK (tangentField v' z b))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem modeCurrentTerm_pair {d : ℕ} (κ κ' cR cI dR dI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    modeCurrentTerm κ κ' cR cI dR dI v v' x z a b +
        modeCurrentTerm κ' κ dR dI cR cI v' v x z a b =
      wavePairedQuaternion κ κ' (crossReal cR cI dR dI) (crossImag cR cI dR dI)
        v v' x z a b := by
  let f : ℝ := gaussianField κ κ' v v' z *
    phaseF (crossReal cR cI dR dI) (crossImag cR cI dR dI) (phaseDifference κ κ' v v') x
  let g : ℝ := gaussianField κ κ' v v' z *
    phaseG (crossReal cR cI dR dI) (crossImag cR cI dR dI) (phaseDifference κ κ' v v') x
  have hp : star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z =
      (f : Quaternion ℝ) + (g : Quaternion ℝ) * complexK (movingUnit z) * qi :=
    modeAmplitude_cross κ κ' cR cI dR dI v v' x z hY
  have hp' : star (modeAmplitude κ' dR dI v' x z) * modeAmplitude κ cR cI v x z =
      (f : Quaternion ℝ) - (g : Quaternion ℝ) * complexK (movingUnit z) * qi := by
    have hh := congrArg star hp
    simp only [star_mul, star_star] at hh
    rw [hh]
    ext <;> simp [complexK, qi] <;> ring
  unfold modeCurrentTerm
  rw [hp, hp', paired_current_expansion]
  simp only [wavePairedQuaternion, quaternionPair, wavePairedC, wavePairedE, pairedC, pairedE,
    f, g, Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseF_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseF (r * cR) (r * cI) L x = r * phaseF cR cI L x := by unfold phaseF; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseG_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseG (r * cR) (r * cI) L x = r * phaseG cR cI L x := by unfold phaseG; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem wavePairedQuaternion_scale {d : ℕ} (r κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    wavePairedQuaternion κ κ' (r * cR) (r * cI) v v' x z a b =
      (r : Quaternion ℝ) * wavePairedQuaternion κ κ' cR cI v v' x z a b := by
  simp only [wavePairedQuaternion, quaternionPair, wavePairedC, wavePairedE,
    phaseF_scale, phaseG_scale, Complex.ofReal_mul]
  ext <;> simp [complexK, qi] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def modeCurrent {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  currentMatrix (ratio z) (fun j i => (v j i : ℂ))
    (fun j => modeAmplitude (κ j) (cR j) (cI j) (v j) x z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem modeCurrent_expand {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    modeCurrent κ cR cI v x z a b =
      ∑ j, ∑ k, modeCurrentTerm (κ j) (κ k) (cR j) (cI j) (cR k) (cI k)
        (v j) (v k) x z a b := by
  simp only [modeCurrent, currentMatrix, OAI.Analysis.Calculus.Quaternion.outer, currentColumn,
    star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum, modeCurrentTerm, tangentField]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem modeCurrent_paired_expansion {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    modeCurrent κ cR cI v x z a b =
      ∑ p : ι × ι, wavePairedQuaternion (κ p.1) (κ p.2)
        ((1 / 2 : ℝ) * crossReal (cR p.1) (cI p.1) (cR p.2) (cI p.2))
        ((1 / 2 : ℝ) * crossImag (cR p.1) (cI p.1) (cR p.2) (cI p.2))
        (v p.1) (v p.2) x z a b := by
  simp_rw [wavePairedQuaternion_scale, ← modeCurrentTerm_pair _ _ _ _ _ _ _ _ x z hY]
  rw [Fintype.sum_prod_type]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k => modeCurrentTerm (κ k) (κ j) (cR k) (cI k) (cR j) (cI j)
    (v k) (v j) x z a b)]
  rw [← modeCurrent_expand]
  rw [← add_mul]
  have hh : ((1 / 2 : ℝ) : Quaternion ℝ) + ((1 / 2 : ℝ) : Quaternion ℝ) = 1 := by
    rw [← Quaternion.coe_add, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num,
      Quaternion.coe_one]
  rw [hh, one_mul]

end
end OAI.Analysis.Calculus.Current
end WrapFile0300

noncomputable section WrapFile0301
namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Topology Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionDivergence_congr_on_nonzero {d : ℕ}
    (F G : Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (heq : ∀ a q w, w none ≠ 0 → F a q w = G a q w)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    quaternionDivergence F x z = quaternionDivergence G x z := by
  have hr (a : Index d) : quaternionRealD (F a) x z a = quaternionRealD (G a) x z a := by
    unfold quaternionRealD
    congr 1
    funext t
    exact heq a _ z hY
  have hi (a : Index d) (c : ℂ) :
      quaternionImagD (F a) x z a c = quaternionImagD (G a) x z a c := by
    unfold quaternionImagD
    apply Filter.EventuallyEq.deriv_eq
    have hn : ∀ᶠ t : ℝ in 𝓝 0, imaginaryLine z (Pi.single a c) t none ≠ 0 :=
      (hasDerivAt_imaginaryLine z (Pi.single a c) none).continuousAt.eventually_ne
        (by simpa only [imaginaryLine_zero] using hY)
    filter_upwards [hn] with t ht
    exact heq a x _ ht
  unfold quaternionDivergence
  apply Finset.sum_congr rfl
  intro a _
  rw [hr, hi, hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem modeCurrent_divergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => modeCurrent κ cR cI v q w a b) x z = 0 := by
  rw [quaternionDivergence_congr_on_nonzero _ _
    (fun a q w hw => modeCurrent_paired_expansion κ cR cI v q w hw a b) x z hY]
  exact wavePairedQuaternion_finset_divergence Finset.univ
    (fun p : ι × ι => κ p.1) (fun p : ι × ι => κ p.2)
    (fun p : ι × ι => (1 / 2 : ℝ) * crossReal (cR p.1) (cI p.1) (cR p.2) (cI p.2))
    (fun p : ι × ι => (1 / 2 : ℝ) * crossImag (cR p.1) (cI p.1) (cR p.2) (cI p.2))
    (fun p : ι × ι => v p.1) (fun p : ι × ι => v p.2) x z hY b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def frequencyNormalization (d : ℕ) (κ : ℝ) : ℝ := κ ^ ((d : ℝ) / 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalizedModeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  modeAmplitude κ (frequencyNormalization d κ * cR) (frequencyNormalization d κ * cI) v x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseComplex_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseComplex (r * cR) (r * cI) L x = (r : ℂ) * phaseComplex cR cI L x := by
  apply Complex.ext <;> simp [phaseComplex, phaseF_scale, phaseG_scale]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedEnvelope_formula {d : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    frequencyNormalization d κ * modeEnvelope κ v z =
      (κ / ‖z none‖) ^ ((d : ℝ) / 2) *
        Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) := by
  have hy : 0 < ‖z none‖ := norm_pos_iff.mpr hY
  rw [Real.div_rpow hκ.le hy.le, Real.rpow_def_of_pos hy]
  unfold frequencyNormalization modeEnvelope
  rw [show -(d : ℝ) / 2 * Real.log ‖z none‖ -
      κ * ‖z none‖ / 2 * squaredDistance (ratio z) v =
      -(Real.log ‖z none‖ * ((d : ℝ) / 2)) +
        (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) by ring,
    Real.exp_add, Real.exp_neg]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedModeAmplitude_formula {d : ℕ} (κ cR cI : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    normalizedModeAmplitude κ cR cI v x z =
      movingEmbed (movingUnit z)
        (((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
          Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) : ℝ) *
          phaseComplex cR cI (modeCovector κ v) x) := by
  unfold normalizedModeAmplitude modeAmplitude
  rw [phaseComplex_scale, ← normalizedEnvelope_formula κ hκ v z hY]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def waveCurrent {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  currentMatrix (ratio z) (fun j i => (v j i : ℂ))
    (fun j => normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_divergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => waveCurrent κ cR cI v q w a b) x z = 0 :=
  modeCurrent_divergence κ
    (fun j => frequencyNormalization d (κ j) * cR j)
    (fun j => frequencyNormalization d (κ j) * cI j) v x z hY b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    (waveCurrent κ cR cI v x z).IsHermitian :=
  currentMatrix_isHermitian _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_quadratic_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (∑ a, star (ξ a) * (waveCurrent κ cR cI v x z *ᵥ ξ) a).re :=
  currentMatrix_quadratic_nonneg _ _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_image_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (ξ : Index d → Quaternion ℝ) :
    ∑ a, complexK (phaseRow (ratio z) a) * (waveCurrent κ cR cI v x z *ᵥ ξ) a = 0 :=
  currentMatrix_image_tangent _ _ _ _

end
end OAI.Analysis.Calculus.Current
end WrapFile0301

noncomputable section WrapFile0302
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realQCLM : ℝ →L[ℝ] Quaternion ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexKCLM : ℂ →L[ℝ] Quaternion ℝ :=
  Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight (complexK Complex.I)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realQCLM_apply (r : ℝ) : realQCLM r = (r : Quaternion ℝ) := by
  ext <;> simp [realQCLM]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexKCLM_apply (c : ℂ) : complexKCLM c = complexK c := by
  ext <;> simp [complexKCLM, complexK]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_complexK : ContDiff ℝ ⊤ (fun c : ℂ => complexK c) := by
  have heq : (fun c : ℂ => complexK c) = complexKCLM :=
    funext (fun c => (complexKCLM_apply c).symm)
  rw [heq]
  exact complexKCLM.contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionReCLM : Quaternion ℝ →L[ℝ] ℝ :=
  { QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1) with cont := Quaternion.continuous_re }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_starQ : ContDiff ℝ ⊤ (star : Quaternion ℝ → Quaternion ℝ) := by
  have hr : ContDiff ℝ ⊤ (fun q : Quaternion ℝ => (q.re : Quaternion ℝ)) := by
    convert realQCLM.contDiff.comp quaternionReCLM.contDiff using 1
    funext q
    exact (realQCLM_apply _).symm
  convert (hr.add hr).sub contDiff_id using 1
  funext q
  ext <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_movingEmbed :
    ContDiff ℝ ⊤ (fun p : ℂ × ℂ => movingEmbed p.1 p.2) := by
  have he : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => complexK p.1) :=
    contDiff_complexK.comp contDiff_fst
  have hr : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.re : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    funext p
    exact (realQCLM_apply _).symm
  have hi : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.im : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.im) :=
      Complex.imCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    funext p
    exact (realQCLM_apply _).symm
  exact hr.add ((he.mul contDiff_const).mul hi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_ratio {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) (i : Fin d) :
    ContDiffAt ℝ ⊤ (fun w => ratio w i) z := by
  unfold ratio
  simp only [div_eq_mul_inv]
  fun_prop (disch := assumption)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_movingUnit {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (movingUnit (d := d)) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ (fun _ => ℂ) none z).norm ℂ hY
  have hC : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => (‖w none‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hy
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  change ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => w none / (‖w none‖ : ℂ)) z
  simpa only [div_eq_mul_inv] using
    (contDiffAt_apply ℝ (fun _ => ℂ) none z).mul (hC.fun_inv hn)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (modeEnvelope κ v) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ (fun _ => ℂ) none z).norm ℂ hY
  have hn : ‖z none‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hd : ContDiffAt ℝ ⊤ (fun w => squaredDistance (ratio w) v) z := by
    apply ContDiffAt.sum
    intro i _
    exact ((contDiffAt_ratio z hY i).sub contDiffAt_const).norm_sq ℂ
  unfold modeEnvelope
  fun_prop (disch := assumption)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_phaseComplex {d : ℕ} (cR cI : ℝ) (L : Index d → ℝ) :
    ContDiff ℝ ⊤ (phaseComplex cR cI L) := by
  have hF : ContDiff ℝ ⊤ (phaseF cR cI L) := by unfold phaseF phaseArgument; fun_prop
  have hG : ContDiff ℝ ⊤ (phaseG cR cI L) := by unfold phaseG phaseArgument; fun_prop
  have heq : phaseComplex cR cI L =
      (fun x => (phaseF cR cI L x : ℂ) + Complex.I * (phaseG cR cI L x : ℂ)) := by
    funext x
    apply Complex.ext <;> simp [phaseComplex]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hF).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hG))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeAmplitude κ cR cI v p.1 p.2)
      (x, z) := by
  have he := (contDiffAt_movingUnit z hY).comp (x, z) contDiffAt_snd
  have hn := (contDiffAt_modeEnvelope κ v z hY).comp (x, z) contDiffAt_snd
  have hp := (contDiff_phaseComplex cR cI (modeCovector κ v)).contDiffAt.comp (x, z) contDiffAt_fst
  have hnc : ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => (modeEnvelope κ v p.2 : ℂ)) (x, z) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.contDiffAt.comp (x, z) hn
  simpa only [Function.comp_def, modeAmplitude] using
    contDiff_movingEmbed.contDiffAt.comp (x, z) (he.prodMk (hnc.mul hp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    ContDiffAt ℝ ⊤ (fun w => tangentField v w a) z := by
  have hr := contDiffAt_ratio z hY
  cases a with
  | none => exact contDiffAt_const
  | some a =>
    cases a with
    | none =>
      change ContDiffAt ℝ ⊤ (fun w => -(∑ i, ratio w i * (v i : ℂ)) / 2) z
      fun_prop
    | some i =>
      change ContDiffAt ℝ ⊤ (fun w => ((v i : ℂ) + ratio w i) / 2) z
      fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_modeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeCurrent κ cR cI v p.1 p.2 a b)
      (x, z) := by
  have hχ (a : Index d) : ContDiffAt ℝ ⊤
      (fun p : (Index d → ℝ) × (Index d → ℂ) =>
        currentColumn (ratio p.2) (fun j i => (v j i : ℂ))
          (fun j => modeAmplitude (κ j) (cR j) (cI j) (v j) p.1 p.2) a) (x, z) := by
    apply ContDiffAt.sum
    intro j _
    have hV := (contDiffAt_tangentField (v j) z hY a).comp (x, z) contDiffAt_snd
    exact (contDiff_complexK.contDiffAt.comp (x, z) hV).mul
      (contDiff_starQ.contDiffAt.comp (x, z)
        (contDiffAt_modeAmplitude (κ j) (cR j) (cI j) (v j) x z hY))
  exact (hχ a).mul (contDiff_starQ.contDiffAt.comp (x, z) (hχ b))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_waveCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => waveCurrent κ cR cI v p.1 p.2 a b)
      (x, z) :=
  contDiffAt_modeCurrent κ
    (fun j => frequencyNormalization d (κ j) * cR j)
    (fun j => frequencyNormalization d (κ j) * cI j) v x z hY a b

end
end OAI.Analysis.Calculus.Current
end WrapFile0302

noncomputable section WrapFile0303
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def threeSlotMatrixDerivative {d : ℕ}
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ))
    (x : Index d → ℝ) (z : Index d → ℂ)
    (p : Index d × Fin 3) : Matrix (Index d) (Index d) (Quaternion ℝ) := fun r s =>
  ![quaternionRealD (fun q w => A q w r s) x z p.1,
    quaternionImagD (fun q w => A q w r s) x z p.1 1,
    quaternionImagD (fun q w => A q w r s) x z p.1 Complex.I] p.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_eq_quaternionDivergence {d : ℕ}
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ))
    (x : Index d → ℝ) (z : Index d → ℂ) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b =
      quaternionDivergence (fun a q w => A q w a b) x z := by
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence quaternionDivergence
  apply Finset.sum_congr rfl
  intro a _
  simp [threeSlotMatrixDerivative, OAI.Analysis.Calculus.Quaternion.threeSlots, Fin.sum_univ_succ, qi, qj]
  ext <;> simp <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_strongDivergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (waveCurrent κ cR cI v) x z) b = 0 := by
  rw [strongDivergence_eq_quaternionDivergence]
  exact waveCurrent_divergence κ cR cI v x z hY b

end
end OAI.Analysis.Calculus.Current
end WrapFile0303

noncomputable section WrapFile0306
namespace OAI.Analysis.Calculus.Quaternion

noncomputable section
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_norm_sq_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℝ (fderiv ℝ f) x v) w) +
        inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w)) := by
  have hf₁ := hf.differentiableAt (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu := hf.norm_sq ℝ
  have hu₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (fun y => fderiv ℝ (fun q => ‖f q‖ ^ 2) y w) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    rw [(hy.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.fderiv]
    simp
  have hleft := congrArg (fun L : E →L[ℝ] ℝ => L v) heq.fderiv_eq
  rw [fderiv_clm_apply hu₂ (differentiableAt_const w)] at hleft
  have hfw := hf₂.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hr := (hf₁.hasFDerivAt.inner ℝ hfw).const_mul (2 : ℝ)
  rw [hr.fderiv] at hleft
  simpa [fderivInnerCLM] using hleft

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_norm_sq_holomorphic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℂ (fderiv ℂ f) x v) w) +
        inner ℝ (fderiv ℂ f x v) (fderiv ℂ f x w)) := by
  rw [hessian_norm_sq_comp (hf.restrict_scalars ℝ)]
  have hD := ((hf.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hH := congrArg (fun L => L ![v, w])
    (hf.restrictScalars_iteratedFDeriv (𝕜 := ℝ))
  simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply] at hH
  change (fderiv ℂ (fderiv ℂ f) x v) w = (fderiv ℝ (fderiv ℝ f) x v) w at hH
  rw [← hH, hD]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def imaginarySlot : Fin 3 → ℂ := ![0, 1, Complex.I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def imaginaryDirection {ι : Type*} [DecidableEq ι] (a : ι) (α : Fin 3) : ι → ℂ :=
  imaginarySlot α • Pi.single a 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def imaginaryHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → ℝ) (z : ι → ℂ) : Matrix ι ι Q :=
  hessianMap threeSlots (fun p q =>
    (fderiv ℝ (fderiv ℝ u) z (imaginaryDirection p.1 p.2)) (imaginaryDirection q.1 q.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def imaginaryGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → ℝ) (z : ι → ℂ) : ι → Q :=
  fun a => ∑ α : Fin 3, (fderiv ℝ u z (imaginaryDirection a α)) • threeSlots α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryGradient_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℂ f z) (a : ι) :
    imaginaryGradient (fun y => ‖f y‖ ^ 2) z a =
      (2 : ℝ) • (OAI.Analysis.Calculus.Current.complexK
        (star (fderiv ℂ f z (Pi.single a 1)) * f z) * OAI.Analysis.Calculus.Current.qi) := by
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv
  simp only [imaginaryGradient, hd]
  simp only [two_smul,
    imaginaryDirection]
  ext <;> simp [imaginarySlot, threeSlots, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi,
    Fin.sum_univ_succ] ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem holomorphic_hessian_algebra (u ja jb h : ℂ) :
    (∑ α : Fin 3, ∑ β : Fin 3,
      (2 * (inner ℝ u (imaginarySlot α * imaginarySlot β * h) +
        inner ℝ (imaginarySlot α * ja) (imaginarySlot β * jb))) •
          (threeSlots α * star (threeSlots β))) =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star ja * jb) := by
  ext <;> simp [imaginarySlot, threeSlots, OAI.Analysis.Calculus.Current.complexK, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryHessian_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : ContDiffAt ℂ 2 f z) (a b : ι) :
    imaginaryHessian (fun y => ‖f y‖ ^ 2) z a b =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK
        (star (fderiv ℂ f z (Pi.single a 1)) * fderiv ℂ f z (Pi.single b 1)) := by
  have hD (c : ι) (α : Fin 3) :
      fderiv ℂ f z (imaginaryDirection c α) =
        imaginarySlot α * fderiv ℂ f z (Pi.single c 1) := by
    simp only [imaginaryDirection, map_smul, smul_eq_mul]
  have hH (α β : Fin 3) :
      (fderiv ℂ (fderiv ℂ f) z (imaginaryDirection a α)) (imaginaryDirection b β) =
        imaginarySlot α * imaginarySlot β *
          ((fderiv ℂ (fderiv ℂ f) z (Pi.single a 1)) (Pi.single b 1)) := by
    simp only [imaginaryDirection, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [imaginaryHessian, hessianMap, hessian_norm_sq_holomorphic hf, hD, hH]
  exact holomorphic_hessian_algebra _ _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (s : Finset κ) (f : κ → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, f i y)) x v) w =
      ∑ i ∈ s, (fderiv ℝ (fderiv ℝ (f i)) x v) w := by
  have heq : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ s, fderiv ℝ (f i) y) := by
    have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y := by
      apply (Filter.eventually_all_finset s).mpr
      intro i hi
      exact (hf i hi).eventually (by norm_num)
    filter_upwards [he] with y hy
    exact fderiv_fun_sum (fun i hi => (hy i hi).differentiableAt (by norm_num))
  rw [heq.fderiv_eq, fderiv_fun_sum (fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp only [sum_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryHessian_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℝ) {z : ι → ℂ} (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) :
    imaginaryHessian (fun y => ∑ i, f i y) z = ∑ i, imaginaryHessian (f i) z := by
  apply Matrix.ext
  intro a b
  simp only [imaginaryHessian, hessianMap, hessian_finset_sum _ _ (fun i _ => hf i),
    Finset.sum_smul, Matrix.sum_apply]
  conv_lhs =>
    arg 2
    ext α
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryHessian_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℝ) (c : ℝ) (z : ι → ℂ) :
    imaginaryHessian (fun y => f y - c) z = imaginaryHessian f z := by
  have he : fderiv ℝ (fun y => f y - c) = fderiv ℝ f := by
    funext y
    exact fderiv_sub_const c
  simp only [imaginaryHessian, he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryGradient_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℝ) (c : ℝ) (z : ι → ℂ) :
    imaginaryGradient (fun y => f y - c) z = imaginaryGradient f z := by
  funext a
  simp only [imaginaryGradient, fderiv_sub_const]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryGradient_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℝ) {z : ι → ℂ} (hf : ∀ i, DifferentiableAt ℝ (f i) z) (a : ι) :
    imaginaryGradient (fun y => ∑ i, f i y) z a = ∑ i, imaginaryGradient (f i) z a := by
  simp only [imaginaryGradient, fderiv_fun_sum (fun i _ => hf i), sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

open scoped Matrix in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryHessian_holomorphic_squares {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℂ) {z : ι → ℂ} (hf : ∀ i, ContDiffAt ℂ 2 (f i) z) :
    imaginaryHessian (fun y => ∑ i, ‖f i y‖ ^ 2) z =
      (4 : ℝ) • ((Matrix.of (fun i a => OAI.Analysis.Calculus.Current.complexK
          (fderiv ℂ (f i) z (Pi.single a 1))))ᴴ *
        Matrix.of (fun i a => OAI.Analysis.Calculus.Current.complexK (fderiv ℂ (f i) z (Pi.single a 1)))) := by
  rw [imaginaryHessian_sum _ (fun i => (hf i).restrict_scalars ℝ |>.norm_sq ℂ)]
  apply Matrix.ext
  intro a b
  simp only [Matrix.sum_apply, imaginaryHessian_norm_sq (hf _), Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, OAI.Analysis.Calculus.Current.complexK_star,
    ← map_mul, Finset.smul_sum]

end
end OAI.Analysis.Calculus.Quaternion
end WrapFile0306

noncomputable section WrapFile0304
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberQuadratic {d : ℕ} (W : Fin d → ℂ) : ℂ := ∑ i, W i * W i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberDenominator {d : ℕ} (W : Fin d → ℂ) : ℂ := 1 + fiberQuadratic W / 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberInverse {d : ℕ} (T : ℂ) (W : Fin d → ℂ) (F : ℂ) : Index d → ℂ
  | none => (T + F) / fiberDenominator W
  | some none => (T + F) / fiberDenominator W - T
  | some (some i) => W i * ((T + F) / fiberDenominator W)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fiberQuadratic_le {d : ℕ} (W : Fin d → ℂ) :
    ‖fiberQuadratic W‖ ≤ ∑ i, ‖W i‖ ^ 2 := by
  calc
    ‖fiberQuadratic W‖ ≤ ∑ i, ‖W i * W i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, pow_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDenominator_ne_zero {d : ℕ} (W : Fin d → ℂ)
    (hW : (∑ i, ‖W i‖ ^ 2) < 2) : fiberDenominator W ≠ 0 := by
  have hb := norm_fiberQuadratic_le W
  have hsmall : ‖fiberQuadratic W / 2‖ < 1 := by
    rw [norm_div]
    norm_num
    linarith
  intro h
  have heq : fiberQuadratic W / 2 = -1 := by
    have := h
    unfold fiberDenominator at this
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using this)
  rw [heq] at hsmall
  norm_num at hsmall

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberInverse_Y_ne_zero {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    fiberInverse T W F none ≠ 0 := div_ne_zero hN hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratio_fiberInverse {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    ratio (fiberInverse T W F) = W := by
  funext i
  simp [ratio, fiberInverse, div_ne_zero hN hD]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberInverse_time {d : ℕ} (T F : ℂ) (W : Fin d → ℂ) :
    fiberInverse T W F none - fiberInverse T W F (some none) = T := by
  simp [fiberInverse]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fiberInverse_phi_algebra (T F q : ℂ)
    (_ : T + F ≠ 0) (hD : 1 + q / 2 ≠ 0) :
    (T + F) / (1 + q / 2) - T +
      q * ((T + F) / (1 + q / 2)) ^ 2 / (2 * ((T + F) / (1 + q / 2))) = F := by
  have h2 : 2 + q ≠ 0 := by
    intro h
    apply hD
    linear_combination h / 2
  field_simp [h2]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phi_fiberInverse {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    phi (fiberInverse T W F) = F := by
  have hs (Y : ℂ) : (∑ i, (W i * Y) * (W i * Y)) = fiberQuadratic W * Y ^ 2 := by
    simp only [fiberQuadratic, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [phi, fiberInverse]
  rw [hs]
  exact fiberInverse_phi_algebra T F (fiberQuadratic W) hN hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => 10 * phi z / (a : ℂ)
  | some i => ratio z i / (w : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
  (∑ i, ‖fiberMap w a z i‖ ^ 2) - 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDefining_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberDefining w a z =
      (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 + 100 * ‖phi z‖ ^ 2 / a ^ 2 - 1 := by
  simp only [fiberDefining, Fintype.sum_option, fiberMap, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  norm_num
  rw [← Finset.sum_div]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_phi_real {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (phi : (Index d → ℂ) → ℂ) z := by
  unfold phi
  simp only [div_eq_mul_inv]
  fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    ContDiffAt ℝ ⊤ (fun q => fiberMap w a q i) z := by
  cases i with
  | none => exact (contDiffAt_const.mul (contDiffAt_phi_real z hY)).div_const _
  | some i => exact (contDiffAt_ratio z hY i).div_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberDefining w a) z := by
  apply ContDiffAt.sub _ contDiffAt_const
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_fiberMap w a z hY i).norm_sq ℂ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_ratio_bound {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : 0 < w) (hr : fiberDefining w a z ≤ 0) :
    (∑ i, ‖ratio z i‖ ^ 2) ≤ w ^ 2 := by
  rw [fiberDefining_formula] at hr
  have hp : 0 ≤ 100 * ‖phi z‖ ^ 2 / a ^ 2 := by positivity
  have hb : (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 ≤ 1 := by linarith
  exact (div_le_one (sq_pos_of_pos hw)).mp hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDenominator_ne_zero_on_fiber {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) : fiberDenominator (ratio z) ≠ 0 := by
  apply fiberDenominator_ne_zero
  have hb := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  linarith

end
end OAI.Analysis.Calculus.Current
end WrapFile0304

noncomputable section WrapFile0305
namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ratioRow {d : ℕ} (z : Index d → ℂ) (i : Fin d) : Index d → ℂ
  | none => -ratio z i / z none
  | some none => 0
  | some (some j) => if j = i then 1 / z none else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratioRow_apply {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) (i : Fin d) :
    (∑ b, ratioRow z i b * h b) = ratioSlope z h i := by
  simp [Fintype.sum_option, ratioRow, ratioSlope, ratio]
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Index d) ℂ
  | none, b => (10 / (a : ℂ)) * phaseRow (ratio z) b
  | some i, b => (1 / (w : ℂ)) * ratioRow z i b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_ratio_complexLine {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Fin d) :
    HasDerivAt (fun t : ℂ => ratio (fun b => z b + t * h b) i) (ratioSlope z h i) 0 := by
  have hz (b : Index d) : HasDerivAt (fun t : ℂ => z b + t * h b) (h b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h b)).const_add (z b)
  simpa [ratio, ratioSlope] using (hz (some (some i))).fun_div (hz none) (by simpa using hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_fiberMap_complexLine {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    HasDerivAt (fun t : ℂ => fiberMap w a (fun b => z b + t * h b) i)
      ((fiberJacobian w a z *ᵥ h) i) 0 := by
  cases i with
  | none =>
    convert ((hasDerivAt_phi_line z h hY).const_mul (10 : ℂ)).div_const (a : ℂ) using 1
    · rfl
    · simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum]
      ring
  | some i =>
    convert (hasDerivAt_ratio_complexLine z h hY i).div_const (w : ℂ) using 1
    · rfl
    · simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum]
      rw [ratioRow_apply z h hY i]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberKernelVector {d : ℕ} (z : Index d → ℂ) : Index d → ℂ
  | none => 1
  | some none => -fiberQuadratic (ratio z) / 2
  | some (some i) => ratio z i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberKernelVector_eq_tangent {d : ℕ} (z : Index d → ℂ) :
    fiberKernelVector z = tangentVector (ratio z) (ratio z) := by
  funext b
  cases b with
  | none => rfl
  | some b =>
    cases b with
    | none => rfl
    | some i => simp [fiberKernelVector, tangentVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberKernelVector_ne_zero {d : ℕ} (z : Index d → ℂ) : fiberKernelVector z ≠ 0 := by
  intro h
  have h0 := congrFun h none
  norm_num [fiberKernelVector] at h0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberJacobian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberJacobian w a z *ᵥ fiberKernelVector z = 0 := by
  funext i
  cases i with
  | none =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      fiberKernelVector_eq_tangent, background_tangent, mul_zero, Pi.zero_apply]
  | some i =>
    simp [Matrix.mulVec, dotProduct, fiberJacobian, Fintype.sum_option, ratioRow,
      fiberKernelVector]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberJacobian_kernel_unique {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hJ : fiberJacobian w a z *ᵥ h = 0) :
    h = fun b => fiberKernelVector z b * h none := by
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hx (i : Fin d) : h (some (some i)) = ratio z i * h none := by
    have he := congrFun hJ (some i)
    have hr : (1 / (w : ℂ)) * ratioSlope z h i = 0 := by
      simpa only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
        ratioRow_apply z h hY i, Pi.zero_apply] using he
    have hs := (mul_eq_zero.mp hr).resolve_left (div_ne_zero one_ne_zero hwC)
    unfold ratioSlope at hs
    unfold ratio
    field_simp at hs ⊢
    linear_combination hs
  have hp : (∑ b, phaseRow (ratio z) b * h b) = 0 := by
    have he := congrFun hJ none
    have hr : (10 / (a : ℂ)) * (∑ b, phaseRow (ratio z) b * h b) = 0 := by
      simpa only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
        Pi.zero_apply] using he
    exact (mul_eq_zero.mp hr).resolve_left (div_ne_zero (by norm_num) haC)
  have hs : h (some none) = (-fiberQuadratic (ratio z) / 2) * h none := by
    simp only [Fintype.sum_option, phaseRow, one_mul] at hp
    simp_rw [hx] at hp
    have hsum : (∑ i, ratio z i * (ratio z i * h none)) =
        fiberQuadratic (ratio z) * h none := by
      simp only [fiberQuadratic, Finset.sum_mul, mul_assoc]
    rw [hsum] at hp
    change _ + (_ + _) = 0 at hp
    unfold fiberQuadratic at hp ⊢
    linear_combination hp
  funext b
  cases b with
  | none => simp [fiberKernelVector]
  | some b =>
    cases b with
    | none => exact hs
    | some i => exact hx i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberJacobian_spatial_injective {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0)
    (htime : h none = h (some none)) (hJ : fiberJacobian w a z *ᵥ h = 0) : h = 0 := by
  have hu := fiberJacobian_kernel_unique w a z h hw ha hY hJ
  have hs := congrFun hu (some none)
  change h (some none) = (-fiberQuadratic (ratio z) / 2) * h none at hs
  have hz : fiberDenominator (ratio z) * h none = 0 := by
    unfold fiberDenominator
    linear_combination htime + hs
  have h0 := (mul_eq_zero.mp hz).resolve_left hD
  rw [hu]
  simp only [h0, mul_zero]
  rfl

end
end OAI.Analysis.Calculus.Current
end WrapFile0305

noncomputable section WrapFile0307
namespace OAI.Analysis.Calculus.Quaternion

noncomputable section
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGram_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) :
    (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re = ∑ i, Quaternion.normSq ((J *ᵥ x) i) := by
  classical
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  change (∑ i, star ((J *ᵥ x) i) * (J *ᵥ x) i).re = _
  simp only [Quaternion.star_mul_self]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGram_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) : 0 ≤ (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re := by
  rw [quaternionGram_quadratic]
  exact Finset.sum_nonneg (fun _ _ => Quaternion.normSq_nonneg)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGram_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) : (Jᴴ * J) *ᵥ x = 0 ↔ J *ᵥ x = 0 := by
  constructor
  · intro h
    have he := quaternionGram_quadratic J x
    rw [h] at he
    simp only [dotProduct_zero, Quaternion.re_zero] at he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      (Quaternion.normSq_nonneg : 0 ≤ Quaternion.normSq ((J *ᵥ x) i)))).mp he.symm
    funext i
    exact Quaternion.normSq_eq_zero.mp (hz i (Finset.mem_univ i))
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGram_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) (hx : J *ᵥ x ≠ 0) :
    0 < (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re := by
  rw [quaternionGram_quadratic]
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => Quaternion.normSq_nonneg))
  intro hz
  apply hx
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    (Quaternion.normSq_nonneg : 0 ≤ Quaternion.normSq ((J *ᵥ x) i)))).mp hz.symm
  funext i
  exact Quaternion.normSq_eq_zero.mp (hi i (Finset.mem_univ i))

end
end OAI.Analysis.Calculus.Quaternion
end WrapFile0307

noncomputable section WrapFile0308
namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_fiberMap_complex {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    ContDiffAt ℂ 2 (fun q => fiberMap w a q i) z := by
  cases i <;> unfold fiberMap phi ratio <;>
    fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_fiberMap {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    fderiv ℂ (fun q => fiberMap w a q i) z h = (fiberJacobian w a z *ᵥ h) i := by
  have hf := (contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℂ => fun b => z b + t * h b) h 0 := by
    convert ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add z using 1
    · funext t b
      simp
    · simp
  have hf' : HasFDerivAt (fun q => fiberMap w a q i)
      (fderiv ℂ (fun q => fiberMap w a q i) z) (fun b => z b + (0 : ℂ) * h b) := by
    simpa only [zero_mul, add_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 hl
  exact hh.unique (hasDerivAt_fiberMap_complexLine w a z h hY i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_fiberMap_single {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) (b : Index d) :
    fderiv ℂ (fun q => fiberMap w a q i) z (Pi.single b 1) = fiberJacobian w a z i b := by
  rw [fderiv_fiberMap w a z _ hY i]
  simp only [Matrix.mulVec_single_one]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionFiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Index d) (Quaternion ℝ) :=
  fun i b => complexK (fiberJacobian w a z i b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fiberDefining w a) z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_factorization {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) :
    fiberHessian w a z =
      (4 : ℝ) • ((quaternionFiberJacobian w a z)ᴴ * quaternionFiberJacobian w a z) := by
  unfold fiberHessian fiberDefining
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryHessian_sub_const]
  have hh := OAI.Analysis.Calculus.Quaternion.imaginaryHessian_holomorphic_squares (fun i q => fiberMap w a q i)
    (fun i => contDiffAt_fiberMap_complex w a z hY i)
  simp only [fderiv_fiberMap_single w a z hY] at hh
  exact hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionFiberJacobian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    quaternionFiberJacobian w a z *ᵥ (fun b => complexK (fiberKernelVector z b)) = 0 := by
  funext i
  have h := congrFun (fiberJacobian_kernel w a z) i
  have hh := congrArg complexK h
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero,
    quaternionFiberJacobian, Pi.zero_apply] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    fiberHessian w a z *ᵥ (fun b => complexK (fiberKernelVector z b)) = 0 := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, quaternionFiberJacobian_kernel, Matrix.mulVec_zero, smul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_nonneg {d : ℕ} (w a : ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (v : Index d → Quaternion ℝ) : 0 ≤ (star v ⬝ᵥ (fiberHessian w a z *ᵥ v)).re := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec, dotProduct_smul]
  simpa only [Quaternion.re_smul, smul_eq_mul] using
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (OAI.Analysis.Calculus.Quaternion.quaternionGram_nonneg (quaternionFiberJacobian w a z) v)

end
end OAI.Analysis.Calculus.Current
end WrapFile0308

noncomputable section WrapFile0309
namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionFirst : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.re, q.imK⟩
  map_zero' := rfl
  map_add' _ _ := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionSecond : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.imI, q.imJ⟩
  map_zero' := rfl
  map_add' _ _ := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionFirst_complexK_mul (c : ℂ) (q : Quaternion ℝ) :
    quaternionFirst (complexK c * q) = c * quaternionFirst q := by
  apply Complex.ext <;> simp [quaternionFirst, complexK]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionSecond_complexK_mul (c : ℂ) (q : Quaternion ℝ) :
    quaternionSecond (complexK c * q) = c * quaternionSecond q := by
  apply Complex.ext <;> simp [quaternionSecond, complexK]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_eq_of_components {q r : Quaternion ℝ}
    (h₁ : quaternionFirst q = quaternionFirst r)
    (h₂ : quaternionSecond q = quaternionSecond r) : q = r := by
  apply Quaternion.ext
  · exact congrArg Complex.re h₁
  · exact congrArg Complex.re h₂
  · exact congrArg Complex.im h₂
  · exact congrArg Complex.im h₁

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberJacobian_first_of_quaternion_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) :
    fiberJacobian w a z *ᵥ (fun b => quaternionFirst (v b)) = 0 := by
  funext i
  have h := congrArg quaternionFirst (congrFun hJ i)
  simpa only [Matrix.mulVec, dotProduct, quaternionFiberJacobian, map_sum,
    quaternionFirst_complexK_mul, Pi.zero_apply, map_zero] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberJacobian_second_of_quaternion_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) :
    fiberJacobian w a z *ᵥ (fun b => quaternionSecond (v b)) = 0 := by
  funext i
  have h := congrArg quaternionSecond (congrFun hJ i)
  simpa only [Matrix.mulVec, dotProduct, quaternionFiberJacobian, map_sum,
    quaternionSecond_complexK_mul, Pi.zero_apply, map_zero] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionFiberJacobian_kernel_unique {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) :
    v = fun b => complexK (fiberKernelVector z b) * v none := by
  have h₁ := fiberJacobian_kernel_unique w a z _ hw ha hY
    (fiberJacobian_first_of_quaternion_kernel w a z v hJ)
  have h₂ := fiberJacobian_kernel_unique w a z _ hw ha hY
    (fiberJacobian_second_of_quaternion_kernel w a z v hJ)
  funext b
  apply quaternion_eq_of_components
  · rw [quaternionFirst_complexK_mul]
    exact congrFun h₁ b
  · rw [quaternionSecond_complexK_mul]
    exact congrFun h₂ b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionFiberJacobian_spatial_injective {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0) (htime : v none = v (some none))
    (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) : v = 0 := by
  have h₁ := fiberJacobian_spatial_injective w a z _ hw ha hY hD
    (congrArg quaternionFirst htime) (fiberJacobian_first_of_quaternion_kernel w a z v hJ)
  have h₂ := fiberJacobian_spatial_injective w a z _ hw ha hY hD
    (congrArg quaternionSecond htime) (fiberJacobian_second_of_quaternion_kernel w a z v hJ)
  funext b
  apply quaternion_eq_of_components
  · exact congrFun h₁ b
  · exact congrFun h₂ b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_spatial_pos {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0) (htime : v none = v (some none)) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (fiberHessian w a z *ᵥ v)).re := by
  have hJ : quaternionFiberJacobian w a z *ᵥ v ≠ 0 := by
    intro h
    exact hv (quaternionFiberJacobian_spatial_injective w a z v hw ha hY hD htime h)
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec, dotProduct_smul]
  simpa only [Quaternion.re_smul, smul_eq_mul] using
    mul_pos (by norm_num : (0 : ℝ) < 4)
      (OAI.Analysis.Calculus.Quaternion.quaternionGram_pos (quaternionFiberJacobian w a z) v hJ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_kernel_iff {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    fiberHessian w a z *ᵥ v = 0 ↔ quaternionFiberJacobian w a z *ᵥ v = 0 := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec]
  rw [smul_eq_zero_iff_right (by norm_num : (4 : ℝ) ≠ 0)]
  exact OAI.Analysis.Calculus.Quaternion.quaternionGram_kernel _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_kernel_unique {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) :
    v = fun b => complexK (fiberKernelVector z b) * v none :=
  quaternionFiberJacobian_kernel_unique w a z v hw ha hY
    ((fiberHessian_kernel_iff w a z hY v).mp hH)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_spatial_pos_on_fiber {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hr : fiberDefining (1 / 10) a z ≤ 0) (htime : v none = v (some none)) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (fiberHessian (1 / 10) a z *ᵥ v)).re :=
  fiberHessian_spatial_pos (1 / 10) a z v (by norm_num) ha hY
    (fiberDenominator_ne_zero_on_fiber a z hr) htime hv

end
end OAI.Analysis.Calculus.Current
end WrapFile0309

noncomputable section WrapFile0310
namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberGradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Index d → Quaternion ℝ :=
  OAI.Analysis.Calculus.Quaternion.imaginaryGradient (fiberDefining w a) z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberGradient_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    fiberGradient w a z b = (2 : ℝ) •
      (((quaternionFiberJacobian w a z)ᴴ *ᵥ (fun i => complexK (fiberMap w a z i))) b * qi) := by
  unfold fiberGradient fiberDefining
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryGradient_sub_const, OAI.Analysis.Calculus.Quaternion.imaginaryGradient_sum _ (fun i =>
    ((contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)).restrictScalars ℝ |>.norm_sq ℂ)]
  simp_rw [OAI.Analysis.Calculus.Quaternion.imaginaryGradient_norm_sq
    ((contDiffAt_fiberMap_complex w a z hY _).differentiableAt (by norm_num)),
    fderiv_fiberMap_single w a z hY]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, quaternionFiberJacobian,
    complexK_star, ← map_mul, ← Finset.sum_mul, ← Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem gradient_pairing_algebra {ι : Type*} [Fintype ι]
    (u v : ι → Quaternion ℝ) :
    (∑ b, star ((2 : ℝ) • (u b * qi)) * v b) =
      (2 : ℝ) • (star qi * (star u ⬝ᵥ v)) := by
  simp only [Quaternion.star_smul, star_mul, smul_mul_assoc, Finset.smul_sum,
    dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_kernel_orthogonal_gradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ)
    (hH : fiberHessian w a z *ᵥ v = 0) : star (fiberGradient w a z) ⬝ᵥ v = 0 := by
  have hJ := (fiberHessian_kernel_iff w a z hY v).mp hH
  have hp : star ((quaternionFiberJacobian w a z)ᴴ *ᵥ
      (fun i => complexK (fiberMap w a z i))) ⬝ᵥ v = 0 := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      hJ, dotProduct_zero]
  simp only [dotProduct, Pi.star_apply, fiberGradient_formula w a z hY]
  rw [gradient_pairing_algebra, hp, mul_zero, smul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_kernel_tangent_phi {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) :
    (∑ b, complexK (phaseRow (ratio z) b) * v b) = 0 := by
  have hJ := congrFun ((fiberHessian_kernel_iff w a z hY v).mp hH) none
  have he : complexK (10 / (a : ℂ)) * (∑ b, complexK (phaseRow (ratio z) b) * v b) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, quaternionFiberJacobian, fiberJacobian,
      map_mul, mul_assoc, ← Finset.mul_sum, Pi.zero_apply] using hJ
  have hc : complexK (10 / (a : ℂ)) ≠ 0 := by
    intro hz
    have heq := congrArg quaternionFirst hz
    change (10 / (a : ℂ)) = 0 at heq
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    exact (div_ne_zero (by norm_num) haC) heq
  exact (mul_eq_zero.mp he).resolve_left hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_phi_single {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    fderiv ℂ (phi : (Index d → ℂ) → ℂ) z (Pi.single b 1) = phaseRow (ratio z) b := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hh := fderiv_fiberMap_single 1 10 z hY none b
  rw [he] at hh
  simpa [fiberJacobian] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def backgroundHessian {d : ℕ} (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun q => ‖phi q‖ ^ 2) z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem backgroundHessian_formula {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    backgroundHessian z = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hf : ContDiffAt ℂ 2 (phi : (Index d → ℂ) → ℂ) z := by
    rw [← he]
    exact contDiffAt_fiberMap_complex 1 10 z hY none
  apply Matrix.ext
  intro a b
  simp only [backgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf, fderiv_phi_single z hY,
    Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, ← complexK_star, star_star, map_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_kernel_background {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) : backgroundHessian z *ᵥ v = 0 := by
  have ht := fiberHessian_kernel_tangent_phi w a z v ha hY hH
  rw [backgroundHessian_formula z hY, Matrix.smul_mulVec]
  have hz : OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) *ᵥ v = 0 := by
    funext b
    rw [OAI.Analysis.Calculus.Quaternion.outer_mulVec]
    simp only [← complexK_star, star_star, ht, mul_zero, Pi.zero_apply]
  rw [hz, smul_zero]

end
end OAI.Analysis.Calculus.Current
end WrapFile0310

noncomputable section WrapFile0421
noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexK_norm (z : ℂ) : ‖complexK z‖ = ‖z‖ := by
  have hsq : Quaternion.normSq (complexK z) = Complex.normSq z := by
    simp [Quaternion.normSq_def', complexK, Complex.normSq_apply, pow_two]
  rw [Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (complexK z), norm_nonneg z]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingEmbed_norm (e c : ℂ) (he : Complex.normSq e = 1) :
    ‖movingEmbed e c‖ = ‖c‖ := by
  have hsq : Quaternion.normSq (movingEmbed e c) = Complex.normSq c := by
    have he' : complexK e = ⟨e.re, 0, 0, e.im⟩ := rfl
    simp [Quaternion.normSq_def', movingEmbed, he', qi]
    simp only [Complex.normSq_apply] at he ⊢
    nlinarith [sq_nonneg c.im, congrArg (fun t : ℝ => t * c.im ^ 2) he]
  rw [Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (movingEmbed e c), norm_nonneg c]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseComplex_norm {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) :
    ‖phaseComplex cR cI L x‖ = ‖(⟨cR, cI⟩ : ℂ)‖ := by
  have hsq : Complex.normSq (phaseComplex cR cI L x) = Complex.normSq (⟨cR, cI⟩ : ℂ) := by
    simp only [Complex.normSq_apply, phaseComplex, phaseF, phaseG]
    nlinarith [Real.sin_sq_add_cos_sq (phaseArgument L x),
      congrArg (fun t : ℝ => t * cR ^ 2) (Real.sin_sq_add_cos_sq (phaseArgument L x)),
      congrArg (fun t : ℝ => t * cI ^ 2) (Real.sin_sq_add_cos_sq (phaseArgument L x))]
  simp only [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (phaseComplex cR cI L x), norm_nonneg (⟨cR, cI⟩ : ℂ)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedModeAmplitude_norm {d : ℕ} (κ cR cI : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ =
      ((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
        Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)) * ‖(⟨cR, cI⟩ : ℂ)‖ := by
  rw [normalizedModeAmplitude_formula κ cR cI hκ v x z hY,
    movingEmbed_norm _ _ (movingUnit_normSq z hY), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), phaseComplex_norm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedModeAmplitude_norm_le {d : ℕ} (κ cR cI : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ ≤
      (κ / ‖z none‖) ^ ((d : ℝ) / 2) * ‖(⟨cR, cI⟩ : ℂ)‖ := by
  rw [normalizedModeAmplitude_norm κ cR cI hκ v x z hY]
  have hdist : 0 ≤ squaredDistance (ratio z) v := by
    unfold squaredDistance
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hp : 0 ≤ κ * ‖z none‖ / 2 * squaredDistance (ratio z) v := by positivity
    nlinarith
  calc
    _ ≤ ((κ / ‖z none‖) ^ ((d : ℝ) / 2) * 1) * ‖(⟨cR, cI⟩ : ℂ)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end OAI.Analysis.Calculus.Current
end
end WrapFile0421

noncomputable section WrapFile0936
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialCutoff_fderiv_weighted_bound :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 → ‖fderiv ℝ (radialCutoff r) y‖ ≤ C / ‖y‖ := by
  obtain ⟨C, hC, hbound⟩ := radialCutoff_fderiv_bound (E := E)
  refine ⟨2 * C, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hh : ‖y‖ ≤ 2 * r
  · exact (hbound r hr y).trans ((div_le_div_iff₀ hr hn).mpr (by nlinarith))
  · rw [radialCutoff_fderiv_zero_outside hr (lt_of_not_ge hh), norm_zero]
    positivity

omit [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncatedNewtonianEntry_fderiv_bound (m : ℕ) (v w : E) :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 →
      ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ ≤ C * ‖y‖ ^ (-(m : ℝ) - 1) := by
  obtain ⟨C, hC, hK⟩ := newtonianEntry_fderiv_decay m v w
  obtain ⟨B, hB, hcut⟩ := radialCutoff_fderiv_weighted_bound (E := E)
  let A : ℝ := newtonianSizeConstant m * ‖v‖ * ‖w‖
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨C + A * B, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hφ := (contDiff_radialCutoff (E := E) r).differentiable (by simp) y
  have h1φ : DifferentiableAt ℝ (fun z : E => 1 - radialCutoff r z) y := by
    simpa using! (differentiableAt_const (1 : ℝ)).sub hφ
  have hk := (contDiffAt_newtonianEntry m v w hy).differentiableAt (by simp)
  have hentry : ‖newtonianEntry m v w y‖ ≤ A * ‖y‖ ^ (-(m : ℝ)) := by
    have h := newtonianEntry_bound m hy v w
    simpa only [newtonianEntry, Real.norm_eq_abs, A, mul_assoc, mul_left_comm, mul_comm] using h
  have hφsize : ‖1 - radialCutoff r y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one r y))]
    linarith [radialCutoff_nonneg r y]
  change ‖fderiv ℝ (fun z => (1 - radialCutoff r z) * newtonianEntry m v w z) y‖ ≤ _
  rw [fderiv_fun_mul h1φ hk, fderiv_const_sub]
  calc
    _ ≤ ‖(1 - radialCutoff r y) • fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y • -fderiv ℝ (radialCutoff r) y‖ := norm_add_le _ _
    _ = ‖1 - radialCutoff r y‖ * ‖fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y‖ * ‖fderiv ℝ (radialCutoff r) y‖ := by rw [norm_smul, norm_smul, norm_neg]
    _ ≤ 1 * (C * ‖y‖ ^ (-(m : ℝ) - 1)) + (A * ‖y‖ ^ (-(m : ℝ))) * (B / ‖y‖) := add_le_add (mul_le_mul hφsize (hK y hy) (norm_nonneg _) zero_le_one)
        (mul_le_mul hentry (hcut r hr y hy) (norm_nonneg _) (by positivity))
    _ = _ := by rw [Real.rpow_sub hn, Real.rpow_one]; ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile0936

noncomputable section WrapFile0937
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncatedNewtonianEntry_weighted_fderiv (v w : E) :
    ∃ C > 0, ∀ (r α : ℝ) (μ : Measure E), μ.IsAddHaarMeasure →
      1 ≤ Module.finrank ℝ E → 0 < r → α < 1 →
      Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α) μ ∧
      (∫ y, ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α ∂μ) ≤
        C * (r / 2) ^ (α - 1) * rieszTailMass μ α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_fderiv_bound (Module.finrank ℝ E) v w
  refine ⟨C, hC, ?_⟩
  intro r α μ hμ hd hr hα
  let := hμ
  let S : Set E := {y | r / 2 < ‖y‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  let M : E → ℝ := S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1))
  have hM : Integrable M μ := by
    exact (integrable_indicator_iff hS).mpr
      ((integrableOn_riesz_tail μ hd hα (by positivity : 0 < r / 2)).const_mul C)
  let F : E → ℝ := fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α
  have hFmeas : Measurable F := by
    dsimp [F]
    fun_prop
  have hFpos (y : E) : 0 ≤ F y := by dsimp [F]; positivity
  have hFM (y : E) : F y ≤ M y := by
    by_cases hy : y ∈ S
    · have hn : 0 < ‖y‖ := lt_trans (by positivity : 0 < r / 2) hy
      have hy0 := norm_pos_iff.mp hn
      simp only [M, Set.indicator_of_mem hy]
      calc
        F y ≤ (C * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ) - 1)) * ‖y‖ ^ α :=
          mul_le_mul_of_nonneg_right (hbound r hr y hy0) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by
          rw [show α - (Module.finrank ℝ E : ℝ) - 1 = (-(Module.finrank ℝ E : ℝ) - 1) + α by ring,
            Real.rpow_add hn]
          ring
    · have hn : ‖y‖ < r := by
        have : ‖y‖ ≤ r / 2 := le_of_not_gt hy
        linarith
      simp [F, M, hy, truncatedNewtonianEntry_fderiv_zero _ v w hr hn]
  have hi : Integrable F μ := hM.mono' hFmeas.aestronglyMeasurable (by
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFpos y)] using hFM y)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, M y ∂μ := integral_mono_ae hi hM (Filter.Eventually.of_forall hFM)
    _ = _ := by
      rw [show M = S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1)) from rfl,
        integral_indicator hS, integral_const_mul, integral_riesz_tail μ α (by positivity : 0 < r / 2)]
      ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile0937

noncomputable section WrapFile0938
noncomputable section
open MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def scalarConvolution {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := ∫ y, K y * f (x - y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_scalarConvolution {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) {k : ℕ∞} (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ContDiff ℝ k (scalarConvolution K f) :=
  hfc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_scalarConvolution_data {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, K y * fderiv ℝ f (x - y) u := by
  have hi := (hfc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m)))
    hK (hf.continuous_fderiv one_ne_zero) x
  change fderiv ℝ (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x u = _
  rw [(hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf x).fderiv]
  change (∫ y, (ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m))
    (K y) (fderiv ℝ f (x - y))) u = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_convolution_fderiv_transfer {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ f (x - y) u) = ∫ y, fderiv ℝ K y u * f (x - y) := by
  have hg : ContDiff ℝ 1 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_fderiv_compact K (fun y => f (x - y)) hK hg hgc u
  simp only [fderiv_reflect_translate f (hf.differentiable one_ne_zero),
    neg_apply, mul_neg, integral_neg] at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_scalarConvolution_kernel {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, fderiv ℝ K y u * f (x - y) := by
  rw [fderiv_scalarConvolution_data K f hK.continuous.locallyIntegrable hf hfc x u,
    integral_convolution_fderiv_transfer K f hK hf hfc x u]

end OAI.Analysis.PDE.Schauder
end
end WrapFile0938

noncomputable section WrapFile0940
noncomputable section
open MeasureTheory
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_truncated_fderiv {m : ℕ} (hm : 1 ≤ m)
    (v w u : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  have hi : Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖) := by
    simpa using (hbound r 0 volume inferInstance (by simpa using hm) hr zero_lt_one).1
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    ((contDiff_truncatedNewtonianEntry m v w hr).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hi.mul_const ‖u‖).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_farConvolution_compensated {m : ℕ} (hm : 1 ≤ m)
    (v w : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x u =
      ∫ y, fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x) := by
  have hK : ContDiff ℝ 1 (truncatedNewtonianEntry m v w r) :=
    (contDiff_truncatedNewtonianEntry m v w hr).of_le (by simp)
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hi1 : Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u * f (x - y)) :=
    (hc.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgc.mul_left
  have hi2 := (integrable_truncated_fderiv hm v w u hr).mul_const (f x)
  rw [fderiv_scalarConvolution_kernel _ f hK hf hfc x u]
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2, integral_mul_const, truncatedNewtonianEntry_fderiv_integral_zero m v w u hr volume,
    zero_mul, sub_zero]

end OAI.Analysis.PDE.Schauder
end
end WrapFile0940

noncomputable section WrapFile0941
noncomputable section
open MeasureTheory
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farConvolution_fderiv_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ x, (∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) →
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc x hh
  have hi0 := hbound r α volume inferInstance (by simpa using hm) hr hα
  simp only [finrank_euclideanSpace_fin] at hi0
  have hT := rieszTailMass_nonneg (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [fderiv_farConvolution_compensated hm v w hr f hf hfc x u]
  have hb : ∀ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x)‖ ≤
      (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) := by
    intro y
    rw [norm_mul, Real.norm_eq_abs (f (x - y) - f x)]
    calc
      _ ≤ (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖u‖) * (H * ‖y‖ ^ α) :=
        mul_le_mul ((fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)
          (hh y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ y, (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) :=
      norm_integral_le_of_norm_le (hi0.1.const_mul _) (Filter.Eventually.of_forall hb)
    _ = (H * ‖u‖) * ∫ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α :=
      integral_const_mul _ _
    _ ≤ (H * ‖u‖) * (C * (r / 2) ^ (α - 1) * rieszTailMass volume α) :=
      mul_le_mul_of_nonneg_left hi0.2 (by positivity)
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile0941

noncomputable section WrapFile0942
noncomputable section
open MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farConvolution_difference_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
        scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤
        (H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * ‖z - x‖ := by
  obtain ⟨C, hC, hbound⟩ := farConvolution_fderiv_bound hm v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc hh x z
  have hF : ContDiff ℝ 1 (scalarConvolution (truncatedNewtonianEntry m v w r) f) :=
    contDiff_scalarConvolution _ f (contDiff_truncatedNewtonianEntry m v w hr).continuous.locallyIntegrable hf hfc
  have hb (a : EuclideanSpace ℝ (Fin m)) (_ha : a ∈ (univ : Set (EuclideanSpace ℝ (Fin m)))) :
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) a‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
    apply hbound r α H hr hα hH f hf hfc a
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => hF.differentiable one_ne_zero a) hb (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m))))
    (mem_univ x) (mem_univ z)

end OAI.Analysis.PDE.Schauder
end
end WrapFile0942

noncomputable section WrapFile0931
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonian_radial_flux_at_zero (m : ℕ) {R : ℝ} (hR : 0 < R) :
    2 * (1 - (m : ℝ) / 2) * R ^ m * (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = 2 - m := by
  have he : (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = R ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  rw [he, ← Real.rpow_natCast R m]
  calc
    _ = 2 * (1 - (m : ℝ) / 2) * (R ^ (m : ℝ) * R ^ (-(m : ℝ))) := by ring
    _ = 2 * (1 - (m : ℝ) / 2) * 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_shiftedNewtonian_mass {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      shiftedRadialHessian (1 - (m : ℝ) / 2) s y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (𝓝[>] 0)
      (𝓝 (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0)) := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hp : ContinuousAt (fun s : ℝ => (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)) 0 :=
      (continuousAt_id.add (continuousAt_const (y := R ^ 2))).rpow_const
        (Or.inl (by simpa only [Pi.add_apply, id_eq, zero_add] using (sq_pos_of_pos hR).ne'))
    have hc : ContinuousAt (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul hp)
    have ht := hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have ht' : Tendsto (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)))
        (𝓝[>] 0) (𝓝 (volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m))) := by
      simpa only [zero_add, newtonian_radial_flux_at_zero m hR] using ht
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (shiftedRadialHessian_ball_mass hm _ hs hR.le i).symm
  · simp only [ite_eq_right hij]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun s => (shiftedRadialHessian_ball_offDiagonal _ s R i j hij).symm

end OAI.Analysis.PDE.Schauder
end
end WrapFile0931

noncomputable section WrapFile0932
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shiftedRadialHessian_test_split {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (R : ℝ)
    (hsp : Function.support f ⊆ ball 0 R) (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, shiftedRadialHessian p s y v w * f y) =
      (∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w) +
        f 0 * ∫ y in ball 0 R, shiftedRadialHessian p s y v w := by
  have hK := continuous_shiftedRadialHessian_apply p hs v w
  have hi1 : IntegrableOn (fun y => (f y - f 0) * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ ((hf.sub continuous_const).mul hK) R
  have hi2 : IntegrableOn (fun y => f 0 * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ (continuous_const.mul hK) R
  calc
    _ = ∫ y in ball 0 R, shiftedRadialHessian p s y v w * f y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : f y = 0 := by contrapose! hy; exact hsp hy
      simp [hz]
    _ = ∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w +
        f 0 * shiftedRadialHessian p s y v w := by
      congr 1
      funext y
      ring
    _ = _ := by rw [integral_add hi1 hi2, integral_const_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_shiftedNewtonian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Measurable f)
    (v w : EuclideanSpace ℝ (Fin m)) {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (R : ℝ) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      (f y - f 0) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w)
      (𝓝[>] 0) (𝓝 (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m v w y)) := by
  have hh : ∀ y, |(fun z => f (-z)) (0 - y) - (fun z => f (-z)) 0| ≤ H * ‖y‖ ^ α := by
    simpa using hholder
  simpa only [zero_sub, neg_neg, neg_zero, compensatedNewtonianEntry,
    finrank_euclideanSpace_fin, newtonianEntry] using
      tendsto_shiftedNewtonian_compensated hm (fun z => f (-z))
        (hf.comp measurable_neg) 0 v w hH hα hh R

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_shiftedNewtonian_hessian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y, shiftedRadialHessian (1 - (m : ℝ) / 2) s y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) * f y) (𝓝[>] 0)
      (𝓝 ((∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0))) := by
  have hT := tendsto_shiftedNewtonian_test hm f hf.measurable
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) hH hα hholder R
  have hM := (tendsto_shiftedNewtonian_mass hm hR i j).const_mul (f 0)
  apply (hT.add hM).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_test_split _ hs f hf R hsp _ _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonian_distribution_hessian_of_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : Continuous (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hcompact : HasCompactSupport (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hfc.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by simp)
  have hL := tendsto_shiftedNewtonian_integral hm (fun y => fderiv ℝ (fderiv ℝ f) y v w) hc hcompact
  have hR' := tendsto_shiftedNewtonian_hessian_test (show 1 ≤ m by omega) f hf.continuous
    hH hα hR hholder hsp i j
  apply tendsto_nhds_unique hL
  apply hR'.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_green _ hs f hf hfc v w).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonian_distribution_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsp : Function.support f ⊆ ball 0 R) (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  apply newtonian_distribution_hessian_of_holder hm f hf hfc C.coe_nonneg zero_lt_one hR ?_ hsp i j
  intro y
  simpa [Real.rpow_one, dist_eq_norm] using hC.dist_le_mul y 0

end OAI.Analysis.PDE.Schauder
end
end WrapFile0932

noncomputable section WrapFile0933
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      (∫ y in ball 0 R, compensatedNewtonianEntry f x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hg : ContDiff ℝ 2 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := newtonian_distribution_hessian hm (fun y => f (x - y)) hg hgc hR hsp i j
  rw [second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) f hf hfc]
  simpa only [newtonianPotential, second_fderiv_reflect_translate f hf,
    compensatedNewtonianEntry, finrank_euclideanSpace_fin, newtonianEntry, sub_zero] using h

end OAI.Analysis.PDE.Schauder
end
end WrapFile0933

noncomputable section WrapFile0934
noncomputable section
open MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_coordinate {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian f : EuclideanSpace ℝ (Fin m) → ℝ) x =
      ∑ i : Fin m, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianEntry_trace {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    (∑ i : Fin m, newtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
  have h := laplacian_newtonianKernel hy
  simpa only [finrank_euclideanSpace_fin, laplacian_coordinate, newtonianEntry, newtonianSecond] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_newtonianPotential {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian (newtonianPotential f) : EuclideanSpace ℝ (Fin m) → ℝ) x =
      (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) * f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hi (i : Fin m) : IntegrableOn (compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (ball 0 R) :=
    integrableOn_compensatedNewtonianEntry f x _ _ (by simpa using (show 1 ≤ m by omega))
      hf.continuous.measurable C.coe_nonneg zero_lt_one hh volume R
  have hz : (∫ y in ball 0 R, ∑ i : Fin m, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
    apply integral_eq_zero_of_ae
    have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 R), y ≠ 0 := by
      apply ae_restrict_of_ae
      rw [ae_iff]; simp
    filter_upwards [hzero] with y hy
    simp only [compensatedNewtonianEntry, finrank_euclideanSpace_fin, ← Finset.mul_sum]
    change (f (x - y) - f x) * (∑ i : Fin m, newtonianEntry m
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0
    rw [newtonianEntry_trace hy, mul_zero]
  rw [laplacian_coordinate]
  simp_rw [newtonianPotential_hessian hm f hf hfc x hR hsp', ite_true]
  rw [Finset.sum_add_distrib, ← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hi i), hz]
  simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile0934
