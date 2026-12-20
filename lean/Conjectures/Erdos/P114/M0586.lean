import Conjectures.Erdos.P114.M0223
import Conjectures.Erdos.P114.M0006
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Conjectures.Erdos.P114.M0236
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Conjectures.Erdos.P114.M0505
import Conjectures.Erdos.P114.M0110
import Conjectures.Erdos.P114.M0492
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem plane_injective_open_of_strictFDeriv (f : ℂ → ℂ) (x : ℂ)
    (d : ℂ →L[ℝ] ℂ) (hf : HasStrictFDerivAt f d x) (hd : d.det ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U := by
  let e := d.toContinuousLinearEquivOfDetNeZero hd
  have he : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) x := by simpa [e] using hf
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp he.eventually_left_inverse
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb hab
  calc
    a = he.localInverse f e x (f a) := (hsub ha).symm
    _ = he.localInverse f e x (f b) := congrArg _ hab
    _ = b := hsub hb
theorem plane_injective_measurable_partition (f : ℂ → ℂ) (S : Set ℂ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ T : ℕ → Set ℂ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, Set.InjOn f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℂ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
  · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
  · intro i
    exact (hinj (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))
def planeFiberCount (f : ℂ → ℂ) (S : Set ℂ) (y : ℂ) : ℝ≥0∞ :=
  ({x : ℂ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)
theorem planeFiberCount_eq_tsum (f : ℂ → ℂ) (S : Set ℂ) (T : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, Set.InjOn f (T i)) (y : ℂ) :
    planeFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℂ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℂ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : Function.Surjective e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    let j : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨j, Subtype.ext ?_⟩
    exact hinj i (hmem j) hi ((hvalue j).trans x.2.2.symm)
  calc
    planeFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, Set.mem_ofPred_eq]
theorem plane_area_formula_regular (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x)
    (hd : ∀ x ∈ S, (d x).det ≠ 0) :
    (∫⁻ y : ℂ, planeFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := plane_injective_measurable_partition f S hS
    (fun x hx => plane_injective_open_of_strictFDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasFDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |(d x).det| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasFDerivAt.hasFDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℂ, planeFiberCount f S y) =
        ∫⁻ y : ℂ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact planeFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℂ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |(d x).det| := by simp only [hpiece]
    _ = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
      rw [← hcover, lintegral_iUnion hTm hdis]
theorem planeFiberCount_measurable_regular (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x)
    (hd : ∀ x ∈ S, (d x).det ≠ 0) :
    Measurable (planeFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := plane_injective_measurable_partition f S hS
    (fun x hx => plane_injective_open_of_strictFDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ Set.mem_iUnion.mpr ⟨i,hx⟩
    exact (hf x hxS).hasFDerivAt.continuousAt.continuousWithinAt
  have heq : planeFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (planeFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))
theorem plane_area_formula (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hdm : Measurable (fun x => (d x).det))
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x) :
    (∫⁻ y : ℂ, planeFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
  classical
  let C : Set ℂ := {x | x ∈ S ∧ (d x).det = 0}
  let G : Set ℂ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hcount : (fun y => planeFiberCount f S y) =ᵐ[volume]
      (fun y => planeFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx,heq⟩
      exact ⟨⟨hx,fun hxC => hy ⟨x,hxC,heq⟩⟩,heq⟩
    · rintro ⟨hx,heq⟩
      exact ⟨hx.1,heq⟩
  have hzero : (∫⁻ x in C, ENNReal.ofReal |(d x).det|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, plane_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1,hdx⟩)]
  have hsplit : G ∪ C = S := Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]
theorem planeFiberCount_aemeasurable (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hdm : Measurable (fun x => (d x).det))
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x) :
    AEMeasurable (planeFiberCount f S) volume := by
  classical
  let C : Set ℂ := {x | x ∈ S ∧ (d x).det = 0}
  let G : Set ℂ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hm := planeFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1,hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx,hxy⟩
    exact ⟨hx.1,hxy⟩
  · rintro ⟨hx,hxy⟩
    exact ⟨⟨hx,fun hxC => hy ⟨x,hxC,hxy⟩⟩,hxy⟩
end EHP
end
end
section
noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem complex_real_linear_det (d : ℂ →L[ℝ] ℂ) :
    d.det = (d 1).re*(d Complex.I).im-(d Complex.I).re*(d 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
def complexRowPair (a b : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp a + (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp b
@[simp] theorem complexRowPair_apply (a b : ℂ →L[ℝ] ℝ) (z : ℂ) :
    complexRowPair a b z = (a z : ℂ)+(b z : ℂ)*Complex.I := by
  simp [complexRowPair, Complex.real_smul]
theorem complexRowPair_det (a b : ℂ →L[ℝ] ℝ) :
    (complexRowPair a b).det = a 1*b Complex.I-a Complex.I*b 1 := by
  rw [complex_real_linear_det]
  simp
def imaginaryProductCLM (V : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ V).restrictScalars ℝ)
@[simp] theorem imaginaryProductCLM_apply (V z : ℂ) :
    imaginaryProductCLM V z = (z*V).im := rfl
theorem projectiveArgument_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) :
    HasStrictFDerivAt (fun x => projectiveArgument (f x))
      (imaginaryProductCLM (d/f z)) z := by
  let D := (ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ
  have hD : HasStrictFDerivAt f D z := hf.hasStrictFDerivAt.restrictScalars ℝ
  have hr := Complex.reCLM.hasStrictFDerivAt.comp z hD
  have hi := Complex.imCLM.hasStrictFDerivAt.comp z hD
  have hquot := hi.mul ((hasStrictDerivAt_inv hz).comp_hasStrictFDerivAt z hr)
  have h := (Real.hasStrictDerivAt_arctan ((f z).im/(f z).re)).comp_hasStrictFDerivAt z
    hquot
  convert! h using 1
  ext v
  dsimp [imaginaryProductCLM,D]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul]
  have hDv : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) v = v*d := rfl
  rw [hDv]
  rw [Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have hsq : (f z).re*(f z).re+(f z).im*(f z).im ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hz,sq_nonneg (f z).im]
  simp only [Complex.mul_re,Complex.mul_im]
  field_simp
  ring
def samplingDirectionDerivative (k : ℕ) (V : ℂ) : ℂ →L[ℝ] ℝ :=
  (-((k : ℝ)⁻¹)) • imaginaryProductCLM V
def samplingPlaneDerivative (k : ℕ) (θ : ℝ) (z V : ℂ) : ℂ →L[ℝ] ℂ :=
  complexRowPair (samplingDirectionDerivative k V)
    (imaginaryProductCLM (Complex.exp (-(θ : ℂ)*Complex.I))-
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).re • samplingDirectionDerivative k V)
theorem samplingPlaneDerivative_det (k : ℕ) (θ : ℝ) (z V : ℂ) :
    (samplingPlaneDerivative k θ z V).det =
      -(Complex.exp ((θ : ℂ)*Complex.I)*V).im/(k : ℝ) := by
  rw [samplingPlaneDerivative,complexRowPair_det]
  simp only [samplingDirectionDerivative, smul_apply,
    imaginaryProductCLM_apply, sub_apply, smul_eq_mul,
    one_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.exp_re,Complex.exp_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,mul_zero,sub_zero,
    zero_sub,mul_one,add_zero,Real.exp_zero,Real.cos_neg,Real.sin_neg]
  ring_nf
  simp [Real.exp_zero]
end EHP
end
end
section
noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def samplingDirection (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) : ℝ :=
  (Real.pi/2-projectiveArgument (f z)+(j : ℝ)*Real.pi)/(k : ℝ)
def samplingPlaneMap (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) : ℂ :=
  (samplingDirection f k j z : ℂ)+
    ((Complex.exp (-(samplingDirection f k j z : ℂ)*Complex.I)*z).im : ℂ)*Complex.I
theorem samplingDirection_mem (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k)
    (hj : j < k) (z : ℂ) : samplingDirection f k j z ∈ Ioo (0 : ℝ) Real.pi := by
  have ha := projectiveArgument_mem (f z)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast hj
  dsimp [samplingDirection]
  constructor
  · apply div_pos _ hkR
    nlinarith [Real.pi_pos,show (0 : ℝ) ≤ j by positivity,ha.2]
  · apply (div_lt_iff₀ hkR).mpr
    nlinarith [Real.pi_pos,ha.1]
theorem samplingDirection_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) (k j : ℕ) :
    HasStrictFDerivAt (samplingDirection f k j)
      (samplingDirectionDerivative k (d/f z)) z := by
  have ha := projectiveArgument_hasStrictFDerivAt hf hz
  have h := ((ha.const_sub (Real.pi/2)).add_const ((j : ℝ)*Real.pi)).const_smul
    ((k : ℝ)⁻¹)
  convert! h using 1
  · funext x
    simp only [samplingDirection,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · ext v
    simp [samplingDirectionDerivative,imaginaryProductCLM,smul_eq_mul]
theorem samplingPlaneMap_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) (k j : ℕ) :
    HasStrictFDerivAt (samplingPlaneMap f k j)
      (samplingPlaneDerivative k (samplingDirection f k j z) z (d/f z)) z := by
  let θ := samplingDirection f k j
  have ht := samplingDirection_hasStrictFDerivAt hf hz k j
  have hc := Complex.ofRealCLM.hasStrictFDerivAt.comp z ht
  have hp := hc.mul_const (-Complex.I)
  have he := ((Complex.hasStrictDerivAt_exp ((θ z : ℂ)*(-Complex.I))).hasStrictFDerivAt.restrictScalars ℝ).comp z hp
  have hm := he.mul (hasStrictFDerivAt_id (𝕜 := ℝ) z)
  have hi := Complex.imCLM.hasStrictFDerivAt.comp z hm
  have hv := (Complex.ofRealCLM.hasStrictFDerivAt.comp z hi).mul_const Complex.I
  have transfer {a b : ℂ → ℂ} {A B : ℂ →L[ℝ] ℂ}
      (ha : HasStrictFDerivAt a A z) (hf' : b = a) (hd' : B = A) :
      HasStrictFDerivAt b B z := by rw [hf', hd']; exact ha
  refine transfer (hc.add hv) ?_ ?_
  · funext w
    dsimp [samplingPlaneMap,θ]
    simp only [neg_mul, mul_neg]
  · ext w
    dsimp [samplingPlaneDerivative,complexRowPair,θ]
    simp only [add_apply,sub_apply,
      smul_apply,ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply,Complex.imCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    rw [show ((samplingDirection f k j z : ℂ)*(-Complex.I)) =
      -(samplingDirection f k j z : ℂ)*Complex.I by ring]
    apply Complex.ext <;>
      simp [imaginaryProductCLM,samplingDirectionDerivative,Complex.mul_re,Complex.mul_im,
        Complex.real_smul]; ring
end EHP
end
end
section
noncomputable section
open Complex Polynomial MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem imaginary_rotated_product (V : ℂ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ)*Complex.I)*V).im = ‖V‖*Real.sin (θ+V.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I V]
  rw [mul_left_comm,← Complex.exp_add]
  rw [show (θ : ℂ)*Complex.I+(V.arg : ℂ)*Complex.I =
    ((θ+V.arg : ℝ) : ℂ)*Complex.I by push_cast; ring]
  rw [Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_im]
theorem sum_sampling_jacobians (f : ℂ → ℂ) (k : ℕ) (z V : ℂ) :
    (∑ j ∈ Finset.range k, |(samplingPlaneDerivative k (samplingDirection f k j z) z V).det|) =
      ‖V‖*sampledSine k (Real.pi/2-projectiveArgument (f z)+(k : ℝ)*V.arg) := by
  by_cases hk : k=0
  · simp [hk,sampledSine]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp_rw [samplingPlaneDerivative_det,abs_div,abs_neg,abs_of_nonneg (show (0 : ℝ) ≤ k by positivity),
    imaginary_rotated_product,abs_mul,abs_of_nonneg (norm_nonneg V)]
  unfold sampledSine
  rw [← Finset.sum_div,← Finset.mul_sum]
  rw [mul_div_assoc]
  apply congrArg (fun a : ℝ => ‖V‖ * (a / (k : ℝ)))
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun a : ℝ => |Real.sin a|)
  dsimp [samplingDirection]
  field_simp
  ring
theorem sampling_jacobian_density_measurable (p : ℂ[X]) (k : ℕ) :
    Measurable (fun z : ℂ =>
      ‖p.derivative.eval z/p.eval z‖*sampledSine k
        (Real.pi/2-projectiveArgument (p.eval z)+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  have ha : Measurable (fun z : ℂ => projectiveArgument (p.eval z)) := by
    dsimp [projectiveArgument]
    fun_prop
  have hv : Measurable (fun z : ℂ => p.derivative.eval z/p.eval z) := by fun_prop
  exact hv.norm.mul ((continuous_sampledSine k).measurable.comp
    ((measurable_const.sub ha).add (measurable_const.mul (Complex.measurable_arg.comp hv))))
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem measurable_samplingDirection (f : ℂ → ℂ) (hf : Measurable f) (k j : ℕ) :
    Measurable (samplingDirection f k j) := by
  unfold samplingDirection projectiveArgument
  exact ((measurable_const.sub (Real.continuous_arctan.measurable.comp
    ((Complex.measurable_im.comp hf).div (Complex.measurable_re.comp hf)))).add
    measurable_const).div_const _
theorem measurable_sampling_jacobian (p : ℂ[X]) (k j : ℕ) :
    Measurable (fun z : ℂ =>
      (samplingPlaneDerivative k (samplingDirection p.eval k j z) z
        (p.derivative.eval z/p.eval z)).det) := by
  simp_rw [samplingPlaneDerivative_det]
  have hθ := measurable_samplingDirection p.eval p.continuous.measurable k j
  have hv : Measurable (fun z : ℂ => p.derivative.eval z/p.eval z) := by fun_prop
  exact ((Complex.measurable_im.comp
    ((Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp hθ).mul_const Complex.I)).mul hv)).neg).div_const _
theorem sampling_branch_area (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k j : ℕ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ y : ℂ, planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re = 0}) y) =
      ∫⁻ z in S, ENNReal.ofReal |(samplingPlaneDerivative k
        (samplingDirection p.eval k j z) z (p.derivative.eval z/p.eval z)).det| := by
  let C : Set ℂ := {z | (p.eval z).re = 0}
  have hC : MeasurableSet C := (Complex.continuous_re.comp p.continuous).measurable
    (measurableSet_singleton 0)
  have hnC : volume C = 0 := polynomial_inverse_imaginary_line_volume_zero p hn
  have he : S \ C =ᵐ[volume] S := by
    filter_upwards [compl_mem_ae_iff.mpr hnC] with z hz
    simp only [Set.mem_sdiff]
    simp only [Set.mem_compl_iff] at hz
    simp [hz]
  rw [plane_area_formula (samplingPlaneMap p.eval k j)
    (fun z => samplingPlaneDerivative k (samplingDirection p.eval k j z) z
      (p.derivative.eval z/p.eval z)) (S \ C) (hS.diff hC)
    (measurable_sampling_jacobian p k j)
    (fun z hz => samplingPlaneMap_hasStrictFDerivAt (p.hasStrictDerivAt z) hz.2 k j),
    Measure.restrict_congr_set he]
theorem sampling_branch_count_aemeasurable (p : ℂ[X]) (k j : ℕ)
    (S : Set ℂ) (hS : MeasurableSet S) :
    AEMeasurable (planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re = 0})) volume := by
  have hC : MeasurableSet {z : ℂ | (p.eval z).re = 0} :=
    (Complex.continuous_re.comp p.continuous).measurable (measurableSet_singleton 0)
  exact planeFiberCount_aemeasurable (samplingPlaneMap p.eval k j)
    (fun z => samplingPlaneDerivative k (samplingDirection p.eval k j z) z
      (p.derivative.eval z/p.eval z)) _ (hS.diff hC)
    (measurable_sampling_jacobian p k j)
    (fun z hz => samplingPlaneMap_hasStrictFDerivAt (p.hasStrictDerivAt z) hz.2 k j)
theorem sampling_area_density (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ y : ℂ, ∑ j ∈ Finset.range k,
      planeFiberCount (samplingPlaneMap p.eval k j)
        (S \ {z : ℂ | (p.eval z).re = 0}) y) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [lintegral_finsetSum' _ (fun j _ => sampling_branch_count_aemeasurable p k j S hS)]
  simp_rw [sampling_branch_area p hn k _ S hS]
  have hd (j : ℕ) : Measurable (fun z : ℂ => ENNReal.ofReal
      |(samplingPlaneDerivative k (samplingDirection p.eval k j z) z
        (p.derivative.eval z/p.eval z)).det|) := by
    simpa only [Function.comp_def] using! ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_sampling_jacobian p k j))
  rw [← lintegral_finsetSum _ (fun j _ => hd j)]
  apply setLIntegral_congr_fun hS
  intro z hz
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _),sum_sampling_jacobians]
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
def samplingAngleCell (k j : ℕ) : Set ℝ :=
  Ioo ((j : ℝ)*Real.pi/(k : ℝ)) (((j : ℝ)+1)*Real.pi/(k : ℝ))
theorem samplingDirection_mem_cell (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k) (z : ℂ) :
    samplingDirection f k j z ∈ samplingAngleCell k j := by
  have ha := projectiveArgument_mem (f z)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp [samplingDirection,samplingAngleCell]
  constructor
  · apply (div_lt_div_iff_of_pos_right hkR).mpr
    linarith [ha.2]
  · apply (div_lt_div_iff_of_pos_right hkR).mpr
    linarith [ha.1]
theorem rotated_target_line_periodic (z : ℂ) :
    Function.Periodic (fun φ : ℝ =>
      (Complex.exp (-(φ : ℂ)*Complex.I)*z).im=0) Real.pi := by
  intro φ
  have he : Complex.exp (-((φ+Real.pi : ℝ) : ℂ)*Complex.I)=
      -Complex.exp (-(φ : ℂ)*Complex.I) := by
    rw [show -((φ+Real.pi : ℝ) : ℂ)*Complex.I =
      -(φ : ℂ)*Complex.I-(Real.pi : ℂ)*Complex.I by push_cast; ring,
      Complex.exp_sub_pi_mul_I]
  have he' : Complex.exp (-(((φ+Real.pi : ℝ) : ℂ)*Complex.I))=
      -Complex.exp (-((φ : ℂ)*Complex.I)) := by simpa only [neg_mul] using he
  simp only [he',neg_mul,Complex.neg_im,neg_eq_zero]
theorem samplingDirection_fiber (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k)
    (θ : ℝ) (hθ : θ ∈ samplingAngleCell k j) (z : ℂ) :
    ((f z).re ≠ 0 ∧ samplingDirection f k j z=θ) ↔
      (f z ≠ 0 ∧ (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let a := Real.pi/2+(j : ℝ)*Real.pi-(k : ℝ)*θ
  have ha : a ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    have h₁ := (div_lt_iff₀ hkR).mp hθ.1
    have h₂ := (lt_div_iff₀ hkR).mp hθ.2
    dsimp [a]
    constructor <;> linarith
  have hperiod : ((Complex.exp (-(a : ℂ)*Complex.I)*f z).im=0) =
      ((Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0) := by
    have h := ((rotated_target_line_periodic (f z)).nat_mul j) (Real.pi/2-(k : ℝ)*θ)
    convert h using 1; dsimp [a]; push_cast; ring_nf
  have heq : samplingDirection f k j z=θ ↔ projectiveArgument (f z)=a := by
    unfold samplingDirection
    rw [div_eq_iff hkR.ne']
    dsimp [a]
    constructor <;> intro h <;> linarith
  rw [heq]
  constructor
  · rintro ⟨hre,he⟩
    have hn : f z≠0 := fun hz => hre (by rw [hz]; rfl)
    refine ⟨hn,?_⟩
    rw [← hperiod]
    exact (projectiveArgument_fiber (f z) hn a ha).mp ⟨hre,he⟩
  · rintro ⟨hn,he⟩
    apply (projectiveArgument_fiber (f z) hn a ha).mpr
    rwa [hperiod]
theorem samplingPlaneMap_fiber (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) (θ h : ℝ) :
    samplingPlaneMap f k j z=(θ : ℂ)+(h : ℂ)*Complex.I ↔
      samplingDirection f k j z=θ ∧ (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h := by
  constructor
  · intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [samplingPlaneMap,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_add,add_zero,mul_one,sub_zero] at hr hi
    refine ⟨hr,?_⟩
    simpa only [Complex.mul_im,hr] using hi
  · rintro ⟨hθ,hh⟩
    simp only [samplingPlaneMap,hθ,hh]
def sampledPointCount (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ f z ≠ 0 ∧
    (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0 ∧
    (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞)
theorem sampling_branch_count_eq (f : ℂ → ℂ) (S : Set ℂ)
    (k j : ℕ) (hk : 0 < k) (θ h : ℝ) (hθ : θ ∈ samplingAngleCell k j) :
    planeFiberCount (samplingPlaneMap f k j) (S \ {z : ℂ | (f z).re=0})
      ((θ : ℂ)+(h : ℂ)*Complex.I) = sampledPointCount f S k θ h := by
  apply congrArg (fun T : Set ℂ => (T.encard : ℝ≥0∞))
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_sdiff,samplingPlaneMap_fiber]
  rw [show ((z ∈ S ∧ (f z).re≠0) ∧ samplingDirection f k j z=θ ∧
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h) ↔
    (z ∈ S ∧ ((f z).re≠0 ∧ samplingDirection f k j z=θ) ∧
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h) by tauto,
    samplingDirection_fiber f k j hk θ hθ z]
  tauto
theorem sampling_branch_count_zero (f : ℂ → ℂ) (S : Set ℂ)
    (k j : ℕ) (hk : 0 < k) (θ h : ℝ) (hθ : θ ∉ samplingAngleCell k j) :
    planeFiberCount (samplingPlaneMap f k j) (S \ {z : ℂ | (f z).re=0})
      ((θ : ℂ)+(h : ℂ)*Complex.I) = 0 := by
  have he : {z : ℂ | z ∈ S \ {z : ℂ | (f z).re=0} ∧
      samplingPlaneMap f k j z=(θ : ℂ)+(h : ℂ)*Complex.I} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have heq := ((samplingPlaneMap_fiber f k j z θ h).mp hz.2).1
    exact hθ (heq ▸ samplingDirection_mem_cell f k j hk z)
  simp only [planeFiberCount,he,Set.encard_empty,ENat.toENNReal_zero]
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem samplingAngleCell_unique (k i j : ℕ) (hk : 0 < k) (θ : ℝ)
    (hi : θ ∈ samplingAngleCell k i) (hj : θ ∈ samplingAngleCell k j) : i=j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hi₁ := (div_lt_iff₀ hkR).mp hi.1
  have hi₂ := (lt_div_iff₀ hkR).mp hi.2
  have hj₁ := (div_lt_iff₀ hkR).mp hj.1
  have hj₂ := (lt_div_iff₀ hkR).mp hj.2
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hR : (i : ℝ)+1 ≤ j := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  · have hR : (j : ℝ)+1 ≤ i := by exact_mod_cast h
    nlinarith [Real.pi_pos]
theorem samplingAngleCell_cover (k : ℕ) (hk : 0 < k) (θ : ℝ)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (he : θ ∉ Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ))) :
    ∃ j ∈ Finset.range k, θ ∈ samplingAngleCell k j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let t := (k : ℝ)*θ/Real.pi
  have ht : 0 ≤ t := le_of_lt (div_pos (mul_pos hkR hθ.1) Real.pi_pos)
  let j := ⌊t⌋₊
  have hj₁ : (j : ℝ) ≤ t := Nat.floor_le ht
  have hj₂ : t < (j : ℝ)+1 := Nat.lt_floor_add_one t
  have hjk : j < k := by
    apply (Nat.floor_lt ht).mpr
    apply (div_lt_iff₀ Real.pi_pos).mpr
    nlinarith [hθ.2]
  have hjstrict : (j : ℝ) < t := by
    refine lt_of_le_of_ne hj₁ ?_
    intro h
    apply he
    refine ⟨j,?_⟩
    apply (div_eq_iff hkR.ne').mpr
    have hh := (eq_div_iff Real.pi_ne_zero).mp h
    nlinarith [hh]
  refine ⟨j,Finset.mem_range.mpr hjk,?_⟩
  constructor
  · apply (div_lt_iff₀ hkR).mpr
    have hh := (lt_div_iff₀ Real.pi_pos).mp hjstrict
    nlinarith [hh]
  · apply (lt_div_iff₀ hkR).mpr
    have hh := (div_lt_iff₀ Real.pi_pos).mp hj₂
    nlinarith [hh]
theorem samplingAngleCell_subset (k j : ℕ) (hk : 0 < k) (hj : j < k) :
    samplingAngleCell k j ⊆ Ioo (0 : ℝ) Real.pi := by
  intro θ hθ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast hj
  constructor
  · exact lt_of_le_of_lt (by positivity) hθ.1
  · apply lt_of_lt_of_le hθ.2
    apply (div_le_iff₀ hkR).mpr
    nlinarith [Real.pi_pos]
theorem sampling_count_sum (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k)
    (θ h : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (he : θ ∉ Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ))) :
    (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
      (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) =
      sampledPointCount f S k θ h := by
  obtain ⟨j,hjk,hjθ⟩ := samplingAngleCell_cover k hk θ hθ he
  rw [Finset.sum_eq_single j]
  · exact sampling_branch_count_eq f S k j hk θ h hjθ
  · intro i hi hij
    apply sampling_branch_count_zero f S k i hk θ h
    exact fun hθi => hij (samplingAngleCell_unique k i j hk θ hθi hjθ)
  · exact fun hj => (hj hjk).elim
theorem sampling_count_sum_outside (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k)
    (θ h : ℝ) (hθ : θ ∉ Ioo (0 : ℝ) Real.pi) :
    (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
      (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply sampling_branch_count_zero f S k j hk θ h
  exact fun he => hθ (samplingAngleCell_subset k j hk (Finset.mem_range.mp hj) he)
theorem sampling_count_sum_ae (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ θ : ℝ ∂volume, ∀ h : ℝ,
      (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
        (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) =
        (Ioo (0 : ℝ) Real.pi).indicator (fun θ => sampledPointCount f S k θ h) θ := by
  classical
  have hn : volume (Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ)))=0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hn] with θ hθ h
  by_cases hi : θ ∈ Ioo (0 : ℝ) Real.pi
  · rw [Set.indicator_of_mem hi]
    exact sampling_count_sum f S k hk θ h hi hθ
  · rw [Set.indicator_of_notMem hi]
    exact sampling_count_sum_outside f S k hk θ h hi
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem lintegral_plane_real_coordinates (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g volume) :
    (∫⁻ z : ℂ, g z) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g ((x : ℂ)+(y : ℂ)*Complex.I) := by
  let e := Complex.measurableEquivRealProd.symm
  have hp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hm : AEMeasurable (fun v : ℝ × ℝ => g (e v)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hg.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  calc
    _ = ∫⁻ v : ℝ × ℝ, g (e v) :=
      (hp.lintegral_comp_emb e.measurableEmbedding g).symm
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g (e (x,y)) := by
      rw [Measure.volume_eq_prod,lintegral_prod _ hm]
    _ = _ := by
      congr 1
      funext x
      congr 1
      funext y
      congr 1
      apply Complex.ext <;> simp [e]
theorem sampledPointCount_integral (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sampledPointCount p.eval S k θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  let g : ℂ → ℝ≥0∞ := fun y => ∑ j ∈ Finset.range k,
    planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re=0}) y
  have hg : AEMeasurable g volume := by
    exact Finset.aemeasurable_fun_sum (Finset.range k)
      (fun j _ => sampling_branch_count_aemeasurable p k j S hS)
  have he : (fun θ : ℝ => ∫⁻ h : ℝ, g ((θ : ℂ)+(h : ℂ)*Complex.I)) =ᵐ[volume]
      (Ioo (0 : ℝ) Real.pi).indicator (fun θ => ∫⁻ h : ℝ, sampledPointCount p.eval S k θ h) := by
    filter_upwards [sampling_count_sum_ae p.eval S k hk] with θ hθ
    by_cases hi : θ ∈ Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hi]
      apply lintegral_congr
      intro h
      simpa only [Set.indicator_of_mem hi] using hθ h
    · rw [Set.indicator_of_notMem hi]
      have hz : (fun h : ℝ => g ((θ : ℂ)+(h : ℂ)*Complex.I)) = fun _ => 0 := by
        funext h
        simpa only [Set.indicator_of_notMem hi] using hθ h
      rw [hz,lintegral_zero]
  rw [← sampling_area_density p hn k S hS]
  change _ = ∫⁻ y : ℂ, g y
  rw [lintegral_plane_real_coordinates g hg,lintegral_congr_ae he,
    lintegral_indicator measurableSet_Ioo]
end EHP
end
end
