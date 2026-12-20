import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part018
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part019
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part020

noncomputable section WrapFile0793
open Set Filter
open scoped Matrix ComplexOrder Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_sq_eq_complexify_det_of_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef) :
    OAI.OLinearAlgebra.Moore.mooreDet n A ^ 2 = (OAI.OLinearAlgebra.Moore.complexify A).det.re := by
  have hline : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hleft : Continuous (fun t : ℝ ↦ OAI.OLinearAlgebra.Moore.mooreDet n (A + t • 1) ^ 2) :=
    ((OAI.OLinearAlgebra.Moore.continuous_mooreDet n).comp hline).pow 2
  have hright : Continuous (fun t : ℝ ↦ (OAI.OLinearAlgebra.Moore.complexify (A + t • 1)).det.re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    simp only [OAI.OLinearAlgebra.Moore.complexify_add, OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
    fun_prop
  have hclosed := isClosed_eq hleft hright
  have hsub : Ioi (0 : ℝ) ⊆ {t | OAI.OLinearAlgebra.Moore.mooreDet n (A + t • 1) ^ 2 = (OAI.OLinearAlgebra.Moore.complexify (A + t • 1)).det.re} := by
    intro t ht
    exact OAI.OLinearAlgebra.Moore.mooreDet_sq_eq_complexify_det_of_posDef _ (OAI.OLinearAlgebra.Moore.complexify_add_pos_identity A hA ht)
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have heq : OAI.OLinearAlgebra.Moore.mooreDet n (A + (0 : ℝ) • 1) ^ 2 = (OAI.OLinearAlgebra.Moore.complexify (A + (0 : ℝ) • 1)).det.re :=
    closure_minimal hsub hclosed hzero
  simpa only [zero_smul, add_zero] using heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_posDef_of_posSemidef_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hdet : 0 < A.det.re) : A.PosDef := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [hd] at hdet
  apply hA.isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hi : hA.isHermitian.eigenvalues i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet.ne') i (Finset.mem_univ i)
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) hi.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_posDef_of_posSemidef_mooreDet_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef)
    (hdet : 0 < OAI.OLinearAlgebra.Moore.mooreDet n A) : (OAI.OLinearAlgebra.Moore.complexify A).PosDef := by
  apply complex_posDef_of_posSemidef_det_pos _ hA
  rw [← mooreDet_sq_eq_complexify_det_of_posSemidef A hA]
  positivity

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0793

noncomputable section WrapFile0998
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundedPositiveData (n : ℕ) (R m : ℝ) : Set (Matrix (Fin n) (Fin n) Q) :=
  {A | ‖A‖ ≤ R ∧ A.IsHermitian ∧ (∀ z, 0 ≤ (quaternionForm A z).re) ∧ m ≤ OAI.OLinearAlgebra.Moore.mooreDet n A}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_boundedPositiveData (n : ℕ) (R m : ℝ) :
    IsCompact (boundedPositiveData n R m) := by
  apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) Q) R).of_isClosed_subset
  · have hHerm : IsClosed {A : Matrix (Fin n) (Fin n) Q | A.IsHermitian} :=
      isClosed_eq (by fun_prop) continuous_id
    have hq : IsClosed {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (quaternionForm A z).re} := by
      have heq : {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (quaternionForm A z).re} =
          ⋂ z : Fin n → Q, {A | 0 ≤ (quaternionForm A z).re} := by
        ext A
        simp
      rw [heq]
      exact isClosed_iInter (fun z ↦ isClosed_le continuous_const
        (continuous_quaternionForm_re continuous_id continuous_const))
    unfold boundedPositiveData
    simp only [Set.ofPred_and]
    exact (isClosed_le continuous_norm continuous_const).inter
      (hHerm.inter (hq.inter (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (OAI.OLinearAlgebra.Moore.continuous_mooreDet n))))
  · intro A hA
    simpa only [mem_closedBall, dist_zero_right] using hA.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedPositiveData_posDef {n : ℕ} {R m : ℝ} (hm : 0 < m)
    {A : Matrix (Fin n) (Fin n) Q} (hA : A ∈ boundedPositiveData n R m) :
    (OAI.OLinearAlgebra.Moore.complexify A).PosDef := by
  exact complexify_posDef_of_posSemidef_mooreDet_pos A
    ((OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff hA.2.1).mpr hA.2.2.1) (hm.trans_le hA.2.2.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_real_smul {n : ℕ} (a : ℝ) (g : Fin n → Q) :
    OAI.Analysis.Calculus.Quaternion.outer (a • g) = a ^ 2 • OAI.Analysis.Calculus.Quaternion.outer g := by
  apply Matrix.ext
  intro i j
  simp [OAI.Analysis.Calculus.Quaternion.outer, Pi.smul_apply, smul_smul, pow_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def logPrincipalSymbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) : ℝ :=
  OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) / OAI.OLinearAlgebra.Moore.mooreDet n A

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logPrincipalSymbol_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (a : ℝ) (v : CoordinateSpace n 4) :
    logPrincipalSymbol A (a • v) = a ^ 2 * logPrincipalSymbol A v := by
  unfold logPrincipalSymbol
  rw [gradientMap_real_smul, outer_real_smul, OAI.OLinearAlgebra.Moore.mooreDifferential_smul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logPrincipalSymbol_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) (hv : v ≠ 0) :
    0 < logPrincipalSymbol A v := by
  have hd := OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA
  obtain ⟨C, hAC, hCA⟩ := OAI.OLinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  apply div_pos _ hd
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hd
  intro hz
  have hzero : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (0 : Fin n × Fin 4 → ℝ) = 0 := by
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap]
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective (hz.trans hzero.symm)
  apply hv
  ext i
  exact congrFun heq i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_logPrincipalSymbol {n : ℕ} {R m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      logPrincipalSymbol p.1 p.2) (boundedPositiveData n R m ×ˢ sphere 0 1) := by
  have hg : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2) := by
    unfold OAI.Analysis.Calculus.Quaternion.gradientMap
    fun_prop
  have ho : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2)) :=
    continuous_outer_map (n := n) (ν := fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2) hg
  have hp : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      (p.1, OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2))) := continuous_fst.prodMk ho
  have hn : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.OLinearAlgebra.Moore.mooreDifferential n p.1 (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2))) :=
    (OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).comp
      (f := fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
        (p.1, OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2))) hp
  exact hn.continuousOn.div ((OAI.OLinearAlgebra.Moore.continuous_mooreDet n).comp continuous_fst).continuousOn
    (fun p hp ↦ (hm.trans_le hp.1.2.2.2).ne')

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logPrincipalSymbol_uniform_of_bounded_data {n : ℕ} (hn : 1 ≤ n)
    (R m : ℝ) (hm : 0 < m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A ∈ boundedPositiveData n R m,
      ∀ v : CoordinateSpace n 4, c * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧
        logPrincipalSymbol A v ≤ C * ‖v‖ ^ 2 := by
  by_cases hne : (boundedPositiveData n R m).Nonempty
  · have hK := isCompact_boundedPositiveData n R m
    have hq := continuousOn_logPrincipalSymbol (n := n) (R := R) hm
    have hs : ∀ A ∈ boundedPositiveData n R m, ∀ (a : ℝ) v,
        logPrincipalSymbol A (a • v) = a ^ 2 * logPrincipalSymbol A v :=
      fun A _ a v ↦ logPrincipalSymbol_smul A a v
    obtain ⟨c, hc, hlo⟩ := uniform_positive_quadratic_lower hK hne
      (fourSlot_unitSphere_nonempty hn) logPrincipalSymbol hq
      (fun A hA v hv ↦ logPrincipalSymbol_pos A (boundedPositiveData_posDef hm hA) v hv) hs
    obtain ⟨C, hC, hhi⟩ := uniform_quadratic_upper hK hne
      (fourSlot_unitSphere_nonempty hn) logPrincipalSymbol hq hs
    exact ⟨c, C, hc, hC, fun A hA v ↦ ⟨hlo A hA v, hhi A hA v⟩⟩
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun A hA ↦ (hne ⟨A, hA⟩).elim⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0998

noncomputable section WrapFile1050
noncomputable section
open MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (c • f)) x = c • fderiv ℝ (fderiv ℝ f) x := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (c • f) = c • fderiv ℝ f := by
    funext y
    exact fderiv_const_smul (hf.differentiable (by norm_num) y) c
  rw [he]
  exact fderiv_const_smul (hDf.differentiable one_ne_zero x) c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poissonPotential_hessian_holder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (poissonPotential f)) z -
        fderiv ℝ (fderiv ℝ (poissonPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := newtonianPotential_hessian_holder (show 2 ≤ m by omega) hα hα1
  have hn : 0 < |(poissonNormalization m)⁻¹| := abs_pos.mpr (inv_ne_zero (poissonNormalization_ne_zero hm))
  refine ⟨|(poissonNormalization m)⁻¹| * C, mul_pos hn hC, ?_⟩
  intro f hf hfc H hH hh x z
  have hu := contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc
  simp only [poissonPotential, second_fderiv_const_smul _ hu]
  have h := mul_le_mul_of_nonneg_left (hb f hf hfc H hH hh x z) hn.le
  have hs (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      ‖(poissonNormalization m)⁻¹ • A‖ ≤ |(poissonNormalization m)⁻¹| * ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(poissonNormalization m)⁻¹ * A v w‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |(poissonNormalization m)⁻¹| * (‖A v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (abs_nonneg _)
      _ ≤ |(poissonNormalization m)⁻¹| * ((‖A‖ * ‖v‖) * ‖w‖) := by
        gcongr
        exact A.le_opNorm v
      _ = _ := by ring
  have hsub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      (poissonNormalization m)⁻¹ • A - (poissonNormalization m)⁻¹ • B =
        (poissonNormalization m)⁻¹ • (A - B) := by
    ext v w
    change (poissonNormalization m)⁻¹ * A v w - (poissonNormalization m)⁻¹ * B v w =
      (poissonNormalization m)⁻¹ * (A v w - B v w)
    ring
  rw [hsub]
  exact (hs _).trans (by simpa only [mul_assoc] using h)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1050

noncomputable section WrapFile1106
noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_newtonianPotential_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (newtonianPotential f) x = poissonNormalization m * f x := by
  have hJ := (newtonianPotential_C2_limit hm f hf hfc hH hα hα1 hh).2.2
  have ht : Tendsto (fun k => laplacian (mollifiedNewtonianPotential f k) x) atTop
      (𝓝 (laplacian (newtonianPotential f) x)) := by
    simp only [laplacian_coordinate]
    apply tendsto_finsetSum
    intro i _
    exact clm_apply_tendsto (clm_apply_tendsto (hJ.tendsto_at x) (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  have he (k : ℕ) : laplacian (mollifiedNewtonianPotential f k) x =
      poissonNormalization m * smoothData (standardMollifier m k) f x :=
    laplacian_newtonianPotential hm _ ((contDiff_smoothData _ f hf).of_le (by simp))
      (hasCompactSupport_smoothData _ f hfc) x
  simp only [he] at ht
  exact tendsto_nhds_unique ht ((smoothData_tendsto f hf x).const_mul (poissonNormalization m))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_poissonPotential_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ContDiff ℝ 2 (poissonPotential f) := by
  simpa only [poissonPotential, Pi.smul_apply] using!
    (newtonianPotential_C2_limit hm f hf hfc hH hα hα1 hh).1.const_smul (poissonNormalization m)⁻¹

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_poissonPotential_holder {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) : laplacian (poissonPotential f) x = f x := by
  have hu := (newtonianPotential_C2_limit (show 2 ≤ m by omega) f hf hfc hH hα hα1 hh).1
  rw [poissonPotential, laplacian_smul _ hu.contDiffAt,
    laplacian_newtonianPotential_holder (show 2 ≤ m by omega) f hf hfc hH hα hα1 hh x]
  change (poissonNormalization m)⁻¹ * (poissonNormalization m * f x) = f x
  rw [← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poissonPotential_holder_hessian {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      Continuous f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (poissonPotential f)) z -
        fderiv ℝ (fderiv ℝ (poissonPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := newtonianPotential_holder_hessian (show 2 ≤ m by omega) hα hα1
  have hn : 0 < |(poissonNormalization m)⁻¹| := abs_pos.mpr (inv_ne_zero (poissonNormalization_ne_zero hm))
  refine ⟨|(poissonNormalization m)⁻¹| * C, mul_pos hn hC, ?_⟩
  intro f hf hfc H hH hh x z
  have hu := (newtonianPotential_C2_limit (show 2 ≤ m by omega) f hf hfc hH hα hα1 hh).1
  simp only [poissonPotential, second_fderiv_const_smul _ hu]
  have h := mul_le_mul_of_nonneg_left (hb f hf hfc H hH hh z x) hn.le
  have hs (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      ‖(poissonNormalization m)⁻¹ • A‖ ≤ |(poissonNormalization m)⁻¹| * ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(poissonNormalization m)⁻¹ * A v w‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |(poissonNormalization m)⁻¹| * (‖A v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (abs_nonneg _)
      _ ≤ |(poissonNormalization m)⁻¹| * ((‖A‖ * ‖v‖) * ‖w‖) := by
        gcongr
        exact A.le_opNorm v
      _ = _ := by ring
  have hsub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      (poissonNormalization m)⁻¹ • A - (poissonNormalization m)⁻¹ • B =
        (poissonNormalization m)⁻¹ • (A - B) := by
    ext v w
    change (poissonNormalization m)⁻¹ * A v w - (poissonNormalization m)⁻¹ * B v w =
      (poissonNormalization m)⁻¹ * (A v w - B v w)
    ring
  rw [hsub]
  exact (hs _).trans (by simpa only [mul_assoc] using h)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1106

noncomputable section WrapFile1051
noncomputable section
open MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_laplacian {m : ℕ} (hm : 2 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x : EuclideanSpace ℝ (Fin m)) :
    newtonianPotential (laplacian u) x = poissonNormalization m * u x := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => newtonianKernel m y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) := by
    apply newtonianPotential_integrable (show 1 ≤ m by omega)
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) _ _ x
    · exact (hDD.clm_apply continuous_const).clm_apply continuous_const
    · exact ((huc.fderiv ℝ).fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (by simp)
  calc
    _ = ∫ y, ∑ i : Fin m, newtonianKernel m y *
        fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
      simp only [newtonianPotential, laplacian_coordinate, Finset.mul_sum]
    _ = ∑ i : Fin m, newtonianPotential (fun y => fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) x :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = laplacian (newtonianPotential u) x := by
      rw [laplacian_coordinate]
      apply Finset.sum_congr rfl
      intro i hi
      exact (second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) u hu huc x _ _).symm
    _ = _ := laplacian_newtonianPotential hm u hu huc x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poissonPotential_laplacian {m : ℕ} (hm : 3 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    poissonPotential (laplacian u) = u := by
  funext x
  change (poissonNormalization m)⁻¹ * newtonianPotential (laplacian u) x = u x
  rw [newtonianPotential_laplacian (show 2 ≤ m by omega) u hu huc,
    ← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_laplacian_of_four {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 4 u) : ContDiff ℝ 2 (laplacian u) := by
  have hD : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ContDiff.sum fun i _ => (hDD.clm_apply contDiff_const).clm_apply contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_laplacian {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (huc : HasCompactSupport u) : HasCompactSupport (laplacian u) := by
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ((huc.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
      ∑ i : Fin m, A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (by simp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_schauder_estimate {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 4 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := poissonPotential_hessian_holder hm hα hα1
  refine ⟨C, hC, ?_⟩
  intro u hu huc H hH hh x z
  have h := hb (laplacian u) (contDiff_laplacian_of_four u hu) (hasCompactSupport_laplacian u huc) H hH hh x z
  rw [poissonPotential_laplacian hm u (hu.of_le (by norm_num)) huc] at h
  exact h

end OAI.Analysis.PDE.Schauder
end
end WrapFile1051

noncomputable section WrapFile1052
noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_laplacian_of_two {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    laplacian (smoothData φ u) = smoothData φ (laplacian u) := by
  funext x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => φ.normed volume y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed ((hDD.clm_apply continuous_const).clm_apply continuous_const).locallyIntegrable x
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_smoothData φ u hu huc]
  simp only [smoothData, scalarConvolution]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [laplacian_coordinate, Finset.mul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_schauder_estimate_C2 {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate hm hα hα1
  refine ⟨(m : ℝ) * m * C + 1, by positivity, ?_⟩
  intro u hu huc H hH hh x z
  have hk (k : ℕ) : ‖fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
      fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
    apply hb _ ((contDiff_smoothData _ u hu.continuous).of_le (by simp))
      (hasCompactSupport_smoothData _ u huc) H hH
    intro a b
    rw [laplacian_smoothData _ u hu huc]
    exact smoothData_holder _ _ (continuous_laplacian_of_two u hu) hh a b
  have he (i j : Fin m) : |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖z - x‖ ^ α := by
    have ht := ((second_fderiv_smoothData_tendsto u hu huc z
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).sub
      (second_fderiv_smoothData_tendsto u hu huc x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))).abs
    have hb' (k : ℕ) := (euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
       fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x) i j).trans (hk k)
    simpa using le_of_tendsto ht (Eventually.of_forall fun k => by simpa using hb' k)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C * H * ‖z - x‖ ^ α :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = (m : ℝ) * m * C * H * ‖z - x‖ ^ α := by simp; ring
    _ ≤ ((m : ℝ) * m * C + 1) * H * ‖z - x‖ ^ α := by gcongr; linarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile1052

noncomputable section WrapFile1108
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_holder_bounds {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Continuous f → HasCompactSupport f →
      Function.support f ⊆ ball 0 R → ∀ N, 0 ≤ N →
      (∀ x, |f x| ≤ N) → (∀ x y, |f x - f y| ≤ N * ‖x - y‖ ^ α) →
      (∀ x, |newtonianPotential f x| ≤ C * N) ∧
      (∀ x, ‖fderiv ℝ (newtonianPotential f) x‖ ≤ C * N) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * N) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) y‖ ≤ C * N * ‖x - y‖ ^ α) := by
  obtain ⟨B, hB, hb⟩ := newtonianPotential_hessian_bound hm hα
  obtain ⟨S, hS, hs⟩ := newtonianPotential_holder_hessian hm hα hα1
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (1 + R))
  let B₀ := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 + V
  let B₂ := (m : ℝ) * m * B * (3 + 2 * V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hB₀ : 0 ≤ B₀ := add_nonneg (rieszBallMass_nonneg volume 2) hV
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  refine ⟨3 * B₀ + 2 * B₂ + S + 1, by positivity, ?_⟩
  intro f hf hfc hsupport N hN hu hh
  have hsupport' : Function.support f ⊆ ball 0 (1 + R) :=
    hsupport.trans (ball_subset_ball (by linarith))
  have hI : (∫ x, |f x|) ≤ V * N := integral_abs_le_of_support_ball f hsupport' hu
  have hzero (x) : |newtonianPotential f x| ≤ B₀ * N := by
    have h := newtonianPotential_bound hm f (hf.integrable_of_hasCompactSupport hfc) hN hu hI x
    dsimp only [B₀]
    nlinarith
  have hreg := newtonianPotential_C2_limit hm f hf hfc hN hα hα1 hh
  have htwo (x) : ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ B₂ * N := by
    have hentry (i j : Fin m) :
        |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
          B * (3 + 2 * V) * N := by
      have ht := clm_apply_tendsto (clm_apply_tendsto (hreg.2.2.tendsto_at x)
        (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
      apply le_of_tendsto ht.abs
      filter_upwards with k
      have hrad : (standardMollifier m k).rOut ^ α ≤ 1 :=
        Real.rpow_le_one (le_of_lt (standardMollifier m k).rOut_pos)
          (pow_le_one₀ (by norm_num) (by norm_num)) hα.le
      have hus (z) : |smoothData (standardMollifier m k) f z| ≤ 2 * N := by
        have he := smoothData_error (standardMollifier m k) f hf hN hα.le hh z
        have hle := mul_le_mul_of_nonneg_left hrad hN
        have ht := abs_add_le (smoothData (standardMollifier m k) f z - f z) (f z)
        rw [sub_add_cancel] at ht
        linarith [hu z]
      have hss : Function.support (smoothData (standardMollifier m k) f) ⊆ ball 0 (1 + R) := by
        apply (support_smoothData_subset_ball _ f hsupport).trans
        apply ball_subset_ball
        have hk : (standardMollifier m k).rOut ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have his : (∫ z, |smoothData (standardMollifier m k) f z|) ≤ V * (2 * N) :=
        integral_abs_le_of_support_ball _ hss hus
      have hess := hb (smoothData (standardMollifier m k) f)
        ((contDiff_smoothData _ f hf).of_le (by simp)) (hasCompactSupport_smoothData _ f hfc)
        N (2 * N) (V * (2 * N)) hN (by positivity) (by positivity)
        (smoothData_holder _ f hf hh) hus his x
      exact (euclidean_bilinear_entry_le_norm _ i j).trans (hess.trans (by ring_nf; rfl))
    calc
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
        euclidean_bilinear_norm_le_sum _
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, B * (3 + 2 * V) * N :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
      _ = B₂ * N := by simp [B₂]; ring
  have hone := gradient_bound_of_function_hessian_bound _ hreg.1
    (mul_nonneg hB₀ hN) (mul_nonneg hB₂ hN) hzero htwo
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hzero x).trans (mul_le_mul_of_nonneg_right (by linarith) hN)
  · intro x
    exact (hone x).trans (by nlinarith)
  · intro x
    exact (htwo x).trans (mul_le_mul_of_nonneg_right (by linarith) hN)
  · intro x y
    exact (hs f hf hfc N hN hh x y).trans (by gcongr; linarith)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1108

noncomputable section WrapFile1077
noncomputable section
open MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_sub_nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian u x - nondivergenceOperator A u x =
      ∑ i : Fin m, ∑ j : Fin m, ((if i = j then 1 else 0) - A x i j) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp [nondivergenceOperator, laplacian_coordinate]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_perturbation_holder {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {α θ M H K F : ℝ}
    (hθ : 0 ≤ θ) (hM : 0 ≤ M) (_ : 0 ≤ H) (_ : 0 ≤ K)
    (hclose : ∀ x i j, |(if i = j then 1 else 0) - A x i j| ≤ θ)
    (hA : ∀ x y i j, |A x i j - A y i j| ≤ M * ‖x - y‖ ^ α)
    (hDu : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hHu : ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (hLu : ∀ x y, |nondivergenceOperator A u x - nondivergenceOperator A u y| ≤ F * ‖x - y‖ ^ α) :
    ∀ x y, |laplacian u x - laplacian u y| ≤
      (F + (m : ℝ) * m * (θ * H + M * K)) * ‖x - y‖ ^ α := by
  intro x y
  let D (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :=
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  let R (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) := ((if i = j then 1 else 0) - A x i j) * D x i j
  have he (i j : Fin m) : |R x i j - R y i j| ≤ (θ * H + M * K) * ‖x - y‖ ^ α := by
    have hd := (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i j).trans (hHu x y)
    have hy := (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) y) i j).trans (hDu y)
    change |D x i j - D y i j| ≤ H * ‖x - y‖ ^ α at hd
    change |D y i j| ≤ K at hy
    have ha : |A y i j - A x i j| ≤ M * ‖x - y‖ ^ α := by simpa only [abs_sub_comm] using hA x y i j
    have hid : R x i j - R y i j =
        ((if i = j then 1 else 0) - A x i j) * (D x i j - D y i j) +
          (A y i j - A x i j) * D y i j := by dsimp [R]; ring
    calc
      _ ≤ |(if i = j then 1 else 0) - A x i j| * |D x i j - D y i j| +
          |A y i j - A x i j| * |D y i j| := by
        rw [hid]
        simpa only [abs_mul] using abs_add_le
          (((if i = j then 1 else 0) - A x i j) * (D x i j - D y i j))
          ((A y i j - A x i j) * D y i j)
      _ ≤ θ * (H * ‖x - y‖ ^ α) + (M * ‖x - y‖ ^ α) * K := add_le_add (mul_le_mul (hclose x i j) hd (abs_nonneg _) hθ)
          (mul_le_mul ha hy (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)))
      _ = _ := by ring
  have hres : |(laplacian u x - nondivergenceOperator A u x) -
      (laplacian u y - nondivergenceOperator A u y)| ≤
      (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := by
    rw [laplacian_sub_nondivergenceOperator, laplacian_sub_nondivergenceOperator]
    change |(∑ i, ∑ j, R x i j) - (∑ i, ∑ j, R y i j)| ≤ _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ∑ j, |R x i j - R y i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (θ * H + M * K) * ‖x - y‖ ^ α :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
      _ = _ := by simp; ring
  have hid : laplacian u x - laplacian u y =
      (nondivergenceOperator A u x - nondivergenceOperator A u y) +
        ((laplacian u x - nondivergenceOperator A u x) - (laplacian u y - nondivergenceOperator A u y)) := by ring
  rw [hid]
  calc
    _ ≤ |nondivergenceOperator A u x - nondivergenceOperator A u y| +
        |(laplacian u x - nondivergenceOperator A u x) - (laplacian u y - nondivergenceOperator A u y)| := abs_add_le _ _
    _ ≤ F * ‖x - y‖ ^ α + (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := add_le_add (hLu x y) hres
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1077

noncomputable section WrapFile1075
noncomputable section
open MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] E) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w = fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) := (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (u ∘ L) y w) = fun y => fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y => fderiv ℝ u (L y) (L w)) = (fun y => fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _) L.differentiableAt,
    L.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_trace_pullback {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (p : Fin m → EuclideanSpace ℝ (Fin m)) :
    (∑ k, B (p k) (p k)) = ∑ i : Fin m, ∑ j : Fin m,
      (∑ k, p k i * p k j) * B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  have he : (∑ k, B (p k) (p k)) = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (p k i * p k j) * B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
    Finset.sum_congr rfl (fun k _ => euclidean_bilinear_expansion B (p k) (p k))
  rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def linearEllipticMatrix {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ := fun i j =>
      ∑ k : Fin m, (L (EuclideanSpace.single k (1 : ℝ))) i * (L (EuclideanSpace.single k (1 : ℝ))) j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_comp_linear {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 2 u) (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (u ∘ L) x = ∑ i : Fin m, ∑ j : Fin m,
      linearEllipticMatrix L i j * fderiv ℝ (fderiv ℝ u) (L x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_comp_linear u hu L]
  exact bilinear_trace_pullback _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_norm_le_pullback {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ∀ v w, A v w = B (L v) (L w)) :
    ‖A‖ ≤ ‖B‖ * ‖L‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [h]
  calc
    _ ≤ ‖B (L v)‖ * ‖L w‖ := (B (L v)).le_opNorm _
    _ ≤ (‖B‖ * ‖L v‖) * ‖L w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖B‖ * (‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) := by gcongr <;> exact L.le_opNorm _
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1075

noncomputable section WrapFile1115
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compactSupport_tendsto_zero {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (hfc : HasCompactSupport f) : Tendsto f (cocompact E) (𝓝 0) := by
  have he : f =ᶠ[cocompact E] (fun _ => 0) := by
    filter_upwards [hfc.isCompact.compl_mem_cocompact] with x hx
    by_contra h
    exact hx (subset_closure h)
  exact tendsto_const_nhds.congr' he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_far_bound {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f)
    {R : ℝ} (hR : 0 < R) (hs : Function.support f ⊆ ball 0 R)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 2 * R ≤ ‖x‖) :
    |newtonianPotential f x| ≤ (‖x‖ / 2) ^ (2 - (m : ℝ)) * ∫ y, |f y| := by
  have he : newtonianPotential f x = ∫ y, newtonianKernel m (x - y) * f y := by
    have h := integral_sub_left_eq_self (fun y => newtonianKernel m y * f (x - y)) volume x
    simpa only [sub_sub_cancel, newtonianPotential] using h.symm
  rw [he]
  have hi : Integrable (fun y => (‖x‖ / 2) ^ (2 - (m : ℝ)) * |f y|) := hf.norm.const_mul _
  have hb : ∀ᵐ y, ‖newtonianKernel m (x - y) * f y‖ ≤
      (‖x‖ / 2) ^ (2 - (m : ℝ)) * |f y| := by
    filter_upwards with y
    by_cases hy : f y = 0
    · simp [hy]
    have hyn : ‖y‖ < R := by simpa using hs hy
    have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have ht := norm_sub_norm_le x y
      linarith
    have hxpos : 0 < ‖x‖ / 2 := by linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, newtonianKernel_eq_norm_rpow,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hxpos hxy (by
        have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
        linarith))
      (abs_nonneg _)
  simpa only [integral_const_mul, Real.norm_eq_abs] using norm_integral_le_of_norm_le hi hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_tendsto_zero {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (newtonianPotential f) (cocompact (EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
  obtain ⟨R, hR, hs⟩ := hfc.isCompact.isBounded.subset_ball_lt 0 0
  have hsupport : Function.support f ⊆ ball 0 R := subset_closure.trans hs
  have hp : 0 < (m : ℝ) - 2 := by
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ht : Tendsto (fun x : EuclideanSpace ℝ (Fin m) => (‖x‖ / 2) ^ (2 - (m : ℝ)))
      (cocompact _) (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hp).comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
        (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin m))))
    change Tendsto (fun x : EuclideanSpace ℝ (Fin m) => (‖x‖ / 2) ^ (-((m : ℝ) - 2)))
      (cocompact _) (𝓝 0) at h
    simpa only [neg_sub] using h
  have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin m) in cocompact _, 2 * R ≤ ‖x‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  apply squeeze_zero_norm' ?_ (by simpa using ht.mul_const (∫ y, |f y|))
  filter_upwards [hev] with x hx
  exact newtonianPotential_far_bound hm f (hf.integrable_of_hasCompactSupport hfc) hR hsupport x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poissonPotential_tendsto_zero {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (poissonPotential f) (cocompact (EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
  change Tendsto (fun x => (poissonNormalization m)⁻¹ * newtonianPotential f x) _ _
  simpa only [mul_zero] using
    (newtonianPotential_tendsto_zero hm f hf hfc).const_mul (poissonNormalization m)⁻¹

end OAI.Analysis.PDE.Schauder
end
end WrapFile1115

noncomputable section WrapFile1078
noncomputable section
open MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_constant_coefficient_schauder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ F, 0 ≤ F →
      (∀ x y, |nondivergenceOperator (fun _ => linearEllipticMatrix L.toContinuousLinearMap) u x -
        nondivergenceOperator (fun _ => linearEllipticMatrix L.toContinuousLinearMap) u y| ≤ F * ‖x - y‖ ^ α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * F * ‖x - y‖ ^ α := by
  obtain ⟨S, hS, hs⟩ := compact_schauder_estimate_C2 hm hα hα1
  let a : ℝ := ‖L.toContinuousLinearMap‖ ^ α
  let b : ℝ := ‖L.symm.toContinuousLinearMap‖ ^ α
  let c : ℝ := ‖L.symm.toContinuousLinearMap‖ ^ 2
  have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (norm_nonneg _) _
  have hc : 0 ≤ c := sq_nonneg _
  refine ⟨S * a * b * c + 1, by positivity, ?_⟩
  intro u hu huc F hF hforce x y
  let g := u ∘ L.toContinuousLinearMap
  have hg : ContDiff ℝ 2 g := hu.comp L.contDiff
  have hgc : HasCompactSupport g := huc.comp_homeomorph L.toHomeomorph
  have hlap : laplacian g = fun z => nondivergenceOperator (fun _ => linearEllipticMatrix L.toContinuousLinearMap) u (L z) := by
    funext z
    unfold nondivergenceOperator
    exact laplacian_comp_linear u hu L.toContinuousLinearMap z
  have hgf (z w : EuclideanSpace ℝ (Fin m)) : |laplacian g z - laplacian g w| ≤ (F * a) * ‖z - w‖ ^ α := by
    rw [hlap]
    have hnorm : ‖L z - L w‖ ≤ ‖L.toContinuousLinearMap‖ * ‖z - w‖ := by
      simpa only [map_sub] using! L.toContinuousLinearMap.le_opNorm (z - w)
    calc
      _ ≤ F * ‖L z - L w‖ ^ α := hforce _ _
      _ ≤ F * (‖L.toContinuousLinearMap‖ * ‖z - w‖) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm hα.le) hF
      _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; dsimp [a]; ring
  have hnorm : ‖L.symm x - L.symm y‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x - y‖ := by
    simpa only [map_sub] using! L.symm.toContinuousLinearMap.le_opNorm (x - y)
  have hdiff := hs g hg hgc (F * a) (mul_nonneg hF ha) hgf (L.symm y) (L.symm x)
  have hpull : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (L.symm x) - fderiv ℝ (fderiv ℝ g) (L.symm y)‖ * c := by
    apply bilinear_norm_le_pullback _ _ L.symm.toContinuousLinearMap
    intro v w
    change fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ u) y v w =
      fderiv ℝ (fderiv ℝ g) (L.symm x) (L.symm v) (L.symm w) -
      fderiv ℝ (fderiv ℝ g) (L.symm y) (L.symm v) (L.symm w)
    dsimp only [g]
    rw [second_fderiv_comp_linear u hu, second_fderiv_comp_linear u hu]
    simp
  calc
    _ ≤ (S * (F * a) * ‖L.symm x - L.symm y‖ ^ α) * c :=
      hpull.trans (mul_le_mul_of_nonneg_right hdiff hc)
    _ ≤ (S * (F * a) * (‖L.symm.toContinuousLinearMap‖ * ‖x - y‖) ^ α) * c := by
      gcongr
    _ = (S * a * b * c) * F * ‖x - y‖ ^ α := by
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      dsimp [b]
      ring
    _ ≤ (S * a * b * c + 1) * F * ‖x - y‖ ^ α := by gcongr; linarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile1078

noncomputable section WrapFile1079
noncomputable section
open MeasureTheory Set Metric InnerProductSpace Laplacian Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem toEuclideanCLM_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearEllipticMatrix_toEuclideanCLM {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    linearEllipticMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A * A.transpose := by
  ext i j
  simp only [linearEllipticMatrix, toEuclideanCLM_single, Matrix.mul_apply, Matrix.transpose_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_elliptic_normalization {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ∀ x, ‖L x‖ ^ 2 = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hunit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) S) :=
    hSunit.map (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))
  obtain ⟨U, hU⟩ := hunit
  let L := ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin m)) U
  have hL : L.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
    exact hU
  have hsym : S.transpose = S := by
    have he : S.conjTranspose = S := hS.isHermitian
    simpa using he
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ⟨L, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_toEuclideanCLM, hsym, hsq]
  · intro x
    change ‖L.toContinuousLinearMap x‖ ^ 2 = _
    rw [hL]
    have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
      change star (Matrix.toEuclideanCLM (𝕜 := ℝ) S) = Matrix.toEuclideanCLM (𝕜 := ℝ) S
      rw [← map_star]
      congr 1
    have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
      rw [hadj]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) S * Matrix.toEuclideanCLM (𝕜 := ℝ) S = _
      rw [← map_mul, hsq]
    simpa only [hcomp, RCLike.re_to_real] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).apply_norm_sq_eq_inner_adjoint_right x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m), ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, hL, henergy⟩ := exists_elliptic_normalization A hA
  refine ⟨L, hL, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    have he := (henergy x).trans_le (hupper x)
    have hs := Real.sq_sqrt hΛ
    have hx : ‖L x‖ ≤ Real.sqrt Λ * ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg Λ) (norm_nonneg _))).mp
      nlinarith
    exact hx
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    have he := hlower (L.symm x)
    rw [← henergy, L.apply_symm_apply] at he
    have hs := Real.sq_sqrt hell.le
    have hsp : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
    have hx : Real.sqrt ell * ‖L.symm x‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hsp.le (norm_nonneg _)) (norm_nonneg _)).mp
      nlinarith
    change ‖L.symm x‖ ≤ _
    calc
      ‖L.symm x‖ ≤ ‖x‖ / Real.sqrt ell := (le_div_iff₀ hsp).mpr (by nlinarith)
      _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_posDef_schauder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ F, 0 ≤ F →
      (∀ x y, |nondivergenceOperator (fun _ => A) u x -
        nondivergenceOperator (fun _ => A) u y| ≤ F * ‖x - y‖ ^ α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * F * ‖x - y‖ ^ α := by
  obtain ⟨L, hL, _⟩ := exists_elliptic_normalization A hA
  simpa only [hL] using compact_constant_coefficient_schauder hm hα hα1 L

end OAI.Analysis.PDE.Schauder
end
end WrapFile1079

noncomputable section WrapFile1117
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximum_principle_at_infinity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x i, 0 ≤ a x i)
    (htrace : ∀ x, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x, 0 ≤ OAI.Analysis.PDE.Dirichlet.ellipticValue a v f x)
    (hinfty : Tendsto f (cocompact E) (𝓝 0)) (x : E) : f x ≤ 0 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [zero_add]
  obtain ⟨K, hK, htail⟩ := Filter.mem_cocompact.mp (hinfty.eventually (Iio_mem_nhds hε))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt (‖x‖ + 1) (0 : E)
  have hx : x ∈ closedBall 0 R := by
    simp only [mem_closedBall, dist_zero_right]
    linarith
  apply OAI.Analysis.PDE.Dirichlet.maximum_principle (isCompact_closedBall 0 R) hf
    (fun y _ i => ha y i) (fun y _ => htrace y) (fun y _ => hL y) ?_ x hx
  intro y _hy hyi
  have hnot : y ∉ K := fun hyK => hyi (ball_subset_interior_closedBall (hKR hyK))
  exact (htail hnot).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniqueness_at_infinity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x i, 0 ≤ a x i)
    (htrace : ∀ x, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x, OAI.Analysis.PDE.Dirichlet.ellipticValue a v f x = OAI.Analysis.PDE.Dirichlet.ellipticValue a v g x)
    (hf0 : Tendsto f (cocompact E) (𝓝 0))
    (hg0 : Tendsto g (cocompact E) (𝓝 0)) : f = g := by
  have hle (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
      (hL : ∀ x, OAI.Analysis.PDE.Dirichlet.ellipticValue a v f x = OAI.Analysis.PDE.Dirichlet.ellipticValue a v g x)
      (hf0 : Tendsto f (cocompact E) (𝓝 0))
      (hg0 : Tendsto g (cocompact E) (𝓝 0)) (x : E) : f x ≤ g x := by
    have h := maximum_principle_at_infinity a v (fun y => f y + (-1 : ℝ) • g y)
      (hf.add (hg.const_smul (-1 : ℝ))) ha htrace (fun y => ?_) ?_ x
    · simpa using h
    · rw [OAI.Analysis.PDE.Dirichlet.ellipticValue_add_smul a v hf hg, hL y]
      simp
    · simpa using hf0.add (hg0.const_smul (-1 : ℝ))
  funext x
  exact le_antisymm (hle f g hf hg hL hf0 hg0 x)
    (hle g f hg hf (fun x => (hL x).symm) hg0 hf0 x)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1117

noncomputable section WrapFile1118
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrix_directional_representation {m : ℕ} (hm : 0 < m)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ x, (A x).PosDef) :
    ∃ v : EuclideanSpace ℝ (Fin m) → Fin m → EuclideanSpace ℝ (Fin m),
      (∀ x, 0 < ∑ i, ‖v x i‖ ^ 2) ∧
      (∀ f x, OAI.Analysis.PDE.Dirichlet.ellipticValue (fun _ _ => 1) v f x = nondivergenceOperator A f x) := by
  choose L hL hn using fun x => exists_elliptic_normalization (A x) (hA x)
  refine ⟨fun x i => L x (EuclideanSpace.single i 1), ?_, ?_⟩
  · intro x
    apply Finset.sum_pos'
    · intro i _
      positivity
    · refine ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩
      apply sq_pos_of_pos
      apply norm_pos_iff.mpr
      intro hz
      have he : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) = 0 :=
        (L x).injective (hz.trans (map_zero (L x)).symm)
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z ⟨0, hm⟩) he
      simp at hc
  · intro f x
    simp only [OAI.Analysis.PDE.Dirichlet.ellipticValue, one_mul]
    rw [bilinear_trace_pullback]
    change (∑ i : Fin m, ∑ j : Fin m, linearEllipticMatrix (L x).toContinuousLinearMap i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = _
    rw [hL x]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrix_maximum_principle_at_infinity {m : ℕ} (hm : 0 < m)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ x, (A x).PosDef) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ 2 f) (hL : ∀ x, 0 ≤ nondivergenceOperator A f x)
    (hf0 : Tendsto f (cocompact _) (𝓝 0)) (x : EuclideanSpace ℝ (Fin m)) : f x ≤ 0 := by
  obtain ⟨v, hv, he⟩ := matrix_directional_representation hm A hA
  apply maximum_principle_at_infinity (fun _ _ => 1) v f hf (by intros; norm_num) ?_ ?_ hf0 x
  · simpa only [one_mul] using hv
  · intro y
    rw [he]
    exact hL y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrix_uniqueness_at_infinity {m : ℕ} (hm : 0 < m)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ x, (A x).PosDef) (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hL : ∀ x, nondivergenceOperator A f x = nondivergenceOperator A g x)
    (hf0 : Tendsto f (cocompact _) (𝓝 0)) (hg0 : Tendsto g (cocompact _) (𝓝 0)) : f = g := by
  obtain ⟨v, hv, he⟩ := matrix_directional_representation hm A hA
  apply uniqueness_at_infinity (fun _ _ => 1) v f g hf hg (by intros; norm_num) ?_ ?_ hf0 hg0
  · simpa only [one_mul] using hv
  · intro x
    rw [he, he]
    exact hL x

end OAI.Analysis.PDE.Schauder
end
end WrapFile1118

noncomputable section WrapFile1107
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_of_bounded_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hu : ∀ x, ‖f x‖ ≤ U)
    (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ∀ x y, ‖f x - f y‖ ≤ (L + 2 * U) * ‖x - y‖ ^ α := by
  intro x y
  by_cases hd : ‖x - y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x - y)) hd hα1
    calc
      _ ≤ L * ‖x - y‖ := hl x y
      _ ≤ L * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hp hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x - f y‖ ≤ 2 * U := (norm_sub_le _ _).trans (by linarith [hu x, hu y])
    calc
      _ ≤ 2 * U := hb
      _ ≤ 2 * U * ‖x - y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_C1_holder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, (∀ x, ‖f x‖ ≤ C) ∧ (∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) := by
  obtain ⟨U, hu⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hl⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hf.fderiv_right (m := 0) (by norm_num)).continuous)
  have hU : 0 ≤ U := (norm_nonneg (f 0)).trans (hu 0)
  have hL : 0 ≤ L := (norm_nonneg (fderiv ℝ f 0)).trans (hl 0)
  have hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
    intro x y
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hl z)
      (mem_univ y) (mem_univ x)
  refine ⟨L + 2 * U + 1, by positivity, ?_, ?_⟩
  · intro x
    exact (hu x).trans (by linarith)
  · intro x y
    exact (holder_of_bounded_lipschitz f hα hα1 hU hL hu hLip x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1107

noncomputable section WrapFile1451
noncomputable section
open Set Metric InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalReflection (e : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalProjection (e x : E) : E := x - inner ℝ e x • e

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalReflection_apply (e x : E) (he : ‖e‖ = 1) :
    normalReflection e x = x - (2 * inner ℝ e x) • e := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, he]
  norm_num [← mul_smul, neg_sub]
  simp [two_smul, two_mul, add_smul]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_normalReflection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalReflection e x) = -inner ℝ e x := by
  rw [normalReflection_apply e x he, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalReflection_eq_self (e x : E) (he : ‖e‖ = 1)
    (hx : inner ℝ e x = 0) : normalReflection e x = x := by
  simp [normalReflection_apply e x he, hx]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_normalProjection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalProjection e x) = 0 := by
  simp [normalProjection, inner_sub_right, inner_smul_right, he]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sub_normalProjection (e x : E) (he : ‖e‖ = 1) :
    ‖x - normalProjection e x‖ = |inner ℝ e x| := by
  simp [normalProjection, norm_smul, he, Real.norm_eq_abs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def oddNormalExtension (e : E) (f : E → ℝ) (x : E) : ℝ :=
  if 0 ≤ inner ℝ e x then f x else -f (normalReflection e x)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_value_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (_ : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : E) (hx : 0 ≤ inner ℝ e x) : |f x| ≤ H * |inner ℝ e x| ^ α := by
  have hz := inner_normalProjection e x he
  simpa only [hzero _ hz, sub_zero, norm_sub_normalProjection e x he] using
    hHolder x hx (normalProjection e x) hz.ge

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oddNormalExtension_abs_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    |oddNormalExtension e f x| ≤ H * |inner ℝ e x| ^ α := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simpa only [oddNormalExtension, ite_eq_left hx] using halfspace_value_le_height e he f hH hzero hHolder x hx
  · have hr : 0 ≤ inner ℝ e (normalReflection e x) := by
      rw [inner_normalReflection e x he]
      linarith
    simpa only [oddNormalExtension, ite_eq_right hx, abs_neg, inner_normalReflection e x he] using
      halfspace_value_le_height e he f hH hzero hHolder (normalReflection e x) hr

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem opposite_heights_le_dist (e : E) (he : ‖e‖ = 1) (x y : E)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    |inner ℝ e x| ≤ ‖x - y‖ ∧ |inner ℝ e y| ≤ ‖x - y‖ := by
  have h := abs_real_inner_le_norm e (x - y)
  rw [he, one_mul, inner_sub_right, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))] at h
  rw [abs_of_nonneg hx, abs_of_nonpos hy]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oddNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |oddNormalExtension e f x - oddNormalExtension e f y| ≤ 2 * H * ‖x - y‖ ^ α := by
  have hcross (a b : E) (ha : 0 ≤ inner ℝ e a) (hb : inner ℝ e b ≤ 0) :
      |oddNormalExtension e f a - oddNormalExtension e f b| ≤ 2 * H * ‖a - b‖ ^ α := by
    obtain ⟨hax, hbx⟩ := opposite_heights_le_dist e he a b ha hb
    have ha' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder a).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hax hα) hH)
    have hb' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hbx hα) hH)
    have ht := abs_sub (oddNormalExtension e f a) (oddNormalExtension e f b)
    linarith
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp only [oddNormalExtension, ite_eq_left hx, ite_eq_left hy]
    exact (hHolder x hx y hy).trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
  · exact hcross x y hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [abs_sub_comm, norm_sub_rev] using hcross y x hy (le_of_lt (lt_of_not_ge hx))
  · have hrx : 0 ≤ inner ℝ e (normalReflection e x) := by rw [inner_normalReflection e x he]; linarith
    have hry : 0 ≤ inner ℝ e (normalReflection e y) := by rw [inner_normalReflection e y he]; linarith
    have hh := hHolder (normalReflection e x) hrx (normalReflection e y) hry
    rw [← map_sub, (normalReflection e).norm_map] at hh
    simp only [oddNormalExtension, ite_eq_right hx, ite_eq_right hy, neg_sub_neg, abs_sub_comm]
    exact hh.trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])

end OAI.Analysis.PDE.Schauder
end
end WrapFile1451

noncomputable section WrapFile1091
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    OAI.Analysis.PDE.Schauder.fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateReindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem coordinateReindex_symm_apply {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : EuclideanSpace ℝ I) :
    coordinateReindex e.symm (coordinateReindex e x) = x := by
  have he : coordinateReindex e.symm = (coordinateReindex e).symm := by
    exact (LinearIsometryEquiv.piLpCongrLeft_symm e).symm
  rw [he, LinearIsometryEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem coordinateReindex_single {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (i : I) (c : ℝ) :
    coordinateReindex e (EuclideanSpace.single i c) = EuclideanSpace.single (e i) c :=
  EuclideanSpace.piLpCongrLeft_single e i c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedNondivergenceOperator {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedNondivergenceOperator_reindex {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (A : EuclideanSpace ℝ J → Matrix J J ℝ)
    (u : EuclideanSpace ℝ J → ℝ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator
      (fun y i j ↦ A (coordinateReindex e y) (e i) (e j))
      (u ∘ coordinateReindex e) x =
      indexedNondivergenceOperator A u (coordinateReindex e x) := by
  let L := (coordinateReindex e).toContinuousLinearEquiv.toContinuousLinearMap
  have hD (i j : I) : fderiv ℝ (fderiv ℝ (u ∘ coordinateReindex e)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
        (EuclideanSpace.single (e i) 1) (EuclideanSpace.single (e j) 1) := by
    simpa only [L, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, coordinateReindex_single] using
      second_fderiv_comp_between u hu L x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  unfold indexedNondivergenceOperator
  simp_rw [hD]
  calc
    _ = ∑ i : I, ∑ j : J, A (coordinateReindex e x) (e i) j *
        fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
          (EuclideanSpace.single (e i) 1) (EuclideanSpace.single j 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j : J ↦ A (coordinateReindex e x) (e i) j *
        fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
          (EuclideanSpace.single (e i) 1) (EuclideanSpace.single j 1))
    _ = _ := e.sum_comp (fun i : J ↦ ∑ j : J, A (coordinateReindex e x) i j *
      fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def flattenFourSlots (n : ℕ) :
    CoordinateSpace n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  coordinateReindex finProdFinEquiv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1091

noncomputable section WrapFile1053
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def levelGlue (ℓ : E → ℝ) (f g : E → F) (x : E) : F :=
  if 0 ≤ ℓ x then f x else g x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (x : E) (f' g' : E →L[ℝ] F) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hval : ∀ y, ℓ y = 0 → f y = g y) (hder : ℓ x = 0 → f' = g') :
    HasFDerivAt (levelGlue ℓ f g) (if 0 ≤ ℓ x then f' else g') x := by
  rcases lt_trichotomy 0 (ℓ x) with hx | hx | hx
  · rw [ite_eq_left hx.le]
    apply hf.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ => (0 : ℝ)) hℓ).mem_nhds
      (show x ∈ {y | 0 < ℓ y} from hx)] with y hy
    exact ite_eq_left (le_of_lt hy)
  · have hx0 : ℓ x = 0 := hx.symm
    rw [ite_eq_left (by linarith)]
    have hp : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | 0 ≤ ℓ y} x := by
      apply hf.hasFDerivWithinAt.congr'
      · intro y hy
        exact ite_eq_left hy
      · exact hx0.ge
    have hm : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | ℓ y ≤ 0} x := by
      rw [hder hx0]
      apply hg.hasFDerivWithinAt.congr'
      · intro y hy
        by_cases hh : 0 ≤ ℓ y
        · exact (ite_eq_left hh).trans (hval y (le_antisymm hy hh))
        · exact ite_eq_right hh
      · exact hx0.le
    have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = Set.univ := by
      ext y
      simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_total 0 (ℓ y)
    simpa only [hu, hasFDerivWithinAt_univ] using hp.union hm
  · rw [ite_eq_right (not_le.mpr hx)]
    apply hg.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hℓ (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
      (show x ∈ {y | ℓ y < 0} from hx)] with y hy
    exact ite_eq_right (not_le.mpr hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_one_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) :
    ContDiff ℝ 1 (levelGlue ℓ f g) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g), ?_, ?_⟩
  · exact (hf.continuous_fderiv one_ne_zero).if_le (hg.continuous_fderiv one_ne_zero)
      continuous_const hℓ (fun x hx => hder x hx.symm)
  · intro x
    exact hasFDerivAt_levelGlue ℓ hℓ f g x _ _
      (hf.differentiable one_ne_zero x).hasFDerivAt
      (hg.differentiable one_ne_zero x).hasFDerivAt hval (hder x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) (x : E) :
    fderiv ℝ (levelGlue ℓ f g) x = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) x :=
  (hasFDerivAt_levelGlue ℓ hℓ f g x _ _ (hf x).hasFDerivAt (hg x).hasFDerivAt
    hval (hder x)).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_two_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y) :
    ContDiff ℝ 2 (levelGlue ℓ f g) := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (levelGlue ℓ f g)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨(contDiff_one_levelGlue ℓ hℓ f g (hf.of_le (by norm_num))
    (hg.of_le (by norm_num)) hval hder).differentiable one_ne_zero, ?_, ?_⟩
  · intro h
    norm_num at h
  · have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
      funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) hval hder)
    rw [he]
    exact contDiff_one_levelGlue ℓ hℓ _ _ (hf.fderiv_right (by norm_num))
      (hg.fderiv_right (by norm_num)) hder hsec

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y)
    (x : E) : fderiv ℝ (fderiv ℝ (levelGlue ℓ f g)) x =
      levelGlue ℓ (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) x := by
  have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
    funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) hval hder)
  rw [he]
  exact fderiv_levelGlue ℓ hℓ _ _ ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) hder hsec x

end OAI.Analysis.PDE.Schauder
end
end WrapFile1053

noncomputable section WrapFile1481
noncomputable section
open InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalProjectionMap (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalProjectionMap_apply (e x : E) :
    normalProjectionMap e x = normalProjection e x := rfl

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalProjection_eq_half (e : E) (he : ‖e‖ = 1) (x : E) :
    normalProjection e x = (1 / 2 : ℝ) • (x + normalReflection e x) := by
  rw [normalReflection_apply e x he]
  dsimp only [normalProjection]
  module

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_normalProjection_le (e : E) (he : ‖e‖ = 1) (x : E) :
    ‖normalProjection e x‖ ≤ ‖x‖ := by
  rw [normalProjection_eq_half e he, norm_smul, Real.norm_eq_abs]
  have hn : ‖normalReflection e x‖ = ‖x‖ := (normalReflection e).norm_map x
  have ht := norm_add_le x (normalReflection e x)
  rw [hn] at ht
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_normalProjectionMap_le (e : E) (he : ‖e‖ = 1) :
    ‖normalProjectionMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [one_mul, normalProjectionMap_apply] using norm_normalProjection_le e he x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalRegularizationMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (normalProjectionMap e)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalRegularizationMap_apply (e x : E) :
    normalRegularizationMap e x = (inner ℝ e x, normalProjection e x) := rfl

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_normalRegularizationMap_le (e : E) (he : ‖e‖ = 1) :
    ‖normalRegularizationMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [normalRegularizationMap_apply, Prod.norm_def, max_le_iff, one_mul]
  constructor
  · simpa only [Real.norm_eq_abs, he, one_mul] using abs_real_inner_le_norm e x
  · exact norm_normalProjection_le e he x

end OAI.Analysis.PDE.Schauder
end
end WrapFile1481

noncomputable section WrapFile1494
noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def regularizedBoundaryLift {m : ℕ} (e : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (inner ℝ e x) ^ 2 / 2 * regularizedTrace h (inner ℝ e x) (normalProjection e x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem regularizedBoundaryLift_zero {m : ℕ}
    (e : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    regularizedBoundaryLift e h x = 0 := by
  simp [regularizedBoundaryLift, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedBoundaryLift_quadratic {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0)
    (y : EuclideanSpace ℝ (Fin m)) :
    |regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y| ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
  have hi : |inner ℝ e y| ≤ ‖y - x‖ := by
    simpa only [inner_sub_right, hx, sub_zero, he, one_mul] using
      abs_real_inner_le_norm e (y - x)
  have hi2 : (inner ℝ e y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hi hi (abs_nonneg (inner ℝ e y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (inner ℝ e y)]
  change |(inner ℝ e y) ^ 2 / 2 * regularizedTrace _ _ _| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  calc
    _ ≤ ((inner ℝ e y) ^ 2 / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_left (norm_regularizedTrace_le h _ _)
        (div_nonneg (sq_nonneg _) (by norm_num))
    _ ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi2 (norm_nonneg h)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_regularizedBoundaryLift_boundary {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    HasFDerivAt (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := ‖h‖ / 2) (by norm_num)
  filter_upwards with y
  simpa only [regularizedBoundaryLift_zero e _ hx, sub_zero, zero_apply,
    Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
    regularizedBoundaryLift_quadratic e he h hx y

end OAI.Analysis.PDE.Schauder
end
end WrapFile1494

noncomputable section WrapFile1466
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_oddNormalExtension (e : E) (u : E → ℝ)
    (hu : HasCompactSupport u) : HasCompactSupport (oddNormalExtension e u) := by
  have hr : HasCompactSupport (u ∘ normalReflection e) := hu.comp_homeomorph (normalReflection e).toHomeomorph
  apply HasCompactSupport.intro' (hu.union hr) ((isClosed_tsupport u).union (isClosed_tsupport (u ∘ normalReflection e)))
  intro x hx
  have hx₁ : x ∉ tsupport u := fun h => hx (Or.inl h)
  have hx₂ : x ∉ tsupport (u ∘ normalReflection e) := fun h => hx (Or.inr h)
  have hu₁ := image_eq_zero_of_notMem_tsupport hx₁
  have hu₂ := image_eq_zero_of_notMem_tsupport hx₂
  simp only [Function.comp_apply] at hu₂
  simp [oddNormalExtension, hu₁, hu₂]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1466

noncomputable section WrapFile1452
noncomputable section
open Set InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalFold (e x : E) : E := if 0 ≤ inner ℝ e x then x else normalReflection e x

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalFold_nonneg (e x : E) (he : ‖e‖ = 1) : 0 ≤ inner ℝ e (normalFold e x) := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [normalFold, hx]
  · simp only [normalFold, ite_eq_right hx, inner_normalReflection e x he]
    linarith

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_normalFold (e x : E) : ‖normalFold e x‖ = ‖x‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> simp [normalFold, hx]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sub_normalReflection_le (e x y : E) (he : ‖e‖ = 1)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    ‖x - normalReflection e y‖ ≤ ‖x - y‖ := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have heq : ‖x - normalReflection e y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * inner ℝ e x * inner ℝ e y := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, normalReflection_apply e y he]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee,
      real_inner_comm x e, real_inner_comm y e]
    ring
  have hp := mul_nonpos_of_nonneg_of_nonpos hx hy
  nlinarith [norm_nonneg (x - normalReflection e y), norm_nonneg (x - y)]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalFold_norm_sub_le (e x y : E) (he : ‖e‖ = 1) :
    ‖normalFold e x - normalFold e y‖ ≤ ‖x - y‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp [normalFold, hx, hy]
  · simpa only [normalFold, ite_eq_left hx, ite_eq_right hy] using
      norm_sub_normalReflection_le e x y he hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [normalFold, ite_eq_right hx, ite_eq_left hy, norm_sub_rev] using
      norm_sub_normalReflection_le e y x he hy (le_of_lt (lt_of_not_ge hx))
  · simp only [normalFold, ite_eq_right hx, ite_eq_right hy, ← map_sub, (normalReflection e).norm_map, le_refl]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalFold_lipschitz (e : E) (he : ‖e‖ = 1) : LipschitzWith 1 (normalFold e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using normalFold_norm_sub_le e x y he

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem evenNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |f (normalFold e x) - f (normalFold e y)| ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1452

noncomputable section WrapFile1469
noncomputable section
open Set Metric InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem evenNormalExtension_norm_le (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    ‖f (normalFold e x)‖ ≤ H * (2 * R + 1) ^ α := by
  by_cases hx : R < ‖x‖
  · rw [hs _ (by simpa only [norm_normalFold] using hx), norm_zero]
    positivity
  have hxR : ‖normalFold e x‖ ≤ R := by simpa only [norm_normalFold] using le_of_not_gt hx
  let z := (R + 1) • e
  have hnz : ‖z‖ = R + 1 := by
    simp only [z, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
  have hz : 0 ≤ inner ℝ e z := by
    simp only [z, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith
  have hzero : f z = 0 := hs z (by rw [hnz]; linarith)
  have hd : ‖normalFold e x - z‖ ≤ 2 * R + 1 :=
    (norm_sub_le _ _).trans (by rw [hnz]; linarith)
  have h := hh _ (normalFold_nonneg e x he) z hz
  rw [hzero, sub_zero, ← Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hα) hH)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    (hf : Continuous f) {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = f x) ∧
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = 0) ∧
      ‖F‖ ≤ (1 + (2 * R + 1) ^ α) * H := by
  let U := H * (2 * R + 1) ^ α
  have hU : 0 ≤ U := mul_nonneg hH (Real.rpow_nonneg (by linarith) _)
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ U :=
    evenNormalExtension_norm_le e he f hR hα hH hs hh
  let V : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) U hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs,
      dist_eq_norm] using evenNormalExtension_holder e he f hα hH hh x y
  let F := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, ite_eq_left hx]
  · intro x hx
    change f (normalFold e x) = 0
    exact hs _ (by simpa only [norm_normalFold] using hx)
  · have hnV : ‖V‖ ≤ U :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hU hsup
    calc
      ‖F‖ ≤ max ‖V‖ H := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV
      _ ≤ max U H := max_le_max hnV le_rfl
      _ ≤ U + H := max_le (le_add_of_nonneg_right hH) (le_add_of_nonneg_left hU)
      _ = (1 + (2 * R + 1) ^ α) * H := by dsimp [U]; ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1469

noncomputable section WrapFile1453
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalFold_holder (e : E) (he : ‖e‖ = 1) (f : E → F)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) (x y : E) :
    ‖f (normalFold e x) - f (normalFold e y)‖ ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_bounded_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → F)
    (hf : Continuous f) {α H M : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ inner ℝ e x → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧
      ‖A‖ ≤ max M H := by
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ M := fun x => hbound _ (normalFold_nonneg e x he)
  let V : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) M hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, dist_eq_norm]
      using normalFold_holder e he f hα hH hh x y
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, ite_eq_left hx]
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV).trans
      (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM hsup) le_rfl)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1453

noncomputable section WrapFile1080
noncomputable section
open InnerProductSpace Matrix
open scoped RealInnerProductSpace

namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearEllipticMatrix_eq_inner_adjoint {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    linearEllipticMatrix L i j =
      ⟪L.adjoint (EuclideanSpace.single i 1), L.adjoint (EuclideanSpace.single j 1)⟫ := by
  have he (i k : Fin m) : L.adjoint (EuclideanSpace.single i 1) k =
      L (EuclideanSpace.single k 1) i := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      L.adjoint_inner_left (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
  simp [linearEllipticMatrix, PiLp.inner_apply, he, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearEllipticMatrix_comp_isometry {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    linearEllipticMatrix (L.comp (Q : _ →L[ℝ] _)) = linearEllipticMatrix L := by
  ext i j
  rw [linearEllipticMatrix_eq_inner_adjoint, linearEllipticMatrix_eq_inner_adjoint,
    ContinuousLinearMap.adjoint_comp, Q.adjoint_eq_symm]
  exact Q.symm.inner_map_map _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_normal_row_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E ≃L[ℝ] E) (e : E) (he : ‖e‖ = 1) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (c : ℝ), 0 < c ∧
      (∀ x, ⟪e, L (Q x)⟫ = c * ⟪e, x⟫) := by
  let w := L.toContinuousLinearMap.adjoint e
  have hw : w ≠ 0 := by
    intro hzero
    have h := L.toContinuousLinearMap.adjoint_inner_left (L.symm e) e
    change ⟪w, L.symm e⟫ = ⟪e, L (L.symm e)⟫ at h
    simp [hzero, he] at h
  have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, hc.ne']
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  have hscale : w = ‖w‖ • Q e := by
    rw [hQ]
    simp [v, smul_smul, hc.ne']
  refine ⟨Q, ‖w‖, hc, ?_⟩
  intro x
  calc
    ⟪e, L (Q x)⟫ = ⟪w, Q x⟫ :=
      (L.toContinuousLinearMap.adjoint_inner_left (Q x) e).symm
    _ = ‖w‖ * ⟪Q e, Q x⟫ := by
      conv_lhs => rw [hscale, real_inner_smul_left]
    _ = ‖w‖ * ⟪e, x⟫ := by rw [Q.inner_map_map]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (c : ℝ),
      0 < c ∧ linearEllipticMatrix L.toContinuousLinearMap = A ∧
      (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L₀, hL₀, hnorm, hinv⟩ :=
    exists_elliptic_normalization_bounded A hA hell hΛ hlower hupper
  obtain ⟨Q, c, hc, hQ⟩ := exists_normal_row_isometry L₀
    (EuclideanSpace.single k 1) (by simp)
  let L := Q.toContinuousLinearEquiv.trans L₀
  have hL : L.toContinuousLinearMap = L₀.toContinuousLinearMap.comp (Q : _ →L[ℝ] _) := rfl
  refine ⟨L, c, hc, ?_, ?_, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_comp_isometry, hL₀]
  · intro x
    simpa [L, EuclideanSpace.inner_single_left] using hQ x
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    change ‖L₀ (Q x)‖ ≤ _
    calc
      _ ≤ ‖L₀.toContinuousLinearMap‖ * ‖Q x‖ := L₀.toContinuousLinearMap.le_opNorm _
      _ ≤ Real.sqrt Λ * ‖x‖ := by rw [Q.norm_map]; gcongr
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    change ‖Q.symm (L₀.symm x)‖ ≤ _
    rw [Q.symm.norm_map]
    exact (L₀.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg x))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1080
