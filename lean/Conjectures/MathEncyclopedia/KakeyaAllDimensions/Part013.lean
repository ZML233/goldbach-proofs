import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part001
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part002
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part003
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part004
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part005
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part006
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part007

noncomputable section WrapFile0928
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nearSingularPart {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) (r : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, radialCutoff r y * compensatedNewtonianEntry f x v w y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_nearSingularPart {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Measurable f) (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    Integrable (fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y) := by
  have hloc := locallyIntegrable_compensatedNewtonianEntry f x v w (by simpa using hm) hf hH hα hh volume
  simpa only [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport
    (contDiff_radialCutoff r).continuous (hasCompactSupport_radialCutoff hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nearSingularPart_bound {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    |nearSingularPart f v w r x| ≤ H * newtonianSizeConstant m *
      rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 * r) ^ α * ‖v‖ * ‖w‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have he : nearSingularPart f v w r x =
      ∫ y in ball 0 (3 * r), radialCutoff r y * compensatedNewtonianEntry f x v w y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := by
      have : 3 * r ≤ ‖y‖ := le_of_not_gt (by simpa using hy)
      linarith
    rw [radialCutoff_zero hr hn, zero_mul]
  rw [he, ← Real.norm_eq_abs]
  have hi := (integrableOn_riesz_majorant (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (by simpa using hm) hα (3 * r)).const_mul
    (H * newtonianSizeConstant m * ‖v‖ * ‖w‖)
  have hz : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)), y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  have hb : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)),
      ‖radialCutoff r y * compensatedNewtonianEntry f x v w y‖ ≤
      (H * newtonianSizeConstant m * ‖v‖ * ‖w‖) * ‖y‖ ^ (α - (m : ℝ)) := by
    filter_upwards [hz] with y hy
    calc
      _ = radialCutoff r y * ‖compensatedNewtonianEntry f x v w y‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg r y)]
      _ ≤ 1 * ‖compensatedNewtonianEntry f x v w y‖ :=
        mul_le_mul_of_nonneg_right (radialCutoff_le_one r y) (norm_nonneg _)
      _ ≤ _ := by simpa using compensatedNewtonianEntry_bound f x v w hH hh hy
  have h := norm_integral_le_of_norm_le hi (by simpa only [finrank_euclideanSpace_fin] using hb)
  rw [integral_const_mul, integral_riesz_majorant_ball volume α (by positivity : 0 < 3 * r)] at h
  simpa only [finrank_euclideanSpace_fin, mul_assoc, mul_comm, mul_left_comm] using h

end OAI.Analysis.PDE.Schauder
end
end WrapFile0928

noncomputable section WrapFile0313
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianLinearMap (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := hessianMap e
  map_add' := hessianMap_add e
  map_smul' c A := hessianMap_smul e A c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianSymbolComponent (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (p : m × s) (b : m) : Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Q where
  toFun H := star (e p.2) * D (hessianMap e H) p.1 b
  map_add' H K := by simp [hessianMap_add, map_add, mul_add]
  map_smul' c H := by simp [hessianMap_smul, map_smul]

omit [DecidableEq m] [DecidableEq s] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianSymbol_rankOne (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (ξ : m × s → ℝ) (b : m) :
    (∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r)) =
      (star (gradientMap e ξ) ᵥ* D (outer (gradientMap e ξ))) b := by
  simp only [hessianSymbolComponent, LinearMap.coe_mk, AddHom.coe_mk,
    hessianMap_rankOne, Fintype.sum_prod_type, Matrix.vecMul, dotProduct,
    Pi.star_apply, gradientMap, star_sum, Quaternion.star_smul, Finset.sum_mul,
    smul_mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_cofactor_symbol_zero (e : s → Q)
    (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (hD : ∀ g : m → Q, star g ᵥ* D (outer g) = 0)
    (T : (m × s) → (m × s) → (m × s) → ℝ)
    (h12 : ∀ p q r, T p q r = T q p r)
    (h23 : ∀ p q r, T p q r = T p r q) (b : m) :
    strongDivergence e (fun p => D (hessianMap e (T p))) b = 0 := by
  have hL (ξ : m × s → ℝ) :
      ∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r) = 0 := by
    rw [hessianSymbol_rankOne, hD]
    rfl
  have h := symmetric_third_tensor_cancellation
    (fun p => hessianSymbolComponent e D p b) hL T h12 h23
  simpa only [strongDivergence, Fintype.sum_prod_type, hessianSymbolComponent,
    LinearMap.coe_mk, AddHom.coe_mk] using h

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0313

noncomputable section WrapFile0375
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev Q := Quaternion ℝ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionPairing {ι : Type*} [Fintype ι] (x y : ι → Q) : Q :=
  ∑ i, star (x i) * y i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def rigidMotionMatrix {ι : Type*} [Fintype ι] (ν v : ι → Q) : Matrix ι ι Q :=
  fun a b ↦ v a * star (ν b) - ν a * star (v b) -
    ν a * quaternionPairing ν v * star (ν b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem star_quaternionPairing {ι : Type*} [Fintype ι] (x y : ι → Q) :
    star (quaternionPairing x y) = quaternionPairing y x := by
  simp [quaternionPairing, star_sum, star_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem star_of_re_eq_zero (q : Q) (h : q.re = 0) : star q = -q := by
  ext <;> simp [h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rigidMotionMatrix_skew {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (htangent : (quaternionPairing ν v).re = 0) :
    (rigidMotionMatrix ν v)ᴴ = -rigidMotionMatrix ν v := by
  have ha := star_of_re_eq_zero (quaternionPairing ν v) htangent
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, rigidMotionMatrix, Matrix.neg_apply,
    star_sub, star_mul, star_star, ha]
  noncomm_ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rigidMotionMatrix_normal {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (hunit : quaternionPairing ν ν = 1)
    (htangent : (quaternionPairing ν v).re = 0) :
    rigidMotionMatrix ν v *ᵥ ν = v := by
  have ha := star_of_re_eq_zero (quaternionPairing ν v) htangent
  have hswap : quaternionPairing v ν = -quaternionPairing ν v := by
    rw [← star_quaternionPairing, ha]
  funext a
  simp only [Matrix.mulVec, dotProduct, rigidMotionMatrix, sub_mul,
    Finset.sum_sub_distrib, mul_assoc]
  simp only [← Finset.mul_sum]
  change v a * quaternionPairing ν ν -
    ν a * quaternionPairing v ν -
    ν a * (quaternionPairing ν v * quaternionPairing ν ν) = v a
  rw [hunit, hswap]
  noncomm_ring

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0375

noncomputable section WrapFile0343
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix Matrix.Norms.Elementwise

section Algebra
variable {m s : Type*} [Fintype m] [Fintype s]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_add (e : s → Q) (dA dB : m × s → Matrix m m Q) (b : m) :
    strongDivergence e (fun p => dA p + dB p) b =
      strongDivergence e dA b + strongDivergence e dB b := by
  simp [strongDivergence, mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_smul (e : s → Q) (dA : m × s → Matrix m m Q)
    (c : ℝ) (b : m) :
    strongDivergence e (fun p => c • dA p) b = c • strongDivergence e dA b := by
  simp [strongDivergence, Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_weighted (e : s → Q) (A : Matrix m m Q)
    (dA : m × s → Matrix m m Q) (g : ℝ) (dg : m × s → ℝ) (b : m) :
    strongDivergence e (fun p => dg p • A + g • dA p) b =
      (star (gradientMap e dg) ᵥ* A) b + g • strongDivergence e dA b := by
  rw [strongDivergence_add, strongDivergence_smul]
  congr 1
  simp [strongDivergence, Matrix.vecMul, dotProduct, gradientMap, Finset.sum_mul]

end Algebra

section Differential
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fderiv_real_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → ℝ} {A : E → F} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y => g y • A y) x v =
      fderiv ℝ g x v • A x + g x • fderiv ℝ A x v := by
  have hF := (hg.hasFDerivAt.smul hA.hasFDerivAt).fderiv
  simpa only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_comm] using! congrArg (fun L => L v) hF

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_current_smul {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y => g y • A y) x v =
      fderiv ℝ g x v • A x + g x • fderiv ℝ A x v := by
  exact fderiv_real_smul hg hA v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_current_smul (e : s → Q) (d : m × s → E)
    {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (b : m) :
    strongDivergence e (fun p => fderiv ℝ (fun y => g y • A y) x (d p)) b =
      (star (gradientMap e (fun p => fderiv ℝ g x (d p))) ᵥ* A x) b +
        g x • strongDivergence e (fun p => fderiv ℝ A x (d p)) b := by
  simp only [fderiv_current_smul hg hA]
  exact strongDivergence_weighted e (A x) _ (g x) _ b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_current_smul_zero (e : s → Q) (d : m × s → E)
    {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x)
    (hG : star (gradientMap e (fun p => fderiv ℝ g x (d p))) ᵥ* A x = 0)
    (hdiv : ∀ b, strongDivergence e (fun p => fderiv ℝ A x (d p)) b = 0) (b : m) :
    strongDivergence e (fun p => fderiv ℝ (fun y => g y • A y) x (d p)) b = 0 := by
  rw [strongDivergence_current_smul e d hg hA, hG, hdiv]
  simp

end Differential
end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0343

noncomputable section WrapFile0634
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rankOne_signed_pair (u v : E) (a b : ℝ) :
    ((a + b) / 2) • rankOne ℝ (u + v) (u + v) +
      ((a - b) / 2) • rankOne ℝ (u - v) (u - v) =
    a • rankOne ℝ u u + a • rankOne ℝ v v +
      b • rankOne ℝ u v + b • rankOne ℝ v u := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rankOne_signed_pair_sum (u v : E) :
    rankOne ℝ (u + v) (u + v) + rankOne ℝ (u - v) (u - v) =
      (2 : ℝ) • rankOne ℝ u u + (2 : ℝ) • rankOne ℝ v v := by
  simpa only [add_zero, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, zero_smul, add_zero] using rankOne_signed_pair u v 2 0

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operator_rankOne_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operator_rankOne_double_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (operator_rankOne_basis b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem signed_basis_frame_sum {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) :
    (∑ i, rankOne ℝ (b i) (b i)) +
      ∑ i, ∑ j, (rankOne ℝ (b i + b j) (b i + b j) +
        rankOne ℝ (b i - b j) (b i - b j)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp_rw [rankOne_signed_pair_sum, Finset.sum_add_distrib]
  have hleft : (∑ i : I, ∑ _j : I, (2 : ℝ) • rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ i, rankOne ℝ (b i) (b i)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  have hright : (∑ _i : I, ∑ j : I, (2 : ℝ) • rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ j, rankOne ℝ (b j) (b j)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  rw [hleft, hright, b.sum_rankOne_eq_id]
  module

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0634

noncomputable section WrapFile0635
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_frame_positive_completion
    {B J V : Type*} [Fintype B] [Nonempty B] [Fintype J]
    [AddCommGroup V] [Module ℝ V]
    (v : B → J → V) (P : V) (hframe : ∀ b, ∑ j, v b j = P)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ δ > 0, ∀ b₀ : B, ∀ a : J → ℝ,
      (∀ j, m ≤ a j ∧ a j ≤ M) →
      ∃ c : B → J → ℝ,
        (∀ b j, δ ≤ c b j ∧ c b j ≤ M) ∧
        (∑ b, ∑ j, c b j • v b j) = ∑ j, a j • v b₀ j := by
  classical
  let N : ℝ := Fintype.card B
  have hN : 1 ≤ N := by
    have hn : 1 ≤ Fintype.card B := Fintype.card_pos
    dsimp [N]
    exact_mod_cast hn
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let δ := m / (2 * N)
  have hδ : 0 < δ := div_pos hm (by positivity)
  have hδeq : δ * (2 * N) = m := div_mul_cancel₀ _ (by positivity)
  have hδN : δ ≤ δ * N := by nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro b₀ a ha
  let c : B → J → ℝ := fun b j ↦ δ + if b = b₀ then a j - δ * N else 0
  refine ⟨c, ?_, ?_⟩
  · intro b j
    by_cases hb : b = b₀
    · simp only [c, hb, ite_true]
      constructor <;> nlinarith [(ha j).1, (ha j).2]
    · simp only [c, hb, ite_false, add_zero]
      exact ⟨le_rfl, by nlinarith⟩
  · have hs (b : B) : (∑ j, c b j • v b j) =
        δ • P + if b = b₀ then (∑ j, a j • v b₀ j) - (δ * N) • P else 0 := by
      by_cases hb : b = b₀
      · subst b
        simp only [c, ite_true, add_smul, sub_smul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.smul_sum, hframe]
      · simp only [c, hb, ite_false, add_zero, ← Finset.smul_sum, hframe]
    simp_rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Nat.cast_smul_eq_nsmul ℝ]
    change N • (δ • P) + ((∑ j, a j • v b₀ j) - (δ * N) • P) = _
    module

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0635

noncomputable section WrapFile0636
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_deficit_comparison {I : Type*} [Fintype I]
    (a M x y : I → ℝ) {δ C e : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, δ ≤ a i ∧ a i ≤ C)
    (hx : ∀ i, x i ≤ M i) (hy : ∀ i, y i ≤ M i)
    (hrel : -e ≤ ∑ i, a i * (x i - y i)) (k : I) :
    δ * (M k - x k) ≤ C * (∑ i, (M i - y i)) + e := by
  classical
  have ha0 (i) : 0 ≤ a i := hδ.trans (ha i).1
  have hfirst : δ * (M k - x k) ≤ ∑ i, a i * (M i - x i) := by
    calc
      _ ≤ a k * (M k - x k) :=
        mul_le_mul_of_nonneg_right (ha k).1 (sub_nonneg.mpr (hx k))
      _ ≤ ∑ i, a i * (M i - x i) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha0 i) (sub_nonneg.mpr (hx i)))
          (Finset.mem_univ k)
  have hsecond : (∑ i, a i * (M i - y i)) ≤ C * (∑ i, (M i - y i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr (hy i))
  have hid : (∑ i, a i * (M i - x i)) + (∑ i, a i * (x i - y i)) =
      ∑ i, a i * (M i - y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0636

noncomputable section WrapFile0997
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def traceRight (H : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ E (T.comp H).toLinearMap
  map_add' T U := by
    change LinearMap.trace ℝ E
      (T.toLinearMap.comp H.toLinearMap + U.toLinearMap.comp H.toLinearMap) = _
    exact map_add _ _ _
  map_smul' c T := by
    change LinearMap.trace ℝ E (c • T.toLinearMap.comp H.toLinearMap) = _
    exact map_smul _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceRight_rankOne (H : E →L[ℝ] E) (u v : E) :
    traceRight H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def symmetricTraceDual {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  ∑ j, ∑ i, (L (rankOne ℝ (b i) (b j)) / 2) •
    (rankOne ℝ (b j) (b i) + rankOne ℝ (b i) (b j))

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetricTraceDual_isSymmetric {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (symmetricTraceDual b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (symmetricTraceDual b L x) y =
    inner ℝ x (symmetricTraceDual b L y)
  simp only [symmetricTraceDual, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetricTraceDual_represents {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    traceRight H (symmetricTraceDual b L) = L H := by
  conv_rhs => rw [operator_rankOne_double_basis b H]
  simp only [symmetricTraceDual, map_sum, map_smul, map_add,
    traceRight_rankOne, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetricTraceDual_symbol {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) :
    inner ℝ v (symmetricTraceDual b L v) = L (rankOne ℝ v v) := by
  have hr : (rankOne ℝ v v).toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm x v]
    ring
  have h := symmetricTraceDual_represents b L (rankOne ℝ v v) hr
  have hc : traceRight (rankOne ℝ v v) (symmetricTraceDual b L) =
      traceRight (symmetricTraceDual b L) (rankOne ℝ v v) := by
    change LinearMap.trace ℝ E
      ((symmetricTraceDual b L).toLinearMap * (rankOne ℝ v v).toLinearMap) =
      LinearMap.trace ℝ E
        ((rankOne ℝ v v).toLinearMap * (symmetricTraceDual b L).toLinearMap)
    rw [LinearMap.trace_mul_comm]
  rw [hc, traceRight_rankOne] at h
  exact h

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0997

noncomputable section WrapFile1000
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rankOne_quarter_pair (u v : E) (eps a : ℝ) :
    ((eps + a) / 4) • rankOne ℝ (u + v) (u + v) +
      ((eps - a) / 4) • rankOne ℝ (u - v) (u - v) =
    (eps / 2) • rankOne ℝ u u + (eps / 2) • rankOne ℝ v v +
      (1 / 2 : ℝ) • (a • rankOne ℝ u v) + (1 / 2 : ℝ) • (a • rankOne ℝ v u) := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetric_rankOne_sum_transpose {I : Type*} [Fintype I]
    (b : I → E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) :
    (∑ j, ∑ i, a i j • rankOne ℝ (b j) (b i)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ha j i]

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem signed_pair_sum_eq {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i)
    (eps : ℝ) :
    (∑ j, ∑ i, (((eps + a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
      ((eps - a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      (eps * Fintype.card I) • ContinuousLinearMap.id ℝ E +
        ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hdiag1 : (∑ _j : I, ∑ i : I, rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      b.sum_rankOne_eq_id]
  have hdiag2 : (∑ j : I, ∑ _i : I, rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, b.sum_rankOne_eq_id]
  simp_rw [rankOne_quarter_pair, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hdiag1, hdiag2, symmetric_rankOne_sum_transpose b a ha]
  module

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1000

noncomputable section WrapFile1001
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def offDiagonal (a : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else a i j

omit [Fintype I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem offDiagonal_symmetric {a : I → I → ℝ} (ha : ∀ i j, a i j = a j i) :
    ∀ i j, offDiagonal a i j = offDiagonal a j i := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [offDiagonal, h, Ne.symm h, ite_false, ha i j]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem diagonal_offDiagonal_sum (b : I → E) (a : I → I → ℝ) :
    (∑ j, a j j • rankOne ℝ (b j) (b j)) +
      ∑ j, ∑ i, offDiagonal a i j • rankOne ℝ (b i) (b j) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hsplit (i j : I) : a i j • rankOne ℝ (b i) (b j) =
      (if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
        offDiagonal a i j • rankOne ℝ (b i) (b j) := by
    by_cases h : i = j
    · subst j; simp [offDiagonal]
    · simp [offDiagonal, h]
  symm
  calc
    (∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j)) =
        ∑ j, ∑ i, ((if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
          offDiagonal a i j • rankOne ℝ (b i) (b j)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact hsplit i j
    _ = _ := by simp [Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem signed_frame_decomposition (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ j, (a j j - eps * Fintype.card I) • rankOne ℝ (b j) (b j)) +
      (∑ j, ∑ i,
        (((eps + offDiagonal a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
        ((eps - offDiagonal a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [signed_pair_sum_eq b (offDiagonal a) (offDiagonal_symmetric ha) eps]
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, b.sum_rankOne_eq_id,
    ← diagonal_offDiagonal_sum b a]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frame_coefficients_lower {a : I → I → ℝ} {lam eps : ℝ}
    (hdiag : ∀ i, lam ≤ a i i) (hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    (∀ i, lam / 2 ≤ a i i - eps * Fintype.card I) ∧
      (∀ i j, eps / 8 ≤ (eps + offDiagonal a i j) / 4 ∧
        eps / 8 ≤ (eps - offDiagonal a i j) / 4) := by
  constructor
  · intro i; linarith [hdiag i]
  · intro i j
    have h := abs_le.mp (hsmall i j)
    constructor <;> linarith [h.1, h.2]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1001

noncomputable section WrapFile1002
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : Set (E →L[ℝ] E) :=
  {A | ∀ i j, i ≠ j → |inner ℝ (b i) (A (b j))| < eps}

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : IsOpen (frameNeighborhood b eps) := by
  have heq : frameNeighborhood b eps =
      ⋂ i, ⋂ j, {A : E →L[ℝ] E | i ≠ j → |inner ℝ (b i) (A (b j))| < eps} := by
    ext A
    simp [frameNeighborhood]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have hc : Continuous (fun A : E →L[ℝ] E ↦ inner ℝ (b i) (A (b j))) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    simpa only [ne_eq, hij, not_false_eq_true, true_implies] using
      isOpen_lt hc.abs (continuous_const : Continuous (fun _ : E →L[ℝ] E ↦ eps))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_frameNeighborhood (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, A ∈ frameNeighborhood b eps := by
  let b := hA.eigenvectorBasis rfl
  refine ⟨b, ?_⟩
  intro i j hij
  change |inner ℝ (b i) (A.toLinearMap (b j))| < eps
  have he : A.toLinearMap (b j) = (hA.eigenvalues rfl j : ℝ) • b j :=
    hA.apply_eigenvectorBasis rfl j
  rw [he, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, abs_zero]
  exact heps

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_basis_cover {K : Set (E →L[ℝ] E)} (hK : IsCompact K)
    (hself : ∀ A ∈ K, A.toLinearMap.IsSymmetric) {eps : ℝ} (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A ∈ K, ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  classical
  obtain ⟨bs, hbs⟩ := hK.elim_finite_subcover (fun b ↦ frameNeighborhood b eps)
    (fun b ↦ isOpen_frameNeighborhood b eps) (by
      intro A hAK
      obtain ⟨b, hb⟩ := exists_frameNeighborhood A (hself A hAK) heps
      exact mem_iUnion.mpr ⟨b, hb⟩)
  refine ⟨bs, ?_⟩
  intro A hAK
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hbs hAK)
  obtain ⟨hb, hAb⟩ := mem_iUnion.mp hb
  exact ⟨b, hb, hAb⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1002

noncomputable section WrapFile1548
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SignedFrameIndex (I : Type*) := I ⊕ ((I × I) ⊕ (I × I))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def signedFrame (b : OrthonormalBasis I ℝ E) : SignedFrameIndex I → E
  | .inl i => b i
  | .inr (.inl p) => b p.2 + b p.1
  | .inr (.inr p) => b p.2 - b p.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def signedCoefficient (a : I → I → ℝ) (eps : ℝ) : SignedFrameIndex I → ℝ
  | .inl i => a i i - eps * Fintype.card I
  | .inr (.inl p) => (eps + offDiagonal a p.2 p.1) / 4
  | .inr (.inr p) => (eps - offDiagonal a p.2 p.1) / 4

omit [DecidableEq I] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem signedFrame_sum (b : OrthonormalBasis I ℝ E) :
    (∑ q, rankOne ℝ (signedFrame b q) (signedFrame b q)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame]
  rw [← signed_basis_frame_sum b]
  simp only [Finset.sum_add_distrib]
  congr 1
  congr 1 <;> exact Finset.sum_comm

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem signedFrame_representation (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ q, signedCoefficient a eps q • rankOne ℝ (signedFrame b q) (signedFrame b q)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame,
    signedCoefficient, Finset.sum_add_distrib] using signed_frame_decomposition b a ha eps

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem signedCoefficient_bounds {a : I → I → ℝ} {lam L eps : ℝ}
    (hL : 0 ≤ L) (heps : 0 ≤ eps)
    (hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L)
    (hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    ∀ q, min (lam / 2) (eps / 8) ≤ signedCoefficient a eps q ∧
      signedCoefficient a eps q ≤ L + eps := by
  obtain ⟨hbase, hpair⟩ := frame_coefficients_lower (fun i ↦ (hdiag i).1) hsmall hsize
  rintro (i | (⟨j, i⟩ | ⟨j, i⟩))
  · change min (lam / 2) (eps / 8) ≤ a i i - eps * Fintype.card I ∧ _
    exact ⟨(min_le_left _ _).trans (hbase i), by
      dsimp only [signedCoefficient]
      have hcard : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
      nlinarith [(hdiag i).2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps + offDiagonal a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).1, by
      dsimp only [signedCoefficient]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps - offDiagonal a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).2, by
      dsimp only [signedCoefficient]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.1]⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1548

noncomputable section WrapFile1003
open Set InnerProductSpace Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_of_nonneg_quadratic (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) {L : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ x, 0 ≤ inner ℝ x (A x))
    (hhi : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) : ‖A‖ ≤ L := by
  rw [A.norm_eq_iSup_rayleighQuotient hA]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hL
  have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  change |inner ℝ (A x) x / ‖x‖ ^ 2| ≤ L
  rw [← real_inner_comm (A x) x, abs_of_nonneg (div_nonneg (hlo x) (sq_nonneg _))]
  exact (div_le_iff₀ hx0).mpr (hhi x)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_symmetric_operators :
    IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} := by
  change IsClosed {A : E →L[ℝ] E | ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq ((continuous_id.clm_apply continuous_const).inner continuous_const)
    (continuous_const.inner (continuous_id.clm_apply continuous_const))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_symmetric_norm_ball (L : ℝ) :
    IsCompact (closedBall (0 : E →L[ℝ] E) L ∩
      {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric}) :=
  (isCompact_closedBall _ _).inter_right isClosed_symmetric_operators

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_basis_uniform_quadratic {L eps : ℝ} (hL : 0 ≤ L) (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, 0 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  obtain ⟨bs, hbs⟩ := finite_basis_cover (isCompact_symmetric_norm_ball (E := E) L)
    (fun _ h ↦ h.2) heps
  refine ⟨bs, ?_⟩
  intro A hA hlo hhi
  apply hbs A
  exact ⟨by simpa using norm_le_of_nonneg_quadratic A hA hL hlo hhi, hA⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1003

noncomputable section WrapFile1549
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_signed_frame_decomposition {lam L : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      bs.Nonempty ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ c : {b // b ∈ bs} → SignedFrameIndex (Fin (Module.finrank ℝ E)) → ℝ,
          (∀ b q, δ ≤ c b q ∧ c b q ≤ C) ∧
          A = ∑ b, ∑ q, c b q •
            rankOne ℝ (signedFrame b.val q) (signedFrame b.val q) := by
  classical
  let I := Fin (Module.finrank ℝ E)
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by
    simp only [n, I, Fintype.card_fin]
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  let eps := lam / (2 * n)
  have heps : 0 < eps := div_pos hlam (by positivity)
  have hsize : eps * Fintype.card I = lam / 2 := by
    change (lam / (2 * n)) * n = lam / 2
    field_simp [ne_of_gt hn]
  have hL0 : 0 ≤ L := le_trans hlam.le hL
  obtain ⟨bs, hbs⟩ := finite_basis_uniform_quadratic (E := E) hL0 (half_pos heps)
  obtain ⟨bzero, hbzero, _⟩ := hbs 0 (by intro x y; simp)
    (by intro x; simp) (by intro x; simpa using mul_nonneg hL0 (sq_nonneg ‖x‖))
  let B := {b // b ∈ bs}
  let : Nonempty B := ⟨⟨bzero, hbzero⟩⟩
  let v : B → SignedFrameIndex I → (E →L[ℝ] E) :=
    fun b q ↦ rankOne ℝ (signedFrame b.val q) (signedFrame b.val q)
  let P := (1 + 4 * n) • ContinuousLinearMap.id ℝ E
  have hframe : ∀ b, ∑ q, v b q = P := fun b ↦ signedFrame_sum b.val
  let m := min (lam / 2) (eps / 8)
  have hm : 0 < m := lt_min (half_pos hlam) (by positivity)
  have hcap : m ≤ L + eps := by
    have h := min_le_right (lam / 2) (eps / 8)
    dsimp [m]
    linarith
  obtain ⟨δ, hδ, hcomplete⟩ := finite_frame_positive_completion v P hframe hm hcap
  refine ⟨bs, ⟨bzero, hbzero⟩, δ, L + eps, hδ, by positivity, ?_⟩
  intro A hA hlo hhi
  obtain ⟨b, hb, hnear⟩ := hbs A hA
    (fun x ↦ le_trans (mul_nonneg hlam.le (sq_nonneg _)) (hlo x)) hhi
  let a : I → I → ℝ := fun i j ↦ inner ℝ (b i) (A (b j))
  have ha : ∀ i j, a i j = a j i := by
    intro i j
    dsimp [a]
    calc
      _ = inner ℝ (A (b i)) (b j) := (hA (b i) (b j)).symm
      _ = _ := real_inner_comm _ _
  have hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L := by
    intro i
    constructor
    · simpa [a, b.norm_eq_one] using hlo (b i)
    · simpa [a, b.norm_eq_one] using hhi (b i)
  have hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2 := by
    intro i j
    by_cases hij : i = j
    · simpa [offDiagonal, hij] using (half_pos heps).le
    · simpa [offDiagonal, hij, a] using (hnear i j hij).le
  have hcoeff := signedCoefficient_bounds hL0 heps.le hdiag hsmall hsize.le
  obtain ⟨c, hc, hsum⟩ := hcomplete ⟨b, hb⟩ (signedCoefficient a eps) hcoeff
  refine ⟨c, hc, ?_⟩
  have hrep : (∑ q, signedCoefficient a eps q • rankOne ℝ
      (signedFrame b q) (signedFrame b q)) = A :=
    (signedFrame_representation b a ha eps).trans (operator_rankOne_double_basis b A).symm
  exact (hsum.trans hrep).symm

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1549

noncomputable section WrapFile1551
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetric_quadratic_polarization (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsSymmetric) (u v : E) :
    inner ℝ (u + v) (H (u + v)) - inner ℝ (u - v) (H (u - v)) =
      4 * inner ℝ u (H v) := by
  have hs : inner ℝ v (H u) = inner ℝ u (H v) :=
    (hH v u).symm.trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hs]
  ring

omit [DecidableEq I] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_sum_abs_matrix (b : OrthonormalBasis I ℝ E) (H : E →L[ℝ] E) :
    ‖H‖ ≤ ∑ j, ∑ i, |inner ℝ (b i) (H (b j))| := by
  calc
    ‖H‖ = ‖∑ j, ∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := by
      conv_lhs => rw [operator_rankOne_double_basis b H]
    _ ≤ ∑ j, ‖∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ i, ‖inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ :=
      Finset.sum_le_sum (fun _ _ ↦ norm_sum_le _ _)
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, norm_rankOne, b.norm_eq_one, mul_one]

omit [DecidableEq I] [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_signedFrame_quadratics (b : OrthonormalBasis I ℝ E)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ q, |inner ℝ (signedFrame b q) (H (signedFrame b q))| := by
  have hentry (i j : I) : |inner ℝ (b i) (H (b j))| ≤
      |inner ℝ (b i + b j) (H (b i + b j))| +
        |inner ℝ (b i - b j) (H (b i - b j))| := by
    have hp := symmetric_quadratic_polarization H hH (b i) (b j)
    have h₁ := neg_abs_le (inner ℝ (b i + b j) (H (b i + b j)))
    have h₂ := le_abs_self (inner ℝ (b i + b j) (H (b i + b j)))
    have h₃ := neg_abs_le (inner ℝ (b i - b j) (H (b i - b j)))
    have h₄ := le_abs_self (inner ℝ (b i - b j) (H (b i - b j)))
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (inner ℝ (b i + b j) (H (b i + b j))),
      abs_nonneg (inner ℝ (b i - b j) (H (b i - b j)))]
  have hsum := (norm_le_sum_abs_matrix b H).trans
    (Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun i _ ↦ hentry i j)))
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame]
  simp only [Finset.sum_add_distrib] at hsum
  have hbase : 0 ≤ ∑ i, |inner ℝ (b i) (H (b i))| :=
    Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  linarith

omit [DecidableEq I] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_familyFrame_quadratics
    (bs : Finset (OrthonormalBasis I ℝ E)) (hbs : bs.Nonempty)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ j : {b // b ∈ bs} × SignedFrameIndex I,
      |inner ℝ (signedFrame j.1.val j.2) (H (signedFrame j.1.val j.2))| := by
  classical
  obtain ⟨b, hb⟩ := hbs
  have hs := Finset.single_le_sum
    (s := (Finset.univ : Finset {b // b ∈ bs}))
    (f := fun b ↦ ∑ q, |inner ℝ (signedFrame b.val q) (H (signedFrame b.val q))|)
    (fun b _ ↦ Finset.sum_nonneg (fun q _ ↦ abs_nonneg _))
    (Finset.mem_univ (⟨b, hb⟩ : {b // b ∈ bs}))
  exact (norm_le_signedFrame_quadratics b H hH).trans (by
    simpa only [Fintype.sum_prod_type] using hs)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1551

noncomputable section WrapFile0009
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_prod_le_of_slice_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [SFinite ν] [SFinite μ]
    (hmass : ν Set.univ = 1) {F : A × B → ℂ}
    (hF : AEStronglyMeasurable F (ν.prod μ)) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    (hb : ∀ᵐ t ∂ν, eLpNorm (fun x => F (t, x)) p μ ≤ C) :
    eLpNorm F p (ν.prod μ) ≤ C := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top hF,
    lintegral_prod _ (hF.enorm.pow_const p.toReal)]
  have hs : (∫⁻ t, ∫⁻ x, ‖F (t, x)‖ₑ ^ p.toReal ∂μ ∂ν) ≤ C ^ p.toReal := by
    calc
      _ ≤ ∫⁻ _t, C ^ p.toReal ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hb, hF.prodMk_left] with t ht htm
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top htm] at ht
        have htp := ENNReal.rpow_le_rpow ht hpr.le
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] using htp
      _ = _ := by rw [lintegral_const, hmass, mul_one]
  have hsp := ENNReal.rpow_le_rpow hs (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one] using hsp

section WaveTail

open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_semiclassicalWaveKernel_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Continuous (fun q : ℝ × E => semiclassicalWaveKernel μ a h q.1 q.2) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun ξ => ‖a ξ‖)
  · intro q
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro q
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_waveTail_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Measurable (fun q : ℝ × E => waveTail μ a h q.1 q.2) := by
  have heq : (fun q : ℝ × E => waveTail μ a h q.1 q.2) =
      {q : ℝ × E | 3 ≤ ‖q.2‖}.indicator
        (fun q => semiclassicalWaveKernel μ a h q.1 q.2) := by
    funext q
    by_cases hq : 3 ≤ ‖q.2‖ <;> simp [waveTail, Set.indicator, hq]
  rw [heq]
  apply (continuous_semiclassicalWaveKernel_spacetime ha hs h).measurable.indicator
  exact measurableSet_le measurable_const (measurable_norm.comp measurable_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stronglyMeasurable_waveTail_convolution_spacetime_of_measurable {a f : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) (hf : Measurable f) :
    StronglyMeasurable (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2) := by
  have hm : StronglyMeasurable (fun q : (ℝ × E) × E =>
      waveTail μ a h q.1.1 q.2 * f (q.1.2 - q.2)) := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_waveTail_spacetime ha hs h).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact hm.integral_prod_right'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stronglyMeasurable_waveTail_convolution_spacetime {a f : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ)
    (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2) := by
  have heq : (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2) =
      (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) (hf.mk f) μ q.2) := by
    funext q
    exact congrFun (convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
      (Filter.EventuallyEq.rfl : waveTail μ a h q.1 =ᵐ[μ] waveTail μ a h q.1) hf.ae_eq_mk) q.2
  rw [heq]
  exact stronglyMeasurable_waveTail_convolution_spacetime_of_measurable ha hs h
    hf.stronglyMeasurable_mk.measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveTail_convolution_spacetime_bound {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (f : E → ℂ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → MemLp f p μ →
        MemLp (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2)
          p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod μ) ∧
        eLpNorm (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2)
          p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod μ) ≤
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p μ := by
  obtain ⟨C, hC, hb⟩ := waveTail_convolution_eLpNorm_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro h hh hh₁ f p hp hp_top hf
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hbound : eLpNorm (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2)
      p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod μ) ≤
      ENNReal.ofReal (C * h ^ N) * eLpNorm f p μ := by
    apply eLpNorm_prod_le_of_slice_bound (by norm_num [Real.volume_Icc])
      (stronglyMeasurable_waveTail_convolution_spacetime ha.continuous hs h
        hf.aestronglyMeasurable).aestronglyMeasurable hp₀ hp_top
    filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
    exact (hb T h (by linarith [hT.1]) hT.2 hh hh₁ f p hp hp_top hf).2
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), hbound⟩

end WaveTail

end OAI.Analysis.Fourier.WavePackets
end WrapFile0009

noncomputable section WrapFile0010
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance (n : ℕ) : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance (n : ℕ) : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integerLattice_coordinate {n : ℕ} (k : integerLattice n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integerLattice_norm_ge_one {n : ℕ} {k : integerLattice n} (hk : k ≠ 0) :
    1 ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
  have hex : ∃ i, (k : EuclideanSpace ℝ (Fin n)) i ≠ 0 := by
    by_contra! h
    apply hk
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  obtain ⟨m, hm⟩ := integerLattice_coordinate k i
  have hm₀ : m ≠ 0 := by intro hz; apply hi; simpa [hz] using hm.symm
  have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : 0 < |m| := abs_pos.mpr hm₀
    exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
  calc
    (1 : ℝ) ≤ |(k : EuclideanSpace ℝ (Fin n)) i| := hm ▸ hm₁
    _ ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (k : EuclideanSpace ℝ (Fin n)) i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_norm_le_of_coordinate_abs_le {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) (abs_nonneg (y i))).mpr (h i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodization_separation {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) (k : integerLattice n) :
    (189 : ℝ) / 2 * ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have hc : ∀ i, |(((189 : ℝ) / 2) • (k : EuclideanSpace ℝ (Fin n))) i| ≤
      |(z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))) i| := by
    intro i
    obtain ⟨m, hm⟩ := integerLattice_coordinate k i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, ← hm, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)]
    by_cases hm₀ : m = 0
    · simp [hm₀]
    · have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : 0 < |m| := abs_pos.mpr hm₀
        exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
      have ht : 100 * |(m : ℝ)| ≤ |z i + 100 * (m : ℝ)| + |z i| := by
        calc
          _ = |(z i + 100 * (m : ℝ)) - z i| := by
            rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
          _ ≤ _ := abs_sub _ _
      linarith [hz i]
  have hb := euclidean_norm_le_of_coordinate_abs_le hc
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodization_off_cone {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) {k : integerLattice n} (hk : k ≠ 0) :
    3 ≤ ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have h₁ := integerLattice_norm_ge_one hk
  have h₂ := periodization_separation z hz k
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodizationRemainderTerm {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : integerLattice n) : ℂ :=
  if k = 0 then 0 else semiclassicalWaveKernel μ a h T (z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodizationRemainder {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑' k : integerLattice n, periodizationRemainderTerm μ a h T z k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodizationRemainder_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
      (∀ i, |z i| ≤ (11 : ℝ) / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) ∧
      ‖periodizationRemainder μ a h T z‖ ≤ C * h ^ N := by
  let d := Module.finrank ℤ (integerLattice n) + 1
  let M := N + d
  let w : integerLattice n → ℝ := fun k => ‖k‖⁻¹ ^ M
  have hw : Summable w := ZLattice.summable_norm_pow_inv (integerLattice n) M (by dsimp [M, d]; omega)
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs M
  refine ⟨C * ∑' k, w k, mul_nonneg hC (tsum_nonneg fun k => by positivity), ?_⟩
  intro z T h hz hT₀ hT₁ hh hh₁
  have hbound (k : integerLattice n) :
      ‖periodizationRemainderTerm μ a h T z k‖ ≤ (C * h ^ N) * w k := by
    by_cases hk : k = 0
    · simp only [periodizationRemainderTerm, ite_eq_left hk, norm_zero]
      positivity
    · simp only [periodizationRemainderTerm, ite_eq_right hk]
      have hk₁ := integerLattice_norm_ge_one hk
      have hk₀ : 0 < ‖(k : EuclideanSpace ℝ (Fin n))‖ := lt_of_lt_of_le zero_lt_one hk₁
      have hr := periodization_separation z hz k
      have hr' : ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
          1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by linarith
      have hp : h ^ M ≤ h ^ N := by
        dsimp [M]
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
      calc
        _ ≤ C * h ^ M / (1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖) ^ M :=
          hb _ T h (periodization_off_cone z hz hk) hT₀ hT₁ hh
        _ ≤ C * h ^ N / ‖(k : EuclideanSpace ℝ (Fin n))‖ ^ M :=
          div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le N))
            (mul_le_mul_of_nonneg_left hp hC) (pow_pos hk₀ M)
            (pow_le_pow_left₀ hk₀.le hr' M)
        _ = _ := by simp only [w, div_eq_mul_inv, inv_pow, Submodule.norm_coe]
  have hsbound := hw.mul_left (C * h ^ N)
  have hsnorm : Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) :=
    hsbound.of_nonneg_of_le (fun k => norm_nonneg _) hbound
  refine ⟨hsnorm, ?_⟩
  have hsum := hsnorm.of_norm.hasSum.norm_le_of_bounded hsbound.hasSum hbound
  simpa only [periodizationRemainder, tsum_mul_left, mul_assoc, mul_left_comm, mul_comm] using hsum

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_periodizationRemainder_spacetime {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationRemainder μ a h q.1 q.2) := by
  apply Measurable.tsum
  intro k
  by_cases hk : k = 0
  · simp only [periodizationRemainderTerm, ite_eq_left hk]
    fun_prop
  · simp only [periodizationRemainderTerm, ite_eq_right hk]
    apply Continuous.measurable
    have hmap : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        (q.1, q.2 + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        semiclassicalWaveKernel μ a h q.1 q.2) :=
      continuous_semiclassicalWaveKernel_spacetime (E := EuclideanSpace ℝ (Fin n))
        (μ := μ) ha hs h
    convert hc.comp hmap using 1
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateCube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ r}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateCube_displacement {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n)}
    (hX : X ∈ coordinateCube n (1 / 2)) (hY : Y ∈ coordinateCube n 5) :
    ∀ i, |(X - Y) i| ≤ (11 : ℝ) / 2 := by
  intro i
  calc
    _ ≤ |X i| + |Y i| := abs_sub _ _
    _ ≤ _ := by linarith [hX i, hY i]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodizationError {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a f : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (X : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ Y, periodizationRemainder μ a h T (X - Y) * f Y ∂μ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodizationError_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (X : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
        X ∈ coordinateCube n (1 / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
        Integrable (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ ∧
        ‖periodizationError μ a f h T X‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := periodizationRemainder_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport X T h hX hT₀ hT₁ hh hh₁
  have hpoint : ∀ᵐ Y ∂μ, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ≤
      C * h ^ N * ‖f Y‖ := by
    filter_upwards [hsupport] with Y hY
    by_cases hfY : f Y = 0
    · simp [hfY]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hb (X - Y) T h (coordinateCube_displacement hX (hY hfY)) hT₀ hT₁ hh hh₁).2
        (norm_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ :=
    (((measurable_periodizationRemainder_spacetime ha.continuous hs h).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hint := (hf.norm.const_mul (C * h ^ N)).mono' hmeas hpoint
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ Y, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ Y, C * h ^ N * ‖f Y‖ ∂μ := integral_mono_ae hint.norm (hf.norm.const_mul _) hpoint
    _ = _ := integral_const_mul _ _

end OAI.Analysis.Fourier.WavePackets
end WrapFile0010

noncomputable section WrapFile0011
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ContDiff ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_coordinateCube (n : ℕ) (r : ℝ) : IsCompact (coordinateCube n r) := by
  have heq : coordinateCube n r =
      WithLp.toLp 2 '' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ⟨?_, ?_⟩, rfl⟩
      · intro i; exact (abs_le.mp (hx i)).1
      · intro i; exact (abs_le.mp (hx i)).2
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i, hy.2 i⟩
  rw [heq]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_coordinateCube (n : ℕ) (r : ℝ) : MeasurableSet (coordinateCube n r) :=
  (isCompact_coordinateCube n r).isClosed.measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_coordinateCube (n : ℕ) (r : ℝ) :
    volume (coordinateCube n r) = ENNReal.ofReal (2 * r) ^ n := by
  have heq : coordinateCube n r =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    simp only [coordinateCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, abs_le, forall_and]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi, sub_neg_eq_add, two_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_sub_inv_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 ≤ 1 - 1 / p.toReal := by
  by_cases hp_top : p = ⊤
  · simp [hp_top]
  · have hpr : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_eq_restrict_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict s) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [hf] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs]
  · have hz : f x = 0 := by by_contra h; exact hxs (hx h)
    simp [hxs, hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_of_memLp_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s < ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p μ) (hsupport : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) :
    Integrable f μ := by
  apply memLp_one_iff_integrable.mp
  change eLpNorm f 1 μ < ⊤
  rw [eLpNorm_eq_restrict_of_ae_support hs hsupport 1]
  apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict).trans_lt
  apply ENNReal.mul_lt_top (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  apply ENNReal.rpow_lt_top_of_nonneg
  · simpa using one_sub_inv_toReal_nonneg hp
  · simpa using hμs.ne

section Periodization

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stronglyMeasurable_periodizationError_spacetime
    {a f : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ)
    (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) := by
  have hm : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      periodizationRemainder μ a h q.1.1 (q.1.2 - q.2) * hf.mk f q.2) := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_periodizationRemainder_spacetime ha hs h).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
      (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) =
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        ∫ Y, periodizationRemainder μ a h q.1 (q.2 - Y) * hf.mk f Y ∂μ) := by
    funext q
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk] with Y hY
    rw [hY]
  rw [heq]
  exact hm.integral_prod_right'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def localSpacetimeMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (μ.restrict (coordinateCube n (1 / 2)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodizationError_local_eLpNorm_bound
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ h : ℝ, 0 < h → h ≤ 1 →
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError μ a f h q.1 q.2)
          p (localSpacetimeMeasure μ) ≤
          μ (coordinateCube n (1 / 2)) ^ p.toReal⁻¹ *
            ENNReal.ofReal (C * h ^ N) *
            (eLpNorm f p μ * μ (coordinateCube n 5) ^ (1 - 1 / p.toReal)) := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport p hp h hh hh₁
  have hpoint : ∀ᵐ q ∂localSpacetimeMeasure μ,
      ‖periodizationError μ a f h q.1 q.2‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
    have ht := ae_restrict_mem (μ := volume) (s := Set.Icc (1 : ℝ) 2) measurableSet_Icc
    have hx := ae_restrict_mem (μ := μ) (s := coordinateCube n (1 / 2)) (measurableSet_coordinateCube _ _)
    have hboth : ∀ᵐ q ∂localSpacetimeMeasure μ,
        q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
        (ht.mono fun T hT => hx.mono fun X hX => ⟨hT, hX⟩)
    filter_upwards [hboth] with q hq
    exact (hb f hf hsupport q.2 q.1 h hq.2 (by linarith [hq.1.1]) hq.1.2 hh hh₁).2
  have he := eLpNorm_le_of_ae_bound (p := p)
    (stronglyMeasurable_periodizationError_spacetime ha.continuous hs h hf.aestronglyMeasurable).aestronglyMeasurable hpoint
  have hm : localSpacetimeMeasure μ Set.univ = μ (coordinateCube n (1 / 2)) := by
    rw [localSpacetimeMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  rw [hm, ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have hnorm : ENNReal.ofReal (∫ Y, ‖f Y‖ ∂μ) = eLpNorm f 1 μ := by
    have heq := (memLp_one_iff_integrable.mpr hf).eLpNorm_eq_integral_rpow_norm
      one_ne_zero ENNReal.one_ne_top
    simpa using heq.symm
  rw [hnorm] at he
  apply he.trans
  rw [← mul_assoc]
  apply mul_le_mul' le_rfl
  rw [eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport 1,
    eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport p]
  simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict

end Periodization

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodizationError_local_bound {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ) (p : ℝ≥0∞),
      1 ≤ p → MemLp f p volume →
      (∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ∧
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ≤ ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := periodizationError_local_eLpNorm_bound (μ := volume) ha hzero hs N
  refine ⟨C * 10 ^ n, mul_nonneg hC (by positivity), ?_⟩
  intro f p hp hf hsupport h hh hh₁
  have hfi : Integrable f volume := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsupport
  have he := hb f hfi hsupport p hp h hh hh₁
  norm_num [volume_coordinateCube] at he
  have hfac : ((10 : ℝ≥0∞) ^ n) ^ (1 - 1 / p.toReal) ≤ (10 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((10 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le
        · exact one_le_pow₀ (by norm_num)
        · have : 0 ≤ 1 / p.toReal := by positivity
          linarith
      _ = _ := ENNReal.rpow_one _
  have hbound : eLpNorm
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
      p (localSpacetimeMeasure volume) ≤
      ENNReal.ofReal (C * 10 ^ n * h ^ N) * eLpNorm f p volume := by
    apply he.trans
    calc
      _ ≤ ENNReal.ofReal (C * h ^ N) * (eLpNorm f p volume * (10 : ℝ≥0∞) ^ n) := by
        gcongr
        simpa only [one_div] using hfac
      _ = _ := by
        rw [show C * 10 ^ n * h ^ N = (C * h ^ N) * 10 ^ n by ring,
          ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ENNReal.ofReal_pow (by norm_num)]
        norm_num [mul_assoc, mul_comm, mul_left_comm]
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), hbound⟩

end OAI.Analysis.Fourier.WavePackets
end WrapFile0011

noncomputable section WrapFile0012
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def integerVector {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integerVector_injective {n : ℕ} : Function.Injective (@integerVector n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def integerLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_support_lattice_sample {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) :
    (Function.support (fun k : Fin n → ℤ => φ (c • integerVector k))).Finite := by
  obtain ⟨R, hR, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / c)
  apply (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro k hk
  have hsamp : c * ‖integerVector k‖ ≤ R := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      hb _ (subset_tsupport φ hk)
  have hnorm : ‖integerVector k‖ ≤ N := le_trans ((le_div_iff₀ hc).mpr (by nlinarith)) hN
  constructor
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).1
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicFrequency {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • integerVector k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicSymbol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
    φ (h • periodicFrequency k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_support_periodicSymbol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    (Function.support (periodicSymbol φ h T)).Finite := by
  apply (finite_support_lattice_sample hs (show 0 < h * (2 * Real.pi / 100) by positivity)).subset
  intro k hk
  change periodicSymbol φ h T k ≠ 0 at hk
  change φ ((h * (2 * Real.pi / 100)) • integerVector k) ≠ 0
  contrapose! hk
  simp [periodicSymbol, periodicFrequency, smul_smul, hk]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourier k x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicHalfWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_periodicHalfWave {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    Summable (fun k : Fin n → ℤ => periodicSymbol φ h T k *
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x) := by
  apply summable_of_hasFiniteSupport
  apply (finite_support_periodicSymbol hs hh T).subset
  intro k hk
  contrapose! hk
  simp only [Function.mem_support, not_not] at *
  simp [hk]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourier_sub {n : ℕ} (k : Fin n → ℤ) (x y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul, Finset.prod_mul_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_mFourier_apply {n : ℕ} (k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_mFourier_mul {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun y => UnitAddTorus.mFourier k y * f y) := by
  exact hf.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (norm_mFourier_apply k y).le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mFourier_sub_mul {n : ℕ} (k : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    (∫ y, UnitAddTorus.mFourier k (x - y) * f y) =
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp_rw [mFourier_sub, mul_assoc]
  rw [integral_const_mul, mul_comm]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_eq_kernel_integral {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h T f x =
      (100 : ℂ) ^ n * ∫ y, periodicKernel φ h T (x - y) * f y := by
  classical
  let S := (finite_support_periodicSymbol hs hh T).toFinset
  have hS {k : Fin n → ℤ} (hk : k ∉ S) : periodicSymbol φ h T k = 0 := by
    simpa only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
  have hkernel (z : UnitAddTorus (Fin n)) :
      (∑' k, periodicSymbol φ h T k * UnitAddTorus.mFourier k z) =
        ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourier k z := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hop : periodicHalfWave φ h T f x =
      ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
        UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hint (k : Fin n → ℤ) : Integrable (fun y =>
      (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) := by
    simp_rw [mFourier_sub, mul_assoc]
    exact ((integrable_mFourier_mul hf (-k)).const_mul
      (UnitAddTorus.mFourier k x)).const_mul (periodicSymbol φ h T k)
  rw [hop]
  simp only [periodicKernel, hkernel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (fun y => (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) =
      (fun y => periodicSymbol φ h T k * (UnitAddTorus.mFourier k (x - y) * f y)) by
    funext y; ring, integral_const_mul, integral_mFourier_sub_mul]

end OAI.Analysis.Fourier.WavePackets
end WrapFile0012

noncomputable section WrapFile0013
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_torusProjection {n : ℕ} : Continuous (@torusProjection n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusProjection_add_integerVector {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n → ℤ) : torusProjection (integerVector k + x) = torusProjection x := by
  ext i
  simp [torusProjection, integerVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_eq_tsum_unitCell {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Fin n → ℤ, ∫ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_eq_tsum_unitCell {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Fin n → ℤ, ∫⁻ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def latticeFourierSample {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_lattice_character_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (torusProjection x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    continuous_torusProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply k (torusProjection x)).le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourierCoeff_periodization {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (F : UnitAddTorus (Fin n) → ℂ)
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = latticeFourierSample f m := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (torusProjection x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      g (integerVector k + x) = UnitAddTorus.mFourier (-m) (torusProjection x) *
        f (integerVector k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (integerVector k))).restrict
  · rw [← lintegral_eq_tsum_unitCell (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poisson_of_continuous_periodization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (hs : Summable (latticeFourierSample f)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, latticeFourierSample f k *
        UnitAddTorus.mFourier k (torusProjection x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = latticeFourierSample f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (torusProjection x)).tsum_eq.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusProjection_surjective {n : ℕ} : Function.Surjective (@torusProjection n) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isQuotientMap_torusProjection {n : ℕ} : IsQuotientMap (@torusProjection n) := by
  apply IsOpenMap.isQuotientMap _ continuous_torusProjection torusProjection_surjective
  change IsOpenMap ((Pi.map fun _ : Fin n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusProjection_fiber {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : torusProjection x = torusProjection y) :
    ∃ k : Fin n → ℤ, x = integerVector k + y := by
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [torusProjection] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integerVector_add {n : ℕ} (k l : Fin n → ℤ) :
    integerVector (k + l) = integerVector k + integerVector l := by
  ext i
  simp [integerVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_sum_periodic {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' l : Fin n → ℤ, f (integerVector l + (integerVector k + x))) =
      ∑' l : Fin n → ℤ, f (integerVector l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : Fin n → ℤ => f (integerVector l + x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_continuous_periodization {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun k : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x,
      F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
  classical
  let g : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' k : Fin n → ℤ, f.comp (ContinuousMap.addLeft (integerVector k))
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      g x = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus (Fin n) → ℂ := fun x => g (torusProjection_surjective x).choose
  have hF (x : EuclideanSpace ℝ (Fin n)) : F (torusProjection x) = g x := by
    have hq := (torusProjection_surjective (torusProjection x)).choose_spec
    obtain ⟨k, hk⟩ := torusProjection_fiber hq
    dsimp [F]
    rw [hk, hg, lattice_sum_periodic, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ torusProjection = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_integerWeight (n M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : Fin n → ℤ => ((1 + ‖integerVector k‖) ^ M)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : integerLattice n) (1 : ℝ)) :=
    (hasSum_single 0 (by intro b hb; simp [hb])).summable
  have hs := hs0.add
    (ZLattice.summable_norm_pow_inv (integerLattice n) M hM)
  have hw : Summable (fun z : integerLattice n => ((1 + ‖z‖) ^ M)⁻¹) := by
    apply hs.of_nonneg_of_le (fun z => by positivity)
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
      exact le_add_of_nonneg_right (pow_nonneg (by simp) M)
    · simp only [Pi.single_eq_of_ne hz, zero_add]
      simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖z‖) ^ M)
        (pow_pos (norm_pos_iff.mpr hz) M)).mpr
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg z]) M)
  convert hw.comp_injective (integerLatticeEquiv n).injective using 1
  funext k
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schwartz_lattice_locally_summable {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n))) :
    Summable (fun k : Fin n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (integerLattice n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ (Fin n)) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : Fin n → ℤ) (x : K) :
      ‖f (integerVector k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖integerVector k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖integerVector k‖ ≤ (1 + R) * (1 + ‖integerVector k + x‖) := by
      have ht := norm_sub_le (integerVector k + (x : EuclideanSpace ℝ (Fin n))) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (integerVector k + (x : EuclideanSpace ℝ (Fin n)))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖integerVector k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (integerVector k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (integerVector k + x))
      (pow_nonneg (by linarith : 0 ≤ 1 + R) M)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  apply ((summable_integerWeight n M (by dsimp [M]; omega)).mul_left (C * (1 + R) ^ M)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact hmajor k x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourier_torusProjection {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (torusProjection x) =
      Complex.exp (((2 * Real.pi * ⟪x, integerVector k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, integerVector, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeFourierSample_eq_fourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin n → ℤ) :
    latticeFourierSample f k = 𝓕 f (integerVector k) := by
  rw [latticeFourierSample, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_schwartz_lattice {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    Summable (fun k : Fin n → ℤ => f (integerVector k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n))).hasSum hs.hasSum).summable
  convert ha using 1
  funext k
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addLeft, add_zero]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_norm_schwartz_lattice_add {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : Fin n → ℤ => ‖f (integerVector k + x)‖) := by
  let K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨{x}, isCompact_singleton⟩
  apply (schwartz_lattice_locally_summable f K).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  exact ((f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K).norm_coe_le_norm
    ⟨x, rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schwartz_poisson {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, 𝓕 f (integerVector k) *
        UnitAddTorus.mFourier k (torusProjection x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (schwartz_lattice_locally_summable f)
  have hs : Summable (latticeFourierSample (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [latticeFourierSample_eq_fourier, SchwartzMap.fourier_coe]
  simpa only [latticeFourierSample_eq_fourier, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x

end OAI.Analysis.Fourier.WavePackets
end WrapFile0013

noncomputable section WrapFile0063
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_ball_finite_pos {n : ℕ} (x : Space n) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) ≠ 0 ∧ volume (ball x r) ≠ ∞ :=
  ⟨(measure_ball_pos volume x hr).ne', measure_ball_lt_top.ne⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_ball_five {n : ℕ} (x : Space n) (r : ℝ) :
    volume (ball x (5 * r)) = ENNReal.ofReal ((5 : ℝ) ^ n) * volume (ball x r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x (by norm_num : (0 : ℝ) < 5) r,
    Measure.addHaar_ball_center volume x r]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_euclidean_ballMaximal_le {n : ℕ} {f : Space n → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) :
    eLpNorm (ballMaximal volume (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) volume ≤
      (2 * ENNReal.ofReal ((5 : ℝ) ^ n * p / (p - 1)) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  exact eLpNorm_ballMaximal_le volume hf hfn hp (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_euclidean_ballMaximal {n : ℕ} {f : Space n → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (ballMaximal volume (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) volume := by
  exact memLp_ballMaximal volume hf hfn hp (D := (5 : ℝ) ^ n) (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le) hfp

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0063
