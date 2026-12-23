import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M030
import Conjectures.Erdos.MerelAllDimensions.M073
import Conjectures.Erdos.MerelAllDimensions.M074

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Analysis.Fourier.Poisson
section
open Matrix MeasureTheory TorusFourier
open scoped FourierTransform
namespace Real
variable {ι : Type*} [Fintype ι]
theorem poisson_summation {f : (ι → ℝ) → ℂ} (hf : Continuous f) (integrable : Integrable f)
    (uniform : SummableLocallyUniformly fun (n : ι → ℤ) (x : ι → ℝ) ↦ f fun i ↦ x i + n i)
    {g : (ι → ℤ) → ℂ}
    (transform : ∀ m : ι → ℤ, ∫ x : ι → ℝ, 𝐞 (-∑ i, m i * x i) * f x = g m)
    (summable : Summable g) (a : ι → ℝ) :
    HasSum (fun m ↦ g m * 𝐞 (∑ i, m i * a i)) (∑' n : ι → ℤ, f fun i ↦ a i + n i) := by
  let F (x : ι → ℝ) := ∑' n : ι → ℤ, f fun i ↦ x i + n i
  have periodic : IsPeriodic F := fun m x ↦ by
    simpa [F, add_assoc] using (Equiv.addLeft m).tsum_eq fun n ↦ f fun i ↦ x i + n i
  have continuous : Continuous F :=
    uniform.hasSumLocallyUniformly.continuous (.of_forall fun _ ↦ by fun_prop)
  obtain rfl : coeff F = g := funext fun m ↦ by
    have character (x : ι → ℝ) (n : ι → ℤ) :
        (𝐞 (-∑ i, m i * (x i + n i)) : ℂ) = 𝐞 (-∑ i, m i * x i) := isPeriodic_fourierChar m n x
    have twisted : Integrable fun x : ι → ℝ ↦ 𝐞 (-∑ i, m i * x i) * f x :=
      integrable.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (c := 1) (by simp)
    rw [← transform, ← integral_cube_tsum_translate twisted]
    simp only [F, coeff, character, tsum_mul_left]
  exact periodic.hasSum_coeff continuous summable a
end Real
namespace Matrix.PosDef
open Real
variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
include hQ
theorem summableLocallyUniformly_gaussian : SummableLocallyUniformly
    fun (n : ι → ℤ) (x : ι → ℝ) ↦ (Q.gaussian fun i ↦ x i + n i : ℂ) := by
  obtain ⟨s, pos, long⟩ := hQ.exists_pos_mul_dotProduct_self_le
  refine summableLocallyUniformly_iff_hasSumLocallyUniformly.2
    (hasSumLocallyUniformly_of_forall_compact fun K hK ↦ ?_)
  obtain ⟨R, bounded⟩ := hK.isBounded.exists_norm_le
  obtain ⟨b, hb, -, le⟩ := exists_summable_gaussian_translate_le (ι := ι) pos 0 R
  refine .of_norm_le_summable hb fun n x hx ↦ ?_
  simpa [gaussian, Complex.norm_exp] using le long n x (bounded x hx)
theorem exists_hasSum_gaussian [DecidableEq ι] (a : ι → ℝ) :
    ∃ S R : ℝ, HasSum (fun n : ι → ℤ ↦ Q.gaussian fun i ↦ a i + n i) S ∧
      HasSum (fun n : ι → ℤ ↦ Q⁻¹.gaussian fun i ↦ n i) R ∧
      |S - (√Q.det)⁻¹| ≤ (√Q.det)⁻¹ * (R - 1) := by
  have uniform := hQ.summableLocallyUniformly_gaussian
  obtain ⟨S, hS⟩ : Summable fun n : ι → ℤ ↦ Q.gaussian fun i ↦ a i + n i :=
    mod_cast uniform.summable
  obtain ⟨R, hR⟩ : Summable fun n : ι → ℤ ↦ Q⁻¹.gaussian fun i ↦ n i := by
    simpa using hQ.inv.summableLocallyUniformly_gaussian.summable (x := 0)
  have poisson := poisson_summation (by fun_prop [gaussian]) hQ.integrable_gaussian.ofReal uniform
    (fun _ ↦ hQ.integral_fourierChar_mul_gaussian _) (.mul_left _ (mod_cast hR.summable)) a
  let t (m : ι → ℤ) : ℂ := (√Q.det : ℂ)⁻¹ * Q⁻¹.gaussian (fun i ↦ m i) * 𝐞 (∑ i, m i * a i)
  have series : HasSum t S := by simpa [t, ← Complex.ofReal_tsum, hS.tsum_eq] using poisson
  have norms : HasSum (‖t ·‖) ((√Q.det)⁻¹ * R) := by
    simpa [t, gaussian, Complex.norm_exp, abs_of_nonneg] using hR.mul_left _
  have rest : ‖S - t 0‖ ≤ (√Q.det)⁻¹ * R - ‖t 0‖ :=
    (hasSum_ite_sub_hasSum series 0).norm_le_of_bounded (hasSum_ite_sub_hasSum norms 0)
      fun m ↦ by split_ifs <;> simp
  have origin : t 0 = ((√Q.det)⁻¹ : ℝ) := by simp [t, gaussian, ← Pi.zero_def]
  rw [origin, Complex.norm_of_nonneg (by positivity), ← mul_sub_one] at rest
  exact ⟨S, R, hS, hR, mod_cast rest⟩
end Matrix.PosDef
end

-- Lib.LFunction.Hecke.Gaussian
section
open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped ComplexConjugate Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] (u : InfinitePlace K → ℝ) (x : K)
noncomputable def minkowskiEmbedding : K →+ EuclideanSpace ℂ (K →+* ℂ) :=
  .mk' (fun x => .toLp 2 fun φ => Real.exp (-u (.mk φ)) * φ x) fun _ _ => by
    ext
    simp [mul_add]
theorem norm_sq_minkowskiEmbedding :
    ‖minkowskiEmbedding u x‖ ^ 2 = ∑ w, w.mult * (Real.exp (-u w) * w x) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, minkowskiEmbedding, ← sum_comp_mk_eq_sum_mult_mul, norm_exp]
noncomputable def minkowskiGaussian : ℝ := Real.exp (-π * ‖minkowskiEmbedding u x‖ ^ 2)
@[simp] theorem minkowskiGaussian_zero : minkowskiGaussian u 0 = 1 := by simp [minkowskiGaussian]
section Matrix
open Matrix
variable (b : (K →+* ℂ) → K)
theorem map_gram : letI M := of fun i φ => minkowskiEmbedding u (b i) φ
    (gram ℝ (minkowskiEmbedding u ∘ b)).map (↑) = M * Mᴴ := by
  ext i j
  let z := ∑ φ, minkowskiEmbedding u (b i) φ * conj (minkowskiEmbedding u (b j) φ)
  have real : conj z = z := by
    rw [map_sum, ← star_involutive.bijective.sum_comp]
    simp [z, minkowskiEmbedding, RingHom.star_apply, ← exp_conj]
  calc _ = (z.re : ℂ) := by simp [z, PiLp.inner_apply, mul_comm]
    _ = z := conj_eq_iff_re.1 real
variable [DecidableEq (K →+* ℂ)]
theorem sqrt_det_gram : √(gram ℝ (minkowskiEmbedding u ∘ b)).det =
    Real.exp (-∑ w, w.mult * u w) * √|(Algebra.discr ℚ b : ℝ)| := by
  let M₀ := Algebra.embeddingsMatrixReindex ℚ ℂ b (RingHom.equivRatAlgHom K ℂ)
  let M := of fun i φ => minkowskiEmbedding u (b i) φ
  have square : |(Algebra.discr ℚ b : ℝ)| = ‖M₀.det‖ ^ 2 := by
    rw [← norm_pow, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, eq_ratCast,
      norm_ratCast]
  have det_eq : (gram ℝ (minkowskiEmbedding u ∘ b)).det = ‖M.det‖ ^ 2 := ofReal_injective <|
    calc _ = (M * Mᴴ).det := (ofRealHom.map_det _).trans (congrArg det (map_gram u b))
      _ = _ := by simp [mul_conj']
  have dilation : M.det = Real.exp (-∑ w, w.mult * u w) * M₀.det :=
    calc _ = (∏ φ, Real.exp (-u (.mk φ)) : ℂ) * M₀.det := det_mul_row _ M₀
      _ = _ := by simp [← sum_comp_mk_eq_sum_mult_mul, ← exp_sum]
  simp [det_eq, square, dilation, Real.sqrt_sq_eq_abs, -ofReal_exp]
variable (b : Basis (K →+* ℂ) ℚ K)
theorem gram_mul_gram_traceDual :
    gram ℝ (minkowskiEmbedding u ∘ b) * gram ℝ (minkowskiEmbedding (-u) ∘ b.traceDual) = 1 := by
  let M := of fun i φ => minkowskiEmbedding u (b i) φ
  let M' := of fun i φ => minkowskiEmbedding (-u) (b.traceDual i) φ
  have dual : M * M'ᵀ = 1 := by
    ext i j
    calc _ = ∑ φ : K →+* ℂ, φ (b i * b.traceDual j) := Fintype.sum_congr _ _ fun φ => by
          simp [M, M', minkowskiEmbedding, exp_neg, field]
      _ = _ := by
          simp [← ratCast_trace_eq_sum, Basis.trace_mul_traceDual, Matrix.one_apply,
            apply_ite Rat.cast, -map_mul]
  refine map_injective ofReal_injective ?_
  calc _ = M * Mᴴ * (M' * M'ᴴ)ᵀ := by
        rw [← map_gram, ← map_gram, ← transpose_map, ← conjTranspose_eq_transpose_of_trivial,
          isHermitian_gram]
        exact Matrix.map_mul (f := ofRealHom)
    _ = M * (M'ᵀ * M)ᴴ * M'ᵀ := by
        simp [mul_assoc, conjTranspose_transpose, transpose_conjTranspose]
    _ = _ := by simp [mul_eq_one_comm.1 dual, dual]
theorem posDef_gram : (gram ℝ (minkowskiEmbedding u ∘ b)).PosDef :=
  (posSemidef_gram ℝ _).posDef_iff_isUnit.2 (.of_mul_eq_one _ (gram_mul_gram_traceDual u b))
omit [DecidableEq (K →+* ℂ)]
theorem minkowskiGaussian_eq_gaussian_gram :
    minkowskiGaussian u x = (gram ℝ (minkowskiEmbedding u ∘ b)).gaussian fun i => b.repr x i := by
  have coordinates :
      ∑ i, (b.repr x i : ℝ) • minkowskiEmbedding u (b i) = minkowskiEmbedding u x := by
    simp only [Rat.cast_smul_eq_qsmul, ← map_rat_smul, ← map_sum, b.sum_repr]
  rw [minkowskiGaussian, ← real_inner_self_eq_norm_sq, ← coordinates]
  exact congrArg (fun t => Real.exp (-π * t)) (star_dotProduct_gram_mulVec ..).symm
open Classical Submodule in
theorem hasSum_minkowskiGaussian_coset (z : K) {S : ℝ}
    (series : HasSum (fun n : (K →+* ℂ) → ℤ =>
      (gram ℝ (minkowskiEmbedding u ∘ b)).gaussian fun i => b.repr z i + n i) S) :
    HasSum (fun x => if x - z ∈ span ℤ (Set.range b) then minkowskiGaussian u x else 0) S := by
  let e (n : (K →+* ℂ) → ℤ) := z + ∑ i, n i • b i
  have injective : e.Injective := (add_right_injective z).comp
    (b.linearIndependent.restrict_scalars' ℤ).fintypeLinearCombination_injective
  have mem_iff (x) : x - z ∈ span ℤ (Set.range b) ↔ x ∈ Set.range e := by
    simp [e, mem_span_range_iff_exists_fun, eq_sub_iff_add_eq']
  have coordinates (n i) : b.repr (e n) i = b.repr z i + n i := by
    simp [e, Finsupp.single_apply, -zsmul_eq_mul]
  rw [← injective.hasSum_iff fun x off => ite_eq_right (mt (mem_iff x).1 off)]
  simpa [Function.comp_def, mem_iff, minkowskiGaussian_eq_gaussian_gram u _ b, coordinates]
    using series
end Matrix
theorem integral_exp_mul_exp {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ∫ u : ℝ, Real.exp (-(c * Real.exp (-u) ^ 2)) * exp (-(z * u)) =
      2⁻¹ * (c ^ (-z / 2) * Gamma (z / 2)) := by
  let e (t : ℝ) : ℂ := Real.exp (-t)
  calc _ = mellin (fun y => e (c * y ^ (-2 : ℝ))) (-z) := by simp [mellin_comp_exp, e, exp_neg]
    _ = 2⁻¹ * (c ^ (-z / 2) * mellin e (z / 2)) := by
        rw [mellin_comp_rpow (e <| c * ·), mellin_comp_mul_left e _ hc]
        simp [neg_div, div_neg]
    _ = _ := by rw [Gamma_eq_integral (by simpa), GammaIntegral_eq_mellin]
variable (K) in
theorem integral_minkowskiGaussian_mul_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ u : InfinitePlace K → ℝ, minkowskiGaussian u 1 *
      exp (s * (Real.log √|(discr K : ℝ)| - (∑ w, w.mult * u w : ℝ))) =
      2⁻¹ ^ finrank ℚ K * dedekindGammaFactor K s := by
  classical
  let g (w : InfinitePlace K) (t : ℝ) : ℂ :=
    Real.exp (-(w.mult * π * Real.exp (-t) ^ 2)) * exp (-(w.mult * s * t))
  have euler (w) : ∫ t, g w t =
      2⁻¹ ^ w.mult * (Gammaℝ s * if w.IsComplex then Gammaℝ (s + 1) else 1) := by
    rw [integral_exp_mul_exp (by positivity [w.mult_pos]) (by simp [hs, w.mult_pos])]
    obtain real | complex := w.isReal_or_isComplex
    · simp [real.mult_eq_one, not_isComplex_iff_isReal.2 real, Gammaℝ_def]
    · simp [complex.mult_eq_two, complex, Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, neg_div, field]
  calc _ = exp (s * Real.log √|(discr K : ℝ)|) * ∏ w, ∫ t, g w t := by
        rw [← integral_fintype_prod_volume_eq_prod, ← integral_const_mul]
        refine congrArg _ (funext fun u => ?_)
        simp [g, minkowskiGaussian, norm_sq_minkowskiEmbedding, ← exp_sum, ← exp_add, mul_sub,
          Finset.mul_sum, Finset.sum_add_distrib]
        ring_nf
    _ = _ := by
        simp only [euler, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
        simp [dedekindGammaFactor, Finset.prod_ite, nrComplexPlaces, Fintype.card_subtype,
          mul_left_comm]
end NumberField
end

-- Lib.Chevalley.Basic
section
open Matrix
noncomputable section
class ChevalleyLattice (n : ℕ) extends LieLattice n where
  rank : ℕ
  wt : Fin n → Fin rank → ℤ
  ω : Fin rank → Fin n
  simpleRoot : Fin rank → Fin n
  oppositeRoot : Fin n → Fin n
  coroot : Fin n → Fin rank → ℤ
  isKilling : toLieLattice.IsKilling
  c_ω : ∀ a, c (ω a) = diagonal (wt · a)
  wt_eq_zero_iff : ∀ i, wt i = 0 ↔ ∃ a, ω a = i
  eq_of_wt_eq : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  wt_simpleRoot : ∀ a, wt (simpleRoot a) = Pi.single a 1
  wt_oppositeRoot : ∀ i, wt (oppositeRoot i) = -wt i
  oppositeRoot_involutive : oppositeRoot.Involutive
  nonneg_or_nonpos : ∀ i, 0 ≤ wt i ∨ wt i ≤ 0
  c_oppositeRoot : ∀ i a, c i (ω a) (oppositeRoot i) = coroot i a
  wt_dotProduct_coroot_self : ∀ i, wt i ≠ 0 → wt i ⬝ᵥ coroot i = 2
  abs_wt_dotProduct_coroot_le : ∀ i k, |wt k ⬝ᵥ coroot i| ≤ 3
  natAbs_c_mem : ∀ i j k, wt i ≠ 0 → wt j ≠ 0 → wt k ≠ 0 → wt k = wt i + wt j →
    (c i k j).natAbs ∈ Set.Icc 1 3
@[simp] alias auxUp01041 := ChevalleyLattice.wt_simpleRoot
@[simp] alias auxUp01042 := ChevalleyLattice.wt_oppositeRoot
section
namespace ChevalleyLattice
end ChevalleyLattice
open ChevalleyLattice
instance (priority := low) {n : ℕ} [H : ChevalleyLattice n] : LieLattice n :=
  H.toLieLattice
variable {n : ℕ} (H : ChevalleyLattice n)
@[simp] theorem ChevalleyLattice.wt_ω (a : Fin H.rank) : H.wt (H.ω a) = 0 := (H.wt_eq_zero_iff _).2 ⟨a, rfl⟩
theorem ChevalleyLattice.ω_injective : Function.Injective H.ω := fun a b eq => by
  let i := H.simpleRoot a
  have entry : H.c (H.ω b) i i = H.c (H.ω a) i i := by rw [eq]
  simpa [H.c_ω, i, Pi.single_apply, eq_comm] using entry
theorem ChevalleyLattice.card_wt_eq_zero : (Finset.univ.filter fun i => H.wt i = 0).card = H.rank := by
  simp only [H.wt_eq_zero_iff]
  rw [Finset.univ_filter_exists, Finset.card_image_of_injective _ H.ω_injective, Finset.card_fin]
theorem ChevalleyLattice.wt_eq_add (i j k : Fin n) (ne : H.c i k j ≠ 0) : H.wt k = H.wt i + H.wt j := by
  ext a
  have jacobi : H.wt k a * H.c i k j - H.c i k j * H.wt j a = H.wt i a * H.c i k j := by
    have entry := congrFun₂ (H.jac (H.ω a) i) k j
    simp only [Matrix.sum_apply, Matrix.smul_apply] at entry
    simpa [H.c_ω, diagonal_apply] using entry
  refine mul_right_cancel₀ ne ?_
  rw [Pi.add_apply]
  linear_combination jacobi
def ChevalleyLattice.characteristicBound : ℕ :=
  16 * (n + 1) + 2 * n ^ 4 + n.factorial + (H.killing ℤ).det.natAbs
def ChevalleyLattice.IsLargeCharacteristic (R : Type) [CommRing R] : Prop :=
  IsUnit (H.characteristicBound.factorial : R)
def ChevalleyLattice.degree : (Fin H.rank → ℤ) →ₗ[ℤ] Fin n → ℤ := .pi fun i ↦ dotProductBilin ℤ ℤ (H.wt i)
theorem ChevalleyLattice.degree_eq (ν : Fin H.rank → ℤ) (i : Fin n) : H.degree ν i = H.wt i ⬝ᵥ ν := rfl
variable {R : Type} [CommRing R]
def ChevalleyLattice.torusPoint : (Fin H.rank → Rˣ) →* GL (Fin n) R :=
  ((Units.map (diagonalRingHom (Fin n) R).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom).comp <|
    .mk' (fun u i ↦ ∏ a, u a ^ H.wt i a) fun _ _ ↦ by
      simp [funext_iff, mul_zpow, Finset.prod_mul_distrib]
def ChevalleyLattice.cocharacter (ν : Fin H.rank → ℤ) : Rˣ →* GL (Fin n) R :=
  H.torusPoint.comp (.pi fun a ↦ zpowGroupHom (ν a))
variable (R) (Λ : AddSubgroup (Fin H.rank → ℤ)) (ν : Fin H.rank → ℤ)
def ChevalleyLattice.weightSpace (Ψ : Set (Fin H.rank → ℤ)) : Submodule R (Fin n → R) :=
  Submodule.pi {i | H.wt i ∉ Ψ} fun _ => ⊥
def ChevalleyLattice.gradedAut : Subgroup (GL (Fin n) R) where
  carrier := {g ∈ H.autGroup R | ∀ i j, H.wt i - H.wt j ∉ Λ → g.1 i j = 0}
  __ := H.autGroup R ⊓ GeneralLinearGroup.netSubgroup ⊥ (H.wt · - H.wt · ∉ Λ) (by simp)
    fun i j k hij ↦ not_and_or.1 fun ⟨hik, hkj⟩ ↦ hij (by simpa using Λ.add_mem hik hkj)
abbrev ChevalleyLattice.torus : Subgroup (GL (Fin n) R) := H.gradedAut R ⊥
def AddSubgroup.perp {l : ℕ} (ν : Fin l → ℤ) (A : AddSubgroup ℤ := ⊥) :
    AddSubgroup (Fin l → ℤ) :=
  A.comap (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν)
abbrev ChevalleyLattice.levi : Subgroup (GL (Fin n) R) := H.gradedAut R (.perp ν)
variable {R} in
abbrev ChevalleyLattice.MapsFiltration (ν μ : Fin H.rank → ℤ) (g : GL (Fin n) R) (J : Ideal R := ⊥) : Prop :=
  ∀ i j, H.degree μ i < H.degree ν j → g.1 i j ∈ J
variable {H R ν} in
theorem ChevalleyLattice.MapsFiltration.mul {μ η g g'} (hg : H.MapsFiltration (R := R) μ η g)
    (hg' : H.MapsFiltration ν μ g') : H.MapsFiltration ν η (g * g') :=
  fun i j lt ↦ mul_apply_eq_zero fun k ↦ by grind [Ideal.mem_bot]
variable {R} in
def ChevalleyLattice.triangularMod (J : Ideal R) : Subgroup (GL (Fin n) R) where
  carrier := {g | H.MapsFiltration ν ν g J}
  __ := GeneralLinearGroup.netSubgroup J (H.degree ν · < H.degree ν ·) (by simp) (by omega)
def ChevalleyLattice.parabolic (J : Ideal R := ⊥) : Subgroup (GL (Fin n) R) := H.autGroup R ⊓ H.triangularMod ν J
variable {H R Λ ν} {S : Type} [CommRing S] {g : GL (Fin n) R} {Λ' : AddSubgroup (Fin H.rank → ℤ)}
theorem ChevalleyLattice.degree_injective : Function.Injective H.degree := fun ν μ eq ↦ funext fun a ↦ by
  simpa [degree] using congrFun eq (H.simpleRoot a)
theorem AddSubgroup.mem_perp {l : ℕ} {ν α : Fin l → ℤ} :
    α ∈ AddSubgroup.perp ν ↔ α ⬝ᵥ ν = 0 := Iff.rfl
theorem AddSubgroup.perp_neg : AddSubgroup.perp (-ν) = .perp ν := by
  ext
  simp [AddSubgroup.mem_perp]
theorem ChevalleyLattice.map_mem_gradedAut (f : R →+* S) (hg : g ∈ H.gradedAut R Λ) :
    GeneralLinearGroup.map f g ∈ H.gradedAut S Λ :=
  ⟨LieLattice.IsHom.map hg.1 f, fun i j h ↦ by simp [hg.2 i j h]⟩
theorem ChevalleyLattice.map_mem_gradedAut_iff {f : R →+* S} (injective : Function.Injective f) :
    GeneralLinearGroup.map f g ∈ H.gradedAut S Λ ↔ g ∈ H.gradedAut R Λ :=
  and_congr (LieLattice.isHom_map_iff f injective) <|
    forall₃_congr fun _ _ _ => map_eq_zero_iff f injective
theorem ChevalleyLattice.gradedAut_mono (le : Λ ≤ Λ') : H.gradedAut R Λ ≤ H.gradedAut R Λ' :=
  fun _ hg ↦ ⟨hg.1, fun i j h ↦ hg.2 i j fun mem ↦ h (le mem)⟩
theorem ChevalleyLattice.mem_gradedAut_top (hg : g ∈ H.autGroup R) : g ∈ H.gradedAut R ⊤ := ⟨hg, by simp⟩
end
end
end

-- Lib.Hermitian.BoundedDomain.Translate
section
open Matrix Complex Cocharacter
open HermitianDatum (hodgeCocharacter hodgeCocharacter_apply)
noncomputable section
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {x y : Fin n → ℝ} {μ ν Z : Fin n → ℂ}
  {g : Matrix (Fin n) (Fin n) ℂ}
theorem map_ofReal_ad (y : Fin n → ℝ) : (L.ad ℝ y).map ofReal = L.ad ℂ (ofReal ∘ y) :=
  L.map_ad y ofRealHom
theorem ofReal_comp_lie (x y : Fin n → ℝ) : ofReal ∘ ⁅x, y⁆ = ⁅ofReal ∘ x, ofReal ∘ y⁆ :=
  L.comp_lie x y ofRealHom
theorem map_ofReal_hodgeForm (y : Fin n → ℝ) :
    (L.hodgeForm y).map ofReal = -(L.killing ℂ * (L.cartanInvolution y).map ofReal) := by
  ext
  simp [hodgeForm, killing, Matrix.mul_apply]
theorem conjTranspose_ad_mul_killing (ν : Fin n → ℂ) :
    (L.ad ℂ ν)ᴴ * L.killing ℂ = L.killing ℂ * L.ad ℂ (-star ν) := by
  rw [map_neg, mul_neg, ← L.transpose_ad_mul_killing]
  exact congrArg (· * _) (ext (by simp [ad_eq_sum, Matrix.sum_apply]))
theorem hodgeCocharacter_mulVec {n' : ℕ} (α : Matrix (Fin n') (Fin n) ℝ) (y : Fin n → ℝ) :
    hodgeCocharacter (α *ᵥ y) = α.map ofReal *ᵥ hodgeCocharacter y := by
  simp only [hodgeCocharacter_apply, ofReal_comp_mulVec, mulVec_smul]
theorem mem_pMinus_iff_lie : Z ∈ L.pMinus y ↔ ⁅ofReal ∘ y, Z⁆ = -I • Z := by
  rw [mem_tangent_iff, hodgeCocharacter_apply, smul_lie, ← inv_I, inv_smul_eq_iff₀ I_ne_zero,
    inv_I, smul_neg, neg_smul]
theorem ad_hodgeCocharacter_pow_three (hy : y ∈ L.periodPoints) :
    L.ad ℂ (hodgeCocharacter y) ^ 3 = L.ad ℂ (hodgeCocharacter y) := by
  have cube : L.ad ℂ (ofReal ∘ y) ^ 3 = -L.ad ℂ (ofReal ∘ y) := by
    simpa only [map_pow, map_neg, ← map_ofReal_ad] using! congrArg ofRealHom.mapMatrix hy.1
  rw [hodgeCocharacter_apply, map_smul, smul_pow, cube]
  simp [pow_three]
section ComplexAlgebra
variable (L) {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
instance (priority := low) instLieAlgebraComplexForallFin : LieAlgebra ℂ (Fin n → R) where
  lie_smul a _ := mulVec_smul _ a
theorem hodgeProj_mulVec (μ a : Fin n → R) : L.hodgeProj μ *ᵥ a = tangentProj μ a := by
  simp [tangentProj_apply, hodgeProj, smul_mulVec, sub_mulVec, mulVec_sub, ← mulVec_mulVec]
theorem map_hodgeProj (μ : Fin n → R) (f : R →ₐ[ℂ] S) :
    (L.hodgeProj μ).map f = L.hodgeProj (f ∘ μ) := by
  have ad : f.mapMatrix (L.ad R μ) = L.ad S (f ∘ μ) := L.map_ad _ f.toRingHom
  simp only [hodgeProj, ← ad, ← f.mapMatrix_apply, map_smul, map_mul, map_sub, map_one]
theorem transpose_hodgeProj_neg_mul_killing (μ : Fin n → R) :
    (L.hodgeProj (-μ))ᵀ * L.killing R = L.killing R * L.hodgeProj μ := by
  simp [hodgeProj, add_mul, mul_assoc, transpose_ad_mul_killing,
    ← mul_assoc _ (L.killing R), sub_eq_add_neg, mul_add]
variable {L} in
theorem IsHom.mul_hodgeProj {n' : ℕ} {L' : LieLattice n'} {α : Matrix (Fin n') (Fin n) R}
    (hom : L.IsHom L' α) {μ μ'} (eq : α *ᵥ μ = μ') : α * L.hodgeProj μ = L'.hodgeProj μ' * α :=
  ext_iff_mulVec.2 fun v => by
    simp [hodgeProj_mulVec, tangentProj_apply, ← mulVec_mulVec, mulVec_smul, mulVec_sub,
      hom.mulVec_lie, eq]
end ComplexAlgebra
theorem isProj_hodgeProj (hμ : IsShort μ) :
    LinearMap.IsProj (Cocharacter.tangent μ) (L.hodgeProj μ).mulVecLin := by
  rw [show (L.hodgeProj μ).mulVecLin = tangentProj μ from LinearMap.ext (L.hodgeProj_mulVec μ)]
  exact ⟨hμ.tangentProj_mem_tangent, fun _ => tangentProj_of_mem_tangent⟩
theorem IsAutomorphism.isShort_mulVec (hg : L.IsAutomorphism g) (hμ : IsShort μ) :
    IsShort (g *ᵥ μ) := (mulVec_surjective_iff_isUnit.2 hg.isUnit).forall.2 fun a => by
  simp only [← hg.isHom.mulVec_lie, hμ a]
theorem IsAutomorphism.tangent_mulVec (hg : L.IsAutomorphism g) :
    Cocharacter.tangent (g *ᵥ μ) = (Cocharacter.tangent μ).map g.mulVecLin :=
  Submodule.ext <| (mulVec_surjective_iff_isUnit.2 hg.isUnit).forall.2 fun a => by
    simp [mem_tangent_iff, ← hg.isHom.mulVec_lie, ← mulVec_neg,
      (mulVec_injective_of_isUnit hg.isUnit).eq_iff]
theorem IsAutomorphism.tangent_neg_mulVec (hg : L.IsAutomorphism g) :
    Cocharacter.tangent (-(g *ᵥ μ)) = (Cocharacter.tangent (-μ)).map g.mulVecLin := by
  rw [← mulVec_neg, hg.tangent_mulVec]
namespace IsKilling
variable (hL : L.IsKilling)
include hL
theorem killingPerp_filtrationZero (μ : Fin n → ℂ) :
    L.killingPerp (filtrationZero μ) = Cocharacter.tangent (-μ) := Submodule.ext fun w =>
  calc _ ↔ ∀ a, (⁅μ, a⁆ + a) ⬝ᵥ L.killing ℂ *ᵥ w = 0 := mem_killingPerp.trans Set.forall_mem_range
    _ ↔ ∀ a, a ⬝ᵥ L.killing ℂ *ᵥ ⁅μ, w⁆ = a ⬝ᵥ L.killing ℂ *ᵥ w := by
        simp only [add_dotProduct, lie_dotProduct_killing, neg_add_eq_zero]
    _ ↔ ⁅μ, w⁆ = w := ⟨eq_of_forall_killing_eq (hL.isUnit_killing ℂ), fun eq a => by rw [eq]⟩
    _ ↔ _ := mem_tangent_neg_iff.symm
theorem trace_ad_mul_hodgeProj (ξ μ : Fin n → ℂ) :
    (L.ad ℂ ξ * L.hodgeProj (-μ)).trace = ξ ⬝ᵥ L.killing ℂ *ᵥ μ / 2 := by
  let T := L.ad ℂ μ * (L.ad ℂ ξ * L.ad ℂ μ)
  have skew : SemiconjBy (L.killing ℂ) (-T) Tᵀ := by
    simp [SemiconjBy, T, mul_assoc, transpose_ad_mul_killing, ← mul_assoc _ (L.killing ℂ)]
  have zero : T.trace = 0 := by simpa [self_eq_neg] using skew.trace_eq (hL.isUnit_killing ℂ)
  rw [trace_mul_comm, mul_assoc] at zero
  simp [hodgeProj, mul_sub, mul_add, dotProduct_killing_mulVec_eq_trace, zero,
    div_eq_inv_mul]
theorem trace_ad_mul_of_isProj (hμ : IsShort μ) {ξ} (hξ : ξ ∈ filtrationZero μ)
    (hg : LinearMap.IsProj (Cocharacter.tangent (-μ)) g.mulVecLin) :
    (L.ad ℂ ξ * g).trace = ξ ⬝ᵥ L.killing ℂ *ᵥ μ / 2 := by
  have keeps := hμ.filtrationZero_le_normalizer hξ
  have hP := L.isProj_hodgeProj hμ.neg
  set P := L.hodgeProj (-μ)
  have left : P * g = g := ext_iff_mulVec.2 fun v => by simpa using hP.map_id _ (hg.map_mem v)
  have right : g * (L.ad ℂ ξ * P) = L.ad ℂ ξ * P := ext_iff_mulVec.2 fun v => by
    simpa only [← mulVec_mulVec] using! hg.map_id _ (keeps _ (hP.map_mem v))
  rw [← left, ← mul_assoc, trace_mul_comm, right, hL.trace_ad_mul_hodgeProj]
theorem sub_mem_tangent_neg (hμ : IsShort μ) (hν : IsShort ν)
    (same : Cocharacter.tangent (-ν) = Cocharacter.tangent (-μ)) :
    μ - ν ∈ Cocharacter.tangent (-μ) := by
  refine (hL.killingPerp_filtrationZero μ).le (mem_killingPerp.2 fun ξ hξ => ?_)
  have trace : (L.ad ℂ ξ * L.hodgeProj (-ν)).trace = _ :=
    hL.trace_ad_mul_of_isProj hμ hξ (same ▸ isProj_hodgeProj hν.neg)
  simpa [hL.trace_ad_mul_hodgeProj, mulVec_sub, sub_eq_zero] using trace.symm
end IsKilling
end LieLattice
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {x y y' z : Fin n → ℝ} {ν w : Fin n → ℂ}
  {g g' : Matrix (Fin n) (Fin n) ℂ}
section Decomposition
variable {Z : Fin n → ℂ} (hy : y ∈ D.domain)
include hy
theorem isShort_hodgeCocharacter : IsShort (hodgeCocharacter y) := fun a => by
  simpa [pow_three, ← mulVec_mulVec] using
    (have eqStep1 := D.ad_hodgeCocharacter_pow_three (mem_periodPoints hy); congr(($eqStep1) *ᵥ a))
theorem isProj_projMinus : LinearMap.IsProj (D.pMinus y) (D.projMinus y).mulVecLin :=
  D.isProj_hodgeProj (isShort_hodgeCocharacter hy)
theorem mem_pMinus_iff_re : Z ∈ D.pMinus y ↔ re ∘ Z ∈ D.tangent y ∧ im ∘ Z = ⁅y, re ∘ Z⁆ := by
  have re_im : ⁅ofReal ∘ y, Z⁆ = -I • Z ↔
      ⁅y, re ∘ Z⁆ = im ∘ Z ∧ ⁅y, im ∘ Z⁆ = -(re ∘ Z) := by
    simp only [← LieLattice.ad_mulVec]
    erw [← D.map_ofReal_ad y]
    simp [funext_iff, Complex.ext_iff, mulVec, dotProduct, forall_and]
    rfl
  have tangent : re ∘ Z ∈ D.tangent y ↔ ⁅y, ⁅y, re ∘ Z⁆⁆ = -(re ∘ Z) :=
    D.mem_tangent_iff_ad_ad_eq_neg (mem_periodPoints hy)
  rw [D.mem_pMinus_iff_lie, re_im, tangent]
  grind
theorem eq_add_of_re_eq (hZ : Z ∈ D.pMinus y) {b} (real : re ∘ Z = b) :
    Z = ofReal ∘ b + I • ofReal ∘ ⁅y, b⁆ := by
  simp [← real, ← ((mem_pMinus_iff_re hy).1 hZ).2, funext_iff, Complex.ext_iff]
theorem injOn_re_pMinus : Set.InjOn (re ∘ ·) (D.pMinus y : Set (Fin n → ℂ)) := fun _ h _ h' eq ↦
  (eq_add_of_re_eq hy h eq).trans (eq_add_of_re_eq hy h' rfl).symm
theorem two_mul_finrank_pMinus : 2 * Module.finrank ℂ (D.pMinus y) = (D.ad ℝ y).rank :=
  Submodule.two_mul_finrank_eq_of_mem_iff_re fun _ => mem_pMinus_iff_re hy
end Decomposition
section Rational
variable {U V : Submodule ℚ (Fin n → ℚ)}
theorem hodgeCocharacter_mem_complexSpan_iff :
    hodgeCocharacter y ∈ U.complexSpan ↔ y ∈ U.realSpan :=
  (Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)).trans Submodule.ofReal_mem_piBaseChange_iff
theorem hodgeCocharacter_sub_mem_iff :
    hodgeCocharacter x - hodgeCocharacter y ∈ U.complexSpan ↔ x - y ∈ U.realSpan := by
  rw [← map_sub, hodgeCocharacter_mem_complexSpan_iff]
theorem hodgeCocharacter_lie_mem_iff :
    (∀ a ∈ U.complexSpan, ⁅hodgeCocharacter y, a⁆ ∈ V.complexSpan) ↔
      ∀ a ∈ U.realSpan, ⁅y, a⁆ ∈ V.realSpan := by
  simp only [← Submodule.mem_transporter', D.transporter_piBaseChange,
    hodgeCocharacter_mem_complexSpan_iff]
end Rational
theorem mem_pPlus : w ∈ D.pPlus y ↔ ⁅hodgeCocharacter y, w⁆ = w :=
  Cocharacter.mem_tangent_neg_iff
theorem mem_pPlus_iff_lie : w ∈ D.pPlus y ↔ ⁅ofReal ∘ y, w⁆ = I • w := by
  rw [mem_pPlus, hodgeCocharacter_apply, smul_lie, ← inv_I, inv_smul_eq_iff₀ I_ne_zero]
theorem mem_pPlus_iff_of_sub_mem (hy : y ∈ D.domain) (mem : hodgeCocharacter y - ν ∈ D.pPlus y) :
    w ∈ D.pPlus y ↔ ⁅ν, w⁆ = w := by
  rw [pPlus, ← (isShort_hodgeCocharacter hy).tangent_neg_eq_of_sub_mem mem,
    Cocharacter.mem_tangent_neg_iff]
theorem eq_of_sub_mem_pPlus (mem : hodgeCocharacter x - hodgeCocharacter z ∈ D.pPlus y) :
    x = z := by
  ext i
  simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie, neg_add_eq_zero] using
    (have eqStep1 := mem_pPlus.1 mem; congr((($eqStep1) i).im)).symm
theorem lie_eq_sub_iff_eq (hy : y ∈ D.domain) (mem : hodgeCocharacter y - ν ∈ D.pPlus y) :
    ⁅ν, hodgeCocharacter y'⁆ = hodgeCocharacter y' - ν ↔ y' = y :=
  calc _ ↔ hodgeCocharacter y' - ν ∈ D.pPlus y := by
        rw [mem_pPlus_iff_of_sub_mem hy mem, lie_sub, lie_self, sub_zero]
    _ ↔ y' = y :=
      ⟨fun mem' => eq_of_sub_mem_pPlus (by simpa using sub_mem mem' mem), fun eq => by rwa [eq]⟩
theorem isTranslate_one (hy : y ∈ D.domain) : D.IsTranslate 1 y y := ⟨hy, by simp, hy⟩
theorem IsTranslate.trans (h : D.IsTranslate g x y) (h' : D.IsTranslate g' y z) :
    D.IsTranslate (g' * g) x z :=
  ⟨h'.1, by rw [mulVecLin_mul, Submodule.map_comp, ← h.2, h'.2], h.mem_left⟩
theorem IsTranslate.sub_mem_pPlus (h : D.IsTranslate g x y) (hg : D.IsAutomorphism g) :
    hodgeCocharacter y - g *ᵥ hodgeCocharacter x ∈ D.pPlus y :=
  D.isKilling.sub_mem_tangent_neg (isShort_hodgeCocharacter h.1)
    (hg.isShort_mulVec (isShort_hodgeCocharacter h.mem_left))
    (hg.tangent_neg_mulVec.trans h.2.symm)
theorem IsTranslate.unique (h : D.IsTranslate g x y) (h' : D.IsTranslate g x y') : y = y' :=
  eq_of_sub_mem_pPlus <| D.isKilling.sub_mem_tangent_neg
    (isShort_hodgeCocharacter h.1) (isShort_hodgeCocharacter h'.1) (h'.2.trans h.2.symm)
theorem IsRealAut.isTranslate {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g)
    (hy : y ∈ D.domain) : D.IsTranslate (g.map ofReal) y (g *ᵥ y) := by
  refine ⟨hg.mapsTo hy, ?_, hy⟩
  rw [pPlus, LieLattice.hodgeCocharacter_mulVec]
  exact (hg.toIsAutomorphism.map ofRealHom).tangent_neg_mulVec
theorem re_mem_tangent (hy : y ∈ D.domain) (hw : w ∈ D.pMinus y) : re ∘ w ∈ D.tangent y :=
  ((mem_pMinus_iff_re hy).1 hw).1
theorem isTransversal_hodgeCocharacter (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    IsTransversal (hodgeCocharacter y) (hodgeCocharacter x) := by
  have disjoint {p q} (hp : p ∈ D.domain) (hq : q ∈ D.domain) :
      Disjoint (D.pMinus p) (D.hodgeFiltration q) := by
    refine Submodule.disjoint_def.2 fun w minus zero => ?_
    have w_eq := eq_add_of_re_eq hp minus rfl
    set b := re ∘ w
    have real : -⁅q, ⁅q, b⁆⁆ = ⁅q, ⁅p, b⁆⁆ := funext fun i => by
      rw [(isShort_hodgeCocharacter hq).mem_filtrationZero_iff, w_eq] at zero
      simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie] using congr(($zero i).re)
    have b_eq : b = 0 := eq_zero_of_lie_add_lie_eq_zero hq hp hq (re_mem_tangent hp minus)
      (by rw [add_lie, lie_add, ← real, add_neg_cancel])
    simp [w_eq, b_eq]
  exact ⟨isShort_hodgeCocharacter hy, isShort_hodgeCocharacter hx, disjoint hy hx, disjoint hx hy⟩
theorem harishChandraCoord_mem_pMinus (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    D.harishChandraCoord y x ∈ D.pMinus y :=
  (isTransversal_hodgeCocharacter hx hy).harishChandraCoord_mem_tangent
@[simp] theorem harishChandraCoord_self : D.harishChandraCoord y y = 0 :=
  Cocharacter.harishChandraCoord_self _
theorem tangent_neg_add_harishChandraCoord (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    tangent (-(hodgeCocharacter y + D.harishChandraCoord y x)) = D.pPlus x := by
  have same := (isTransversal_hodgeCocharacter hx hy).filtrationZero_add_harishChandraCoord
  simpa only [D.isKilling.killingPerp_filtrationZero] using! congrArg D.killingPerp same
theorem innerAut_mulVec_hodgeCocharacter (hw : w ∈ D.pMinus y) :
    D.innerAut ℂ w *ᵥ hodgeCocharacter y = hodgeCocharacter y + w := by
  have bracket : ⁅w, hodgeCocharacter y⁆ = w := by
    rw [← lie_skew, Cocharacter.mem_tangent_iff.1 hw, neg_neg]
  rw [D.innerAut_mulVec_of_lie_lie_eq_zero (by rw [bracket, lie_self]), bracket]
theorem isTranslate_harishChandraCoord (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    D.IsTranslate (D.innerAut ℂ (D.harishChandraCoord y x)) y x := by
  refine ⟨hx, ?_, hy⟩
  rw [← tangent_neg_add_harishChandraCoord hx hy,
    ← innerAut_mulVec_hodgeCocharacter (harishChandraCoord_mem_pMinus hx hy)]
  exact (D.isAutomorphism_innerAut _).tangent_neg_mulVec
theorem hodgeCocharacter_sub_mem_pPlus (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    hodgeCocharacter x - (hodgeCocharacter y + D.harishChandraCoord y x) ∈ D.pPlus x := by
  rw [← innerAut_mulVec_hodgeCocharacter (harishChandraCoord_mem_pMinus hx hy)]
  exact (isTranslate_harishChandraCoord hx hy).sub_mem_pPlus (D.isAutomorphism_innerAut _)
theorem re_harishChandraCoord_eq_iff (hx : x ∈ D.domain) (hy : y ∈ D.domain) {b} :
    re ∘ D.harishChandraCoord y x = b ↔ b ∈ D.tangent y ∧ y - x = ⁅x + y, b⁆ := by
  have minus := harishChandraCoord_mem_pMinus hx hy
  have plus := mem_pPlus.1 (hodgeCocharacter_sub_mem_pPlus hx hy)
  rw [eq_add_of_re_eq hy minus rfl] at plus
  set a := re ∘ D.harishChandraCoord y x
  have imaginary : ⁅x, a⁆ = -x - (-y + ⁅y, a⁆) := funext fun i ↦ by
    simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie] using! congr(($plus i).im)
  have cayley : y - x = ⁅x + y, a⁆ := by linear_combination -imaginary - add_lie x y a
  refine ⟨fun eq ↦ by simp only [← eq, re_mem_tangent hy minus, cayley, and_self, a], ?_⟩
  exact fun ⟨hb, eq⟩ ↦ sub_eq_zero.1 <| eq_zero_of_lie_add_lie_eq_zero hx hy hy
    (sub_mem (re_mem_tangent hy minus) hb) (by rw [lie_sub, ← cayley, eq, sub_self, lie_zero])
theorem eq_of_lie_eq_lie (hx : x ∈ D.domain) (hy : y ∈ D.domain) (hz : z ∈ D.domain)
    (eq : ⁅z, x⁆ = ⁅z, y⁆) : x = y := by
  obtain ⟨tangent, cayley⟩ := (re_harishChandraCoord_eq_iff hx hy).1 rfl
  rwa [eq_zero_of_lie_add_lie_eq_zero hx hy hz tangent (by rw [← cayley, lie_sub, eq, sub_self]),
    lie_zero, sub_eq_zero, eq_comm] at cayley
theorem finrank_pMinus (hy : y ∈ D.domain) : Module.finrank ℂ (D.pMinus y) = D.dim := by
  have complement {x} (hx : x ∈ D.domain) :=
    Submodule.finrank_add_eq_of_isCompl (isTransversal_hodgeCocharacter hy hx).isCompl
  rw [dim, ← two_mul_finrank_pMinus base_mem_domain, Nat.mul_div_cancel_left _ two_pos]
  exact add_right_cancel ((complement hy).trans (complement base_mem_domain).symm)
theorem finrank_tangent (hy : y ∈ D.domain) : Module.finrank ℝ (D.tangent y) = 2 * D.dim :=
  finrank_pMinus hy ▸ (two_mul_finrank_pMinus hy).symm
theorem dim_recenter (hy : y ∈ D.domain) : (D.recenter y hy).dim = D.dim :=
  Nat.div_eq_of_eq_mul_right two_pos (finrank_tangent hy)
theorem finrank_pPlus (hy : y ∈ D.domain) : Module.finrank ℂ (D.pPlus y) = D.dim := by
  have regular := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
    ((isUnit_iff_isUnit_det _).1 (D.isKilling.isUnit_killing ℂ)).ne_zero
  rw [pPlus, ← D.isKilling.killingPerp_filtrationZero, LieLattice.killingPerp, perp,
    LinearMap.BilinForm.finrank_orthogonal regular,
    ← Submodule.finrank_add_eq_of_isCompl (isTransversal_hodgeCocharacter hy hy).isCompl,
    Nat.add_sub_cancel, finrank_pMinus hy]
end HermitianDatum
end
end

-- Lib.Hermitian.HodgeSys.FixedPart
section
open Matrix Set Submodule
open scoped Matrix.Norms.Operator
namespace UniversalCover
variable {σ ι : Type} [Fintype σ]
  [Fintype ι] {p : UniversalCover σ} {G : Subgroup (deck p)} [G.FiniteIndex]
namespace HodgeLocalSystem
open GaugeSystem
variable [DecidableEq ι] (R R' : p.HodgeLocalSystem G ι)
theorem K_sub_mem_span (x x' : p.Y) : R.K x - R.K x' ∈ span ℝ (range (R.ρ · - 1)) := by
  have rigid : IsRigidForm (p := p) (G := G) (V := ℝ) 0 0 := by simp [IsRigidForm]
  have deriv (x w) : p.fderiv ℝ R.K x w ∈ span ℝ (range (R.ρ · - 1)) := by
    simpa [variation] using (ofHodge R).variation_mem_span rigid x w 0 0
  exact (forall_sub_mem_iff_fderiv_mem R.analytic_K _).2 deriv x x'
theorem K_mul_sub_mul_mem_span {A : Type} [CommRing A] [Algebra ℝ A] (b : Matrix ι ι A)
    (x x' : p.Y) :
    (R'.K x - R'.K x').map (algebraMap ℝ A) * b - b * (R.K x - R.K x').map (algebraMap ℝ A) ∈ span A
      (range fun γ => (R'.ρ γ).map (algebraMap ℝ A) * b * (R.ρ γ⁻¹).map (algebraMap ℝ A)) :=
  mul_sub_mul_mem_span
    (mem_of_eq_of_mem (commutatorAction.map_sub ..) ((R.hom R').K_sub_mem_span x x')) b
theorem inv_H_mul_H_mul_mem_span (x y : p.Y) {m} (mem : m ∈ span ℝ (range (R.ρ · - 1))) :
    (R.H x)⁻¹ * R.H y * m ∈ span ℝ (range (R.ρ · - 1)) := by
  obtain ⟨κ, _, _, T, Φ, kernel, intertwines⟩ :=
    (ofHodge (V := ℝ) (Λ := 0) (A := 0) R).exists_kernel_eq_span
  let E := (ofSign ι 1).hom R
  have constant : ∀ y y', T.U y = T.U y' :=
    (forall_eq_iff_fderiv_eq_zero T.analyticAt).2 (by simp [T.fderiv_U])
  have hL (γ) : T.gr.ρ γ * (T.U x * Φ) = T.U x * Φ * E.ρ γ := by
    rw [← Matrix.mul_assoc, ← T.U_smul, constant _ x, Matrix.mul_assoc, intertwines,
      Matrix.mul_assoc]
    rfl
  set C := (R.H x)⁻¹ * R.H y * m
  have eq : E.H x *ᵥ vec C = E.H y *ᵥ vec m := by simp [E, C, hom, kronecker_mulVec_vec, mul_assoc]
  have image : (T.gr.H x * T.U x) *ᵥ Φ *ᵥ vec C = (T.gr.H x * T.U x) *ᵥ 0 := by
    simpa [← mulVec_mulVec, (kernel m).2 mem] using H_mulVec_eq_of_intertwines hL eq
  exact (kernel C).1 (mulVec_injective_of_isUnit ((T.gr.posDef x).isUnit.mul (T.isUnit x)) image)
theorem exists_invariant_sub_mem {v : ι → ℝ} {W : Submodule ℝ (ι → ℝ)}
    (moves : ∀ γ, R.ρ γ *ᵥ v - v ∈ W) : ∃ a, (∀ γ, R.ρ γ *ᵥ a = a) ∧ v - a ∈ W := by
  obtain ⟨x⟩ : Nonempty p.Y := inferInstance
  let N := span ℝ (range (R.ρ · *ᵥ v - v))
  have mem (γ) : R.ρ γ *ᵥ v - v ∈ N := subset_span ⟨γ, rfl⟩
  have stable (γ) : N ≤ N.comap (R.ρ γ).mulVecLin := span_le.2 <| range_subset_iff.2 fun δ => by
    simpa [mulVec_sub] using sub_mem (mem (γ * δ)) (mem γ)
  have keeps (y) : N ≤ N.comap ((R.H x)⁻¹ * R.H y).mulVecLin :=
    span_le.2 <| range_subset_iff.2 fun δ => by
      simpa [← range_comp', ← mulVec_mulVec, sub_mulVec] using apply_mem_span_image_of_mem_span
        ((mulVecBilin ℝ ℝ).flip v) (R.inv_H_mul_H_mul_mem_span x y (subset_span ⟨δ, rfl⟩))
  have compl : IsCompl N ((R.H x).perp N) := ((R.posDef x).nondegenerateOn N).isCompl
  obtain ⟨l, a, hl, ha, eq⟩ := codisjoint_iff_exists_add_eq.1 compl.codisjoint v
  have orthogonal (y w) (hw : w ∈ N) : w ⬝ᵥ R.H y *ᵥ a = 0 := by
    simpa [(R.posDef _).isHermitian.isSymm.dotProduct_mulVec_comm (y := a)] using
      mem_perp.1 ha _ (keeps y hw)
  have moved (γ) : R.ρ γ *ᵥ a - a ∈ N := by
    simpa [← eq, mulVec_add, add_sub_add_comm] using sub_mem (mem γ) (sub_mem (stable γ hl) hl)
  have perp (γ) : R.ρ γ *ᵥ a ∈ (R.H x).perp N := mem_perp.2 fun w hw => by
    simpa [← map_mul, ← R.dotProduct_H_smul γ] using orthogonal (γ⁻¹ • x) _ (stable γ⁻¹ hw)
  have le : N ≤ W := span_le.2 (range_subset_iff.2 moves)
  refine ⟨a, fun γ => sub_eq_zero.1 ?_, by simpa [← eq] using le hl⟩
  exact disjoint_def.1 compl.disjoint _ (moved γ) (sub_mem (perp γ) ha)
theorem smul_sub_mem_of_equivariant {y : p.Y → ι → ℝ}
    (equivariant : ∀ γ x, R.ρ γ *ᵥ y x = y (γ • x)) {T : G}
    {W : Submodule ℝ (ι → ℝ)} (constant : ∀ x x', y (T • x) - y x - (y (T • x') - y x') ∈ W)
    (x : p.Y) :
    y (T • x) - y x ∈ W := by
  have moves (γ) : R.ρ γ *ᵥ y x - y x ∈ W.comap ((R.ρ T).mulVecLin - .id) := by
    simpa [mulVec_sub, equivariant, sub_sub_sub_comm] using constant (γ • x) x
  obtain ⟨Z, invariant, mem⟩ := R.exists_invariant_sub_mem moves
  simpa [mulVec_sub, equivariant, invariant] using mem
theorem K_smul_sub_mem (equivariant : ∀ γ x, R.K (γ • x) * R.ρ γ = R.ρ γ * R.K x) {T : G}
    {W : Submodule ℝ (Matrix ι ι ℝ)}
    (constant : ∀ x x', R.K (T • x) - R.K x - (R.K (T • x') - R.K x') ∈ W) (x : p.Y) :
    R.K (T • x) - R.K x ∈ W := by
  have acts (γ x) : (R.hom R).ρ γ *ᵥ vec (R.K x) = vec (R.K (γ • x)) :=
    MonoidHom.onMatrices_mulVec_vec_of_mul_eq (equivariant γ x).symm
  have mem_iff (z) : vec z ∈ W.map (vecEquiv ι ℝ).toLinearMap ↔ z ∈ W :=
    (vecEquiv ι ℝ).injective.mem_set_image
  simp only [← mem_iff, vec_sub] at constant ⊢
  exact (R.hom R).smul_sub_mem_of_equivariant acts constant x
end HodgeLocalSystem
end UniversalCover
end

-- Lib.Theta.LineBundle.Space
section
open Complex Matrix Module Heisenberg TorusFourier
open scoped FourierTransform Kronecker Real
noncomputable section
theorem continuous_elim_self {κ : Type} : Continuous fun t : κ → ℝ => t ⊕ᵥ t :=
  continuous_pi fun s => by cases s <;> exact continuous_apply _
namespace IsRiemannForm
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
  (hE : IsRiemannForm j E) {h : (κ ⊕ κ → ℝ) → ℂ}
include hE
theorem eq_zero_of_forall_diagonal {F} (hh : IsHolomorphicSection (fromBlocks j 0 0 (-j)) F h)
    (zero : ∀ t : κ → ℝ, h (t ⊕ᵥ t) = 0) : h = 0 := funext fun x => by
  let m := (2⁻¹ : ℝ) • (x ∘ .inl + x ∘ .inr)
  let w := (2⁻¹ : ℝ) • j *ᵥ (x ∘ .inr - x ∘ .inl)
  have point : x = m ⊕ᵥ m + (fromBlocks j 0 0 (-j)) *ᵥ (w ⊕ᵥ w) := by
    ext (i | i) <;> simp [m, w, fromBlocks_mulVec, neg_mulVec, mulVec_smul, hE.mul_self] <;> ring
  have line (s : ℝ) : m ⊕ᵥ m + s • (w ⊕ᵥ w) = (m + s • w) ⊕ᵥ (m + s • w) := by
    ext (i | i) <;> rfl
  rw [point]
  exact hh.apply_add_mulVec_eq_zero fun s => (congrArg h (line s)).trans (zero _)
theorem eq_zero_of_coeff_diagonal (hh : h ∈ thetaFunctions (fromBlocks j 0 0 (-j)) (fromBlocks E 0 0 (-E)))
    (coeff_eq_zero : ∀ r : (κ → ℤ) ⧸ E.mulVecLin.range, coeff (fun t => h (t ⊕ᵥ t)) r.out = 0) :
    h = 0 := by
  let v (t : κ → ℝ) := t ⊕ᵥ t
  have cv : Continuous v := continuous_elim_self
  let T (y) := twistedTranslation (fromBlocks E 0 0 (-E)) y h
  let c (n x) := coeff (fun t => T (v t) x) n
  have continuous := hh.1.continuous
  have component (n) : IsHolomorphicSection (fromBlocks j 0 0 (-j)) (fromBlocks E 0 0 (-E)) (c n) := by
    refine .setIntegral isCompact_Icc ?_ fun t => (hh.1.twistedTranslation _).smul _
    simp only [Function.uncurry_def, T, twistedTranslation_apply, bilinForm_apply]
    fun_prop
  let F (t) := h (v t)
  have along (t s) : T (v t) (v s) = F (t + s) := by
    simp [T, twistedTranslation_apply, bilinForm_apply, F, v, fromBlocks_map, fromBlocks_mulVec,
      Matrix.map_neg, neg_mulVec, ← Sum.elim_add_add, add_comm]
  have periodic : IsPeriodic F := fun m t => by
    rw [add_comm, ← along]
    simpa [T, F, v, Sum.comp_elim] using congrFun (hh.2 (m ⊕ᵥ m)) (v t)
  have vanishes (n) (zero : coeff F n = 0) : c n = 0 :=
    hE.eq_zero_of_forall_diagonal (component n) fun s =>
      calc c n (v s) = coeff (fun t => F (t + s)) n := by simp only [c, along]
        _ = 0 := by rw [periodic.coeff_comp_add, zero, mul_zero]
  have across (m : κ → ℤ) (t) : T (v t) ((↑) ∘ (m ⊕ᵥ 0)) = 𝐞 (∑ i, (E *ᵥ m) i * t i) * F t := by
    have skew : (fromBlocks E 0 0 (-E))ᵀ = -(fromBlocks E 0 0 (-E)) := (hE.fromBlocks hE.neg).transpose_eq
    have form : bilinForm (fromBlocks E 0 0 (-E)) (v t) ((↑) ∘ (m ⊕ᵥ 0)) = ∑ i, (E *ᵥ m) i * t i := by
      simp [bilinForm_apply, ← intCast_comp_mulVec, v, fromBlocks_mulVec, dotProduct, mul_comm]
    simp only [T, twistedTranslation_swap skew (v t), hh.2, form]
    simp [F, Real.fourierChar_apply, mul_comm, mul_assoc]
  have period (n m) : c n ((↑) ∘ (m ⊕ᵥ 0)) = coeff F (n - E *ᵥ m) := by
    simp [c, coeff, across, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_mul,
      Finset.sum_sub_distrib, neg_add_eq_sub]
  have all (n) : coeff F n = 0 := by
    let r := E.mulVecLin.range.mkQ n
    obtain ⟨m, eq : E *ᵥ m = r.out - n⟩ := (Submodule.Quotient.eq _).1 r.out_eq
    rw [← sub_sub_cancel r.out n, ← eq, ← period, vanishes _ (coeff_eq_zero r), Pi.zero_apply]
  exact hE.eq_zero_of_forall_diagonal hh.1 fun t =>
    (periodic.eq_coeff_zero (continuous.comp cv) (fun n _ => all n) t).trans (all 0)
theorem card_sq_le_natAbs_det {α : Type} {f : α → thetaFunctions j E}
    (independent : LinearIndependent ℂ f) : Nat.card α ^ 2 ≤ E.det.natAbs := by
  cases fintypeOrInfinite α
  case inr => simp
  let Q := (κ → ℤ) ⧸ E.mulVecLin.range
  have index : Nat.card Q = E.det.natAbs := natCard_quotient_range_mulVecLin hE.det_ne_zero
  have := Nat.finite_of_card_ne_zero (index.trans_ne (Int.natAbs_ne_zero.2 hE.det_ne_zero))
  have := Fintype.ofFinite Q
  let L : thetaFunctions (fromBlocks j 0 0 (-j)) (fromBlocks E 0 0 (-E)) →ₗ[ℂ] Q → ℂ :=
    { toFun h r := coeff (fun t => h.1 (t ⊕ᵥ t)) r.out
      map_add' h h' := funext fun r => coeff_add (h.2.1.continuous.comp continuous_elim_self)
        (h'.2.1.continuous.comp continuous_elim_self) _
      map_smul' a h := funext fun r => coeff_smul a _ _ }
  have injective : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun h zero =>
    Subtype.ext (hE.eq_zero_of_coeff_diagonal h.2 (congrFun zero))
  let P (a : α × α) : thetaFunctions (fromBlocks j 0 0 (-j)) (fromBlocks E 0 0 (-E)) :=
    ⟨_, mul_mem_thetaFunctions_fromBlocks (f a.1).2 (star_mem_thetaFunctions (f a.2).2)⟩
  classical
  let A (x : α → κ → ℝ) := of fun a b => (f a).1 (x b)
  obtain ⟨x, det_ne : (A x).det ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1
    (independent.map' _ (Submodule.ker_subtype _))
  have kronecker : (A x ⊗ₖ (A x)ᴴᵀ).det ≠ 0 := by simp [det_kronecker, det_ne]
  have products : LinearIndependent ℂ P := .of_comp (Submodule.subtype _)
    (linearIndependent_iff_exists_det_ne_zero.2 ⟨fun b => x b.1 ⊕ᵥ x b.2, kronecker⟩)
  simpa [sq, ← index] using (products.map' L injective).fintype_card_le_finrank
theorem rank_thetaFunctions_le {n : ℕ} (le : E.det.natAbs ≤ n ^ 2) :
    Module.rank ℂ (thetaFunctions j E) ≤ n :=
  rank_le fun s independent => (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
    le_trans (by simpa using hE.card_sq_le_natAbs_det independent) le
end IsRiemannForm
variable {ι : Type} [Fintype ι]
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable (τ : SiegelSpace ι) {M k : ℕ} {f : (ι ⊕ ι → ℝ) → ℂ}
theorem SiegelSpace.one_le_of_norm_theta_le {B : ℝ} (le : ∀ x, ‖τ.theta x 0‖ ≤ B) : 1 ≤ B := by
  let c : (ι → ℤ) → ℂ := τ.thetaTerm 0 0
  have series (t : ι → ℝ) : HasSum (fun n ↦ c n * 𝐞 (∑ i, n i * t i)) (τ.theta (0 ⊕ᵥ t) 0) := by
    simpa [theta_elim_eq_mul_tsum]
      using (Summable.of_norm (by simpa using (τ.summable_thetaTerm ..).norm)).hasSum
  have coeff_le : ‖c 0‖ ≤ B :=
    norm_le_of_hasSum Function.injective_id (fun t ↦ ⟨_, series t, le _⟩) 0
  simpa [c, thetaTerm] using coeff_le
variable [DecidableEq ι]
theorem SiegelSpace.unitaryTheta_ne_zero (c : ι ⊕ ι → ℝ) : τ.unitaryTheta c ≠ 0 := by
  rw [unitaryTheta_eq_twistedTranslation, ne_eq, twistedTranslation_eq_zero_iff]
  exact fun null ↦ (τ.one_le_of_norm_theta_le (by simp [congrFun null])).not_gt one_pos
theorem SiegelSpace.thetaBasis_ne_zero [NeZero M] (c) : (τ.thetaBasis M · c) ≠ 0 := fun zero =>
  τ.unitaryTheta_ne_zero c.toReal <| funext <| (nsmul_surjective M).forall.2 (congrFun zero)
open MeasureTheory SeveralVariables in
theorem SiegelSpace.exists_unitaryTheta_add_ne_zero (c d x : ι ⊕ ι → ℝ) :
    ∃ a, τ.unitaryTheta c (a + x) ≠ 0 ∧ τ.unitaryTheta d (a - x) ≠ 0 := by
  have nonzero (c x) : ∀ᵐ a, τ.unitaryTheta c (a + x) ≠ 0 :=
    (measurePreserving_add_right volume x).quasiMeasurePreserving.ae <|
      (ae_eq_zero_of_apply_eq_zero (τ.analyticAt_unitaryTheta c)).mono
        fun _ zero => mt zero (τ.unitaryTheta_ne_zero c)
  simpa only [sub_eq_add_neg] using ((nonzero c x).and (nonzero d (-x))).exists
theorem SiegelSpace.rank_thetaSpace_le [NeZero k] :
    Module.rank ℂ (τ.thetaSpace k) ≤ (k ^ Fintype.card ι : ℕ) := by
  refine (τ.isRiemannForm_neg_J.nsmul (NeZero.ne k)).rank_thetaFunctions_le ?_
  rw [natAbs_det_nsmul]
  simp [det_neg, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 (isUnit_det_J ι ℤ), pow_add, sq]
instance [NeZero k] : FiniteDimensional ℂ (τ.thetaSpace k) :=
  rank_lt_aleph0_iff.1 (τ.rank_thetaSpace_le.trans_lt Cardinal.natCast_lt_aleph0)
theorem SiegelSpace.finrank_thetaSpace_le [NeZero k] :
    Module.finrank ℂ (τ.thetaSpace k) ≤ k ^ Fintype.card ι :=
  finrank_le_of_rank_le τ.rank_thetaSpace_le
theorem Module.End.smul_eq_sum_trace_smul {α V : Type*} [Fintype α] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (le : finrank ℂ V ≤ n)
    (card : Fintype.card α = n * n) {S T : α → End ℂ V} (inverse : ∀ a, S a * T a = 1)
    (orthogonal : Pairwise fun a b => (S a * T b).trace ℂ V = 0) (A : End ℂ V) :
    (n : ℂ) • A = ∑ a, (S a * A).trace ℂ V • T a := by
  nontriviality V
  have coefficient (c : α → ℂ) (a) : (S a * ∑ b, c b • T b).trace ℂ V = finrank ℂ V * c a := by
    rw [Finset.mul_sum, map_sum, Fintype.sum_eq_single a fun b ne => by simp [orthogonal ne.symm]]
    simp [inverse, mul_comm]
  have independent : LinearIndependent ℂ T := Fintype.linearIndependent_iff.2 fun c zero a => by
    simpa [zero, finrank_pos.ne'] using coefficient c a
  have dim : finrank ℂ V = n := le.antisymm <| Nat.mul_self_le_mul_self_iff.1 <| by
    simpa [card, finrank_linearMap] using independent.fintype_card_le_finrank
  obtain ⟨c, rfl⟩ : ∃ c : α → ℂ, ∑ b, c b • T b = A :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((independent.span_eq_top_of_card_eq_finrank'
      (by simp [finrank_linearMap, dim, card])).ge trivial)
  simp [coefficient, dim, Finset.smul_sum, mul_smul]
variable {τ}
theorem SiegelSpace.smul_eq_sum_twistedTranslation [NeZero k] (hf : f ∈ τ.thetaSpace k) {h}
    (hh : h ∈ τ.thetaSpace k) (y) : (k ^ Fintype.card ι * f y) • h = ∑ c : ThetaChar ι k,
      twistedTranslation (k • -J ι ℤ) (-c.toReal) h y •
        twistedTranslation (k • -J ι ℤ) c.toReal f := by
  set V := τ.thetaSpace k
  set R := twistedTranslation (k • -J ι ℤ)
  have skew := (τ.isRiemannForm_neg_J.nsmul (NeZero.ne k)).transpose_eq
  let p : (ι ⊕ ι → ℤ) →+ (ι ⊕ ι → ℝ) := .mk' (fun l s => l s / k) (by simp [funext_iff, add_div])
  let T (l) : End ℂ V := (R (p l)).restrict fun _ hg => torsionTranslation_mem l hg (by simp)
  have inverse (l) : T (-l) * T l = 1 := LinearMap.ext fun _ => Subtype.ext <| by
    simpa only [← map_neg p] using! twistedTranslation_neg_twistedTranslation skew (p l)
  have traceless (l t) (ne : (l t : ZMod k) ≠ 0) : (T l).trace ℂ V = 0 := by
    let r := -J ι ℤ t
    have form : bilinForm (k • -J ι ℤ) (p l) (p r) = l t / k := (bilinForm_div ..).trans <| by
      rw [← bilinForm_neg_J_row l t, bilinForm_apply, mul_div_mul_left _ _ (NeZero.ne _)]
      rfl
    have comm : T r * T l = ZMod.stdAddChar (l t : ZMod k) • (T l * T r) := by
      refine LinearMap.ext fun _ => Subtype.ext ((twistedTranslation_comm skew ..).trans ?_)
      rw [form, ZMod.stdAddChar_coe, mul_div_assoc, mul_comm]
      norm_cast
    have same : (T l).trace ℂ V = ZMod.stdAddChar (l t : ZMod k) * (T l).trace ℂ V := by
      simpa [← mul_assoc, inverse r, LinearMap.trace_mul_cycle ℂ _ (T l),
        mul_eq_one_comm.1 (inverse r)] using congr((T (-r) * $comm).trace ℂ V)
    exact eq_zero_of_mul_eq_self_left (by simpa using ZMod.injective_stdAddChar.ne ne) same.symm
  let l (c : ThetaChar ι k) (s) : ℤ := (c s).val
  have orthogonal : Pairwise fun c d => (T (-l c) * T (l d)).trace ℂ V = 0 := fun c d ne => by
    obtain ⟨t, ne⟩ := Function.ne_iff.1 ne
    obtain ⟨κ, law⟩ : ∃ κ : ℂ, T (-l c) * T (l d) = κ • T (-l c + l d) :=
      ⟨_, LinearMap.ext fun _ => Subtype.ext <| by
        simpa only [← map_add p] using! twistedTranslation_twistedTranslation (p (-l c)) (p (l d))⟩
    rw [law, map_smul, traceless _ t (by simpa [l, neg_add_eq_zero]), smul_zero]
  let φ : V →ₗ[ℂ] ℂ := .proj y ∘ₗ V.subtype
  let A : End ℂ V := φ.smulRight ⟨h, hh⟩
  have trace (l) : (T l * A).trace ℂ V = R (p l) h y :=
    (LinearMap.trace_mul_comm ..).trans ((φ ∘ₗ T l).trace_smulRight _)
  have expansion : (k ^ Fintype.card ι : ℂ) • A = ∑ c, R (-p (l c)) h y • T (l c) := by
    simpa only [← map_neg p, ← trace, Nat.cast_pow] using End.smul_eq_sum_trace_smul
      τ.finrank_thetaSpace_le (by simp [pow_add]) (inverse <| l ·) orthogonal A
  simpa [A, mul_smul] using! congr(($expansion ⟨f, hf⟩).1)
theorem SiegelSpace.thetaSpace_le_span_torsionTranslation [NeZero k] (hf : f ∈ τ.thetaSpace k) (ne : f ≠ 0) :
    τ.thetaSpace k ≤ .span ℂ (.range (torsionTranslation k · (-J ι ℤ) f)) := fun h hh => by
  obtain ⟨y, value_ne : f y ≠ 0⟩ := Function.ne_iff.1 ne
  have factor_ne : (k : ℂ) ^ Fintype.card ι * f y ≠ 0 := by simp [value_ne, NeZero.ne]
  rw [← Submodule.smul_mem_iff _ factor_ne, smul_eq_sum_twistedTranslation hf hh]
  exact Submodule.sum_smul_mem _ _ fun c _ => Submodule.subset_span ⟨fun s => (c s).val, rfl⟩
variable [NeZero M] (even : Even M)
include even
theorem SiegelSpace.span_thetaBasis : Submodule.span ℂ (Set.range fun c => (τ.thetaBasis M · c)) = (τ.thetaSpace (M ^ 2)) := by
  have mem := τ.thetaBasis_mem_thetaFunctions even
  refine (Submodule.span_le.2 (Set.range_subset_iff.2 mem)).antisymm <|
    (thetaSpace_le_span_torsionTranslation (mem 0) (τ.thetaBasis_ne_zero 0)).trans <|
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun b => ?_
  obtain ⟨k, translate⟩ := τ.exists_torsionTranslation_thetaBasis_eq (M := M) b 0
  rw [translate]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
theorem SiegelSpace.exists_eq_sum_thetaBasis (hf : f ∈ (τ.thetaSpace (M ^ 2))) :
    ∃ α : ThetaChar ι M → ℂ, ∀ x, f x = α ⬝ᵥ τ.thetaBasis M x := by
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((span_thetaBasis even).ge hf)
  exact ⟨α, by simp [dotProduct]⟩
theorem SiegelSpace.exists_eq_smul_thetaBasis (hf : f ∈ (τ.thetaSpace (M ^ 2))) {c : ThetaChar ι M}
    (eigen : ∀ t, (torsionTranslation (M ^ 2) (M • -J ι ℤ t) (-J ι ℤ)) f = ZMod.stdAddChar (c t) • f) :
    ∃ κ : ℂ, f = κ • (τ.thetaBasis M · c) := by
  let S (t) (a : ZMod M) := (torsionTranslation (M ^ 2) (M • -J ι ℤ t) (-J ι ℤ)).eigenspace (ZMod.stdAddChar a)
  let W (b : ThetaChar ι M) := ⨅ t, S t (b t)
  have independent : iSupIndep W :=
    .iInf S fun _ => (End.eigenspaces_iSupIndep _).comp ZMod.injective_stdAddChar
  have mem_iff {g b} : g ∈ W b ↔ ∀ t, (torsionTranslation (M ^ 2) (M • -J ι ℤ t) (-J ι ℤ)) g = ZMod.stdAddChar (b t) • g := by
    simp only [W, S, Submodule.mem_iInf, End.mem_eigenspace_iff]
  have le (b) : ℂ ∙ (τ.thetaBasis M · b) ≤ W b :=
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_iff.2 (τ.torsionTranslation_row_thetaBasis · b))
  have line : (τ.thetaSpace (M ^ 2)) ⊓ W c = ℂ ∙ (τ.thetaBasis M · c) := by
    rw [← span_thetaBasis even, Submodule.span_range_eq_iSup, iSup_split_single _ c,
      sup_inf_assoc_of_le _ (le c),
      ((independent c).mono_right (iSup₂_mono fun b _ => le b)).symm.eq_bot, sup_bot_eq]
  exact (Submodule.mem_span_singleton.1 (line.le ⟨hf, mem_iff.2 eigen⟩)).imp fun _ => .symm
end
end
end

-- Lib.Theta.LineBundle.Schwarz
section
open Complex hiding normSq
open Matrix SeveralVariables
open scoped Real
noncomputable section
namespace Heisenberg
variable {ι : Type} [Fintype ι] {E : Matrix ι ι ℤ} {j : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
variable {y w : ι → ℝ} {β : ℝ}
theorem mul_normSq_le_normSq_velocity {α : Type} [Fintype α] {g : (ι → ℝ) → α → ℂ} {v : α → ℂ}
    (hg : ∀ a, IsHolomorphicSection j E (g · a)) (least : ∀ p, normSq (g 0) ≤ normSq (g p))
    (hv : ∀ a, HasDerivAt (fun t : ℝ => g (t • w) a) (v a) 0) :
    π * bilinForm E (j *ᵥ w) w * normSq (g 0) ≤ normSq v := by
  set Q := bilinForm E (j *ᵥ w) w
  let G (t a) := onLine j E w (g · a) t
  have analytic : AnalyticAt ℂ G 0 := .pi fun a => by
    simpa using ((hg a).entire 0 w).analyticAt 0
  have velocity : deriv G 0 = v := funext fun a =>
    ((hasDerivAt_pi.1 analytic.differentiableAt.hasDerivAt a).comp_ofReal (z := 0)).unique
      (by simpa [G, onLine_ofReal] using hv a)
  let χ (y : ℝ) := normSq (g 0) * (2 * (π * y ^ 2 * Q) + 1)
  have above (t : ℂ) : χ t.im ≤ normSq (G t) := calc
    _ ≤ normSq (g (t.re • w + t.im • j *ᵥ w)) * Real.exp (2 * (π * t.im ^ 2 * Q)) := by
      grw [← least, ← Real.add_one_le_exp]
      exact normSq_nonneg _
    _ = _ := by simp [normSq, G, norm_onLine, mul_pow, Finset.sum_mul, Q, ← Real.exp_nat_mul]
  have min : IsLocalMin (fun t ↦ normSq (G t) - χ (imCLM t)) 0 :=
    .of_forall fun t ↦ by simpa [χ, normSq, G, norm_onLine] using above t
  have parabola : leviFormDiag (fun t => χ (imCLM t)) 0 1 = π * Q * normSq (g 0) := by
    rw [leviFormDiag_comp_left (by fun_prop) imCLM.contDiff.contDiffAt]
    simp [χ]
    ring
  have smooth := analytic.contDiffAt_normSq (n := 2)
  rw [← sub_nonneg]
  calc 0 ≤ leviFormDiag (fun t ↦ normSq (G t) - χ (imCLM t)) 0 1 :=
        leviFormDiag_nonneg_of_isLocalMin (smooth.sub (by fun_prop)) min 1
    _ = _ := by
        rw [leviFormDiag_sub smooth (by fun_prop), parabola, leviFormDiag_normSq analytic]
        simp [velocity]
variable (hf : IsHolomorphicSection j E f)
include hf
theorem IsHolomorphicSection.norm_twistedTranslation_sub_le (le : ∀ x, ‖f x‖ ≤ β)
    (short : bilinForm E (j *ᵥ w) w ≤ 1 / 256)
    (y : ι → ℝ) : ‖Heisenberg.twistedTranslation E y f w - f y‖ ≤ β / 2 := by
  let F := onLine j E w (Heisenberg.twistedTranslation E y f)
  have β_nonneg : 0 ≤ β := (norm_nonneg _).trans (le 0)
  have norm_F {z : ℂ} (hz : ‖z‖ ≤ 8) : ‖F z‖ ≤ β * 3 := by
    have im_le : z.im ^ 2 ≤ 8 ^ 2 := by grw [← sq_abs, abs_im_le_norm, hz]
    grw [norm_onLine, norm_twistedTranslation, le, short, im_le, Real.pi_le_four,
      ← Real.exp_one_lt_three]
    norm_num
  have F_zero : F 0 = f y := by simp [F, onLine, twistedTranslation_apply]
  have F_one : F 1 = Heisenberg.twistedTranslation E y f w := by simp [F, onLine]
  have schwarz : dist (F 1) (F 0) ≤ 4 * β / 8 * dist (1 : ℂ) 0 :=
    dist_le_div_mul_dist_of_mapsTo_ball (hf.entire y w).differentiableOn
      (fun z hz => mem_closedBall_iff_norm.2 <| by
        grw [norm_sub_le, F_zero, le, norm_F (mem_ball_zero_iff.1 hz).le]
        linarith) (by simp)
  rw [F_zero, F_one, dist_eq_norm, dist_zero_right, norm_one] at schwarz
  linarith
theorem IsHolomorphicSection.exists_add_twistedTranslate_peak (skew : Eᵀ = -E)
    (largest : ∀ x, ‖f x‖ ≤ ‖f y‖) (short : bilinForm E (j *ᵥ w) w ≤ 1 / 256) :
    ∃ a : ℂ, 3 * (‖f y‖ / 2) ≤ ‖a * Heisenberg.twistedTranslation E w f y + f y‖ ∧
      ∀ x (n : ℤ), bilinForm E (y - x) w = n + 1 / 2 →
        ‖a * Heisenberg.twistedTranslation E w f x + f x‖ ≤ ‖f y‖ / 2 := by
  set T := Heisenberg.twistedTranslation E w f
  let c (x) := exp (bilinForm E x w * (2 * π * I))
  have close (x) : ‖c x * T x - f x‖ ≤ ‖f y‖ / 2 :=
    twistedTranslation_swap skew x w ▸ hf.norm_twistedTranslation_sub_le largest short x
  refine ⟨c y, ?_, fun x n half => ?_⟩
  · have triangle :=
      calc 2 * ‖f y‖ = ‖c y * T y + f y - (c y * T y - f y)‖ := by simp [← two_mul]
        _ ≤ ‖c y * T y + f y‖ + ‖f y‖ / 2 := by grw [norm_sub_le, close]
    linarith
  · have opposite : c y = -c x := by
      have form_eq : bilinForm E y w = bilinForm E x w + (n + 1 / 2) := by
        rw [← half]
        simp
      simp [c, form_eq, add_mul, exp_add, ← mul_assoc (2⁻¹ : ℂ)]
    simpa [opposite, neg_add_eq_sub, norm_sub_rev] using close x
end Heisenberg
end
end

-- Lib.Lie.Nilpotent.Engel
section
open Matrix Submodule
namespace Submodule
variable {R 𝔤 : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]
def engelFlag (N : Submodule R 𝔤) (k : ℤ) : Submodule R 𝔤 := N.transporter^[k.toNat] ⊥
variable {N : Submodule R 𝔤} {x : 𝔤}
theorem mem_engelFlag_succ {k : ℕ} : x ∈ N.engelFlag (k + 1) ↔ ∀ a ∈ N, ⁅a, x⁆ ∈ N.engelFlag k := by
  simp [engelFlag, Function.iterate_succ_apply', mem_transporter]
theorem engelFlag_of_nonpos {k : ℤ} (nonpos : k ≤ 0 := by omega) : N.engelFlag k = ⊥ := by
  simp [engelFlag, Int.toNat_of_nonpos nonpos]
theorem monotone_engelFlag : Monotone N.engelFlag := fun _ _ le ↦
  Monotone.monotone_iterate_of_le_map (fun _ _ ↦ transporter_mono le_rfl) bot_le
    (Int.toNat_le_toNat le)
end Submodule
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
def engelLowering (N : Submodule K (Fin n → K)) (j : ℤ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ k, ∀ v ∈ N.engelFlag (k + j), M *ᵥ v ∈ N.engelFlag k}; add_mem' hM hM' k v hv := by simpa [add_mulVec] using add_mem (hM k v hv) (hM' k v hv)
  zero_mem' := by simp
  smul_mem' c _ hM k v hv := by simpa [smul_mulVec] using smul_mem _ c (hM k v hv)
abbrev engelFiltration (N : Submodule K (Fin n → K)) (j : ℤ) : Submodule K (Fin n → K) :=
  (L.engelLowering N j).comap (L.ad K)
section Filtration
variable {L} {N : Submodule K (Fin n → K)} {i j : ℤ}
theorem mul_mem_engelLowering {M M'} (hM : M ∈ L.engelLowering N i)
    (hM' : M' ∈ L.engelLowering N j) : M * M' ∈ L.engelLowering N (i + j) := fun k v hv ↦ by
  simpa using hM k _ (hM' (k + i) v (by rwa [add_assoc]))
theorem le_engelFiltration_one : N ≤ L.engelFiltration N 1 := by
  rintro a ha (k | k) v hv
  · exact mem_engelFlag_succ.1 hv a ha
  · simp_all [engelFlag_of_nonpos (k := .negSucc k + 1)]
theorem lie_mem_engelFiltration {a x} (ha : a ∈ N) (hx : x ∈ L.engelFiltration N j) :
    ⁅a, x⁆ ∈ L.engelFiltration N (j + 1) := by
  replace ha : a ∈ L.engelFiltration N 1 := le_engelFiltration_one ha
  rw [mem_comap, ad_lie]
  exact sub_mem
    (by simpa [add_comm] using mul_mem_engelLowering ha hx) (mul_mem_engelLowering hx ha)
theorem transporter_engelFiltration_le (nonpos : j ≤ 0) :
    N.transporter (L.engelFiltration N (j + 1)) ≤ L.engelFiltration N j := by
  intro x hx k v hv
  induction k generalizing v with
  | zero | pred =>
    rw [engelFlag_of_nonpos] at hv
    simp_all
  | succ k ih =>
    rw [add_right_comm] at hv
    refine mem_engelFlag_succ.2 fun a ha ↦ ?_
    rw [ad_mulVec, leibniz_lie]
    exact add_mem (mem_transporter.1 hx a ha k v (by rwa [← add_assoc]))
      (ih _ (le_engelFiltration_one ha _ v hv))
theorem normalizer_le_engelFiltration_zero : N.normalizer ≤ L.engelFiltration N 0 :=
  (transporter_engelFiltration_le le_rfl).trans' (transporter_mono le_rfl le_engelFiltration_one)
end Filtration
structure IsNilSubalgebra (N : Submodule K (Fin n → K)) : Prop where
  isSubalgebra : N.IsSubalgebra
  isNilpotent : ∀ a ∈ N, IsNilpotent (L.ad K a)
namespace IsNilSubalgebra
variable {L} {N : Submodule K (Fin n → K)} {k : ℤ} (hN : L.IsNilSubalgebra N)
include hN
theorem le_of_transporter_inf_le {U W : Submodule K (Fin n → K)} (stable : N ≤ W.normalizer)
    (stops : N.transporter U ⊓ W ≤ U) : W ≤ U := by
  let 𝔫 := hN.isSubalgebra.toLieSubalgebra
  have engel : LieModule.IsNilpotent 𝔫 (Fin n → K) := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    exact fun a ↦ (hN.isNilpotent a.1 a.2).map toLinAlgEquiv'
  obtain ⟨m, top⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top K).1 engel
  have ascent (k : ℕ) : ∀ x ∈ W, x ∈ (⊥ : LieSubmodule K 𝔫 (Fin n → K)).ucs k → x ∈ U := by
    induction k with
    | zero => simp +contextual
    | succ k ih =>
      rw [LieSubmodule.ucs_succ]
      exact fun x hx mem ↦
        stops ⟨mem_transporter.2 fun a ha ↦ ih _ (stable ha x hx) (mem ⟨a, ha⟩), hx⟩
  exact fun x hx ↦ ascent m x hx (top.ge trivial)
theorem engelFlag_eq_top (le : n ≤ k := by omega) : N.engelFlag k = ⊤ := by
  let F := N.engelFlag
  obtain ⟨j, j_le, pause⟩ : ∃ j ≤ n, F (j + 1) ≤ F j := by
    simpa using exists_succ_le_of_monotone (F := (F ·)) (monotone_engelFlag.comp Nat.mono_cast)
  have top : ⊤ ≤ F j := hN.le_of_transporter_inf_le (fun _ _ _ _ ↦ trivial) fun x hx ↦
    pause (mem_engelFlag_succ.2 (mem_transporter.1 hx.1))
  exact top_unique (top.trans (monotone_engelFlag (by omega)))
theorem trace_eq_zero {M} (lowers : M ∈ L.engelLowering N 1) : M.trace = 0 :=
  (isNilpotent_trace_of_isNilpotent (isNilpotent_of_mulVec_mem (F := (N.engelFlag ·)) rfl
    (hN.engelFlag_eq_top le_rfl) (lowers ·))).eq_zero
theorem le_killingPerp_normalizer : N ≤ L.killingPerp N.normalizer :=
  fun _ ha ↦ mem_killingPerp.2 fun _ hb ↦ (dotProduct_killing_mulVec_eq_trace ..).trans <|
    hN.trace_eq_zero <| mul_mem_engelLowering
      (normalizer_le_engelFiltration_zero hb) (le_engelFiltration_one ha)
theorem exists_commutator_sub_smul_mem (O : ValuationSubring K) :
    ∃ δ ∈ O.toSubring.matrix, ∀ j, ∀ M ∈ L.engelLowering N j,
      δ * M - M * δ - (j : K) • M ∈ L.engelLowering N (j + 1) := by
  let F := N.engelFlag
  choose Q integral mem kills using fun k : ℕ ↦ O.exists_integral_projection_along (F k)
  let δ := ∑ k ∈ .range n, Q k
  have acts (k) (v) (hv : v ∈ F (k + 1)) : (k + 1) • v - δ *ᵥ v ∈ F k := by
    obtain k | k := k
    case negSucc => simp_all [F, engelFlag_of_nonpos (k := .negSucc k + 1)]
    obtain le | lt := le_or_gt n k
    · exact (hN.engelFlag_eq_top (by grind)).ge trivial
    have early (i) (small : i ∈ Finset.range (k + 1)) : v - Q i *ᵥ v ∈ F k :=
      monotone_engelFlag (by grind) (mem i v)
    have late (i) (large : i ∉ Finset.range (k + 1)) : Q i *ᵥ v = 0 :=
      kills i v (monotone_engelFlag (by grind) hv)
    rw [sum_mulVec, ← Finset.sum_subset (Finset.range_mono lt) fun i _ ↦ late i]
    simpa [-zsmul_eq_mul, -nsmul_eq_mul, add_smul] using sum_mem early
  refine ⟨-δ, neg_mem (sum_mem fun k _ ↦ integral k), fun j M hM k v hv ↦ ?_⟩
  have expand : (-δ * M - M * -δ - (j : K) • M) *ᵥ v =
      (k + 1) • M *ᵥ v - δ *ᵥ M *ᵥ v - M *ᵥ ((k + j + 1) • v - δ *ᵥ v) := by
    simp [sub_mulVec, add_mulVec, smul_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, -zsmul_eq_mul]
    module
  rw [← add_assoc] at hv
  rw [expand]
  exact sub_mem (acts k _ (hM _ v (by rwa [add_right_comm]))) (hM k _ (acts _ v hv))
end IsNilSubalgebra
end LieLattice
end

-- Lib.Abelian.Torus.Rosati
section
open Matrix
noncomputable section
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {R : Type} [CommRing R]
def SiegelSpace.symplecticAdjoint : Matrix (ι' ⊕ ι') (ι ⊕ ι) R →ₗ[R] Matrix (ι ⊕ ι) (ι' ⊕ ι') R where
  toFun φ := -J ι R * φᵀ * J ι' R
  map_add' _ _ := by rw [transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
section Algebra
variable (a : Matrix (ι ⊕ ι) (ι'' ⊕ ι'') R) (c : Matrix (ι' ⊕ ι') (ι ⊕ ι) R)
theorem SiegelSpace.J_mul_symplecticAdjoint : J ι R * (SiegelSpace.symplecticAdjoint c) = cᵀ * J ι' R := by
  simp [symplecticAdjoint, ← Matrix.mul_assoc, J_squared]
variable {c} in
theorem SiegelSpace.symplecticAdjoint_eq_of_transpose_mul {d : Matrix (ι ⊕ ι) (ι' ⊕ ι') R}
    (adjoint : cᵀ * J ι' R = J ι R * d) : (SiegelSpace.symplecticAdjoint c) = d := by
  simpa [symplecticAdjoint, ← Matrix.mul_assoc, J_squared] using congr(-J ι R * $adjoint)
theorem SiegelSpace.transpose_mul_neg_J_mul : cᵀ * -J ι' R * c = -J ι R * ((SiegelSpace.symplecticAdjoint c) * c) := by
  simp [← Matrix.mul_assoc, J_mul_symplecticAdjoint]
theorem SiegelSpace.symplecticAdjoint_mul_self : (SiegelSpace.symplecticAdjoint c) * c = -J ι R * (cᵀ * J ι' R * c) := by
  simp [symplecticAdjoint, Matrix.mul_assoc]
theorem SiegelSpace.symplecticAdjoint_symplecticAdjoint : (SiegelSpace.symplecticAdjoint (SiegelSpace.symplecticAdjoint c)) = c := by
  simp [symplecticAdjoint, Matrix.mul_assoc, J_squared, ← Matrix.mul_assoc (J ι' R) (J ι' R)]
theorem SiegelSpace.symplecticAdjoint_mul : (SiegelSpace.symplecticAdjoint (c * a)) = (SiegelSpace.symplecticAdjoint a) * (SiegelSpace.symplecticAdjoint c) := by
  simp [symplecticAdjoint, Matrix.mul_assoc, ← Matrix.mul_assoc (J ι R) (J ι R), J_squared]
theorem SiegelSpace.symplecticAdjoint_one : (SiegelSpace.symplecticAdjoint (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R)) = 1 := by
  simp [symplecticAdjoint, J_squared]
theorem SiegelSpace.map_intCast_symplecticAdjoint (φ : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ) :
    (SiegelSpace.symplecticAdjoint φ).map ((↑) : ℤ → R) = (SiegelSpace.symplecticAdjoint (φ.map (↑))) := by
  simp [symplecticAdjoint, Matrix.map_neg, map_mul_intCast, transpose_map, map_intCast_J]
theorem SiegelSpace.commute_symplecticAdjoint {γ : symplecticGroup ι R} {z} (hz : Commute γ.1 z) :
    Commute γ.1 (SiegelSpace.symplecticAdjoint z) := by
  refine (Commute.units_inv_left_iff (u := (Submonoid.subtype _).toHomUnits γ)).1 ?_
  simpa only [symplecticAdjoint_mul] using! congr((SiegelSpace.symplecticAdjoint ($hz.eq))).symm
end Algebra
variable (τ : SiegelSpace ι) (τ' : SiegelSpace ι')
theorem SiegelSpace.symplecticAdjoint_complexStructure : (SiegelSpace.symplecticAdjoint τ.complexStructure) = -τ.complexStructure :=
  symplecticAdjoint_eq_of_transpose_mul (by rw [transpose_complexStructure_mul_J, mul_neg])
theorem SiegelSpace.transpose_mul_polarizationForm (a : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℝ) :
    aᵀ * τ'.polarizationForm =
      τ.polarizationForm * -(τ.complexStructure * (SiegelSpace.symplecticAdjoint a) * τ'.complexStructure) := by
  simp [polarizationForm, ← Matrix.mul_assoc, ← J_mul_symplecticAdjoint,
    mul_assoc _ τ.complexStructure, complexStructure_mul_self]
section Hom
variable {τ τ'} {φ : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ}
  (hφ : IsComplexTorusHom τ.complexStructure τ'.complexStructure φ)
include hφ
theorem IsComplexTorusHom.symplecticAdjoint :
    IsComplexTorusHom τ'.complexStructure τ.complexStructure (SiegelSpace.symplecticAdjoint φ) := by
  simpa [IsComplexTorusHom, map_intCast_symplecticAdjoint, symplecticAdjoint_mul,
    symplecticAdjoint_complexStructure] using congr((SiegelSpace.symplecticAdjoint ($hφ))).symm
theorem IsComplexTorusHom.transpose_mul_polarizationForm :
    (φ.map ((↑) : ℤ → ℝ))ᵀ * τ'.polarizationForm = τ.polarizationForm * (SiegelSpace.symplecticAdjoint φ).map ((↑) : ℤ → ℝ) := by
  rw [τ.transpose_mul_polarizationForm, ← map_intCast_symplecticAdjoint, hφ.symplecticAdjoint]
  simp [Matrix.mul_assoc, complexStructure_mul_self]
end Hom
theorem SiegelSpace.finite_setOf_isComplexTorusHom_trace_eq (n : ℤ) :
    {φ | IsComplexTorusHom τ.complexStructure τ'.complexStructure φ ∧
      ((SiegelSpace.symplecticAdjoint φ) * φ).trace = n}.Finite := by
  have posDef := τ'.posDef_polarizationForm
  refine (posDef.finite_setOf_int_form_mulVec_le τ.polarizationForm n).subset ?_
  rintro φ ⟨hφ, rfl⟩ v
  rw [trace_mul_comm]
  simpa [trace, Matrix.mul_apply] using τ.posDef_polarizationForm.form_mulVec_le_trace_mul
    posDef.posSemidef hφ.transpose_mul_polarizationForm v
end
end
end

-- Lib.Abelian.Theta.AppellHumbert
section
open Complex Filter Function Heisenberg Matrix Metric SeveralVariables Topology TorusFourier
open scoped ComplexConjugate ContDiff Real
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {z : ι → ℂ} {φ : (ι → ℂ) → ℝ}
namespace SeveralVariables
variable (e : (κ → ℝ) ≃L[ℝ] ι → ℂ)
noncomputable def leviEigenvalue (n : κ → ℤ) (v : ι → ℂ) : ℝ :=
  (π * ∑ i, n i * e.symm v i) ^ 2 + (π * ∑ i, n i * e.symm (I • v) i) ^ 2
variable {e}
theorem coeff_leviFormDiag {F : _ → ℂ} (hF : ContDiff ℝ ∞ F) (periodic : IsPeriodic (F ∘ e)) (v) :
    letI G := (leviFormDiag F · v) ∘ e
    Continuous G ∧ IsPeriodic G ∧ ∀ n, coeff G n = -leviEigenvalue e n v * coeff (F ∘ e) n := by
  let D (v) := (fderiv ℝ (fderiv ℝ F · v) · v) ∘ e
  have split : (leviFormDiag F · v) ∘ e = (4⁻¹ : ℂ) • (D v + D (I • v)) := by
    simp [funext_iff, D, leviFormDiag_apply,
      (hF.of_le (m := 2) (by simp)).contDiffAt.fderiv_directional]
  have twice (v n) :
      coeff (D v) n = (2 * π * I * (∑ i, n i * e.symm v i :)) ^ 2 * coeff (F ∘ e) n := by
    rw [(periodic.fderiv_apply v).coeff_fderiv (by fun_prop (disch := simp)),
      periodic.coeff_fderiv (hF.of_le (by simp)), ← mul_assoc, sq]
  have continuous (v) : Continuous (D v) := by fun_prop (disch := simp)
  have periods (v) : IsPeriodic (D v) := (periodic.fderiv_apply v).fderiv_apply v
  refine split ▸ ⟨by fun_prop, fun n ↦ ((periods _ n).add (periods _ n)).smul _, fun n ↦ ?_⟩
  rw [coeff_smul, coeff_add (continuous _) (continuous _), twice, twice]
  simp [leviEigenvalue, mul_pow]
  ring
theorem exists_add_leviFormDiag_eq {R : (ι → ℂ) → (ι → ℂ) → ℂ} (smooth : ∀ v, ContDiff ℝ ∞ (R v))
    (periodic : ∀ v, IsPeriodic (R v ∘ e))
    (comm : ∀ u v, (leviFormDiag (R v) · u) = (leviFormDiag (R u) · v)) :
    ∃ W, ContDiff ℝ ∞ W ∧ IsPeriodic (W ∘ e) ∧
      ∀ v z, R v z + leviFormDiag W z v = R v 0 + leviFormDiag W 0 v := by
  classical
  let r (v) := coeff (R v ∘ e)
  let σ := leviEigenvalue e
  let u (i) := e (Pi.single i 1)
  have divide (n) (ne : n ≠ 0) : ∃ c, (∀ v, r v n = σ n v * c) ∧ ‖c‖ ≤ ∑ i, ‖r (u i) n‖ := by
    obtain ⟨i, hi⟩ := ne_iff.1 ne
    have large : 1 ≤ σ n (u i) := by
      have one_le : (1 : ℝ) ≤ |(n i : ℝ)| := mod_cast Int.one_le_abs hi
      refine le_add_of_le_of_nonneg ((one_le_sq_iff_one_le_abs _).2 ?_) (sq_nonneg _)
      simp [u, Pi.single_apply, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    refine ⟨r (u i) n / σ n (u i), fun v ↦ ?_, ?_⟩
    · have swap := comm (u i) v
      rw [← mul_div_assoc, eq_div_iff (mod_cast (one_pos.trans_le large).ne'), mul_comm]
      simpa [coeff_leviFormDiag (smooth _) (periodic _)] using congr(coeff ($swap ∘ e) n)
    · grw [norm_div, norm_real, Real.norm_eq_abs, ← le_abs_self, ← large, div_one]
      exact Finset.single_le_sum (f := fun i ↦ ‖r (u i) n‖) (by simp) (by simp)
  choose! c c_eq c_le using divide
  have decay (k : ℕ) : Summable fun n ↦ ‖n‖ ^ k * ‖c n‖ := by
    refine (summable_sum (s := .univ) fun i _ ↦
      (periodic (u i)).summable_pow_mul_coeff (smooth _) k).of_norm_bounded_eventually ?_
    filter_upwards [eventually_cofinite_ne 0] with n ne
    grw [Real.norm_of_nonneg (by positivity), c_le n ne, Finset.mul_sum]
  obtain ⟨W, hW, invariant, rfl⟩ := exists_contDiff_coeff_eq e decay
  refine ⟨W, hW, invariant, fun v z ↦ ?_⟩
  obtain ⟨continuous, periods, coeff_eq⟩ := coeff_leviFormDiag hW invariant v
  let G := R v ∘ e + (leviFormDiag W · v) ∘ e
  have zero (n) (ne : n ≠ 0) : coeff G n = 0 := by
    rw [coeff_add (by fun_prop) continuous, coeff_eq, neg_mul, add_neg_eq_zero]
    exact c_eq n ne v
  have constant : ∀ x, G x = coeff G 0 := IsPeriodic.eq_coeff_zero
    (fun n ↦ (periodic v n).add (periods n)) (.add (by fun_prop) continuous) zero
  simpa [G] using (constant (e.symm z)).trans (constant 0).symm
theorem leviFormDiag_quadraticForm {Q : QuadraticForm ℝ (ι → ℂ)} (hQ : ∀ v, Q (I • v) = Q v) :
    ContDiff ℝ 2 Q ∧ ∀ x, leviFormDiag Q x = Q := by
  let S := Q.polarBilin.toContinuousBilinearMap
  refine ⟨by simpa [S] using show ContDiff ℝ 2 fun y ↦ S y y / 2 by fun_prop,
    fun x ↦ QuadraticMap.ext fun v ↦ ?_⟩
  simpa [S, hQ, ← add_mul, ← two_add_two_eq_four] using leviFormDiag_quadratic 0 0 S 0 x v
theorem exists_leviFormDiag_eq {ρ : (ι → ℂ) → QuadraticForm ℝ (ι → ℂ)}
    (periodic : IsPeriodic (ρ ∘ e))
    (potential : ∀ z, ∃ φ, ContDiffAt ℝ ω φ z ∧ ρ =ᶠ[𝓝 z] leviFormDiag φ) :
    ∃ (Q : QuadraticForm ℝ (ι → ℂ)) (w : _), (∀ v, Q (I • v) = Q v) ∧ IsPeriodic (w ∘ e) ∧
      ContDiff ℝ 2 (⇑Q - w) ∧ leviFormDiag (⇑Q - w) = ρ := by
  choose φ hφ eq using potential
  have near (v z) : (ρ · v) =ᶠ[𝓝 z] (leviFormDiag (φ z) · v) := (eq z).fun_comp (· v)
  have analytic (v) : ContDiff ℝ ω (ρ · v) := contDiff_iff_contDiffAt.2 fun z ↦
    (contDiffAt_leviFormDiag (hφ z) v).congr_of_eventuallyEq (near v z)
  let R (v) := ofRealCLM ∘ (ρ · v)
  have comm (u v) : (leviFormDiag (R v) · u) = (leviFormDiag (R u) · v) := by
    simp only [R, leviFormDiag_clm_comp _ ((analytic _).of_le le_top).contDiffAt,
      leviFormDiag_congr (near ..), leviFormDiag_comm (hφ _) u v]
  obtain ⟨W, hW, invariant, constant⟩ := exists_add_leviFormDiag_eq
    (fun v ↦ ofRealCLM.contDiff.comp ((analytic v).of_le le_top))
    (fun v n ↦ (periodic n).comp fun r ↦ ofReal (r v)) comm
  replace hW : ContDiff ℝ 2 W := hW.of_le (by simp)
  let w := reCLM ∘ W
  have hw := reCLM.contDiff.comp hW
  let Q := ρ 0 + leviFormDiag w 0
  have same (z v) : ρ z v + leviFormDiag w z v = Q v := by
    simpa [Q, R, w, leviFormDiag_clm_comp _ hW.contDiffAt, -reCLM_coe] using
      congrArg re (constant v z)
  have hQ (v) : Q (I • v) = Q v := by simp [Q, (eq 0).eq_of_nhds, leviFormDiag_smul_right]
  obtain ⟨smooth, levi⟩ := leviFormDiag_quadraticForm hQ
  refine ⟨Q, w, hQ, fun n ↦ (invariant n).comp re, smooth.sub hw, ?_⟩
  ext z v
  rw [Pi.sub_def, leviFormDiag_sub smooth.contDiffAt hw.contDiffAt, levi, ← same z, add_sub_cancel_right]
theorem exists_analyticAt_re_eq (hφ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 φ y ∧ leviFormDiag φ y = 0) :
    ∃ h : _ → ℂ, AnalyticAt ℂ h z ∧ ∀ y, (h y).re = φ y := by
  obtain ⟨r, pos, near⟩ := nhds_basis_ball.eventually_iff.1 hφ
  choose smooth zero using near
  let θ (y) := fderiv ℝ φ y ∘L (I • .id ℝ _)
  have slope (y) (hy : y ∈ ball z r) : HasFDerivAt θ _ y :=
    (smooth hy).differentiableAt_fderiv.hasFDerivAt.clm_comp (hasFDerivAt_const ..)
  have closed (y) (hy : y ∈ ball z r) (v w) : fderiv ℝ θ y v w = fderiv ℝ θ y w v := by
    have symm := ((smooth hy).isSymmSndFDerivAt (by simp)).eq
    have polar : fderiv ℝ θ y v w - fderiv ℝ θ y w v =
        2 * QuadraticMap.polar (leviFormDiag φ y) v (I • w) := by
      simp [QuadraticMap.polar, leviFormDiag_apply, (slope y hy).fderiv, smul_smul,
        symm (I • w) v, symm (I • v) w]
      ring
    simpa [zero hy, QuadraticMap.polar, sub_eq_zero] using polar
  obtain ⟨ψ, primitive : ∀ y ∈ ball z r, HasFDerivAt ψ (θ y) y⟩ :=
    (convex_ball ..).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
      (slope · · |>.differentiableAt.differentiableWithinAt) closed
  refine ⟨fun y ↦ φ y - I * ψ y, analyticAt_iff_eventually_differentiableAt.2 ?_, by simp⟩
  filter_upwards [ball_mem_nhds z pos] with y hy
  exact ((smooth hy).differentiableAt two_ne_zero).hasFDerivAt.differentiableAt_sub_I_mul
    (primitive y hy) fun _ ↦ rfl
variable {f q q' : (ι → ℂ) → α → ℂ} {u : (ι → ℂ) → ℂ}
variable (f q) in
structure IsLiftAt (z : ι → ℂ) : Prop where
  analyticAt : AnalyticAt ℂ q z
  ne : q z ≠ 0
  proportional : ∀ᶠ y in 𝓝 z, Proportional (f y) (q y)
namespace IsLiftAt
variable (hq : IsLiftAt f q z)
include hq
theorem eventually : ∀ᶠ y in 𝓝 z, IsLiftAt f q y := by
  filter_upwards [hq.analyticAt.eventually_analyticAt,
    hq.analyticAt.continuousAt.eventually_ne hq.ne, hq.proportional.eventually_nhds]
  exact fun _ ↦ .mk
theorem contDiffAt_logNorm {n} : ContDiffAt ℝ n (logNorm <| q ·) z :=
  (SeveralVariables.contDiffAt_logNorm hq.ne).comp z (hq.analyticAt.contDiffAt.restrict_scalars ℝ)
theorem smul (hu : AnalyticAt ℂ u z) (ne : u z ≠ 0) (eq : q' =ᶠ[𝓝 z] u • q) :
    IsLiftAt f q' z ∧ (logNorm <| q' ·) =ᶠ[𝓝 z] fun y ↦ Real.log ‖u y‖ + logNorm (q y) := by
  have unit := hu.continuousAt.eventually_ne ne
  refine ⟨⟨(hu.smul hq.analyticAt).congr eq.symm, by simp [eq.eq_of_nhds, ne, hq.ne], ?_⟩, ?_⟩
  · filter_upwards [hq.proportional, unit, eq] with y same ne eq using eq ▸ same.smul ne
  · filter_upwards [hq.eventually, unit, eq] with y hq ne eq
    simp [eq, logNorm_smul ne hq.ne]
variable (hq' : IsLiftAt f q' z)
include hq'
theorem exists_eventuallyEq_smul : ∃ u : _ → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ q' =ᶠ[𝓝 z] u • q := by
  obtain ⟨i, hi : q z i ≠ 0⟩ := Function.ne_iff.1 hq.ne
  have entry := analyticAt_pi_iff.1 hq.analyticAt i
  let u (y) := q' y i / q y i
  have eq : ∀ᶠ y in 𝓝 z, u y ≠ 0 ∧ q' y = u y • q y := by
    filter_upwards [entry.continuousAt.eventually_ne hi, hq.proportional, hq'.proportional]
      with y ne same same'
    obtain ⟨s, hs, eq⟩ := same.symm.trans same'
    simp [u, eq, ne, hs]
  exact ⟨u, (analyticAt_pi_iff.1 hq'.analyticAt i).div entry hi, eq.self_of_nhds.1,
    eq.mono fun _ ↦ And.right⟩
theorem leviFormDiag_logNorm_eq :
    leviFormDiag (logNorm <| q' ·) z = leviFormDiag (logNorm <| q ·) z := by
  obtain ⟨u, hu, ne, eq⟩ := hq.exists_eventuallyEq_smul hq'
  ext v
  rw [leviFormDiag_congr (hq.smul hu ne eq).2, leviFormDiag_add (hu.contDiffAt_log_norm ne)
    hq.contDiffAt_logNorm, leviFormDiag_log_norm hu ne, zero_add]
theorem exists_eventuallyEq_circle_smul (norms : (logNorm <| q' ·) =ᶠ[𝓝 z] (logNorm <| q ·)) :
    ∃ c : Circle, q' =ᶠ[𝓝 z] c • q := by
  obtain ⟨u, hu, ne, eq⟩ := hq.exists_eventuallyEq_smul hq'
  have one : ∀ᶠ y in 𝓝 z, ‖u y‖ = 1 := by
    filter_upwards [hu.continuousAt.eventually_ne ne, (hq.smul hu ne eq).2, norms]
      with y ne sum same
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 ne) (by linarith)
  have constant : ∀ᶠ y in 𝓝 z, u y = u z := eventually_eq_of_isLocalMax_norm
    (analyticAt_iff_eventually_differentiableAt.1 hu)
    (one.mono fun _ eq ↦ (eq.trans one.self_of_nhds.symm).le)
  use ⟨u z, mem_sphere_zero_iff_norm.2 one.self_of_nhds⟩
  filter_upwards [eq, constant] with y eq same
  rwa [Pi.smul_apply', same] at eq
end IsLiftAt
theorem exists_logNorm_eq (lifts : ∀ z, ∃ q, IsLiftAt f q z) (hφ : ContDiff ℝ 2 φ)
    (levi : ∀ {q z}, IsLiftAt f q z → leviFormDiag φ z = leviFormDiag (logNorm <| q ·) z) :
    ∃ F, ∀ z, IsLiftAt f F z ∧ logNorm (F z) = φ z := by
  have adjusted (z) : ∃ r, IsLiftAt f r z ∧ (logNorm <| r ·) =ᶠ[𝓝 z] φ := by
    obtain ⟨q, hq⟩ := lifts z
    let δ (y) := φ y - logNorm (q y)
    have flat : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 δ y ∧ leviFormDiag δ y = 0 := by
      filter_upwards [hq.eventually] with y lift
      refine ⟨hφ.contDiffAt.sub lift.contDiffAt_logNorm, QuadraticMap.ext fun v ↦ ?_⟩
      rw [leviFormDiag_sub hφ.contDiffAt lift.contDiffAt_logNorm, levi lift]
      exact sub_self _
    obtain ⟨h, analytic, re_eq⟩ := exists_analyticAt_re_eq flat
    use exp ∘ h • q
    simpa [δ, norm_exp, re_eq] using! hq.smul analytic.cexp (exp_ne_zero _) .rfl
  choose r lift norm_eq using adjusted
  have agree (z) : ∀ᶠ y in 𝓝 z, ∃ c : Circle, r z =ᶠ[𝓝 y] c • r y := by
    filter_upwards [(lift z).eventually, (norm_eq z).eventuallyEq_nhds] with y near same
    exact (lift y).exists_eventuallyEq_circle_smul near (same.trans (norm_eq y).symm)
  have free (z) (c : Circle) (fixed : c • r z =ᶠ[𝓝 z] r z) : c = 1 :=
    Circle.ext (smul_left_injective ℂ (lift z).ne (fixed.eq_of_nhds.trans (one_smul ..).symm))
  choose F c glued using exists_forall_eventuallyEq_smul free agree
  refine ⟨F, fun z ↦ ?_⟩
  obtain ⟨hF, sum⟩ := (lift z).smul analyticAt_const (c z).coe_ne_zero (glued z)
  exact ⟨hF, by simp [sum.eq_of_nhds, (norm_eq z).eq_of_nhds]⟩
end SeveralVariables
namespace ComplexTorus
variable {e : (κ → ℝ) ≃L[ℝ] ι → ℂ}
theorem exists_apply_add_eq_exp_smul {f : (ι → ℂ) → α → ℂ} (lifts : ∀ z, ∃ q, IsLiftAt f q z)
    (periodic : IsPeriodic (f ∘ e)) :
    ∃ (F : _) (H : (ι → ℂ) →L[ℝ] _ →L[ℂ] ℂ), (∀ u v, H u v = conj (H v u)) ∧ (∀ z, IsLiftAt f F z) ∧
      ∀ l : κ → ℤ, letI a := e ((↑) ∘ l)
        ∃ χ : Circle, ∀ z, F (z + a) = (χ : ℂ) • exp (2 * H a z + H a a) • F z := by
  let a (l : κ → ℤ) := e ((↑) ∘ l)
  have shift {q l z} (hq : IsLiftAt f q (z + a l)) : IsLiftAt f (q <| · + a l) z := by
    refine ⟨hq.analyticAt.comp (f := (· + a l)) (by fun_prop), hq.ne, ?_⟩
    simpa [a, isPeriodic_comp_iff.1 periodic] using
      (continuous_add_const _).continuousAt.eventually hq.proportional
  choose q hq using id lifts
  let ρ (z) := leviFormDiag (logNorm <| q z ·) z
  have ρ_eq {r z} (hr : IsLiftAt f r z) : ρ z = leviFormDiag (logNorm <| r ·) z :=
    hr.leviFormDiag_logNorm_eq (hq z)
  have periods (l z) : ρ (z + a l) = ρ z := by
    rw [ρ_eq (shift (hq (z + a l))), leviFormDiag_comp_add_right (logNorm <| q _ ·)]
  obtain ⟨Q, w, hQ, invariant, smooth, levi⟩ := exists_leviFormDiag_eq
    (isPeriodic_comp_iff.2 periods)
    fun z ↦ ⟨_, (hq z).contDiffAt_logNorm, (hq z).eventually.mono fun _ ↦ ρ_eq⟩
  obtain ⟨H, hermitian, diag⟩ := Q.exists_hermitian hQ
  choose F hF (norm_eq : ∀ z, logNorm (F z) = Q z - w z) using
    exists_logNorm_eq lifts smooth fun lift ↦ (congrFun levi _).trans (ρ_eq lift)
  refine ⟨F, H, hermitian, hF, fun l ↦ ?_⟩
  let a := a l
  let g (z) := 2 * H a z + H a a
  have hg (z) : AnalyticAt ℂ g z := (analyticAt_const.mul ((H a).analyticAt z)).add analyticAt_const
  let G := exp ∘ g • F
  have moved (z) : IsLiftAt f (F <| · + a) z := shift (hF _)
  choose hG G_norm using fun z ↦ (hF z).smul (q' := G) (hg z).cexp (exp_ne_zero _) .rfl
  have norms (z) : logNorm (F (z + a)) = logNorm (G z) := by
    have symm : (H z a).re = (H a z).re := by rw [hermitian, conj_re]
    rw [(G_norm z).eq_of_nhds, norm_eq, norm_eq, isPeriodic_comp_iff.1 invariant]
    simp [← diag, norm_exp, g, symm]
    ring
  obtain ⟨χ, near⟩ := (hG 0).exists_eventuallyEq_circle_smul (moved 0) (.of_forall norms)
  have eq : (F <| · + a) = (χ : ℂ) • G := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ ↦ (moved z).analyticAt) (fun z _ ↦ (hG z).analyticAt.const_smul) near
  exact ⟨χ, congrFun eq⟩
variable [DecidableEq κ]
omit [Fintype ι] in
theorem exists_bilinForm_eq {H : (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℂ] ℂ}
    (hermitian : ∀ u v, H u v = conj (H v u)) (integral : ∀ x ∈ intVectors κ, ∀ y ∈ intVectors κ,
      ∃ n : ℤ, H (e y) (e x) - H (e x) (e y) = π * I * n) :
    ∃ E, Eᵀ = -E ∧ (∀ x y, π * I * bilinForm E x y = H (e y) (e x) - H (e x) (e y)) ∧
      ∀ x y, bilinForm E (e.complexStructure *ᵥ x) y = bilinForm E (e.complexStructure *ᵥ y) x := by
  have mem (s) : Pi.single s 1 ∈ intVectors κ := ⟨Pi.single s 1, funext (by simp [Pi.single_apply])⟩
  choose E hE using fun s t ↦ integral _ (mem s) _ (mem t)
  let B := LinearMap.mk₂ ℝ (fun x y ↦ H (e x) (e y)) (by simp) (by simp) (by simp) (by simp)
  have maps_eq : (π * I) • (bilinForm (of E)).compr₂ ofRealAm.toLinearMap = B.flip - B := by
    ext s t
    simp [B, bilinForm_apply, hE]
  have form_eq (x y) : π * I * bilinForm (of E) x y = H (e y) (e x) - H (e x) (e y) :=
    congr($maps_eq x y)
  have cancel {r s : ℝ} (eq : π * I * r = π * I * s) : r = s := by simpa using eq
  refine ⟨of E, Matrix.ext fun s t ↦ ?skew, form_eq, fun x y ↦ cancel ?symmetric⟩
  case skew => exact Int.cast_injective (cancel (by simp [← hE]))
  case symmetric =>
    have j_eq (x) : e (e.complexStructure *ᵥ x) = I • e x := e.apply_complexStructure_mulVec x
    simp [form_eq, j_eq, hermitian (I • _), ← hermitian (e _)]
    ring
theorem exists_isAmpleFamily {q : (ι → ℂ) → α → ℂ} (lifts : ∀ z, ∃ r, IsLiftAt q r z)
    (periodic : IsPeriodic (q ∘ e))
    (moves : ∀ w, (∀ t : ℝ, Proportional (q (e 0)) (q (e (t • w)))) → w = 0) :
    ∃ E χ f, IsAmpleFamily e.complexStructure E f χ ∧ ∀ x, Proportional (q (e x)) (f x) := by
  choose F H hermitian hF χ F_add using exists_apply_add_eq_exp_smul lifts periodic
  let f (x) := exp (-H (e x) (e x)) • F (e x)
  let D (x y) := H (e y) (e x) - H (e x) (e y)
  have ne (x) : f x ≠ 0 := by simp [f, (hF _).ne]
  have law (l x) : exp (D ((↑) ∘ l) x) • f (x + (↑) ∘ l) = (χ l : ℂ) • f x := by
    have exponent (a z) : H z a - H a z + (-H (z + a) (z + a) + (2 * H a z + H a a)) = -H z z := by
      simp
      ring
    simp only [f, D, map_add e, F_add, smul_comm (χ l : ℂ), ← mul_smul (exp _) (exp _), ← exp_add,
      exponent]
  have twice (l m) : exp (D ((↑) ∘ l) ((↑) ∘ m)) • f ((↑) ∘ m + (↑) ∘ l) =
      (χ l * χ m : ℂ) • f 0 := by
    rw [law, mul_smul, ← law m 0]
    simp [D]
  have commute (l m : κ → ℤ) : exp (D ((↑) ∘ l) ((↑) ∘ m)) = exp (D ((↑) ∘ m) ((↑) ∘ l)) := by
    refine smul_left_injective ℂ (ne _) ((twice l m).trans ?_)
    rw [mul_comm, ← twice, add_comm]
  have integral (l m : κ → ℤ) : ∃ n : ℤ, D ((↑) ∘ l) ((↑) ∘ m) = π * I * n :=
    (exp_eq_exp_iff_exists_int.1 (commute l m)).imp fun n eq ↦ by linear_combination eq / 2
  obtain ⟨E, skew, form_eq, symm⟩ := exists_bilinForm_eq hermitian
    (Set.forall_mem_range.2 fun l ↦ Set.forall_mem_range.2 (integral l))
  have isSection (i) : IsHolomorphicSection e.complexStructure E (f · i) :=
    e.isHolomorphicSection (B := -H.toLinearMap ∘ₗ e.toLinearMap)
      (by simp [form_eq, neg_add_eq_sub]) (F := (F · i))
      (differentiable_pi.1 (hF · |>.analyticAt.differentiableAt) i)
  have mem (i) : (f · i) ∈ thetaFunctions e.complexStructure E χ := by
    refine ⟨isSection i, fun l ↦ funext fun x ↦ ?_⟩
    simpa [twistedTranslation_apply, form_eq] using congrFun (law l x) i
  have same (x) : Proportional (q (e x)) (f x) :=
    (hF _).proportional.self_of_nhds.smul (exp_ne_zero _)
  refine ⟨E, χ, f, ⟨?_, mem, ne⟩, same⟩
  refine isRiemannForm_of_mem_thetaFunctions mem skew e.complexStructure_mul_self symm ?_
  refine fun w constant ↦ moves w fun t ↦ (same 0).trans ?_
  simpa only [constant] using (same (t • w)).symm
end ComplexTorus
end

-- Lib.Projective.Variety
section
namespace FunctionField
open MvPolynomial Matrix.Module Set Module
variable {A k R ι : Type} [CommRing A] [Field k] [Field R] [Algebra k R] [Algebra A R] {n d : ℕ}
  {x : ι → R} {b : ι} {G : Set (MvPolynomial ι A)}
variable [Fintype ι]
instance : Algebra.FiniteType A (chart A x b) :=
  inferInstanceAs (Algebra.FiniteType A (Algebra.adjoin A (range _)))
theorem mapsTo_vanishingForms_inv_smul [DecidableEq ι] (g : GL ι A) :
    MapsTo (aeval g.val.toMvPolynomial) (vanishingForms A d x) (vanishingForms A d (g⁻¹ • x)) :=
  fun _ ⟨⟨e, le, form⟩, root⟩ ↦
    ⟨⟨e, le, isHomogeneous_aeval_toMvPolynomial _ form⟩, by rwa [← aeval_smul, smul_inv_smul]⟩
namespace IsSmoothSystem
theorem finrank_inf_ker_le [Algebra A k] (hG : IsSmoothSystem (n + 1) G) {p : ι → k}
    (mem : G ⊆ vanishingForms A d p)
    (one : p b = 1) : finrank k ↥(zariskiTangentSpace G p ⊓ LinearMap.ker (.proj b)) ≤ n := by
  set T := zariskiTangentSpace G p
  have euler : p ∈ T := fun f hf root ↦ by
    obtain ⟨e, -, form⟩ := (mem hf).1
    simpa [derivAlong_apply, root] using congrArg (aeval p) form.sum_X_mul_pderiv
  have lt : T ⊓ LinearMap.ker (.proj b) < T := inf_lt_left.2 fun le ↦ by simpa [one] using le euler
  have le : finrank k T ≤ n + 1 :=
    hG k p (Function.ne_iff.2 ⟨b, by simp [one]⟩) fun f hf ↦ (mem hf).2
  exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le le)
theorem vanishingForms_smul [DecidableEq ι] (hx : IsSmoothSystem n (vanishingForms A d x))
    (g : GL ι A) : IsSmoothSystem n (vanishingForms A d (g • x)) :=
  (hx.aeval_toMvPolynomial g⁻¹).mono (mapsTo_vanishingForms_inv_smul g⁻¹).image_subset
end IsSmoothSystem
variable (A) in
def IsSmoothModel {ι : Type} (n : ℕ) (x : ι → R) : Prop :=
  ∀ O : ValuationSubring R, O.IsOver A → ∃ b, InChart x b O ∧
    ∃ u : Fin n → ι, IsLocalCoordinates (localAt (chart A x b) O) fun i ↦ x (u i) / x b
variable (A R n) in
def HasLocalCoordinates : Prop :=
  ∀ O : ValuationSubring R, O.IsOver A →
    ∃ (B : Subalgebra A R) (u : Fin n → R), (B : Set R) ⊆ O ∧ IsLocalCoordinates B u
omit [Fintype ι] in
theorem IsSmoothModel.hasLocalCoordinates (hx : IsSmoothModel A n x) : HasLocalCoordinates A R n :=
  fun O hO ↦ have ⟨_, hb, _, chart⟩ := hx O hO
    ⟨_, _, (hb.dominates_localAt hO).subset, chart⟩
theorem HasLocalCoordinates.trdeg_eq (h : HasLocalCoordinates k R n) : Algebra.trdeg k R = n := by
  obtain ⟨B, u, -, chart⟩ := h ⊤ ValuationSubring.isOver_top
  simpa using chart.basis.trdeg_eq_fintypeCard
variable [IsDomain A] [Algebra A k] [IsFractionRing A k]
omit [Algebra k R] [Fintype ι] in
theorem IsSmoothModel.segre (hx : IsSmoothModel A n x) {L : Type} [Field L] [Algebra A L]
    [Algebra k L] [IsScalarTower A k L] {m : ℕ}
    {j : Fin m → R →ₐ[A] L} (top : IntermediateField.adjoin k (⋃ a, range (j a)) = ⊤)
    (le_trdeg : ↑(m * n) ≤ Algebra.trdeg k L) :
    IsSmoothModel A (m * n) fun c : Fin m → ι ↦ ∏ a, j a (x (c a)) := by
  intro V hV
  set X := fun c : Fin m → ι ↦ ∏ a, j a (x (c a))
  let O (a) := V.comap (j a : R →+* L)
  choose c hc u hu using fun a ↦ hx (O a) ((V.isOver_comap_iff (j a)).2 hV)
  let C (a) := localAt (chart A x (c a)) (O a)
  have product (c') : X c' / X c = ∏ a, j a (x (c' a) / x (c a)) := by simp [X]
  have factor (a i) : X (Function.update c a i) / X c = j a (x i / x (c a)) := by
    rw [product, Fintype.prod_eq_single a fun a' ne ↦ by simp [ne, (hc a').1], Function.update_self]
  have inChart : InChart X c V :=
    ⟨Finset.prod_ne_zero_iff.2 fun a _ ↦ (map_ne_zero _).2 (hc a).1,
      fun c' ↦ product c' ▸ prod_mem fun a _ ↦ (hc a).2 _⟩
  let S := localAt (chart A X c) V
  let B := Algebra.adjoin A (⋃ a, j a '' C a)
  have chart_le : chart A X c ≤ B := chart_le_iff.2 fun c' ↦ product c' ▸ prod_mem fun a _ ↦
    Algebra.subset_adjoin (mem_iUnion_of_mem a ⟨_, (hc a).localAt.2 _, rfl⟩)
  have factor_le (a) : C a ≤ S.comap (j a) := by
    have le : chart A x (c a) ≤ (chart A X c).comap (j a) := chart_le_iff.2 fun i ↦
      show j a _ ∈ chart A X c from factor a i ▸ Algebra.subset_adjoin ⟨_, rfl⟩
    rintro f ⟨s, hs, unit, cleared⟩
    exact ⟨j a s, le hs, (V.valuation_comap_eq_one_iff _).1 unit, map_mul (j a) s f ▸ le cleared⟩
  have same : localAt B V = S :=
    (localAt_le_localAt <| Algebra.adjoin_le <| iUnion_subset fun a ↦
      image_subset_iff.2 (factor_le a)).antisymm (localAt_mono chart_le V)
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  have coordinates :
      IsLocalCoordinates B fun q ↦ j (e q).1 (x (u (e q).1 (e q).2) / x (c (e q).1)) :=
    (IsLocalCoordinates.prod hu top (by simpa using le_trdeg)).comp_equiv e
  refine ⟨c, inChart, fun q ↦ Function.update c (e q).1 (u (e q).1 (e q).2), ?_⟩
  simpa only [factor, same] using coordinates.localAt V
variable [IsScalarTower A k R]
theorem isSmoothModel_of_isSmoothSystem (smooth : IsSmoothSystem (n + 1) (vanishingForms A d x))
    (ne : x ≠ 0) (birational : IsBirationalSystem k (range x)) (le_trdeg : n ≤ Algebra.trdeg k R) :
    IsSmoothModel A n x := by
  intro O hO
  set G := vanishingForms A d x
  obtain ⟨b, hb⟩ := exists_inChart ne O
  have : IsFractionRing (chart A x b) R := Subalgebra.isFractionRing_of_adjoin_eq_top
    (birational.adjoin_div_eq_top hb.1) Algebra.subset_adjoin
  let S := localAt (chart A x b) O
  have : IsLocalRing S := (hb.dominates_localAt hO).isLocalRing
  let F := IsLocalRing.ResidueField S
  have : IsLocalHom (algebraMap S F) := inferInstanceAs (IsLocalHom (IsLocalRing.residue S))
  let y (l) : S := ⟨x l / x b, hb.localAt.2 l⟩
  let p := algebraMap S F ∘ y
  have one : y b = 1 := Subtype.ext (div_self hb.1)
  have root {f} (hf : f ∈ G) : aeval y f = 0 := by
    obtain ⟨⟨e, -, form⟩, zero⟩ := hf
    have ratios : aeval (x · / x b) f = 0 := by rw [form.aeval_div, zero, zero_div]
    exact Subtype.ext ((comp_aeval_apply y S.val _).trans ratios)
  have value (f : MvPolynomial ι A) : aeval p f = algebraMap S F (aeval y f) :=
    aeval_algebraMap_apply ..
  let T := zariskiTangentSpace G p
  let W := T ⊓ LinearMap.ker (.proj b)
  have at_p : G ⊆ vanishingForms A d p := fun f hf ↦ ⟨hf.1, by simp [value, root hf]⟩
  have le : finrank F W ≤ n := smooth.finrank_inf_ker_le at_p (by simp [p, one])
  have tangent (ξ) (δ : Derivation A S F) (eq : ∀ l, δ (y l) = (1 : S) • ξ l) : ξ ∈ W := by
    obtain rfl : δ ∘ y = ξ := funext (by simpa using eq)
    refine ⟨fun f hf _ ↦ ?_, by simp [one]⟩
    simpa [derivAlong_apply, value, root hf, Algebra.smul_def, mul_comm] using
      (δ.map_aeval_eq_sum_pderiv y f).symm
  obtain ⟨u, chart, -⟩ := exists_isLocalCoordinates_of_finrank_le (k := k) (ι := Fin n)
    (span_range_eq_top_of_eq_localAt (y := y) rfl) tangent (by simpa) (by simpa)
  exact ⟨b, hb, u, chart⟩
end FunctionField
end
