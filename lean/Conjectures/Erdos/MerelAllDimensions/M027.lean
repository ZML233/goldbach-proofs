import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M017
import Conjectures.Erdos.MerelAllDimensions.M025

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Theta.SiegelSpace.Bergman
section
open Complex Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace SiegelSpace
variable (τ : SiegelSpace ι)
section Sqrt
open scoped MatrixOrder
def sqrtIm : Matrix ι ι ℂ := (CFC.sqrt τ.imPart).map ofReal
theorem sqrtIm_mul_self : τ.sqrtIm * τ.sqrtIm = τ.imPart.map ofReal := by
  rw [sqrtIm, ← map_ofReal_mul, CFC.sqrt_mul_sqrt_self τ.imPart τ.posDef_im.posSemidef.nonneg]
@[simp] theorem conjTranspose_sqrtIm : τ.sqrtImᴴ = τ.sqrtIm :=
  (CFC.sqrt_nonneg τ.imPart).posSemidef.isHermitian.map ofReal fun _ ↦ by simp
@[simp] theorem transpose_sqrtIm : τ.sqrtImᵀ = τ.sqrtIm :=
  IsSymm.map (CFC.sqrt_nonneg τ.imPart).posSemidef.isHermitian ofReal
open scoped Matrix.Norms.L2Operator in
theorem continuous_sqrtIm : Continuous (sqrtIm (ι := ι)) :=
  (CFC.continuousOn_sqrt.comp_continuous continuous_imPart
    fun τ ↦ τ.posDef_im.posSemidef.nonneg).matrix_map continuous_ofReal
end Sqrt
theorem norm_det_sqrtIm_sq : ‖τ.sqrtIm.det‖ ^ 2 = τ.imPart.det := by
  have det_ofReal : (τ.imPart.map ofReal).det = τ.imPart.det := (ofRealHom.map_det _).symm
  rw [← norm_pow, sq, ← det_mul, sqrtIm_mul_self, det_ofReal]
  exact Complex.norm_of_nonneg τ.posDef_im.det_pos.le
theorem det_sqrtIm_ne_zero : τ.sqrtIm.det ≠ 0 := by
  simpa using τ.norm_det_sqrtIm_sq.trans_ne τ.posDef_im.det_pos.ne'
instance : Invertible τ.sqrtIm := invertibleOfIsUnitDet _ τ.det_sqrtIm_ne_zero.isUnit
def bergmanCoord : (Sym2 ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
  .mulLeftRight ℂ (τ.sqrtIm⁻¹, τ.sqrtIm⁻¹) ∘ₗ ofSym2
theorem bergmanCoord_apply (B : Sym2 ι → ℂ) :
    τ.bergmanCoord B = τ.sqrtIm⁻¹ * ofSym2 B * τ.sqrtIm⁻¹ := rfl
theorem isSymm_bergmanCoord (B : Sym2 ι → ℂ) : (τ.bergmanCoord B).IsSymm := by
  simp [Matrix.IsSymm, bergmanCoord_apply, transpose_nonsing_inv, (isSymm_ofSym2 B).eq, mul_assoc]
theorem bergmanCoord_injective : Function.Injective τ.bergmanCoord := fun B B' eq ↦
  ofSym2_injective <| by
    simpa [bergmanCoord_apply, mul_assoc] using congr(τ.sqrtIm * $eq * τ.sqrtIm)
end SiegelSpace
end
end

-- Lib.BDivisor.Basic
section
open Finset Module
open scoped NNReal Real
noncomputable section
namespace FunctionField
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
def RealValuation := {v : Valuation K ℝ≥0 // v.IsTrivialOn k}
instance (v : RealValuation k K) : v.1.IsTrivialOn k := v.2
variable {k K} in
theorem RealValuation.isOver_valuationSubring (v : RealValuation k K) :
    v.1.valuationSubring.IsOver k :=
  v.2.valuation_algebraMap_le_one
def cartierBDivisors : Submodule ℚ (RealValuation k K → ℝ) :=
  .span ℚ (.range fun (x : Σ l, Fin l → K) v ↦ Real.log (maxValue v.1 x.2 : ℝ≥0))
def CartierBDivisor : Type _ := cartierBDivisors k K
variable {k K} {k' E : Type*} [Field k'] [Field E] [Algebra k' E] [Algebra K E] [Algebra k k']
  [Algebra k E] [IsScalarTower k K E] [IsScalarTower k k' E]
def RealValuation.comap (w : RealValuation k' E) (φ : K →ₐ[k] E) : RealValuation k K :=
  ⟨w.1.comap φ, ⟨fun a ha ↦ by
    simpa [IsScalarTower.algebraMap_apply k k' E] using w.2.eq_one _ ((map_ne_zero _).mpr ha)⟩⟩
namespace CartierBDivisor
instance :
    AddCommGroup (CartierBDivisor k K) := inferInstanceAs (AddCommGroup (cartierBDivisors k K))
instance : Module ℚ (CartierBDivisor k K) := inferInstanceAs (Module ℚ (cartierBDivisors k K))
instance : FunLike (CartierBDivisor k K) (RealValuation k K) ℝ where
  coe D := D.1
  coe_injective _ _ h := Subtype.ext h
instance : PartialOrder (CartierBDivisor k K) := .lift _ DFunLike.coe_injective
variable {D D' : CartierBDivisor k K} {v : RealValuation k K} {f g : K}
  {α β : Type*} [Fintype α] [Fintype β] {x : α → K} {z : β → K}
theorem ext (h : ∀ v, D v = D' v) : D = D' := DFunLike.ext _ _ h
@[simp] theorem zero_apply : (0 : CartierBDivisor k K) v = 0 := rfl
@[simp] theorem add_apply : (D + D') v = D v + D' v := rfl
@[simp] theorem neg_apply : (-D) v = -D v := rfl
@[simp] theorem sub_apply : (D - D') v = D v - D' v := rfl
@[simp] theorem smul_apply (c : ℚ) : (c • D) v = c * D v := Rat.smul_def c (D v)
@[simp] theorem nsmul_apply (m : ℕ) : (m • D) v = m * D v := nsmul_eq_mul m (D v)
omit [Fintype α] in
@[simp] theorem sum_apply {s : Finset α} {X : α → CartierBDivisor k K} :
    (∑ a ∈ s, X a) v = ∑ a ∈ s, X a v :=
  map_sum (.proj v ∘ₗ (cartierBDivisors k K).subtype) X s
theorem le_def : D ≤ D' ↔ ∀ v, D v ≤ D' v := .rfl
theorem exists_nsmul_eq {m : ℕ} (hm : 0 < m) (D : CartierBDivisor k K) :
    ∃ P : CartierBDivisor k K, m • P = D :=
  ⟨(m : ℚ)⁻¹ • D, ext fun v ↦ by simp [hm.ne']⟩
instance : IsOrderedAddMonoid (CartierBDivisor k K) where add_le_add_left _ _ h _ v := add_le_add_left (h v) _
variable (k) in
def hyperplaneDivisor (x : α → K) : CartierBDivisor k K :=
  ⟨fun v ↦ Real.log (maxValue v.1 x : ℝ≥0), Submodule.subset_span
    ⟨⟨_, x ∘ (Fintype.equivFin α).symm⟩, by
      simp only [maxValue, ← univ_map_equiv_to_embedding (Fintype.equivFin α).symm, sup_map]
      rfl⟩⟩
variable (k) in
def poleDivisor (x : α → K) : CartierBDivisor k K :=
  hyperplaneDivisor k fun a : Option α ↦ a.elim 1 x
variable (k) in
def principal (f : K) : CartierBDivisor k K := -hyperplaneDivisor k ![f]
def sections (D : CartierBDivisor k K) : Submodule k K :=
  .copy (⨅ v : RealValuation k K, v.1.ball k (D v))
    {f | ∀ v : RealValuation k K, v.1 f ≤ Real.exp (D v)}
    (by ext; simp [Valuation.mem_ball])
def ell (D : CartierBDivisor k K) : ℕ := finrank k D.sections
variable (k' E) in
def pullback : CartierBDivisor k K →ₗ[ℚ] CartierBDivisor k' E :=
  let φ := LinearMap.funLeft ℚ ℝ fun w : RealValuation k' E ↦
    w.comap (IsScalarTower.toAlgHom k K E)
  have le : cartierBDivisors k K ≤ (cartierBDivisors k' E).comap φ :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun x ↦
      Submodule.subset_span ⟨⟨_, algebraMap K E ∘ x.2⟩, rfl⟩
  φ.restrict le
theorem hyperplaneDivisor_apply : hyperplaneDivisor k x v = Real.log (maxValue v.1 x : ℝ≥0) := rfl
theorem poleDivisor_apply : poleDivisor k x v = log⁺ (maxValue v.1 x : ℝ≥0) := by
  rw [Real.posLog_eq_log_max_one NNReal.zero_le_coe]
  simp [poleDivisor, hyperplaneDivisor_apply, maxValue, univ_option, insertNone, Function.comp_def]
theorem poleDivisor_single_apply (v : RealValuation k K) : poleDivisor k ![f] v = log⁺ (v.1 f) := by
  simp [poleDivisor_apply, maxValue]
theorem principal_apply : principal k f v = -Real.log (v.1 f) := by
  simp [principal, hyperplaneDivisor_apply, maxValue]
theorem principal_pow (j : ℕ) : principal k (f ^ j) = j • principal k f :=
  ext fun v ↦ by simp [principal_apply]
@[simp] theorem hyperplaneDivisor_zero : hyperplaneDivisor k (0 : α → K) = 0 := by
  apply CartierBDivisor.ext
  intro v
  simp [hyperplaneDivisor_apply, maxValue_eq_zero_iff.2]
theorem exp_hyperplaneDivisor_apply (hx : x ≠ 0) :
    Real.exp (hyperplaneDivisor k x v) = (maxValue v.1 x : ℝ≥0) := by
  rw [hyperplaneDivisor_apply, Real.exp_log (mod_cast maxValue_pos v.1 hx)]
theorem hyperplaneDivisor_apply_le_iff (hx : x ≠ 0) {c : ℝ} :
    hyperplaneDivisor k x v ≤ c ↔ ∀ a, v.1 (x a) ≤ Real.exp c := by
  rw [← Real.exp_le_exp, exp_hyperplaneDivisor_apply hx]
  exact maxValue_le_iff (γ := NNReal.mk _ (Real.exp_nonneg _))
theorem poleDivisor_apply_le_iff {c : ℝ} :
    poleDivisor k x v ≤ c ↔ 0 ≤ c ∧ ∀ a, v.1 (x a) ≤ Real.exp c := by
  simp [poleDivisor, hyperplaneDivisor_apply_le_iff, funext_iff, Option.forall]
theorem hyperplaneDivisor_apply_of_forall_le {a : α} (largest : ∀ b, v.1 (x b) ≤ v.1 (x a)) :
    hyperplaneDivisor k x v = Real.log (v.1 (x a)) := by
  rw [hyperplaneDivisor_apply, maxValue_eq_of_forall_le largest]
theorem hyperplaneDivisor_congr (h : Set.range x = Set.range z) :
    hyperplaneDivisor k x = hyperplaneDivisor k z := by
  apply CartierBDivisor.ext
  intro v
  simp only [hyperplaneDivisor_apply, maxValue, sup_univ_eq_ciSup, iSup, Set.range_comp' v.1, h]
theorem hyperplaneDivisor_pow (x : α → K) (m : ℕ) :
    hyperplaneDivisor k (x ^ m) = m • hyperplaneDivisor k x := by
  apply CartierBDivisor.ext
  intro v
  obtain _ | _ := isEmpty_or_nonempty α
  · simp [hyperplaneDivisor_apply, maxValue]
  · simp [hyperplaneDivisor_apply, maxValue, sup_univ_eq_ciSup, ← NNReal.iSup_pow]
theorem poleDivisor_pow (x : α → K) (m : ℕ) : poleDivisor k (x ^ m) = m • poleDivisor k x := by
  rw [poleDivisor, poleDivisor, ← hyperplaneDivisor_pow]
  congr with (_ | _) <;> simp
variable (D) in
theorem mem_span_hyperplaneDivisor :
    D ∈ Submodule.span ℚ (.range fun x : Σ l, Fin l → K ↦ hyperplaneDivisor k x.2) :=
  (Submodule.apply_mem_span_image_iff_mem_span (cartierBDivisors k K).injective_subtype).1
    (Submodule.span_mono (Set.range_comp ..).le D.2)
theorem apply_eq_mul_of_log_eq {w : RealValuation k K} {e : ℕ}
    (log_eq : ∀ f ≠ 0, Real.log (v.1 f) = e * Real.log (w.1 f)) (D : CartierBDivisor k K) :
    D v = e * D w := by
  refine LinearMap.eqOn_span' (f := .proj v) (g := (e : ℝ) • .proj w) ?_ D.2
  rintro _ ⟨⟨_, x⟩, rfl⟩
  change hyperplaneDivisor k x v = e * hyperplaneDivisor k x w
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨a, ha, at_v⟩ := exists_ne_zero_forall_map_le v.1 ne
  obtain ⟨b, hb, at_w⟩ := exists_ne_zero_forall_map_le w.1 ne
  rw [hyperplaneDivisor_apply_of_forall_le at_v, hyperplaneDivisor_apply_of_forall_le at_w]
  apply le_antisymm
  · grw [log_eq _ ha, at_w a]
    exact w.1.pos_iff.2 ha
  · grw [← log_eq _ hb, at_v b]
    exact v.1.pos_iff.2 hb
theorem mem_sections : f ∈ D.sections ↔ ∀ v : RealValuation k K, v.1 f ≤ Real.exp (D v) := .rfl
theorem one_mem_sections : 1 ∈ D.sections ↔ 0 ≤ D := by simp [mem_sections, le_def]
theorem sections_mono (h : D ≤ D') : D.sections ≤ D'.sections :=
  fun _ hf v ↦ (hf v).trans (Real.exp_le_exp.2 (h v))
instance : SetLike.GradedMonoid (sections (k := k) (K := K)) where
  one_mem := one_mem_sections.2 le_rfl
  mul_mem _ _ _ _ hf hg v := v.1.mul_mem_ball (K := k) (hf v) (hg v)
theorem mul_mem_sections (hf : f ∈ D.sections) (hg : g ∈ D'.sections) : f * g ∈ (D + D').sections :=
  SetLike.mul_mem_graded hf hg
theorem pow_mem_sections (hf : f ∈ D.sections) (m : ℕ) : f ^ m ∈ (m • D).sections :=
  SetLike.pow_mem_graded m hf
theorem mem_sections_sub_hyperplaneDivisor (hx : x ≠ 0) :
    f ∈ (D - hyperplaneDivisor k x).sections ↔ ∀ a, f * x a ∈ D.sections := by
  have local_iff (v : RealValuation k K) :
      v.1 f ≤ Real.exp (D v - hyperplaneDivisor k x v) ↔ ∀ a, v.1 (f * x a) ≤ Real.exp (D v) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), exp_hyperplaneDivisor_apply hx,
      ← NNReal.coe_mul, ← maxValue_smul]
    exact maxValue_le_iff (γ := NNReal.mk _ (Real.exp_nonneg _))
  exact (forall_congr' local_iff).trans forall_comm
theorem hyperplaneDivisor_le_iff (hx : x ≠ 0) :
    hyperplaneDivisor k x ≤ D ↔ ∀ a, x a ∈ D.sections := by
  rw [← sub_nonneg, ← one_mem_sections, mem_sections_sub_hyperplaneDivisor hx]
  simp
theorem mem_sections_hyperplaneDivisor (a : α) : x a ∈ (hyperplaneDivisor k x).sections :=
  fun _ ↦ (NNReal.coe_mono (le_maxValue _ x a)).trans (Real.le_exp_log _)
theorem hyperplaneDivisor_segreProduct (hx : x ≠ 0) (hz : z ≠ 0) :
    hyperplaneDivisor k (segreProduct x z) = hyperplaneDivisor k x + hyperplaneDivisor k z := by
  refine eq_of_forall_ge_iff fun D ↦ ?_
  rw [hyperplaneDivisor_le_iff (segreProduct_ne_zero.2 ⟨hx, hz⟩), ← le_sub_iff_add_le,
    hyperplaneDivisor_le_iff hx]
  simp [mem_sections_sub_hyperplaneDivisor hz, segreProduct]
theorem mem_sections_iff_nonneg (hf : f ≠ 0) : f ∈ D.sections ↔ 0 ≤ D + principal k f := by
  simp [principal, hyperplaneDivisor_le_iff, hf]
theorem ell_add_principal (hf : f ≠ 0) : (D + principal k f).ell = D.ell := by
  let μ := (LinearEquiv.smulOfNeZero K K f hf).restrictScalars k
  have eq : (D + principal k f).sections = D.sections.comap μ.toLinearMap := by
    ext g
    simp [μ, principal, ← sub_eq_add_neg, mem_sections_sub_hyperplaneDivisor, hf, mul_comm]
  rw [ell, eq, (μ.ofSubmodule' _).finrank_eq, ell]
theorem mem_sections_sub_poleDivisor :
    f ∈ (D - poleDivisor k x).sections ↔ f ∈ D.sections ∧ ∀ a, f * x a ∈ D.sections := by
  rw [poleDivisor, mem_sections_sub_hyperplaneDivisor (Function.ne_iff.2 ⟨none, one_ne_zero⟩),
    Option.forall]
  simp
theorem poleDivisor_le_iff : poleDivisor k x ≤ D ↔ 0 ≤ D ∧ ∀ a, x a ∈ D.sections := by
  rw [← sub_nonneg, ← one_mem_sections, mem_sections_sub_poleDivisor, one_mem_sections]
  simp
theorem poleDivisor_nonneg : 0 ≤ poleDivisor k x := (poleDivisor_le_iff.1 le_rfl).1
theorem poleDivisor_apply_eq_zero_iff :
    poleDivisor k x v = 0 ↔ Set.range x ⊆ v.1.valuationSubring := by
  have nonneg : 0 ≤ poleDivisor k x v := poleDivisor_nonneg v
  simp [← nonneg.ge_iff_eq', poleDivisor_apply_le_iff, Set.range_subset_iff]
theorem mem_sections_poleDivisor (a : α) : x a ∈ (poleDivisor k x).sections :=
  (poleDivisor_le_iff.1 le_rfl).2 a
theorem poleDivisor_eq_zero_of_isAlgebraic (hx : ∀ a, IsAlgebraic k (x a)) :
    poleDivisor k x = 0 :=
  ext fun v ↦ poleDivisor_apply_eq_zero_iff.2 <| Set.range_subset_iff.2 fun a ↦
    v.isOver_valuationSubring.mem_of_isIntegral (hx a).isIntegral
@[simp] theorem pullback_apply (w : RealValuation k' E) :
    pullback k' E D w = D (w.comap (IsScalarTower.toAlgHom k K E)) := rfl
theorem pullback_mono (h : D ≤ D') : pullback k' E D ≤ pullback k' E D' := fun _ ↦ h _
@[simp] theorem pullback_hyperplaneDivisor :
    pullback k' E (hyperplaneDivisor k x) = hyperplaneDivisor k' (algebraMap K E ∘ x) := rfl
omit [Algebra K E] [IsScalarTower k K E] in
theorem poleDivisor_apply_comap (φ : K →ₐ[k] E) (w : RealValuation k' E) :
    poleDivisor k x (w.comap φ) = poleDivisor k' (φ ∘ x) w := by
  rw [poleDivisor_apply, poleDivisor_apply]
  rfl
@[simp] theorem pullback_poleDivisor :
    pullback k' E (poleDivisor k x) = poleDivisor k' (algebraMap K E ∘ x) :=
  ext (poleDivisor_apply_comap _)
theorem pullback_pullback {k'' E' : Type*} [Field k''] [Field E'] [Algebra k'' E'] [Algebra E E']
    [Algebra k' k''] [Algebra k' E'] [IsScalarTower k' E E'] [IsScalarTower k' k'' E']
    [Algebra K E'] [Algebra k k''] [Algebra k E'] [IsScalarTower k K E'] [IsScalarTower k k'' E']
    [IsScalarTower K E E'] : pullback k'' E' (pullback k' E D) = pullback k'' E' D := by
  apply CartierBDivisor.ext
  intro w
  exact congrArg D <| Subtype.ext <| Valuation.ext fun f ↦
    congrArg w.1 (IsScalarTower.algebraMap_apply K E E' f).symm
theorem algebraMap_mem_sections_pullback (hf : f ∈ D.sections) :
    algebraMap K E f ∈ (pullback k' E D).sections := fun _ ↦ hf _
end CartierBDivisor
end FunctionField
end
end

-- Lib.BDivisor.Cone
section
open Finset Module
namespace FunctionField.CartierBDivisor
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {D D' : CartierBDivisor k K} {α β : Type*} [Fintype α] [Fintype β]
  {x : α → K} {y : β → K}
theorem exists_poleDivisor_eq_add_of_mul_eq_one {a : α} {b : β} (one : x a * y b = 1) :
    ∃ (l : ℕ) (z : Fin l → K), poleDivisor k z = hyperplaneDivisor k x + hyperplaneDivisor k y := by
  refine ⟨_, segreProduct x y ∘ (Fintype.equivFin _).symm, ?_⟩
  rw [← hyperplaneDivisor_segreProduct (Function.ne_iff.2 ⟨a, left_ne_zero_of_mul_eq_one one⟩)
    (Function.ne_iff.2 ⟨b, right_ne_zero_of_mul_eq_one one⟩)]
  exact hyperplaneDivisor_congr (by simpa [Option.range_elim] using ⟨a, b, one⟩)
open Pointwise in
variable (D) in
theorem exists_nsmul_eq_poleDivisor_sub : ∃ m > (0 : ℕ), ∃ (a b : ℕ) (w : Fin a → K)
    (x : Fin b → K), m • D = poleDivisor k w - poleDivisor k x := by
  let P := {E | ∃ (l : ℕ) (z : Fin l → K), poleDivisor k z = E}
  have sum {E E'} : E ∈ P → E' ∈ P → E + E' ∈ P := by
    rintro ⟨_, y, rfl⟩ ⟨_, y', rfl⟩
    exact exists_poleDivisor_eq_add_of_mul_eq_one (a := none) (b := none) (mul_one 1)
  let G : AddSubgroup (CartierBDivisor k K) :=
    .ofSub (P - P) (by simpa using ⟨_, 0, ![], rfl⟩) <| by
    rintro _ ⟨A, hA, B, hB, rfl⟩ _ ⟨A', hA', B', hB', rfl⟩
    exact ⟨A + B', sum hA hB', B + A', sum hB hA', by module⟩
  have hyperplane (x : Σ l, Fin l → K) : hyperplaneDivisor k x.2 ∈ G := by
    obtain zero | ⟨a, ha⟩ := (eq_or_ne x.2 0).imp_right Function.ne_iff.1
    · simp [zero]
    have mem : hyperplaneDivisor k x.2 + poleDivisor k ![(x.2 a)⁻¹] ∈ P :=
      exists_poleDivisor_eq_add_of_mul_eq_one (a := a) (b := some 0) (mul_inv_cancel₀ ha)
    exact ⟨_, mem, _, ⟨_, _, rfl⟩, add_sub_cancel_right ..⟩
  obtain ⟨⟨m, hm : 0 < m⟩, integral⟩ :=
    multiple_mem_span_of_mem_localization_span (.pos ℤ) ℚ _ D D.mem_span_hyperplaneDivisor
  obtain ⟨_, ⟨_, w, rfl⟩, _, ⟨_, x, rfl⟩, eq⟩ : m • D ∈ G.toIntSubmodule :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hyperplane) integral
  lift m to ℕ using hm.le
  exact ⟨m, mod_cast hm, _, _, w, x, mod_cast eq.symm⟩
theorem poleDivisor_sumElim_apply (v : RealValuation k K) :
    poleDivisor k (Sum.elim x y) v = max (poleDivisor k x v) (poleDivisor k y v) := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  simp [poleDivisor_apply_le_iff, ← and_and_left]
variable (D D') in
theorem sup_mem_cartierBDivisors : ⇑D ⊔ ⇑D' ∈ cartierBDivisors k K := by
  obtain ⟨m, hm, _, _, w, x, eq⟩ := (D - D').exists_nsmul_eq_poleDivisor_sub
  let M := poleDivisor k (Sum.elim w x)
  let E := D' + (m : ℚ)⁻¹ • (M - poleDivisor k x)
  suffices ⇑D ⊔ ⇑D' = E from this ▸ E.2
  ext v
  simp [E, M, poleDivisor_sumElim_apply, eq_add_of_sub_eq eq.symm, ← max_sub_sub_right,
    mul_max_of_nonneg, hm.ne', ← max_add_add_left]
noncomputable instance :
    Max (CartierBDivisor k K) := ⟨fun D D' ↦ ⟨_, sup_mem_cartierBDivisors D D'⟩⟩
noncomputable instance : Min (CartierBDivisor k K) := ⟨fun D D' ↦ -(-D ⊔ -D')⟩
@[simp] theorem sup_apply (v) : (D ⊔ D') v = max (D v) (D' v) := rfl
@[simp] theorem inf_apply (v) : (D ⊓ D') v = min (D v) (D' v) :=
  show -max (-D v) (-D' v) = _ by rw [max_neg_neg, neg_neg]
noncomputable instance : Lattice (CartierBDivisor k K) :=
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ funext inf_apply
@[simp] theorem abs_apply (v) : |D| v = |D v| := rfl
@[simp] theorem negPart_apply (v) : D⁻ v = (D v)⁻ := rfl
theorem exists_le_poleDivisor (D : CartierBDivisor k K) :
    ∃ (l : ℕ) (y : Fin l → K), D ≤ poleDivisor k y := by
  obtain ⟨m, hm, l, _, w, x, eq⟩ := D.exists_nsmul_eq_poleDivisor_sub
  have le : m • D ≤ m • poleDivisor k w := by
    grw [eq, sub_le_self _ poleDivisor_nonneg, ← le_self_nsmul poleDivisor_nonneg hm.ne']
  exact ⟨l, w, by simpa [le_def, hm] using le⟩
end FunctionField.CartierBDivisor
end

-- Lib.LaurentSeries.Convergent
section
open Metric Set Filter Topology
open scoped LaurentSeries
noncomputable section
section
namespace LaurentSeries
end LaurentSeries
open LaurentSeries
variable {r : ℝ} {f g : ℂ⸨X⸩} {s : ℂ}
theorem LaurentSeries.hasSum_coeff_single_mul_zpow (k : ℤ) (c s : ℂ) :
    HasSum (fun n : ℤ ↦ (HahnSeries.single k c).coeff n * s ^ n) (c * s ^ k) := by
  convert hasSum_single k _ <;> simp +contextual
theorem LaurentSeries.hasSum_coeff_mul_zpow_iff_nat {m : ℤ} (hf : m ≤ f.orderTop) {a : ℂ} :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a ↔
      HasSum (fun n : ℕ ↦ f.coeff (m + n) * s ^ (m + n)) a := by
  refine (Function.Injective.hasSum_iff (fun _ _ ↦ by simp) fun n hn ↦ ?_).symm
  rw [le_orderTop_iff.1 hf n (not_le.mp fun le ↦ hn ⟨(n - m).toNat, by grind⟩), zero_mul]
theorem LaurentSeries.hasSum_coeff_mul_mul_zpow_of_summable_norm {K : Type*} [NormedField K] [CompleteSpace K]
    {f g : K⸨X⸩} {s : K} (hs : s ≠ 0) (hf : Summable fun n : ℤ ↦ ‖f.coeff n * s ^ n‖)
    (hg : Summable fun n : ℤ ↦ ‖g.coeff n * s ^ n‖) :
    HasSum (fun n : ℤ ↦ (f * g).coeff n * s ^ n)
      ((∑' n : ℤ, f.coeff n * s ^ n) * ∑' n : ℤ, g.coeff n * s ^ n) := by
  have double := hf.of_norm.hasSum.mul hg.of_norm.hasSum (summable_mul_of_summable_norm hf hg)
  let degrees : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.prodComm ..).trans (.prodShear (.refl _) .subRight)
  refine (degrees.hasSum_iff.2 double).prod_fiberwise fun n ↦
    ((hasSum_coeff_mul f g n).mul_right _).congr_fun fun k ↦ ?_
  simp [degrees, zpow_sub₀ hs, field]
theorem LaurentSeries.hasSum_coeff_mul_mul_zpow {a b : ℂ} (hs : s ≠ 0)
    (hf : HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a)
    (hg : HasSum (fun n : ℤ ↦ g.coeff n * s ^ n) b) :
    HasSum (fun n : ℤ ↦ (f * g).coeff n * s ^ n) (a * b) := by
  simpa only [hf.tsum_eq, hg.tsum_eq] using
    hasSum_coeff_mul_mul_zpow_of_summable_norm hs hf.summable.norm hg.summable.norm
def LaurentSeries.convergent (r : ℝ) : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {f | ∀ s ∈ ball (0 : ℂ) r \ {0}, Summable fun n : ℤ ↦ f.coeff n * s ^ n}
  mul_mem' hf hg s hs := (hasSum_coeff_mul_mul_zpow hs.2 (hf s hs).hasSum (hg s hs).hasSum).summable; add_mem' hf hg s hs := by simpa [add_mul] using (hf s hs).add (hg s hs)
  algebraMap_mem' c s _ := by
    rw [algebraMap_apply]
    exact (hasSum_coeff_single_mul_zpow 0 c s).summable
def LaurentSeries.eval (f : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, f.coeff n * s ^ n
theorem LaurentSeries.hasSum_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) (f.eval s) :=
  (hf s hs).hasSum
@[simp]
theorem LaurentSeries.eval_single (k : ℤ) (c s : ℂ) : eval (HahnSeries.single k c) s = c * s ^ k :=
  (hasSum_coeff_single_mul_zpow k c s).tsum_eq
@[simp]
theorem LaurentSeries.eval_zero_right (f : ℂ⸨X⸩) : f.eval 0 = f.coeff 0 := by
  simp [eval, zero_zpow_eq]
theorem LaurentSeries.eval_mul (hf : f ∈ convergent r) (hg : g ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    (f * g).eval s = f.eval s * g.eval s :=
  (hasSum_coeff_mul_mul_zpow hs.2 (hasSum_eval hf hs) (hasSum_eval hg hs)).tsum_eq
def LaurentSeries.evalHom (hs : s ∈ ball 0 r \ {0}) : convergent r →ₐ[ℂ] ℂ where
  toFun f := f.1.eval s
  map_one' := by simpa using eval_single 0 1 s
  map_mul' f g := eval_mul f.2 g.2 hs
  map_zero' := by simp [eval]
  map_add' f g := by simpa [eval, add_mul] using (f.2 s hs).tsum_add (g.2 s hs)
  commutes' c := by simp [algebraMap_apply]
open scoped FourierTransform in
theorem LaurentSeries.norm_coeff_mul_le {M : ℝ} (le : ∀ w ∈ sphere (0 : ℂ) ‖s‖,
    ∃ a, HasSum (fun n : ℤ ↦ f.coeff n * w ^ n) a ∧ ‖a‖ ≤ M) (n : ℤ) : ‖f.coeff n * s ^ n‖ ≤ M := by
  refine TorusFourier.norm_le_of_hasSum (e := fun n (_ : Unit) ↦ n)
    (c := fun n : ℤ ↦ f.coeff n * s ^ n) (fun _ _ eq ↦ congrFun eq ()) (fun t ↦ ?_) n
  simpa [mul_zpow, mul_assoc, Real.fourierChar_apply, ← Complex.exp_int_mul, mul_left_comm] using
    le (s * 𝐞 (t ())) (by simp)
theorem LaurentSeries.summableLocallyUniformlyOn_ball (hf : f ∈ convergent r) :
    SummableLocallyUniformlyOn (fun (n : ℤ) s ↦ f.coeff n * s ^ n) (ball 0 r) := by
  refine summableLocallyUniformlyOn_of_of_forall_exists_nhds fun s hs ↦ ?_
  obtain ⟨ρ, above, below⟩ := exists_between (mem_ball_zero_iff.1 hs)
  have pos : 0 < ρ := (norm_nonneg s).trans_lt above
  have majorant : Summable fun n : ℤ ↦ ‖f.coeff n‖ * ρ ^ n := by
    simpa [abs_of_pos pos] using (hf ρ (by simpa [abs_of_pos pos, pos.ne'])).norm
  refine ⟨ball 0 ρ, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by simpa)),
    (HasSumUniformlyOn.of_norm_le_summable_eventually majorant ?_).summableUniformlyOn⟩
  filter_upwards [(finite_Ico f.order 0).eventually_cofinite_notMem] with n hn t ht
  obtain low | nonneg : n < f.order ∨ 0 ≤ n := by grind
  · simp [HahnSeries.coeff_eq_zero_of_lt_order low]
  · grw [norm_mul, norm_zpow, zpow_le_zpow_left₀ nonneg (norm_nonneg t) (mem_ball_zero_iff.1 ht).le]
theorem LaurentSeries.analyticOnNhd_eval (hf : f ∈ convergent r) : AnalyticOnNhd ℂ f.eval (ball 0 r \ {0}) := by
  have isOpen : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine DifferentiableOn.analyticOnNhd ?_ isOpen
  exact ((summableLocallyUniformlyOn_ball hf).mono sdiff_subset).differentiableOn isOpen
    fun _ _ hs ↦ (differentiableAt_zpow.2 (.inl hs.2)).const_mul _
theorem LaurentSeries.differentiableOn_eval_of_zero_le_orderTop (hf : f ∈ convergent r)
    (regular : 0 ≤ f.orderTop) : DifferentiableOn ℂ f.eval (ball 0 r) := by
  refine (summableLocallyUniformlyOn_ball hf).differentiableOn isOpen_ball fun n s _ ↦ ?_
  obtain neg | nonneg := lt_or_ge n 0
  · simp [le_orderTop_iff.1 regular n neg]
  · exact (differentiableAt_zpow.2 (.inr nonneg)).const_mul _
theorem LaurentSeries.hasSum_deriv_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasSum (fun n : ℤ ↦ (derivative ℂ f).coeff n * s ^ n) (deriv f.eval s) := by
  have partialSums (S : Finset ℤ) :
      DifferentiableOn ℂ (fun t ↦ ∑ n ∈ S, f.coeff n * t ^ n) (ball 0 r \ {0}) :=
    .fun_sum fun n _ ↦ (differentiableOn_zpow n _ (by simp)).const_mul _
  have termwise : HasSum (fun n : ℤ ↦ deriv (fun t ↦ f.coeff n * t ^ n) s) (deriv f.eval s) :=
    ((TendstoLocallyUniformlyOn.deriv
      ((summableLocallyUniformlyOn_ball hf).mono sdiff_subset).hasSumLocallyUniformlyOn
      (.of_forall partialSums) (isOpen_ball.sdiff isClosed_singleton)).tendsto_at hs).congr
      fun _ ↦ deriv_fun_sum fun _ _ ↦ (differentiableAt_zpow.2 (.inl hs.2)).const_mul _
  refine ((Equiv.addRight 1).hasSum_iff.mpr termwise).congr_fun fun n ↦ ?_
  simp [deriv_zpow, mul_assoc, mul_left_comm]
theorem LaurentSeries.derivative_mem_convergent (hf : f ∈ convergent r) : derivative ℂ f ∈ convergent r :=
  fun _ hs ↦ (hasSum_deriv_eval hf hs).summable
theorem LaurentSeries.hasDerivAt_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasDerivAt f.eval ((derivative ℂ f).eval s) s :=
  (analyticOnNhd_eval hf s hs).differentiableAt.hasDerivAt.congr_deriv
    (hasSum_deriv_eval hf hs).tsum_eq.symm
section NearZero
variable {f g : ℂ → ℂ} {φ ψ : ℂ⸨X⸩}
def LaurentSeries.HasSumNearZero (φ : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ s in 𝓝[≠] 0, HasSum (fun n : ℤ ↦ φ.coeff n * s ^ n) (f s)
theorem LaurentSeries.hasSumNearZero_single (n : ℤ) (c : ℂ) : HasSumNearZero (.single n c) (c * · ^ n) :=
  .of_forall (hasSum_coeff_single_mul_zpow n c)
theorem LaurentSeries.hasSumNearZero_const (c : ℂ) : (algebraMap ℂ ℂ⸨X⸩ c).HasSumNearZero fun _ ↦ c := by
  simpa [algebraMap_eq_hahnSeriesC] using hasSumNearZero_single 0 c
theorem LaurentSeries.hasSumNearZero_eval (mem : φ ∈ convergent 1) : φ.HasSumNearZero φ.eval :=
  eventually_of_mem (sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 one_pos) _) fun _ ↦ hasSum_eval mem
section
namespace LaurentSeries.HasSumNearZero
end LaurentSeries.HasSumNearZero
open LaurentSeries.HasSumNearZero
variable (h : φ.HasSumNearZero f)
include h
theorem LaurentSeries.HasSumNearZero.congr (eq : f =ᶠ[𝓝[≠] 0] g) : φ.HasSumNearZero g := (h.and eq).mono fun _ h ↦ h.2 ▸ h.1
theorem LaurentSeries.HasSumNearZero.add (hg : ψ.HasSumNearZero g) : (φ + ψ).HasSumNearZero fun s ↦ f s + g s :=
  (h.and hg).mono fun s h ↦ by simpa [add_mul] using h.1.add h.2
theorem LaurentSeries.HasSumNearZero.sub (hg : ψ.HasSumNearZero g) : (φ - ψ).HasSumNearZero fun s ↦ f s - g s :=
  (h.and hg).mono fun s h ↦ by simpa [sub_mul] using h.1.sub h.2
theorem LaurentSeries.HasSumNearZero.mul (hg : ψ.HasSumNearZero g) : (φ * ψ).HasSumNearZero fun s ↦ f s * g s := by
  filter_upwards [h, hg, self_mem_nhdsWithin] with s hf hg ne
  exact hasSum_coeff_mul_mul_zpow ne hf hg
theorem LaurentSeries.HasSumNearZero.pow (n : ℕ) : (φ ^ n).HasSumNearZero fun s ↦ f s ^ n := by
  induction n with
  | zero => simpa using hasSumNearZero_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem LaurentSeries.HasSumNearZero.zpow_mul (n : ℤ) : HasSumNearZero (.single n 1 * φ) fun s ↦ s ^ n * f s := by
  simpa only [one_mul] using (hasSumNearZero_single n 1).mul h
theorem LaurentSeries.HasSumNearZero.eval_eq : φ.eval =ᶠ[𝓝[≠] 0] f := h.mono fun _ ↦ HasSum.tsum_eq
theorem LaurentSeries.HasSumNearZero.analyticAt_eval (regular : 0 ≤ φ.orderTop) : AnalyticAt ℂ φ.eval 0 := by
  obtain ⟨r, pos, disc⟩ := mem_nhdsWithin_iff.1 h
  exact (differentiableOn_eval_of_zero_le_orderTop (fun s hs ↦ (disc hs).summable)
    regular).analyticAt (ball_mem_nhds 0 pos)
theorem LaurentSeries.HasSumNearZero.tendsto_coeff_zero (regular : 0 ≤ φ.orderTop) : Tendsto f (𝓝[≠] 0) (𝓝 (φ.coeff 0)) :=
  eval_zero_right φ ▸ (h.analyticAt_eval regular).continuousAt.continuousWithinAt.congr' h.eval_eq
theorem LaurentSeries.HasSumNearZero.tendsto_zpow_mul {n : ℤ} {c : ℂ} (start : StartsWith φ n c) :
    Tendsto (fun s ↦ s ^ (-n) * f s) (𝓝[≠] 0) (𝓝 c) := by
  have shifted : StartsWith (.single (-n) 1 * φ) 0 c := by
    simpa using (startsWith_single (-n) 1).mul start
  exact shifted.coeff_eq ▸ (h.zpow_mul _).tendsto_coeff_zero shifted.le
theorem LaurentSeries.HasSumNearZero.eventually_ne_zero (ne : φ ≠ 0) : ∀ᶠ s in 𝓝[≠] 0, f s ≠ 0 :=
  ((h.tendsto_zpow_mul (startsWith_order φ)).eventually_ne (by simpa)).mono
    fun _ ↦ right_ne_zero_of_mul
theorem LaurentSeries.HasSumNearZero.eq_zero_iff : φ = 0 ↔ ∀ᶠ s in 𝓝[≠] 0, f s = 0 :=
  ⟨fun zero ↦ h.mono fun s sum ↦ sum.unique (by simp [zero]),
    fun zero ↦ by_contra fun ne ↦ zero.frequently (h.eventually_ne_zero ne)⟩
theorem LaurentSeries.HasSumNearZero.eq_iff (hg : ψ.HasSumNearZero g) : φ = ψ ↔ f =ᶠ[𝓝[≠] 0] g := by
  simpa only [sub_eq_zero] using! (h.sub hg).eq_zero_iff
theorem LaurentSeries.HasSumNearZero.meromorphicAt : MeromorphicAt f 0 := by
  let ψ : ℂ⸨X⸩ := .single (-φ.order) 1 * φ
  have regular : 0 ≤ ψ.orderTop :=
    ((startsWith_single (-φ.order) 1).mul (startsWith_order φ)).le_orderTop
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2
    ⟨φ.order, ψ.eval, (h.zpow_mul _).analyticAt_eval regular, ?_⟩
  filter_upwards [(h.zpow_mul (-φ.order)).eval_eq, self_mem_nhdsWithin] with s eq (ne : s ≠ 0)
  simp [ψ, eq, zpow_ne_zero _ ne]
omit h in
theorem MeromorphicAt.exists_hasSumNearZero (hf : MeromorphicAt f 0) :
    ∃ φ, HasSumNearZero φ f := by
  obtain ⟨n, g, ⟨p, taylor⟩, eq⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.1 hf
  have sum : HasSumNearZero (PowerSeries.mk p.coeff) g := by
    filter_upwards [nhdsWithin_le_nhds (hasFPowerSeriesAt_iff.1 taylor)] with s sum
    simpa [hasSum_coeff_mul_zpow_iff_nat (zero_le_orderTop_coe _), mul_comm (s ^ _)] using sum
  exact ⟨_, (sum.zpow_mul n).congr (eq.mono fun s eq ↦ by simp [eq])⟩
theorem LaurentSeries.HasSumNearZero.inv : φ⁻¹.HasSumNearZero f⁻¹ := by
  obtain rfl | ne := eq_or_ne φ 0
  · exact (h.eq_zero_iff.1 rfl).mono fun s zero ↦ by simp [zero]
  obtain ⟨ψ, hψ⟩ := h.meromorphicAt.inv.exists_hasSumNearZero
  have one : φ * ψ = 1 := ((h.mul hψ).eq_iff (hasSumNearZero_single 0 1)).2
    ((h.eventually_ne_zero ne).mono (by simp +contextual))
  rwa [inv_eq_of_mul_eq_one_right one]
end
end NearZero
end
end
end

-- Lib.Projective.Smooth.Sys
section
namespace FunctionField
open MvPolynomial Matrix Matrix.Module Module Set TrivSqZeroExt DualNumber
variable {A B ι κ : Type} [CommRing A] [CommRing B] {c d t : ℕ} {f : MvPolynomial ι A}
noncomputable def jacobianMinor (G : κ → MvPolynomial ι A) {c : ℕ} (I : Fin c → κ)
    (J : Fin c → ι) : MvPolynomial ι A :=
  ((Derivation.jacobian pderiv G).submatrix I J).det
variable {G : κ → MvPolynomial ι A} {S S' : Set (MvPolynomial ι A)}
theorem map_jacobianMinor (φ : A →+* B) (I : Fin c → κ) (J : Fin c → ι) :
    map φ (jacobianMinor G I J) = jacobianMinor (fun i => map φ (G i)) I J := by
  rw [jacobianMinor, jacobianMinor, RingHom.map_det]
  congr 1
  ext1 i j
  simp [pderiv_map]
variable [Fintype ι]
variable (t S) in
def IsSmoothSystem : Prop :=
  ∀ (F : Type) [Field F] [Algebra A F] (p : ι → F), p ≠ 0 → (∀ f ∈ S, aeval p f = 0) →
    finrank F (zariskiTangentSpace S p) ≤ t
theorem lt_finrank_zariskiTangentSpace_iff {F : Type} [Field F] [Algebra A F] {p : ι → F}
    (zero : ∀ i, aeval p (G i) = 0) :
    t < finrank F (zariskiTangentSpace (range G) p) ↔
      ∀ I J, aeval p (jacobianMinor G (c := Fintype.card ι - t) I J) = 0 := by
  let M := (Derivation.jacobian pderiv G).map (aeval p)
  have rank_nullity : M.rank + finrank F (zariskiTangentSpace (range G) p) = Fintype.card ι := by
    rw [zariskiTangentSpace_range zero]
    simpa using! M.mulVecLin.finrank_range_add_finrank_ker
  have rank_lt_iff {c} : M.rank < c ↔ ∀ I J, aeval p (jacobianMinor G (c := c) I J) = 0 := by
    simpa [jacobianMinor, AlgHom.map_det] using! Matrix.le_rank_iff_exists_submatrix_det_ne_zero.not
  rw [← rank_lt_iff]
  omega
theorem isSmoothSystem_range_iff : IsSmoothSystem t (range G) ↔
    ∀ (F : Type) [Field F] (φ : A →+* F) (p : ι → F),
      (∀ i, eval₂ φ p (G i) = 0) →
      (∀ I J, eval₂ φ p (jacobianMinor G (c := Fintype.card ι - t) I J) = 0) → p = 0 := by
  constructor
  · intro smooth F _ φ p zero minors
    algebraize [φ]
    by_contra ne
    exact ((lt_finrank_zariskiTangentSpace_iff zero).2 minors).not_ge
      (smooth F p ne (forall_mem_range.2 zero))
  · intro smooth F _ _ p ne zero
    rw [forall_mem_range] at zero
    by_contra! singular
    exact ne (smooth F _ p zero ((lt_finrank_zariskiTangentSpace_iff zero).1 singular))
theorem aeval_smul [Algebra A B] [DecidableEq ι] (g : GL ι A) (p : ι → B) (f : MvPolynomial ι A) :
    aeval (g • p) f = aeval p (aeval g.val.toMvPolynomial f) := by
  rw [comp_aeval_apply]
  congr 2 with i
  simp [toMvPolynomial, aeval_monomial, Units.smul_def, Algebra.smul_def]
theorem isHomogeneous_aeval_toMvPolynomial (M : Matrix ι ι A) (hf : f.IsHomogeneous d) :
    (aeval M.toMvPolynomial f).IsHomogeneous d := by
  simpa using hf.aeval _ M.toMvPolynomial_isHomogeneous
omit [Fintype ι] in
theorem aeval_eq_zero_of_X_pow_mul_mem [Algebra A B] {J : Ideal (MvPolynomial ι A)} {P : ι → B}
    (zero : J ≤ RingHom.ker (aeval P)) {l : ι} (unit : IsUnit (P l))
    (mem : ∃ e : ℕ, X l ^ e * f ∈ J) : aeval P f = 0 := by
  obtain ⟨e, mem⟩ := mem
  simpa [(unit.pow e).mul_right_eq_zero] using zero mem
namespace IsSmoothSystem
variable (hS : IsSmoothSystem t S)
include hS
theorem map (φ : A →+* B) : IsSmoothSystem t (map φ '' S) := by
  rw [← Subtype.range_coe (s := S), isSmoothSystem_range_iff] at hS
  rw [image_eq_range, isSmoothSystem_range_iff]
  intro F _ ψ
  simpa only [← map_jacobianMinor, eval₂_map] using hS F (ψ.comp φ)
theorem of_smul_mapsTo_zeros [DecidableEq ι] (g : GL ι A)
    (maps : ∀ (B : Type) [CommRing B] [Algebra A B] (P : ι → B) (l : ι), IsUnit (P l) →
      (∀ f ∈ S', aeval P f = 0) → ∀ f ∈ S, aeval (g • P) f = 0) : IsSmoothSystem t S' := by
  intro F _ _ p hp zero
  obtain ⟨l, hl : p l ≠ 0⟩ := Function.ne_iff.1 hp
  let e := DistribMulAction.toLinearEquiv F (ι → F) (g.map (algebraMap A F))
  have parts (P : ι → F[ε]) : fst ∘ (g • P) = e (fst ∘ P) ∧ snd ∘ (g • P) = e (snd ∘ P) := by
    constructor <;> ext <;> simp [e, Units.smul_def, fst_sum, snd_sum, ← Algebra.smul_def]
  have moved (w) (hw : w ∈ zariskiTangentSpace S' p) (f) (hf : f ∈ S) :
      aeval (e p) f = 0 ∧ derivAlong (e p) (e w) f = 0 := by
    let P (l : ι) : F[ε] := (p l, w l)
    have root : aeval (g • P) f = 0 := maps _ P l (isUnit_iff_isUnit_fst.2 hl.isUnit)
      (fun h mem ↦ aeval_dualNumber_eq_zero.2 ⟨zero h mem, hw h mem (zero h mem)⟩) f hf
    rwa [aeval_dualNumber_eq_zero, (parts P).1, (parts P).2] at root
  have le : (zariskiTangentSpace S' p).map e.toLinearMap ≤ zariskiTangentSpace S (e p) :=
    Submodule.map_le_iff_le_comap.2 fun w hw f hf _ ↦ (moved w hw f hf).2
  grw [← e.finrank_map_eq, Submodule.finrank_mono le]
  exact hS F _ (by simpa) fun f hf ↦ (moved 0 (zero_mem _) f hf).1
theorem of_X_pow_mul_mem_span (mem : ∀ f ∈ S, ∀ l, ∃ e : ℕ, X l ^ e * f ∈ Ideal.span S') :
    IsSmoothSystem t S' := by
  classical
  exact hS.of_smul_mapsTo_zeros 1 fun _ _ _ P l unit zero f hf ↦ by
    simpa using aeval_eq_zero_of_X_pow_mul_mem (Ideal.span_le.2 zero) unit (mem f hf l)
theorem mono (subset : S ⊆ S') : IsSmoothSystem t S' :=
  hS.of_X_pow_mul_mem_span fun _ mem _ ↦ ⟨0, by simpa using Ideal.subset_span (subset mem)⟩
theorem aeval_toMvPolynomial [DecidableEq ι] (g : GL ι A) :
    IsSmoothSystem t (aeval g.val.toMvPolynomial '' S) :=
  hS.of_smul_mapsTo_zeros g fun _ _ _ _ _ _ zero f hf ↦ (aeval_smul ..).trans (zero _ ⟨f, hf, rfl⟩)
end IsSmoothSystem
end FunctionField
end

-- Lib.Scheme.Model
section
open CategoryTheory CommRingCat FunctionField
open IsLocalRing (closedPoint)
noncomputable section
namespace AlgebraicGeometry
open Scheme (localRing constants)
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}}
  {t : X ⟶ Spec (.of R)} {η : Spec (.of K) ⟶ X} {U V : X.Opens} {y z : X} {f : K}
  {W : ValuationSubring K}
variable (t η) in
structure IsModel : Prop where
  isSchemeTheoreticallyDominant : IsSchemeTheoreticallyDominant η
  comp_eq : η ≫ t = Spec.algebraMap R K
theorem isModel_fromSpecStalk [IsIntegral X] [Algebra R X.functionField]
    (ht : algebraMap R X.functionField = constants t) :
    IsModel (K := X.functionField) t (X.fromSpecStalk (genericPoint X)) where
  isSchemeTheoreticallyDominant := .of_isDominant _
  comp_eq := by
    rw [Spec.algebraMap, ht]
    exact t.fromSpecStalk_comp _
theorem IsModel.of_isPullback {F : Type} [Field F] [Algebra R F] [FaithfulSMul R F]
    [Algebra F K] [IsScalarTower R F K] {Y : Scheme.{0}} {s : Y ⟶ Spec (.of F)}
    {ξ : Spec (.of K) ⟶ Y} (h : IsModel s ξ) [Flat t] {i : Y ⟶ X}
    (square : IsPullback i s t (Spec.algebraMap R F)) : IsModel t (ξ ≫ i) where
  isSchemeTheoreticallyDominant := by
    have : IsSchemeTheoreticallyDominant i := .of_isPullback square.flip
    have : IsSchemeTheoreticallyDominant ξ := h.isSchemeTheoreticallyDominant
    exact inferInstanceAs (IsSchemeTheoreticallyDominant (ξ ≫ i))
  comp_eq := by
    rw [Category.assoc, square.w, ← Category.assoc, h.comp_eq, Spec.algebraMap_comp]
omit [Algebra R K] in
theorem surjectiveOnStalks_comp_of_isPullback {F : Type} [Field F] [Algebra R F]
    [IsFractionRing R F] {Y : Scheme.{0}} {s : Y ⟶ Spec (.of F)} {ξ : Spec (.of K) ⟶ Y}
    [SurjectiveOnStalks ξ] {i : Y ⟶ X} (square : IsPullback i s t (Spec.algebraMap R F)) :
    SurjectiveOnStalks (ξ ≫ i) :=
  have : IsPreimmersion i := MorphismProperty.of_isPullback square.flip inferInstance
  inferInstance
theorem exists_eq_div_of_surjectiveOnStalks {A : Type} [CommRing A] {φ : A →+* K}
    {j : Spec (.of A) ⟶ X} [SurjectiveOnStalks η] (h : Spec.map (ofHom φ) ≫ j = η) (f : K) :
    ∃ a b, f = φ a / φ b := by
  subst h
  have surjective : φ.SurjectiveOnStalks :=
    SurjectiveOnStalks.Spec_iff.1 (.of_comp (Spec.map (ofHom φ)) j)
  obtain ⟨a, b, c, hc, hb, eq⟩ :=
    RingHom.surjectiveOnStalks_iff_forall_ideal.1 surjective ⊥ bot_ne_top f
  exact ⟨a, b, eq_div_of_mul_eq hb (mul_left_cancel₀ hc (by linear_combination eq))⟩
namespace IsModel
variable (h : IsModel t η)
include h
theorem isIntegral : IsIntegral X :=
  have := h.isSchemeTheoreticallyDominant
  .of_isSchemeTheoreticallyDominant η
theorem top_le_preimage_of_mem (hy : y ∈ U) : ⊤ ≤ η ⁻¹ᵁ U := by
  have := h.isSchemeTheoreticallyDominant
  obtain ⟨p, hp⟩ : ∃ p, η p ∈ U := η.denseRange.exists_mem_open U.isOpen ⟨y, hy⟩
  exact fun q _ ↦ Subsingleton.elim p q ▸ hp
theorem apply_closedPoint_specializes (y : X) : η (closedPoint K) ⤳ y :=
  specializes_iff_forall_open.2 fun U hU hy ↦ h.top_le_preimage_of_mem (U := ⟨U, hU⟩) hy trivial
theorem flat : Flat η :=
  have := h.isIntegral
  .of_forall_eq_genericPoint fun p ↦ Subsingleton.elim (closedPoint K) p ▸
    ((h.apply_closedPoint_specializes _).antisymm (genericPoint_specializes _)).eq
def stalkMap (y : X) : X.presheaf.stalk y →+* K :=
  (X.presheaf.stalkSpecializes
    (h.apply_closedPoint_specializes y) ≫ Scheme.stalkClosedPointTo η).hom
theorem specMap_stalkMap_fromSpecStalk (y : X) :
    Spec.map (ofHom (h.stalkMap y)) ≫ X.fromSpecStalk y = η := by
  simpa [stalkMap] using Scheme.Spec_stalkClosedPointTo_fromSpecStalk η
theorem specMap_stalkMap_fromSpecStalk_assoc (y : X) {Y : Scheme.{0}} (f : X ⟶ Y) :
    Spec.map (ofHom (h.stalkMap y)) ≫ X.fromSpecStalk y ≫ f = η ≫ f := by
  rw [← Category.assoc, h.specMap_stalkMap_fromSpecStalk]
theorem stalkMap_germ (hy : y ∈ U) (a : Γ(X, U)) :
    h.stalkMap y (X.presheaf.germ U y hy a) = sectionValue η U a := by
  rw [stalkMap, hom_comp, RingHom.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    stalkClosedPointTo_germ]
theorem stalkMap_stalkSpecializes (hz : z ⤳ y) (a : X.presheaf.stalk y) :
    h.stalkMap z (X.presheaf.stalkSpecializes hz a) = h.stalkMap y a := by
  simp [stalkMap]
theorem stalkMap_injective (y : X) : Function.Injective (h.stalkMap y) :=
  have := h.isIntegral
  funext (h.stalkMap_stalkSpecializes (genericPoint_specializes y)) ▸
    (h.stalkMap (genericPoint X)).injective.comp (IsFractionRing.injective _ X.functionField)
theorem sectionValue_injective (hU : ⊤ ≤ η ⁻¹ᵁ U) : Function.Injective (sectionValue η U) :=
  have := h.isIntegral
  have mem : η (closedPoint K) ∈ U := hU trivial
  funext (h.stalkMap_germ mem) ▸
    (h.stalkMap_injective _).comp (germ_injective_of_isIntegral X _ mem)
def stalk (y : X) : Subalgebra R K where
  toSubsemiring := (h.stalkMap y).rangeS
  algebraMap_mem' r := ⟨_, (h.stalkMap_germ (U := ⊤) trivial _).trans
    (sectionValue_constSection h.comp_eq le_top r)⟩
theorem mem_stalk : f ∈ h.stalk y ↔ ∃ U : X.Opens, y ∈ U ∧ ∃ a, sectionValue η U a = f := by
  refine ⟨?_, fun ⟨U, hy, a, eq⟩ ↦ ⟨_, (h.stalkMap_germ hy a).trans eq⟩⟩
  rintro ⟨s, rfl⟩
  obtain ⟨U, hy, a, rfl⟩ := X.presheaf.exists_germ_eq s
  exact ⟨U, hy, a, (h.stalkMap_germ hy a).symm⟩
theorem stalk_le_of_specializes (hz : z ⤳ y) : h.stalk y ≤ h.stalk z :=
  fun _ ⟨a, value⟩ ↦ ⟨_, (h.stalkMap_stalkSpecializes hz a).trans value⟩
instance (y : X) : IsLocalRing (h.stalk y) :=
  ((h.stalkMap y).equivOfRangeEq (h.stalkMap_injective y) rfl).isLocalRing
section FunctionField
variable [IsIntegral X] {g : X.functionField}
theorem stalkMap_constants (r : R) :
    h.stalkMap (genericPoint X) (constants t r) = algebraMap R K r := by
  rw [← germ_constSection, stalkMap_germ, sectionValue_constSection h.comp_eq le_top]
theorem stalkMap_mem_stalk_iff : h.stalkMap (genericPoint X) g ∈ h.stalk y ↔ g ∈ localRing y :=
  exists_congr fun a ↦ by
    rw [← h.stalkMap_stalkSpecializes (genericPoint_specializes y)]
    exact (h.stalkMap_injective _).eq_iff
end FunctionField
theorem isUnitIn_stalkMap_iff_isUnit {a : X.presheaf.stalk y} :
    IsUnitIn (h.stalk y) (h.stalkMap y a) ↔ IsUnit a :=
  let e : _ ≃+* h.stalk y := (h.stalkMap y).equivOfRangeEq (h.stalkMap_injective y) rfl
  (isUnitIn_iff_isUnit (a := e a)).trans (MulEquiv.isUnit_map e)
theorem mem_basicOpen_iff (hy : y ∈ U) (a : Γ(X, U)) :
    y ∈ X.basicOpen a ↔ IsUnitIn (h.stalk y) (sectionValue η U a) := by
  rw [X.mem_basicOpen a y hy, ← h.stalkMap_germ hy, isUnitIn_stalkMap_iff_isUnit]
theorem mem_asIdeal_iff {r : R} :
    r ∈ (t y).asIdeal ↔ ¬IsUnitIn (h.stalk y) (algebraMap R K r) := by
  have basicOpen_eq : X.basicOpen (t.constSection ⊤ r) = t ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
    rw [← basicOpen_eq_of_affine (R := .of R)]
    exact (Scheme.basicOpen_appLE t ⊤ ⊤ le_top _).trans (top_inf_eq _)
  calc r ∈ (t y).asIdeal
    _ ↔ y ∉ X.basicOpen (t.constSection ⊤ r) := by
      rw [basicOpen_eq]
      exact not_not.symm
    _ ↔ ¬IsUnitIn (h.stalk y) (algebraMap R K r) := by
      rw [h.mem_basicOpen_iff trivial, sectionValue_constSection h.comp_eq le_top]
theorem exists_isCentre_of_isOver [UniversallyClosed t] (hW : W.IsOver R) : ∃ y, IsCentre η W y :=
  AlgebraicGeometry.exists_isCentre t h.comp_eq hW
theorem dominates_comap_stalk {L : Type} [Field L] {i : K →+* L} {W : ValuationSubring L}
    (centre : IsCentre (Spec.map (ofHom i) ≫ η) W y) : Dominates (W.comap i) (h.stalk y) := by
  refine ⟨fun f hf ↦ ?_, fun f hf unit ↦ ?_⟩
  all_goals
    obtain ⟨U, hy, a, rfl⟩ := h.mem_stalk.1 hf
    have value : sectionValue (Spec.map (ofHom i) ≫ η) U a = i (sectionValue η U a) :=
      sectionValue_specMap_comp (h.top_le_preimage_of_mem hy) i a
  · exact W.mem_comap.2 (value ▸ centre.sectionValue_mem hy a)
  · have nonvanishing : y ∈ X.basicOpen a := by
      rw [centre.mem_basicOpen_iff hy, value]
      exact (W.valuation_comap_eq_one_iff i).1 unit
    exact ((h.mem_basicOpen_iff hy a).1 nonvanishing).inv_mem
theorem dominates_stalk (centre : IsCentre η W y) : Dominates W (h.stalk y) :=
  h.dominates_comap_stalk (i := .id K) (by simpa)
theorem isCentre_of_dominates (hW : Dominates W (h.stalk y)) : IsCentre η W y :=
  isCentre_of_specMap_comp_eq (h.specMap_stalkMap_fromSpecStalk y)
    Scheme.fromSpecStalk_closedPoint (fun a ↦ hW.subset ⟨a, rfl⟩) fun a ↦
      (hW.valuation_lt_one_iff_not_isUnitIn ⟨a, rfl⟩).trans h.isUnitIn_stalkMap_iff_isUnit.not
theorem exists_isCentre (y : X) : ∃ W, IsCentre η W y := by
  obtain ⟨W, chevalley⟩ := (IsLocalRing.maximalIdeal _).exists_valuationSubring_lt_one_iff
    (h.stalkMap y) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact ⟨W, isCentre_of_specMap_comp_eq (h.specMap_stalkMap_fromSpecStalk y)
    Scheme.fromSpecStalk_closedPoint (chevalley · |>.1) (chevalley · |>.2)⟩
theorem isOver_of_isCentre (centre : IsCentre η W y) : W.IsOver R :=
  .of_subalgebra_subset (h.dominates_stalk centre).subset
omit h in
structure IsAffineChart (h : IsModel t η) (U : X.Opens) (A : Subalgebra R K) : Prop where
  isAffineOpen : IsAffineOpen U
  le_preimage : ⊤ ≤ η ⁻¹ᵁ U
  range_sectionValue : Set.range (sectionValue η U) = A
theorem exists_isAffineChart_of_isAffineOpen (hU : IsAffineOpen U) (hy : y ∈ U) :
    ∃ A, h.IsAffineChart U A :=
  have inside := h.top_le_preimage_of_mem hy
  ⟨{ (sectionValueHom inside).rangeS with
      algebraMap_mem' r := ⟨_, sectionValue_constSection h.comp_eq inside r⟩ }, hU, inside, rfl⟩
theorem exists_isAffineChart (y : X) : ∃ U A, y ∈ U ∧ h.IsAffineChart U A := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  obtain ⟨A, chart⟩ := h.exists_isAffineChart_of_isAffineOpen hU hy
  exact ⟨U, A, hy, chart⟩
namespace IsAffineChart
omit h
variable {h : IsModel t η} {A : Subalgebra R K} (hU : h.IsAffineChart U A)
include hU
theorem le_stalk (hy : y ∈ U) : A ≤ h.stalk y :=
  fun _ ha ↦ h.mem_stalk.2 ⟨U, hy, hU.range_sectionValue.ge ha⟩
theorem isOver_of_isCentre (centre : IsCentre η W y) (hy : y ∈ U) : W.IsOver A :=
  fun a ↦ (h.dominates_stalk centre).subset (hU.le_stalk hy a.2)
theorem genericPoint_mem [IsIntegral X] : genericPoint X ∈ U :=
  AlgebraicGeometry.genericPoint_mem (x := η (closedPoint K)) (hU.le_preimage trivial)
def equiv : Γ(X, U) ≃+* A :=
  (sectionValueHom hU.le_preimage).equivOfRangeEq (h.sectionValue_injective hU.le_preimage)
    hU.range_sectionValue
@[simp]
theorem coe_equiv (s : Γ(X, U)) : (hU.equiv s : K) = sectionValue η U s := rfl
theorem sectionValue_equiv_symm (a : A) : sectionValue η U (hU.equiv.symm a) = a := by
  rw [← hU.coe_equiv, RingEquiv.apply_symm_apply]
theorem stalk_eq_localAt (centre : IsCentre η W y) (hy : y ∈ U) : h.stalk y = localAt A W := by
  refine le_antisymm ?_ ((h.dominates_stalk centre).localAt_le (hU.le_stalk hy))
  rintro _ ⟨s, rfl⟩
  let := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hU.isAffineOpen.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨a, b⟩, fraction⟩ :=
    IsLocalization.surj (hU.isAffineOpen.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl s
  have nonvanishing : y ∈ X.basicOpen b.1 :=
    (X.mem_basicOpen _ y hy).2 (IsLocalization.map_units _ b)
  have cleared : sectionValue η U b * h.stalkMap y s = sectionValue η U a := by
    simpa only [← h.stalkMap_germ hy, map_mul, mul_comm] using! congrArg (h.stalkMap y) fraction
  exact mem_localAt.2 ⟨_, (hU.equiv b).2, (centre.mem_basicOpen_iff hy b).1 nonvanishing,
    Set.mem_of_eq_of_mem cleared (hU.equiv a).2⟩
theorem exists_etale {V : X.Opens} (hV : IsAffineOpen V) (le : V ≤ U) (mem : ⊤ ≤ η ⁻¹ᵁ V) :
    ∃ φ : A →+* Γ(X, V), φ.Etale ∧ ∀ a, sectionValue η V (φ a) = a := by
  have restrict := Scheme.Hom.etale_appLE (𝟙 X) hU.isAffineOpen hV le
  refine ⟨_, RingHom.Etale.respectsIso.2 _ hU.equiv.symm restrict, fun a ↦ ?_⟩
  exact (sectionValue_appLE mem (𝟙 X) le _).trans (hU.sectionValue_equiv_symm a)
def fromSpec : Spec (.of A) ⟶ X := Spec.map hU.equiv.toCommRingCatIso.hom ≫ hU.isAffineOpen.fromSpec
instance : IsOpenImmersion hU.fromSpec := by
  rw [fromSpec]
  infer_instance
theorem range_fromSpec : Set.range hU.fromSpec = U := by
  rw [fromSpec, Scheme.Hom.comp_base, TopCat.coe_comp,
    (Scheme.Hom.surjective _).range_comp, hU.isAffineOpen.range_fromSpec]
theorem sectionValue_comp_fromSpec {B : Type} [CommRing B] (φ : A →+* B) (s : Γ(X, U)) :
    sectionValue (Spec.map (ofHom φ) ≫ hU.fromSpec) U s = φ (hU.equiv s) := by
  rw [fromSpec, ← Spec.map_comp_assoc, ← ofHom_hom (_ ≫ _),
    sectionValue_specMap_comp hU.isAffineOpen.fromSpec_preimage_self.ge, sectionValue_fromSpec]
  rfl
theorem specMap_algebraMap_fromSpec : Spec.algebraMap A K ≫ hU.fromSpec = η := by
  rw [fromSpec, ← Spec.map_comp_assoc]
  exact specMap_sectionValueHom_comp_fromSpec hU.isAffineOpen hU.le_preimage
theorem exists_isCentre (hW : W.IsOver A) : ∃ y ∈ U, IsCentre η W y := by
  simpa only [hU.range_fromSpec] using!
    exists_isCentre_mem_range hU.specMap_algebraMap_fromSpec hW
theorem mem_iff_forall_mem_stalk : f ∈ A ↔ ∀ y ∈ U, f ∈ h.stalk y := by
  refine ⟨fun hf y hy ↦ hU.le_stalk hy hf, fun regular ↦ mem_of_forall_mem_localAt fun W hW ↦ ?_⟩
  obtain ⟨y, hy, centre⟩ := hU.exists_isCentre (hW ·.2)
  exact hU.stalk_eq_localAt centre hy ▸ regular y hy
theorem algebraMap_comp_fromSpec (L : Type) [Field L] [Algebra K L] :
    Spec.algebraMap A L ≫ hU.fromSpec = Spec.algebraMap K L ≫ η := by
  rw [← Spec.algebraMap_comp A K L, Category.assoc, hU.specMap_algebraMap_fromSpec]
theorem mem_iff_of_isCentre [IsSeparated t] (centre : IsCentre η W y) :
    y ∈ U ↔ W.IsOver A :=
  have := t.isSeparated_source
  ⟨hU.isOver_of_isCentre centre, fun hW ↦
    centre.mem_of_sectionValue_mem hU.isAffineOpen hU.le_preimage (hW <| hU.equiv ·)⟩
omit hU in
theorem mem_of_subset [IsSeparated t] {G : Set K} (hU : h.IsAffineChart U (Algebra.adjoin R G))
    (centre : IsCentre η W y) (subset : G ⊆ W) : y ∈ U :=
  (hU.mem_iff_of_isCentre centre).2
    fun a ↦ (adjoin_subset_iff (h.isOver_of_isCentre centre)).2 subset a.2
theorem mem_iff_le_stalk [IsSeparated t] : y ∈ U ↔ A ≤ h.stalk y := by
  obtain ⟨W, centre⟩ := h.exists_isCentre y
  exact ⟨hU.le_stalk,
    fun le ↦ (hU.mem_iff_of_isCentre centre).2 fun a ↦ (h.dominates_stalk centre).subset (le a.2)⟩
theorem isFractionRing [SurjectiveOnStalks η] : IsFractionRing A K :=
  .of_field _ _ (exists_eq_div_of_surjectiveOnStalks hU.specMap_algebraMap_fromSpec)
theorem nonempty_algEquiv_functionField [IsIntegral X] [IsFractionRing A K]
    [Algebra R X.functionField] (ht : algebraMap R X.functionField = constants t) :
    Nonempty (K ≃ₐ[R] X.functionField) := by
  let i : X.functionField →+* K := h.stalkMap (genericPoint X)
  have mem (a : A) : a.1 ∈ i.fieldRange := hU.le_stalk hU.genericPoint_mem a.2
  have onto : Function.Surjective i := fun f ↦
    have ⟨a, b, _, eq⟩ := IsFractionRing.div_surjective A f
    eq ▸ div_mem (mem a) (mem b)
  have linear (r) : i (algebraMap R _ r) = algebraMap R K r := ht ▸ h.stalkMap_constants r
  exact ⟨.symm (.ofBijective ⟨i, linear⟩ ⟨i.injective, onto⟩)⟩
theorem equiv_constSection (r : R) : hU.equiv (t.constSection U r) = algebraMap R A r :=
  Subtype.ext (sectionValue_constSection h.comp_eq hU.le_preimage r)
theorem fromSpec_comp : hU.fromSpec ≫ t = Spec.algebraMap R A :=
  eq_of_specMap_comp_eq (φ := algebraMap A K) Subtype.val_injective <| by
    rw [← Category.assoc, hU.specMap_algebraMap_fromSpec, h.comp_eq, Spec.algebraMap_comp]
abbrev toAffineChart : Curve.AffineChart t where
  Ring := A
  ι := hU.fromSpec
  ι_comp := hU.fromSpec_comp
end IsAffineChart
theorem stalk_eq_localAt_stalk (centre : IsCentre η W z) (hz : z ⤳ y) :
    h.stalk z = localAt (h.stalk y) W := by
  obtain ⟨U, A, hy, chart⟩ := h.exists_isAffineChart y
  refine le_antisymm ?_ ((h.dominates_stalk centre).localAt_le (h.stalk_le_of_specializes hz))
  rw [chart.stalk_eq_localAt centre (hz.mem_open U.isOpen hy)]
  exact localAt_mono (chart.le_stalk hy) W
theorem isAffineChart_preimage {P : Scheme.{0}} {c : X ⟶ P} [IsClosedImmersion c]
    {g : Spec (.of K) ⟶ P} (hg : η ≫ c = g) {V : P.Opens} (affine : IsAffineOpen V)
    (inside : ⊤ ≤ g ⁻¹ᵁ V) {A : Subalgebra R K} (range_eq : Set.range (sectionValue g V) = A) :
    h.IsAffineChart (c ⁻¹ᵁ V) A := by
  subst hg
  refine ⟨affine.preimage c, inside, ?_⟩
  rw [← range_eq, ← (c.app_surjective V affine).range_comp]
  exact congrArg Set.range (funext (sectionValue_app c))
theorem exists_stalk_eq_localAt (y : X) :
    ∃ U A W, h.IsAffineChart U A ∧ h.stalk y = localAt A W :=
  have ⟨W, centre⟩ := h.exists_isCentre y
  have ⟨U, A, hy, chart⟩ := h.exists_isAffineChart y
  ⟨U, A, W, chart, chart.stalk_eq_localAt centre hy⟩
instance isFractionRing_stalk [SurjectiveOnStalks η] (y : X) : IsFractionRing (h.stalk y) K := by
  obtain ⟨U, A, W, chart, eq⟩ := h.exists_stalk_eq_localAt y
  have := chart.isFractionRing
  exact eq ▸ inferInstance
instance essFiniteType_stalk [LocallyOfFiniteType t] (y : X) :
    Algebra.EssFiniteType R (h.stalk y) := by
  obtain ⟨U, A, W, chart, eq⟩ := h.exists_stalk_eq_localAt y
  have := chart.toAffineChart.finiteType
  exact eq ▸ inferInstance
instance formallySmooth_stalk [Smooth t] (y : X) : Algebra.FormallySmooth R (h.stalk y) := by
  obtain ⟨U, A, W, chart, eq⟩ := h.exists_stalk_eq_localAt y
  have := chart.toAffineChart.smooth
  exact eq ▸ inferInstance
section Morphism
variable {R' K' : Type} [CommRing R'] [Field K'] [Algebra R' K'] {X' : Scheme.{0}}
  {t' : X' ⟶ Spec (.of R')} {η' : Spec (.of K') ⟶ X'} (h' : IsModel t' η') {π : X' ⟶ X}
  {i : K →+* K'} (hπ : η' ≫ π = Spec.map (ofHom i) ≫ η)
include hπ
theorem stalkMap_stalkMap (y' : X') (a : X.presheaf.stalk (π y')) :
    h'.stalkMap y' (π.stalkMap y' a) = i (h.stalkMap (π y') a) := by
  obtain ⟨U, hy, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have hy' : y' ∈ π ⁻¹ᵁ U := hy
  rw [π.germ_stalkMap_apply, h'.stalkMap_germ hy', stalkMap_germ, sectionValue_app, hπ,
    sectionValue_specMap_comp (h.top_le_preimage_of_mem hy)]
theorem map_mem_stalk {y' : X'} (hf : f ∈ h.stalk (π y')) : i f ∈ h'.stalk y' := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, h.stalkMap_stalkMap h' hπ y' a⟩
end Morphism
section Extension
variable {Z : Scheme.{0}} {s : Z ⟶ Spec (.of R)} {ξ : Spec (.of K) ⟶ Z}
theorem hom_ext_of_isSeparated [Z.IsSeparated] {f g : X ⟶ Z} (eq : η ≫ f = η ≫ g) : f = g :=
  have := h.isSchemeTheoreticallyDominant
  ext_of_isSchemeTheoreticallyDominant η eq
theorem exists_extension_of_forall_mem_stalk [IsSeparated s] [LocallyOfFiniteType s]
    (hξ : ξ ≫ s = Spec.algebraMap R K)
    (defined : ∀ y, ∃ (A : CommRingCat) (φ : A ⟶ .of K) (l : Spec A ⟶ Z),
      Spec.map φ ≫ l = ξ ∧ ∀ a, φ a ∈ h.stalk y) : ∃ f : X ⟶ Z, η ≫ f = ξ ∧ f ≫ s = t := by
  have := h.isIntegral
  have := s.isSeparated_source
  have lifts (y) : ∃ p, Spec.map (ofHom (h.stalkMap y)) ≫ p = ξ :=
    have ⟨_, _, _, factors, mem⟩ := defined y
    exists_specMap_comp_eq factors (h.stalkMap_injective y) mem
  choose p hp using lifts
  have over_base (y) : p y ≫ s = X.fromSpecStalk y ≫ t :=
    eq_of_specMap_comp_eq (h.stalkMap_injective y) <| by
      rw [← Category.assoc, hp, h.specMap_stalkMap_fromSpecStalk_assoc, hξ, h.comp_eq]
  have same (y) : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ p y = p _ :=
    eq_of_specMap_comp_eq (h.stalkMap_injective _) <| by
      rw [hp, ← hp y, ← Spec.map_comp_assoc]
      simp [stalkMap]
  obtain ⟨f, over_R, germ⟩ := exists_fromSpecStalk_comp_eq over_base same
  exact ⟨f, by rw [← h.specMap_stalkMap_fromSpecStalk_assoc (genericPoint X), germ, hp], over_R⟩
theorem exists_comp_eq_of_isProper [IsProper s] (hξ : ξ ≫ s = Spec.algebraMap R K)
    (valuative : ∀ W y, Dominates W (h.stalk y) → (W : Set K) ⊆ h.stalk y) :
    ∃ f : X ⟶ Z, η ≫ f = ξ ∧ f ≫ s = t :=
  h.exists_extension_of_forall_mem_stalk hξ fun y ↦ by
    obtain ⟨W, centre⟩ := h.exists_isCentre y
    have subset : (W : Set K) ⊆ h.stalk y := valuative W y (h.dominates_stalk centre)
    obtain ⟨-, l, extension, -⟩ :=
      AlgebraicGeometry.exists_isCentre s hξ (h.isOver_of_isCentre centre)
    exact ⟨_, _, l, extension, fun a ↦ subset a.2⟩
end Extension
end IsModel
section FunctionField
variable [IsIntegral X] [Algebra R X.functionField]
  (h : IsModel (K := X.functionField) t (X.fromSpecStalk (genericPoint X)))
theorem mem_stalk_fromSpecStalk_iff {g : X.functionField} : g ∈ h.stalk y ↔ g ∈ localRing y :=
  exists_congr fun a ↦ by
    obtain ⟨U, hy, a, rfl⟩ := X.presheaf.exists_germ_eq a
    rw [h.stalkMap_germ, algebraMap_germ, ← sectionValue_fromSpecStalk]
    rfl
end FunctionField
end AlgebraicGeometry
end
end

-- Lib.Scheme.LimitPoint
section
open CategoryTheory CommRingCat Limits Topology IsLocalRing
noncomputable section
namespace AlgebraicGeometry
open Scheme (localRing)
variable {Y : Scheme.{0}} {V : Y.Opens}
theorem exists_sectionValue_mul_eq_of_isUnit {R Ω : Type} [CommRing R] [Field Ω]
    (r : Spec (.of R) ⟶ Y) {f : R →+* Ω} (hf : (Spec.map (ofHom f) ≫ r) (closedPoint Ω) ∈ V)
    (s : Γ(Y, V)) :
    ∃ a d, f d ≠ 0 ∧ ∀ {T : Type} [CommRing T] (χ : R →+* T), IsUnit (χ d) →
      ⊤ ≤ (Spec.map (ofHom χ) ≫ r) ⁻¹ᵁ V ∧ sectionValue (Spec.map (ofHom χ) ≫ r) V s * χ d =
        χ a := by
  obtain ⟨_, ⟨d, rfl⟩, hd, subset⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hf (r ⁻¹ᵁ V).isOpen
  let P := Spec.algebraMap R (Localization.Away d) ≫ r
  have mem : ⊤ ≤ P ⁻¹ᵁ V := fun y _ ↦
    subset ((PrimeSpectrum.localization_away_comap_range _ d).subset ⟨y, rfl⟩)
  obtain ⟨n, a, fraction⟩ := IsLocalization.Away.surj d (sectionValue P V s)
  have ne : f d ≠ 0 := (notMem_maximalIdeal.1 hd).ne_zero
  refine ⟨a * d, d ^ (n + 1), by simpa using ne, fun {T} _ χ unit ↦ ?_⟩
  let χ' : Localization.Away d →+* T := IsLocalization.Away.lift d (g := χ) (by simpa using unit)
  have factors : Spec.map (ofHom χ) ≫ r = Spec.map (ofHom χ') ≫ P := by
    rw [← Spec.map_comp_assoc, ← ofHom_comp, IsLocalization.Away.lift_comp]
  rw [factors, sectionValue_specMap_comp mem]
  have value : χ' (sectionValue P V s) * χ d ^ n = χ a := by simpa [χ'] using congrArg χ' fraction
  exact ⟨le_preimage_specMap_comp mem χ', by rw [map_pow, pow_succ, ← mul_assoc, value, map_mul]⟩
section Limit
open Filter TopologicalSpace Ultrafilter.Ultraproduct
variable {ι : Type} (𝒰 : Ultrafilter ι) {R S : ι → Type} [∀ i, Field (R i)] [∀ i, Field (S i)]
  {X : Scheme.{0}} [IsNoetherian X] [IsNoetherian Y] (p p' : ∀ i, Spec (.of (R i)) ⟶ X)
theorem exists_evalRingHom_comp_eq :
    ∃ P, (fun i ↦ Spec.map (ofHom (Pi.evalRingHom R i)) ≫ P) = p :=
  pointsPi_surjective (fun i ↦ .of (R i)) X p
def limitPoint : Spec (.of (𝒰.Product R)) ⟶ X :=
  Spec.map (ofHom 𝒰.classOf) ≫ (exists_evalRingHom_comp_eq p).choose
variable {𝒰 p p'}
theorem limitPoint_specMap_comp {A : Type} [CommRing A] (φ : ∀ i, A →+* R i)
    (P : Spec (.of A) ⟶ X) : limitPoint 𝒰 (fun i ↦ Spec.map (ofHom (φ i)) ≫ P) =
      Spec.map (ofHom (𝒰.classOf.comp (.pi φ))) ≫ P := by
  rw [ofHom_comp, Spec.map_comp_assoc]
  refine congrArg _ (pointsPi_injective (fun i ↦ .of (R i)) X ?_)
  exact (exists_evalRingHom_comp_eq _).choose_spec.trans
    (funext fun i ↦ Spec.map_comp_assoc (ofHom (.pi φ)) (ofHom (Pi.evalRingHom R i)) P)
theorem limitPoint_comp (f : X ⟶ Y) : limitPoint 𝒰 (p · ≫ f) = limitPoint 𝒰 p ≫ f := by
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  simp only [Category.assoc, limitPoint_specMap_comp]
theorem limitPoint_map (ψ : ∀ i, R i →+* S i) :
    limitPoint 𝒰 (fun i ↦ Spec.map (ofHom (ψ i)) ≫ p i) =
      Spec.map (ofHom (map 𝒰 ψ)) ≫ limitPoint 𝒰 p := by
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  simp only [← Spec.map_comp_assoc, ← ofHom_comp, limitPoint_specMap_comp]
  rfl
theorem limitPoint_mem_iff {V : X.Opens} :
    limitPoint 𝒰 p (closedPoint _) ∈ V ↔ ∀ᶠ i in 𝒰, p i (closedPoint _) ∈ V := by
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  have compact : IsCompact (P ⁻¹' V) :=
    QuasiCompact.isCompact_preimage _ V.isOpen (NoetherianSpace.isCompact _)
  obtain ⟨s, hs⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨compact, (P ⁻¹ᵁ V).isOpen⟩
  have mem_iff {E : Type} [Field E] (χ : (∀ i, R i) →+* E) :
      (Spec.map (ofHom χ) ≫ P) (closedPoint E) ∈ V ↔ ∃ d ∈ s, χ d ≠ 0 :=
    (Set.ext_iff.1 hs (.comap χ (closedPoint E))).symm.trans
      (by simp [Set.not_subset, closedPoint])
  simp only [limitPoint_specMap_comp, mem_iff, RingHom.comp_apply, classOf_ne_zero_iff]
  exact (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).symm
theorem limitPoint_mem_iff_of_isClosed {Z : Set X} (closed : IsClosed Z) :
    limitPoint 𝒰 p (closedPoint _) ∈ Z ↔ ∀ᶠ i in 𝒰, p i (closedPoint _) ∈ Z := by
  rw [← not_iff_not, ← Ultrafilter.eventually_not]
  exact limitPoint_mem_iff (V := ⟨Zᶜ, closed.isOpen_compl⟩)
theorem sectionValue_limitPoint {V : X.Opens} (mem : limitPoint 𝒰 p (closedPoint _) ∈ V)
    (s : Γ(X, V)) :
    sectionValue (limitPoint 𝒰 p) V s = 𝒰.classOf fun i ↦ sectionValue (p i) V s := by
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  rw [limitPoint_specMap_comp] at mem ⊢
  obtain ⟨a, d, ne, fraction⟩ := exists_sectionValue_mul_eq_of_isUnit P mem s
  let v i : R i := sectionValue (Spec.map (ofHom (Pi.evalRingHom R i)) ≫ P) V s
  have terms : ∀ᶠ i in 𝒰, v i * d i = a i :=
    (classOf_ne_zero_iff.1 ne).mono fun i ne ↦ (fraction (Pi.evalRingHom R i) ne.isUnit).2
  have classes : 𝒰.classOf v * 𝒰.classOf d = 𝒰.classOf a := classOf_eq_iff.2 terms
  exact mul_right_cancel₀ ne ((fraction _ ne.isUnit).2.trans classes.symm)
theorem evalAt_limitPoint [IsIntegral X] (f) :
    evalAt (limitPoint 𝒰 p) f = 𝒰.classOf fun i ↦ evalAt (p i) f := by
  by_cases hf : f ∈ localRing (limitPoint 𝒰 p (closedPoint _))
  ·
    obtain ⟨V, -, mem, s, rfl⟩ := mem_localRing_iff.1 hf
    rw [evalAt_germ mem, sectionValue_limitPoint mem, classOf_eq_iff]
    exact (limitPoint_mem_iff.1 mem).mono fun i inside ↦ (evalAt_germ inside s).symm
  ·
    have irregular : ∀ᶠ i in 𝒰, f ∉ localRing (p i (closedPoint _)) :=
      (limitPoint_mem_iff_of_isClosed (isOpen_setOf_mem_localRing f).isClosed_compl).1 hf
    rw [evalAt_of_notMem hf, eq_comm, classOf_eq_zero_iff]
    exact irregular.mono fun _ ↦ evalAt_of_notMem
variable (t : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType t]
include t
theorem limitPoint_eq_iff [IsSeparated t] :
    limitPoint 𝒰 p = limitPoint 𝒰 p' ↔ ∀ᶠ i in 𝒰, p i = p' i := by
  have : IsNoetherian (pullback t t) := {}
  let pair {E : Type} [Field E] (r r' : Spec (.of E) ⟶ X) : Spec (.of E) ⟶ pullback t t :=
    pullback.lift r r' (hom_ext_spec_rat ..)
  have eq_iff {E : Type} [Field E] (r r' : Spec (.of E) ⟶ X) :
      r = r' ↔ pair r r' (closedPoint E) ∈ Set.range (pullback.diagonal t) := by
    have factors : r = r' ↔ ∃ q, q ≫ pullback.diagonal t = pair r r' := by
      simp [pullback.hom_ext_iff, pair]
    exact factors.trans ⟨fun ⟨q, hq⟩ ↦ ⟨q _, congr($hq _)⟩, exists_comp_eq_of_mem_range _⟩
  have limit : pair (limitPoint 𝒰 p) (limitPoint 𝒰 p') =
      limitPoint 𝒰 fun i ↦ pair (p i) (p' i) := by
    ext1 <;> simp [pair, ← limitPoint_comp]
  simp only [eq_iff, limit]
  exact limitPoint_mem_iff_of_isClosed (pullback.diagonal t).isClosedEmbedding.isClosed_range
theorem exists_limitPoint_eq {k : Type} [Field k] [CharZero k]
    (q : Spec (.of (𝒰.Product fun _ ↦ k)) ⟶ X) : ∃ p, limitPoint 𝒰 p = q := by
  obtain ⟨c, mem⟩ := Curve.exists_affineChart t (q (closedPoint _))
  obtain ⟨φ, rfl⟩ := exists_eq_specMap_comp c.ι q mem
  obtain ⟨ρ, rfl⟩ := exists_classOf_comp_eq φ
  exact ⟨_, limitPoint_specMap_comp ρ c.ι⟩
end Limit
end AlgebraicGeometry
end
end

-- Lib.Derivation.ComplexFlow
section
open Finset Metric PowerSeries
open scoped NNReal
namespace PowerSeries
variable {k : Type*} [CommRing k] [Algebra k ℂ] {r : ℝ≥0} {f : ℂ⟦X⟧} {t : ℂ}
noncomputable def sumAt (f : ℂ⟦X⟧) (t : ℂ) : ℂ := ∑' n : ℕ, coeff n f * t ^ n
@[simp]
theorem sumAt_zero : f.sumAt 0 = constantCoeff f := by
  rw [sumAt, tsum_eq_single 0 (by simp +contextual)]
  simp
@[simp]
theorem sumAt_C (c : ℂ) : (C c).sumAt t = c := by simp [sumAt, coeff_C]
theorem SizeLE.sum_norm_le {B : ℝ} (hf : SizeLE r f B) (ht : t ∈ ball 0 r) (S : Finset ℕ) :
    ∑ n ∈ S, ‖coeff n f * t ^ n‖ ≤ B := by
  obtain ⟨N, subset⟩ := S.exists_nat_subset_range
  grw [subset, ← hf N, majorant_apply, norm_mul_le, norm_pow_le, mem_ball_zero_iff.1 ht]
theorem majorant_succ_le (n : ℕ) :
    majorant r (n + 1) f ≤ ‖f.constantCoeff‖ + r * majorant r n f.derivative := by
  rw [majorant_apply, sum_range_succ', add_comm, majorant_apply, mul_sum]
  refine add_le_add (by simp) (sum_le_sum fun j _ ↦ ?_)
  have one_le : 1 ≤ ‖(j + 1 : ℂ)‖ := by norm_cast; simp
  grw [coeff_derivative, norm_mul, ← one_le]
  exact le_of_eq (by ring)
theorem exists_algHom_eq_sumAt {B : Type*} [CommRing B] [Algebra k B] (T : B →ₐ[k] ℂ⟦X⟧)
    (h : ∀ b, T b ∈ convergentAt r) (ht : t ∈ ball 0 r) :
    ∃ ψ : B →ₐ[k] ℂ, ∀ b, ψ b = (T b).sumAt t := by
  have summable (b : B) : Summable fun n : ℕ ↦ ‖(T b).coeff n * t ^ n‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) ((h b).choose_spec.sum_norm_le ht)
  refine ⟨
    { toFun b := (T b).sumAt t
      map_one' := by simpa using sumAt_C 1
      map_zero' := by simp [sumAt]
      commutes' := by simp [algebraMap_apply]
      map_add' a b := by
        simpa [sumAt, add_mul] using (summable a).of_norm.tsum_add (summable b).of_norm
      map_mul' a b := ?_ }, fun _ ↦ rfl⟩
  simp only [sumAt]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable a) (summable b)]
  simp only [mul_comm _ (t ^ _), ← coeff_rescale]
  simp only [map_mul, coeff_mul]
theorem hasDerivAt_sumAt {B : ℝ} (hf : SizeLE r f B) (ht : t ∈ ball 0 r) :
    HasDerivAt f.sumAt (f.derivative.sumAt t) t := by
  obtain ⟨analytic, termwise⟩ := SeveralVariables.analyticAt_tsum
    (f := fun (n : ℕ) w ↦ coeff n f * w ^ n) (isOpen_ball.mem_nhds ht) (by fun_prop)
    continuousOn_const fun _ ↦ hf.sum_norm_le
  have shifted : HasSum (fun n : ℕ ↦ coeff n f.derivative * t ^ n) (deriv f.sumAt t) := by
    simpa [coeff_derivative, mul_assoc] using! (hasSum_nat_add_iff' 1).2 (termwise 1)
  exact analytic.differentiableAt.hasDerivAt.congr_deriv shifted.tsum_eq.symm
end PowerSeries
section
namespace Derivation
end Derivation
open Derivation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [Algebra k ℂ]
  {D : Derivation k A A} {φ : A →ₐ[k] ℂ} {r : ℝ≥0}
variable {n : ℕ} {a b : A} {t : ℂ}
theorem PowerSeries.isPolyBounded_majorant {S : Finset A}
    (hb : b ∈ Algebra.adjoin k (S : Set A)) :
    letI ν (p : (A →ₐ[k] ℂ⟦X⟧) × ℝ≥0 × ℕ) (a : A) := majorant p.2.1 p.2.2 (p.1 a)
    IsPolyBounded ⊤ (ν · b) (ν · ∘ ((↑) : S → A)) := by
  induction hb using Algebra.adjoin_induction with
  | mem b hb => exact isPolyBounded_self.apply (⟨b, hb⟩ : S)
  | algebraMap c =>
    exact (isPolyBounded_const ‖algebraMap k ℂ c‖).of_le (.of_forall fun p ↦ by
      simpa [PowerSeries.algebraMap_apply] using sizeLE_C _ _)
  | add a b _ _ ha hb => exact (ha.add hb).of_le (.of_forall (by simp [map_add_le_add]))
  | mul a b _ _ ha hb => exact (ha.mul hb).of_le (.of_forall (by simp [map_mul_le_mul]))
theorem Derivation.taylorSeries_mem_convergentAt_of_apply_eq_smul {c : k} (eigen : D a = c • a) :
    D.taylorSeries φ a ∈ convergentAt r := by
  have iterate (n : ℕ) : D^[n] a = c ^ n • a := by
    induction n <;> simp [Function.iterate_succ_apply', smul_smul, pow_succ, *]
  have exponential := (Real.summable_pow_div_factorial (‖algebraMap k ℂ c‖ * r)).mul_left ‖φ a‖
  refine mem_convergentAt_of_summable (exponential.congr fun j ↦ ?_)
  simp [coeff_taylorSeries, iterate, Algebra.smul_def (A := ℂ), field, mul_pow]
variable (D φ t) in
open Classical in
noncomputable def Derivation.flow : A →ₐ[k] ℂ :=
  if h : ∃ ψ : A →ₐ[k] ℂ, ∀ a, ψ a = (D.taylorSeries φ a).sumAt t then h.choose else φ
theorem Derivation.flow_apply_eq_self (eq : (D.taylorSeries φ a).sumAt t = φ a) : D.flow φ t a = φ a := by
  rw [flow]
  split_ifs with point
  · rw [point.choose_spec, eq]
  · rfl
@[simp]
theorem Derivation.flow_zero : D.flow φ 0 = φ := AlgHom.ext fun _ ↦ flow_apply_eq_self (by simp)
theorem Derivation.flow_of_apply_eq_zero (constant : D a = 0) : D.flow φ t a = φ a :=
  have series : D.taylorSeries φ a = C (φ a) :=
    D.isCommuting_const.taylor_eq_C φ fun _ ↦ constant
  flow_apply_eq_self (by simp [series])
section
variable (converges : ∀ b, D.taylorSeries φ b ∈ convergentAt r) (ht : t ∈ ball 0 r)
include converges ht
theorem Derivation.flow_apply : D.flow φ t a = (D.taylorSeries φ a).sumAt t := by
  have point := exists_algHom_eq_sumAt _ converges ht
  simpa only [flow, dite_eq_left point] using point.choose_spec a
theorem Derivation.hasDerivAt_flow : HasDerivAt (D.flow φ · a) (D.flow φ t (D a)) t := by
  rw [flow_apply converges ht, ← derivative_taylorSeries]
  exact (hasDerivAt_sumAt (converges a).choose_spec ht).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem ht).mono fun _ ↦ flow_apply converges)
end
theorem Derivation.exists_sizeLE_taylorSeries {S : Finset A}
    (stable : ∀ a ∈ S, D a ∈ Algebra.adjoin k (S : Set A)) :
    ∃ e : ℕ, ∀ R : ℝ≥0, ∀ b ∈ Algebra.adjoin k (S : Set A), ∃ B, ∀ φ : A →ₐ[k] ℂ,
      (∀ a ∈ S, ‖φ a‖ ≤ R) → SizeLE ((2 + R) ^ e)⁻¹ (D.taylorSeries φ b) B := by
  obtain ⟨e, speed⟩ :=
    (IsPolyBounded.pi fun a : S ↦ isPolyBounded_majorant (stable a a.2)).exists_le_pow
  refine ⟨e, fun R b hb ↦ ?_⟩
  set T := 2 + R
  have hT : (2 : ℝ) ≤ T := by simp [T]
  have picard (φ : A →ₐ[k] ℂ) (small : ∀ a ∈ S, ‖φ a‖ ≤ R) (n : ℕ) :
      ‖fun a : S ↦ majorant (T ^ e)⁻¹ n (D.taylorSeries φ a)‖ ≤ T := by
    induction n with
    | zero => simp [majorant_apply, ← Pi.zero_def]
    | succ n ih =>
      refine (pi_norm_le_iff_of_nonneg T.2).2 fun a ↦ ?_
      have step : majorant (T ^ e)⁻¹ n (D.taylorSeries φ (D a)) ≤ T ^ e := by
        simpa using (norm_le_pi_norm _ a).trans <|
          speed (D.taylorSeries φ, (T ^ e)⁻¹, n) T hT ih
      rw [Real.norm_of_nonneg (apply_nonneg ..)]
      calc _ ≤ ‖φ a‖ + (T ^ e : ℝ)⁻¹ * majorant (T ^ e)⁻¹ n (D.taylorSeries φ (D a)) := by
            simpa [derivative_taylorSeries] using
              majorant_succ_le (r := (T ^ e)⁻¹) (f := D.taylorSeries φ a) n
        _ ≤ R + (T ^ e : ℝ)⁻¹ * T ^ e := by grw [small a a.2, step]
        _ ≤ T := by grw [inv_mul_le_one, one_le_two, add_comm, NNReal.coe_add, NNReal.coe_two]
  obtain ⟨d, le⟩ := (isPolyBounded_majorant hb).exists_le_pow
  refine ⟨T ^ d, fun φ small n ↦ (le_abs_self _).trans ?_⟩
  exact le (D.taylorSeries φ, _, n) T hT (picard φ small n)
theorem Derivation.exists_forall_sizeLE [finiteType : Algebra.FiniteType k A] (D : Derivation k A A)
    {K : Set (A →ₐ[k] ℂ)} (bounded : ∀ a, ∃ C, ∀ φ ∈ K, ‖φ a‖ ≤ C) :
    ∃ B : A → ℝ, ∀ᶠ r in nhds 0, ∀ φ ∈ K, ∀ a, SizeLE r (D.taylorSeries φ a) (B a) := by
  obtain ⟨S, generates⟩ := finiteType.out
  have top (a) : a ∈ Algebra.adjoin k (S : Set A) := by simp [generates]
  choose C le using bounded
  let R := S.sup (‖C ·‖₊)
  have small (φ) (mem : φ ∈ K) (a) (ha : a ∈ S) : ‖φ a‖ ≤ R := by
    grw [le a φ mem, Real.le_norm_self (C a), ← coe_nnNorm, le_sup (f := (‖C ·‖₊)) ha]
  obtain ⟨e, picard⟩ := D.exists_sizeLE_taylorSeries fun _ _ ↦ top _
  choose B size using fun a ↦ picard R a (top a)
  use B
  filter_upwards [eventually_le_nhds (show 0 < ((2 + R) ^ e)⁻¹ by positivity)] with r hr φ mem a n
  grw [← size a φ (small φ mem) n, majorant_apply, majorant_apply, hr]
theorem Derivation.eventually_flow [Algebra.FiniteType k A] (D : Derivation k A A)
    {φ : E → A →ₐ[k] ℂ} (hφ : ∀ y a, AnalyticAt ℂ (φ · a) y)
    {Q : Set E} (hQ : IsCompact Q) :
    ∀ᶠ t in nhds 0, ∀ y ∈ Q, ∀ a, AnalyticAt ℂ (fun q : ℂ × E ↦ D.flow (φ q.2) q.1 a) (t, y) ∧
      HasDerivAt (D.flow (φ y) · a) (D.flow (φ y) t (D a)) t := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, hK, subset⟩ := exists_compact_superset hQ
  obtain ⟨B, sizes⟩ := D.exists_forall_sizeLE (K := φ '' K) fun a ↦ by
    simpa using hK.exists_bound_of_continuousOn fun y _ ↦ (hφ y a).continuousAt.continuousWithinAt
  obtain ⟨r, r_pos, size⟩ := sizes.exists_gt
  rw [Set.forall_mem_image] at size
  filter_upwards [ball_mem_nhds 0 r_pos] with t ht y hy a
  refine ⟨?_, hasDerivAt_flow (⟨_, size (interior_subset <| subset hy) ·⟩) ht⟩
  have near : ball 0 r ×ˢ K ∈ nhds (t, y) :=
    prod_mem_nhds (isOpen_ball.mem_nhds ht) (mem_interior_iff_mem_nhds.1 (subset hy))
  let term (n : ℕ) (q : ℂ × E) := (D.taylorSeries (φ q.2) a).coeff n * q.1 ^ n
  have entire (n) : Differentiable ℂ (term n) := by
    have iterate : Differentiable ℂ (φ · (D^[n] a)) := fun y ↦ (hφ y _).differentiableAt
    simp only [term, coeff_taylorSeries, div_eq_mul_inv]
    fun_prop
  have sum : AnalyticAt ℂ (∑' n, term n ·) (t, y) :=
    (SeveralVariables.analyticAt_tsum near (entire · |>.differentiableOn) continuousOn_const
      fun q hq ↦ (size hq.2 a).sum_norm_le hq.1).1
  exact sum.congr <| Filter.eventually_of_mem near fun q hq ↦
    (flow_apply (⟨_, size hq.2 ·⟩) hq.1).symm
theorem Derivation.exists_integralCurve [Algebra.FiniteType k A] (D : Derivation k A A) (φ : A →ₐ[k] ℂ) :
    ∃ Φ : ℂ → A →ₐ[k] ℂ, Φ 0 = φ ∧
      ∀ᶠ t in nhds 0, ∀ a, AnalyticAt ℂ (Φ · a) t ∧ HasDerivAt (Φ · a) (Φ t (D a)) t := by
  refine ⟨D.flow φ, flow_zero, ?_⟩
  filter_upwards [D.eventually_flow (φ := fun _ : ℂ ↦ φ) (fun _ _ ↦ analyticAt_const)
    (isCompact_singleton (x := 0))] with t flows a
  obtain ⟨joint : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ D.flow φ q.1 a) (t, 0), solves⟩ := flows 0 rfl a
  exact ⟨joint.curry_left, solves⟩
end
end
