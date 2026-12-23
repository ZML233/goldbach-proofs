import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M089

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.PeriodMap.HodgeMetric
section
open Matrix Set Submodule
noncomputable section
theorem LieLattice.mem_piBaseChange_comap_ad_iff {n : ℕ} (L : LieLattice n) {K : Type} [CommRing K]
    [Algebra ℚ K] {U : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ)} {a : Fin n → K} :
    a ∈ (U.comap (L.ad ℚ)).piBaseChange K ↔ L.ad K a ∈ spanOver ℚ K U := by
  have component (φ : K →ₗ[ℚ] ℚ) : (L.ad K a).map φ = L.ad ℚ (φ ∘ a) := by
    ext i j
    simp [ad_eq_sum, Matrix.sum_apply, mul_comm (a _), mul_comm (φ _), ← zsmul_eq_mul]
  simp only [mem_piBaseChange_iff_forall_comp_mem, mem_spanOver_iff, component]
  rfl
namespace HermitianDatum
open LieLattice
variable {n : ℕ} {D : HermitianDatum n}
section
open scoped Matrix.Norms.Operator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
  (hβ : D.IsHolomorphicMap β s) {z : E} (hz : z ∈ s)
include hβ hz
theorem IsHolomorphicMap.isHodgeMetricAt :
    IsHodgeMetricAt 8 (fun w => (2 : ℝ) • D.ad ℝ (β w)) (fun w => D.hodgeForm (β w)) z := by
  have point := mem_periodPoints (hβ.mapsTo hz)
  have analytic := hβ.analyticOnNhd z hz
  let A := D.ad ℝ
  have hA : AnalyticAt ℝ A (β z) := A.analyticAt_comp analyticAt_id
  have expand (y) : D.hodgeForm y = -D.killing ℝ + ((-2 : ℝ) • D.killing ℝ) * (A y * A y) := by
    simp [A, hodgeForm, cartanInvolution, mul_add, sq, add_comm]
  let a := D.ad ℝ (β z)
  let H := D.hodgeForm (β z)
  have skew : aᵀ * H = -(H * a) := by
    rw [transpose_ad_mul_hodgeForm point, cartanInvolution_mulVec_self]
  refine .mono (k := 4) ⟨((2 : ℝ) • A).analyticAt_comp analytic, ?analyticAt_H,
    (hβ.eventually_mem z hz).mono fun _ => posDef_hodgeForm, fun w => ?fderiv_eq,
    by simp [skew, a, H], ?bounded⟩ (by simp)
  case analyticAt_H =>
    simp only [expand]
    fun_prop
  case fderiv_eq =>
    let v := fderiv ℝ β z (Complex.I • w)
    have dβ : fderiv ℝ β z w = ⁅β z, v⁆ := by
      simpa [smul_smul, -lie_skew] using hβ.cauchyRiemann z hz (Complex.I • w)
    have tangent : v ∈ D.tangent (β z) :=
      mem_of_eq_of_mem (hβ.cauchyRiemann z hz w) (neg_mem lie_mem_tangent)
    have dA : fderiv ℝ (fun u => A (β u)) z w = A ⁅β z, v⁆ :=
      (A.fderiv_comp_apply analytic w).trans (congrArg A dβ)
    calc fderiv ℝ (fun u => D.hodgeForm (β u)) z w = (D.ad ℝ v)ᵀ * H + H * D.ad ℝ v := by
          simp (disch := fun_prop) only [H, expand, fderiv_matrix_add, fderiv_matrix_mul, dA]
          simp [A, ad_lie, mul_add, mul_sub, sub_mul, add_mul, ← mul_assoc,
            transpose_ad_mul_killing]
          module
      _ = H * (2 : ℝ) • D.ad ℝ v := by
          rw [transpose_ad_mul_hodgeForm_of_mem_tangent point tangent, two_smul, mul_add]
      _ = _ := congrArg _ (((2 : ℝ) • A).fderiv_comp_apply analytic _).symm
  case bounded =>
    have pos : H.PosSemidef := (posDef_hodgeForm (hβ.mapsTo hz)).posSemidef
    have cube : a * (a * a) = -a := by simpa [pow_succ', add_eq_zero_iff_eq_neg] using point.1
    have eq : H - aᵀ * H * a = (1 + a * a)ᵀ * H * (1 + a * a) := by
      simp [add_mul, mul_add, skew, ← mul_assoc aᵀ H, mul_assoc, cube]
    have contracts : (H - aᵀ * H * a).PosSemidef := eq ▸ pos.conjTranspose_mul_mul_same _
    norm_num [smul_smul, ← smul_sub, contracts.smul, a, H]
end
theorem HodgeNormsComparable.isComparable {c x y} (near : D.HodgeNormsComparable c x y) :
    IsComparable (c ^ 2) (D.hodgeForm x) (D.hodgeForm y) :=
  ⟨posDef_hodgeForm near.mem, posDef_hodgeForm near.mem_right, one_le_pow₀ near.one_le,
    fun v => ⟨near.le v, near.symm.le v⟩⟩
variable {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ}
  {B : Matrix κ κ ℝ}
variable (D ρ B) in
structure IsPolarizedRep : Prop where
  map_lie x y : ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x
  skew x : (ρ x)ᵀ * B = -(B * ρ x)
  mul_self : ∀ y ∈ D.domain, ρ y * ρ y = (-1 / 4 : ℝ) • 1
  posDef : ∀ y ∈ D.domain, (B * ρ y).PosDef
namespace IsPolarizedRep
variable (h : D.IsPolarizedRep ρ B)
include h
section
open scoped Matrix.Norms.Operator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
  (hβ : D.IsHolomorphicMap β s) {z : E} (hz : z ∈ s)
include hβ hz
theorem map_fderiv_I_smul (w : E) :
    ρ (fderiv ℝ β z (Complex.I • w)) = (-2 : ℝ) • (ρ (β z) * ρ (fderiv ℝ β z w)) := by
  set r := ρ (β z)
  set a := ρ (fderiv ℝ β z w)
  set b := ρ (fderiv ℝ β z (Complex.I • w))
  have b_eq : b = a * r - r * a := by simp [a, b, r, hβ.cauchyRiemann z hz, h.map_lie]
  have a_eq : a = r * b - b * r := by
    simpa [smul_smul, -lie_skew, h.map_lie] using (have eqStep1 := hβ.cauchyRiemann z hz (Complex.I • w); congr(-ρ ($eqStep1)))
  have anticommutes : r * a + a * r = 0 :=
    calc _ = r * r * b - b * (r * r) := by
          rw [a_eq]
          noncomm_ring
      _ = 0 := by simp [r, h.mul_self _ (hβ.mapsTo hz)]
  linear_combination (norm := module) b_eq + anticommutes
theorem isHodgeMetricAt :
    IsHodgeMetricAt 8 (fun u => (2 : ℝ) • ρ (β u)) (fun u => B * ρ (β u)) z := by
  have analytic := hβ.analyticOnNhd z hz
  let H := LinearMap.mulLeft ℝ B ∘ₗ ρ
  have square : ρ (β z) * ρ (β z) = (-1 / 4 : ℝ) • 1 := h.mul_self _ (hβ.mapsTo hz)
  refine .mono (k := 1) ⟨((2 : ℝ) • ρ).analyticAt_comp analytic, H.analyticAt_comp analytic,
    (hβ.eventually_mem z hz).mono fun _ => h.posDef _, fun w => ?fderiv_eq,
    by simp [← mul_assoc, h.skew], ?bounded⟩ (by simp)
  case fderiv_eq =>
    calc _ = B * ρ (fderiv ℝ β z w) := H.fderiv_comp_apply analytic w
      _ = B * ρ (β z) * (2 : ℝ) • ρ (fderiv ℝ β z (Complex.I • w)) := by
          norm_num [h.map_fderiv_I_smul hβ hz, mul_assoc, ← mul_assoc (ρ (β z)), square, smul_smul]
      _ = _ := congrArg _ (((2 : ℝ) • ρ).fderiv_comp_apply analytic _).symm
  case bounded =>
    have isometry : ((2 : ℝ) • ρ (β z))ᵀ * (B * ρ (β z)) * (2 : ℝ) • ρ (β z) = B * ρ (β z) := by
      norm_num [← mul_assoc _ B, h.skew, mul_assoc, square, smul_smul]
    simpa only [isometry, Nat.cast_one, one_smul, sub_self] using PosSemidef.zero
end
variable {x y : Fin n → ℝ}
omit h in
variable (ρ B) in
theorem exists_dotProduct_mulVec_eq_moment {G : Matrix (Fin n) (Fin n) ℝ} (unit : IsUnit G) (w) :
    ∃ u, ∀ z, u ⬝ᵥ G *ᵥ z = w ⬝ᵥ (B * ρ z) *ᵥ w := by
  let ℓ := dotProductBilin ℝ ℝ w ∘ₗ (mulVecBilin ℝ ℝ).flip w ∘ₗ LinearMap.mulLeft ℝ B ∘ₗ ρ
  obtain ⟨v, hv⟩ := (dotProductEquiv ℝ _).surjective ℓ
  obtain ⟨u, rfl⟩ := vecMul_surjective_iff_isUnit.2 unit v
  exact ⟨u, fun z => (dotProduct_mulVec ..).trans congr($hv z)⟩
theorem moment_cartanInvolution (hy : y ∈ D.domain) (w z) :
    w ⬝ᵥ (B * ρ (D.cartanInvolution y *ᵥ z)) *ᵥ w = 4 * (ρ y *ᵥ w ⬝ᵥ (B * ρ z) *ᵥ ρ y *ᵥ w) := by
  rw [← dotProduct_transpose_mul_mul_mulVec]
  simp [D.map_cartanInvolution_mulVec h.map_lie (h.mul_self y hy), ← mul_assoc, h.skew, neg_mulVec,
    smul_mulVec]
theorem le_of_mulVec_eq_smul {c} (near : D.HodgeNormsComparable c x y) {w a} (ne : w ≠ 0)
    (eigen : ρ x *ᵥ w = a • ρ y *ᵥ w) : a ≤ c := by
  have hy := near.mem_right
  let θ := D.cartanInvolution
  let ℓ (z) := w ⬝ᵥ (B * ρ z) *ᵥ w
  have scales (z) : ℓ (θ x *ᵥ z) = a ^ 2 * ℓ (θ y *ᵥ z) := by
    simp only [ℓ, θ, h.moment_cartanInvolution near.mem, h.moment_cartanInvolution hy, eigen,
      mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  obtain ⟨u, ℓ_eq : ∀ z, u ⬝ᵥ D.killing ℝ *ᵥ z = ℓ z⟩ :=
    exists_dotProduct_mulVec_eq_moment ρ B (D.isKilling.isUnit_killing ℝ) w
  have u_ne : u ≠ 0 := fun zero =>
    ((h.posDef y hy).dotProduct_mulVec_pos ne).ne (by simpa [zero] using! ℓ_eq y)
  have factor : D.hodgeNormSq x u = a ^ 2 * D.hodgeNormSq y u := by
    simp only [hodgeNormSq_eq_neg_killing_cartanInvolution, ℓ_eq, scales, mul_neg, θ]
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (factor.ge.trans (near.le u))
    ((posDef_hodgeForm hy).dotProduct_mulVec_pos u_ne)) near.pos.le
theorem isComparable {c} (near : D.HodgeNormsComparable c x y) :
    IsComparable (c ^ 2) (B * ρ x) (B * ρ y) := by
  suffices le : ∀ {x y}, D.HodgeNormsComparable c x y →
      ∀ v, v ⬝ᵥ (B * ρ x) *ᵥ v ≤ c * (v ⬝ᵥ (B * ρ y) *ᵥ v) from
    .mono ⟨h.posDef x near.mem, h.posDef y near.mem_right, near.one_le,
      fun v => ⟨le near v, le near.symm v⟩⟩ (le_self_pow₀ near.one_le two_ne_zero)
  intro x y near
  have hx := near.mem
  have hy := near.mem_right
  let T := (-4 : ℝ) • (ρ y * ρ x)
  have mul_T : ρ y * T = ρ x := by norm_num [T, ← mul_assoc, h.mul_self y hy, smul_smul]
  have adjoint : Tᵀ * (B * ρ y) = B * ρ y * T :=
    calc _ = (B * ρ y * T)ᵀ := by rw [transpose_mul _ T, (h.posDef y hy).isHermitian.isSymm]
      _ = _ := by rw [mul_assoc, mul_T, (h.posDef x hx).isHermitian.isSymm]
  rw [← mul_T, ← mul_assoc]
  refine (h.posDef y hy).form_le_of_spectrum_le adjoint fun a ha ↦ ?_
  obtain ⟨w, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  exact h.le_of_mulVec_eq_smul near ne (by rw [← mul_T, ← mulVec_mulVec, eigen, mulVec_smul])
end IsPolarizedRep
variable (D) in
def autMatrix (R : Type) [CommRing R] : D.aut →* Matrix (Fin n) (Fin n) R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp D.aut.subtype)
def hodgeSystem {ι : Type} [Fintype ι]
    {p : UniversalCover ι} {G : Subgroup (deck p)} {f : p.Y → D.domain} {ρ : G →* D.aut}
    (equivariant : ∀ γ x, f (γ • x) = ρ γ • f x)
    (holomorphic : ∀ x, D.IsHolomorphicMap ((f ·) ∘ p.sheet x) (p.sheet x).source) :
    p.HodgeLocalSystem G (Fin n) where
  ρ := (D.autMatrix ℝ).comp ρ
  K x := (2 : ℝ) • D.ad ℝ (f x)
  H x := D.hodgeForm (f x)
  k := _
  isHodgeMetricAt x _ := (holomorphic x).isHodgeMetricAt
  invariant γ x := by
    rw [equivariant]
    exact transpose_mul_hodgeForm_act_mul (ρ γ)
  integral _ _ _ := ⟨_, rfl⟩
end HermitianDatum
end
end

-- Lib.Automorphic.Weight.Slash
section
open Matrix Complex
noncomputable section
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
def slash (k : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  f (g *ᵥ y) / D.automorphyFactor (g.map ofReal) y ^ k
def HasWeight (Γ : Subgroup D.aut) (k : ℕ) (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ γ ∈ Γ, Set.EqOn (D.slash k (D.realMatrix γ) f) f D.domain
def peterssonNorm {E : Type} [NormedAddCommGroup E] (k : ℕ) (f : (Fin n → ℝ) → E)
    (y : Fin n → ℝ) : ℝ :=
  ‖f y‖ * D.kernelMetric y ^ k
variable {D} {Γ Λ : Subgroup D.aut} {k l : ℕ} {f f' : (Fin n → ℝ) → ℂ}
  {g g' : Matrix (Fin n) (Fin n) ℝ} {γ : D.aut} {y : Fin n → ℝ}
theorem IsRealAut.automorphyFactor_ne_zero (hg : D.IsRealAut g) (hy : y ∈ D.domain) :
    D.automorphyFactor (g.map ofReal) y ≠ 0 :=
  (hg.isTranslate hy).automorphyFactor_ne_zero
theorem slash_eq_mul (k : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℂ) :
    D.slash k g f = (D.automorphyFactor (g.map ofReal))⁻¹ ^ k * f ∘ g.mulVec := by
  ext y
  simp [slash, div_eq_inv_mul]
theorem slash_one (hy : y ∈ D.domain) : D.slash k 1 f y = f y := by
  simp [slash, automorphyFactor_one hy]
theorem slash_eq_zero (zero : f (g *ᵥ y) = 0) : D.slash k g f y = 0 := by
  rw [slash, zero, zero_div]
theorem slash_sub : D.slash k g (f - f') y = D.slash k g f y - D.slash k g f' y := sub_div ..
theorem slash_mul_slash (g : Matrix (Fin n) (Fin n) ℝ) :
    D.slash (k + l) g (f * f') = D.slash k g f * D.slash l g f' := by
  ext y
  simp only [slash, Pi.mul_apply, pow_add, mul_div_mul_comm]
theorem slash_eval {κ : Type*} {θ : (Fin n → ℝ) → κ → ℂ} {F : MvPolynomial κ ℂ} {d j}
    (hF : F.IsWeightedHomogeneous d j) (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    D.slash (k * j) g (fun y => MvPolynomial.eval (θ y) F) y =
      MvPolynomial.eval (fun i => D.slash (k * d i) g (θ · i) y) F := by
  simp only [slash, div_eq_inv_mul, pow_mul, ← inv_pow]
  exact (hF.aeval_weightedSMul _ _).symm
theorem slash_slash (hg' : D.IsRealAut g') (hy : y ∈ D.domain) :
    D.slash k g' (D.slash k g f) y = D.slash k (g * g') f y := by
  simp only [slash, hg'.automorphyFactor_mul hy, mulVec_mulVec, mul_pow, div_div]
theorem slash_slash_self (hg : D.IsRealAut g) (sq : g * g = 1) (hy : y ∈ D.domain) :
    D.slash k g (D.slash k g f) y = f y := by
  rw [slash_slash hg hy, sq, slash_one hy]
theorem IsRealAut.eqOn_slash (hg : D.IsRealAut g) (eq : Set.EqOn f f' D.domain) :
    Set.EqOn (D.slash k g f) (D.slash k g f') D.domain := fun y hy => by
  rw [slash, slash, eq (hg.mapsTo hy)]
theorem IsHolomorphic.slash (hf : D.IsHolomorphic f) (hg : D.IsRealAut g) :
    D.IsHolomorphic (D.slash k g f) := by
  rw [slash_eq_mul]
  exact (SetLike.pow_mem_graded k hg.inv_automorphyFactor_mem_growthLE).1.mul
    (hf.comp_mulVec hg.toIsMorphism)
theorem IsRealAut.slash_mem_growthLE {a} (hg : D.IsRealAut g) (hf : f ∈ D.growthLE a) :
    D.slash k g f ∈ D.growthLE a := by
  simpa [slash_eq_mul, -inv_pow] using!
    SetLike.mul_mem_graded (SetLike.pow_mem_graded k hg.inv_automorphyFactor_mem_growthLE)
      (hg.comp_mem_growthLE hf)
theorem slash_mem_moderateGrowth (hf : f ∈ D.moderateGrowth) (hg : D.IsRealAut g) :
    D.slash k g f ∈ D.moderateGrowth :=
  mem_moderateGrowth_iff_exists_growthLE.2 <|
    (mem_moderateGrowth_iff_exists_growthLE.1 hf).imp fun _ => hg.slash_mem_growthLE
theorem HasWeight.add (hf : D.HasWeight Γ k f) (hf' : D.HasWeight Γ k f') :
    D.HasWeight Γ k (f + f') := fun γ hγ y hy => by
  rw [Pi.add_apply, ← hf γ hγ hy, ← hf' γ hγ hy]
  exact add_div ..
theorem HasWeight.mul (hf : D.HasWeight Γ k f) (hf' : D.HasWeight Γ l f') :
    D.HasWeight Γ (k + l) (f * f') := fun γ hγ y hy => by
  rw [slash_mul_slash, Pi.mul_apply, hf γ hγ hy, hf' γ hγ hy, Pi.mul_apply]
theorem HasWeight.smul (hf : D.HasWeight Γ k f) (a : ℂ) : D.HasWeight Γ k (a • f) :=
  fun γ hγ _ hy => (mul_div_assoc ..).trans (have eqStep1 := hf γ hγ hy; congr(a * ($eqStep1)))
theorem HasWeight.congr (hf : D.HasWeight Γ k f) (eq : Set.EqOn f f' D.domain) :
    D.HasWeight Γ k f' := fun γ hγ =>
  ((isRealAut_coe γ).eqOn_slash eq).symm.trans ((hf γ hγ).trans eq)
theorem HasWeight.apply_act (hf : D.HasWeight Γ k f) (hγ : γ ∈ Γ)
    (hy : y ∈ D.domain) : f (γ • y) = D.automorphyFactor (γ.1.1.map (↑)) y ^ k * f y := by
  have ne := (isTranslate_act γ hy).automorphyFactor_ne_zero
  simp [← hf γ hγ hy, HermitianDatum.slash, aut_smul_def, Function.comp_def, mul_div_cancel₀, ne]
theorem HasWeight.slash_mul (hf : D.HasWeight Λ k f) (hγ : γ ∈ Λ) (hg : D.IsRealAut g)
    (hy : y ∈ D.domain) : D.slash k (D.realMatrix γ * g) f y = D.slash k g f y :=
  (slash_slash hg hy).symm.trans (hg.eqOn_slash (hf γ hγ) hy)
theorem peterssonNorm_nonneg {E : Type} [NormedAddCommGroup E] {f : _ → E} :
    0 ≤ D.peterssonNorm k f y := by
  unfold peterssonNorm
  positivity
theorem peterssonNorm_pos_iff (hy : y ∈ D.domain) : 0 < D.peterssonNorm k f y ↔ f y ≠ 0 :=
  (mul_pos_iff_of_pos_right (by positivity [kernelMetric_pos hy])).trans norm_pos_iff
theorem IsHolomorphic.continuousOn_peterssonNorm (hf : D.IsHolomorphic f) (k : ℕ) :
    ContinuousOn (D.peterssonNorm k f) D.domain :=
  hf.continuousOn.norm.mul (continuousOn_kernelMetric.pow k)
theorem peterssonNorm_mul :
    D.peterssonNorm (k + l) (f * f') y = D.peterssonNorm k f y * D.peterssonNorm l f' y := by
  simp only [peterssonNorm, Pi.mul_apply, norm_mul]
  ring
theorem peterssonNorm_pow : D.peterssonNorm (k * l) (f ^ l) y = D.peterssonNorm k f y ^ l := by
  simp [peterssonNorm, mul_pow, pow_mul]
theorem abs_peterssonNorm_sub_le :
    |D.peterssonNorm k f y - D.peterssonNorm k f' y| ≤ D.peterssonNorm k (f - f') y := by
  simp only [peterssonNorm, Pi.sub_apply, ← sub_mul, abs_mul]
  grw [abs_norm_sub_norm_le, abs_of_nonneg (by positivity)]
theorem peterssonNorm_sum_smul_le {ι : Type} [Fintype ι] (c : ι → ℂ) (F : ι → _ → ℂ) :
    D.peterssonNorm k (∑ i, c i • F i) y ≤ ∑ i, ‖c i‖ * D.peterssonNorm k (F i) y := by
  grw [peterssonNorm, Finset.sum_apply, norm_sum_le]
  simp [peterssonNorm, Finset.sum_mul, mul_assoc]
theorem peterssonNorm_slash (hg : D.IsRealAut g) (hy : y ∈ D.domain) :
    D.peterssonNorm k (D.slash k g f) y = D.peterssonNorm k f (g *ᵥ y) := by
  simp only [peterssonNorm, slash, ← hg.kernelMetric_mul_norm_automorphyFactor hy, norm_div,
    norm_pow, mul_pow]
  field_simp [norm_ne_zero_iff.2 (hg.automorphyFactor_ne_zero hy)]
theorem HasWeight.peterssonNorm_act (hf : D.HasWeight Γ k f) (hγ : γ ∈ Γ)
    (hy : y ∈ D.domain) : D.peterssonNorm k f (γ • y) = D.peterssonNorm k f y :=
  calc D.peterssonNorm k f (γ • y) = D.peterssonNorm k (D.slash k (D.realMatrix γ) f) y :=
        (peterssonNorm_slash (isRealAut_coe γ) hy).symm
    _ = D.peterssonNorm k f y := by rw [peterssonNorm, hf γ hγ hy, peterssonNorm]
theorem peterssonNorm_le_norm (hy : y ∈ D.domain) : D.peterssonNorm k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) (kernelMetric_le_one hy))
theorem norm_le_pow_mul_peterssonNorm {C : ℝ} (one_le : 1 ≤ C * D.kernelMetric y) :
    ‖f y‖ ≤ C ^ k * D.peterssonNorm k f y :=
  calc ‖f y‖ ≤ ‖f y‖ * (C * D.kernelMetric y) ^ k :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one_le)
    _ = C ^ k * D.peterssonNorm k f y := by
        rw [peterssonNorm]
        ring
theorem IsRealAut.norm_slash_le {κ} (hg : D.IsRealAut g) (near : D.HodgeNormsComparable κ D.base y)
    (f) : ‖D.slash k g f y‖ ≤ κ ^ (n * k) * D.peterssonNorm k f (g *ᵥ y) := by
  rw [← peterssonNorm_slash hg near.mem_right, pow_mul]
  exact norm_le_pow_mul_peterssonNorm near.one_le_pow_mul_kernelMetric
theorem isBigO_of_peterssonNorm_le {S a} (subset : S ⊆ D.domain) {M : ℝ}
    (bound : ∀ y ∈ S, D.peterssonNorm k f y ≤ M * (1 + ‖y‖) ^ a) :
    f =O[.principal S] fun y => (1 + ‖y‖) ^ (n * k + a) := by
  obtain ⟨C, hC, decay⟩ := D.exists_one_le_mul_kernelMetric
  refine Asymptotics.isBigO_principal.2 ⟨C ^ k * M, fun y hy => ?_⟩
  grw [norm_le_pow_mul_peterssonNorm (k := k) (decay y (subset hy)), bound y hy,
    Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by ring)
end HermitianDatum
end
end

-- Lib.NumberField.Discriminant.SmallField
section
open IsDedekindDomain Module NumberField Real Size
namespace IntermediateField
theorem numberField_of_le {K L : IntermediateField ℚ ℂ} [NumberField L] (le : K ≤ L) :
    NumberField K where
  to_finiteDimensional := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
theorem isUnramifiedOutside_of_le_inertiaField {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {L : IntermediateField K ℂ} [NumberField L] {N : ℕ}
    (le : ∀ l [Fact l.Prime] (v : PadicPlace l), ¬ l ∣ N → L ≤ v.ring.inertiaField K) :
    IsUnramifiedOutside K L (primesDividing K N) := fun w off ↦
  have ⟨v, below⟩ := PadicPlace.exists_liesOver w
  v.ramificationIdx_eq_one_of_inertia_fixed below fun a ↦ le _ v (by simpa using off) a.2
theorem exists_log_abs_discr_le (k : IntermediateField ℚ ℂ) [NumberField k] {H : ℝ}
    (nonneg : 0 ≤ H) :
    ∃ k₀ ≤ k, ∃ _ : NumberField k₀, log |(discr k₀ : ℝ)| ≤ 4 * finrank ℚ k ^ 4 * (H + 1) ∧
      ∀ a ∈ k, absLogHeight₁ a ≤ H → a ∈ k₀ := by
  let S := {a ∈ k | absLogHeight₁ a ≤ H}
  have le : adjoin ℚ S ≤ k := adjoin_le_iff.2 fun _ ↦ And.left
  have := numberField_of_le le
  refine ⟨_, le, this, ?_, fun a ha low ↦ subset_adjoin ℚ S ⟨ha, low⟩⟩
  grw [← finrank_le_of_le_right le]
  exact log_abs_discr_le_of_generators_height_le
    (adjoin_preimage_val_eq_top ℚ S) nonneg fun z hz ↦ by simpa using hz.2
end IntermediateField
namespace Size
open IntermediateField
variable {σ : GrowthScale} {s : ℕ}
theorem natAbs_discr_adjoin_le {S : Set ℂ} [NumberField (adjoin ℚ S)]
    (finrank_le : finrank ℚ (adjoin ℚ S) ≤ σ s) (subset : S ⊆ smallPolyRoots (σ s) ∅) :
    (discr (adjoin ℚ S)).natAbs ≤ 2 ^ σ (s + 8) := by
  set L := adjoin ℚ S
  have silverman : log |(discr L : ℝ)| ≤ 4 * finrank ℚ L ^ 4 * (2 * σ s + 1) :=
    log_abs_discr_le_of_generators_height_le (adjoin_preimage_val_eq_top ℚ S) (by positivity)
      fun a ha ↦ by simpa using absLogHeight₁_le_of_mem_smallPolyRoots_empty (subset ha)
  have log_le : log |(discr L : ℝ)| ≤ σ (s + 6) := silverman.trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity; (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible exact GrowthScale.one_le_cast _ _); positivity))
  rify
  exact (le_exp_of_log_le log_le).trans (exp_le_two_pow (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))))
theorem exists_finrank_adjoin_le_and_discr_le {T : Finset ℂ} (card : T.card ≤ σ.dim s)
    (subset : (T : Set ℂ) ⊆ smallPolyRoots (σ s) ∅) : ∃ _ : NumberField (adjoin ℚ (T : Set ℂ)),
      finrank ℚ (adjoin ℚ (T : Set ℂ)) ≤ σ (s + 1) ∧
        (discr (adjoin ℚ (T : Set ℂ))).natAbs ≤ 2 ^ σ (s + 10) := by
  set L := adjoin ℚ (T : Set ℂ)
  obtain ⟨_, finrank_le⟩ : FiniteDimensional ℚ L ∧ finrank ℚ L ≤ σ (s + 1) := by
    have degree := finrank_adjoin_range_le (k := ℚ) (Set.empty_subset _) (by simpa)
      fun a : (T : Set ℂ) ↦ subset a.2
    rwa [Subtype.range_coe] at degree
  have discr_le : (discr L).natAbs ≤ 2 ^ σ (s + 1 + 8) :=
    natAbs_discr_adjoin_le finrank_le (by (focus open Size in ((with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  exact ⟨inferInstance, finrank_le, discr_le.trans (by (focus (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega))))⟩
end Size
section
namespace IntermediateField
end IntermediateField
open IntermediateField
variable (K : IntermediateField ℚ ℂ)
structure IntermediateField.IsSmallNumberField (τ : GrowthScale) (s : ℕ) : Prop where
  [numberField : NumberField K]
  finrank_le : finrank ℚ K ≤ τ.dim s
  natAbs_discr_le : (discr K).natAbs ≤ τ s
variable {K} {K' : IntermediateField ℚ ℂ} {τ : GrowthScale} {s t : ℕ}
theorem IntermediateField.IsSmallNumberField.mono (hK : K.IsSmallNumberField τ s) (hst : s ≤ t) :
    K.IsSmallNumberField τ t :=
  have := hK.numberField
  { finrank_le := GrowthScale.le_dim_of_level_le hK.finrank_le hst
    natAbs_discr_le := GrowthScale.le_size_of_level_le hK.natAbs_discr_le hst }
theorem IntermediateField.IsSmallNumberField.of_dim_eq (hK : K.IsSmallNumberField τ s) {υ : GrowthScale}
    (dim_eq : υ.dim = τ.dim) (le : τ s ≤ υ s) : K.IsSmallNumberField υ s :=
  { hK with finrank_le := dim_eq ▸ hK.finrank_le, natAbs_discr_le := hK.natAbs_discr_le.trans le }
theorem IntermediateField.IsSmallNumberField.expSameDim (hK : K.IsSmallNumberField τ s) :
    K.IsSmallNumberField τ.expSameDim s :=
  have := hK.numberField
  ⟨hK.finrank_le, τ.le_two_pow_of_le hK.natAbs_discr_le⟩
theorem IntermediateField.IsSmallNumberField.of_le (hK : K.IsSmallNumberField τ s) (le : K' ≤ K) :
    K'.IsSmallNumberField τ s := by
  have := hK.numberField
  let := (inclusion le).toAlgebra
  have := numberField_of_le le
  exact
    { finrank_le := (finrank_le_of_le_right le).trans hK.finrank_le
      natAbs_discr_le :=
        (Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr K' K) (discr_ne_zero K)).trans
          hK.natAbs_discr_le }
theorem IntermediateField.IsSmallNumberField.exp_logDegreeRootDiscr_le [NumberField K]
    (hK : K.IsSmallNumberField τ s) :
    exp (logDegreeRootDiscr K) ≤ τ (s + 5) :=
  calc exp (logDegreeRootDiscr K)
    _ ≤ exp ((8 : ℕ) * (1 + log (finrank ℚ K)) + log |(discr K : ℝ)|) := by
      grw [logDegreeRootDiscr, log_rootDiscr_le_log_abs_discr, Nat.cast_ofNat]
    _ ≤ ((3 * finrank ℚ K) ^ 8 * (discr K).natAbs : ℕ) := by
      grw [exp_add, exp_nat_mul, exp_add, exp_one_lt_three]
      simp [exp_log_eq_abs, finrank_pos.ne', discr_ne_zero, Nat.cast_natAbs]
    _ ≤ τ (s + 5) := by (focus have := (hK.finrank_le); have := (hK.natAbs_discr_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
theorem IntermediateField.map_mem_smallPolyRoots_of_house_le [NumberField K] (degree : finrank ℚ K ≤ τ.dim s) {a : K}
    (integral : IsIntegral ℤ a) (house_le : house a ≤ (2 ^ τ s : ℕ)) (ψ : K →+* ℂ) :
    ψ a ∈ smallPolyRoots (τ (s + 2)) ∅ :=
  Size.map_mem_smallPolyRoots ψ.injective (by simp) <|
    mem_smallPolyRoots_empty_of_absLogHeight₁_le (degree.trans (τ.dim_le_size s)) <|
      absLogHeight₁_le_of_house_le integral (by positivity)
        (house_le.trans (le_exp_of_log_le (τ.log_natCast_le le_rfl)))
theorem IntermediateField.IsSmallNumberField.exists_le_adjoin_range (hK : K.IsSmallNumberField τ.expSameDim s) :
    ∃ x : Fin (finrank ℚ K) → ℂ,
      (∀ i, x i ∈ smallPolyRoots (τ (s + 7)) ∅) ∧ K ≤ adjoin ℚ (.range x) := by
  have := hK.numberField
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  refine ⟨fun i ↦ algebraMap K ℂ (b i), fun i ↦ ?_, ?_⟩
  · exact map_mem_smallPolyRoots_of_house_le (τ := τ) (hK.mono le_self_add).finrank_le (hb i).1
      ((hb i).2.trans hK.exp_logDegreeRootDiscr_le) _
  · simpa [← Set.range_comp'] using (adjoin_eq_top_iff_image_val.1 b.adjoin_range_eq_top).ge
theorem IntermediateField.IsSmallNumberField.le_adjoin_smallPolyRoots (hK : K.IsSmallNumberField τ s) :
    K ≤ adjoin ℚ (smallPolyRoots (τ (s + 7)) ∅) :=
  have ⟨_, root, le⟩ := hK.expSameDim.exists_le_adjoin_range
  le.trans (adjoin.mono _ _ _ (Set.range_subset_iff.2 root))
theorem IntermediateField.exists_isSmallNumberField_smallPolyRoots_subset (hτ : τ.Absorbs id) (s : ℕ) :
    ∃ K : IntermediateField ℚ ℂ,
      K.IsSmallNumberField τ (s + 20) ∧ smallPolyRoots (τ s) ∅ ⊆ (K : Set ℂ) := by
  let K := adjoin ℚ (smallPolyRoots (τ s) (∅ : Set ℂ))
  obtain ⟨-, _, degree_le : finrank ℚ K ≤ τ (s + 10)⟩ :=
    normal_and_finrank_le_adjoin_smallPolyRoots (k := ℚ) (K := ℂ) hτ Set.finite_empty
      (by simp) (by simp)
  have discr_le : (discr K).natAbs ≤ 2 ^ τ (s + 18) :=
    natAbs_discr_adjoin_le degree_le (smallPolyRoots_mono (τ.mono le_self_add) subset_rfl)
  exact ⟨K, ⟨by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega), discr_le.trans (by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))⟩, subset_adjoin ℚ _⟩
theorem IntermediateField.IsSmallNumberField.degreeDiscrError_sup_le [NumberField K] [NumberField K']
    (hK' : K'.IsSmallNumberField τ s) {B : ℕ} (hB : B ≤ τ.dim s) :
    degreeDiscrError (K ⊔ K' :) B ≤ τ (s + 10) * degreeDiscrError K B := by
  let E := extendScalars (le_sup_left : K ≤ K ⊔ K')
  have : NumberField E := inferInstanceAs (NumberField (K ⊔ K' :))
  have E_eq : E = adjoin K (K' : Set ℂ) :=
    restrictScalars_injective ℚ (by simp [E, restrictScalars_adjoin_eq_sup])
  have E_le : finrank K E ≤ τ.dim s := by
    grw [E_eq, ← hK'.finrank_le]
    exact Cardinal.toNat_le_toNat (adjoin_rank_le_of_isAlgebraic_left K K') (rank_lt_aleph0 ℚ K')
  have unramified : IsUnramifiedOutside K E (primesDividing K (discr K').natAbs) :=
    isUnramifiedOutside_of_le_inertiaField fun _ _ v not_dvd ↦ E_eq.trans_le <| adjoin_le_iff.2
      fun _ ha ↦ v.mem_ring_inertiaField (v.le_inertiaField_of_not_dvd_discr not_dvd ha)
  calc degreeDiscrError E B
    _ ≤ (finrank K E ^ B + (discr K').natAbs + 6 * finrank K E + 1) * degreeDiscrError K B := by
        simpa [truncatedCount] using (unramified.mono Set.subset_union_right).degreeDiscrError_le
          Set.finite_empty (by simp [discr_ne_zero]) B
    _ ≤ _ := mul_le_mul_of_nonneg_right (by (focus have := (hK'.natAbs_discr_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible exact GrowthScale.one_le_cast _ _))))
        (zero_le_one.trans (one_le_degreeDiscrError K B))
theorem NumberField.IsUnramifiedOutside.isSmallNumberField [NumberField K] {N : ℕ}
    (unramified : IsUnramifiedOutside ℚ K (primesDividing ℚ N))
    (degree_le : finrank ℚ K ≤ τ.dim s) (hN : N ∈ Set.Ioc 0 (τ s)) :
    K.IsSmallNumberField τ (s + 5) where
  finrank_le := by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  natAbs_discr_le := by
    have six_le : 6 ≤ τ.dim (s + 2) := τ.le_dim_of_le_two_pow (k := 3) (by simp) (by simp)
    grw [unramified.natAbs_discr_le hN.1.ne', pow_mul']
    (focus have := (hN.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
theorem IntermediateField.IsSmallNumberField.exists_mem_of_pow_eq [NumberField K] (hK : K.IsSmallNumberField τ s)
    {z : K} {t : ℂ} {n N : ℕ} [NeZero n] (root : t ^ n = z)
    (degree_le : finrank ℚ K * n ≤ τ.dim s) (hN : N ∈ Set.Ioc 0 (τ s))
    (unit : ∀ v : HeightOneSpectrum (𝓞 K), ¬v.p ∣ N → v.ord z = 0) :
    ∃ K' ≥ K, t ∈ K' ∧ K'.IsSmallNumberField τ (s + 7) := by
  let N' := N * (discr K).natAbs
  let K' := K⟮t⟯.restrictScalars ℚ
  have base : IsUnramifiedOutside ℚ K (primesDividing ℚ N') :=
    isUnramifiedOutside_discr.mono fun _ h ↦ h.mul_left N
  obtain ⟨_, degree, unramified⟩ : ∃ _ : NumberField K', finrank ℚ K' ≤ finrank ℚ K * n ∧
      IsUnramifiedOutside ℚ K' (primesDividing ℚ (n * N')) :=
    base.adjoin_of_pow_eq root (NeZero.pos n) fun v off ↦ by
      simp [unit v (mt (·.mul_right _) off)]
  have n_le : n ≤ τ.dim s := (Nat.le_mul_of_pos_left n finrank_pos).trans degree_le
  exact ⟨K', fun a ha ↦ K⟮t⟯.algebraMap_mem ⟨a, ha⟩, mem_adjoin_simple_self K t,
    unramified.isSmallNumberField (s := s + 2) (by (focus have := (degree.trans degree_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
      ⟨by positivity [hN.1, NeZero.pos n, discr_ne_zero K], by (focus have := (hN.2); have := (hK.natAbs_discr_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩⟩
theorem IntermediateField.isSmallNumberField_adjoin_of_inertia_fixed {ι : Type} {x : ι → ℂ} {S : Finset (ι → ℂ)}
    (card_le : S.card ≤ τ.dim s) (conjugate : ∀ φ : ℂ ≃+* ℂ, φ ∘ x ∈ S) {q : ℕ}
    (hq : q ∈ Set.Ioc 0 (τ s))
    (fixed : ∀ l [Fact l.Prime] (v : PadicPlace l), ¬ l ∣ q → ∀ σ ∈ v.inertia, σ ∘ x = x) :
    (adjoin ℚ (Set.range x)).IsSmallNumberField τ (s + 5) := by
  set K := adjoin ℚ (Set.range x)
  obtain ⟨_, degree_le : finrank ℚ K ≤ S.card⟩ :=
    finrank_adjoin_le_card_of_forall_smul_mem ℚ conjugate
  have unramified_K : IsUnramifiedOutside ℚ K (primesDividing ℚ q) :=
    isUnramifiedOutside_of_le_inertiaField fun l _ v not_dvd ↦ adjoin_le_iff.2 <|
      Set.range_subset_iff.2 fun i ↦
        v.mem_ring_inertiaField fun σ ↦ congrFun (fixed l v not_dvd σ σ.2) i
  exact unramified_K.isSmallNumberField (degree_le.trans card_le) hq
end
end

-- Lib.Elimination.Root.GeneratedField
section
open Set IntermediateField
namespace Size
variable {s g : ℕ} {σ : GrowthScale} {ξ z : ℂ}
theorem exists_isIntegral_smallPolyRoots_subset_adjoin (hσ : σ.Absorbs id) :
    ∃ ζ ∈ smallPolyRoots (σ (s + 70)) (∅ : Set ℂ), IsIntegral ℤ ζ ∧
      smallPolyRoots (σ s) ∅ ⊆ (IntermediateField.adjoin ℚ {ζ} : Set ℂ) := by
  let A : Set ℂ := smallPolyRoots (σ s) ∅
  obtain ⟨finite, few⟩ : A.Finite ∧ A.ncard ≤ σ (s + 6) :=
    ncard_le_of_subset_smallPolyRoots hσ finite_empty (by simp) subset_rfl
  have card : A.ncard ≤ σ.dim (s + 7) := hσ.le_dim_succ_of_le_size few
  obtain ⟨θ, -, small_θ, primitive⟩ :
      ∃ θ ∈ Submodule.span ℚ A, θ ∈ smallPolyRoots (σ (s + 21)) ∅ ∧ A ⊆ (ℚ⟮θ⟯ : Set ℂ) := by
    simpa using exists_primitive_element_mem_smallPolyRoots (S := (∅ : Set ℚ)) (B := ∅) finite card
      (smallPolyRoots_mono (σ.mono le_self_add) (empty_subset _))
  obtain ⟨N, pos, le, integral⟩ := exists_le_two_pow_isIntegral_natCast_mul small_θ
  have small : N * θ ∈ smallPolyRoots (σ (s + 70)) ∅ := by (focus have := (hσ.le_of_le_two_pow le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_mem_smallPolyValues); (with_reducible apply natCast_mem_smallPolyValues); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have generates : ℚ⟮N * θ⟯ = ℚ⟮θ⟯ := by
    simpa [mul_comm] using adjoin_simple_mul_algebraMap θ (N : ℚ) (by positivity)
  exact ⟨N * θ, small, integral, generates ▸ primitive⟩
theorem mem_smallFractions_of_mem_adjoin_simple (hξ : ξ ∈ smallPolyRoots (σ s) ∅)
    (hz : z ∈ smallPolyRoots (σ s) ∅) (mem : z ∈ ℚ⟮ξ⟯) :
    z ∈ smallFractions (σ (s + 62)) {ξ} := by
  have family : IsSmallFamily σ s (∅ : Set ℚ) {z, ξ} :=
    .of_algebraicIndependent (u := Empty.elim) algebraicIndependent_empty_type zero_le (toFinite _)
      (σ.ncard_pair_le_dim ..) (by simp [range_eq_empty, pair_subset_iff, hξ, hz])
  obtain ⟨integral, degree⟩ :=
    finrank_adjoin_simple_le_of_mem_smallPolyRoots (k := ℚ) (empty_subset _) hξ
  let B := (adjoin.powerBasis integral).basis
  have polynomial : z ∈ smallPolyValues (σ (s + 3)) (algebraMap ℚ _ '' univ ∪ {ξ}) := by
    have eq : ∑ i, algebraMap ℚ _ (B.repr ⟨z, mem⟩ i) * ξ ^ (i : ℕ) = z := by
      simpa [B, Algebra.smul_def] using congrArg Subtype.val (B.sum_repr ⟨z, mem⟩)
    rw [← eq]
    have few : (adjoin.powerBasis integral).dim ≤ σ s := (adjoin.finrank integral).ge.trans degree
    (focus have := (fun i : Fin _ ↦ i.2.le.trans few); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply pow_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  obtain ⟨d, pos, le, multiple⟩ := family.exists_mul_mem_smallPolyValues le_self_add polynomial
  exact ⟨_, by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), d, natCast_mem_smallPolyValues_of_le_two_pow (by (focus (with_reducible apply GrowthScale.le_two_pow_of_le_two_pow); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)),
    by simpa using pos.ne', rfl⟩
end Size
end

-- Lib.Projective.Cone.Basic
section
open Filter MvPolynomial Set Submodule Topology
variable {A κ : Type} {f : A → κ → ℂ} {S V : Set A} {x : κ → ℂ} {p : A}
theorem coneOver_image {B : Type} (c : B → A) (T : Set B) :
    coneOver f (c '' T) = coneOver (f ∘ c) T := by
  simp [coneOver]
theorem Proportional.mem_coneOver {y} (h : Proportional x y) (mem : x ∈ coneOver f S) :
    y ∈ coneOver f S :=
  have ⟨p, hp, above⟩ := mem
  ⟨p, hp, above.trans h⟩
theorem coneOver_mono (subset : V ⊆ S) : coneOver f V ⊆ coneOver f S :=
  fun _ ⟨p, hp, proportional⟩ => ⟨p, subset hp, proportional⟩
section Ideal
variable {F : MvPolynomial κ ℂ}
theorem MvPolynomial.IsHomogeneous.mem_vanishingIdeal_coneOver_iff {k : ℕ}
    (hF : F.IsHomogeneous k) :
    F ∈ vanishingIdeal ℂ (coneOver f S) ↔ ∀ p ∈ S, eval (f p) F = 0 := by
  constructor
  · exact fun mem p hp => mem _ ⟨p, hp, .rfl⟩
  · rintro vanish _ ⟨p, hp, s, -, rfl⟩
    simp [hF.eval_smul, vanish p hp]
theorem mem_vanishingIdeal_coneOver_iff : F ∈ vanishingIdeal ℂ (coneOver f S) ↔
    ∀ k, ∀ p ∈ S, eval (f p) (homogeneousComponent k F) = 0 := by
  refine ⟨fun hF k p hp => ?_, fun components => ?_⟩
  · exact eval_homogeneousComponent_eq_zero_of_smul (fun s hs => hF _ ⟨p, hp, s, hs, rfl⟩) k
  · rw [← F.sum_homogeneousComponent]
    exact sum_mem fun k _ =>
      (homogeneousComponent_isHomogeneous k F).mem_vanishingIdeal_coneOver_iff.2 (components k)
theorem homogeneousComponent_mem_vanishingIdeal_coneOver (hF : F ∈ vanishingIdeal ℂ (coneOver f S))
    (k : ℕ) : homogeneousComponent k F ∈ vanishingIdeal ℂ (coneOver f S) :=
  (homogeneousComponent_isHomogeneous k F).mem_vanishingIdeal_coneOver_iff.2
    (mem_vanishingIdeal_coneOver_iff.1 hF k)
theorem eval_eq_zero_of_mem_vanishingIdeal_coneOver {D : ℕ}
    (forms : ∀ G ∈ vanishingIdeal ℂ (coneOver f S), (∃ k ≤ D, G.IsHomogeneous k) → eval x G = 0)
    (hF : F ∈ vanishingIdeal ℂ (coneOver f S)) (degree : F.totalDegree ≤ D) : eval x F = 0 := by
  rw [← F.sum_homogeneousComponent, map_sum]
  exact Finset.sum_eq_zero fun k hk => forms _
    (homogeneousComponent_mem_vanishingIdeal_coneOver hF k)
    ⟨k, by grind, homogeneousComponent_isHomogeneous k F⟩
theorem mem_zeroLocus_vanishingIdeal_coneOver_iff :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver f S)) ↔ ∀ (k : ℕ) (F : MvPolynomial κ ℂ),
      F.IsHomogeneous k → (∀ p ∈ S, eval (f p) F = 0) → eval x F = 0 :=
  ⟨fun mem _ F hF vanish => mem F (hF.mem_vanishingIdeal_coneOver_iff.2 vanish),
    fun forms _ hF => eval_eq_zero_of_mem_vanishingIdeal_coneOver
      (fun G mem ⟨k, _, hG⟩ => forms k G hG (hG.mem_vanishingIdeal_coneOver_iff.1 mem)) hF le_rfl⟩
end Ideal
section Proper
variable [TopologicalSpace A]
structure IsSemiproperAt (f : A → κ → ℂ) (S : Set A) (x : κ → ℂ) : Prop where
  point_ne_zero : x ≠ 0
  exists_isCompact :
    ∃ K ⊆ S, IsCompact K ∧ ∀ᶠ v in 𝓝 x, ∀ p ∈ S, v ∈ ℂ ∙ f p → f p ∈ coneOver f K
theorem isSemiproperAt_iff (f : A → κ → ℂ) (S : Set A) (x : κ → ℂ) :
    IsSemiproperAt f S x ↔
    (x ≠ 0) ∧
    (∃ K ⊆ S, IsCompact K ∧ ∀ᶠ v in 𝓝 x, ∀ p ∈ S, v ∈ ℂ ∙ f p → f p ∈ coneOver f K) := by
  constructor
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
theorem IsSemiproperAt.mem_coneOver_of_mem_closure (h : IsSemiproperAt f S x)
    (continuous : ContinuousOn f S) (ne : ∀ p ∈ S, f p ≠ 0) (mem : x ∈ closure (coneOver f S)) :
    x ∈ coneOver f S := by
  obtain ⟨K, subset, compact, near⟩ := h.exists_isCompact
  obtain ⟨𝒰, cone, tends⟩ := mem_closure_iff_ultrafilter.1 mem
  have over_K : ∀ᶠ v in 𝒰, v ∈ coneOver f K := by
    filter_upwards [tends near, cone] with v near ⟨p, hp, line⟩
    exact line.mem_coneOver (near p hp line.mem_span)
  obtain ⟨q, hq⟩ := over_K.choice
  obtain ⟨inside, under : ∀ᶠ v in 𝒰, Proportional (f (q v)) v⟩ := eventually_and.1 hq
  obtain ⟨r, hr, converges⟩ := compact.ultrafilter_le_nhds' (𝒰.map q) inside
  have limit : Tendsto q 𝒰 (𝓝[K] r) := tendsto_nhdsWithin_iff.2 ⟨converges, inside⟩
  exact ⟨r, subset hr, .of_tendsto (ne r (subset hr)) h.point_ne_zero
    ((continuous.mono subset r hr).tendsto.comp limit) tends under⟩
theorem IsOffZeroLocus.exists_eval_ne_zero {ι : Type} {𝓑 : Set (Finset ι)} (e : ι → κ)
    (off : IsOffZeroLocus 𝓑 (x ∘ e)) :
    ∃ F, eval x F ≠ 0 ∧ ∀ v : κ → ℂ, eval v F ≠ 0 → IsOffZeroLocus 𝓑 (v ∘ e) :=
  have ⟨T, hT, ne⟩ := off
  ⟨∏ i ∈ T, X (e i), by simpa [Finset.prod_eq_zero_iff] using ne,
    fun v ne => ⟨T, hT, by simpa [Finset.prod_eq_zero_iff] using ne⟩⟩
structure IsBoundary (f : A → κ → ℂ) (S : Set A) (𝓑 : Set (Finset κ)) : Prop where
  isOffZeroLocus : ∀ p ∈ S, IsOffZeroLocus 𝓑 (f p)
  isSemiproperAt : ∀ x, IsOffZeroLocus 𝓑 x → IsSemiproperAt f S x
theorem isBoundary_iff (f : A → κ → ℂ) (S : Set A) (𝓑 : Set (Finset κ)) :
    IsBoundary f S 𝓑 ↔
    (∀ p ∈ S, IsOffZeroLocus 𝓑 (f p)) ∧
    (∀ x, IsOffZeroLocus 𝓑 x → IsSemiproperAt f S x) := by
  constructor
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
namespace IsBoundary
variable {𝓑 : Set (Finset κ)} (h : IsBoundary f S 𝓑)
include h
theorem nonempty (T) (hT : T ∈ 𝓑) : T.Nonempty :=
  T.nonempty_iff_ne_empty.2 fun empty =>
    (h.isSemiproperAt 0 ⟨T, hT, by simp [empty]⟩).point_ne_zero rfl
theorem isOffZeroLocus_of_mem (hx : x ∈ coneOver f S) : IsOffZeroLocus 𝓑 x :=
  have ⟨p, hp, above⟩ := hx
  (h.isOffZeroLocus p hp).of_mem_span above.symm.mem_span
theorem isOffZeroLocus_of_forall (hx : x ∈ coneOver f S) {y : κ → ℂ}
    (ne : ∀ i, x i ≠ 0 → y i ≠ 0) : IsOffZeroLocus 𝓑 y :=
  have ⟨T, hT, off⟩ := h.isOffZeroLocus_of_mem hx
  ⟨T, hT, fun i hi => inChart_univ.2 (ne i (off i hi).1)⟩
theorem exists_isSemiproperAt_off_hypersurface (x) (hx : x ∈ coneOver f S) :
    ∃ F, eval x F ≠ 0 ∧ ∀ v, eval v F ≠ 0 → IsSemiproperAt f S v :=
  have ⟨F, ne, off⟩ := (h.isOffZeroLocus_of_mem hx).exists_eval_ne_zero id
  ⟨F, ne, fun v hv => h.isSemiproperAt v (off v hv)⟩
end IsBoundary
namespace Topology.IsInducing
variable {B : Type} [TopologicalSpace B] {e : B → A} {T : Set B} (he : IsInducing e)
  (image : e '' T = S)
include he image
theorem isSemiproperAt_comp_iff : IsSemiproperAt (f ∘ e) T x ↔ IsSemiproperAt f S x := by
  simp only [isSemiproperAt_iff, ← image, exists_subset_image_iff, ← he.isCompact_iff,
    forall_mem_image, coneOver_image, Function.comp_apply]
theorem isBoundary_comp_iff {𝓑} : IsBoundary (f ∘ e) T 𝓑 ↔ IsBoundary f S 𝓑 := by
  simp [isBoundary_iff, he.isSemiproperAt_comp_iff image, ← image]
end Topology.IsInducing
end Proper
section Immersion
variable [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → κ → ℂ} {w : E}
structure IsProjectiveImmersionAt (g : E → κ → ℂ) (w : E) : Prop where
  analyticAt : AnalyticAt ℂ g w
  ne_zero : g w ≠ 0
  eq_zero : ∀ v, fderiv ℂ g w v ∈ ℂ ∙ g w → v = 0
theorem AnalyticAt.isProjectiveImmersionAt_iff (analytic : AnalyticAt ℂ g w) :
    IsProjectiveImmersionAt g w ↔ ∀ (a : ℂ) v, a • g w + fderiv ℂ g w v = 0 → a = 0 ∧ v = 0 := by
  constructor
  · intro immersion a v relation
    obtain rfl : v = 0 := immersion.eq_zero v <| mem_span_singleton.2
      ⟨-a, by linear_combination (norm := module) -relation⟩
    simpa [immersion.ne_zero] using relation
  · intro independent
    have ne_zero : g w ≠ 0 := fun zero => one_ne_zero (independent 1 0 (by simp [zero])).1
    refine ⟨analytic, ne_zero, fun v radial => ?_⟩
    obtain ⟨μ, radial⟩ := mem_span_singleton.1 radial
    exact (independent (-μ) v (by simp [← radial])).2
theorem fderiv_mem_span_of_mapsTo {ι : Type} [Fintype ι] {z : E → ι → ℂ} {v : E}
    (hz : DifferentiableAt ℂ z w) (hg : DifferentiableAt ℂ g w) {Φ : (ι → ℂ) → κ → ℂ}
    (line : ∀ᶠ u in 𝓝 w, MapsTo Φ (ℂ ∙ z u) (ℂ ∙ g u)) (hΦ : DifferentiableAt ℂ Φ (z w))
    (ne : Φ (z w) ≠ 0) (radial : fderiv ℂ z w v ∈ ℂ ∙ z w) : fderiv ℂ g w v ∈ ℂ ∙ g w := by
  obtain ⟨μ, radial⟩ := mem_span_singleton.1 radial
  obtain ⟨i, hi : Φ (z w) i ≠ 0⟩ := Function.ne_iff.1 ne
  let γ (p : ℂ × E) := Φ (p.1 • z p.2)
  have hγ : HasFDerivAt γ _ (1, w) := (one_smul ℂ (z w) ▸ hΦ).hasFDerivAt.comp (1, w) <|
    hasFDerivAt_fst.fun_smul (hz.hasFDerivAt.comp (1, w) hasFDerivAt_snd)
  have hg' : HasFDerivAt (fun p : ℂ × E => g p.2) _ (1, w) :=
    hg.hasFDerivAt.comp (1, w) hasFDerivAt_snd
  have minors : (fun p => γ p i • g p.2) =ᶠ[𝓝 (1, w)] fun p => g p.2 i • γ p := by
    filter_upwards [line.prod_inr_nhds 1] with p line
    obtain ⟨c, eq : _ = γ p⟩ := mem_span_singleton.1 (line (mem_span_singleton.2 ⟨p.1, rfl⟩))
    simp [← eq, smul_smul, mul_comm]
  have product := ((hasFDerivAt_pi'.1 hγ i).fun_smul hg').unique
    (((hasFDerivAt_pi'.1 hg' i).fun_smul hγ).congr_of_eventuallyEq minors)
  have relation : Φ (z w) i • fderiv ℂ g w v = fderiv ℂ g w v i • Φ (z w) := by
    simpa [← radial, γ] using congr($product (-μ, v))
  rw [← smul_mem_iff _ hi, relation]
  exact smul_mem _ _ (line.self_of_nhds (mem_span_singleton_self _))
theorem fderiv_mem_span_of_segreProduct {ι : Type} [Fintype ι] {f : E → ι → ℂ} {v : E}
    (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) (f_ne : f w ≠ 0) (g_ne : g w ≠ 0)
    (radial : fderiv ℂ (fun u => segreProduct (f u) (g u)) w v ∈ ℂ ∙ segreProduct (f w) (g w)) :
    fderiv ℂ f w v ∈ ℂ ∙ f w ∧ fderiv ℂ g w v ∈ ℂ ∙ g w := by
  obtain ⟨⟨i, j⟩, ne⟩ := Function.ne_iff.1 (segreProduct_ne_zero.2 ⟨f_ne, g_ne⟩)
  have product : DifferentiableAt ℂ (fun u => segreProduct (f u) (g u)) w := by
    fun_prop [segreProduct]
  constructor
  · exact fderiv_mem_span_of_mapsTo product hf (Φ := (· ∘ (·, j)))
      (.of_forall fun _ _ mem => (column_and_row_mem_span mem).1 j)
      (by fun_prop) (Function.ne_iff.2 ⟨i, ne⟩) radial
  · exact fderiv_mem_span_of_mapsTo product hg (Φ := (· ∘ (i, ·)))
      (.of_forall fun _ _ mem => (column_and_row_mem_span mem).2 i)
      (by fun_prop) (Function.ne_iff.2 ⟨j, ne⟩) radial
namespace IsProjectiveImmersionAt
variable (hg : IsProjectiveImmersionAt g w)
include hg
theorem analyticAt_smul (s : ℂ) : AnalyticAt ℂ (fun z : ℂ × E => z.1 • g z.2) (s, w) :=
  analyticAt_fst.smul (hg.analyticAt.comp_of_eq analyticAt_snd rfl)
theorem injective_fderiv_smul {s : ℂ} (hs : s ≠ 0) :
    Function.Injective (fderiv ℂ (fun z : ℂ × E => z.1 • g z.2) (s, w)) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨a, v⟩ zero => ?_
  have snd : HasFDerivAt (fun z : ℂ × E => g z.2) _ (s, w) :=
    hg.analyticAt.differentiableAt.hasFDerivAt.comp (s, w) hasFDerivAt_snd
  replace zero : a • g w + fderiv ℂ g w (s • v) = 0 := by
    simpa [(hasFDerivAt_fst.fun_smul snd).fderiv, add_comm] using zero
  simpa [hs] using hg.analyticAt.isProjectiveImmersionAt_iff.1 hg a _ zero
theorem of_mapsTo_span {ι : Type} [Fintype ι] {z : E → ι → ℂ} (hz : AnalyticAt ℂ z w)
    {Φ : (ι → ℂ) → κ → ℂ} (origin : Φ 0 = 0)
    (line : ∀ᶠ u in 𝓝 w, MapsTo Φ (ℂ ∙ z u) (ℂ ∙ g u)) (hΦ : DifferentiableAt ℂ Φ (z w))
    (ne_zero : Φ (z w) ≠ 0) : IsProjectiveImmersionAt z w :=
  ⟨hz, fun zero => ne_zero (by rwa [zero]), fun v => hg.eq_zero v ∘
    fderiv_mem_span_of_mapsTo hz.differentiableAt hg.analyticAt.differentiableAt line hΦ ne_zero⟩
theorem of_refines {ι : Type} [Fintype ι] {z : E → ι → ℂ} (hz : AnalyticAt ℂ z w) (j : κ → ι)
    (ne_zero : z w ∘ j ≠ 0) (multiple : ∀ᶠ u in 𝓝 w, z u ∘ j ∈ ℂ ∙ g u) :
    IsProjectiveImmersionAt z w :=
  hg.of_mapsTo_span hz rfl (multiple.mono fun _ => mapsTo_comp_span) (by fun_prop) ne_zero
variable [FiniteDimensional ℂ E]
theorem map_smul_nhds (card : Module.finrank ℂ E + 1 = Fintype.card κ) {t : ℂ} (ht : t ≠ 0) :
    map (fun z : ℂ × E => z.1 • g z.2) (𝓝 (t, w)) = 𝓝 (t • g w) :=
  (hg.analyticAt_smul t).map_nhds_eq_of_injective (hg.injective_fderiv_smul ht)
    (by simp [← card, add_comm])
theorem exists_analyticAt_local_leftInverse : ∃ ψ : (κ → ℂ) → E,
    (∀ x y, Proportional x y → ψ x = ψ y) ∧ (∀ x, Proportional (g w) x → AnalyticAt ℂ ψ x) ∧
      ∀ᶠ v in 𝓝 w, ∀ x, Proportional (g v) x → ψ x = v := by
  obtain ⟨i, hi⟩ : ∃ i, g w i ≠ 0 := Function.ne_iff.1 hg.ne_zero
  let chart (x : κ → ℂ) := (x i)⁻¹ • x
  have congr {x y} (h : Proportional x y) : chart y = chart x := by
    obtain ⟨s, hs, rfl⟩ := h
    simp [chart, smul_smul, hs]
  have analytic {x : κ → ℂ} (ne : x i ≠ 0) : AnalyticAt ℂ chart x :=
    have entry : AnalyticAt ℂ (· i) x := analyticAt_pi_iff.1 analyticAt_id i
    (entry.inv ne).smul analyticAt_id
  have immersion : IsProjectiveImmersionAt (chart ∘ g) w :=
    hg.of_refines ((analytic hi).comp hg.analyticAt) id (by simp [chart, hi, hg.ne_zero])
      (.of_forall fun _ => mem_span_singleton.2 ⟨_, rfl⟩)
  obtain ⟨Ψ, hΨ, inverse⟩ := immersion.analyticAt.exists_leftInverse <|
    (injective_iff_map_eq_zero _).2 fun v zero => immersion.eq_zero v (by simp [zero])
  exact ⟨Ψ ∘ chart, fun _ _ h => congrArg Ψ (congr h).symm,
    fun _ h => hΨ.comp_of_eq (analytic (h.apply_ne_zero hi)) (congr h),
    inverse.mono fun _ eq _ h => (congrArg Ψ (congr h)).trans eq⟩
theorem exists_analyticAt_eq_smul (card : Module.finrank ℂ E + 1 = Fintype.card κ) :
    ∃ ψ χ, (∀ x y, Proportional x y → ψ x = ψ y) ∧ ψ ∘ g =ᶠ[𝓝 w] id ∧ AnalyticAt ℂ ψ (g w) ∧
      AnalyticAt ℂ χ (g w) ∧ ∀ᶠ x in 𝓝 (g w), x = (χ x : ℂ) • g (ψ x) := by
  obtain ⟨ψ, congr, analytic, inverse⟩ := hg.exists_analyticAt_local_leftInverse
  obtain ⟨Ψ, hΨ, left⟩ :=
    (hg.analyticAt_smul 1).exists_leftInverse (hg.injective_fderiv_smul one_ne_zero)
  refine ⟨ψ, Prod.fst ∘ Ψ, congr, inverse.mono fun _ eq => eq _ .rfl, analytic _ .rfl,
    analyticAt_fst.comp (by simpa using hΨ), ?_⟩
  rw [← one_smul ℂ (g w), ← hg.map_smul_nhds card one_ne_zero, eventually_map]
  filter_upwards [left, (eventually_ne_nhds one_ne_zero).prod_nhds inverse]
    with ⟨a, v⟩ left ⟨ne, inverse⟩
  rw [Function.comp_apply, left, inverse _ (.smul .rfl ne)]
end IsProjectiveImmersionAt
end Immersion
end

-- Lib.Optimal.Projective.Basic
section
abbrev sourceTypeUp0606.{u} {α : Sort u} (_ : α) : Sort u := α
open MvPolynomial Set
noncomputable section
def Set.IsZariskiOpenIn {κ : Type} (S Z : Set (κ → ℂ)) : Prop :=
  ∀ x ∈ S, ∃ h, eval x h ≠ 0 ∧ ∀ y ∈ Z, eval y h ≠ 0 → y ∈ S
theorem Set.IsZariskiOpenIn.mono {κ : Type} {S S' Z Z' : Set (κ → ℂ)} (hS : S.IsZariskiOpenIn Z)
    (hZ : Z' ⊆ Z) (subset : S' ⊆ S) (trace : S ∩ Z' ⊆ S') : S'.IsZariskiOpenIn Z' :=
  fun x hx => (hS x (subset hx)).imp fun _ => .imp_right fun mem y hy off =>
    trace ⟨mem y (hZ hy) off, hy⟩
structure QuasiProjectiveModel (A : Type) where
  κ : Type
  [fintype : Fintype κ]
  carrier : Set A
  coords : A → κ → ℂ
  ne_zero : ∀ p ∈ carrier, coords p ≠ 0
  locallyClosed : (coneOver coords carrier).IsZariskiOpenIn
    (zeroLocus ℂ (vanishingIdeal ℂ (coneOver coords carrier)))
instance srcUp06061 : sourceTypeUp0606 (@QuasiProjectiveModel.fintype) := @QuasiProjectiveModel.fintype
def MvPolynomial.DegreeLEOver {κ : Type} (K : Set ℂ) (δ : ℕ) (F : MvPolynomial κ ℂ) : Prop :=
  F.totalDegree ≤ δ ∧ ↑F.coeffs ⊆ K
abbrev MvPolynomial.AlgebraicSizeLE {κ : Type} (F : MvPolynomial κ ℂ) (g : ℕ) (T : Set ℂ := ∅) :
    Prop :=
  F.DegreeLEOver (Size.smallPolyRoots g T) g
namespace QuasiProjectiveModel
variable {A : Type} (P : QuasiProjectiveModel A)
abbrev cone (W : Set A) : Set (P.κ → ℂ) := coneOver P.coords W
abbrev ideal (W : Set A) : Ideal (MvPolynomial P.κ ℂ) := vanishingIdeal ℂ (P.cone W)
def zeroSet (𝒢 : Set (MvPolynomial P.κ ℂ)) : Set A := {p ∈ P.carrier | ∀ F ∈ 𝒢, F ∈ P.ideal {p}}
def IsClosed (W : Set A) : Prop := ∃ 𝒢, W = P.zeroSet 𝒢
abbrev IsSubvariety : Set A → Prop := Zariski.IsSubvariety P.IsClosed
abbrev dim : Set A → ℕ := Zariski.dim P.IsClosed
abbrev IsComponent : Set A → Set A → Prop := Zariski.IsComponent P.IsClosed
def IsCutOut (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢, (∀ F ∈ 𝒢, F.DegreeLEOver K δ) ∧ V = P.zeroSet 𝒢
abbrev HasEquationsOfSize (g : ℕ) (V : Set A) (T : Set ℂ := ∅) : Prop :=
  P.IsCutOut (Size.smallPolyRoots g T) g V
structure FamilySizeLE (g : ℕ) (𝒲 : Set (Set A)) (T : Set ℂ := ∅) : Prop where
  encard_le : 𝒲.encard ≤ g
  small : ∀ W ∈ 𝒲, P.HasEquationsOfSize g W T
def imageCount (S : Set A) : ℕ∞ := ((ℂ ∙ P.coords ·) '' S).encard
structure IsConjugate (σ : ℂ ≃+* ℂ) (p p' : A) : Prop where
  left_mem : p ∈ P.carrier
  right_mem : p' ∈ P.carrier
  comp_coords : Proportional (σ ∘ P.coords p) (P.coords p')
def PointDegreeLE (k : Type) [Field k] [Algebra k ℂ] (d : ℕ) (p : A) : Prop :=
  ∃ L : IntermediateField k ℂ,
    FiniteDimensional k L ∧ Module.finrank k L ≤ d ∧ HasRatiosIn L (P.coords p)
structure SizeLE (g : ℕ) (T : Set ℂ := ∅) (V : Set A := P.carrier) : Prop where
  card_le : Fintype.card P.κ ≤ g
  locallyClosed : ∃ 𝓔 𝓧 : Set (MvPolynomial P.κ ℂ), (∀ F ∈ 𝓔 ∪ 𝓧, F.AlgebraicSizeLE g T) ∧
    P.cone V = {x | (∀ F ∈ 𝓔, eval x F = 0) ∧ ∃ F ∈ 𝓧, eval x F ≠ 0}
end QuasiProjectiveModel
end
end

-- Lib.BDivisor.HilbertFunction
section
open Module IntermediateField Submodule Cartier Set
namespace FunctionField
variable {k K κ : Type} [Field k] [Field K] [Algebra k K] [Fintype κ] {n r d : ℕ} {w : κ → K}
theorem finrank_adjoin_adjoin_comm (S T : Set K) :
    finrank (adjoin (adjoin k S) T) K = finrank (adjoin (adjoin k T) S) K :=
  (have eqStep1 := adjoin_adjoin_comm k S T; congr(finrank ↥($eqStep1) K))
theorem HasDimension.isTranscendenceBasis_of_finrank_pos [HasDimension k K n] {z : Fin n → K}
    (pos : 0 < finrank (adjoin k (range z)) K) : IsTranscendenceBasis k z :=
  have := finite_of_finrank_pos pos
  (isAlgebraic_adjoin_iff_top.1 inferInstance).isTranscendenceBasis_of_le_trdeg_of_finite k z
    (by simp [HasDimension.trdeg_eq])
namespace CartierBDivisor
theorem affineForms_pow_le_sections (m : ℕ) :
    affineForms k (range w) ^ m ≤ (m • poleDivisor k w).sections := by
  grw [← graded_pow_le sections, affineForms, ← Option.range_elim,
    span_le.2 (range_subset_iff.2 mem_sections_hyperplaneDivisor), poleDivisor]
open MvPolynomial in
theorem finrank_affineForms_pow {z : Fin n → K} (hz : AlgebraicIndependent k z) (j : ℕ) :
    finrank k ↥(affineForms k (range z) ^ j) = (j + n).choose n := by
  rw [affineForms_pow_range_eq_map, ← (equivMapOfInjective (aeval z).toLinearMap hz _).finrank_eq,
    finrank_restrictTotalDegree, Fintype.card_fin]
instance : FiniteDimensional k (affineForms k (range w)) := .span_of_finite k (toFinite _)
variable [CharZero k]
open MvPolynomial in
theorem exists_mem_sections_poleDivisor_sub [HasDimension k K n] (a : K) (z : Fin n → K) :
    ∃ c : Fin n → ℕ, a ∈ (poleDivisor k fun i ↦ z i - c i • a).sections := by
  obtain rfl | ne := eq_or_ne a 0
  · exact ⟨0, zero_mem _⟩
  let p (o : Option (Fin n)) : K := o.elim 1 z / a
  obtain ⟨P, root, P_ne⟩ : ∃ P : MvPolynomial _ k, aeval p P = 0 ∧ P ≠ 0 := by
    by_contra! free
    simpa [HasDimension.trdeg_eq] using (algebraicIndependent_iff.2 free).cardinalMk_le_trdeg
  obtain ⟨_, Q, not_dvd, rfl⟩ := WfDvdMonoid.max_power_factor P_ne (prime_X (i := none)).irreducible
  replace root : aeval p Q = 0 := by simpa [p, ne] using root
  have at_infinity : (optionEquivLeft k _ Q).coeff 0 ≠ 0 := by
    rwa [Ne, ← Polynomial.X_dvd_iff, ← optionEquivLeft_X_none, map_dvd_iff]
  obtain ⟨c, -, off⟩ :=
    exists_eval_add_natCast_ne_zero at_infinity le_rfl Nat.cast_injective.injOn 0
  let q (o : Option (Fin n)) : k := o.elim 0 (c ·)
  have value : eval q Q ≠ 0 := by
    simpa [q, optionEquivLeft_elim_eval, ← Polynomial.coeff_zero_eq_eval_zero] using off
  refine ⟨c, fun v ↦ le_of_not_gt fun large ↦ ?_⟩
  have close (o) : v.1 (p o - algebraMap k K (q o)) < 1 := by
    have eq : p o - algebraMap k K (q o) = o.elim 1 (fun i ↦ z i - c i • a) / a := by
      cases o <;> simp [p, q, sub_div, ne]
    rw [eq, map_div₀, div_lt_one₀ (v.1.pos_iff.2 ne)]
    exact_mod_cast (mem_sections_hyperplaneDivisor o v).trans_lt large
  have congruent : v.1 (aeval p Q - algebraMap k K (eval q Q)) < 1 :=
    v.1.map_aeval_sub_eval_lt_one v.isOver_valuationSubring close Q
  simp [root, Valuation.IsTrivialOn.eq_one _ value] at congruent
variable {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [HasDimension F K r]
variable (F) in
theorem exists_subset_sections_poleDivisor {W : Submodule k K} (fg : W.FG) :
    ∃ z : Fin r → K, (∀ i, z i ∈ W) ∧ W ≤ (poleDivisor F z).sections.restrictScalars k := by
  have := Algebra.charZero_of_charZero k F
  induction W, fg using fg_sup_span_induction with
  | bot => exact ⟨0, by simp, bot_le⟩
  | sup U a _ ih =>
    obtain ⟨z, mem, poles⟩ := ih
    obtain ⟨c, new⟩ := exists_mem_sections_poleDivisor_sub (k := F) a z
    set z' := fun i ↦ z i - c i • a
    have old : poleDivisor F z ≤ poleDivisor F z' := poleDivisor_le_iff.2 ⟨poleDivisor_nonneg,
      fun i ↦ by simpa [z'] using add_mem (mem_sections_poleDivisor i) (nsmul_mem new (c i))⟩
    exact ⟨z', fun i ↦ sub_mem_sup (mem i) (nsmul_mem (mem_span_singleton_self a) _),
      sup_le (fun _ hb ↦ sections_mono old (poles hb)) (by simpa)⟩
theorem exists_noetherNormalization [Algebra.EssFiniteType k K] (top : adjoin F (range w) = ⊤)
    {A : CartierBDivisor k K} (le : poleDivisor k w ≤ A) :
    ∃ z : Fin r → K, IsTranscendenceBasis F z ∧
      poleDivisor k z ≤ A ∧ (A.sections : Set K) ⊆ (poleDivisor F z).sections := by
  obtain ⟨nonneg, hw⟩ := poleDivisor_le_iff.1 le
  obtain ⟨z, mem, poles⟩ := exists_subset_sections_poleDivisor F (W := A.sections) .of_finite
  have integral (i) : IsIntegral (Algebra.adjoin F (range z)) (w i) :=
    isIntegral_of_mem_polesLE (sections_le_polesLE (m := 1) (by simpa using poles (hw i)))
  have := Subalgebra.isAlgebraic_of_adjoin_eq_top _ top
    (forall_mem_range.2 fun i ↦ (integral i).isAlgebraic)
  exact ⟨z, this.isTranscendenceBasis_of_le_trdeg_of_finite F z (by simp [HasDimension.trdeg_eq]),
    poleDivisor_le_iff.2 ⟨nonneg, mem⟩, poles⟩
theorem exists_isTranscendenceBasis_le_poleDivisor [HasDimension k K n] (D : CartierBDivisor k K) :
    ∃ z : Fin n → K, IsTranscendenceBasis k z ∧ D ≤ poleDivisor k z := by
  obtain ⟨S, top⟩ := fg_top k K
  obtain ⟨_, y, le⟩ := (D ⊔ poleDivisor k ((↑) : S → K)).exists_le_poleDivisor
  obtain ⟨D_le, S_le⟩ := sup_le_iff.1 le
  obtain ⟨z, basis, -, poles : ((poleDivisor k y).sections : Set K) ⊆ (poleDivisor k z).sections⟩ :=
    exists_noetherNormalization (F := k) (by simpa using top) S_le
  have le_z : poleDivisor k y ≤ poleDivisor k z :=
    poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, fun i ↦ poles (mem_sections_poleDivisor i)⟩
  exact ⟨z, basis, D_le.trans le_z⟩
open Filter in
theorem volume_poleDivisor [HasDimension k K n] {z : Fin n → K} (hz : IsTranscendenceBasis k z) :
    (poleDivisor k z).volume = finrank (adjoin k (range z)) K := by
  have := hz.finiteDimensional_adjoin
  let F := adjoin k (range z)
  let ξ (i) : F := ⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hξ : IsTranscendenceBasis k ξ := .of_comp_algebraMap (A' := K) hz
  have : HasDimension k F n := hξ.hasDimension inferInstance
  suffices (poleDivisor k ξ).volume = 1 by
    simpa [this] using! volume_pullback K (poleDivisor k ξ)
  have count (t : ℕ) : (t • poleDivisor k ξ).ell = (t + n).choose n := by
    have polynomials : (t • poleDivisor k ξ).sections ≤ affineForms k (range ξ) ^ t := fun _ mem ↦
      mem_affineForms_pow_range_iff_exists_aeval.2 (exists_aeval_eq_of_mem_polesLE hξ.1
        (adjoin_range_coord_eq_top k z) (sections_le_polesLE mem))
    rw [ell, polynomials.antisymm (affineForms_pow_le_sections t), finrank_affineForms_pow hξ.1]
  have limit : Tendsto (fun t : ℕ ↦ (t.descFactorial n / t ^ n : ℝ)) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_ne_atTop 0).mono fun _ ne ↦
      pow_ne_zero n (mod_cast ne))).1 (isEquivalent_descFactorial n)
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_volume _ (-(n • poleDivisor k ξ))) limit ?_
  filter_upwards [eventually_ge_atTop n] with t ht
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [add_nsmul, add_neg_cancel_right, count, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
variable (top : adjoin k (range w) = ⊤)
include top
variable (F) in
theorem exists_factorial_mul_finrank_le [Algebra.EssFiniteType k K] {D : CartierBDivisor k K}
    (nonneg : 0 ≤ D) : ∃ z : Fin r → K,
      IsTranscendenceBasis F z ∧ poleDivisor k z ≤ D + (r + 1) • poleDivisor k w ∧
        r.factorial * (D.sections : Set K).finrank F ≤ finrank (adjoin F (range z)) K := by
  set A := D + (r + 1) • poleDivisor k w
  replace top : adjoin F (range w) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k top
  obtain ⟨z, basis, le, poles⟩ := exists_noetherNormalization top (A := A)
    (le_add_of_nonneg_of_le nonneg (le_self_nsmul poleDivisor_nonneg r.succ_ne_zero))
  have on_fibre (f) (hf : f ∈ D.sections) :
      f ∈ (poleDivisor F z - (r + 1) • poleDivisor F w).sections := by
    rw [poleDivisor.eq_1 F w, ← hyperplaneDivisor_pow,
      mem_sections_sub_hyperplaneDivisor (by simp [funext_iff, Option.forall])]
    intro o
    exact poles (mul_mem_sections hf (pow_mem_sections (mem_sections_hyperplaneDivisor o) _))
  refine ⟨z, basis, le, ?_⟩
  have := Algebra.charZero_of_charZero k F
  rify
  calc (r.factorial * (D.sections : Set K).finrank F : ℝ)
    _ ≤ r.factorial * (poleDivisor F z - (r + 1) • poleDivisor F w).ell := by
      grw [Set.finrank, Submodule.finrank_mono (span_le.2 on_fibre), ell]
    _ ≤ (poleDivisor F z).volume :=
      factorial_mul_ell_le_volume (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top) <| by
        grw [nsmul_le_nsmul_left poleDivisor_nonneg r.le_succ, sub_add_cancel]
    _ = finrank (adjoin F (range z)) K := volume_poleDivisor basis
theorem mul_pow_le_factorial_mul_finrank [Algebra.EssFiniteType k K] {z : Fin r → K}
    (degree : finrank (adjoin F (range z)) K = d) {N : CartierBDivisor k K}
    (le : poleDivisor k z ≤ N) (j : ℕ) : d * j ^ r ≤
      r.factorial * ((j • N + d • poleDivisor k w).sections : Set K).finrank F := by
  obtain rfl | pos := d.eq_zero_or_pos
  · simp
  subst degree
  set E := adjoin F (range z)
  have hz := HasDimension.isTranscendenceBasis_of_finrank_pos pos
  have := hz.finiteDimensional_adjoin
  have := Algebra.charZero_of_charZero k E
  obtain ⟨b, low⟩ : ∃ b : Basis (Fin (finrank E K)) E K,
      ∀ i : Fin _, b i ∈ affineForms k (range w) ^ i.1 :=
    Field.exists_basis_mem_graded (affineForms k (range w) ^ ·)
      (adjoin_eq_top_of_adjoin_eq_top k top)
      fun i ↦ by simpa using mem_affineForms (mem_range_self i)
  have hb (i) : b i ∈ (finrank E K • poleDivisor k w).sections :=
    affineForms_pow_le_sections _ (affineForms_pow_mono subset_rfl i.2.le (low i))
  let ξ (i) : E := ⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  let V := affineForms F (range ξ) ^ j
  have V_le : V.map E.val.toLinearMap ≤ span F ((j • N).sections : Set K) := by
    grw [← sections_mono (nsmul_le_nsmul_right le j), ← affineForms_pow_le_sections, span_coe_pow]
    simp [V, Submodule.map_pow, affineForms, Submodule.map_span, image_insert_eq, ← range_comp', ξ]
  let W := span F ((j • N + finrank E K • poleDivisor k w).sections : Set K)
  have products (i) : span F ((j • N).sections : Set K) ≤ W.comap (.mulRight F (b i)) :=
    span_le.2 fun _ hf ↦ subset_span (mul_mem_sections hf (hb i))
  have count := b.linearIndependent.card_mul_finrank_le (V := V) (W := W)
    fun c hc i ↦ products i (V_le ⟨c, hc, rfl⟩)
  rw [finrank_affineForms_pow (hz.1.of_comp (x := ξ) E.val), Fintype.card_fin] at count
  grw [Set.finrank, ← count, mul_left_comm, ← Nat.succ_pow_le_factorial_mul_choose,
    ← j.le_add_right 1]
theorem exists_volume_eq_and_mul_pow_le [HasDimension k K n] :
    ∃ d : ℕ, (poleDivisor k w).volume = d ∧
      ∀ j : ℕ, d * j ^ n ≤ n.factorial * ((j + d) • poleDivisor k w).ell := by
  obtain ⟨z, hz, le, poles⟩ := exists_noetherNormalization (k := k) top le_rfl
  have same : poleDivisor k z = poleDivisor k w := le.antisymm
    (poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, fun i ↦ poles (mem_sections_poleDivisor i)⟩)
  let d := finrank (adjoin k (range z)) K
  refine ⟨d, by rw [← same, volume_poleDivisor hz], fun j ↦ ?_⟩
  have rank : d * j ^ n ≤ n.factorial *
      ((j • poleDivisor k w + d • poleDivisor k w).sections : Set K).finrank k :=
    mul_pow_le_factorial_mul_finrank top rfl le j
  rwa [Set.finrank, span_eq, ← add_nsmul] at rank
end CartierBDivisor
end FunctionField
end

-- Lib.Complex.Variety.Generic
alias Up0235_exists_isTranscendenceBasis := exists_isTranscendenceBasis
section
section
variable {k A : Type*} [Field k] [Countable k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
theorem ComplexPoint.dense_injective : Dense {x : ComplexPoint k A | Function.Injective x} := by
  have : Countable A := by
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k A›
    exact hf.countable
  simpa [injective_iff_map_eq_zero] using dense_forall_eq_zero (A := A) Set.countable_univ
end
theorem Complex.denseRange_algebraMap (k : Type*) [Field k] [IsAlgClosed k] [Algebra k ℂ] :
    DenseRange (algebraMap k ℂ) := by
  let K := (algebraMap k ℂ).fieldRange
  have I_mem : I ∈ K := IsIntegrallyClosedIn.isIntegral_iff.1 (isIntegral_I k)
  obtain real | all := subfield_eq_of_closed K.isClosed_topologicalClosure
  · simpa [Complex.ext_iff] using real.le (K.le_topologicalClosure I_mem)
  · exact fun z ↦ all.ge trivial
theorem dense_setOf_algebraicIndependent (k σ : Type*) [Field k] [Algebra k ℂ]
    [large : Fact (Cardinal.aleph0 ≤ Algebra.trdeg k ℂ)] [Finite σ] :
    Dense {w : σ → ℂ | AlgebraicIndependent k w} := by
  obtain ⟨v, free⟩ : ∃ v : σ → ℂ, AlgebraicIndependent k v :=
    have ⟨v, free⟩ := Algebra.exists_algebraicIndependent_of_le_trdeg (n := Nat.card σ)
      (Cardinal.natCast_le_aleph0.trans large.out)
    ⟨_, free.comp _ (Finite.equivFin σ).injective⟩
  let K := algebraicClosure k ℂ
  refine ((DenseRange.piMap fun _ ↦ Complex.denseRange_algebraMap K).vadd v).mono ?_
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  have translate : AlgebraicIndependent K fun i ↦ v i + c i := by
    simpa using free.algebraicClosure.polynomial_aeval_of_transcendental
      (f := fun i ↦ .X + .C (c i)) fun _ ↦ Polynomial.transcendental _ (by simp) (by simp)
  exact translate.restrictScalars (algebraMap k K).injective
open Cardinal IntermediateField Set in
theorem Complex.exists_subfield_isTranscendenceBasis (τ : Type) [Countable τ] {S : Set ℂ}
    (hS : S.Countable) :
    ∃ K : Subfield ℂ, S ⊆ K ∧ IsAlgClosed K ∧ #K = 𝔠 ∧ ∃ v : τ → ℂ, IsTranscendenceBasis K v := by
  let k := Subfield.closure S
  have : Countable k := Subfield.countable_closure hS
  obtain ⟨s, hs⟩ := Up0235_exists_isTranscendenceBasis k ℂ
  have infinite : ℵ₀ ≤ #s := le_of_le_of_eq Fact.out hs.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ : Nonempty (s ⊕ τ ≃ s) :=
    Cardinal.eq.1 (add_eq_left infinite (mk_le_aleph0.trans infinite))
  obtain ⟨y, v, basis⟩ : ∃ y v, IsTranscendenceBasis k (Sum.elim y v) :=
    ⟨_, _, (Sum.elim_comp_inl_inr _).symm.subst (hs.comp_equiv e)⟩
  let F := adjoin k (range y)
  let K := algebraicClosure F ℂ
  have over_K : IsTranscendenceBasis K v :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff F K).1 basis.adjoin_of_sumElim.2
  have large : 𝔠 ≤ #K := by
    simpa [aleph0_lt_continuum.not_ge, (mk_le_aleph0.trans_lt aleph0_lt_continuum).not_ge] using
      IsAlgClosed.cardinal_le_max_transcendence_basis' v over_K
  exact ⟨K.toSubfield, fun z hz ↦ K.algebraMap_mem (algebraMap k F ⟨z, Subfield.subset_closure hz⟩),
    inferInstance, large.antisymm' (by simpa using mk_subtype_le (· ∈ K)), v, over_K⟩
theorem ComplexPoint.exists_algEquiv {k : Type} [Field k] [Algebra k ℂ] {A : Subalgebra k ℂ}
    [Algebra.FiniteType k A] {x : ComplexPoint k A} (hx : Function.Injective x) :
    ∃ σ : Gal(ℂ/k), ∀ a : A, σ a = x a :=
  IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq (ι := A.val) (ι' := x)
    trdeg_lt_aleph0_of_finiteType (Ideal.ext fun a ↦ by simpa using (map_eq_zero_iff x hx).symm)
theorem ComplexPoint.denseRange_conjugate {k : Type} [Field k] [Countable k] [Algebra k ℂ]
    (A : Subalgebra k ℂ) [Algebra.FiniteType k A] :
    DenseRange fun σ : Gal(ℂ/k) ↦ (σ.toAlgHom.comp A.val : ComplexPoint k A) :=
  dense_injective.mono fun _ hx ↦ (exists_algEquiv hx).imp fun _ ↦ AlgHom.ext
theorem SpecializesOver.mem_closure_conjugates {k : Type} [Field k] [Countable k] [Algebra k ℂ]
    {ι : Type*} [Finite ι] {p q : ι → ℂ} (h : SpecializesOver k p q) :
    q ∈ closure (Set.range fun σ : Gal(ℂ/k) => σ ∘ p) := by
  obtain ⟨φ, hφ⟩ := h.exists_algHom
  obtain rfl := funext hφ
  exact map_mem_closure (continuous_pi fun _ ↦ ComplexPoint.continuous_apply _)
    (ComplexPoint.denseRange_conjugate _ φ) (Set.forall_mem_range.2 fun σ ↦ ⟨σ, rfl⟩)
end

-- Lib.Theta.NullCone.Basic
section
open Complex
open scoped Real
noncomputable section
variable (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ)
def largeThetaLevel (g : ℕ) : ℕ := 6 ^ (32 * (2 + g) ^ 2)
abbrev thetaNullCone : Set (ThetaChar ι M → ℂ) :=
  coneOver (fun τ : SiegelSpace ι => τ.thetaNull M) Set.univ
variable {ι M}
theorem two_pow_dvd_of_largeThetaLevel_dvd {g : ℕ} (large : largeThetaLevel g ∣ M) {e : ℕ}
    (le : e ≤ 32 * (2 + g) ^ 2) : 2 ^ e ∣ M :=
  (pow_dvd_pow_of_dvd_of_le (by decide : 2 ∣ 6) le).trans large
theorem four_dvd_largeThetaLevel (g : ℕ) : 4 ∣ largeThetaLevel g :=
  two_pow_dvd_of_largeThetaLevel_dvd dvd_rfl (e := 2) (by lia)
instance (g : ℕ) : NeZero (largeThetaLevel g) := ⟨by simp [largeThetaLevel]⟩
theorem largeThetaLevel_dvd_of_le {g g' : ℕ} (h : g ≤ g') :
    largeThetaLevel g ∣ largeThetaLevel g' :=
  pow_dvd_pow 6 (by gcongr)
section Large
variable {g : ℕ} (large : largeThetaLevel g ∣ M)
include large
theorem le_of_largeThetaLevel_dvd [NeZero M] : g ≤ M :=
  (Nat.lt_of_pow_dvd_right (NeZero.ne M) le_rfl
    (two_pow_dvd_of_largeThetaLevel_dvd large (by lia))).le
theorem four_dvd_of_largeThetaLevel_dvd : 4 ∣ M := (four_dvd_largeThetaLevel g).trans large
theorem three_le_two_mul_of_largeThetaLevel_dvd [NeZero M] : 3 ≤ 2 * M := by
  grind [four_dvd_of_largeThetaLevel_dvd large, NeZero.ne M]
theorem even_of_largeThetaLevel_dvd : Even M := by
  grind [four_dvd_of_largeThetaLevel_dvd large]
theorem SiegelSpace.thetaNull_ne_zero [NeZero M] (τ : SiegelSpace ι) : τ.thetaNull M ≠ 0 :=
  τ.thetaNull_ne_zero_of_even (even_of_largeThetaLevel_dvd large)
end Large
theorem largeThetaLevel_le_growthScale {σ : GrowthScale} (hσ : σ.Absorbs id) {s g : ℕ}
    (hg : g ≤ σ s) :
    largeThetaLevel g ≤ σ (s + 9) := by
  unfold largeThetaLevel
  (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega))
namespace Siegel
theorem largeThetaLevel_le_ack (g : ℕ) : largeThetaLevel g ≤ ack 5 (g + 9) :=
  largeThetaLevel_le_growthScale Size.absorbs_id (lt_ack_right 5 g).le
end Siegel
theorem GrowthScale.DimAbsorbs.largeThetaLevel_le {σ : GrowthScale} (hσ : σ.DimAbsorbs (ack 5))
    {s g : ℕ} (hg : g ≤ σ.dim s) : largeThetaLevel g ≤ σ.dim (s + 6) :=
  (Siegel.largeThetaLevel_le_ack g).trans (hσ (s + 5) _ (by (focus (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num)))
namespace SiegelSpace
open MvPolynomial (X)
variable (τ : SiegelSpace ι)
variable (M) in
def thetaNullDeriv : (Sym2 ι → ℂ) →L[ℂ] (ThetaChar ι M → ℂ) :=
  fderiv ℂ (fun s ↦ (coord.invFun s).thetaNull M) τ.coord
variable [NeZero M]
theorem analyticAt_thetaNull : AnalyticAt ℂ (fun s => (coord.invFun s).thetaNull M) τ.coord := by
  refine analyticAt_pi_iff.2 fun c => ?_
  simpa only [weightedTheta_one, thetaNull] using τ.analyticAt_weightedTheta 1 c.toReal 0
theorem thetaNullDeriv_apply (B : Sym2 ι → ℂ) (c : ThetaChar ι M) : τ.thetaNullDeriv M B c =
    π * I * ∑ j, ∑ k, B s(j, k) * τ.weightedTheta (X j * X k) c.toReal 0 :=
  (hasDerivAt_pi.1 (τ.analyticAt_thetaNull.differentiableAt.hasFDerivAt.hasLineDerivAt B) c).unique
    (by simpa [thetaNull, Finset.mul_sum] using τ.hasDerivAt_weightedTheta 1 c.toReal 0 B 0)
end SiegelSpace
end
end
