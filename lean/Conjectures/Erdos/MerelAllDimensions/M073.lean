import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M022
import Conjectures.Erdos.MerelAllDimensions.M071

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.Basic
section
abbrev sourceTypeUp0386.{u} {α : Sort u} (_ : α) : Sort u := α
open Matrix
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n)
section Bracket
variable {R S : Type} [CommRing R] [CommRing S] (x x' : Fin n → R)
theorem ad_eq_sum : L.ad R x = ∑ i, x i • (L.c i).map (↑) := rfl
theorem ad_apply (k j : Fin n) : L.ad R x k j = ∑ i, x i * L.c i k j := by
  simp [ad_eq_sum, Matrix.sum_apply]
theorem continuous_ad [TopologicalSpace R] [IsTopologicalRing R] : Continuous (L.ad R) :=
  (L.ad R).continuous_on_pi
theorem ad_single (i : Fin n) : L.ad R (Pi.single i 1) = (L.c i).map (↑) := by
  simp [ad]
theorem map_ad (f : R →+* S) : (L.ad R x).map f = L.ad S (f ∘ x) := by
  ext i j
  simp [ad_apply]
instance (priority := high) instBracketForallFin [L : LieLattice n] :
    Bracket (Fin n → R) (Fin n → R) :=
  ⟨fun x y ↦ L.ad R x *ᵥ y⟩
theorem lie_apply (k : Fin n) : ⁅x, x'⁆ k = ∑ j, ∑ i, x i * L.c i k j * x' j := by
  simp [Bracket.bracket, ad_apply, mulVec, dotProduct, Finset.sum_mul]
theorem map_lie_of_single {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤] {f : (Fin n → R) →ₗ[R] 𝔤}
    (relation : ∀ i j, ⁅f (Pi.single i 1), f (Pi.single j 1)⁆ = ∑ k, L.c i k j • f (Pi.single k 1))
    (x y : Fin n → R) : f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  have expand (z) : f z = ∑ i, z i • f (Pi.single i 1) := by
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
  rw [expand, expand x, expand y]
  simp only [lie_apply, sum_lie, lie_sum, smul_lie, lie_smul, relation,
    Finset.sum_smul, Finset.smul_sum,
    ← Int.cast_smul_eq_zsmul R, smul_smul, ← mul_assoc, mul_comm _ (y _)]
  exact Finset.sum_comm_cycle.symm
local instance (priority := 100) srcUp03861 : sourceTypeUp0386 (@LieRing.ofAssociativeRing) := @LieRing.ofAssociativeRing
local instance (priority := 100) srcUp03862 : sourceTypeUp0386 (@LieAlgebra.ofAssociativeAlgebra) := @LieAlgebra.ofAssociativeAlgebra
theorem ad_lie : L.ad R ⁅x, x'⁆ = L.ad R x * L.ad R x' - L.ad R x' * L.ad R x := by
  refine L.map_lie_of_single (f := L.ad R) (fun i j ↦ ?_) x x'
  simpa only [ad_single, map_sub, map_mul, map_sum, map_zsmul] using!
    congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
instance (priority := high) instLieRingForallFin [L : LieLattice n] : LieRing (Fin n → R) :=
  { add_lie x y z := by simp only [Bracket.bracket, map_add, add_mulVec]
    lie_add x := mulVec_add _
    lie_self x := funext fun k ↦ by
      rw [lie_apply, ← Fintype.sum_prod_type']
      refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p ne eq ↦ ne ?_) (by simp) (by simp)
      · simp [L.alt p.1 p.2 k, mul_comm, mul_left_comm]
      · simp [show p.2 = p.1 from congrArg Prod.fst eq, self_eq_neg.1 (L.alt p.1 p.1 k)]
    leibniz_lie x y z := by
      change L.ad R x *ᵥ L.ad R y *ᵥ z = L.ad R ⁅x, y⁆ *ᵥ z + L.ad R y *ᵥ L.ad R x *ᵥ z
      simp [ad_lie, sub_mulVec]
  }
instance (priority := high) instLieAlgebraForallFin [L : LieLattice n] :
    LieAlgebra R (Fin n → R) where
  lie_smul c _ := mulVec_smul _ c
@[simp] theorem ad_mulVec : L.ad R x *ᵥ x' = ⁅x, x'⁆ := rfl
end Bracket
def tangent (y : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (L.ad ℝ y).mulVecLin
protected abbrev proj {K : Type} [Field K] (U : Submodule K (Fin n → K)) :
    Matrix (Fin n) (Fin n) K :=
  (L.killing K).orthogonalProj U
protected abbrev den (U : Submodule ℚ (Fin n → ℚ)) : ℕ := (L.proj U).den
end LieLattice
export LieLattice (ad_mulVec)
namespace HermitianDatum
instance instLieLattice {n : ℕ} [D : HermitianDatum n] : LieLattice n :=
  D.toLieLattice
variable {n : ℕ} (D : HermitianDatum n)
instance instSMulSubtypeGeneralLinearGroupFinIntMemSubgroupAutSetForallReal :
    SMul D.aut (Set (Fin n → ℝ)) := Set.smulSet
instance instMulActionSubtypeGeneralLinearGroupFinIntMemSubgroupAutSetForallReal :
    MulAction D.aut (Set (Fin n → ℝ)) := Set.mulActionSet
theorem aut_smul_def {D : HermitianDatum n} {γ : D.aut} {y : Fin n → ℝ} :
    γ • y = γ.1.1.map (↑) *ᵥ y := rfl
abbrev congruenceSubgroup (M : ℕ) : Subgroup D.aut :=
  ((Units.coeHom _).comp D.aut.subtype).congruenceSubgroup M
structure IsNormalisedSubalgebra (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) : Prop where
  mem : y ∈ D.domain
  isSubalgebra : U.IsSubalgebra
  ad_mem : ∀ x ∈ U.realSpan, ⁅y, x⁆ ∈ U.realSpan
def slice (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ D.domain | x - y ∈ U.realSpan}
def mumfordTateAlgebra (y : Fin n → ℝ) : Submodule ℚ (Fin n → ℚ) :=
  sInf {U | U.IsSubalgebra ∧ y ∈ U.realSpan}
end HermitianDatum
end
end

-- Lib.Hermitian.Bracket
section
open Matrix Submodule
theorem Matrix.ext_dotProduct_mulVec {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    {A B : Matrix ι κ R} (eq : ∀ x z, x ⬝ᵥ A *ᵥ z = x ⬝ᵥ B *ᵥ z) : A = B :=
  ext_iff_mulVec.2 fun z => dotProduct_eq _ _ fun x => by simp only [dotProduct_comm _ x, eq]
section
namespace LieLattice
end LieLattice
open LieLattice
variable {n : ℕ} (L : LieLattice n) {R S : Type} [CommRing R] [CommRing S]
section Ring
variable (x x' z : Fin n → R)
variable {L x x'} in
theorem LieLattice.commute_ad_of_lie_eq_zero (zero : ⁅x, x'⁆ = 0) : Commute (L.ad R x) (L.ad R x') := by
  rw [commute_iff_eq, ← sub_eq_zero, ← L.ad_lie, zero, map_zero]
variable {L} in
theorem LieLattice.lie_lie_eq_add_smul {h v w : Fin n → R} {a b : R} (hv : ⁅h, v⁆ = a • v)
    (hw : ⁅h, w⁆ = b • w) : ⁅h, ⁅v, w⁆⁆ = (a + b) • ⁅v, w⁆ := by
  rw [leibniz_lie, hv, hw, smul_lie, lie_smul, add_smul]
variable {L} in
theorem LieLattice.eigenProj_mulVec_lie {K : Type} [Field K] {h v : Fin n → K} {S a}
    (split : (L.ad K h).IsDiagonalizable S) (hv : ⁅h, v⁆ = a • v) (w : K) (y : Fin n → K) :
    (L.ad K h).eigenProj w *ᵥ ⁅v, y⁆ = ⁅v, (L.ad K h).eigenProj (w - a) *ᵥ y⁆ := by
  simpa only [add_sub_cancel, ad_mulVec] using split.eigenProj_mulVec_mulVec (M := L.ad K v)
    (add_right_injective a) (fun _ _ ↦ lie_lie_eq_add_smul hv) (w - a) y
theorem LieLattice.comp_lie (f : R →+* S) : f ∘ ⁅x, x'⁆ = ⁅f ∘ x, f ∘ x'⁆ := by
  rw [← ad_mulVec, f.comp_mulVec, map_ad, ad_mulVec]
variable {L} in
theorem LieLattice.comp_lie_comp_eq_zero_iff {f : R →+* S} (hf : Function.Injective f)
    {x z : Fin n → R} : ⁅f ∘ x, f ∘ z⁆ = 0 ↔ ⁅x, z⁆ = 0 := by
  simp [← comp_lie, funext_iff, map_eq_zero_iff f hf]
theorem LieLattice.map_intCast_ad (R : Type) [CommRing R] (a : Fin n → ℤ) :
    (L.ad ℤ a).map (↑) = L.ad R ((↑) ∘ a) :=
  L.map_ad a (Int.castRingHom R)
theorem LieLattice.map_killing (f : R →+* S) : (L.killing R).map f = L.killing S := by
  ext i j
  simp [killing]
theorem LieLattice.det_killing_eq_intCast (R : Type) [CommRing R] :
    (L.killing R).det = ((L.killing ℤ).det : R) := by
  rw [← L.map_killing (Int.castRingHom R)]
  exact (Int.cast_det _).symm
theorem LieLattice.map_dotProduct_killing_mulVec (f : R →+* S) :
    f (x ⬝ᵥ L.killing R *ᵥ x') = (f ∘ x) ⬝ᵥ L.killing S *ᵥ (f ∘ x') := by
  simp [dotProduct, mulVec, killing]
section TraceForm
variable {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : (Fin n → R) →ₗ[R] Matrix κ κ R)
noncomputable def LieLattice.traceForm : Matrix (Fin n) (Fin n) R :=
  LinearMap.toMatrix₂' R (((LinearMap.mul R _).compr₂ (traceLinearMap κ R R)).compl₁₂ ρ ρ)
theorem LieLattice.isSymm_traceForm : (traceForm ρ).IsSymm := .ext fun _ _ => trace_mul_comm ..
theorem LieLattice.dotProduct_traceForm_mulVec : x ⬝ᵥ traceForm ρ *ᵥ z = (ρ x * ρ z).trace := by
  simp [traceForm, ← toLinearMap₂'_apply']
variable {L ρ} in
theorem LieLattice.transpose_ad_mul_traceForm (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x) (x) :
    (L.ad R x)ᵀ * traceForm ρ = -(traceForm ρ * L.ad R x) := by
  refine ext_dotProduct_mulVec fun a b ↦ ?_
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, ← mulVec_mulVec]
  simp [dotProduct_traceForm_mulVec, lie, mul_sub, sub_mul, mul_assoc, trace_mul_comm (ρ x),
    -mulVec_mulVec]
end TraceForm
theorem LieLattice.killing_eq_traceForm : L.killing R = traceForm (L.ad R) := by
  ext i j
  simp [killing, traceForm, ad_single, trace, Matrix.mul_apply]
theorem LieLattice.dotProduct_killing_mulVec_eq_trace :
    x ⬝ᵥ L.killing R *ᵥ x' = (L.ad R x * L.ad R x').trace := by
  simp [killing_eq_traceForm, dotProduct_traceForm_mulVec]
theorem LieLattice.isSymm_killing : (L.killing R).IsSymm := by
  simpa only [killing_eq_traceForm] using isSymm_traceForm (L.ad R)
theorem LieLattice.killing_comm : x ⬝ᵥ L.killing R *ᵥ x' = x' ⬝ᵥ L.killing R *ᵥ x :=
  L.isSymm_killing.dotProduct_mulVec_comm
theorem LieLattice.transpose_ad_mul_killing : (L.ad R x)ᵀ * L.killing R = -(L.killing R * L.ad R x) := by
  simpa only [killing_eq_traceForm] using transpose_ad_mul_traceForm L.ad_lie x
variable {L} in
theorem LieLattice.trace_ad_lie_mul (x y : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    (L.ad R ⁅x, y⁆ * M).trace = (L.ad R y * (M * L.ad R x - L.ad R x * M)).trace := by
  simp only [ad_lie, mul_sub, sub_mul, trace_sub, ← mul_assoc]
  rw [trace_mul_cycle (L.ad R y) M]
theorem LieLattice.lie_dotProduct_killing :
    ⁅x, x'⁆ ⬝ᵥ L.killing R *ᵥ z = -(x' ⬝ᵥ L.killing R *ᵥ ⁅x, z⁆) := by
  simp only [dotProduct_killing_mulVec_eq_trace]
  rw [trace_ad_lie_mul, ad_lie, ← trace_neg, ← mul_neg, neg_sub]
theorem LieLattice.killing_assoc :
    ⁅x, x'⁆ ⬝ᵥ L.killing R *ᵥ z = x ⬝ᵥ L.killing R *ᵥ ⁅x', z⁆ := by
  rw [← lie_skew x x', neg_dotProduct, lie_dotProduct_killing, neg_neg]
variable {L} in
theorem LieLattice.killing_eq_zero_of_eigen [NoZeroDivisors R] {h v w : Fin n → R} {a b : R}
    (hv : ⁅h, v⁆ = a • v) (hw : ⁅h, w⁆ = b • w) (ne : a + b ≠ 0) :
    v ⬝ᵥ L.killing R *ᵥ w = 0 := by
  simpa [hv, hw, mulVec_smul, eq_neg_iff_add_eq_zero, ← add_mul, ne, -mulVec_mulVec] using
    L.lie_dotProduct_killing h v w
variable {L} {m : ℕ} {L' : LieLattice m} {φ : Matrix (Fin m) (Fin n) R}
theorem LieLattice.isHom_iff_mulVec : L.IsHom L' φ ↔ ∀ x z, φ *ᵥ ⁅x, z⁆ = ⁅φ *ᵥ x, φ *ᵥ z⁆ := by
  simp only [IsHom, ext_iff_mulVec, mulVec_mulVec, ← ad_mulVec]
theorem LieLattice.IsHom.mulVec_lie (hφ : L.IsHom L' φ) (x z : Fin n → R) :
    φ *ᵥ ⁅x, z⁆ = ⁅φ *ᵥ x, φ *ᵥ z⁆ :=
  isHom_iff_mulVec.1 hφ x z
theorem LieLattice.ad_mulVec_eq_sum_smul_ad_col (φ : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    L'.ad R (φ *ᵥ x) = ∑ i, x i • L'.ad R (φ.col i) := by
  simp only [mulVec_eq_sum, op_smul_eq_smul, map_sum, map_smul, col_def]
theorem LieLattice.isHom_iff_forall_col :
    L.IsHom L' φ ↔ ∀ i, φ * (L.c i).map (Int.cast : ℤ → R) = L'.ad R (φ.col i) * φ := by
  refine ⟨fun hφ i => by simpa [ad_single] using hφ (Pi.single i 1), fun basis x => ?_⟩
  rw [ad_mulVec_eq_sum_smul_ad_col, ad_eq_sum]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, basis]
theorem LieLattice.IsHom.map (hφ : L.IsHom L' φ) (f : R →+* S) : L.IsHom L' (φ.map f) := by
  refine isHom_iff_forall_col.mpr fun i => ?_
  simpa only [Matrix.map_mul, map_ad, Matrix.map_map, Function.comp_def, map_intCast] using!
    (have eqStep1 := isHom_iff_forall_col.mp hφ i; congr(($eqStep1).map f))
theorem LieLattice.IsHom.of_map {f : R →+* S} (hφ : L.IsHom L' (φ.map f)) (injective : Function.Injective f) :
    L.IsHom L' φ := fun x ↦ map_injective injective <| by
  simpa only [Matrix.map_mul, map_ad, f.comp_mulVec] using hφ (f ∘ x)
theorem LieLattice.isHom_map_iff (f : R →+* S) (injective : Function.Injective f) :
    L.IsHom L' (φ.map f) ↔ L.IsHom L' φ :=
  ⟨(·.of_map injective), (·.map f)⟩
section
variable {L' : LieLattice n} {g g' : Matrix (Fin n) (Fin n) R}
theorem LieLattice.IsHom.ad_mulVec_eq_conj (hg : L.IsHom L' g) (inv : g * g' = 1) :
    L'.ad R (g *ᵥ x) = g * L.ad R x * g' := by
  rw [hg x, mul_assoc, inv, mul_one]
theorem LieLattice.IsHom.mulVec_dotProduct_killing (hg : L.IsHom L' g) (unit : IsUnit g) :
    (g *ᵥ x) ⬝ᵥ L'.killing R *ᵥ g *ᵥ z = x ⬝ᵥ L.killing R *ᵥ z := by
  simp only [dotProduct_killing_mulVec_eq_trace]
  exact (SemiconjBy.mul_right (hg x) (hg z)).trace_eq unit
theorem LieLattice.IsHom.transpose_mul_killing_mul (hg : L.IsHom L' g) (unit : IsUnit g) :
    gᵀ * L'.killing R * g = L.killing R := by
  refine ext_dotProduct_mulVec fun x z ↦ ?_
  rw [dotProduct_transpose_mul_mul_mulVec, hg.mulVec_dotProduct_killing x z unit]
end
variable (L) in
abbrev LieLattice.killingPerp (V : Submodule R (Fin n → R)) : Submodule R (Fin n → R) := (L.killing R).perp V
theorem LieLattice.mem_killingPerp {V : Submodule R (Fin n → R)} {a : Fin n → R} :
    a ∈ L.killingPerp V ↔ ∀ x ∈ V, x ⬝ᵥ L.killing R *ᵥ a = 0 :=
  mem_perp
theorem LieLattice.killingPerp_antitone : Antitone (L.killingPerp (R := R)) :=
  fun _ _ ↦ LinearMap.BilinForm.orthogonal_le
theorem LieLattice.lie_mem_killingPerp {V W : Submodule R (Fin n → R)} {a x : Fin n → R}
    (maps : ∀ v ∈ V, ⁅a, v⁆ ∈ W) (hx : x ∈ L.killingPerp W) :
    ⁅a, x⁆ ∈ L.killingPerp V :=
  mulVec_mem_perp_of_skew (L.transpose_ad_mul_killing a) maps hx
theorem LieLattice.eq_of_forall_killing_eq {x y : Fin n → R} (perfect : IsUnit (L.killing R))
    (eq : ∀ w, w ⬝ᵥ L.killing R *ᵥ x = w ⬝ᵥ L.killing R *ᵥ y) : x = y :=
  mulVec_injective_of_isUnit perfect <|
    dotProduct_eq _ _ fun w => by simpa only [dotProduct_comm w] using eq w
theorem LieLattice.ad_injective (regular : Function.Injective (L.killing R).mulVec) :
    Function.Injective (L.ad R) := fun x y eq => regular <| dotProduct_eq _ _ fun w => by
  simp only [dotProduct_comm _ w, dotProduct_killing_mulVec_eq_trace, eq]
variable (L) in
def LieLattice.IsKilling : Prop := (L.killing ℤ).det ≠ 0
theorem LieLattice.IsKilling.det_ne_zero (hL : L.IsKilling) : (L.killing ℤ).det ≠ 0 := hL
theorem LieLattice.isKilling_iff_det_ne_zero (R : Type) [CommRing R] [CharZero R] :
    L.IsKilling ↔ (L.killing R).det ≠ 0 := by
  rw [det_killing_eq_intCast, Int.cast_ne_zero, IsKilling]
theorem LieLattice.IsKilling.isUnit_killing (hL : L.IsKilling) (R : Type) [CommRing R] [Algebra ℚ R] :
    IsUnit (L.killing R) := by
  rw [isUnit_iff_isUnit_det, det_killing_eq_intCast, ← map_intCast (algebraMap ℚ R)]
  exact (Int.cast_ne_zero.2 hL).isUnit.map _
theorem LieLattice.IsKilling.ad_injective (hL : L.IsKilling) (K : Type) [CommRing K]
    [IsDomain K] [CharZero K] : Function.Injective (L.ad K) :=
  L.ad_injective (mulVec_injective_of_det_ne_zero ((isKilling_iff_det_ne_zero K).1 hL))
end Ring
theorem LieLattice.IsHom.bracket_map {L : LieLattice n} {m : ℕ} {L' : LieLattice m}
    {α : Matrix (Fin m) (Fin n) R} (hα : L.IsHom L' α) (U V : Submodule R (Fin n → R)) :
    ⁅U.map α.mulVecLin, V.map α.mulVecLin⁆ = ⁅U, V⁆.map α.mulVecLin :=
  (Submodule.map_bracket fun a _ b _ ↦ hα.mulVec_lie a b).symm
section Extension
variable {L} {F K : Type} [Field F] [CommRing K] [Algebra F K] {U V W : Submodule F (Fin n → F)}
  {x z : Fin n → K}
theorem LieLattice.transporter_piBaseChange :
    (U.piBaseChange K).transporter (W.piBaseChange K) = (U.transporter W).piBaseChange K :=
  have eq : U.transporter W = ⨅ a ∈ U, W.comap (L.ad F a).mulVecLin := by
    simp [Submodule.ext_iff, mem_transporter]
  .symm <| Submodule.ext fun z ↦ calc
    _ ↔ ∀ a ∈ U, ⁅algebraMap F K ∘ a, z⁆ ∈ W.piBaseChange K := by
        simp [eq, Submodule.piBaseChange_iInf, Submodule.mem_piBaseChange_comap_iff, L.map_ad]
    _ ↔ U.piBaseChange K ≤ (W.piBaseChange K).comap (L.ad K z).mulVecLin := by
        simp [Submodule.piBaseChange_le, ← lie_skew z, -lie_skew]
theorem LieLattice.lie_mem_of_mem_piBaseChange (le : ∀ a ∈ U, ∀ b ∈ V, ⁅a, b⁆ ∈ W)
    (hx : x ∈ U.piBaseChange K) (hz : z ∈ V.piBaseChange K) : ⁅x, z⁆ ∈ W.piBaseChange K :=
  transporter_piBaseChange.ge (Submodule.piBaseChange_mono le hx) z hz
variable (L K U V) in
theorem LieLattice.bracket_piBaseChange :
    ⁅U.piBaseChange K, V.piBaseChange K⁆ = ⁅U, V⁆.piBaseChange K := by
  rw [U.lie_eq_span, Submodule.piBaseChange_span,
    Set.image_image2_distrib (L.comp_lie · · (algebraMap F K))]
  exact Submodule.map₂_span_span ..
variable (K) in
theorem Submodule.IsSubalgebra.piBaseChange (hU : U.IsSubalgebra) :
    (U.piBaseChange K).IsSubalgebra :=
  fun _ hx _ hz => lie_mem_of_mem_piBaseChange hU hx hz
theorem Submodule.IsIdeal.piBaseChange (hU : U.IsIdeal) : (U.piBaseChange K).IsIdeal :=
  ⟨le_top, fun _ _ _ ↦ lie_mem_of_mem_piBaseChange hU.normalizes (by simp)⟩
variable (L K U) in
theorem LieLattice.centralizer_piBaseChange :
    (U.piBaseChange K).centralizer = U.centralizer.piBaseChange K := by
  rw [← transporter_piBaseChange, Submodule.piBaseChange_bot]
variable (L K U) in
theorem LieLattice.killingPerp_piBaseChange :
    L.killingPerp (U.piBaseChange K) = (L.killingPerp U).piBaseChange K := by
  rw [← perp_piBaseChange, map_killing]
theorem LieLattice.lie_eq_zero_of_le_centralizer (le : V ≤ U.centralizer)
    (hx : x ∈ U.piBaseChange K) (hz : z ∈ V.piBaseChange K) : ⁅x, z⁆ = 0 :=
  mem_centralizer_iff.1 ((L.centralizer_piBaseChange K U).ge (Submodule.piBaseChange_mono le hz))
    x hx
theorem LieLattice.trace_ad_mul_eq_zero_of_commute {U V : Submodule K (Fin n → K)}
    {M : Matrix (Fin n) (Fin n) K} (mem : x ∈ ⁅U, V⁆)
    (commute : ∀ a ∈ U, Commute (L.ad K a) M) : (L.ad K x * M).trace = 0 := by
  let τ := traceLinearMap _ K K ∘ₗ .mulRight K M ∘ₗ L.ad K
  exact (lie_le_iff (W := τ.ker)).2
    (fun a ha b _ ↦ by simp [τ, trace_ad_lie_mul, (commute a ha).eq]) mem
end Extension
section Complement
variable {L} {K : Type} [Field K] {V : Submodule K (Fin n → K)}
theorem LieLattice.killingPerp_killingPerp (perfect : IsUnit (L.killing K)) (V : Submodule K (Fin n → K)) :
    L.killingPerp (L.killingPerp V) = V :=
  perp_perp perfect L.isSymm_killing V
variable (hV : (L.killing K).NondegenerateOn V) (E : Type) [Field E] [Algebra K E]
variable (V) in
theorem LieLattice.map_proj : (L.proj V).map (algebraMap K E) = L.proj (V.piBaseChange E) := by
  rw [map_orthogonalProj, map_killing]
include hV
theorem LieLattice.nondegenerateOn_piBaseChange : (L.killing E).NondegenerateOn (V.piBaseChange E) :=
  L.map_killing (algebraMap K E) ▸ hV.piBaseChange E
variable {z : Fin n → K} (normalizes : ∀ x ∈ V, ⁅z, x⁆ ∈ V)
include normalizes
omit hV in
theorem LieLattice.commute_ad_proj : Commute (L.ad K z) (L.proj V) :=
  commute_orthogonalProj_of_skew (L.transpose_ad_mul_killing z) normalizes
omit hV in
theorem LieLattice.orthogonalProj_ad_comm (x : Fin n → K) : L.proj V *ᵥ ⁅z, x⁆ = ⁅z, L.proj V *ᵥ x⁆ := by
  simpa [← mulVec_mulVec] using (have eqStep1 := (commute_ad_proj normalizes).symm.eq; congr(($eqStep1) *ᵥ x))
theorem LieLattice.sub_proj_mem_centralizer (subalgebra : V.IsSubalgebra) :
    z - L.proj V *ᵥ z ∈ V.centralizer :=
  mem_centralizer_iff.2 fun x hx ↦ by
    rw [lie_sub, ← orthogonalProj_ad_comm (subalgebra x hx),
      hV.orthogonalProj_eq_self_iff.2 (lie_mem_comm.1 (normalizes x hx)), sub_self]
omit normalizes in
theorem LieLattice.normalizer_eq_sup_centralizer (subalgebra : V.IsSubalgebra) :
    V.normalizer = V ⊔ V.centralizer :=
  le_antisymm (fun z normalizes ↦ Submodule.mem_sup.2 ⟨_, orthogonalProj_mem z, _,
      sub_proj_mem_centralizer hV normalizes subalgebra, add_sub_cancel ..⟩)
    (sup_le subalgebra centralizer_le_normalizer)
end Complement
theorem LieLattice.mem_realSpan_centralizer_span_singleton_iff {L : LieLattice n} {c : Fin n → ℚ}
    {z : Fin n → ℝ} : z ∈ (ℚ ∙ c).centralizer.realSpan ↔ ⁅z, (Rat.cast : ℚ → ℝ) ∘ c⁆ = 0 := by
  rw [Submodule.realSpan, ← centralizer_piBaseChange, Submodule.piBaseChange_span,
    Set.image_singleton]
  exact mem_centralizer_span_singleton_iff
end
end

-- Lib.Hermitian.Automorphism.Inner
section
open Matrix
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n)
def innerAut (𝕜 : Type) [RCLike 𝕜] (Z : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  NormedSpace.exp (L.ad 𝕜 Z)
structure IsAutomorphism {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop where
  isUnit : IsUnit g
  isHom : L.IsHom L g
theorem isAutomorphism_one {R : Type} [CommRing R] :
    L.IsAutomorphism (1 : Matrix (Fin n) (Fin n) R) where
  isUnit := isUnit_one
  isHom v := by simp
namespace IsAutomorphism
variable {L} {R S : Type} [CommRing R] [CommRing S] {g g' : Matrix (Fin n) (Fin n) R}
  (hg : L.IsAutomorphism g)
include hg
theorem mul_inv_cancel : g * g⁻¹ = 1 := mul_nonsing_inv g (g.isUnit_iff_isUnit_det.1 hg.isUnit)
theorem inv_mul_cancel : g⁻¹ * g = 1 := nonsing_inv_mul g (g.isUnit_iff_isUnit_det.1 hg.isUnit)
theorem mul (hg' : L.IsAutomorphism g') : L.IsAutomorphism (g * g') :=
  ⟨hg.isUnit.mul hg'.isUnit, hg.isHom.mul hg'.isHom⟩
theorem map (f : R →+* S) : L.IsAutomorphism (g.map f) :=
  ⟨hg.isUnit.map f.mapMatrix, hg.isHom.map f⟩
end IsAutomorphism
variable {L} {𝕜 : Type} [RCLike 𝕜] {Z Z' v : Fin n → 𝕜}
theorem innerAut_zero : L.innerAut 𝕜 0 = 1 := by
  simp [innerAut]
theorem innerAut_add_of_commute (h : ⁅Z, Z'⁆ = 0) :
    L.innerAut 𝕜 (Z + Z') = L.innerAut 𝕜 Z * L.innerAut 𝕜 Z' := by
  rw [innerAut, map_add]
  exact Matrix.exp_add_of_commute _ _ (L.commute_ad_of_lie_eq_zero h)
theorem innerAut_mul_neg (Z : Fin n → 𝕜) : L.innerAut 𝕜 Z * L.innerAut 𝕜 (-Z) = 1 := by
  rw [← innerAut_add_of_commute (by simp [lie_self]), add_neg_cancel, innerAut_zero]
theorem innerAut_neg_mul (Z : Fin n → 𝕜) : L.innerAut 𝕜 (-Z) * L.innerAut 𝕜 Z = 1 :=
  mul_eq_one_comm.1 (innerAut_mul_neg Z)
theorem isAutomorphism_innerAut (Z : Fin n → 𝕜) : L.IsAutomorphism (L.innerAut 𝕜 Z) where
  isUnit := Matrix.isUnit_exp _
  isHom := exp_mul_map_eq_map_exp_mulVec_mul (L.ad 𝕜) (L.ad_lie Z)
theorem IsHom.mul_innerAut {n' : ℕ} {L' : LieLattice n'} {α : Matrix (Fin n') (Fin n) 𝕜}
    (hα : L.IsHom L' α) (Z : Fin n → 𝕜) : α * L.innerAut 𝕜 Z = L'.innerAut 𝕜 (α *ᵥ Z) * α :=
  mul_exp_eq_exp_mul (hα Z)
theorem IsHom.mulVec_innerAut_mulVec {n' : ℕ} {L' : LieLattice n'} {α : Matrix (Fin n') (Fin n) 𝕜}
    (hα : L.IsHom L' α) (Z y : Fin n → 𝕜) :
    α *ᵥ L.innerAut 𝕜 Z *ᵥ y = L'.innerAut 𝕜 (α *ᵥ Z) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, hα.mul_innerAut]
open scoped Matrix.Norms.Operator in
theorem map_innerAut (Z : Fin n → ℝ) :
    (L.innerAut ℝ Z).map Complex.ofReal = L.innerAut ℂ (Complex.ofReal ∘ Z) :=
  (NormedSpace.map_exp Complex.ofRealHom.mapMatrix
    (continuous_id.matrix_map Complex.continuous_ofReal) (L.ad ℝ Z)).trans
    (congrArg _ (L.map_ad ..))
section Analytic
open scoped Matrix.Norms.Operator
theorem analyticAt_ad (Z : Fin n → 𝕜) : AnalyticAt 𝕜 (L.ad 𝕜) Z :=
  (L.ad 𝕜).toContinuousLinearMap.analyticAt Z
theorem analyticAt_innerAut (Z : Fin n → 𝕜) : AnalyticAt 𝕜 (L.innerAut 𝕜) Z :=
  (NormedSpace.exp_analytic _).comp (analyticAt_ad Z)
theorem continuous_innerAut : Continuous (L.innerAut 𝕜) :=
  continuous_iff_continuousAt.2 fun Z => (analyticAt_innerAut Z).continuousAt
end Analytic
theorem innerAut_mulVec_of_lie_lie_eq_zero (square : ⁅Z, ⁅Z, v⁆⁆ = 0) :
    L.innerAut 𝕜 Z *ᵥ v = v + ⁅Z, v⁆ := by
  have tail : L.ad 𝕜 Z ^ 2 *ᵥ v ∈ (⊥ : Submodule 𝕜 _) := by simpa [sq, ← mulVec_mulVec] using square
  simpa [Finset.sum_range_succ, sub_eq_zero] using!
    exp_mulVec_sub_sum_mem (isUnit_exp (L.ad 𝕜 Z)) (by simp) tail
theorem innerAut_mulVec_of_commute (commute : ⁅Z, v⁆ = 0) : L.innerAut 𝕜 Z *ᵥ v = v := by
  simp [innerAut_mulVec_of_lie_lie_eq_zero, commute]
theorem innerAut_mulVec_of_lie_eq_smul {Z v : Fin n → ℝ} {a : ℝ} (eigen : ⁅Z, v⁆ = a • v) :
    L.innerAut ℝ Z *ᵥ v = a.exp • v :=
  Real.exp_eq_exp_ℝ ▸ exp_mulVec_eq_smul eigen
theorem innerAut_eq_of_ad_cube_eq_zero (h : L.ad 𝕜 Z ^ 3 = 0) :
    L.innerAut 𝕜 Z = 1 + L.ad 𝕜 Z + (2⁻¹ : 𝕜) • L.ad 𝕜 Z ^ 2 := by
  simp [innerAut, NormedSpace.exp_eq_sum_of_pow_eq_zero 𝕜 h, Finset.sum_range_succ]
theorem innerAut_mulVec_sub_mem {U : Submodule 𝕜 (Fin n → 𝕜)} (hU : ∀ w ∈ U, ⁅Z, w⁆ ∈ U)
    (hv : ⁅Z, v⁆ ∈ U) : L.innerAut 𝕜 Z *ᵥ v - v ∈ U :=
  exp_mulVec_sub_self_mem_of_mulVec_mem (isUnit_exp (L.ad 𝕜 Z)) hU hv
end LieLattice
end
end

-- Lib.Hermitian.PeriodPoint
section
open Matrix
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {x y : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
theorem cartanInvolution_mulVec_eq (y v : Fin n → ℝ) :
    L.cartanInvolution y *ᵥ v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆ := by
  simp only [cartanInvolution, sq, add_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec, ← ad_mulVec]
theorem cartanInvolution_mulVec_of_lie_eq_zero (compact : ⁅y, x⁆ = 0) :
    L.cartanInvolution y *ᵥ x = x := by
  simp [cartanInvolution_mulVec_eq, compact]
theorem cartanInvolution_mulVec_self (y : Fin n → ℝ) : L.cartanInvolution y *ᵥ y = y :=
  cartanInvolution_mulVec_of_lie_eq_zero (lie_self y)
theorem transpose_cartanInvolution_mul (skew : (L.ad ℝ y)ᵀ * β = -(β * L.ad ℝ y)) :
    (L.cartanInvolution y)ᵀ * β = β * L.cartanInvolution y := by
  simp only [cartanInvolution, two_smul, transpose_add, transpose_one, transpose_pow]
  linear_combination (norm := noncomm_ring) 2 * (L.ad ℝ y)ᵀ * skew - 2 * skew * L.ad ℝ y
theorem isSymm_mul_cartanInvolution (symm : β.IsSymm)
    (skew : (L.ad ℝ y)ᵀ * β = -(β * L.ad ℝ y)) : (β * L.cartanInvolution y).IsSymm := by
  rw [IsSymm, transpose_mul, symm.eq, transpose_cartanInvolution_mul skew]
theorem cartanInvolution_mul_self_of_cube (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y) :
    L.cartanInvolution y * L.cartanInvolution y = 1 := by
  rw [cartanInvolution, two_smul]
  linear_combination (norm := noncomm_ring) 4 * L.ad ℝ y * cube
open Real NormedSpace in
open scoped Norms.Operator in
theorem innerAut_pi_smul (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y) :
    L.innerAut ℝ (π • y) = L.cartanInvolution y := by
  let A := L.ad ℝ y
  let R (t : ℝ) := 1 + sin t • A + (1 - cos t) • A ^ 2
  have velocity (t) : HasDerivAt R (A * R t) t :=
    ((((hasDerivAt_sin t).smul_const A).const_add 1).fun_add
      (((hasDerivAt_cos t).const_sub 1).smul_const _)).congr_deriv <| by
      simp only [R, A, mul_add, mul_one, mul_smul_comm, ← pow_succ', ← sq, cube]
      module
  have constant (t) : HasDerivAt (fun t ↦ exp ((π - t) • A) * R t) 0 t :=
    (((hasDerivAt_exp_smul_const A (π - t)).comp_const_sub π t).fun_mul (velocity t)).congr_deriv
      (by noncomm_ring)
  simpa [R, A, innerAut, cartanInvolution, one_add_one_eq_two] using
    is_const_of_deriv_eq_zero (fun t ↦ (constant t).differentiableAt)
      (fun t ↦ (constant t).deriv) 0 π
theorem isAutomorphism_cartanInvolution (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y) :
    L.IsAutomorphism (L.cartanInvolution y) :=
  innerAut_pi_smul cube ▸ isAutomorphism_innerAut _
theorem cartanInvolution_mul_self (hy : y ∈ L.periodPoints) :
    L.cartanInvolution y * L.cartanInvolution y = 1 :=
  cartanInvolution_mul_self_of_cube hy.1
theorem cartanInvolution_mulVec_mulVec (hy : y ∈ L.periodPoints) (v : Fin n → ℝ) :
    L.cartanInvolution y *ᵥ L.cartanInvolution y *ᵥ v = v := by
  rw [mulVec_mulVec, cartanInvolution_mul_self hy, one_mulVec]
theorem cartanInvolution_mulVec_lie (hy : y ∈ L.periodPoints) (v w : Fin n → ℝ) :
    L.cartanInvolution y *ᵥ ⁅v, w⁆ =
      ⁅L.cartanInvolution y *ᵥ v, L.cartanInvolution y *ᵥ w⁆ :=
  (isAutomorphism_cartanInvolution hy.1).isHom.mulVec_lie v w
theorem lie_mem_tangent : ⁅y, x⁆ ∈ L.tangent y := ⟨x, rfl⟩
theorem mem_tangent_iff_ad_ad_eq_neg (hy : y ∈ L.periodPoints) :
    x ∈ L.tangent y ↔ ⁅y, ⁅y, x⁆⁆ = -x := by
  refine ⟨?_, fun hx => ⟨-⁅y, x⁆, by rw [mulVecLin_apply, mulVec_neg, ad_mulVec, hx, neg_neg]⟩⟩
  rintro ⟨z, rfl⟩
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, ad_mulVec, mulVecLin_apply]
    using congrArg (· *ᵥ z) hy.1
theorem cartanInvolution_mulVec_of_mem_tangent (hy : y ∈ L.periodPoints) (hx : x ∈ L.tangent y) :
    L.cartanInvolution y *ᵥ x = -x := by
  rw [cartanInvolution_mulVec_eq, (mem_tangent_iff_ad_ad_eq_neg hy).1 hx]
  module
theorem mul_cartanInvolution {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : g * L.ad ℝ y = L'.ad ℝ x * g) : g * L.cartanInvolution y = L'.cartanInvolution x * g :=
  (SemiconjBy.one_right g).add_right ((SemiconjBy.pow_right hg 2).smul_right (2 : ℝ))
variable (L) in
theorem hodgeForm_eq_transpose_mul (y : Fin n → ℝ) :
    L.hodgeForm y = -((L.cartanInvolution y)ᵀ * L.killing ℝ) := by
  rw [hodgeForm, transpose_cartanInvolution_mul (L.transpose_ad_mul_killing y)]
variable (L) in
theorem isSymm_hodgeForm (y : Fin n → ℝ) : (L.hodgeForm y).IsSymm :=
  (isSymm_mul_cartanInvolution L.isSymm_killing (L.transpose_ad_mul_killing y)).neg
theorem dotProduct_hodgeForm_mulVec (x z : Fin n → ℝ) : x ⬝ᵥ L.hodgeForm y *ᵥ z =
    -(x ⬝ᵥ L.killing ℝ *ᵥ (z + (2 : ℝ) • ⁅y, ⁅y, z⁆⁆)) := by
  rw [hodgeForm, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, cartanInvolution_mulVec_eq]
variable (L) in
noncomputable def hodgeNormSq (y x : Fin n → ℝ) : ℝ := x ⬝ᵥ L.hodgeForm y *ᵥ x
theorem hodgeNormSq_eq_neg_killing_cartanInvolution (y v : Fin n → ℝ) :
    L.hodgeNormSq y v = -(v ⬝ᵥ L.killing ℝ *ᵥ L.cartanInvolution y *ᵥ v) := by
  rw [hodgeNormSq, hodgeForm, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem transpose_ad_mul_of_skew (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y)
    (skew : (L.ad ℝ x)ᵀ * β = -(β * L.ad ℝ x)) :
    (L.ad ℝ x)ᵀ * -(β * L.cartanInvolution y) =
      -(β * L.cartanInvolution y) * -L.ad ℝ (L.cartanInvolution y *ᵥ x) := by
  set θ := L.cartanInvolution y
  have twist : θ * L.ad ℝ (θ *ᵥ x) = L.ad ℝ x * θ := by
    rw [(isAutomorphism_cartanInvolution cube).isHom, mulVec_mulVec,
      cartanInvolution_mul_self_of_cube cube, one_mulVec]
  linear_combination (norm := noncomm_ring) -skew * θ - β * twist
theorem trace_ad_mul_neg_ad :
    (L.ad ℝ x * -L.ad ℝ (L.cartanInvolution y *ᵥ x)).trace = L.hodgeNormSq y x := by
  rw [mul_neg, trace_neg, ← L.dotProduct_killing_mulVec_eq_trace,
    hodgeNormSq_eq_neg_killing_cartanInvolution]
theorem mem_periodPoints_of_trace_neg (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y)
    (centre : ∀ z, L.ad ℝ z = 0 → z = 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x)
    (neg : ∀ x ≠ 0, (ρ x * ρ (L.cartanInvolution y *ᵥ x)).trace < 0) : y ∈ L.periodPoints := by
  have invariant := transpose_ad_mul_traceForm lie
  have posDef : (-(traceForm ρ * L.cartanInvolution y)).PosDef := .of_dotProduct_mulVec_pos
    (isSymm_mul_cartanInvolution (isSymm_traceForm ρ) (invariant y)).neg fun x ne => by
      simpa [neg_mulVec, ← mulVec_mulVec, dotProduct_traceForm_mulVec] using neg x ne
  refine ⟨cube, .of_dotProduct_mulVec_pos (L.isSymm_hodgeForm y) fun x ne => ?_⟩
  exact (posDef.trace_mul_adjoint_pos (transpose_ad_mul_of_skew cube (invariant x))
    (mt (centre x) ne)).trans_eq
    trace_ad_mul_neg_ad
theorem IsHom.transpose_mul_hodgeForm_mul {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : L.IsHom L' g) (unit : IsUnit g) : gᵀ * L'.hodgeForm (g *ᵥ y) * g = L.hodgeForm y := by
  simp only [hodgeForm, ← hg.transpose_mul_killing_mul unit, mul_neg, neg_mul, mul_assoc,
    mul_cartanInvolution (hg y)]
section PeriodPoint
variable (hy : y ∈ L.periodPoints)
include hy
theorem transpose_ad_mul_hodgeForm (x : Fin n → ℝ) : (L.ad ℝ x)ᵀ * L.hodgeForm y =
    -(L.hodgeForm y * L.ad ℝ (L.cartanInvolution y *ᵥ x)) :=
  (transpose_ad_mul_of_skew hy.1 (L.transpose_ad_mul_killing x)).trans (mul_neg ..)
theorem hodgeForm_lie_le (x z : Fin n → ℝ) :
    L.hodgeNormSq y ⁅x, z⁆ ≤ L.hodgeNormSq y x * L.hodgeNormSq y z := by
  rw [← trace_ad_mul_neg_ad (x := x)]
  exact hy.2.form_mulVec_le_trace_mul hy.2.posSemidef
    (transpose_ad_mul_of_skew hy.1 (L.transpose_ad_mul_killing x)) z
theorem abs_det_hodgeForm : |(L.hodgeForm y).det| = |((L.killing ℤ).det : ℝ)| := by
  have det_involution : |(L.cartanInvolution y).det| = 1 := by
    rw [abs_eq zero_le_one, ← mul_self_eq_one_iff, ← det_mul, cartanInvolution_mul_self hy,
      det_one]
  simp [hodgeForm, det_neg, abs_mul, det_involution, L.det_killing_eq_intCast ℝ]
theorem IsHom.mulVec_mem_periodPoints {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : L.IsHom L' g) (unit : IsUnit g) : g *ᵥ y ∈ L'.periodPoints := by
  have cube : L'.ad ℝ (g *ᵥ y) ^ 3 * g = -L'.ad ℝ (g *ᵥ y) * g :=
    calc _ = g * L.ad ℝ y ^ 3 := (SemiconjBy.pow_right (hg y) 3).symm
      _ = _ := by rw [hy.1, mul_neg, hg y, neg_mul]
  refine ⟨unit.mul_right_cancel cube, (IsUnit.posDef_star_left_conjugate_iff unit).mp ?_⟩
  exact (hg.transpose_mul_hodgeForm_mul unit).symm ▸ hy.2
theorem isKilling_of_mem_periodPoints : L.IsKilling := fun zero =>
  hy.2.det_pos.ne' (by simpa [zero] using abs_det_hodgeForm hy)
theorem inv_hodgeForm_eq : (L.hodgeForm y)⁻¹ = -(L.cartanInvolution y * (L.killing ℝ)⁻¹) := by
  have involution : (-L.cartanInvolution y)⁻¹ = -L.cartanInvolution y :=
    inv_eq_left_inv (by simp [cartanInvolution_mul_self hy])
  rw [hodgeForm, ← mul_neg, Matrix.mul_inv_rev, involution, neg_mul]
theorem killing_neg_of_lie_eq_zero {x : Fin n → ℝ} (hx : ⁅y, x⁆ = 0) (ne : x ≠ 0) :
    x ⬝ᵥ L.killing ℝ *ᵥ x < 0 := by
  have pos : 0 < L.hodgeNormSq y x := hy.2.dotProduct_mulVec_pos ne
  rwa [hodgeNormSq_eq_neg_killing_cartanInvolution, cartanInvolution_mulVec_of_lie_eq_zero hx,
    neg_pos] at pos
theorem killing_pos_of_mem_tangent {x : Fin n → ℝ} (hx : x ∈ L.tangent y) (ne : x ≠ 0) :
    0 < x ⬝ᵥ L.killing ℝ *ᵥ x := by
  have pos : 0 < L.hodgeNormSq y x := hy.2.dotProduct_mulVec_pos ne
  rwa [hodgeNormSq_eq_neg_killing_cartanInvolution, cartanInvolution_mulVec_of_mem_tangent hy hx,
    mulVec_neg, dotProduct_neg, neg_neg] at pos
theorem eq_zero_of_lie_eq_zero_of_mem_tangent {z : Fin n → ℝ} (hx : x ∈ L.periodPoints)
    (compact : ⁅y, z⁆ = 0) (noncompact : z ∈ L.tangent x) : z = 0 :=
  by_contra fun ne ↦ (killing_neg_of_lie_eq_zero hy compact ne).asymm
    (killing_pos_of_mem_tangent hx noncompact ne)
end PeriodPoint
theorem cartanInvolution_innerAut_mulVec (hy : y ∈ L.periodPoints) {H} (hH : H ∈ L.tangent y) :
    L.cartanInvolution (L.innerAut ℝ H *ᵥ y) =
      L.innerAut ℝ ((2 : ℝ) • H) * L.cartanInvolution y := by
  set g := L.innerAut ℝ H
  calc _ = g * L.cartanInvolution y * L.innerAut ℝ (-H) := by
        rw [mul_cartanInvolution ((isAutomorphism_innerAut H).isHom y), mul_assoc,
          innerAut_mul_neg, mul_one]
    _ = g * g * L.cartanInvolution y := by
        rw [mul_assoc, (isAutomorphism_cartanInvolution hy.1).isHom.mul_innerAut,
          mulVec_neg, cartanInvolution_mulVec_of_mem_tangent hy hH, neg_neg, mul_assoc]
    _ = _ := by rw [two_smul, innerAut_add_of_commute (lie_self H)]
end LieLattice
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {γ : GL (Fin n) ℤ}
theorem isKilling (D : HermitianDatum n) : D.IsKilling :=
  LieLattice.isKilling_of_mem_periodPoints D.base_mem
theorem mem_periodPoints (hy : y ∈ D.domain) : y ∈ D.periodPoints :=
  connectedComponentIn_subset _ _ hy
theorem base_mem_domain : D.base ∈ D.domain := mem_connectedComponentIn D.base_mem
abbrev basePoint (D : HermitianDatum n) : D.domain := ⟨D.base, D.base_mem_domain⟩
theorem posDef_hodgeForm (hy : y ∈ D.domain) : (D.hodgeForm y).PosDef := (mem_periodPoints hy).2
export LieLattice (lie_mem_tangent)
theorem isEndomorphism_of_mem_aut (hγ : γ ∈ D.aut) (R : Type) [CommRing R] :
    D.IsEndomorphism (γ.1.map ((↑) : ℤ → R)) :=
  hγ.1.map (Int.castRingHom R)
theorem act_mem_domain (γ : D.aut) (hy : y ∈ D.domain) : γ • y ∈ D.domain :=
  γ.2.2.subset ⟨y, hy, rfl⟩
theorem act_mem_domain_iff (γ : D.aut) : γ • y ∈ D.domain ↔ y ∈ D.domain :=
  MulAction.mem_stabilizer_set.1 γ.2.2 y
theorem congruenceSubgroup_anti {M M' : ℕ} (dvd : M ∣ M') :
    D.congruenceSubgroup M' ≤ D.congruenceSubgroup M :=
  MonoidHom.congruenceSubgroup_anti dvd
theorem transpose_mul_hodgeForm_act_mul (γ : D.aut) :
    (D.hodgeForm (γ • y)).gramCols γ.1.1 = D.hodgeForm y :=
  (isEndomorphism_of_mem_aut γ.2 ℝ).transpose_mul_hodgeForm_mul
    (γ.1.isUnit.map (Int.castRingHom ℝ).mapMatrix)
end HermitianDatum
end

-- Lib.Hermitian.SymmetricSpace.Cartan
section
open Matrix
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n)
theorem continuous_hodgeForm : Continuous L.hodgeForm := by
  unfold hodgeForm cartanInvolution
  fun_prop
theorem SizeLE.mono {L : LieLattice n} {g g' : ℕ} (size : L.SizeLE g) (le : g ≤ g') :
    L.SizeLE g' :=
  ⟨size.dim_le.trans le, fun i j k => (size.natAbs_le i j k).trans le⟩
variable {L} {y H v b : Fin n → ℝ} {a : ℝ}
theorem hodgeNormSq_cartanInvolution (hy : y ∈ L.periodPoints) (v : Fin n → ℝ) :
    L.hodgeNormSq y (L.cartanInvolution y *ᵥ v) = L.hodgeNormSq y v := by
  rw [hodgeNormSq_eq_neg_killing_cartanInvolution, hodgeNormSq_eq_neg_killing_cartanInvolution,
    cartanInvolution_mulVec_mulVec hy, killing_comm]
theorem hodgeNormSq_eq_two_mul_sub (y v : Fin n → ℝ) : L.hodgeNormSq y v =
    2 * (⁅y, v⁆ ⬝ᵥ L.killing ℝ *ᵥ ⁅y, v⁆) - v ⬝ᵥ L.killing ℝ *ᵥ v := by
  rw [hodgeNormSq, dotProduct_hodgeForm_mulVec, lie_dotProduct_killing, mulVec_add,
    mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring
theorem killing_sq_le_hodgeNormSq_mul_hodgeNormSq (hy : y ∈ L.periodPoints) (v w : Fin n → ℝ) :
    (v ⬝ᵥ L.killing ℝ *ᵥ w) ^ 2 ≤ L.hodgeNormSq y v * L.hodgeNormSq y w := by
  have killing_eq : v ⬝ᵥ L.killing ℝ *ᵥ w = -(v ⬝ᵥ L.hodgeForm y *ᵥ L.cartanInvolution y *ᵥ w) := by
    simp [hodgeForm, neg_mulVec, ← mulVec_mulVec, cartanInvolution_mulVec_mulVec hy]
  rw [killing_eq, neg_sq, ← hodgeNormSq_cartanInvolution hy w]
  exact hy.2.posSemidef.dotProduct_mulVec_sq_le ..
theorem IsHom.hodgeNormSq_mulVec {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : L.IsHom L' g) (unit : IsUnit g) (y v : Fin n → ℝ) :
    L'.hodgeNormSq (g *ᵥ y) (g *ᵥ v) = L.hodgeNormSq y v := by
  rw [hodgeNormSq, ← dotProduct_transpose_mul_mul_mulVec, hg.transpose_mul_hodgeForm_mul unit,
    hodgeNormSq]
theorem IsAutomorphism.hodgeNormSq_mulVec {g : Matrix (Fin n) (Fin n) ℝ} (hg : L.IsAutomorphism g)
    (y v : Fin n → ℝ) : L.hodgeNormSq (g *ᵥ y) (g *ᵥ v) = L.hodgeNormSq y v :=
  hg.isHom.hodgeNormSq_mulVec hg.isUnit y v
theorem killing_self_of_ad_eq {K : Type} [Field K] {x d : Fin n → K} {P}
    (eq : L.ad K x = conjDiagonal P d) : x ⬝ᵥ L.killing K *ᵥ x = ∑ i, d i ^ 2 := by
  simp [dotProduct_killing_mulVec_eq_trace, eq, ← map_mul, trace_conjDiagonal, sq]
theorem eq_zero_of_killing_nonneg (hy : y ∈ L.periodPoints) (commute : ⁅y, v⁆ = 0)
    (nonneg : 0 ≤ v ⬝ᵥ L.killing ℝ *ᵥ v) : v = 0 :=
  by_contra fun ne ↦ (killing_neg_of_lie_eq_zero hy commute ne).not_ge nonneg
variable (hy : y ∈ L.periodPoints) (hH : H ∈ L.tangent y)
include hy hH
theorem transpose_ad_mul_hodgeForm_of_mem_tangent :
    (L.ad ℝ H)ᵀ * L.hodgeForm y = L.hodgeForm y * L.ad ℝ H := by
  rw [transpose_ad_mul_hodgeForm hy, cartanInvolution_mulVec_of_mem_tangent hy hH, map_neg,
    mul_neg, neg_neg]
theorem isDiagonalizable_ad : (L.ad ℝ H).IsDiagonalizable :=
  hy.2.isDiagonalizable (transpose_ad_mul_hodgeForm_of_mem_tangent hy hH)
theorem lie_cartanInvolution_mulVec (eigen : ⁅H, v⁆ = a • v) :
    ⁅H, L.cartanInvolution y *ᵥ v⁆ = -a • L.cartanInvolution y *ᵥ v := by
  rw [neg_smul, ← mulVec_smul, ← eigen, cartanInvolution_mulVec_lie hy,
    cartanInvolution_mulVec_of_mem_tangent hy hH, neg_lie, neg_neg]
theorem neg_mem_spectrum_ad (ha : a ∈ spectrum ℝ (L.ad ℝ H)) : -a ∈ spectrum ℝ (L.ad ℝ H) := by
  obtain ⟨v, hv, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  refine mem_spectrum_iff_exists_mulVec_eq.2
    ⟨_, fun zero => hv ?_, lie_cartanInvolution_mulVec hy hH eigen⟩
  rw [← cartanInvolution_mulVec_mulVec hy v, zero, mulVec_zero]
theorem abs_mem_spectrum_ad (ha : a ∈ spectrum ℝ (L.ad ℝ H)) : |a| ∈ spectrum ℝ (L.ad ℝ H) :=
  abs_by_cases (· ∈ spectrum ℝ _) ha (neg_mem_spectrum_ad hy hH ha)
theorem lie_lie_eq_zero_of_mem_tangent (hb : b ∈ L.tangent y) : ⁅y, ⁅H, b⁆⁆ = 0 := by
  have fixed : L.cartanInvolution y *ᵥ ⁅H, b⁆ = ⁅H, b⁆ := by
    rw [cartanInvolution_mulVec_lie hy, cartanInvolution_mulVec_of_mem_tangent hy hH,
      cartanInvolution_mulVec_of_mem_tangent hy hb, neg_lie, lie_neg, neg_neg]
  exact eq_zero_of_lie_eq_zero_of_mem_tangent hy hy
    (by simpa [cartanInvolution_mulVec_eq] using fixed) lie_mem_tangent
theorem hodgeNormSq_le_of_forall_mem_spectrum_le {r : ℝ}
    (le : ∀ a ∈ spectrum ℝ (L.ad ℝ H), a ≤ r) : L.hodgeNormSq y H ≤ n * r ^ 2 := by
  obtain ⟨P, d, eq⟩ := (isDiagonalizable_ad hy hH).exists_eq_conjDiagonal
  have abs_le (i) : |d i| ≤ r := le _ (abs_mem_spectrum_ad hy hH (by simp [eq]))
  calc _ = ∑ i, |d i| ^ 2 := by
        simp [hodgeNormSq_eq_neg_killing_cartanInvolution, mulVec_neg, killing_self_of_ad_eq eq,
          cartanInvolution_mulVec_of_mem_tangent hy hH]
    _ ≤ _ := by
        grw [abs_le]
        simp
end LieLattice
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
structure IsMorphism {n' : ℕ} (D' : HermitianDatum n') (α : Matrix (Fin n') (Fin n) ℝ) : Prop where
  isHom : D.IsHom D'.toLieLattice α
  mapsTo : Set.MapsTo α.mulVec D.domain D'.domain
structure IsRealAut (g : Matrix (Fin n) (Fin n) ℝ) : Prop
    extends D.IsAutomorphism g, D.IsMorphism D g
def domainNormLE (b : ℝ) : Set (Fin n → ℝ) := {y ∈ D.domain | ‖y‖ ≤ b}
theorem domainNormLE_mono {D : HermitianDatum n} {b b' : ℝ} (le : b ≤ b') :
    D.domainNormLE b ⊆ D.domainNormLE b' :=
  fun _ hy => ⟨hy.1, hy.2.trans le⟩
abbrev recenter (y : Fin n → ℝ) (hy : y ∈ D.domain) : HermitianDatum n where
  toLieLattice := D.toLieLattice
  base := y
  base_mem := connectedComponentIn_subset _ _ hy
structure SizeLE (g : ℕ) : Prop extends D.toLieLattice.SizeLE g where
  norm_base_le : ‖D.base‖ ≤ g
theorem SizeLE.mono {D : HermitianDatum n} {g g' : ℕ} (size : D.SizeLE g) (le : g ≤ g') :
    D.SizeLE g' where
  toSizeLE := size.toSizeLE.mono le
  norm_base_le := size.norm_base_le.trans (mod_cast le)
end HermitianDatum
end
end

-- Lib.Hermitian.Datum.Hom
section
open Matrix
noncomputable section
namespace LieLattice
variable {n n' : ℕ}
abbrev prod (L : LieLattice n) (L' : LieLattice n') : LieLattice (n + n') where
  c := Fin.append (fun i ↦ directSum finSumFinEquiv (L.c i, 0))
    fun i ↦ directSum finSumFinEquiv (0, L'.c i)
  alt := by simp [Fin.forall_fin_add, directSum_apply, ← L.alt, ← L'.alt]
  jac := by
    simpa [← Matrix.ext_iff, Fin.forall_fin_add, Fin.sum_univ_add, directSum_apply,
      fromBlocks_multiply, Matrix.sum_apply, -zsmul_eq_mul] using And.intro L.jac L'.jac
variable {R : Type} [CommRing R] {L : LieLattice n} {L' : LieLattice n'}
theorem ad_prod (x : Fin n → R) (x' : Fin n' → R) :
    (L.prod L').ad R (Fin.append x x') = directSum finSumFinEquiv (L.ad R x, L'.ad R x') := by
  simp [← Matrix.ext_iff, Fin.forall_fin_add, ad_apply, prod, directSum_apply, Fin.sum_univ_add]
theorem append_lie_append (x y : Fin n → R) (x' y' : Fin n' → R) :
    (letI := L.prod L'; ⁅Fin.append x x', Fin.append y y'⁆) = Fin.append ⁅x, y⁆ ⁅x', y'⁆ := by
  simp only [← ad_mulVec, ad_prod, directSum_mulVec_append]
theorem killing_prod :
    (L.prod L').killing R = directSum finSumFinEquiv (L.killing R, L'.killing R) := by
  have hc : (L.prod L').c = Fin.append (fun i ↦ directSum finSumFinEquiv (L.c i, 0))
      (fun i ↦ directSum finSumFinEquiv (0, L'.c i)) := rfl
  simp [← Matrix.ext_iff, Fin.forall_fin_add, killing, hc, directSum_apply, fromBlocks_multiply,
    trace, Fin.sum_univ_add]
theorem hodgeForm_prod (x : Fin n → ℝ) (x' : Fin n' → ℝ) :
    (L.prod L').hodgeForm (Fin.append x x') =
      directSum finSumFinEquiv (L.hodgeForm x, L'.hodgeForm x') := by
  let K := (L.killing ℝ, L'.killing ℝ)
  let A := (L.ad ℝ x, L'.ad ℝ x')
  calc _ = directSum finSumFinEquiv (-(K * (1 + (2 : ℝ) • A ^ 2))) := by
        simp only [map_neg, map_mul, map_add, map_one, map_smul, map_pow]
        rw [hodgeForm, cartanInvolution, ad_prod, killing_prod]
    _ = _ := rfl
theorem append_mem_periodPoints {x : Fin n → ℝ} {x' : Fin n' → ℝ} (hx : x ∈ L.periodPoints)
    (hx' : x' ∈ L'.periodPoints) : Fin.append x x' ∈ (L.prod L').periodPoints := by
  constructor
  · simp only [ad_prod, ← map_pow, ← map_neg (directSum _), Prod.pow_mk, Prod.neg_mk, hx.1, hx'.1]
  · rw [hodgeForm_prod]
    exact (hx.2.fromBlocks_zero hx'.2).submatrix finSumFinEquiv.symm.injective
end LieLattice
namespace HermitianDatum
variable {n n' : ℕ} (D : HermitianDatum n) (D' : HermitianDatum n')
abbrev prod : HermitianDatum (n + n') where
  toLieLattice := D.toLieLattice.prod D'.toLieLattice
  base := Fin.append D.base D'.base
  base_mem := LieLattice.append_mem_periodPoints D.base_mem D'.base_mem
instance instHAddNat [D : HermitianDatum n] [D' : HermitianDatum n'] :
    HermitianDatum (n + n') :=
  D.prod D'
end HermitianDatum
end
end

-- Lib.Hermitian.Slice.Subalgebra
section
open Matrix Submodule
noncomputable section
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
abbrev stabilizer (y : Fin n → ℝ) : Submodule ℚ (Fin n → ℚ) := (D.mumfordTateAlgebra y).centralizer
variable {D} {U V H : Submodule ℚ (Fin n → ℚ)} {x y z b : Fin n → ℝ} {a : Fin n → ℚ}
theorem mem_realSpan_mumfordTateAlgebra : y ∈ (D.mumfordTateAlgebra y).realSpan :=
  Submodule.mem_piBaseChange_sInf.2 fun _ hU => hU.2
theorem isSubalgebra_mumfordTateAlgebra : (D.mumfordTateAlgebra y).IsSubalgebra :=
  isSubalgebra_sInf fun _ hU => hU.1
theorem mumfordTateAlgebra_le (hU : U.IsSubalgebra) (mem : y ∈ U.realSpan) :
    D.mumfordTateAlgebra y ≤ U :=
  sInf_le ⟨hU, mem⟩
theorem le_stabilizer_iff : U ≤ D.stabilizer y ↔ y ∈ U.centralizer.realSpan :=
  le_transporter_comm.trans ⟨fun le ↦ piBaseChange_mono le mem_realSpan_mumfordTateAlgebra,
    mumfordTateAlgebra_le isSubalgebra_centralizer⟩
theorem mem_stabilizer_iff : a ∈ D.stabilizer y ↔ ⁅y, (Rat.cast : ℚ → ℝ) ∘ a⁆ = 0 := by
  rw [← span_singleton_le_iff_mem, le_stabilizer_iff,
    LieLattice.mem_realSpan_centralizer_span_singleton_iff]
theorem lie_eq_zero_of_le_stabilizer (le : U ≤ D.stabilizer x) (hz : z ∈ U.realSpan) :
    ⁅x, z⁆ = 0 :=
  D.lie_eq_zero_of_le_centralizer le mem_realSpan_mumfordTateAlgebra hz
theorem centralizer_le_stabilizer (mem : y ∈ U.realSpan) : U.centralizer ≤ D.stabilizer y :=
  le_stabilizer_iff.2 (piBaseChange_mono le_centralizer_centralizer mem)
theorem isNormalisedSubalgebra_of_le_stabilizer (hy : y ∈ D.domain) (hU : U.IsSubalgebra)
    (le : U ≤ D.stabilizer y) : D.IsNormalisedSubalgebra U y :=
  ⟨hy, hU, fun _ hz => by simp [lie_eq_zero_of_le_stabilizer le hz]⟩
theorem isNormalisedSubalgebra_bot (hy : y ∈ D.domain) : D.IsNormalisedSubalgebra ⊥ y :=
  isNormalisedSubalgebra_of_le_stabilizer hy (by simp [IsSubalgebra]) bot_le
theorem isNormalisedSubalgebra_top (hy : y ∈ D.domain) : D.IsNormalisedSubalgebra ⊤ y :=
  ⟨hy, isSubalgebra_top, by simp⟩
theorem isNormalisedSubalgebra_of_mem_realSpan (hy : y ∈ D.domain) (hU : U.IsSubalgebra)
    (mem : y ∈ U.realSpan) : D.IsNormalisedSubalgebra U y where
  mem := hy
  isSubalgebra := hU
  ad_mem := hU.piBaseChange ℝ y mem
theorem IsNormalisedSubalgebra.of_mumfordTateAlgebra_le (hy : y ∈ D.domain) (hU : U.IsSubalgebra)
    (normal : D.mumfordTateAlgebra y ≤ U.normalizer) : D.IsNormalisedSubalgebra U y :=
  ⟨hy, hU, fun _ ↦ D.lie_mem_of_mem_piBaseChange normal mem_realSpan_mumfordTateAlgebra⟩
namespace IsNormalisedSubalgebra
variable (hU : D.IsNormalisedSubalgebra U y)
include hU
theorem mem_realSpan_normalizer : y ∈ U.normalizer.realSpan :=
  D.transporter_piBaseChange.le hU.ad_mem
theorem mumfordTateAlgebra_le_normalizer : D.mumfordTateAlgebra y ≤ U.normalizer :=
  mumfordTateAlgebra_le isSubalgebra_normalizer hU.mem_realSpan_normalizer
theorem sup_of_le_stabilizer (le : V ≤ D.stabilizer y) (sup : (U ⊔ V).IsSubalgebra) :
    D.IsNormalisedSubalgebra (U ⊔ V) y :=
  .of_mumfordTateAlgebra_le hU.mem sup fun _ ha ↦ mem_normalizer_sup
    (hU.mumfordTateAlgebra_le_normalizer ha)
    (centralizer_le_normalizer (le_transporter_comm.1 le ha))
theorem inf (hV : D.IsNormalisedSubalgebra V y) : D.IsNormalisedSubalgebra (U ⊓ V) y :=
  .of_mumfordTateAlgebra_le hU.mem (hU.isSubalgebra.inf hV.isSubalgebra)
    (le_normalizer_inf hU.mumfordTateAlgebra_le_normalizer hV.mumfordTateAlgebra_le_normalizer)
theorem centralizer : D.IsNormalisedSubalgebra U.centralizer y :=
  .of_mumfordTateAlgebra_le hU.mem isSubalgebra_centralizer
    (hU.mumfordTateAlgebra_le_normalizer.trans normalizer_le_normalizer_centralizer)
theorem normalizer : D.IsNormalisedSubalgebra U.normalizer y :=
  isNormalisedSubalgebra_of_mem_realSpan hU.mem isSubalgebra_normalizer hU.mem_realSpan_normalizer
theorem cartanInvolution_mulVec_mem (x) (hx : x ∈ U.realSpan) :
    D.cartanInvolution y *ᵥ x ∈ U.realSpan := by
  rw [D.cartanInvolution_mulVec_eq]
  exact add_mem hx (smul_mem _ 2 (hU.ad_mem _ (hU.ad_mem x hx)))
theorem sharesOrthogonalComplement :
    (D.killing ℚ).SharesOrthogonalComplement (D.hodgeForm y) U := by
  have form_eq : D.hodgeForm y = (-D.cartanInvolution y)ᵀ * (D.killing ℚ).map (↑) := by
    rw [D.hodgeForm_eq_transpose_mul, ← Rat.coe_castHom, D.map_killing, transpose_neg, neg_mul]
  have stable : ∀ x ∈ U.realSpan, (-D.cartanInvolution y) *ᵥ x ∈ U.realSpan := by
    simpa [neg_mulVec] using hU.cartanInvolution_mulVec_mem
  exact (posDef_hodgeForm hU.mem).sharesOrthogonalComplement form_eq stable
theorem nondegenerateOn_killing : (D.killing ℚ).NondegenerateOn U :=
  hU.sharesOrthogonalComplement.nondegenerateOn
theorem nondegenerateOn_killing_realSpan : (D.killing ℝ).NondegenerateOn U.realSpan :=
  D.nondegenerateOn_piBaseChange hU.nondegenerateOn_killing ℝ
theorem le_normalizer : U ≤ U.normalizer := hU.isSubalgebra.le_normalizer
theorem normalizer_eq_sup_centralizer : U.normalizer = U ⊔ U.centralizer :=
  D.normalizer_eq_sup_centralizer hU.nondegenerateOn_killing hU.isSubalgebra
theorem exists_sub_mem_centralizer : ∃ u ∈ U.realSpan, y - u ∈ U.centralizer.realSpan := by
  obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.1 <| piBaseChange_sup.le <|
    piBaseChange_mono hU.normalizer_eq_sup_centralizer.le hU.mem_realSpan_normalizer
  exact ⟨u, hu, by simpa⟩
theorem commute_ad_proj : Commute (D.ad ℝ y) ((D.proj U).map (algebraMap ℚ ℝ)) :=
  D.map_proj U ℝ ▸ D.commute_ad_proj hU.ad_mem
theorem mem_sup_stabilizer (mem : ⁅(Rat.cast : ℚ → ℝ) ∘ a, y⁆ ∈ U.realSpan) : a ∈ U ⊔ D.stabilizer y := by
  have real := hU.nondegenerateOn_killing_realSpan
  have same : ⁅y, (Rat.cast : ℚ → ℝ) ∘ (D.proj U *ᵥ a)⁆ = ⁅y, (Rat.cast : ℚ → ℝ) ∘ a⁆ :=
    calc _ = ⁅y, D.proj U.realSpan *ᵥ (Rat.cast : ℚ → ℝ) ∘ a⁆ := by
          rw [ratCast_comp_mulVec, ← D.map_proj]
          rfl
      _ = D.proj U.realSpan *ᵥ ⁅y, (Rat.cast : ℚ → ℝ) ∘ a⁆ := (D.orthogonalProj_ad_comm hU.ad_mem _).symm
      _ = _ := real.orthogonalProj_eq_self_iff.2 (lie_mem_comm.1 mem)
  refine mem_sup.2 ⟨D.proj U *ᵥ a, orthogonalProj_mem a, _, ?_, add_sub_cancel ..⟩
  simpa [mem_stabilizer_iff, Function.comp_def, ← Pi.sub_def, sub_eq_zero] using same.symm
theorem transporter_le_sup_stabilizer (mem : y ∈ V.realSpan) :
    V.transporter U ≤ U ⊔ D.stabilizer y := fun _ ha ↦
  hU.mem_sup_stabilizer <|
    D.transporter_piBaseChange.ge (algebraMap_comp_mem_piBaseChange_iff.2 ha) y mem
theorem of_isIdeal (ideal : V.IsIdeal U) : D.IsNormalisedSubalgebra V y :=
  have normal : U.normalizer ≤ V.normalizer := hU.normalizer_eq_sup_centralizer.trans_le
    (sup_centralizer_le_normalizer ideal.normalizes ideal.le)
  .of_mumfordTateAlgebra_le hU.mem (ideal.le.trans ideal.normalizes)
    (hU.mumfordTateAlgebra_le_normalizer.trans normal)
end IsNormalisedSubalgebra
end HermitianDatum
end
end

-- Lib.Hermitian.SymmetricSpace.Domain
section
open Matrix Topology
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {x y b : Fin n → ℝ} {U V : Submodule ℚ (Fin n → ℚ)}
@[simp] theorem domain_recenter (hy : y ∈ D.domain) : (D.recenter y hy).domain = D.domain :=
  (connectedComponentIn_eq hy).symm
theorem isClosed_domain : IsClosed D.domain := by
  have semidefinite : D.periodPoints =
      {y | D.ad ℝ y ^ 3 = -D.ad ℝ y ∧ (D.hodgeForm y).PosSemidef} :=
    Set.ext fun y ↦ and_congr_right fun cube ↦ ⟨PosDef.posSemidef, fun nonneg ↦
      nonneg.posDef_iff_isUnit.2 ((D.isKilling.isUnit_killing ℝ).mul
        (.of_mul_eq_one _ (D.cartanInvolution_mul_self_of_cube cube))).neg⟩
  have closed : IsClosed D.periodPoints := semidefinite ▸
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_setOfPred_posSemidef.preimage D.continuous_hodgeForm)
  rw [domain, connectedComponentIn_eq_image D.base_mem]
  exact closed.isClosedMap_subtype_val _ isClosed_connectedComponent
theorem isCompact_domainNormLE (b : ℝ) : IsCompact (D.domainNormLE b) := by
  simpa [domainNormLE, Metric.closedBall, Set.inter_def] using
    (isCompact_closedBall 0 b).inter_left (isClosed_domain (D := D))
theorem hodgeNormSq_smul_eq (c : ℝ) (v : Fin n → ℝ) :
    D.hodgeNormSq y (c • v) = c ^ 2 * D.hodgeNormSq y v := by
  simp only [LieLattice.hodgeNormSq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring
theorem hodgeNormSq_nonneg (hy : y ∈ D.domain) (v : Fin n → ℝ) : 0 ≤ D.hodgeNormSq y v :=
  (posDef_hodgeForm hy).posSemidef.dotProduct_mulVec_nonneg v
theorem eq_zero_of_hodgeNormSq_eq_zero (hy : y ∈ D.domain) {v : Fin n → ℝ}
    (zero : D.hodgeNormSq y v = 0) : v = 0 :=
  (posDef_hodgeForm hy).eq_zero_of_dotProduct_mulVec_self_eq_zero zero
theorem abs_killing_le (hy : y ∈ D.domain) (v) : |v ⬝ᵥ D.killing ℝ *ᵥ v| ≤ D.hodgeNormSq y v :=
  abs_le_of_sq_le_sq
    ((D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hy) v v).trans_eq
    (sq _).symm) (hodgeNormSq_nonneg hy v)
theorem isRealAut_innerAut (Z : Fin n → ℝ) : D.IsRealAut (D.innerAut ℝ Z) where
  toIsAutomorphism := D.isAutomorphism_innerAut Z
  mapsTo y hy := by
    have connected : IsPreconnected (Set.range fun Z => D.innerAut ℝ Z *ᵥ y) :=
      isPreconnected_range (D.continuous_innerAut.matrix_mulVec continuous_const)
    rw [domain, connectedComponentIn_eq hy]
    refine connected.subset_connectedComponentIn ⟨0, by simp [D.innerAut_zero]⟩ ?_ ⟨Z, rfl⟩
    rintro _ ⟨W, rfl⟩
    have aut := D.isAutomorphism_innerAut W
    exact aut.isHom.mulVec_mem_periodPoints (mem_periodPoints hy) aut.isUnit
open scoped Matrix.Norms.Operator in
theorem hasDerivAt_innerAut_smul_mulVec (a z : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ D.innerAut ℝ (r • a) *ᵥ z) ⁅a, D.innerAut ℝ (t • a) *ᵥ z⁆ t := by
  simpa only [LieLattice.innerAut, map_smul, ← ad_mulVec, mulVec_mulVec] using!
    ((mulVecBilin ℝ ℝ).flip z).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (D.ad ℝ a) t)
theorem self_mem_slice (hy : y ∈ D.domain) : y ∈ D.slice U y :=
  ⟨hy, by simp⟩
theorem slice_top (y : Fin n → ℝ) : D.slice ⊤ y = D.domain := by
  simp [slice]
theorem slice_bot (hy : y ∈ D.domain) : D.slice ⊥ y = {y} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨self_mem_slice hy, fun x ⟨_, sub_mem⟩ => ?_⟩
  simpa [sub_eq_zero] using sub_mem
theorem isClosed_slice : IsClosed (D.slice U y) :=
  isClosed_domain.inter (U.realSpan.isClosed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem slice_mono (le : U ≤ V) : D.slice U y ⊆ D.slice V y :=
  fun _ hx => ⟨hx.1, Submodule.piBaseChange_mono le hx.2⟩
theorem slice_eq_of_sub_mem (mem : x - y ∈ U.realSpan) : D.slice U x = D.slice U y := by
  ext z
  refine and_congr_right fun _ => ?_
  rw [← sub_add_sub_cancel z x y, U.realSpan.add_mem_iff_left mem]
theorem slice_eq_of_mem (hx : x ∈ D.slice U y) : D.slice U x = D.slice U y :=
  slice_eq_of_sub_mem hx.2
theorem IsNormalisedSubalgebra.of_mem_slice (hU : D.IsNormalisedSubalgebra U y)
    (hx : x ∈ D.slice U y) : D.IsNormalisedSubalgebra U x where
  mem := hx.1
  isSubalgebra := hU.isSubalgebra
  ad_mem z hz := by
    have difference : ⁅x - y, z⁆ ∈ U.realSpan := hU.isSubalgebra.piBaseChange ℝ _ hx.2 z hz
    simpa [sub_lie] using add_mem difference (hU.ad_mem z hz)
theorem IsNormalisedSubalgebra.innerAut_mulVec_mem_slice (hU : D.IsNormalisedSubalgebra U y)
    (hb : b ∈ U.realSpan) :
    D.innerAut ℝ b *ᵥ y ∈ D.slice U y := by
  have bracket_mem : ⁅b, y⁆ ∈ U.realSpan := Submodule.lie_mem_comm.1 (hU.ad_mem b hb)
  exact ⟨(isRealAut_innerAut b).mapsTo hU.mem, LieLattice.innerAut_mulVec_sub_mem
    (hU.isSubalgebra.piBaseChange ℝ b hb) bracket_mem⟩
theorem exists_fderiv_lie_eq_zero {S} (closed : IsClosed S) (hy : y ∈ S)
    {f : (Fin n → ℝ) → ℝ} {f' : _ → _ →L[ℝ] ℝ} (hf : ∀ z, HasFDerivAt f (f' z) z) {K}
    (compact : IsCompact K) (mem : ∀ z ∈ S, f z ≤ f y → z ∈ K) :
    ∃ m ∈ S, f m ≤ f y ∧ ∀ b, (∀ t : ℝ, D.innerAut ℝ (t • b) *ᵥ m ∈ S) → f' m ⁅b, m⁆ = 0 := by
  obtain ⟨m, ⟨-, hm⟩, least⟩ := (compact.inter_right closed).exists_isMinOn ⟨y, mem y hy le_rfl, hy⟩
    fun z _ ↦ (hf z).continuousAt.continuousWithinAt
  have min {z} (hz : z ∈ S) : f m ≤ f z := by grind [isMinOn_iff]
  refine ⟨m, hm, min hy, fun b curve => ?_⟩
  have localMin : IsLocalMin (fun t : ℝ => f (D.innerAut ℝ (t • b) *ᵥ m)) 0 :=
    .of_forall fun t => by simpa [D.innerAut_zero] using min (curve t)
  simpa [D.innerAut_zero] using localMin.hasDerivAt_eq_zero
    ((hf _).comp_hasDerivAt 0 (hasDerivAt_innerAut_smul_mulVec b m 0))
theorem exists_lie_dotProduct_eq_zero {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ m ∈ D.domain, ∀ b : Fin n → ℝ, ⁅b, m⁆ ⬝ᵥ Q *ᵥ m = 0 := by
  let q := Q.toBilin'.toContinuousBilinearMap
  obtain ⟨m, hm, -, critical⟩ := D.exists_fderiv_lie_eq_zero isClosed_domain base_mem_domain
    (fun z ↦ q.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z))
    (hQ.isCompact_setOf_dotProduct_le (q D.base D.base)) (by simp [q, toBilin'_apply'])
  refine ⟨m, hm, fun b ↦ ?_⟩
  simpa [q, toBilin'_apply', hQ.isHermitian.isSymm.dotProduct_mulVec_comm (x := m)] using
    critical b fun _ ↦ (isRealAut_innerAut _).mapsTo hm
theorem exists_lie_eq_zero (hy : y ∈ D.periodPoints) : ∃ m ∈ D.domain, ⁅y, m⁆ = 0 := by
  obtain ⟨m, hm, critical⟩ := D.exists_lie_dotProduct_eq_zero hy.2
  have commute : ⁅m, ⁅y, ⁅y, m⁆⁆⁆ = 0 :=
    D.eq_of_forall_killing_eq (D.isKilling.isUnit_killing ℝ) fun b ↦ by
      simpa [D.dotProduct_hodgeForm_mulVec, D.killing_assoc, mulVec_smul] using critical b
  have zero : ⁅y, ⁅y, m⁆⁆ = 0 :=
    D.eq_zero_of_lie_eq_zero_of_mem_tangent (mem_periodPoints hm) hy commute lie_mem_tangent
  exact ⟨m, hm, D.eq_zero_of_lie_eq_zero_of_mem_tangent hy hy zero lie_mem_tangent⟩
theorem eq_zero_of_lie_add_lie_eq_zero {m} (hx : x ∈ D.domain) (hy : y ∈ D.domain)
    (hm : m ∈ D.domain) (hb : b ∈ D.tangent y) (commute : ⁅m, ⁅x + y, b⁆⁆ = 0) : b = 0 := by
  by_contra ne
  let A (z) := (D.ad ℝ y)ᵀ * D.killing ℝ * D.ad ℝ z
  have value (z u v) : u ⬝ᵥ A z *ᵥ v = ⁅y, u⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅z, v⁆ :=
    dotProduct_transpose_mul_mul_mulVec ..
  have symm (z) : ∀ u ∈ D.tangent y, ∀ v ∈ D.tangent y, u ⬝ᵥ A z *ᵥ v = v ⬝ᵥ A z *ᵥ u := by
    intro u hu v hv
    have jacobi : ⁅⁅y, u⁆, v⁆ = ⁅⁅y, v⁆, u⁆ := by
      rw [lie_lie, D.lie_lie_eq_zero_of_mem_tangent (mem_periodPoints hy) hu hv, zero_sub,
        lie_skew]
    simp only [value, ← lie_skew z, mulVec_neg, dotProduct_neg, ← D.killing_assoc _ _ z, jacobi]
  have square {p z} (hp : p ∈ D.domain) (hz : z ∈ D.domain) (v)
      (hv : v ∈ D.tangent p) (ne : v ≠ 0) :
      0 < ⁅z, v⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅z, v⁆ :=
    D.killing_pos_of_mem_tangent (mem_periodPoints hz) lie_mem_tangent fun zero ↦ ne <|
      D.eq_zero_of_lie_eq_zero_of_mem_tangent (mem_periodPoints hz) (mem_periodPoints hp) zero hv
  have regular (z) (hz : z ∈ D.domain) (v) (hv : v ∈ D.tangent y)
      (perp : ∀ u ∈ D.tangent y, u ⬝ᵥ A z *ᵥ v = 0) : v = 0 := by_contra fun ne ↦ by
    have moves : ⁅z, v⁆ ≠ 0 := fun zero ↦ by simpa [zero] using square hy hz v hv ne
    refine (square hz hy _ lie_mem_tangent moves).ne' ?_
    rw [← neg_eq_zero, ← D.lie_dotProduct_killing, ← value, perp _ lie_mem_tangent]
  have pos : 0 < b ⬝ᵥ A x *ᵥ b := pos_of_isPreconnected isPreconnected_connectedComponentIn
    (by fun_prop) (fun z _ => symm z) regular hy hx
    (by simpa only [value] using square hy hy) b hb ne
  have positive : 0 < ⁅x + y, b⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅x + y, b⁆ := by
    simp only [add_lie, mulVec_add, dotProduct_add, add_dotProduct, D.killing_comm ⁅x, b⁆ ⁅y, b⁆]
    linarith [value x b b, square hy hx b hb ne, square hy hy b hb ne]
  simp [D.eq_zero_of_killing_nonneg (mem_periodPoints hm) commute positive.le] at positive
theorem killing_self (hy : y ∈ D.domain) : -(y ⬝ᵥ D.killing ℝ *ᵥ y) = (D.ad ℝ y).rank := by
  have projection : LinearMap.IsProj (D.tangent y) (-(D.ad ℝ y * D.ad ℝ y)).toLin' := by
    constructor <;> simp only [toLin'_apply, neg_mulVec, ← mulVec_mulVec]
    · exact fun v => neg_mem lie_mem_tangent
    · intro v hv
      rw [ad_mulVec, ad_mulVec, (D.mem_tangent_iff_ad_ad_eq_neg (mem_periodPoints hy)).1 hv,
        neg_neg]
  rw [D.dotProduct_killing_mulVec_eq_trace, ← trace_neg, ← trace_toLin'_eq, projection.trace]
  rfl
theorem neg_killing_self_le (hy : y ∈ D.domain) : -(y ⬝ᵥ D.killing ℝ *ᵥ y) ≤ n :=
  (killing_self hy).trans_le (mod_cast rank_le_width _)
theorem hodgeNormSq_self_le_rank (hy : y ∈ D.domain) : D.hodgeNormSq y y ≤ n := by
  rw [D.hodgeNormSq_eq_neg_killing_cartanInvolution, D.cartanInvolution_mulVec_self]
  exact neg_killing_self_le hy
end HermitianDatum
end
end

-- Lib.Lie.Semisimple.Derivation
section
open Matrix
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {R : Type} [CommRing R] {M N : Matrix (Fin n) (Fin n) R}
theorem map_derivation_ad (L : LieLattice n) {K : Type*} [CommRing K] [Algebra K R]
    (d : Derivation K R R) (x : Fin n → R) : (L.ad R x).map d = L.ad R (d ∘ x) := by
  ext i j
  simp [ad_eq_sum, Matrix.sum_apply, mul_comm]
variable (L R) in
noncomputable def killingProj : Matrix (Fin n) (Fin n) R →ₗ[R] Fin n → R where
  toFun M := ∑ a, ⁅M *ᵥ Pi.single a 1, (L.killing R)⁻¹ *ᵥ Pi.single a 1⁆
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]
section Perfect
variable (perfect : IsUnit (L.killing R))
include perfect
theorem dotProduct_killing_killingProj (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    w ⬝ᵥ L.killing R *ᵥ L.killingProj R M = (L.ad R w * M).trace := by
  change _ = ∑ a, ⁅w, M.col a⁆ a
  simp [killingProj, mulVec_sum, dotProduct_sum, ← killing_assoc, mulVec_single_one M,
    (isUnit_iff_isUnit_det _).1 perfect, -mulVec_single]
theorem killingProj_ad (x : Fin n → R) : L.killingProj R (L.ad R x) = x :=
  eq_of_forall_killing_eq perfect fun w ↦ by
    rw [dotProduct_killing_killingProj perfect, dotProduct_killing_mulVec_eq_trace]
theorem killingProj_lie_ad (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    L.killingProj R ⁅M, L.ad R v⁆ = ⁅L.killingProj R M, v⁆ :=
  eq_of_forall_killing_eq perfect fun w ↦ by
    rw [dotProduct_killing_killingProj perfect, Ring.lie_def, ← trace_ad_lie_mul,
      ← dotProduct_killing_killingProj perfect, killing_assoc, killing_comm, killing_assoc]
theorem killingProj_lie_eq {v w : Fin n → R} (eq : L.ad R w = ⁅M, L.ad R v⁆) :
    ⁅L.killingProj R M, v⁆ = w := by
  rw [← killingProj_lie_ad perfect, ← eq, killingProj_ad perfect]
theorem exists_ad_eq {δ : Matrix (Fin n) (Fin n) R} {s} (spans : Submodule.span R s = ⊤)
    (leibniz : ∀ x ∈ s, ∀ y ∈ s, δ *ᵥ ⁅x, y⁆ = ⁅δ *ᵥ x, y⁆ + ⁅x, δ *ᵥ y⁆) :
    ∃ z, L.ad R z = δ := by
  have ext {A B : Matrix (Fin n) (Fin n) R} (agree : ∀ x ∈ s, A *ᵥ x = B *ᵥ x) : A = B :=
    toLin'.injective (LinearMap.ext_on spans agree)
  have commutator (x) (hx : x ∈ s) : L.ad R (δ *ᵥ x) = ⁅δ, L.ad R x⁆ := ext fun y hy ↦ by
    simp [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, leibniz x hx y hy]
  exact ⟨L.killingProj R δ, ext fun x hx ↦ killingProj_lie_eq perfect (commutator x hx)⟩
theorem sum_lie_lie_killing_inv_eq_self (x : Fin n → R) :
    ∑ a, ⁅⁅x, Pi.single a 1⁆, (L.killing R)⁻¹ *ᵥ Pi.single a 1⁆ = x :=
  killingProj_ad perfect x
theorem IsHom.killingProj_eq_mulVec {g : GL (Fin n) R} (hg : L.IsEndomorphism g.1)
    (conj : N * g = g * M) : L.killingProj R N = g.1 *ᵥ L.killingProj R M := by
  refine eq_of_forall_killing_eq perfect <|
    (mulVec_surjective_iff_isUnit.2 g.isUnit).forall.2 fun w ↦ ?_
  rw [hg.mulVec_dotProduct_killing _ _ g.isUnit, dotProduct_killing_killingProj perfect,
    dotProduct_killing_killingProj perfect]
  exact (SemiconjBy.mul_right (hg w) conj.symm).trace_eq g.isUnit
theorem comp_killingProj {S : Type} [CommRing S] (f : R →+* S) :
    f ∘ L.killingProj R M = L.killingProj S (M.map f) := by
  have inverse : (L.killing R)⁻¹.map f = (L.killing S)⁻¹ := by
    simpa [nonsing_inv_eq_ringInverse, map_killing] using perfect.map_ringInverse f.mapMatrix
  ext i
  simp [killingProj, lie_apply, ← inverse]
end Perfect
variable {K : Type} [Field K] [CharZero K] (hL : L.IsKilling)
include hL
theorem IsKilling.exists_ad_eq_applyFun {c} (hT : (L.ad K c).IsDiagonalizable) {φ : K → K}
    (additive : ∀ a ∈ spectrum K (L.ad K c), ∀ b ∈ spectrum K (L.ad K c),
      a + b ∈ spectrum K (L.ad K c) → φ (a + b) = φ a + φ b) :
    ∃ h, L.ad K h = (L.ad K c).applyFun φ := by
  set T := L.ad K c
  set D := T.applyFun φ
  have acts {a : K} {x} (eigen : T *ᵥ x = a • x) : D *ᵥ x = φ a • x :=
    applyFun_mulVec_of_mulVec_eq_smul eigen φ
  refine exists_ad_eq (hL.isUnit_killing K) (s := {x | ∃ a ∈ spectrum K T, T *ᵥ x = a • x})
    (hT.eq_top fun a ha _ eigen ↦ Submodule.subset_span ⟨a, ha, eigen⟩) ?_
  rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩
  have bracket : T *ᵥ ⁅x, y⁆ = (a + b) • ⁅x, y⁆ := lie_lie_eq_add_smul hx hy
  rw [acts hx, acts hy, acts bracket, smul_lie, lie_smul, ← add_smul]
  obtain zero | ne := eq_or_ne ⁅x, y⁆ 0
  · simp [zero]
  · rw [additive a ha b hb (mem_spectrum_iff_exists_mulVec_eq.2 ⟨_, ne, bracket⟩)]
end LieLattice
end

-- Lib.Lie.Grading.Basic
alias Up0467_inv_zpow' := inv_zpow'
section
open Matrix Polynomial
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) {K F : Type} [Field K] [Field F]
def degrees (h : Fin n → K) (S : Set ℤ) : Submodule K (Fin n → K) :=
  ⨆ k ∈ S, Module.End.eigenspace (L.ad K h).mulVecLin k
abbrev degreePart (h : Fin n → K) (k : ℤ) : Submodule K (Fin n → K) := L.degrees h {k}
abbrev IsGradingElement (h : Fin n → K) (S : Set ℤ := .univ) : Prop := L.degrees h S = ⊤
abbrev IsBoundedGrading (c : ℕ) (h : Fin n → K) : Prop := L.IsGradingElement h (.Icc (-c) c)
def degreeProj (h : Fin n → K) (k : ℤ) : Matrix (Fin n) (Fin n) K := (L.ad K h).eigenProj k
def cocharacters (V : Submodule K (Fin n → K)) : Set (Fin n → K) := {ν ∈ V | L.IsGradingElement ν}
variable {L} {c c' : ℕ} {h a b v : Fin n → K} {i j k : ℤ} {t : Kˣ}
  {A B : Matrix (Fin n) (Fin n) K} {V W : Submodule K (Fin n → K)} {S T U : Set ℤ}
theorem mem_degreePart : v ∈ L.degreePart h k ↔ ⁅h, v⁆ = (k : K) • v := by
  simp [degrees]
theorem mem_degreePart_zero : a ∈ L.degreePart h 0 ↔ ⁅h, a⁆ = 0 := by
  simp [mem_degreePart]
theorem degrees_le : L.degrees h S ≤ V ↔ ∀ k ∈ S, L.degreePart h k ≤ V := by
  simp [degrees]
theorem degrees_mono (le : S ⊆ T) : L.degrees h S ≤ L.degrees h T := biSup_mono le
theorem mem_degrees_of_subset (hv : v ∈ L.degrees h S)
    (le : S ⊆ T := by grind) : v ∈ L.degrees h T :=
  degrees_mono le hv
theorem mem_degrees_neg (hv : v ∈ L.degrees h S) (neg : ∀ i ∈ S, -i ∈ T := by grind) :
    v ∈ L.degrees (-h) T :=
  degrees_le.2 (fun i _ x hx ↦ mem_degrees_of_subset (S := {-i})
    (by simpa [mem_degreePart, -lie_skew] using hx)) hv
theorem apply_mem_of_mem_degrees {M : Type} [AddCommGroup M] [Module K M] {N : Submodule K M}
    (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] M) (ha : a ∈ L.degrees h S) (hb : b ∈ L.degrees h T)
    (homogeneous : ∀ j ∈ T, ∀ i ∈ S, ∀ a, ⁅h, a⁆ = (i : K) • a → ∀ b, ⁅h,
      b⁆ = (j : K) • b → B a b ∈ N) :
    B a b ∈ N := by
  suffices (L.degrees h S).map₂ B (L.degrees h T) ≤ N from this (Submodule.apply_mem_map₂ B ha hb)
  simpa [degrees, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right, Submodule.map₂_le]
theorem piBaseChange_degrees (F : Type) [Field F] [Algebra K F] :
    (L.degrees h S).piBaseChange F = L.degrees (algebraMap K F ∘ h) S := by
  have eq_ker {R : Type} [Field R] (h : Fin n → R) :
      L.degrees h S = ⨆ k ∈ S, (L.ad R h - (k : R) • 1).mulVecLin.ker := by
    simp [degrees, Module.End.eigenspace_def, Module.End.one_eq_id]
  simp only [eq_ker, Submodule.gc_piBaseChange.l_iSup₂, Submodule.piBaseChange_ker, ← map_ad]
  simp [Matrix.map_sub, Matrix.map_smul']
theorem comp_mem_degrees_iff (φ : K →+* F) : φ ∘ v ∈ L.degrees (φ ∘ h) S ↔ v ∈ L.degrees h S := by
  let := φ.toAlgebra
  rw [← φ.algebraMap_toAlgebra, ← piBaseChange_degrees,
    Submodule.algebraMap_comp_mem_piBaseChange_iff]
theorem isGradingElement_comp_iff (φ : K →+* F) :
    L.IsGradingElement (φ ∘ h) S ↔ L.IsGradingElement h S := by
  let := φ.toAlgebra
  have eq : L.degrees (φ ∘ h) S = (L.degrees h S).piBaseChange F := (piBaseChange_degrees F).symm
  simpa [IsGradingElement, eq] using
    Submodule.piBaseChange_le_piBaseChange_iff (L := F) (V := ⊤) (W := L.degrees h S)
theorem lie_mem_degrees (ha : a ∈ L.degrees h S) (hb : b ∈ L.degrees h T)
    (add : ∀ i ∈ S, ∀ j ∈ T, i + j ∈ U := by grind) : ⁅a, b⁆ ∈ L.degrees h U := by
  refine apply_mem_of_mem_degrees (M := Fin n → K) (LieAlgebra.ad K (Fin n → K)) ha hb
    fun j _ i _ a ha b hb ↦ ?_
  have degree : ⁅a, b⁆ ∈ L.degreePart h (i + j) := by
    rw [mem_degreePart, lie_lie_eq_add_smul ha hb, Int.cast_add]
  exact mem_degrees_of_subset degree
theorem lie_sub_smul_mem_degrees (hv : v ∈ L.degrees h S) (i : ℤ)
    (other : S \ {i} ⊆ T := by grind) :
    ⁅h, v⁆ - (i : K) • v ∈ L.degrees h T := by
  let A := (L.ad K h).mulVecLin - (i : K) • LinearMap.id
  suffices L.degrees h S ≤ (L.degrees h T).comap A from this hv
  refine degrees_le.2 fun j _ x hx ↦ ?_
  have image : A x = (j - i : K) • x := by simp [A, mem_degreePart.1 hx, sub_smul]
  rw [Submodule.mem_comap, image]
  obtain rfl | ne := eq_or_ne j i
  · simp
  · exact Submodule.smul_mem _ _ (mem_degrees_of_subset hx)
theorem mulVec_mem_degrees {m : ℕ} {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) K} {h'}
    (intertwines : α * L.ad K h = L'.ad K h' * α) (hv : v ∈ L.degrees h S) :
    α *ᵥ v ∈ L'.degrees h' S := by
  suffices L.degrees h S ≤ (L'.degrees h' S).comap α.mulVecLin from this hv
  refine degrees_le.2 fun k _ x hx ↦ mem_degrees_of_subset (S := {k}) (mem_degreePart.2 ?_)
  simpa [← mulVec_mulVec, mem_degreePart.1 hx, mulVec_smul] using congr($intertwines *ᵥ x).symm
theorem IsHom.mulVec_mem_degrees {m : ℕ} {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) K}
    (hα : L.IsHom L' α) (hv : v ∈ L.degrees h S) : α *ᵥ v ∈ L'.degrees (α *ᵥ h) S :=
  L.mulVec_mem_degrees (hα h) hv
theorem map_degrees {g : GL (Fin n) K} (hg : g ∈ L.autGroup K) :
    (L.degrees h S).map g.1.mulVecLin = L.degrees (g.1 *ᵥ h) S :=
  (Submodule.map_le_iff_le_comap.2 fun _ ↦ IsHom.mulVec_mem_degrees hg).antisymm fun x hx ↦
    ⟨g⁻¹.1 *ᵥ x, by simpa using IsHom.mulVec_mem_degrees (inv_mem hg) hx, by simp⟩
theorem isGradingElement_iff_isDiagonalizable :
    L.IsGradingElement h S ↔ (L.ad K h).IsDiagonalizable ((↑) '' S) := by
  rw [IsDiagonalizable, iSup_image, IsGradingElement, degrees]
theorem isGradingElement_of_ad_eq {P : GL (Fin n) K} {w : Fin n → ℤ}
    (eq : L.ad K h = conjDiagonal P (w ·)) (mem : ∀ i, w i ∈ S) : L.IsGradingElement h S := by
  rw [isGradingElement_iff_isDiagonalizable, eq]
  exact isDiagonalizable_conjDiagonal P _ _ fun i ↦ ⟨w i, mem i, rfl⟩
theorem exists_eq_intCast_of_mem_degrees {c : K} (mem : v ∈ L.degrees h S)
    (ne : v ≠ 0) (eigen : ⁅h, v⁆ = c • v) : ∃ k : ℤ, c = k := by
  obtain ⟨k, -, rfl⟩ : c ∈ (↑) '' S := mem_of_mem_biSup_eigenspace (by rwa [iSup_image]) ne eigen
  exact ⟨k, rfl⟩
namespace IsGradingElement
variable (graded : L.IsGradingElement h S)
include graded
theorem mem_degrees (v : Fin n → K) (le : S ⊆ T := by grind) : v ∈ L.degrees h T :=
  degrees_mono le (graded.ge trivial)
theorem univ : L.IsGradingElement h := top_unique fun v _ ↦ graded.mem_degrees v
theorem mem_cocharacters (mem : h ∈ V) : h ∈ L.cocharacters V := ⟨mem, graded.univ⟩
theorem neg (symm : ∀ i ∈ S, -i ∈ S := by grind) : L.IsGradingElement (-h) S :=
  top_unique fun _ hv ↦ mem_degrees_neg (graded.ge hv) symm
theorem map {L' : LieLattice n} {g : GL (Fin n) K} (hg : L.IsHom L' g.1) :
    L'.IsGradingElement (g.1 *ᵥ h) S := top_unique fun x _ ↦ by
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit x
  exact hg.mulVec_mem_degrees (graded.ge trivial)
theorem comp (φ : K →+* F) : L.IsGradingElement (φ ∘ h) S := (isGradingElement_comp_iff φ).2 graded
theorem matrix_ext (eq : ∀ k ∈ S, ∀ v ∈ L.degreePart h k, A *ᵥ v = B *ᵥ v) : A = B := by
  have le : L.degrees h S ≤ A.mulVecLin.eqLocus B.mulVecLin := degrees_le.2 eq
  exact ext_iff_mulVec.2 fun v => le (graded.ge trivial)
theorem isDiagonalizable : (L.ad K h).IsDiagonalizable ((↑) '' S) :=
  isGradingElement_iff_isDiagonalizable.1 graded
theorem isSemisimple_ad : Module.End.IsSemisimple (L.ad K h).mulVecLin :=
  graded.isDiagonalizable.isSemisimple
theorem exists_isBoundedGrading : ∃ c, L.IsBoundedGrading c h := by
  obtain ⟨P, d, eq⟩ := graded.isDiagonalizable.exists_eq_conjDiagonal
  have integer (i) : ∃ k ∈ S, k = d i := graded.isDiagonalizable.spectrum_subset (by simp [eq])
  choose w _ w_eq using integer
  obtain rfl := funext w_eq
  obtain ⟨c, le⟩ : ∃ c, ∀ i, (w i).natAbs ≤ c := Finite.exists_le _
  exact ⟨c, isGradingElement_of_ad_eq eq (by grind)⟩
theorem exists_eq_intCast {c : K} : v ≠ 0 → ⁅h, v⁆ = c • v → ∃ k : ℤ, c = k :=
  exists_eq_intCast_of_mem_degrees (graded.ge trivial)
theorem degreeProj_mulVec_mem (k : ℤ) (v : Fin n → K) :
    L.degreeProj h k *ᵥ v ∈ L.degreePart h k :=
  mem_degreePart.2 (graded.isDiagonalizable.mulVec_eigenProj_mulVec k v)
theorem map_eq (φ : K →+* F) {f : ℤ → K} {A B}
    (hA : ∀ k, ∀ v ∈ L.degreePart h k, A *ᵥ v = f k • v)
    (hB : ∀ k, ∀ v ∈ L.degreePart (φ ∘ h) k, B *ᵥ v = φ (f k) • v) : A.map φ = B := by
  let := φ.toAlgebra
  refine (graded.comp φ).matrix_ext fun k _ v hv ↦ ?_
  have acts : A.map φ *ᵥ v = (f k • 1 : Matrix _ _ K).map φ *ᵥ v :=
    Submodule.map_mulVec_eq_of_mem_piBaseChange (by simpa [smul_mulVec] using hA k)
      ((piBaseChange_degrees F).ge hv)
  simpa [hB k v hv, Matrix.map_smul', smul_mulVec] using acts
end IsGradingElement
theorem IsBoundedGrading.mono (grading : L.IsBoundedGrading c h) (le : c ≤ c') :
    L.IsBoundedGrading c' h :=
  top_unique fun v _ ↦ grading.mem_degrees v
theorem degreeProj_mem_adjoin : L.degreeProj h i ∈ Algebra.adjoin K {L.ad K h} :=
  applyFun_mem_adjoin _ _
theorem self_mem_degreePart_zero : h ∈ L.degreePart h 0 := mem_degreePart_zero.2 (lie_self h)
variable [CharZero K]
theorem killing_eq_zero_of_mem_degrees (ha : a ∈ L.degrees h S) (hb : b ∈ L.degrees h T)
    (ne : ∀ j ∈ S, ∀ k ∈ T, j + k ≠ 0 := by grind) : a ⬝ᵥ L.killing K *ᵥ b = 0 := by
  rw [← toBilin'_apply', ← Submodule.mem_bot K]
  refine apply_mem_of_mem_degrees _ ha hb fun k hk j hj a ha b hb ↦ ?_
  simpa [toBilin'_apply'] using killing_eq_zero_of_eigen ha hb (mod_cast ne j hj k hk)
theorem disjoint_degrees
    (disjoint : Disjoint S T := by grind) : Disjoint (L.degrees h S) (L.degrees h T) :=
  ((Module.End.eigenspaces_iSupIndep (L.ad K h).mulVecLin).comp
    Int.cast_injective).disjoint_biSup_biSup disjoint
theorem eq_zero_of_mem_degrees (hv : v ∈ L.degrees h S) (hv' : v ∈ L.degrees h T)
    (disjoint : Disjoint S T := by grind) : v = 0 :=
  (disjoint_degrees disjoint).le_bot ⟨hv, hv'⟩
theorem IsGradingElement.lie_eq_zero (graded : L.IsGradingElement h U) (ha : a ∈ L.degrees h S)
    (hb : b ∈ L.degrees h T) (outside : ∀ i ∈ S, ∀ j ∈ T, i + j ∉ U := by grind) : ⁅a, b⁆ = 0 :=
  eq_zero_of_mem_degrees (lie_mem_degrees (U := Uᶜ) ha hb outside) (graded.ge trivial)
theorem isGradingElement_iff_aeval_eq_zero : L.IsGradingElement h (.Icc i j) ↔
    aeval (L.ad K h) (∏ k ∈ Finset.Icc i j, (X - C k : ℤ[X])) = 0 :=
  isGradingElement_iff_isDiagonalizable.trans isDiagonalizable_iff_aeval_eq_zero
theorem isBoundedGrading_one_iff : L.IsBoundedGrading 1 h ↔ L.ad K h ^ 3 = L.ad K h :=
  isGradingElement_iff_isDiagonalizable.trans isDiagonalizable_iff_pow_three
theorem degreeProj_mulVec (hv : v ∈ L.degreePart h j) (k : ℤ) :
    L.degreeProj h k *ᵥ v = if j = k then v else 0 := by
  classical
  simp only [degreeProj, eigenProj_mulVec_of_mulVec_eq (mem_degreePart.1 hv), Int.cast_inj]
theorem degreeProj_mulVec_eq_zero (hv : v ∈ L.degrees h S) (notMem : k ∉ S) :
    L.degreeProj h k *ᵥ v = 0 := by
  suffices L.degrees h S ≤ (L.degreeProj h k).mulVecLin.ker from this hv
  exact degrees_le.2 fun j hj x hx => by simp [degreeProj_mulVec hx, ne_of_mem_of_not_mem hj notMem]
theorem IsGradingElement.map_degreeProj [CharZero F] (graded : L.IsGradingElement h S)
    (φ : K →+* F) (k : ℤ) : (L.degreeProj h k).map φ = L.degreeProj (φ ∘ h) k :=
  graded.map_eq φ (f := fun j ↦ if j = k then 1 else 0)
    (fun _ _ hv ↦ by simp [degreeProj_mulVec hv]) fun _ _ hv ↦ by simp [degreeProj_mulVec hv]
theorem IsGradingElement.exists_monoidHom (graded : L.IsGradingElement h) :
    ∃ φ : Kˣ →* GL (Fin n) K,
      ∀ (t : Kˣ) (k : ℤ), ∀ v ∈ L.degreePart h k, (φ t).1 *ᵥ v = t.1 ^ k • v := by
  let A (t : Kˣ) := (L.ad K h).applyFun (Function.extend ((↑) : ℤ → K) (t.1 ^ ·) 1)
  have acts (t k v) (hv : v ∈ L.degreePart h k) : A t *ᵥ v = t.1 ^ k • v := by
    rw [applyFun_mulVec_of_mulVec_eq_smul (mem_degreePart.1 hv), Int.cast_injective.extend_apply]
  have one : A 1 = 1 := graded.matrix_ext fun k _ v hv ↦ by simp [acts _ k v hv]
  have mul (t t') : A (t * t') = A t * A t' := graded.matrix_ext fun k _ v hv ↦ by
    simp [← mulVec_mulVec, acts _ k v hv, mulVec_smul, mul_zpow, smul_smul, mul_comm]
  exact ⟨MonoidHom.toHomUnits ⟨⟨A, one⟩, mul⟩, acts⟩
variable (L) in
open Classical in
def gradingCocharacter (h : Fin n → K) : Kˣ →* GL (Fin n) K :=
  if graded : L.IsGradingElement h then graded.exists_monoidHom.choose else 1
theorem gradingCocharacter_mulVec (graded : L.IsGradingElement h S) (hv : v ∈ L.degreePart h k) :
    (L.gradingCocharacter h t).1 *ᵥ v = t.1 ^ k • v := by
  rw [gradingCocharacter, dite_eq_left graded.univ,
    graded.univ.exists_monoidHom.choose_spec t k v hv]
theorem gradingCocharacter_mulVec_eq_self (graded : L.IsGradingElement h S)
    (commute : ⁅h, v⁆ = 0) : (L.gradingCocharacter h t).1 *ᵥ v = v := by
  simpa using gradingCocharacter_mulVec graded (mem_degreePart_zero.2 commute)
theorem gradingCocharacter_mem_autGroup (graded : L.IsGradingElement h S) :
    L.gradingCocharacter h t ∈ L.autGroup K := by
  let g := (L.gradingCocharacter h t).1
  let left := LinearMap.mulLeft K g ∘ₗ L.ad K
  let right := LinearMap.mulRight K g ∘ₗ L.ad K ∘ₗ g.mulVecLin
  suffices L.degrees h S ≤ left.eqLocus right from fun x ↦ this (graded.ge trivial)
  refine degrees_le.2 fun i _ x hx ↦ graded.matrix_ext fun j _ y hy ↦ ?_
  suffices g *ᵥ ⁅x, y⁆ = ⁅g *ᵥ x, g *ᵥ y⁆ by simpa [left, right, ← mulVec_mulVec]
  have degree : ⁅x, y⁆ ∈ L.degreePart h (i + j) := lie_mem_degrees hx hy
  rw [gradingCocharacter_mulVec graded degree, gradingCocharacter_mulVec graded hx,
    gradingCocharacter_mulVec graded hy, smul_lie, lie_smul, smul_smul, zpow_add₀ t.ne_zero]
theorem mul_gradingCocharacter {h'} (graded : L.IsGradingElement h S)
    (graded' : L.IsGradingElement h' S) (intertwines : A * L.ad K h = L.ad K h' * A) :
    A * L.gradingCocharacter h t = L.gradingCocharacter h' t * A :=
  graded.matrix_ext fun k _ v hv ↦ by
    simp only [← mulVec_mulVec, gradingCocharacter_mulVec graded hv, mulVec_smul,
      gradingCocharacter_mulVec graded' (mulVec_mem_degrees intertwines hv)]
theorem conj_gradingCocharacter (graded : L.IsGradingElement h S) {g : GL (Fin n) K}
    (hg : g ∈ L.autGroup K) (t : Kˣ) :
    g * L.gradingCocharacter h t * g⁻¹ = L.gradingCocharacter (g.1 *ᵥ h) t :=
  mul_inv_eq_of_eq_mul (Units.ext (mul_gradingCocharacter graded (graded.map hg) (hg h)))
theorem gradingCocharacter_neg (graded : L.IsGradingElement h S) :
    L.gradingCocharacter (-h) t = L.gradingCocharacter h t⁻¹ :=
  Units.ext <| graded.matrix_ext fun k _ v hv ↦ by
    rw [gradingCocharacter_mulVec graded hv,
      gradingCocharacter_mulVec (k := -k) graded.univ.neg (mem_degrees_neg hv),
      Units.val_inv_eq_inv_val, Up0467_inv_zpow']
theorem IsBoundedGrading.sum_degreeProj_mulVec (grading : L.IsBoundedGrading c h) (v : Fin n → K) :
    ∑ k ∈ Finset.Icc (-c : ℤ) c, L.degreeProj h k *ᵥ v = v := by
  have sum : ∑ k ∈ Finset.Icc (-c : ℤ) c, L.degreeProj h k = 1 := grading.matrix_ext
    fun k hk v hv ↦ by simp [sum_mulVec, degreeProj_mulVec hv, Finset.mem_Icc.2 hk]
  rw [← sum_mulVec, sum, one_mulVec]
namespace IsGradingElement
variable (grading : L.IsGradingElement h U)
include grading
theorem mem_of_mem_degreePart (ne : v ≠ 0) (degree : v ∈ L.degreePart h j) : j ∈ U :=
  by_contra fun _ ↦ ne (eq_zero_of_mem_degrees degree (grading.ge trivial))
theorem commute_gradingCocharacter {A} (commute : Commute A (L.ad K h)) :
    Commute A (L.gradingCocharacter h t).1 :=
  mul_gradingCocharacter grading grading commute
theorem le_of_forall_mem_degreePart (stable : ∀ y ∈ V, ⁅h, y⁆ ∈ V)
    (homogeneous : ∀ j, ∀ y ∈ V, y ∈ L.degreePart h j → y ∈ W) : V ≤ W := fun y hy => by
  rw [← grading.exists_isBoundedGrading.choose_spec.sum_degreeProj_mulVec y]
  exact sum_mem fun j _ => homogeneous j _ (applyFun_mulVec_mem_of_invariant stable _ hy)
    (grading.degreeProj_mulVec_mem j y)
theorem map_gradingCocharacter [CharZero F] (φ : K →+* F) (t : Kˣ) :
    GeneralLinearGroup.map φ (L.gradingCocharacter h t) =
      L.gradingCocharacter (φ ∘ h) (Units.map φ t) :=
  Units.ext <| grading.map_eq φ (fun _ _ ↦ gradingCocharacter_mulVec grading)
    fun _ _ hv ↦ by simp [gradingCocharacter_mulVec (grading.comp φ) hv]
end IsGradingElement
end LieLattice
end
end

-- Lib.Lie.Lattice.Basic
section
open Matrix Submodule
noncomputable section
namespace LieLattice
variable {n m : ℕ} (L : LieLattice n)
theorem killingForm_eq {L : LieLattice n} {R : Type} [CommRing R] (x y : Fin n → R) :
    killingForm R _ x y = x ⬝ᵥ L.killing R *ᵥ y := by
  rw [dotProduct_killing_mulVec_eq_trace, ← trace_toLin'_eq, toLin'_mul]
  rfl
abbrev ofLinearIndependent {𝔤 : Type} [LieRing 𝔤] {b : Fin n → 𝔤}
    (independent : LinearIndependent ℤ b) {c : Fin n → Matrix (Fin n) (Fin n) ℤ}
    (bracket : ∀ i j, ⁅b i, b j⁆ = ∑ k, c i k j • b k) : LieLattice n :=
  let f := Fintype.linearCombination ℤ b
  have injective : Function.Injective f := independent.fintypeLinearCombination_injective
  have column (i j) : f ((c i).col j) = ⁅b i, b j⁆ := (bracket i j).symm
  have acts (i y) : f (c i *ᵥ y) = ⁅b i, f y⁆ := by
    simp only [mulVec_eq_sum, op_smul_eq_smul, map_sum, map_smul]
    simp [f, Fintype.linearCombination_apply, lie_sum, bracket, -zsmul_eq_mul]
  have alt (i j) : (c i).col j = -(c j).col i :=
    injective (by rw [map_neg, column, column, lie_skew])
  { c
    alt i j := congrFun (alt i j)
    jac i j := ext_iff_mulVec.2 fun y ↦ injective <|
      calc _ = ⁅⁅b i, b j⁆, f y⁆ := by
            simp only [sub_mulVec, ← mulVec_mulVec, map_sub, acts, lie_lie]
        _ = _ := by
            simp only [bracket, sum_lie, zsmul_lie, sum_mulVec, smul_mulVec, map_sum, map_smul,
              acts] }
def centroid (R : Type) [CommRing R] : Subalgebra R (Matrix (Fin n) (Fin n) R) :=
  Subalgebra.centralizer R (Set.range (L.ad R))
variable {L}
theorem IsHom.isSubalgebra_map {L' : LieLattice m} {R : Type} [CommRing R]
    {φ : Matrix (Fin m) (Fin n) R}
    (hφ : L.IsHom L' φ) {U : Submodule R (Fin n → R)} (hU : U.IsSubalgebra) :
    (U.map φ.mulVecLin).IsSubalgebra :=
  lie_le_iff.1 ((hφ.bracket_map U U).trans_le (Submodule.map_mono (lie_le_iff.2 hU)))
section WeightOne
variable {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ} {y : Fin n → ℝ}
  (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x) (square : ρ y * ρ y = (-1 / 4 : ℝ) • 1)
include lie square
theorem map_cartanInvolution_mulVec (x : Fin n → ℝ) :
    ρ (L.cartanInvolution y *ᵥ x) = (-4 : ℝ) • (ρ y * ρ x * ρ y) := by
  simp only [cartanInvolution_mulVec_eq, map_add, map_smul, lie, mul_sub, sub_mul, ← mul_assoc,
    mul_assoc _ (ρ y) (ρ y), square, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  module
theorem transpose_map_mul {E : Matrix κ κ ℝ} (skew : ∀ x, (ρ x)ᵀ * E = -(E * ρ x)) (x : Fin n → ℝ) :
    (ρ x)ᵀ * (E * ρ y) = E * ρ y * -ρ (L.cartanInvolution y *ᵥ x) := by
  rw [map_cartanInvolution_mulVec lie square]
  norm_num [← mul_assoc, skew, mul_assoc _ (ρ y) (ρ y), square, smul_smul]
end WeightOne
section Centroid
variable {R R' : Type} [CommRing R] [CommRing R']
theorem commute_ad_of_mem_centroid {e : Matrix (Fin n) (Fin n) R} (central : e ∈ L.centroid R)
    (x : Fin n → R) : Commute (L.ad R x) e :=
  central _ ⟨x, rfl⟩
theorem mem_centroid_iff {e : Matrix (Fin n) (Fin n) R} :
    e ∈ L.centroid R ↔ ∀ i, (L.c i).map (↑) * e = e * (L.c i).map (↑) := by
  refine ⟨fun he i => he _ ⟨Pi.single i 1, L.ad_single i⟩, ?_⟩
  rintro basis _ ⟨x, rfl⟩
  simp only [ad_eq_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, basis]
theorem map_mem_centroid {e : Matrix (Fin n) (Fin n) R} (central : e ∈ L.centroid R)
    (f : R →+* R') : e.map f ∈ L.centroid R' :=
  mem_centroid_iff.2 fun i ↦ by
    simpa [Function.comp_def] using (have eqStep1 := mem_centroid_iff.1 central i; congr((($eqStep1)).map f))
theorem ad_mulVec_of_mem_centroid {e : Matrix (Fin n) (Fin n) R} (central : e ∈ L.centroid R)
    (x : Fin n → R) : L.ad R (e *ᵥ x) = e * L.ad R x :=
  ext_iff_mulVec.2 fun z ↦ by
    simpa [← mulVec_mulVec, ← mulVec_neg] using
      (have eqStep1 := (commute_ad_of_mem_centroid central z).eq; congr(-(($eqStep1) *ᵥ x)))
theorem proj_mem_centroid {K : Type} [Field K] {U : Submodule K (Fin n → K)} (ideal : U.IsIdeal) :
    L.proj U ∈ L.centroid K :=
  Set.forall_mem_range.2 fun x ↦ commute_ad_proj (ideal.mem_normalizer x)
theorem isHom_of_mem_centroid_of_isIdempotentElem {e : Matrix (Fin n) (Fin n) R}
    (central : e ∈ L.centroid R) (idem : IsIdempotentElem e) : L.IsHom L e := fun x ↦ by
  rw [ad_mulVec_of_mem_centroid central, mul_assoc, (commute_ad_of_mem_centroid central x).eq,
    idem.mul_self_mul]
structure IsDirectFactor (L : LieLattice n) (L' : LieLattice m)
    (π : Matrix (Fin m) (Fin n) R) (φ : Matrix (Fin n) (Fin m) R) : Prop where
  isHom : L.IsHom L' π
  mul_eq_one : π * φ = 1
  mem_centroid : φ * π ∈ L.centroid R
namespace IsDirectFactor
variable {L' : LieLattice m} {φ : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R}
theorem of_ad_mul (hom : L.IsHom L' π) (one : π * φ = 1)
    (acts : ∀ x, L.ad R x * φ = φ * L'.ad R (π *ᵥ x)) : L.IsDirectFactor L' π φ :=
  ⟨hom, one, Set.forall_mem_range.2 fun x ↦ by
    rw [← Matrix.mul_assoc, acts, Matrix.mul_assoc, ← hom, Matrix.mul_assoc]⟩
variable (h : L.IsDirectFactor L' π φ)
include h
theorem map (f : R →+* R') : L.IsDirectFactor L' (π.map f) (φ.map f) where
  isHom := h.isHom.map f
  mul_eq_one := by simp [← Matrix.map_mul, h.mul_eq_one]
  mem_centroid := by simpa only [Matrix.map_mul] using map_mem_centroid h.mem_centroid f
theorem surjective : Function.Surjective π.mulVec :=
  mulVec_surjective_iff_exists_right_inverse.2 ⟨φ, h.mul_eq_one⟩
theorem dim_le [Nontrivial R] : m ≤ n := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := π.mulVecLin) h.surjective
theorem ad_mul (x : Fin n → R) : L.ad R x * φ = φ * L'.ad R (π *ᵥ x) := by
  simpa [Matrix.mul_assoc, h.isHom x, h.mul_eq_one] using
    (have eqStep1 := (commute_ad_of_mem_centroid h.mem_centroid x).eq; congr(($eqStep1) * φ))
theorem lie_mulVec (x z) : ⁅x, φ *ᵥ z⁆ = φ *ᵥ ⁅π *ᵥ x, z⁆ := by
  simpa only [← mulVec_mulVec, ad_mulVec] using (have eqStep1 := h.ad_mul x; congr(($eqStep1) *ᵥ z))
theorem isHom_inclusion : L'.IsHom L φ := fun z ↦ by
  rw [h.ad_mul, mulVec_mulVec, h.mul_eq_one, one_mulVec]
theorem ad_inclusion (x : Fin m → R) : L.ad R (φ *ᵥ x) = φ * L'.ad R x * π := by
  simpa [Matrix.mul_assoc, h.isHom _, h.mul_eq_one] using
    ad_mulVec_of_mem_centroid h.mem_centroid (φ *ᵥ x)
theorem trans {k : ℕ} {L'' : LieLattice k} {π' : Matrix (Fin k) (Fin m) R}
    {φ' : Matrix (Fin m) (Fin k) R} (h' : L'.IsDirectFactor L'' π' φ') :
    L.IsDirectFactor L'' (π' * π) (φ * φ') :=
  of_ad_mul (h'.isHom.mul h.isHom)
    (by simp [Matrix.mul_assoc, ← Matrix.mul_assoc π, h.mul_eq_one, h'.mul_eq_one]) fun x ↦ by
      rw [← Matrix.mul_assoc, h.ad_mul, Matrix.mul_assoc, h'.ad_mul, Matrix.mul_assoc,
        mulVec_mulVec]
theorem isEndomorphism_extension {a : Matrix (Fin m) (Fin m) R} (hom : L'.IsEndomorphism a) :
    L.IsEndomorphism (φ * a * π + (1 - φ * π)) := by
  have factor := (h.isHom_inclusion.mul hom).mul h.isHom
  have other : L.IsEndomorphism (1 - φ * π) :=
    isHom_of_mem_centroid_of_isIdempotentElem (sub_mem (one_mem _) h.mem_centroid) <|
      .one_sub (by simp [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc π, h.mul_eq_one])
  have right (x u) : ⁅(1 - φ * π) *ᵥ x, φ *ᵥ u⁆ = 0 := by
    simp [h.lie_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, h.mul_eq_one]
  have left (x u) : ⁅φ *ᵥ u, (1 - φ * π) *ᵥ x⁆ = 0 := lie_eq_zero_comm.1 (right x u)
  refine isHom_iff_mulVec.2 fun x y ↦ ?_
  simp only [add_mulVec, factor.mulVec_lie, other.mulVec_lie, add_lie, lie_add]
  simp only [← mulVec_mulVec, left, right, add_zero, zero_add]
theorem transpose_mul_killing : φᵀ * L.killing R = L'.killing R * π := by
  refine ext_dotProduct_mulVec fun x z ↦ ?_
  calc _ = (φ * L'.ad R x * π * L.ad R z).trace := by
        rw [← h.ad_inclusion, ← dotProduct_killing_mulVec_eq_trace, ← mulVec_mulVec,
          dotProduct_mulVec, vecMul_transpose]
    _ = (L'.ad R x * L'.ad R (π *ᵥ z)).trace := by
        simp [Matrix.mul_assoc, trace_mul_comm φ, h.ad_mul, ← Matrix.mul_assoc π, h.mul_eq_one]
    _ = _ := by rw [← dotProduct_killing_mulVec_eq_trace, mulVec_mulVec]
theorem transpose_mul_killing_mul {α : Type} {U : Matrix (Fin n) α R} (fixed : φ * π * U = U) :
    (π * U)ᵀ * L'.killing R * π = Uᵀ * L.killing R := by
  conv_rhs => rw [← fixed]
  simp only [transpose_mul, Matrix.mul_assoc, h.transpose_mul_killing]
end IsDirectFactor
end Centroid
theorem exists_isHom_of_intCast {R : Type} [CommRing R] {P : Matrix (Fin n) (Fin m) R}
    (independent : LinearIndependent ℤ P.col) {c : Fin m → Matrix (Fin m) (Fin m) ℤ}
    (table : ∀ i, P * (c i).map ((↑) : ℤ → R) = L.ad R (P.col i) * P) :
    ∃ L' : LieLattice m, L'.c = c ∧ L'.IsHom L P := by
  have bracket (i j) : ⁅P.col i, P.col j⁆ = ∑ k, c i k j • P.col k := by
    ext k
    refine (have eqStep1 := table i; congr(($eqStep1) k j)).symm.trans ?_
    simp [Matrix.mul_apply, mul_comm]
  exact ⟨ofLinearIndependent independent bracket, rfl, isHom_iff_forall_col.2 table⟩
variable {σ : GrowthScale} {s : ℕ}
theorem SizeLE.killing_apply_mem_smallPolyValues (size : L.SizeLE (σ s)) {R : Type} [CommRing R]
    {S : Set R} (i j : Fin n) : L.killing R i j ∈ Size.smallPolyValues (σ (s + 3)) S := by
  unfold killing
  (focus have := (size.natAbs_le); have := (size.dim_le); open Size in ((try unfold smallPolysOver at *); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; (with_reducible apply intCast_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; (with_reducible apply natAbs_le_iff_norm_le.2); (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply norm_sum_le_size); (try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
theorem SizeLE.natAbs_ad_le (hL : L.SizeLE (σ s)) {x : Fin n → ℤ} (hx : ∀ i, (x i).natAbs ≤ σ s)
    (i j : Fin n) : (L.ad ℤ x i j).natAbs ≤ σ (s + 2) := by
  simp only [ad_apply, Int.cast_id]
  (focus have := (hL.dim_le); have := (hL.natAbs_le); have := (hx); open Size in ((try unfold smallPolysOver at *); (with_reducible apply natAbs_le_iff_norm_le.2); (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
theorem SizeLE.natAbs_lie_le (hL : L.SizeLE (σ s)) {x y : Fin n → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ σ s) (hy : ∀ i, (y i).natAbs ≤ σ s) (k : Fin n) :
    (⁅x, y⁆ k).natAbs ≤ σ (s + 4) := by
  change (∑ j, L.ad ℤ x k j * y j).natAbs ≤ _
  (focus have := (hL.dim_le); have := (hL.natAbs_ad_le hx); have := (hy); open Size in ((try unfold smallPolysOver at *); (with_reducible apply natAbs_le_iff_norm_le.2); (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
end LieLattice
end
end

-- Lib.Hermitian.BoundedDomain.Chart
section
open Matrix Complex
noncomputable section
section
namespace LieLattice
end LieLattice
open LieLattice
variable {n : ℕ} (L : LieLattice n)
def HermitianDatum.hodgeCocharacter : (Fin n → ℝ) →L[ℝ] Fin n → ℂ :=
  -I • .piMap fun _ ↦ ofRealCLM
theorem HermitianDatum.hodgeCocharacter_apply (y : Fin n → ℝ) :
    HermitianDatum.hodgeCocharacter y = -I • ofReal ∘ y := rfl
open HermitianDatum (hodgeCocharacter)
abbrev LieLattice.pMinus (y : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) := Cocharacter.tangent (hodgeCocharacter y)
abbrev LieLattice.hodgeFiltration (y : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) :=
  Cocharacter.filtrationZero (hodgeCocharacter y)
def LieLattice.hodgeProj {R : Type} [CommRing R] [Algebra ℂ R] (μ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (2⁻¹ : ℂ) • (L.ad R μ * (L.ad R μ - 1))
def LieLattice.projMinus (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := L.hodgeProj (hodgeCocharacter y)
def LieLattice.harishChandraCoord (x y : Fin n → ℝ) : Fin n → ℂ :=
  Cocharacter.harishChandraCoord (hodgeCocharacter x) (hodgeCocharacter y)
end
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
def pPlus (y : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) := Cocharacter.tangent (-hodgeCocharacter y)
structure IsTranslate (g : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℝ) : Prop where
  mem_right : y ∈ D.domain
  pPlus_eq : D.pPlus y = (D.pPlus x).map g.mulVecLin
  mem_left : x ∈ D.domain
abbrev IsHolomorphicMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : E → Fin n → ℝ) (s : Set E) : Prop :=
  ChartedSet.IsHolomorphicMap D.domain D.harishChandraCoord β s
abbrev IsHolomorphic (f : (Fin n → ℝ) → ℂ) :
    Prop := ChartedSet.IsHolomorphic D.domain D.harishChandraCoord f
structure Chart extends ChartedSet.Chart D.domain D.harishChandraCoord D.dim where
  basis : Matrix (Fin n) (Fin D.dim) ℂ
  injective : Function.Injective basis.mulVec
  range_basis : basis.mulVecLin.range = D.pMinus D.base
  basis_mulVec_harishChandraCoord {x} : x ∈ D.domain →
    basis *ᵥ coord x = D.harishChandraCoord D.base x
end HermitianDatum
end
end

-- Lib.Lie.Grading.Commuting
section
open Matrix Submodule
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {F : Type} [Field F]
theorem exists_forall_ad_eq_conjDiagonal {τ : Type} {S : Set ℤ} {g : τ → Fin n → F}
    (commute : ∀ t t', ⁅g t, g t'⁆ = 0) (graded : ∀ t, L.IsGradingElement (g t) S) :
    ∃ (P : GL (Fin n) F) (w : Fin n → τ → ℤ),
      (∀ i t, w i t ∈ S) ∧ ∀ t, L.ad F (g t) = conjDiagonal P (w · t) :=
  exists_forall_eq_conjDiagonal_intCast (commute_ad_of_lie_eq_zero <| commute · ·)
    (graded · |>.isDiagonalizable)
theorem ad_sum_smul_eq_conjDiagonal {ι : Type} [Fintype ι] {g d : ι → Fin n → F} {P}
    (eq : ∀ i, L.ad F (g i) = conjDiagonal P (d i)) (c : ι → F) :
    L.ad F (∑ i, c i • g i) = conjDiagonal P fun j ↦ ∑ i, c i * d i j := by
  have entries : (fun j ↦ ∑ i, c i * d i j) = ∑ i, c i • d i := by
    ext j
    simp
  simp only [entries, map_sum, map_smul, eq]
theorem isBoundedGrading_sum {ι : Type} [Fintype ι] {c d : ℕ} {k : ι → ℤ}
    {g : ι → Fin n → F} (commute : ∀ i j, ⁅g i, g j⁆ = 0)
    (grading : ∀ i, L.IsBoundedGrading c (g i)) (sum_le : ∑ i, |k i| * c ≤ d) :
    L.IsBoundedGrading d (∑ i, k i • g i) := by
  obtain ⟨P, w, le, eq⟩ := exists_forall_ad_eq_conjDiagonal commute grading
  have diagonal : L.ad F (∑ i, k i • g i) = conjDiagonal P fun j ↦ (∑ i, k i * w j i : ℤ) := by
    simpa [Int.cast_smul_eq_zsmul] using ad_sum_smul_eq_conjDiagonal eq (k ·)
  refine isGradingElement_of_ad_eq diagonal fun j ↦ abs_le.1 ?_
  grw [Finset.abs_sum_le_sum_abs]
  simp_rw [abs_mul]
  grw [abs_le.2 (le j _), sum_le]
theorem IsBoundedGrading.sub {c : ℕ} {ν ν' : Fin n → F}
    (graded : L.IsBoundedGrading c ν) (graded' : L.IsBoundedGrading c ν') (commute : ⁅ν, ν'⁆ = 0) :
    L.IsBoundedGrading (2 * c) (ν - ν') := by
  simpa [sub_eq_add_neg] using isBoundedGrading_sum (g := ![ν, ν']) (k := ![1, -1])
    (by simp [commute, lie_eq_zero_comm.1 commute]) (Fin.forall_fin_two.2 ⟨graded, graded'⟩)
    (by simp [two_mul])
theorem exists_sum_eq_of_commute {ι : Type} {H : ι → Fin n → F} (commute : ∀ k l, ⁅H k, H l⁆ = 0)
    {S} (graded : ∀ k, L.IsGradingElement (H k) S) (v) : ∃ a : (ι → ℤ) →₀ Fin n → F,
      (∀ μ k, a μ ∈ L.degreePart (H k) (μ k)) ∧ ∑ μ ∈ a.support, a μ = v := by
  obtain ⟨P, μ, -, eq⟩ := exists_forall_ad_eq_conjDiagonal commute graded
  obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 P.isUnit v
  have column (i) : P.1.col i ∈ ⨅ k, L.degreePart (H k) (μ i k) := by
    simp only [mem_iInf, mem_degreePart, ← L.ad_mulVec, eq, conjDiagonal_mulVec_col, implies_true]
  have mem : ∑ i, c i • P.1.col i ∈ ⨆ μ : ι → ℤ, ⨅ k, L.degreePart (H k) (μ k) :=
    sum_mem fun i _ => smul_mem _ _ (mem_iSup_of_mem (μ i) (column i))
  simpa only [mem_iSup_iff_exists_finsupp, mem_iInf, mulVec_eq_sum, op_smul_eq_smul] using! mem
theorem IsKilling.exists_finset_isBoundedGrading_card_le (hL : L.IsKilling)
    {S : Set (Fin n → ℂ)} (commute : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) (c : ℕ) :
    ∃ 𝒮 : Finset (Fin n → ℂ), 𝒮.card ≤ (2 * c + 1) ^ n ∧
      ∀ {a}, a ∈ 𝒮 ↔ a ∈ S ∧ L.IsBoundedGrading c a := by
  let T := {a ∈ S | L.IsBoundedGrading c a}
  obtain ⟨P, w, le, eq⟩ := L.exists_forall_ad_eq_conjDiagonal (g := fun a : T ↦ a.1)
    (fun ⟨a, ha, _⟩ ⟨b, hb, _⟩ ↦ commute a ha b hb) fun ⟨_, _, graded⟩ ↦ graded
  have diagonal : Function.Injective fun a i ↦ w i a := fun a b same ↦
    Subtype.ext (hL.ad_injective ℂ (by simp only [eq, congrFun same]))
  obtain ⟨𝒮, all : (𝒮 : Set T) = .univ, card_le⟩ :=
    diagonal.injOn.exists_finset_card_le_of_abs_le fun a _ i ↦ abs_le.2 (le i a)
  exact ⟨𝒮.map (.subtype _), by simpa using card_le, by simp [← Finset.mem_coe, all, T]⟩
end LieLattice
end
