import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M009
import Conjectures.Erdos.MerelAllDimensions.M014

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Automorphic.Weight.FrameBundle
section
open Matrix Set
noncomputable section
theorem analyticAt_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] (i : ι)
    (x : ι → E) : AnalyticAt ℂ (fun x : ι → E => x i) x :=
  analyticAt_pi_iff.1 analyticAt_id i
structure SubspaceFrameBundle (X : Type*) (n d : ℕ) where
  domain : Set X
  IsFrame : X → (Fin n → Fin d → ℂ) → Prop
  frame : X → Fin n → Fin d → ℂ
  coframe : Matrix (Fin d) (Fin n) ℂ
  dual_mul_frame {x} : x ∈ domain → coframe * of (frame x) = 1
  injOn_frame : InjOn frame domain
  isFrame_iff x B : IsFrame x B ↔ x ∈ domain ∧
    ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of B = of (frame x) * u
namespace SubspaceFrameBundle
variable {X : Type*} {n d k : ℕ} (E : SubspaceFrameBundle X n d)
def relativeDet (B : Fin n → Fin d → ℂ) : ℂ := (E.coframe * of B).det
def IsHomogeneousLift (k : ℕ) (F : X → ℂ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  ∀ x B, E.IsFrame x B → f B * E.relativeDet B ^ k = F x
variable {E} {x : X} {B : Fin n → Fin d → ℂ} {F G : X → ℂ}
  {f g Φ : (Fin n → Fin d → ℂ) → ℂ}
theorem mem_domain (hB : E.IsFrame x B) : x ∈ E.domain := ((E.isFrame_iff x B).1 hB).left
theorem isFrame_frame (hx : x ∈ E.domain) : E.IsFrame x (E.frame x) :=
  (E.isFrame_iff _ _).2 ⟨hx, 1, by simp⟩
theorem frame_mul_dual_mul (hB : E.IsFrame x B) : of (E.frame x) * (E.coframe * of B) = of B := by
  obtain ⟨hx, u, -, eq⟩ := (E.isFrame_iff x B).1 hB
  simp [eq, ← E.coframe.mul_assoc, E.dual_mul_frame hx]
theorem relativeDet_ne_zero (hB : E.IsFrame x B) : E.relativeDet B ≠ 0 := by
  obtain ⟨hx, u, hu, eq⟩ := (E.isFrame_iff x B).1 hB
  simpa [relativeDet, eq, ← E.coframe.mul_assoc, E.dual_mul_frame hx] using hu
theorem mul_inv_eq_frame (hB : E.IsFrame x B) : (of B * (E.coframe * of B)⁻¹ :) = E.frame x :=
  (congrArg (· * _) (frame_mul_dual_mul hB).symm).trans
    (mul_nonsing_inv_cancel_right _ _ (relativeDet_ne_zero hB).isUnit)
open scoped Matrix.Norms.Operator in
theorem analyticAt_mul_inv (hB : E.IsFrame x B) :
    AnalyticAt ℂ (fun B : Fin n → Fin d → ℂ => of B * (E.coframe * of B)⁻¹) B := by
  have frame : AnalyticAt ℂ (fun B : Fin n → Fin d → ℂ => of B) B :=
    analyticAt_matrix_iff_pi.2 analyticAt_id
  exact frame.matrix_mul <| (analyticAt_const.matrix_mul frame).matrix_inv
    ((isUnit_iff_isUnit_det _).2 (relativeDet_ne_zero hB).isUnit)
theorem isFrame_mul (hB : E.IsFrame x B) {u : Matrix (Fin d) (Fin d) ℂ} (hu : u.det ≠ 0) :
    E.IsFrame x (of B * u :) := by
  obtain ⟨hx, u', hu', eq⟩ := (E.isFrame_iff x B).1 hB
  exact (E.isFrame_iff _ _).2
    ⟨hx, u' * u, by simp [hu, hu'], congr($eq * u).trans (Matrix.mul_assoc ..)⟩
theorem relativeDet_mul (B : Fin n → Fin d → ℂ) (u : Matrix (Fin d) (Fin d) ℂ) :
    E.relativeDet (of B * u :) = E.relativeDet B * u.det :=
  (congrArg det (Matrix.mul_assoc _ (of B) u).symm).trans (det_mul _ _)
theorem relativeDet_mul_left (hB : E.IsFrame x B) (a : Matrix (Fin n) (Fin n) ℂ) :
    E.relativeDet (a * of B :) = E.relativeDet (a * of (E.frame x) :) * E.relativeDet B := by
  conv_lhs => rw [← frame_mul_dual_mul hB, ← Matrix.mul_assoc]
  exact relativeDet_mul ..
variable (E) in
theorem exists_isHomogeneousLift (k : ℕ) (F : X → ℂ) : ∃ f, E.IsHomogeneousLift k F f := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x : E.domain, Φ (E.frame x) = F x :=
    ⟨_, E.injOn_frame.injective.extend_apply _ 0⟩
  exact ⟨fun B => Φ (of B * (E.coframe * of B)⁻¹ :) / E.relativeDet B ^ k, fun x B hB => by
    simp [mul_inv_eq_frame hB, hΦ ⟨x, mem_domain hB⟩, relativeDet_ne_zero hB]⟩
theorem isHomogeneousLift_comp_frame (homogeneous : ∀ x B, E.IsFrame x B →
    ∀ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 → f (of B * u :) * u.det ^ k = f B) :
    E.IsHomogeneousLift k (f ∘ E.frame) f := fun x _ hB =>
  (congrArg (f · * _) (frame_mul_dual_mul hB).symm).trans
    (homogeneous x _ (isFrame_frame (mem_domain hB)) _ (relativeDet_ne_zero hB))
variable {κ : Type*} {φ : X → κ → ℂ} {θ : κ → (Fin n → Fin d → ℂ) → ℂ} {P Q : MvPolynomial κ ℂ}
theorem eq_smul_of_isHomogeneousLift (h : ∀ i, E.IsHomogeneousLift k (φ · i) (θ i))
    (hB : E.IsFrame x B) :
    φ x = E.relativeDet B ^ k • (θ · B) :=
  funext fun i => (h i x B hB).symm.trans (mul_comm _ _)
variable (E) in
theorem sum_eq_zero_iff_of_isHomogeneousLift {I : Finset κ} {F : κ → X → ℂ}
    (h : ∀ i ∈ I, E.IsHomogeneousLift k (F i) (θ i)) (hB : E.IsFrame x B) :
    ∑ i ∈ I, θ i B = 0 ↔ (∑ i ∈ I, F i) x = 0 := by
  simp [← Finset.sum_congr rfl fun i hi => h i hi x B hB, ← Finset.sum_mul, relativeDet_ne_zero hB]
namespace IsHomogeneousLift
variable (h : E.IsHomogeneousLift k F f)
include h
theorem eq_div (hB : E.IsFrame x B) : f B = F x / E.relativeDet B ^ k :=
  eq_div_of_mul_eq (pow_ne_zero k (relativeDet_ne_zero hB)) (h x B hB)
theorem eqOn : EqOn (f ∘ E.frame) F E.domain := fun x hx => by
  simpa [relativeDet, E.dual_mul_frame hx] using h x _ (isFrame_frame hx)
theorem homogeneous (x B) (hB : E.IsFrame x B) (u : Matrix (Fin d) (Fin d) ℂ) (hu : u.det ≠ 0) :
    f (of B * u :) * u.det ^ k = f B := by
  refine mul_right_cancel₀ (pow_ne_zero k (relativeDet_ne_zero hB)) ?_
  rw [h x B hB, ← h x _ (isFrame_mul hB hu), relativeDet_mul]
  ring
theorem forall_eq_zero_iff (hx : x ∈ E.domain) : (∀ B, E.IsFrame x B → f B = 0) ↔ F x = 0 :=
  ⟨fun zero => (h.eqOn hx).symm.trans (zero _ (isFrame_frame hx)),
    fun zero B hB => by simp [h.eq_div hB, zero]⟩
theorem eqOn_iff (h' : E.IsHomogeneousLift k G g) :
    EqOn F G E.domain ↔ ∀ x B, E.IsFrame x B → f B = g B := by
  refine ⟨fun eq x B hB => ?_, fun eq x hx => ?_⟩
  · rw [h.eq_div hB, h'.eq_div hB, eq (mem_domain hB)]
  · exact (h.eqOn hx).symm.trans ((eq x _ (isFrame_frame hx)).trans (h'.eqOn hx))
open scoped Matrix.Norms.Operator in
theorem analyticOn (hΦ : ∀ x ∈ E.domain, AnalyticAt ℂ Φ (E.frame x) ∧ F x = Φ (E.frame x)) :
    AnalyticOn ℂ f {B | ∃ x, E.IsFrame x B} := by
  refine .congr (f := fun B : Fin n → Fin d → ℂ =>
      Φ (of B * (E.coframe * of B)⁻¹ :) / E.relativeDet B ^ k)
    (fun B ⟨x, hB⟩ => AnalyticAt.analyticWithinAt ?_) fun B ⟨x, hB⟩ => by
      rw [h.eq_div hB, (hΦ x (mem_domain hB)).2, ← mul_inv_eq_frame hB]
  have standard : AnalyticAt ℂ (fun B i j => (of B * (E.coframe * of B)⁻¹) i j) B :=
    analyticAt_matrix_iff_pi.1 (analyticAt_mul_inv hB)
  have frame : AnalyticAt ℂ (fun B : Fin n → Fin d → ℂ => of B) B :=
    analyticAt_matrix_iff_pi.2 analyticAt_id
  have mat : AnalyticAt ℂ (fun y => E.coframe * of y) B := analyticAt_const.matrix_mul frame
  have determinant : AnalyticAt ℂ E.relativeDet B := analyticAt_det (analyticAt_matrix_iff.1 mat)
  exact ((hΦ x (mem_domain hB)).1.comp_of_eq standard (mul_inv_eq_frame hB)).div
    (determinant.pow k) (pow_ne_zero k (relativeDet_ne_zero hB))
end IsHomogeneousLift
theorem IsHomogeneousLift.forall_mul_eval_eq_iff {e j : ℕ} (h : E.IsHomogeneousLift (k * j) F f)
    (hθ : ∀ i, E.IsHomogeneousLift k (φ · i) (θ i)) (hP : P.IsHomogeneous (e + j))
    (hQ : Q.IsHomogeneous e) : (∀ x B, E.IsFrame x B → f B * Q.eval (θ · B) = P.eval (θ · B)) ↔
      ∀ x ∈ E.domain, F x * Q.eval (φ x) = P.eval (φ x) := by
  refine (eqOn_iff (k := k * (e + j)) (fun x B hB => ?_) fun x B hB => ?_).symm
  · rw [← h x B hB, eq_smul_of_isHomogeneousLift hθ hB, hQ.eval_smul]
    ring
  · rw [eq_smul_of_isHomogeneousLift hθ hB, hP.eval_smul]
    ring
end SubspaceFrameBundle
end
end

-- Lib.Hermitian.HodgeSys.Metric
section
open Matrix Filter Topology Complex SeveralVariables
open scoped Matrix.Norms.Operator Kronecker
noncomputable section
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [Fintype κ] {z : E}
structure IsHodgeMetricAt (k : ℕ) (K H : E → Matrix ι ι ℝ) (z : E) : Prop where
  analyticAt_K : AnalyticAt ℝ K z
  analyticAt_H : AnalyticAt ℝ H z
  posDef : ∀ᶠ y in 𝓝 z, (H y).PosDef
  fderiv_eq : ∀ w, fderiv ℝ H z w = H z * fderiv ℝ K z (I • w)
  skew : (K z)ᵀ * H z = -(H z * K z)
  bounded : ((k : ℝ) • H z - (K z)ᵀ * H z * K z).PosSemidef
section
namespace IsHodgeMetricAt
end IsHodgeMetricAt
open IsHodgeMetricAt
variable {k k' : ℕ} {K H : E → Matrix ι ι ℝ} {K' H' : E → Matrix κ κ ℝ}
theorem IsHodgeMetricAt.const {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    IsHodgeMetricAt k (fun _ => 0) (fun _ => H) z :=
  ⟨analyticAt_const, analyticAt_const, .of_forall fun _ => hH, by simp, by simp,
    by simpa using hH.posSemidef.smul k.cast_nonneg⟩
section
variable (h : IsHodgeMetricAt k K H z)
include h
theorem IsHodgeMetricAt.mono (le : k ≤ k') : IsHodgeMetricAt k' K H z := by
  obtain ⟨l, rfl⟩ := exists_add_of_le le
  refine { h with bounded := ?_ }
  simpa [add_smul, add_sub_right_comm] using
    h.bounded.add (h.posDef.self_of_nhds.posSemidef.smul l.cast_nonneg)
theorem IsHodgeMetricAt.transpose_fderiv_mul (w : E) : (fderiv ℝ K z w)ᵀ * H z = H z * fderiv ℝ K z w := by
  have symm : (fun y => (H y)ᵀ) =ᶠ[𝓝 z] H := h.posDef.mono fun _ pos => pos.isHermitian
  have deriv := fderiv_transpose h.analyticAt_H (-I • w)
  rw [symm.fderiv_eq, h.fderiv_eq, transpose_mul, symm.eq_of_nhds] at deriv
  simpa [smul_smul] using deriv.symm
protected theorem IsHodgeMetricAt.fromBlocks (h' : IsHodgeMetricAt k K' H' z) :
    IsHodgeMetricAt k (fun y => fromBlocks (K y) 0 0 (K' y))
      (fun y => fromBlocks (H y) 0 0 (H' y)) z := by
  classical
  let L := (directSum (R := ℝ) (.refl (ι ⊕ κ))).toLinearMap
  have deriv {M : E → Matrix ι ι ℝ} {N : E → Matrix κ κ ℝ} (hM : AnalyticAt ℝ M z)
      (hN : AnalyticAt ℝ N z) (w : E) : fderiv ℝ (fun y => fromBlocks (M y) 0 0 (N y)) z w =
        fromBlocks (fderiv ℝ M z w) 0 0 (fderiv ℝ N z w) :=
    (L.fderiv_comp_apply (hM.prod hN) w).trans
      (have eqStep1 := hM.differentiableAt.fderiv_prodMk hN.differentiableAt; congr(L (($eqStep1) w)))
  obtain ⟨⟨hK, hH, pos, dH, skew, bounded⟩, hK', hH', pos', dH', skew', bounded'⟩ := And.intro h h'
  refine ⟨L.analyticAt_comp (hK.prod hK'), L.analyticAt_comp (hH.prod hH'),
    (pos.and pos').mono fun _ => .elim .fromBlocks_zero, ?fderiv_eq, ?skew, ?bounded⟩
  case fderiv_eq => simp [deriv hH hH', deriv hK hK', dH, dH', fromBlocks_multiply]
  case skew => simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, skew, skew']
  case bounded =>
    convert bounded.fromBlocks_zero bounded'
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul,
      fromBlocks_neg, fromBlocks_add,
      sub_eq_add_neg]
protected theorem IsHodgeMetricAt.kronecker [DecidableEq ι] [DecidableEq κ] (h' : IsHodgeMetricAt k K' H' z) :
    IsHodgeMetricAt (4 * k) (fun y => K y ⊗ₖ (1 : Matrix κ κ ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ K' y)
      (fun y => H y ⊗ₖ H' y) z := by
  obtain ⟨⟨hK, hH, pos, dH, skew, bounded⟩, hK', hH', pos', dH', skew', bounded'⟩ := And.intro h h'
  refine ⟨(hK.matrix_kronecker analyticAt_const).add (analyticAt_const.matrix_kronecker hK'),
    hH.matrix_kronecker hH', (pos.and pos').mono fun _ => .elim .kronecker,
    ?fderiv_eq, ?skew, ?bounded⟩
  case fderiv_eq =>
    intro w
    rw [fderiv_matrix_add (hK.matrix_kronecker analyticAt_const)
      (analyticAt_const.matrix_kronecker hK'), fderiv_kronecker hH hH',
      fderiv_kronecker hK analyticAt_const, fderiv_kronecker analyticAt_const hK']
    simp [dH, dH', mul_add, ← mul_kronecker_mul]
  case skew =>
    simp [← kroneckerMap_transpose, add_mul, mul_add, ← mul_kronecker_mul, skew, skew', ← ext_iff, add_comm]
  case bounded =>
    replace pos := pos.self_of_nhds.posSemidef
    replace pos' := pos'.self_of_nhds.posSemidef
    have difference := (pos.kronecker pos').conjTranspose_mul_mul_same
      (K z ⊗ₖ (1 : Matrix κ κ ℝ) - (1 : Matrix ι ι ℝ) ⊗ₖ K' z)
    have sum := (bounded.kronecker pos').add (pos.kronecker bounded')
    convert (sum.add sum).add difference using 1
    ext
    simp [← kroneckerMap_transpose, add_mul, mul_add, sub_mul, mul_sub, ← mul_kronecker_mul]
    ring
protected theorem IsHodgeMetricAt.inv [DecidableEq ι] :
    IsHodgeMetricAt k (fun y => -(K y)ᵀ) (fun y => (H y)⁻¹) z := by
  have pos := h.posDef.self_of_nhds
  have := pos.isUnit.invertible
  have skew : (H z)⁻¹ * (K z)ᵀ = -(K z * (H z)⁻¹) := by
    simpa [mul_assoc] using congr((H z)⁻¹ * $h.skew * (H z)⁻¹)
  have dK (w) : fderiv ℝ (fun y => -(K y)ᵀ) z w = -(fderiv ℝ K z w)ᵀ :=
    (-(transposeLinearEquiv ι ι ℝ ℝ).toLinearMap).fderiv_comp_apply h.analyticAt_K w
  have dual : ((H z)⁻¹ᵀ * ((k : ℝ) • H z - (K z)ᵀ * H z * K z) * (H z)⁻¹).PosSemidef :=
    h.bounded.conjTranspose_mul_mul_same _
  refine ⟨h.analyticAt_K.matrix_transpose.neg, h.analyticAt_H.matrix_inv pos.isUnit,
    h.posDef.mono fun _ => .inv, fun w => ?_, by simp [skew], ?_⟩
  · rw [fderiv_matrix_inv h.analyticAt_H pos.isUnit, h.fderiv_eq, ← h.transpose_fderiv_mul, dK]
    simp [mul_assoc]
  · simpa [pos.inv.isHermitian.isSymm.eq, h.skew, mul_add, add_mul, mul_assoc, skew] using dual
theorem IsHodgeMetricAt.changeBasis [DecidableEq ι] {A : Matrix ι κ ℝ} {A' : Matrix κ ι ℝ}
    (right : A * A' = 1) (basis : Function.Injective A.mulVec) :
    IsHodgeMetricAt k (fun y => A' * K y * A) (fun y => Aᵀ * H y * A) z := by
  have cancel (X : Matrix ι κ ℝ) : A * (A' * X) = X ∧ A'ᵀ * (Aᵀ * X) = X := by
    simp [← Matrix.mul_assoc, ← transpose_mul, right]
  obtain ⟨hK, hH, pos, dH, skew, bounded⟩ := h
  refine ⟨(analyticAt_const.matrix_mul hK).matrix_mul analyticAt_const,
    (analyticAt_const.matrix_mul hH).matrix_mul analyticAt_const,
    pos.mono fun _ pos => pos.conjTranspose_mul_mul_same basis,
    ?fderiv_eq, ?skew, ?bounded⟩
  case fderiv_eq =>
    intro w
    rw [fderiv_matrix_mul (analyticAt_const.matrix_mul hH) analyticAt_const,
      fderiv_matrix_mul (analyticAt_const.matrix_mul hK) analyticAt_const,
      fderiv_matrix_mul analyticAt_const hH, fderiv_matrix_mul analyticAt_const hK]
    simp [dH, Matrix.mul_assoc, cancel]
  case skew => simpa [Matrix.mul_assoc, cancel] using congr(Aᵀ * $skew * A)
  case bounded =>
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, cancel] using
      bounded.conjTranspose_mul_mul_same A
end
protected theorem IsHodgeMetricAt.tensorPower [DecidableEq ι] {s : Set E} (h : ∀ z ∈ s, IsHodgeMetricAt k K H z)
    (r : ℕ) :
    ∃ K', ∀ z ∈ s, IsHodgeMetricAt (4 ^ r * k) K' (fun y => (H y).tensorPower (Fin r)) z := by
  induction r with
  | zero => exact ⟨_, by simpa [piKronecker_zero] using fun _ _ => const .one⟩
  | succ r ih =>
    obtain ⟨K', power⟩ := ih
    obtain ⟨A, right, basis, eq⟩ := exists_tensorPower_succ_eq_conj_kronecker ℝ ι r
    have le : k ≤ 4 ^ r * k := Nat.le_mul_of_pos_left k (by positivity)
    exact ⟨_, fun z hz => by
      simpa only [eq, pow_succ', mul_assoc] using
        (((h z hz).mono le).kronecker (power z hz)).changeBasis right basis⟩
variable (h : ∀ᶠ y in 𝓝 z, IsHodgeMetricAt k K H y)
include h
variable (v : ι → ℝ) (w : E)
omit h in
theorem AnalyticAt.fderiv_form {M : E → Matrix ι ι ℝ} (hM : AnalyticAt ℝ M z) :
    AnalyticAt ℝ (v ⬝ᵥ M · *ᵥ v) z ∧ ∀ w, fderiv ℝ (v ⬝ᵥ M · *ᵥ v) z w = v ⬝ᵥ fderiv ℝ M z w *ᵥ v :=
  let L := dotProductBilin ℝ ℝ v ∘ₗ (mulVecBilin ℝ ℝ).flip v
  ⟨L.analyticAt_comp hM, L.fderiv_comp_apply hM⟩
omit h in
theorem IsHodgeMetricAt.fderiv_form_mul (h : IsHodgeMetricAt k K H z) {M : E → Matrix ι ι ℝ}
    (hM : AnalyticAt ℝ M z) : fderiv ℝ (fun y => v ⬝ᵥ (H y * M y) *ᵥ v) z w =
      fderiv ℝ K z (I • w) *ᵥ v ⬝ᵥ H z *ᵥ M z *ᵥ v + v ⬝ᵥ H z *ᵥ fderiv ℝ M z w *ᵥ v := by
  rw [((h.analyticAt_H.matrix_mul hM).fderiv_form v).2, fderiv_matrix_mul h.analyticAt_H hM,
    h.fderiv_eq, mulVec_dotProduct_of_adjoint (h.transpose_fderiv_mul _)]
  simp [add_mulVec, mul_assoc]
theorem IsHodgeMetricAt.leviFormDiag_normSq_eq_sum_sq : let a (w : E) := fderiv ℝ K z w *ᵥ v
    4 * leviFormDiag (v ⬝ᵥ H · *ᵥ v) z w =
      a (I • w) ⬝ᵥ H z *ᵥ a (I • w) + a w ⬝ᵥ H z *ᵥ a w := by
  intro a
  let D := fderiv ℝ (fderiv ℝ K) z
  obtain ⟨hK, hH, -⟩ := h.self_of_nhds
  have second (w : E) := calc fderiv ℝ (fderiv ℝ (v ⬝ᵥ H · *ᵥ v)) z w w
    _ = fderiv ℝ (fun y => v ⬝ᵥ (H y * fderiv ℝ K y (I • w)) *ᵥ v) z w := by
        rw [← (hH.fderiv_form v).1.contDiffAt.fderiv_directional, EventuallyEq.fderiv_eq]
        filter_upwards [h] with y hy
        rw [(hy.analyticAt_H.fderiv_form v).2, hy.fderiv_eq]
    _ = a (I • w) ⬝ᵥ H z *ᵥ a (I • w) + v ⬝ᵥ H z *ᵥ D w (I • w) *ᵥ v :=
        hK.contDiffAt.fderiv_directional .. ▸
          h.self_of_nhds.fderiv_form_mul v w (hK.fderiv_apply _)
  have cancel : D (I • w) (I • I • w) = -D w (I • w) := by
    simpa [smul_smul] using! hK.contDiffAt.isSymmSndFDerivAt_of_omega.eq ..
  rw [leviFormDiag_apply, second, second, cancel]
  simp [a, smul_smul, neg_mulVec, mulVec_neg]
  ring
variable {v} (ne : v ≠ 0)
include ne
theorem IsHodgeMetricAt.fderiv_normSq_sq_add_le {ε : ℝ} (hε : 0 ≤ ε) (small : ε * k ≤ 1) :
    let N (y) := v ⬝ᵥ H y *ᵥ v
    let a := fderiv ℝ K z (I • w) *ᵥ v
    fderiv ℝ N z w ^ 2 + ε * fderiv ℝ N z (I • w) ^ 2 ≤ N z * a ⬝ᵥ H z *ᵥ a := by
  intro N a
  have zero : (fun y => v ⬝ᵥ (H y * K y) *ᵥ v) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h] with y hy
    have symm : (H y * K y)ᵀ = -(H y * K y) := by
      rw [transpose_mul, hy.posDef.self_of_nhds.isHermitian.isSymm, hy.skew]
    simpa [symm, neg_mulVec, neg_eq_self] using dotProduct_transpose_mulVec (H y * K y) v v
  replace h := h.self_of_nhds
  have pos := h.posDef.self_of_nhds
  have N_pos : 0 < N z := pos.dotProduct_mulVec_pos ne
  have deriv (u) : fderiv ℝ N z u = v ⬝ᵥ H z *ᵥ fderiv ℝ K z (I • u) *ᵥ v := by
    rw [(h.analyticAt_H.fderiv_form v).2, h.fderiv_eq, mulVec_mulVec]
  let b := a - (fderiv ℝ N z w / N z) • v
  have pythagoras : N z * a ⬝ᵥ H z *ᵥ a = fderiv ℝ N z w ^ 2 + b ⬝ᵥ H z *ᵥ b * N z := by
    rw [pos.isHermitian.isSymm.sub_dotProduct_mulVec_sub]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, a, ← deriv]
    field
  have product : b ⬝ᵥ H z *ᵥ K z *ᵥ v = fderiv ℝ N z (I • w) := by
    simpa [b, deriv, zero.fderiv_eq, zero.eq_of_nhds, smul_smul, neg_mulVec, mulVec_neg,
      eq_neg_iff_add_eq_zero] using (h.fderiv_form_mul v w h.analyticAt_K).symm
  have short : K z *ᵥ v ⬝ᵥ H z *ᵥ K z *ᵥ v ≤ k * N z := by
    simpa [sub_mulVec, smul_mulVec, dotProduct_transpose_mul_mul_mulVec, -mulVec_mulVec] using
      h.bounded.dotProduct_mulVec_nonneg v
  have nonneg : 0 ≤ b ⬝ᵥ H z *ᵥ b := pos.posSemidef.dotProduct_mulVec_nonneg b
  calc _ ≤ fderiv ℝ N z w ^ 2 + ε * (b ⬝ᵥ H z *ᵥ b * (k * N z)) := by
        grw [← product, pos.posSemidef.dotProduct_mulVec_sq_le, short]
    _ ≤ _ := by grw [pythagoras, mul_left_comm, ← mul_assoc ε, small, one_mul]
omit h in
theorem IsHodgeMetricAt.analyticAt_rpow (h : IsHodgeMetricAt k K H z) (s : ℝ) :
    AnalyticAt ℝ (fun y => (v ⬝ᵥ H y *ᵥ v) ^ s) z :=
  ((h.analyticAt_H.fderiv_form v).1.contDiffAt.rpow_const_of_ne
    (h.posDef.self_of_nhds.dotProduct_mulVec_pos ne).ne').analyticAt
theorem IsHodgeMetricAt.leviFormDiag_rpow_nonpos {ε : ℝ} (hε : 0 ≤ ε) (small : ε * k ≤ 1) :
    leviFormDiag (fun y => (v ⬝ᵥ H y *ᵥ v) ^ (-ε)) z w ≤ 0 := by
  let N (y) := v ⬝ᵥ H y *ᵥ v
  let gradient := fderiv ℝ N z w ^ 2 + fderiv ℝ N z (I • w) ^ 2
  have le : (1 + ε) * gradient ≤ N z * (4 * leviFormDiag N z w) := by
    have sum := add_le_add (fderiv_normSq_sq_add_le h w ne hε small)
      (fderiv_normSq_sq_add_le h (I • w) ne hε small)
    rw [leviFormDiag_normSq_eq_sum_sq h]
    simp [smul_smul, neg_mulVec, mulVec_neg, -mulVec_mulVec] at sum
    linear_combination sum
  obtain ⟨-, hH, posDef, -⟩ := h.self_of_nhds
  have N_pos : 0 < N z := posDef.self_of_nhds.dotProduct_mulVec_pos ne
  calc leviFormDiag (N · ^ (-ε)) z w
    _ = ε * N z ^ (-ε - 1 - 1) / 4 * ((1 + ε) * gradient - N z * (4 * leviFormDiag N z w)) := by
        simp only [leviFormDiag_comp_left (Real.contDiffAt_rpow_const_of_ne N_pos.ne')
          (hH.fderiv_form v).1.contDiffAt, Real.deriv_rpow_const', deriv_const_mul_field',
          Real.rpow_sub_one N_pos.ne']
        field
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 le)
end
end
end

-- Lib.WittJet.Ball
section
open MvPolynomial WittJet WittVector Real
open scoped NNReal
namespace Valuation
section Jet
variable {p : ℕ} [Fact p.Prime] (K : Type*) {S ι : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
abbrev WittSizeLE (n : ℕ) (c : ℝ) (x : WittVector p S) : Prop := x.IsIsobaricBelow (v.ball K) n c
variable {K v} {m n e : ℕ} {c c' t s γ d : ℝ} {x u : WittVector p S}
    {z : ι → WittVector p S} {τ : ι → ℝ}
omit [CommRing K] [Algebra K S] [v.IsTrivialOn K] in
theorem apply_coeff_zero_ne_zero_of_mul_eq_one (inverse : u * x = 1) : v (u.coeff 0) ≠ 0 :=
  ((IsUnit.of_mul_eq_one _ inverse).map (v.comap constantCoeff)).ne_zero
omit [CommRing K] [Algebra K S] [v.IsTrivialOn K] in
theorem log_coeff_zero_zpow (u : (WittVector p S)ˣ) (g : ℤ) :
    log (v ((u ^ g).val.coeff 0)) = g * log (v (u.val.coeff 0)) := by
  have power : v ((u ^ g).val.coeff 0) = v (u.val.coeff 0) ^ g :=
    map_zpow ((v.comap constantCoeff).toMonoidHom.comp (Units.coeHom _)) u g
  rw [power, NNReal.coe_zpow, log_zpow]
theorem ghostComponent_zpow_mul_mem_ball_iff [CharP S p] {u : (WittVector p S)ˣ} {g : ℤ} {a : S} :
    ghostComponent m (u ^ g).val * a ∈ v.ball K c ↔
      a ∈ v.ball K (c - g * log (v (u.val.coeff 0)) * p ^ m) := by
  simp [mul_mem_ball_iff, ghostComponent_eq_pow, log_coeff_zero_zpow, mul_comm (p ^ m : ℝ),
    apply_coeff_zero_ne_zero_of_mul_eq_one (u ^ g).mul_inv]
theorem wittSizeLE_iff_coeff_pow_mem_ball :
    v.WittSizeLE K n c x ↔ ∀ j < n, x.coeff j ^ p ^ (n - 1 - j) ∈ v.ball K (c * p ^ (n - 1)) := by
  refine forall₂_congr fun j hj ↦ ?_
  have weight_eq : c * p ^ (n - 1) = (p ^ (n - 1 - j) : ℕ) * p ^ j • c := by
    simp [← mul_assoc, pow_sub_mul_pow _ (Nat.le_sub_one_of_lt hj), mul_comm c]
  exact weight_eq ▸ (pow_mem_ball_iff (NeZero.ne _)).symm
theorem wittSizeLE_pow_prime_pow [CharP S p] (y : WittVector p S) :
    v.WittSizeLE K (m + 1) (p ^ m * log (v (y.coeff 0))) (y ^ p ^ m) := by
  have head : ghostComponent m y ∈ v.ball K (p ^ m * log (v (y.coeff 0))) := by
    simpa [ghostComponent_eq_pow] using pow_mem_ball (mem_ball_log (y.coeff 0)) (p ^ m)
  exact .of_truncate_eq (.teichmuller head) (truncate_pow_prime_pow_eq_teichmuller y m)
namespace WittSizeLE
omit [Fact p.Prime] in
theorem mono (hx : v.WittSizeLE K n c x) (le : c ≤ c') : v.WittSizeLE K n c' x :=
  IsIsobaricBelow.mono ball_mono hx le
theorem ghostComponent_mem_ball [CharP S p] (hn : 0 < n) (hx : v.WittSizeLE K n c x) :
    ghostComponent (n - 1) x ∈ v.ball K (c * p ^ (n - 1)) := by
  simpa [mul_comm c] using hx.ghostComponent_mem hn (n - 1)
omit [Fact p.Prime] in
theorem log_le (hx : v.WittSizeLE K (m + 1) c x) (hc : 0 ≤ c) : log (v (x.coeff 0)) ≤ c := by
  obtain zero | ne := eq_or_ne (v (x.coeff 0)) 0
  · simpa [zero]
  · exact log_le_of_mem_ball ne (hx.coeff_zero_mem m.succ_pos)
theorem exp_neg_le_of_mul_eq_one (hx : v.WittSizeLE K (m + 1) c x) (inverse : u * x = 1) :
    exp (-c) ≤ v (u.coeff 0) := by
  have inverse_le : v (x.coeff 0) ≤ exp c := hx.coeff_zero_mem m.succ_pos
  grw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), ← inverse_le]
  simp [← NNReal.coe_mul, ← map_mul, ← mul_coeff_zero, inverse]
theorem log_le_of_pow (hx : v.WittSizeLE K (m + 1) c (x ^ (e + 1))) (hc : 0 ≤ c) :
    log (v (x.coeff 0)) ≤ c := by
  have power_le : (e + 1) * log (v (x.coeff 0)) ≤ c := by
    simpa [pow_coeff_zero] using hx.log_le hc
  nlinarith [e.cast_nonneg (α := ℝ)]
theorem of_pow_mul [CharP S p] (hn : n ≤ m + 1) (hu : v.WittSizeLE K n c u) (ne : v (u.coeff 0) ≠ 0)
    (hx : v.WittSizeLE K n c' (u ^ e * x)) :
    v.WittSizeLE K n (c' + m * c - (e + m) * log (v (u.coeff 0))) x := fun j hj ↦ by
  have cleared : (u.coeff 0 ^ (e + m)) ^ p ^ j * x.coeff j ∈ v.ball K (p ^ j • (m • c + c')) :=
    coeff_teichmuller_mul _ x j ▸ hu.teichmuller_pow_mul hn hx j hj
  have log_factor : log (v ((u.coeff 0 ^ (e + m)) ^ p ^ j)) =
      p ^ j * ((e + m) * log (v (u.coeff 0))) := by simp
  refine ball_mono (le_of_eq ?_) (mul_mem_ball_iff.1 cleared (by simp [ne]))
  rw [log_factor]
  ring
theorem pow_of_pow [CharP S p] (he : ¬ p ∣ e) (hu : v.WittSizeLE K (m + 1) c (u ^ e))
    (ne : v (u.coeff 0) ≠ 0) (k : ℕ) : v.WittSizeLE K (m + 1)
      (k * log (v (u.coeff 0)) + m * (c - e * log (v (u.coeff 0)))) (u ^ k) := by
  obtain ⟨f, t, eq⟩ : ∃ f, p ^ m ∣ e * f + k := by
    have coprime : e.Coprime (p ^ m) := (Fact.out : p.Prime).coprime_pow_of_not_dvd he
    use ((e : ZMod (p ^ m))⁻¹ * -k).val
    rw [← ZMod.natCast_eq_zero_iff]
    simp [← mul_assoc, ZMod.coe_mul_inv_eq_one e coprime]
  have product : v.WittSizeLE K (m + 1) (p ^ m * (t * log (v (u.coeff 0))))
      ((u ^ e) ^ f * u ^ k) := by
    rw [← pow_mul, ← pow_add, eq, pow_mul']
    simpa [pow_coeff_zero] using wittSizeLE_pow_prime_pow (v := v) (u ^ t)
  refine (hu.of_pow_mul le_rfl (by simp [pow_coeff_zero, ne]) product).mono (le_of_eq ?_)
  rify at eq
  rw [pow_coeff_zero, map_pow, NNReal.coe_pow, log_pow]
  linear_combination -log (v (u.coeff 0)) * eq
theorem zpow_of_pow [CharP S p] {u : (WittVector p S)ˣ} (he : ¬ p ∣ e)
    (hu : v.WittSizeLE K (m + 1) c (u.val ^ e)) (k : ℤ) : v.WittSizeLE K (m + 1)
      (k * log (v (u.val.coeff 0)) + m * (c - e * log (v (u.val.coeff 0)))) (u ^ k).val := by
  obtain ⟨t, r, rfl⟩ : ∃ (t : ℤ) (r : ℕ), t * (p ^ m : ℕ) + r = k :=
    ⟨_, _, (Int.divModEquiv (p ^ m)).symm_apply_apply k⟩
  have split : (u ^ (t * (p ^ m : ℕ) + r)).val = (u ^ t).val ^ p ^ m * u.val ^ r := by
    simp only [zpow_add, zpow_mul, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [split]
  refine .mono ((wittSizeLE_pow_prime_pow _).mul
    (hu.pow_of_pow he (apply_coeff_zero_ne_zero_of_mul_eq_one u.mul_inv) r)) (le_of_eq ?_)
  push_cast [log_coeff_zero_zpow]
  ring
theorem zpow [CharP S p] {u : (WittVector p S)ˣ} (hu : v.WittSizeLE K (m + 1) c u.val) (k : ℤ) :
    v.WittSizeLE K (m + 1) (k * log (v (u.val.coeff 0)) + m * (c - log (v (u.val.coeff 0))))
      (u ^ k).val := by
  simpa using zpow_of_pow (Fact.out : p.Prime).not_dvd_one (by simpa) k
theorem mem_ball_of_clear_denominator [CharP S p] (hn : 0 < n) (he : 0 < e)
    (hu : v.WittSizeLE K n c u) {w : ι → ℕ}
    (hz : ∀ l, v.WittSizeLE K n (τ l + w l * c) (u ^ w l * z l)) {a : S}
    (ha : ∀ s ≥ 0, (∀ l, v.WittSizeLE K n (τ l + (w l + n) * s) (z l)) →
      a ∈ v.ball K ((γ + e * s) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  refine mul_mem_ball_iff.2 fun ne_pow ↦ ?_
  have ne : v (u.coeff 0) ≠ 0 := by simpa [ghostComponent_eq_pow, he.ne', NeZero.ne p] using ne_pow
  set size := log (v (u.coeff 0))
  have size_le : size ≤ c := log_le_of_mem_ball ne (hu.coeff_zero_mem hn)
  have a_mem : a ∈ v.ball K ((γ + e * (c - size)) * p ^ (n - 1)) :=
    ha _ (sub_nonneg.2 size_le) fun l ↦
      (hu.of_pow_mul n.le_succ ne (hz l)).mono (le_of_eq (by ring))
  refine ball_mono (le_of_eq ?_) a_mem
  simp [ghostComponent_eq_pow, size]
  ring
theorem mem_ball_of_common_denominator [CharP S p] (hn : 0 < n) (he : 0 < e) {k : ℕ}
    (le : k * (1 + n) ≤ e) (hu : v.WittSizeLE K n c u)
    (hz : ∀ l, v.WittSizeLE K n (τ l + c) (u * z l)) {a : S}
    (ha : ∀ r ≥ 0, (∀ l, v.WittSizeLE K n (τ l + r) (z l)) →
      a ∈ v.ball K ((γ + k * r) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  refine hu.mem_ball_of_clear_denominator (w := 1) hn he (by simpa using hz) fun s hs z_le ↦ ?_
  have mem : a ∈ v.ball K ((γ + k * ((1 + n) * s)) * p ^ (n - 1)) :=
    ha _ (by positivity) (by simpa using z_le)
  refine ball_mono ?_ mem
  grw [← le, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc (k : ℝ)]
end WittSizeLE
end Jet
section Polydisc
variable {K S T σ : Type*} [CommRing K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  (v : Valuation S ℝ≥0) (p n : ℕ) (w : σ → ℝ)
noncomputable def polydiscNorm : Valuation (JetRing S σ n) ℝ≥0 :=
  v.monoidGauss ⟨fun I ↦ (exp (I.weight (coordWeight p n w))).toNNReal, by simp,
    by simp [exp_add, toNNReal_mul, exp_nonneg]⟩
variable {v p n w}
@[simp] theorem polydiscNorm_C (a : S) : v.polydiscNorm p n w (C a) = v a :=
  (v.supTerms_single ..).trans (by simp)
@[simp] theorem coe_polydiscNorm_X (s) :
    v.polydiscNorm p n w (X s) = exp (coordWeight p n w s) :=
  (congrArg _ (v.supTerms_single ..)).trans (by simp [Finsupp.weight_single, exp_nonneg])
variable [v.IsTrivialOn K] {v' : Valuation T ℝ≥0} [v'.IsTrivialOn K] {c : ℝ}
  {F : JetRing S σ n}
instance : (v.polydiscNorm p n w).IsTrivialOn K :=
  ⟨fun a ha ↦ (polydiscNorm_C _).trans (IsTrivialOn.eq_one a ha)⟩
theorem mem_ball_polydiscNorm : F ∈ (v.polydiscNorm p n w).ball K c ↔
    ∀ I : WittIndex σ n →₀ ℕ, F.coeff I ∈ v.ball K (c - I.weight (coordWeight p n w)) := by
  rw [mem_ball, ← le_toNNReal_iff_coe_le (exp_nonneg c)]
  refine (v.supTerms_le_iff _).trans ?_
  simp [mem_ball, ← NNReal.coe_le_coe, exp_nonneg, exp_sub, le_div_iff₀, exp_pos]
theorem coeff_mem_ball_of_weight_le {ℓ : σ → ℝ} {r s j γ : ℝ} {I}
    (hF : F ∈ (v.polydiscNorm p n fun k ↦ -(r + s * ℓ k)).ball K c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (low : monomialWeight p I ≤ j) (light : I.weight (coordWeight p n ℓ) ≤ γ) :
    F.coeff I ∈ v.ball K (c + (j * r + s * γ)) := by
  have weight_eq : I.weight (coordWeight p n fun k ↦ -(r + s * ℓ k)) =
      -(monomialWeight p I * r + s * I.weight (coordWeight p n ℓ)) := by
    simp [Finsupp.weight_apply, Finsupp.sum, coordWeight, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib, mul_assoc, mul_left_comm, add_comm]
  refine ball_mono ?_ (mem_ball_polydiscNorm.1 hF I)
  grw [weight_eq, sub_neg_eq_add, low, light]
theorem eval_mem_ball_of_mem_ball_polydiscNorm [Algebra S T]
    (extends_eq : ∀ a, v' (algebraMap S T a) = v a) {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) (hF : F ∈ (v.polydiscNorm p n w).ball K c) :
    WittJet.eval S n z F ∈ v'.ball K c := by
  rw [WittJet.eval, aeval_def, eval₂_eq]
  refine sum_mem fun I _ ↦ ?_
  have coeff_mem : algebraMap S T (F.coeff I) ∈ v'.ball K (c - I.weight (coordWeight p n w)) := by
    simpa only [mem_ball, extends_eq] using mem_ball_polydiscNorm.1 hF I
  have monomial_mem :
      ∏ i ∈ I.support, (z i.1).coeff i.2 ^ I i ∈ v'.ball K (I.weight (coordWeight p n w)) :=
    SetLike.prod_pow_mem_graded _ _ _ _ fun ⟨l, j, hj⟩ _ ↦ hz l j hj
  simpa using mul_mem_ball coeff_mem monomial_mem
theorem wittSizeLE_genericWittPoint (l : σ) :
    (v.polydiscNorm p n w).WittSizeLE K n (w l) (genericWittPoint p S n l) :=
  isIsobaricBelow_genericWittPoint fun j ↦ by simp [mem_ball, coordWeight]
variable {M : Type*} [AddCommMonoid M] {ω ω' ω₀ : σ → M} {A A' : Set M}
variable (v K p ω A) in
def HasSmallTerms (c : ℝ) (F : JetRing S σ n) : Prop :=
  ∀ I : WittIndex σ n →₀ ℕ, I.weight (coordWeight p n ω) ∈ A → F.coeff I ∈ v.ball K c
theorem HasSmallTerms.mono {s : ℝ} (small : v.HasSmallTerms K p ω A c F) (le : c ≤ s) :
    v.HasSmallTerms K p ω A s F :=
  fun I mem ↦ ball_mono le (small I mem)
theorem HasSmallTerms.of_mem_weightLE [PartialOrder M] [IsOrderedAddMonoid M] {b : M}
    (small : v.HasSmallTerms K p ω₀ A c F) (lower : IsLowerSet A) (eq : ∀ l, ω₀ l = ω l + ω' l)
    (hF : F ∈ weightLE S (coordWeight p n ω') b) (hA : ∀ a ∈ A', a + b ∈ A) :
    v.HasSmallTerms K p ω A' c F := fun I mem ↦ by
  by_cases! occurs : I ∉ F.support
  · simp [notMem_support_iff.1 occurs]
  refine small I (lower ?_ (hA _ mem))
  grw [funext eq, weight_coordWeight_add, mem_weightLE.1 hF I occurs]
variable [Fact p.Prime] {f : S →+* T} (extends_eq : ∀ a, v' (f a) = v a)
include extends_eq
theorem WittSizeLE.map {y : WittVector p S} (hy : v.WittSizeLE K n c y) :
    v'.WittSizeLE K n c (y.map f) :=
  fun j hj ↦ by simpa [mem_ball, extends_eq] using hy j hj
theorem wittSizeLE_dotProduct [Fintype σ] {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) {a : σ → WittVector p S}
    (ha : ∀ l, v.WittSizeLE K n (c - w l) (a l)) :
    v'.WittSizeLE K n c (WittVector.map f ∘ a ⬝ᵥ z) :=
  .sum fun l _ ↦ by simpa using ((ha l).map extends_eq).mul (hz l)
end Polydisc
section Trivial
variable {K S σ : Type*} [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [DecidablePred fun a : S ↦ a = 0]
instance : (1 : Valuation S ℝ≥0).IsTrivialOn K := ⟨fun a ha ↦ by simp [one_apply_def, ha]⟩
theorem mem_ball_one {a : S} {c : ℝ} : a ∈ (1 : Valuation S ℝ≥0).ball K c ↔ (a ≠ 0 → 0 ≤ c) := by
  by_cases zero : a = 0 <;> simp [zero, mem_ball, one_apply_def]
end Trivial
end Valuation
variable {K S : Type*} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S] {v : Valuation S ℝ≥0}
  [v.IsTrivialOn K]
open Polynomial in
theorem Valuation.exists_isRoot_one_le_aeval {f : K[X]} (degree_ne : f.degree ≠ 0)
    (separable : f.Separable) (b : S) :
    ∃ a, f.IsRoot a ∧ ∀ g, f = (.X - .C a) * g → 1 ≤ v (g.aeval b) := by
  let l (a : K) := b - algebraMap K S a
  obtain ⟨a, root, nearest⟩ := Set.exists_min_image _ (v <| l ·)
    (finite_setOfPred_isRoot separable.ne_zero) (IsAlgClosed.exists_root _ degree_ne)
  refine ⟨a, root, ?_⟩
  rintro g rfl
  have not_root : ¬g.IsRoot a := by simpa using separable.aeval_derivative_ne_zero root
  have far (a') (ha' : a' ∈ g.roots) := calc
    1 = v (algebraMap K S (a' - a)) :=
      (IsTrivialOn.eq_one _ (sub_ne_zero.2 (ne_of_mem_of_not_mem ha' (by simp_all)))).symm
    _ = v (l a - l a') := by simp [l]
    _ ≤ v (l a') := v.map_sub_le (nearest a' (by simp_all)) le_rfl
  have lead : v (algebraMap K S g.leadingCoeff) = 1 := IsTrivialOn.eq_one _ fun _ ↦ by simp_all
  rw [(IsAlgClosed.splits g).eq_prod_roots]
  simpa [map_multiset_prod, lead, l] using
    Multiset.one_le_prod_of_one_le (Multiset.forall_mem_map_iff.2 far)
open Valuation Polynomial in
theorem WittJet.exists_root_wittSizeLE_sub_mul {p m d : ℕ} [Fact p.Prime] [CharP K p] [CharP S p]
    {f : (WittVector p K)[X]} (degree_le : f.natDegree ≤ d)
    (degree_ne : (f.map WittVector.constantCoeff).degree ≠ 0)
    (separable : (f.map WittVector.constantCoeff).Separable) {s : ℝ} (hs : 0 ≤ s)
    {β : WittVector p S} (hβ : v.WittSizeLE K (m + 1) s β) :
    ∃ α : f.rootSet (WittVector p K), ∀ r y,
      v.WittSizeLE K (m + 1) r (f.eval₂ (WittVector.map (algebraMap K S)) β * y) →
        v.WittSizeLE K (m + 1) (r + m * (d * s)) ((β - map (algebraMap K S) α.1) * y) := by
  obtain ⟨a, root, nearest⟩ := v.exists_isRoot_one_le_aeval degree_ne separable (β.coeff 0)
  obtain ⟨α, lift, rfl⟩ := exists_isRoot_lift (constantCoeff_surjective p) root
    (separable.aeval_derivative_ne_zero root)
  have ne_zero : f ≠ 0 := ne_zero_of_map (f := mapRingHom _) separable.ne_zero
  refine ⟨⟨α, (mem_rootSet_of_ne ne_zero).2 lift⟩, fun r y small ↦ ?_⟩
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 lift
  let U := g.eval₂ (WittVector.map (algebraMap K S)) β
  have coeff_eq : (g.map WittVector.constantCoeff).aeval (β.coeff 0) = U.coeff 0 :=
    (g.eval₂_map ..).trans (g.hom_eval₂ (WittVector.map _) WittVector.constantCoeff β).symm
  have one_le : 1 ≤ v (U.coeff 0) := coeff_eq ▸ nearest _ (by simp)
  have g_le : g.natDegree ≤ d := (natDegree_le_of_dvd (dvd_mul_left ..) ne_zero).trans degree_le
  have hU : v.WittSizeLE K (m + 1) (d * s) U := .sum fun i hi ↦ by
    refine WittSizeLE.mono ((IsIsobaricBelow.const _).mul (hβ.pow i)) ?_
    grw [zero_add, nsmul_eq_mul, le_natDegree_of_mem_supp i hi, g_le]
  have quotient_le : v.WittSizeLE K (m + 1) (r + m * (d * s) - ((1 : ℕ) + m) * log (v (U.coeff 0)))
      ((β - map (algebraMap K S) α) * y) := hU.of_pow_mul le_rfl (one_pos.trans_le one_le).ne'
    (by simpa [U, mul_left_comm, mul_assoc] using small)
  exact quotient_le.mono (sub_le_self _ (mul_nonneg (by positivity) (log_nonneg one_le)))
end

-- Lib.WittJet.Disc
section
open MvPolynomial WittJet
open scoped NNReal
noncomputable section
namespace Valuation
variable {ι K S : Type*} {p : ℕ} [Fact p.Prime] [CommRing K] [CommRing S]
    [Algebra K S] {n : ℕ}
  {v : Valuation S ℝ≥0} {x : ι → WittVector p S} {c s t ρ : ℝ} {F : JetRing K ι n}
variable (v x ρ) in
def wittDiscNorm : Valuation (JetRing K ι n) ℝ≥0 :=
  (v.polydiscNorm p n fun _ ↦ ρ).comap (translate (K := K) n x : JetRing K ι n →+* JetRing S ι n)
variable [v.IsTrivialOn K]
instance : (v.wittDiscNorm x ρ : Valuation (JetRing K ι n) _).IsTrivialOn K where
  eq_one a ha := by
    rw [wittDiscNorm, comap_apply, RingHom.coe_coe, AlgHom.commutes, IsTrivialOn.eq_one a ha]
theorem mem_ball_wittDiscNorm_iff_translate : F ∈ (v.wittDiscNorm x ρ).ball K c ↔
    translate n x F ∈ (v.polydiscNorm p n fun _ ↦ ρ).ball K c := Iff.rfl
theorem mem_ball_wittDiscNorm : F ∈ (v.wittDiscNorm x ρ).ball K c ↔
    ∀ I, (translate n x F).coeff I ∈ v.ball K (c - monomialWeight p I * ρ) := by
  simp only [mem_ball_wittDiscNorm_iff_translate, mem_ball_polydiscNorm, weight_coordWeight_const,
    nsmul_eq_mul]
theorem hasseDeriv_mem_ball_wittDiscNorm (hF : F ∈ (v.wittDiscNorm x ρ).ball K c) (I) :
    hasseDeriv p K I F ∈ (v.wittDiscNorm x ρ).ball K (c - monomialWeight p I * ρ) := by
  let gauss := v.polydiscNorm p n fun _ : ι ↦ ρ
  have taylor : translate n (genericWittPoint p S n) (translate n x F) ∈
      (gauss.polydiscNorm p n fun _ ↦ ρ).ball K c := by
    rw [translate_eq_eval (genericWittPoint p S n)]
    exact eval_mem_ball_of_mem_ball_polydiscNorm (by simp [gauss]) (fun l ↦
      ((wittSizeLE_genericWittPoint l).map polydiscNorm_C).add (wittSizeLE_genericWittPoint l)) hF
  have cauchy := mem_ball_polydiscNorm.1 taylor I
  rwa [← hasseDeriv_eq_coeff_taylor, ← translate_hasseDeriv, weight_coordWeight_const, nsmul_eq_mul]
    at cauchy
theorem mem_ball_wittDiscNorm_of_mem_totalWeightLE {k : ℕ} (hs : 0 ≤ s)
    (hx : ∀ l, v.WittSizeLE K n s (x l)) (hρ : ρ ≤ s) (hF : F ∈ totalWeightLE p K n k) :
    F ∈ (v.wittDiscNorm x ρ).ball K (k * s) := by
  rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval, ← nsmul_eq_mul]
  exact eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs
    (fun l ↦ ((hx l).map polydiscNorm_C).add ((wittSizeLE_genericWittPoint l).mono hρ)) hF
variable (v x) in
abbrev HasOrderAt (t : ℕ) (c : ℝ) (F : JetRing K ι n) : Prop :=
  v.HasSmallTerms K p (1 : ι → ℕ) (.Iio t) c (translate n x F)
theorem HasOrderAt.mem_ball {t : ℕ} (order : v.HasOrderAt x t (c - t * ρ) F) (hρ : 0 ≤ ρ)
    (on_unit_disc : F ∈ (v.wittDiscNorm x 0).ball K c) :
    F ∈ (v.wittDiscNorm x (-ρ)).ball K (c - t * ρ) := by
  rw [mem_ball_wittDiscNorm] at on_unit_disc ⊢
  intro I
  obtain low | high := lt_or_ge (monomialWeight p I : ℝ) t
  · exact ball_mono (by simpa using by positivity) (order I (Nat.cast_lt.1 low))
  · exact ball_mono (by nlinarith) (on_unit_disc I)
theorem three_circles (on_unit_disc : F ∈ (v.wittDiscNorm x 0).ball K c)
    (on_small_disc : F ∈ (v.wittDiscNorm x (-s)).ball K (c - t * s)) (hρ : 0 ≤ ρ) (le : ρ ≤ s) :
    F ∈ (v.wittDiscNorm x (-ρ)).ball K (c - t * ρ) := by
  rw [mem_ball_wittDiscNorm] at on_unit_disc on_small_disc ⊢
  intro I
  obtain low | high := le_total (monomialWeight p I : ℝ) t
  · exact ball_mono (by nlinarith) (on_small_disc I)
  · exact ball_mono (by nlinarith) (on_unit_disc I)
end Valuation
namespace WittJet
open Valuation
variable {p : ℕ} [Fact p.Prime] {K ι : Type*} [Field K] {n d : ℕ} {F : JetRing K ι n} {y : ℝ}
open Classical in
variable (p K ι n) in
abbrev weightValuation : Valuation (JetRing K ι n) ℝ≥0 :=
  wittDiscNorm (1 : Valuation K ℝ≥0) (0 : ι → WittVector p K) 1
theorem mem_ball_weightValuation_natCast :
    F ∈ (weightValuation p K ι n).ball K d ↔ F ∈ totalWeightLE p K n d := by
  simp [mem_ball_wittDiscNorm, mem_ball_one, mem_weightLE]
theorem one_le_weightValuation (ne : F ≠ 0) : 1 ≤ weightValuation p K ι n F := by
  obtain ⟨a, ha⟩ := support_nonempty.2 ne
  refine le_trans ?_ (le_supTerms _ _ (translate n 0 F) a)
  simp [one_apply_def, mem_support_iff.1 ha, weight_coordWeight_const, Real.one_le_toNNReal]
theorem hasseDeriv_mem_ball_weightValuation (hF : F ∈ (weightValuation p K ι n).ball K y) (I) :
    hasseDeriv p K I F ∈ (weightValuation p K ι n).ball K (y - monomialWeight p I) := by
  simpa using hasseDeriv_mem_ball_wittDiscNorm hF I
theorem hasseDeriv_mem_totalWeightLE {I e} (hF : F ∈ totalWeightLE p K n d)
    (le : d ≤ e + monomialWeight p I) : hasseDeriv p K I F ∈ totalWeightLE p K n e := by
  rw [← mem_ball_weightValuation_natCast] at hF ⊢
  exact ball_mono (sub_le_iff_le_add.2 (mod_cast le)) (hasseDeriv_mem_ball_weightValuation hF I)
theorem hasseDeriv_eq_C_of_le_monomialWeight {I} (hF : F ∈ totalWeightLE p K n d)
    (hI : d ≤ monomialWeight p I) : hasseDeriv p K I F = C (F.coeff I) := by
  have weight_zero : hasseDeriv p K I F ∈ totalWeightLE p K n 0 :=
    hasseDeriv_mem_totalWeightLE hF (by simpa)
  conv_rhs => rw [← translate_zero (p := p) F, coeff_translate, eval_zero]
  exact totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 (totalDegree_le_of_mem_totalWeightLE weight_zero))
end WittJet
end
end

-- Lib.WittJet.IntegerPower
section
open MvPolynomial WittJet WittVector SetLike
noncomputable section
namespace Valuation
variable {p : ℕ} [Fact p.Prime] {K S κ : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
  {v : Valuation S NNReal} [v.IsTrivialOn K] {ℓ : κ → ℝ} {c : ℝ}
variable (v K n) in
structure IsLinearApprox (τ c : ℝ) (y dy y' : WittVector p S) : Prop where
  size : v.WittSizeLE K n c y
  deriv : v.WittSizeLE K n (c + τ) dy
  error : v.WittSizeLE K n (c + τ + τ) (y' - y - dy)
namespace IsLinearApprox
open Finset
variable {τ c' : ℝ} {y dy y' z dz z' : WittVector p S}
theorem linear (hy : v.WittSizeLE K n c y) (hdy : v.WittSizeLE K n (c + τ) dy) :
    v.IsLinearApprox K n τ c y dy (y + dy) :=
  ⟨hy, hdy, by simpa using .zero⟩
theorem const (hy : v.WittSizeLE K n c y) : v.IsLinearApprox K n τ c y 0 y := by
  simpa using linear hy .zero
theorem add (hy : v.IsLinearApprox K n τ c y dy y') (hz : v.IsLinearApprox K n τ c z dz z') :
    v.IsLinearApprox K n τ c (y + z) (dy + dz) (y' + z') where
  size := hy.size.add hz.size
  deriv := hy.deriv.add hz.deriv
  error := by simpa only [add_sub_add_comm] using hy.error.add hz.error
theorem mono (hy : v.IsLinearApprox K n τ c y dy y') (le : c ≤ c') :
    v.IsLinearApprox K n τ c' y dy y' :=
  ⟨hy.size.mono le, hy.deriv.mono (by gcongr), hy.error.mono (by gcongr)⟩
variable (hτ : τ ≤ 0)
include hτ
theorem wittSizeLE_sub (hy : v.IsLinearApprox K n τ c y dy y') :
    v.WittSizeLE K n (c + τ) (y' - y) := by
  simpa using (hy.error.mono (add_le_of_nonpos_right hτ)).add hy.deriv
theorem mul (hy : v.IsLinearApprox K n τ c y dy y') (hz : v.IsLinearApprox K n τ c' z dz z') :
    v.IsLinearApprox K n τ (c + c') (y * z) (dy * z + y * dz) (y' * z') := by
  have mul {a b : WittVector p S} {s t u} (ha : v.WittSizeLE K n s a) (hb : v.WittSizeLE K n t b)
      (eq : s + t = u := by ring) : v.WittSizeLE K n u (a * b) := eq ▸ ha.mul hb
  refine ⟨mul hy.size hz.size, .add (mul hy.deriv hz.size) (mul hy.size hz.deriv), ?_⟩
  rw [show y' * z' - y * z - (dy * z + y * dz) =
    (y' - y - dy) * z + y * (z' - z - dz) + (y' - y) * (z' - z) by ring]
  exact .add (.add (mul hy.error hz.size) (mul hy.size hz.error))
    (mul (hy.wittSizeLE_sub hτ) (hz.wittSizeLE_sub hτ))
theorem taylor {σ : Type} [Fintype σ] (hc : 0 ≤ c) {x dx x' : σ → WittVector p S}
    (hx : ∀ l, v.IsLinearApprox K n τ c (x l) (dx l) (x' l)) {f : MvPolynomial σ (WittVector p K)}
    {d : ℕ} (hf : f.totalDegree ≤ d) : v.IsLinearApprox K n τ (d * c) (valueAt x f)
      (∑ l, valueAt x (pderiv l f) * dx l) (valueAt x' f) := by
  classical
  let 𝒜 (s : ℝ) : AddSubmonoid (MvPolynomial σ (WittVector p K)) :=
    { carrier := {f | v.IsLinearApprox K n τ s (valueAt x f)
        (∑ l, valueAt x (pderiv l f) * dx l) (valueAt x' f)}
      zero_mem' := (by simpa using const .zero), add_mem' hf hg := by simpa [add_mul, sum_add_distrib] using add hf hg }
  have C_mem (r) : C r ∈ 𝒜 0 := by simpa [𝒜] using const (.const r)
  have X_mem (l) : X l ∈ 𝒜 c := by simpa [𝒜, Pi.single_apply, apply_ite] using hx l
  have : GradedMonoid 𝒜 :=
    { one_mem := C_mem 1
      mul_mem _ _ _ _ hf hg := by
        simpa [𝒜, mul_add, sum_add_distrib, mul_sum, mul_comm, mul_left_comm, add_comm]
          using mul hτ hf hg }
  have f_mem : f.eval₂ C X ∈ 𝒜 (d • c) := eval₂_mem_of_mem_weightLE 𝒜
    (fun _ _ le _ hf ↦ mono hf le) C_mem X_mem (mem_weightLE_of_totalDegree_le hc hf)
  rwa [eval₂_eta, nsmul_eq_mul] at f_mem
end IsLinearApprox
theorem exists_isLinearApprox_zpow {T : Type} [Field T] [Algebra K T] [CharP T p]
    {v : Valuation T NNReal} [v.IsTrivialOn K] {α : WittVector p T} {τ : ℝ}
    (hα : v.WittSizeLE K (n + 1) τ α) (hτ : τ < 0) :
    ∃ θ : (WittVector p T)ˣ, θ = 1 + α ∧ v (θ.val.coeff 0) = 1 ∧
      ∀ (j : ℤ) {c y dy y'}, v.IsLinearApprox K (n + 1) τ c y dy y' →
        v.IsLinearApprox K (n + 1) τ c y (dy + y * j • α) (y' * (θ ^ j).val) := by
  have size : v.WittSizeLE K (n + 1) 0 (1 + α) := .add .one (hα.mono hτ.le)
  have small : v (α.coeff 0) < 1 :=
    (hα.coeff_zero_mem n.succ_pos).trans_lt (Real.exp_lt_one_iff.2 hτ)
  have norm : v ((1 + α).coeff 0) = 1 := by
    simpa [add_coeff_zero] using v.map_one_add_of_lt small
  obtain ⟨θ, eq⟩ := isUnit_of_coeff_zero_ne_zero (1 + α) fun zero ↦ by simp [zero] at norm
  rw [← eq] at size norm
  have inv_le : v.WittSizeLE K (n + 1) 0 θ⁻¹.val := by
    simpa [norm] using size.zpow (-1)
  have self : v.IsLinearApprox K (n + 1) τ 0 1 α θ := eq ▸ .linear .one (by simpa)
  have error_eq : θ⁻¹.val - 1 - -α = θ⁻¹.val * α * α := by
    linear_combination (1 - α) * (θ.inv_mul - θ⁻¹.val * eq)
  have inv : v.IsLinearApprox K (n + 1) τ 0 1 (-α) θ⁻¹.val :=
    { size := .one
      deriv := by simpa using IsIsobaricBelow.zero.sub hα
      error := error_eq ▸ (inv_le.mul hα).mul hα }
  refine ⟨θ, eq, norm, fun j c y dy y' hy ↦ ?_⟩
  induction j with
  | zero => simpa
  | succ j ih => simpa [zpow_add, add_mul, mul_add, add_assoc, mul_assoc] using ih.mul hτ.le self
  | pred j ih =>
    simpa [sub_eq_add_neg, zpow_add, add_mul, mul_add, add_assoc, mul_assoc] using ih.mul hτ.le inv
theorem eval_mem_ball_of_mem_ball_wittDiscNorm {T : Type} [CommRing T] [Algebra K T] [Algebra S T]
    [IsScalarTower K S T] {v' : Valuation T NNReal} [v'.IsTrivialOn K]
    (extends_eq : ∀ a, v' (algebraMap S T a) = v a) {x : κ → WittVector p S}
    {Z : κ → WittVector p T} {F : JetRing K κ n} {ρ : ℝ} (hF : F ∈ (v.wittDiscNorm x ρ).ball K c)
    (near : ∀ l, v'.WittSizeLE K n ρ (Z l - (x l).map (algebraMap S T))) :
    eval K _ Z F ∈ v'.ball K c := by
  simpa [eval_translate] using eval_mem_ball_of_mem_ball_polydiscNorm extends_eq near hF
variable (K p v) in
theorem exists_extends_fractionRing [CharP S p] :
    let T := FractionRing (S ⧸ v.supp)
    ∃ (v' : Valuation T NNReal) (_ : v'.IsTrivialOn K) (_ : CharP T p),
      ∀ a, v' (algebraMap S T a) = v a := by
  intro T
  obtain ⟨v', comap_eq⟩ := exists_comap_eq_of_isFractionRing T (v.onQuot le_rfl) v.supp_quot_supp
  have extends_eq (a) : v' (algebraMap S T a) = v a :=
    DFunLike.congr_fun comap_eq (Ideal.Quotient.mk _ a)
  refine ⟨v', ⟨fun a ha ↦ ?_⟩, (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_, extends_eq⟩
  · rw [IsScalarTower.algebraMap_apply K S, extends_eq, IsTrivialOn.eq_one a ha]
  · simp [← map_natCast (algebraMap S T)]
variable (K p v n ℓ) in
theorem exists_eval_eq_polydiscNorm [CharP S p] :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (_ : Algebra S T) (_ : IsScalarTower K S T)
      (_ : CharP T p) (v' : Valuation T NNReal) (_ : v'.IsTrivialOn K) (Z : κ → WittVector p T),
      (∀ a, v' (algebraMap S T a) = v a) ∧
      (∀ j, v'.WittSizeLE K n (ℓ j) (Z j)) ∧
      ∀ f, v' (eval S n Z f) = v.polydiscNorm p n ℓ f := by
  let T := FractionRing (JetRing S κ n ⧸ (v.polydiscNorm p n ℓ).supp)
  obtain ⟨v', _, _, norm_eq⟩ := (v.polydiscNorm p n ℓ).exists_extends_fractionRing p K
  obtain ⟨Z, eval_eq⟩ := exists_eval_eq (p := p) (IsScalarTower.toAlgHom S (JetRing S κ n) T)
  have generic (f) : v' (eval S n Z f) = v.polydiscNorm p n ℓ f := eval_eq ▸ norm_eq f
  have size (l) : v'.WittSizeLE K n (ℓ l) (Z l) := fun j hj ↦ by
    simpa [mem_ball, coordWeight] using NNReal.coe_mono (generic (X ⟨l, j, hj⟩)).le
  exact ⟨T, _, _, _, inferInstance, ‹_›, v', ‹_›, Z, fun a ↦ by simpa using generic (C a), size,
    generic⟩
end Valuation
end
end

-- New.WittVanishing.JetElimination.Defs
section
abbrev sourceTypeUp1137.{u} {α : Sort u} (_ : α) : Sort u := α
open MvPolynomial Valuation
open scoped NNReal
noncomputable section
namespace WittJet
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {n : ℕ} {F : JetRing K ι n}
  {y y' η η' : ℝ}
variable (p ι K n) in
structure Disc where
  {S : Type}
  [commRing : CommRing S]
  [algebra : Algebra K S]
  v : Valuation S ℝ≥0
  [isTrivialOn : v.IsTrivialOn K]
  x : ι → WittVector p S
  σ : ℝ≥0
  ρ : ℝ≥0
  size_le l : v.WittSizeLE K n σ (x l)
instance srcUp11371 : sourceTypeUp1137 (@Disc.commRing) := @Disc.commRing
instance srcUp11372 : sourceTypeUp1137 (@Disc.algebra) := @Disc.algebra
instance srcUp11373 : sourceTypeUp1137 (@Disc.isTrivialOn) := @Disc.isTrivialOn
abbrev Disc.ofType (D : Disc p ι K n) (c : ℝ × ℝ) : Submodule K (JetRing K ι n) :=
  (D.v.wittDiscNorm D.x (-D.ρ)).ball K (c.1 * D.σ - c.2 * D.ρ)
variable (p F) in
abbrev discsOfType (c : ℝ × ℝ) : Set (Disc p ι K n) := {D | F ∈ D.ofType c}
variable {𝒟 : Set (Disc p ι K n)} {c : ℝ × ℝ}
variable (𝒟 c) in
def smallOn : Submodule K (JetRing K ι n) where
  carrier := {F | F ∈ (weightValuation p K ι n).ball K c.1 ∧ ∀ D ∈ 𝒟, F ∈ D.ofType c}
  zero_mem' := (by simp); add_mem' := by simp +contextual [add_mem]
  smul_mem' := by simp +contextual [Submodule.smul_mem]
theorem mem_smallOn_of_weight_le {d : ℕ} (hF : F ∈ totalWeightLE p K n d) :
    F ∈ smallOn 𝒟 (d, 0) := by
  refine ⟨mem_ball_weightValuation_natCast.2 hF, fun D _ ↦ ?_⟩
  simpa [Disc.ofType] using
    mem_ball_wittDiscNorm_of_mem_totalWeightLE D.σ.2 D.size_le ((neg_nonpos.2 D.ρ.2).trans D.σ.2) hF
instance : SetLike.GradedMonoid (smallOn 𝒟) where
  one_mem := ⟨by simp [mem_ball], by simp [mem_ball]⟩
  mul_mem _ _ _ _ hF hG := by
    refine ⟨mul_mem_ball hF.1 hG.1, fun D hD ↦ ?_⟩
    simpa [Disc.ofType, add_mul, sub_add_sub_comm] using mul_mem_ball (hF.2 D hD) (hG.2 D hD)
theorem mem_smallOn_of_pow_mem {m : ℕ} (hm : m ≠ 0)
    (hF : F ^ m ∈ smallOn 𝒟 (m • c)) :
    F ∈ smallOn 𝒟 c := by
  refine ⟨(pow_mem_ball_iff hm).1 (by simpa using hF.1), fun D hD ↦ ?_⟩
  have on_disc : F ^ m ∈ D.ofType (m • c) := hF.2 D hD
  exact (pow_mem_ball_iff hm).1 (by simpa [Disc.ofType, mul_sub, mul_assoc] using on_disc)
theorem smallOn_mono (hy : y ≤ y') (hη : η' ≤ η) :
    smallOn 𝒟 (y, η) ≤ smallOn 𝒟 (y', η') := by
  refine fun _ hF ↦ ⟨ball_mono hy hF.1, fun D hD ↦ ball_mono ?_ (hF.2 D hD)⟩
  dsimp only
  gcongr
theorem hasseDeriv_mem_smallOn (hF : F ∈ smallOn 𝒟 (y, η)) {I} (hy : y ≤ y')
    (hI : η' ≤ η - monomialWeight p I) : hasseDeriv p K I F ∈ smallOn 𝒟 (y', η') := by
  refine smallOn_mono hy hI ⟨ball_mono (sub_le_self _ (by positivity))
    (hasseDeriv_mem_ball_weightValuation hF.1 I), fun D hD ↦ ?_⟩
  simpa [Disc.ofType, sub_mul, sub_add] using hasseDeriv_mem_ball_wittDiscNorm (hF.2 D hD) I
variable (𝒟) in
def HasEliminant (S : Set (WittIndex ι n)) (C : ℝ) : Prop :=
  ∃ η > 0, ∃ R ∈ supported K S, R ≠ 0 ∧ R ∈ smallOn 𝒟 (C * η, η)
def eliminationDegree (b N : ℕ) : ℕ := (b * N + 2) ^ (b + 2)
theorem le_eliminationDegree {b : ℕ} (hb : 0 < b) (N : ℕ) : N ≤ eliminationDegree b N :=
  calc N ≤ b * N + 2 := by nlinarith
    _ ≤ eliminationDegree b N := Nat.le_self_pow (by omega) _
end WittJet
end
end

-- Lib.Padic.Ring.Basic
section
variable (p : ℕ) {A B : Type} [CommRing A] [CommRing B]
theorem Ideal.map_mem_pow {I : Ideal A} {J : Ideal B} {f : A →+* B} (le : I ≤ J.comap f) {m : ℕ}
    {a : A} (mem : a ∈ I ^ m) : f a ∈ J ^ m :=
  le_comap_pow f m (pow_right_mono le m mem)
theorem Ideal.mem_span_singleton_pow {π a : A} {n : ℕ} : a ∈ span {π} ^ n ↔ π ^ n ∣ a := by
  rw [span_singleton_pow, mem_span_singleton]
theorem smodEq_span_singleton_pow_iff {π a b : A} {n : ℕ} :
    a ≡ b [SMOD (Ideal.span {π} ^ n • ⊤ : Ideal A)] ↔ π ^ n ∣ a - b := by
  simp [SModEq.sub_mem, Ideal.mem_span_singleton_pow]
theorem IsHausdorff.eq_zero_of_forall_pow_dvd {π a : A} [IsHausdorff (Ideal.span {π}) A]
    (dvd : ∀ n : ℕ, π ^ n ∣ a) : a = 0 :=
  IsHausdorff.haus' (I := Ideal.span {π}) a fun n ↦ by
    simpa only [smodEq_span_singleton_pow_iff, sub_zero] using dvd n
theorem RingHom.ext_of_natCast_dvd_sub {p : ℕ} [IsHausdorff (Ideal.span {(p : B)}) B]
    {f g : A →+* B} (digit : ∀ a, ∃ c, f c = g c ∧ ↑p ∣ a - c) : f = g := by
  let d (a) := f a - g a
  refine ext fun a ↦ sub_eq_zero.1
    (IsHausdorff.eq_zero_of_mem_mul_span (.span {(p : B)}) (a := d) (fun a ↦ ?_) a)
  obtain ⟨c, same, b, eq⟩ := digit a
  rw [show d a = p * d b by simp [d, sub_eq_iff_eq_add.1 eq, same, mul_sub]]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) Ideal.mem_span_range_self
theorem RingHom.mem_range_of_forall_pow_dvd_sub {π : A} {ρ b : B} [IsPrecomplete (.span {π}) A]
    [IsHausdorff (.span {ρ}) B] {f : A →+* B} (dvd_iff : ∀ {n : ℕ} {a}, ρ ^ n ∣ f a ↔ π ^ n ∣ a)
    (approx : ∀ n : ℕ, ∃ a, ρ ^ n ∣ b - f a) : b ∈ f.range := by
  choose a ha using approx
  have cauchy {m n : ℕ} (le : m ≤ n) : π ^ m ∣ a m - a n :=
    dvd_iff.1 (by simpa using ((pow_dvd_pow _ le).trans (ha n)).sub (ha m))
  obtain ⟨c, limit⟩ :=
    IsPrecomplete.prec' (I := .span {π}) a fun le ↦ smodEq_span_singleton_pow_iff.2 (cauchy le)
  have close (n : ℕ) : ρ ^ n ∣ b - f c := by
    simpa using (ha n).add (dvd_iff.2 (smodEq_span_singleton_pow_iff.1 (limit n)))
  exact ⟨c, (sub_eq_zero.1 (IsHausdorff.eq_zero_of_forall_pow_dvd close)).symm⟩
theorem IsAdicComplete.of_pow_dvd {π : A} (separated : ∀ a, (∀ n : ℕ, π ^ n ∣ a) → a = 0)
    (converges : ∀ a : ℕ → A, (∀ m n : ℕ, m ≤ n → π ^ m ∣ a m - a n) →
      ∃ c, ∀ n : ℕ, π ^ n ∣ a n - c) : IsAdicComplete (Ideal.span {π}) A where
  haus' a small := separated a (by simpa only [smodEq_span_singleton_pow_iff, sub_zero] using small)
  prec' a cauchy := by
    simpa only [smodEq_span_singleton_pow_iff] using
      converges a fun _ _ le ↦ smodEq_span_singleton_pow_iff.1 (cauchy le)
theorem IsAdicComplete.of_le_of_pow_le {I J : Ideal A} [IsAdicComplete I A] {n : ℕ}
    (le : I ≤ J) (pow_le : J ^ n ≤ I) : IsAdicComplete J A := by
  let : WithIdeal A := ⟨I⟩
  obtain ⟨isOpen, small⟩ := isAdic_iff.1 (show IsAdic I from rfl)
  have adic_J : IsAdic J := isAdic_iff.2
    ⟨fun m ↦ Submodule.isOpen_mono (Ideal.pow_right_mono le m) (isOpen m), fun s hs ↦
      (small s hs).elim fun m subset ↦ ⟨n * m, by grw [pow_mul, pow_le, subset]⟩⟩
  rwa [adic_J.isAdicComplete_iff, ← IsAdic.isAdicComplete_iff (I := I) rfl]
theorem IsAdicComplete.isUnit_of_dvd_sub {π a u : A} [IsAdicComplete (Ideal.span {π}) A]
    (hu : IsUnit u) (dvd : π ∣ a - u) : IsUnit a := by
  have := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson (Ideal.span {π}))
  have congr : Ideal.Quotient.mk (Ideal.span {π}) a = Ideal.Quotient.mk _ u :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 dvd)
  exact isUnit_of_map_unit (Ideal.Quotient.mk (Ideal.span {π})) a (congr ▸ hu.map _)
theorem IsAdicComplete.isUnit_of_isCoprime {π a : A} [IsAdicComplete (Ideal.span {π}) A] :
    IsCoprime π a → IsUnit a := fun ⟨u, v, bezout⟩ ↦
  have near : π ∣ v * a - 1 := ⟨-u, by linear_combination bezout⟩
  isUnit_of_mul_isUnit_right (isUnit_of_dvd_sub isUnit_one near)
variable (A) in
theorem IsAdicComplete.exists_intCast_dvd_pow [Fact p.Prime] [IsAdicComplete (.span {(p : A)}) A]
    {m : ℤ} (hm : m ≠ 0) : ∃ k : ℕ, (m : A) ∣ p ^ k := by
  have prime := (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).irreducible
  obtain ⟨k, m, not_dvd, rfl⟩ := WfDvdMonoid.max_power_factor hm prime
  have coprime : IsCoprime (p : A) m := mod_cast (prime.coprime_iff_not_dvd.2 not_dvd).intCast
  exact ⟨k, by simp [(isUnit_of_isCoprime coprime).mul_right_dvd]⟩
theorem IsRegular.natCast [NeZero p] [IsAddTorsionFree A] : IsRegular (p : A) :=
  isLeftRegular_iff_isRegular.1 fun a b eq ↦
    (AddCommute.all a b).eq_of_nsmul_eq_nsmul (NeZero.ne p) (by simpa using eq)
theorem IsUnit.natCast [NeZero p] [Algebra ℚ A] : IsUnit (p : A) := by
  simpa using (NeZero.ne (p : ℚ)).isUnit.map (algebraMap ℚ A)
theorem IsRegular.of_dvd {a b : A} (regular : IsRegular a) (dvd : b ∣ a) : IsRegular b := by
  obtain ⟨c, rfl⟩ := dvd
  exact regular.of_mul_left
class IsPadicRing (p : semiOutParam ℕ) (A : Type) [CommRing A] : Prop
  extends IsAddTorsionFree A, IsAdicComplete (.span {(p : A)}) A
instance [IsPadicRing p A] [Nontrivial A] : Fact ¬IsUnit (p : A) :=
  ⟨fun unit ↦ one_ne_zero (IsHausdorff.eq_zero_of_forall_pow_dvd fun n ↦ (unit.pow n).dvd)⟩
instance [Fact p.Prime] : IsPadicRing p ℤ_[p] where
  toIsAdicComplete := PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance
variable {p} in
theorem IsPadicRing.of_isRegular [Fact p.Prime] (regular : IsRegular (p : A))
    (complete : IsAdicComplete (.span {(p : A)}) A) : IsPadicRing p A where
  eq_of_nsmul_eq_nsmul_of_addCommute m ne _ _ _ eq := by
    obtain ⟨k, dvd⟩ := IsAdicComplete.exists_intCast_dvd_pow p A (Int.natCast_ne_zero.2 ne)
    exact ((regular.pow k).of_dvd dvd).left (by simpa using eq)
variable {p}
def RingHom.EqModIdeal {R : Type} [CommRing R] (J : Ideal A) (x x' : R →+* A) : Prop :=
  ∀ f, x' f - x f ∈ J
namespace RingHom
variable {R R' : Type} [CommRing R] [CommRing R'] {J : Ideal A} {x x' x'' : R →+* A}
theorem EqModIdeal.refl (x : R →+* A) : EqModIdeal J x x := fun f ↦ by simp
theorem EqModIdeal.symm (h : EqModIdeal J x x') : EqModIdeal J x' x :=
  fun f ↦ by simpa using J.neg_mem (h f)
theorem EqModIdeal.trans (h : EqModIdeal J x x') (h' : EqModIdeal J x' x'') : EqModIdeal J x x'' :=
  fun f ↦ by
  simpa using J.add_mem (h' f) (h f)
theorem eqModIdeal_iff_comp_eq {π : A →+* B} (ker : RingHom.ker π = J) :
    EqModIdeal J x x' ↔ π.comp x' = π.comp x := by
  simp only [EqModIdeal, ← ker, sub_mem_ker_iff, RingHom.ext_iff, comp_apply]
end RingHom
section
variable {q : A} {q' : B} {F : Type} [FunLike F A B] {f : F}
  (map_mul : ∀ a, f (q * a) = q' * f a) (regular : IsRegular q')
  (reflects : ∀ a, q' ∣ f a → q ∣ a)
include map_mul regular reflects
theorem pow_dvd_of_pow_dvd_apply {k : ℕ} {a : A} (dvd : q' ^ k ∣ f a) : q ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, rfl⟩ := reflects a ((dvd_pow_self _ k.succ_ne_zero).trans dvd)
    rw [map_mul, pow_succ', regular.left.dvd_cancel_left] at dvd
    exact pow_succ' q k ▸ mul_dvd_mul_left _ (ih dvd)
theorem IsHausdorff.injective_of_dvd_apply [AddMonoidHomClass F A B] [IsHausdorff (.span {q}) A] :
    Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun _ zero ↦ eq_zero_of_forall_pow_dvd fun _ ↦
    pow_dvd_of_pow_dvd_apply map_mul regular reflects (by simp [zero])
end
variable (p) in
def RingHom.IsInjectiveMod (f : A →+* B) : Prop := ∀ a, (p : B) ∣ f a → (p : A) ∣ a
namespace RingHom.IsInjectiveMod
variable [NeZero p] [IsAddTorsionFree B] {f : A →+* B} (hf : f.IsInjectiveMod p)
include hf
theorem pow_dvd_iff {k : ℕ} {a : A} : (p : B) ^ k ∣ f a ↔ (p : A) ^ k ∣ a :=
  ⟨pow_dvd_of_pow_dvd_apply (by simp) (.natCast p) hf, (by simpa using map_dvd f ·)⟩
theorem mem_range_of_pow_mul_mem {k : ℕ} {b : B} (mem : (p : B) ^ k * b ∈ f.range) :
    b ∈ f.range := by
  obtain ⟨a, ha⟩ := mem
  obtain ⟨c, rfl⟩ := hf.pow_dvd_iff.1 (Dvd.intro _ ha.symm)
  exact ⟨c, ((IsRegular.natCast p).pow k).left (by simpa using ha)⟩
theorem injective [IsPadicRing p A] : Function.Injective f :=
  IsHausdorff.injective_of_dvd_apply (by simp) (.natCast p) hf
end RingHom.IsInjectiveMod
variable (p) in
class ConvergentDividedPowers (J : Ideal A) : Prop where
  pow_le : J ^ (p - 3 + 1) ≤ .span {(p : A)}
instance [NeZero p] [Algebra ℚ A] (J : Ideal A) : ConvergentDividedPowers p J :=
  ⟨by simp [Ideal.span_singleton_eq_top.2 (IsUnit.natCast p)]⟩
theorem ConvergentDividedPowers.pow_le_span [NeZero p] {J : Ideal A} [ConvergentDividedPowers p J] :
    J ^ p ≤ .span {(p : A)} :=
  (Ideal.pow_le_pow_right (by grind [NeZero.ne p])).trans pow_le
theorem ConvergentDividedPowers.pow_dvd_of_mem_pow [NeZero p] {J : Ideal A}
    [ConvergentDividedPowers p J] {a : ℕ} {x : A} (mem : x ∈ J ^ (p * a)) : (p : A) ^ a ∣ x := by
  grw [pow_mul, pow_le_span (J := J)] at mem
  exact Ideal.mem_span_singleton_pow.1 mem
variable (p) in
class NilpotentDividedPowers (J : Ideal A) : Prop extends ConvergentDividedPowers p J where
  span_le : Ideal.span {(p : A)} ≤ J
section
namespace NilpotentDividedPowers
end NilpotentDividedPowers
open NilpotentDividedPowers
open ConvergentDividedPowers
instance : NilpotentDividedPowers p (Ideal.span {(p : A)}) where
  pow_le := Ideal.pow_le_self (Nat.succ_ne_zero _)
  span_le := le_rfl
theorem NilpotentDividedPowers.span_singleton_of_dvd_of_dvd_pow {π : A} {e : ℕ} (le : e ≤ p - 3 + 1) (dvd : π ∣ p)
    (dvd_pow : ↑p ∣ π ^ e) : NilpotentDividedPowers p (Ideal.span {π}) where
  pow_le := by
    simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
      dvd_pow.trans (pow_dvd_pow π le)
  span_le := Ideal.span_singleton_le_span_singleton.2 dvd
variable (p) (J : Ideal A) [NilpotentDividedPowers p J]
instance (f : A →+* B) : NilpotentDividedPowers p (J.map f) where
  pow_le := by
    simpa [Ideal.map_span, Ideal.map_pow] using Ideal.map_mono (f := f) (pow_le (p := p) (J := J))
  span_le := by simpa [Ideal.map_span] using Ideal.map_mono (f := f) (span_le (p := p) (J := J))
theorem NilpotentDividedPowers.natCast_mem : (p : A) ∈ J := span_le (Ideal.mem_span_singleton_self _)
variable {p J} in
theorem RingHom.span_natCast_le_comap (f : B →+* A) : Ideal.span {(p : B)} ≤ J.comap f := by
  simpa using natCast_mem p J
instance NilpotentDividedPowers.isAdicComplete [IsPadicRing p A] : IsAdicComplete J A :=
  .of_le_of_pow_le (span_le (p := p)) pow_le
end
instance [IsDomain A] : FaithfulSMul A (AlgebraicClosure (FractionRing A)) :=
  .trans _ (FractionRing A) _
theorem MvPowerSeries.map_injective {σ : Type} {f : A →+* B} (injective : Function.Injective f) :
    Function.Injective (map (σ := σ) f) :=
  fun _ _ eq ↦ ext fun I ↦ injective congr(coeff I $eq)
theorem MvPowerSeries.eqModIdeal_comp_constantCoeff {σ : Type} [Fintype σ] {J : Ideal B}
    {j : A →+* B} {f : MvPowerSeries σ A →+* B} (hf : f.comp C = j) (mem : ∀ i, f (X i) ∈ J) :
    RingHom.EqModIdeal J (j.comp constantCoeff) f := by
  have le : idealOfVars σ A ≤ J.comap f := idealOfVars_le_iff.2 mem
  intro F
  have vanish : f (F - C (constantCoeff F)) ∈ J := le (by simp)
  rwa [map_sub, ← RingHom.comp_apply f C, hf] at vanish
theorem MvPowerSeries.ker_map_eq_span {p : ℕ} {σ : Type} {ρ : A →+* B}
    (ker : RingHom.ker ρ = Ideal.span {↑p}) : RingHom.ker (map (σ := σ) ρ) = Ideal.span {↑p} := by
  have fg : (RingHom.ker ρ).FG := ker ▸ Submodule.fg_span_singleton _
  simp [ker_map_of_fg ρ fg, ker, Ideal.map_span]
end

-- Lib.Padic.TwoAdicCongruence
section
open IsLocalRing IsUltrametricDist
variable {Ω : Type*} [NormedField Ω]
theorem norm_mul_le_of_norm_le_one {a x : Ω} {e : ℝ} (ha : ‖a‖ ≤ 1) (hx : ‖x‖ ≤ e) :
    ‖a * x‖ ≤ e := by
  simpa using norm_mul_le_of_le ha hx
namespace TwoAdic
theorem norm_two_mul_lt [two_lt : Fact (‖(2 : Ω)‖ < 1)] {z : Ω} {r : ℝ} (pos : 0 < r)
    (le : ‖z‖ ≤ r) : ‖2 * z‖ < r :=
  (norm_mul_le_of_le le_rfl le).trans_lt (mul_lt_of_lt_one_left pos two_lt.out)
structure CongruentAtScale (r : ℝ) (a b : Ω) : Prop where
  norm_le : ‖b‖ ≤ r
  norm_sub_lt : ‖a - b‖ < r
namespace CongruentAtScale
variable {r s : ℝ} {a b a' b' : Ω}
theorem refl (pos : 0 < r) (le : ‖a‖ ≤ r) : CongruentAtScale r a a := ⟨le, by simpa⟩
theorem pos (h : CongruentAtScale r a b) : 0 < r := (norm_nonneg _).trans_lt h.norm_sub_lt
theorem mono (h : CongruentAtScale r a b) (le : r ≤ s) : CongruentAtScale s a b :=
  ⟨h.norm_le.trans le, h.norm_sub_lt.trans_le le⟩
theorem div (h : CongruentAtScale ‖b‖ a b) : CongruentAtScale 1 (a / b) 1 :=
  ⟨by simp, by simpa [div_sub_one (norm_pos_iff.1 h.pos), div_lt_one h.pos] using h.norm_sub_lt⟩
variable [IsUltrametricDist Ω]
theorem symm (h : CongruentAtScale r a b) : CongruentAtScale r b a :=
  ⟨by simpa using norm_add_le_of_both_le h.norm_sub_lt.le h.norm_le,
    (norm_sub_rev ..).trans_lt h.norm_sub_lt⟩
theorem trans (h : CongruentAtScale r a b) (h' : CongruentAtScale r b b') :
    CongruentAtScale r a b' :=
  ⟨h'.norm_le, by simpa using norm_add_lt_of_both_lt h.norm_sub_lt h'.norm_sub_lt⟩
theorem norm_eq (h : CongruentAtScale r a b) (eq : ‖b‖ = r) : ‖a‖ = r :=
  (norm_eq_of_norm_sub_lt (h.norm_sub_lt.trans_eq eq.symm)).trans eq
theorem norm_lt (h : CongruentAtScale r a b) (lt : ‖b‖ < r) : ‖a‖ < r := by
  simpa using norm_add_lt_of_both_lt h.norm_sub_lt lt
theorem add (h : CongruentAtScale r a b) (h' : CongruentAtScale r a' b') :
    CongruentAtScale r (a + a') (b + b') :=
  ⟨norm_add_le_of_both_le h.norm_le h'.norm_le,
    by simpa only [add_sub_add_comm] using norm_add_lt_of_both_lt h.norm_sub_lt h'.norm_sub_lt⟩
theorem mul (h : CongruentAtScale r a b) (h' : CongruentAtScale s a' b') :
    CongruentAtScale (r * s) (a * a') (b * b') := by
  refine ⟨norm_mul_le_of_le h.norm_le h'.norm_le, ?_⟩
  rw [show a * a' - b * b' = (a - b) * a' + b * (a' - b') by ring]
  refine norm_add_lt_of_both_lt ?_ ?_
  · grw [norm_mul, h'.symm.norm_le]
    exact mul_lt_mul_of_pos_right h.norm_sub_lt h'.pos
  · grw [norm_mul, h.norm_le]
    exact mul_lt_mul_of_pos_left h'.norm_sub_lt h.pos
theorem pow (h : CongruentAtScale r a b) (n : ℕ) : CongruentAtScale (r ^ n) (a ^ n) (b ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem const_mul (h : CongruentAtScale r a b) {z : Ω} (pos : 0 < s) (le : ‖z‖ * r ≤ s) :
    CongruentAtScale s (z * a) (z * b) := by
  simpa [h.pos.ne'] using (refl (div_pos pos h.pos) ((le_div_iff₀ h.pos).2 le)).mul h
variable [Fact (‖(2 : Ω)‖ < 1)]
theorem add_two_mul (h : CongruentAtScale r a b) {z : Ω} (le : ‖z‖ ≤ r) :
    CongruentAtScale r (a + 2 * z) b :=
  ⟨h.norm_le, add_sub_right_comm a _ b ▸ norm_add_lt_of_both_lt h.norm_sub_lt (norm_two_mul_lt h.pos le)⟩
theorem neg (h : CongruentAtScale r a b) : CongruentAtScale r (-a) b := by
  simpa [two_mul] using h.add_two_mul (z := -a) (by simpa using h.symm.norm_le)
theorem add_sq (h : CongruentAtScale r (a ^ 2) b) (h' : CongruentAtScale r (a' ^ 2) b') :
    CongruentAtScale r ((a + a') ^ 2) (b + b') := by
  have le : ‖a * a'‖ ≤ r := by
    linarith [h.symm.norm_le, h'.symm.norm_le, norm_pow a 2, norm_pow a' 2, norm_mul a a',
      two_mul_le_add_sq ‖a‖ ‖a'‖]
  simpa only [add_sq', mul_assoc] using (h.add h').add_two_mul le
end CongruentAtScale
open NormedField (unitBall) in
instance [IsUltrametricDist Ω] [two_lt : Fact (‖(2 : Ω)‖ < 1)] :
    CharP (ResidueField (unitBall Ω)) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero <|
    (map_ofNat _ 2).symm.trans ((NormedField.residue_eq_zero_iff (2 : unitBall Ω)).2 two_lt.out)
theorem norm_pow_sub_pow_of_odd [IsUltrametricDist Ω] [two_lt : Fact (‖(2 : Ω)‖ < 1)] {a b : Ω}
    {n : ℕ} (odd : Odd n) (lt : ‖a - b‖ < ‖b‖) : ‖a ^ n - b ^ n‖ = ‖a - b‖ * ‖b‖ ^ (n - 1) := by
  let v := NormedField.valuation (K := Ω)
  have unit : v n = 1 := (v.map_natCast_eq_one_iff Nat.prime_two two_lt.out).2 odd.not_two_dvd_nat
  have linear : v (a ^ n - b ^ n) = v n * v b ^ (n - 1) * v (a - b) :=
    v.map_pow_sub_pow (by rwa [unit, one_mul])
  rw [unit, one_mul, mul_comm] at linear
  exact congrArg NNReal.toReal linear
end TwoAdic
end

-- Lib.InnerProduct.FrobeniusNorm
section
open scoped ComplexOrder InnerProductSpace
namespace Matrix
open scoped Norms.Frobenius
variable {m n : Type*} [Fintype m] [Fintype n]
theorem frobenius_norm_sq_eq_sum (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp
noncomputable scoped instance Norms.Frobenius.innerProductSpace :
    InnerProductSpace ℂ (Matrix m n ℂ) where
  inner A B := (Aᴴ * B).trace
  norm_sq_eq_re_inner A := by
    rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
    simp [trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]
  conj_inner_symm A B := (by simp [← Complex.star_def, ← trace_conjTranspose]); add_left A B C := by simp [Matrix.add_mul]
  smul_left A B c := by simp
theorem inner_eq_trace (A B : Matrix m n ℂ) : ⟪A, B⟫_ℂ = (Aᴴ * B).trace := rfl
theorem frobenius_norm_sq_eq_trace (A : Matrix m n ℂ) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re :=
  norm_sq_eq_re_inner (𝕜 := ℂ) A
theorem inner_mul_mul (A B U V : Matrix n n ℂ) : ⟪A, U * B * V⟫_ℂ = ⟪Uᴴ * A * Vᴴ, B⟫_ℂ := by
  simp only [inner_eq_trace, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc,
    trace_mul_comm V]
variable [DecidableEq n]
theorem norm_sq_le_card_mul_norm_mul_conjTranspose (V : Matrix n n ℂ) :
    ‖V‖ ^ 2 ≤ Fintype.card n * (‖V * Vᴴ‖ ^ 2 / ‖V‖ ^ 2) := by
  obtain rfl | ne := eq_or_ne V 0
  · simp
  have cauchySchwarz : ‖V‖ ^ 2 ≤ ‖(1 : Matrix n n ℂ)‖ * ‖V * Vᴴ‖ := by
    simpa [inner_eq_trace, frobenius_norm_sq_eq_trace, trace_mul_comm V]
      using re_inner_le_norm (𝕜 := ℂ) 1 (V * Vᴴ)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← sq]
  grw [cauchySchwarz, mul_pow]
  simp [frobenius_norm_sq_eq_trace (1 : Matrix n n ℂ)]
theorem eq_zero_of_isNilpotent_of_commute {T : Matrix n n ℂ} (hT : IsNilpotent T)
    (normal : Commute Tᴴ T) : T = 0 := by
  have trace_eq := (isNilpotent_trace_of_isNilpotent (normal.isNilpotent_mul_left hT)).eq_zero
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 trace_eq
theorem exists_norm_le_norm_lie_of_isNilpotent (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ κ > 0, ∀ T : Matrix n n ℂ, IsNilpotent T → κ * ‖T‖ ≤ ‖⁅Tᴴ, T⁆‖ / ‖T‖ := by
  let f (T : Matrix n n ℂ) := ‖Tᴴ * T - T * Tᴴ‖
  have homogeneous (r : ℝ) (T) : f (r • T) = r ^ 2 * f T := by
    simp [f, smul_smul, ← smul_sub, norm_smul, sq]
  let C := Metric.sphere 0 1 ∩ {T : Matrix n n ℂ | T ^ Fintype.card n = 0}
  have compact : IsCompact C :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have pos : ∀ T ∈ C, 0 < f T := by
    rintro T ⟨unit, nilpotent⟩
    refine norm_sub_pos_iff.2 fun normal ↦ ?_
    simp [eq_zero_of_isNilpotent_of_commute ⟨_, nilpotent⟩ normal] at unit
  obtain ⟨κ, κ_pos, le⟩ := compact.exists_forall_le' (f := f) (by fun_prop) pos
  refine ⟨κ, κ_pos, fun T hT ↦ ?_⟩
  obtain rfl | ne := eq_or_ne T 0
  · simp
  have mem : ‖T‖⁻¹ • T ∈ C :=
    ⟨by simp [norm_smul, ne], pow_eq_zero_of_isNilpotent_of_card_le (hT.smul _) le_rfl⟩
  calc κ * ‖T‖ ≤ ‖T‖⁻¹ ^ 2 * f T * ‖T‖ := by grw [le _ mem, homogeneous]
    _ = f T / ‖T‖ := by field_simp
end Matrix
end

-- Lib.Khovanskii.BoxPrinciple
section
open Module
namespace Khovanskii
variable {A B μ : Type} {K K' : ℕ} {P P' P'' : Finset A}
structure IsShare (K : ℕ) (P' P : Finset A) : Prop where
  subset : P' ⊆ P
  card_le : P.card ≤ K * P'.card
theorem IsShare.trans (h' : IsShare K' P'' P') (h : IsShare K P' P) : IsShare (K * K') P'' P :=
  ⟨h'.subset.trans h.subset, by grw [h.card_le, h'.card_le, mul_assoc]⟩
theorem IsShare.mono (h : IsShare K P' P) (le : K ≤ K') : IsShare K' P' P :=
  ⟨h.subset, by grw [h.card_le, le]⟩
theorem IsShare.nonempty (h : IsShare K P' P) (hP : P.Nonempty) : P'.Nonempty := by
  contrapose! hP
  simpa [hP] using h.card_le
theorem exists_isShare_two_forall_or_forall_not (P : Finset A) (r : A → Prop) :
    ∃ P', IsShare 2 P' P ∧ ((∀ a ∈ P', r a) ∨ ∀ a ∈ P', ¬r a) := by
  classical
  have total : {a ∈ P | r a}.card + {a ∈ P | ¬r a}.card = P.card :=
    Finset.card_filter_add_card_filter_not _
  by_cases most : P.card ≤ 2 * {a ∈ P | r a}.card
  · exact ⟨{a ∈ P | r a}, ⟨P.filter_subset _, most⟩, .inl (by simp)⟩
  · exact ⟨{a ∈ P | ¬r a}, ⟨P.filter_subset _, by omega⟩, .inr (by simp)⟩
theorem exists_share_common_label_of_cover {Q : Set B} {r : A → B → Prop}
    (cover : ∀ a ∈ P, ∃ b ∈ Q, r a b) (hP : P.Nonempty) (card : Q.encard ≤ K) :
    ∃ b ∈ Q, ∃ P', IsShare K P' P ∧ ∀ a ∈ P', r a b := by
  classical
  lift Q to Finset B using Set.finite_of_encard_le_coe card
  obtain ⟨b₀, hb₀, -⟩ := cover _ hP.choose_spec
  let S (b) := {a ∈ P | r a b}
  obtain ⟨b, hb, largest⟩ := Q.exists_max_image (fun b => (S b).card) ⟨b₀, hb₀⟩
  have subset : P ⊆ Q.biUnion S := fun a ha => by simpa [S, ha] using cover a ha
  refine ⟨b, hb, S b, ⟨P.filter_subset _, ?_⟩, by simp [S]⟩
  grw [subset, Finset.card_biUnion_le_card_mul _ _ _ largest]
  gcongr
  simpa using card
def NearSubspace [Fintype μ] (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ U : Submodule ℝ (μ → ℝ), finrank ℝ U ≤ r ∧ ∀ a ∈ P, ∃ u ∈ U, ‖y a - u‖ ≤ ε
theorem NearSubspace.of_norm_sub_sum_le [Fintype μ] {ι ν : Type} [Fintype ι] [Fintype ν] {r : ℕ}
    {ε ε' C : ℝ} {y : A → μ → ℝ} {y' : A → ν → ℝ} (near : NearSubspace r ε y P) (j : ι → ν → μ)
    (close : ∀ a ∈ P, ∃ b : ι → ℝ, ∑ i, |b i| ≤ C ∧ ‖y' a - ∑ i, b i • y a ∘ j i‖ ≤ ε') :
    NearSubspace (Fintype.card ι * r) (ε' + C * ε) y' P := by
  obtain ⟨U, dim, near⟩ := near
  let L : (ι → U) →ₗ[ℝ] ν → ℝ := ∑ i, LinearMap.funLeft ℝ ℝ (j i) ∘ₗ U.subtype ∘ₗ LinearMap.proj i
  refine ⟨LinearMap.range L, ?_, fun a ha => ?_⟩
  · grw [L.finrank_range_le, ← dim]
    simp [finrank_pi_fintype]
  obtain ⟨u, hu, norm_le⟩ := near a ha
  obtain ⟨b, sum_le, close⟩ := close a ha
  refine ⟨L fun i => b i • ⟨u, hu⟩, LinearMap.mem_range_self L _, ?_⟩
  calc _ = ‖y' a - ∑ i, b i • y a ∘ j i + ∑ i, b i • (y a - u) ∘ j i‖ := by
        congr
        ext
        simp [L, mul_sub]
    _ ≤ ε' + ∑ i, |b i| * ‖y a - u‖ := norm_add_le_of_le close <| norm_sum_le_of_le _ fun i _ => by
        grw [norm_smul, pi_norm_comp_le, Real.norm_eq_abs]
    _ ≤ ε' + C * ε := by
        grw [← Finset.sum_mul, norm_le, sum_le]
        exact (norm_nonneg _).trans norm_le
theorem NearSubspace.comp [Fintype μ] {ν : Type} [Fintype ν] {r : ℕ} {ε : ℝ} {y : A → μ → ℝ}
    (near : NearSubspace r ε y P) (j : ν → μ) : NearSubspace r ε (y · ∘ j) P := by
  simpa using near.of_norm_sub_sum_le (C := 1) (ε' := 0) (fun _ : Unit => j) fun _ _ => ⟨1, by simp⟩
theorem NearSubspace.exists_subfamily [Fintype μ] {r : ℕ} {ε : ℝ} {y : A → μ → ℝ}
    (near : NearSubspace r ε y P) : ∃ d ≤ r, ∃ p : Fin d → P, ∀ a : P,
      ∃ b : Fin d → ℝ, ‖y a - ∑ j, b j • y (p j)‖ ≤ (d + 1) * ε := by
  obtain ⟨V, dim, near⟩ := near
  choose u mem close using fun a : P => near a a.2
  obtain ⟨d, c, p, independent, best⟩ :=
    exists_linearIndependent_coeff_le_one (NormedField.toAbsoluteValue ℝ) u
  have inside : LinearIndependent ℝ fun j => (⟨u (p j), mem _⟩ : V) :=
    .of_comp V.subtype independent
  refine ⟨d, by simpa using inside.fintype_card_le_finrank.trans dim, p,
    fun a => ⟨(c · a), ?_⟩⟩
  have coeff_le (j) : ‖c j a‖ ≤ 1 := (best a).1 j
  have combination : ∑ j, c j a • u (p j) = u a := (best a).2.symm
  calc _ = ‖y a - u a - ∑ j, c j a • (y (p j) - u (p j))‖ := by simp [smul_sub, combination]
    _ ≤ ε + ∑ _j, ε := norm_sub_le_of_le (close a) <| norm_sum_le_of_le _ fun j _ => by
        grw [norm_smul, coeff_le, one_mul, close]
    _ = _ := by simp [add_mul, add_comm]
theorem NearSubspace.exists_dotProduct_eq_zero [Fintype μ] [Nonempty μ] {r : ℕ} {ε U : ℝ}
    {z : A → μ → ℤ} (near : NearSubspace r ε (fun a => Int.cast ∘ z a) P)
    (hr : 2 * r ≤ Fintype.card μ) (hU : 1 ≤ U) (bounded : ∀ a ∈ P, ‖z a‖ ≤ U)
    (small : ε * (Fintype.card μ ^ 3 * U) < 1) : ∃ c ≠ 0, ∀ a ∈ P, z a ⬝ᵥ c = 0 := by
  set n := Fintype.card μ
  let y (a) : μ → ℝ := Int.cast ∘ z a
  obtain ⟨d, d_le, p, near⟩ := near.exists_subfamily
  obtain ⟨c, ne, zero, c_le : ‖c‖ ≤ n * U⟩ :=
    Int.exists_dotProduct_eq_zero_norm_le (by omega) hU fun j => bounded _ (p j).2
  have integer (a) : (↑) ∘ c ⬝ᵥ y a = (z a ⬝ᵥ c : ℤ) := by simp [dotProduct, y, mul_comm]
  have vanish (j) : (↑) ∘ c ⬝ᵥ y (p j) = 0 := (integer _).trans (mod_cast zero j)
  refine ⟨c, ne, fun a ha => ?_⟩
  obtain ⟨b, close⟩ := near ⟨a, ha⟩
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans close) (by positivity)
  have lt := calc |((z a ⬝ᵥ c : ℤ) : ℝ)|
    _ = |(↑) ∘ c ⬝ᵥ (y a - ∑ j, b j • y (p j))| := by simp [← integer, dotProduct_sum, vanish]
    _ ≤ n * (n * U * ((d + 1) * ε)) := Matrix.abs_dotProduct_le_card_mul
        (fun i => (norm_le_pi_norm c i).trans c_le) fun i => (norm_le_pi_norm _ i).trans close
    _ ≤ n * (n * U * (n * ε)) := by
        gcongr
        exact mod_cast (by grind [Fintype.card_pos] : d + 1 ≤ n)
    _ < 1 := by linarith
  exact Int.abs_lt_one_iff.1 (mod_cast lt)
variable {R : Type} {n k : ℕ} {T : ℝ}
def monomials [CommMonoid R] (k : ℕ) (v : Fin n → R) (β : Fin n → Fin k) : R :=
  ∏ i, v i ^ (β i : ℕ)
theorem norm_monomials_lt [NeZero n] {v : Fin n → ℤ} (hv : ‖v‖ ≤ T) (hT : 1 < T) (β) :
    ‖monomials k v β‖ < T ^ (n * k) :=
  calc _ = ∏ i, ‖v i‖ ^ (β i : ℕ) := by simp [monomials]
    _ ≤ ∏ i, T ^ (β i : ℕ) := by
        gcongr with i
        exact (norm_le_pi_norm v i).trans hv
    _ < ∏ _i : Fin n, T ^ k := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
        (fun i _ => pow_lt_pow_right₀ hT (β i).2) Finset.univ_nonempty
    _ = T ^ (n * k) := by simp [pow_mul']
open MvPolynomial in
theorem NearSubspace.exists_eval_eq_zero [NeZero n] [NeZero k] {r : ℕ} {ε : ℝ} {w : A → Fin n → ℤ}
    (near : NearSubspace r ε (fun a => Int.cast ∘ monomials k (w a)) P) (hr : 2 * r ≤ k ^ n)
    (hT : 1 < T) (bounded : ∀ a ∈ P, ‖w a‖ ≤ T)
    (small : ε * ((k ^ n) ^ 3 * T ^ (n * k)) < 1) :
    ∃ G ≠ (0 : MvPolynomial (Fin n) ℝ), G.totalDegree ≤ n * k ∧
      ∀ a ∈ P, eval (Int.cast ∘ w a) G = 0 := by
  have norm_le (a) (ha : a ∈ P) : ‖monomials k (w a)‖ ≤ T ^ (n * k) :=
    (pi_norm_le_iff_of_nonempty _).2 fun β => (norm_monomials_lt (bounded a ha) hT β).le
  obtain ⟨c, hc, relation⟩ : ∃ c ≠ 0, ∀ a ∈ P, monomials k (w a) ⬝ᵥ c = 0 :=
    near.exists_dotProduct_eq_zero (by simpa) (one_le_pow₀ hT.le) norm_le (by simpa using small)
  refine ⟨∑ β, monomial (boxExponent β) (c β), fun eq_zero => hc (funext fun β => ?_), ?_, ?_⟩
  · simpa [coeff_sum, coeff_monomial] using congr(($eq_zero).coeff (boxExponent β))
  · refine totalDegree_finsetSum_le fun β _ => (totalDegree_monomial_le _ _).trans ?_
    simpa [Finsupp.sum_fintype] using Finset.univ.sum_le_card_nsmul _ _ fun i _ => (β i).2.le
  · simpa [eval_monomial, dotProduct, monomials, mul_comm, ← Int.cast_inj (α := ℝ)] using relation
end Khovanskii
end
