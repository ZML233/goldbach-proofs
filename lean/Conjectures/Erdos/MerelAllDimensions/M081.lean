import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M057
import Conjectures.Erdos.MerelAllDimensions.M077

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Theta.SiegelSpace.Reduction
section
open Complex Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace SiegelSpace
structure IsReduced (τ : SiegelSpace ι) : Prop where
  abs_re_le : ∀ i j, |(τ.val i j).re| ≤ 1 / 2
  dotProduct_le : ∀ v, v ⬝ᵥ v ≤ 2 * reductionConstant (Fintype.card ι) * (v ⬝ᵥ τ.imPart *ᵥ v)
variable (τ : SiegelSpace ι)
theorem val_inv_smul {k : Type} [CommRing k] [Algebra k ℝ] [Algebra k ℂ] [IsScalarTower k ℝ ℂ]
    {γ : symplecticGroup ι k} {P C D} (blocks : γ.1 = fromBlocks P 0 C D) :
    (γ⁻¹ • τ).val =
      Pᵀ.map (algebraMap k ℂ) * (τ.val * P.map (algebraMap k ℂ) + C.map (algebraMap k ℂ)) := by
  obtain ⟨-, -, inverse⟩ := SymplecticGroup.fromBlocks_mem_iff.1 (blocks ▸ γ.2)
  have law : τ.val * P.map (algebraMap k ℂ) + C.map (algebraMap k ℂ) =
      D.map (algebraMap k ℂ) * (γ⁻¹ • τ).val := by
    simpa [tangentMap, blocks, bigPeriodMatrix, fromBlocks_map, fromCols_mul_fromBlocks,
      IsScalarTower.algebraMap_eq k ℝ ℂ] using congrArg toCols₁ ((γ⁻¹ • τ).bigPeriodMatrix_smul γ)
  simp [law, ← Matrix.mul_assoc, ← Matrix.map_mul, show Pᵀ * D = 1 by simpa using inverse]
theorem exists_val_smul_eq_transpose_mul_mul_add (P : GL ι ℤ) {S : Matrix ι ι ℤ} (symm : S.IsSymm) :
    ∃ γ : symplecticGroup ι ℤ,
      (γ • τ).val = P.1ᵀ.map (↑) * τ.val * P.1.map (↑) + S.map (↑) := by
  let β : symplecticGroup ι ℤ :=
    ⟨fromBlocks P.1 0 0 P⁻¹.1ᵀ, by simp [SymplecticGroup.fromBlocks_mem_iff, ← transpose_mul]⟩
  let δ : symplecticGroup ι ℤ :=
    ⟨fromBlocks 1 0 S 1, by simp [SymplecticGroup.fromBlocks_mem_iff, symm.eq]⟩
  use δ⁻¹ * β⁻¹
  calc ((δ⁻¹ * β⁻¹) • τ).val = (β⁻¹ • τ).val + S.map (↑) := by
        simp [mul_smul, val_inv_smul _ (γ := δ) rfl]
    _ = P.1ᵀ.map (↑) * τ.val * P.1.map (↑) + S.map (↑) := by
        simp [val_inv_smul _ (γ := β) rfl, mul_assoc]
theorem exists_det_imPart_eq_mul_det_imPart_smul {p a : ι → ℤ} (primitive : p ⬝ᵥ a = 1) (k : ℤ) :
    ∃ γ : symplecticGroup ι ℤ,
      τ.imPart.det = ‖(↑) ∘ p ⬝ᵥ τ.val *ᵥ (↑) ∘ p + k‖ ^ 2 * (γ • τ).imPart.det := by
  obtain ⟨b, rfl⟩ : ∃ b, 1 + p ⬝ᵥ b = k := ⟨(k - 1) • a, by simp [primitive, -zsmul_eq_mul]⟩
  let γ : symplecticGroup ι ℤ :=
    ⟨fromBlocks (1 - vecMulVec p b) (vecMulVec p p) (-vecMulVec b b) (1 + vecMulVec b p), by
      simp [SymplecticGroup.fromBlocks_mem_iff, mul_add, add_mul, mul_sub, sub_mul,
        vecMulVec_mul_vecMulVec, dotProduct_comm b, neg_add_eq_sub, -zsmul_eq_mul]⟩
  have back : γ • γ⁻¹ • τ = τ := smul_inv_smul γ τ
  have rank_one : (γ⁻¹ • τ).tangentMap γ =
      1 + vecMulVec (τ.val *ᵥ (↑) ∘ p + (↑) ∘ b) ((↑) ∘ p) := by
    rw [tangentMap, back]
    ext i j
    simp [γ, bigPeriodMatrix, Matrix.mul_apply, vecMulVec_apply, Matrix.one_apply,
      mulVec, dotProduct, add_mul, Finset.sum_mul, mul_assoc, add_left_comm]
  use γ⁻¹
  rw [← back, det_imPart_smul, rank_one, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, back]
  simp [dotProduct, mul_add, Finset.sum_add_distrib, add_left_comm]
theorem one_le_two_mul_imPart_of_forall_det_le
    (det_le : ∀ γ : symplecticGroup ι ℤ, (γ • τ).imPart.det ≤ 2 * τ.imPart.det) (m : ι → ℤ)
    (ne : m ≠ 0) : 1 ≤ 2 * ((↑) ∘ m ⬝ᵥ τ.imPart *ᵥ (↑) ∘ m) := by
  obtain ⟨p, a, primitive, shorter⟩ := τ.posDef_im.posSemidef.exists_dotProduct_eq_one_le ne
  let t := (↑) ∘ p ⬝ᵥ τ.val *ᵥ (↑) ∘ p
  let z := t + (-round t.re : ℤ)
  have im_eq : (↑) ∘ p ⬝ᵥ τ.imPart *ᵥ (↑) ∘ p = z.im := by simp [z, t, imPart, dotProduct, mulVec]
  have im_nonneg : 0 ≤ z.im := im_eq ▸ τ.posDef_im.posSemidef.dotProduct_mulVec_nonneg _
  have re_le : |z.re| ≤ 1 / 2 := by simpa [z] using! abs_sub_round t.re
  obtain ⟨γ, det_eq⟩ : ∃ γ : symplecticGroup ι ℤ, τ.imPart.det = ‖z‖ ^ 2 * (γ • τ).imPart.det :=
    τ.exists_det_imPart_eq_mul_det_imPart_smul primitive _
  have le_norm_sq : 1 ≤ 2 * ‖z‖ ^ 2 := by
    have det_pos : 0 < (γ • τ).imPart.det := (γ • τ).posDef_im.det_pos
    exact le_of_mul_le_mul_right (by linarith [det_le γ]) det_pos
  have le_im : 1 ≤ 2 * z.im := by
    rw [Complex.sq_norm, normSq_apply] at le_norm_sq
    nlinarith [abs_le.1 re_le]
  grw [le_im, ← im_eq, imPart, shorter]
theorem exists_isReduced_smul : ∃ γ : symplecticGroup ι ℤ, (γ • τ).IsReduced := by
  obtain ⟨γ, -, almost_max⟩ := Real.exists_forall_lt_two_mul
    ⟨_, fun γ _ ↦ τ.det_imPart_smul_le_thetaMax_pow_mul_det γ⟩ (Set.mem_univ 1)
    (posDef_im _).det_pos
  have det_le (δ : symplecticGroup ι ℤ) : (δ • γ • τ).imPart.det ≤ 2 * (γ • τ).imPart.det := by
    simpa [mul_smul] using (almost_max (δ * γ) trivial).le
  set τ' := γ • τ
  obtain ⟨P, lower⟩ := PosDef.exists_dotProduct_le (Q := τ'.imPart) τ'.posDef_im zero_le_two
    (τ'.one_le_two_mul_imPart_of_forall_det_le det_le)
  let Z := P.1ᵀ.map (↑) * τ'.val * P.1.map (↑)
  have symm : Z.IsSymm := by simp [Z, Matrix.IsSymm, τ'.isSymm.eq, transpose_map, mul_assoc]
  obtain ⟨δ, val_eq : _ = Z + _⟩ :=
    τ'.exists_val_smul_eq_transpose_mul_mul_add P (symm.map fun z => -round z.re)
  have im_eq : (δ • τ').imPart = τ'.imPart.gramCols P.1 :=
    Matrix.ext fun i j => by simp [imPart, gramCols, val_eq, Z, Matrix.mul_apply]
  refine ⟨δ * γ, fun i j => ?_, by rwa [mul_smul, im_eq]⟩
  rw [mul_smul, val_eq]
  simpa [sub_eq_add_neg] using abs_sub_round (Z i j).re
variable {τ} (hτ : τ.IsReduced)
include hτ
theorem IsReduced.abs_complexStructure_le (i j : ι ⊕ ι) :
    |τ.complexStructure i j| ≤ (2 * reductionConstant (Fintype.card ι) : ℝ) ^ (Fintype.card ι) * τ.imPart.det + (2 * reductionConstant (Fintype.card ι) : ℝ) * (Fintype.card ι) := by
  set Y := τ.imPart
  have posDef : Y.PosDef := τ.posDef_im
  have det_pos := posDef.det_pos
  suffices ∀ k, τ.polarizationForm k k ≤ (2 * reductionConstant (Fintype.card ι) : ℝ) ^ (Fintype.card ι) * Y.det + (2 * reductionConstant (Fintype.card ι) : ℝ) * (Fintype.card ι) by
    have entry_le := τ.posDef_polarizationForm.posSemidef.abs_apply_le this i.swap j
    cases i <;> simpa [polarizationForm, Matrix.mul_apply, J, Matrix.one_apply] using entry_le
  have Y_le (k) : Y k k ≤ (2 * reductionConstant (Fintype.card ι) : ℝ) ^ (Fintype.card ι) * Y.det := by
    simpa [abs_of_pos det_pos] using posDef.posSemidef.dotProduct_mulVec_le_pow_mul_det
      (mod_cast Nat.mul_pos two_pos (reductionConstant_pos _)) hτ.dotProduct_le (Pi.single k 1)
  have inv_le {v : ι → ℝ} (small : ∀ l, |v l| ≤ 1) : v ⬝ᵥ Y⁻¹ *ᵥ v ≤ (2 * reductionConstant (Fintype.card ι) : ℝ) * (Fintype.card ι) :=
    calc _ ≤ (2 * reductionConstant (Fintype.card ι) : ℝ) * v ⬝ᵥ v := by
          simpa using PosDef.one.dotProduct_inv_mulVec_le_mul posDef (by positivity)
            (by simpa using hτ.dotProduct_le) v
      _ ≤ _ := by grw [le_of_abs_le (abs_dotProduct_le_card_mul small small), mul_one, mul_one]
  rw [polarizationForm_eq_conj_fromBlocks_imPart]
  rintro (k | k)
  · let x (l) := (τ.val l k).re
    calc _ = Y k k + x ⬝ᵥ Y⁻¹ *ᵥ x := by
          simp [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_assoc]
          rfl
      _ ≤ _ := by grw [Y_le, inv_le fun l ↦ (hτ.abs_re_le l k).trans one_half_lt_one.le]
  · calc _ = Pi.single k 1 ⬝ᵥ Y⁻¹ *ᵥ Pi.single k 1 := by
          simp [fromBlocks_transpose, fromBlocks_multiply, Y]
      _ ≤ _ := (inv_le (by grind)).trans (le_add_of_nonneg_left (by positivity))
end SiegelSpace
end
end

-- Lib.Theta.Height.LocalHeight
section
open Matrix Real
noncomputable section
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) (w : AbsoluteValue ℂ ℝ)
  {M : ℕ}
variable (M) in
def SiegelSpace.logMaxTheta (x : ι ⊕ ι → ℝ) : ℝ := Real.log (⨆ c, w (τ.unitaryThetaVector M x c))
variable (ι) in
def SiegelSpace.riemannRelationError : ℝ := Fintype.card ι * (log 4 * w.arch - log (w 2))
def SiegelSpace.logThetaBound : ℝ := τ.logMaxTheta w 2 0 + riemannRelationError ι w / 2
theorem symplecticPhase_nsmul (m n : ℕ) (x y : ι ⊕ ι → ℝ) :
    symplecticPhase (m • x) (n • y) = symplecticPhase x y ^ (m * n) := by
  simp [symplecticPhase, ← Nat.cast_smul_eq_nsmul ℝ, ← Complex.exp_nat_mul, mul_assoc,
    mul_left_comm, -nsmul_eq_mul]
omit [DecidableEq ι] in
theorem SiegelSpace.riemannRelationError_nonneg : 0 ≤ riemannRelationError ι w := by
  have two_le : w 2 ≤ 2 ^ w.arch := w.natCast_le_pow_arch 2
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ?_)
  grw [log_le_log (w.pos two_ne_zero) two_le, log_pow, mul_comm, show (2 : ℝ) ≤ 4 by norm_num]
omit [DecidableEq ι] in
theorem SiegelSpace.riemannRelationError_eq_zero {p : ℕ} [Fact p.Prime] {w : PadicPlace p} (odd : p ≠ 2) :
    riemannRelationError ι w.abs = 0 := by
  simp [riemannRelationError, AbsoluteValue.arch, w.isPadic_abs.isNonarchimedean,
    w.isPadic_abs.apply_two_eq_one_of_ne_two odd]
open AbsoluteValue in
omit [DecidableEq ι] in
theorem SiegelSpace.degreeLE_riemannRelationError :
    arithmeticPlaces.DegreeLE (riemannRelationError ι) (Fintype.card ι * log 4) :=
  ((degreeLE_mul_arch _).sub_log 2).const_mul _
variable [NeZero M]
theorem SiegelSpace.apply_thetaRootOfUnity : w (thetaRootOfUnity M) = 1 :=
  map_eq_one_of_pow_eq_one w (NeZero.ne _) isPrimitiveRoot_thetaRootOfUnity.pow_eq_one
theorem SiegelSpace.apply_unitaryThetaVector_le_exp_logMaxTheta (x : ι ⊕ ι → ℝ) (c : ThetaChar ι M) :
    w (τ.unitaryThetaVector M x c) ≤ exp (τ.logMaxTheta w M x) :=
  (Finite.le_ciSup_of_le c le_rfl).trans (le_exp_log _)
theorem SiegelSpace.apply_unitaryThetaVector_add (x : ι ⊕ ι → ℝ) (l : ι ⊕ ι → ℤ) (c : ThetaChar ι M) :
    w (τ.unitaryThetaVector M (x + (l · / M : _ → ℝ)) c) =
      w (symplecticPhase x (l · / M)) * w (τ.unitaryThetaVector M x (c + (↑) ∘ l)) := by
  obtain ⟨k, translate⟩ := exists_twistedTranslation_unitaryThetaVector_eq l c
  rw [apply_add_eq_symplecticPhase_mul (τ.unitaryThetaVector M · c), translate]
  simp [apply_thetaRootOfUnity]
section Even
variable (even : Even M)
include even
theorem SiegelSpace.exp_logMaxTheta (x : ι ⊕ ι → ℝ) :
    exp (τ.logMaxTheta w M x) = ⨆ c, w (τ.unitaryThetaVector M x c) :=
  exp_log (w.iSup_apply_pos (τ.unitaryThetaVector_ne_zero even x))
theorem SiegelSpace.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta (x : ι ⊕ ι → ℝ) :
    ∃ c, w (τ.unitaryThetaVector M x c) = exp (τ.logMaxTheta w M x) :=
  τ.exp_logMaxTheta w even x ▸ exists_eq_ciSup_of_finite
theorem SiegelSpace.logMaxTheta_two_le (x : ι ⊕ ι → ℝ) : τ.logMaxTheta w 2 x ≤ τ.logMaxTheta w M x := by
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two x
  rw [← exp_le_exp, ← largest, ← τ.unitaryThetaVector_raiseLevel even.two_dvd]
  exact τ.apply_unitaryThetaVector_le_exp_logMaxTheta ..
theorem SiegelSpace.logThetaBound_le :
    τ.logThetaBound w ≤ τ.logMaxTheta w M 0 + riemannRelationError ι w / 2 := by
  grw [logThetaBound, τ.logMaxTheta_two_le w even]
theorem SiegelSpace.logMaxTheta_eq_log_add {τ' : SiegelSpace ι} {w' x x' a} {p : ThetaChar ι M → ThetaChar ι M}
    (pos : 0 < a) (onto : p.Surjective) (size : ∀ c,
      w (τ.unitaryThetaVector M x c) = a * w' (τ'.unitaryThetaVector M x' (p c))) :
    τ.logMaxTheta w M x = log a + τ'.logMaxTheta w' M x' := by
  rw [← exp_eq_exp, exp_add, exp_log pos, exp_logMaxTheta _ _ even, exp_logMaxTheta _ _ even,
    mul_iSup_of_nonneg pos.le, iSup_congr size,
    onto.iSup_comp fun c => a * w' (τ'.unitaryThetaVector M x' c)]
theorem SiegelSpace.logMaxTheta_add (x : ι ⊕ ι → ℝ) (l : ι ⊕ ι → ℤ) :
    τ.logMaxTheta w M (x + (l · / M : _ → ℝ)) =
      log (w (symplecticPhase x (l · / M))) + τ.logMaxTheta w M x :=
  τ.logMaxTheta_eq_log_add w even (w.pos (by simp)) (add_right_surjective _)
    (τ.apply_unitaryThetaVector_add w x l)
theorem SiegelSpace.exists_logMaxTheta_add_le_two (x : ι ⊕ ι → ℝ) : ∃ c : ThetaChar ι M,
    τ.logMaxTheta w M (x + c.toReal) ≤ τ.logMaxTheta w 2 (x + c.toReal) := by
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even x
  obtain ⟨l, lift, point⟩ := c.exists_toReal_eq_div
  refine ⟨c, exp_le_exp.1 ?_⟩
  calc exp (τ.logMaxTheta w M (x + c.toReal))
      = w (τ.unitaryThetaVector M (x + c.toReal) 0) := by
        simp [point, τ.logMaxTheta_add w even, apply_unitaryThetaVector_add, lift, largest, exp_add,
          exp_log]
    _ = w (τ.unitaryThetaVector 2 (x + c.toReal) 0) := by
        simp only [unitaryThetaVector, ThetaChar.toReal_zero]
    _ ≤ _ := τ.apply_unitaryThetaVector_le_exp_logMaxTheta ..
theorem SiegelSpace.prod_apply_unitaryThetaVector_le (c : Fin 4 → ThetaChar ι M)
    (parity : ∑ j, (c j).parity = 0) (x y z u : ι ⊕ ι → ℝ) :
    ∏ j, w (τ.unitaryThetaVector M (![x + y, x - y, z + u, z - u] j) (c j)) ≤
      exp (riemannRelationError ι w + ∑ j, τ.logMaxTheta w M
        (![x + z, x - z, y + u, y - u] j)) := by
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum even parity
  set q := ![x + z, x - z, y + u, y - u]
  let term (η) := thetaRootOfUnity M ^ k η * ∏ j, τ.unitaryThetaVector M (q j) (e η j)
  have term_le (η) : w (term η) ≤ exp (∑ j, τ.logMaxTheta w M (q j)) := by
    grw [map_mul, map_pow, apply_thetaRootOfUnity, one_pow, one_mul, map_prod, exp_sum,
      apply_unitaryThetaVector_le_exp_logMaxTheta]
  set g := Fintype.card ι
  have terms : (Finset.univ (α := ThetaChar ι 2)).card ^ w.arch =
      w (2 ^ g) * exp (riemannRelationError ι w) := by
    simp [riemannRelationError, ← two_mul, pow_mul, mul_sub, g, exp_sub, exp_nat_mul,
      exp_mul (log _), exp_log, pow_right_comm, field]
  refine le_of_mul_le_mul_left ?_ (w.pos (pow_ne_zero g two_ne_zero))
  calc _ = w (∑ η, term η) := by rw [← map_prod, ← map_mul, relation]
    _ ≤ _ := by
      grw [w.sum_le_card_pow_arch_mul (exp_nonneg _) fun η _ ↦ term_le η, terms, exp_add, mul_assoc]
theorem SiegelSpace.logMaxTheta_add_self_le_two_mul_level (x : ι ⊕ ι → ℝ) :
    τ.logMaxTheta w M (x + x) + 3 * τ.logThetaBound w ≤
      4 * τ.logMaxTheta w (2 * M) x + 3 * riemannRelationError ι w := by
  choose c largest using τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even
  set L := τ.logMaxTheta w M
  set L' := τ.logMaxTheta w (2 * M) x
  let p := ![x + x, 0, 0, 0]
  let d (j) := (c (p j)).raiseLevel (2 * M)
  have riemann : L (x + x) + L 0 + L 0 + L 0 ≤ riemannRelationError ι w + (L' + L' + L' + L') :=
    exp_le_exp.1 <| calc
      _ = ∏ j, w (τ.unitaryThetaVector (2 * M) (p j) (d j)) := by
        simp [d, p, unitaryThetaVector_raiseLevel, largest, Fin.prod_univ_four, exp_add,
          -unitaryThetaVector_zero]
      _ ≤ _ := by
        simpa [Fin.sum_univ_four] using τ.prod_apply_unitaryThetaVector_le w (even_two_mul M) d
          (by simp [d, ThetaChar.parity_raiseLevel]) x x 0 0
  linarith [τ.logThetaBound_le w even, riemannRelationError_nonneg (ι := ι) w]
end Even
theorem SiegelSpace.two_mul_logMaxTheta_add_le (x y : ι ⊕ ι → ℝ) :
    2 * τ.logMaxTheta w 2 x + 2 * τ.logMaxTheta w 2 y ≤
      τ.logMaxTheta w 2 (x + y) + τ.logMaxTheta w 2 (x - y) + 2 * τ.logThetaBound w := by
  choose c largest using τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two
  set L := τ.logMaxTheta w 2
  have riemann : L x + L x + L y + L y ≤
      riemannRelationError ι w + (L (x + y) + L (x - y) + L 0 + L 0) := by
    simpa [Fin.prod_univ_four, Fin.sum_univ_four, largest, ← exp_add] using
      τ.prod_apply_unitaryThetaVector_le w even_two ![c x, c x, c y, c y]
        (by simp [Fin.sum_univ_four, ZModModule.add_self]) x 0 y 0
  rw [logThetaBound]
  linarith
theorem SiegelSpace.exists_quadraticMap_sub_logMaxTheta_mem :
    ∃ (q : QuadraticMap ℤ (ι ⊕ ι → ℝ) ℝ) (c : ThetaChar ι 4), ∀ x,
      τ.logThetaBound w + q x - τ.logMaxTheta w 2 x ∈ Set.Icc 0
        (riemannRelationError ι w + 4 / 3 * (τ.logThetaBound w - τ.logMaxTheta w 2 c.toReal)) := by
  let h (M x) := τ.logMaxTheta w M x - τ.logThetaBound w
  set r := riemannRelationError ι w
  have lower (x y) : 2 * h 2 x + 2 * h 2 y ≤ h 2 (x + y) + h 2 (x - y) := by
    linear_combination τ.two_mul_logMaxTheta_add_le w x y
  have halving (x) : h 2 (x + x) ≤ 4 * h 4 x + 3 * r := by
    linear_combination τ.logMaxTheta_add_self_le_two_mul_level w even_two x
  have four (x) : ∃ c : ThetaChar ι 4, h 4 x + h 2 c.toReal ≤ h 2 x := by
    have even : Even 4 := by decide
    obtain ⟨c, le⟩ := τ.exists_logMaxTheta_add_le_two w even x
    obtain ⟨l, -, point⟩ := c.exists_toReal_eq_div
    use c
    set η := c.toReal
    set β := log (w (symplecticPhase x η))
    have once : β + h 4 x ≤ h 2 (x + η) := by
      rw [point, τ.logMaxTheta_add w even, ← point] at le
      linear_combination le
    have twice : h 2 (x + η + η) = 2 * β + h 2 x := by
      have half : 2 • η = (l · / (2 : ℕ) : _ → ℝ) := funext (by norm_num [point, field])
      have phase : symplecticPhase x (2 • η) = symplecticPhase x η ^ 2 := by
        simpa using symplecticPhase_nsmul 1 2 x η
      have translate := τ.logMaxTheta_add w even_two x l
      rw [← half, phase, map_pow, log_pow, two_nsmul, ← add_assoc] at translate
      linear_combination translate
    linarith [add_sub_cancel_right x η ▸ lower (x + η) η]
  obtain ⟨c₀, least⟩ := Finite.exists_min fun c : ThetaChar ι 4 => h 2 c.toReal
  have upper (x) : h 2 (x + x) ≤ 4 * h 2 x + 3 * (r - 4 / 3 * h 2 c₀.toReal) := by
    obtain ⟨c, le⟩ := four x
    linear_combination halving x + 4 * le + 4 * least c
  obtain ⟨q, ge, le⟩ := Height.exists_quadraticMap_mem_Icc lower upper
  exact ⟨q, c₀, fun x => ⟨by linear_combination ge x, by linear_combination le x⟩⟩
def SiegelSpace.canonicalLocalHeight : QuadraticMap ℤ (ι ⊕ ι → ℝ) ℝ :=
  (τ.exists_quadraticMap_sub_logMaxTheta_mem w).choose
variable (M) in
def SiegelSpace.localHeightDiff (x : ι ⊕ ι → ℝ) : ℝ :=
  τ.logThetaBound w + τ.canonicalLocalHeight w x - τ.logMaxTheta w M x
variable (M) in
def SiegelSpace.localHeightError : ℝ := ⨆ x, τ.localHeightDiff w M x
theorem SiegelSpace.localHeightDiff_mem_Icc (x : ι ⊕ ι → ℝ) :
    τ.localHeightDiff w 2 x ∈ Set.Icc 0 (τ.localHeightError w 2) := by
  obtain ⟨c, mem⟩ := (τ.exists_quadraticMap_sub_logMaxTheta_mem w).choose_spec
  exact ⟨(mem x).1, le_ciSup ⟨_, Set.forall_mem_range.2 fun y => (mem y).2⟩ x⟩
end
end
end

-- Lib.Theta.Height.LocalDifference
section
open Matrix Real Filter Topology
noncomputable section
theorem ThetaChar.exists_raiseLevel_add_eq {ι : Type} {c d : ThetaChar ι 4}
    (parity : d.parity = c.parity) : ∃ e : ThetaChar ι 2, e.raiseLevel 4 + c = d := by
  have entry : ∀ a b : ZMod 4, (a.val : ZMod 2) = b.val →
      ∃ e : ZMod 2, (e.val * (4 / 2) : ℕ) + b = a := by decide
  choose e eq using fun s => entry (d s) (c s) (congrFun parity s)
  exact ⟨e, funext eq⟩
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) (w : AbsoluteValue ℂ ℝ)
variable (x y : ι ⊕ ι → ℝ) {M N : ℕ} [NeZero M] [NeZero N]
theorem IsTorsionPoint.canonicalLocalHeight_add {t : ι ⊕ ι → ℝ} (torsion : IsTorsionPoint t) :
    τ.canonicalLocalHeight w (x + t) =
      log (w (symplecticPhase x t)) + τ.canonicalLocalHeight w x := by
  obtain ⟨a, rfl⟩ := torsion
  obtain ⟨N, pos, l, eq⟩ := Submodule.exists_intCast_eq_nsmul a
  set t : ι ⊕ ι → ℝ := (↑) ∘ a
  have naive {k : ℕ} (dvd : N ∣ k) : τ.logMaxTheta w 2 (k • (x + t)) =
      k ^ 2 * log (w (symplecticPhase x t)) + τ.logMaxTheta w 2 (k • x) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd dvd
    have period : (((2 * n) • l) · / (2 : ℕ) : _ → ℝ) = (n * N) • t :=
      funext fun s => by simpa [t, mul_assoc] using congr(n * (($eq s : ℚ) : ℝ))
    rw [smul_add, ← period, τ.logMaxTheta_add w even_two, period]
    simp [symplecticPhase_nsmul, sq, -nsmul_eq_mul]
  have tate := Height.tendsto_div_sq (τ.localHeightDiff_mem_Icc w)
  refine tendsto_nhds_unique_of_frequently_eq (tate _)
    ((Height.tendsto_sq_mul_add_div_sq _ 0).add (tate x)) ?_
  refine (Nat.frequently_modEq pos.ne' 0).mono fun k multiple => ?_
  simp only [naive (Nat.modEq_zero_iff_dvd.1 multiple), add_zero, add_div]
theorem IsTorsionPoint.canonicalLocalHeight_eq_zero {t : ι ⊕ ι → ℝ} (torsion : IsTorsionPoint t) :
    τ.canonicalLocalHeight w t = 0 := by
  simpa [symplecticPhase] using torsion.canonicalLocalHeight_add τ w 0
theorem localHeightDiff_add_add_localHeightDiff_sub_le :
    τ.localHeightDiff w 2 (x + y) + τ.localHeightDiff w 2 (x - y) ≤
      2 * τ.localHeightDiff w 2 x + 2 * τ.localHeightDiff w 2 y := by
  simp only [localHeightDiff]
  linarith [τ.two_mul_logMaxTheta_add_le w x y, (τ.canonicalLocalHeight w).map_add_add_map_sub x y]
theorem localHeightDiff_add_nsmul_sub_le (n : ℕ) :
    τ.localHeightDiff w 2 (x + n • y) - τ.localHeightDiff w 2 x ≤
      n * (τ.localHeightDiff w 2 (x + y) - τ.localHeightDiff w 2 x) +
        n * (n - 1) * τ.localHeightDiff w 2 y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have parallelogram := τ.localHeightDiff_add_add_localHeightDiff_sub_le w (x + y) y
    rw [add_sub_cancel_right] at parallelogram
    rw [succ_nsmul', ← add_assoc]
    push_cast
    linear_combination ih (x + y) + (n : ℝ) * parallelogram
section Even
variable (even : Even M)
include even
theorem exists_apply_eq_exp_sub_localHeightDiff (dvd : M ∣ N) (l : ι ⊕ ι → ℤ) : ∃ c : ThetaChar ι M,
    w (τ.unitaryThetaVector N x (c.raiseLevel N + (↑) ∘ l)) =
      exp (τ.logThetaBound w + τ.canonicalLocalHeight w x - τ.localHeightDiff w M
        (x + (l · / N : _ → ℝ))) := by
  set t : ι ⊕ ι → ℝ := (l · / N)
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even (x + t)
  refine ⟨c, mul_left_cancel₀ (a := w (symplecticPhase x t)) (by simp) ?_⟩
  calc _ = exp (τ.logMaxTheta w M (x + t)) := by
        rw [← apply_unitaryThetaVector_add, τ.unitaryThetaVector_raiseLevel dvd, largest]
    _ = _ := by
        rw [localHeightDiff, (isTorsionPoint_div l N).canonicalLocalHeight_add]
        simp [exp_add, exp_sub, exp_log, field]
theorem localHeightDiff_add_div (l : ι ⊕ ι → ℤ) :
    τ.localHeightDiff w M (x + (l · / M : _ → ℝ)) = τ.localHeightDiff w M x := by
  simp only [localHeightDiff, (isTorsionPoint_div l M).canonicalLocalHeight_add,
    τ.logMaxTheta_add w even]
  ring
theorem exists_localHeightDiff_add_le : ∃ l : ι ⊕ ι → ℤ,
    τ.localHeightDiff w 2 (x + (l · / M : _ → ℝ)) ≤ τ.localHeightDiff w M x := by
  obtain ⟨c, le⟩ := τ.exists_logMaxTheta_add_le_two w even x
  obtain ⟨l, -, point⟩ := c.exists_toReal_eq_div
  use l
  rw [← τ.localHeightDiff_add_div w x even l, ← point]
  exact sub_le_sub_left le _
theorem localHeightDiff_nonneg : 0 ≤ τ.localHeightDiff w M x :=
  (τ.exists_localHeightDiff_add_le w x even).elim fun _ => (τ.localHeightDiff_mem_Icc w _).1.trans
theorem localHeightDiff_le_localHeightError_two :
    τ.localHeightDiff w M x ≤ τ.localHeightError w 2 :=
  (sub_le_sub_left (τ.logMaxTheta_two_le w even x) _).trans (τ.localHeightDiff_mem_Icc w x).2
theorem tendsto_logMaxTheta_div_sq : Tendsto (fun n : ℕ => τ.logMaxTheta w M (n • x) / n ^ 2) atTop
    (𝓝 (τ.canonicalLocalHeight w x)) :=
  Height.tendsto_div_sq (fun y => ⟨τ.localHeightDiff_nonneg w y even,
    τ.localHeightDiff_le_localHeightError_two w y even⟩) x
theorem canonicalLocalHeight_eq_of_abs_sub_le {q : QuadraticMap ℤ (ι ⊕ ι → ℝ) ℝ} {C : ℝ}
    (near : ∀ y, |τ.logMaxTheta w M y - q y| ≤ C) : τ.canonicalLocalHeight w = q :=
  QuadraticMap.ext fun x => tendsto_nhds_unique (τ.tendsto_logMaxTheta_div_sq w x even) <|
    Height.tendsto_div_sq (B := C) (E := 2 * C) (fun y => by grind [near y]) x
theorem localHeightDiff_le_localHeightError : τ.localHeightDiff w M x ≤ τ.localHeightError w M :=
  le_ciSup ⟨_, Set.forall_mem_range.2 (τ.localHeightDiff_le_localHeightError_two w · even)⟩ x
theorem localHeightError_two_mul_le : τ.localHeightError w (2 * M) ≤
    (τ.localHeightError w M + 3 * riemannRelationError ι w) / 4 := by
  refine ciSup_le fun x => ?_
  have halving : 4 * τ.localHeightDiff w (2 * M) x ≤
      τ.localHeightDiff w M (2 • x) + 3 * riemannRelationError ι w := by
    rw [localHeightDiff, localHeightDiff, QuadraticMap.map_nsmul_eq, two_nsmul]
    linear_combination τ.logMaxTheta_add_self_le_two_mul_level w even x
  linarith [τ.localHeightDiff_le_localHeightError w (2 • x) even]
theorem exists_parity_eq_and_le (dvd : 2 * M ∣ N) {E : ℝ}
    (le : ∀ l : ι ⊕ ι → ℤ, τ.localHeightDiff w M (l · / N) ≤ E) (γ : ThetaChar ι 2) :
    ∃ p, p.parity = γ ∧ exp (τ.logMaxTheta w N 0 - E) ≤ w (τ.thetaNull N p) := by
  obtain ⟨l, rfl, -⟩ := γ.exists_toReal_eq_div
  obtain ⟨c, value⟩ : ∃ c : ThetaChar ι M, w (τ.thetaNull N (c.raiseLevel N + (↑) ∘ l)) =
      exp (τ.logThetaBound w - τ.localHeightDiff w M (l · / N)) := by
    simpa using τ.exists_apply_eq_exp_sub_localHeightDiff w 0 even (dvd_of_mul_left_dvd dvd) l
  have bound : τ.logMaxTheta w N 0 ≤ τ.logThetaBound w := by
    simpa [localHeightDiff] using τ.localHeightDiff_nonneg w 0 ((even_two_mul M).trans_dvd dvd)
  refine ⟨_, c.parity_raiseLevel_add dvd l, ?_⟩
  grw [value, bound, le]
end Even
theorem apply_unitaryThetaVector_le (c : ThetaChar ι M) :
    w (τ.unitaryThetaVector M x c) ≤ exp (τ.logThetaBound w + τ.canonicalLocalHeight w x) := by
  grw [← τ.unitaryThetaVector_raiseLevel (dvd_mul_left M 2),
    apply_unitaryThetaVector_le_exp_logMaxTheta,
    sub_nonneg.1 (τ.localHeightDiff_nonneg w x (even_two_mul M))]
variable {τ w} in
theorem localHeightError_nonneg : 0 ≤ τ.localHeightError w 2 :=
  Set.nonempty_Icc.1 ⟨_, τ.localHeightDiff_mem_Icc w 0⟩
theorem exists_forall_apply_thetaNull_le (even : Even M) :
    ∃ s, ∀ d : ThetaChar ι 4, d.parity = s → w (τ.thetaNull 4 d) ≤ exp (τ.logMaxTheta w M 0 +
      (2 * riemannRelationError ι w - 3 / 4 * τ.localHeightError w 2)) := by
  obtain ⟨c, mem⟩ := (τ.exists_quadraticMap_sub_logMaxTheta_mem w).choose_spec
  have error : τ.localHeightError w 2 ≤
      riemannRelationError ι w + 4 / 3 * (τ.logThetaBound w - τ.logMaxTheta w 2 c.toReal) :=
    ciSup_le fun x => (mem x).2
  refine ⟨c.parity, fun d parity => ?_⟩
  obtain ⟨e, rfl : e.raiseLevel 4 + c = d⟩ := ThetaChar.exists_raiseLevel_add_eq parity
  obtain ⟨l, lift, point⟩ := c.exists_toReal_eq_div
  calc w (τ.thetaNull 4 (e.raiseLevel 4 + c)) = w (τ.unitaryThetaVector 2 c.toReal e) := by
        rw [← τ.unitaryThetaVector_raiseLevel (M := 4) (by decide)]
        simpa [lift, point, symplecticPhase] using
          (τ.apply_unitaryThetaVector_add w 0 l (e.raiseLevel 4)).symm
    _ ≤ exp (τ.logMaxTheta w 2 c.toReal) := τ.apply_unitaryThetaVector_le_exp_logMaxTheta ..
    _ ≤ _ := exp_le_exp.2 <| by
        linear_combination τ.logThetaBound_le w even + 3 / 4 * error +
          3 / 4 * riemannRelationError_nonneg (ι := ι) w
theorem apply_prod_thetaNull_le (dvd : 4 ∣ M) {d : ThetaChar ι 2 → ThetaChar ι 4}
    (parity : ∀ s, (d s).parity = s) :
    w (∏ s, τ.thetaNull 4 (d s)) ≤ exp (4 ^ Fintype.card ι * τ.logMaxTheta w M 0 +
      (2 * riemannRelationError ι w - 3 / 4 * τ.localHeightError w 2)) := by
  obtain ⟨s, small⟩ := τ.exists_forall_apply_thetaNull_le w (M := M) (by grind)
  set δ := 2 * riemannRelationError ι w - 3 / 4 * τ.localHeightError w 2
  have factor (t) : w (τ.thetaNull 4 (d t)) ≤
      exp (τ.logMaxTheta w M 0 + if t = s then δ else 0) := by
    split_ifs with eq
    · exact small _ (eq ▸ parity t)
    · simpa [τ.thetaNull_raiseLevel dvd] using
        τ.apply_unitaryThetaVector_le_exp_logMaxTheta w 0 ((d t).raiseLevel M)
  grw [map_prod, factor, ← exp_sum]
  simp [Finset.sum_add_distrib, ← two_mul, pow_mul]
theorem localHeightError_two_pow_le (a : ℕ) : τ.localHeightError w (2 ^ (a + 1)) ≤
    riemannRelationError ι w + τ.localHeightError w 2 / 4 ^ a := by
  induction a with
  | zero => simpa using riemannRelationError_nonneg w
  | succ a ih =>
    grw [pow_succ' 2 (a + 1), τ.localHeightError_two_mul_le w (by simp [parity_simps]), ih]
    exact le_of_eq (by ring)
variable {τ w x}
section OddPrime
variable {p : ℕ} [Fact p.Prime] {w : PadicPlace p} (odd : p ≠ 2)
include odd
theorem localHeightDiff_zero : τ.localHeightDiff w.abs 2 0 = 0 := by
  simp [localHeightDiff, logThetaBound, riemannRelationError_eq_zero odd]
theorem exists_localHeightDiff_nsmul_add_eq_zero (x : ι ⊕ ι → ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ ζ, τ.localHeightDiff w.abs 2 ζ ≤ ε ∧
      ∃ n : ℕ, τ.localHeightDiff w.abs 2 (n • ζ + x) = 0 := by
  obtain ⟨a, large⟩ :=
    pow_unbounded_of_one_lt (y := 4) (τ.localHeightError w.abs 2 / ε) (by norm_num)
  let y := -(2 ^ a : ℝ)⁻¹ • x
  have even : Even (2 ^ (a + 1)) := by simp [parity_simps]
  obtain ⟨l, best : _ ≤ τ.localHeightDiff w.abs (2 ^ (a + 1)) y⟩ :=
    τ.exists_localHeightDiff_add_le w.abs y even
  set ζ := y + (l · / (2 ^ (a + 1) : ℕ) : _ → ℝ)
  have half : 2 ^ a • ζ + x = 0 + (l · / (2 : ℕ) : _ → ℝ) :=
    funext (by simp [ζ, y, pow_succ, field])
  refine ⟨ζ, ?_, 2 ^ a, ?_⟩
  · calc τ.localHeightDiff w.abs 2 ζ ≤ τ.localHeightError w.abs (2 ^ (a + 1)) :=
          best.trans (τ.localHeightDiff_le_localHeightError w.abs y even)
      _ ≤ ε := by
          grw [localHeightError_two_pow_le, riemannRelationError_eq_zero odd, zero_add,
            div_le_comm₀ (by positivity) pos, large]
  · rw [half, τ.localHeightDiff_add_div _ _ even_two, localHeightDiff_zero odd]
end OddPrime
omit [NeZero M] in
theorem norm_unitaryThetaVector_apply (c : ThetaChar ι M) :
    ‖τ.unitaryThetaVector M x c‖ = ‖τ.theta (x + c.toReal) 0‖ := by
  simp [unitaryThetaVector, unitaryTheta_eq_symplecticPhase_mul_theta, symplecticPhase,
    Complex.norm_exp, add_comm x]
theorem exp_logMaxTheta_complex (even : Even M) :
    exp (τ.logMaxTheta (NormedField.toAbsoluteValue ℂ) M x) = ‖τ.unitaryThetaVector M x‖ :=
  (τ.exp_logMaxTheta (NormedField.toAbsoluteValue ℂ) even x).trans (IsGreatest.pi_norm (τ.unitaryThetaVector M x)).csSup_eq
theorem canonicalLocalHeight_complex : τ.canonicalLocalHeight (NormedField.toAbsoluteValue ℂ) = 0 := by
  let L := τ.logMaxTheta (NormedField.toAbsoluteValue ℂ) 2
  have continuous : Continuous L := isOpenEmbedding_exp.isInducing.continuous_iff.2 <|
    τ.continuous_unitaryThetaVector.norm.congr fun _ => (exp_logMaxTheta_complex even_two).symm
  have periodic : TorusFourier.IsPeriodic L := fun l x => by
    simp [L, logMaxTheta, unitaryThetaVector,
      Heisenberg.isPeriodic_norm (τ.unitaryTheta_mem_thetaFunctions _) l x]
  obtain ⟨C, le_C⟩ := (periodic.isCompact_range continuous).isBounded.exists_norm_le
  exact τ.canonicalLocalHeight_eq_of_abs_sub_le _ even_two fun y => by simpa using le_C _ ⟨y, rfl⟩
end SiegelSpace
end
end

-- Lib.Theta.Estimates.Size
section
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {τ : SiegelSpace ι}
theorem SiegelSpace.norm_thetaNull_le_thetaMax : ‖τ.thetaNull M‖ ≤ τ.thetaMax :=
  (pi_norm_le_iff_of_nonempty _).2 fun _ ↦ τ.norm_theta_le_thetaMax _
omit [DecidableEq ι] in
theorem SiegelSpace.riemannRelationError_complex_le_card : riemannRelationError ι (NormedField.toAbsoluteValue ℂ) ≤ (Fintype.card ι) := by
  have two : (NormedField.toAbsoluteValue ℂ) 2 = 2 := Complex.norm_two
  have eq : riemannRelationError ι (NormedField.toAbsoluteValue ℂ) = (Fintype.card ι) * Real.log 2 := by
    simp [riemannRelationError, AbsoluteValue.arch_eq_one two, two, Real.log_four_eq, two_mul]
  grw [eq, Real.log_two_le_one, mul_one]
section Bounds
variable (τ)
theorem SiegelSpace.thetaMax_le_exp_mul (even : Even M) (x : ι ⊕ ι → ℝ) :
    τ.thetaMax ≤ Real.exp (τ.localHeightDiff (NormedField.toAbsoluteValue ℂ) M x) * ‖τ.unitaryThetaVector M x‖ := by
  have bound : τ.thetaMax ≤ Real.exp (τ.logThetaBound (NormedField.toAbsoluteValue ℂ)) := ciSup_le fun x ↦ by
    simpa [canonicalLocalHeight_complex, norm_unitaryThetaVector_apply, ThetaChar.toReal_zero]
      using τ.apply_unitaryThetaVector_le (NormedField.toAbsoluteValue ℂ) x (0 : ThetaChar ι 2)
  simpa [← τ.exp_logMaxTheta_complex even, ← Real.exp_add, localHeightDiff,
    canonicalLocalHeight_complex] using bound
theorem SiegelSpace.thetaMax_le_mul_norm_thetaNull (even : Even M) :
    τ.thetaMax ≤ Real.exp (Fintype.card ι) * ‖τ.thetaNull M‖ := by
  grw [τ.thetaMax_le_exp_mul even 0, localHeightDiff, map_zero, add_zero,
    τ.logThetaBound_le _ even, add_sub_cancel_left, half_le_self (riemannRelationError_nonneg _),
    riemannRelationError_complex_le_card, unitaryThetaVector_zero]
theorem SiegelSpace.thetaMax_le_exp_localHeightError_mul (even : Even M) (x : ι ⊕ ι → ℝ) :
    τ.thetaMax ≤ Real.exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) M) * ‖τ.unitaryThetaVector M x‖ := by
  grw [τ.thetaMax_le_exp_mul even x, τ.localHeightDiff_le_localHeightError (NormedField.toAbsoluteValue ℂ) x even]
open MeasureTheory SeveralVariables in
theorem SiegelSpace.thetaMax_pow_four_mul_det_imPart_le (even : Even M) : τ.thetaMax ^ 4 * τ.imPart.det ≤
    (Fintype.card (ThetaChar ι M) * Real.exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) M) ^ 2) ^ 2 := by
  set Λ := Real.exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) M)
  set d := ((2 : ℝ) • τ.imPart).det
  have d_pos : 0 < d := (τ.posDef_im.smul two_pos).det_pos
  let f (c : ThetaChar ι M) (x) := ‖τ.theta (x + c.toReal) 0‖ ^ 2
  have mean (c) : ∫ x in Set.Icc 0 1, f c x = (√d)⁻¹ := by
    simpa [d] using τ.integral_norm_theta_mulVec_add_sq isUnit_one c.toReal
  have integrable (c) : IntegrableOn (f c) (Set.Icc 0 1) :=
    .of_integral_ne_zero (by simpa [mean] using (Real.sqrt_pos.2 d_pos).ne')
  have le_sum (x) : τ.thetaMax ^ 2 ≤ Λ ^ 2 * ∑ c, f c x := by
    have pos := τ.thetaMax_pos
    grw [τ.thetaMax_le_exp_localHeightError_mul even x, mul_pow, norm_sq_le_normSq]
    simp [normSq, norm_unitaryThetaVector_apply, f, Λ]
  have le_mean : τ.thetaMax ^ 2 ≤ Λ ^ 2 * (Fintype.card (ThetaChar ι M) * (√d)⁻¹) := by
    simpa [Measure.real, Real.volume_Icc_pi, mean, integral_const_mul,
      integral_finsetSum _ fun c _ ↦ integrable c] using integral_mono
        continuous_const.integrableOn_Icc
        ((integrable_finsetSum _ fun c _ ↦ integrable c).const_mul _) le_sum
  have det_le : τ.imPart.det ≤ d :=
    (le_mul_of_one_le_left τ.posDef_im.det_pos.le (one_le_pow₀ one_le_two)).trans (det_smul ..).ge
  grw [det_le, pow_mul τ.thetaMax 2 2, le_mean]
  simp [mul_pow, d_pos.le, field]
theorem SiegelSpace.det_imPart_smul_le (γ : symplecticGroup ι ℤ) :
    (γ • τ).imPart.det ≤ (9 * (144 * (τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2 + 1)) ^ (Fintype.card ι)) ^ 2 := by
  set E := τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2
  obtain ⟨k, pow_le, lt_pow⟩ : ∃ k : ℕ, 4 ^ k ≤ E + 1 ∧ E + 1 < 4 ^ (k + 1) :=
    exists_nat_pow_near (le_add_of_nonneg_left localHeightError_nonneg) (by norm_num)
  have Λ_le : Real.exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) (2 ^ (k + 2))) ≤ 3 ^ ((Fintype.card ι) + 1) := by
    grw [τ.localHeightError_two_pow_le (NormedField.toAbsoluteValue ℂ) (k + 1), riemannRelationError_complex_le_card,
      div_le_one_of_le₀ (by linarith : E ≤ _) (by positivity), ← Real.exp_one_lt_three]
    simp
  calc _ ≤ τ.thetaMax ^ 4 * τ.imPart.det := τ.det_imPart_smul_le_thetaMax_pow_mul_det γ
    _ ≤ ((2 ^ (k + 2)) ^ ((Fintype.card ι) + (Fintype.card ι)) * (3 ^ ((Fintype.card ι) + 1)) ^ 2) ^ 2 := by
        grw [τ.thetaMax_pow_four_mul_det_imPart_le (M := 2 ^ (k + 2)) (by simp [parity_simps]),
          Λ_le]
        simp
    _ = (9 * (144 * 4 ^ k) ^ (Fintype.card ι)) ^ 2 := by
        simp only [show (4 : ℝ) = 2 ^ 2 by norm_num, show (144 : ℝ) = 2 ^ 4 * 3 ^ 2 by norm_num,
          mul_pow, ← pow_mul]
        ring
    _ ≤ _ := by grw [pow_le]
end Bounds
theorem SiegelSpace.localHeightError_le_of_isFarFromZeroLocus (dvd : 4 ∣ M) {Y : ℝ}
    (far : IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y) :
    τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2 ≤ 4 * ((Fintype.card ι) + Y / 3) := by
  set E := τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2
  let m := τ.logMaxTheta (NormedField.toAbsoluteValue ℂ) M 0
  have even : Even M := by grind
  obtain ⟨s, small : ∀ d, ThetaChar.parity d = s →
      (NormedField.toAbsoluteValue ℂ) (τ.thetaNull 4 d) ≤ Real.exp (m + (2 * riemannRelationError ι (NormedField.toAbsoluteValue ℂ) - 3 / 4 * E))⟩ :=
    τ.exists_forall_apply_thetaNull_le (NormedField.toAbsoluteValue ℂ) even
  obtain ⟨d, parity, chart⟩ := exists_mem_cuspSupports_iff.1 far s
  have le : m ≤ Y + (m + (2 * (Fintype.card ι) - 3 / 4 * E)) := Real.exp_le_exp.1 <| calc
    _ = ‖τ.thetaNull M‖ := by simp [m, τ.exp_logMaxTheta_complex even]
    _ ≤ Real.exp Y * (NormedField.toAbsoluteValue ℂ) (τ.thetaNull 4 d) := by
      simpa [τ.thetaNull_raiseLevel dvd] using (inChart_closedBall.1 chart).2
    _ ≤ _ := by grw [small d parity, riemannRelationError_complex_le_card, ← Real.exp_add]
  linarith [show (0 : ℝ) ≤ (Fintype.card ι) by positivity]
theorem SiegelSpace.thetaMax_le_of_isFarFromZeroLocus (dvd : 4 ∣ M) {Y : ℝ}
    (far : IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y) (x : ι ⊕ ι → ℝ) :
    τ.thetaMax ≤ Real.exp (4 * ((Fintype.card ι) + Y / 3)) * ‖τ.unitaryThetaVector M x‖ := by
  have even : Even M := by grind
  grw [τ.thetaMax_le_exp_mul even x, τ.localHeightDiff_le_localHeightError_two (NormedField.toAbsoluteValue ℂ) x even,
    localHeightError_le_of_isFarFromZeroLocus dvd far]
theorem exists_isCompact_smul_mem (dvd : 4 ∣ M) (Y : ℝ) :
    ∃ K : Set (SiegelSpace ι), IsCompact K ∧
      ∀ τ : SiegelSpace ι, IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y →
        ∃ γ : symplecticGroup ι ℤ, γ • τ ∈ K := by
  obtain ⟨r, bounded⟩ : ∃ r : ℝ, ∀ (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ),
      (γ • τ).IsReduced → IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y →
        ∀ i j, |(γ • τ).complexStructure i j| ≤ r :=
    ⟨_, fun τ γ reduced far i j ↦ by
      have nonneg : 0 ≤ τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2 := localHeightError_nonneg
      grw [reduced.abs_complexStructure_le, det_imPart_smul_le,
        localHeightError_le_of_isFarFromZeroLocus dvd far]⟩
  refine ⟨complexStructure ⁻¹' (Set.Icc (-r) r).matrix,
    isClosedEmbedding_complexStructure.isCompact_preimage isCompact_Icc.matrix, fun τ far ↦ ?_⟩
  obtain ⟨γ, reduced⟩ := τ.exists_isReduced_smul
  exact ⟨γ, fun i j ↦ abs_le.1 (bounded τ γ reduced far i j)⟩
theorem SiegelSpace.norm_prod_thetaNull_mul_pow_le (dvd : 4 ∣ M)
    {d : ThetaChar ι 2 → ThetaChar ι 4} (parity : ∀ s, (d s).parity = s) {e a : ℕ}
    (le : 2 * e ≤ 4 ^ a) :
    ‖∏ s, τ.thetaNull 4 (d s)‖ / ‖τ.thetaNull M‖ ^ 4 ^ (Fintype.card ι) *
      Real.exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) (2 ^ (a + 1))) ^ e ≤ Real.exp ((e + 2) * (Fintype.card ι)) := by
  set E := τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2
  have product : ‖∏ s, τ.thetaNull 4 (d s)‖ / ‖τ.thetaNull M‖ ^ 4 ^ (Fintype.card ι) ≤
      Real.exp (2 * (Fintype.card ι) - 3 / 4 * E) := by
    have norm_eq : ‖τ.thetaNull M‖ ^ 4 ^ (Fintype.card ι) = Real.exp (4 ^ (Fintype.card ι) * τ.logMaxTheta (NormedField.toAbsoluteValue ℂ) M 0) := by
      simp [← τ.unitaryThetaVector_zero, ← exp_logMaxTheta_complex (M := M) (by grind),
        ← Real.exp_nat_mul, -unitaryThetaVector_zero]
    grw [norm_eq, div_le_iff₀' (Real.exp_pos _), ← Real.exp_add,
      ← riemannRelationError_complex_le_card]
    exact τ.apply_prod_thetaNull_le (NormedField.toAbsoluteValue ℂ) dvd parity
  have E_nonneg : 0 ≤ E := localHeightError_nonneg
  have share : e * (E / 4 ^ a) ≤ E * (1 / 2) := by
    grw [mul_div_left_comm,
      show (e : ℝ) / 4 ^ a ≤ 1 / 2 by field_simp; exact_mod_cast mul_comm 2 e ▸ le]
  calc _ ≤ Real.exp (2 * (Fintype.card ι) - 3 / 4 * E + e * ((Fintype.card ι) + E / 4 ^ a)) := by
        grw [product, localHeightError_two_pow_le, riemannRelationError_complex_le_card,
          ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)
end
end
end

-- Lib.Theta.Estimates.Wronskian
section
open Complex hiding normSq
open Heisenberg Matrix SeveralVariables
open scoped Real
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M N : ℕ}
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable (τ : SiegelSpace ι)
def SiegelSpace.wronskian (M : ℕ) (x : ι ⊕ ι → ℝ) : Matrix ι (ThetaChar ι M × ThetaChar ι M) ℂ :=
  of fun j ↦ wedge (τ.unitaryThetaVector M x) fun c ↦
    τ.unitaryFactor x * fderiv ℂ (τ.theta c.toReal) (τ.periodMap x) (Pi.single j 1)
def SiegelSpace.wronskianMinor (M : ℕ) : (ι → ThetaChar ι M × ThetaChar ι M) → ℂ :=
  ((M / (2 * π * I) : ℂ) • τ.wronskian M 0).maximalMinor
theorem SiegelSpace.wronskian_raiseLevel [NeZero M] (dvd : N ∣ M) (x j) (a b : ThetaChar ι N) :
    τ.wronskian M x j (a.raiseLevel M, b.raiseLevel M) = τ.wronskian N x j (a, b) := by
  simp [wronskian, wedge_apply, unitaryThetaVector, ThetaChar.toReal_raiseLevel dvd]
theorem SiegelSpace.vecMul_wronskian (x : ι ⊕ ι → ℝ) (v : ι → ℂ) : v ᵥ* τ.wronskian M x =
    wedge (τ.unitaryThetaVector M x) fun c ↦
      τ.unitaryFactor x * fderiv ℂ (τ.theta c.toReal) (τ.periodMap x) v := by
  ext p
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp [wronskian, wedge_apply, vecMul, dotProduct, Finset.mul_sum, mul_sub, mul_left_comm]
theorem SiegelSpace.wedge_velocity {x y : ι ⊕ ι → ℝ} {a : ℝ → ℂ} {θ : ℝ → ThetaChar ι M → ℂ} {θ'}
    (along : ∀ t, θ t = a t • τ.unitaryThetaVector M (x + t • y))
    (velocity : HasDerivAt θ θ' 0) :
    wedge (τ.unitaryThetaVector M x) θ' = a 0 • τ.periodMap y ᵥ* τ.wronskian M x := by
  let ϑ (t : ℝ) (c : ThetaChar ι M) := τ.theta c.toReal (τ.periodMap (x + t • y))
  let ϑ' (c : ThetaChar ι M) := fderiv ℂ (τ.theta c.toReal) (τ.periodMap x) (τ.periodMap y)
  have entire (c) : HasDerivAt (ϑ · c) (ϑ' c) 0 := by
    simpa [ϑ] using!
      ((τ.differentiable_theta _ _).hasFDerivAt.restrictScalars ℝ).hasLineDerivAt (τ.periodMap y)
  have minors (b c) : (fun t ↦ θ t c * ϑ t b) = fun t ↦ θ t b * ϑ t c := by
    simp [along, ϑ, unitaryThetaVector, unitaryTheta, mul_assoc, mul_comm, mul_left_comm]
  rw [vecMul_wronskian]
  rw [hasDerivAt_pi] at velocity
  ext ⟨b, c⟩
  have leibniz : θ' c * ϑ 0 b + θ 0 c * ϑ' b = θ' b * ϑ 0 c + θ 0 b * ϑ' c :=
    ((velocity c).fun_mul (entire b)).unique
      (by simpa only [minors] using (velocity b).fun_mul (entire c))
  simp only [wedge_apply, along, ϑ, unitaryThetaVector, unitaryTheta, Pi.smul_apply, smul_eq_mul,
    zero_smul, add_zero] at leibniz ⊢
  linear_combination τ.unitaryFactor x * leibniz
variable [NeZero M]
theorem SiegelSpace.analyticAt_unitaryThetaVector (x) : AnalyticAt ℝ (τ.unitaryThetaVector M) x :=
  .pi fun _ ↦ τ.analyticAt_unitaryTheta _ x
theorem SiegelSpace.wedge_fderiv (x y : ι ⊕ ι → ℝ) :
    wedge (τ.unitaryThetaVector M x) (fderiv ℝ (τ.unitaryThetaVector M) x y) =
      τ.periodMap y ᵥ* τ.wronskian M x := by
  have line := (τ.analyticAt_unitaryThetaVector (M := M) x).differentiableAt.hasFDerivAt
    |>.hasLineDerivAt y
  simpa using τ.wedge_velocity (a := 1) (by simp) line
omit [DecidableEq ι] in
theorem DifferentiableAt.hasDerivAt_add_mul_sub {κ : Type} [Fintype κ]
    {Θ : (ι ⊕ ι → ℝ) → κ → ℂ} {x} (smooth : DifferentiableAt ℝ Θ x) (y a b) :
    HasDerivAt (fun t : ℝ ↦ Θ (x + t • y) a * Θ (x - t • y) b)
      (-wedge (Θ x) (fderiv ℝ Θ x y) (a, b)) 0 := by
  have line (c y) : HasDerivAt (fun t : ℝ ↦ Θ (x + t • y) c) (fderiv ℝ Θ x y c) 0 :=
    hasDerivAt_pi.1 (smooth.hasFDerivAt.hasLineDerivAt y) c
  simpa [wedge_apply, sub_eq_add_neg, mul_comm] using (line a y).fun_mul (line b (-y))
theorem SiegelSpace.hasDerivAt_add_mul_sub (x y : ι ⊕ ι → ℝ) (a b : ThetaChar ι M) : HasDerivAt
    (fun t : ℝ ↦ τ.unitaryThetaVector M (x + t • y) a * τ.unitaryThetaVector M (x - t • y) b)
      (-(τ.periodMap y ᵥ* τ.wronskian M x) (a, b)) 0 := by
  rw [← wedge_fderiv]
  exact (τ.analyticAt_unitaryThetaVector x).differentiableAt.hasDerivAt_add_mul_sub y a b
section Transformation
variable {τ} {γ : symplecticGroup ι ℤ} {φ : ThetaChar ι M → ThetaChar ι M} {α : ThetaChar ι M → ℂ}
  (law : ∀ c y,
    τ.unitaryThetaVector M y c = α c * (γ • τ).unitaryThetaVector M (γ.1.map (↑) *ᵥ y) (φ c))
include law
theorem SiegelSpace.vecMul_wronskian_eq (v a b) : (v ᵥ* τ.wronskian M 0) (a, b) = α a * α b *
    (v ᵥ* ((τ.tangentMap γ)ᵀ * (γ • τ).wronskian M 0)) (φ a, φ b) := by
  obtain ⟨y, rfl⟩ := τ.periodMap.surjective v
  let y' := γ.1.map (↑) *ᵥ y
  have image : τ.tangentMap γ *ᵥ τ.periodMap y = (γ • τ).periodMap y' :=
    (τ.periodMap_smul γ y).symm
  rw [← vecMul_vecMul, vecMul_transpose, image]
  let Θ := τ.unitaryThetaVector M
  let Θ' := (γ • τ).unitaryThetaVector M
  have product (t : ℝ) : Θ (0 + t • y) a * Θ (0 - t • y) b =
      α a * α b * (Θ' (0 + t • y') (φ a) * Θ' (0 - t • y') (φ b)) := by
    simp [Θ, Θ', law, y', mulVec_smul, mulVec_neg, mul_mul_mul_comm]
  have left := τ.hasDerivAt_add_mul_sub 0 y a b
  have right := ((γ • τ).hasDerivAt_add_mul_sub 0 y' (φ a) (φ b)).const_mul (α a * α b)
  rw [funext product] at left
  linear_combination -left.unique right
theorem SiegelSpace.wronskianMinor_eq (E) : τ.wronskianMinor M E = (∏ j, α (E j).1 * α (E j).2) *
    ((τ.tangentMap γ).det * (γ • τ).wronskianMinor M fun j ↦ (E j).map φ φ) := by
  let W (τ : SiegelSpace ι) := (M / (2 * π * I) : ℂ) • τ.wronskian M 0
  have column (i a b) : W τ i (a, b) =
      α a * α b * ((τ.tangentMap γ)ᵀ * W (γ • τ)) i (φ a, φ b) := by
    simpa [W, mul_left_comm] using!
      (have eqStep1 := vecMul_wronskian_eq law (Pi.single i 1) a b; congr(M / (2 * π * I) * ($eqStep1)))
  unfold wronskianMinor maximalMinor
  rw [← det_transpose (τ.tangentMap γ), ← det_mul, ← det_mul_row]
  exact congrArg det (Matrix.ext fun i j ↦ column i _ _)
end Transformation
theorem SiegelSpace.riemann_relation_wronskian (even : Even M) {c : Fin 4 → ThetaChar ι M}
    (hc : ∑ i, (c i).parity = 0) :
    ∃ (k : ThetaChar ι 2 → ℕ) (e : ThetaChar ι 2 → Fin 4 → ThetaChar ι M),
      ∀ s w z v, letI Θ := τ.unitaryThetaVector M
        2 ^ Fintype.card ι * (Θ (s + w) (c 0) * Θ (s - w) (c 1)) *
          (v ᵥ* τ.wronskian M z) (c 2, c 3) =
        ∑ η, thetaRootOfUnity M ^ k η * (Θ (s + z) (e η 0) * Θ (s - z) (e η 1)) *
          (v ᵥ* τ.wronskian M w) (e η 2, e η 3) := by
  obtain ⟨k, e, riemann⟩ := exists_prod_unitaryThetaVector_eq_sum even hc
  refine ⟨k, e, fun s w z ↦ τ.periodMap.surjective.forall.2 fun y ↦ ?_⟩
  set Θ := τ.unitaryThetaVector M
  let a := 2 ^ Fintype.card ι * (Θ (s + w) (c 0) * Θ (s - w) (c 1))
  let A (η) := thetaRootOfUnity M ^ k η * (Θ (s + z) (e η 0) * Θ (s - z) (e η 1))
  have relation (u) : a * (Θ (z + u) (c 2) * Θ (z - u) (c 3)) =
      ∑ η, A η * (Θ (w + u) (e η 2) * Θ (w - u) (e η 3)) := by
    simpa [Fin.prod_univ_four, a, A, mul_assoc] using riemann τ s w z u
  have left := (τ.hasDerivAt_add_mul_sub z y (c 2) (c 3)).const_mul a
  have right := HasDerivAt.fun_sum (u := .univ) fun η _ ↦
    (τ.hasDerivAt_add_mul_sub w y (e η 2) (e η 3)).const_mul (A η)
  rw [funext fun t : ℝ ↦ relation (t • y)] at left
  simpa using left.unique right
theorem SiegelSpace.bilinForm_eq_normSq (y : ι ⊕ ι → ℝ) :
    bilinForm (-J ι ℤ) (τ.complexStructure *ᵥ y) y = normSq (τ.periodMap y ᵥ* τ.sqrtIm⁻¹) := by
  set z := τ.periodMap y
  set u := z ᵥ* τ.sqrtIm⁻¹
  have half (x) : τ.imPart.map ofReal *ᵥ ofReal ∘ x ∘ .inl = ofReal ∘ im ∘ τ.periodMap x :=
    funext (by simp [periodMap_apply, imPart, mulVec, dotProduct])
  let w := ofReal ∘ (τ.complexStructure *ᵥ y) ∘ .inl - I • ofReal ∘ y ∘ .inl
  have conj : τ.sqrtIm *ᵥ τ.sqrtIm *ᵥ w = star z := by
    simp [w, z, sqrtIm_mul_self, mulVec_sub, mulVec_smul, half, periodMap_complexStructure_mulVec,
      funext_iff, Complex.ext_iff]
  refine ofReal_injective ?_
  calc _ = z ⬝ᵥ w := by
        rw [τ.bilinForm_neg_J_eq_periodMap, periodMap_complexStructure_mulVec]
        simp [w, z, dotProduct_comm (τ.periodMap y)]
    _ = u ⬝ᵥ τ.sqrtIm *ᵥ w := by simp [u, dotProduct_mulVec]
    _ = u ⬝ᵥ star u := by simp [u, star_vecMul, conjTranspose_nonsing_inv, ← conj]
    _ = _ := by rw [ofReal_normSq, dotProduct_comm]
theorem SiegelSpace.exists_norm_le_norm_wedge_fderiv {κ : Type} [Fintype κ] {Θ : _ → κ → ℂ} {D : ℕ} [NeZero D]
    {χ : κ → _} (mem : ∀ c, (Θ · c) ∈ thetaFunctions τ.complexStructure (D • -J ι ℤ) (χ c))
    (smooth : Differentiable ℝ Θ) : ∃ x, ∀ y, ‖τ.periodMap y ᵥ* τ.sqrtIm⁻¹‖ * ‖Θ x‖ ^ 2 ≤
      Fintype.card κ * ‖wedge (Θ x) (fderiv ℝ Θ x y)‖ := by
  set n := Fintype.card κ
  have periodic : TorusFourier.IsPeriodic fun x ↦ normSq (Θ x) := fun l x ↦ by
    simp only [normSq, isPeriodic_norm (mem _) l x]
  have compact := periodic.isCompact_range (continuous_normSq.comp smooth.continuous)
  obtain ⟨_, ⟨x, rfl⟩, least⟩ := compact.exists_isLeast (Set.range_nonempty _)
  refine ⟨x, fun y ↦ ?_⟩
  set u := τ.periodMap y ᵥ* τ.sqrtIm⁻¹
  set w := wedge (Θ x) (fderiv ℝ Θ x y)
  let g (p) (c : _ × _) := Θ (x + p) c.1 * Θ (x - p) c.2
  have holomorphic (c) : IsHolomorphicSection τ.complexStructure (2 • D • -J ι ℤ) (g · c) :=
    (add_mul_sub_mem_thetaFunctions (by simp [-nsmul_eq_mul]) (mem _) (mem _) x).1
  have norm_g (p) : normSq (g p) = normSq (Θ (x + p)) * normSq (Θ (x - p)) := by
    simp [g, normSq, mul_pow, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have least_g (p) : normSq (g 0) ≤ normSq (g p) := by
    simpa [norm_g] using mul_le_mul (least ⟨_, rfl⟩) (least ⟨_, rfl⟩)
      (normSq_nonneg _) (normSq_nonneg _)
  have fast := calc 2 * π * D * (normSq u * normSq (Θ x) ^ 2)
    _ = π * bilinForm (2 • D • -J ι ℤ) (τ.complexStructure *ᵥ y) y * normSq (g 0) := by
      simp only [norm_g, map_nsmul, LinearMap.smul_apply, bilinForm_eq_normSq, add_zero, sub_zero]
      ring
    _ ≤ normSq (-w) := mul_normSq_le_normSq_velocity holomorphic least_g
      fun c ↦ (smooth x).hasDerivAt_add_mul_sub y c.1 c.2
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (‖u‖ * ‖Θ x‖ ^ 2) ^ 2
    _ ≤ 2 * π * D * (normSq u * normSq (Θ x) ^ 2) := by
      grw [← norm_sq_le_normSq, ← norm_sq_le_normSq, ← Real.two_le_pi, ← mul_pow,
        ← Nat.one_le_cast.2 (NeZero.one_le (n := D))]
      linarith [sq_nonneg (‖u‖ * ‖Θ x‖ ^ 2)]
    _ ≤ normSq (-w) := fast
    _ ≤ (n * ‖w‖) ^ 2 := by
      grw [normSq_le_card_mul, Fintype.card_prod, Nat.cast_mul, mul_pow, sq (n : ℝ), norm_neg]
variable (M) in
theorem SiegelSpace.exists_norm_le_norm_vecMul_wronskian : ∃ x, ∀ z : ι → ℂ,
    ‖z ᵥ* τ.sqrtIm⁻¹‖ * ‖τ.unitaryThetaVector M x‖ ^ 2 ≤
      Fintype.card (ThetaChar ι M) * ‖z ᵥ* τ.wronskian M x‖ := by
  simpa only [τ.periodMap.surjective.forall, wedge_fderiv] using
    τ.exists_norm_le_norm_wedge_fderiv (Θ := τ.unitaryThetaVector M) (D := 1)
      (fun _ ↦ by simpa only [one_smul] using! τ.unitaryTheta_mem_thetaFunctions _)
      fun x ↦ (τ.analyticAt_unitaryThetaVector x).differentiableAt
variable (even : Even M)
include even
theorem SiegelSpace.eq_zero_of_vecMul_wronskian {x v} (zero : v ᵥ* τ.wronskian M x = 0) : v = 0 := by
  obtain ⟨w, large⟩ := τ.exists_norm_le_norm_vecMul_wronskian M
  set Θ := τ.unitaryThetaVector M
  have vanishes : v ᵥ* τ.wronskian M w = 0 := funext fun (a, b) ↦ by
    obtain ⟨s, ha, hb⟩ : ∃ s, Θ (s + x) a ≠ 0 ∧ Θ (s - x) b ≠ 0 :=
      τ.exists_unitaryTheta_add_ne_zero _ _ x
    obtain ⟨k, e, relation⟩ := τ.riemann_relation_wronskian even (c := ![a, b, a, b]) <| by
      simpa [Fin.sum_univ_four, add_assoc] using ZModModule.add_self (a.parity + b.parity)
    have product : 2 ^ Fintype.card ι * (Θ (s + x) a * Θ (s - x) b) *
        (v ᵥ* τ.wronskian M w) (a, b) = 0 := (relation s x w v).trans (by simp [zero])
    simpa [ha, hb] using product
  have short : ‖v ᵥ* τ.sqrtIm⁻¹‖ * ‖Θ w‖ ^ 2 ≤ 0 := by simpa [vanishes] using large v
  refine vecMul_injective_of_invertible τ.sqrtIm⁻¹ ?_
  simpa [mul_nonpos_iff, Θ, τ.unitaryThetaVector_ne_zero even] using short
theorem SiegelSpace.eq_zero_of_hasDerivAt_smul {x y : ι ⊕ ι → ℝ} {a : ℝ → ℂ} {θ : ℝ → ThetaChar ι M → ℂ} {θ'}
    (along : ∀ t, θ t = a t • τ.unitaryThetaVector M (x + t • y)) (ne : a 0 ≠ 0)
    (velocity : HasDerivAt θ θ' 0) (radial : θ' ∈ ℂ ∙ θ 0) : y = 0 := by
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 radial
  have zero : a 0 • τ.periodMap y ᵥ* τ.wronskian M x = 0 := by
    rw [← τ.wedge_velocity along velocity]
    simp [along]
  exact τ.periodMap.map_eq_zero_iff.1
    (τ.eq_zero_of_vecMul_wronskian even (by simpa [ne] using zero))
theorem SiegelSpace.linearIndependent_wronskian (x) : LinearIndependent ℂ (τ.wronskian M x).row :=
  vecMul_injective_iff.1 <| (injective_iff_map_eq_zero (vecMulLinear _)).2 fun _ ↦
    τ.eq_zero_of_vecMul_wronskian even
theorem SiegelSpace.wronskianMinor_ne_zero : τ.wronskianMinor M ≠ 0 :=
  maximalMinor_ne_zero_iff.2 <| (τ.linearIndependent_wronskian even 0).units_smul fun _ ↦
    .mk0 (M / (2 * π * I)) (by simp [NeZero.ne])
end
end
end

-- Lib.Theta.Torus.Product
section
open Matrix ProfiniteInt
variable {ι ι' : Type} {R : Type}
variable (ι') in
def Matrix.symplecticComap [DecidableEq ι'] (f : ι → ι') : Matrix (ι ⊕ ι) (ι' ⊕ ι') ℤ :=
  submatrix 1 (Sum.map f f) id
@[simp] theorem Matrix.symplecticComap_mulVec [Ring R] [Fintype ι'] [DecidableEq ι'] (f : ι → ι')
    (v : ι' ⊕ ι' → R) : (symplecticComap ι' f).map (↑) *ᵥ v = v ∘ Sum.map f f :=
  map_intCast_submatrix_one_mulVec ..
namespace SiegelSpace
theorem symplecticAdjoint_symplecticComap [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (f : ι → ι') : (SiegelSpace.symplecticAdjoint (symplecticComap ι' f)) = (symplecticComap ι' f)ᵀ :=
  symplecticAdjoint_eq_of_transpose_mul <| by
    ext (_ | _) (_ | _) <;>
      simp [symplecticComap, J, Matrix.mul_apply, Matrix.one_apply, eq_comm, -ite_mul]
section Blocks
def pair (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) : (ι ⊕ ι') ⊕ (ι ⊕ ι') → R :=
  Sum.elim x x' ∘ Equiv.sumSumSumComm ι ι' ι ι'
@[simp] theorem pair_comp_inl (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    pair x x' ∘ Sum.map .inl .inl = x := by
  ext (i | i) <;> rfl
@[simp] theorem pair_comp_inr (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    pair x x' ∘ Sum.map .inr .inr = x' := by
  ext (i | i) <;> rfl
@[simp] theorem pair_comp_inl_comp_inr (z : (ι ⊕ ι') ⊕ (ι ⊕ ι') → R) :
    pair (z ∘ Sum.map .inl .inl) (z ∘ Sum.map .inr .inr) = z := by
  ext ((i | i) | (i | i)) <;> rfl
theorem exists_eq_pair (z : (ι ⊕ ι') ⊕ (ι ⊕ ι') → R) : ∃ x x', z = pair x x' :=
  ⟨_, _, (pair_comp_inl_comp_inr z).symm⟩
theorem comp_pair {S : Type} (f : R → S) (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    f ∘ pair x x' = pair (f ∘ x) (f ∘ x') := by
  ext ((i | i) | (i | i)) <;> rfl
@[simp] theorem pair_add_pair [Add R] (x y : ι ⊕ ι → R) (x' y' : ι' ⊕ ι' → R) :
    pair x x' + pair y y' = pair (x + y) (x' + y') := by
  ext ((i | i) | (i | i)) <;> rfl
theorem pair_zero [Zero R] : pair (0 : ι ⊕ ι → R) (0 : ι' ⊕ ι' → R) = 0 :=
  pair_comp_inl_comp_inr 0
@[simp] theorem smul_pair {S : Type} [SMul S R] (r : S) (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    r • pair x x' = pair (r • x) (r • x') :=
  comp_pair (r • ·) x x'
variable [CommRing R] [Fintype ι] [Fintype ι']
variable [DecidableEq ι] [DecidableEq ι'] (a : Matrix (ι ⊕ ι) (ι ⊕ ι) R)
  (d : Matrix (ι' ⊕ ι') (ι' ⊕ ι') R)
abbrev pairBlocks := directSum (R := R) (.sumSumSumComm ι ι ι' ι')
theorem J_sum_eq_pairBlocks : J (ι ⊕ ι') R = pairBlocks (J ι R, J ι' R) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [directSum_apply, J, Matrix.one_apply]
@[simp] theorem pairBlocks_mulVec (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    pairBlocks (a, d) *ᵥ pair x x' = pair (a *ᵥ x) (d *ᵥ x') := by
  ext ((i | i) | (i | i)) <;> simp [directSum_apply, pair, mulVec, dotProduct]
theorem bilinForm_neg_J_pair (x y : ι ⊕ ι → R) (x' y' : ι' ⊕ ι' → R) :
    bilinForm (-J _ ℤ) (pair x x') (pair y y') =
      bilinForm (-J ι ℤ) x y + bilinForm (-J ι' ℤ) x' y' := by
  simp [↓bilinForm_neg_J, pair, dotProduct, add_sub_add_comm]
theorem symplecticAdjoint_proj_mul_proj_add : (SiegelSpace.symplecticAdjoint (symplecticComap (ι ⊕ ι') Sum.inl)) * (symplecticComap (ι ⊕ ι') Sum.inl) + (SiegelSpace.symplecticAdjoint (symplecticComap (ι ⊕ ι') Sum.inr)) * (symplecticComap (ι ⊕ ι') Sum.inr) = 1 := by
  simp only [symplecticAdjoint_symplecticComap]
  ext ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) <;>
    simp [symplecticComap, Matrix.mul_apply, Matrix.one_apply, eq_comm]
theorem mul_symplecticComap_inl :
    a * ((symplecticComap (ι ⊕ ι') Sum.inl)).map ((↑) : ℤ → R) = ((symplecticComap (ι ⊕ ι') Sum.inl)).map ((↑) : ℤ → R) * pairBlocks (a, d) :=
  ext_iff_mulVec.2 fun z => by
    obtain ⟨x, y, rfl⟩ := exists_eq_pair z
    simp [← mulVec_mulVec]
theorem mul_symplecticComap_inr :
    d * ((symplecticComap (ι ⊕ ι') Sum.inr)).map ((↑) : ℤ → R) = ((symplecticComap (ι ⊕ ι') Sum.inr)).map ((↑) : ℤ → R) * pairBlocks (a, d) :=
  ext_iff_mulVec.2 fun z => by
    obtain ⟨x, y, rfl⟩ := exists_eq_pair z
    simp [← mulVec_mulVec]
end Blocks
variable [Fintype ι] [Fintype ι'] (τ : SiegelSpace ι) (τ₁ : SiegelSpace ι')
noncomputable def prod : SiegelSpace (ι ⊕ ι') where
  val := fromBlocks τ.val 0 0 τ₁.val
  isSymm := τ.isSymm.fromBlocks transpose_zero τ₁.isSymm
  posDef_im := by
    simpa [fromBlocks_map] using τ.posDef_im.fromBlocks_zero τ₁.posDef_im
theorem theta_pair (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) :
    (τ.prod τ₁).theta (pair x x₁) 0 = τ.theta x 0 * τ₁.theta x₁ 0 := by
  rw [theta, theta, theta, ← (Equiv.sumArrowEquivProdArrow ι ι' ℤ).symm.tsum_eq,
    tsum_mul_tsum_of_summable_norm (τ.summable_thetaTerm x 0).norm
      (τ₁.summable_thetaTerm x₁ 0).norm]
  refine tsum_congr fun n => ?_
  simp only [thetaTerm, ← Complex.exp_add]
  congr 1
  simp [prod, pair, dotProduct, mulVec, Equiv.sumSumSumComm, Equiv.sumArrowEquivProdArrow]
  ring
theorem thetaNull_prod (M : ℕ) (c : ThetaChar (ι ⊕ ι') M) : (τ.prod τ₁).thetaNull M c =
    τ.thetaNull M (c ∘ Sum.map .inl .inl) * τ₁.thetaNull M (c ∘ Sum.map .inr .inr) := by
  rw [thetaNull, ← pair_comp_inl_comp_inr c.toReal, theta_pair]
  rfl
variable [DecidableEq ι] [DecidableEq ι']
theorem periodMap_pair (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) :
    (τ.prod τ₁).periodMap (pair x x₁) = Sum.elim (τ.periodMap x) (τ₁.periodMap x₁) := by
  ext (i | i) <;> simp [periodMap_apply, prod, pair, mulVec, dotProduct]
theorem unitaryThetaVector_pair (M : ℕ) (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) (c : ThetaChar ι M)
    (c₁ : ThetaChar ι' M) : (τ.prod τ₁).unitaryThetaVector M (pair x x₁) (pair c c₁) =
      τ.unitaryThetaVector M x c * τ₁.unitaryThetaVector M x₁ c₁ := by
  have real : ThetaChar.toReal (pair c c₁) = pair c.toReal c₁.toReal :=
    comp_pair (fun a : ZMod M => (a.val / M : ℝ)) c c₁
  simp only [unitaryThetaVector, real, unitaryTheta_eq_symplecticPhase_mul_theta, pair_add_pair,
    symplecticPhase, bilinForm_neg_J_pair, Complex.ofReal_add, mul_add, Complex.exp_add,
    theta_pair, mul_mul_mul_comm]
theorem thetaBasis_pair (M : ℕ) (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) (c c₁) :
    (τ.prod τ₁).thetaBasis M (pair x x₁) (pair c c₁) =
      τ.thetaBasis M x c * τ₁.thetaBasis M x₁ c₁ := by
  simp only [thetaBasis, smul_pair, unitaryThetaVector_pair]
theorem complexStructure_prod :
    (τ.prod τ₁).complexStructure = pairBlocks (τ.complexStructure, τ₁.complexStructure) := by
  refine ext_iff_mulVec.2 fun z => (τ.prod τ₁).periodMap.injective ?_
  obtain ⟨x, x₁, rfl⟩ := exists_eq_pair z
  ext (i | i) <;> simp [periodMap_complexStructure_mulVec, periodMap_pair]
theorem polarizationForm_prod : (τ.prod τ₁).polarizationForm =
    pairBlocks (τ.polarizationForm, τ₁.polarizationForm) := by
  simp [polarizationForm, complexStructure_prod, J_sum_eq_pairBlocks, ← map_mul]
variable {τ τ₁} {σ : ℂ ≃+* ℂ} {τ' : SiegelSpace ι} {τ₁' : SiegelSpace ι'}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {u₁ : Matrix (ι' ⊕ ι') (ι' ⊕ ι') ProfiniteInt}
theorem isComplexTorusHom_fst :
    IsComplexTorusHom (τ.prod τ₁).complexStructure τ.complexStructure (symplecticComap (ι ⊕ ι') Sum.inl) := by
  rw [IsComplexTorusHom, complexStructure_prod, mul_symplecticComap_inl]
theorem isComplexTorusHom_snd :
    IsComplexTorusHom (τ.prod τ₁).complexStructure τ₁.complexStructure (symplecticComap (ι ⊕ ι') Sum.inr) := by
  rw [IsComplexTorusHom, complexStructure_prod, mul_symplecticComap_inr]
theorem IsMarking.prod (hu : IsMarking σ τ τ' u) (hu₁ : IsMarking σ τ₁ τ₁' u₁) :
    IsMarking σ (τ.prod τ₁) (τ'.prod τ₁') (pairBlocks (u, u₁)) := by
  simp only [IsMarking, complexStructure_prod, J_sum_eq_pairBlocks, ← map_neg]
  exact (hu.fromBlocks hu₁).submatrix _
end SiegelSpace
end

-- Lib.Theta.Torus.Endomorphism
section
open Matrix ProfiniteInt NumberField Module
noncomputable section
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s : ℕ}
variable (τ) in
def endomorphismRing : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) where
  carrier := {r | IsComplexTorusHom τ.complexStructure τ.complexStructure r}
  mul_mem' := .mul
  one_mem' := isComplexTorusHom_one _; add_mem' := .add
  zero_mem' := by simp [IsComplexTorusHom]
  neg_mem' hr := by simpa using hr.smul (-1)
variable (τ) in
structure IsProjection (q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) (n : ℕ) : Prop where
  hom : IsComplexTorusHom τ.complexStructure τ.complexStructure q
  pos : 0 < n
  adjoint : (SiegelSpace.symplecticAdjoint q) = q
  mul_self : q * q = n • q
theorem isProjection_one : τ.IsProjection 1 1 :=
  ⟨isComplexTorusHom_one _, one_pos, symplecticAdjoint_one, by simp⟩
variable {q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} {n n' : ℕ} (hq : τ.IsProjection q n)
include hq
theorem IsProjection.compl : τ.IsProjection (n • 1 - q) n :=
  ⟨((isComplexTorusHom_one _).smul n).sub hq.hom, hq.pos,
    by rw [map_sub, map_nsmul, symplecticAdjoint_one, hq.adjoint],
    by simp [mul_sub, sub_mul, hq.mul_self, smul_sub, -nsmul_eq_mul, -nsmul_one]⟩
theorem IsProjection.mulVec_compl_mulVec (x : ι ⊕ ι → ℝ) :
    q.map (↑) *ᵥ (n • 1 - q).map (↑) *ᵥ x = 0 := by
  simp [← map_mul_intCast, mul_sub, hq.mul_self, -nsmul_eq_mul, -nsmul_one]
theorem IsProjection.nsmul (pos : 0 < n') : τ.IsProjection (n' • q) (n' * n) :=
  ⟨hq.hom.smul n', mul_pos pos hq.pos, by rw [map_nsmul, hq.adjoint],
    by rw [smul_mul_smul_comm, hq.mul_self, smul_smul, smul_smul, mul_right_comm]⟩
theorem IsProjection.posSemidef : (τ.polarizationForm * q.map ((↑) : ℤ → ℝ)).PosSemidef := by
  have pullback : (q.map ((↑) : ℤ → ℝ))ᵀ * τ.polarizationForm * q.map (↑) =
      (n : ℝ) • (τ.polarizationForm * q.map (↑)) := by
    rw [hq.hom.transpose_mul_polarizationForm, hq.adjoint, mul_assoc, ← map_mul_intCast,
      hq.mul_self, map_intCast_nsmul_eq_smul, mul_smul_comm]
  simpa [pullback, hq.pos.ne'] using
    (τ.posDef_polarizationForm.posSemidef.conjTranspose_mul_mul_same (q.map (↑))).smul
      (a := (n : ℝ)⁻¹) (by positivity)
theorem IsProjection.trace_pos (ne : q ≠ 0) : 0 < q.trace := by
  have pos : (0 : ℝ) < (q * (SiegelSpace.symplecticAdjoint q)).trace := by
    simpa [trace, Matrix.mul_apply] using τ.posDef_polarizationForm.trace_mul_adjoint_pos
      hq.hom.transpose_mul_polarizationForm (by simpa [← ext_iff] using ne)
  simpa [hq.adjoint, hq.mul_self, hq.pos, -nsmul_eq_mul] using pos
theorem IsProjection.trace_nonneg : 0 ≤ q.trace :=
  (eq_or_ne q 0).elim (by simp [·]) fun ne ↦ (hq.trace_pos ne).le
theorem IsProjection.natAbs_le_of_abs_complexStructure_le (card_le : Fintype.card ι ≤ σ.dim s)
    (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s) (n_le : n ≤ σ s) (i j) :
    (q i j).natAbs ≤ σ (s + 5) := by
  let Q := τ.polarizationForm
  let M := Q * q.map (↑)
  have semidef : M.PosSemidef := hq.posSemidef
  have M_le : ∀ a b, |M a b| ≤ σ (s + 1) := semidef.abs_apply_le fun a ↦ by
    have compl : M a a ≤ n * Q a a := by
      simpa [Matrix.map_sub, map_intCast_nsmul_eq_smul, mul_sub, -nsmul_eq_mul, -nsmul_one] using
        hq.compl.posSemidef.diag_nonneg (i := a)
    have form_le : Q a a ≤ σ s := le_of_abs_le (abs_polarizationForm_apply_le entry_le a a).1
    grw [compl, form_le]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have inv_le (a b) : |Q⁻¹ a b| ≤ σ s := (abs_polarizationForm_apply_le entry_le a b).2
  have := τ.posDef_polarizationForm.isUnit.invertible
  have eq : (q i j : ℝ) = (Q⁻¹ * M) i j := by simp [M, Q]
  rw [Int.natAbs_le_iff_abs_cast_le, eq, Matrix.mul_apply]
  (focus open Size in ((try unfold smallPolysOver at *); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
omit hq
section Subtorus
variable {K : Submodule ℚ (ι ⊕ ι → ℚ)}
  (stable : ∀ x ∈ K.realSpan, τ.complexStructure *ᵥ x ∈ K.realSpan)
include stable
theorem nondegenerateOn_J : (J ι ℚ).NondegenerateOn K := by
  have form : τ.polarizationForm = (-τ.complexStructure)ᵀ * (J ι ℚ).map (↑) := by
    rw [← Rat.coe_castHom, map_J]
    simp [transpose_complexStructure_mul_J, polarizationForm]
  exact (τ.posDef_polarizationForm.sharesOrthogonalComplement form
    (by simpa [neg_mulVec] using stable)).nondegenerateOn
theorem isProjection_of_map_eq_smul_orthogonalProj (pos : 0 < n)
    (eq : q.map (↑) = (n : ℚ) • (J ι ℚ).orthogonalProj K) : τ.IsProjection q n := by
  set π := (J ι ℚ).orthogonalProj K
  have linear : Commute τ.complexStructure (π.map (↑)) :=
    map_orthogonalProj _ K ℝ ▸ commute_orthogonalProj_of_skew
      (by simpa using τ.transpose_complexStructure_mul_J) stable
  have adjoint : (SiegelSpace.symplecticAdjoint π) = π := symplecticAdjoint_eq_of_transpose_mul
    (transpose_orthogonalProj_mul (.inr (J_transpose ..)))
  have idempotent : π * π = π := isIdempotentElem_orthogonalProj ..
  have cast_inj := map_injective (m := ι ⊕ ι) (n := ι ⊕ ι) (Int.cast_injective (α := ℚ))
  refine ⟨?_, pos, cast_inj ?_, cast_inj ?_⟩
  · simpa only [IsComplexTorusHom, map_intCast_eq_smul_map eq] using (linear.smul_right _).eq
  · simp only [map_intCast_symplecticAdjoint, eq, map_smul, adjoint]
  · simp only [map_mul_intCast, map_intCast_nsmul_eq_smul, eq, smul_mul_smul, idempotent, smul_smul]
theorem exists_isComplexTorusHom_ker_eq :
    ∃ φ, IsComplexTorusHom τ.complexStructure τ.complexStructure φ ∧
    LinearMap.ker (φ.map ((↑) : ℤ → ℚ)).mulVecLin = K := by
  let π := (J ι ℚ).orthogonalProj K
  have hq : τ.IsProjection π.num π.den :=
    isProjection_of_map_eq_smul_orthogonalProj stable π.den_ne_zero.pos (map_num_eq_smul π)
  refine ⟨_, hq.compl.hom, Submodule.ext fun x ↦ ?_⟩
  calc _ ↔ π *ᵥ x = x := by
        simp [Matrix.map_sub, map_num_eq_smul, map_intCast_nsmul_eq_smul, sub_eq_zero, den_ne_zero,
          eq_comm, -nsmul_eq_mul, -nsmul_one]
    _ ↔ x ∈ K := (nondegenerateOn_J stable).orthogonalProj_eq_self_iff
end Subtorus
theorem mul_mul_mem_spanOver_endomorphismRing (z) (hz : z ∈ τ.endomorphismRing) :
    τ.complexStructure * z.map (↑) * τ.complexStructure ∈ spanOver ℤ ℝ τ.endomorphismRing := by
  rw [hz, mul_assoc, complexStructure_mul_self, mul_neg_one]
  exact neg_mem (Submodule.subset_span ⟨z, hz, rfl⟩)
theorem eq_zero_of_forall_trace_mul_eq_zero {C : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)}
    (adjoint_mem : ∀ z ∈ C, (SiegelSpace.symplecticAdjoint z) ∈ C)
    (stable : ∀ z ∈ C, τ.complexStructure * z.map (↑) * τ.complexStructure ∈ spanOver ℤ ℝ C)
    (z) (hz : z ∈ C) (perp : ∀ w ∈ C, (z * w).trace = 0) : z = 0 := by_contra fun ne ↦ by
  let Z : Matrix _ _ ℝ := z.map (↑)
  let b := -(τ.complexStructure * (SiegelSpace.symplecticAdjoint Z) * τ.complexStructure)
  have mem : b ∈ spanOver ℤ ℝ C :=
    neg_mem (by simpa only [map_intCast_symplecticAdjoint] using stable _ (adjoint_mem z hz))
  have zero : (Z * b).trace = 0 := by
    simpa using trace_mul_eq_of_mem_span (x := 0) (c := 0) (by simpa using perp) mem
  have pos : 0 < (Z * b).trace := τ.posDef_polarizationForm.trace_mul_adjoint_pos
    (τ.transpose_mul_polarizationForm τ Z) (by simpa [Z, ← ext_iff] using ne)
  exact pos.ne' zero
end SiegelSpace
end
end

-- Lib.LFunction.Hecke.Theta
section
open Complex Matrix MeasureTheory Module NumberField.Divisor Submodule
open scoped Classical
section
namespace NumberField.ArakelovClassGroup
end NumberField.ArakelovClassGroup
open NumberField NumberField.ArakelovClassGroup
variable {K : Type*} [Field K] [NumberField K] (E : ArakelovDivisor K)
  (D : ArakelovClassGroup K)
noncomputable def NumberField.ArakelovClassGroup.effectivity : ℝ := if 0 ≤ E.1 then minkowskiGaussian E.2 1 else 0
theorem NumberField.ArakelovClassGroup.measurable_effectivity : Measurable (effectivity (K := K)) := by
  refine measurable_from_prod_countable_right fun _ => ?_
  simp only [effectivity, minkowskiGaussian, norm_sq_minkowskiEmbedding]
  split_ifs <;> fun_prop
noncomputable def NumberField.ArakelovClassGroup.theta : ArakelovClassGroup K → ℝ :=
  (ArakelovDivisor.principal K).periodize effectivity
theorem NumberField.ArakelovClassGroup.theta_nonneg : 0 ≤ theta D :=
  D.inductionOn fun _ => tsum_nonneg fun _ => ite_nonneg (Real.exp_nonneg _) le_rfl
noncomputable def NumberField.ArakelovClassGroup.dualTheta : ℝ := Real.exp (-D.logCovolume) * theta (canonical K - D)
theorem NumberField.ArakelovClassGroup.dualTheta_nonneg : 0 ≤ dualTheta D := mul_nonneg (Real.exp_nonneg _) (theta_nonneg _)
theorem NumberField.ArakelovClassGroup.effectivity_principal_add (x : Additive Kˣ) : effectivity (.principal K x + E) =
    if ↑x.toMul ∈ sections E.1 then minkowskiGaussian E.2 x.toMul else 0 := by
  refine if_congr coe_mem_sections.symm ?_ rfl
  simp [minkowskiGaussian, norm_sq_minkowskiEmbedding, ArakelovDivisor.principal, Real.exp_add,
    Real.exp_log (InfinitePlace.pos_iff.2 x.toMul.ne_zero), mul_comm]
omit [NumberField K] in
theorem HasSum.units {f : K → ℝ} {T : ℝ} (hf : HasSum f T) :
    HasSum (fun x : Additive Kˣ => f x.toMul) (T - f 0) :=
  unitsEquivNeZero.hasSum_iff.2 ((hasSum_singleton 0 f).hasSum_iff_compl.1 hf)
theorem NumberField.ArakelovClassGroup.hasSum_effectivity {T : ℝ}
    (lattice : HasSum (fun x => if x ∈ sections E.1 then minkowskiGaussian E.2 x else 0) T) :
    HasSum (fun x => effectivity (.principal K x + E)) (T - 1) := by
  simpa [effectivity_principal_add] using lattice.units
open FractionalIdeal nonZeroDivisors
theorem NumberField.ArakelovClassGroup.exists_basis_discr_eq_absNorm_sq_mul_discr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Basis (K →+* ℂ) ℚ K,
      (I.val : Submodule (𝓞 K) K).restrictScalars ℤ = span ℤ (Set.range b) ∧
      Algebra.discr ℚ b = I.val.absNorm ^ 2 * discr K := by
  let e := (integralBasis K).indexEquiv (basisOfFractionalIdeal K I)
  let b := (basisOfFractionalIdeal K I).reindex e.symm
  refine ⟨b.reindex (equivReindex K).symm,
    Submodule.ext fun _ => by simpa [b] using (mem_span_basisOfFractionalIdeal K).symm, ?_⟩
  calc _ = (integralBasis K).det b ^ 2 * discr K := by
        rw [Basis.coe_reindex, Algebra.discr_reindex, coe_discr, Basis.det_apply,
          ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
    _ = _ := by rw [← sq_abs, det_basisOfFractionalIdeal_eq_absNorm]
theorem NumberField.ArakelovClassGroup.exists_basis : ∃ b : Basis (K →+* ℂ) ℚ K,
    (∀ x, x ∈ sections E.1 ↔ x ∈ span ℤ (Set.range b)) ∧
    (∀ x, x ∈ sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - E.1) ↔
      x ∈ span ℤ (Set.range b.traceDual)) ∧
    √(Matrix.gram ℝ (minkowskiEmbedding E.2 ∘ b)).det = Real.exp (logCovolume (K := K) E) := by
  set I := sections E.1
  have hI : I ≠ 0 := sections_ne_zero
  obtain ⟨b, span_eq, discr_eq⟩ := exists_basis_discr_eq_absNorm_sq_mul_discr (.mk0 I hI)
  have dual_eq : sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - E.1) = I.dual ℤ ℚ := by
    simp [← ofIdeal_inj, dual_eq_mul_inv ℤ ℚ I, coeIdeal_differentIdeal ℤ ℚ K, ofIdeal_mul,
      ofIdeal_inv, I, add_comm]
  have norm_eq : I.absNorm = Real.exp (-E.1.degree) := by
    rw [← map_neg, ← ofIdeal_sections, degree_ofIdeal,
      Real.exp_log (mod_cast (absNorm_nonneg _).lt_of_ne' (by simp))]
  refine ⟨b, fun x => by rw [← span_eq]; rfl, fun x => ?_, ?_⟩
  · rw [dual_eq, ← traceDual_span_of_basis ℤ _ b span_eq, Units.val_mk0,
      ← coeToSubmodule_dual ℤ ℚ hI]
    rfl
  ·
    rw [sqrt_det_gram, discr_eq]
    simp [norm_eq, logCovolume, degree_mk, sub_eq_add_neg, Real.exp_add, Real.exp_log,
      discr_ne_zero, abs_mul, Real.sqrt_sq, Real.exp_nonneg]
    ring
theorem NumberField.ArakelovClassGroup.poisson_summation_gaussian_coset_le (z : K) : ∃ T : ℝ,
    HasSum (fun x => if x - z ∈ sections E.1 then minkowskiGaussian E.2 x else 0) T ∧
    |T - Real.exp (-logCovolume (K := K) E)| ≤ dualTheta (K := K) E := by
  obtain ⟨b, mem_iff, mem_dual_iff, det_eq⟩ := exists_basis E
  obtain ⟨S, R, hS, hR, poisson⟩ := (posDef_gram E.2 b).exists_hasSum_gaussian (b.repr z ·)
  rw [inv_eq_right_inv (gram_mul_gram_traceDual E.2 b)] at hR
  have theta_eq : theta (K := K) (canonical K - E) = R - 1 :=
    HasSum.tsum_eq <| hasSum_effectivity (_ - E) <| by
      simpa [mem_dual_iff] using
        hasSum_minkowskiGaussian_coset (-E.2) b.traceDual 0 (by simpa using hR)
  simp only [mem_iff]
  exact ⟨S, hasSum_minkowskiGaussian_coset E.2 b z hS,
    by rwa [dualTheta, theta_eq, Real.exp_neg, ← det_eq]⟩
theorem NumberField.ArakelovClassGroup.theta_add_one : theta D + 1 = dualTheta D + Real.exp (-D.logCovolume) := by
  have le (D : ArakelovClassGroup K) : theta D + 1 ≤ dualTheta D + Real.exp (-D.logCovolume) := by
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective D
    obtain ⟨T, lattice, close⟩ := poisson_summation_gaussian_coset_le E 0
    have sum_eq : theta (K := K) E = T - 1 :=
      (hasSum_effectivity E (by simpa using lattice)).tsum_eq
    linarith [le_of_abs_le close]
  refine (le D).antisymm ?_
  simpa [dualTheta, Real.exp_neg, ← mul_add_one, inv_mul_le_iff₀, Real.exp_pos]
    using le (canonical K - D)
theorem NumberField.ArakelovClassGroup.integral_effectivity_mul_exp {c : Divisor K → ℂ} {s L : ℂ} (hs : 0 < s.re)
    (series : HasSum (fun a : Set.Ici (0 : Divisor K) => c a * exp (-(s * a.1.degree))) L) :
    let g (D : ArakelovDivisor K) := c D.1 * effectivity D * exp (s * logCovolume (K := K) D)
    Integrable g (ArakelovDivisor.haar K) ∧
      ∫ D, g D ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * L := by
  intro g
  let b := fun a => if 0 ≤ a then c a * exp (-(s * a.degree)) else 0
  replace series : HasSum b L := (hasSum_subtype_iff_indicator (s := Set.Ici 0)).1 series
  let W (u : InfinitePlace K → ℝ) :=
    minkowskiGaussian u 1 * exp (s * (Real.log √|(discr K : ℝ)| - (∑ w, w.mult * u w : ℝ)))
  have product : g = fun D => b D.1 * W D.2 := funext fun ⟨a, u⟩ => by
    simp [g, b, W, effectivity, logCovolume, degree_mk, apply_ite ofReal, sub_eq_add_neg, mul_add,
      exp_add]
    ring_nf
  have counting : Integrable b .count := integrable_count_iff.2 series.summable.norm
  have mellin : ∫ u, W u = _ := integral_minkowskiGaussian_mul_exp K hs
  have gamma : Integrable W :=
    .of_integral_ne_zero (by simp [mellin, dedekindGammaFactor_ne_zero_of_re_pos K hs])
  rw [product, integral_prod_mul b W, integral_countable counting, integral_smul_nnreal_measure,
    mellin]
  exact ⟨counting.mul_prod gamma.smul_measure_nnreal,
    by simp [series.tsum_eq, NNReal.smul_def, mul_comm L]⟩
variable (K)
theorem NumberField.ArakelovClassGroup.exists_haar : ∃ ν : Measure (ArakelovClassGroup K),
    ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
    ∀ g : ArakelovDivisor K → ℂ, Measurable g → Integrable g (ArakelovDivisor.haar K) →
      Integrable ((ArakelovDivisor.principal K).periodize g) ν ∧
        ∫ D, (ArakelovDivisor.principal K).periodize g D ∂ν = ∫ E, g E ∂ArakelovDivisor.haar K := by
  have : Countable (Additive Kˣ) := Units.val_injective.countable
  let p := ArakelovDivisor.principal K
  have summable (E) : Summable fun x => effectivity (p x + E) := by
    obtain ⟨_, lattice, -⟩ := poisson_summation_gaussian_coset_le E 0
    exact (hasSum_effectivity E (by simpa using lattice)).summable
  have positive (E) : ∃ x, effectivity (p x + E) ≠ 0 := by
    obtain ⟨x, effective : 0 ≤ (p x).1 + E.1, -⟩ := exists_principal_add_nonneg E.1
    exact ⟨x, by simp [effectivity, effective, minkowskiGaussian]⟩
  exact p.exists_invariant_measure_integral_periodize _ measurable_effectivity summable positive
noncomputable def NumberField.ArakelovClassGroup.haar : Measure (ArakelovClassGroup K) := (exists_haar K).choose
instance : (haar K).IsAddLeftInvariant := (exists_haar K).choose_spec.1
instance : (haar K).IsNegInvariant := (exists_haar K).choose_spec.2.1
variable {K} in
theorem NumberField.ArakelovClassGroup.integral_periodize {g : ArakelovDivisor K → ℂ} (hg : Measurable g)
    (integrable : Integrable g (ArakelovDivisor.haar K)) :
    Integrable ((ArakelovDivisor.principal K).periodize g) (haar K) ∧
      ∫ D, (ArakelovDivisor.principal K).periodize g D ∂haar K = ∫ E, g E ∂ArakelovDivisor.haar K :=
  (exists_haar K).choose_spec.2.2 g hg integrable
theorem NumberField.ArakelovClassGroup.hecke_integral_formula {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => theta D * exp (s * D.logCovolume)) (haar K) ∧
      ∫ D, theta D * exp (s * D.logCovolume) ∂haar K =
        dedekindGammaFactor K s * dedekindZeta K s := by
  let p := ArakelovDivisor.principal K
  let g (E : ArakelovDivisor K) := effectivity E * exp (s * logCovolume (K := K) E)
  have periodic : p.periodize g = fun D => theta D * exp (s * D.logCovolume) := by
    refine (p.periodize_mul (effectivity ·) (exp <| s * logCovolume ·)).trans ?_
    refine funext <| Quotient.ind fun E => ?_
    simpa using! (ofReal_tsum _).symm
  obtain ⟨integrable, eq⟩ : Integrable g (ArakelovDivisor.haar K) ∧
      ∫ E, g E ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * dedekindZeta K s := by
    simpa using integral_effectivity_mul_exp (c := 1) (one_pos.trans hs)
      (by simpa using hasSum_exp_neg_mul_degree_dedekindZeta K hs)
  rw [← periodic, ← eq]
  have hm := measurable_effectivity (K := K)
  have hc := measurable_logCovolume (K := K)
  exact integral_periodize (by unfold g; fun_prop) integrable
variable {K} in
theorem NumberField.ArakelovClassGroup.integrable_dualTheta_mul_exp (N : ArakelovClassGroup K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => dualTheta (N + D) * exp ((1 - s) * D.logCovolume)) (haar K) := by
  let G (D : ArakelovClassGroup K) := theta D * exp (s * D.logCovolume)
  have reflect (D) : dualTheta (N + D) * exp ((1 - s) * D.logCovolume) =
      exp ((1 - s) * degree N) * G (canonical K - (N + D)) := by
    simp only [G, logCovolume_canonical_sub]
    simp [dualTheta, logCovolume, sub_mul, mul_sub, mul_add, exp_sub, exp_add, field]
  simp only [reflect, ← sub_sub]
  exact ((hecke_integral_formula K hs).1.comp_sub_left (canonical K - N)).const_mul _
noncomputable def NumberField.ArakelovClassGroup.volumeDegreeZero : NNReal := ((haar K).map logCovolume (.Icc 0 1)).toNNReal
theorem NumberField.ArakelovClassGroup.map_logCovolume_haar : (haar K).map logCovolume = volumeDegreeZero K • volume := by
  rw [volumeDegreeZero]
  set μ := (haar K).map logCovolume
  have : μ.IsAddLeftInvariant := ⟨fun t => by
    obtain ⟨E, -, eq⟩ := exists_degree_mk_eq (K := K) 0 (-t)
    have shift (D) : logCovolume (K := K) (E + D) = t + logCovolume D := by
      simp [logCovolume, eq]
      ring
    exact ((measurable_logCovolume.measurePreserving _).of_semiconj
      (measurePreserving_add_left (haar K) _) shift (by fun_prop)).map_eq⟩
  have finite : μ (.Ioo (-2) (-1)) < ⊤ := by
    rw [Measure.map_apply measurable_logCovolume measurableSet_Ioo]
    refine lt_of_le_of_lt (measure_mono ?_) <|
      (hecke_integral_formula K (s := 2) (by simp)).1.measure_norm_ge_lt_top (Real.exp_pos (2 * -2))
    rintro D ⟨lower, upper⟩
    have large : 1 ≤ theta D := by
      linarith [theta_add_one D, dualTheta_nonneg D, Real.add_one_le_exp (-D.logCovolume)]
    calc _ ≤ theta D * Real.exp (2 * D.logCovolume) := by grw [← large, ← lower, one_mul]
      _ = _ := by simp [norm_exp, abs_of_nonneg, theta_nonneg]
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun _ => measure_lt_top_of_isCompact_of_isAddLeftInvariant _ isOpen_Ioo (by simp) finite.ne⟩
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  simp
end
end
