import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S07RationalRelation
import Conjectures.PaperProblems.SerreTorsionUniform.S40Weight
import Conjectures.PaperProblems.SerreTorsionUniform.S11Duality

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Abel/HeckeRelation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Modular Real Finset
open ProfiniteInt (cyclotomic isUnit_cyclotomic)
open ZMod (stdAddChar dft)
open scoped MatrixGroups

namespace Serre

variable {p : ℕ} [Fact p.Prime]

theorem sum_stdAddChar_dotProduct (v : Fin 2 → ZMod p) :
    ∑ y, stdAddChar (y ⬝ᵥ v) = if v = 0 then (p ^ 2 : ℂ) else 0 := by
  calc _ = (∑ s, stdAddChar (s * v 0)) * ∑ t, stdAddChar (t * v 1) := by
        simp [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type, sum_mul_sum, dotProduct,
          AddChar.map_add_eq_mul]
    _ = _ := by simp [↓sum_stdAddChar, funext_iff, ← ite_and, and_comm, sq]

variable (ψ X : MatMod p) (φ : MatMod p → ℂ)

noncomputable def rowTransform : (MatMod p → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := (p ^ 2 : ℂ)⁻¹ * ∑ y, stdAddChar (-(y ᵥ* X) 1) * φ (of ![y, X.adjugate.row 1])
  map_add' := by simp [mul_add, sum_add_distrib]
  map_smul' := by simp [mul_sum, mul_left_comm]

theorem rowTransform_apply : rowTransform X φ =
    (p ^ 2 : ℂ)⁻¹ * ∑ y, stdAddChar (-(y ᵥ* X) 1) * φ (of ![y, X.adjugate.row 1]) := rfl

theorem rowTransform_inv_mul (g : SL(2, ZMod p)) :
    rowTransform (g⁻¹.1 * X) φ = rowTransform X fun Y => φ (Y * g.1) := by

  rw [rowTransform_apply, rowTransform_apply,
    ← (vecMul_injective_of_isUnit g.toGL.isUnit).bijective_of_finite.sum_comp]
  simp [row_mul_eq_vecMul_row, adjugate_mul_distrib, adjugate_adjugate, ← mul_assoc, mul_adjugate]

theorem rowTransform_T_mul :
    rowTransform X (fun Y => φ (!![1, 1; 0, 1] * Y)) = stdAddChar X.det * rowTransform X φ := by

  have det_eq : (X.adjugate.row 1 ᵥ* X) 1 = X.det := by simpa using! congrArg (fun M => M 1 1) (adjugate_mul X)
  rw [rowTransform_apply, rowTransform_apply, mul_left_comm, mul_sum _ _ (stdAddChar _)]
  refine congrArg _ (Fintype.sum_equiv (.addRight (X.adjugate.row 1)) _ _ fun y => ?_)
  simp [add_vecMul, det_eq, ← mul_assoc, ← AddChar.map_add_eq_mul]

theorem sum_rowTransform_mul (k a d : ZMod p) :
    ∑ u, rowTransform !![a, u; 0, d] φ * stdAddChar (k * u) =
      (p : ℂ)⁻¹ * ∑ b, φ !![k, b; 0, a] * stdAddChar (b * -d) := by

  let h (k) := (p : ℂ)⁻¹ * ∑ b, φ !![k, b; 0, a] * stdAddChar (b * -d)
  have transform (u) : rowTransform !![a, u; 0, d] φ = (p : ℂ)⁻¹ * dft h u := by
    simp [rowTransform_apply, adjugate_fin_two, ← (finTwoArrowEquiv _).symm.sum_comp,
      Fintype.sum_prod_type, ZMod.dft_apply, h, mul_sum, AddChar.map_add_eq_mul]
    congr! 2
    ring
  calc _ = dft.symm (dft h) k := by
        simp only [transform, ZMod.invDFT_apply, smul_eq_mul, mul_sum]
        congr! 1
        ring_nf
    _ = h k := by rw [dft.symm_apply_apply]

theorem exists_rowTransform_eq_indicator (hψ : ψ ≠ 0) : ∃ K : MatMod p → ℂ, (∀ Y, K (-Y) = K Y) ∧
    (∀ X, (Set.indicator (ZMod p ∙ ψ) 1 X : ℚ) = rowTransform X K) ∧
      ∀ X, (Set.indicator (detPairing ψ).ker 1 X : ℚ) =
        rowTransform X ((p : ℂ) • fun Y => K (reduce p ModularGroup.S * Y)) := by
  classical

  let D (Z Y : MatMod p) : ℂ :=
    if Y.row 1 = Z.adjugate.row 1 then stdAddChar ((Y.row 0 ᵥ* Z) 1) else 0
  have point (X Z) : rowTransform X (D Z) = if X = Z then 1 else 0 := by

    have eq_iff : X = Z ↔ X.adjugate.row 1 = Z.adjugate.row 1 ∧ Z.col 1 - X.col 1 = 0 := by
      simp [← Matrix.ext_iff, funext_iff, adjugate_fin_two]
      grind
    have term (y) : stdAddChar (-(y ᵥ* X) 1) * D Z (of ![y, X.adjugate.row 1]) =
        if X.adjugate.row 1 = Z.adjugate.row 1 then stdAddChar (y ⬝ᵥ (Z.col 1 - X.col 1))
        else 0 := by
      simp [D, ← AddChar.map_add_eq_mul, vecMul, dotProduct]
      ring_nf
    calc rowTransform X (D Z) = (p ^ 2 : ℂ)⁻¹ * if X.adjugate.row 1 = Z.adjugate.row 1 then
            ∑ y, stdAddChar (y ⬝ᵥ (Z.col 1 - X.col 1)) else 0 := by
          simp only [rowTransform_apply, term, sum_ite_irrel, sum_const_zero]
      _ = _ := by simp [↓sum_stdAddChar_dotProduct, eq_iff, ite_and, NeZero.ne]

  have wave (X Z) : rowTransform X (fun Y => D Z (reduce p ModularGroup.S * Y)) =
      (p ^ 2 : ℂ)⁻¹ * stdAddChar (-detPairing Z X) := by
    have rows (y z) : reduce p ModularGroup.S * of ![y, z] = of ![-z, y] := by
      simp [← Matrix.ext_iff, Matrix.mul_apply]
    have phase : -detPairing Z X = -(Z.adjugate.row 1 ᵥ* X) 1 + -(X.adjugate.row 1 ᵥ* Z) 1 := by
      simp [detPairing_fin_two, adjugate_fin_two, vecMul, dotProduct]
      ring
    calc _ = (p ^ 2 : ℂ)⁻¹ * (stdAddChar (-(Z.adjugate.row 1 ᵥ* X) 1) *
            stdAddChar (-(X.adjugate.row 1 ᵥ* Z) 1)) := by
          simp [rowTransform_apply, rows, D, neg_vecMul, -ModularGroup.coe_S]
      _ = _ := by rw [phase, AddChar.map_add_eq_mul]

  refine ⟨∑ t : ZMod p, D (t • ψ), fun Y => ?even, fun X => ?line, fun X => ?hyperplane⟩
  case even =>
    have neg (t : ZMod p) : D (t • ψ) (-Y) = D (-t • ψ) Y := by
      simp [D, adjugate_fin_two, funext_iff, neg_eq_iff_eq_neg, vecMul, dotProduct]
    simpa using Fintype.sum_equiv (.neg (ZMod p)) _ _ neg
  case line =>
    obtain ⟨t, rfl⟩ | none := em (∃ t : ZMod p, t • ψ = X)
    ·
      simp [point, (smul_left_injective _ hψ).eq_iff, Submodule.smul_mem]
    · simp [point, Submodule.mem_span_singleton, eq_comm (a := X), not_exists.1 none]
  case hyperplane =>
    symm
    calc _ = p * ∑ t : ZMod p, rowTransform X fun Y => D (t • ψ) (reduce p ModularGroup.S * Y) := by
          simp [← sum_fn, -ModularGroup.coe_S]
      _ = p * ((p ^ 2 : ℂ)⁻¹ * ∑ t, stdAddChar (t * -detPairing ψ X)) := by
          simp only [wave, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum, mul_neg]
      _ = if detPairing ψ X = 0 then 1 else 0 := by simp [↓sum_stdAddChar, sq, NeZero.ne]
      _ = _ := by simp [Set.indicator_apply, apply_ite Rat.cast]

variable {f : MatMod p → QSeriesFunction p} {i : ℤ}

theorem rowTransform_coeff_eq_zero (hf : f ∈ forms p (MatMod p) 0) (ne : i + X.det ≠ 0) :
    rowTransform X (fun Y => (f Y).series.coeff i) = 0 := by

  let φ (Y) := (f Y).series.coeff i
  have law : φ = stdAddChar (1 * i : ZMod p) • fun Y => φ (!![1, 1; 0, 1] * Y) :=
    funext (coeff_series_eq_stdAddChar_mul hf 1 · i)
  refine eq_zero_of_eq_stdAddChar_mul ne ?_
  simpa [rowTransform_T_mul, AddChar.map_add_eq_mul, mul_assoc, -cons_mul] using
    congr(rowTransform X $law)

theorem exists_ratCast_eq_rowTransform (hf : f ∈ arithmeticForms p 0) :
    ∃ r : ℚ, r = rowTransform X fun Y => (f Y).series.coeff i := by

  refine Complex.mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ => ?_
  let term (y) := stdAddChar (-(y ᵥ* X) 1) * (f (of ![y, X.adjugate.row 1])).series.coeff i
  have map_term (y) : σ (term y) = term ((cyclotomic σ).reduce p • y) := by
    simp [term, (hf.isConjugate σ _).map_coeff, map_stdAddChar, smul_vecMul]
  change σ ((p ^ 2 : ℂ)⁻¹ * ∑ y, term y) = (p ^ 2 : ℂ)⁻¹ * ∑ y, term y
  simp [map_term, ((isUnit_cyclotomic σ).map _).smul_bijective.sum_comp]

variable (p) in

def poleCoeffs : AddSubgroup (ℕ → MatMod p → ℚ) where
  carrier := {c | ∃ f ∈ arithmeticForms p 0, ∀ (m : ℕ) (X : MatMod p), X.det = m →
    rowTransform X (fun Y => (f Y).series.coeff (-m)) = c m X}
  zero_mem' := ⟨0, zero_mem _, by simp [← Pi.zero_def]⟩; add_mem' := fun ⟨f, hf, eq_f⟩ ⟨g, hg, eq_g⟩ => ⟨f + g, add_mem hf hg, fun m X det_eq => by
    simp [← eq_f m X det_eq, ← eq_g m X det_eq, ← Pi.add_def]⟩
  neg_mem' := fun ⟨f, hf, eq_f⟩ => ⟨-f, neg_mem hf, fun m X det_eq => by
    simp [← eq_f m X det_eq, ← Pi.neg_def]⟩

theorem exists_mem_poleCoeffs_eq_rowTransform (hf : f ∈ arithmeticForms p 0) {k : ℤ}
    (hk : k = 0 ∨ ¬(p : ℤ) ∣ k) : ∃ r ∈ poleCoeffs p, (∃ B, ∀ m ∉ Iic B, r m = 0) ∧
      ∀ m X, r m X = rowTransform X fun Y => (f Y).series.coeff (k - m) := by
  choose r hr using fun (m : ℕ) X => exists_ratCast_eq_rowTransform (i := k - m) X hf
  refine ⟨r, ?mem, ?finite, hr⟩
  case mem =>
    obtain rfl | not_dvd := hk
    ·
      exact ⟨f, hf, fun m X _ => by simp [hr]⟩

    refine ⟨0, zero_mem _, fun m X det_eq => ?_⟩
    have shifted : (k - m : ℤ) + X.det ≠ 0 := by
      simpa [det_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using not_dvd
    simp [hr, rowTransform_coeff_eq_zero X hf.mem_forms shifted, ← Pi.zero_def]
  case finite =>

    obtain ⟨A, pole_le⟩ := LaurentSeries.exists_neg_le_orderTop_of_finite fun Y => (f Y).series
    refine ⟨A + k.toNat, fun m hm => funext fun X => ?_⟩
    have coeff_eq (Y) : (f Y).series.coeff (k - m) = 0 :=
      LaurentSeries.le_orderTop_iff.1 (pole_le Y) (k - m) (by grind)
    simpa [coeff_eq, ← Pi.zero_def] using hr m X

variable {l₀ : Module.Dual ℚ (ℕ → MatMod p → ℚ)} (hl₀ : ∀ c ∈ poleCoeffs p, l₀ c = 0)

include hl₀ in
open Function.Periodic in

theorem exists_hasSum_of_map_poleCoeffs_eq_zero : ∃ u ∈ forms p (MatMod p) 2,
    ∀ {K} {r : MatMod p → ℚ}, (∀ Y, K (-Y) = K Y) → (∀ X, r X = rowTransform X K) → ∀ τ : ℍ,
      HasSum (fun m : ℕ => qParam p τ ^ m * l₀ (Pi.single m r)) (∑ Y, K Y * u Y τ) := by

  let l (m : ℕ) := ∑ X, (l₀ (Pi.single m (Pi.single X 1)) : ℂ) • rowTransform X
  have l_eq (m : ℕ) {φ} {r : MatMod p → ℚ} (hr : ∀ X, r X = rowTransform X φ) :
      l m φ = l₀ (Pi.single m r) := by
    rw [pi_eq_sum_univ' r, ← LinearMap.coe_single ℚ]
    simp [l, ← hr, mul_comm]

  have kills (f) (hf : f ∈ arithmeticForms p 0) (k) (hk : k = 0 ∨ ¬(p : ℤ) ∣ k) :
      HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (k - m)) 0 := by

    obtain ⟨r, mem, ⟨B, zero⟩, hr⟩ := exists_mem_poleCoeffs_eq_rowTransform hf hk
    have total : ∑ m ∈ Iic B, Pi.single m (r m) = r := funext fun m => by
      simpa [eq_comm] using zero m
    have sum_eq : ∑ m ∈ Iic B, (l₀ (Pi.single m (r m)) : ℂ) = 0 := by
      rw [← Rat.cast_sum, ← map_sum, total, hl₀ r mem, Rat.cast_zero]
    simp only [l_eq _ (hr _), ← sum_eq]
    exact hasSum_sum_of_ne_finset_zero fun m hm => by simp [zero m hm]
  obtain ⟨u, hu, expansion⟩ := exists_hasSum_dual kills
  exact ⟨u, hu, fun {K r} even hr τ => by simpa only [l_eq _ hr] using expansion K even τ⟩

include hl₀ in
open Function.Periodic ModularGroup in

theorem hasSum_hyperplane_add_line (hψ : ψ ≠ 0) {T : ℝ} (pos : 0 < T) : HasSum (Sum.elim
      (fun m => decay T m * l₀ (Pi.single m (Set.indicator (detPairing ψ).ker 1)))
      fun m => T ^ 2 / p * decay (p ^ 2 / T) m * l₀ (Pi.single m (Set.indicator (ZMod p ∙ ψ) 1)))
    0 := by

  have p_pos := NeZero.pos p
  have p_ne : (p : ℂ) ≠ 0 := NeZero.ne _
  have T_ne : (T : ℂ) ≠ 0 := mod_cast pos.ne'
  obtain ⟨u, hu, expansion⟩ := exists_hasSum_of_map_poleCoeffs_eq_zero hl₀
  obtain ⟨K, even, line, hyperplane⟩ := exists_rowTransform_eq_indicator ψ hψ
  let τ : ℍ := ⟨(p / T : ℝ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; positivity⟩
  have Sτ_eq : ((S • τ : ℍ) : ℂ) = (p / (p ^ 2 / T) : ℝ) * Complex.I := by
    rw [modular_S_smul]
    simp [τ]
    grind [Complex.I_sq]

  have q_eq {z : ℂ} {R : ℝ} (hz : z = (p / R : ℝ) * Complex.I) (m : ℕ) :
      qParam p z ^ m = decay R m := by
    simp only [hz, qParam, ← Complex.exp_nat_mul, decay]
    push_cast
    grind [Complex.I_sq]

  have transform : ∑ Y, u Y (S • τ) * K Y = τ ^ 2 * ∑ Y, u Y τ * K (reduce p S * Y) := by
    rw [sum_apply_smul_mul hu, denom_S, zpow_ofNat]
  have τ_sq : (τ : ℂ) ^ 2 = -(p ^ 2 / T ^ 2) := by simp [τ, mul_pow, div_pow]
  have law : ∑ Y, p * K (reduce p S * Y) * u Y τ + T ^ 2 / p * ∑ Y, K Y * u Y (S • τ) = 0 := by
    simp only [mul_assoc, mul_comm (K _), transform, τ_sq, ← mul_sum]
    field
  rw [← Complex.hasSum_ofReal, Complex.ofReal_zero, ← law]
  refine HasSum.sum ?_ ?_
  ·
    simpa [q_eq (z := τ) rfl, Function.comp_def] using expansion (by simp [even]) hyperplane τ
  ·
    simpa [q_eq Sτ_eq, Function.comp_def, mul_assoc, -sl_moeb] using
      (expansion even line (S • τ)).mul_left (T ^ 2 / p : ℂ)

structure BorcherdsInput (T : ℕ) (ψ : MatMod p) where

  L : ℕ

  m₀ : ℕ

  c : ℕ → MatMod p → ℕ

  one_le : 1 ≤ T

  le_p : T ^ 2 ≤ p

  ne_zero : ψ ≠ 0

  L_pos : 0 < L

  mem_poleCoeffs : (fun m X => (c m X : ℚ)) ∈ poleCoeffs p

  eq_zero {m : ℕ} (hm : m₀ < m) (X : MatMod p) : c m X = 0

  le_c {m : ℕ} (hm : m ≤ T) {X : MatMod p} (orthogonal : detPairing ψ X = 0) : L ≤ c m X

  c_le (m : ℕ) (X : MatMod p) : c m X ≤ 20000 * L * isogenyWeight ψ T X m

variable {ψ} {T : ℕ}

def BorcherdsInput.poleOrderBound (F : BorcherdsInput T ψ) : ℕ := 10 ^ 6 * F.L

theorem BorcherdsInput.poleOrderBound_pos (F : BorcherdsInput T ψ) : 0 < F.poleOrderBound :=
  mul_pos (by norm_num) F.L_pos

theorem BorcherdsInput.c_le_poleOrderBound_div_mul (F : BorcherdsInput T ψ) (m : ℕ) (X : MatMod p) :
    F.c m X ≤ F.poleOrderBound / 50 * isogenyWeight ψ T X m :=
  (F.c_le m X).trans_eq (by push_cast [poleOrderBound]; ring)

theorem nonempty_borcherdsInput (hT : 1 ≤ T) (hTp : T ^ 2 ≤ p) (hψ : ψ ≠ 0) :
    Nonempty (BorcherdsInput T ψ) := by

  classical
  have p_pos := NeZero.pos p
  let v : ℕ ⊕ ℕ → ℕ → MatMod p → ℚ := Sum.elim (Pi.single · (Set.indicator (detPairing ψ).ker 1))
    (Pi.single · (Set.indicator (ZMod p ∙ ψ) 1))
  let w : ℕ ⊕ ℕ → ℝ := Sum.elim (decay T) fun m => T ^ 2 / p * decay (p ^ 2 / T) m
  have relation (l : Module.Dual ℚ _) (hl : ∀ c ∈ poleCoeffs p, l c = 0) :
      HasSum (fun i => 10 ^ 4 * w i * l (v i)) 0 := by
    convert (hasSum_hyperplane_add_line ψ hl hψ (T := T) (by positivity)).mul_left (10 ^ 4)
      using 1
    · ext (m | m) <;> simp [v, w, mul_assoc]
    · simp
  obtain ⟨L, L_pos, b, le_b, b_le, mem⟩ :=
    exists_sum_nsmul_mem_of_hasSum (by rintro (m | m) <;> dsimp [w, decay] <;> positivity) relation
      ((Iic T).image .inl)
  refine ⟨{
    L, L_pos, m₀ := b.support.sup (Sum.elim id id)
    c m X :=
      (if X ∈ (detPairing ψ).ker then b (.inl m) else 0) +
        if X ∈ ZMod p ∙ ψ then b (.inr m) else 0
    one_le := hT, le_p := hTp, ne_zero := hψ
    mem_poleCoeffs := ?poles
    eq_zero {m} hm X := ?zero
    le_c {m} hm X orthogonal := ?lower
    c_le m X := ?upper }⟩
  case poles =>

    convert mem with m X
    rw [Finsupp.sum, Finset.sum_apply, Finset.sum_apply, sum_eq_add (.inl m) (.inr m)] <;>
      simp +contextual [v, Set.indicator_apply]
  case zero =>
    have zero (i) (eq : i.elim id id = m) : b i = 0 :=
      Finsupp.notMem_support_iff.1 fun mem => hm.not_ge (eq.ge.trans (le_sup mem))
    simp [zero (.inl m) rfl, zero (.inr m) rfl]
  case lower =>

    have le_decay : (3 ^ 7)⁻¹ ≤ w (.inl m) := by
      change _ ≤ exp (-2 * π * m / T)
      grw [neg_mul, neg_mul, neg_div, exp_neg, hm, mul_div_cancel_right₀ _ (by positivity),
        show 2 * π ≤ (7 : ℕ) by grind [pi_lt_d2], ← exp_one_pow, exp_one_lt_three]
    have L_le : L ≤ b (.inl m) := by
      rify
      grw [← le_b (.inl m) (by simpa), ← le_decay]
      linarith [L.cast_nonneg (α := ℝ)]
    simpa [orthogonal] using le_add_right L_le
  case upper =>
    have hyperplane := b_le (.inl m)
    have line := b_le (.inr m)
    simp only [isogenyWeight, w, Sum.elim_inl, Sum.elim_inr] at hyperplane line ⊢
    split_ifs <;> push_cast <;> linarith

end Serre
