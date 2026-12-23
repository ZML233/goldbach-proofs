import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M092

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.Slice.Denominator
section
open Matrix
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {U V : Submodule ℚ (Fin n → ℚ)} {σ : GrowthScale} {s : ℕ}
variable (L σ s) in
structure DiscrLE : Prop where
  pow_le : 3 ^ n ≤ σ.dim s
  natAbs_det_le : (L.killing ℤ).det.natAbs ≤ σ s
theorem DiscrLE.dim_le (disc : L.DiscrLE σ s) : n ≤ σ.dim s :=
  (Nat.lt_pow_self (by norm_num)).le.trans disc.pow_le
theorem DiscrLE.mono {t : ℕ} (disc : L.DiscrLE σ s) (le : s ≤ t) : L.DiscrLE σ t :=
  ⟨σ.le_dim_of_level_le disc.pow_le le, σ.le_size_of_level_le disc.natAbs_det_le le⟩
theorem SizeIn.natAbs_det_killing_le (size : L.SizeIn σ s) :
    (L.killing ℤ).det.natAbs ≤ σ (s + 5) :=
  GrowthScale.natAbs_det_le (s := s + 3) (by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) size.natAbs_killing_le
theorem SizeIn.discrLE (size : L.SizeIn σ s) (hσ : σ.DimAbsorbs (2 ^ ·)) : L.DiscrLE σ (s + 5) :=
  ⟨by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.DimAbsorbs.pow_le_dim_add_three ‹_›); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), size.natAbs_det_killing_le⟩
theorem SizeLE.discrLE (size : L.SizeLE (σ.dim s)) (hσ : σ.DimAbsorbs (2 ^ ·)) :
    L.DiscrLE σ (s + 5) :=
  size.sizeIn.discrLE hσ
variable (L σ) in
theorem eventually_discrLE : ∀ᶠ s in .atTop, L.DiscrLE σ s := by
  filter_upwards [Filter.eventually_ge_atTop (3 ^ n), σ.eventually_le (L.killing ℤ).det.natAbs]
    with s pow_le det_le
  exact ⟨GrowthScale.le_dim_of_le_add_two (by omega), mod_cast det_le⟩
theorem spanSizeLE_transporter (size : L.SizeIn σ s) (hU : U.SpanSizeLE (σ s))
    (hV : V.SpanSizeLE (σ s)) : (U.transporter V).SpanSizeLE (σ (s + 10)) :=
  have card : Fintype.card (Fin n) ≤ σ.dim (s + 2) := by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  (hV.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))).of_mem_iff_forall_mulVec_mem card card hU (L.ad ℚ)
    (L.map_intCast_ad ℚ) (fun _ ↦ size.natAbs_ad_le) fun _ ↦ Submodule.mem_transporter
theorem spanSizeLE_centralizer (size : L.SizeLE (σ.dim s)) (hU : U.SpanSizeLE (σ s)) :
    U.centralizer.SpanSizeLE (σ (s + 10)) :=
  spanSizeLE_transporter size.sizeIn hU Submodule.spanSizeLE_bot
theorem spanSizeLE_normalizer (size : L.SizeLE (σ.dim s)) (hU : U.SpanSizeLE (σ s)) :
    U.normalizer.SpanSizeLE (σ (s + 10)) :=
  spanSizeLE_transporter size.sizeIn hU hU
theorem SizeLE.spanSizeLE_lie (size : L.SizeLE (σ s)) (hU : U.SpanSizeLE (σ s)) :
    ⁅U, U⁆.SpanSizeLE (σ (s + 4)) := hU.map₂ _ fun a b ha hb ↦
  ⟨⁅a, b⁆, (L.comp_lie a b (Int.castRingHom ℚ)).symm, size.natAbs_lie_le ha hb⟩
theorem den_le_and_num_proj_le_of_spanSizeLE (size : L.SizeIn σ s)
    (small : U.SpanSizeLE (σ s)) :
    L.den U ≤ σ (s + 9) ∧ ∀ i j, ((L.proj U).num i j).natAbs ≤ σ (s + 13) :=
  den_orthogonalProj_le_of_spanSizeLE (s := s + 3)
    (L.map_intCast_killing ℚ) (by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (small.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
    size.natAbs_killing_le
theorem den_le_of_spanSizeLE (size : L.SizeLE (σ.dim s)) (small : U.SpanSizeLE (σ s)) :
    L.den U ≤ σ (s + 10) :=
  (den_le_and_num_proj_le_of_spanSizeLE size.sizeIn small).1.trans (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
theorem SizeIn.den_centralizer_le (size : L.SizeIn σ s) (small : U.SpanSizeLE (σ s)) :
    L.den U.centralizer ≤ σ (s + 19) :=
  (den_le_and_num_proj_le_of_spanSizeLE (size.mono le_self_add)
    (spanSizeLE_transporter size small Submodule.spanSizeLE_bot)).1
end LieLattice
namespace HermitianDatum
variable {n : ℕ} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ} {σ : GrowthScale} {s : ℕ}
  {D : HermitianDatum n}
theorem IsNormalisedSubalgebra.spanSizeLE_of_mem_siegelSet_one
    (hU : D.IsNormalisedSubalgebra U y) (dim_le : n ≤ σ.dim s)
    (reduced : y ∈ D.siegelSet 1 (σ s)) (den : D.den U ≤ σ s) : U.SpanSizeLE (σ (s + 30)) :=
  (hU.sharesOrthogonalComplement.spanSizeLE_of_den_orthogonalProj_le
    (by simpa) (mem_siegelSet_one_iff.1 reduced).2 den).mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
theorem IsNormalisedSubalgebra.spanSizeLE_smul
    (hU : D.IsNormalisedSubalgebra U y) (γ : D.aut)
    (dim_le : n ≤ σ.dim s) (reduced : γ • y ∈ D.siegelSet 1 (σ s)) (den : D.den U ≤ σ s) :
    (γ • U).SpanSizeLE (σ (s + 30)) :=
  (hU.smul γ).spanSizeLE_of_mem_siegelSet_one dim_le reduced
    (by rwa [Subgroup.smul_def, (isMorphism_of_mem_aut γ.2).den_smul])
theorem den_dvd_of_locally_integral {N : ℕ}
    (integral : ∀ (l : ℕ) [Fact l.Prime], ∃ v : PadicPlace l,
      v.abs N * v.abs.matrixNorm (D.proj U.complexSpan) ≤ 1) : D.den U ∣ N := by
  refine den_dvd_iff_forall_padic_norm_le_one.2 fun l _ i j ↦ ?_
  obtain ⟨v, le⟩ := integral l
  grw [← v.abs.le_matrixNorm i j] at le
  simpa [← D.map_proj, ← v.abs_ofPadic] using le
end HermitianDatum
end

-- Lib.Hermitian.Automorphism.RationalGroup
section
open Matrix Submodule
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {α : GL (Fin n) ℚ}
variable (D) in
def HermitianDatum.rationalGroup : Subgroup (GL (Fin n) ℚ) where
  carrier := {α | D.IsRealAut (α.1.map (↑))}
  mul_mem' hα hβ := by simpa [map_mul_ratCast] using hα.mul hβ
  one_mem' := by simpa using isRealAut_one
  inv_mem' hα := by simpa [← Rat.coe_castHom, map_nonsing_inv] using hα.inv
theorem HermitianDatum.rationalGroup_le_autGroup : D.rationalGroup ≤ D.autGroup ℚ := fun _ hα ↦
  .of_map (f := Rat.castHom ℝ) hα.isHom Rat.cast_injective
theorem HermitianDatum.toRat_mem_rationalGroup_iff {γ : GL (Fin n) ℤ} : γ.toRat ∈ D.rationalGroup ↔ γ ∈ D.aut := by
  simp [rationalGroup, mem_aut_iff, Function.comp_def]
theorem HermitianDatum.ratAct_mem_domain (hα : α ∈ D.rationalGroup) {y} (hy : y ∈ D.domain) : α • y ∈ D.domain :=
  hα.mapsTo hy
theorem HermitianDatum.IsNormalisedSubalgebra.mumfordTateAlgebra_le_comap_sub_one {U y}
    (hU : D.IsNormalisedSubalgebra U y) {β} (hβ : β ∈ D.rationalGroup)
    (moves : β • y - y ∈ U.realSpan) : D.mumfordTateAlgebra y ≤ U.comap (β.1 - 1).mulVecLin := by
  let P := U.normalizer ⊓ U.comap (β.1 - 1).mulVecLin
  have mem_iff {a} : a ∈ P ↔ a ∈ U.normalizer ∧ β.1 *ᵥ a - a ∈ U := by simp [P]
  have subalgebra : P.IsSubalgebra := fun a ha b hb ↦ by
    rw [mem_iff] at ha hb ⊢
    have image : β.1 *ᵥ a ∈ U.normalizer := by simpa using add_mem (hU.le_normalizer ha.2) ha.1
    refine ⟨isSubalgebra_normalizer a ha.1 b hb.1, ?_⟩
    simpa [(rationalGroup_le_autGroup hβ).mulVec_lie, ← lie_skew b] using
      sub_mem (image _ hb.2) (hb.1 _ ha.2)
  have mem : y ∈ P.realSpan := piBaseChange_inf.ge ⟨hU.mem_realSpan_normalizer,
    mem_piBaseChange_comap_iff.2 (by simpa [Matrix.map_sub, sub_mulVec] using! moves)⟩
  exact (mumfordTateAlgebra_le subalgebra mem).trans inf_le_right
theorem Matrix.mem_piBaseChange_ker_sub_one_iff {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin n) (Fin n) ℚ} {a : Fin n → K} :
    a ∈ (A - 1).mulVecLin.ker.piBaseChange K ↔ A.map (↑) *ᵥ a = a := by
  rw [Submodule.piBaseChange_ker]
  simpa [Matrix.map_sub, sub_mulVec] using! sub_eq_zero (b := a)
theorem HermitianDatum.map_mulVec_eq_self_of_ratAct_eq (hα : α ∈ D.rationalGroup) {y} (hy : y ∈ D.domain)
    (fixes : α • y = y) {K : Type} [Field K] [CharZero K] {x : Fin n → K}
    (hx : x ∈ (D.mumfordTateAlgebra y).piBaseChange K) : α.1.map (↑) *ᵥ x = x :=
  have le : D.mumfordTateAlgebra y ≤ (α.1 - 1).mulVecLin.ker :=
    (isNormalisedSubalgebra_bot hy).mumfordTateAlgebra_le_comap_sub_one hα (by simp [fixes])
  mem_piBaseChange_ker_sub_one_iff.1 (piBaseChange_mono le hx)
theorem HermitianDatum.IsRealAut.exists_mem_congruenceSubgroup {N : ℕ} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : D.IsRealAut g) {B : Matrix (Fin n) (Fin n) ℤ} (eq : g = 1 + (N : ℝ) • B.map (↑)) :
    ∃ γ ∈ D.congruenceSubgroup N, g = γ.1.1.map (↑) := by
  obtain rfl : g = (1 + N • B).map (↑) := eq.trans (map_one_add_nsmul N B).symm
  have aut : D.IsAutomorphism (1 + N • B) :=
    .of_map D.isKilling (Int.castRingHom ℝ).injective_int hg.toIsAutomorphism
  exact ⟨⟨aut.isUnit.unit, mem_aut_iff.2 hg⟩, map_zmod_eq_one_iff.2 ⟨B, rfl⟩, rfl⟩
end
end

-- Lib.NumberField.Prime.PrescribedCompletions
section
open Matrix Polynomial Topology
variable {l : ℕ} [Fact l.Prime]
namespace Complex
def totallyReal : IntermediateField ℚ ℂ where
  carrier := {z | ∀ σ : ℂ ≃+* ℂ, star (σ z) = σ z}
  mul_mem' := (by simp +contextual); add_mem' := by simp +contextual
  inv_mem' := by simp +contextual
  algebraMap_mem' := by simp
def IsTotallyImaginary (z : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, star (σ z) = -σ z
theorem IsTotallyImaginary.mul_mem_totallyReal {a b : ℂ} (ha : a.IsTotallyImaginary)
    (hb : b.IsTotallyImaginary) :
    a * b ∈ totallyReal := fun σ ↦ by rw [map_mul, star_mul', ha, hb, neg_mul_neg]
theorem IsTotallyImaginary.mem_cmNumbers {z : ℂ} (hz : z.IsTotallyImaginary) : z ∈ cmNumbers :=
  fun σ ↦ by rw [hz σ, ← map_neg, ← show star z = -z from hz 1]
theorem isAlgebraic_of_mem_totallyReal {z : ℂ} (real : z ∈ totallyReal) : IsAlgebraic ℚ z := by
  by_contra transcendental
  obtain ⟨φ, moves⟩ : ∃ φ : Gal(ℂ/ℚ), φ z = z + I :=
    Transcendental.exists_algEquiv_apply_eq_add transcendental (isIntegral_I ℚ).isAlgebraic
  have im_eq : z.im = 0 := conj_eq_iff_im.1 (real (.refl ℂ))
  simpa [moves, im_eq] using conj_eq_iff_im.1 (real φ)
theorem isTotallyImaginary_of_sq_eq {c : ℂ} {m : ℤ} (neg : m < 0) (sq_eq : c ^ 2 = m) :
    c.IsTotallyImaginary := fun σ ↦ by
  have conj : σ c ^ 2 = m := by rw [← map_pow, sq_eq, map_intCast]
  have re_eq : (σ c).re = 0 := sq_nonpos_iff.1 (by simp [conj, le_def, neg.le])
  simp [Complex.ext_iff, re_eq]
end Complex
theorem Padic.isSquare_intCast {m n : ℤ} (not_dvd : ¬ ↑l ∣ m) (dvd : (4 * l : ℤ) ∣ n ^ 2 - m) :
    IsSquare (m : ℚ_[l]) := by
  obtain ⟨k, eq⟩ := dvd
  have prime_to : ¬ ↑l ∣ n := fun ⟨j, hj⟩ ↦ not_dvd ⟨l * j ^ 2 - 4 * k, by grind⟩
  let F : ℤ[X] := X ^ 2 - C n * X + C (l * k)
  obtain ⟨x, root⟩ := F.exists_padic_root (p := l) (r := 0) (by simp [F]) (by simpa [F])
  replace root : x ^ 2 - n * x + l * k = 0 := by simpa [F] using root
  replace eq : (n ^ 2 - m : ℚ_[l]) = 4 * l * k := mod_cast eq
  exact ⟨n - 2 * x, by linear_combination -eq - 4 * root⟩
namespace PadicPlace
variable (v : PadicPlace l)
theorem exists_sq_eq_one_sub_four_mul :
    ∃ c ≠ 0, v.ofPadic c ^ 2 = 1 - 4 * l ∧ (v.ofPadic c).IsTotallyImaginary := by
  have not_dvd : ¬ (l : ℤ) ∣ 1 - 4 * l := by
    simpa [dvd_sub_left] using mod_cast (Fact.out : l.Prime).not_dvd_one
  obtain ⟨c, root⟩ := Padic.isSquare_intCast (n := 1) not_dvd (by simp)
  have square : v.ofPadic c ^ 2 = (1 - 4 * l : ℤ) := by rw [← map_pow, sq, ← root, map_intCast]
  have neg : (1 - 4 * l : ℤ) < 0 := by linarith [NeZero.pos l]
  have ne : v.ofPadic c ^ 2 ≠ 0 := square.trans_ne (mod_cast neg.ne)
  exact ⟨c, by simpa using ne, mod_cast square, Complex.isTotallyImaginary_of_sq_eq neg square⟩
theorem exists_mem_totallyReal_abs_sub_lt (z : ℂ) {ε : ℝ} (pos : 0 < ε) :
    ∃ α ∈ Complex.totallyReal, v.abs (z - α) < ε := by
  obtain ⟨θ, integral, near⟩ := v.exists_isIntegral_abs_sub_lt z pos
  let P := IntermediateField.adjoin.powerBasis integral
  let A := (Algebra.leftMulMatrix P.basis P.gen).map (algebraMap ℚ ℂ_[l])
  have root : A.charpoly.IsRoot (v θ) := by
    rw [charpoly_map, charpoly_leftMulMatrix]
    simpa [P, IntermediateField.minpoly_gen] using
      aeval_algHom_apply v.toRingHom.toRatAlgHom θ (minpoly ℚ θ)
  obtain ⟨c, ne, -, imaginary⟩ := v.exists_sq_eq_one_sub_four_mul
  let B (q : ℚ_[l]) := A + ((c * q - 1) / 2) • (A - Aᵀ)
  have continuous : Continuous fun q ↦ ‖(B q).charpoly.eval (v θ)‖ := by
    simp only [eval_charpoly]
    fun_prop
  have small : ∀ᶠ q in 𝓝 c⁻¹, ‖(B q).charpoly.eval (v θ)‖ < ε ^ P.dim :=
    continuous.continuousAt.eventually_lt_const (by simp [B, ne, root.eq_zero, pos])
  obtain ⟨q, small⟩ := (Padic.denseRange_ratCast l).mem_nhds small
  obtain ⟨α, hα, close⟩ := (B q).charpoly_monic.exists_isRoot_norm_sub_lt pos.le (by simpa)
  obtain ⟨α, rfl⟩ := v.surjective α
  have close : v.abs (θ - α) < ε := by rwa [abs_apply, map_sub]
  refine ⟨α, fun φ ↦ ?_, by simpa using v.isPadic_abs.isNonarchimedean.abs_add_lt near close⟩
  let ψ := (v.symm.trans φ).toRingHom
  let C := (B q).map ψ
  have hermitian : C.IsHermitian := by
    have conj : star (ψ (algebraMap _ _ c)) = -ψ (algebraMap _ _ c) := imaginary φ
    ext i j
    simp [C, B, A, Algebra.smul_def (A := ℂ_[l]), conj, map_ofNat, -RCLike.star_def]
    ring
  have eigenvalue : C.charpoly.IsRoot (φ α) := by
    rw [charpoly_map]
    simpa [ψ] using hα.map ψ
  obtain ⟨r, -, eq⟩ :=
    hermitian.spectrum_eq_image_range.le (mem_spectrum_iff_isRoot_charpoly.2 eigenvalue)
  simp [← eq]
end PadicPlace
end

-- Lib.NumberField.Approximation.Independent
section
open NumberField Complex
theorem IsIntegral.exists_one_le_norm_ringEquiv {x : ℂ} (integral : IsIntegral ℤ x) (ne : x ≠ 0) :
    ∃ σ : ℂ ≃+* ℂ, 1 ≤ ‖σ x‖ := by
  let L := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional integral.tower_top
  let a : 𝓞 L := ⟨IntermediateField.AdjoinSimple.gen ℚ x, isIntegral_algebraMap_iff.1 integral⟩
  obtain ⟨φ, le⟩ := exists_conjugate_one_le_norm (α := a) fun zero ↦ ne congr((($zero : L) : ℂ))
  obtain ⟨σ, rfl⟩ := surjective_comp (algebraMap L ℂ) φ
  exact ⟨σ, le⟩
theorem NumberField.exists_dvd_prod_erase {α : Type*} [Fintype α] [DecidableEq α] {z : α → 𝓞 ℂ}
    (ne : ∀ i, (z i : ℂ) ≠ 0) {w : α → ℤ} (w_ne : w ≠ 0)
    (relation : ∏ i, (z i : ℂ) ^ w i = 1) : ∃ i, z i ∣ ∏ j ∈ Finset.univ.erase i, z j := by
  have : Nonempty α := (Function.ne_iff.1 w_ne).nonempty
  obtain ⟨i, largest⟩ := Finite.exists_max (|w ·|)
  wlog nonneg : 0 ≤ w i generalizing w
  · exact this (w := -w) (by simpa) (by simpa) (by simpa) (by simp; omega)
  obtain ⟨m, eq⟩ := Int.eq_ofNat_of_zero_le nonneg
  have m_ne : m ≠ 0 := fun zero ↦ w_ne (funext (by simpa [eq, zero] using largest))
  have power : (∏ j ∈ Finset.univ.erase i, z j) ^ m =
      z i ^ m * ∏ j ∈ Finset.univ.erase i, z j ^ (w j + m).toNat := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), eq] at relation
    ext
    simp [← zpow_natCast, show ∀ j, 0 ≤ w j + m by grind, zpow_add₀, ne,
      Finset.prod_mul_distrib, Finset.prod_zpow, ← mul_assoc, relation]
  have := IsIntegrallyClosed.of_isIntegrallyClosedIn (𝓞 ℂ) ℂ
  exact ⟨i, (IsIntegrallyClosed.pow_dvd_pow_iff m_ne).1 ⟨_, power⟩⟩
theorem NumberField.eq_zero_of_prod_zpow_eq_one {K : Type} [Field K] [NumberField K] {u : 𝓞 K}
    (injective : Function.Injective fun φ : K →+* ℂ ↦ φ u) {R : ℝ} (one_le : 1 ≤ R)
    (close : ∀ φ ψ : K →+* ℂ, ‖φ u - ψ u‖ ≤ R)
    (large : ∀ φ : K →+* ℂ, R ^ Module.finrank ℚ K < ‖φ u‖) {w : (K →+* ℂ) → ℤ}
    (relation : ∏ φ, φ u ^ w φ = 1) : w = 0 := by
  classical
  by_contra w_ne
  let z (φ : K →+* ℂ) := RingOfIntegers.mapRingHom φ u
  obtain ⟨ι, dvd⟩ := exists_dvd_prod_erase (z := z)
    (fun φ ↦ norm_pos_iff.1 ((large φ).trans' (by positivity))) w_ne relation
  set S := Finset.univ.erase ι
  obtain ⟨x, x_eq⟩ : z ι ∣ ∏ φ ∈ S, (z φ - z ι) := by
    simpa [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] using dvd
  replace x_eq : ∏ φ ∈ S, (φ u - ι u) = ι u * x := by simpa [z] using congr(($x_eq : ℂ))
  have x_ne : (x : ℂ) ≠ 0 := right_ne_zero_of_mul <| x_eq ▸ Finset.prod_ne_zero_iff.2
    fun φ mem ↦ sub_ne_zero.2 (injective.ne (Finset.ne_of_mem_erase mem))
  obtain ⟨σ, le : 1 ≤ ‖σ x‖⟩ := x.isIntegral_coe.exists_one_le_norm_ringEquiv x_ne
  refine (large (σ.toRingHom.comp ι)).not_ge ?_
  calc ‖σ (ι u)‖ ≤ ‖σ (ι u * x)‖ := by grw [map_mul, norm_mul, ← le, mul_one]
    _ = ∏ φ ∈ S, ‖σ.toRingHom.comp φ u - σ.toRingHom.comp ι u‖ := by simp [← x_eq]
    _ ≤ _ := by grw [close, Finset.prod_const, S.card_le_univ, Embeddings.card]
open Module in
theorem NumberField.exists_injective_house_le (K : Type) [Field K] [NumberField K] :
    ∃ θ : 𝓞 K, Function.Injective (fun φ : K →+* ℂ ↦ φ θ) ∧
      house (θ : K) ≤ finrank ℚ K ^ 2 * Real.exp (logDegreeRootDiscr K) := by
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  obtain ⟨c, c_le, primitive⟩ :=
    IntermediateField.exists_primitive_element_coeff_le_finrank b.adjoin_range_eq_top
  rw [Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ fun _ ↦ IsAlgClosed.splits _] at primitive
  obtain ⟨integral, house_le⟩ := isIntegral_and_house_sum_le hb c_le
  exact ⟨⟨∑ i, c i * b i, integral⟩, primitive.comp (RingHom.equivRatAlgHom K ℂ).injective,
    by simpa [sq, mul_assoc] using! house_le⟩
namespace IntermediateField.IsSmallNumberField
variable {K : IntermediateField ℚ ℂ} [NumberField K] {τ : GrowthScale} {s : ℕ}
  (hK : K.IsSmallNumberField τ s)
include hK
theorem exists_polar_norm_sub_le {ψ : (K →+* ℂ) → ℝ}
    (odd : ∀ φ, ψ (ComplexEmbedding.conjugate φ) = -ψ φ) :
    ∃ u : Kˣ, IsIntegral ℤ u.1 ∧ house u.1 ≤ τ (s + 15) ∧
      ∃ θ : (K →+* ℂ) → ℝ, (∀ φ : K →+* ℂ, ‖φ u‖ * exp (θ φ * I) = φ u) ∧
        ‖θ - ψ‖ ≤ (τ s : ℝ)⁻¹ := by
  let x (φ) := τ (s + 10) * exp (ψ φ * I)
  have norm_x (φ) : ‖x φ‖ = τ (s + 10) := by simp [x]
  obtain ⟨u, near⟩ : ∃ u : 𝓞 K, ∀ φ : K →+* ℂ, ‖x φ - φ u‖ ≤ τ (s + 5) :=
    (exists_integer_norm_sub_le (by simp [x, odd, ← exp_conj])).imp
      fun _ le φ ↦ (le φ).trans hK.exp_logDegreeRootDiscr_le
  let r (φ : K →+* ℂ) := (φ u - x φ) / x φ
  have x_ne (φ) : x φ ≠ 0 := norm_pos_iff.1 ((τ.cast_pos _).trans_eq (norm_x φ).symm)
  have u_eq (φ) : φ u = x φ * (1 + r φ) := by simp [r, mul_add, mul_div_cancel₀, x_ne]
  have r_le (φ) : 2 * ‖r φ‖ ≤ (τ s : ℝ)⁻¹ := by
    grw [norm_div, norm_sub_rev, near, norm_x, ← mul_div_assoc, div_eq_mul_inv]
    exact GrowthScale.mul_inv_le_inv (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have half (φ) : ‖r φ‖ ≤ 1 / 2 := by linarith [r_le φ, τ.inv_le_one s]
  have ne : (u : K) ≠ 0 := fun zero ↦ by
    linarith [half (algebraMap K ℂ), show ‖r (algebraMap K ℂ)‖ = 1 by simp [r, zero, x_ne]]
  refine ⟨.mk0 u ne, u.isIntegral_coe, house_le_iff_forall_embedding.2 fun φ ↦ ?_,
    fun φ ↦ ψ φ + arg (1 + r φ), fun φ ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_⟩
  · grw [Units.val_mk0, norm_le_norm_add_norm_sub (x φ), near, norm_x]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  ·
    simp [u_eq, x, add_mul, exp_add, mul_mul_mul_comm]
  · calc _ = |(log (1 + r φ)).im| := by simp [log_im]
      _ ≤ 3 / 2 * ‖r φ‖ := (abs_im_le_norm _).trans (norm_log_one_add_half_le_self (half φ))
      _ ≤ _ := by linarith [r_le φ, norm_nonneg (r φ)]
theorem exists_independent : ∃ u : Kˣ, IsIntegral ℤ u.1 ∧ house u.1 ≤ τ (s + 30) ∧
    ∀ w : (K →+* ℂ) → ℤ, ∏ φ, φ u ^ w φ = 1 → w = 0 := by
  obtain ⟨y, injective, house_le⟩ := exists_injective_house_le K
  have y_le (φ : K →+* ℂ) : ‖φ y‖ ≤ τ (s + 10) := (norm_embedding_le_house ..).trans <|
    house_le.trans (by (focus have := (hK.finrank_le); have := (hK.exp_logDegreeRootDiscr_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity)))
  let u := y + τ (s + 25)
  have u_eq (φ : K →+* ℂ) : φ u = φ y + τ (s + 25) := by simp [u]
  have close (φ ψ : K →+* ℂ) : ‖φ u - ψ u‖ ≤ τ (s + 15) := by
    simpa [u_eq] using by (focus have := (y_le φ); have := (y_le ψ); open Size in ((try unfold smallPolysOver at *); (with_reducible apply le_trans); (with_reducible apply norm_sub_le); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have large (φ : K →+* ℂ) : (τ (s + 15) : ℝ) ^ Module.finrank ℚ K < ‖φ u‖ := by
    have room : τ (s + 15) ^ Module.finrank ℚ K + 1 + ‖φ y‖ ≤ τ (s + 25) := by
      (focus have := (y_le φ); have := (hK.finrank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact Nat.cast_nonneg _); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    linarith [show τ (s + 25) ≤ ‖φ u‖ + ‖φ y‖ by simpa [u_eq] using norm_sub_le (φ u) (φ y)]
  have ne : (u : K) ≠ 0 := fun zero ↦ (large (algebraMap K ℂ)).not_ge (by simp [zero])
  have u_le (φ : K →+* ℂ) : ‖φ u‖ ≤ τ (s + 30) := u_eq φ ▸ by (focus have := (y_le φ); open Size in ((try unfold smallPolysOver at *); (with_reducible apply le_trans); (with_reducible apply norm_add_le); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  exact ⟨.mk0 u ne, u.isIntegral_coe, house_le_iff_forall_embedding.2 u_le,
    fun _ ↦ eq_zero_of_prod_zpow_eq_one (fun _ _ eq ↦ injective (by simpa [u_eq] using eq))
      (τ.one_le_cast _) close large⟩
end IntermediateField.IsSmallNumberField
end

-- Lib.Chevalley.RootSys.Subalgebra
section
open Matrix
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {k : Type} [Field k] [CharZero k] {μ : Fin H.rank → ℤ}
abbrev compactPart (H : ChevalleyLattice n) (R : Type) [CommRing R] (μ : Fin H.rank → ℤ) :
    Submodule R (Fin n → R) := (H.weightSpace R {β | β ⬝ᵥ μ ≠ 0}).centralizer
theorem comp_mem_compactPart {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x}
    (hx : x ∈ H.compactPart R μ) : f ∘ x ∈ H.compactPart S μ := by
  simp only [mem_centralizer_weightSpace_iff, ← ad_mulVec, ← H.map_ad, funext_iff] at hx ⊢
  exact fun j hj i ↦ by simpa using (have eqStep1 := hx j hj i; congr(f ($eqStep1)))
theorem isIdeal_compactPart {F : Type} [CommRing F] (μ : Fin H.rank → ℤ) :
    (H.compactPart F μ).IsIdeal := by
  have normalizes (i) : Pi.single i 1 ∈ (H.compactPart F μ).normalizer := fun x hx ↦ by
    by_cases zero : H.degree μ i = 0
    ·
      exact Submodule.lie_mem_centralizer (fun v ↦ lie_mem_weightSpace (Φ := {β | β ⬝ᵥ μ = 0})
        (by simp +contextual [add_dotProduct]) (single_mem_weightSpace zero 1)) hx
    ·
      simp [Submodule.mem_centralizer_iff.1 hx _ (single_mem_weightSpace zero 1)]
  have all : (H.compactPart F μ).normalizer = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun F _)).2 (by simpa)
  exact ⟨le_top, all.ge⟩
theorem compactPart_le_weightSpace_degree_zero :
    H.compactPart k μ ≤ H.weightSpace k {β | β ⬝ᵥ μ = 0} := fun x hx ↦
  H.isLargeCharacteristic_of_charZero.killing_mulVec_mem_weightSpace_iff.1 fun j hj ↦ by
    replace hj : H.degree μ j ≠ 0 := by simpa using! hj
    have commute := Submodule.mem_centralizer_iff.1 hx _ (single_mem_weightSpace hj 1)
    simpa [ad_coweight, hj, commute, -mulVec_mulVec, ← ad_mulVec] using
      H.killing_assoc (H.coweight _ μ) (Pi.single j 1) x
theorem exists_degree_ne_zero (noncompact : H.compactPart k μ = ⊥) {κ} (ne : κ ≠ 0) :
    ∃ i, H.degree μ i ≠ 0 ∧ H.degree κ i ≠ 0 := by
  by_contra! apart
  have central : H.coweight k κ = 0 := noncompact.le fun _ hx ↦
    coweight_lie_eq_zero_iff.2 fun i moves ↦ hx i (mt (apart i) moves)
  exact ne ((map_eq_zero_iff _ coweight_injective).1 central)
theorem exists_degree_apply_ne_zero (noncompact : H.compactPart ℂ μ = ⊥) {i}
    (root : H.wt i ≠ 0) : ∃ w : H.weylGroup, H.degree (w μ) i ≠ 0 := by
  by_cases zero : H.degree μ i = 0
  · obtain ⟨j, moves, oblique⟩ := exists_degree_ne_zero noncompact (coroot_ne_zero root)
    exact ⟨_, degree_reflection_ne_zero (degree_coroot_ne_zero_symm oblique) zero moves⟩
  · exact ⟨1, zero⟩
theorem exists_wt_eq_add (noncompact : H.compactPart k μ = ⊥) {i} (root : H.wt i ≠ 0)
    (zero : H.degree μ i = 0) :
    ∃ j p, H.degree μ j ≠ 0 ∧ H.degree μ p ≠ 0 ∧ H.wt i = H.wt j + H.wt p := by
  obtain ⟨j, moves, oblique⟩ := exists_degree_ne_zero noncompact (coroot_ne_zero root)
  wlog acute : 0 < H.degree (H.coroot i) j generalizing j
  · exact this (H.oppositeRoot j) (by simpa) (by simpa) (by rw [degree_oppositeRoot]; omega)
  obtain ⟨p, sum⟩ := exists_wt_eq_add_of_degree_coroot_pos acute
  exact ⟨j, p, moves, by grind [degree_add_degree (ν := μ) sum], sum⟩
end ChevalleyLattice
end

-- Lib.Chevalley.Witt.Lang
section
open Matrix GeneralLinearGroup IsLocalRing
variable {n p : ℕ} [Fact p.Prime] {H : ChevalleyLattice n} {Λ : AddSubgroup (Fin H.rank → ℤ)}
theorem ChevalleyLattice.exists_mul_eq_mul_map_frobenius {R S : Type} [CommRing R] [CommRing S]
    [CharP R p] (π : R →+* S) [IsLocalHom π] [IsAdicComplete (RingHom.ker π) R]
    {a b : GL (Fin n) (WittVector p R)} (ha : a ∈ H.gradedAut _ Λ) (hb : b ∈ H.gradedAut _ Λ)
    (near : a.map (WittVector.map (p := p) π) = b.map (WittVector.map (p := p) π)) :
    ∃ G ∈ H.gradedAut _ Λ, G.map (WittVector.map (p := p) π) = 1 ∧ G * b = a * G.map WittVector.frobenius := by
  let I := RingHom.ker π
  let q (m : ℕ) := (WittVector.map (p := p) (Ideal.Quotient.mk (I ^ (m + 1))))
  have q_eq_iff {m x y} : q m x = q m y ↔ ∀ d, x.coeff d - y.coeff d ∈ I ^ (m + 1) := by
    simp [q, WittVector.ext_iff, Ideal.Quotient.eq]
  have zero_iff {x y} : q 0 x = q 0 y ↔ (WittVector.map (p := p) π) x = (WittVector.map (p := p) π) y := by
    simp [q_eq_iff, I, sub_eq_zero, WittVector.ext_iff (x := (WittVector.map (p := p) π) x)]
  have separated {x y} (same : ∀ m, q (m + 1) x = q (m + 1) y) : x = y :=
    WittVector.ext <| congrFun <| IsHausdorff.StrictMono.funext' I (strictMono_id.add_const 2)
      fun m d ↦ (have eqStep1 := same m; congr((($eqStep1)).coeff d))
  have complete {z : ℕ → _} (cauchy : ∀ m, q m (z (m + 1)) = q m (z m)) :
      ∃ x, ∀ m, q m x = q m (z m) := by
    choose c close using fun d ↦ IsPrecomplete.exists_limit_of_succ_sub_mem_pow
      (z := fun m ↦ (z m).coeff d) fun m ↦ q_eq_iff.1 (cauchy m) d
    exact ⟨.mk p c, fun m ↦ q_eq_iff.2 (close · m)⟩
  have power {m x y} (same : q m x = q m y) : q (m + 1) (WittVector.frobenius x) = q (m + 1) (WittVector.frobenius y) := by
    refine q_eq_iff.2 fun d ↦
      Ideal.pow_le_pow_right (lt_mul_right m.succ_pos (Fact.out : p.Prime).one_lt) ?_
    simpa [WittVector.coeff_frobenius_charP, ← sub_pow_char, pow_mul] using
      Ideal.pow_mem_pow (q_eq_iff.1 same d) p
  let T (g : GL _ _) := a * g.map WittVector.frobenius * b⁻¹
  have gains {m g g'} (same : g.map (q m) = g'.map (q m)) :
      (T g).map (q (m + 1)) = (T g').map (q (m + 1)) := by
    have twisted : (g.map WittVector.frobenius).map (q (m + 1)) = (g'.map WittVector.frobenius).map (q (m + 1)) :=
      ext fun i j ↦ power congr($same i j)
    simp only [T, map_mul, twisted]
  have start : (T 1).map (WittVector.map (p := p) π) = (1 : GL _ _).map (WittVector.map (p := p) π) := by simp [T, near]
  let u : ℕ → GL _ _ := Nat.rec 1 fun _ ↦ T
  have cauchy : ∀ m, (u (m + 1)).map (q m) = (u m).map (q m) :=
    Nat.rec (ext fun i j ↦ zero_iff.2 congr($start i j)) fun _ ↦ gains
  choose M converges using fun i j ↦ complete (z := (u · i j)) fun m ↦ (have eqStep1 := cauchy m; congr(($eqStep1) i j))
  have one : (of M).map (WittVector.map (p := p) π) = (u 0).map (WittVector.map (p := p) π) := Matrix.ext fun i j ↦ zero_iff.1 (converges i j 0)
  let G : GL _ _ := (isUnit_of_map (WittVector.map (p := p) π) (one.symm.subst (Units.isUnit _))).unit
  have limit (m) : G.map (q m) = (u m).map (q m) := ext (converges · · m)
  have fixed : T G = G := ext fun i j ↦ separated fun m ↦
    (have eqStep1 := (gains (limit m)).trans (limit (m + 1)).symm; congr(($eqStep1) i j))
  have mem (m) : G.map (q m) ∈ H.gradedAut _ Λ := limit m ▸ map_mem_gradedAut _
    (m.rec (one_mem _) fun _ _ ↦ by apply_rules [mul_mem, inv_mem, map_mem_gradedAut])
  have aut : G ∈ H.autGroup _ := fun x ↦ Matrix.ext fun i j ↦ separated fun m ↦ by
    simpa only [← map_apply, Matrix.map_mul, H.map_ad, RingHom.comp_mulVec] using!
      (have eqStep1 := (mem (m + 1)).1 _; congr(($eqStep1) i j))
  have graded (i j) (outside : H.wt i - H.wt j ∉ Λ) : G.1 i j = 0 :=
    separated fun m ↦ ((mem (m + 1)).2 i j outside).trans (map_zero _).symm
  exact ⟨G, ⟨aut, graded⟩, (Units.ext one).trans (map_one _), (eq_mul_of_mul_inv_eq fixed).symm⟩
open Polynomial
instance {k ι : Type} [Field k] [CharP k p] : CharP (MvPowerSeries ι k) p :=
  charP_of_injective_ringHom MvPowerSeries.C_injective p
section
namespace ChevalleyLattice
end ChevalleyLattice
open ChevalleyLattice
section
variable {A B : Type} [CommRing A] {a b : GL (Fin n) (WittVector p A)}
theorem ChevalleyLattice.map_map_frobenius [CommRing B] (f : A →+* B) :
    (a.map (WittVector.map (p := p) f)).map WittVector.frobenius = (a.map WittVector.frobenius).map (WittVector.map (p := p) f) :=
  (have eqStep1 := WittVector.frobenius_comp_map f; congr(a.map ($eqStep1)))
variable (hA : H.IsLargeCharacteristic (WittVector p A))
include hA
theorem ChevalleyLattice.IsLargeCharacteristic.exists_map_frobenius_eq_of_isFractionRing [IsDomain A]
    [ValuationRing A] [CharP A p] [PerfectRing A p] [Field B] [CharP B p] [Algebra A B]
    [IsFractionRing A B] {h} (hh : h ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ)
    (eq : h * b.map (WittVector.map (p := p) (algebraMap A B)) = a.map (WittVector.map (p := p) (algebraMap A B)) * h.map WittVector.frobenius) :
    ∃ κ ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ, κ * b = a * κ.map WittVector.frobenius := by
  have injective := WittVector.map_injective (p := p) _ (IsFractionRing.injective A B)
  have solved : h.map WittVector.frobenius = a⁻¹.map (WittVector.map (p := p) (algebraMap A B)) * h * b.map (WittVector.map (p := p) (algebraMap A B)) := by
    simp [mul_assoc, eq]
  have integral : h.1 ∈ (WittVector.map (p := p) (algebraMap A B)).range.matrix :=
    WittVector.mem_range_of_map_frobenius_eq (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
      (congrArg Units.val solved)
  obtain ⟨κ, inner, rfl⟩ := (hA.mem_map_classStabilizer_iff injective hh.1).2 integral
  exact ⟨κ, ⟨inner, (map_mem_gradedAut_iff injective).1 hh.2⟩,
    map_injective injective (by rw [map_mul, map_mul, eq, map_map_frobenius])⟩
theorem ChevalleyLattice.IsLargeCharacteristic.exists_map_frobenius_eq [CommRing B] [IsDomain B] [CharP B p]
    {i : A →+* B} (injective : Function.Injective i) {k : Type} [Field k] [IsAlgClosed k]
    (x : A →+* k) {h} (hh : h ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ)
    (eq : h * b.map (WittVector.map (p := p) i) = a.map (WittVector.map (p := p) i) * h.map WittVector.frobenius) :
    ∃ κ ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ, κ * b.map (WittVector.map (p := p) x) = a.map (WittVector.map (p := p) x) * κ.map WittVector.frobenius := by
  let K := AlgebraicClosure (FractionRing B)
  let e := algebraMap B K
  obtain ⟨V, ψ, π, -, restricts, rfl⟩ := (e.comp i).exists_valuationSubring_comp_eq x
    (by simp +contextual [e, map_eq_zero_iff i injective])
  have restrict (g : GL (Fin n) _) :
      (g.map (WittVector.map (p := p) ψ)).map (WittVector.map (p := p) (algebraMap V K)) = (g.map (WittVector.map (p := p) i)).map (WittVector.map (p := p) e) :=
    congr(g.map (WittVector.map (p := p) ($restricts)))
  obtain ⟨κ, hκ, integral⟩ : ∃ κ ∈ _, κ * b.map (WittVector.map (p := p) ψ) = a.map (WittVector.map (p := p) ψ) * κ.map WittVector.frobenius :=
    (hA.map (WittVector.map (p := p) ψ)).exists_map_frobenius_eq_of_isFractionRing (map_mem_inf (WittVector.map (p := p) e) hh)
      (by rw [restrict, restrict, map_map_frobenius, ← map_mul, eq, map_mul])
  refine ⟨κ.map (WittVector.map (p := p) π), map_mem_inf _ hκ, ?_⟩
  simpa only [map_mul, ← map_map_frobenius] using! congr(($integral).map (WittVector.map (p := p) π))
end
variable {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  (hW : H.IsLargeCharacteristic (WittVector p k)) {e g s : GL (Fin n) (WittVector p k)}
include hW
theorem ChevalleyLattice.IsLargeCharacteristic.lang_steinberg (hs : s ∈ H.gradedAut (WittVector p k) Λ)
    (he : e ∈ H.elementaryGroup (H.weightSpace (WittVector p k) Λ)) :
    ∃ h ∈ H.identityComponent (WittVector p k) ⊓ H.gradedAut (WittVector p k) Λ, h * (e * s) = s * h.map WittVector.frobenius := by
  obtain ⟨B, hB, start : B.map (evalRingHom 0) = 1, finish : B.map (evalRingHom 1) = e⟩ :=
    exists_polynomial_path_of_mem_elementaryGroup he
  let τ : (WittVector p k)[X] →+* WittVector p k[X] := eval₂RingHom (WittVector.map (p := p) C) (WittVector.teichmuller p X)
  have value (t) (g : GL (Fin n) _) :
      (g.map τ).map (WittVector.map (p := p) (evalRingHom t)) = g.map (evalRingHom (WittVector.teichmuller p t)) := by
    have comm : (WittVector.map (p := p) (evalRingHom t)).comp τ = evalRingHom (WittVector.teichmuller p t) :=
      ringHom_ext (fun w ↦ WittVector.ext fun _ ↦ by simp [τ]) (by simp [τ])
    exact congr(g.map $comm)
  let a := (s.map C).map τ
  let b := (B * s.map C).map τ
  have a_at (t) : a.map (WittVector.map (p := p) (evalRingHom t)) = s := by simp [a, value]
  have b_zero : b.map (WittVector.map (p := p) (evalRingHom 0)) = s := by simp [b, value, start]
  have b_one : b.map (WittVector.map (p := p) (evalRingHom 1)) = e * s := by simp [b, value, finish]
  have ha : a ∈ H.gradedAut _ Λ := map_mem_gradedAut τ (map_mem_gradedAut C hs)
  have hb : b ∈ H.gradedAut _ Λ :=
    map_mem_gradedAut τ (mul_mem (elementaryGroup_le_gradedAut hB) (map_mem_gradedAut C hs))
  let c : _ →+* WittVector p (MvPowerSeries Unit k) := (WittVector.map (p := p) coeToPowerSeries.ringHom)
  let π : MvPowerSeries Unit k →+* k := MvPowerSeries.constantCoeff
  have origin (g : GL (Fin n) _) : (g.map c).map (WittVector.map (p := p) π) = g.map (WittVector.map (p := p) (evalRingHom 0)) :=
    ext fun _ _ ↦ WittVector.ext fun _ ↦ (constantCoeff_coe _).trans (coeff_zero_eq_eval_zero _)
  obtain ⟨G, hG, one : G.map (WittVector.map (p := p) π) = 1, formal : G * b.map c = a.map c * G.map WittVector.frobenius⟩ :=
    exists_mul_eq_mul_map_frobenius π (map_mem_gradedAut c ha) (map_mem_gradedAut c hb)
      (by rw [origin, origin, a_at, b_zero])
  have : IsLocalRing (WittVector p _) := (π.comp WittVector.constantCoeff).domain_isLocalRing
  have inner : G ∈ H.identityComponent _ := by
    rw [← (hW.map (c.comp (WittVector.map (p := p) C))).map_mem_classStabilizer_iff (WittVector.map (p := p) π) hG.1, one]
    exact one_mem _
  obtain ⟨κ, hκ, eq : κ * b.map (WittVector.map (p := p) (evalRingHom 1)) = a.map (WittVector.map (p := p) (evalRingHom 1)) * κ.map WittVector.frobenius⟩ :=
    (hW.map (WittVector.map (p := p) C)).exists_map_frobenius_eq (coe_injective k) (evalRingHom 1) ⟨inner, hG⟩ formal
  exact ⟨κ, hκ, by rwa [a_at, b_one] at eq⟩
theorem ChevalleyLattice.IsLargeCharacteristic.exists_frobenius_conj_preserving_chamber (ρ)
    (hs : s ∈ H.gradedAut (WittVector p k) Λ) : ∃ h ∈ H.identityComponent (WittVector p k) ⊓ H.gradedAut (WittVector p k) Λ, ∃ w,
      H.Induces (h⁻¹ * (s * h.map WittVector.frobenius)) w ∧ H.SameSide ρ (w ρ) (H.wt ⁻¹' Λ) := by
  obtain ⟨g, hg, w, normalises : H.Induces (g * s) w⟩ := hW.exists_mul_normalizes_torus hs
  obtain ⟨z, hz, side⟩ := H.exists_mem_reflectionGroup_sameSide (w ρ) ρ (H.wt ⁻¹' Λ)
  obtain ⟨r, hr, lift : H.Induces r z⟩ := hW.exists_induces_of_mem_reflectionGroup hz
  obtain ⟨h, hh, lang : h * (r * g * s) = s * h.map WittVector.frobenius⟩ := hW.lang_steinberg hs (mul_mem hr hg)
  exact ⟨h, hh, z * w, by simpa [← lang, mul_assoc] using lift.mul normalises, side⟩
omit hW in
theorem WittVector.exists_map_frobenius_eq_mul (u : (WittVector p k)ˣ) :
    ∃ c : (WittVector p k)ˣ, c.map (WittVector.frobenius).toMonoidHom = c * u := by
  have digit : u.1.coeff 0 ≠ 0 := (u.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨x, ne, rotation⟩ : ∃ x ≠ 0, WittVector.frobenius x * 1 = x * u.1 :=
    ⟨_, WittVector.frobeniusRotation_ne_zero p (a₁ := 1) (by simp) digit,
      WittVector.frobenius_frobeniusRotation p (by simp) digit⟩
  obtain ⟨m, c, rfl⟩ := WittVector.exists_eq_pow_p_mul' x ne
  exact ⟨c, Units.ext (by simpa [mul_assoc, NeZero.ne p] using rotation)⟩
theorem ChevalleyLattice.IsLargeCharacteristic.exists_lang_of_mem_torus (hg : g ∈ H.torus _) :
    ∃ c ∈ H.torus _, c * g = c.map WittVector.frobenius := by
  obtain ⟨u, rfl⟩ := hW.mem_torus_iff.1 hg
  choose c hc using fun a ↦ WittVector.exists_map_frobenius_eq_mul (u a)
  exact ⟨H.torusPoint c, torusPoint_mem, by simp only [map_torusPoint, hc, ← map_mul, Pi.mul_def]⟩
theorem ChevalleyLattice.IsLargeCharacteristic.exists_lang {ν} (inner : g ∈ H.identityComponent (WittVector p k))
    (levi : g ∈ H.levi (WittVector p k) ν) :
    ∃ h ∈ H.identityComponent (WittVector p k) ⊓ H.levi (WittVector p k) ν, h * g = h.map WittVector.frobenius := by
  obtain ⟨e, he, t, ht, rfl⟩ := hW.exists_mul_eq_of_mem_levi inner levi
  obtain ⟨c, hc, torus : c * t = c.map WittVector.frobenius⟩ := hW.exists_lang_of_mem_torus ht
  obtain ⟨h, hh, lang : h * (e * t) = t * h.map WittVector.frobenius⟩ :=
    hW.lang_steinberg (gradedAut_mono bot_le ht) he
  exact ⟨c * h, mul_mem (torus_le_inf hc) hh, by rw [mul_assoc, lang, ← mul_assoc, torus, map_mul]⟩
end
end

-- Lib.Projective.Cone.BoundedEquations
section
open Matrix MvPolynomial Set
variable {A ι κ : Type} {D : ℕ}
theorem exists_vanishingIdeal_coneOver_isCutOutBy [Finite κ] (f : A → κ → ℂ) (S : Set A) :
    ∃ m, (vanishingIdeal ℂ (coneOver f S)).IsCutOutBy {F | ∃ k ≤ m, F.IsHomogeneous k} := by
  obtain ⟨T, generates⟩ := IsNoetherian.noetherian (vanishingIdeal ℂ (coneOver f S))
  refine ⟨T.sup totalDegree, fun x zero => ?_⟩
  rw [← generates, zeroLocus_span]
  exact fun F hF => eval_eq_zero_of_mem_vanishingIdeal_coneOver zero
    (generates.le (Ideal.subset_span hF)) (Finset.le_sup hF)
theorem Ideal.IsCutOutBy.smallPolysOver [Fintype κ] {I : Ideal (MvPolynomial κ ℂ)} {d s : ℕ}
    {σ : GrowthScale} {S : Set ℂ} {W : Set (κ → ℂ)}
    (forms : I.IsCutOutBy {F | ∃ k ≤ d, F.IsHomogeneous k}) (hW : ∀ y ∈ W, ∀ i, y i ∈ S)
    (detects : ∀ k ≤ d, ∀ F, F.IsHomogeneous k → (F ∈ I ↔ F ∈ vanishingIdeal ℂ W))
    (card : Fintype.card κ ≤ σ.dim s) (le : d ≤ σ s) :
    I.IsCutOutBy (Size.smallPolysOver (σ (s + 8)) S κ) := by
  refine fun x solves ↦ forms x fun F mem ⟨k, hk, hF⟩ ↦ ?_
  have spanned : F ∈ Submodule.span ℂ {G ∈ Size.smallPolysOver (σ (s + 8)) S κ |
      G.support ⊆ F.support ∧ G ∈ vanishingIdeal ℂ W} :=
    Size.mem_span_of_mem_vanishingIdeal hW card (hF.totalDegree_le.trans (hk.trans le))
      ((detects k hk F hF).1 mem)
  refine LinearMap.eqOn_span (f := (aeval x).toLinearMap) (g := 0) ?_ spanned
  rintro G ⟨small, support, on_W⟩
  exact solves G ((detects k hk G (hF.of_support_subset support)).2 on_W) small
theorem exists_segreProduct_mem_zeroLocus [Finite κ] [Fintype ι] {V : Set A}
    {θ : A → κ → ℂ} {ψ : A → ι → ℂ} {x : κ → ℂ}
    (hx : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver θ V))) (ne : ∀ q ∈ V, ψ q ≠ 0) :
    ∃ u ≠ 0, segreProduct x u ∈
      zeroLocus ℂ (vanishingIdeal ℂ (coneOver (fun q => segreProduct (θ q) (ψ q)) V)) := by
  classical
  obtain ⟨m, cutOut⟩ :=
    exists_vanishingIdeal_coneOver_isCutOutBy (fun q => segreProduct (θ q) (ψ q)) V
  set I := vanishingIdeal ℂ (coneOver (fun q => segreProduct (θ q) (ψ q)) V)
  let 𝒢 := {G ∈ I | ∃ k ≤ m, G.IsHomogeneous k}
  let H : MvPolynomial (κ × ι) ℂ →ₐ[ℂ] MvPolynomial ι (MvPolynomial κ ℂ) :=
    aeval fun i => C (X i.1) * X i.2
  have value (G a y) : eval₂ (eval a) y (H G) = eval (segreProduct a y) G := by
    induction G using MvPolynomial.induction_on <;> simp [*, H, eval₂_add, eval₂_mul, segreProduct]
  have forms : ∀ G : 𝒢, ∃ k ≤ m, (H G).IsHomogeneous k := fun ⟨G, _, k, le, form⟩ =>
    ⟨k, le, by simpa using form.aeval _ fun i => isHomogeneous_C_mul_X (X i.1) i.2⟩
  obtain ⟨u, hu, zero⟩ : ∃ u ≠ 0, ∀ G : 𝒢, eval₂ (eval x) u (H G) = 0 := by
    by_contra no_zero
    obtain ⟨M, -, det_ne, vanishes⟩ := exists_macaulay_det_ne_zero (eval x) forms
      (fun u zero => by_contra fun hu => no_zero ⟨u, hu, zero⟩) le_rfl
    refine det_ne (hx M.det fun a ⟨q, hq, above⟩ => vanishes (eval a) (ψ q) (ne q hq) ?_)
    exact fun ⟨G, mem, _⟩ => (value G a (ψ q)).trans (mem _ ⟨q, hq, above.segreProduct .rfl⟩)
  exact ⟨u, hu, cutOut _ fun G mem form => (value G x u).symm.trans (zero ⟨G, mem, form⟩)⟩
theorem projectsToDegree_coneOver {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : A → κ → ℂ} {S : Set A}
    {d δ : ℕ} (L : MvPolynomial κ ℂ →ₗ[ℂ] V) (large : (d + 1).factorial * δ ≤ D)
    (rank_le : Module.rank ℂ ((homogeneousSubmodule κ ℂ D).map L) ≤ (δ * (D + 1) ^ d : ℕ))
    (vanish : ∀ P, P.IsHomogeneous D → L P = 0 → ∀ p ∈ S, eval (f p) P = 0) :
    (vanishingIdeal ℂ (coneOver f S)).ProjectsToDegree (d + 1) D := fun ν _ ℓ linear many => by
  have form {Q : MvPolynomial ν ℂ} (hQ : Q.IsHomogeneous D) : (aeval ℓ Q).IsHomogeneous D := by
    simpa using hQ.aeval _ linear
  obtain ⟨Q, ne, hQ, zero : L (aeval ℓ Q) = 0⟩ :=
    exists_isHomogeneous_map_eq_zero_of_rank_le (L ∘ₗ (aeval ℓ).toLinearMap) _ many large rank_le
      fun Q hQ => ⟨_, form hQ, rfl⟩
  exact ⟨Q, ne, hQ, (form hQ).mem_vanishingIdeal_coneOver_iff.2 (vanish _ (form hQ) zero)⟩
end

-- Lib.Projective.Cone.Uniformization
section
open Filter Set Topology
variable {Γ Y κ : Type} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y] {θ : Y → κ → ℂ} {x : Y}
abbrev projectiveClass := Quotient.mk (MulAction.orbitRel ℂˣ (κ → ℂ))
@[simp] theorem projectiveClass_eq_iff {v w : κ → ℂ} :
    projectiveClass v = projectiveClass w ↔ Proportional v w :=
  eq_comm.trans Units.mk_eq_mk_iff
omit [TopologicalSpace Y] in
theorem coneOver_eq_preimage (N : Set Y) :
    coneOver θ N = projectiveClass ⁻¹' (projectiveClass ∘ θ '' N) := by
  simp [Set.ext_iff, coneOver]
variable (Γ θ) in
structure IsUniformization : Prop where
  continuous_θ : Continuous θ
  ne_zero : ∀ x, θ x ≠ 0
  isQuotientCoveringMap : IsQuotientCoveringMap (rangeFactorization (projectiveClass ∘ θ)) Γ
namespace IsUniformization
theorem isQuotientMap_of_isSemiproperAt (continuous : Continuous θ)
    (proper : ∀ x, IsSemiproperAt θ univ (θ x)) : IsQuotientMap (rangeFactorization (projectiveClass ∘ θ)) := by
  have onto : ((rangeFactorization (projectiveClass ∘ θ))).Surjective := rangeFactorization_surjective
  have continuous_π : Continuous (rangeFactorization (projectiveClass ∘ θ)) := (continuous_quot_mk.comp continuous).rangeFactorization
  refine isQuotientMap_iff_isClosed.2 ⟨onto, fun V => ⟨(·.preimage continuous_π), fun closed => ?_⟩⟩
  refine isClosed_of_closure_subset (onto.forall.2 fun x mem => ?_)
  set C := (rangeFactorization (projectiveClass ∘ θ)) ⁻¹' V
  have near : θ x ∈ closure (coneOver θ C) := by
    rw [coneOver_eq_preimage, ← coe_comp_rangeFactorization (_ ∘ θ), image_comp,
      onto.image_preimage]
    exact isOpenMap_quotient_mk'_mul.preimage_closure_subset_closure_preimage
      (closure_subtype.1 mem)
  have saturated {p q} (hp : p ∈ C) (same : Proportional (θ q) (θ p)) : q ∈ C := by
    rwa [mem_preimage, show (rangeFactorization (projectiveClass ∘ θ)) q = (rangeFactorization (projectiveClass ∘ θ)) p by simpa [Subtype.ext_iff]]
  have on_C : IsSemiproperAt θ C (θ x) := by
    obtain ⟨ne, K, -, compact, over_K⟩ := proper x
    refine ⟨ne, K ∩ C, inter_subset_right, compact.inter_right closed, ?_⟩
    filter_upwards [over_K] with v over_K p hp line
    obtain ⟨q, hq, same⟩ := over_K p trivial line
    exact ⟨q, ⟨hq, saturated hp same⟩, same⟩
  obtain ⟨p, hp, same⟩ := on_C.mem_coneOver_of_mem_closure continuous.continuousOn
    (fun p _ => (proper p).point_ne_zero) near
  exact saturated hp same.symm
theorem of_isSemiproperAt [ContinuousConstSMul Γ Y] (continuous : Continuous θ)
    (proper : ∀ x, IsSemiproperAt θ univ (θ x))
    (injective : ∀ x, ∀ᶠ p in 𝓝 x ×ˢ 𝓝 x, Proportional (θ p.1) (θ p.2) → p.1 = p.2)
    (fibres : ∀ x x', Proportional (θ x) (θ x') ↔ ∃ γ : Γ, x' = γ • x)
    (free : ∀ (x : Y) (γ : Γ), γ • x = x → γ = 1) : IsUniformization Γ θ := by
  have disjoint (x : Y) : ∃ V ∈ 𝓝 x, ∀ γ : Γ, ((γ • ·) '' V ∩ V).Nonempty → γ = 1 := by
    obtain ⟨V, hV, on_V⟩ := mem_prod_self_iff.1 (injective x)
    refine ⟨V, hV, fun γ ⟨_, ⟨y, hy, rfl⟩, hγy⟩ => free y γ ?_⟩
    exact (on_V (mk_mem_prod hy hγy) ((fibres ..).2 ⟨γ, rfl⟩)).symm
  have orbits {x x'} : (rangeFactorization (projectiveClass ∘ θ)) x = (rangeFactorization (projectiveClass ∘ θ)) x' ↔ x ∈ MulAction.orbit Γ x' := eq_comm.trans <| by
    simp [Subtype.ext_iff, fibres, MulAction.mem_orbit_iff, eq_comm (a := x)]
  exact ⟨continuous, (proper · |>.point_ne_zero),
    isQuotientMap_of_isSemiproperAt continuous proper, ‹_›, orbits, disjoint⟩
variable (h : IsUniformization Γ θ)
include h
theorem proportional_iff (x x') : Proportional (θ x) (θ x') ↔ ∃ γ : Γ, x' = γ • x := by
  simpa [Subtype.ext_iff, MulAction.mem_orbit_iff, eq_comm (a := x')] using
    eq_comm.trans h.isQuotientCoveringMap.apply_eq_iff_mem_orbit
theorem eventually_mem_coneOver (x w) (hw : Proportional (θ x) w) (N) (hN : N ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 w, v ∈ coneOver θ univ → v ∈ coneOver θ N := by
  have image : projectiveClass ∘ θ '' N ∈ 𝓝[range (projectiveClass ∘ θ)] ((rangeFactorization (projectiveClass ∘ θ)) x).1 := by
    rw [← map_nhds_subtype_val, ← h.isQuotientCoveringMap.isOpenQuotientMap.map_nhds_eq]
    exact image_mem_map (m := projectiveClass ∘ θ) hN
  suffices coneOver θ N ∈ 𝓝[coneOver θ univ] w from eventually_nhdsWithin_iff.1 this
  rw [coneOver_eq_preimage, coneOver_eq_preimage, image_univ]
  exact continuous_quot_mk.continuousWithinAt.preimage_mem_nhdsWithin'' image
    (projectiveClass_eq_iff.2 hw)
theorem eq_of_proportional {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {f g : Z → Y}
    (hf : Continuous f) (hg : Continuous g) (same : ∀ z, Proportional (θ (f z)) (θ (g z))) {z₀}
    (start : f z₀ = g z₀) : f = g :=
  h.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq hf hg
    (by simpa [funext_iff, Subtype.ext_iff]) z₀ start
theorem exists_continuousOn_lift {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : Set Z} (hΩ : Convex ℝ Ω) {g : Z → κ → ℂ} (hg : ContinuousOn (projectiveClass ∘ g) Ω)
    (above : ∀ z ∈ Ω, g z ∈ coneOver θ univ)
    {z₀} (mem : z₀ ∈ Ω) (start : Proportional (θ x) (g z₀)) :
    ∃ f : Z → Y, ContinuousOn f Ω ∧ (∀ z ∈ Ω, Proportional (θ (f z)) (g z)) ∧ f z₀ = x := by
  have : Nonempty Y := ⟨x⟩
  have point (z) (hz : z ∈ Ω) : ∃ c : range (projectiveClass ∘ θ), c = projectiveClass (g z) := by
    simpa [coneOver] using above z hz
  choose! c hc using point
  have continuous : ContinuousOn c Ω := IsInducing.subtypeVal.continuousOn_iff.2 (hg.congr hc)
  have same {y z} (hz : z ∈ Ω) : (rangeFactorization (projectiveClass ∘ θ)) y = c z ↔ Proportional (θ y) (g z) := by
    simp [Subtype.ext_iff, hc z hz]
  simpa +contextual only [same] using
    h.isQuotientCoveringMap.isCoveringMap.isCoveringMapOn.exists_continuousOn_lift hΩ continuous
      (mapsTo_univ ..) mem ((same mem).2 start)
theorem exists_equivariant_lift {H Z : Type*} [Group H] [TopologicalSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] [MulAction H Z] [ContinuousConstSMul H Z]
    {g : Z → κ → ℂ} (hg : Continuous g) (invariant : ∀ (γ : H) z, g (γ • z) = g z)
    (above : ∀ z, g z ∈ coneOver θ univ) {z₀} (start : Proportional (θ x) (g z₀)) :
    ∃ (F : C(Z, Y)) (ρ : H →* Γ), F z₀ = x ∧ (∀ γ z, F (γ • z) = ρ γ • F z) ∧
      ∀ z, Proportional (θ (F z)) (g z) := by
  let point (z) : range (projectiveClass ∘ θ) :=
    ⟨projectiveClass (g z), by simpa [coneOver] using above z⟩
  have continuous : Continuous point := (continuous_quot_mk.comp hg).subtype_mk _
  obtain ⟨F, ρ, through, lifts, moves⟩ := h.isQuotientCoveringMap.exists_equivariant_lift
    (H := H) ⟨_, continuous⟩ (by simp [point, invariant]) (by simpa [point, Subtype.ext_iff])
  exact ⟨F, ρ, through, moves, by simpa [point, funext_iff, Subtype.ext_iff] using lifts⟩
end IsUniformization
end

-- Lib.Complex.Germ.Curve
section
open Filter FunctionField IntermediateField LaurentSeries MvPolynomial Set Topology
section
namespace meromorphicGerms
end meromorphicGerms
open meromorphicGerms
variable {k L μ : Type} [Field k] [Countable k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype μ]
theorem meromorphicGerms.exists_algHom_one_le_orderTop [Algebra.EssFiniteType k L] {w : μ → L} (ne : w ≠ 0)
    {U : ValuationSubring L} (hU : U.IsOver k) (lt : ∀ j, U.valuation (w j) < 1) :
    ∃ φ : L →ₐ[k] meromorphicGerms, ∀ j, (1 : ℤ) ≤ (φ (w j)).val.orderTop := by
  obtain ⟨l, ne, largest⟩ := exists_ne_zero_forall_map_le U.valuation ne
  have pole : (w l)⁻¹ ∉ U := by simpa [ne] using U.mem_nonunits_iff_or.1 (lt l)
  obtain ⟨O, hO, regular : range (w · / w l) ⊆ O, pole : (w l)⁻¹ ∉ O⟩ :=
    exists_isDivisorial_notMem hU pole (finite_range _)
      (range_subset_iff.2 fun j ↦ U.div_mem_of_valuation_le (largest j))
  obtain ⟨φ, rfl : holomorphic.comap _ = O, -⟩ := exists_comap_holomorphic_eq_of_isDivisorial hO
  have vanishes : place.1 (φ (w l)) < 1 := by
    simpa [place.mem_ring_iff, one_lt_inv_iff₀, zero_lt_iff, ne] using pole
  refine ⟨φ, fun j ↦ (isExpansionAlong_val.valuation_lt_exp_iff (N := 0)).1 ?_⟩
  have holomorphic : place.1 (φ (w j / w l)) ≤ 1 := regular ⟨j, rfl⟩
  simpa [ne] using (mul_le_of_le_one_left' holomorphic).trans_lt vanishes
theorem SpecializesOver.exists_analyticAt {z : μ → L} {a : μ → k}
    (below : SpecializesOver k z a) (ne : z ≠ algebraMap k L ∘ a) :
    ∃ γ : ℂ → μ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = algebraMap k ℂ ∘ a ∧
      ∀ Q : MvPolynomial μ k, MvPolynomial.aeval z Q = 0 ↔ ∀ᶠ s in 𝓝 0, MvPolynomial.aeval (γ s) Q = 0 := by
  let K := adjoin k (range z)
  let x (j) : K := ⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have same (Q : MvPolynomial μ k) : MvPolynomial.aeval z Q = 0 ↔ MvPolynomial.aeval x Q = 0 :=
    aeval_algebraMap_eq_zero_iff_of_injective L (x := x) Subtype.val_injective
  have := RingHom.ker_isPrime (eval a)
  obtain ⟨U, centre : ∀ Q, MvPolynomial.aeval x Q ∈ U ∧ (U.valuation (MvPolynomial.aeval x Q) < 1 ↔ eval a Q = 0)⟩ :=
    (RingHom.ker (eval a)).exists_valuationSubring_lt_one_iff (MvPolynomial.aeval x).toRingHom
      fun Q root ↦ below Q ((same Q).2 root)
  let w (j) := MvPolynomial.aeval x (X j - C (a j))
  obtain ⟨φ, vanishes⟩ := exists_algHom_one_le_orderTop (w := w)
    (by simpa [w, funext_iff, sub_eq_zero, Subtype.ext_iff] using! ne)
    (fun c : k ↦ by simpa using (centre (C c)).1)
    fun j ↦ (centre _).2.mpr (by simp)
  let η (j) := φ (w j)
  let γ (s j) := algebraMap k ℂ (a j) + (η j).val.eval s
  have arc (j) : (φ (x j)).val.HasSumNearZero (γ · j) := by
    simpa [γ, η, w, IsScalarTower.algebraMap_apply k ℂ meromorphicGerms] using
      (hasSumNearZero_const (algebraMap k ℂ (a j))).add (hasSumNearZero_val (η j))
  have analytic (j) : AnalyticAt ℂ (γ · j) 0 := analyticAt_const.add
    ((hasSumNearZero_val (η j)).analyticAt_eval (zero_le_one.trans (vanishes j)))
  have start : γ 0 = algebraMap k ℂ ∘ a :=
    funext fun j ↦ by simp [γ, η, le_orderTop_iff.1 (vanishes j)]
  refine ⟨γ, .pi analytic, start, fun Q ↦ ?_⟩
  have value : (φ (MvPolynomial.aeval x Q)).val.HasSumNearZero fun s ↦ MvPolynomial.aeval (γ s) Q := by
    simpa only [← comp_aeval_apply] using hasSumNearZero_aeval arc Q
  have punctured : (∀ᶠ s in 𝓝[≠] 0, MvPolynomial.aeval (γ s) Q = 0) ↔ MvPolynomial.aeval z Q = 0 := by
    rw [← value.eq_zero_iff, ZeroMemClass.coe_eq_zero, map_eq_zero φ, same]
  rw [← nhdsNE_sup_pure, eventually_sup, punctured]
  simpa [start, aeval_algebraMap_apply] using below Q
end
end

-- Lib.Theta.LineBundle.ZeroClosure
section
open AddSubgroup Function Matrix Heisenberg
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {Γ : AddSubgroup (κ → ℝ)}
namespace Heisenberg
variable (j E Γ) in
def boundedDegreeZariskiClosure : AddSubgroup (κ → ℝ) where
  carrier := {z | ∀ χ, ∀ f ∈ thetaFunctions j E χ, (∀ x ∈ Γ, f x = 0) → f z = 0}
  zero_mem' _ _ _ zero := zero 0 Γ.zero_mem; add_mem' {z z'} hz hz' _ f hf zero := by
    have shifted (x) (hx : x ∈ Γ) : f (z' + x) = 0 := by
      simpa [add_comm] using hz' _ _ (twistedTranslation_mem hf x)
        fun y hy => by simp [zero _ (add_mem hx hy)]
    simpa [add_comm] using hz _ _ (twistedTranslation_mem hf z') (by simpa)
  neg_mem' {z} hz _ f hf zero :=
    hz _ _ (comp_neg_mem_thetaFunctions hf) fun x hx => zero _ (neg_mem hx)
theorem le_boundedDegreeZariskiClosure :
    Γ ≤ boundedDegreeZariskiClosure j E Γ := fun x hx _ _ _ zero => zero x hx
theorem boundedDegreeZariskiClosure_le_of_le {Γ'} (le : Γ' ≤ boundedDegreeZariskiClosure j E Γ) :
    boundedDegreeZariskiClosure j E Γ' ≤ boundedDegreeZariskiClosure j E Γ :=
  fun _ hz χ f hf zero => hz χ f hf fun _ hx => le hx χ f hf zero
theorem intVectors_le_boundedDegreeZariskiClosure :
    intVectors κ ≤ boundedDegreeZariskiClosure j E Γ := by
  rintro _ ⟨l, rfl⟩ _ f hf zero
  simpa [zero 0 Γ.zero_mem] using! isPeriodic_norm hf l 0
theorem exists_eq_torusKer_of_boundedDegreeZariskiClosure_le
    (cut : ⨅ E, boundedDegreeZariskiClosure j E Γ ≤ Γ) :
    ∃ (m : ℕ) (ψ : Matrix (Fin m) _ ℤ) (j₀ : _), Γ = ψ.torusKer ∧
      IsComplexTorusHom j j₀ ψ ∧ (ψᵀ.map ((↑) : ℤ → ℝ)).mulVec.Injective := by
  have closed : IsClosed (Γ : Set (κ → ℝ)) := isClosed_of_closure_subset fun z hz =>
    cut <| mem_iInf.2 fun _ _ f hf (zero : Set.EqOn f 0 Γ) =>
      zero.closure hf.1.continuous continuous_zero hz
  obtain ⟨m, ψ, independent, rfl⟩ := Γ.exists_eq_torusKer closed <|
    (le_iInf fun _ => intVectors_le_boundedDegreeZariskiClosure).trans cut
  let R := ψ.map ((↑) : ℤ → ℝ)
  have complex (x : _ → ℝ) (hx : R *ᵥ x = 0) : R *ᵥ j *ᵥ x ∈ intVectors _ :=
    cut <| mem_iInf.2 fun _ _ f hf zero => by
      simpa using hf.1.apply_add_mulVec_eq_zero (y := 0) fun s => zero _ (by simp [R, hx])
  obtain ⟨s, inverse : R * s = 1⟩ := mulVec_surjective_iff_exists_right_inverse.1
    independent.mulVec_surjective
  have descends : R * j * s * R - R * j = 0 := eq_zero_of_forall_mulVec_mem_intVectors fun x => by
    simpa only [sub_mulVec, mulVec_sub, ← mulVec_mulVec] using
      complex (s *ᵥ R *ᵥ x - x) (by simp [mulVec_sub, ← Matrix.mul_assoc, inverse])
  exact ⟨m, ψ, R * j * s, rfl, sub_eq_zero.1 descends, mulVec_injective_iff.2 independent⟩
end Heisenberg
open QuotientAddGroup in
theorem AddMonoidHom.exists_isComplexTorusHom_of_graph
    (s : (κ → ℝ) ⧸ intVectors κ →+ (κ' → ℝ) ⧸ intVectors κ')
    (lines : ∀ w : κ' → ℝ,
      (∀ F χ, ∀ f ∈ thetaFunctions (fromBlocks j 0 0 j') F χ,
        (∀ z : κ ⊕ κ' → ℝ, s ↑(z ∘ Sum.inl) = ↑(z ∘ Sum.inr) → f z = 0) →
          ∀ t : ℝ, f (0 ⊕ᵥ t • w) = 0) →
      w = 0) :
    ∃ φ : Matrix κ' κ ℤ, IsComplexTorusHom j j' φ ∧ ∀ x : κ → ℝ, s x = ↑(φ.map (↑) *ᵥ x) := by
  classical
  let proj {μ : Type} (i : μ → κ ⊕ κ') :=
    (QuotientAddGroup.mk' (intVectors μ)).comp (LinearMap.funLeft ℝ ℝ i).toAddMonoidHom
  let Γ := (s.comp (proj .inl)).eqLocus (proj .inr)
  let Z := ⨅ F, boundedDegreeZariskiClosure (fromBlocks j 0 0 j') F Γ
  obtain ⟨m, ψ, j₀, eq, hψ, -⟩ := exists_eq_torusKer_of_boundedDegreeZariskiClosure_le (Γ := Z)
    (iInf_mono fun F => boundedDegreeZariskiClosure_le_of_le (iInf_le _ F))
  obtain ⟨A, B, rfl⟩ : ∃ A B, ψ = fromCols A B := ⟨_, _, (fromCols_toCols ψ).symm⟩
  have ⟨hA, hB⟩ : IsComplexTorusHom j j₀ A ∧ IsComplexTorusHom j' j₀ B := by
    simpa [IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks, fromCols_ext_iff] using hψ
  have mem_iff (x y) : x ⊕ᵥ y ∈ Z ↔ A.map (↑) *ᵥ x + B.map (↑) *ᵥ y ∈ intVectors _ := by
    simpa [fromCols_map] using! SetLike.ext_iff.1 eq (x ⊕ᵥ y)
  have relation {x : κ → ℝ} {y : κ' → ℝ} (image : s x = y) :
      A.map (↑) *ᵥ x + B.map (↑) *ᵥ y ∈ intVectors _ :=
    (mem_iff x y).1 (mem_iInf.2 fun _ => le_boundedDegreeZariskiClosure image)
  have injective : Injective (B.map ((↑) : ℤ → ℝ)).mulVec := by
    refine (injective_iff_map_eq_zero (mulVecLin _)).2 fun w (kills : _ *ᵥ w = 0) =>
      lines w fun F χ f hf zero t => mem_iInf.1 ((mem_iff 0 (t • w)).2 ?_) F χ f hf zero
    simp [mulVec_smul, kills, -AddMonoidHom.mem_range]
  obtain ⟨k, _, C, inverse : C * B = k • 1⟩ := exists_mul_eq_smul_one_of_injective injective
  have multiple (x : κ → ℝ) : s ↑(k • x) = ↑((-(C * A)).map (↑) *ᵥ x) := by
    obtain ⟨y, image⟩ := mk_surjective (s x)
    rw [mk_nsmul, map_nsmul, ← image, ← mk_nsmul, eq_iff_sub_mem]
    simpa [mulVec_add, Matrix.map_neg, neg_mulVec, ← map_mul_intCast, inverse, Matrix.map_natCast, add_comm] using! mulVec_mem_intVectors C (relation image.symm)
  let Φ := (k : ℝ)⁻¹ • (-(C * A)).map ((↑) : ℤ → ℝ)
  have graph : ∀ x : κ → ℝ, s x = ↑(Φ *ᵥ x) := (nsmul_surjective k).forall.2 fun x => by
    rw [multiple, smul_mulVec, mulVec_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (NeZero.ne _)]
  obtain ⟨φ, φ_eq : φ.map (↑) = Φ⟩ := exists_intCast_eq_of_mulVec_mem_intVectors fun l hl => by
    rw [← eq_zero_iff, ← graph, (eq_zero_iff l).2 hl, map_zero]
  rw [← φ_eq] at graph
  have sum : (A.map (↑) + (B * φ).map (↑) : Matrix _ _ ℝ) = 0 :=
    eq_zero_of_forall_mulVec_mem_intVectors fun x => by
      simpa only [add_mulVec, map_mul_intCast, mulVec_mulVec] using relation (graph x)
  exact ⟨φ, hB.of_mul_left injective
    (by simpa [IsComplexTorusHom, eq_neg_of_add_eq_zero_right sum] using hA), graph⟩
end

-- Lib.Theta.NullCone.Immersion
section
open Complex Matrix
open scoped Real Matrix.Norms.Frobenius
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable (M) in
theorem RiemannDomain.Holomorphic.thetaNull {X σ : Type} [TopologicalSpace X] [Fintype σ]
    {p : RiemannDomain X (σ → ℂ)} {τ : X → SiegelSpace ι}
    (hτ : p.Holomorphic (fun x ↦ (τ x).coord)) :
    p.Holomorphic (fun x ↦ (τ x).thetaNull M) := by
  simpa using hτ.comp_left fun x ↦ (τ x).analyticAt_thetaNull (M := M)
variable (M) in
def SiegelSpace.thetaNullWedge (τ : SiegelSpace ι) : (Sym2 ι → ℂ) →ₗ[ℂ] ThetaChar ι M × ThetaChar ι M → ℂ :=
  wedge (τ.thetaNull M) ∘ₗ τ.thetaNullDeriv M
open MvPolynomial (X) in
theorem SiegelSpace.hasDerivAt_sum_mul_wronskian (τ : SiegelSpace ι) (B : Sym2 ι → ℂ) (a b : ThetaChar ι M) :
    HasDerivAt (fun t : ℝ ↦ ∑ j, (ofSym2 B * τ.wronskian M (t • Pi.single (.inr j) 1)) j (a, b))
      (4 * π * I * τ.thetaNullWedge M B (a, b)) 0 := by
  let T (P : MvPolynomial ι ℂ) (c : ThetaChar ι M) := τ.weightedTheta P c.toReal
  have line (P c j) :
      HasDerivAt (fun t : ℝ ↦ T P c ((t : ℂ) • Pi.single j 1)) (2 * π * I * T (X j * P) c 0) 0 := by
    simpa using (τ.hasDerivAt_weightedTheta_line P c.toReal 0 j).comp_ofReal (z := 0)
  let first (j c) := T (X j) c 0
  let second (j l c) := T (X j * X l) c 0
  have entry (j l) : HasDerivAt (fun t : ℝ ↦ τ.wronskian M (t • Pi.single (.inr j) 1) l (a, b))
      ((2 * π * I) ^ 2 *
        (wedge (first j) (first l) (a, b) + wedge (τ.thetaNull M) (second j l) (a, b))) 0 := by
    convert (((line 1 a j).fun_mul (line (X l) b j)).fun_sub
      ((line 1 b j).fun_mul (line (X l) a j))).const_mul (2 * π * I) using 1
    · simp [wronskian, wedge_apply, unitaryThetaVector, unitaryTheta, unitaryFactor, fderiv_theta,
        periodMap_single, T, dotProduct, Pi.single_apply, mul_sub, mul_left_comm, theta]
    · simp [wedge_apply, first, second, T, thetaNull]
      ring
  have cancel : ∑ j, ∑ l, B s(j, l) * wedge (first j) (first l) (a, b) = 0 := by
    refine CharZero.neg_eq_self_iff.1 (.trans ?_ Finset.sum_comm)
    simp [← Finset.sum_neg_distrib, ← mul_neg, wedge_apply, Sym2.eq_swap, mul_comm]
  have heat : π * I * ∑ j, ∑ l, B s(j, l) * wedge (τ.thetaNull M) (second j l) (a, b) =
      τ.thetaNullWedge M B (a, b) := by
    simp [thetaNullWedge, wedge_apply, thetaNullDeriv_apply, second, T, mul_sub, Finset.mul_sum,
      mul_left_comm]
  refine .congr_deriv (.fun_sum fun j _ ↦ .fun_sum fun l _ ↦ (entry j l).const_mul (B s(j, l))) ?_
  simp only [mul_left_comm (B _), mul_add (B _), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cancel, ← heat]
  ring
theorem SiegelSpace.norm_wronskian_mul_mul_le {N : ℕ} [NeZero N] (dvd : 2 * N ∣ M) (τ : SiegelSpace ι) (x B)
    (p q : ThetaChar ι N × ThetaChar ι N) :
    ‖((τ.wronskian N x)ᵀ * ofSym2 B * τ.wronskian N x) p q‖ ≤
      4 ^ Fintype.card ι * (τ.thetaMax * τ.thetaMax * (4 * π * ‖τ.thetaNullWedge M B‖)) := by
  obtain ⟨k, e, riemann⟩ := τ.riemann_relation_wronskian ((even_two_mul N).trans_dvd dvd)
    (c := fun i ↦ (![p.1, p.2, q.1, q.2] i).raiseLevel M)
    (by simp [ThetaChar.parity_raiseLevel dvd])
  let y (j : ι) : ι ⊕ ι → ℝ := Pi.single (.inr j) 1
  let Θ := τ.unitaryThetaVector N
  set W := τ.wronskian N x
  let A (η) := thetaRootOfUnity M ^ k η * (τ.unitaryThetaVector M (x + x) (e η 0) *
    τ.thetaNull M (e η 1))
  let f (t : ℝ) (j) := 2 ^ Fintype.card ι * (Θ (x + t • y j) p.1 * Θ (x - t • y j) p.2) *
    (ofSym2 B * W) j q
  have relation (t j) :
      f t j = ∑ η, A η * (ofSym2 B * τ.wronskian M (t • y j)) j (e η 2, e η 3) := by
    simpa [vecMul, τ.unitaryThetaVector_raiseLevel, τ.wronskian_raiseLevel,
      dvd_of_mul_left_dvd dvd] using! riemann x (t • y j) x (ofSym2 B j)
  let D : ℂ := -2 ^ Fintype.card ι
  have left : HasDerivAt (fun t ↦ ∑ j, f t j) (D * (Wᵀ * ofSym2 B * W) p q) 0 := by
    refine .congr_deriv
      (.fun_sum fun j _ ↦ ((τ.hasDerivAt_add_mul_sub ..).const_mul _).mul_const _) ?_
    simp [y, D, periodMap_single, Matrix.mul_assoc, Matrix.mul_apply (M := Wᵀ), Finset.mul_sum,
      mul_assoc, W]
  have right : HasDerivAt (fun t ↦ ∑ j, f t j)
      (∑ η, A η * (4 * π * I * τ.thetaNullWedge M B (e η 2, e η 3))) 0 := by
    simp only [relation, Finset.sum_comm (γ := ι), ← Finset.mul_sum]
    exact .fun_sum fun η _ ↦ (τ.hasDerivAt_sum_mul_wronskian ..).const_mul _
  have pos := τ.thetaMax_pos
  have A_le (η) : ‖A η‖ ≤ τ.thetaMax * τ.thetaMax := by
    have root : ‖thetaRootOfUnity M‖ = 1 := apply_thetaRootOfUnity (NormedField.toAbsoluteValue ℂ)
    simp only [A, norm_mul, norm_pow, root, norm_unitaryThetaVector_apply, thetaNull]
    grw [τ.norm_theta_le_thetaMax, τ.norm_theta_le_thetaMax, one_pow, one_mul]
  calc _ ≤ ‖D * (Wᵀ * ofSym2 B * W) p q‖ := by
        simpa [D] using le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
    _ = ‖∑ η, A η * (4 * π * I * τ.thetaNullWedge M B (e η 2, e η 3))‖ := by rw [left.unique right]
    _ ≤ ∑ _η : ThetaChar ι 2, τ.thetaMax * τ.thetaMax * (4 * π * ‖τ.thetaNullWedge M B‖) := by
        refine norm_sum_le_of_le _ fun η _ ↦ norm_mul_le_of_le (A_le η) ?_
        simpa [abs_of_pos Real.pi_pos, Real.pi_pos] using norm_le_pi_norm _ (e η 2, e η 3)
    _ = _ := by simp [← two_mul, pow_mul]
theorem SiegelSpace.exists_norm_bergmanCoord_le {N : ℕ} [NeZero N] (even : Even N) (dvd : 2 * N ∣ M) :
    ∃ C ≥ 0, ∀ (τ : SiegelSpace ι) B, ‖τ.bergmanCoord B‖ ≤
      C * Real.exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) N) ^ 4 / τ.thetaMax ^ 2 * ‖τ.thetaNullWedge M B‖ := by
  let n := Fintype.card (ThetaChar ι N)
  refine ⟨Fintype.card ι * n ^ 2 * 4 ^ Fintype.card ι * (4 * π), by positivity, fun τ B ↦ ?_⟩
  let ρ := τ.sqrtIm⁻¹
  obtain ⟨x, large⟩ : ∃ x, ∀ z, ‖z ᵥ* ρ‖ * ‖τ.unitaryThetaVector N x‖ ^ 2 ≤
      n * ‖z ᵥ* τ.wronskian N x‖ := τ.exists_norm_le_norm_vecMul_wronskian N
  have pos := τ.thetaMax_pos
  set Λ := Real.exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) N)
  have lower : τ.thetaMax / Λ ≤ ‖τ.unitaryThetaVector N x‖ :=
    (div_le_iff₀' (Real.exp_pos _)).2 (τ.thetaMax_le_exp_localHeightError_mul even x)
  set W := τ.wronskian N x
  let C := n / (τ.thetaMax / Λ) ^ 2
  have vector_le {z : ι → ℂ} {K} (le : ∀ p, ‖(z ᵥ* W) p‖ ≤ K) (i) :
      ‖(z ᵥ* ρ) i‖ ≤ C * K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    grw [norm_le_pi_norm, lower, large, (pi_norm_le_iff_of_nonempty _).2 le]
  let K := 4 ^ Fintype.card ι * (τ.thetaMax * τ.thetaMax * (4 * π * ‖τ.thetaNullWedge M B‖))
  have value_le (p q) : ‖(Wᵀ * ofSym2 B * W) p q‖ ≤ K := norm_wronskian_mul_mul_le dvd τ x B p q
  have row_le (p i) : ‖(Wᵀ * ofSym2 B * ρ) p i‖ ≤ C * K := vector_le (value_le p) i
  have symm : Wᵀ * ofSym2 B * ρ = (ρ * ofSym2 B * W)ᵀ := by
    simp [ρ, transpose_nonsing_inv, (isSymm_ofSym2 B).eq, Matrix.mul_assoc]
  rw [symm] at row_le
  have entry_le (i j) : ‖τ.bergmanCoord B i j‖ ≤ C * (C * K) := vector_le (row_le · i) j
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖τ.bergmanCoord B‖ ^ 2
    _ ≤ ∑ _i : ι, ∑ _j : ι, (C * (C * K)) ^ 2 := by grw [frobenius_norm_sq_eq_sum, entry_le]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C, K]
      field
theorem SiegelSpace.isProjectiveImmersionAt_thetaNull (dvd : 4 ∣ M) (τ : SiegelSpace ι) :
    IsProjectiveImmersionAt (fun s ↦ (coord.invFun s).thetaNull M) τ.coord := by
  have ne_zero : τ.thetaNull M ≠ 0 := τ.thetaNull_ne_zero_of_even (by grind)
  refine ⟨τ.analyticAt_thetaNull, by simpa using ne_zero, fun B radial ↦ ?_⟩
  obtain ⟨μ, radial⟩ := Submodule.mem_span_singleton.1 radial
  have forms : τ.thetaNullWedge M B = 0 := by
    simp [thetaNullWedge, thetaNullDeriv, ← radial]
  obtain ⟨C, -, le⟩ := exists_norm_bergmanCoord_le (ι := ι) even_two dvd
  have length : ‖τ.bergmanCoord B‖ ≤ 0 := by simpa [forms] using le τ B
  exact τ.bergmanCoord_injective (by simpa using length)
end
end
end
