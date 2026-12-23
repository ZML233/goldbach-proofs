import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S05Dickson
import Conjectures.PaperProblems.SerreTorsionUniform.S46Hyperplanes
import Conjectures.PaperProblems.SerreTorsionUniform.S48LeadingValue

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Intersection.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Real Modular NumberField IsDedekindDomain
open scoped Matrix.Module LinearAlgebra.Projectivization

namespace Serre

def HasCommonMultipleOfHeightLE (M : ℕ) (Y : ValuationSubring ℂ → Set ℂ) (a : ℝ) : Prop :=
  ∃ η ≠ 0, IsIntegral ℚ η ∧ absLogHeight₁ η ≤ a ∧
    ∀ ⦃O : ValuationSubring ℂ⦄, O.valuation M = 1 → ∀ ⦃s : Finset ℂ⦄, ↑s ⊆ Y O →
      O.valuation η ≤ ∏ y ∈ s, O.valuation y

theorem HasCommonMultipleOfHeightLE.mono {M Y a b} (h : HasCommonMultipleOfHeightLE M Y a)
    (le : a ≤ b) : HasCommonMultipleOfHeightLE M Y b :=
  have ⟨η, ne_zero, algebraic, height_le, divides⟩ := h
  ⟨η, ne_zero, algebraic, height_le.trans le, divides⟩

theorem HasCommonMultipleOfHeightLE.of_pow {M e : ℕ} {Y} {ξ : ℂ} (he : e ≠ 0) (ne_zero : ξ ≠ 0)
    (algebraic : IsIntegral ℚ ξ) (divides : ∀ O : ValuationSubring ℂ, O.valuation M = 1 →
      ∀ s : Finset ℂ, ↑s ⊆ Y O → O.valuation ξ ≤ (∏ y ∈ s, O.valuation y) ^ e) :
    HasCommonMultipleOfHeightLE M Y (absLogHeight₁ ξ / e) := by
  obtain ⟨η, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ξ he.pos
  refine ⟨η, ne_zero_pow he ne_zero, .of_pow he.pos algebraic, by simp [absLogHeight₁_pow, he],
    fun O unit s subset ↦ le_of_pow_le_pow_left₀ he zero_le ?_⟩
  simpa using divides O unit s subset

theorem HasCommonMultipleOfHeightLE.of_cover {M : ℕ} {ι : Type} [Fintype ι] {Y : ι → _} {a : ι → ℝ}
    (h : ∀ i, HasCommonMultipleOfHeightLE M (Y i) (a i)) {Z : ValuationSubring ℂ → Set ℂ}
    (covers : ∀ O, O.valuation M = 1 → ∀ y ∈ Z O, ∃ i, y ∈ Y i O) :
    HasCommonMultipleOfHeightLE M Z (∑ i, a i) := by
  choose η ne_zero algebraic height_le divides using h
  refine ⟨∏ i, η i, Finset.prod_ne_zero_iff.2 fun i _ ↦ ne_zero i, .prod _ fun i _ ↦ algebraic i,
    ?height, fun O unit s subset ↦ ?divides⟩
  case height =>

    lift η to ι → algebraicClosure ℚ ℂ using algebraic
    simp only [← SubmonoidClass.coe_finsetProd, absLogHeight₁_coe] at height_le ⊢
    grw [absLogHeight₁_prod_le, height_le]
  case divides =>

    classical
    rw [map_prod]
    obtain rfl | ⟨y, hy⟩ := s.eq_empty_or_nonempty
    · exact Finset.prod_le_one fun i _ ↦ divides i unit (s := ∅) (by simp)
    have : Nonempty ι := (covers O unit y (subset hy)).nonempty
    choose! index mem using covers O unit
    rw [← s.prod_fiberwise index]
    exact Finset.prod_le_prod fun i _ ↦ divides i unit fun y hy ↦ by grind

variable {p : ℕ} [Fact p.Prime]

namespace SmallImagePoint

variable (S : SmallImagePoint p)

noncomputable def isogenousDifferences (Q : S.conjugates) (V : Submodule (ZMod p) (MatMod p))
    (d : ℕ) (O : ValuationSubring ℂ) : Set ℂ :=
  (modularLambda S.P - modularLambda ·) ''
    {R | ∃ X, S.IsCongruentIsogeny Q O X R ∧ X.det ≤ d ∧ reduce p X ∈ V}

open Finset in

theorem exists_carriesLine_mem (Q : S.conjugates) :
    ∃ T : Finset (Submodule (ZMod p) (MatMod p)), #T ≤ 12 ∧ (∀ V ∈ T, CarriesLine V) ∧
      ∀ σ (X : MatMod p), IsGaloisMatrix σ Q S.P X → ∃ V ∈ T, X ∈ V := by

  classical
  obtain ⟨k, _, _, y, card_le⟩ := Dickson.exists_line_orbit_card_le S.not_ker_det_le
  obtain ⟨A, hA⟩ := exists_isGaloisMatrix (S.isConjugate Q).choose_spec p
  let a : GL (Fin 2) (ZMod p) := hA.isUnit.unit
  let V (ℓ : ℙ k (Fin 2 → k)) : Submodule (ZMod p) (MatMod p) :=
    (ℓ.submodule.restrictScalars _).comap (LinearMap.id.smulRight (a • y).rep)
  have carries (ℓ) : CarriesLine (V ℓ) := ⟨k, _, inferInstance, a • y, ℓ, fun _ ↦ id⟩
  have finite : (MulAction.orbit (galoisImage p S.P) y).Finite := Set.finite_range _
  let lines := finite.toFinset
  have few : #(lines) ≤ 12 := by rwa [← Set.ncard_eq_toFinset_card _ finite]
  refine ⟨lines.image V, card_image_le.trans few, by simp [carries], fun σ X hX ↦ ?_⟩
  let x : GL (Fin 2) (ZMod p) := hX.isUnit.unit
  have image : x * a ∈ galoisImage p S.P := ⟨(_, x * a), hA.trans hX, rfl⟩
  have orbit : (x * a) • y ∈ lines := (Set.Finite.mem_toFinset _).2 ⟨⟨x * a, image⟩, rfl⟩
  have carried : x • (a • y).rep ∈ ((x * a) • y).submodule := by
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton]
    exact Projectivization.smul_eq_iff_exists_smul_rep.1 (mul_smul x a y).symm
  exact ⟨V ((x * a) • y), mem_image_of_mem _ orbit, carried⟩

section

variable {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (le_p : (g ^ 2 * d) ^ 2 ≤ p)
include hd hg le_p

theorem hasCommonMultipleOfHeightLE_isogenousDifferences (Q : S.conjugates) {V}
    (carries : CarriesLine V) {W : ℕ} (hW : 1 ≤ W)
    (of_mem : S.IsIsogenous Q → reduce p (S.isogenyGenerator Q) ∈ V →
      g ^ 2 * d ≤ W ^ 2 * S.isogenyDegree Q)
    (of_le : S.IsIsogenous Q → p ≤ S.isogenyDegree Q →
      (g ^ 2 * d) ^ 3 ≤ W ^ 2 * S.isogenyDegree Q) :
    HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q V d)
      (10 ^ 40 * S.referenceHeight * W / g) := by

  set Z := reduce p (S.isogenyGenerator Q)
  obtain ⟨ψ, hψ, contains, orthogonal, parallel⟩ : ∃ ψ ≠ 0, V ≤ (detPairing ψ).ker ∧
      (detPairing ψ Z = 0 → Z ∈ V) ∧ (Z ∈ ZMod p ∙ ψ → Z.det = 0) := exists_orthogonal carries Z
  obtain ⟨F⟩ : Nonempty (BorcherdsInput (g ^ 2 * d) ψ) :=
    nonempty_borcherdsInput (mul_pos (pow_pos hg 2) hd) le_p hψ
  obtain ⟨f, hf⟩ := F.exists_hasHeckeDivisor (S.nonCM_conjugate Q)
  obtain ⟨μ, order_eq, μ_le⟩ : ∃ μ : ℕ, orderAt (f 1) S.P = μ ∧ μ ≤ F.poleOrderBound * W :=
    ENat.le_natCast_iff.1 <| hf.orderAt_le_mul (S.nonCM_conjugate Q) (S.generatesIsogenies Q) hW
      (orthogonal := fun isogeny perp ↦ of_mem isogeny (orthogonal perp))
      (parallel := fun isogeny mem ↦ of_le isogeny (le_isogenyDegree isogeny (parallel mem)))

  obtain ⟨algebraic, height_le : _ ≤ 10 ^ 31 * (μ + F.poleOrderBound) * S.referenceHeight⟩ :=
    S.isIntegral_taylorCoeff_and_height_le Q hf order_eq.ge
  have L_pos := F.L_pos
  refine .mono (.of_pow (e := F.L * g) (by positivity) ?ne_zero algebraic
    fun O unit s subset ↦ ?divides) ?height
  case ne_zero => simp [taylorCoeff_eq_zero_iff (f 1).mdifferentiable S.nonCM, order_eq]
  case height =>

    have order_le : μ + F.poleOrderBound ≤ 10 ^ 9 * F.L * W := by
      rw [BorcherdsInput.poleOrderBound] at μ_le ⊢
      linarith [Nat.le_mul_of_pos_right F.L hW]
    have size_nonneg := S.referenceHeight_nonneg
    calc _ ≤ 10 ^ 31 * (10 ^ 9 * F.L * W : ℕ) * S.referenceHeight / (F.L * g : ℕ) := by
          grw [height_le, ← order_le, Nat.cast_add]
      _ = _ := by push_cast; field
  case divides =>

    refine valuation_taylorCoeff_le S.two_dvd_badModulus (S.valuation_six_mul_badModulus unit)
      (S.jInvariant_mem unit) (S.mem_modularFunctions_of_hasHeckeDivisor Q hf unit) S.nonCM
      order_eq.ge (subset.trans (Set.image_mono ?_))
    rintro R ⟨X, image, det_le, mem⟩
    have deep : (F.L * g : ℕ) ≤ orderAt (f 1) R :=
      hf.mul_le_orderAt image.isIsogeny (contains mem) (by push_cast; gcongr)
    exact ⟨(S.nonCM_conjugate Q).of_isIsogeny image.isIsogeny, image.isCongruent, image.ne, deep⟩

theorem hasCommonMultipleOfHeightLE_congruentDifferences {a : ℝ} (ha : 0 ≤ a)
    (special : ∀ Q, S.HasSmallIsogeny Q → ∀ V, CarriesLine V →
      HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q V d) a) :
    HasCommonMultipleOfHeightLE S.badModulus (S.congruentDifferences d)
      (12 * (Module.finrank ℚ S.lambdaField * (10 ^ 40 * S.referenceHeight / g) +
        S.smallIsogenyCount * a)) := by

  classical
  set c : ℝ := 10 ^ 40 * S.referenceHeight / g
  have c_nonneg : 0 ≤ c := by positivity [S.referenceHeight_nonneg]
  choose T card_le carries covers using S.exists_carriesLine_mem
  let cost (Q) : ℝ := if S.HasSmallIsogeny Q then a else c
  have each (Q V) (carries : CarriesLine V) :
      HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q V d) (cost Q) := by
    by_cases hQ : S.HasSmallIsogeny Q
    · simpa [cost, hQ] using special Q hQ V carries

    have large (isogeny : S.IsIsogenous Q) :
        (g ^ 2 * d) ^ 3 ≤ S.isogenyDegree Q := by
      grw [show 3 ≤ 2 * 2 by norm_num, pow_mul, le_p]
      exact le_of_not_ge fun le ↦ hQ ⟨isogeny, le⟩
    simpa [cost, hQ] using S.hasCommonMultipleOfHeightLE_isogenousDifferences hd hg le_p Q
      carries (W := 1) le_rfl
      (fun isogeny _ ↦ by simpa using (Nat.le_self_pow three_ne_zero _).trans (large isogeny))
      fun isogeny _ ↦ by simpa using large isogeny
  have parts (i : Σ Q, T Q) := each i.1 i.2 (carries _ _ (Finset.coe_mem _))
  refine .mono (.of_cover parts ?cover) ?total
  case cover =>
    rintro O - _ ⟨R, ⟨Q, X, image, det_le⟩, rfl⟩

    obtain ⟨σ, hσ⟩ := image.exists_isGaloisMatrix
    have hX : IsGaloisMatrix σ Q S.P (reduce p X) := hσ.of_dvd S.dvd_badModulus
    obtain ⟨V, hV, mem⟩ := covers Q σ _ hX
    exact ⟨⟨Q, V, hV⟩, R, ⟨X, image, det_le, mem⟩, rfl⟩
  case total =>
    calc _ = ∑ Q, (T Q).card * cost Q := by simp [Fintype.sum_sigma]
      _ ≤ 12 * ∑ Q, cost Q := by grw [card_le, Finset.mul_sum, Nat.cast_ofNat]
      _ = 12 * (Finset.card {Q | ¬S.HasSmallIsogeny Q} * c + S.smallIsogenyCount * a) := by
          simp [cost, Finset.sum_ite, smallIsogenyCount, add_comm]
      _ ≤ _ := by
          grw [Finset.card_le_univ, Fintype.card_coe, S.card_conjugates_le S.map_legendreJ_lambda]

end

end SmallImagePoint

open IntermediateField in

theorem HasCommonMultipleOfHeightLE.primeAverage_le {M : ℕ} [NeZero M] {Y a}
    (multiple : HasCommonMultipleOfHeightLE M Y a)
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (finite : b.HasFiniteSupport) {κ : ℝ} (hκ : 0 ≤ κ)
    (b_le : ∀ w, b w ≤ κ * w.ord (w.p : K))
    (divides : ∀ w (O : ValuationSubring ℂ),
      O.LiesOver w.valuationRing → O.valuation M = 1 →
      0 < b w → ∃ c : K, b w ≤ w.ord c ∧ O.DividesProd (algebraMap K ℂ c) (Y O)) :
    primeAverage b ≤ a + κ * log M := by

  obtain ⟨η, ne_zero, algebraic, height_le, η_le⟩ := multiple
  let L := K⟮η⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional algebraic.tower_top
  have : NumberField L := .of_module_finite K L
  let x : L := AdjoinSimple.gen K η
  have fm : Function.HasFiniteSupport (fun w : HeightOneSpectrum (𝓞 K) => κ * w.ord (M : K)) :=
    (HeightOneSpectrum.hasFiniteSupport_ord (R := 𝓞 K) (M : K)).subset fun _ => mt fun hz => by simp [hz]
  suffices excess_le :
      primeAverage (fun w ↦ b w - κ * w.ord (M : K)) ≤ absLogHeight₁ x by
    rw [primeAverage_sub finite fm, primeAverage_const_mul, primeAverage_ord_natCast,
      ← absLogHeight₁_map L.val] at excess_le
    exact sub_le_iff_le_add.1 (excess_le.trans height_le)
  refine primeAverage_le_absLogHeight₁ (finite.sub fm) fun Q pos ↦ ?_

  set v := Q.under (𝓞 K)
  have good : ¬v.p ∣ M := fun bad ↦ pos.not_ge <| sub_nonpos.2 <| by
    grw [b_le, v.ord_natCast_le_of_dvd (NeZero.ne _) bad]
  simp only [v.ord_natCast_of_not_dvd good, Int.cast_zero, mul_zero, sub_zero] at pos ⊢
  obtain ⟨O, hO⟩ := Q.valuationRing.exists_liesOver (L := ℂ)
  have below : O.LiesOver v.valuationRing := hO.under
  have unit := below.valuation_natCast_eq_one_iff.2 good
  obtain ⟨c, le_ord, s, subset, prod_le⟩ := divides v O below unit pos
  have le : O.valuation η ≤ O.valuation (algebraMap K ℂ c) := (η_le unit subset).trans prod_le
  have c_ne : algebraMap K L c ≠ 0 := by
    rintro zero
    simp [(map_eq_zero _).1 zero, ne_zero] at le
  have ord_le : Q.ord (algebraMap K L c) ≤ Q.ord x :=
    (Valuation.ord_le_ord_iff _ c_ne (Subtype.coe_ne_coe.1 ne_zero)).2
      (hO.comap_isEquiv.le_iff_le.1 le)
  calc Q.asIdeal.ramificationIdx (𝓞 K) * b v ≤ Q.ord (algebraMap K L c) := by
        grw [le_ord, Q.ord_algebraMap, Int.cast_mul, Int.cast_natCast]
    _ ≤ Q.ord x := mod_cast ord_le

end Serre
