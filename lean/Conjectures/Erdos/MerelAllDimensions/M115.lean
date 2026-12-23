import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M112
import Conjectures.Erdos.MerelAllDimensions.M114

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Theta.Height.ArakelovInequality
section
open Matrix NumberField SiegelSpace Size
open FunctionField.CartierBDivisor (hyperplaneDivisor)
variable {K : Type} [Field K] [Algebra AlgebraicNumber K] {𝔠 : Finset AlgebraicNumber} {t : ℕ} {A H : ℝ}
namespace FunctionField.AffineModel
variable {κ : Type} [Fintype κ] {X : AffineModel AlgebraicNumber K κ 𝔠} {z : Specialization K AlgebraicNumber}
variable (X) in
noncomputable def jacobianMinor : (Fin X.n → κ × κ) → K := frameMinor X.x (X.D · ∘ X.x)
theorem jacobianMinor_basisIndex {a : κ} (one : X.x a = 1) :
    X.jacobianMinor (a, X.basisIndex ·) = 1 := by
  have dual (r b) : X.D r (X.x (X.basisIndex b)) = if r = b then 1 else 0 :=
    X.basis.1.partials_apply r b
  exact (congrArg det (Matrix.ext (by simpa [wedge_apply, one]))).trans det_one
theorem exists_regular_jacobianMinor {N : EtaleModel AlgebraicNumber X.parameters}
    {y : κ → N.ring} (y_eq : (y · : _ → K) = X.x) :
    ∃ J : _ → N.ring, (J · : _ → K) = X.jacobianMinor ∧ ∀ x : N.Point,
      frameMinor (x ∘ y) (fun r ↦ N.etale.domain.fderiv ℂ (· ∘ y) x (Pi.single r 1)) =
        x ∘ J := by
  let D := partials AlgebraicNumber N.coord
  have hD : ∀ r a, D r a = X.D r a := N.coe_partials
  have in_field (r) : N.ring.val ∘ D r ∘ y = X.D r ∘ X.x := funext fun c ↦ by simp [hD, ← y_eq]
  have at_point (x : N.Point) (r) :
      N.etale.domain.fderiv ℂ (· ∘ y) x (Pi.single r 1) = x ∘ D r ∘ y := by
    rw [N.fderiv_comp, Fintype.sum_single_smul, one_smul]
  refine ⟨frameMinor y (D · ∘ y), ?_, fun x ↦ ?_⟩
  · exact (frameMinor_map N.ring.val ..).symm.trans (congrArg₂ frameMinor y_eq (funext in_field))
  · simpa only [at_point] using! frameMinor_map x.toRingHom y (D · ∘ y)
theorem IsSmallModel.jacobianMinor_mem (hX : X.IsSmallModel 𝒮 t) (I) :
    X.jacobianMinor I ∈ X.smallFunctions 𝒮 (t + 90) := by
  have absorbs := absorbs_id
  have deriv_mem (r c) : X.D r (X.x c) ∈ X.smallFunctions 𝒮 (t + 30) :=
    X.basis.apply_mem_smallPolyRoots (hX.x_mem c) r
  have entry_mem (r b c) :
      X.x b * X.D r (X.x c) - X.x c * X.D r (X.x b) ∈ X.smallFunctions 𝒮 (t + 77) := by
    (focus have := (hX.x_mem); have := (deriv_mem); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyRoots); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact det_mem_smallPolyRoots (by (focus have := (hX.n_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))) fun r b ↦ entry_mem r (I b).1 (I b).2
theorem IsGenericAtLevel.comp_jacobianMinor (tame : X.IsGenericAtLevel 𝒮 t (t + 1200) z)
    (hom : IsAlgHomOn AlgebraicNumber z z.domain) {v : Fin X.n → κ → AlgebraicNumber}
    (tangent : ∀ r, v r ∈ relationTangentSpace (𝒮 (t + 2)) (z ∘ X.x) 𝔠)
    (dual : ∀ r b, v r (X.basisIndex b) = if r = b then 1 else 0) :
    z ∘ X.jacobianMinor = frameMinor (z ∘ X.x) v := by
  obtain rfl : v = fun r c ↦ z (X.D r (X.x c)) := by
    funext r c
    calc v r c = ∑ b, v r (X.basisIndex b) * z (X.D b (X.x c)) :=
        X.basis.apply_eq_sum_of_mem_relationTangentSpace rfl (fun _ ↦ (tame.mem_domain ·))
          (by simpa [Set.image_image, hom.map_algebraMap] using tangent r) (tame.x_mem c)
      _ = z (X.D r (X.x c)) := by simp [dual]
  let x (c) : z.domain := ⟨X.x c, tame.mem_domain (tame.x_mem c)⟩
  let u (r c) : z.domain :=
    ⟨X.D r (X.x c), tame.mem_domain (X.basis.apply_mem_smallPolyRoots (tame.x_mem c) r)⟩
  have minors : X.jacobianMinor = (↑) ∘ frameMinor x u := frameMinor_map z.domain.subtype x u
  rw [minors]
  exact (frameMinor_map z.toRingHom x u).symm
end FunctionField.AffineModel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M n : ℕ} [NeZero M] {a : ThetaChar ι M}
  (large : largeThetaLevel (Fintype.card ι + n) ∣ M)
include large
namespace FunctionField.AffineModel
variable {X : AffineModel AlgebraicNumber K (ThetaChar ι M) 𝔠} {z : Specialization K AlgebraicNumber}
theorem arakelov_inequality_on_curves (one : X.x a = 1) {N : EtaleModel AlgebraicNumber X.parameters}
    {y : ThetaChar ι M → N.ring}
    (y_eq : (y · : _ → K) = X.x) (cone : ∀ x : N.Point, x ∘ y ∈ thetaNullCone ι M) :
    ((2 * (Fintype.card ι) * (n + 1)) • hyperplaneDivisor AlgebraicNumber X.jacobianMinor -
      (2 * (Fintype.card ι) * (n + 1) * (2 * X.n) + (8 * n + 7)) • hyperplaneDivisor AlgebraicNumber
        X.x).IsNonnegOnMovableCurves := by
  obtain ⟨B⟩ : Nonempty N.Cover := inferInstance
  obtain ⟨τ, hτ, lift⟩ := B.p.exists_proportional_thetaNull
    ((largeThetaLevel_dvd_of_le le_self_add).trans large) (B.holomorphic_comp y) fun _ ↦ cone _
  have y_one : y a = 1 := Subtype.ext ((congrFun y_eq a).trans one)
  obtain ⟨c, hc, c_ne, eq_smul : ∀ x, (τ x).thetaNull M = c x • B x ∘ y⟩ :=
    (hτ.thetaNull M).exists_eq_smul lift (i := a) (by simp [y_one])
  let J' (x) := frameMinor ((τ x).thetaNull M) fun r ↦
    B.p.fderiv ℂ (τ · |>.thetaNull M) x (Pi.single r 1)
  obtain ⟨J, J_eq, minor⟩ := exists_regular_jacobianMinor y_eq
  have minors : J' = fun x ↦ (c x ^ 2) ^ X.n • B x ∘ J := funext fun x ↦ by
    simpa only [J', eq_smul, B.branch.fderiv_comp (· ∘ y), minor,
      Fintype.card_fin] using
      B.p.frameMinor_smul hc (B.holomorphic_comp y) x
  have hJ' : B.p.Holomorphic J' :=
    minors ▸ .smul (fun x ↦ ((hc x).pow 2).pow X.n) (B.holomorphic_comp J)
  have same (x) : Proportional (B x ∘ J) (J' x) := ⟨_, by simp [c_ne], congrFun minors x⟩
  have J_one : J (a, X.basisIndex ·) = 1 :=
    Subtype.ext ((congrFun J_eq _).trans (jacobianMinor_basisIndex one))
  have J'_ne (x) : J' x ≠ 0 :=
    (same x).ne_zero (Function.ne_iff.2 ⟨(a, X.basisIndex ·), by simp [J_one]⟩)
  set j := 2 * (Fintype.card ι) * (n + 1)
  set b := j * (2 * X.n) + (8 * n + 7)
  have weight (x₀) : ∃ (F : B.Y → ℂ) (C : ℝ),
      B.p.Plurisubharmonic (ENNReal.log ‖F ·‖ₑ) ∧ F x₀ ≠ 0 ∧
        ∀ x, ‖F x‖ * ‖(τ x).thetaNull M‖ ^ (4 ^ (Fintype.card ι) * b) ≤ C * ‖J' x‖ ^ (4 ^ (Fintype.card ι) * j) := by
    simpa only [j, b, Fintype.card_fin, mul_left_comm] using
      exists_plurisubharmonic_mul_norm_le hτ large x₀ (J'_ne x₀)
  refine .of_nsmul (m := 4 ^ (Fintype.card ι)) ?_ (by positivity)
  simpa only [smul_sub, smul_smul, J_eq, y_eq] using
    N.isNonnegOnMovableCurves_of_mul_norm_le J_one y_one hJ' (hτ.thetaNull M) same lift weight
theorem IsGenericAtLevel.arakelov_inequality (tame : X.IsGenericAtLevel 𝒮 t (t + 1200) z)
    (hom : IsAlgHomOn AlgebraicNumber z z.domain) (one_le : 1 ≤ H) (low : ∀ c ∈ 𝔠, absLogHeight₁ c ≤ H)
    (hM : M ≤ 𝒮 t) (one : X.x a = 1)
    (mem : algebraMap AlgebraicNumber ℂ ∘ z ∘ X.x ∈ thetaNullCone ι M) :
    (8 * n + 5) * absLogHeight (z ∘ X.x) ≤ 2 * (Fintype.card ι) * (n + 1) *
      (absLogHeight (z ∘ X.jacobianMinor) - 2 * X.n * absLogHeight (z ∘ X.x)) +
        𝒮 (t + 971) * H := by
  have absorbs := absorbs_id
  have data_le : (Fintype.card ι) + n ≤ 𝒮 t := (le_of_largeThetaLevel_dvd large).trans hM
  obtain ⟨N, y, y_eq, cone⟩ :=
    (tame.mono (t.le_add_right 150)).exists_etaleModel hom (isSmallConstructible_thetaNullCone
      (four_dvd_of_largeThetaLevel_dvd large) absorbs (by omega) hM) (by omega) mem
  have curves := arakelov_inequality_on_curves large one y_eq cone
  have transfer : (2 * (Fintype.card ι) * (n + 1) * (2 * X.n) + (8 * n + 7) - 2) * absLogHeight (z ∘ X.x) ≤
      2 * (Fintype.card ι) * (n + 1) * absLogHeight (z ∘ X.jacobianMinor) + 𝒮 (t + 971) * H :=
    mod_cast (tame.mono le_self_add).mul_absLogHeight_le hom one_le low
      (fun I ↦ by (focus have := (tame.jacobianMinor_mem I); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (jacobianMinor_basisIndex one) one
      (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; (with_reducible apply GrowthScale.add_le); grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) (by (focus have := (tame.n_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; (with_reducible apply GrowthScale.add_le); grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) curves
  linear_combination transfer
end FunctionField.AffineModel
open FunctionField AffineModel in
theorem Size.CanonicalClassHeightLE.mul_absLogHeight_le {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : ThetaChar ι M → L} (hy : i ∘ y ∈ thetaNullCone ι M) (ha : y a = 1)
    (hM : M ≤ 𝒮 t) {S : Set L} (one_le : 1 ≤ H) (low : S ⊆ numbersOfHeightLE L H)
    {m : ℕ} {e : Fin m → ThetaChar ι M}
    (root : ∀ c, y c ∈ smallPolyRoots (𝒮 t) (S ∪ .range (y ∘ e)))
    (free : ¬HasSmallRelation (𝒮 (t + 1330)) S (y ∘ e))
    (canonical : CanonicalClassHeightLE y S (𝒮 (t + 12)) A e) :
    (8 * n + 5) * absLogHeight y ≤ 2 * (Fintype.card ι) * (n + 1) * A + 𝒮 (t + 981) * H := by
  have absorbs := absorbs_id
  let φ : L →+* AlgebraicNumber := i.codRestrict _ fun c ↦
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic c).algHom i.toRatAlgHom)
  replace root (c) : φ (y c) ∈ smallPolyRoots (𝒮 t) (id '' (φ '' S) ∪ .range (φ ∘ y ∘ e)) := by
    simpa [Set.image_union, ← Set.range_comp] using
      (map_mem_smallPolyRoots_iff φ.injective).2 (root c)
  obtain ⟨𝔠, subset, card_le, root_𝔠⟩ := exists_finset_forall_mem_smallPolyRoots root
  have g_le : (Fintype.card ι) ≤ 𝒮 t := le_self_add.trans ((le_of_largeThetaLevel_dvd large).trans hM)
  have few : Nat.card (ThetaChar ι M) + 𝔠.card ≤ 𝒮.dim (t + 10) := by
    grw [card_le, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_dim_of_level_le le_rfl (by omega))))
  replace free : ¬HasSmallRelation (𝒮 (t + 1330)) 𝔠 (φ ∘ y ∘ e) :=
    mt (·.mono le_rfl subset) ((hasSmallRelation_map_iff φ.injective).not.2 free)
  replace low : ↑𝔠 ⊆ numbersOfHeightLE AlgebraicNumber H := subset.trans (by simpa using! low)
  obtain ⟨K, _, _, X, z, tame : X.IsGenericAtLevel 𝒮 (t + 10) (t + 1210) z, hom,
      value : z ∘ X.x = φ ∘ y, rfl, rfl : X.basisIndex = e⟩ :=
    exists_isGenericAtLevel_isAlgHomOn absorbs few (t := t + 1210) (y := φ ∘ y) (T := e)
      (fun c ↦ mem_smallPolyRoots_of_le (root_𝔠 c) le_self_add) (by simpa using! free)
  have one : X.x a = 1 := tame.x_eq_one ((congrFun value a).trans (by simp [ha]))
  obtain ⟨v, tangent, dual, height_le⟩ := canonical
  replace tangent (r) : φ ∘ v r ∈ relationTangentSpace (𝒮 (t + 12)) (z ∘ X.x) 𝔠 :=
    value ▸ relationTangentSpace_anti le_rfl subset ((map_mem_relationTangentSpace φ).2 (tangent r))
  have minors : z ∘ X.jacobianMinor = φ ∘ frameMinor y v := by
    rw [tame.comp_jacobianMinor hom tangent (by simp [dual, apply_ite φ]), value, frameMinor_map]
  calc (8 * n + 5) * absLogHeight y
    _ ≤ 2 * (Fintype.card ι) * (n + 1) * (absLogHeight (frameMinor y v) - 2 * X.n * absLogHeight y) +
        𝒮 (t + 981) * H := by
      simpa only [value, minors, Function.comp_def φ, absLogHeight_map] using
        tame.arakelov_inequality large hom one_le low (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) one
          (by rwa [value])
    _ ≤ _ := by grw [height_le, Fintype.card_fin, add_sub_cancel_left]
end

-- Lib.Theta.SmallHeight.DeterminantInequality
section
open Matrix ProfiniteInt NumberField Module AbsoluteValue Heisenberg Pointwise
theorem Nat.exists_apply_two_mul_le_mul {K d : ℕ} [NeZero K] {r : ℕ → ℕ}
    (mem : ∀ (M : ℕ) [NeZero M], K ∣ M → r M ∈ Set.Icc 1 (M ^ d)) :
    ∃ M ∈ Set.Ioc 0 (K ^ (d + 1)), K ∣ M ∧ r (2 * M) ≤ 2 ^ (d + 1) * r M := by
  let S := {b | 0 < b ∧ b ^ (d + 1) ≤ r (b * K)}
  have bounded : K ^ d ∈ upperBounds S := fun b ⟨pos, large⟩ ↦ by
    have : NeZero b := ⟨pos.ne'⟩
    have le : b ^ d * b ≤ b ^ d * K ^ d :=
      large.trans ((mem _ (dvd_mul_left ..)).2.trans_eq (mul_pow ..))
    exact Nat.le_of_mul_le_mul_left le (by positivity)
  have one_mem : 1 ∈ S := by simpa [S] using (mem K dvd_rfl).1
  obtain ⟨b, ⟨pos, large⟩, greatest⟩ :=
    BddAbove.exists_isGreatest_of_nonempty ⟨_, bounded⟩ ⟨1, one_mem⟩
  refine ⟨b * K, ⟨mul_pos pos (NeZero.pos K), Nat.mul_le_mul_right K (bounded ⟨pos, large⟩)⟩,
    dvd_mul_left .., ?_⟩
  have small : r (2 * b * K) < (2 * b) ^ (d + 1) :=
    lt_of_not_ge fun le ↦ (greatest ⟨by omega, le⟩).not_gt (by omega)
  grw [← mul_assoc, small, mul_pow, large]
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s : ℕ}
  {S : Set (ι ⊕ ι → ℝ)} {H : ℝ}
section Symmetric
variable (origin : 0 ∈ S) (symmetric : ∀ x ∈ S, -x ∈ S)
include origin symmetric
theorem eq_zero_of_mem_closure {M : ℕ} [NeZero M] (even : Even M) (f)
    (hf : f ∈ τ.thetaSpace (M ^ 2)) (zero : ∀ x ∈ (2 * M ^ 2) ^ Fintype.card ι • S, f x = 0) :
    ∀ a ∈ AddSubgroup.closure S, f a = 0 := by
  have mono : Monotone fun n : ℕ => n • S := Set.nsmul_right_monotone origin
  let W (n : ℕ) := (Submodule.pi (n • S) fun _ => ⊥).comap (τ.thetaSpace (2 * M ^ 2)).subtype
  have antitone : Antitone W := fun _ _ le _ vanish x hx => vanish x (mono le hx)
  obtain ⟨n, n_le, stable : W n ≤ W (n + 1)⟩ :=
    Submodule.exists_le_succ_of_antitone antitone τ.finrank_thetaSpace_le
  have translate {a y} (hy : y ∈ S) (vanish : ∀ x ∈ n • S, f (x + a) = 0) :
      ∀ x ∈ n • S, f (x + (y + a)) = 0 := fun x hx => by_contra fun ne => by
    obtain ⟨F, hF, F_ne, F_zero⟩ := (τ.isAmpleFamily_thetaBasis even).exists_vanishing_on_translate
      hf (a := -a) (y := x + y) (by simpa [add_assoc])
    have mem : ⟨F, by rwa [smul_smul] at hF⟩ ∈ W n :=
      fun x hx => F_zero x (by simpa using vanish x hx)
    exact F_ne (stable mem _ (Set.add_mem_add hx hy))
  have group {a} (ha : a ∈ AddSubgroup.closure S) : ∀ x ∈ n • S, f (x + a) = 0 := by
    induction ha using AddSubgroup.closure_induction_left with
    | zero => simpa only [add_zero] using! fun x hx => zero x (mono n_le hx)
    | add_left y hy a _ ih => exact translate hy ih
    | neg_add_cancel y hy a _ ih => exact translate (symmetric y hy) ih
  exact fun a ha => zero_add a ▸ group ha 0 (Set.zero_mem_nsmul origin)
variable (hτ : τ.HasAlgebraicModuli) (height_le : absLogHeight (τ.thetaNull 4) + 1 ≤ H)
  (card_le : Fintype.card ι ≤ σ.dim s) (heightLE : ∀ x ∈ S, τ.CanonicalHeightLE x (H / σ (s + 30)))
include hτ height_le card_le heightLE
theorem exists_thetaMinor_deficit_le {M : ℕ} [NeZero M] (even : Even M) (M_le : M ≤ σ (s + 19)) :
    let r := τ.thetaRank (M ^ 2) (AddSubgroup.closure S)
    ∃ X : τ.ThetaMinor (M ^ 2) r, Set.range X.point ⊆ AddSubgroup.closure S ∧
      arithmeticPlaces.DegreeLE X.deficit (r * (M * σ (s + 5) * H)) := by
  intro r
  set g := Fintype.card ι
  set n := (2 * M ^ 2) ^ g
  set T := n ^ 2 * (H / σ (s + 30))
  have one_le : 1 ≤ H := (le_add_of_nonneg_left (absLogHeight_nonneg _)).trans height_le
  have r_le : r ≤ τ.thetaRank (M ^ 2) (n • S) :=
    thetaRank_le_thetaRank (τ.eq_zero_of_mem_closure origin symmetric even)
  obtain ⟨X, points⟩ := exists_thetaMinor_of_le_thetaRank even r_le
  have T_le : M * T ≤ H := by
    have factor_le : M * (((2 * M ^ 2) ^ g : ℕ) : ℝ) ^ 2 ≤ σ (s + 30) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity))
    grw [← mul_assoc, factor_le, mul_div_cancel₀ _ (σ.cast_pos _).ne']
  have low (b) : τ.CanonicalHeightLE (X.point b) T := by
    obtain ⟨z, mem, sum⟩ := Set.mem_nsmul_iff_sum.1 (points b)
    simpa [sum] using CanonicalHeightLE.sum hτ fun a => heightLE _ (mem a)
  refine ⟨X, Set.range_subset_iff.2
    (AddSubgroup.nsmul_subset AddSubgroup.subset_closure <| points ·),
    (X.degreeLE_deficit hτ low).trans_le ?_⟩
  have M_ge : (1 : ℝ) ≤ M := mod_cast NeZero.one_le
  rw [Nat.cast_pow]
  gcongr
  calc Real.log r + τ.heightDiffBound + M ^ 2 * T
      ≤ 2 * g * M * 1 + 1 * (4 ^ (g + 1) * H) + M * (M * T) := by
        grw [log_thetaRank_le, heightDiffBound, height_le]
        linarith
    _ ≤ 2 * g * M * H + M * (4 ^ (g + 1) * H) + M * H := by gcongr
    _ = M * (2 * g + 4 ^ (g + 1) + 1) * H := by ring
    _ ≤ M * σ (s + 5) * H := by
        gcongr
        (focus (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible exact GrowthScale.one_le_cast _ _))
theorem determinant_inequality_single_order {K₀ : ℕ} [NeZero K₀] (even : Even K₀)
    (K₀_le : K₀ ≤ σ (s + 16)) : ∃ K ∈ Set.Ioc 0 (σ (s + 18)), K₀ ∣ K ∧
      ∃ F, arithmeticPlaces.DegreeLE F (σ (s + 7) * H) ∧ ∀ w, τ.localHeightError w 2 ≤ F w ∧
        ∀ ξ ∈ τ.boundedDegreeZariskiClosure ((2 * K) ^ 2) (.closure S), ∀ ε,
          τ.HasPeakOverCoset w (K ^ 2) (.closure S) ξ ε → ε ≤ 2 * K * F w := by
  set g := Fintype.card ι
  let r (K : ℕ) := τ.thetaRank (K ^ 2) (AddSubgroup.closure S)
  obtain ⟨K, ⟨K_pos, K_le⟩, dvd, slow : r (2 * K) ≤ 2 ^ (2 * g + 1) * r K⟩ :=
    Nat.exists_apply_two_mul_le_mul (K := K₀) (r := r)
      fun _ _ dvd => ⟨thetaRank_pos (even.trans_dvd dvd), thetaRank_le⟩
  replace K_le : K ≤ σ (s + 18) := by
    grw [K_le, pow_succ, two_mul]
    (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  replace even : Even K := even.trans_dvd dvd
  have : NeZero K := ⟨K_pos.ne'⟩
  obtain ⟨X : τ.ThetaMinor ((2 * K) ^ 2) (r (2 * K)), subset,
      degree : arithmeticPlaces.DegreeLE X.deficit (r (2 * K) * ((2 * K : ℕ) * σ (s + 5) * H))⟩ :=
    exists_thetaMinor_deficit_le origin symmetric hτ height_le card_le heightLE
      (even_two_mul K) (by (focus (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  let n := (r K + 1) / 2
  have half : r K ≤ 2 * n := by omega
  have pos : 0 < n := Nat.pos_of_mul_pos_left ((thetaRank_pos even).trans_le half)
  have one_le : 1 ≤ H := (le_add_of_nonneg_left (absLogHeight_nonneg _)).trans height_le
  let E (w) := τ.localHeightError w 2
  let F (w) := E w + 2 * g * w.arch + (2 * n * K : ℝ)⁻¹ * X.deficit w
  let c : ℝ := 2 ^ (2 * g + 2) * σ (s + 5)
  have error : arithmeticPlaces.DegreeLE E (4 ^ (g + 1) * H) :=
    (degreeLE_heightDiffBound hτ).2.trans_le (by grw [heightDiffBound, height_le])
  have arch : arithmeticPlaces.DegreeLE (fun w : AbsoluteValue ℂ ℝ => 2 * g * w.arch) (2 * g * H) :=
    (degreeLE_mul_arch _).trans_le (le_mul_of_one_le_right (by positivity) one_le)
  have deficit : arithmeticPlaces.DegreeLE ((2 * n * K : ℝ)⁻¹ * X.deficit ·) (c * H) := by
    refine (degree.const_mul _).trans_le ?_
    grw [slow, half]
    exact le_of_eq (by push_cast [c]; field)
  have budget : 4 ^ (g + 1) + 2 * g + c ≤ σ (s + 7) := by
    simp only [c, two_mul g]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have average : arithmeticPlaces.DegreeLE F (σ (s + 7) * H) :=
    ((error.add arch).add deficit).trans_le (by grw [← add_mul, ← add_mul, budget])
  refine ⟨K, ⟨K_pos, K_le⟩, dvd, F, average, fun w => ⟨?_, fun ξ hξ ε coset => ?_⟩⟩
  ·
    simp only [F, E, add_assoc, le_add_iff_nonneg_right]
    positivity [X.deficit_nonneg (w := w)]
  set Z := τ.boundedDegreeZariskiClosure ((2 * K) ^ 2) (.closure S)
  have rank_le : τ.thetaRank ((2 * K) ^ 2) Z ≤ r (2 * K) :=
    thetaRank_le_thetaRank fun f hf zero z hz => hz _ f hf zero
  have peaks (T : Finset (ι ⊕ ι → ℝ)) (few : T.card < n) :
      ∃ y ∈ Z, ∃ f, τ.IsPeakSection w ((2 * K) ^ 2) f y (.range X.point ∪ T) (ε - 2 * E w) :=
    coset.exists_isPeakSection even le_boundedDegreeZariskiClosure hξ (Set.finite_range _) subset
      (show _ < r K by omega)
  have bound : n * (ε - 2 * E w - Real.log (r (2 * K)) * w.arch) ≤ X.deficit w :=
    X.mul_le_deficit rank_le (subset.trans le_boundedDegreeZariskiClosure) Set.mem_range_self peaks
  have two_le : (2 : ℝ) ≤ 2 * K := mod_cast by omega
  calc ε ≤ 2 * E w + Real.log (r (2 * K)) * w.arch + X.deficit w / n := by
        linarith [(le_div_iff₀' (mod_cast pos)).2 bound]
    _ ≤ 2 * K * E w + 2 * g * (2 * K : ℕ) * w.arch + X.deficit w / n := by
        gcongr
        · exact localHeightError_nonneg
        · exact log_thetaRank_le
    _ = 2 * K * F w := by
        push_cast [F]
        field
end Symmetric
theorem determinant_inequality (hτ : τ.HasAlgebraicModuli)
    (height_le : absLogHeight (τ.thetaNull 4) + 1 ≤ H) (card_le : Fintype.card ι ≤ σ.dim s)
    (Γ : AddSubgroup (ι ⊕ ι → ℝ)) {D : ℕ} [NeZero D] (D_le : D ≤ σ (s + 10)) :
    ∃ q, ∃ N ≤ σ (s + 25), τ.IsProjection q N ∧
      (∀ x ∈ Γ, τ.CanonicalHeightLE x (H / σ (s + 30)) → x ∈ q.torusKer) ∧
      ∃ F, arithmeticPlaces.DegreeLE F (σ (s + 7) * H) ∧ ∀ w, τ.localHeightError w 2 ≤ F w ∧ ∀ ξ ε,
        q.map (↑) *ᵥ ξ = 0 → τ.HasPeakOverCoset w D Γ ξ ε → σ (s + 15) * ε ≤ F w := by
  let S := {x ∈ Γ | τ.CanonicalHeightLE x (H / σ (s + 30))}
  have origin : 0 ∈ S := ⟨Γ.zero_mem, (IsTorsionPoint.canonicalHeightLE ⟨0, by simp⟩).trans_le
    (by grw [← height_le]; positivity [absLogHeight_nonneg (τ.thetaNull 4)])⟩
  have symmetric (x) (hx : x ∈ S) : -x ∈ S := ⟨neg_mem hx.1, by simpa using hx.2.zsmul (-1)⟩
  have le : .closure S ≤ Γ := Γ.closure_le.2 fun _ => And.left
  obtain ⟨K, ⟨K_pos, K_le⟩, ⟨b, K_eq⟩, F, average, bounds⟩ :=
    determinant_inequality_single_order origin symmetric hτ height_le card_le (fun _ => And.right)
      (K₀ := 2 * D * σ (s + 15)) (by grind) (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have : NeZero K := ⟨K_pos.ne'⟩
  obtain ⟨q, N, N_le, hq, kills, kernel⟩ :=
    τ.exists_isProjection_boundedDegreeZariskiClosure_le_torusKer (.closure S) (even_two_mul K)
  refine ⟨q, N, N_le.trans (by rw [two_mul (Fintype.card ι)]; (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), hq,
    fun x hx low => kills (le_boundedDegreeZariskiClosure (AddSubgroup.subset_closure ⟨hx, low⟩)),
    F, average, fun w => ?_⟩
  obtain ⟨error_le, gain_le⟩ := bounds w
  refine ⟨error_le, fun ξ ε zero ⟨f, c, peak⟩ => ?_⟩
  replace peak : τ.IsPeakSection w D f (c + ξ) ((c + ·) '' AddSubgroup.closure S) ε :=
    peak.mono fun x hx _ => Set.image_mono le hx
  let j := K * (2 * b * σ (s + 15))
  have order : j * D = K ^ 2 := by grind
  have power : j * ε ≤ 2 * K * F w := gain_le ξ (kernel ξ zero) _ ⟨f ^ j, c, order ▸ peak.pow j⟩
  have b_pos : 0 < b := Nat.pos_of_mul_pos_left (K_eq ▸ K_pos)
  calc σ (s + 15) * ε = j * ε / (2 * K) / b := by simp [j, field]
    _ ≤ F w / b := by grw [power, mul_div_cancel_left₀ _ (by positivity)]
    _ ≤ F w := div_le_self (localHeightError_nonneg.trans error_le) (mod_cast b_pos)
end SiegelSpace
end

-- Lib.Theta.SmallHeight.MatrixLemma
section
open Matrix Module NumberField
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {M : ℕ} [NeZero M]
    {σ : GrowthScale} {s : ℕ}
theorem absLogHeight_thetaNull_four_le {k : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ k]
    (ratios : HasRatiosIn k (τ.thetaNull M)) (dvd : 4 ∣ M) :
    absLogHeight (τ.thetaNull 4) ≤ absLogHeight (τ.thetaNull M) :=
  ratios.absLogHeight_le_of_proportional (f := (·.raiseLevel M))
    ⟨1, one_ne_zero, funext fun c => by simpa using τ.thetaNull_raiseLevel dvd c⟩
theorem IsReduced.abs_complexStructure_le_of_isFarFromZeroLocus {γ : symplecticGroup ι ℤ}
    (reduced : (γ • τ).IsReduced) (dvd : 4 ∣ M)
    (card_le : Fintype.card ι ≤ σ.dim s) {Y : ℝ} (hY : 0 ≤ Y)
    (far : IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y) (i j) :
    |(γ • τ).complexStructure i j| ≤ σ (s + 18) * ((1 + Y) ^ Fintype.card ι) ^ 2 := by
  set g := Fintype.card ι
  set P := ((1 + Y) ^ g) ^ 2
  have error_le : τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2 + 1 ≤
      5 * (g + 1) * (1 + Y) := by
    linarith [localHeightError_le_of_isFarFromZeroLocus dvd far, mul_nonneg g.cast_nonneg hY,
      g.cast_nonneg (α := ℝ)]
  have det_le : (γ • τ).imPart.det ≤ σ (s + 12) * P := by
    have nonneg := τ.localHeightError_nonneg (w := NormedField.toAbsoluteValue ℂ)
    grw [det_imPart_smul_le, error_le, ← mul_assoc, mul_pow _ (1 + Y), ← mul_assoc, mul_pow]
    gcongr
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.one_le_cast _ _); positivity; positivity; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity))
  have one_le : 1 ≤ P := one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right hY))
  let c : ℝ := 2 * reductionConstant g
  calc _ ≤ (c ^ g * σ (s + 12) + c * g) * P := by
        grw [reduced.abs_complexStructure_le, det_le, add_mul, mul_assoc (c ^ g),
          ← le_mul_of_one_le_right (a := c * g) (by positivity) one_le]
    _ ≤ σ (s + 18) * P := by
      gcongr
      (focus have := (c); have := (reductionConstant_le σ card_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))
set_option maxHeartbeats 650000 in
private theorem IsReduced.boundFarSame
    (reduced : τ.IsReduced) (card_le : Fintype.card ι ≤ σ.dim s)
    {Y : ℝ} (hY : 0 ≤ Y) (far : IsFarFromZeroLocus (cuspSupports ι 4) (τ.thetaNull 4) Y)
    (i j) :
    |τ.complexStructure i j| ≤ σ (s + 18) * ((1 + Y) ^ Fintype.card ι) ^ 2 := by
  have red : ((1 : symplecticGroup ι ℤ) • τ).IsReduced := by rw [one_smul]; exact reduced
  have b := IsReduced.abs_complexStructure_le_of_isFarFromZeroLocus
    (τ := τ) (γ := 1) (M := 4) red dvd_rfl card_le hY far i j
  rw [one_smul] at b
  exact b
set_option maxHeartbeats 420000 in
private theorem IsReduced.boundFarField (reduced : τ.IsReduced)
    (card_le : Fintype.card ι ≤ σ.dim s) (k : IntermediateField ℚ ℂ) [NumberField k]
    (degree_le : finrank ℚ k ≤ σ s) (ratios : HasRatiosIn k (τ.thetaNull 4))
    (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s) (i j) :
    |τ.complexStructure i j| ≤ σ (s + 20) := by
  have far : IsFarFromZeroLocus (cuspSupports ι 4) (τ.thetaNull 4)
      (finrank ℚ k * absLogHeight (τ.thetaNull 4)) :=
    (ratios.closedBall_of_finrank_mul_absLogHeight_le le_rfl).isOffZeroLocus
      (τ.isOffZeroLocus_thetaNull dvd_rfl)
  have nonneg : 0 ≤ absLogHeight (τ.thetaNull 4) := absLogHeight_nonneg _
  refine (reduced.boundFarSame card_le (mul_nonneg (Nat.cast_nonneg _) nonneg) far i j).trans ?_
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; assumption; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity))
private theorem smallLevelField (N : ℕ) [NeZero N]
    (index : (τ.levelStabilizer (2 * N ^ 2)).index ∈ Set.Icc 1 (σ s)) :
    ∃ k : IntermediateField ℚ ℂ, NumberField k ∧ finrank ℚ k ≤ σ s ∧ HasRatiosIn k (τ.thetaNull N) := by
  refine ⟨τ.fieldOfModuli (2 * N ^ 2), ?_, ?_, hasRatiosIn_fieldOfModuli⟩
  · exact (numberField_fixedPoints index).1
  · exact (numberField_fixedPoints index).2
private theorem smallLevelField4Help (N : ℕ) [NeZero N]
    (h : N = 2 * 4 ^ 2)
    (index : (τ.levelStabilizer N).index ∈ Set.Icc 1 (σ s)) :
    ∃ k : IntermediateField ℚ ℂ, NumberField k ∧ finrank ℚ k ≤ σ s ∧ HasRatiosIn k (τ.thetaNull 4) := by
  subst N
  exact smallLevelField 4 index
theorem IsReduced.abs_complexStructure_le_of_height_le (reduced : τ.IsReduced)
    (card_le : Fintype.card ι ≤ σ.dim s)
    (index : (τ.levelStabilizer 32).index ∈ Set.Icc 1 (σ s))
    (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s) (i j) :
    |τ.complexStructure i j| ≤ σ (s + 20) := by
  obtain ⟨k, hk, degree_le, ratios⟩ := smallLevelField4Help 32 (by decide) index
  exact reduced.boundFarField card_le k degree_le ratios height_le i j
end SiegelSpace
end

-- Lib.Hermitian.Thick.SiegelSet
section
open Matrix Set
namespace HermitianDatum
variable {n s N : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {x y : Fin n → ℝ}
  {P P' : GL (Fin n) ℤ}
theorem exists_isMorphism_sizeIn_of_mem_siegelSet (disc : D.DiscrLE σ s)
    (hy : y ∈ D.siegelSet P (σ (s + 5))) :
    ∃ D' : HermitianDatum n, D'.IsMorphism D (P.1.map (↑)) ∧
      D'.SizeIn σ (s + 73) ∧ ‖D'.base‖ ≤ σ (s + 73) := by
  have dim : n ≤ σ.dim s := disc.dim_le
  obtain ⟨c, short⟩ := exists_cuspPosition disc hy.1
  replace short : D.IsShortBasis P c.x (σ (s + 71)) := short P (siegelSet_mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) hy)
  obtain ⟨L, hom : L.IsHom D.toLieLattice P.1, size : L.SizeLE (σ (s + 73))⟩ :=
    short.exists_isHom_structureConstants_le (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have inverse := (hom.of_mul_eq_one P.mul_inv).map (Int.castRingHom ℝ)
  have period : P⁻¹ • c.x ∈ L.periodPoints :=
    inverse.mulVec_mem_periodPoints (mem_periodPoints short.mem) (isUnit_map_intCast ..)
  let D' : HermitianDatum n := { toLieLattice := L, base := P⁻¹ • c.x, base_mem := period }
  have base : P • D'.base ∈ D.domain := by
    change P • (P⁻¹ • c.x) ∈ D.domain
    rw [smul_inv_smul]
    exact short.mem
  have hP : D'.IsMorphism D (P.1.map (↑)) :=
    (hom.map (Int.castRingHom ℝ)).isMorphism base_mem_domain base
  have norm_le : ‖D'.base‖ ≤ σ (s + 71) := short.norm_act_inv_self_le (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact ⟨D', hP, ⟨size, by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)⟩, norm_le.trans (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))⟩
theorem IsHecke.exists_abs_num_le_of_mem_siegelSet (dim_le : n ≤ σ.dim s)
    (hx : x ∈ D.siegelSet P' (σ s)) (hy : y ∈ D.siegelSet P (σ s)) {β : GL (Fin n) ℚ}
    (hβ : D.IsHecke N β) (eq : β • x = y) :
    ∃ A : Matrix _ _ ℤ, A.map (↑) = (N : ℚ) • (P.toRat⁻¹ * β * P'.toRat).1 ∧
      ∀ i j, (A i j).natAbs ≤ σ (s + 5) * N ^ 2 := by
  obtain ⟨A, hA⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hβ.den_dvd
  obtain ⟨A', hA'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hβ.inv.den_dvd
  refine ⟨P⁻¹.1 * A * P'.1, by simp [map_mul_intCast, hA, ← map_inv, -coe_units_inv], ?_⟩
  let g := GeneralLinearGroup.map (Rat.castHom ℝ) β
  have A_eq : A.map (↑) = (N : ℝ) • g.1 := map_intCast_eq_smul_map hA
  have A'_eq : A'.map (↑) = (N : ℝ) • g⁻¹.1 := map_intCast_eq_smul_map hA'
  have isometry : g.1ᵀ * D.hodgeForm y * g.1 = D.hodgeForm x :=
    eq ▸ hβ.mem.isHom.transpose_mul_hodgeForm_mul g.isUnit
  have adjoint : (A.map (↑))ᵀ * D.hodgeForm y = D.hodgeForm x * A'.map (↑) := by
    simp [A_eq, A'_eq, ← isometry, -coe_units_inv]
  have trace_eq : trace (R := ℝ) (A.map (↑) * A'.map (↑)) = N ^ 2 * n := by
    simp [A_eq, A'_eq, sq, mul_assoc, -coe_units_inv]
  intro i j
  grw [Int.natAbs_le_iff_abs_cast_le, Nat.cast_mul, Nat.cast_pow,
    abs_le_of_adjoint dim_le hy hx adjoint trace_eq.le,
    ← show (σ s * n * σ (s + 4) : ℝ) ≤ σ (s + 5) by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))]
  exact le_of_eq (by ring)
theorem exists_finset_mul_mem_of_mem_siegelSet {Γ : Subgroup D.aut} [Γ.FiniteIndex]
    (hΓ : Γ.index ≤ σ s) (disc : D.DiscrLE σ s) :
    ∃ T : Finset _, T.card ≤ σ (s + 80) ∧
      ∀ P, ∀ x ∈ D.siegelSet P (σ (s + 5)), ∃ γ ∈ Γ, γ * P ∈ T := by
  let A := {P | (D.siegelSet P (σ (s + 5))).Nonempty}
  have constants (P) (hP : P ∈ A) :
      ∃ L : LieLattice n, L.IsHom D.toLieLattice P.1 ∧ L.SizeLE (σ (s + 73)) := by
    obtain ⟨D', morphism, size, -⟩ := exists_isMorphism_sizeIn_of_mem_siegelSet disc hP.some_mem
    exact ⟨_, morphism.isHom_int, size.toSizeLE⟩
  obtain ⟨T, -, card_le : T.card ≤ σ (s + 79) * Γ.index * 1, classes⟩ :=
    exists_finset_small_bases (Int.castRingHom ℝ) (by (focus have := (disc.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (fun _ ↦ mem_aut_iff) Γ
      constants fun _ _ ↦ Finset.mem_singleton_self ()
  refine ⟨T, card_le.trans (by simpa using by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), fun P x hx ↦ ?_⟩
  obtain ⟨_, mem, γ, hγ, rfl, -⟩ := classes P ⟨x, hx⟩
  exact ⟨γ, hγ, mem⟩
end HermitianDatum
end

-- Lib.Hermitian.Siegel.Datum
section
abbrev sourceTypeUp0421.{u} {α : Sort u} (_ : α) : Sort u := α
open Matrix
noncomputable section
local instance srcUp04211 : sourceTypeUp0421 (@LieRing.ofAssociativeRing) := @LieRing.ofAssociativeRing
section
namespace Siegel
end Siegel
open Siegel
variable (ι : Type) [Fintype ι] [DecidableEq ι] {R R' : Type} [CommRing R] [CommRing R']
abbrev Siegel.spDim : ℕ := Fintype.card (Sym2 (ι ⊕ ι))
variable {ι}
theorem LinearMap.map_toMatrix' {m n : Type} [Fintype n] [DecidableEq n] (f : R →+* R')
    {φ : (n → R) →ₗ[R] m → R} {ψ : (n → R') →ₗ[R'] m → R'}
    (map_eq : ∀ x, f ∘ φ x = ψ (f ∘ x)) : φ.toMatrix'.map f = ψ.toMatrix' := by
  ext j i
  simpa [Function.comp_def, Pi.apply_single (fun _ => f)] using congrFun (map_eq (Pi.single i 1)) j
theorem Siegel.mem_sp_iff {A : Matrix (ι ⊕ ι) (ι ⊕ ι) R} :
    A ∈ LieAlgebra.Symplectic.sp ι R ↔ Aᵀ * J ι R = J ι R * -A :=
  mem_skewAdjointMatricesSubmodule _ _
def Siegel.toMatrix : (Fin (spDim ι) → R) →ₗ[R] Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  .mulLeft R (J ι R) ∘ₗ ofSym2 ∘ₗ .funLeft R R (Fintype.equivFin _)
def Siegel.ofMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) R →ₗ[R] (Fin (spDim ι) → R) :=
  .pi fun k =>
    let pair : Sym2 (ι ⊕ ι) := (Fintype.equivFin _).symm k
    entryLinearMap R R pair.out.1 pair.out.2 ∘ₗ .mulLeft R (-J ι R)
@[simp] theorem Siegel.ofMatrix_toMatrix (x : Fin (spDim ι) → R) : ofMatrix (toMatrix x) = x := by
  have mk_out (p : Sym2 (ι ⊕ ι)) : s(p.out.1, p.out.2) = p := p.out_eq
  ext k
  simp [ofMatrix, toMatrix, ← mul_assoc, J_squared, mk_out]
theorem Siegel.toMatrix_injective : Function.Injective (toMatrix (ι := ι) (R := R)) :=
  Function.LeftInverse.injective ofMatrix_toMatrix
theorem Siegel.toMatrix_mem_sp (x : Fin (spDim ι) → R) : toMatrix x ∈ LieAlgebra.Symplectic.sp ι R := by
  simp [mem_sp_iff, toMatrix, (isSymm_ofSym2 _).eq, mul_assoc, ← mul_assoc (J ι R), J_squared]
theorem Siegel.toMatrix_ofMatrix {A : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hA : A ∈ LieAlgebra.Symplectic.sp ι R) :
    toMatrix (ofMatrix A) = A := by
  have symm : (-J ι R * A).IsSymm := by simp [Matrix.IsSymm, mem_sp_iff.1 hA]
  obtain ⟨S, hS⟩ : ∃ S, ofSym2 S = -J ι R * A := ⟨Sym2.lift ⟨_, fun a b => symm.apply b a⟩, rfl⟩
  obtain rfl : toMatrix (S ∘ (Fintype.equivFin _).symm) = A := by
    simp [toMatrix, LinearMap.funLeft, Function.comp_assoc, hS, ← mul_assoc, J_squared]
  rw [ofMatrix_toMatrix]
theorem Siegel.toMatrix_map (f : R →+* R') (x : Fin (spDim ι) → R) :
    (toMatrix x).map f = toMatrix (f ∘ x) :=
  Matrix.map_mul.trans (congrArg (· * _) (map_J ι f))
theorem Siegel.ofMatrix_map (f : R →+* R') (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    ofMatrix (A.map f) = f ∘ ofMatrix A := by
  ext i
  simp [ofMatrix, ← map_J ι f, Matrix.mul_apply, -map_J]
theorem Siegel.norm_toMatrix_apply_le {R : Type} [NormedCommRing R] (x : Fin (spDim ι) → R) (a b : ι ⊕ ι) :
    ‖toMatrix x a b‖ ≤ ‖x‖ := by
  cases a <;> simp [toMatrix, J, Matrix.mul_apply, Matrix.one_apply, norm_le_pi_norm]
theorem Siegel.exists_abs_ofMatrix [Lattice R] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (i : Fin (spDim ι)) :
    ∃ a b, |ofMatrix A i| = |A a b| := by
  have entry (a b) : |(-J ι R * A) a b| = |A a.swap b| := by
    cases a <;> simp [J, Matrix.mul_apply, Matrix.one_apply]
  exact ⟨_, _, entry _ _⟩
def Siegel.spBasis (k : Fin (spDim ι)) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := toMatrix (Pi.single k 1)
theorem Siegel.toMatrix_eq_sum (x : Fin (spDim ι) → R) : toMatrix x = ∑ k, x k • (spBasis k).map (↑) := by
  have basis (k : Fin (spDim ι)) : (spBasis k).map (↑) = toMatrix (Pi.single k (1 : R)) :=
    (toMatrix_map (Int.castRingHom R) _).trans (congrArg _ (funext (by simp [Pi.single_apply])))
  simp only [basis, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
theorem Siegel.natAbs_spBasis_le (k : Fin (spDim ι)) (a b : ι ⊕ ι) : (spBasis k a b).natAbs ≤ 1 := by
  rw [Int.natAbs_le_iff_abs_cast_le]
  simpa [spBasis, Pi.norm_single, Int.norm_eq_abs] using
    norm_toMatrix_apply_le (Pi.single k (1 : ℤ)) a b
theorem Siegel.lie_spBasis_eq_sum_ofMatrix (i j : Fin (spDim ι)) :
    ⁅spBasis i, spBasis j⁆ = ∑ k, ofMatrix ⁅spBasis i, spBasis j⁆ k • spBasis k :=
  (toMatrix_ofMatrix (LieSubalgebra.lie_mem _ (toMatrix_mem_sp _) (toMatrix_mem_sp _))).symm.trans
    (toMatrix_eq_sum _)
variable (ι) in
instance Siegel.lieLattice : LieLattice (spDim ι) :=
  have independent : LinearIndependent ℤ spBasis :=
    (Pi.linearIndependent_single_one _ ℤ).map' toMatrix (LinearMap.ker_eq_bot.2 toMatrix_injective)
  .ofLinearIndependent independent lie_spBasis_eq_sum_ofMatrix
theorem Siegel.lie_spBasis (i j) : ⁅spBasis i, spBasis j⁆ = ∑ k, (lieLattice ι).c i k j • spBasis k :=
  lie_spBasis_eq_sum_ofMatrix i j
theorem Siegel.toMatrix_lie (x x' : Fin (spDim ι) → R) :
    toMatrix ⁅x, x'⁆ = ⁅toMatrix x, toMatrix x'⁆ := by
  refine (lieLattice ι).map_lie_of_single (fun i j ↦ ?_) x x'
  simpa [toMatrix_eq_sum, Pi.single_apply, Ring.lie_def, -zsmul_eq_mul, -RingHom.mapMatrix_apply]
    using! congrArg (Int.castRingHom R).mapMatrix (lie_spBasis i j)
def Siegel.periodPoint (τ : SiegelSpace ι) : Fin (spDim ι) → ℝ :=
  ofMatrix (-(2⁻¹ : ℝ) • τ.complexStructure)
theorem Siegel.toMatrix_periodPoint (τ : SiegelSpace ι) :
    toMatrix (periodPoint τ) = -(2⁻¹ : ℝ) • τ.complexStructure :=
  toMatrix_ofMatrix <| SMulMemClass.smul_mem _ <| by
    simpa [mem_sp_iff] using τ.transpose_complexStructure_mul_J
theorem Siegel.toMatrix_periodPoint_mul_self (τ : SiegelSpace ι) :
    toMatrix (periodPoint τ) * toMatrix (periodPoint τ) = (-1 / 4 : ℝ) • 1 := by
  norm_num [toMatrix_periodPoint, τ.complexStructure_mul_self, smul_smul]
theorem Siegel.transpose_toMatrix_mul (τ : SiegelSpace ι) (x) : (toMatrix x)ᵀ * τ.polarizationForm =
    τ.polarizationForm * -toMatrix ((lieLattice ι).cartanInvolution (periodPoint τ) *ᵥ x) := by
  have skew (x) : (toMatrix x)ᵀ * -J ι ℝ = -(-J ι ℝ * toMatrix x) := by
    simp [mem_sp_iff.1 (toMatrix_mem_sp x)]
  simpa [toMatrix_periodPoint, ← smul_neg] using!
    LieLattice.transpose_map_mul toMatrix_lie (toMatrix_periodPoint_mul_self τ) skew x
theorem Siegel.complexStructure_imDiagonal_one :
    (SiegelSpace.imDiagonal 1).complexStructure = -J ι ℝ := by
  rw [SiegelSpace.complexStructure_eq_fromBlocks (X := 0) (Y := 1)] <;>
    simp [J, fromBlocks_neg, SiegelSpace.imPart, SiegelSpace.imDiagonal]
theorem Siegel.eq_zero_of_forall_periodPoint_lie {x : Fin (spDim ι) → ℝ}
    (commute : ∀ τ : SiegelSpace ι, ⁅periodPoint τ, x⁆ = 0) : x = 0 := by
  set A := toMatrix x
  have skew (y : ι → ℝ) (pos : ∀ i, 0 < y i) (a b) :
      A b a * Sum.elim y y⁻¹ b = -(Sum.elim y y⁻¹ a * A a b) := by
    simpa [LieLattice.cartanInvolution_mulVec_eq, commute, SiegelSpace.polarizationForm_imDiagonal]
      using congrFun₂ (transpose_toMatrix_mul (.imDiagonal y pos) x) a b
  refine toMatrix_injective (Matrix.ext fun a b => ?_)
  have antisymm : A b a = -A a b := by simpa using skew 1 (by simp) a b
  obtain rfl | ne := eq_or_ne b a
  · simpa [eq_neg_iff_add_eq_zero] using antisymm
  let y (i) : ℝ := if i = a.elim id id then 2 else 1
  have differ : Sum.elim y y⁻¹ b ≠ Sum.elim y y⁻¹ a := by
    cases a <;> cases b <;> grind [Pi.inv_apply]
  simpa [antisymm, mul_comm, differ] using skew y (by grind) a b
theorem Siegel.periodPoint_mem_periodPoints (τ : SiegelSpace ι) :
    periodPoint τ ∈ (lieLattice ι).periodPoints := by
  set L := lieLattice ι
  have cube : L.ad ℝ (periodPoint τ) ^ 3 = -L.ad ℝ (periodPoint τ) := by
    refine ext_iff_mulVec.2 fun x => toMatrix_injective ?_
    simp only [L, pow_three, ← mulVec_mulVec, neg_mulVec, map_neg, ad_mulVec, toMatrix_lie]
    simp [Ring.lie_def, mul_sub, sub_mul, mul_assoc, toMatrix_periodPoint_mul_self,
      ← mul_assoc (toMatrix (periodPoint τ)) (toMatrix (periodPoint τ))]
    module
  have centre (z) (zero : L.ad ℝ z = 0) : z = 0 :=
    eq_zero_of_forall_periodPoint_lie fun τ => lie_eq_zero_comm.1 (by simp [zero, ← ad_mulVec])
  refine L.mem_periodPoints_of_trace_neg cube centre toMatrix toMatrix_lie fun x ne => ?_
  simpa using τ.posDef_polarizationForm.trace_mul_adjoint_pos
    (transpose_toMatrix_mul τ x) (by simpa using toMatrix_injective.ne ne)
variable (ι) in
abbrev Siegel.datum : HermitianDatum (spDim ι) where
  toLieLattice := lieLattice ι
  base := periodPoint (SiegelSpace.imDiagonal 1)
  base_mem := periodPoint_mem_periodPoints _
theorem Siegel.isEmbedding_periodPoint : Topology.IsEmbedding (periodPoint (ι := ι)) := by
  have continuous : Continuous (periodPoint (ι := ι)) :=
    (ofMatrix (ι := ι) (R := ℝ)).continuous_of_finiteDimensional.comp
      (SiegelSpace.continuous_complexStructure.const_smul (-(2⁻¹ : ℝ)))
  refine .of_comp continuous ((-2 : ℝ) • toMatrix).continuous_of_finiteDimensional ?_
  simpa [Function.comp_def, toMatrix_periodPoint] using
    SiegelSpace.isClosedEmbedding_complexStructure.isEmbedding
open NormedSpace in
theorem Siegel.range_periodPoint : Set.range (periodPoint (ι := ι)) = (datum ι).domain := by
  have connected := isPreconnected_range (isEmbedding_periodPoint (ι := ι)).continuous
  refine subset_antisymm (connected.subset_connectedComponentIn
    (Set.mem_range_self _) (Set.range_subset_iff.mpr periodPoint_mem_periodPoints)) fun y hy ↦ ?_
  obtain ⟨H, -, y_eq⟩ :=
    (HermitianDatum.mem_domain_iff_exists_innerAut HermitianDatum.base_mem_domain).1 hy
  let X := toMatrix H
  have conj : exp X * toMatrix (periodPoint (SiegelSpace.imDiagonal 1)) = toMatrix y * exp X :=
    y_eq ▸ exp_mul_map_eq_map_exp_mulVec_mul toMatrix (toMatrix_lie H) _
  have preserves : J ι ℝ * exp (-X) = exp Xᵀ * J ι ℝ :=
    mul_exp_eq_exp_mul (mem_sp_iff.1 (toMatrix_mem_sp H)).symm
  have symplectic : (exp X)ᵀ * J ι ℝ * exp X = J ι ℝ := by
    simp [← Matrix.exp_transpose, ← preserves, mul_assoc, ← Matrix.exp_add_of_commute]
  let γ : symplecticGroup ι ℝ := ⟨exp X, SymplecticGroup.mem_iff'.2 symplectic⟩
  refine ⟨γ • .imDiagonal 1, toMatrix_injective ((Matrix.isUnit_exp X).mul_right_cancel ?_)⟩
  simpa [← conj, toMatrix_periodPoint] using SiegelSpace.complexStructure_smul_mul _ γ
theorem Siegel.periodPoint_mem_domain (τ : SiegelSpace ι) : periodPoint τ ∈ (datum ι).domain :=
  range_periodPoint (ι := ι) ▸ Set.mem_range_self τ
theorem Siegel.ofMatrix_mem_domain {Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (square : ((2 : ℝ) • Y) ^ 2 = -1)
    (nonneg : (-J ι ℝ * Y).PosSemidef) : ofMatrix Y ∈ (datum ι).domain := by
  obtain ⟨τ, hτ⟩ := SiegelSpace.exists_complexStructure_eq (j := -((2 : ℝ) • Y))
    (by simpa using nonneg.smul (zero_le_two (α := ℝ))) (by rwa [neg_mul_neg, ← sq])
  simpa [periodPoint, hτ, smul_smul] using periodPoint_mem_domain τ
def Siegel.periodMatrix : (Fin (spDim ι) → ℝ) → SiegelSpace ι := Function.invFun periodPoint
@[simp] theorem Siegel.periodMatrix_periodPoint (τ : SiegelSpace ι) : periodMatrix (periodPoint τ) = τ :=
  Function.leftInverse_invFun isEmbedding_periodPoint.injective τ
theorem Siegel.periodPoint_periodMatrix {y : Fin (spDim ι) → ℝ} (hy : y ∈ (datum ι).domain) :
    periodPoint (periodMatrix y) = y :=
  Function.invFun_eq (range_periodPoint.ge hy)
def Siegel.conjMatrix (v : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Matrix (Fin (spDim ι)) (Fin (spDim ι)) R :=
  (ofMatrix ∘ₗ .mulLeftRight R (v, v⁻¹) ∘ₗ toMatrix).toMatrix'
theorem Siegel.conjMatrix_mulVec (v : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (x) :
    conjMatrix v *ᵥ x = ofMatrix (v * toMatrix x * v⁻¹) := LinearMap.toMatrix'_mulVec ..
@[simp] theorem Siegel.conjMatrix_one : conjMatrix (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = 1 :=
  ext_iff_mulVec.2 (by simp [conjMatrix_mulVec])
section Similitude
variable {v : Matrix (ι ⊕ ι) (ι ⊕ ι) R} {k : R} (unit : IsUnit v)
  (similitude : vᵀ * J ι R * v = k • J ι R)
include unit
theorem Siegel.conjMatrix_map (f : R →+* R') : (conjMatrix v).map f = conjMatrix (v.map f) := by
  have := unit.invertible
  have inverse : (v.map f)⁻¹ = v⁻¹.map f := inv_eq_left_inv (by simp [← Matrix.map_mul])
  exact LinearMap.map_toMatrix' f fun x => by simp [← ofMatrix_map, toMatrix_map, inverse]
theorem Siegel.conjMatrix_map_eq_one {f : R →+* R'} (one : v.map f = 1) : (conjMatrix v).map f = 1 := by
  rw [conjMatrix_map unit, one, conjMatrix_one]
include similitude
theorem Siegel.toMatrix_conjMatrix_mulVec (x) : toMatrix (conjMatrix v *ᵥ x) = v * toMatrix x * v⁻¹ := by
  have skew : (vᵀ * J ι R * v).IsAdjointPair (vᵀ * J ι R * v) (toMatrix x) (-toMatrix x) := by
    simp [IsAdjointPair, similitude, mem_sp_iff.1 (toMatrix_mem_sp x)]
  rw [conjMatrix_mulVec]
  exact toMatrix_ofMatrix <| mem_sp_iff.2 <| by
    simpa [IsAdjointPair] using (isAdjointPair_equiv _ _ _ v unit).1 skew
theorem Siegel.conjMatrix_mul (w) : conjMatrix (w * v) = conjMatrix w * conjMatrix v :=
  ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, conjMatrix_mulVec w, toMatrix_conjMatrix_mulVec unit similitude]
    simp [conjMatrix_mulVec, Matrix.mul_inv_rev, mul_assoc]
theorem Siegel.isUnit_conjMatrix : IsUnit (conjMatrix v) :=
  have := unit.invertible
  .of_mul_eq_one_right (conjMatrix v⁻¹) (by simp [← conjMatrix_mul unit similitude])
theorem Siegel.isEndomorphism_conjMatrix : (lieLattice ι).IsEndomorphism (conjMatrix v) :=
  LieLattice.isHom_iff_mulVec.2 fun x y => toMatrix_injective <| by
    simpa [toMatrix_lie, toMatrix_conjMatrix_mulVec unit similitude] using
      (v.lieConj unit.invertible).map_lie (toMatrix x) (toMatrix y)
end Similitude
theorem Matrix.symplecticGroup.similitude (γ : symplecticGroup ι R) :
    γ.1ᵀ * J ι R * γ.1 = (1 : R) • J ι R := by
  simpa using SymplecticGroup.mem_iff'.1 γ.2
theorem Siegel.map_conjMatrix_mulVec {γ : symplecticGroup ι ℤ} {x B}
    (intertwines : γ.1.map (↑) * toMatrix x = B * γ.1.map ((↑) : ℤ → ℝ)) :
    (conjMatrix γ.1).map (↑) *ᵥ x = ofMatrix B := by
  have unit : IsUnit (γ.1.map ((↑) : ℤ → ℝ)) :=
    (SymplecticGroup.isUnit γ).map (Int.castRingHom ℝ).mapMatrix
  have real : (conjMatrix γ.1).map (↑) = conjMatrix (γ.1.map ((↑) : ℤ → ℝ)) :=
    conjMatrix_map (SymplecticGroup.isUnit γ) (Int.castRingHom ℝ)
  have := unit.invertible
  rw [real, conjMatrix_mulVec, intertwines, mul_inv_cancel_right_of_invertible]
theorem Siegel.conjMatrix_mulVec_periodPoint (γ : symplecticGroup ι ℤ) (τ : SiegelSpace ι) :
    (conjMatrix γ.1).map (↑) *ᵥ periodPoint τ = periodPoint (γ • τ) :=
  map_conjMatrix_mulVec (by simpa [toMatrix_periodPoint] using! (τ.isComplexTorusHom_smul γ).symm)
def Siegel.symplecticAut : symplecticGroup ι ℤ →* (datum ι).aut :=
  let ρ : symplecticGroup ι ℤ →* Matrix (Fin (spDim ι)) (Fin (spDim ι)) ℤ :=
    { toFun γ := conjMatrix γ.1
      map_one' := conjMatrix_one
      map_mul' γ δ := conjMatrix_mul (SymplecticGroup.isUnit δ) (symplecticGroup.similitude δ) γ.1 }
  ρ.toHomUnits.codRestrict _ fun γ => HermitianDatum.mem_aut_iff_act_base_mem.2
    ⟨isEndomorphism_conjMatrix (SymplecticGroup.isUnit γ) (symplecticGroup.similitude γ),
      Set.mem_of_eq_of_mem (conjMatrix_mulVec_periodPoint γ _) (periodPoint_mem_domain _)⟩
theorem Siegel.coe_symplecticAut (γ : symplecticGroup ι ℤ) : (symplecticAut γ).1.1 = conjMatrix γ.1 := rfl
theorem Siegel.symplecticAut_smul_periodPoint (γ : symplecticGroup ι ℤ) (τ : SiegelSpace ι) :
    symplecticAut γ • periodPoint τ = periodPoint (γ • τ) :=
  conjMatrix_mulVec_periodPoint γ τ
end
end
end

-- Lib.Automorphic.Cusp.MaximumPrinciple
section
open ChartedSet Matrix Complex Filter Topology
namespace HermitianDatum
variable {n k b : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {x y : Fin n → ℝ}
  {f : (Fin n → ℝ) → ℂ} {M : ℝ} {U : Submodule ℚ (Fin n → ℚ)} {τ : GrowthScale} {s : ℕ}
theorem CuspPosition.peterssonNorm_le_exp (c : D.CuspPosition y b) (hk : 0 < k)
    (hf : f ∈ D.boundedForms Γ k) [Γ.FiniteIndex]
    (bound : ∀ x ∈ D.domain, D.peterssonNorm k f x ≤ M) :
    D.peterssonNorm k f y ≤ 2 ^ (n * k) * M * Real.exp (-(‖c.depth‖ / Γ.index)) := by
  obtain zero | ne := eq_or_ne c.depth 0
  · grw [zero, ← bound y c.isTranslate.1, ← one_le_pow₀ one_le_two] <;> simp [peterssonNorm_nonneg]
  have : Nonempty (Fin c.m) := (Function.ne_iff.1 ne).nonempty
  obtain ⟨j, largest : |c.depth j| = _⟩ := (IsGreatest.pi_norm c.depth).1
  rw [abs_of_nonneg (c.depth_nonneg j)] at largest
  have hx := c.isThick.mem
  let e : Fin c.m → ℕ := Pi.single j 1
  obtain ⟨p, hp⟩ := c.exists_isTranslate (fun l => I * c.depth l - I * ‖c.depth‖ * e l)
    (fun l => by obtain rfl | ne := eq_or_ne l j <;> simp [e, *, c.depth_nonneg]) c.x hx
  calc _ = D.peterssonNorm k f (D.translate (c.translation (I * ‖c.depth‖ * e ·)) p) := by
        simp [← hp.translate_mul, ← AddChar.map_add_eq_mul, Pi.add_def,
          c.isTranslate.translate_eq]
    _ ≤ _ := c.toCusp.peterssonNorm_le_exp hk hf bound hp.1 (by simp [e]) (norm_pos_iff.2 ne)
theorem exists_peterssonNorm_le_exp (hk : 0 < k) (hf : f ∈ D.boundedForms Γ k) [Γ.FiniteIndex] :
    ∃ C ≥ 0, ∀ {y b} (c : D.CuspPosition y b),
      D.peterssonNorm k f y ≤ C * Real.exp (-(‖c.depth‖ / Γ.index)) :=
  have ⟨M, le_M⟩ := hf.2.2
  ⟨2 ^ (n * k) * M, by positivity [peterssonNorm_nonneg.trans (le_M _ base_mem_domain)],
    (·.peterssonNorm_le_exp hk hf le_M)⟩
theorem CuspPosition.im_mul_depth_nonneg (c : D.CuspPosition y b) {ζ : ℂ} (hζ : 0 ≤ ζ.im) (j) :
    0 ≤ (ζ * c.depth j).im := by
  simpa using mul_nonneg hζ (c.depth_nonneg j)
theorem CuspPosition.isHolomorphicMap_ray (c : D.CuspPosition y b)
    (hU : D.IsNormalisedSubalgebra U y) (mem : c.combination c.depth ∈ U.realSpan) :
    ChartedSet.IsHolomorphicMap (D.slice U y) D.harishChandraCoord
      (fun ζ : ℂ => D.translate (c.translation (ζ * c.depth ·)) c.x) {ζ | 0 ≤ ζ.im} := by
  have hx := c.isThick.mem
  let z (ζ : ℂ) (j) := ζ * c.depth j
  let β (ζ) := D.translate (c.translation (z ζ)) c.x
  refine .of_locally fun ζ hζ => ⟨β, ?_, .rfl⟩
  have upper := c.im_mul_depth_nonneg hζ
  have holomorphic : D.IsHolomorphicMap β {ζ} :=
    Cusp.isHolomorphicMap_translate (isHolomorphicMap_const hx) (.pi fun _ => by fun_prop)
      (Cusp.isTranslate_translate hx upper)
  suffices inside : ∀ᶠ ω in 𝓝 ζ, β ω ∈ D.slice U y from
    { holomorphic with eventually_mem := forall_eq.2 inside }
  have near : ∀ᶠ ω in 𝓝 ζ, ∀ j, -1 ≤ (z ω j).im := eventually_all.2 fun j =>
    (Continuous.tendsto (by fun_prop) ζ).eventually_const_le (neg_one_lt_zero.trans_le (upper j))
  filter_upwards [near] with ω hω
  obtain ⟨w, hw⟩ := c.exists_isTranslate_of_neg_le_im hx (fun _ => zero_le_one)
    (by grw [c.hodgeNormSq_sum_le, pi_norm_const_le, norm_one, one_pow]) hω
  rw [show β ω = w from hw.translate_eq, ← slice_eq_of_mem (c.mem_slice hU mem)]
  refine (hU.of_mem_slice (c.mem_slice hU mem)).mem_slice_of_isTranslate ?_ hw
  convert Submodule.smul_mem _ ω (Submodule.ofReal_mem_piBaseChange_iff.2 mem)
  ext
  simp [z, c.combination_apply, Finset.mul_sum, mul_assoc]
namespace IsSmallSlice
variable (slice : D.IsSmallSlice U y τ s)
include slice
theorem peterssonNorm_le_pow_mul
    (hf : ChartedSet.IsHolomorphic (D.slice U y) D.harishChandraCoord f)
    (moderate : IsPolyBounded (𝓟 (D.slice U y)) f id)
    (bound : ∀ z ∈ D.thickPart U y (τ (s + 40)), D.peterssonNorm k f z ≤ M)
    {κ : ℝ} (hx : x ∈ D.thickPart U y κ) : D.peterssonNorm k f x ≤ (2 * κ) ^ (n * k) * M := by
  replace slice := slice.of_mem_slice hx.1
  simp only [thickPart, ← slice_eq_of_mem hx.1] at hf moderate bound
  obtain ⟨c, mem, near, -⟩ := slice.exists_cuspPosition_of_isThick hx.2
  have hβ := c.isHolomorphicMap_ray slice.isNormalisedSubalgebra mem
  have ho := c.isThick.mem
  let z (ζ : ℂ) (j) := ζ * c.depth j
  let β (ζ) := D.translate (c.translation (z ζ)) c.x
  let F (ζ) := c.slashValue k f c.x (z ζ)
  have translate (ζ : ℂ) (hζ : 0 ≤ ζ.im) := c.isTranslate_translate ho (c.im_mul_depth_nonneg hζ)
  have holomorphic (ζ : ℂ) (hζ : 0 ≤ ζ.im) : DifferentiableAt ℂ F ζ :=
    have parameters : AnalyticAt ℂ z ζ := .pi fun _ => by fun_prop
    (Cusp.analyticAt_slashValue ho parameters (c.im_mul_depth_nonneg hζ)
      (hf.analyticOnNhd_comp hβ ζ hζ)).differentiableAt
  have F_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ D.peterssonNorm k f (β ζ) :=
    Cusp.norm_slashValue_le_peterssonNorm (c.im_mul_depth_nonneg hζ) (translate ζ hζ)
  have ray : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) β id :=
    (Cusp.isPolyBounded_translate ho).comp_tendsto
      (tendsto_principal_principal.2 fun _ => c.im_mul_depth_nonneg)
      (.pi fun j => isPolyBounded_self.mul (isPolyBounded_const _))
  have growth : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) F id :=
    (moderate.comp_tendsto hβ.mapsTo.tendsto ray).norm.of_le <| eventually_principal.2 fun ζ hζ =>
      (F_le hζ).trans (peterssonNorm_le_norm (translate ζ hζ).1)
  have real (t : ℝ) : ‖F t‖ ≤ M :=
    have ht : 0 ≤ (t : ℂ).im := (ofReal_im t).ge
    have thick : D.IsThick (τ (s + 40)) (β t) :=
      c.isThick_of_isTranslate (r := t • c.depth) (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity)) (by simpa using translate t ht)
    (F_le ht).trans (bound _ ⟨hβ.mapsTo ht, thick⟩)
  have maximum : ‖F I‖ ≤ M := norm_le_of_norm_ofReal_le holomorphic growth real (by simp)
  exact (c.peterssonNorm_le_norm_slashValue near k f).trans
    (mul_le_mul_of_nonneg_left maximum (pow_pos near.pos _).le)
theorem eqOn_zero_of_forall_le_div
    (hf : f ∈ bounded (D.slice U y) D.harishChandraCoord D.kernelMetric k) {κ l : ℕ}
    (gain : κ * (n * k) < l)
    (improves : ∀ B, (∀ w ∈ D.thickPart U y κ, D.peterssonNorm k f w ≤ B) →
      ∀ z ∈ D.thickPart U y (τ (s + 40)), D.peterssonNorm k f z ≤ B / 2 ^ l) :
    Set.EqOn f 0 (D.slice U y) := by
  have moderate : IsPolyBounded (𝓟 (D.slice U y)) f id :=
    isPolyBounded_of_mem_bounded (Set.sep_subset ..) hf
  have zero : ∀ z ∈ D.thickPart U y (τ (s + 40)), D.peterssonNorm k f z ≤ 0 :=
    Real.le_of_forall_le_half (hf.2.imp fun _ le w hw => le w hw.1) fun M hM bound z hz => calc
      _ ≤ (2 * κ) ^ (n * k) * M / 2 ^ l :=
        improves _ (fun _ => slice.peterssonNorm_le_pow_mul hf.1 moderate bound) z hz
      _ ≤ (2 ^ κ) ^ (n * k) * M / 2 ^ (κ * (n * k) + 1) := by
        have base : (2 * κ : ℝ) ≤ 2 ^ κ := mod_cast Nat.mul_le_pow (by simp) κ
        grw [base, pow_le_pow_right₀ one_le_two (Nat.add_one_le_iff.2 gain)]
      _ = (0 + M) / 2 := by simp [pow_succ, pow_mul, field]
  intro x hx
  obtain ⟨κ, thick⟩ := exists_isThick hx.1
  have nonpos : D.peterssonNorm k f x ≤ 0 := by
    simpa using slice.peterssonNorm_le_pow_mul hf.1 moderate zero ⟨hx, thick⟩
  exact not_not.1 ((peterssonNorm_pos_iff hx.1).not.1 nonpos.not_gt)
end IsSmallSlice
end HermitianDatum
end

-- Lib.Abelian.Galois.Zarhin
section
open Matrix ProfiniteInt SiegelSpace
open scoped Kronecker
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def zarhinBlocks {R : Type} [CommRing R] (A B : Matrix κ κ R) :
    Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) R :=
  fromBlocks ((1 : Matrix (Fin 4) (Fin 4) R) ⊗ₖ A) 0 0 ((1 : Matrix (Fin 4) (Fin 4) R) ⊗ₖ B)
variable (κ) in
def zarhinInclusion (r : Fin 4 ⊕ Fin 4) : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) κ ℤ :=
  (1 : Matrix _ _ ℤ).submatrix id (Equiv.sumProdDistrib _ _ κ ⟨r, ·⟩)
theorem zarhinBlocks_mul_zarhinInclusion {R : Type} [CommRing R] (B : Matrix κ κ R) (r) :
    zarhinBlocks B B * (zarhinInclusion κ r).map (Int.cast : ℤ → R) =
      (zarhinInclusion κ r).map (Int.cast : ℤ → R) * B := by
  ext (⟨s, x⟩ | ⟨s, x⟩) y <;> cases r <;>
    simp [zarhinBlocks, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply, ite_and]
theorem isComplexTorusHom_transpose_zarhinInclusion (i j : Matrix κ κ ℝ) (r) :
    IsComplexTorusHom (zarhinBlocks i j) (if r.isLeft then i else j) (zarhinInclusion κ r)ᵀ := by
  ext y (⟨s, x⟩ | ⟨s, x⟩) <;> cases r <;>
    simp [zarhinBlocks, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply, ite_and]
theorem exists_transpose_mul_self_eq {n : ℤ} (nonneg : 0 ≤ n) :
    ∃ a : Matrix (Fin 4) (Fin 4) ℤ, aᵀ * a = n • 1 := by
  lift n to ℕ using nonneg
  obtain ⟨p, q, r, s, rfl⟩ := Nat.sum_four_squares n
  use !![p, -q, -r, -s; q, p, -s, r; r, s, p, -q; s, -r, q, p]
  ext i k
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;> simp <;> ring
section Form
variable {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {a : Matrix (Fin 4) (Fin 4) ℤ}
variable (E a) in
def zarhinSublattice : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ :=
  fromBlocks (1 ⊗ₖ E) 0 (-a ⊗ₖ 1) 1
theorem det_zarhinSublattice : (zarhinSublattice E a).det = E.det ^ 4 := by
  simp [zarhinSublattice, det_kronecker]
theorem zarhinBlocks_mul_zarhinSublattice {R : Type} [CommRing R] {A B : Matrix κ κ R}
    (comm : A * E.map (↑) = E.map (↑) * B) : zarhinBlocks A B * (zarhinSublattice E a).map (↑) =
      (zarhinSublattice E a).map (↑) * zarhinBlocks B B := by
  simp [zarhinSublattice, zarhinBlocks, fromBlocks_map, Matrix.map_neg, map_kronecker Int.cast_mul,
    fromBlocks_multiply, ← mul_kronecker_mul, comm]
theorem IsRiemannForm.exists_unimodular (hE : IsRiemannForm j E) :
    ∃ a F, IsRiemannForm (zarhinBlocks (-jᵀ) j) F ∧ IsUnit F ∧
      (zarhinSublattice E a)ᵀ * F * zarhinSublattice E a = zarhinBlocks E E := by
  obtain ⟨a, ha : aᵀ * a = (E.det ^ 2 - 1) • 1⟩ := exists_transpose_mul_self_eq
    (Int.le_sub_one_of_lt (sq_pos_of_ne_zero hE.det_ne_zero))
  let S := zarhinSublattice E a
  let F : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ :=
    fromBlocks (1 ⊗ₖ (-E.det • E.adjugate)) (-aᵀ ⊗ₖ 1) (a ⊗ₖ 1) (1 ⊗ₖ E)
  have triangular : F * S = fromBlocks (-1) (-aᵀ ⊗ₖ 1) 0 (1 ⊗ₖ E) := by
    simp only [F, S, zarhinSublattice, fromBlocks_multiply, ← mul_kronecker_mul, adjugate_mul,
      ha, neg_mul, mul_neg, kronecker_smul, smul_kronecker, smul_mul_assoc, one_mul, mul_one,
      one_kronecker_one]
    simp [sq, sub_eq_add_neg]
  have pullback : Sᵀ * F * S = zarhinBlocks E E := by
    rw [mul_assoc, triangular]
    simp only [S, zarhinSublattice, fromBlocks_transpose, (hE.one_kronecker _).transpose_eq]
    simp [zarhinBlocks, fromBlocks_multiply, ← kroneckerMap_transpose, ← mul_kronecker_mul]
  have hom : IsComplexTorusHom (zarhinBlocks j j) (zarhinBlocks (-jᵀ) j) S :=
    zarhinBlocks_mul_zarhinSublattice hE.isComplexTorusHom_dual
  have riemann : IsRiemannForm (zarhinBlocks j j) (zarhinBlocks E E) :=
    (hE.one_kronecker _).fromBlocks (hE.one_kronecker _)
  have index : S.det = E.det ^ 4 := det_zarhinSublattice
  have det_one : F.det = 1 := by
    simpa [index, zarhinBlocks, det_kronecker, hE.det_ne_zero] using congr(det $pullback)
  exact ⟨a, F, .of_comap hom (by rwa [pullback]),
    by simp [isUnit_iff_isUnit_det, det_one], pullback⟩
end Form
structure ZarhinModel (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) where
  isRiemannForm : IsRiemannForm j E
  gluingMatrix : Matrix (Fin 4) (Fin 4) ℤ
  periodMatrix : SiegelSpace (Fin 4 × κ)
  iso : GL (Fin 4 × κ ⊕ Fin 4 × κ) ℤ
  isComplexTorusHom : IsComplexTorusHom (zarhinBlocks (-jᵀ) j) periodMatrix.complexStructure iso.1
  pullback : (iso.1 * zarhinSublattice E gluingMatrix)ᵀ * -J _ ℤ *
    (iso.1 * zarhinSublattice E gluingMatrix) = zarhinBlocks E E
  isReduced : periodMatrix.IsReduced
theorem IsRiemannForm.nonempty_zarhinModel {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
    (hE : IsRiemannForm j E) : Nonempty (ZarhinModel j E) := by
  obtain ⟨a, F, riemann, unit, restrict⟩ := hE.exists_unimodular
  obtain ⟨W, Q, isReduced, hom, rfl : F = Qᵀ * -J _ ℤ * Q⟩ := riemann.exists_eq_pullback_principal
  obtain ⟨Q, rfl⟩ : IsUnit Q := isUnit_of_mul_isUnit_right unit
  exact ⟨{
    isRiemannForm := hE, gluingMatrix := a, periodMatrix := W, iso := Q, isComplexTorusHom := hom,
    pullback := (pullback_mul ..).trans restrict, isReduced }⟩
namespace ZarhinModel
variable {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} (Z : ZarhinModel j E)
def isogeny : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ :=
  Z.iso.1 * zarhinSublattice E Z.gluingMatrix
def incl : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) κ ℤ := Z.isogeny * zarhinInclusion κ (.inr 0)
def proj : Matrix κ (Fin 4 × κ ⊕ Fin 4 × κ) ℤ := (zarhinInclusion κ (.inr 0))ᵀ * Z.iso⁻¹.1
theorem proj_mul_incl : Z.proj * Z.incl = 1 :=
  let i := zarhinInclusion κ (.inr 0)
  calc _ = iᵀ * (Z.iso⁻¹.1 * (Z.iso.1 * zarhinSublattice E Z.gluingMatrix) * i) := by
        simp only [proj, incl, isogeny, i, Matrix.mul_assoc]
    _ = 1 := by
        ext
        simp [i, zarhinSublattice, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply, eq_comm]
theorem proj_mulVec_incl_mulVec (x : κ → ℝ) : Z.proj.map (↑) *ᵥ (Z.incl.map (↑) *ᵥ x) = x := by
  simp [mulVec_mulVec, ← Matrix.map_mul_intCast, Z.proj_mul_incl]
theorem det_isogeny_ne_zero : Z.isogeny.det ≠ 0 := by
  simp [isogeny, det_zarhinSublattice, Z.isRiemannForm.det_ne_zero, Z.iso.det_ne_zero]
theorem isComplexTorusHom_isogeny :
    IsComplexTorusHom (zarhinBlocks j j) Z.periodMatrix.complexStructure Z.isogeny :=
  Z.isComplexTorusHom.mul (zarhinBlocks_mul_zarhinSublattice Z.isRiemannForm.isComplexTorusHom_dual)
theorem isComplexTorusHom_incl : IsComplexTorusHom j Z.periodMatrix.complexStructure Z.incl :=
  Z.isComplexTorusHom_isogeny.mul (zarhinBlocks_mul_zarhinInclusion j _)
theorem isComplexTorusHom_proj : IsComplexTorusHom Z.periodMatrix.complexStructure j Z.proj :=
  (isComplexTorusHom_transpose_zarhinInclusion _ j (.inr 0)).mul
    (Z.isComplexTorusHom.of_mul_eq_one Z.iso.mul_inv)
theorem form_eq : Z.inclᵀ * (-J (Fin 4 × κ) ℤ) * Z.incl = E :=
  let i := zarhinInclusion κ (.inr 0)
  calc _ = iᵀ * (Z.isogenyᵀ * -J _ ℤ * Z.isogeny) * i := pullback_mul ..
    _ = iᵀ * zarhinBlocks E E * i := congr(_ * $Z.pullback * _)
    _ = E := by
        ext
        simp [i, zarhinBlocks, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply]
theorem eq_zero_of_forall_mul_eq_zero
    {y : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ}
    (kills : ∀ ψ, IsComplexTorusHom j Z.periodMatrix.complexStructure ψ → y * ψ = 0) : y = 0 := by
  have factor (r) : y * Z.isogeny * zarhinInclusion κ r = 0 := (Matrix.mul_assoc ..).trans
    (kills _ (Z.isComplexTorusHom_isogeny.mul (zarhinBlocks_mul_zarhinInclusion j r)))
  have zero : y * Z.isogeny = 0 := by
    ext p q
    obtain ⟨⟨r, l⟩, rfl⟩ := (Equiv.sumProdDistrib _ _ κ).surjective q
    simpa [zarhinInclusion, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (factor r) p l
  exact funext fun p ↦ eq_zero_of_vecMul_eq_zero Z.det_isogeny_ne_zero (congrFun zero p)
variable {σ : ℂ ≃+* ℂ} {U : Matrix κ κ ProfiniteInt} (hU : IsTorusMarking σ j E j E U)
include hU
theorem exists_isMarking : ∃ u, IsMarking σ Z.periodMatrix Z.periodMatrix u ∧
    u * Z.incl.map ((↑) : ℤ → ProfiniteInt) = Z.incl.map ((↑) : ℤ → ProfiniteInt) * U ∧
    ∀ (N : ℕ) [NeZero N], U.map (reduce N) = 1 → u.map (reduce N) = 1 := by
  let e : ℤ → ProfiniteInt := (↑)
  have unit : IsUnit Uᵀ := by simpa using hU.isUnit Z.isRiemannForm.det_ne_zero
  obtain ⟨A, dual : cyclotomic σ • 1 = Uᵀ * A⟩ := unit.dvd
  have comm : A * E.map e = E.map e * U :=
    unit.mul_left_cancel <|
      calc Uᵀ * (A * E.map e) = cyclotomic σ • E.map e := by simp [← mul_assoc, ← dual]
        _ = Uᵀ * (E.map e * U) := by rw [← mul_assoc, hU.map_form]
  let Q := GeneralLinearGroup.map (Int.castRingHom ProfiniteInt) Z.iso
  let u := Q.1 * zarhinBlocks A U * Q⁻¹.1
  have isogeny : u * Z.isogeny.map e = Z.isogeny.map e * zarhinBlocks U U := by
    have u_mul : u * Z.iso.1.map e = Z.iso.1.map e * zarhinBlocks A U :=
      Q.inv_mul_cancel_right _
    rw [isogeny, map_mul_intCast, ← mul_assoc, u_mul, mul_assoc,
      zarhinBlocks_mul_zarhinSublattice comm, mul_assoc]
  have hom := Z.isComplexTorusHom_isogeny
  have det_ne := Z.det_isogeny_ne_zero
  have power : IsTorusMarking σ (zarhinBlocks j j) (zarhinBlocks E E) (zarhinBlocks j j)
      (zarhinBlocks E E) (zarhinBlocks U U) := (hU.one_kronecker _).fromBlocks (hU.one_kronecker _)
  rw [← Z.pullback] at power
  refine ⟨u, power.of_comap hom hom det_ne det_ne isogeny, ?_, fun N _ level ↦ ?_⟩
  · rw [incl, map_mul_intCast, ← Matrix.mul_assoc, isogeny, Matrix.mul_assoc,
      zarhinBlocks_mul_zarhinInclusion, Matrix.mul_assoc]
  obtain _ | _ := isEmpty_or_nonempty κ
  · exact Subsingleton.elim ..
  have roots : reduce N (cyclotomic σ) = 1 :=
    hU.reduce_cyclotomic_eq_one Z.isRiemannForm.det_ne_zero level
  have dual_one : A.map (reduce N) = 1 := by
    simpa [transpose_map, map_smul', roots, level] using congr(($dual).map (reduce N)).symm
  have blocks : (zarhinBlocks A U).map (reduce N) = 1 := by
    simp [zarhinBlocks, fromBlocks_map, map_kronecker (map_mul _), dual_one, level]
  calc u.map (reduce N) = (Q.1 * Q⁻¹.1).map (reduce N) := by
        simp only [u, Matrix.map_mul, blocks, mul_one]
    _ = 1 := by simp
end ZarhinModel
end
end
