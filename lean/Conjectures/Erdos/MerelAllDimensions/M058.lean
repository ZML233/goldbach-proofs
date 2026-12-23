import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M057

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.ModP.SpectralMeasure.Main
section
open Set MetricLattice CompleteMetricLattice
open scoped NNReal
namespace ModP
open Indicator
variable {p : ℕ} [Fact p.Prime] (W : GaussianModel (AlgebraicClosure (ZMod p))) (𝔥 : ℝ≥0) [NeZero 𝔥]
theorem exists_spectralMeasure : Nonempty (SpectralMeasure W 𝔥) := by
  have one_lt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have measurable : Measurable (fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)) := by fun_prop
  refine ⟨{
    part n := {
      toFun U := outerPart (arcPart W n) ((fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)) ⁻¹' U)
      map_sup' _ _ := by simp [outerPart_union]
      map_inf' U V := by simpa using outerPart_arcPart_inter (measurable U.2) (measurable V.2)
      map_top' := outerPart_arcPart_univ
      map_bot' := by simp [outerPart] }
    val_part n U := ?_
    restrict_part_le _ _ := restrict_outerPart_le ..
    step_leastSaturating {n θ Y} pos killed := ?_ }⟩
  ·
    have substitution := Real.measurePreserving_rpow_div (b := 𝔥) one_lt (NeZero.pos 𝔥)
    calc val (outerPart (arcPart W n) ((fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)) ⁻¹' U))
      _ = n * (Real.log p * MeasureTheory.volume.real ((fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)) ⁻¹' U ∩ Icc 0 1)) := by
        rw [val_outerPart_arcPart (measurable U.2)]
        simp [val_eq_norm_sq, norm_one_sq, mul_assoc]
      _ = n * (periodMeasure p 𝔥).real U := by
        rw [← substitution.measureReal_preimage U.2.nullMeasurableSet]
        simp [Real.log_nonneg one_lt.le]
  ·
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, p ^ s = θ :=
      ⟨_, NNReal.eq (Real.rpow_logb (one_pos.trans one_lt) one_lt.ne' pos)⟩
    have half : (fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)) ⁻¹' {μ | (p ^ s : ℝ≥0) ≤ 𝔥 * μ} = Ici s := Set.ext fun u => by
      simp [mul_div_cancel₀, NeZero.ne, Real.rpow_le_rpow_left_iff one_lt]
    calc Y.family.leastSaturating.step (p ^ s)
      _ = keepArc s 1 Y := by simp [keepArc]
      _ = outerPart (arcPart W n) (Ici s) ⊓ Y := keepArc_eq_outerPart_inf killed
      _ = outerPart (arcPart W n) ((fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)) ⁻¹' {μ | (p ^ s : ℝ≥0) ≤ 𝔥 * μ}) ⊓ Y := by rw [half]
end ModP
end

-- Lib.Valuation.Inertia.FrobeniusLift
section
namespace PadicPlace
open NumberField IsDedekindDomain
variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)
noncomputable def inertia : Subgroup (ℂ ≃+* ℂ) :=
  (v.ring.inertia _).copy {τ | v.IsFrobeniusPow 0 τ} <|
    Set.ext fun _ ↦ ValuationSubring.isFrobenius_one_iff
noncomputable abbrev inertiaField : IntermediateField ℚ ℂ := FixedPoints.intermediateField v.inertia
theorem le_inertiaField_of_not_dvd_discr {k : IntermediateField ℚ ℂ} [NumberField k]
    (not_dvd : ¬ p ∣ (discr k).natAbs) : k ≤ v.inertiaField := by
  classical
  intro a ha ⟨φ, inertial⟩
  have fixes : (AlgEquiv.arrowCongr .refl φ.toRatAlgEquiv : Equiv.Perm (k →ₐ[ℚ] ℂ)) = 1 :=
    Equiv.Perm.sum_cycleType_sub_one_eq_zero.1 <| by_contra fun ne ↦ not_dvd <|
      (dvd_pow_self p ne).trans
        (pow_sum_cycleType_sub_one_dvd_discr v.valuation_natCast_lt_one inertial.mem_inertia)
  exact congr($fixes k.val ⟨a, ha⟩)
section Unramified
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ]
    [IsScalarTower K L ℂ] [NumberField K]
omit [NumberField K] in
theorem mem_ring_inertiaField {y : ℂ} (fixed : y ∈ v.inertiaField) : y ∈ v.ring.inertiaField K :=
  fun σ ↦ fixed ⟨σ.1.toRingEquiv, ValuationSubring.isFrobenius_one_iff.2 σ.2⟩
theorem exists_valuation_eq_of_mem_inertiaField {y : ℂ} (integral : IsIntegral K y)
    (fixed : y ∈ v.ring.inertiaField K) :
    ∃ c, v.ring.valuation y = v.ring.valuation (algebraMap K ℂ c) := by
  let Ω := algebraicClosure K ℂ
  let O := v.ring.comap (algebraMap Ω ℂ)
  lift y to Ω using integral
  have mem : y ∈ O.inertiaField K := fun ⟨σ, hσ⟩ ↦ by
    have congruent (x : Ω) (mem : x ∈ O) : v.abs (σ x - x) < 1 :=
      ring_valuation_lt_one_iff.1 ((v.ring.valuation_comap_lt_one_iff _).1 (hσ x mem))
    obtain ⟨τ, inertial, eq⟩ :=
      v.exists_isFrobeniusPow_apply_eq (f := 0) Ω.val (Ω.val.comp σ.toAlgHom)
        (by simpa using! congruent)
    exact Subtype.ext ((eq y).symm.trans (fixed ⟨τ, inertial.mem_inertia⟩))
  obtain ⟨c, same⟩ :=
    O.exists_valuation_eq_of_mem_inertiaField (AlgEquiv.isLocallyConstant_smul K) mem
  exact ⟨c, (v.ring.isEquiv_valuation_comap _).eq_iff.1 same.symm⟩
variable [NumberField L]
theorem ramificationIdx_eq_one_of_inertia_fixed {Q : HeightOneSpectrum (𝓞 L)}
    (below : v.abs.LiesOver (Place.finite Q).abs)
    (fixes : ∀ x : L, algebraMap L ℂ x ∈ v.ring.inertiaField K) :
    Q.asIdeal.ramificationIdx (𝓞 K) = 1 :=
  Q.ramificationIdx_eq_one_of_valuation_eq below.comap_valuationSubring fun x ↦
    v.exists_valuation_eq_of_mem_inertiaField (IsIntegral.of_finite K x).algebraMap (fixes x)
end Unramified
variable {v} in
theorem abs_inertia_smul (τ : v.inertia) (z : ℂ) : v.abs (τ • z) = v.abs z := τ.2.abs_map z
end PadicPlace
end

-- Lib.Padic.Ramification.Ax
section
open Finset IsLocalRing MulAction PowerSeries
open scoped NNReal
theorem PowerSeries.derivative_binomialSeries (δ : ℂ) :
    (binomialSeries ℂ δ).derivative = δ • binomialSeries ℂ (δ - 1) := by
  ext k
  simpa [coeff_derivative, mul_comm] using Ring.choose_smul_choose δ k.succ_pos
namespace PadicPlace
variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {J : Subgroup v.inertia} {x : ℂ} {ρ : ℝ≥0}
variable (v) in
theorem exists_binomialSeries_mem_boundedSeries (hρ : 1 < ρ) : ∃ ε > 0, ∀ {δ}, ∀ s ∈ v.padicInt,
    v.abs (δ - s) < ε → (PowerSeries.binomialSeries (R := ℂ) ℂ) δ ∈ v.valuation.boundedSeries ρ := by
  have integral (s) (hs : s ∈ v.padicInt) : (PowerSeries.binomialSeries (R := ℂ) ℂ) s ∈ v.valuation.boundedSeries 1 := by
    obtain ⟨s, rfl⟩ := mem_padicInt_iff.1 hs
    intro k
    have natural : v.ofPadic (Ring.choose s k).1 = Ring.choose (v.ofPadic s) k :=
      Ring.map_choose (v.ofPadic.comp PadicInt.Coe.ringHom) s k
    simpa [natural] using! (abs_ofPadic (v := v) _).trans_le (Ring.choose s k).2
  obtain ⟨e, slow⟩ := v.valuation.exists_subset_boundedSeries_of_ode Fact.out
    v.isPadic_abs.apply_prime_lt_one hρ
  refine ⟨v.abs (p ^ e), v.abs.pos (NeZero.ne _), fun {δ} s hs near ↦ ?_⟩
  set η := δ - s
  have solves : ((PowerSeries.binomialSeries (R := ℂ) ℂ) η).derivative = η • ((PowerSeries.binomialSeries (R := ℂ) ℂ) (-1) * (PowerSeries.binomialSeries (R := ℂ) ℂ) η) := by
    rw [derivative_binomialSeries, ← binomialSeries_add, neg_add_eq_sub]
  let θ : v.valuation.boundedSeries 1 := ⟨_, integral (-1) (by simp)⟩
  have small : (PowerSeries.binomialSeries (R := ℂ) ℂ) η ∈ v.valuation.boundedSeries ρ :=
    slow near.le {(PowerSeries.binomialSeries (R := ℂ) ℂ) η} (by simp)
      (forall_eq.2 ⟨_, Submodule.mem_span_singleton.2 ⟨θ, rfl⟩, solves⟩) rfl
  simpa [η, ← binomialSeries_add] using
    mul_mem small (Valuation.boundedSeries_mono hρ.le (integral s hs))
variable {c : ℂ} {f g : ℂ⟦X⟧} (lt : ρ < v.valuation c) (hf : f ∈ v.valuation.boundedSeries ρ)
  (f_ne : coeff 0 f ≠ 0)
include lt hf f_ne
theorem exists_eq_smul_rescale : ∃ a ≠ (0 : ℂ), ∃ F : v.ring⟦X⟧,
    F.map (residue _) ≠ 0 ∧ f = a • rescale c (F.map v.ring.subtype) := by
  let w := v.valuation
  let m (k : ℕ) := coeff k f / c ^ k
  have pos : 0 < w (m 0) := by simpa [m, zero_lt_iff] using f_ne
  have decay (k : ℕ) : w (m k) ≤ (ρ / w c) ^ k := by grw [map_div₀, map_pow, hf k, div_pow]
  have null := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one lt.pos).2 lt)
  have small : ∀ᶠ k in .cocompact ℕ, w (m k) ≤ w (m 0) := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact (null.eventually_le_const pos).mono fun k ↦ (decay k).trans
  obtain ⟨j, le⟩ : ∃ j, ∀ k, w (m k) ≤ w (m j) :=
    continuous_of_discreteTopology.exists_forall_ge' 0 small
  have ne : m j ≠ 0 := w.pos_iff.1 (pos.trans_le (le 0))
  have mem (k) : m k / m j ∈ v.ring := (map_div₀ w ..).trans_le (div_le_one_of_le₀ (le k) zero_le)
  let F : v.ring⟦X⟧ := .mk fun k ↦ ⟨m k / m j, mem k⟩
  have one : coeff j F = 1 := Subtype.ext (by simp [F, ne])
  refine ⟨m j, ne, F, fun zero ↦ by simpa [one] using congr(coeff j $zero), ext fun k ↦ ?_⟩
  calc coeff k f = c ^ k * m k := by simp [m, mul_div_cancel₀, w.pos_iff.1 lt.pos]
    _ = m j * (c ^ k * (m k / m j)) := by field_simp
    _ = _ := by simp [F]
theorem exists_abs_coeff_derivative_mul_div_le (hρ : 1 < ρ) (hg : g ∈ v.valuation.boundedSeries ρ)
    (g_ne : coeff 0 g ≠ 0) : ∃ n, coeff n (f * g) ≠ 0 ∧
      v.abs (coeff n ((1 + X) * f.derivative * g) / coeff n (f * g)) ≤ v.abs c := by
  let Φ := (rescale c).comp (map v.ring.subtype)
  obtain ⟨a, a_ne, F, F_ne, rfl : f = a • Φ F⟩ := exists_eq_smul_rescale lt hf f_ne
  obtain ⟨b, b_ne, G, G_ne, rfl : g = b • Φ G⟩ := exists_eq_smul_rescale lt hg g_ne
  obtain ⟨n, gauss⟩ := exists_coeff_ne_zero_iff_ne_zero.2 (mul_ne_zero F_ne G_ne)
  rw [← map_mul, coeff_map, residue_ne_zero_iff_isUnit] at gauss
  have ne : c ≠ 0 := v.valuation.pos_iff.1 lt.pos
  let d : v.ring :=
    ⟨c⁻¹, (map_inv₀ v.valuation c).trans_le (inv_le_one_of_one_le₀ (hρ.trans lt).le)⟩
  let H := (1 + d • X) * F.derivative
  have chain_rule : (Φ F).derivative = c • Φ F.derivative := by
    ext k
    simp [Φ, coeff_derivative]
    ring
  have factor : 1 + X = Φ (1 + d • X) := by
    ext k
    by_cases k = 1 <;> simp [Φ, d, coeff_X, *]
  have derived : (1 + X) * (a • Φ F).derivative = (c * a) • Φ H := by
    simp [H, ← factor, chain_rule, smul_smul, mul_comm]
  obtain ⟨r, multiple⟩ : coeff n (F * G) ∣ coeff n (H * G) := gauss.dvd
  have product (t : ℂ) (P : v.ring⟦X⟧) :
      coeff n (t • Φ P * b • Φ G) = t * b * c ^ n * (coeff n (P * G)).1 := by
    rw [smul_mul_smul_comm, ← map_mul]
    simp [Φ, mul_assoc, -map_mul]
  have nonzero : (coeff n (F * G)).1 ≠ 0 := by simpa using gauss.ne_zero
  use n
  rw [derived, product, product, multiple]
  refine ⟨by simp [a_ne, b_ne, ne, nonzero], ?_⟩
  calc _ = v.abs (c * r) := congrArg v.abs (by simp [field])
    _ ≤ v.abs c := by grw [map_mul, v.mem_ring_iff.1 r.2, mul_one]
omit lt hf f_ne
variable (v x) in
theorem exists_abs_weighted_mean_sub_lt {R : ℝ} (hR : 1 < R) : ∃ ε > 0,
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → ℂ),
    (∀ i, ∃ s ∈ v.padicInt, v.abs (z i - x - s) < ε) → ∃ n,
    let W (q : ι × ι) := Ring.choose (z q.1 - z q.2) n
    v.abs ((∑ q, z q.1 * W q) / ∑ q, W q - x) < R := by
  obtain ⟨c, hc, c_lt⟩ := v.isPadic_abs.isNontrivial.exists_mem_Ioo (by positivity) hR
  obtain ⟨ρ, hρ, lt⟩ := exists_between (show 1 < v.valuation c from hc)
  obtain ⟨ε, pos, bounded⟩ := v.exists_binomialSeries_mem_boundedSeries hρ
  refine ⟨ε, pos, fun z near ↦ ?_⟩
  choose s hs near using near
  let f (u : ℤˣ) := ∑ i, (PowerSeries.binomialSeries (R := ℂ) ℂ) (u • (z i - x))
  have f_mem (u) : f u ∈ v.valuation.boundedSeries ρ :=
    sum_mem fun i _ ↦ bounded (u • s i) (zsmul_mem (hs i) u)
      (by simpa [Units.smul_def, ← mul_sub] using near i)
  have f_ne (u) : coeff 0 (f u) ≠ 0 := by simp [f]
  obtain ⟨n, weight, mean⟩ := exists_abs_coeff_derivative_mul_div_le lt
    (f_mem 1) (f_ne 1) hρ (f_mem (-1)) (f_ne (-1))
  use n
  intro W
  have total : coeff n (f 1 * f (-1)) = ∑ q, W q := by
    simp [f, W, sum_mul_sum, ← binomialSeries_add, Fintype.sum_prod_type]
  have euler : (1 + X) * (f 1).derivative = ∑ i, (z i - x) • (PowerSeries.binomialSeries (R := ℂ) ℂ) (z i - x) := by
    rw [← pow_one (1 + X), ← binomialSeries_nat (R := ℂ)]
    simp [f, mul_sum, derivative_binomialSeries, ← binomialSeries_add]
  have moment : coeff n ((1 + X) * (f 1).derivative * f (-1)) = ∑ q, (z q.1 - x) * W q := by
    rw [euler]
    simp [f, W, sum_mul_sum, ← binomialSeries_add, Fintype.sum_prod_type]
  rw [total] at weight mean
  calc _ = v.abs ((∑ q, (z q.1 - x) * W q) / ∑ q, W q) := by
        simp [div_sub' weight, sub_mul, mul_sum, mul_comm]
    _ ≤ v.abs c := moment ▸ mean
    _ < R := c_lt
theorem exists_abs_sub_lt (moves : ∀ τ : J, τ • x - x ∈ v.padicInt) {R : ℝ} (hR : 1 < R) :
    ∃ a ∈ algebraicClosure ℚ ℂ, a ∈ FixedPoints.subfield J ℂ ∧ v.abs (a - x) < R := by
  obtain ⟨ε, pos, mean⟩ := v.exists_abs_weighted_mean_sub_lt x hR
  obtain ⟨y, hy, close⟩ := v.exists_isIntegral_abs_sub_lt x pos
  have : Fintype (orbit J y) := (hy.isAlgebraic.finite_orbit J).fintype
  have := (nonempty_orbit (M := J) y).to_subtype
  have near (z : orbit J y) : ∃ s ∈ v.padicInt, v.abs (z - x - s) < ε := by
    obtain ⟨_, σ, rfl⟩ := z
    refine ⟨σ • x - x, moves σ, ?_⟩
    simpa [smul_sub, v.abs.map_sub] using! (abs_inertia_smul σ.1 _).trans_lt close
  obtain ⟨n, mean_near⟩ := mean Subtype.val near
  refine ⟨_, ?algebraic, fun σ ↦ ?invariant, mean_near⟩
  case algebraic =>
    have mem (z : orbit J y) : z.1 ∈ algebraicClosure ℚ ℂ := by
      obtain ⟨_, σ, rfl⟩ := z
      exact hy.map (MulSemiringAction.toAlgHom ℚ ℂ σ)
    have choose_mem (d : algebraicClosure ℚ ℂ) : Ring.choose d.1 n ∈ algebraicClosure ℚ ℂ :=
      Set.mem_of_eq_of_mem (Ring.map_choose (algebraMap _ ℂ) d n).symm (Ring.choose d n).2
    have weight (q : orbit J y × orbit J y) := choose_mem ⟨_, sub_mem (mem q.1) (mem q.2)⟩
    exact div_mem (sum_mem fun q _ ↦ mul_mem (mem q.1) (weight q)) (sum_mem fun q _ ↦ weight q)
  case invariant =>
    have natural (a : ℂ) : σ • Ring.choose a n = Ring.choose (σ • a) n :=
      Ring.map_choose (MulSemiringAction.toRingHom J ℂ σ) a n
    simp only [smul_div₀', smul_sum]
    congr 1 <;> exact Fintype.sum_equiv (toPerm σ) _ _ (by simp [natural, smul_sub])
theorem abs_eq_of_abs_sub_lt {a : ℂ} (lt : v.abs (a - x) < v.abs x) : v.abs a = v.abs x :=
  congrArg NNReal.toReal (v.valuation.map_eq_of_sub_lt lt)
theorem exists_abs_eq_zpow (fixed : x ∈ v.inertiaField) (ne : x ≠ 0) :
    ∃ r : ℤ, v.abs x = v.abs p ^ r := by
  wlog large : 1 < v.abs x generalizing x
  · obtain one | small := (not_lt.1 large).eq_or_lt
    · exact ⟨0, one⟩
    · obtain ⟨r, eq⟩ := this (inv_mem fixed) (by simpa) (by simpa [one_lt_inv₀, ne])
      exact ⟨-r, by simp [← eq]⟩
  obtain ⟨a, ha, invariant, close⟩ :=
    v.exists_abs_sub_lt (J := ⊤) (x := x) (fun τ ↦ by simp [show τ • x = x from fixed τ]) large
  obtain ⟨c, same⟩ := v.exists_valuation_eq_of_mem_inertiaField ha
    (v.mem_ring_inertiaField fun τ ↦ invariant ⟨τ, trivial⟩)
  have size := calc v.abs x
    _ = v.abs a := (abs_eq_of_abs_sub_lt close).symm
    _ = ‖(c : ℚ_[p])‖ := by simp [ring_valuation_eq_iff.1 same, ← v.abs_ofPadic]
  rw [Padic.norm_eq_zpow_neg_valuation fun zero ↦ by simp [zero, ne] at size] at size
  exact ⟨_, by rw [size, v.isPadic_abs.apply_prime, inv_zpow']⟩
section FiniteIndex
variable [J.FiniteIndex] (fixed : x ∈ FixedPoints.subfield J ℂ)
include fixed
theorem exists_abs_pow_index_eq_zpow (ne : x ≠ 0) : ∃ r : ℤ, v.abs x ^ J.index = v.abs p ^ r := by
  have := J.fintypeQuotientOfFiniteIndex
  let c := ∏ q : v.inertia ⧸ J, q.out • x
  have invariant : c ∈ v.inertiaField := fun γ ↦
    smul_prod'.trans (Fintype.prod_equiv (toPerm γ) _ _ (smul_out_smul fixed γ))
  have size : v.abs c = v.abs x ^ J.index := by simp [c, abs_inertia_smul, J.index_eq_card]
  rw [← size]
  exact exists_abs_eq_zpow invariant fun zero ↦ by simpa [zero, ne] using size.symm
theorem abs_pow_index_le (lt : v.abs x < 1) : v.abs x ^ J.index ≤ v.abs p := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [J.index_ne_zero_of_finite]
  obtain ⟨r, eq⟩ := exists_abs_pow_index_eq_zpow fixed ne
  have pos := v.abs.pos (NeZero.ne (p : ℂ))
  have small : v.abs x ^ J.index < 1 := pow_lt_one₀ (v.abs.nonneg x) lt J.index_ne_zero_of_finite
  rw [eq, zpow_lt_one_iff_right_of_lt_one₀ pos v.isPadic_abs.apply_prime_lt_one] at small
  simpa [eq] using zpow_le_zpow_right_of_le_one₀ pos v.isPadic_abs.apply_prime_lt_one.le small
end FiniteIndex
theorem exists_abs_sub_le_one [J.FiniteIndex] (moves : ∀ τ : J, τ • x - x ∈ v.padicInt) :
    ∃ a ∈ FixedPoints.subfield J ℂ, v.abs (a - x) ≤ 1 := by
  have ne := J.index_ne_zero_of_finite
  obtain ⟨R, hR, root⟩ : ∃ R : ℝ, 1 < R ∧ R ^ J.index = p :=
    ⟨_, Real.one_lt_rpow (mod_cast (Fact.out : p.Prime).one_lt) (by positivity),
      Real.rpow_inv_natCast_pow p.cast_nonneg ne⟩
  obtain ⟨a, -, ha, near⟩ := exists_abs_sub_lt moves hR
  refine ⟨a, ha, le_of_not_gt fun far ↦ ?_⟩
  obtain ⟨b, -, hb, close⟩ := exists_abs_sub_lt moves far
  have size : v.abs (a - b) = v.abs (a - x) :=
    abs_eq_of_abs_sub_lt (by simpa [v.abs.map_sub x] using close)
  have gap : v.abs (a - b)⁻¹ ^ J.index ≤ v.abs p :=
    abs_pow_index_le (inv_mem (sub_mem ha hb)) (by simpa [size] using inv_lt_one_of_one_lt₀ far)
  rw [map_inv₀, size, inv_pow, v.isPadic_abs.apply_prime, ← root] at gap
  exact gap.not_gt (by gcongr)
theorem abs_le_of_mem_inertiaField (fixed : x ∈ v.inertiaField) (lt : v.abs x < 1) :
    v.abs x ≤ v.abs p := by
  simpa using abs_pow_index_le (J := ⊤) (fixed ·) lt
theorem notMem_inertiaField_of_abs_sq (sq_eq : v.abs x ^ 2 = v.abs p) : x ∉ v.inertiaField := by
  obtain ⟨lt, lt_one⟩ : v.abs p < v.abs x ∧ v.abs x < 1 := by
    constructor <;>
      nlinarith [v.abs.nonneg x, v.abs.pos (NeZero.ne (p : ℂ)), v.isPadic_abs.apply_prime_lt_one]
  exact fun mem ↦ lt.not_ge (abs_le_of_mem_inertiaField mem lt_one)
variable (v) in
theorem abs_le_of_lt_abs_discr (K : IntermediateField ℚ ℂ) [NumberField K]
    (fixed : ∀ ψ ∈ v.decompositionGroup, (∀ a ∈ K, ψ a = a) → ψ x = x)
    (lt : v.abs x < v.abs (NumberField.discr K).natAbs) : v.abs x ≤ v.abs p := by
  by_cases ramified : p ∣ (NumberField.discr K).natAbs
  · grw [lt, IsNonarchimedean.abs_natCast_le_of_dvd Fact.out ramified]
  ·
    have invariant : x ∈ v.inertiaField := fun τ ↦ fixed τ τ.2.abs_map fun a ha ↦
      v.le_inertiaField_of_not_dvd_discr ramified ha τ
    exact abs_le_of_mem_inertiaField invariant
      (lt.trans_le (v.abs_le_one_of_isIntegral (isIntegral_natCast _)))
end PadicPlace
end

-- Lib.Padic.Place.Split
section
abbrev sourceTypeUp0618.{u} {α : Sort u} (_ : α) : Sort u := α
open Size
section
namespace PadicPlace
end PadicPlace
open PadicPlace
section Roots
variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {σ : GrowthScale} {s t : ℕ}
theorem PadicPlace.mem_range_of_mem_adjoin {S : Set ℂ} (padic : ∀ a ∈ S, a ∈ v.padicInt) {a}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : a ∈ v.ofPadic.range :=
  IntermediateField.adjoin_le_subfield ℚ S (K := v.ofPadic.fieldRange)
    (Set.range_subset_iff.2 (SubfieldClass.ratCast_mem _))
    (fun a mem ↦ padicInt_le_range (padic a mem)) ha
theorem Size.inv_natCast_mem_smallPolyRoots {N : ℕ} (le : N ≤ 2 ^ σ s) :
    (N : ℂ)⁻¹ ∈ smallPolyRoots (σ (s + 3)) ∅ :=
  inv_mem_smallPolyRoots
    (mem_smallPolyRoots_of_mem_smallPolyValues (natCast_mem_smallPolyValues_of_le_two_pow le))
variable (v) in
def PadicPlace.SplitsSmallPolynomials (g : ℕ) : Prop := smallPolyRoots g ∅ ⊆ (v.padicInt : Set ℂ)
theorem PadicPlace.SplitsSmallPolynomials.mono (split : v.SplitsSmallPolynomials (σ t)) (le : s ≤ t) :
    v.SplitsSmallPolynomials (σ s) :=
  (smallPolyRoots_mono (σ.mono le) subset_rfl).trans split
theorem PadicPlace.SplitsSmallPolynomials.lt_prime (split : v.SplitsSmallPolynomials (σ t)) (le : s + 3 ≤ t) :
    σ s < p := by
  by_contra! small
  have ⟨integral, _⟩ := split.mono le (inv_natCast_mem_smallPolyRoots (σ.le_two_pow_of_le small))
  exact (v.inv_natCast_mem_iff (NeZero.ne p)).1 integral dvd_rfl
end Roots
structure PadicPlace.WithPrime where
  l : ℕ
  [prime : Fact l.Prime]
  v : PadicPlace l
instance PadicPlace.srcUp06181 : sourceTypeUp0618 (@WithPrime.prime) := @WithPrime.prime
theorem PadicPlace.WithPrime.exists_ne (p : ℕ) : ∃ w : WithPrime, w.l ≠ p := by
  obtain ⟨l, prime, lt⟩ := Nat.infinite_setOfPred_prime.exists_gt p
  have : Fact l.Prime := ⟨prime⟩
  exact ⟨⟨l, chosen l⟩, lt.ne'⟩
end
end

-- New.WittVanishing.JetDuality.WittAction.Translation
section
open RealFiltration Splitting RankModule WittJet ValuedModule MvPolynomial Function
open WittVector (teichmuller)
open scoped NNReal
noncomputable section
namespace LocalComparison.DistributionModel
variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {M : RankModule (AlgebraicClosure (ZMod p))}
  {S : Margins p ι n} (X : DistributionModel M S) (β : WittIndex ι n) (z z' : ℕ)
theorem torus_mem_moving (t : (AlgebraicClosure (ZMod p))ˣ) (χ) : (X.splitting β z).torus (p ^ (S.a + 1)) (t ^ (p ^ (n - 1)) : (AlgebraicClosure (ZMod p))ˣ) ∈
    X.moving β χ (z + teichmuller p (t : (AlgebraicClosure (ZMod p))) * (χ - z)) (p ^ S.a) := by
  set G := X.splitting β z
  have mem : G.torus (p ^ (S.a + 1)) (t ^ (p ^ (n - 1)) : (AlgebraicClosure (ZMod p))ˣ) ∈ X.blockOperators β :=
    sum_mem fun _ _ => SMulMemClass.smul_mem _ X.level_mem_blockOperators
  refine ⟨mem, fun θ v hv => ⟨apply_mem_weightAtLeast mem hv.1, ?_⟩⟩
  let Ψ (η) := (p ^ S.a : ℝ≥0)⁻¹ • X.x β η
  have step (η c) : (X.x β η).step c = (Ψ η).step (c / p ^ S.a) := by
    simp [Ψ, step_smul, NeZero.ne p]
  have forth : G.orbitMap (t ^ (p ^ (n - 1))) (Ψ χ) = Ψ (z + teichmuller p (t : (AlgebraicClosure (ZMod p))) * (χ - z)) :=
    X.orbitMap_eq ..
  have orbit : G.HasOrbit (Ψ χ) := by simpa using! X.orbitMap_eq β z 1 χ
  have up : G.up = X.y β := X.up_eq β z
  have before : v ∈ ((Ψ χ).step (-θ / p ^ S.a) ⊔ G.up.step ((p ^ (S.a + 1)) : ℕ)).toSubmodule := by
    simpa only [up, step, Sub.toSubmodule_sup, orderAtMost] using! hv.2
  have after : G.torus (p ^ (S.a + 1)) (t ^ (p ^ (n - 1)) : (AlgebraicClosure (ZMod p))ˣ) v ∈
      ((G.orbitMap (t ^ (p ^ (n - 1))) (Ψ χ)).step (-θ / p ^ S.a - 1) ⊔ G.up.step ((p ^ (S.a + 1)) : ℕ)).toSubmodule :=
    torus_apply_mem_step_orbitMap orbit (up ▸ hv.1) before
  have level : -θ / p ^ S.a - 1 = -(θ + p ^ S.a) / p ^ S.a := by field [NeZero.ne p]
  simpa only [forth, level, ← step, up, Sub.toSubmodule_sup] using! after
structure IsGenericTranslation (z z' : (WittVector p (AlgebraicClosure (ZMod p)))) (s : (ι → WittVector p (AlgebraicClosure (ZMod p))) → (WittVector p (AlgebraicClosure (ZMod p)))) (c : ℝ)
    (A : (ι → WittVector p (AlgebraicClosure (ZMod p))) → (Module.End (AlgebraicClosure (ZMod p)) M.Carrier)ˣ) : Prop where
  mem_raising : (A · |>.val) ∈ polynomialMaps p (X.raising β z z' c)
  mem_moving : ∀ ξ : (ι → WittVector p (AlgebraicClosure (ZMod p))), (∀ v : WittIndex ι n, (ξ v.1).coeff v.2 ≠ 0) →
    ∀ χ, (A ξ).val ∈ X.moving β χ (χ + s ξ) c
variable {X β} in
theorem mul_mem_polynomialMaps_raising {χ χ' χ'' c c' c''} {f g : (ι → WittVector p (AlgebraicClosure (ZMod p))) → _}
    (hf : f ∈ polynomialMaps p (X.raising β χ' χ'' c))
    (hg : g ∈ polynomialMaps p (X.raising β χ χ' c')) (le : c' + c ≤ c'') :
    (fun ε => f ε * g ε) ∈ polynomialMaps p (X.raising β χ χ'' c'') :=
  mul_mem_polynomialMaps hf hg fun hu hu' =>
    ⟨mul_mem_moving hu.1 hu'.1 (by rw [map_add]; linarith), mul_mem_weightRaising hu.2 hu'.2⟩
variable {X β} in
theorem IsGenericTranslation.mul {z z' z'' s s' s'' c c' c'' A A'}
    (h : X.IsGenericTranslation β z' z'' s c A) (h' : X.IsGenericTranslation β z z' s' c' A')
    (sum : ∀ ξ, s'' ξ = s' ξ + s ξ) (le : c' + c ≤ c'') :
    X.IsGenericTranslation β z z'' s'' c'' (A * A') where
  mem_raising := mul_mem_polynomialMaps_raising h.mem_raising h'.mem_raising le
  mem_moving ξ ne χ := by
    rw [sum, ← add_assoc χ]
    exact mul_mem_moving (h.mem_moving ξ ne _) (h'.mem_moving ξ ne χ) le
variable {X β} in
theorem IsGenericTranslation.of_dvd {z z' s s' c A} (h : X.IsGenericTranslation β z z' s c A)
    (dvd : ∀ ξ, (p : (WittVector p (AlgebraicClosure (ZMod p)))) ^ blockDepth β ∣ s' ξ - s ξ) : X.IsGenericTranslation β z z' s' c A where
  __ := h
  mem_moving ξ ne χ := by
    have same : X.x β (χ + s' ξ) = X.x β (χ + s ξ) := X.periodic β (by simpa using dvd ξ)
    simpa only [moving, distributionsUpTo, orderAtMost, same] using h.mem_moving ξ ne χ
variable (i : ℕ)
def digitTranslation (ξ : (ι → WittVector p (AlgebraicClosure (ZMod p)))) : (Module.End (AlgebraicClosure (ZMod p)) M.Carrier)ˣ where
  val := (X.splitting β z').transition (X.splitting β z) (p ^ (S.a + 1)) (((RingEquiv.symm (frobeniusEquiv (AlgebraicClosure (ZMod p)) p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : (AlgebraicClosure (ZMod p))) ^ (p ^ (n - 1)))
  inv := (X.splitting β z).transition (X.splitting β z') (p ^ (S.a + 1)) (((RingEquiv.symm (frobeniusEquiv (AlgebraicClosure (ZMod p)) p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : (AlgebraicClosure (ZMod p))) ^ (p ^ (n - 1)))
  val_inv := transition_mul_transition _ _ X.up_eq_up
  inv_val := transition_mul_transition _ _ X.up_eq_up
variable {i} in
theorem isGenericTranslation_digitTranslation (lt : i < blockDepth β) :
    X.IsGenericTranslation β z z' (fun ξ => (1 - teichmuller p (((RingEquiv.symm (frobeniusEquiv (AlgebraicClosure (ZMod p)) p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : (AlgebraicClosure (ZMod p))))) * (z' - z)) (2 * p ^ S.a)
      (X.digitTranslation β z z' i) := by
  let v : WittIndex ι n := ⟨β.1, i, lt.trans_le (blockDepth_le β)⟩
  refine ⟨?terms, fun ξ ne χ => ?values⟩
  case values =>
    obtain ⟨t, ht⟩ : IsUnit (((RingEquiv.symm (frobeniusEquiv (AlgebraicClosure (ZMod p)) p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : (AlgebraicClosure (ZMod p)))) := (ne v).isUnit.map _
    let χ' := z + teichmuller p (t⁻¹ : (AlgebraicClosure (ZMod p))ˣ).val * (χ - z)
    have point : χ + (1 - teichmuller p (t : (AlgebraicClosure (ZMod p)))) * (z' - z) =
        z' + teichmuller p (t : (AlgebraicClosure (ZMod p))) * (χ' - z') := by
      simp [χ', mul_add, mul_sub, ← mul_assoc, ← map_mul]
      ring
    have product : (X.digitTranslation β z z' i ξ).val = (X.splitting β z').torus (p ^ (S.a + 1)) (t ^ (p ^ (n - 1)) : (AlgebraicClosure (ZMod p))ˣ) *
        (X.splitting β z).torus (p ^ (S.a + 1)) (t⁻¹ ^ (p ^ (n - 1)) : (AlgebraicClosure (ZMod p))ˣ) := by
      simp only [digitTranslation, ← ht, ← Units.val_pow_eq_pow_val, ← inv_pow,
        transition_eq_torus_mul_torus _ X.up_eq_up]
    rw [product, ← ht, point]
    exact mul_mem_moving (X.torus_mem_moving β z' t χ') (X.torus_mem_moving β z t⁻¹ _)
      (two_mul _).ge
  case terms =>
    let j : ℕ := v.2.rev
    let I (r : ℕ) : WittIndex ι n →₀ ℕ := .single v (p ^ j * r)
    have value (r) (ξ : (ι → WittVector p (AlgebraicClosure (ZMod p)))) : (((RingEquiv.symm (frobeniusEquiv (AlgebraicClosure (ZMod p)) p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : (AlgebraicClosure (ZMod p))) ^ (p ^ (n - 1))) ^ r = eval (AlgebraicClosure (ZMod p)) _ ξ (monomial (I r) 1) := by
      have exponent : n - 1 = i + j := by grind
      have power : ((RingEquiv.symm (frobeniusEquiv (AlgebraicClosure (ZMod p)) p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : (AlgebraicClosure (ZMod p))) ^ (p ^ (n - 1)) = (ξ β.1).coeff i ^ p ^ j := by simp [exponent, pow_add, pow_mul]
      rw [← X_pow_eq_monomial, map_pow, WittJet.eval_X, power, pow_mul]
    have weight (r) : (I r).weight (normalizedWeight p 1) = r := by
      have unit : p ^ j * normalizedWeight p 1 v = 1 := pow_mul_normalizedWeight _
      rw [Finsupp.weight_single]
      simp [mul_right_comm _ (r : ℝ), unit]
    have block (r) : ↑(I r).support ⊆ Set.Iic β :=
      Finsupp.single_mem_supported ℕ _ (Sigma.mk_le_mk_iff.2 (Nat.le_of_lt_succ lt))
    have expansion : (fun ξ => (X.digitTranslation β z z' i ξ).val) = ∑ k : Fin _, ∑ l : Fin _,
        fun ξ : (ι → WittVector p (AlgebraicClosure (ZMod p))) => eval (AlgebraicClosure (ZMod p)) n ξ (monomial (I (k.val - l.val)) 1) •
          (X.level β z' k * X.level β z l) := by
      simp only [digitTranslation, transition, value, Finset.sum_fn]
    have entry (k l : Fin _) :
        X.level β z' k * X.level β z l ∈ X.raising β z z' (2 * p ^ S.a) (I (k - l)) := by
      obtain lt | le := lt_or_ge k l
      · simp [level_mul_level X.up_eq_up lt]
      have one_le : (1 : ℝ) ≤ 2 * p ^ S.a := mod_cast NeZero.one_le
      exact (X.level_mul_level_mem_raising le (block _) (by rw [weight, Nat.cast_sub le])).imp_left
        (moving_mono (by gcongr) ·)
    rw [expansion]
    exact sum_mem fun k _ => sum_mem fun l _ => monomial_mem_polynomialMaps (entry k l)
theorem exists_isGenericTranslation :
    let c := blockDepth β * (2 * p ^ S.a : ℝ)
    ∃ (A : _) (z : ℕ), X.IsGenericTranslation β z 0 (· β.1 - z) c A ∧
      X.IsGenericTranslation β 0 z (z - · β.1) c A⁻¹ := by
  let a (j) (ξ : (ι → WittVector p (AlgebraicClosure (ZMod p)))) := ∑ i ≤ j, teichmuller p (((RingEquiv.symm (frobeniusEquiv (AlgebraicClosure (ZMod p)) p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : (AlgebraicClosure (ZMod p)))) * p ^ i
  let c (j : ℕ) := (j + 1 : ℕ) * (2 * p ^ S.a : ℝ)
  suffices digits : ∀ j < blockDepth β, ∃ (A : _) (z : ℕ),
      X.IsGenericTranslation β z 0 (a j · - z) (c j) A ∧
        X.IsGenericTranslation β 0 z (z - a j ·) (c j) A⁻¹ by
    obtain ⟨A, z, forth, back⟩ := digits β.2 (lt_add_one _)
    have dvd (ξ : (ι → WittVector p (AlgebraicClosure (ZMod p)))) : (p : (WittVector p (AlgebraicClosure (ZMod p)))) ^ blockDepth β ∣ ξ β.1 - a β.2 ξ :=
      (ξ β.1).dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff β.2
    exact ⟨A, z, forth.of_dvd (by simpa), back.of_dvd (by simpa [dvd_sub_comm])⟩
  intro j lt
  induction j with
  | zero =>
    have digit (z z') := X.isGenericTranslation_digitTranslation β z z' lt
    exact ⟨X.digitTranslation β 1 0 0, 1, by simpa [a, c] using digit 1 0,
      by simpa [a, c] using! digit 0 1⟩
  | succ j ih =>
    obtain ⟨A, z, forth, back⟩ := ih (by omega)
    have digit (z z') := X.isGenericTranslation_digitTranslation β z z' lt
    refine ⟨A * X.digitTranslation β (z + p ^ (j + 1)) z (j + 1), z + p ^ (j + 1),
      forth.mul (digit _ z) ?shift ?error, (digit z _).mul back ?shift_inv ?error_inv⟩
    case shift | shift_inv =>
      intro ξ
      push_cast [a, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
      ring
    case error | error_inv => simp [c, add_mul, add_comm]
variable {X β} in
theorem IsGenericTranslation.div_mem_raising {z c A}
    (forth : X.IsGenericTranslation β z 0 (· β.1 - z) c A)
    (back : X.IsGenericTranslation β 0 z (z - · β.1) c A⁻¹) (ξ η) :
    (fun ε => (A (ξ + ε) / A (η + ε)).val) ∈
      polynomialMaps p (X.raising β (η β.1) (ξ β.1) (c + c)) := by
  have shifted {f χ χ'} (hf : f ∈ polynomialMaps p (X.raising β χ χ' c)) (w : (ι → WittVector p (AlgebraicClosure (ZMod p)))) :
      (f <| w + ·) ∈ polynomialMaps p (X.weightRaising β) := add_mem_polynomialMaps hf w fun _ _ hJ => inf_le_of_right_le (weightRaising_le hJ)
  have product : (fun ε => (A (ξ + ε) * A⁻¹ (η + ε)).val) ∈ polynomialMaps p (X.weightRaising β) :=
    mul_mem_polynomialMaps (shifted forth.mem_raising ξ) (shifted back.mem_raising η)
      mul_mem_weightRaising
  obtain ⟨u, raises, value⟩ : ∃ u : _ →₀ _, (∀ I, u I ∈ X.weightRaising β I) ∧
      polynomialMap p (AlgebraicClosure (ZMod p)) u = fun ε => (A (ξ + ε) * A⁻¹ (η + ε)).val := product
  suffices moves : ∀ I, u I ∈ X.moving β (η β.1) (ξ β.1) (c + c) from
    ⟨u, fun I => ⟨moving_mono (le_add_of_nonneg_left (weight_nonneg I)) (moves I), raises I⟩,
      by simpa [div_eq_mul_inv] using value⟩
  obtain ⟨g, g_ne, at_ξ⟩ := exists_ne_zero_forall_eval_ne_zero_iff (n := n) ξ
  obtain ⟨g', g'_ne, at_η⟩ := exists_ne_zero_forall_eval_ne_zero_iff (n := n) η
  refine coeff_mem_of_forall_polynomialMap_mem (p := p) (mul_ne_zero g_ne g'_ne) fun ε generic => ?_
  rw [map_mul, mul_ne_zero_iff, at_ξ, at_η] at generic
  have point : ξ β.1 = η β.1 + (z - (η β.1 + ε β.1)) + (ξ β.1 + ε β.1 - z) := by ring
  rw [value, point]
  exact mul_mem_moving (forth.mem_moving _ generic.1 _) (back.mem_moving _ generic.2 _) le_rfl
def translation : (ι → WittVector p (AlgebraicClosure (ZMod p))) → (Module.End (AlgebraicClosure (ZMod p)) M.Carrier)ˣ := (X.exists_isGenericTranslation β).choose
theorem translation_div_mem (ξ η) :
    (fun ε => ((translation X β) (ξ + ε) / (translation X β) η).val) ∈ polynomialMaps p (X.raising β (η β.1) (ξ β.1) S.Δ) ∧
      (fun ε => ((translation X β) ξ / (translation X β) (η + ε)).val) ∈ polynomialMaps p (X.raising β (η β.1) (ξ β.1) S.Δ) := by
  obtain ⟨z, forth, back⟩ := (X.exists_isGenericTranslation β).choose_spec
  rw [← translation] at forth back
  set c := blockDepth β * (2 * p ^ S.a : ℝ)
  have small := calc 6 * c
    _ = (p ^ S.a * (12 * blockDepth β) : ℕ) := by
        push_cast [c]
        ring
    _ ≤ S.Δ := by grw [blockDepth_le β, S.le_Δ₀, Margins.Δ]
  have law (ξ η) : (fun ε => ((translation X β) (ξ + ε) / (translation X β) (η + ε)).val) ∈
      polynomialMaps p (X.raising β (η β.1) (ξ β.1) (c + c)) := forth.div_mem_raising back ξ η
  have forthAt (ξ) :
      (fun ε => ((translation X β) (ξ + ε)).val) ∈ polynomialMaps p (X.raising β z (ξ β.1) (c + (c + c))) := by
    simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (law ξ 0) forth.mem_raising le_rfl
  have backAt (η) :
      (fun ε => ((translation X β) (η + ε))⁻¹.val) ∈ polynomialMaps p (X.raising β (η β.1) z (c + c + c)) := by
    simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising back.mem_raising (law 0 η) le_rfl
  constructor
  · simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (forthAt ξ) (const_mem_polynomialMaps (backAt η)) (by linarith)
  · simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (const_mem_polynomialMaps (forthAt ξ)) (backAt η) (by linarith)
end LocalComparison.DistributionModel
end
end

-- New.WittVanishing.JetDuality.Interpolation
section
open MvPolynomial WittJet ValuedModule RankModule Set Pointwise
open WittVector (ofPadicInt)
noncomputable section
namespace LocalComparison.DistributionModel
variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : RankModule (AlgebraicClosure (ZMod p))} {S : Margins p ι n} (X : DistributionModel M S)
  {T : Finset (WittIndex ι n)} {θ : ℝ}
theorem distributionsAt_le_of_forall_eval_eq_zero {G : Type} {w : G → ι → ℤ_[p]}
    {z : ι → WittVector p (AlgebraicClosure (ZMod p))} (vanish : ∀ F ∈ weightLE (AlgebraicClosure (ZMod p)) (normalizedWeight p 1) S.N,
      (∀ g, F ∈ vanishingOrderGE (ofPadicInt p (AlgebraicClosure (ZMod p)) <| w g ·) (normalizedWeight p 1) S.Δ) →
        eval (AlgebraicClosure (ZMod p)) n z F = 0)
    {J : M.Sub Unit} (heavy : ∀ r : _ → ℝ, S.N ≤ ∑ β, r β → ⨅ β, (X.y β).step (r β) ≤ J)
    (near : ∀ g, X.distributionsAt T (ofPadicInt p (AlgebraicClosure (ZMod p)) <| w g ·) (θ + 2 * S.Δ) ≤ J) :
    X.distributionsAt T z θ ≤ J := by
  refine Sub.toSubmodule_le_toSubmodule.1 fun m hm =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ m).1 fun φ killed => ?_
  rw [Submodule.mem_dualAnnihilator] at killed
  choose u raises expansion using fun β y => (X.translation_div_mem β y z).1
  let c (y) (E : _ → _) := orderedProduct (AlgebraicClosure (ZMod p)) (fun β => u β y (E β)) m
  let F (y) : JetRing (AlgebraicClosure (ZMod p)) ι n :=
    ∑ E ∈ Fintype.piFinset (fun β => (u β y).support), monomial (∑ β, E β) (φ (c y E))
  have value (y ε) : eval (AlgebraicClosure (ZMod p)) n ε (F y) =
      φ (orderedProduct (AlgebraicClosure (ZMod p)) (fun β => (X.translation β (y + ε) / X.translation β z).val) m) := by
    simp [F, c, ← congrFun (expansion _ y) ε, map_polynomialMap, monomial_sum_index,
      mul_comm (φ _)]
  have block {y} {E : _ → _} (β) : u β y (E β) ∈ X.blockOperators β := (raises β y _).1.1
  have killed_of_low {y E} (o) (low : ∀ ω, ∑ β, (ω β : ℝ) < S.N →
      X.projectedProduct o ω (fun β => u β y (E β)) m ∈ J.toSubmodule) : φ (c y E) = 0 := by
    refine killed _ (X.mem_of_forall_projectedProduct_mem o fun ω => ?_)
    obtain lt | le := lt_or_ge (∑ β, (ω β : ℝ)) S.N
    · exact low ω lt
    · exact heavy _ le <| mem_iInf.2 fun β =>
        projectedProduct_mem_weightAtLeast block ((X.mem_distributionsAt.1 hm).1 β)
  have support {y s} (zero : ∀ E : _ → _, ∑ β, E β ∉ s → φ (c y E) = 0) :
      F y ∈ restrictSupport (AlgebraicClosure (ZMod p)) s :=
    sum_mem fun E _ => (monomial_mem_restrictSupport (AlgebraicClosure (ZMod p))).2 (or_iff_not_imp_left.2 (zero E))
  have degree : F 0 ∈ weightLE (AlgebraicClosure (ZMod p)) (normalizedWeight p 1) S.N := by
    refine support fun E large => killed_of_low 0 fun ω low => ?_
    by_cases zero : X.projectedProduct 0 ω (fun β => u β 0 (E β)) = 0
    · simp [zero]
    have light (β) : (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) ≤ ω β :=
      (weight_le_of_projectedProduct_ne_zero (raises β 0 _).2 zero).2
    have small : (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (∑ β, E β) ≤ S.N := by grw [map_sum, light, low]
    exact absurd small large
  have high (g) : F (ofPadicInt p (AlgebraicClosure (ZMod p)) <| w g ·) ∈ weightGE (AlgebraicClosure (ZMod p)) (normalizedWeight p 1) S.Δ := by
    set y := (ofPadicInt p (AlgebraicClosure (ZMod p)) <| w g ·)
    refine support fun E notMem => killed_of_low (fun β => (w g β.1).appr n) fun ω low => near g ?_
    have small : (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (∑ β, E β) < S.Δ := not_le.1 notMem
    have moves (β) : u β y (E β) ∈ X.moving β (z β.1) (y β.1) (2 * S.Δ) := by
      have light : (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) ≤ S.Δ := by
        grw [← small, map_sum, ← Finset.single_le_sum (by simp [weight_nonneg]) (Finset.mem_univ β)]
      exact moving_mono (by linarith) (raises β y _).1
    have ne (β) : ω β ≠ .last _ := fun top => by
      have le : (p : ℝ) ^ (S.a + 1) ≤ ∑ γ, (ω γ : ℝ) := by
        simpa [top] using
          Finset.single_le_sum (fun γ _ => (ω γ).1.cast_nonneg (α := ℝ)) (Finset.mem_univ β)
      nlinarith [S.mul_add_le_pow_div_two, S.le_ρ, S.N_pos]
    exact X.projectedProduct_mem_distributionsAt moves ne hm
  have shift (y) : WittJet.translate n y (F 0) = F y := eval_injective (p := p) <| by
    simp only [eval_translate_eq_eval_add, value, zero_add]
  calc φ m = eval (AlgebraicClosure (ZMod p)) n z (F 0) := by simp [value]
    _ = 0 := vanish _ degree fun g => by simpa only [mem_vanishingOrderGE, shift] using high g
end LocalComparison.DistributionModel
end
end

-- New.WittVanishing.JetDuality.Annihilator
section
open MvPolynomial MetricLattice WittJet ValuedModule RankModule Set
open WittVector (ofPadicInt)
noncomputable section
namespace LocalComparison.DistributionModel
variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
  {M : RankModule (AlgebraicClosure (ZMod p))} {S : Margins p ι n} (X : DistributionModel M S) {m : M.Carrier}
  {G : JetRing (AlgebraicClosure (ZMod p)) ι n} {A : M.Sub Unit} {β : WittIndex ι n}
  {E : WittIndex ι n → WittIndex ι n →₀ ℕ} {z : ι → WittVector p (AlgebraicClosure (ZMod p))} {θ : ℝ}
  {k : WittIndex ι n → Fin (p ^ (S.a + 1) + 1)}
section
variable (k) in
def measurePairing : ((ι → WittVector p (AlgebraicClosure (ZMod p))) × (WittIndex ι n → ι → WittVector p (AlgebraicClosure (ZMod p))) →₀ (AlgebraicClosure (ZMod p))) →ₗ[(AlgebraicClosure (ZMod p))]
    JetRing (AlgebraicClosure (ZMod p)) ι n →ₗ[(AlgebraicClosure (ZMod p))] Module.End (AlgebraicClosure (ZMod p)) M.Carrier :=
  Finsupp.linearCombination (AlgebraicClosure (ZMod p)) fun x => (eval (AlgebraicClosure (ZMod p)) n x.1).toLinearMap.smulRight <|
    X.projectedProduct (lastPoint p) k fun β =>
      (X.translation β (lastPoint p β) / X.translation β (x.2 β)).val
theorem projectedProduct_mem_highSpan {f A} (hf : ∀ β, f β ∈ X.blockOperators β)
    (hA : A ∈ X.blockSubspaces β) (hm : m ∈ A)
    (maps : k β ≠ .last _ → ∀ v ∈ A, X.level β (lastPoint p β) (k β) (f β v) ∈
      X.orderAtMost β (lastPoint p β) S.N ⊔ X.totalAtLeast β S.Δ) :
    X.projectedProduct (lastPoint p) k f m ∈ X.highSpan.toSubmodule := by
  let B := X.weightAtLeast β (p ^ (S.a + 1)) ⊔
    (X.orderAtMost β (lastPoint p β) S.N ⊔ X.totalAtLeast β S.Δ)
  have kept : B ∈ X.blockSubspaces β := Sublattice.sup_mem X.weightAtLeast_mem
    (Sublattice.sup_mem X.orderAtMost_mem X.totalAtLeast_mem)
  have factor (v) (hv : v ∈ A) : X.level β (lastPoint p β) (k β) (f β v) ∈ B :=
    X.level_mem_of_ne_last (by simp [B]) fun ne => Submodule.mem_sup_right (maps ne v hv)
  simp only [toSubmodule_iSup, Sub.toSubmodule_sup]
  exact Submodule.mem_iSup_of_mem β (projectedProduct_mem hf hA kept factor hm)
variable (z) in
abbrev offLevels (c : WittIndex ι n → ℝ) : Submodule (AlgebraicClosure (ZMod p)) M.Carrier :=
  ⨆ β, X.weightAtLeast β (c β) ⊔ X.distributionsUpTo β (z β.1) (c β - 3 * S.Δ)
theorem distributionsAt_le_offLevels {T} {c : _ → ℝ} (hβ : β ∈ T) (le : θ + 3 * S.Δ ≤ c β) :
    (X.distributionsAt T z θ).toSubmodule ≤ X.offLevels z c :=
  le_iSup_of_le β <| le_sup_of_le_right <|
    (X.distributionsAt_le hβ).trans (X.distributionsUpTo_mono (le_sub_iff_add_le.2 le))
theorem offLevels_le_comap_highSpan {f}
    (hf : ∀ β, f β ∈ X.raising β (z β.1) (lastPoint p β) S.Δ (E β)) :
    (X.offLevels z fun β => k β + 1 - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β)) ≤
      X.highSpan.toSubmodule.comap (X.projectedProduct (lastPoint p) k f) := by
  have block (β) : f β ∈ X.blockOperators β := (hf β).1.1
  refine iSup_le fun β => ?_
  obtain ⟨⟨-, order_le⟩, level_ge⟩ := hf β
  refine sup_le (fun m hm => ?weight) fun m hm => ?order
  case weight =>
    refine X.projectedProduct_mem_highSpan block X.weightAtLeast_mem hm fun ne v hv => ?_
    have high : v ∈ X.levelsAbove β (k β - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β)) := fun l le _ => by
      have le' : l ≤ k β := mod_cast le.trans (sub_le_self _ (weight_nonneg _))
      have below : (l : ℝ) + 1 ≤ k β + 1 - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) := by linarith [le]
      exact X.weightAtLeast_le_ker (ne_top_of_le_ne_top ne le') below hv
    have moved : f β v ∈ X.levelsAbove β (k β) := level_ge _ fun _ => high
    have zero : X.level β (lastPoint p β) (k β) (f β v) = 0 := moved le_rfl _
    exact zero ▸ zero_mem _
  case order =>
    refine X.projectedProduct_mem_highSpan block X.distributionsUpTo_mem hm fun ne v hv => ?_
    have rise : k β + 1 - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) - 3 * S.Δ + ((Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) + S.Δ) ≤ k β - S.Δ := by
      linarith [S.one_le_Δ]
    have moved : f β v ∈ X.distributionsUpTo β (lastPoint p β) (k β - S.Δ) :=
      X.distributionsUpTo_mono rise (order_le hv)
    exact Submodule.mem_sup_right (X.level_mem_totalAtLeast ne moved (by simp))
theorem measurePairing_mem_highSpan [DecidableEq ι] {μ} (z)
    (mem : ∀ E : _ → _ →₀ ℕ, (∀ β, ↑(E β).support ⊆ Iic β ∧ (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) ≤ k β) →
      integral p G (fun β => (WittJet.translate n (-z) (monomial (E β) (1 : (AlgebraicClosure (ZMod p)))))) .univ μ ≠ 0 →
        m ∈ X.offLevels z fun β => k β + 1 - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β)) :
    X.measurePairing k μ G m ∈ X.highSpan.toSubmodule := by
  choose u raises taylor using fun β => (X.translation_div_mem β (lastPoint p β) z).2
  let terms := Fintype.piFinset (u · |>.support)
  let term (E : _ → _) := X.projectedProduct (lastPoint p) k fun β => u β (E β)
  have expansion (η : WittIndex ι n → _) : X.projectedProduct (lastPoint p) k
      (fun β => (X.translation β (lastPoint p β) / X.translation β (η β)).val) =
      ∑ E ∈ terms, (∏ β, eval (AlgebraicClosure (ZMod p)) n (η β) (WittJet.translate n (-z) (monomial (E β) (1 : (AlgebraicClosure (ZMod p)))))) • term E := by
    simpa [taylor, eval_translate_eq_eval_add] using
      map_polynomialMap (X.projectedProduct (lastPoint p) k) u (-z + η ·)
  let I (E : _ → _) := integral p G (fun β => (WittJet.translate n (-z) (monomial (E β) (1 : (AlgebraicClosure (ZMod p)))))) .univ
  have value (μ) : X.measurePairing k μ G = ∑ E ∈ terms, I E μ • term E := by
    induction μ using Finsupp.induction_linear with
    | single =>
      simp only [measurePairing, Finsupp.linearCombination_single, expansion]
      simp [I, integral, Finset.smul_sum, smul_smul]
    | _ => simp [add_smul, Finset.sum_add_distrib, *]
  rw [value, LinearMap.sum_apply]
  refine sum_mem fun E _ => ?_
  by_cases zero : I E μ • term E = 0
  · simp [zero]
  have block (β) : ↑(E β).support ⊆ Iic β ∧ (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) ≤ k β :=
    weight_le_of_projectedProduct_ne_zero (raises β _).2 (right_ne_zero_of_smul zero)
  have off : m ∈ X.offLevels z fun β => k β + 1 - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) :=
    mem E block (left_ne_zero_of_smul zero)
  exact Submodule.smul_mem _ _ (X.offLevels_le_comap_highSpan (raises · _) off)
def annihilator (A : M.Sub Unit) : Submodule (AlgebraicClosure (ZMod p)) (JetRing (AlgebraicClosure (ZMod p)) ι n) :=
  weightLE (AlgebraicClosure (ZMod p)) (normalizedWeight p (ι := ι) (n := n) 1) (S.N - 10 * (Fintype.card (WittIndex ι n)) * S.Δ) ⊓
    ⨅ (k) (μ) (_ : IsPairingMeasure (S.N - 10 * (Fintype.card (WittIndex ι n)) * S.Δ) (3 * S.Δ) (k ·) .univ μ),
      A.toSubmodule.orthogonalBilin ((X.measurePairing k μ).flip.compr₂ X.highSpan.toSubmodule.mkQ)
theorem mem_annihilator : G ∈ X.annihilator A ↔ G ∈ weightLE (AlgebraicClosure (ZMod p)) (normalizedWeight p (ι := ι) (n := n) 1) (S.N - 10 * (Fintype.card (WittIndex ι n)) * S.Δ) ∧
    ∀ k μ, IsPairingMeasure (S.N - 10 * (Fintype.card (WittIndex ι n)) * S.Δ) (3 * S.Δ) (k ·) .univ μ →
      ∀ m ∈ A.toSubmodule, X.measurePairing k μ G m ∈ X.highSpan.toSubmodule := by
  simp [annihilator, -Sub.mem_toSubmodule]
variable [DecidableEq ι]
  (low : G ∈ weightLE _ (normalizedWeight p 1) (S.N - 10 * Fintype.card (WittIndex ι n) * S.Δ))
include low
theorem mem_annihilator_of_mem_vanishingOrderGE {a : WittIndex ι n → ℝ} (sign : 0 ≤ a ∨ z = 0)
    (abs_le : ∀ β, |a β| ≤ 1) (anti : Antitone a) (order : G ∈ vanishingOrderGE z (a * (normalizedWeight p (ι := ι) (n := n) 1)) θ)
    (off : ∀ c, θ ≤ ∑ β, a β * c β + 4 * (Fintype.card (WittIndex ι n)) * S.Δ → A.toSubmodule ≤ X.offLevels z c) :
    G ∈ X.annihilator A := by
  refine X.mem_annihilator.2 ⟨low, fun k μ hμ m hm =>
    X.measurePairing_mem_highSpan z fun E block ne => off _ ?_ hm⟩
  have light (β) : (WittJet.translate n (-z) (monomial (E β) (1 : (AlgebraicClosure (ZMod p))))) ∈ supportedWeightLE p (AlgebraicClosure (ZMod p)) (Iic β) (k β) :=
    translate_monomial_mem_supportedWeightLE _ (block β)
  have factor (β) : a β * (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) ≤ (E β).weight (a * (normalizedWeight p (ι := ι) (n := n) 1)) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.mul_apply, mul_smul_comm]
    gcongr with γ hγ
    exacts [(normalizedWeight_pos γ).le, anti ((block β).1 hγ)]
  calc θ ≤ ∑ β, (a β * k β + 3 * S.Δ - (E β).weight (a * (normalizedWeight p (ι := ι) (n := n) 1))) :=
        hμ.le_sum ⟨by simp, low⟩ light sign abs_le order (fun _ => monomial_mem_vanishingOrderGE) ne
    _ ≤ ∑ β, (a β * (k β + 1 - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β)) + 4 * S.Δ) :=
        Finset.sum_le_sum fun β _ => by
          linarith [factor β, neg_le_of_abs_le (abs_le β), S.one_le_Δ]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring
theorem mem_annihilator_of_weight_le {τ : ι → ℝ} (abs_le : ∀ l, |τ l| ≤ 1) {γ : ℝ}
    (heavy : ∀ c : _ → ℝ, ∑ β : WittIndex ι n, τ β.1 * c β < γ → A ≤ ⨆ β, (X.y β).step (c β))
    (hG : G ∈ weightLE (AlgebraicClosure (ZMod p)) (normalizedWeight p τ) (γ - 10 * (Fintype.card (WittIndex ι n)) * S.Δ)) :
    G ∈ X.annihilator A := by
  have weights : (-τ ·.1) * (normalizedWeight p (ι := ι) (n := n) 1) = -normalizedWeight p τ := by
    ext
    simp [coordWeight, div_eq_mul_inv, mul_left_comm]
  have order : G ∈ vanishingOrderGE (p := p) 0 ((-τ ·.1) * (normalizedWeight p (ι := ι) (n := n) 1)) (-(γ - 10 * (Fintype.card (WittIndex ι n)) * S.Δ)) :=
    (mem_vanishingOrderGE_origin_iff weights).2 hG
  have anti : Antitone fun β : WittIndex ι n => -τ β.1 := by
    rintro _ _ ⟨⟩
    rfl
  refine X.mem_annihilator_of_mem_vanishingOrderGE low (.inr rfl) (by simp [abs_le]) anti order
    fun c le => ?_
  have small : ∑ β, τ β.1 * c β < γ := by
    simp only [neg_mul, Finset.sum_neg_distrib] at le
    linarith [S.Δ_le_mul, S.Δ_pos]
  calc A.toSubmodule ≤ ⨆ β, X.weightAtLeast β (c β) := by
        grw [Sub.toSubmodule_le_toSubmodule.2 (heavy c small), toSubmodule_iSup]
    _ ≤ X.offLevels 0 c := iSup_mono fun _ => le_sup_left
theorem mem_annihilator_distributionsAt {T : Finset (WittIndex ι n)}
    (hT : IsLowerSet (T : Set (WittIndex ι n)))
    (order : G ∈ vanishingOrderGE z ((T : Set _).indicator (normalizedWeight p (ι := ι) (n := n) 1)) (T.card * θ + 10 * (Fintype.card (WittIndex ι n)) * S.Δ)) :
    G ∈ X.annihilator (X.distributionsAt T z θ) := by
  have anti : Antitone (if · ∈ T then (1 : ℝ) else 0) := fun γ β le => by
    by_cases mem : β ∈ T <;> simp [mem, ite_nonneg, show β ∈ T → γ ∈ T from hT le]
  have weights : (T : Set _).indicator (normalizedWeight p (ι := ι) (n := n) 1) = (if · ∈ T then 1 else 0) * (normalizedWeight p (ι := ι) (n := n) 1) := by
    simp [funext_iff, indicator_apply]
  refine X.mem_annihilator_of_mem_vanishingOrderGE low (.inl fun β => by positivity) (by grind) anti
    (weights ▸ order) fun c le => ?_
  obtain ⟨β, hβ, lt⟩ := Finset.exists_lt_of_sum_lt <| calc
    ∑ β ∈ T, (θ + 3 * S.Δ) < T.card * θ + 10 * (Fintype.card (WittIndex ι n)) * S.Δ - 4 * (Fintype.card (WittIndex ι n)) * S.Δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        linarith [S.Δ_le_mul, S.card_mul_le T, S.Δ_pos]
    _ ≤ ∑ β ∈ T, c β := by simpa using le
  exact X.distributionsAt_le_offLevels hβ lt.le
omit low in
theorem distributionsAt_inf_le_highSpan (kills : G ∈ X.annihilator A)
    (ne : eval (AlgebraicClosure (ZMod p)) n (0 : ι → WittVector p (AlgebraicClosure (ZMod p))) G ≠ 0) :
    X.distributionsAt .univ 0 0 ⊓ A ≤ X.highSpan := by
  refine Sub.toSubmodule_le_toSubmodule.1 fun m hm => ?_
  obtain ⟨source, mem⟩ := Sub.mem_inf.1 hm
  obtain ⟨low, killed⟩ := X.mem_annihilator.1 kills
  let e (k) := X.projectedProduct (lastPoint p) k 1 m
  suffices ∀ k, e k ∈ X.highSpan.toSubmodule by
    simpa [Pi.one_def] using X.mem_of_forall_projectedProduct_mem _ this
  intro k
  by_cases! high : ∃ β, k β ≠ .last _ → k β + 1 ≤ S.N
  ·
    obtain ⟨β, small⟩ := high
    obtain ⟨inside, order⟩ := X.mem_distributionsAt.1 source
    have total : m ∈ X.totalAtLeast β 0 :=
      X.mem_totalAtLeast (z := 0) (mod_cast order β (Finset.mem_univ β)) (inside β) (by simp)
    exact X.projectedProduct_mem_highSpan (fun _ => one_mem _) X.totalAtLeast_mem total
      fun ne _ hv => Submodule.mem_sup_left <|
        X.level_mem_orderAtMost_of_total ne hv (by linarith [small ne])
  obtain ⟨μ, hμ⟩ := exists_isPairingMeasure (AlgebraicClosure (ZMod p)) (c := S.N - 10 * (Fintype.card (WittIndex ι n)) * S.Δ) (T := .univ)
    (fun β => Fin.val_lt_last (high β).1) (S.pow_dvd_Δ.mul_left 3) (by simp [isLowerSet_univ])
    fun β => by
      push_cast
      linarith [(high β).2, S.card_mul_le .univ, S.Δ_le_mul, S.one_le_Δ]
  push_cast at hμ
  let π (β : WittIndex ι n) : ι → WittVector p (AlgebraicClosure (ZMod p)) := lastPoint p β
  have value :
      X.measurePairing k (.single (0, π) 1) G m = eval (AlgebraicClosure (ZMod p)) n (0 : ι → WittVector p (AlgebraicClosure (ZMod p))) G • e k := by
    simp [measurePairing, π, e, Pi.one_def]
  have near : X.measurePairing k (μ - .single (0, π) 1) G m ∈ X.highSpan.toSubmodule := by
    refine X.measurePairing_mem_highSpan 0 fun E block differ => ?_
    obtain ⟨β, light⟩ : ∃ β, (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) (E β) ≤ k β - 3 * S.Δ := by
      by_contra! heavy
      refine differ ?_
      simpa [sub_eq_zero, π] using hμ.integral_eq ⟨by simp, low⟩
        (fun β => translate_monomial_mem_supportedWeightLE 0 (block β))
        (by simpa [support_monomial] using heavy)
    exact X.distributionsAt_le_offLevels (Finset.mem_univ β) (by linarith) source
  rw [← Submodule.smul_mem_iff _ ne, ← value]
  simpa using sub_mem (killed k μ hμ m mem) near
end
variable [DecidableEq ι]
open RealFiltration CatZeroCone WittVanishing.DistributionFiltrations in
def jetDuality (H : DistributionModel M S)
    {P : WittVanishing.DistributionFiltrations p ι n (M.Sub Unit)} (ρ_eq : P.ρ = S.ρ)
    (x_eq : ∀ β w, H.x β (ofPadicInt p _ w) = S.σ • P.x β w)
    (y_eq : ∀ β, H.y β = S.σ • P.y β)
    (large : S.relLowerBound ≤ relVal
      ((H.atCorner (P.corner · * S.Δ)).distributionsAt .univ (ξ := 0) (θ := 0))
      (H.atCorner (P.corner · * S.Δ - S.Δ / 8)).highSpan) :
    WittVanishing.JetDuality S.Δ P 0 :=
  let X (t : ℝ) := H.atCorner (P.corner · * S.Δ + t * S.σ)
  let κ : ℝ := 1 / (8 * S.ρ)
  have := S.nonempty
  have Δ_pos := S.Δ_pos
  have σ_pos := S.σ_pos
  have le_ρ := S.le_ρ
  have κ_pos : 0 < κ := by positivity
  have div_eq (θ : ℝ) : θ / P.ρ = θ * S.Δ / S.σ := by
    rw [ρ_eq, S.coe_σ]
    field
  have N_eq : P.ρ / 2 ^ 30 * S.Δ = S.N := by
    rw [ρ_eq, Margins.N, S.coe_σ]
    ring
  have low_eq : (P.ρ / 2 ^ 30 - 10 * (Fintype.card (WittIndex ι n)) : ℝ) * S.Δ = S.N - 10 * (Fintype.card (WittIndex ι n)) * S.Δ := by rw [sub_mul, N_eq]
  have x_eq (t β w θ) : ((X t).x β (ofPadicInt p _ w)).step (-(θ * S.Δ)) =
      (P.x β w).step (t - (θ - P.corner (.inl β)) / P.ρ) := by
    rw [atCorner_x, step_shift, x_eq, step_smul S.σ_ne_zero, div_eq]
    exact congrArg _ (by field)
  have y_eq (t β c) :
      ((X t).y β).step c = (P.y β).step (t + P.corner (.inr β) / P.ρ + c / S.σ) := by
    rw [atCorner_y, step_shift, y_eq, step_smul S.σ_ne_zero, div_eq]
    exact congrArg _ (by field)
  have point (t w T θ) : (P.distributionsAt w T θ).step t =
      (X t).distributionsAt T (ofPadicInt p _ <| w ·) (θ * S.Δ) := by
    simp only [WittVanishing.DistributionFiltrations.distributionsAt, step_fold_inf, step_window,
      step_shift, distributionsAt, x_eq, y_eq, zero_div, add_zero]
  { distributionsAt_le vanish heavy near t := by
      rw [point]
      refine (X t).distributionsAt_le_of_forall_eval_eq_zero (N_eq ▸ vanish)
        (fun r le => .trans ?_ (heavy t)) fun g => by simpa only [point, add_mul] using near g t
      simp only [y_eq]
      refine iInf_step_le_step_weightGE one_le_sum_one ?_
      simpa [← Finset.sum_div, div_eq, N_eq] using div_le_div_of_nonneg_right le σ_pos.le
    annihilator U := (X (-κ)).annihilator (U.step (-κ))
    annihilator_sup U U' := by
      simp only [annihilator, step_sup, Sub.toSubmodule_sup, Submodule.orthogonalBilin_sup,
        iInf_inf_eq, inf_inf_distrib_left (weightLE ..)]
    le_annihilator_distributionsAt w T θ hT G hG := by
      rw [point]
      exact mem_annihilator_distributionsAt _ (low_eq ▸ hG.2) hT
        (by simpa only [add_mul, mul_assoc] using! hG.1)
    le_annihilator_weightGE hτ one_le γ G hG := by
      refine mem_annihilator_of_weight_le _ (low_eq ▸ hG.2) (by simpa using! hτ)
        (fun c lt => ?_) (sub_mul γ .. ▸ hG.1)
      simp only [y_eq]
      refine step_weightGE_le one_le ?_
      simpa only [← mul_div_assoc, ← Finset.sum_div, div_eq] using
        div_lt_div_of_pos_right lt σ_pos
    le_relVal {U F} hF kills := by
      let V := (P.distributionsAt 0 .univ 0).step 0
      have inside : V ≤ (X (-κ)).distributionsAt .univ 0 0 := by
        simpa [V, point, ← Pi.zero_def] using
          (P.distributionsAt 0 .univ 0).antitone_step (neg_nonpos.2 κ_pos.le)
      have le_span : V ⊓ U.step (-κ) ≤ (X (-κ)).highSpan := (inf_le_inf_right _ inside).trans <|
        distributionsAt_inf_le_highSpan _ kills (by simpa [padicEval, ← Pi.zero_def] using hF)
      have κ_eq : κ * S.σ = S.Δ / 8 := by
        rw [S.coe_σ]
        field
      calc _ = S.relLowerBound * κ := by
            simp only [ρ_eq, κ, Margins.relLowerBound]
            field
        _ ≤ relVal V (X (-κ)).highSpan * κ := by
            grw [large]
            simp [V, point, X, κ_eq, ← Pi.zero_def, ← sub_eq_add_neg]
        _ ≤ relVal V (U.step (-κ)) * κ := by grw [relVal_le_of_inf_le le_span]
        _ ≤ relVal (P.distributionsAt 0 .univ 0) U := by
            simpa using! relVal_step_mul_le _ U (neg_nonpos.2 κ_pos.le) }
end LocalComparison.DistributionModel
end
end

-- New.WittVanishing.JetDuality.Cell
section
open Finset Fintype Function Discrete LocalComparison MetricLattice CompleteMetricLattice
  MeasureTheory CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace RealFiltration
variable {L ι : Type*} [CompleteMetricLattice L] {V J : L}
theorem mean_coneSum (s : Finset ι) (u : ι → RealFiltration L) :
    (coneSum s u).mean = ∑ i ∈ s, (u i).mean :=
  coneSum_induction_on (u := u) (P := fun t x => x.mean = ∑ i ∈ t, (u i).mean) s
    (by simp [mean_zero]) fun _ _ _ _ _ ih => by rw [mean_coneAdd, ih, sum_cons]
variable [Fintype ι]
theorem exists_lt_add_of_coneSum {x h : ι → RealFiltration L} {a c : ι → ℝ} {r s t : ℝ}
    (ne : ¬V ≤ J) (x_lt : ∀ i, (x i).step (a i) ≤ J) (le_h : ∀ i, V ≤ (h i).step (c i))
    (le_sum : V ≤ (coneSum univ x).step s) (sum_lt : (coneSum univ h).step t ≤ J)
    (le : t ≤ s + card ι * r) : ∃ i, c i < a i + r := by
  have lt {u : RealFiltration L} {a b} (le : V ≤ u.step a) (ge : u.step b ≤ J) : a < b :=
    lt_of_not_ge fun b_le => ne (le.trans ((u.antitone_step b_le).trans ge))
  have lower : ∑ i, c i < t := lt (le_step_coneSum le_h) sum_lt
  have upper : s ≤ ∑ i, a i := le_of_forall_gt fun b gt => lt le_sum <|
    step_coneSum_le (fun i _ lt => ((x i).antitone_step lt.le).trans (x_lt i)) b gt
  suffices ∑ i, c i < ∑ i, (a i + r) by simpa using exists_lt_of_sum_lt this
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith
noncomputable def allButAtMost [DecidableEq ι] (m : ℕ) (C : ι → L) : L :=
  ⨆ s ∈ {s : Finset ι | #s ≤ m}, sᶜ.inf C
theorem allButAtMost_mem [DecidableEq ι] {D : Sublattice L} (top : ⊤ ∈ D) {C : ι → L}
    (mem : ∀ i, C i ∈ D) (m : ℕ) : allButAtMost m C ∈ D :=
  D.supClosed.biSup_mem_of_nonempty (Set.toFinite _) ⟨∅, by simp⟩
    fun _ _ => inf_mem _ top D.infClosed _ _ fun i _ => mem i
theorem le_relVal_allButAtMost_add [Nonempty ι] [DecidableEq ι] (unit : val (⊤ : L) = 1) {C : ι → L}
    {η : ℝ} (fails : ∀ i, η ≤ relVal ⊤ (C i)) (m : ℕ) :
    η ≤ relVal ⊤ (allButAtMost m C) + m / card ι := by
  set H := allButAtMost m C
  let u := coneSum univ fun i => indicator (C i)
  have holds (i) : val (C i) ≤ 1 - η := by simpa [relVal, unit, le_sub_comm] using fails i
  have mean_le := calc u.mean
    _ = ∑ i, val (C i) := by simp only [u, mean_coneSum, mean_indicator]
    _ ≤ card ι * (1 - η) := by grw [holds, sum_const, card_univ, nsmul_eq_mul]
  have count (s : Finset ι) : s.inf C ≤ u.step #s := by
    simpa using le_step_coneSum (s := univ) (c := (if · ∈ s then 1 else 0)) fun i => by
      by_cases mem : i ∈ s <;> simp [step_indicator, mem, inf_le, zero_lt_one.not_ge]
  have many : H ≤ u.step (card ι - m) := iSup₂_le fun s (le : #s ≤ m) =>
    (count sᶜ).trans (u.antitone_step (by grw [← le, card_compl, Nat.cast_sub s.card_le_univ]))
  have markov := calc (card ι - m) * val H
    _ ≤ ⟪indicator H, u⟫ := mul_val_le_inner_indicator many
    _ ≤ ⟪indicator ⊤, u⟫ := monotone_inner_indicator (by simpa using count ∅) le_top
    _ = u.mean := inner_indicator_top u
  have le_one : m * val H ≤ m * 1 := by grw [val_le_val_top, unit]
  rw [relVal, unit, top_inf_eq, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith
end RealFiltration
variable {p n : ℕ} {ι : Type} [Fintype ι]
theorem LocalComparison.Margins.chebyshev_add_unionBound_lt [NeZero p] (P : Margins p ι n) :
    2 * (8 * (Fintype.card (WittJet.WittIndex ι n)) * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 +
      P.ρ ^ (6 * (Fintype.card (WittJet.WittIndex ι n))) * (2 * P.relLowerBound) + (Fintype.card (WittJet.WittIndex ι n)) / P.ρ < (2 ^ 46)⁻¹ := by
  have := P.nonempty
  have σ_pos := P.σ_pos
  have one_le_ρ : (1 : ℝ) ≤ P.ρ := by linarith [P.le_ρ]
  let A : ℝ := 2 ^ 60 * ((Fintype.card (WittJet.WittIndex ι n)) * n)
  have b_le : (Fintype.card (WittJet.WittIndex ι n)) ≤ A := by
    unfold A
    grw [← P.one_le_n, ← one_le_pow₀ one_le_two, one_mul, mul_one]
  have large : 2 ^ 53 * A ≤ P.ρ := by
    rw [← mul_assoc, ← pow_add]
    exact_mod_cast P.mul_le_ρ
  have chebyshev : 2 * (8 * (Fintype.card (WittJet.WittIndex ι n)) * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 = 16 * A / P.ρ := by
    unfold N A
    field
  have unionBound : P.ρ ^ (6 * (Fintype.card (WittJet.WittIndex ι n))) * (2 * P.relLowerBound) ≤ 2 / P.ρ :=
    calc _ = (2 / P.ρ ^ (4 * (Fintype.card (WittJet.WittIndex ι n))) : ℝ) := by
          unfold relLowerBound
          field
      _ ≤ _ := by grw [← le_self_pow₀ one_le_ρ (by positivity)]
  clear_value A
  have budget : 16 * A + 2 + (Fintype.card (WittJet.WittIndex ι n)) < (2 ^ 46)⁻¹ * P.ρ := by linarith [P.one_le_b]
  grw [chebyshev, unionBound, ← add_div, ← add_div]
  exact (div_lt_iff₀ (by positivity)).2 budget
open RealFiltration in
theorem LocalComparison.Margins.exists_step_coneAdd_le [NeZero p] (P : Margins p ι n)
    {L R : Type*} [CompleteMetricLattice L] {f : R → Fin P.ρ → RealFiltration L}
    {c : R → Fin P.ρ → ℝ} {V J : L} (x h : (WittJet.WittIndex ι n) → R) (y w : R) (ne : ¬V ≤ J)
    (above : ∀ t i, V ≤ (f t i).step (c t i))
    (below : ∀ t i, (f t i).step (c t i + P.Δ / 16) ≤ J)
    (le_sum : ∀ t, V ≤ (coneSum univ (f t)).step (-(P.ρ * P.N)))
    (sum_lt : ∀ t, (coneSum univ (f t)).step (P.ρ * P.N) ≤ J)
    (low : allButAtMost (Fintype.card (WittJet.WittIndex ι n)) (f w · |>.step (-(8 * P.N))) ≤ J) :
    ∃ (i : (WittJet.WittIndex ι n) → Fin P.ρ) (j : (WittJet.WittIndex ι n) ↪ Fin P.ρ), ∀ β,
      let a := c (x β) (i β)
      let a' := c y (j β)
      ((ConeAdd.coneAdd (ConeAdd.coneAdd (f (x β) (i β)) (f (h β) (i β))) (f w (j β)))).step (a + (a - 2 * P.N)) ≤ J ∧
        ((ConeAdd.coneAdd (f (x β) (i β)) (f y (j β)))).step (a + a' + P.Δ / 8) ≤ J := by
  have near (β) : ∃ i, c (h β) i < c (x β) i + P.Δ / 16 + 2 * P.N :=
    exists_lt_add_of_coneSum ne (below (x β)) (above (h β)) (le_sum (x β)) (sum_lt (h β))
      (by rw [Fintype.card_fin]; linarith)
  choose i near using near
  obtain ⟨j, small⟩ : ∃ j : (WittJet.WittIndex ι n) ↪ Fin P.ρ, ∀ β, c w (j β) < -(8 * P.N) := by
    let s : Finset (Fin P.ρ) := {j | c w j < -(8 * P.N)}
    have high : V ≤ sᶜ.inf (f w · |>.step (-(8 * P.N))) := Finset.le_inf fun j mem =>
      (above w j).trans (antitone_step _ (by simpa [s] using mem))
    have many : (Fintype.card (WittJet.WittIndex ι n)) ≤ #s := le_of_not_ge fun few => ne (high.trans (iSup₂_le_iff.1 low s few))
    simpa [s, Set.range_subset_iff] using Embedding.exists_of_card_le_finset many
  refine ⟨i, j, fun β => ⟨?_, step_coneAdd_le (below _ _) (below _ _) (by linarith)⟩⟩
  refine step_coneAdd_le (step_coneAdd_le (below _ _) (below _ _) le_rfl) (below _ _) ?_
  linarith [near β, small β, P.N_pos, P.Δ_le_N]
namespace ModP.SpectralMeasure
open DigitProfile RealFiltration WittJet
variable [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0} (S : SpectralMeasure W 𝔥)
  (γ : Profile) (P : Margins p ι n)
structure HasStandardDigit (σ : ℝ) : Prop where
  norm_eq : ‖S.filtration 1 (onAllDigits γ)‖ = σ
  le_relVal Z : (2 ^ 46)⁻¹ ≤ relVal ⊤ ((S.filtration 1 (onAllDigits γ) Z).step (-(σ / 2 ^ 27)))
section
variable (E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ n))
noncomputable def cellProbability (a : (WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → ℝ) : ℝ :=
  relVal (⨅ β, ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β).step (a (.inl β)) ⊓ ((fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β).step (a (.inr β)))
    (⨆ β, ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) fun ω => E ω (Sum.inl β) + p ^ Fin.val (Sigma.snd β) * E ω (Sum.inr β)) β).step (a (.inl β) - 2 * P.N) ⊔
      ((ConeAdd.coneAdd ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β) ((fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β))).step (a (.inl β) + a (.inr β) + P.Δ / 8))
variable {S γ P E}
theorem HasStandardDigit.norm_sq_le {σ : ℝ} (digit : S.HasStandardDigit γ σ) {j : ℕ} (le : j ≤ n) :
    ‖(S.filtration n (onLowDigits j γ))‖ ^ 2 ≤ n * σ ^ 2 := by
  grw [← inner_self, S.inner_filtration_onLowDigits le_rfl le, digit.norm_eq, le]
open DistributionModel in
theorem cellProbability_le_relVal_highSpan (digit : S.HasStandardDigit γ P.σ)
    {H : DistributionModel W.M P} (x_eq : ∀ β, H.x β 0 = (fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β)
    (l_eq : ∀ β, H.x β (lastPoint p β) = (fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) fun ω => E ω (Sum.inl β) + p ^ Fin.val (Sigma.snd β) * E ω (Sum.inr β)) β) (y_eq : ∀ β, H.y β = (fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β) {a : (WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → ℝ}
    (le : ∀ α, -(P.ρ * P.N) ≤ a α) : S.cellProbability γ P E a ≤
      relVal ((H.atCorner a).distributionsAt univ 0 0) (H.atCorner (a · - P.Δ / 8)).highSpan +
        P.relLowerBound := by
  let V := ⨅ β, ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β).step (a (.inl β)) ⊓ ((fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β).step (a (.inr β))
  let Y := ⨆ β, ((fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β).step (p ^ (P.a + 1) / 2)
  let J := ⨆ β, ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) fun ω => E ω (Sum.inl β) + p ^ Fin.val (Sigma.snd β) * E ω (Sum.inr β)) β).step (a (.inl β) - 2 * P.N) ⊔
    ((ConeAdd.coneAdd ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β) ((fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β))).step (a (.inl β) + a (.inr β) + P.Δ / 8)
  have corner : (H.atCorner a).distributionsAt univ 0 0 = V := by
    simp [V, distributionsAt, x_eq, y_eq, step_shift, iInf_inf_eq, inf_univ_eq_iInf,
      inf_comm]
  have span : (H.atCorner (a · - P.Δ / 8)).highSpan ≤ Y ⊔ J := by
    simp only [highSpan, total, atCorner, x_eq, l_eq, y_eq, shift_coneAdd_shift,
      step_shift, Y, J, ← iSup_sup_eq]
    refine iSup_mono fun β => sup_le_sup (antitone_step _ ?_)
      (sup_le_sup (antitone_step _ ?_) (antitone_step _ ?_)) <;>
      linarith [P.mul_add_le_pow_div_two, P.Δ_le_N, P.Δ_pos, le (.inr β)]
  have rare : val Y ≤ P.relLowerBound := P.val_iSup_step_le fun β => by
    simpa using digit.norm_sq_le le_rfl
  calc S.cellProbability γ P E a = relVal V J := rfl
    _ ≤ relVal V (Y ⊔ J) + val Y := relVal_le_relVal_sup_add_val ..
    _ ≤ _ := by grw [corner, relVal_mono le_rfl span, rare]
theorem relVal_le_cellProbability (hE : Uniform E) (a : (WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → ℝ) :
    relVal (⨅ β, ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β).step (a (.inl β)) ⊓ ((fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β).step (a (.inr β)))
      (⨆ β : (WittJet.WittIndex ι n), ((ConeAdd.coneAdd (ConeAdd.coneAdd ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β) (((S.filtration n (onLowDigits β.2 γ))) (E · (.inl β)))) (((S.filtration n (onLowDigits 1 γ))) (E · (.inr β))))).step
          (a (.inl β) + (a (.inl β) - 2 * P.N)) ⊔
        ((ConeAdd.coneAdd ((fun β => ((S.filtration n (onLowDigits (blockDepth β) γ))) (E · (Sum.inl β))) β) ((fun β => ((S.filtration n (onLowDigits n γ))) (E · (Sum.inr β))) β))).step (a (.inl β) + a (.inr β) + P.Δ / 8)) ≤ S.cellProbability γ P E a := by
  apply relVal_le_of_inf_le
  grw [iInf_mono fun _ => inf_le_left]
  simpa only [S.prod_zero_add_shear_pow γ (Fin.isLt _), CenteredFamily.prod_pair,
    CenteredFamily.shear_pair, CenteredFamily.add_apply, hE.blocks.apply,
    CenteredFamily.zero_apply, coneAdd_zero] using!
    iInf_step_inf_iSup_step_le hE.blocks (fun β => S.inner_coneAdd_pow_mul γ β.2.isLt) ..
open CenteredFamily in
theorem cellProbability_congr {E'} (hE : Uniform E) (hE' : Uniform E') :
    S.cellProbability γ P E = S.cellProbability γ P E' := by
  obtain ⟨g, rfl⟩ := hE.exists_smul_eq hE'
  have plain (j α) : g • ((S.filtration n (onLowDigits j γ))) (E · α) = ((S.filtration n (onLowDigits j γ))) ((g • E) · α) :=
    smul_apply_eq_apply_smul _ g (hE.apply α)
  have sheared (j c β) : g • ((S.filtration n (onLowDigits j γ))) (fun ω => E ω (.inl β) + c * E ω (.inr β)) =
      ((S.filtration n (onLowDigits j γ))) fun ω => (g • E) ω (.inl β) + c * (g • E) ω (.inr β) :=
    smul_apply_eq_apply_smul _ g ((hE.comp_equiv (Discrete.shear fun _ => c)).apply (.inl β))
  let φ : W.M.Sub Unit ≃o W.M.Sub Unit :=
    (MulAction.toPerm g).toOrderIso (W.action _).isLax.monotone (W.action _).isLax.monotone
  have dims (U) : val (φ U) = val U := (W.action _).dim_app U
  have kept (V J) : relVal (φ V) (φ J) = relVal V J := by simp only [relVal, ← map_inf, dims]
  have steps (u : W.M.Filtration) (c) : φ (u.step c) = (g • u).step c := rfl
  ext a
  rw [cellProbability, cellProbability, ← kept]
  congr 1
  ·
    simp only [map_iInf, map_inf, steps, plain]
  ·
    simp only [map_iSup, map_sup, steps, group_smul_coneAdd, plain, sheared]
end
variable {S γ P}
theorem HasStandardDigit.le_relVal_step_lowestDigit (digit : S.HasStandardDigit γ P.σ)
    {Z : SampleSpace → ZMod (p ^ n)} (hZ : Uniform Z) :
    (2 ^ 46)⁻¹ ≤ relVal ⊤ ((((S.filtration n (onLowDigits 1 γ))) Z).step (-(8 * P.N))) := by
  have level : 8 * P.N = P.σ / 2 ^ 27 := by
    rw [Margins.N]
    ring
  rw [S.filtration_onLowDigits_apply P.n_pos γ hZ, level]
  exact digit.le_relVal _
open scoped Classical in
theorem relVal_le_add_sum_cellProbability (digit : S.HasStandardDigit γ P.σ)
    {Q : SampleSpace → Option (WittJet.WittIndex ι n) × Fin P.ρ → ZMod (p ^ n)} (hQ : Uniform Q)
    {E : SampleSpace → (WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → ZMod (p ^ n)} (hE : Uniform E) :
    relVal ⊤ (allButAtMost (Fintype.card (WittJet.WittIndex ι n)) fun i => (((S.filtration n (onLowDigits 1 γ))) (Q · (none, i))).step (-(8 * P.N))) ≤
      2 * (8 * (Fintype.card (WittJet.WittIndex ι n)) * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 +
        ∑ ⟨_i, _j, k⟩ : ((WittJet.WittIndex ι n) → Fin P.ρ) × ((WittJet.WittIndex ι n) ↪ Fin P.ρ) × ((WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → Fin (P.ρ ^ 2)),
          S.cellProbability γ P E fun α => gridValue P.ρ (k α) * P.Δ := by
  have := P.nonempty
  let x (β) : Option (WittJet.WittIndex ι n) × Bool := (some β, true)
  let h (β) : Option (WittJet.WittIndex ι n) × Bool := (some β, false)
  let y : Option (WittJet.WittIndex ι n) × Bool := (none, true)
  let w : Option (WittJet.WittIndex ι n) × Bool := (none, false)
  let d : Option (WittJet.WittIndex ι n) × Bool → ℕ
    | (some β, true) => blockDepth β
    | (some β, false) => β.2
    | (none, true) => n
    | (none, false) => 1
  let f (t i) := ((S.filtration n (onLowDigits (d t) γ))) (Q · (t.1, i))
  let u (q : _ × Option (Fin P.ρ)) := q.2.elim (coneSum univ (f q.1)) (f q.1)
  have row (t) : ∑ i, ‖u (t, i)‖ ^ 2 = 2 * P.ρ * ‖(S.filtration n (onLowDigits (d t) γ))‖ ^ 2 := by
    have pool := hQ.subfamily (Prod.mk_right_injective t.1)
    have sum : ‖coneSum univ (f t)‖ ^ 2 = ∑ _i : Fin P.ρ, ‖(S.filtration n (onLowDigits (d t) γ))‖ ^ 2 := by
      simpa only [← inner_self] using! CenteredFamily.inner_coneSum_apply pool _ _
    simp [u, sum, f, two_mul, add_mul]
  have variance : ∑ q, ‖u q‖ ^ 2 ≤ 8 * (Fintype.card (WittJet.WittIndex ι n)) * n * P.ρ * P.σ ^ 2 := by
    have le (t) : d t ≤ n := by grind [P.n_pos, blockDepth_le]
    grw [sum_prod_type, sum_congr rfl fun t _ => row t, digit.norm_sq_le (le _)]
    simp only [sum_const, card_univ, card_prod, card_option, card_bool]
    grw [Nat.add_le_add_left (Fintype.card_pos (α := (WittJet.WittIndex ι n)))]
    exact le_of_eq (by ring)
  let H := allButAtMost (Fintype.card (WittJet.WittIndex ι n)) (f w · |>.step (-(8 * P.N)))
  obtain ⟨D, distrib, flat, steps⟩ := (S.isFlat_range_piFiltration Q).exists_isDistributive
  have mem (t i) : (f t i).StepsIn D := by
    refine steps _ ⟨Pi.single (t.1, i) (onLowDigits (d t) γ), ?_⟩
    exact (S.piFiltration_eq_filtration (t.1, i) (by simp +contextual) hQ).trans (by simp [f])
  have u_mem : ∀ q, (u q).StepsIn D
    | (t, none) => coneSum_induction_on (P := fun _ (x : W.M.Filtration) => x.StepsIn D) _
        flat.zero_mem fun i _ _ _ _ => flat.coneAdd_mem (mem t i)
    | (t, some i) => mem t i
  have top_mem : ⊤ ∈ D := by simpa [step_zero] using flat.zero_mem 0
  have H_mem : H ∈ D := allButAtMost_mem top_mem (mem w · _) (Fintype.card (WittJet.WittIndex ι n))
  let e (k : ℕ) := gridValue P.ρ k * P.Δ
  have ⟨first, last⟩ : e 0 = -(P.ρ * P.N) ∧ e (P.ρ ^ 2) = P.ρ * P.N := by
    simp only [e, gridValue, Margins.N, P.coe_σ]
    push_cast
    constructor <;> ring
  have next (k) : e (k + 1) ≤ e k + P.Δ / 16 := by
    simp only [e, gridValue, Nat.cast_succ]
    linarith [P.Δ_pos]
  have bounded (k : Fin (P.ρ ^ 2)) : -(P.ρ * P.N) ≤ e k ∧ e (k + 1) ≤ P.ρ * P.N :=
    ⟨neg_le_of_abs_le (P.abs_gridValue_mul_le k.is_le'),
      le_of_abs_le (P.abs_gridValue_mul_le k.isLt)⟩
  let T := ((WittJet.WittIndex ι n) → Fin P.ρ) × ((WittJet.WittIndex ι n) ↪ Fin P.ρ) × ((WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → Fin (P.ρ ^ 2))
  let A : T → _ := fun (i, j, k) =>
    ⨅ β, (f (x β) (i β)).step (e (k (.inl β))) ⊓ (f y (j β)).step (e (k (.inr β)))
  let C : T → _ := fun (i, j, k) => ⨆ β,
    ((ConeAdd.coneAdd (ConeAdd.coneAdd (f (x β) (i β)) (f (h β) (i β))) (f w (j β)))).step
        (e (k (.inl β)) + (e (k (.inl β)) - 2 * P.N)) ⊔
      ((ConeAdd.coneAdd (f (x β) (i β)) (f y (j β)))).step (e (k (.inl β)) + e (k (.inr β)) + P.Δ / 8)
  have cell (t : T) : relVal (A t) (C t) ≤ S.cellProbability γ P E (e <| t.2.2 ·) := by
    let member := Sum.elim (fun β => (some β, t.1 β)) fun β => (none, t.2.1 β)
    have members : Uniform fun ω α => Q ω (member α) :=
      hQ.subfamily (by simp +contextual [member, Injective])
    rw [cellProbability_congr hE members]
    grw [← relVal_le_cellProbability members]
    rfl
  have cover (V J) (k : _ → Fin (P.ρ ^ 2)) (ne : ¬V ≤ J) (low : H ≤ J)
      (above : ∀ q, V ≤ (u q).step (e (k q))) (below : ∀ q, (u q).step (e (k q + 1)) ≤ J) :
      ∃ t, V ≤ A t ∧ C t ≤ J := by
    obtain ⟨i, j, sums⟩ := P.exists_step_coneAdd_le (f := f) (c := fun t i => e (k (t, i)))
      x h y w ne (above := fun t i => above (t, i))
      (below := fun t i => (antitone_step _ (next _)).trans (below (t, i)))
      (le_sum := fun t => (above (t, none)).trans (antitone_step _ (bounded _).1))
      (sum_lt := fun t => (antitone_step _ (bounded _).2).trans (below (t, none))) low
    let corner := Sum.elim (fun β => k (x β, i β)) fun β => k (y, j β)
    exact ⟨(i, j, corner), le_iInf fun β => le_inf (above (x β, i β)) (above (y, j β)),
      iSup_le fun β => sup_le (sums β).1 (sums β).2⟩
  calc relVal ⊤ H ≤ 2 * (∑ q, ‖u q‖ ^ 2) / (P.ρ * P.N) ^ 2 + ∑ t, relVal (A t) (C t) :=
        relVal_le_add_sum_of_cover (by positivity [P.N_pos, P.le_ρ]) distrib u_mem H_mem
          first last cover
    _ ≤ _ := by grw [variance, cell]
theorem exists_le_cellProbability (digit : S.HasStandardDigit γ P.σ) :
    ∃ k : (WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → Fin (P.ρ ^ 2), ∀ E, Uniform E →
      2 * P.relLowerBound ≤ S.cellProbability γ P E fun α => gridValue P.ρ (k α) * P.Δ := by
  classical
  have : NeZero P.ρ := ⟨Nat.cast_ne_zero.1 (by positivity [P.le_ρ] : (P.ρ : ℝ) ≠ 0)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : SampleSpace → Option (WittJet.WittIndex ι n) × Fin P.ρ → ZMod (p ^ n), Uniform Q :=
    ⟨_, uniform_uniformVariable _⟩
  let H := allButAtMost (Fintype.card (WittJet.WittIndex ι n)) fun i => (((S.filtration n (onLowDigits 1 γ))) (Q · (none, i))).step (-(8 * P.N))
  have often : (2 ^ 46)⁻¹ ≤ relVal ⊤ H + (Fintype.card (WittJet.WittIndex ι n)) / P.ρ := by
    simpa only [Fintype.card_fin] using le_relVal_allButAtMost_add W.M.val_top_unit
      (fun i => digit.le_relVal_step_lowestDigit (hQ.apply (none, i))) (Fintype.card (WittJet.WittIndex ι n))
  let T := ((WittJet.WittIndex ι n) → Fin P.ρ) × ((WittJet.WittIndex ι n) ↪ Fin P.ρ) × ((WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → Fin (P.ρ ^ 2))
  have choices : card T ≤ P.ρ ^ (6 * (Fintype.card (WittJet.WittIndex ι n))) := by
    simp only [T, card_prod, card_embedding_eq, card_fun, card_sum, Fintype.card_fin]
    grw [Nat.descFactorial_le_pow]
    exact le_of_eq (by ring)
  have hE₀ := uniform_uniformVariable ((WittJet.WittIndex ι n) ⊕ (WittJet.WittIndex ι n) → ZMod (p ^ n))
  let cell (t : T) :=
    S.cellProbability γ P (uniformVariable _) fun α => gridValue P.ρ (t.2.2 α) * P.Δ
  have cover : relVal ⊤ H ≤ 2 * (8 * (Fintype.card (WittJet.WittIndex ι n)) * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 + ∑ t, cell t :=
    relVal_le_add_sum_cellProbability digit hQ hE₀
  obtain ⟨t, likely⟩ : ∃ t, 2 * P.relLowerBound ≤ cell t := by
    by_contra! rare
    have sum_le : ∑ t, cell t ≤ P.ρ ^ (6 * (Fintype.card (WittJet.WittIndex ι n))) * (2 * P.relLowerBound) := by
      have := P.relLowerBound_pos
      grw [(rare _).le, sum_const, card_univ, choices, nsmul_eq_mul, Nat.cast_pow]
    linarith [P.chebyshev_add_unionBound_lt]
  exact ⟨t.2.2, fun E hE => cellProbability_congr hE₀ hE ▸ likely⟩
end ModP.SpectralMeasure
end

-- New.WittVanishing.JetDuality.WittAction.DigitExtension
section
open Function Discrete RealFiltration CatZeroCone LocalComparison WittJet ValuedModule
  MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP.SpectralMeasure
open CenteredFamily WittVector DigitProfile Matrix
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
  {E : SampleSpace → B ⊕ B → ZMod (p ^ n)}
theorem splitting_single_up (γ : Profile) (hE : Uniform E) (s : B ⊕ B) (q : ℕ) :
    (S.splitting γ (Pi.single s q) hE).up = S.filtration n (onAllDigits (q • γ)) (E · s) :=
  (S.piFiltration_eq_filtration s (fun _ ne => by apply DigitProfile.ext; intro i; simp [ne]) hE).trans (by simp)
namespace IsTeichmullerAction
variable {γ : Profile} [Module (WittVector p (AlgebraicClosure (ZMod p))) (S.characters n γ).Carrier]
  (h : S.IsTeichmullerAction n γ) {Z : (S.characters n γ).Sub Unit} {β : B} {d : ℕ}
  {χ : WittVector p (AlgebraicClosure (ZMod p))}
variable (Z β χ) in
def slopeLine : (S.characters n γ).Sub (B ⊕ B) :=
  ((h.exists_graph χ).choose ⊓ Z.comap (selectionMatrix _ 0)).map
    (selectionMatrix _ ![.inl β, .inr β])ᵀ
theorem mem_slopeLine {a} : a ∈ (h.slopeLine Z β) χ ↔ ∃ u ∈ Z.toSubmodule, (Sum.elim (Pi.single β u) (Pi.single β (χ • u))) = a := by
  have part (b) : b ∈ (h.exists_graph χ).choose ⊓ Z.comap (selectionMatrix _ 0) ↔
      ∃ u ∈ Z.toSubmodule, ![u, χ • u] = b := by
    simp [(h.exists_graph χ).choose_spec, comp_def, funext_iff, and_comm]
  have place (u v : (S.characters n γ).Carrier) :
      (selectionMatrix (ZMod (p ^ n)) ![.inl β, .inr β])ᵀ.onTuples ![u, v] = (Sum.elim (Pi.single β u) (Pi.single β v)) := by
    simp [funext_iff, onTuples_apply, selectionMatrix, Pi.single_apply]
  simp only [slopeLine, Sub.mem_map, part, exists_exists_and_eq_and, place]
theorem family_slopeLine_eq_family_shear (hE : Uniform E) (z : ℕ) :
    ((h.slopeLine Z β) χ).family E = ((h.slopeLine Z β) (χ - z)).family (shear z ∘ E) := by
  let M : Matrix (B ⊕ B) (B ⊕ B) (ZMod (p ^ n)) := fromBlocks 1 0 (diagonal fun _ => z) 1
  have moved : (h.slopeLine Z β) χ = ((h.slopeLine Z β) (χ - z)).map M := by
    simp only [Sub.ext_iff, Sub.mem_map, mem_slopeLine, exists_exists_and_eq_and]
    simp [M, funext_iff, onTuples_apply, Matrix.one_apply, diagonal_apply, Pi.single_apply,
      sub_smul, Nat.cast_smul_eq_nsmul, ite_add_ite]
  have same : ⇑M.vecMulLinear.toAddMonoidHom = shear (z : B → ZMod (p ^ n)) := by
    simp [M, vecMul_fromBlocks, funext_iff, mul_comm]
  have balanced := same ▸ IsBalanced.of_bijective (shear (z : B → ZMod (p ^ n))).bijective
  rw [moved]
  simp only [family_map_eq_comap balanced, comap_apply _ _ _ hE, same]
theorem orbitMap_slopeLine (w : ℕ) (β' : B) (s : (AlgebraicClosure (ZMod p))ˣ) :
    orbitMap (Pi.single (.inr β') (p ^ n * w)) s ((h.slopeLine Z β) χ) =
      (h.slopeLine Z β) ((if β = β' then teichmuller p (s : (AlgebraicClosure (ZMod p))) ^ w else 1) * χ) := by
  rw [← SetLike.coe_set_eq, ← smul_eq_mul, Pi.single_smul, h.coe_orbitMap]
  ext
  simp only [Set.mem_smul_set, SetLike.mem_coe, mem_slopeLine, exists_exists_and_eq_and]
  congr! 4
  ext (α | α) <;> by_cases α = β <;> simp [diagonal_apply, Pi.single_apply, mul_smul, *]
variable (hZ : Z.family = S.piFiltration n fun _ => onLowDigits d γ)
include hZ
theorem family_slopeLine_natCast (hE : Uniform E) (z : ℕ) : ((h.slopeLine Z β) z).family E =
    S.filtration n (onLowDigits d γ) fun ω => E ω (.inl β) + z * E ω (.inr β) := by
  let M := replicateCol Unit ((Sum.elim (Pi.single β 1) (Pi.single β (z : ZMod (p ^ n)))))
  have line : (h.slopeLine Z β) z = Z.map M := by
    simp [Sub.ext_iff, Sub.mem_map, mem_slopeLine, M, funext_iff, onTuples_apply, Pi.single_apply,
      Nat.cast_smul_eq_nsmul, (Equiv.funUnique Unit _).exists_congr_left, Sub.mem_iff_toSubmodule,
      -Sub.mem_toSubmodule]
  have balanced : IsBalanced M.vecMulLinear.toAddMonoidHom :=
    .of_surjective_addMonoidHom _ fun u => ⟨Pi.single (.inl β) (u ()), by simp [M, funext_iff]⟩
  rw [line, family_map_eq_comap balanced, comap_apply _ _ _ hE, hZ,
    S.piFiltration_eq_filtration () (by simp) (hE.comp balanced)]
  simp [M, vecMul, dotProduct, Pi.single_apply, mul_comm]
theorem slopeLine_eq_of_dvd {χ'} (dvd : (p : WittVector p (AlgebraicClosure (ZMod p))) ^ d ∣ χ - χ') : (h.slopeLine Z β) χ = (h.slopeLine Z β) χ' := by
  have same (u) (mem : u ∈ Z.toSubmodule) : χ • u = χ' • u := by
    simpa [funext_iff, sub_smul, sub_eq_zero] using h.smul_subset (G := .of fun _ _ => χ - χ')
      hZ (family_bot.trans S.piFiltration_zero.symm) (fun _ _ _ => ⟨d, dvd, by simp⟩) ⟨_, mem, rfl⟩
  refine ValuedModule.Sub.ext fun a => ?_
  rw [mem_slopeLine, mem_slopeLine]
  exact exists_congr fun u => and_congr_right fun mem => by rw [same u mem]
end IsTeichmullerAction
variable (S) in
theorem exists_distributionModel {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Margins p ι n) {E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ n)}
    (hE : Uniform E) {γ δ : Profile} (full : ∀ μ, γ μ = 0 ∨ (γ μ : ℝ) = 𝔥 * μ)
    (scaled : (p ^ P.a : ℝ≥0) • γ = δ) :
    ∃ X : DistributionModel W.M P,
      (∀ β z, X.x β (ofPadicInt p (AlgebraicClosure (ZMod p)) z) = S.filtration n (onLowDigits (blockDepth β) δ)
        fun ω => E ω (.inl β) + PadicInt.toZModPow _ z * E ω (.inr β)) ∧
      ∀ β, X.y β = S.filtration n (onLowDigits n δ) (E · (.inr β)) := by
  have : NeZero n := ⟨P.n_pos.ne'⟩
  obtain ⟨_, h⟩ := S.exists_isTeichmullerAction n (k := 0) (one_smul ..) full
  let d : WittIndex ι n → ℕ := blockDepth
  have digits (d) : ∃ Z : (S.characters n γ).Sub Unit,
      Z.family = S.piFiltration n fun _ => onLowDigits d γ :=
    exists_family_eq (S.piFiltration_mono fun _ => onLowDigits_le_onAllDigits _ d)
  choose Z hZ using digits
  obtain ⟨k, a_eq⟩ := exists_add_of_le P.n_le
  let ℓ (β χ) := (h.slopeLine (Z (d β)) β χ).family E
  let L (β) (z : ℕ) :=
    S.splitting γ (Pi.single (.inr β) (p ^ P.a)) (hE.comp_equiv (shear z))
  have moved (β) (z : ℕ) (s β' χ) : (L β z).orbitMap s (ℓ β' χ) =
      ℓ β' (z + (if β' = β then teichmuller p (s : (AlgebraicClosure (ZMod p))) ^ p ^ k else 1) * (χ - z)) := by
    have centred (χ) : ℓ β' χ = (h.slopeLine (Z (d β')) β' (χ - z)).family (shear z ∘ E) :=
      h.family_slopeLine_eq_family_shear hE z
    rw [centred, centred, add_sub_cancel_left, ← h.orbitMap_slopeLine, ← pow_add, ← a_eq]
    exact (family_orbitMap_apply _).symm
  let F := map (p := p) (iterateFrobenius (AlgebraicClosure (ZMod p)) p (n - 1 + k))
  let x (β χ) := (p ^ P.a : ℝ≥0) • ℓ β (F χ)
  let y (β) := S.filtration _ (onAllDigits δ) (E · (.inr β))
  have x_eq (β) (z : ℕ) : x β z =
      S.filtration n (onLowDigits (d β) δ) fun ω => E ω (.inl β) + z * E ω (.inr β) := by
    have line : ℓ β (F z) =
        S.filtration n (onLowDigits (d β) γ) fun ω => E ω (.inl β) + z * E ω (.inr β) :=
      (map_natCast F z).symm ▸ h.family_slopeLine_natCast (hZ _) hE z
    simp only [x, line, ← scaled, onLowDigits_smul, filtration_smul, nnreal_smul_apply]
  have up_eq (β z) : (L β z).up = y β := by
    simp [L, y, ← scaled, splitting_single_up, ← Nat.cast_smul_eq_nsmul ℝ≥0]
  have splits_x (β) (z : ℕ) (β') (χ : WittVector p (AlgebraicClosure (ZMod p))) (fixed : β' = β → χ = z) :
      (L β z).Splits (x β' χ) := by
    have kept (s) : (L β z).orbitMap s (ℓ β' (F χ)) = ℓ β' (F χ) := by
      by_cases eq : β' = β <;> simp [moved, eq, fixed]
    exact (Splitting.splits_of_forall_orbitMap_eq kept).smul _
  have coneAdd_eq (β) (z : ℕ) : (ConeAdd.coneAdd (x β z) (y β)) = (ConeAdd.coneAdd (x β 0) (y β)) := by
    rw [← Nat.cast_zero]
    simp only [x_eq, y, S.filtration_add_mul_coneAdd δ (hE.blocks.apply β)]
  have periodic (β) {χ χ'} (dvd : (p : WittVector p (AlgebraicClosure (ZMod p))) ^ d β ∣ χ - χ') : x β χ = x β χ' := by
    have dvd' : (p : WittVector p (AlgebraicClosure (ZMod p))) ^ d β ∣ F χ - F χ' := by simpa using map_dvd F dvd
    simp only [x, ℓ, h.slopeLine_eq_of_dvd (hZ _) dvd']
  have orbitMap_eq (β) (z : ℕ) (t : (AlgebraicClosure (ZMod p))ˣ) (χ) :
      (L β z).orbitMap (t ^ p ^ (n - 1)) ((p ^ P.a : ℝ≥0)⁻¹ • x β χ) =
        (p ^ P.a : ℝ≥0)⁻¹ • x β (z + teichmuller p (t : (AlgebraicClosure (ZMod p))) * (χ - z)) := by
    have unscaled (χ) : (p ^ P.a : ℝ≥0)⁻¹ • x β χ = ℓ β (F χ) := by simp [x, NeZero.ne p]
    have ratio : (teichmuller p (t : (AlgebraicClosure (ZMod p))) ^ p ^ (n - 1)) ^ p ^ k =
        F (teichmuller p (t : (AlgebraicClosure (ZMod p)))) := by
      simp [F, iterateFrobenius_def, pow_add, pow_mul]
    rw [unscaled, unscaled]
    calc (L β z).orbitMap (t ^ p ^ (n - 1)) (ℓ β (F χ))
      _ = ℓ β (z + F (teichmuller p (t : (AlgebraicClosure (ZMod p)))) * (F χ - z)) := by simp [moved, ratio]
      _ = ℓ β (F (z + teichmuller p (t : (AlgebraicClosure (ZMod p))) * (χ - z))) := by
          rw [map_add F, map_mul F, map_sub F, map_natCast F]
  let X : DistributionModel W.M P :=
    { x, y, splitting := L, up_eq, splits_x, coneAdd_eq, periodic, orbitMap_eq
      splits_y β z β' := up_eq β' z ▸ splits_piFiltration .. }
  exact ⟨X, fun β z => (X.x_ofPadicInt z).trans (x_eq β _),
    fun _ => by rw [filtration_onLowDigits_self]⟩
end ModP.SpectralMeasure
end
end

-- New.WittVanishing.JetDuality.Main
section
open Function DigitHeight DigitWeight WittJet Discrete CatZeroCone LocalComparison MetricLattice
  MeasureTheory
open PadicInt (toZModPow cast_toZModPow)
open scoped NNReal
namespace ModP.SpectralMeasure
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0}
theorem HasStandardDigit.smul {S : SpectralMeasure W 𝔥} {γ : Profile}
    (h : S.HasStandardDigit γ 1) {q : ℝ≥0} (ne : q ≠ 0) : S.HasStandardDigit (q • γ) q := by
  have scaled : S.filtration 1 (.onAllDigits (q • γ)) = q • S.filtration 1 (.onAllDigits γ) :=
    S.filtration_smul (a := .onAllDigits γ)
  refine ⟨by simp [scaled, CatZeroCone.norm_smul, h.norm_eq], fun Z => ?_⟩
  have level : -(q / 2 ^ 27 : ℝ) / q = -(1 / 2 ^ 27) := by field
  rw [scaled, CenteredFamily.nnreal_smul_apply, RealFiltration.step_smul ne, level]
  exact h.le_relVal Z
noncomputable abbrev distributionFiltrations (D : SpectralMeasure W 𝔥) {ι : Type} {m n : ℕ}
    (E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ m))
    (c : WittIndex ι n ⊕ WittIndex ι n → ℝ) (ρ : ℕ) :
    WittVanishing.DistributionFiltrations p ι n (W.M.Sub Unit) where
  x β w := D.filtration m (low n (blockDepth β))
    fun ω => E ω (.inl β) + toZModPow m w * E ω (.inr β)
  y β := D.filtration m (low n n) (E · (.inr β))
  corner := c
  ρ := ρ
theorem distributionFiltrations_shear_cast (D : SpectralMeasure W 𝔥) {ι : Type} {m n : ℕ}
    (n_le : n ≤ m) {E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ m)}
    (hE : Uniform E) (c ρ) (z : ι → ℤ_[p]) : letI P := D.distributionFiltrations E c ρ
    D.distributionFiltrations (shear (toZModPow n <| z ·.1) ∘ (ZMod.cast ∘ E ·)) c ρ =
      { P with x β w := P.x β (z β.1 + w) } := by
  have reads {d Z} (le : d ≤ n) (hZ : Uniform Z) :
      D.filtration n (low n d) (ZMod.cast ∘ Z) = D.filtration m (low n d) Z := by
    have reduced : Uniform (ZMod.cast (R := ZMod (p ^ n)) ∘ Z) :=
      hZ.comp (isBalanced_reduction n_le)
    rw [coe_low le, D.filtration_onLowDigits_apply le _ reduced,
      D.filtration_onLowDigits_apply (le.trans n_le) _ hZ]
    simp only [comp_def, ZMod.cast_cast_of_dvd (pow_dvd_pow _ le)]
  congr! with β w β
  ·
    let Z (ω) := E ω (.inl β) + toZModPow m (z β.1 + w) * E ω (.inr β)
    have hZ : Uniform Z := (hE.comp_equiv (shear fun _ => _)).apply (.inl β)
    calc _ = D.filtration n (low n (blockDepth β)) (ZMod.cast ∘ Z) := by
          simp [Z, comp_def, ZMod.cast_add (pow_dvd_pow p n_le), ZMod.cast_mul (pow_dvd_pow p n_le),
            cast_toZModPow _ _ n_le, add_mul, add_assoc]
      _ = D.filtration m (low n (blockDepth β)) Z := reads (blockDepth_le β) hZ
  ·
    exact reads le_rfl (hE.apply (.inr β))
theorem exists_jetDuality (D : SpectralMeasure W 𝔥) {ι : Type} [Fintype ι]
    [DecidableEq ι] {m n : ℕ} (P : Margins p ι n) (σ_eq : P.σ = p ^ P.a * 𝔥) (n_le : n ≤ m)
    (standard : D.HasStandardDigit band 1)
    {E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ m)} (hE : Uniform E) :
    ∃ c : _ ⊕ _ → Fin (P.ρ ^ 2), ∀ z, Nonempty (WittVanishing.JetDuality P.Δ
      (D.distributionFiltrations E (gridValue P.ρ <| c ·) P.ρ) z) := by
  have digit := standard.smul P.σ_ne_zero
  obtain ⟨c, cell⟩ := exists_le_cellProbability digit
  refine ⟨c, fun z => ?_⟩
  let G := shear (toZModPow n <| z ·.1) ∘ (ZMod.cast ∘ E ·)
  have uniform : Uniform G := (hE.comp (.piMap fun _ => isBalanced_reduction n_le)).comp_equiv _
  let Q := D.distributionFiltrations G (gridValue P.ρ <| c ·) P.ρ
  suffices origin : Nonempty (WittVanishing.JetDuality P.Δ Q 0) by
    unfold Q at origin
    rw [D.distributionFiltrations_shear_cast n_le hE] at origin
    exact origin.map .ofOrigin
  have full (μ) : (𝔥 • band) μ = 0 ∨ ((𝔥 • band) μ : ℝ) = 𝔥 * μ := by
    by_cases mem : μ ∈ Set.Ioc 2⁻¹ (3 / 2) <;>
      simp [← NNReal.coe_eq_zero, band_apply, mem, -Set.mem_Ioc]
  have scaled : (p ^ P.a : ℝ≥0) • 𝔥 • band = P.σ • band := by rw [σ_eq, mul_smul]
  obtain ⟨H, x_eq, y_eq⟩ := D.exists_distributionModel P uniform full scaled
  let a (α) := gridValue P.ρ (c α) * P.Δ
  let rel := relVal ((H.atCorner a).distributionsAt .univ 0 0) (H.atCorner (a · - P.Δ / 8)).highSpan
  have large : P.relLowerBound ≤ rel := by
    have le_a (α) : -(P.ρ * P.N) ≤ a α := neg_le_of_abs_le (P.abs_gridValue_mul_le (c α).is_le')
    have bound := calc 2 * P.relLowerBound
      _ ≤ D.cellProbability (P.σ • band) P G a := cell _ uniform
      _ ≤ rel + P.relLowerBound :=
        cellProbability_le_relVal_highSpan digit (fun β => by simpa using x_eq β 0)
          (fun β => by simpa using! x_eq β (lastPoint _ β)) y_eq le_a
    linarith
  have x_scaled (β w) : H.x β (.ofPadicInt _ _ w) = P.σ • Q.x β w := by
    simp [x_eq, Q, coe_low (blockDepth_le β), DigitProfile.onLowDigits_smul, filtration_smul]
  have y_scaled (β) : H.y β = P.σ • Q.y β := by
    simp [y_eq, Q, coe_low, DigitProfile.onLowDigits_smul, filtration_smul]
  exact ⟨H.jetDuality rfl x_scaled y_scaled large⟩
end ModP.SpectralMeasure
end
