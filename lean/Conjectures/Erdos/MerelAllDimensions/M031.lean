import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M029
import Conjectures.Erdos.MerelAllDimensions.M030

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.PowerSeries.Etale
section
open Finset KaehlerDifferential
namespace MvPowerSeries
variable {A E K ι σ : Type*} [CommRing A] [CommRing E] [Algebra A E] [CommRing K]
noncomputable def withCoeffsIn (V : Subring K) (σ : Type*) : Subring (MvPowerSeries σ K) :=
  (map (σ := σ) V.subtype).range
theorem mem_withCoeffsIn {V : Subring K} {F : MvPowerSeries σ K} :
    F ∈ withCoeffsIn V σ ↔ ∀ α, coeff α F ∈ V :=
  ⟨fun ⟨G, eq⟩ α ↦ eq ▸ (coeff α G).2, fun mem ↦ ⟨fun α ↦ ⟨_, mem α⟩, rfl⟩⟩
theorem mem_withCoeffsIn_of_span_eq_top {t : ι → E}
    (span : Submodule.span E (.range fun i ↦ D A E (t i)) = ⊤) {V : Subring K}
    {Φ : E →+* MvPowerSeries σ K} (origin : ∀ b, constantCoeff (Φ b) ∈ V)
    (base : ∀ r, Φ (algebraMap A E r) ∈ withCoeffsIn V σ)
    (coords : ∀ i, Φ (t i) ∈ withCoeffsIn V σ) (b : E) : Φ b ∈ withCoeffsIn V σ := by
  classical
  simp only [mem_withCoeffsIn] at base coords ⊢
  intro α
  induction α using WellFoundedLT.induction generalizing b with | ind α ih
  obtain rfl | ne := eq_or_ne α 0
  · exact origin b
  refine apply_mem_of_leibniz span (constantCoeff.comp Φ) (fun b _ ↦ mul_mem (origin b))
    (δ := (coeff α <| Φ ·)) (by simp) (fun b b' ↦ ?_) (base · α) (coords · α) b
  have inner : ∑ p ∈ HasAntidiagonal.antidiagonal α \ {(0, α), (α, 0)},
      coeff p.1 (Φ b) * coeff p.2 (Φ b') ∈ V := by
    refine sum_mem fun ⟨β, γ⟩ mem ↦ ?_
    obtain ⟨rfl, β_ne, γ_ne⟩ : β + γ = α ∧ (β, γ) ≠ (0, α) ∧ (β, γ) ≠ (α, 0) := by simpa using mem
    have β_lt : β < β + γ := by simpa [pos_iff_ne_zero] using γ_ne
    have γ_lt : γ < β + γ := by simpa [pos_iff_ne_zero] using β_ne
    exact mul_mem (ih β β_lt b) (ih γ γ_lt b')
  rw [sum_sdiff_eq_sub (by simp [insert_subset_iff]), sum_pair (by simp [ne])] at inner
  simpa [coeff_mul, mul_comm] using inner
end MvPowerSeries
end

-- Lib.LaurentSeries.Eisenstein
section
open Finset Modular MulSemiringAction
open scoped LaurentSeries PowerSeries
namespace LaurentSeries
variable {F G A : Type} [Field F] [Group G] [Finite G] [CommRing A] [MulSemiringAction G A]
  {W : ValuationSubring F} {χ : A →+* F⸨X⸩}
  (invariants : ∀ a, (∀ g : G, g • a = a) → χ a ∈ coeffSubring W.toSubring)
include invariants
open Polynomial in
theorem coeff_zero_mem_of_zero_le_orderTop {a : A} (regular : ∀ g : G, 0 ≤ (χ (g • a)).orderTop)
    (g : G) : (χ (g • a)).coeff 0 ∈ W := by
  have := Fintype.ofFinite G
  choose p hp using fun g ↦ exists_eq_coe (regular g)
  let Q := ∏ g, (X - C (p g))
  have same : (charpoly G a).map χ = Q.map (HahnSeries.ofPowerSeries ℤ F) := by
    simp [Q, hp, MulSemiringAction.charpoly, Polynomial.map_prod]
  have coeffs (i) : PowerSeries.constantCoeff (Q.coeff i) ∈ W := by
    have mem := invariants _ (smul_coeff_charpoly a i) 0
    rw [← coeff_map, same] at mem
    simpa [PowerSeries.coeff_coe] using mem
  refine W.mem_of_root_of_valuation_leadingCoeff_eq_one coeffs (by simp [Q, leadingCoeff_prod]) ?_
  rw [eval₂_finsetProd]
  exact prod_eq_zero (mem_univ g) (by simp [hp, PowerSeries.coeff_coe])
variable (free : ∀ (P : Ideal A) [P.IsPrime], ∀ g ∈ P.inertia G, ∀ a : A, g • a = a)
include free
section Surjective
variable (surjective : ∀ r ∈ coeffSubring W.toSubring, ∃ c, ∀ g : G, χ (g • c) = r)
include surjective
open MvPowerSeries in
theorem exists_apply_smul_eq_hasseDeriv (a : A) (n : ℕ) :
    ∃ b, ∀ g : G, χ (g • b) = hasseDeriv F n (χ (g • a)) := by
  let j : A →+* G → F⸨X⸩ := .pi fun g ↦ χ.comp (toRingHom G A g)
  let T : A →+* PowerSeries (G → F⸨X⸩) :=
    { toFun a := .mk fun k g ↦ hasseDeriv F k (χ (g • a))
      map_one' := by ext (_ | k) g : 2 <;> simp [← HahnSeries.single_zero_one]
      map_mul' := by simp [PowerSeries.ext_iff, funext_iff, PowerSeries.coeff_mul, hasseDeriv_mul]
      map_zero' := by simp [PowerSeries.ext_iff, funext_iff]
      map_add' := by simp [PowerSeries.ext_iff, funext_iff] }
  let R := FixedPoints.subalgebra ℤ A G
  have : Algebra.Etale R A := etale_of_free free
  have base (c : R) : T c ∈ withCoeffsIn j.range Unit := by
    refine mem_withCoeffsIn.2 fun α ↦ ?_
    obtain ⟨b, hb⟩ := surjective (hasseDeriv F (α ()) (χ c)) fun _ ↦
      zsmul_mem (invariants c c.2 _) _
    have same (g : G) : χ c = χ (g • c) := congrArg χ (c.2 g).symm
    exact ⟨b, funext fun g ↦ (hb g).trans (congrArg _ (same g))⟩
  have origin (a) : PowerSeries.constantCoeff (T a) ∈ j.range :=
    ⟨a, funext fun g ↦ by simp [T, j]⟩
  have lifts : T a ∈ withCoeffsIn j.range Unit :=
    mem_withCoeffsIn_of_span_eq_top (A := R) KaehlerDifferential.span_empty_eq_top
      origin base (coords := (·.elim)) a
  simpa [T, funext_iff] using! mem_withCoeffsIn.1 lifts (.single () n)
theorem mem_coeffSubring_of_free_of_surjective (a : A) : χ a ∈ coeffSubring W.toSubring := by
  intro l
  obtain ⟨m, pole⟩ := exists_neg_le_orderTop_of_finite fun g : G ↦ χ (g • a)
  obtain ⟨n, le⟩ : ∃ n : ℕ, l + m ≤ n := exists_nat_ge _
  obtain ⟨c, hc⟩ := surjective _ (single_mem_coeffSubring (n - l) W.one_mem)
  obtain ⟨b, hb⟩ := exists_apply_smul_eq_hasseDeriv invariants free surjective (c * a) n
  replace hb (g : G) : χ (g • b) = hasseDeriv F n (.single (n - l) 1 * χ (g • a)) := by
    rw [hb, smul_mul', map_mul, hc]
  have regular (g : G) : 0 ≤ (χ (g • b)).orderTop :=
    hb g ▸ zero_le_orderTop_hasseDeriv (le_orderTop_mul HahnSeries.orderTop_single_le (pole g)) n
  have mem := coeff_zero_mem_of_zero_le_orderTop invariants regular 1
  rw [hb] at mem
  simpa [HahnSeries.coeff_single_mul, Ring.choose_natCast] using mem
end Surjective
theorem mem_coeffSubring_of_free (a : A) : χ a ∈ coeffSubring W.toSubring := by
  let R := coeffSubring W.toSubring
  have act (g : G) (p : MvPolynomial R A) : g • p = p.map (toRingHom G A g) := by
    ext
    simp [MvPolynomial.coeff_map]
  let : MulSemiringAction G (MvPolynomial R A) :=
    { smul_one := by simp [act]
      smul_mul := by simp [act] }
  let ψ : MvPolynomial R A →+* F⸨X⸩ := MvPolynomial.eval₂Hom χ (↑)
  have invariants' (p) (hp : ∀ g : G, g • p = p) : ψ p ∈ R :=
    MvPolynomial.eval₂_mem (fun d _ ↦ invariants _ fun g ↦ (have eqStep1 := hp g; congr(($eqStep1).coeff d))) Subtype.prop
  have free' (P : Ideal (MvPolynomial R A)) [P.IsPrime] (g : G) (close : g ∈ P.inertia G)
      (p : MvPolynomial R A) : g • p = p := MvPolynomial.ext _ _ fun _ ↦
    free (P.comap MvPolynomial.C) g (fun a ↦ by simpa [act] using close (.C a)) _
  simpa [ψ] using mem_coeffSubring_of_free_of_surjective invariants' free'
    (fun r hr ↦ ⟨.X ⟨r, hr⟩, by simp [ψ, act]⟩) (.C a)
end LaurentSeries
end

-- Lib.Curve.Differential.Basic
section
open FunctionField IntermediateField Module WithZero
noncomputable section
section
namespace Curve
end Curve
open Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem Curve.diff_ne_zero_of_apply_ne_zero (D : Derivation k K K) {f : K} (hf : D f ≠ 0) :
    diff k f ≠ 0 := fun zero ↦ hf (by simpa using congrArg D.liftKaehlerDifferential zero)
theorem Curve.IsSeparating.diff_ne_zero {t : K} (ht : IsSeparating k t) : diff k t ≠ 0 := by
  have : Algebra.IsSeparable (adjoin k (.range fun _ : Unit ↦ t)) K :=
    Set.range_const (ι := Unit) ▸ ht.separable
  obtain ⟨D, hD⟩ := ht.isTranscendenceBasis.1.exists_derivation_apply_eq_of_isSeparable 1
  exact diff_ne_zero_of_apply_ne_zero D (by simp [hD ()])
theorem Transcendental.diff_ne_zero [IsFunctionField k K] {t : K} [IsTame k t]
    (ht : Transcendental k t) : diff k t ≠ 0 :=
  (isSeparating_of_tame ht).diff_ne_zero
theorem Curve.diff_sub_algebraMap {R : Type*} [CommSemiring R] [Algebra R k] [Algebra R K]
    [IsScalarTower R k K] (f : K) (a : R) : diff k (f - algebraMap R K a) = diff k f := by
  simp [diff, IsScalarTower.algebraMap_apply R k K]
theorem Curve.ne_zero_of_diff_ne_zero {f : K} (hf : diff k f ≠ 0) : f ≠ 0 :=
  ne_zero_of_map (f := KaehlerDifferential.D k K) hf
theorem Curve.transcendental_of_diff_ne_zero [PerfectField k] {f : K} (hf : diff k f ≠ 0) :
    Transcendental k f := fun algebraic ↦
  have separable : IsSeparable k f :=
    PerfectField.separable_of_irreducible (minpoly.irreducible algebraic.isIntegral)
  hf <| (KaehlerDifferential.D k K).apply_eq_zero_of_isSeparable (s := ∅)
    (by simp) (separable.tower_top _)
section Ratio
variable {ω η θ : Ω[K⁄k]} {t : K}
theorem Curve.formRatio_smul_self (hη : η ≠ 0) (c : K) : formRatio (c • η) η = c :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_toSpanSingleton K hη) c
theorem Curve.formRatio_self (hη : η ≠ 0) : formRatio η η = 1 := by
  simpa using formRatio_smul_self hη 1
theorem Curve.formRatio_smul_left (c : K) (ω η : Ω[K⁄k]) :
    formRatio (c • ω) η = c * formRatio ω η := map_smul ..
theorem Curve.dualVectorField_apply (η : Ω[K⁄k]) (f : K) :
    dualVectorField η f = formRatio (diff k f) η := rfl
theorem Curve.derivation_apply (t f : K) : derivation k t f = formRatio (diff k f) (diff k t) := rfl
theorem Curve.derivation_self (ht : diff k t ≠ 0) : derivation k t t = 1 := formRatio_self ht
variable [IsFunctionField k K]
variable (k K) in
theorem Curve.finrank_kaehlerDifferential : finrank K Ω[K⁄k] = 1 := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  have spans : Submodule.span K (.range fun _ : Unit ↦ diff k t) = ⊤ :=
    KaehlerDifferential.span_range_D_eq_top_of_separates_tangents (F := K) fun δ kills ↦
      Derivation.ext fun f ↦
        δ.apply_eq_zero_of_isSeparable (by simpa using kills) (ht.separable.1 f)
  rw [← finrank_top, ← spans, Set.range_const, finrank_span_singleton ht.diff_ne_zero]
theorem Curve.exists_smul_eq_of_ne_zero (hη : η ≠ 0) (ω : Ω[K⁄k]) : ∃ c : K, c • η = ω :=
  exists_smul_eq_of_finrank_eq_one (finrank_kaehlerDifferential k K) hη ω
theorem Curve.formRatio_smul_cancel (hη : η ≠ 0) (ω : Ω[K⁄k]) : formRatio ω η • η = ω := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
  rw [formRatio_smul_self hη]
theorem Curve.exists_smul_diff_eq (ω : Ω[K⁄k]) : ∃ f g : K, f • diff k g = ω :=
  have ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  ⟨_, t, formRatio_smul_cancel ht.diff_ne_zero ω⟩
theorem Curve.formRatio_eq_zero_iff (hη : η ≠ 0) : formRatio ω η = 0 ↔ ω = 0 := by
  rw [← smul_eq_zero_iff_left hη, formRatio_smul_cancel hη]
theorem Curve.formRatio_ne_zero (hω : ω ≠ 0) (hη : η ≠ 0) : formRatio ω η ≠ 0 :=
  (formRatio_eq_zero_iff hη).not.2 hω
theorem Curve.formRatio_mul_formRatio (hη : η ≠ 0) (ω θ : Ω[K⁄k]) :
    formRatio ω η * formRatio η θ = formRatio ω θ := by
  rw [← formRatio_smul_left, formRatio_smul_cancel hη]
theorem Curve.mul_formRatio_pow_mem_of_mem {S : Type*} [SetLike S K] [SubmonoidClass S K] {A : S}
    {y : K} {n : ℕ} (hη : η ≠ 0) (hy : y * formRatio ω η ^ n ∈ A)
    (ratio : formRatio η θ ∈ A) : y * formRatio ω θ ^ n ∈ A := by
  rw [← formRatio_mul_formRatio hη ω θ, mul_pow, ← mul_assoc]
  exact mul_mem hy (pow_mem ratio n)
theorem Curve.inv_formRatio (hω : ω ≠ 0) (hη : η ≠ 0) : (formRatio ω η)⁻¹ = formRatio η ω :=
  inv_eq_of_mul_eq_one_right (by rw [formRatio_mul_formRatio hη, formRatio_self hω])
theorem Curve.formRatio_div_formRatio (hθ : θ ≠ 0) (hη : η ≠ 0) (ω : Ω[K⁄k]) :
    formRatio ω η / formRatio θ η = formRatio ω θ := by
  rw [div_eq_mul_inv, inv_formRatio hθ hη, formRatio_mul_formRatio hη]
theorem Curve.derivation_smul_diff (ht : diff k t ≠ 0) (f : K) : derivation k t f • diff k t = diff k f :=
  formRatio_smul_cancel ht _
theorem Curve.apply_eq_derivation_mul_apply (ht : diff k t ≠ 0) (D : Derivation k K K) (f : K) :
    D f = derivation k t f * D t := by
  simpa using congrArg D.liftKaehlerDifferential (derivation_smul_diff ht f).symm
theorem Curve.derivation_eq_zero_iff {f : K} (ht : diff k t ≠ 0) :
    derivation k t f = 0 ↔ diff k f = 0 :=
  formRatio_eq_zero_iff ht
theorem Curve.derivation_ne_zero {f : K} (ht : diff k t ≠ 0) (hf : diff k f ≠ 0) :
    derivation k t f ≠ 0 :=
  formRatio_ne_zero hf ht
end Ratio
theorem Curve.IsSeparating.of_span_eq_top [Algebra.EssFiniteType k K] {t : K} (ht : Transcendental k t)
    (span : Submodule.span K {diff k t} = ⊤) : IsSeparating k t :=
  have : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k _ K
  have : Algebra.FormallyUnramified k⟮t⟯ K :=
    KaehlerDifferential.formallyUnramified_of_span_eq_top (u := fun _ : Unit ↦ t)
      (Set.range_const (ι := Unit) ▸ span) k⟮t⟯ fun _ ↦ ⟨AdjoinSimple.gen k t, rfl⟩
  ⟨ht, Algebra.FormallyUnramified.finite_of_free .., Algebra.FormallyUnramified.isSeparable ..⟩
variable [IsFunctionField k K] [PerfectField k]
theorem Curve.isSeparating_iff_diff_ne_zero {t : K} : IsSeparating k t ↔ diff k t ≠ 0 :=
  ⟨IsSeparating.diff_ne_zero, fun hdt ↦ .of_span_eq_top (transcendental_of_diff_ne_zero hdt) <|
    (Submodule.span_singleton_eq_top_iff ..).2 (exists_smul_eq_of_ne_zero hdt)⟩
namespace Curve.Place
variable (P : Place k K) {f t u : K} {ω η : Ω[K⁄k]}
  {R : Type*} [CommRing R] [Algebra R K]
theorem valuation_apply_le_one (D : Derivation R K K)
    (constants : ∀ c, D (algebraMap k K c) ∈ P.ring) (hu : P.ord u = 1) (regular : P.1 (D u) ≤ 1)
    (hf : P.1 f ≤ 1) : P.1 (D f) ≤ 1 :=
  have generates := P.span_D_eq_top (u := ⟨u, P.mem_ring_of_ord_eq_one hu⟩) hu
  D.map_mem_of_span_eq_top generates P.ring.subtype (fun b _ ↦ mul_mem b.2) constants
    (fun _ ↦ regular) ⟨f, hf⟩
theorem diff_ne_zero_of_ord_eq_one (hu : P.ord u = 1) : diff k u ≠ 0 := fun zero ↦ by
  obtain ⟨t, regular, ht⟩ := IsFunctionField.exists_isSeparating_mem k P.ring
  lift u to P.ring using P.mem_ring_of_ord_eq_one hu
  have kills : (KaehlerDifferential.D k K).compAlgebraMap P.ring = 0 :=
    Derivation.eq_zero_of_span_eq_top (P.span_D_eq_top hu) fun _ ↦ zero
  exact ht.diff_ne_zero congr($kills ⟨t, regular⟩)
theorem diff_uniformizer_ne_zero : diff k P.uniformizer ≠ 0 :=
  P.diff_ne_zero_of_ord_eq_one P.ord_uniformizer
theorem valuation_derivation_le_one (hu : P.ord u = 1) (hf : P.1 f ≤ 1) :
    P.1 (derivation k u f) ≤ 1 :=
  P.valuation_apply_le_one _ (by simp) hu
    (by simp [derivation_self (P.diff_ne_zero_of_ord_eq_one hu)]) hf
omit [IsFunctionField k K] [PerfectField k] in
@[simp] theorem ordForm_zero : P.ordForm (0 : Ω[K⁄k]) = 0 := by
  simp [ordForm, formRatio]
theorem ordForm_smul (hf : f ≠ 0) (hω : ω ≠ 0) : P.ordForm (f • ω) = P.ord f + P.ordForm ω := by
  rw [ordForm, ordForm, formRatio_smul_left]
  exact P.1.ord_mul hf (formRatio_ne_zero hω P.diff_uniformizer_ne_zero)
omit [IsFunctionField k K] [PerfectField k] in
theorem ordForm_const_smul {c : k} (hc : c ≠ 0) (ω : Ω[K⁄k]) : P.ordForm (c • ω) = P.ordForm ω := by
  rw [ordForm, ← algebraMap_smul K, formRatio_smul_left, ← Algebra.smul_def, P.ord_smul hc, ordForm]
theorem ordForm_diff_inv (hf : diff k f ≠ 0) :
    P.ordForm (diff k f⁻¹) = P.ordForm (diff k f) - 2 * P.ord f := by
  have formula : diff k f⁻¹ = ((-1 : k) • f⁻¹ ^ 2) • diff k f := by simp [Derivation.leibniz_inv]
  rw [formula, P.ordForm_smul (by simp [ne_zero_of_diff_ne_zero hf]) hf, P.ord_smul (by simp)]
  simp [neg_add_eq_sub]
theorem ord_formRatio (hω : ω ≠ 0) (hη : η ≠ 0) :
    P.ord (formRatio ω η) = P.ordForm ω - P.ordForm η := by
  rw [eq_sub_iff_add_eq, ← P.ordForm_smul (formRatio_ne_zero hω hη) hη, formRatio_smul_cancel hη]
theorem valuation_formRatio (hω : ω ≠ 0) (hη : η ≠ 0) :
    P.1 (formRatio ω η) = exp (P.ordForm η - P.ordForm ω) := by
  rw [P.valuation_eq_exp_neg_ord (formRatio_ne_zero hω hη), P.ord_formRatio hω hη, neg_sub]
theorem valuation_formRatio_le (hη : η ≠ 0) (ω : Ω[K⁄k]) :
    P.1 (formRatio ω η) ≤ exp (P.ordForm η - P.ordForm ω) := by
  obtain rfl | hω := eq_or_ne ω 0
  · simp [(formRatio_eq_zero_iff hη).2]
  · exact (P.valuation_formRatio hω hη).le
theorem ord_derivation (ht : diff k t ≠ 0) (hf : diff k f ≠ 0) :
    P.ord (derivation k t f) = P.ordForm (diff k f) - P.ordForm (diff k t) :=
  P.ord_formRatio hf ht
omit [IsFunctionField k K] [PerfectField k] in
theorem ordForm_diff_eq_ord_derivation_uniformizer (f : K) :
    P.ordForm (diff k f) = P.ord (derivation k P.uniformizer f) := rfl
theorem ordForm_diff_nonneg (hf : P.1 f ≤ 1) : 0 ≤ P.ordForm (diff k f) := by
  rw [ordForm_diff_eq_ord_derivation_uniformizer, ← valuation_le_one_iff]
  exact P.valuation_derivation_le_one P.ord_uniformizer hf
theorem mapsTo_ring_iff (ht : diff k t ≠ 0) (D : Derivation k K K) :
    Set.MapsTo D P.ring P.ring ↔ P.1 (D t) ≤ exp (-P.ordForm (diff k t)) := by
  have hu := P.diff_uniformizer_ne_zero
  rw [apply_eq_derivation_mul_apply hu D t, map_mul, ordForm_diff_eq_ord_derivation_uniformizer,
    P.valuation_eq_exp_neg_ord (derivation_ne_zero hu ht), mul_le_iff_le_one_right exp_pos]
  exact ⟨fun maps ↦ maps P.uniformizer_mem_ring,
    fun regular _ ↦ P.valuation_apply_le_one D (by simp) P.ord_uniformizer regular⟩
theorem ordForm_diff_eq_zero_of_mapsTo (regular : P.1 t ≤ 1)
    (preserves : Set.MapsTo (derivation k t) P.ring P.ring) : P.ordForm (diff k t) = 0 := by
  obtain zero | ht := eq_or_ne (diff k t) 0
  · simp [zero]
  rw [P.mapsTo_ring_iff ht, derivation_self ht, map_one, ← exp_zero, exp_le_exp,
    neg_nonneg] at preserves
  exact preserves.antisymm (P.ordForm_diff_nonneg regular)
theorem ordForm_diff_of_ord_eq_one (hu : P.ord u = 1) : P.ordForm (diff k u) = 0 :=
  P.ordForm_diff_eq_zero_of_mapsTo (P.mem_ring_of_ord_eq_one hu)
    fun _ ↦ P.valuation_derivation_le_one hu
theorem neg_le_ordForm_smul_iff (hω : ω ≠ 0) {n : ℤ} (hn : 0 ≤ n) :
    -n ≤ P.ordForm (f • ω) ↔ P.1 f ≤ exp (P.ordForm ω + n) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simpa
  · rw [P.ordForm_smul hf hω, P.valuation_le_exp_iff hf]
    omega
theorem ordForm_smul_nonneg_iff (hω : ω ≠ 0) :
    0 ≤ P.ordForm (f • ω) ↔ P.1 f ≤ exp (P.ordForm ω) := by
  simpa using P.neg_le_ordForm_smul_iff hω le_rfl
theorem le_ordForm_smul {m : ℤ} (hf : P.1 f ≤ 1) (hm : m ≤ 0) (hω : m ≤ P.ordForm ω) :
    m ≤ P.ordForm (f • ω) := by
  obtain zero | ne := eq_or_ne (f • ω) 0
  · simpa [zero]
  · grw [P.ordForm_smul (left_ne_zero_of_smul ne) (right_ne_zero_of_smul ne), ← hω,
      ← P.valuation_le_one_iff.1 hf, zero_add]
theorem mem_formsOn_ring_iff : ω ∈ formsOn k (P.ring : Set K) ↔ 0 ≤ P.ordForm ω := by
  refine ⟨fun hω ↦ ?_, fun regular ↦ ?_⟩
  ·
    let ratio := (LinearMap.toSpanSingleton K _ (diff k P.uniformizer)).leftInverse
    let O := ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring
    have le : formsOn k P.ring ≤ O.toSubmodule.comap (ratio.restrictScalars k) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, f, hf, rfl⟩
      show ratio (c • diff k f) ∈ P.ring
      exact ratio.map_smul c _ ▸ mul_mem hc (P.valuation_derivation_le_one P.ord_uniformizer hf)
    exact P.valuation_le_one_iff.1 (le hω)
  ·
    exact Submodule.subset_span ⟨_, P.valuation_le_one_iff.2 regular, P.uniformizer,
      P.uniformizer_mem_ring, (formRatio_smul_cancel P.diff_uniformizer_ne_zero ω).symm⟩
theorem valuation_derivation_le_exp_ordForm {z : K} (hz : diff k z ≠ 0) (hf : P.1 f ≤ 1) :
    P.1 (derivation k z f) ≤ exp (P.ordForm (diff k z)) := by
  rw [← P.ordForm_smul_nonneg_iff hz, derivation_smul_diff hz]
  exact P.ordForm_diff_nonneg hf
theorem valuation_le_iff_mul_zpow_mem (hω : ω ≠ 0) {φ : K} {n : ℤ} :
    P.1 φ ≤ exp (n * P.ordForm ω) ↔ φ * formRatio ω (diff k P.uniformizer) ^ n ∈ P.ring := by
  have ne := zpow_ne_zero n (formRatio_ne_zero hω P.diff_uniformizer_ne_zero)
  simpa [ordForm, mem_ring_iff] using! (P.valuation_mul_le_exp_iff ne (n := 0)).symm
omit [IsFunctionField k K] [PerfectField k] in
theorem valuation_logDeriv_sub_le_one {D : Derivation R K K} (regular : Set.MapsTo D P.ring P.ring)
    {g : K} (hf : f ≠ 0) (eq : P.1 f = P.1 g) : P.1 (D f / f - D g / g) ≤ 1 := by
  have hg : g ≠ 0 := fun zero ↦ hf (by simpa [zero] using eq)
  have unit : P.1 (f / g) = 1 := by simp [eq, hg]
  rw [← D.logDeriv_div hf hg, map_div₀, unit, div_one]
  exact regular unit.le
omit [IsFunctionField k K] [PerfectField k] in
theorem valuation_apply_div_sub_le_one {D : Derivation R K K} (regular : Set.MapsTo D P.ring P.ring)
    (hu : P.ord u = 1) (f : K) : P.1 (D f / f - P.ord f * (D u / u)) ≤ 1 := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  have same : P.1 f = P.1 (u ^ P.ord f) := by
    simp [P.valuation_eq_exp_neg_one_of_ord_eq_one hu, P.valuation_eq_exp_neg_ord ne, ← exp_zsmul]
  rw [← D.logDeriv_zpow]
  exact P.valuation_logDeriv_sub_le_one regular ne same
omit [IsFunctionField k K] [PerfectField k] in
theorem mul_logDeriv_mem_fibre {D : Derivation R K K} (regular : Set.MapsTo D P.ring P.ring)
    {a : K} (zero : P.1 a < 1) {c : k} (value : P ∈ fibre k (D a) c) (f : K) :
    P ∈ fibre k (a * D f / f) (P.ord f * c) := by
  let u := P.uniformizer
  have quotient : P.1 (D (a / u)) ≤ 1 := regular <| by
    simpa [P.mem_ring_iff, u, div_le_one₀] using P.valuation_le_exp_neg_one zero
  have leibniz : a * (D u / u) - algebraMap k K c = D a - algebraMap k K c - u * D (a / u) := by
    simp only [D.leibniz_div, smul_eq_mul, u]
    field [P.uniformizer_ne_zero]
  have simple : P ∈ fibre k (a * (D u / u)) c := by
    rw [mem_fibre, leibniz]
    refine P.1.map_sub_lt value ?_
    grw [map_mul, quotient]
    simp [u]
  have error : P.1 (a * (D f / f - P.ord f * (D u / u))) < 1 := by
    grw [map_mul, P.valuation_apply_div_sub_le_one regular P.ord_uniformizer, mul_one, zero]
  simpa [mem_fibre, Algebra.smul_def, mul_sub, mul_left_comm a, mul_div_assoc] using
    P.1.map_add_lt error (smul_mem_fibre simple (P.ord f))
theorem mul_derivation_div_mem_fibre (hu : P.ord u = 1) (f : K) :
    P ∈ fibre k (u * derivation k u f / f) (P.ord f) := by
  have one : P ∈ fibre k (derivation k u u) 1 := by
    simp [derivation_self (P.diff_ne_zero_of_ord_eq_one hu), mem_fibre]
  simpa using P.mul_logDeriv_mem_fibre (fun _ ↦ P.valuation_derivation_le_one hu)
    (P.valuation_lt_one_of_ord_pos hu.ge) one f
theorem valuation_derivation_le_exp_add_one (hu : P.ord u = 1) {n : ℤ} (hf : P.1 f ≤ exp n) :
    P.1 (derivation k u f) ≤ exp (n + 1) := by
  have log : P.1 (derivation k u f / f) ≤ exp 1 := by
    simpa [mul_div_assoc, P.valuation_eq_exp_neg_one_of_ord_eq_one hu, exp_neg, inv_mul_le_iff₀,
      -inv_exp, -map_div₀] using fibre.valuation_le_one (P.mul_derivation_div_mem_fibre hu f)
  grw [← (derivation k u).mul_apply_div f, map_mul, hf, log, exp_add]
theorem ord_sub_one_le_ordForm_diff (hf : diff k f ≠ 0) : P.ord f - 1 ≤ P.ordForm (diff k f) := by
  have le := P.valuation_derivation_le_exp_add_one P.ord_uniformizer
    (P.valuation_eq_exp_neg_ord (ne_zero_of_diff_ne_zero hf)).le
  rwa [P.valuation_le_exp_iff (derivation_ne_zero P.diff_uniformizer_ne_zero hf), neg_add',
    neg_neg] at le
theorem ord_eq_one_of_ordForm_diff_eq_zero (ne : diff k f ≠ 0) (zero : P.1 f < 1)
    (order : P.ordForm (diff k f) = 0) : P.ord f = 1 := by
  have pos := (P.valuation_lt_one_iff (ne_zero_of_diff_ne_zero ne)).1 zero
  have le := P.ord_sub_one_le_ordForm_diff ne
  omega
variable (hf : (P.ord f : k) ≠ 0)
include hf
theorem valuation_derivation_eq_exp : P.1 (derivation k P.uniformizer f) = exp (1 - P.ord f) := by
  have ne : f ≠ 0 := fun zero ↦ by simp [zero] at hf
  have unit : P.1 (P.uniformizer * derivation k P.uniformizer f / f) = 1 :=
    fibre.valuation_eq_one (P.mul_derivation_div_mem_fibre P.ord_uniformizer f) hf
  simpa [P.valuation_eq_exp_neg_ord ne, exp_neg, inv_mul_eq_iff_eq_mul₀, eq_div_iff, mul_assoc,
    -inv_exp] using unit
theorem diff_ne_zero_of_ord_ne_zero : diff k f ≠ 0 :=
  diff_ne_zero_of_apply_ne_zero _ (P.ne_zero_of_valuation_eq (P.valuation_derivation_eq_exp hf))
theorem ordForm_diff_eq_ord_sub_one : P.ordForm (diff k f) = P.ord f - 1 :=
  (P.ord_eq_neg_of_valuation_eq_exp (P.valuation_derivation_eq_exp hf)).trans (neg_sub ..)
end Curve.Place
omit [PerfectField k] in
theorem Curve.eventually_mapsTo_ring (D : Derivation k K K) :
    ∀ᶠ P : Place k K in Filter.cofinite, Set.MapsTo D P.ring P.ring := by
  obtain ⟨t, -, finite, separable⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  let A := integralOver k {t}
  obtain ⟨s, generates⟩ : A.FG := (Subalgebra.fg_iff_finiteType _).2 inferInstance
  filter_upwards [eventually_valuation_le_one k t,
    s.eventually_all.2 fun b _ ↦ eventually_valuation_le_one k (D b)] with P regular on_s
  have subset : (A : Set K) ⊆ P.ring := P.integralOver_subset regular
  have eq : (localAt A P.ring : Set K) = P.ring := coe_localAt_eq le_rfl subset
  have on_A (b) (hb : b ∈ A) : D b ∈ P.ring :=
    D.apply_mem_of_smul_mem (generates.ge hb)
      (fun _ hc _ ↦ mul_mem (subset (generates.le hc))) on_s
  exact fun _ ↦ derivation_mem_of_localAt_eq eq on_A
theorem Curve.eventually_ordForm_diff_eq_zero (t : K) :
    ∀ᶠ P : Place k K in Filter.cofinite, P.ordForm (diff k t) = 0 := by
  filter_upwards [eventually_valuation_le_one k t, eventually_mapsTo_ring (derivation k t)]
    with P using P.ordForm_diff_eq_zero_of_mapsTo
theorem Curve.finite_support_ordForm (ω : Ω[K⁄k]) :
    (Function.support fun P : Place k K ↦ P.ordForm ω).Finite := by
  obtain rfl | hω := eq_or_ne ω 0
  · simp
  obtain ⟨f, g, rfl⟩ := exists_smul_diff_eq ω
  simp only [Place.ordForm_smul _ (left_ne_zero_of_smul hω) (right_ne_zero_of_smul hω)]
  exact ((finite_support_ord k f).union (eventually_ordForm_diff_eq_zero g)).subset
    (Function.support_add _ _)
variable {ω : Ω[K⁄k]}
@[simp] theorem Curve.divForm_apply (ω : Ω[K⁄k]) (P : Place k K) : divForm ω P = P.ordForm ω :=
  Finsupp.finsum_single_apply (finite_support_ordForm ω) P
theorem Curve.mem_regularForms_iff : ω ∈ regularForms k K ↔ ∀ P : Place k K, 0 ≤ P.ordForm ω := by
  simp [regularForms, Place.mem_formsOn_ring_iff]
theorem Curve.map_sections_divForm (hω : ω ≠ 0) :
    (divForm ω).sections.map (.smulRight .id ω) = regularForms k K := by
  ext η
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hω η
  simp [mem_regularForms_iff, Place.ordForm_smul_nonneg_iff _ hω, Divisor.mem_sections,
    (smul_left_injective K hω).eq_iff]
theorem Curve.ell_divForm_eq_genus (hω : ω ≠ 0) : (divForm ω).ell = genus k K := by
  rw [genus, ← map_sections_divForm hω]
  exact (Submodule.equivMapOfInjective _ (smul_left_injective K hω) _).finrank_eq
omit [IsFunctionField k K] [PerfectField k]
variable (k) in
abbrev Curve.pluricanonical (x : K) (n : ℕ) : Submodule k K := (n • divForm (diff k x)).sections
variable {x φ ψ : K} {n n' : ℕ}
theorem Curve.mul_mem_pluricanonical (hφ : φ ∈ pluricanonical k x n) (hψ : ψ ∈ pluricanonical k x n') :
    φ * ψ ∈ pluricanonical k x (n + n') := by
  rw [pluricanonical, add_smul]
  exact Divisor.mul_mem_sections hφ hψ
theorem Curve.pow_mem_pluricanonical (hφ : φ ∈ pluricanonical k x n) (m : ℕ) :
    φ ^ m ∈ pluricanonical k x (n * m) := by
  simpa only [pluricanonical, smul_smul, mul_comm] using Divisor.pow_mem_sections hφ m
variable [PerfectField k] [IsFunctionField k K]
theorem Curve.finrank_pluricanonical_one (hx : diff k x ≠ 0) :
    finrank k (pluricanonical k x 1) = genus k K := by
  rw [pluricanonical, one_smul, ← Divisor.ell, ell_divForm_eq_genus hx]
theorem Curve.mem_pluricanonical_iff :
    φ ∈ pluricanonical k x n ↔ ∀ P : Place k K, P.1 φ ≤ exp (n * P.ordForm (diff k x)) := by
  simp [pluricanonical, Divisor.mem_sections]
theorem Curve.mem_pluricanonical_iff_valuation_le_one (hx : diff k x ≠ 0) :
    φ ∈ pluricanonical k x n ↔
      ∀ P : Place k K, P.1 (φ * derivation k P.uniformizer x ^ n) ≤ 1 := by
  simp [mem_pluricanonical_iff, Place.valuation_le_iff_mul_zpow_mem _ hx, Place.mem_ring_iff,
    derivation_apply]
theorem Curve.mul_derivation_pow_mem_pluricanonical_iff (hx : diff k x ≠ 0) {y : K} (hy : diff k y ≠ 0) :
    φ * derivation k y x ^ n ∈ pluricanonical k y n ↔ φ ∈ pluricanonical k x n := by
  simp only [mem_pluricanonical_iff_valuation_le_one, hx, hy, mul_assoc, ← mul_pow,
    ← apply_eq_derivation_mul_apply hy, ne_eq, not_false_eq_true]
end
end
end

-- Lib.Birational.LocalCoordinates
section
section
namespace FunctionField
end FunctionField
open FunctionField
open IntermediateField Set
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {z : σ → K} {i : σ}
  {O : ValuationSubring K}
namespace FunctionField.IsLocalCoordinates
variable [CharZero k] [IsDiscreteValuationRing O] {hO : O.IsOver k}
  (hz : IsLocalCoordinates hO.toSubalgebra z) {a : K}
include hz
theorem ord_eq_one (ne_one : O.valuation (z i) ≠ 1) : ord O (z i) = 1 := by
  classical
  obtain ⟨π, π_ne, hπ⟩ := exists_ord_eq O 1
  have ne := hz.basis.1.ne_zero i
  have lt : O.valuation (z i) < 1 := (O.valuation_le_one ⟨_, hz.mem i⟩).lt_of_ne ne_one
  have divides : O.valuation π ≤ O.valuation (z i) := valuation_le_of_one_le_valuation_apply
    (fun _ ↦ hz.partials_mem (k := k) i) (by simp [hz.basis.1.partials_apply])
    (valuation_lt_one_of_ord_eq_one hπ)
  have le : ord O (z i) ≤ ord O π :=
    (div_mem_iff_ord_le ne).1 (O.div_mem_of_valuation_le divides) π_ne
  exact (le.trans_eq hπ).antisymm ((ord_pos_iff ne).2 lt)
theorem div_mem_of_isDerivationMod {B : Type} [Field B] {φ : K →+* B} {N δ}
    (h : IsDerivationMod O φ N δ)
    (constants : ∀ c, δ (algebraMap k K c) ∈ N) (log : ∀ j, δ (z j) / φ (z j) ∈ N)
    (unit : (∀ j, O.valuation (z j) = 1) → O.valuation a = 1) : δ a / φ a ∈ N := by
  have on_z (j) : δ (z j) ∈ N := by
    simpa [mul_div_cancel₀, hz.basis.1.ne_zero j] using h.mul_mem _ (hz.mem j) _ (log j)
  have regular : ∀ b : hO.toSubalgebra, δ b ∈ N :=
    h.apply_mem_of_span_eq_top hz.span_eq_top hO.toSubalgebra.val.toRingHom (·.2) constants on_z
  have units {b} (hb : O.valuation b = 1) : δ b / φ b ∈ N :=
    h.div_mem_of_inv_mem (O.mem_of_valuation_le_one _ (by simp [hb]))
      (regular ⟨b, O.mem_of_valuation_le_one b hb.le⟩)
  obtain all | ⟨i, ne_one⟩ := forall_or_exists_not fun j ↦ O.valuation (z j) = 1
  · exact units (unit all)
  obtain rfl | ne := eq_or_ne a 0
  · simp
  have value : O.valuation a = O.valuation (z i) ^ ord O a :=
    O.isEquiv_discreteValuation.eq_zpow_ord (hz.ord_eq_one ne_one) ne
  let b := Units.mk0 a ne / .mk0 _ (hz.basis.1.ne_zero i) ^ ord O a
  have log_b : (h.log b).toAdd ∈ N := units (by simp [b, ← value, ne])
  have difference : δ a / φ a - ord O a • (δ (z i) / φ (z i)) ∈ N := by
    rwa [map_div, map_zpow] at log_b
  simpa using add_mem difference (zsmul_mem (log i) (ord O a))
end FunctionField.IsLocalCoordinates
theorem Curve.Place.ord_ring (P : Curve.Place k K) (f : K) : FunctionField.ord P.ring f = P.ord f :=
  P.1.ord_valuationSubring P.ord_uniformizer f
theorem FunctionField.exists_isTranscendenceBasis_fin (fg : Algebra.EssFiniteType k K) :
    ∃ (n : ℕ) (z : Fin n → K), IsTranscendenceBasis k z := by
  obtain ⟨s, basis⟩ := exists_finset_isTranscendenceBasis k K
  exact ⟨s.card, _, basis.comp_equiv s.equivFin.symm⟩
variable [CharZero k]
variable [Fintype σ] [Algebra.EssFiniteType k K] (hn : Algebra.trdeg k K = Fintype.card σ)
include hn
theorem FunctionField.IsDivisorial.exists_isLocalCoordinates_of_isGaussFamily {u : Fin (Fintype.card σ - 1) → K}
    (hO : IsDivisorial k O) (hu : O.valuation.IsGaussFamily k u) :
    ∃ (z : σ → K) (i : σ), IsLocalCoordinates hO.isOver.toSubalgebra z ∧ ord O (z i) = 1 ∧
      ∀ j ≠ i, z j ∈ range u := by
  let F := adjoin k (range u)
  let t (j) : F := ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have base : IsTranscendenceBasis k t :=
    isTranscendenceBasis_of_isAlgebraic hu.algebraicIndependent fun _ ↦ .of_mem
  have curve : Algebra.trdeg F K ≤ 1 :=
    hu.algebraicIndependent.trdeg_adjoin_le_one (trdeg_le_card_add_one hn)
  obtain ⟨_, P, rfl⟩ := exists_place_ring_eq (hu.isOver_adjoin hO.isOver) hO.ne_top curve
  let π := P.uniformizer
  have fibre : IsLocalCoordinates _ fun _ : Unit ↦ π := P.isLocalCoordinates P.ord_uniformizer
  obtain ⟨e, total : IsLocalCoordinates hO.isOver.toSubalgebra (Sum.elim u (fun _ ↦ π) ∘ e)⟩ :=
    (fibre.sumElim base).exists_equiv hn
  set z := Sum.elim u (fun _ ↦ π) ∘ e
  let i := e.symm (.inr ())
  have uniformizer : ord P.ring (z i) = 1 := by simp [z, i, π, P.ord_ring]
  have others : ∀ j ≠ i, z j ∈ range u := e.symm.surjective.forall.2 (by simp [z, i])
  exact ⟨z, i, total, uniformizer, others⟩
theorem FunctionField.IsDivisorial.exists_isLocalCoordinates (hO : IsDivisorial k O) :
    ∃ (z : σ → K) (i : σ), IsLocalCoordinates hO.isOver.toSubalgebra z ∧ ord O (z i) = 1 ∧
      ∀ j ≠ i, O.valuation (z j) = 1 := by
  obtain ⟨-, -, u, hu⟩ := (isDivisorial_iff hn).1 hO
  obtain ⟨z, i, hz, hπ, others⟩ := hO.exists_isLocalCoordinates_of_isGaussFamily hn hu
  exact ⟨z, i, hz, hπ, fun j ne ↦ (others j ne).elim fun l eq ↦ eq ▸ hu.valuation_eq_one l⟩
omit hn in
theorem FunctionField.IsDivisorial.exists_forall_partials_mem (E : Type) [Field E] [Algebra k E] [Algebra E K]
    [IsScalarTower k E K] (hO : IsDivisorial k O) :
    ∃ (n : ℕ) (ζ : Fin n → K), IsTranscendenceBasis E ζ ∧ (∀ j, ζ j ∈ O) ∧
      ∀ j, ∀ a ∈ O, partials E ζ j a ∈ O := by
  have : CharZero E := Algebra.charZero_of_charZero k E
  obtain ⟨_, _, total⟩ := exists_isTranscendenceBasis_fin ‹Algebra.EssFiniteType k K›
  obtain ⟨_, _, fibre⟩ := exists_isTranscendenceBasis_fin (.of_comp k E K)
  obtain ⟨w, -, hw, -⟩ := hO.exists_isLocalCoordinates total.trdeg_eq_fintypeCard
  have detect (δ : Derivation E K K) (kills : ∀ i, δ (w i) = 0) : δ = 0 :=
    have over_k : δ.restrictScalars k = 0 := derivation_ext hw.basis kills
    Derivation.ext fun a ↦ congr($over_k a)
  obtain ⟨e, basis, regular⟩ : ∃ e, IsTranscendenceBasis E (w ∘ e) ∧
      ∀ j i, partials E (w ∘ e) j (w i) ∈ O := by
    simpa using fibre.exists_comp_forall_apply_div_mem O w 1 (by simpa)
  exact ⟨_, w ∘ e, basis, fun j ↦ hw.mem (e j), fun j ↦
    hw.derivation_apply_mem_of_forall_apply_mem ((partials E _ j).restrictScalars k) (regular j)⟩
end
end

-- Lib.Abelian.Points
section
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K R S T Ω E : Type} [Field K] [CommRing R] [CommRing S] [CommRing T] [Field Ω] [Field E]
  {A : AbelianVariety K} {i : K →+* R} {i' : K →+* S} {U V : A.toOver.left.Opens} {P Q : A.points i}
namespace AbelianVariety
theorem pointsMap_pointsMap {i'' : K →+* T} (ψ : R →+* S) (h : ψ.comp i = i')
    (ψ' : S →+* T) (h' : ψ'.comp i' = i'') (P : A.points i) :
    A.pointsMap ψ' h' (A.pointsMap ψ h P) =
      A.pointsMap (ψ'.comp ψ) (by rw [RingHom.comp_assoc, h, h']) P :=
  Over.OverMorphism.ext
    (Spec.map_comp_assoc (CommRingCat.ofHom ψ) (CommRingCat.ofHom ψ') (Additive.toMul P).left).symm
theorem pointsMap_injective {ψ : R →+* S} (hψ : Function.Injective ψ) (h : ψ.comp i = i') :
    Function.Injective (A.pointsMap ψ h) := fun _ _ same ↦
  have := A.toOver.hom.isSeparated_source
  Over.OverMorphism.ext (eq_of_specMap_comp_eq hψ congr(($same).toMul.left))
open MonObj in
theorem toMul_nsmul (n : ℕ) (P : A.points i) :
    (n • P).toMul = P.toMul ≫ 𝟙 A.toOver ^ n := by
  rw [comp_pow, Category.comp_id]
  rfl
theorem mapPoints_mapPoints [Algebra K R] [Algebra K S] [Algebra K T] (f : R →ₐ[K] S)
    (f' : S →ₐ[K] T) (P : A.points (algebraMap K R)) :
    A.mapPoints f' (A.mapPoints f P) = A.mapPoints (f'.comp f) P :=
  pointsMap_pointsMap _ _ _ _ P
theorem mapPoints_id [Algebra K R] (P : A.points (algebraMap K R)) :
    A.mapPoints (AlgHom.id K R) P = P :=
  Over.OverMorphism.ext <|
    (Spec.map_id (.of R) =≫ (Additive.toMul P).left).trans (Category.id_comp _)
theorem mapPoints_injective [Algebra K Ω] [Algebra K E] (f : Ω →ₐ[K] E) :
    Function.Injective (A.mapPoints f) :=
  pointsMap_injective f.injective _
instance {k : Type} [CommRing k] [Algebra K k] [Algebra k R] [Algebra K R] [IsScalarTower K k R] :
    DistribMulAction (R ≃ₐ[k] R) (A.points (algebraMap K R)) where
  smul σ := A.mapPoints (σ.restrictScalars K)
  one_smul := A.mapPoints_id
  mul_smul _ _ P := .symm <| (A.mapPoints_mapPoints ..).trans (congrArg (A.mapPoints · P) rfl)
  smul_zero _ := map_zero _
  smul_add _ := map_add _
theorem PointMem.nonempty [Nontrivial R] (h : PointMem P U) : Nonempty U := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstance
  exact ⟨⟨(Additive.toMul P).left x, h (Set.mem_univ x)⟩⟩
theorem PointMem.mono (h : PointMem P U) (le : U ≤ V) : PointMem P V :=
  le_trans h ((Additive.toMul P).left.preimage_mono le)
theorem pointMem_inf : PointMem P (U ⊓ V) ↔ PointMem P U ∧ PointMem P V := by
  simp only [PointMem, Scheme.Hom.preimage_inf, le_inf_iff]
theorem PointMem.pointsMap (hP : PointMem P U) (ψ : R →+* S) (h : ψ.comp i = i') :
    PointMem (A.pointsMap ψ h P) U :=
  le_preimage_specMap_comp (P := (Additive.toMul P).left) hP ψ
theorem pointMem_iff_closedPoint_mem [IsLocalRing R] :
    PointMem P U ↔ (Additive.toMul P).left (IsLocalRing.closedPoint R) ∈ U :=
  le_preimage_iff_closedPoint_mem (R := R)
theorem exists_pointMem_of_iSup_eq_top [IsLocalRing R] {α : Type} {U : α → A.toOver.left.Opens}
    (hU : ⨆ j, U j = ⊤) (P : A.points i) : ∃ j, PointMem P (U j) := by
  simp only [pointMem_iff_closedPoint_mem]
  exact TopologicalSpace.Opens.mem_iSup.mp (hU.ge (Set.mem_univ _))
theorem points.exists_isAffineOpen_pointMem [IsLocalRing R] (P : A.points i) :
    ∃ U, IsAffineOpen U ∧ PointMem P U :=
  let ⟨U, mem⟩ := exists_pointMem_of_iSup_eq_top (iSup_affineOpens_eq_top _) P
  ⟨U, U.2, mem⟩
theorem pointMem_pointsMap_iff_of_isLocalHom [IsLocalRing R] [IsLocalRing S] (ψ : R →+* S)
    [IsLocalHom ψ] (h : ψ.comp i = i') : PointMem (A.pointsMap ψ h P) U ↔ PointMem P U := by
  rw [pointMem_iff_closedPoint_mem, pointMem_iff_closedPoint_mem,
    ← specMap_comp_apply_closedPoint _ ψ]
  rfl
instance {X : Over (Spec (.of K))} (U : X.left.Opens) : Algebra K Γ(X.left, U) :=
  (X.hom.constSection U).toAlgebra
instance [Nonempty U] : IsScalarTower K Γ(A.toOver.left, U) A.functionField :=
  .of_algebraMap_eq fun _ =>
    (A.toOver.left.presheaf.germ_res_apply (homOfLE (le_top (a := U))) _ _ _).symm
def valueAlgHom [Algebra K R] {P : A.points (algebraMap K R)} (h : PointMem P U) :
    Γ(A.toOver.left, U) →ₐ[K] R :=
  ⟨sectionValueHom (R := R) (P := P.toMul.left) h, fun c =>
    (sectionValueHom_apply h _).trans (sectionValue_constSection (Over.w P.toMul) h c)⟩
@[simp] theorem valueAlgHom_apply [Algebra K R] {P : A.points (algebraMap K R)} (h : PointMem P U)
    (s : Γ(A.toOver.left, U)) : valueAlgHom h s = pointValue P U s :=
  sectionValueHom_apply (P := P.toMul.left) h s
theorem PointMem.pointValue_one (h : PointMem P U) : pointValue P U 1 = 1 :=
  (sectionValueHom_apply (P := P.toMul.left) h 1).symm.trans (map_one _)
theorem pointValue_pointsMap (hP : PointMem P U) (ψ : R →+* S) (h : ψ.comp i = i')
    (s : Γ(A.toOver.left, U)) : pointValue (A.pointsMap ψ h P) U s = ψ (pointValue P U s) :=
  sectionValue_specMap_comp (P := (Additive.toMul P).left) hP ψ s
theorem pointValue_mapPoints [Algebra K R] [Algebra K S] {P : A.points (algebraMap K R)}
    (hP : PointMem P U) (f : R →ₐ[K] S) (s : Γ(A.toOver.left, U)) :
    pointValue (A.mapPoints f P) U s = f (pointValue P U s) :=
  pointValue_pointsMap hP _ _ s
theorem pointMem_basicOpen {i : K →+* Ω} {P : A.points i} (s : Γ(A.toOver.left, U)) :
    PointMem P (A.toOver.left.basicOpen s) ↔ pointValue P U s ≠ 0 :=
  pointMem_iff_closedPoint_mem.trans (sectionValue_ne_zero_iff (K := Ω) _ s).symm
theorem PointMem.exists_pointValue_mul_eq [Algebra K R] [Algebra K Ω]
    {P : A.points (algebraMap K R)} {f : R →ₐ[K] Ω} (mem : PointMem (A.mapPoints f P) U)
    (s : Γ(A.toOver.left, U)) :
    ∃ a d, f d ≠ 0 ∧ ∀ {S : Type} [CommRing S] [Algebra K S] (φ : R →ₐ[K] S), IsUnit (φ d) →
      PointMem (A.mapPoints φ P) U ∧ pointValue (A.mapPoints φ P) U s * φ d = φ a := by
  obtain ⟨a, d, ne, fraction⟩ :=
    exists_sectionValue_mul_eq_of_isUnit (f := f.toRingHom) P.toMul.left (mem trivial) s
  exact ⟨a, d, ne, fun φ => fraction φ.toRingHom⟩
theorem finiteType_sections (hU : IsAffineOpen U) : Algebra.FiniteType K Γ(A.toOver.left, U) :=
  (Curve.AffineChart.ofIsAffineOpen _ hU).finiteType
theorem points_ext (hU : IsAffineOpen U) (hP : PointMem P U) (hQ : PointMem Q U)
    (h : ∀ s, pointValue P U s = pointValue Q U s) : P = Q :=
  Over.OverMorphism.ext (f := Additive.toMul P) (g := Additive.toMul Q)
    (eq_of_sectionValue_eq (R := R) hU hP hQ h)
def universalPoint (hU : IsAffineOpen U) : A.points (algebraMap K Γ(A.toOver.left, U)) :=
  Additive.ofMul (Over.homMk hU.fromSpec (hU.fromSpec_comp_eq_specMap_constSection _))
theorem pointMem_universalPoint (hU : IsAffineOpen U) : PointMem (universalPoint hU) U :=
  hU.fromSpec_preimage_self.ge
@[simp] theorem pointValue_universalPoint (hU : IsAffineOpen U) (s : Γ(A.toOver.left, U)) :
    pointValue (universalPoint hU) U s = s :=
  sectionValue_fromSpec hU s
@[simp] theorem pointValue_mapPoints_universalPoint [Algebra K R] (hU : IsAffineOpen U)
    (f : Γ(A.toOver.left, U) →ₐ[K] R) (s) :
    pointValue (A.mapPoints f (universalPoint hU)) U s = f s := by
  rw [pointValue_mapPoints (pointMem_universalPoint hU), pointValue_universalPoint]
theorem mapPoints_universalPoint [Algebra K R] (hU : IsAffineOpen U)
    {P : A.points (algebraMap K R)} (h : PointMem P U) :
    A.mapPoints (valueAlgHom h) (universalPoint hU) = P :=
  Over.OverMorphism.ext (specMap_sectionValueHom_comp_fromSpec (R := R) hU h)
theorem mem_range_mapPoints [Algebra K Ω] [Algebra K E] (f : Ω →ₐ[K] E)
    {P : A.points (algebraMap K E)}
    (mem : ∀ U, IsAffineOpen U → PointMem P U → ∀ s, pointValue P U s ∈ f.range) :
    P ∈ (A.mapPoints f).range := by
  obtain ⟨U, hU, hP⟩ := P.exists_isAffineOpen_pointMem
  obtain ⟨v, values⟩ := f.exists_comp_eq_of_forall_mem_range f.injective (valueAlgHom hP)
    (by simpa using mem U hU hP)
  have factor : f.comp v = valueAlgHom hP := AlgHom.ext values
  exact ⟨A.mapPoints v _, by rw [mapPoints_mapPoints, factor, mapPoints_universalPoint hU]⟩
variable (A)
theorem isModel_functionField : IsModel (K := A.functionField) A.toOver.hom
    (A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) :=
  isModel_fromSpecStalk rfl
instance : Algebra.EssFiniteType K A.functionField := A.isModel_functionField.essFiniteType
theorem trdeg_functionField : Algebra.trdeg K A.functionField = A.dim := by
  obtain ⟨n, trdeg_eq⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 K A.functionField)
  have dim_eq : A.dim = n :=
    (have eqStep1 := A.isModel_functionField.topologicalKrullDim_eq trdeg_eq; congr((($eqStep1).unbotD 0).toNat))
  rw [dim_eq, trdeg_eq]
theorem exists_germToFunctionField_eq (f : A.functionField) :
    ∃ U, IsAffineOpen U ∧ ∃ (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
      A.toOver.left.germToFunctionField U s = f := by
  obtain ⟨U, mem, hU, s, rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis
    A.toOver.left.isBasis_affineOpens A.toOver.left.presheaf _ f
  exact ⟨U, hU, ⟨⟨_, mem⟩⟩, s, rfl⟩
def pointOfEmbedding [Algebra K R] (χ : A.functionField →ₐ[K] R) : A.points (algebraMap K R) :=
  A.mapPoints χ <| Additive.ofMul <|
    Over.homMk (A.toOver.left.fromSpecStalk (genericPoint A.toOver.left))
      A.isModel_functionField.comp_eq
variable {A}
theorem dim_eq_of_isTranscendenceBasis {g : ℕ} {x : Fin g → A.functionField}
    (hx : IsTranscendenceBasis K x) : A.dim = g := by
  simpa [trdeg_functionField] using hx.cardinalMk_eq_trdeg.symm
theorem isTranscendenceBasis_of_algebraicIndependent {x : Fin A.dim → A.functionField}
    (hx : AlgebraicIndependent K x) : IsTranscendenceBasis K x :=
  hx.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [A.trdeg_functionField])
theorem mapPoints_pointOfEmbedding [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (χ : A.functionField →ₐ[K] R) :
    A.mapPoints f (A.pointOfEmbedding χ) = A.pointOfEmbedding (f.comp χ) :=
  mapPoints_mapPoints ..
theorem pointMem_pointOfEmbedding [Algebra K R] [Nonempty U] (χ : A.functionField →ₐ[K] R) :
    PointMem (A.pointOfEmbedding χ) U :=
  le_preimage_specMap_comp
    (le_preimage_fromSpecStalk (genericPoint_mem (Classical.arbitrary U).2)) χ.toRingHom
theorem pointValue_pointOfEmbedding [Algebra K R] [Nonempty U] (χ : A.functionField →ₐ[K] R)
    (s : Γ(A.toOver.left, U)) :
    pointValue (A.pointOfEmbedding χ) U s = χ (A.toOver.left.germToFunctionField U s) :=
  have mem : genericPoint _ ∈ U := genericPoint_mem (Classical.arbitrary U).2
  (sectionValue_specMap_comp (le_preimage_fromSpecStalk mem) χ.toRingHom s).trans
    (congrArg χ (sectionValue_fromSpecStalk mem s))
theorem pointOfEmbedding_injective [Algebra K R] :
    Function.Injective (A.pointOfEmbedding (R := R)) := by
  refine fun χ χ' same => AlgHom.ext fun f => ?_
  obtain ⟨U, -, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
  rw [← pointValue_pointOfEmbedding, same, pointValue_pointOfEmbedding]
theorem mem_range_pointOfEmbedding_iff [Algebra K Ω] {P : A.points (algebraMap K Ω)}
    (hU : IsAffineOpen U) (hP : PointMem P U) :
    P ∈ Set.range A.pointOfEmbedding ↔ Function.Injective (valueAlgHom hP) := by
  have := hP.nonempty
  have := functionField_isFractionRing_of_isAffineOpen _ U hU
  constructor
  · rintro ⟨χ, rfl⟩ s t eq
    simp only [valueAlgHom_apply, pointValue_pointOfEmbedding] at eq
    exact A.toOver.left.germToFunctionField_injective U (χ.injective eq)
  · refine fun injective ↦ ⟨IsFractionRing.liftAlgHom injective,
      points_ext hU (pointMem_pointOfEmbedding _) hP fun s ↦ ?_⟩
    rw [pointValue_pointOfEmbedding, ← valueAlgHom_apply hP]
    exact IsFractionRing.lift_algebraMap injective s
theorem pointValue_mul_eq_of_algebraMap_mul_eq [Nonempty U] [Nonempty V] {i : K →+* Ω}
    {P : A.points i} {s r : Γ(A.toOver.left, U)} {p q : Γ(A.toOver.left, V)}
    (h : algebraMap _ A.functionField s * algebraMap _ _ q = algebraMap _ _ r * algebraMap _ _ p)
    (hU : PointMem P U) (hV : PointMem P V) :
    pointValue P U s * pointValue P V q = pointValue P U r * pointValue P V p := by
  rw [pointMem_iff_closedPoint_mem] at hU hV
  have value (s q) : evalAt (L := Ω) P.toMul.left
      (algebraMap _ A.functionField s * algebraMap _ _ q) = pointValue P U s * pointValue P V q :=
    ((isRingHomOn_evalAt _).map_mul (germ_mem_localRing hU s) (germ_mem_localRing hV q)).trans
      (have eqStep1 := evalAt_germ hU s; have eqStep2 := evalAt_germ hV q; congr(($eqStep1) * ($eqStep2)))
  rw [← value, h, value]
section Reduction
open ValuationSubring
variable [Algebra K Ω] [Algebra K E] (φ : FunctionField.PlaceOver K Ω E)
theorem bijective_mapPoints_val {O : ValuationSubring Ω} (hO : O.IsOver K) :
    Function.Bijective (A.mapPoints hO.toSubalgebra.val) := by
  refine ⟨pointsMap_injective Subtype.val_injective _, fun P ↦ ?_⟩
  have factors := Spec.algebraMap_comp K hO.toSubalgebra Ω
  obtain ⟨Q, extends_P, w⟩ :=
    exists_lift_of_universallyClosed (W := O) _ (P.toMul.w.trans factors.symm)
  exact ⟨.ofMul (Over.homMk Q w), Over.OverMorphism.ext extends_P⟩
variable (A) in
def reduction : A.points (algebraMap K Ω) →+ A.points (algebraMap K E) :=
  (A.mapPoints (φ.isAlgHomOn.toAlgHom subset_rfl)).comp
    (AddEquiv.ofBijective _ (bijective_mapPoints_val φ.algebraMap_mem)).symm.toAddMonoidHom
theorem reduction_mapPoints [Algebra K R] {f : R →ₐ[K] Ω} {f' : R →ₐ[K] E}
    (value : ∀ a, f a ∈ φ.ring ∧ φ.toSpecialization (f a) = f' a) (P) :
    A.reduction φ (A.mapPoints f P) = A.mapPoints f' P := by
  let O := IsOver.toSubalgebra φ.algebraMap_mem
  let f₀ := f.codRestrict O (value · |>.1)
  have left : f = O.val.comp f₀ := rfl
  have right : f' = (φ.isAlgHomOn.toAlgHom subset_rfl).comp f₀ := AlgHom.ext (value · |>.2.symm)
  rw [left, right, ← A.mapPoints_mapPoints, ← A.mapPoints_mapPoints, reduction,
    AddMonoidHom.comp_apply]
  exact congrArg _ ((AddEquiv.symm_apply_eq _).2 rfl)
variable {φ} in
theorem PointMem.of_reduction {P} (mem : PointMem (A.reduction φ P) U) :
    PointMem P U ∧ ∀ s, pointValue P U s ∈ φ.ring ∧
      φ.toSpecialization (pointValue P U s) = pointValue (A.reduction φ P) U s := by
  obtain ⟨X, rfl⟩ := (bijective_mapPoints_val φ.algebraMap_mem).2 P
  let O := IsOver.toSubalgebra φ.algebraMap_mem
  let z : O →ₐ[K] E := φ.isAlgHomOn.toAlgHom subset_rfl
  have reduces : A.reduction φ (A.mapPoints O.val X) = A.mapPoints z X :=
    reduction_mapPoints φ (fun a ↦ ⟨a.2, rfl⟩) X
  rw [reduces] at mem ⊢
  have : IsLocalRing O := φ.ring.isLocalRing
  have : IsLocalHom z.toRingHom :=
    ⟨fun a unit ↦ φ.isLocalHom.map_nonunit a (φ.toSpecialization_coe a ▸ unit)⟩
  have X_mem : PointMem X U := (pointMem_pointsMap_iff_of_isLocalHom z.toRingHom _).1 mem
  refine ⟨X_mem.pointsMap .., fun s ↦ ?_⟩
  simp only [pointValue_mapPoints X_mem]
  exact ⟨(pointValue X U s).2, rfl⟩
end Reduction
instance : Smooth A.toOver.hom :=
  have : GrpObj (Over.mk A.toOver.hom) := A.grp
  smooth_of_grpObj A.toOver.hom
variable (P) in
structure EtaleChart where
  U : A.toOver.left.Opens
  isAffineOpen : IsAffineOpen U
  mem : PointMem P U
  coord : Fin A.dim → Γ(A.toOver.left, U)
  etale : Algebra.IsEtaleCoordinates K coord
variable (P) in
theorem nonempty_etaleChart [IsLocalRing R] : Nonempty (EtaleChart P) := by
  obtain ⟨W, -, U, hU, mem, le, standard⟩ := Smooth.exists_isStandardSmooth A.toOver.hom
    ((Additive.toMul P).left (IsLocalRing.closedPoint R))
  have smooth : (algebraMap K Γ(A.toOver.left, U)).IsStandardSmooth :=
    A.toOver.hom.constSection_of_appLE RingHom.isStandardSmooth_respectsIso mem standard
  obtain ⟨n, φ, comp_C, etale⟩ := smooth.exists_etale_mvPolynomial
  let ψ : MvPolynomial (Fin n) K →ₐ[K] Γ(A.toOver.left, U) := ⟨φ, RingHom.congr_fun comp_C⟩
  replace etale : Algebra.IsEtaleCoordinates K (ψ ∘ .X) := Algebra.isEtaleCoordinates_X.map etale
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen _ _ hU
  obtain rfl : A.dim = n := Nat.cast_injective (A.trdeg_functionField.symm.trans (etale.trdeg_eq _))
  exact ⟨{
    U, etale
    isAffineOpen := hU
    mem := pointMem_iff_closedPoint_mem.2 mem
    coord := ψ ∘ .X }⟩
variable (A) in
def originChart : EtaleChart (0 : A.points (.id K)) := (nonempty_etaleChart 0).some
variable (A i) in
theorem zero_mem_originChart : PointMem (0 : A.points i) A.originChart.U := by
  simpa using A.originChart.mem.pointsMap i i.comp_id
end AbelianVariety
end
end

-- Lib.BDivisor.Valuation
section
open Finset Module
open scoped NNReal
section
namespace FunctionField
end FunctionField
open FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {α : Type*} [Fintype α] {x : α → K} {f : K}
open Classical WithZero WithZeroMulInt in
variable (k) in
noncomputable def ValuationSubring.realValuation (O : ValuationSubring K) :
    RealValuation k K :=
  have one_lt : 1 < (Real.exp 1).toNNReal := by simp
  let exp : ℤᵐ⁰ →*₀o ℝ≥0 := ⟨toNNReal one_lt.ne_bot, (toNNReal_strictMono one_lt).monotone⟩
  ⟨if O.IsOver k then O.discreteValuation.map exp else 1, .of_le_one _ fun a ↦ by
    split_ifs with hO
    · exact (toNNReal_le_one_iff one_lt).2 (discreteValuation_le_one (hO a))
    · exact Valuation.one_apply_le_one _⟩
variable {O : ValuationSubring K} (hO : O.IsOver k)
include hO
theorem FunctionField.log_realValuation (f : K) : Real.log ((O.realValuation k).1 f) = -ord O f := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  · simp [ValuationSubring.realValuation, eq_true hO, WithZeroMulInt.toNNReal_neg_apply, ne,
      ord, Valuation.ord, Real.exp_nonneg]
theorem FunctionField.valuationSubring_realValuation [IsDiscreteValuationRing O] :
    (O.realValuation k).1.valuationSubring = O := by
  ext f
  simp [← NNReal.coe_le_one, ← Real.log_nonpos_iff, log_realValuation hO, ord_nonneg_iff]
theorem FunctionField.CartierBDivisor.hyperplaneDivisor_realValuation {a : α}
    (largest : ∀ b, (O.realValuation k).1 (x b) ≤ (O.realValuation k).1 (x a)) :
    hyperplaneDivisor k x (O.realValuation k) = -ord O (x a) := by
  rw [hyperplaneDivisor_apply_of_forall_le largest, log_realValuation hO]
theorem FunctionField.realValuation_le_exp_iff {c : ℝ} :
    (O.realValuation k).1 f ≤ Real.exp c ↔ (f ≠ 0 → -ord O f ≤ c) := by
  obtain rfl | ne := eq_or_ne f 0
  · simp [Real.exp_nonneg]
  · simp [← Real.log_le_iff_le_exp, log_realValuation hO, pos_iff_ne_zero, ne]
omit hO
variable {k' E : Type*} [Field k'] [Field E] [Algebra k k'] [Algebra k' E] [Algebra K E]
  [Algebra k E] [IsScalarTower k K E] [IsScalarTower k k' E]
theorem FunctionField.CartierBDivisor.pullback_realValuation {O : ValuationSubring E} (hO : O.IsOver k')
    {P : ValuationSubring K} (hP : P.IsOver k) {e : ℕ}
    (ord_eq : ∀ f, ord O (algebraMap K E f) = e * ord P f) (X : CartierBDivisor k K) :
    pullback k' E X (O.realValuation k') = e * X (P.realValuation k) :=
  apply_eq_mul_of_log_eq
    (by simp [RealValuation.comap, log_realValuation hO, log_realValuation hP, ord_eq]) X
theorem FunctionField.RealValuation.exists_comap_eq [Algebra.IsAlgebraic k k'] (v : RealValuation k K) :
    ∃ w : RealValuation k' E, w.comap (IsScalarTower.toAlgHom k K E) = v := by
  obtain ⟨w, hw⟩ := exists_valuation_comap_eq E v.1
  have constants : w.valuationSubring.IsOver k := fun a ↦ show w _ ≤ 1 by
    rw [IsScalarTower.algebraMap_apply k K E, ← Valuation.comap_apply, hw]
    exact v.isOver_valuationSubring a
  exact ⟨⟨w, .of_le_one _ (constants.of_isIntegral k')⟩, Subtype.ext hw⟩
namespace FunctionField.CartierBDivisor
theorem isValuativelyDominated_of_mem_sections (hx : x ≠ 0)
    (hf : f ∈ (hyperplaneDivisor k x).sections) :
    IsValuativelyDominated k f x := .of_real_valuation fun w constants ↦ by
  let w' : RealValuation k K := ⟨w, .of_le_one _ constants⟩
  obtain ⟨a, -, largest⟩ := exists_ne_zero_forall_map_le w'.1 hx
  refine ⟨a, ?_⟩
  simpa [exp_hyperplaneDivisor_apply hx, maxValue_eq_of_forall_le largest] using! hf w'
theorem mul_mem_of_mem_sections (hx : x ≠ 0) (hf : f ∈ (hyperplaneDivisor k x).sections)
    {O : ValuationSubring K} (hO : O.IsOver k) {γ : K} (cancels : ∀ a, γ * x a ∈ O) :
    γ * f ∈ O := by
  obtain ⟨a, c, rfl⟩ := isValuativelyDominated_of_mem_sections hx hf O hO
  exact mul_smul_comm c γ (x a) ▸ O.mul_mem _ _ c.2 (cancels a)
theorem sections_le_polesLE {m : ℕ} :
    (m • poleDivisor k x).sections ≤ polesLE k x m := fun f hf O hO γ hγ cancels ↦ by
  rw [poleDivisor, ← hyperplaneDivisor_pow] at hf
  refine mul_mem_of_mem_sections (Function.ne_iff.2 ⟨none, by simp⟩) hf hO fun o ↦ ?_
  cases o <;> simp [← mul_pow, pow_mem, hγ, cancels]
variable {D : CartierBDivisor k K} {g : E}
theorem map_mem_sections_pullback {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω]
    (σ : E →ₐ[K] Ω) (hg : g ∈ (pullback k E D).sections) : σ g ∈ (pullback k Ω D).sections := by
  let := σ.toAlgebra
  have : IsScalarTower k E Ω := .to₁₃₄ k K E Ω
  simpa only [pullback_pullback] using! algebraMap_mem_sections_pullback (k' := k) (E := Ω) hg
theorem mem_sections_of_pullback [Algebra.IsAlgebraic k k']
    (hf : algebraMap K E f ∈ (pullback k' E D).sections) : f ∈ D.sections := fun v ↦ by
  obtain ⟨w, rfl⟩ := v.exists_comap_eq (k' := k') (E := E)
  exact hf w
theorem trace_mem_sections [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hg : g ∈ (pullback k E D).sections) : Algebra.trace K E g ∈ D.sections := by
  apply mem_sections_of_pullback (k' := k) (E := AlgebraicClosure K)
  rw [trace_eq_sum_embeddings]
  exact sum_mem fun σ _ ↦ map_mem_sections_pullback σ hg
end FunctionField.CartierBDivisor
end
end
