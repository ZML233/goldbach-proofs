import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M003
import Conjectures.Erdos.MerelAllDimensions.M005

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Valuation.Basic
section
namespace ValuationSubring
variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}
theorem isOver_top : (⊤ : ValuationSubring K).IsOver k := fun _ => mem_top _
theorem IsOver.of_subalgebra_subset {A : Subalgebra k K} (hA : (A : Set K) ⊆ O) : O.IsOver k :=
  fun a => hA (A.algebraMap_mem a)
def IsOver.toSubalgebra (hO : O.IsOver k) : Subalgebra k K := { O with algebraMap_mem' := hO }
theorem isOver_comap_iff {F : Type*} [Field F] [Algebra k F] (j : F →ₐ[k] K) :
    (O.comap j.toRingHom).IsOver k ↔ O.IsOver k := by
  simp [IsOver]
theorem IsOver.of_tower (hO : O.IsOver k) (k₀ : Type*) [CommSemiring k₀] [Algebra k₀ k]
    [Algebra k₀ K] [IsScalarTower k₀ k K] : O.IsOver k₀ := fun a =>
  IsScalarTower.algebraMap_apply k₀ k K a ▸ hO _
theorem IsOver.mem_of_isIntegral {R : Type*} [CommRing R] [Algebra R K] (hO : O.IsOver R) {x : K}
    (hx : IsIntegral R x) : x ∈ O :=
  O.map_mem_of_isIntegral (.id K) hO hx
theorem IsOver.of_isIntegral {k₀ : Type*} [CommRing k₀] [Algebra k₀ K] (hO : O.IsOver k₀)
    (k : Type*) [CommRing k] [Algebra k₀ k] [Algebra k K] [IsScalarTower k₀ k K]
    [Algebra.IsIntegral k₀ k] : O.IsOver k :=
  fun c ↦ hO.mem_of_isIntegral (Algebra.IsIntegral.isIntegral c).algebraMap
theorem IsOver.comap (hO : O.IsOver k) (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] : (O.comap (algebraMap F K)).IsOver k :=
  (isOver_comap_iff (IsScalarTower.toAlgHom k F K)).2 hO
theorem IsOver.of_comap {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    (hO : (O.comap (algebraMap F K)).IsOver k) : O.IsOver k :=
  (isOver_comap_iff (IsScalarTower.toAlgHom k F K)).1 hO
theorem IsOver.valuation_le_one (hO : O.IsOver k) (c : k) : O.valuation (algebraMap k K c) ≤ 1 :=
  O.valuation_le_one ⟨_, hO c⟩
theorem IsOver.valuation_algebraMap {k : Type*} [Field k] [Algebra k K] (hO : O.IsOver k) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k K c) = 1 :=
  (O.valuation_eq_one_iff _).1 (hc.isUnit.map ((algebraMap k K).codRestrict O hO))
theorem IsOver.trans {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {V : ValuationSubring F} (hV : V.IsOver k) (hO : O.IsOver V) : O.IsOver k :=
  .of_comap (F := F) fun a ↦ hO ⟨_, hV a⟩
theorem mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) (mem : b ∈ O) : a ∈ O :=
  O.mem_of_valuation_le_one a (le.trans (O.valuation_le_one ⟨b, mem⟩))
theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le
end ValuationSubring
namespace FunctionField
open MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem IsDivisorial.isOver {O : ValuationSubring K} (hO : IsDivisorial k O) : O.IsOver k :=
  have ⟨_, constants, _⟩ := hO.exists_curve
  constants.of_tower k
open Classical in
noncomputable def partials (R : Type*) {A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (z : σ → A) (i : σ) : Derivation R A A :=
  Classical.epsilon fun δ ↦ ∀ j, δ (z j) = if i = j then 1 else 0
noncomputable def jacobian {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {σ : Type*}
    [Fintype σ] [DecidableEq σ] (D : σ → Derivation R A A) (u : σ → A) : A :=
  (Derivation.jacobian D u).det
theorem jacobian_fin_two {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Fin 2 → Derivation R A A) (u : Fin 2 → A) :
    jacobian D u = D 0 (u 0) * D 1 (u 1) - D 1 (u 0) * D 0 (u 1) :=
  Matrix.det_fin_two _
theorem jacobian_hom_comp {R S A B F σ : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] [FunLike F A B] [RingHomClass F A B] [Fintype σ] [DecidableEq σ]
    {φ : F} {D : σ → Derivation R A A} {E : σ → Derivation S B B}
    (map : ∀ i a, E i (φ a) = φ (D i a)) (u : σ → A) : jacobian E (φ ∘ u) = φ (jacobian D u) :=
  (congrArg _ (Matrix.ext fun i j ↦ map j (u i))).trans ((φ : A →+* B).map_det _).symm
section Dual
variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ] [DecidableEq σ]
  {D : σ → Derivation R A A} {u : σ → A} (dual : ∀ i j, D i (u j) = if i = j then 1 else 0)
include dual
theorem jacobian_eq_one : jacobian D u = 1 :=
  (congrArg _ (Matrix.ext (by simp [dual, Matrix.one_apply, eq_comm]))).trans Matrix.det_one
theorem jacobian_update (i : σ) (f : A) : jacobian D (Function.update u i f) = D i f := by
  have rows : Derivation.jacobian D (Function.update u i f) = .updateRow 1 i (D · f) := by
    ext l j
    by_cases hl : l = i <;> simp [hl, dual, Matrix.one_apply, eq_comm]
  rw [jacobian, rows, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
  rfl
end Dual
noncomputable def logJacobian {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K)
    (u : σ → K) : K :=
  (Matrix.of fun i j => D j (u i) / u i).det
theorem logJacobian_eq_jacobian_div_prod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : σ → Derivation k K K) (u : σ → K) : logJacobian D u = jacobian D u / ∏ i, u i := by
  simpa [logJacobian, jacobian, div_eq_inv_mul] using
    Matrix.det_mul_column (fun i => (u i)⁻¹) (Derivation.jacobian D u)
noncomputable def localAt {R : Type*} [CommRing R] [Algebra R K] (A : Subalgebra R K)
    (O : ValuationSubring K) : Subalgebra R K :=
  (A.saturation (A.toSubmonoid ⊓ MonoidHom.mker O.valuation) inf_le_left).copy
    {x | ∃ s ∈ A, O.valuation s = 1 ∧ s * x ∈ A}
    (Set.ext (by simp [Subalgebra.mem_saturation_iff, and_assoc]))
def chart (k : Type*) [CommRing k] [Algebra k K] {ι : Type*} (x : ι → K) (b : ι) :
    Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => x i / x b)
structure Dominates {k : Type*} [CommRing k] [Algebra k K] (O : ValuationSubring K)
    (R : Subalgebra k K) : Prop where
  subset : (R : Set K) ⊆ O
  inv_mem : ∀ a ∈ R, O.valuation a = 1 → a⁻¹ ∈ R
end FunctionField
end

-- Lib.Valuation.IntegralClosure.Basic
section
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {x : L}
theorem isIntegral_iff_forall_mem_valuationSubring :
    IsIntegral A x ↔ ∀ V : ValuationSubring L, V.IsOver A → x ∈ V := by
  refine ⟨fun hx V hV ↦ hV.mem_of_isIntegral hx, fun hx ↦ ?_⟩
  by_contra not_integral
  obtain ⟨V, le_V, notMem_V⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure A L).toSubring) not_integral
  exact notMem_V (hx V fun a ↦ le_V ((integralClosure A L).algebraMap_mem a))
theorem isIntegral_adjoin_iff_forall_valuationSubring {s : Set L} :
    IsIntegral (Algebra.adjoin A s) x ↔
      ∀ V : ValuationSubring L, V.IsOver A → s ⊆ V → x ∈ V := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine forall_congr' fun V => ⟨fun h const sub => h fun b => ?_, fun h mem => h ?_ ?_⟩
  · exact Algebra.adjoin_le (S := const.toSubalgebra) sub b.2
  · exact fun r => mem (algebraMap A _ r)
  · exact fun b hb => mem ⟨b, Algebra.subset_adjoin hb⟩
section
variable {B : Type*} [CommRing B] [Algebra A B] {s : Set B}
variable (A s) in
def integralOver : Subalgebra A B :=
  (integralClosure (Algebra.adjoin A s) B).restrictScalars A
instance : IsIntegrallyClosedIn (integralOver A s) B :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Algebra.adjoin A s) B) B)
theorem subset_integralOver : s ⊆ integralOver A s := fun _ ha ↦
  isIntegral_algebraMap (R := Algebra.adjoin A s) (x := ⟨_, Algebra.subset_adjoin ha⟩)
theorem mem_integralOver_of_isIntegral {b : B} (hb : IsIntegral (integralOver A s) b) :
    b ∈ integralOver A s := by
  obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hb
  exact c.2
end
variable {s : Set L}
theorem ValuationSubring.integralOver_subset (V : ValuationSubring L) (hV : V.IsOver A)
    (h : s ⊆ V) : (integralOver A s : Set L) ⊆ V :=
  fun _ ha ↦ isIntegral_adjoin_iff_forall_valuationSubring.1 ha V hV h
theorem isIntegral_of_mem_integralOver {σ : Type*} [SetLike σ L] [SubringClass σ L] {E : σ}
    (constants : ∀ a, algebraMap A L a ∈ E) (h : s ⊆ E) (hx : x ∈ integralOver A s) :
    IsIntegral E x :=
  isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦
    V.integralOver_subset (fun a ↦ hV ⟨_, constants a⟩) (fun c hc ↦ hV ⟨c, h hc⟩) hx
theorem integralOver_le {B : Subalgebra A L} [IsIntegrallyClosedIn B L] (h : s ⊆ B) :
    integralOver A s ≤ B := fun _ hx ↦
  Subring.isIntegrallyClosedIn_iff.1 ‹_› (isIntegral_of_mem_integralOver B.algebraMap_mem h hx)
open Polynomial in
instance {K B : Type*} [Field K] [CommRing B] [Algebra K B] {b : B} :
    IsPrincipalIdealRing (Algebra.adjoin K {b}) :=
  Algebra.adjoin_singleton_eq_range_aeval K b ▸
    .of_surjective _ (aeval (R := K) b).rangeRestrict_surjective
end

-- Lib.Valuation.ZariskiRiemann.Compact
section
open Filter Topology
namespace ValuationSubring
variable {K ι : Type*} [Field K] {O : ValuationSubring K}
theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]
theorem exists_valuation_add_eq_one {y : K} (hy : y ∈ O) :
    ∃ u, (u = y ∨ u = 1 + y) ∧ O.valuation u = 1 := by
  obtain lt | eq := ((O.valuation_le_one_iff y).2 hy).lt_or_eq
  · exact ⟨_, .inr rfl, O.valuation.map_one_add_of_lt lt⟩
  · exact ⟨_, .inl rfl, eq⟩
open Classical in
noncomputable instance : TopologicalSpace (ValuationSubring K) :=
  .induced (fun O a ↦ decide (a ∈ O)) inferInstance
theorem le_nhds_iff {l : Filter (ValuationSubring K)} :
    l ≤ 𝓝 O ↔ ∀ a, ∀ᶠ O' in l, a ∈ O' ↔ a ∈ O := by
  simp [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
theorem eventually_mem_iff (O : ValuationSubring K) (a : K) : ∀ᶠ O' in 𝓝 O, a ∈ O' ↔ a ∈ O :=
  le_nhds_iff.1 le_rfl a
theorem eventually_mem {a : K} (ha : a ∈ O) : ∀ᶠ O' in 𝓝 O, a ∈ O' :=
  (O.eventually_mem_iff a).mono fun _ agree ↦ agree.2 ha
theorem isClosed_setOf_forall_mem (x : ι → K) :
    IsClosed {O : ValuationSubring K | ∀ i, x i ∈ O} := by
  refine isClosed_iff_frequently.2 fun O near i ↦ ?_
  obtain ⟨O', mem, agree⟩ := (near.and_eventually (O.eventually_mem_iff (x i))).exists
  exact agree.1 (mem i)
instance : CompactSpace (ValuationSubring K) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ ↦ ?_⟩
  let limit : ValuationSubring K :=
    { carrier := {a | ∀ᶠ O : ValuationSubring K in U, a ∈ O}
      zero_mem' := .of_forall fun O ↦ O.zero_mem
      one_mem' := .of_forall fun O ↦ O.one_mem, add_mem' ha hb := (ha.and hb).mono fun O h ↦ O.add_mem _ _ h.1 h.2
      mul_mem' ha hb := (ha.and hb).mono fun O h ↦ O.mul_mem _ _ h.1 h.2
      neg_mem' ha := ha.mono fun O ↦ O.neg_mem _
      mem_or_inv_mem' a := Ultrafilter.eventually_or.1 (.of_forall fun O ↦ O.mem_or_inv_mem a) }
  refine ⟨limit, Set.mem_univ _, le_nhds_iff.2 fun a ↦ ?_⟩
  by_cases mem : a ∈ limit
  · exact Eventually.mono mem fun _ h ↦ iff_of_true h mem
  · exact (Ultrafilter.eventually_not.2 mem).mono fun _ h ↦ iff_of_false h mem
theorem exists_finite_subcover_of_forall_subset {C : Set (ValuationSubring K)} (closed : IsClosed C)
    {A : ι → Set K} (finite : ∀ i, (A i).Finite) (h : ∀ O ∈ C, ∃ i, A i ⊆ O) :
    ∃ s : Finset ι, ∀ O ∈ C, ∃ i ∈ s, A i ⊆ O := by
  have isOpen (i) : IsOpen {O : ValuationSubring K | A i ⊆ O} :=
    isOpen_iff_mem_nhds.2 fun _ subset ↦ (finite i).eventually_all.2 fun _ mem ↦
      eventually_mem (subset mem)
  obtain ⟨s, cover⟩ :=
    closed.isCompact.elim_finite_subcover _ isOpen fun O hO ↦ by simpa using h O hO
  exact ⟨s, fun O hO ↦ by simpa using cover hO⟩
theorem eventually_zariskiNhds_forall {F : Type*} [Field F] [Algebra F K] {R : Subring F}
    {p : ValuationSubring K → Prop}
    (h : ∀ O : ValuationSubring K, O.IsOver R → ∀ᶠ O' in 𝓝 O, p O') :
    ∀ᶠ R' : Subring F in R.zariskiNhds, ∀ O : ValuationSubring K, O.IsOver R' → p O := by
  let V (s : Finset R) := {O : ValuationSubring K | ∀ a : s, algebraMap F K a ∈ O}
  have antitone : Antitone V := fun s t le O hO a ↦ hO ⟨a, le a.2⟩
  have near : {O | p O} ∈ 𝓝ˢ (⋂ s, V s) :=
    mem_nhdsSet_iff_forall.2 fun O hO ↦ h O fun a ↦ Set.mem_iInter.1 hO {a} ⟨a, by simp⟩
  obtain ⟨s, subset : V s ⊆ {O | p O}⟩ := exists_subset_nhds_of_compactSpace antitone.directed_ge
    (fun s ↦ isClosed_setOf_forall_mem _) near
  filter_upwards [s.eventually_all.2 fun a _ ↦ Subring.eventually_mem a.2] with R' mem O hO
  exact subset fun a ↦ hO ⟨a, mem a a.2⟩
end ValuationSubring
end

-- Lib.Valuation.Extension.Basic
section
open IsLocalRing Polynomial
theorem Ideal.exists_valuationSubring_lt_one_iff {A K : Type*} [CommRing A] [Field K]
    (p : Ideal A) [p.IsPrime] (j : A →+* K) (hp : RingHom.ker j ≤ p) :
    ∃ O : ValuationSubring K, ∀ a, j a ∈ O ∧ (O.valuation (j a) < 1 ↔ a ∈ p) := by
  have units (s : p.primeCompl) : IsUnit (j s) := Ne.isUnit fun zero ↦ s.2 (hp zero)
  let f : Localization.AtPrime p →+* K := IsLocalization.lift units
  obtain ⟨O, mem, _⟩ := exists_factor_valuationRing f
  refine ⟨O, fun a ↦ ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) units,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
  exact ⟨mem _,
    (O.valuation_lt_one_iff _).symm.trans (map_mem_nonunits_iff (f.codRestrict _ mem) _)⟩
theorem Valuation.residue_eq_zero_iff_lt_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (x : v.valuationSubring) :
    residue v.valuationSubring x = 0 ↔ v x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal_iff]
namespace Valuation.IsEquiv
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {O : ValuationSubring K}
  {v : Valuation K Γ} (equiv : O.valuation.IsEquiv v)
def valueGroupHom : O.ValueGroup →*₀ Γ where
  toFun := Quotient.lift v fun _ _ eq ↦ equiv.eq_iff.1 (Quotient.sound eq)
  map_zero' := v.map_zero
  map_one' := v.map_one
  map_mul' := Quotient.ind₂ v.map_mul
theorem valueGroupHom_strictMono : StrictMono equiv.valueGroupHom :=
  Quotient.ind₂ fun a b ↦ (lt_iff_lt_of_le_iff_le (equiv b a)).1
@[simp]
theorem valueGroupHom_valuation (a : K) : equiv.valueGroupHom (O.valuation a) = v a := rfl
end Valuation.IsEquiv
namespace ValuationSubring
variable {K L : Type*} [Field K] [Field L] (O : ValuationSubring K)
theorem residue_eq_zero_iff_valuation_lt_one (a : O) : residue O a = 0 ↔ O.valuation a < 1 :=
  (residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)
theorem isEquiv_valuation_comap (f : L →+* K) :
    (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.mpr (by simp [valuation_le_one_iff])
theorem valuation_comap_lt_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z < 1 ↔ O.valuation (f z) < 1 :=
  (O.isEquiv_valuation_comap f).lt_one_iff_lt_one
theorem valuation_comap_eq_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z = 1 ↔ O.valuation (f z) = 1 :=
  (O.isEquiv_valuation_comap f).eq_one_iff_eq_one
abbrev LiesOver [Algebra K L] (U : ValuationSubring L) (O : ValuationSubring K) : Prop :=
  U.comap (algebraMap K L) = O
variable {O} in
theorem liesOver_of_valuation_lt_one [Algebra K L] {U : ValuationSubring L} (subset : U.IsOver O)
    (lt_one : ∀ a ∈ maximalIdeal O, U.valuation (algebraMap O L a) < 1) : U.LiesOver O := by
  refine le_antisymm (nonunits_le_nonunits.1 fun a ha ↦ ?_) fun a ha ↦ subset ⟨a, ha⟩
  obtain ⟨mem, small⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.1 ha
  exact (U.valuation_comap_lt_one_iff _).2 (lt_one ⟨a, mem⟩ small)
theorem exists_liesOver [Algebra K L] : ∃ O' : ValuationSubring L, O'.LiesOver O := by
  obtain ⟨O', centre⟩ := (maximalIdeal O).exists_valuationSubring_lt_one_iff (algebraMap O L)
    (le_maximalIdeal (RingHom.ker_ne_top _))
  exact ⟨O', liesOver_of_valuation_lt_one (fun a ↦ (centre a).1) fun a ↦ (centre a).2.mpr⟩
theorem exists_eq_valuationSubring_adic {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (V : ValuationSubring K) (hV : V ≠ ⊤) (hA : V.IsOver A) :
    ∃ p : IsDedekindDomain.HeightOneSpectrum A, V = (p.valuation K).valuationSubring := by
  let p := (maximalIdeal V).comap ((algebraMap A K).codRestrict V hA)
  have div_mem (a : A) {s : A} (hs : s ∉ p) : algebraMap A K a / algebraMap A K s ∈ V := by
    have unit : V.valuation (algebraMap A K s) = 1 := (V.valuation_eq_one_iff _).1 (not_not.1 hs)
    exact V.div_mem_of_valuation_le ((hA.valuation_le_one a).trans unit.ge)
  have p_ne_bot : p ≠ ⊥ := by
    refine fun hp ↦ hV (top_unique fun x _ ↦ ?_)
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
    exact div_mem a (by simpa [hp] using nonZeroDivisors.ne_zero hs)
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨p, inferInstance, p_ne_bot⟩
  have localisation_le : v.valuationSubringAtPrime K ≤ V := by
    rintro _ ⟨a, s, hs, rfl⟩
    simpa only [div_eq_mul_inv] using div_mem a hs
  refine ⟨v, ?_⟩
  rw [← v.valuationSubringAtPrime_eq_valuationSubring]
  exact (eq_of_le_of_ne_top _ localisation_le hV).symm
theorem valuation_top_eq_one_iff {x : K} : (⊤ : ValuationSubring K).valuation x = 1 ↔ x ≠ 0 := by
  simp [valuation_eq_one_iff_isUnitIn, IsUnitIn]
variable {O} in
theorem comap_eq_top_iff {j : L →+* K} : O.comap j = ⊤ ↔ ∀ a, j a ∈ O :=
  ⟨fun eq a ↦ eq.ge (mem_top a), fun mem ↦ top_unique fun a _ ↦ mem a⟩
theorem comap_ne_top_of_isAlgebraic {F : Type*} [Field F] [Algebra F K] [Algebra.IsAlgebraic F K]
    {O : ValuationSubring K} (hO : O ≠ ⊤) : O.comap (algebraMap F K) ≠ ⊤ :=
  fun top ↦ hO <| top_unique fun a _ ↦
    IsOver.mem_of_isIntegral (comap_eq_top_iff.1 top) (Algebra.IsIntegral.isIntegral a)
theorem charZero_residueField_of_ratCast_mem [CharZero K] (hO : O.IsOver ℚ) :
    CharZero (ResidueField O) :=
  let φ := (residue O).comp ((algebraMap ℚ K).codRestrict O hO)
  (RingHom.charZero_iff φ.injective).1 inferInstance
theorem valuation_natCast_eq_one [CharZero (ResidueField O)] {n : ℕ} (hn : n ≠ 0) :
    O.valuation (n : K) = 1 := by
  simpa using (O.valuation_eq_one_iff (n : O)).1 ((residue_ne_zero_iff_isUnit _).1 (by simpa))
theorem ratCast_mem [CharZero (ResidueField O)] (q : ℚ) : (q : K) ∈ O := by
  rw [Rat.cast_def]
  exact O.div_mem_of_valuation_le
    ((O.valuation_le_one ⟨_, intCast_mem O _⟩).trans (O.valuation_natCast_eq_one q.den_nz).ge)
variable [IsAlgClosed K] (W : ValuationSubring K)
theorem splits_of_monic {f : W[X]} (monic : f.Monic) : f.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective W K) (IsAlgClosed.splits _) fun _ root ↦
    IsIntegrallyClosed.isIntegral_iff.1 ⟨f, monic, (mem_aroots.1 root).2⟩
theorem exists_isRoot_map_eq {S : Type*} [CommRing S] [IsDomain S] {f : W[X]} (monic : f.Monic)
    (φ : W →+* S) {s : S} (root : f.eval₂ φ s = 0) : ∃ w, f.IsRoot w ∧ φ w = s := by
  have ne : f.map φ ≠ 0 := (monic.map φ).ne_zero
  simpa [(W.splits_of_monic monic).roots_map_of_ne_zero ne, monic.ne_zero] using
    (mem_roots ne).2 ((eval_map ..).trans root)
instance isAlgClosed_residueField : IsAlgClosed (ResidueField W) := by
  refine IsAlgClosed.of_exists_root _ fun p monic irreducible ↦ ?_
  obtain ⟨q, rfl, -, q_monic⟩ :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective p) monic
  exact ((W.splits_of_monic q_monic).map _).exists_eval_eq_zero
    (degree_pos_of_irreducible irreducible).ne'
end ValuationSubring
end

-- Lib.Valuation.Gauss.Norm
section
namespace Valuation
variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
theorem exists_comap_eq_of_isFractionRing [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (u : Valuation R Γ) (hu : u.supp = ⊥) :
    ∃ w : Valuation K Γ, w.comap (algebraMap R K) = u := by
  have le : nonZeroDivisors R ≤ u.supp.primeCompl := fun a ha ↦ by
    simpa [Ideal.primeCompl, hu] using nonZeroDivisors.ne_zero ha
  exact ⟨u.extendToLocalization le K, Valuation.ext (u.extendToLocalization_apply_map_apply le K)⟩
section MonoidAlgebra
open AddMonoidAlgebra Finset
variable {M : Type*} [AddCommMonoid M] (u : Valuation R Γ) (χ : AddChar M Γ)
noncomputable def supTerms (P : R[M]) : Γ := P.coeff.support.sup fun d ↦ u (P.coeff d) * χ d
theorem supTerms_le_iff {P : R[M]} {γ : Γ} :
    u.supTerms χ P ≤ γ ↔ ∀ d, u (P.coeff d) * χ d ≤ γ :=
  Finset.sup_le_iff.trans <| forall_congr' fun d ↦ by by_cases P.coeff d = 0 <;> simp [*]
theorem le_supTerms (P : R[M]) (d : M) : u (P.coeff d) * χ d ≤ u.supTerms χ P :=
  (u.supTerms_le_iff χ).1 le_rfl d
theorem supTerms_single (d : M) (a : R) : u.supTerms χ (single d a) = u a * χ d := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [supTerms, bot_eq_zero, *]
theorem supTerms_add_le (P Q : R[M]) :
    u.supTerms χ (P + Q) ≤ max (u.supTerms χ P) (u.supTerms χ Q) :=
  Finset.sup_le fun d _ ↦ by
    grw [coeff_add, Finsupp.add_apply, u.map_add, ← max_mul_mul_right, le_supTerms, le_supTerms]
theorem supTerms_mul_le (P Q : R[M]) : u.supTerms χ (P * Q) ≤ u.supTerms χ P * u.supTerms χ Q := by
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, ← sum_product']
  refine sum_induction _ (u.supTerms χ · ≤ _)
    (fun F G hF hG ↦ (u.supTerms_add_le χ F G).trans (max_le hF hG)) bot_le fun (a, b) _ ↦ ?_
  grw [supTerms_single, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, le_supTerms, le_supTerms]
theorem exists_supTerms_lt_and_forall_eq {P : R[M]} (ne : u.supTerms χ P ≠ 0) :
    ∃ P', u.supTerms χ P' < u.supTerms χ P ∧ (P + P').coeff.support.Nonempty ∧
      ∀ d ∈ (P + P').coeff.support, u ((P + P').coeff d) * χ d = u.supTerms χ P := by
  classical
  have pos : ⊥ < u.supTerms χ P := bot_eq_zero.trans_lt (zero_lt_iff.2 ne)
  obtain ⟨d, mem, largest⟩ := (Finset.le_sup_iff pos).1 le_rfl
  let P' : R[M] := .ofCoeff (-P.coeff.filter fun d ↦ u (P.coeff d) * χ d < u.supTerms χ P)
  refine ⟨P', (Finset.sup_lt_iff pos).2 (by simp +contextual [P']),
    ⟨d, by simpa [P', largest.not_gt] using mem⟩, fun e ↦ ?_⟩
  obtain large | small := (u.le_supTerms χ P e).eq_or_lt
  · simp [P', large]
  · simp [P', small]
variable [UniqueSums M]
theorem supTerms_mul (P Q : R[M]) : u.supTerms χ (P * Q) = u.supTerms χ P * u.supTerms χ Q := by
  set N := u.supTerms χ
  refine (u.supTerms_mul_le χ P Q).eq_of_not_lt fun lt : N (P * Q) < N P * N Q ↦ ?_
  obtain ⟨P', P_lt : N P' < N P, P_ne, P_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (left_ne_zero_of_mul lt.ne_zero)
  obtain ⟨Q', Q_lt : N Q' < N Q, Q_ne, Q_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (right_ne_zero_of_mul lt.ne_zero)
  have small := calc N ((P + P') * (Q + Q'))
    _ ≤ max (max (N (P * Q)) (N P * N Q')) (max (N P' * N Q) (N P' * N Q')) := by
      grw [add_mul, mul_add, mul_add, ← supTerms_mul_le, ← supTerms_mul_le, ← supTerms_mul_le,
        ← supTerms_add_le, ← supTerms_add_le, ← supTerms_add_le]
    _ < N P * N Q := by simp [lt, P_lt, Q_lt, P_lt.pos, Q_lt.pos, mul_lt_mul'']
  obtain ⟨a, ha, b, hb, unique⟩ := UniqueSums.uniqueAdd_of_nonempty P_ne Q_ne
  refine small.not_ge (le_of_eq_of_le ?_ (u.le_supTerms χ _ (a + b)))
  rw [coeff_mul_add_of_uniqueAdd unique, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, P_eq a ha,
    Q_eq b hb]
noncomputable def monoidGauss : Valuation R[M] Γ where
  toFun := u.supTerms χ
  map_zero' := bot_eq_zero
  map_one' := by simp [one_def, supTerms_single]
  map_mul' := u.supTerms_mul χ
  map_add_le_max' := u.supTerms_add_le χ
end MonoidAlgebra
end Valuation
open MvPolynomial in
theorem ValuationSubring.exists_mvPolynomial_eq_C_mul_residue_ne_zero {K : Type*} [Field K]
    (O : ValuationSubring K) {τ : Type*} (P : MvPolynomial τ K) :
    ∃ (c : K) (Q : MvPolynomial τ O), Q.map (IsLocalRing.residue O) ≠ 0 ∧
      P = .C c * Q.map (algebraMap O K) := by
  obtain rfl | hP := eq_or_ne P 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨m, hm, largest⟩ :=
    P.support.exists_max_image (O.valuation <| P.coeff ·) (support_nonempty.2 hP)
  have ne : P.coeff m ≠ 0 := mem_support_iff.1 hm
  obtain ⟨Q, hQ⟩ : (P.coeff m)⁻¹ • P ∈ Set.range (MvPolynomial.map (algebraMap O K)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc ↦ ?_
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, O.div_mem_of_valuation_le (largest d (support_smul hd))⟩, div_eq_inv_mul ..⟩
  have one : Q.coeff m = 1 := Subtype.ext (by simpa [coeff_map, ne] using congr(($hQ).coeff m))
  exact ⟨P.coeff m, Q, fun zero ↦ by simpa [coeff_map, one] using congr(($zero).coeff m),
    by rw [hQ, ← smul_eq_C_mul, smul_inv_smul₀ ne]⟩
open MvPolynomial IsLocalRing in
theorem ValuationSubring.exists_map_residue_ne_zero_and_aeval_eq_zero {K A τ : Type*} [Field K]
    (O : ValuationSubring K) [CommRing A] [Algebra K A] [Algebra O A] [IsScalarTower O K A]
    {P : MvPolynomial τ K} (ne : P ≠ 0) {y : τ → A} (root : aeval y P = 0) :
    ∃ Q : MvPolynomial τ O, Q.map (residue O) ≠ 0 ∧ Q.support = P.support ∧ aeval y Q = 0 := by
  obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  have c_ne : c ≠ 0 := by simpa using left_ne_zero_of_mul ne
  exact ⟨Q, primitive, Finset.ext (by simp [coeff_map, c_ne]),
    by simpa [c_ne, aeval_map_algebraMap, ← Algebra.smul_def] using root⟩
open MvPolynomial IsLocalRing in
theorem ValuationSubring.maximum_principle {K τ : Type*} [Field K] (O : ValuationSubring K)
    (P : MvPolynomial τ K) :
    ∃ R : MvPolynomial τ (ResidueField O), R ≠ 0 ∧ R.totalDegree ≤ P.totalDegree ∧
      ∀ h : τ → O, eval (residue O ∘ h) R ≠ 0 →
        ∀ m, O.valuation (P.coeff m) ≤ O.valuation (eval (Subtype.val ∘ h) P) := by
  obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain rfl | c_ne := eq_or_ne c 0
  · exact ⟨1, by simp⟩
  refine ⟨Q.map (residue O), primitive, Finset.sup_mono ?support, fun h off m ↦ ?large⟩
  case support => exact (support_map_subset _ Q).trans fun m ↦ by simp [coeff_map, c_ne]
  have unit : O.valuation (eval h Q).1 = 1 := by
    rwa [← O.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, map_eval]
  have value : eval (Subtype.val ∘ h) (Q.map (algebraMap O K)) = eval h Q :=
    (map_eval (algebraMap O K) ..).symm
  calc _ = O.valuation c * O.valuation (Q.coeff m).1 := by simp [coeff_map]
    _ ≤ O.valuation c * O.valuation (eval h Q).1 := by grw [unit, O.valuation_le_one (Q.coeff m)]
    _ = _ := by rw [map_mul, eval_C, value, map_mul]
section Integral
open Polynomial
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {O : ValuationSubring L} {x : L}
theorem AddMonoidAlgebra.isIntegral_coeff_mul_coeff {M : Type*} [AddCommMonoid M] [UniqueSums M]
    {P Q : AddMonoidAlgebra L M} (integral : ∀ d, IsIntegral A ((P * Q).coeff d)) (a b : M) :
    IsIntegral A (P.coeff a * Q.coeff b) := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ V.mem_of_valuation_le_one _ ?_
  let norm := V.valuation.monoidGauss (1 : AddChar M _)
  have coeff_le (F d) : V.valuation (F.coeff d) ≤ norm F := by
    simpa using! V.valuation.le_supTerms 1 F d
  calc V.valuation (P.coeff a * Q.coeff b) ≤ norm P * norm Q := by grw [map_mul, coeff_le, coeff_le]
    _ = norm (P * Q) := (map_mul ..).symm
    _ ≤ 1 := Finset.sup_le fun d _ ↦ by simpa using hV.mem_of_isIntegral (integral d)
theorem IsAlgebraic.mem_localAt_integralClosure [IsDomain A] [IsBezout A] [FaithfulSMul A L]
    (algebraic : IsAlgebraic A x) (hA : O.IsOver A) (hx : x ∈ O) :
    x ∈ FunctionField.localAt (integralClosure A L) O := by
  obtain ⟨P₀, ne, root⟩ := algebraic
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid A) := inferInstance
  set P := P₀.primPart
  lift x to O using hx
  algebraize [(algebraMap A L).codRestrict O hA]
  have : IsScalarTower A O L := .of_algebraMap_eq' rfl
  replace root : aeval x P = 0 :=
    (aeval_algebraMap_eq_zero_iff ..).1 (aeval_primPart_eq_zero ne root)
  obtain ⟨Q, eq⟩ : X - C x ∣ P.map (algebraMap A O) :=
    dvd_iff_isRoot.2 ((eval_map_algebraMap ..).trans root)
  have top : Q.contentIdeal = ⊤ := contentIdeal_eq_top_of_contentIdeal_mul_eq_top <| by
    rw [mul_comm, ← eq, contentIdeal_map_eq_map_contentIdeal,
      (isPrimitive_iff_contentIdeal_eq_top _).1 P₀.isPrimitive_primPart, Ideal.map_top]
  obtain ⟨_, mem, unit⟩ : ∃ a ∈ Q.coeffs, O.valuation a = 1 :=
    O.valuation.exists_eq_one_of_mem_span O.valuation_le_one (top.ge (x := 1) trivial) (by simp)
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 mem
  let j := O.subtype
  have product (d) : IsIntegral A (((X - C x).map j * Q.map j).coeff d) := by
    rw [← Polynomial.map_mul, ← eq]
    simpa using! isIntegral_algebraMap
  have kronecker (i) : IsIntegral A (((X - C x).map j).coeff i * (Q.map j).coeff n) :=
    AddMonoidAlgebra.isIntegral_coeff_mul_coeff product i n
  exact ⟨Q.coeff n, by simpa [coeff_C] using! kronecker 1, unit,
    by simpa [mul_comm] using! (kronecker 0).neg⟩
end Integral
end

-- Lib.Valuation.Inertia.Basic
section
namespace ValuationSubring
variable {K Ω G : Type*} [Field K] [Field Ω] [Group G] [MulSemiringAction G Ω]
  (O : ValuationSubring Ω)
theorem map_eq_iff_valuation_sub_lt_one (π : O →+* K) [IsLocalHom π] {a b : O} :
    π a = π b ↔ O.valuation (a - b : Ω) < 1 := by
  simpa [sub_eq_zero] using (map_mem_nonunits_iff π (a - b)).trans (O.valuation_lt_one_iff _)
theorem residue_eq_iff_valuation_sub_lt_one {a b : O} :
    IsLocalRing.residue O a = IsLocalRing.residue O b ↔ O.valuation (a - b : Ω) < 1 :=
  O.map_eq_iff_valuation_sub_lt_one _
theorem charP_residueField {p : ℕ} (hp : p.Prime) (lt : O.valuation p < 1) :
    CharP (IsLocalRing.ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 <| by
    simpa using (O.residue_eq_zero_iff_valuation_lt_one p).2 lt
variable {O}
theorem map_mem_iff_of_valuation_sub_pow_lt_one {φ ψ : K →+* Ω} {q : ℕ} (hq : q ≠ 0)
    (congruent : ∀ x, ψ x ∈ O → O.valuation (φ x - ψ x ^ q) < 1) (x : K) :
    φ x ∈ O ↔ ψ x ∈ O := by
  have le : O.comap φ ≤ O.comap ψ := nonunits_le_nonunits.1 fun y hy ↦ by
    rw [mem_nonunits_iff, valuation_comap_lt_one_iff] at hy ⊢
    have pow_lt : O.valuation (ψ y ^ q) < 1 := by simpa using pow_lt_one₀ zero_le hy hq
    simpa using O.valuation.map_add_lt (congruent y (O.mem_of_valuation_le_one _ hy.le)) pow_lt
  refine ⟨@le x, fun hx ↦ ?_⟩
  simpa using O.add_mem _ _ (O.mem_of_valuation_le_one _ (congruent x hx).le) (pow_mem hx q)
variable (O) in
def IsFrobenius (p : ℕ) (σ : G) : Prop := ∀ a ∈ O, O.valuation (σ • a - a ^ p) < 1
open MulAction Pointwise
variable {p q : ℕ} {σ ρ ψ : G}
namespace IsFrobenius
variable [NeZero p] (hσ : O.IsFrobenius p σ)
include hσ
theorem smul_mem_iff (a : Ω) : σ • a ∈ O ↔ a ∈ O :=
  map_mem_iff_of_valuation_sub_pow_lt_one (φ := MulSemiringAction.toRingHom G Ω σ) (ψ := .id Ω)
    (NeZero.ne p) hσ a
theorem mem_stabilizer : σ ∈ stabilizer G (O : Set Ω) := mem_stabilizer_set.2 hσ.smul_mem_iff
omit [NeZero p] in
theorem mul [NeZero q] (hρ : O.IsFrobenius q ρ) : O.IsFrobenius (q * p) (σ * ρ) := fun a ha ↦ by
  have power : O.valuation ((ρ • a) ^ p - (a ^ q) ^ p) < 1 :=
    O.valuation.map_pow_sub_pow_lt (hρ a ha) (O.valuation_le_one ⟨_, pow_mem ha q⟩) p
  simpa [mul_smul, pow_mul] using O.valuation.map_add_lt (hσ _ ((hρ.smul_mem_iff a).2 ha)) power
theorem pow (m : ℕ) : O.IsFrobenius (p ^ m) (σ ^ m) := by
  induction m with
  | zero => simp [IsFrobenius]
  | succ m ih => simpa only [pow_succ' p, pow_succ σ] using ih.mul hσ
omit [NeZero p] in
theorem comap {H : Type*} [Group H] [MulSemiringAction H K] {τ : H} {f : K →+* Ω}
    (equivariant : ∀ a, f (τ • a) = σ • f a) : (O.comap f).IsFrobenius p τ := fun a ha ↦
  (O.valuation_comap_lt_one_iff f).2 (by simpa [equivariant] using hσ (f a) ha)
end IsFrobenius
def inertia (O : ValuationSubring Ω) (G : Type*) [Group G] [MulSemiringAction G Ω] :
    Subgroup G :=
  .ofDiv {σ | ∀ x ∈ O, O.valuation (σ • x - x) < 1} ⟨1, by simp⟩ fun σ hσ ρ hρ x hx ↦ by
    have frobenius : O.IsFrobenius 1 ρ := by simpa [IsFrobenius] using hρ
    have mem : ρ⁻¹ • x ∈ O := (frobenius.smul_mem_iff _).1 (by simpa)
    simpa [mul_smul] using O.valuation.map_sub_lt (hσ _ mem) (hρ _ mem)
theorem isFrobenius_one_iff : O.IsFrobenius 1 σ ↔ σ ∈ O.inertia G :=
  forall₂_congr fun a _ ↦ by rw [pow_one]
theorem smul_mem_iff_of_mem_inertia (hσ : σ ∈ O.inertia G) {x : Ω} : σ • x ∈ O ↔ x ∈ O :=
  (isFrobenius_one_iff.2 hσ).smul_mem_iff x
theorem inertia_le_stabilizer : O.inertia G ≤ stabilizer G (O : Set Ω) :=
  fun _ hσ ↦ (isFrobenius_one_iff.2 hσ).mem_stabilizer
theorem conj_mem_inertia (hσ : σ ∈ O.inertia G) (hψ : ψ ∈ stabilizer G (O : Set Ω)) :
    ψ⁻¹ * σ * ψ ∈ O.inertia G := by
  have same : O.comap (MulSemiringAction.toRingHom G Ω ψ) = O :=
    SetLike.ext (mem_stabilizer_set.1 hψ)
  rw [← isFrobenius_one_iff, ← same]
  exact (isFrobenius_one_iff.2 hσ).comap (by simp [mul_smul])
end ValuationSubring
end

-- Lib.Valuation.IntegralClosure.Domination
section
open MvPolynomial Set Submodule
variable {k K ι : Type*} [CommRing k] [Field K] [Algebra k K]
variable (k) in
def IsValuativelyDominated (a : K) (b : ι → K) : Prop :=
  ∀ O : ValuationSubring K, O.IsOver k → ∃ j, O.valuation a ≤ O.valuation (b j)
namespace IsValuativelyDominated
variable {a : K} {b : ι → K}
theorem exists_aeval_div_eq_one (h : IsValuativelyDominated k a b) (ha : a ≠ 0) :
    ∃ P : MvPolynomial ι k, constantCoeff P = 0 ∧ aeval (fun j ↦ b j / a) P = 1 := by
  let f : MvPolynomial ι k →+* K := (aeval fun j ↦ b j / a).toRingHom
  let I : Ideal f.range := (RingHom.ker constantCoeff).map f.rangeRestrict
  have top : I = ⊤ := by
    by_contra proper
    obtain ⟨O, le, small⟩ := I.image_subset_nonunits_valuationSubring proper
    obtain ⟨j, dominated⟩ := h O fun c ↦ le ⟨C c, by simp [f]⟩
    have lt : O.valuation (b j / a) < 1 :=
      small ⟨_, Ideal.mem_map_of_mem _ (constantCoeff_X k j), aeval_X ..⟩
    exact dominated.not_gt (by simpa [div_lt_one₀, zero_lt_iff, ha] using lt)
  obtain ⟨P, constant, one : f.rangeRestrict P = 1⟩ :=
    (Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective).1 (top.ge mem_top)
  exact ⟨P, constant, congr($one.1)⟩
theorem exists_isReduction (h : IsValuativelyDominated k a b) :
    ∃ t : Finset ι, ∀ W : Submodule k K, (∀ j ∈ t, b j ∈ W) → W.IsReduction ((k ∙ a) ⊔ W) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp [IsReduction.refl]
  obtain ⟨P, constant, one⟩ := h.exists_aeval_div_eq_one ne
  obtain ⟨t, P, rfl⟩ := P.exists_finset_rename
  rw [constantCoeff_rename, constantCoeff_eq] at constant
  let n := P.totalDegree
  let V := span k (range fun j : t ↦ b j / a)
  have one_mem : 1 ∈ V * (1 ⊔ V) ^ n := by
    rw [← one, aeval_rename, ← P.sum_homogeneousComponent, map_sum, Finset.sum_range_succ']
    refine add_mem (sum_mem fun d hd ↦ ?_) (by simp [constant])
    have le : V ^ (d + 1) ≤ V * (1 ⊔ V) ^ n := by
      rw [pow_succ']
      gcongr <;> simp [n, (Finset.mem_range.1 hd).le]
    exact le (mem_span_range_pow_iff.2 ⟨_, P.homogeneousComponent_isHomogeneous _, rfl⟩)
  refine ⟨t, fun W mem ↦ isReduction_sup (n := n) ?_⟩
  have scaled : (k ∙ a) * V ≤ W := by
    simpa [V, span_mul_span, span_le, subset_def, mul_div_cancel₀, ne] using mem
  calc (k ∙ a) ^ (n + 1) ≤ (k ∙ a) ^ (n + 1) * (V * (1 ⊔ V) ^ n) :=
        le_mul_of_one_le_right' (one_le.2 one_mem)
    _ = (k ∙ a) * V * ((k ∙ a) * (1 ⊔ V)) ^ n := by ring
    _ ≤ W * ((k ∙ a) ⊔ W) ^ n := by grw [Submodule.mul_sup, mul_one, scaled]
theorem isIntegral {R : Type*} [CommRing R] [Algebra k R] [Algebra R K] [IsScalarTower k R K]
    {b : ι → R} (h : IsValuativelyDominated k a fun j ↦ algebraMap R K (b j)) : IsIntegral R a := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun O hO ↦ ?_
  obtain ⟨j, le⟩ := h O (.of_tower hO k)
  exact O.mem_of_valuation_le le (hO (b j))
end IsValuativelyDominated
end

-- Lib.Valuation.Discrete.Order
section
theorem Valuation.eventually_pow_mul_le_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] (v : Valuation K Γ) {g : K} (lt : v g < 1)
    (f : K) : ∀ᶠ n : ℕ in Filter.atTop, v (g ^ n * f) ≤ 1 := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  obtain ⟨N, small⟩ := exists_pow_lt₀ lt (.mk0 (v f⁻¹) (by simpa))
  filter_upwards [Filter.eventually_ge_atTop N] with n le
  grw [map_mul, map_pow, pow_le_pow_right_of_le_one' lt.le le, small]
  simp [ne]
section
namespace FunctionField
end FunctionField
open FunctionField
open WithZero
variable {K : Type*} [Field K]
open Classical in
noncomputable def ValuationSubring.discreteValuation (O : ValuationSubring K) :
    Valuation K ℤᵐ⁰ :=
  if _ : IsDiscreteValuationRing O then (IsDiscreteValuationRing.maximalIdeal O).valuation K else 1
noncomputable abbrev FunctionField.ord (O : ValuationSubring K) (f : K) : ℤ := O.discreteValuation.ord f
variable {O : ValuationSubring K} {e : ℤ} {f g π : K}
variable (O) in
theorem ValuationSubring.isEquiv_discreteValuation [IsDiscreteValuationRing O] :
    O.discreteValuation.IsEquiv O.valuation := by
  rw [ValuationSubring.discreteValuation, dite_eq_left ‹_›]
  exact IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv O
theorem FunctionField.discreteValuation_le_one_iff [IsDiscreteValuationRing O] :
    O.discreteValuation f ≤ 1 ↔ f ∈ O :=
  O.isEquiv_discreteValuation.le_one_iff_le_one.trans (O.valuation_le_one_iff f)
theorem FunctionField.discreteValuation_le_one (hf : f ∈ O) : O.discreteValuation f ≤ 1 := by
  by_cases discrete : IsDiscreteValuationRing O
  · exact discreteValuation_le_one_iff.2 hf
  · simp [ValuationSubring.discreteValuation, discrete, Valuation.one_apply_le_one]
variable [IsDiscreteValuationRing O]
theorem FunctionField.ord_nonneg_iff : 0 ≤ ord O f ↔ f ∈ O :=
  (Valuation.ord_nonneg_iff _).trans discreteValuation_le_one_iff
theorem FunctionField.ord_eq_zero (unit : O.valuation f = 1) : ord O f = 0 := by
  simp [ord, Valuation.ord, O.isEquiv_discreteValuation.eq_one_iff_eq_one.2 unit]
theorem FunctionField.ord_pos_iff (hf : f ≠ 0) : 0 < ord O f ↔ O.valuation f < 1 :=
  (Valuation.ord_pos_iff _ hf).trans O.isEquiv_discreteValuation.lt_one_iff_lt_one
theorem FunctionField.valuation_lt_one_of_ord_eq_one (hπ : ord O π = 1) : O.valuation π < 1 :=
  (ord_pos_iff (Valuation.ne_zero_of_ord_eq_one hπ)).1 (by omega)
variable (O) in
theorem FunctionField.exists_ord_eq (n : ℤ) : ∃ g ≠ 0, ord O g = n := by
  let 𝔪 := IsDiscreteValuationRing.maximalIdeal O
  have adic : O.discreteValuation = 𝔪.valuation K := dite_eq_left ‹_›
  simp only [ord, adic]
  exact Valuation.exists_ord_eq (𝔪.valuation_surjective K) n
theorem Valuation.ord_valuationSubring {v : Valuation K ℤᵐ⁰} (hπ : v.ord π = 1) (f : K) :
    FunctionField.ord v.valuationSubring f = v.ord f := by
  have value : v π = exp (-1) := by
    rw [v.apply_eq_exp_neg_ord (v.ne_zero_of_ord_eq_one hπ), hπ]
  have : v.IsNontrivial := ⟨π, by simp [value]⟩
  set O := v.valuationSubring
  obtain ⟨ϖ, -, hϖ⟩ := FunctionField.exists_ord_eq O 1
  have equiv : O.discreteValuation.IsEquiv v :=
    O.isEquiv_discreteValuation.trans v.isEquiv_valuation_valuationSubring.symm
  rw [FunctionField.ord, equiv.eq_of_ord_eq_one hϖ hπ]
theorem FunctionField.div_mem_iff_ord_le (hg : g ≠ 0) : f / g ∈ O ↔ (f ≠ 0 → ord O g ≤ ord O f) := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · simp [← ord_nonneg_iff, Valuation.ord_div, hf, hg]
theorem FunctionField.valuation_div_lt_one_iff (hg : g ≠ 0) :
    O.valuation (f / g) < 1 ↔ (f ≠ 0 → ord O g < ord O f) := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · simp [← ord_pos_iff, Valuation.ord_div, hf, hg, -map_div₀]
theorem FunctionField.zpow_mul_mem_iff (hπ : ord O π = 1) : π ^ e * f ∈ O ↔ (f ≠ 0 → -ord O f ≤ e) := by
  simpa [hπ, mul_comm, neg_le] using
    div_mem_iff_ord_le (O := O) (f := f) (zpow_ne_zero (-e) (Valuation.ne_zero_of_ord_eq_one hπ))
theorem FunctionField.eventually_pow_mul_mem (hg : O.valuation g < 1) (f : K) :
    ∀ᶠ n : ℕ in Filter.atTop, g ^ n * f ∈ O := by
  simpa only [discreteValuation_le_one_iff] using O.discreteValuation.eventually_pow_mul_le_one
    (O.isEquiv_discreteValuation.lt_one_iff_lt_one.2 hg) f
theorem FunctionField.exists_smul_eq_of_isOver_imp {F : Type*} [Field F] [Algebra F K] (hf : O.IsOver F → f ∈ O) :
    ∃ s : F, ∃ c ∈ O, s • c = f := by
  by_cases base : O.IsOver F
  · exact ⟨1, f, hf base, one_smul F f⟩
  obtain ⟨s, pole⟩ := not_forall.1 base
  have ne : algebraMap F K s ≠ 0 := (ne_of_mem_of_not_mem O.zero_mem pole).symm
  obtain ⟨j, regular⟩ := (eventually_pow_mul_mem (O.inv_mem_nonunits_iff.2 (.inr pole)) f).exists
  exact ⟨s ^ j, _, regular, by simp [Algebra.smul_def, ne]⟩
end
end

-- Lib.Curve.Defs
section
open IntermediateField Module WithZero
open scoped TensorProduct
noncomputable section
namespace Curve
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
structure IsSeparating (t : K) : Prop where
  transcendental : Transcendental k t
  finite : FiniteDimensional k⟮t⟯ K
  separable : Algebra.IsSeparable k⟮t⟯ K
variable (K) in
class IsFunctionField : Prop where
  exists_isSeparating : ∃ t : K, IsSeparating k t
variable (K) in
def Place := {v : Valuation K ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k K a) = 1}
namespace Place
variable {k} (P : Place k K)
abbrev ord (f : K) : ℤ := P.1.ord f
def ring : ValuationSubring K := P.1.valuationSubring
instance : P.1.IsTrivialOn k where
  eq_one := P.2.2
theorem algebraMap_mem_ring (a : k) : algebraMap k K a ∈ P.ring :=
  Valuation.IsTrivialOn.valuation_algebraMap_le_one P.1 a
theorem valuation_smul_le (a : k) (f : K) : P.1 (a • f) ≤ P.1 f := by
  rw [Algebra.smul_def, map_mul]
  exact mul_le_of_le_one_left' (P.algebraMap_mem_ring a)
instance : Algebra k P.ring := (ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring).algebra
instance : IsScalarTower k P.ring K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
abbrev ResidueField : Type _ := IsLocalRing.ResidueField P.ring
def deg : ℕ := finrank k P.ResidueField
def uniformizer : K := (P.2.1 (exp (-1))).choose
def value : K →ₗ[k] k :=
  (Algebra.linearMap k P.ResidueField).leftInverse ∘ₗ
    (IsScalarTower.toAlgHom k P.ring P.ResidueField).toLinearMap ∘ₗ
      (IsScalarTower.toAlgHom k P.ring K).toLinearMap.leftInverse
def affineRing : Subalgebra k K where
  carrier := {f | ∀ Q ≠ P, Q.1 f ≤ 1}
  mul_mem' hf hg Q ne := Q.ring.mul_mem _ _ (hf Q ne) (hg Q ne); add_mem' hf hg Q ne := Q.1.map_add_le (hf Q ne) (hg Q ne)
  algebraMap_mem' a Q _ := Q.algebraMap_mem_ring a
end Place
variable (K) in
abbrev Divisor := Place k K →₀ ℤ
namespace Divisor
variable {k}
def deg : Divisor k K →+ ℤ := Finsupp.weight fun P ↦ (P.deg : ℤ)
def sections (D : Divisor k K) : Submodule k K where
  carrier := {f | ∀ P : Place k K, P.1 f ≤ exp (D P)}; add_mem' hf hg P := P.1.map_add_le (hf P) (hg P)
  zero_mem' P := by simp
  smul_mem' a f hf P := (P.valuation_smul_le a f).trans (hf P)
def ell (D : Divisor k K) : ℕ := finrank k D.sections
end Divisor
def div (f : K) : Divisor k K := ∑ᶠ P, .single P (P.ord f)
def poles (f : K) : Divisor k K := (div k f)⁻
abbrev diff (f : K) : Ω[K⁄k] := KaehlerDifferential.D k K f
def formRatio {k : Type*} [Field k] [Algebra k K] (ω η : Ω[K⁄k]) : K :=
  (LinearMap.toSpanSingleton K _ η).leftInverse ω
variable {k} in
def dualVectorField (η : Ω[K⁄k]) : Derivation k K K :=
  (LinearMap.toSpanSingleton K _ η).leftInverse.compDer (KaehlerDifferential.D k K)
def derivation (t : K) : Derivation k K K := dualVectorField (diff k t)
variable (K) in
def regularForms : Submodule k Ω[K⁄k] := ⨅ P : Place k K, formsOn k (P.ring : Set K)
variable (K) in
def genus : ℕ := finrank k (regularForms k K)
variable {k} in
def Place.ordForm (P : Place k K) (ω : Ω[K⁄k]) : ℤ := P.ord (formRatio ω (diff k P.uniformizer))
variable {k} in
def divForm (ω : Ω[K⁄k]) : Divisor k K := ∑ᶠ P, .single P (P.ordForm ω)
end Curve
end
end

-- Lib.CommAlg.Localization.Specialization
section
open MvPolynomial
def SpecializesOver (R : Type*) {K L σ : Type*} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] (x : σ → K) (y : σ → L) : Prop :=
  ∀ q : MvPolynomial σ R, aeval x q = 0 → aeval y q = 0
section
namespace SpecializesOver
end SpecializesOver
open SpecializesOver
variable {R K L M σ τ : Type*} [CommRing R] [CommRing K] [CommRing L] [CommRing M]
  [Algebra R K] [Algebra R L] [Algebra R M] {x : σ → K} {y : σ → L} {z : σ → M}
theorem SpecializesOver.refl (x : σ → K) : SpecializesOver R x x := fun _ hq => hq
theorem SpecializesOver.trans (hxy : SpecializesOver R x y) (hyz : SpecializesOver R y z) :
    SpecializesOver R x z := fun q hq => hyz q (hxy q hq)
theorem SpecializesOver.comp (hxy : SpecializesOver R x y) (e : τ → σ) : SpecializesOver R (x ∘ e) (y ∘ e) := by
  intro q
  simpa only [aeval_rename] using hxy (rename e q)
theorem SpecializesOver.aeval (hxy : SpecializesOver R x y) (p : τ → MvPolynomial σ R) :
    SpecializesOver R (fun t => aeval x (p t)) fun t => aeval y (p t) := by
  intro q
  simpa only [aeval_bind₁] using hxy (bind₁ p q)
theorem SpecializesOver.apply_eq_algebraMap (hxy : SpecializesOver R x y) {i : σ} {c : R}
    (hx : x i = algebraMap R K c) : y i = algebraMap R L c := by
  have root : MvPolynomial.aeval y (X i - C c) = 0 := hxy _ (by simp [hx])
  simpa [sub_eq_zero] using root
theorem SpecializesOver.algHom_comp (x : σ → K) (f : K →ₐ[R] L) : SpecializesOver R x (f ∘ x) := by
  intro q hq
  rw [Function.comp_def, ← comp_aeval_apply, hq, map_zero]
theorem SpecializesOver.of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    SpecializesOver R (f ∘ x) x := by
  intro q hq
  rwa [Function.comp_def, ← comp_aeval_apply, map_eq_zero_iff f hf] at hq
theorem MvPolynomial.ker_aeval_comp (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    RingHom.ker (MvPolynomial.aeval (R := R) (f ∘ x)) = RingHom.ker (MvPolynomial.aeval x) :=
  le_antisymm (of_injective x f hf) (algHom_comp x f)
theorem SpecializesOver.comp_of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) (g : K →ₐ[R] M) :
    SpecializesOver R (f ∘ x) (g ∘ x) :=
  (of_injective x f hf).trans (algHom_comp x g)
theorem SpecializesOver.restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S K] [Algebra S L]
    [IsScalarTower S R K] [IsScalarTower S R L] (hxy : SpecializesOver R x y) :
    SpecializesOver S x y := by
  intro q
  simpa only [aeval_map_algebraMap] using hxy (map (algebraMap S R) q)
theorem SpecializesOver.exists_algHom (hxy : SpecializesOver R x y) :
    ∃ φ : Algebra.adjoin R (Set.range x) →ₐ[R] L,
      ∀ i, φ ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = y i := by
  let π := (MvPolynomial.aeval (R := R) x).rangeRestrict
  have hπ : Function.Surjective π := AlgHom.rangeRestrict_surjective _
  let φ := π.liftOfSurjective hπ (MvPolynomial.aeval y) fun q hq ↦ hxy q (congrArg Subtype.val hq)
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_range_eq_range_aeval R x).le), fun i ↦ ?_⟩
  calc φ _ = φ (π (X i)) := congrArg φ (Subtype.ext (aeval_X x i).symm)
    _ = y i := (AlgHom.liftOfSurjective_apply ..).trans (aeval_X y i)
theorem SpecializesOver.algebraicIndependent (hxy : SpecializesOver R x y) (hy : AlgebraicIndependent R y) :
    AlgebraicIndependent R x :=
  algebraicIndependent_iff.2 fun q hq => hy.eq_zero_of_aeval_eq_zero q (hxy q hq)
theorem SpecializesOver.of_int [Algebra ℚ K] [Algebra ℚ L] (hxy : SpecializesOver ℤ x y) :
    SpecializesOver ℚ x y := by
  intro q hq
  obtain ⟨n, hn, p, clear⟩ := q.exists_map_eq_smul (nonZeroDivisors ℤ)
  have at_y : MvPolynomial.aeval y p = 0 :=
    hxy p (by rw [← aeval_map_algebraMap ℚ, clear, map_zsmul, hq, smul_zero])
  rw [← aeval_map_algebraMap ℚ, clear, map_zsmul, ← algebraMap_smul ℚ] at at_y
  exact (IsLocalization.map_units ℚ ⟨n, hn⟩).smul_eq_zero.1 at_y
theorem RingHom.map_aeval {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Subsingleton (R →+* B)] (φ : A →+* B) (x : τ → A) (P : MvPolynomial τ R) :
    φ (MvPolynomial.aeval x P) = MvPolynomial.aeval (φ ∘ x) P :=
  have commutes : φ.comp (algebraMap R A) = algebraMap R B := Subsingleton.elim ..
  P.comp_aeval_apply x ⟨φ, fun r ↦ congr($commutes r)⟩
end
end

-- Lib.CommAlg.Complete.Approximation
section
open Finset Matrix
theorem IsPrecomplete.exists_limit_of_succ_sub_mem_pow {A : Type*} [CommRing A] {I : Ideal A}
    [IsPrecomplete I A] {z : ℕ → A} (hz : ∀ n : ℕ, z (n + 1) - z n ∈ I ^ (n + 1)) :
    ∃ l, ∀ n : ℕ, l - z n ∈ I ^ (n + 1) := by
  have smodEq_iff {x y : A} {n : ℕ} : x ≡ y [SMOD I ^ n • (⊤ : Ideal A)] ↔ y - x ∈ I ^ n := by
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨l, limit⟩ := IsPrecomplete.prec' z <| (AdicCompletion.isAdicCauchy_iff I A z).2
    fun n ↦ smodEq_iff.2 (Ideal.pow_le_pow_right n.le_succ (hz n))
  simp only [smodEq_iff] at limit
  exact ⟨l, fun n ↦ by simpa using add_mem (limit (n + 1)) (hz n)⟩
theorem IsAdicComplete.exists_isFixedPt_ideal {R ι : Type*} [CommRing R] {I : Ideal R}
    [IsAdicComplete I R] {T : (ι → I) → ι → I}
    (contracts : ∀ x x' (m : ℕ), (∀ i, (x' i - x i).1 ∈ I ^ m) →
      ∀ i, (T x' i - T x i).1 ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  let x (m : ℕ) : ι → I := m.rec 0 fun _ ↦ T
  have cauchy (m : ℕ) : ∀ i, (x (m + 1) i - x m i).1 ∈ I ^ (m + 1) :=
    m.rec (by simp [x]) fun _ ↦ contracts _ _ _
  choose l limit using fun i ↦
    IsPrecomplete.exists_limit_of_succ_sub_mem_pow (z := fun m : ℕ ↦ (x m i).1) (cauchy · i)
  lift l to ι → I using fun i ↦ by simpa [x] using limit i 0
  have close (m : ℕ) (i) : (T l i - l i).1 ∈ I ^ (m + 2) := by
    simpa [x] using sub_mem (contracts (x m) l _ (limit · m) i) (limit i (m + 1))
  exact ⟨l, Subtype.val_injective.comp_left <| IsHausdorff.StrictMono.funext' I
    (strictMono_id.add_const 2) fun m i ↦ Ideal.Quotient.eq.2 (close m i)⟩
theorem IsAdicComplete.exists_isFixedPt {R ι : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] {T : (ι → R) → ι → R} (contracts : ∀ x x' (m : ℕ),
      (∀ i, x' i - x i ∈ I ^ m) → ∀ i, T x' i - T x i ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  let S (x : ι → I) (i) : I :=
    ⟨T (T 0 + (↑) ∘ x) i - T 0 i, by simpa using contracts _ _ 0 (by simp) i⟩
  obtain ⟨x, fixed⟩ : ∃ x, S x = x := exists_isFixedPt_ideal fun _ _ m near i ↦ by
    simpa [S] using contracts _ _ m (by simpa using near) i
  exact ⟨T 0 + (↑) ∘ x, funext fun i ↦ eq_add_of_sub_eq' congr(($fixed i).1)⟩
variable {R S : Type} [CommRing R] [CommRing S] {I : Ideal R} {n : ℕ}
  {M N : Matrix (Fin n) (Fin n) R}
namespace Matrix
theorem map_eq_iff_sub_mem_ker {π : R →+* S} :
    M.map π = N.map π ↔ M - N ∈ (RingHom.ker π).matrix (Fin n) := by
  simp [← Matrix.ext_iff, sub_eq_zero]
theorem map_mk_eq_iff :
    M.map (Ideal.Quotient.mk I) = N.map (Ideal.Quotient.mk I) ↔ M - N ∈ I.matrix (Fin n) := by
  rw [map_eq_iff_sub_mem_ker, Ideal.mk_ker]
theorem isUnit_of_sub_mem (le : I ≤ Ring.jacobson R) {κ : GL (Fin n) R}
    (congruent : M - κ.1 ∈ I.matrix (Fin n)) : IsUnit M :=
  have := isLocalHom_of_le_jacobson le
  isUnit_of_map (Ideal.Quotient.mk I) ((map_mk_eq_iff.2 congruent).symm.subst (κ.map _).isUnit)
end Matrix
theorem Ideal.exists_forall_sub_mem_matrix_pow (I : Ideal R) [IsAdicComplete I R]
    {u : ℕ → GL (Fin n) R}
    (cauchy : ∀ m : ℕ, (u (m + 1)).1 - (u m).1 ∈ (I ^ (m + 1)).matrix (Fin n)) :
    ∃ g : GL (Fin n) R, ∀ m : ℕ, g.1 - (u m).1 ∈ (I ^ (m + 1)).matrix (Fin n) := by
  choose M limit using fun i j ↦
    IsPrecomplete.exists_limit_of_succ_sub_mem_pow (z := (u · i j)) (cauchy · i j)
  have unit : IsUnit (of M) := isUnit_of_sub_mem (IsAdicComplete.le_jacobson I) (κ := u 0)
    fun i j ↦ by simpa using limit i j 0
  exact ⟨unit.unit, fun m i j ↦ limit i j m⟩
end

-- Lib.CommAlg.Complete.Lifting
section
namespace RingHom
variable {R A S B : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing B] {f : R →+* A}
theorem FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified := by
  algebraize [f]
  exact inferInstanceAs (Algebra.FormallyUnramified R A)
theorem FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth := by
  algebraize [f]
  exact inferInstanceAs (Algebra.FormallySmooth R A)
theorem FormallyUnramified.ext_of_isHausdorff (hf : f.FormallyUnramified) {I : Ideal S}
    [separated : IsHausdorff I S] {g g' : A →+* S} (base : g.comp f = g'.comp f)
    (reduction : ∀ a, g a - g' a ∈ I) : g = g' := by
  algebraize [f, g.comp f]
  have eq : (⟨g, fun _ ↦ rfl⟩ : A →ₐ[R] S) = ⟨g', fun r ↦ congr($base.symm r)⟩ :=
    Algebra.FormallyUnramified.ext_of_iInf I (by simpa using separated.iInf_pow_smul)
      fun a ↦ Ideal.Quotient.eq.2 (reduction a)
  exact congrArg AlgHom.toRingHom eq
theorem FormallySmooth.exists_lift_of_isAdicComplete (hf : f.FormallySmooth) {π : S →+* B}
    (surjective : Function.Surjective π) [IsAdicComplete (ker π) S] (α : R →+* S) (x : A →+* B)
    (commutes : x.comp f = π.comp α) : ∃ g : A →+* S, g.comp f = α ∧ π.comp g = x := by
  algebraize [f, α]
  let e := quotientKerEquivOfSurjective surjective
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R)
    (I := ker π) ⟨e.symm.toRingHom.comp x, fun r ↦ e.symm_apply_eq.2 congr($commutes r)⟩
  exact ⟨g, g.comp_algebraMap, ext fun a ↦ e.eq_symm_apply.1 congr($hg a)⟩
open MvPowerSeries in
theorem FormallySmooth.exists_taylor_expansion {σ : Type*} [Fintype σ] [Algebra R A] [Algebra R B]
    {y : σ → A} (smooth : (MvPolynomial.aeval (R := R) y).toRingHom.FormallySmooth)
    (χ : A →ₐ[R] B) :
    ∃ τ : A →ₐ[R] MvPowerSeries σ B, (∀ i, τ (y i) = C (χ (y i)) + X i) ∧
      ∀ a, constantCoeff (τ a) = χ a := by
  let α : MvPolynomial σ R →ₐ[R] MvPowerSeries σ B := MvPolynomial.aeval fun i ↦ C (χ (y i)) + X i
  obtain ⟨τ, lifts : τ.comp (MvPolynomial.aeval y).toRingHom = α.toRingHom, reduces⟩ :=
    smooth.exists_lift_of_isAdicComplete (π := constantCoeff) (⟨C ·, rfl⟩) α.toRingHom χ.toRingHom
      (by ext <;> simp [α, MvPowerSeries.algebraMap_apply])
  refine ⟨⟨τ, fun c ↦ ?_⟩, fun i ↦ ?_, RingHom.congr_fun reduces⟩
  · simpa using RingHom.congr_fun lifts (.C c)
  · simpa [α] using RingHom.congr_fun lifts (.X i)
end RingHom
end

-- Lib.Growth.Scale
section
theorem Nat.iterate_le_apply_add_mul {f u : ℕ → ℕ} {c s a : ℕ}
    (hf : ∀ s, ∀ x ≤ u s, f x ≤ u (s + c)) (ha : a ≤ u s) (k : ℕ) :
    f^[k] a ≤ u (s + c * k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply', mul_add_one, ← add_assoc]
    exact hf _ _ ih
structure GrowthScale where
  dim : ℕ → ℕ
  size : ℕ → ℕ
  two_le_dim (s : ℕ) : 2 ≤ dim s
  dim_le_size (s : ℕ) : dim s ≤ size s
  two_mul_dim_le (s : ℕ) : 2 * dim s ≤ dim (s + 1)
  size_pow_dim_le (s : ℕ) : size s ^ dim s ≤ size (s + 1)
namespace GrowthScale
instance : CoeFun GrowthScale fun _ => ℕ → ℕ := ⟨size⟩
def Absorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ s → f x ≤ σ.dim (s + 1)
def DimAbsorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ.dim s → f x ≤ σ.dim (s + 1)
variable {σ : GrowthScale} {s t a b : ℕ} {f g : ℕ → ℕ}
theorem dim_mono (σ : GrowthScale) : Monotone σ.dim :=
  monotone_nat_of_le_succ fun s => by linarith [σ.two_mul_dim_le s]
theorem two_le (σ : GrowthScale) (s : ℕ) : 2 ≤ σ s := (σ.two_le_dim s).trans (σ.dim_le_size s)
theorem one_le (σ : GrowthScale) (s : ℕ) : 1 ≤ σ s := one_le_two.trans (σ.two_le s)
instance (σ : GrowthScale) (s : ℕ) : NeZero (σ s) := ⟨ne_of_gt (σ.one_le s)⟩
theorem pow_le_size_succ_of_le_dim (ha : a ≤ σ s) (hb : b ≤ σ.dim s) : a ^ b ≤ σ (s + 1) :=
  (pow_le_pow ha (σ.one_le s) hb).trans (σ.size_pow_dim_le s)
theorem mul_self_le (σ : GrowthScale) (s : ℕ) : σ s * σ s ≤ σ (s + 1) :=
  sq (σ s) ▸ pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s)
theorem strictMono (σ : GrowthScale) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun s => (Nat.lt_mul_self_iff.2 (σ.two_le s)).trans_le (σ.mul_self_le s)
theorem mono (σ : GrowthScale) : Monotone σ := σ.strictMono.monotone
theorem two_pow_mul_le_dim (ha : a ≤ σ.dim s) (k : ℕ) : 2 ^ k * a ≤ σ.dim (s + k) := by
  simpa using Nat.iterate_le_apply_add_mul (f := (2 * ·))
    (fun s _ hx => (Nat.mul_le_mul_left 2 hx).trans (σ.two_mul_dim_le s)) ha k
theorem two_pow_le_dim (σ : GrowthScale) (s : ℕ) : 2 ^ (s + 1) ≤ σ.dim s := by
  simpa [pow_succ] using two_pow_mul_le_dim (σ.two_le_dim 0) s
theorem le_dim_of_le_add_two (ha : a ≤ s + 2) : a ≤ σ.dim s :=
  ha.trans (Nat.lt_two_pow_self.trans_le (σ.two_pow_le_dim s))
theorem le_dim_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) (hk : k ≤ s + 1) : a ≤ σ.dim s :=
  ha.trans ((Nat.pow_le_pow_right two_pos hk).trans (σ.two_pow_le_dim s))
theorem le_dim_add_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) : a ≤ σ.dim (s + k) :=
  le_dim_of_le_two_pow ha (by omega)
theorem le_two_pow_of_le (ha : a ≤ σ s) : a ≤ 2 ^ σ s := ha.trans Nat.lt_two_pow_self.le
theorem le_size_of_level_le (ha : a ≤ σ s) (hst : s ≤ t) : a ≤ σ t := ha.trans (σ.mono hst)
theorem le_dim_of_level_le (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ.dim t :=
  ha.trans (σ.dim_mono hst)
theorem le_size_of_le_dim (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ t :=
  le_size_of_level_le (ha.trans (σ.dim_le_size s)) hst
theorem add_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a + b ≤ σ (s + 1) := by
  nlinarith [σ.mul_self_le s, σ.two_le s]
theorem mul_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a * b ≤ σ (s + 1) :=
  (Nat.mul_le_mul ha hb).trans (σ.mul_self_le s)
theorem exists_lt_two_pow_le (σ : GrowthScale) (s : ℕ) :
    ∃ m : ℕ, σ s < 2 ^ m ∧ 2 ^ m ≤ σ (s + 1) :=
  have ⟨m, le, lt⟩ := exists_nat_pow_near (σ.one_le s) one_lt_two
  ⟨m + 1, lt, mul_le le (σ.two_le s)⟩
theorem factorial_le (ha : a ≤ σ.dim s) : a.factorial ≤ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_size_succ_of_le_dim (le_size_of_le_dim ha le_rfl) ha)
theorem sum_le {ι : Type*} {I : Finset ι} {u : ι → ℕ} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, u i ≤ σ s) : ∑ i ∈ I, u i ≤ σ (s + 1) :=
  (Finset.sum_le_card_nsmul I u _ hu).trans (mul_le hI le_rfl)
theorem encard_biUnion_le {ι α : Type*} {I : Set ι} {A : ι → Set α} (hI : I.encard ≤ σ s)
    (hA : ∀ i ∈ I, (A i).encard ≤ σ t) (hst : s ≤ t) : (⋃ i ∈ I, A i).encard ≤ σ (t + 1) := by
  lift I to Finset ι using Set.finite_of_encard_le_coe hI
  have card_le : I.card ≤ σ t := le_size_of_level_le (by simpa using hI) hst
  calc (⋃ i ∈ I, A i).encard ≤ ∑ i ∈ I, (A i).encard := I.set_encard_biUnion_le A
    _ ≤ I.card * σ t := by simpa using Finset.sum_le_card_nsmul I _ _ hA
    _ ≤ σ (t + 1) := mod_cast mul_le card_le le_rfl
theorem add_le_dim (ha : a ≤ σ.dim s) (hb : b ≤ σ.dim s) : a + b ≤ σ.dim (s + 1) := by
  linarith [σ.two_mul_dim_le s]
section Real
variable {x y : ℝ}
theorem cast_le (ha : a ≤ σ s) : (a : ℝ) ≤ σ s := Nat.cast_le.2 ha
theorem ofNat_le [a.AtLeastTwo] (ha : a ≤ σ s) : (ofNat(a) : ℝ) ≤ σ s := cast_le ha
theorem one_le_cast (σ : GrowthScale) (s : ℕ) : (1 : ℝ) ≤ σ s :=
  Nat.one_le_cast.2 (σ.one_le s)
theorem cast_pos (σ : GrowthScale) (s : ℕ) : (0 : ℝ) < σ s := one_pos.trans_le (σ.one_le_cast s)
theorem eventually_le (σ : GrowthScale) (x : ℝ) : ∀ᶠ s in Filter.atTop, x ≤ σ s :=
  (tendsto_natCast_atTop_atTop.comp σ.strictMono.tendsto_atTop).eventually_ge_atTop x
theorem le_cast_size_of_level_le (hx : x ≤ σ s) (hst : s ≤ t) : x ≤ σ t :=
  hx.trans (cast_le (σ.mono hst))
theorem add_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) : x + y ≤ σ (s + 1) :=
  (add_le_add hx hy).trans (mod_cast add_le le_rfl le_rfl)
theorem mul_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) (nonneg : 0 ≤ y) : x * y ≤ σ (s + 1) :=
  (mul_le_mul hx hy nonneg (Nat.cast_nonneg _)).trans (mod_cast σ.mul_self_le s)
theorem pow_le_cast (hx : x ≤ σ s) (hb : b ≤ σ.dim s) (nonneg : 0 ≤ x) : x ^ b ≤ σ (s + 1) :=
  (pow_le_pow_left₀ nonneg hx b).trans (mod_cast pow_le_size_succ_of_le_dim le_rfl hb)
theorem mul_mul_le (σ : GrowthScale) {r : ℕ} (nonneg : 0 ≤ y) (lt : max s t < r) :
    σ s * (σ t * y) ≤ σ r * y := by
  have level : σ s * σ t ≤ σ r :=
    le_size_of_level_le (mul_le (σ.mono (le_max_left s t)) (σ.mono (le_max_right s t))) lt
  rw [← mul_assoc]
  gcongr
  exact mod_cast level
theorem sum_le_size_mul_of_card_le {ι : Type*} [Fintype ι] {f : ι → ℝ} (card : Fintype.card ι ≤ σ s)
    (nonneg : 0 ≤ y) (hf : ∀ i, f i ≤ y) : ∑ i, f i ≤ σ s * y :=
  calc ∑ i, f i ≤ Fintype.card ι * y := by
        simpa using Finset.univ.sum_le_card_nsmul f y fun i _ => hf i
    _ ≤ σ s * y := by gcongr
theorem mul_inv_le_inv (le : x * σ s ≤ σ t) : x * (σ t : ℝ)⁻¹ ≤ (σ s : ℝ)⁻¹ := by
  rwa [mul_inv_le_iff₀ (σ.cast_pos t), le_inv_mul_iff₀' (σ.cast_pos s)]
theorem mul_div_le (σ : GrowthScale) {a b : ℕ} {x H : ℝ} (nonneg : 0 ≤ H) (hx : x ≤ σ a)
    (lt : a < b) : x * (H / σ b) ≤ H / σ a := by
  have le :=
    σ.mul_inv_le_inv (σ.le_cast_size_of_level_le (σ.mul_le_cast hx le_rfl (Nat.cast_nonneg _)) lt)
  grw [div_eq_mul_inv, mul_left_comm, le, div_eq_mul_inv]
theorem inv_le_one (σ : GrowthScale) (s : ℕ) : (σ s : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (σ.one_le_cast s)
theorem log_natCast_le (ha : a ≤ 2 ^ σ s) : Real.log a ≤ σ s := by
  calc Real.log a ≤ Real.log (2 ^ σ s) := mod_cast Real.log_natCast_le_log_natCast ha
    _ = σ s * Real.log 2 := Real.log_pow _ _
    _ ≤ σ s := mul_le_of_le_one_right (Nat.cast_nonneg _) Real.log_two_le_one
end Real
theorem Absorbs.mono (hσ : σ.Absorbs g) (hfg : f ≤ g) : σ.Absorbs f :=
  fun s x hx => (hfg x).trans (hσ s x hx)
theorem Absorbs.dimAbsorbs (hσ : σ.Absorbs f) : σ.DimAbsorbs f :=
  fun s x hx => hσ s x (hx.trans (σ.dim_le_size s))
theorem Absorbs.iterate_le (hσ : σ.Absorbs f) (ha : a ≤ σ s) (k : ℕ) : f^[k] a ≤ σ (s + k) := by
  simpa using Nat.iterate_le_apply_add_mul (fun s x hx => le_size_of_le_dim (hσ s x hx) le_rfl) ha k
theorem Absorbs.le_dim_succ_of_le_size (hσ : σ.Absorbs id) (ha : a ≤ σ s) : a ≤ σ.dim (s + 1) :=
  hσ s a ha
theorem Absorbs.le_of_le_two_pow (hσ : σ.Absorbs id) (ha : a ≤ 2 ^ σ s) : a ≤ σ (s + 2) :=
  ha.trans (pow_le_size_succ_of_le_dim (σ.two_le _) (hσ.le_dim_succ_of_le_size le_rfl))
theorem DimAbsorbs.mul_le_dim_add_two (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a * b ≤ σ.dim (s + 2) :=
  calc a * b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm
    _ ≤ σ.dim (s + 2) := hσ (s + 1) _ (add_le_dim ha hb)
theorem DimAbsorbs.pow_le_dim_add_three (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a ^ b ≤ σ.dim (s + 3) :=
  (a.pow_le_two_pow_mul b).trans (hσ _ _ (hσ.mul_le_dim_add_two ha hb))
def polySameDim (σ : GrowthScale) (X : ℕ) : GrowthScale where
  dim := σ.dim
  size s := (X + σ.dim 0) ^ σ.dim s ^ s
  two_le_dim := σ.two_le_dim
  dim_le_size
    | 0 => by simp
    | s + 1 => (Nat.le_self_pow s.succ_ne_zero _).trans
      (Nat.lt_pow_self (le_add_left (σ.two_le_dim 0))).le
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_succ]
    gcongr <;> linarith [σ.two_le_dim 0, σ.two_mul_dim_le s]
theorem le_polySameDim (σ : GrowthScale) (X s : ℕ) : X ≤ σ.polySameDim X s :=
  le_size_of_level_le (s := 0) (by simp [polySameDim]) s.zero_le
theorem DimAbsorbs.polySameDim (hσ : σ.DimAbsorbs f) (X : ℕ) : (σ.polySameDim X).DimAbsorbs f := hσ
theorem polySameDim_le_pow (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.polySameDim X s ≤ X ^ σ.dim s ^ (s + 1) := by
  have base_le : X + σ.dim 0 ≤ X ^ σ.dim s := by
    grw [σ.dim_mono s.zero_le, Nat.add_le_mul hX (σ.two_le_dim s), Nat.mul_le_pow (by omega)]
  rw [pow_succ', pow_mul]
  exact Nat.pow_le_pow_left base_le _
theorem polySameDim_le_pow_size (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.polySameDim X s ≤ X ^ σ (s + 2) :=
  have exponent_le : σ.dim s ^ (s + 1) ≤ σ (s + 2) :=
    pow_le_size_succ_of_le_dim (le_size_of_le_dim le_rfl s.le_succ)
      (le_dim_of_le_add_two (by omega))
  (σ.polySameDim_le_pow hX s).trans (Nat.pow_le_pow_right (by omega) exponent_le)
def slowest : GrowthScale where
  dim s := 2 ^ (s + 1)
  size s := 2 ^ 2 ^ ((s + 1) * s)
  two_le_dim s := Nat.le_self_pow s.succ_ne_zero 2
  dim_le_size s := Nat.pow_le_pow_right two_pos (by nlinarith [((s + 1) * s).lt_two_pow_self])
  two_mul_dim_le s := (pow_succ' ..).ge
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_add]
    gcongr
    nlinarith
theorem slowest_apply (s : ℕ) : slowest s = 2 ^ 2 ^ ((s + 1) * s) := rfl
theorem slowest_polySameDim_le_pow {X m : ℕ} (hm : s + 1 ≤ m) :
    slowest.polySameDim X s ≤ (X + 2) ^ 2 ^ m ^ 2 := by
  dsimp [polySameDim, slowest]
  rw [← pow_mul]
  gcongr
  nlinarith
theorem slowest_le_pow {m : ℕ} (hm : s + 1 ≤ m) : slowest s ≤ 2 ^ 2 ^ m ^ 2 := by
  simpa [polySameDim, slowest, pow_mul] using slowest_polySameDim_le_pow (X := 0) hm
theorem exists_growthScale_le_size {r : ℕ} (ht : 2 ^ (t + 1) ^ 2 ≤ σ.dim r)
    (hs : s < r := by omega) :
    ∃ τ : GrowthScale, (∀ k, σ s ≤ τ k) ∧ ∀ k ≤ t, τ k ≤ σ (r + 1) := by
  refine ⟨slowest.polySameDim (σ s), le_polySameDim _ _, fun k hk => ?_⟩
  have base_le : σ s + 2 ≤ σ r := le_size_of_level_le (add_le le_rfl (σ.two_le s)) hs
  calc slowest.polySameDim (σ s) k ≤ (σ s + 2) ^ 2 ^ (t + 1) ^ 2 :=
        slowest_polySameDim_le_pow (by omega)
    _ ≤ σ (r + 1) := pow_le_size_succ_of_le_dim base_le ht
theorem DimAbsorbs.exists_growthScale_between_levels (hσ : σ.DimAbsorbs (2 ^ ·)) (s : ℕ) :
    ∃ τ : GrowthScale, (∀ t, σ s ≤ τ t) ∧ ∀ t ≤ σ.dim s, τ t ≤ σ (s + 10) := by
  have length_le : σ.dim s + 1 ≤ σ.dim (s + 1) := by linarith [σ.two_mul_dim_le s, σ.two_le_dim s]
  have square_le : (σ.dim s + 1) ^ 2 ≤ σ.dim (s + 4) :=
    hσ.pow_le_dim_add_three length_le (σ.two_le_dim _)
  exact exists_growthScale_le_size (le_dim_of_level_le (hσ _ _ square_le) (by omega))
end GrowthScale
end

-- Lib.Growth.Magnitudes
section
open Finset AddChar
structure Magnitudes {k : ℕ} (K : Fin k → ℕ+) where
  var : Fin k → ℝ
  le_var : ∀ i, (K i : ℝ) ≤ var i
namespace Magnitudes
variable {k : ℕ} {K : Fin k → ℕ+} (𝓜 : Magnitudes K)
theorem var_pos (i : Fin k) : 0 < 𝓜.var i := (Nat.cast_pos.2 (K i).pos).trans_le (𝓜.le_var i)
instance (i : Fin k) : NeZero (𝓜.var i) := ⟨(𝓜.var_pos i).ne'⟩
def monomialBound (K : Fin k → ℕ+) (e : Fin k → ℤ) : ℚ :=
  ∏ i, (K i : ℚ) ^ max (e i) (-99)
variable {c c' : ℚ} {e e' : Fin k → ℤ} {x y : ℝ}
theorem monomial_pos (e : Fin k → ℤ) : 0 < laurentMonomial 𝓜.var e :=
  prod_pos (s := univ) fun i _ => zpow_pos (𝓜.var_pos i) _
theorem monomial_le_monomialBound (nonpos : e ≤ 0) :
    laurentMonomial 𝓜.var e ≤ monomialBound K e := by
  push_cast [laurentMonomial, monomialBound, coe_mk]
  refine prod_le_prod₀ (fun i _ => (zpow_pos (𝓜.var_pos i) _).le) fun i _ => ?_
  calc 𝓜.var i ^ e i ≤ (K i : ℝ) ^ e i := mod_cast
        Real.rpow_le_rpow_of_nonpos (z := e i) (by positivity) (𝓜.le_var i) (mod_cast nonpos i)
    _ ≤ (K i : ℝ) ^ max (e i) (-99) := zpow_le_zpow_right₀ (mod_cast (K i).pos) (le_max_left ..)
class IsMonomial (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  eq : x = c * laurentMonomial 𝓜.var e
class IsBoundedBy (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  abs_le : |x| ≤ c * laurentMonomial 𝓜.var e
section IsMonomial
instance : 𝓜.IsMonomial 1 1 0 := ⟨by simp⟩
instance (n : ℕ) [n.AtLeastTwo] : 𝓜.IsMonomial ofNat(n) n 0 := ⟨by simp; rfl⟩
variable [hx : 𝓜.IsMonomial x c e] [hy : 𝓜.IsMonomial y c' e']
instance : 𝓜.IsMonomial (x * y) (c * c') (e + e') :=
  ⟨by rw [hx.eq, hy.eq, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]⟩
instance : 𝓜.IsMonomial x⁻¹ c⁻¹ (-e) := ⟨by rw [hx.eq, Rat.cast_inv, map_neg_eq_inv, mul_inv]⟩
instance : 𝓜.IsMonomial (x / y) (c * c'⁻¹) (e + -e') := div_eq_mul_inv x y ▸ inferInstance
instance (n : ℕ) : 𝓜.IsMonomial (x ^ n) (c ^ n) (n • e) :=
  ⟨by rw [hx.eq, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩
instance (priority := low) : 𝓜.IsBoundedBy x |c| e :=
  ⟨by rw [hx.eq, Rat.cast_abs, abs_mul, abs_of_pos (𝓜.monomial_pos e)]⟩
end IsMonomial
theorem pos_of_isMonomial [hx : 𝓜.IsMonomial x c e] (coeff_pos : 0 < c := by decide +kernel) :
    0 < x :=
  hx.eq ▸ mul_pos (mod_cast coeff_pos) (𝓜.monomial_pos e)
theorem isMonomial_var (i : Fin k) : 𝓜.IsMonomial (𝓜.var i) 1 (Pi.single i 1) :=
  ⟨by simp [laurentMonomial, Pi.single_apply]⟩
theorem isMonomial_of_var_eq (i : Fin k) (x : ℝ) [hx : 𝓜.IsMonomial x c e]
    (eq : 𝓜.var i = y / x := by rfl)
    (expands : c = c' ∧ e + Pi.single i 1 = e' := by decide +kernel) : 𝓜.IsMonomial y c' e' := by
  obtain ⟨rfl, rfl⟩ := expands
  have ne : x ≠ 0 := (div_ne_zero_iff.1 (eq ▸ (𝓜.var_pos i).ne')).2
  have := 𝓜.isMonomial_var i
  have product : 𝓜.IsMonomial (x * 𝓜.var i) (c * 1) (e + Pi.single i 1) := inferInstance
  rwa [eq, mul_div_cancel₀ _ ne, mul_one] at product
section IsBounded
variable [hx : 𝓜.IsBoundedBy x c e]
theorem abs_le_of_exponent_le (x : ℝ) [hx : 𝓜.IsBoundedBy x c e] (le : e ≤ e') :
    |x| ≤ c * monomialBound K (e - e') * laurentMonomial 𝓜.var e' := by
  have nonneg : (0 : ℝ) ≤ c :=
    nonneg_of_mul_nonneg_left ((abs_nonneg x).trans hx.abs_le) (𝓜.monomial_pos e)
  have pos := 𝓜.monomial_pos e'
  calc |x| ≤ c * laurentMonomial 𝓜.var e := hx.abs_le
    _ = c * laurentMonomial 𝓜.var (e - e') * laurentMonomial 𝓜.var e' := by
      rw [mul_assoc, ← map_add_eq_mul, sub_add_cancel]
    _ ≤ _ := by grw [𝓜.monomial_le_monomialBound (sub_nonpos.2 le)]
instance : 𝓜.IsBoundedBy |x| c e := ⟨(abs_abs x).trans_le hx.abs_le⟩
instance (n : ℕ) : 𝓜.IsBoundedBy (x ^ n) (c ^ n) (n • e) :=
  ⟨by grw [abs_pow, hx.abs_le, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩
instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x * y) (c * c') (e + e') :=
  ⟨by
    rw [abs_mul, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg hx.abs_le hy.abs_le (abs_nonneg x) ((abs_nonneg y).trans hy.abs_le)⟩
instance [𝓜.IsBoundedBy y⁻¹ c' e'] : 𝓜.IsBoundedBy (x / y) (c * c') (e + e') :=
  div_eq_mul_inv x y ▸ inferInstance
instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x + y)
    (c * monomialBound K (e - e ⊔ e') + c' * monomialBound K (e' - e ⊔ e')) (e ⊔ e') :=
  ⟨by
    grw [abs_add_le, 𝓜.abs_le_of_exponent_le x (le_sup_left (b := e')),
      𝓜.abs_le_of_exponent_le y (le_sup_right (a := e))]
    simp [add_mul]⟩
theorem boundedBy_of_nonneg_of_le (le : y ≤ x)
    (nonneg : 0 ≤ y := by positivity) : 𝓜.IsBoundedBy y c e :=
  ⟨((abs_of_nonneg nonneg).trans_le le).trans ((le_abs_self x).trans hx.abs_le)⟩
theorem le_monomial [hy : 𝓜.IsMonomial y c' e']
    (le : (∀ i, e i ≤ e' i) ∧ c * monomialBound K (e - e') ≤ c' := by decide +kernel) :
    x ≤ y := by
  grw [le_abs_self x, 𝓜.abs_le_of_exponent_le x le.1, hy.eq]
  exact mul_le_mul_of_nonneg_right (mod_cast le.2) (𝓜.monomial_pos e').le
end IsBounded
end Magnitudes
end

-- Lib.Elimination.Polynomial.Combination
section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {S : Set R} {a b : R}
inductive IsSignedMonomialSum (S : Set R) : ℕ → ℕ → R → Prop
  | intCast {N d} (n : ℤ) : n.natAbs ≤ N → IsSignedMonomialSum S N d n
  | add {N N' d a b} : IsSignedMonomialSum S N d a → IsSignedMonomialSum S N' d b →
    IsSignedMonomialSum S (N + N') d (a + b)
  | mul_left {N d x a} : x ∈ S → IsSignedMonomialSum S N d a →
    IsSignedMonomialSum S N (d + 1) (x * a)
namespace IsSignedMonomialSum
variable {N N' d d' : ℕ}
theorem zero : IsSignedMonomialSum S N d 0 := by simpa using intCast 0 N.zero_le
theorem one : IsSignedMonomialSum S 1 d 1 := by simpa using intCast 1 le_rfl
theorem of_mem (ha : a ∈ S) : IsSignedMonomialSum S 1 1 a := by simpa using mul_left ha one
theorem eq_zero (ha : IsSignedMonomialSum S N d a) (hN : N = 0) : a = 0 := by
  induction ha <;> simp_all
theorem mul (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d' b) :
    IsSignedMonomialSum S (N * N') (d + d') (a * b) := by
  induction ha with
  | intCast n hn =>
    induction hb with
    | intCast m hm => simpa using intCast (S := S) (n * m) (by grw [Int.natAbs_mul, hn, hm])
    | add _ _ ih ih' => simpa [mul_add] using ih.add ih'
    | mul_left hx _ ih => simpa [mul_left_comm, add_assoc] using mul_left hx ih
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx _ ih => simpa [mul_assoc, add_right_comm] using mul_left hx ih
theorem mono (ha : IsSignedMonomialSum S N d a) (hN : N ≤ N') (hd : d ≤ d') :
    IsSignedMonomialSum S N' d' a := by
  obtain ⟨k, rfl⟩ := exists_add_of_le hN
  obtain ⟨e, rfl⟩ := exists_add_of_le hd
  simpa using (ha.mul one).add zero
theorem neg (ha : IsSignedMonomialSum S N d a) : IsSignedMonomialSum S N d (-a) := by
  simpa using ha.mul (intCast (d := 0) (-1) le_rfl)
theorem sub (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d b) :
    IsSignedMonomialSum S (N + N') d (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg
theorem sum {I : Finset ι} {n : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) d (u i)) :
    IsSignedMonomialSum S (∑ i ∈ I, n i) d (∑ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa only [Finset.sum_cons] using hu.1.add (ih hu.2)
theorem prod {I : Finset ι} {n e : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) (e i) (u i)) :
    IsSignedMonomialSum S (∏ i ∈ I, n i) (∑ i ∈ I, e i) (∏ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact one
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa using hu.1.mul (ih hu.2)
theorem pow (ha : IsSignedMonomialSum S N d a) (n : ℕ) :
    IsSignedMonomialSum S (N ^ n) (n * d) (a ^ n) := by
  simpa using prod (I := .range n) fun _ _ ↦ ha
theorem pow_of_mem (ha : a ∈ S) (n : ℕ) : IsSignedMonomialSum S 1 n (a ^ n) := by
  simpa using (of_mem ha).pow n
theorem pow_mul_map (ha : IsSignedMonomialSum S N d a) {F : Type*} [FunLike F R R']
    [RingHomClass F R R'] (φ : F) {S' : Set R'} {q : R'} (hq : IsSignedMonomialSum S' N' d' q)
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' N' d' (q * φ x)) :
    IsSignedMonomialSum S' (N * N' ^ d) (d * d') (q ^ d * φ a) := by
  induction ha with
  | intCast n hn => simpa [mul_comm] using (hq.pow _).mul (intCast (d := 0) n hn)
  | add _ _ ih ih' => simpa [add_mul, mul_add] using ih.add ih'
  | mul_left hx _ ih =>
    rw [map_mul]
    convert (hS _ hx).mul ih using 1 <;> ring
theorem map_of_degree_one {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F) {S' : Set R'}
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' 1 1 (φ x)) (ha : IsSignedMonomialSum S N d a) :
    IsSignedMonomialSum S' N d (φ a) := by
  simpa using ha.pow_mul_map φ (one (d := 1)) (by simpa)
theorem mono_left {S' : Set R} (ha : IsSignedMonomialSum S N d a) (le : S ⊆ S') :
    IsSignedMonomialSum S' N d a :=
  ha.map_of_degree_one (RingHom.id R) fun _ hx ↦ of_mem (le hx)
theorem image_iff (φ : R →+* R') {a' : R'} : IsSignedMonomialSum (φ '' S) N d a' ↔
    ∃ a, IsSignedMonomialSum S N d a ∧ φ a = a' := by
  refine ⟨fun ha ↦ ?_, fun ⟨_, ha, eq⟩ ↦
    eq ▸ ha.map_of_degree_one φ fun _ hx ↦ of_mem (mem_image_of_mem φ hx)⟩
  induction ha with
  | intCast n hn => exact ⟨n, intCast n hn, map_intCast φ n⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩ := And.intro ih ih'
    exact ⟨a + b, ha.add hb, map_add φ a b⟩
  | mul_left hx _ ih =>
    obtain ⟨⟨x, mem, rfl⟩, a, ha, rfl⟩ := And.intro hx ih
    exact ⟨x * a, mul_left mem ha, map_mul φ x a⟩
theorem derivation {k : Type*} [CommRing k] [Algebra k R] {G : Set R}
    (ha : IsSignedMonomialSum G N d a) (D : Derivation k R R) (hG : G ⊆ S)
    (hD : ∀ x ∈ G, IsSignedMonomialSum S N' d' (D x)) :
    IsSignedMonomialSum S (N * N' * d) (d + d') (D a) := by
  induction ha with
  | intCast n => simpa using zero
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx hq ih =>
    rw [D.leibniz, mul_add_one]
    exact ((ih.mul_left (hG hx)).mono le_rfl (by omega)).add
      (((hq.mono_left hG).mul (hD _ hx)).mono le_rfl (by omega))
theorem mem_of_subset {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (ha : IsSignedMonomialSum S N d a) (h : S ⊆ B) : a ∈ B := by
  induction ha with
  | intCast n => exact intCast_mem B n
  | add _ _ ih ih' => exact add_mem ih ih'
  | mul_left hx _ ih => exact mul_mem (h hx) ih
theorem totalDegree_le {P : MvPolynomial τ R}
    (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P) : P.totalDegree ≤ d := by
  induction hP with
  | intCast n => exact (totalDegree_C (n : R)).trans_le (Nat.zero_le _)
  | add _ _ ih ih' => exact (totalDegree_add _ _).trans (max_le ih ih')
  | mul_left hx _ ih =>
    obtain ⟨c, -, rfl⟩ | ⟨i, rfl⟩ := hx
    · grw [totalDegree_mul, totalDegree_C, zero_add, ih, ← le_self_add]
    · grw [totalDegree_mul, (isHomogeneous_X R i).totalDegree_le, ih, add_comm]
theorem map_of_monomial {P : MvPolynomial τ R} (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P)
    (f : MvPolynomial τ R →+ R') {S' : Set R'} (hf : ∀ m {c n k}, IsSignedMonomialSum S n k c →
      k + m.degree ≤ d → IsSignedMonomialSum S' n d' (f (monomial m c))) :
    IsSignedMonomialSum S' N d' (f P) := by
  induction hP generalizing f with
  | intCast n hn => exact hf 0 (intCast n hn) le_rfl
  | add _ _ ih ih' => simpa using (ih f hf).add (ih' f hf)
  | @mul_left _ _ x _ hx _ ih =>
    refine ih (f.comp (.mulLeft x)) fun m c n k hc le ↦ ?_
    show IsSignedMonomialSum S' n d' (f (x * monomial m c))
    obtain ⟨a, ha, rfl⟩ | ⟨i, rfl⟩ := hx
    · simpa [C_mul_monomial] using hf m (mul_left ha hc) (by omega)
    · simpa [X, monomial_mul_monomial, add_comm] using
        hf (m + .single i 1) hc (by simpa [← add_assoc])
theorem monomial {c : R} (hc : IsSignedMonomialSum S N d c) (m : τ →₀ ℕ) :
    IsSignedMonomialSum (C '' S ∪ range X) N (d + m.degree) (monomial m c) := by
  rw [monomial_eq, ← mul_one N]
  refine mul (hc.map_of_degree_one C fun x hx ↦ of_mem (.inl ⟨x, hx, rfl⟩)) ?_
  simpa using! prod (I := m.support) fun i _ ↦
    pow_of_mem (mem_union_right _ (mem_range_self i)) (m i)
theorem seminorm_le_mul_pow {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] (ν : F)
    (one : ν 1 ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ c ∈ S, ν c ≤ M) (ha : IsSignedMonomialSum S N d a) : ν a ≤ N * M ^ d := by
  induction ha with
  | intCast n hn =>
    let _ := AddGroupSeminormClass.toSeminormedAddCommGroup ν
    have le : ν n ≤ n.natAbs * ν 1 := by
      simpa [Int.norm_eq_abs] using! norm_zsmul_le n (1 : R)
    grw [le, hn, one, ← one_le_pow₀ hM]
  | add _ _ ih ih' => grw [map_add_le_add, ih, ih', Nat.cast_add, add_mul]
  | mul_left hx _ ih => grw [map_mul_le_mul, hS _ hx, ih, pow_succ', mul_left_comm]
end IsSignedMonomialSum
theorem isSignedMonomialSum_range_X {N d : ℕ} {P : MvPolynomial ι ℤ} :
    IsSignedMonomialSum (range X) N d P ↔
    P.totalDegree ≤ d ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ N := by
  refine ⟨fun h => ⟨IsSignedMonomialSum.totalDegree_le (S := ∅) (by simpa), ?_⟩,
    fun ⟨deg, norm⟩ => ?_⟩
  ·
    have monic (m) : length ι (monomial m 1) ≤ 1 := by simp [length_monomial]
    have norm_le : length ι P ≤ N * 1 ^ d :=
      h.seminorm_le_mul_pow (length ι) (monic 0) le_rfl (forall_mem_range.2 fun _ ↦ monic _)
    simpa [← Nat.cast_le (α := ℝ), majorant_apply, Int.norm_eq_abs] using norm_le
  have term (m) (hm : m ∈ P.support) : IsSignedMonomialSum (C '' ∅ ∪ range X) (P.coeff m).natAbs d
      (monomial m (P.coeff m)) :=
    ((IsSignedMonomialSum.intCast (d := 0) _ le_rfl).monomial m).mono le_rfl
      (by simpa using! (le_totalDegree hm).trans deg)
  simpa using (IsSignedMonomialSum.sum term).mono norm le_rfl
end Size
end

-- New.Foundations.RankModule.Premodule
section
abbrev sourceTypeUp0854.{u} {α : Sort u} (_ : α) : Sort u := α
structure Premodule (R : Type) [CommRing R] where
  Obj : ∀ (ι : Type) [Fintype ι], Type 1
  hom : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Obj κ → Submodule R (Matrix κ ι R)
  mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj κ
  infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj ι
  val : ∀ {ι : Type} [Fintype ι], Obj ι → ℝ
  nonempty : ∀ ι [Fintype ι], Nonempty (Obj ι)
  one_mem : ∀ {ι} [Fintype ι] [DecidableEq ι] (A : Obj ι), 1 ∈ hom A A
  mul_mem : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {C : Obj μ} {s t},
    s ∈ hom B C → t ∈ hom A B → s * t ∈ hom A C
  mem_mapSup : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {Y : Obj μ}
    {s t}, s ∈ hom (mapSup A t B) Y ↔ s * t ∈ hom A Y ∧ s ∈ hom B Y
  mem_infComap : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {X : Obj μ}
    {s t}, s ∈ hom X (infComap A t B) ↔ s ∈ hom X A ∧ t * s ∈ hom X B
  val_mono : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B → val A ≤ val B
  modular : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : Obj ι) (t) (B : Obj κ),
    val (mapSup A t B) + val (infComap A t B) = val A + val B
structure ValuedModule (R : Type) [CommRing R] extends Premodule R where
  eq_of_val_le : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B →
    val B ≤ val A → A = B
  val_mono := fun le => not_lt.1 fun lt => lt.ne' (congrArg val (eq_of_val_le le lt.le))
noncomputable section
namespace Premodule
variable {R : Type} [CommRing R] {C : Premodule R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A A' : C.Obj ι} {B B' : C.Obj κ} {t : Matrix κ ι R}
theorem mem_mapSup_self [DecidableEq κ] (A : C.Obj ι) (t) (B : C.Obj κ) :
    t ∈ C.hom A (C.mapSup A t B) ∧ 1 ∈ C.hom B (C.mapSup A t B) := by
  simpa using C.mem_mapSup.1 (C.one_mem (C.mapSup A t B))
theorem mem_infComap_self [DecidableEq ι] (A : C.Obj ι) (t) (B : C.Obj κ) :
    1 ∈ C.hom (C.infComap A t B) A ∧ t ∈ C.hom (C.infComap A t B) B := by
  simpa using C.mem_infComap.1 (C.one_mem (C.infComap A t B))
open Matrix in
theorem exists_pi [DecidableEq ι] {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, C.Obj (μ j)) :
    ∃ S, ∀ j, (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ C.hom (A j) S ∧
      selectionMatrix R (e ∘ .mk j) ∈ C.hom S (A j) := by
  classical
  let i j := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
  let p j := selectionMatrix R (e ∘ .mk j)
  have blocks j k : p k * i j ∈ C.hom (A j) (A k) := by
    rw [selectionMatrix_mul, submatrix_submatrix]
    obtain rfl | ne := eq_or_ne k j
    · simpa [submatrix_one _ (e.injective.comp sigma_mk_injective)] using C.one_mem _
    · have zero : (1 : Matrix ι ι R).submatrix (e ∘ .mk k) (e ∘ .mk j) = 0 := by
        simp [← Matrix.ext_iff, ne]
      simp [zero]
  have large (s : Finset κ) : ∃ S, ∀ j ∈ s, i j ∈ C.hom (A j) S := by
    induction s using Finset.cons_induction with
    | empty => simpa using C.nonempty ι
    | cons j s _ ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨includes, add⟩ := mem_mapSup_self (A j) (i j) S
      exact ⟨_, (Finset.forall_mem_cons ..).2
        ⟨includes, fun k hk => by simpa using C.mul_mem add (hS k hk)⟩⟩
  have small (s : Finset κ) : ∃ S, (∀ j, i j ∈ C.hom (A j) S) ∧ ∀ j ∈ s, p j ∈ C.hom S (A j) := by
    induction s using Finset.cons_induction with
    | empty => simpa using large .univ
    | cons j s _ ih =>
      obtain ⟨S, includes, hS⟩ := ih
      obtain ⟨cut, projects⟩ := mem_infComap_self S (p j) (A j)
      exact ⟨_, fun k => C.mem_infComap.2 ⟨includes k, blocks k j⟩, (Finset.forall_mem_cons ..).2
        ⟨projects, fun k hk => by simpa using C.mul_mem (hS k hk) cut⟩⟩
  simpa only [Finset.mem_univ, forall_const, forall_and] using small .univ
instance (b : Bool) : Fintype (bif b then κ else ι) := b.rec ‹Fintype ι› ‹Fintype κ›
open Classical
abbrev preorder : Preorder (C.Obj ι) where
  le A A' := 1 ∈ C.hom A A'
  le_refl := C.one_mem
  le_trans _ _ _ h h' := by simpa using C.mul_mem h' h
local instance srcUp08541 : sourceTypeUp0854 (@preorder) := @preorder
theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : C.mapSup A t B ≤ C.mapSup A' t B' :=
  C.mem_mapSup.2
    ⟨by simpa using C.mul_mem (mem_mapSup_self ..).1 hA, hB.trans (mem_mapSup_self ..).2⟩
theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') : C.infComap A t B ≤ C.infComap A' t B' :=
  C.mem_infComap.2 ⟨le_trans (mem_infComap_self ..).1 hA,
    by simpa using C.mul_mem hB (mem_infComap_self ..).2⟩
theorem val_mapSup_le {D : C.Obj ι} (h : A ≤ D) (h' : A' ≤ D) : C.val (C.mapSup A 1 A') ≤ C.val D :=
  C.val_mono (C.mem_mapSup.2 ⟨by simpa, h'⟩)
abbrev pseudoMetricSpace : PseudoMetricSpace (C.Obj ι) where
  dist A A' := 2 * C.val (C.mapSup A 1 A') - C.val A - C.val A'
  dist_self A := by
    linarith [val_mapSup_le (le_refl A) le_rfl, C.val_mono (mem_mapSup_self A 1 A).1]
  dist_comm A A' := by
    have le (A A' : C.Obj ι) : C.val (C.mapSup A' 1 A) ≤ C.val (C.mapSup A 1 A') :=
      val_mapSup_le (mem_mapSup_self ..).2 (mem_mapSup_self ..).1
    linarith [le A A', le A' A]
  dist_triangle A B D := by
    obtain ⟨hA, hB⟩ := mem_mapSup_self A 1 B
    obtain ⟨hB', hD⟩ := mem_mapSup_self B 1 D
    have meet : B ≤ C.infComap (C.mapSup A 1 B) 1 (C.mapSup B 1 D) :=
      C.mem_infComap.2 ⟨hB, by simpa⟩
    have sum : C.mapSup A 1 D ≤ C.mapSup (C.mapSup A 1 B) 1 (C.mapSup B 1 D) := mapSup_mono hA hD
    linarith [C.val_mono meet, C.val_mono sum, C.modular (C.mapSup A 1 B) 1 (C.mapSup B 1 D)]
local instance srcUp08542 : sourceTypeUp0854 (@pseudoMetricSpace) := @pseudoMetricSpace
theorem dist_def (A A' : C.Obj ι) : dist A A' =
    2 * C.val (C.mapSup A 1 A') - C.val A - C.val A' := rfl
theorem dist_mapSup_add_dist_infComap_le : dist (C.mapSup A t B) (C.mapSup A' t B') +
    dist (C.infComap A t B) (C.infComap A' t B') ≤ dist A A' + dist B B' := by
  obtain ⟨hA, hA'⟩ := mem_mapSup_self A 1 A'
  obtain ⟨hB, hB'⟩ := mem_mapSup_self B 1 B'
  have image := val_mapSup_le (mapSup_mono (t := t) hA hB) (mapSup_mono hA' hB')
  have preimage := val_mapSup_le (infComap_mono (t := t) hA hB) (infComap_mono hA' hB')
  simp only [dist_def]
  linarith [C.modular A t B, C.modular A' t B', C.modular (C.mapSup A 1 A') t (C.mapSup B 1 B')]
theorem uniformContinuous_mapSup : UniformContinuous₂ (C.mapSup · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_left dist_mapSup_add_dist_infComap_le dist_nonneg
theorem uniformContinuous_infComap : UniformContinuous₂ (C.infComap · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_right dist_mapSup_add_dist_infComap_le dist_nonneg
theorem uniformContinuous_val : UniformContinuous (C.val (ι := ι)) :=
  (LipschitzWith.of_le_add fun A A' => by
    linarith [C.val_mono (mem_mapSup_self A 1 A').1, dist_def A A']).uniformContinuous
end Premodule
end
end

-- Lib.Polynomial.Divisibility.Relations
section
open MvPolynomial
theorem MvPolynomial.exists_fin_forall_aeval_eq_zero {k τ ι : Type*} [Field k] [Finite τ]
    (p : ι → MvPolynomial τ k) : ∃ (n : ℕ) (j : Fin n → ι),
      ∀ {L : Type*} [CommRing L] [Algebra k L] (x : τ → L),
        (∀ i, aeval x (p (j i)) = 0) ↔ ∀ i, aeval x (p i) = 0 := by
  obtain ⟨s, subset, span_eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range p)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range p)))
  choose j hj using fun i => subset (s.equivFin.symm i).2
  refine ⟨_, j, fun x => ⟨fun zero i => ?_, fun zero _ => zero _⟩⟩
  have le : Ideal.span (s : Set (MvPolynomial τ k)) ≤ RingHom.ker (aeval x) :=
    Ideal.span_le.2 fun q hq => by simpa [hj] using zero (s.equivFin ⟨q, hq⟩)
  exact le (span_eq.le (Ideal.subset_span ⟨i, rfl⟩))
namespace MvPolynomial
variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
theorem restrictScalars_span_le {F : Set (MvPolynomial σ R)} {N : Submodule R (MvPolynomial σ R)}
    (h : ∀ a, ∀ f ∈ F, monomial a 1 * f ∈ N) : (Ideal.span F).restrictScalars R ≤ N := by
  rw [← Submodule.span_smul_of_span_eq_top (basisMonomials σ R).span_eq, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, f, hf, rfl⟩
  exact h a f hf
theorem aeval_optionElim (P : MvPolynomial (Option σ) R) (x : S) (y : σ → S) :
    aeval (fun o ↦ o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP]
theorem eval₂_optionEquivLeft_rename {ι : Type*} (e : Option σ ≃ ι) (P : MvPolynomial ι R)
    (x : ι → S) : (optionEquivLeft R σ (rename e.symm P)).eval₂ (aeval (x ∘ e ∘ some)).toRingHom
      (x (e none)) = aeval x P := by
  have x_eq : (·.elim (x (e none)) (x ∘ e ∘ some)) ∘ e.symm = x :=
    (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
  rw [← Polynomial.eval_map, ← aeval_optionElim, aeval_rename, x_eq]
theorem optionEquivLeft_pderiv_none (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = (optionEquivLeft R σ P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP, mul_comm]
end MvPolynomial
theorem isIntegral_adjoin_range_iff_isIntegralElem {R L ι : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {t : ι → L} {a : L} : IsIntegral (Algebra.adjoin R (Set.range t)) a ↔
      (aeval t : MvPolynomial ι R →ₐ[R] L).toRingHom.IsIntegralElem a := by
  let j : MvPolynomial ι R →ₐ[R] L := aeval t
  algebraize [j.toRingHom, j.rangeRestrict.toRingHom]
  have : IsScalarTower (MvPolynomial ι R) j.range L := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (MvPolynomial ι R) j.range :=
    Algebra.isIntegral_of_surjective j.rangeRestrict_surjective
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨isIntegral_trans a, .tower_top⟩
namespace MvPolynomial
open Set
variable {K A ι τ : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A] {y : τ → A} {d : ℕ}
theorem encard_setOf_aeval_eq_zero_le {P : MvPolynomial (Option τ) K} (degree : P.totalDegree ≤ d)
    (leading : aeval y (optionEquivLeft K τ P).leadingCoeff ≠ 0) :
    {a | aeval (Option.elim · a y) P = 0}.encard ≤ d := by
  classical
  let q := (optionEquivLeft K τ P).map (aeval y).toRingHom
  have ne : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.1
    ((Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ leading).trans_ne leading)
  have roots : {a | aeval (Option.elim · a y) P = 0} = q.roots.toFinset := by
    simpa [Set.ext_iff, aeval_optionElim, q] using fun _ _ ↦ ne
  grw [roots, encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_le, q.card_roots',
    Polynomial.natDegree_map_le, natDegree_optionEquivLeft, degreeOf_le_totalDegree, degree]
theorem encard_setOf_aeval_eq_zero_le_pow_card [Fintype ι] {P : ι → MvPolynomial (Option τ) K}
    (degree : ∀ i, (P i).totalDegree ≤ d)
    (leading : ∀ i, aeval y (optionEquivLeft K τ (P i)).leadingCoeff ≠ 0) :
    {x : ι → A | ∀ i, aeval (Option.elim · (x i) y) (P i) = 0}.encard ≤ (d ^ Fintype.card ι :) := by
  simpa [pi, ← encard_pi_eq_prod_encard] using Finset.prod_le_pow_card .univ _ _
    fun i _ ↦ encard_setOf_aeval_eq_zero_le (degree i) (leading i)
theorem exists_monic_forall_aeval_eq_zero_iff_dvd (hy : AlgebraicIndependent K y) {a : A}
    (ha : IsIntegral (Algebra.adjoin K (range y)) a) :
    ∃ P : MvPolynomial (Option τ) K, (optionEquivLeft K τ P).Monic ∧
      ∀ W, aeval (fun o : Option τ => o.elim a y) W = 0 ↔ P ∣ W := by
  let _ : Algebra (MvPolynomial τ K) A := (aeval y).toAlgebra
  have : FaithfulSMul (MvPolynomial τ K) A := (faithfulSMul_iff_algebraMap_injective _ _).2 hy
  have integral : IsIntegral (MvPolynomial τ K) a := isIntegral_adjoin_range_iff_isIntegralElem.1 ha
  refine ⟨(optionEquivLeft K τ).symm (minpoly (MvPolynomial τ K) a), ?_, fun W => ?_⟩
  · simpa using minpoly.monic integral
  · rw [aeval_optionElim, Polynomial.eval_map, ← map_dvd_iff (optionEquivLeft K τ),
      AlgEquiv.apply_symm_apply]
    exact minpoly.isIntegrallyClosed_dvd_iff integral _
end MvPolynomial
namespace AlgebraicIndependent
variable {R A ι τ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing A]
  [IsDomain A] [Algebra R A]
omit [IsDomain A] in
theorem aeval_eq_zero_iff_dvd {x : ι → A} {e : Option τ ≃ ι}
    (hx : AlgebraicIndependent R (x ∘ e ∘ some))
    {Q : MvPolynomial ι R} (hQ : Irreducible Q) (root : aeval x Q = 0) (P : MvPolynomial ι R) :
    aeval x P = 0 ↔ Q ∣ P := by
  let φ := (renameEquiv R e.symm).trans (optionEquivLeft R τ)
  have value (P) : (φ P).eval₂ (aeval (x ∘ e ∘ some)).toRingHom (x (e none)) = aeval x P :=
    eval₂_optionEquivLeft_rename e P x
  rw [← value, (hQ.map φ).eval₂_eq_zero_iff_dvd hx ((value Q).trans root), map_dvd_iff]
theorem exists_prime_forall_aeval_eq_zero_iff_dvd {x : ι → A}
    (dependent : ¬ AlgebraicIndependent R x) (e : Option τ ≃ ι)
    (hx : AlgebraicIndependent R (x ∘ e ∘ some)) :
    ∃ Q : MvPolynomial ι R, Prime Q ∧ ∀ P, aeval x P = 0 ↔ Q ∣ P := by
  obtain ⟨Q, root, prime⟩ := (RingHom.ker_isPrime (aeval (R := R) x)).exists_mem_prime_of_ne_bot
    (mt algebraicIndependent_iff_ker_eq_bot.2 dependent)
  exact ⟨Q, prime, hx.aeval_eq_zero_iff_dvd prime.irreducible root⟩
omit [UniqueFactorizationMonoid R] [IsDomain A] in
theorem of_degreeOf_ne_zero {x : ι → A} {Q : MvPolynomial ι R} (dvd : ∀ P, aeval x P = 0 → Q ∣ P)
    (e : Option τ ≃ ι) (involves : Q.degreeOf (e none) ≠ 0) :
    AlgebraicIndependent R (x ∘ e ∘ some) := by
  classical
  refine algebraicIndependent_iff.2 fun P root ↦ by_contra fun ne ↦ ?_
  obtain ⟨U, eq⟩ : Q ∣ rename (e ∘ some) P := dvd _ (by rwa [aeval_rename])
  obtain ⟨Q_ne, U_ne⟩ : Q ≠ 0 ∧ U ≠ 0 := by
    rwa [← mul_ne_zero_iff, ← eq,
      map_ne_zero_iff _ (rename_injective _ (e.injective.comp (Option.some_injective τ)))]
  have mem : e none ∈ (rename (e ∘ some) P).vars := by
    simp [mem_vars_iff_degreeOf_ne_zero, eq, degreeOf_mul_eq Q_ne U_ne, involves]
  simpa using vars_rename _ P mem
end AlgebraicIndependent
theorem Polynomial.irreducible_X_pow_sub_C_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a : R} (squarefree : Squarefree a) (ha : ¬IsUnit a) {N : ℕ}
    (hN : 0 < N) : Irreducible (X ^ N - C a) := by
  obtain ⟨p, hp, p_dvd⟩ := WfDvdMonoid.exists_irreducible_factor ha squarefree.ne_zero
  have prime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
  have monic : (X ^ N - C a).Monic := monic_X_pow_sub_C a hN.ne'
  have simple : ¬p ^ 2 ∣ a := fun dvd ↦ hp.not_isUnit (squarefree p (by rwa [← sq]))
  have eisenstein : (X ^ N - C a).IsEisensteinAt (Ideal.span {p}) :=
    monic.isEisensteinAt_of_mem_of_notMem prime.ne_top
      (by simp +contextual [Nat.ne_of_lt, coeff_C, Ideal.mem_span_singleton, apply_ite, p_dvd])
      (by simpa [hN.ne, Ideal.span_singleton_pow, Ideal.mem_span_singleton])
  exact eisenstein.irreducible prime monic.isPrimitive (by simpa)
end

-- Lib.Polynomial.Derivative.DualNumber
section
open TrivSqZeroExt DualNumber
@[simp] theorem DualNumber.fst_prod {R ι : Type*} [CommRing R] (s : Finset ι) (z : ι → R[ε]) :
    (∏ i ∈ s, z i).fst = ∏ i ∈ s, (z i).fst :=
  map_prod (fstHom R R R) z s
theorem MvPolynomial.aeval_inl_add_inr {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    [Algebra R A] (x v : σ → A) (P : MvPolynomial σ R) :
    aeval (fun l ↦ (inl (x l) + inr (v l) : A[ε])) P =
      inl (aeval x P) + inr (derivAlong x v P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq_inl']
  | add P Q hP hQ =>
    rw [map_add, hP, hQ]
    ext <;> simp
  | mul_X P l hP =>
    rw [map_mul, hP]
    ext <;> simp [derivAlong_mul, add_comm]
theorem MvPolynomial.aeval_dualNumber_eq_zero {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    [Algebra R A] {x : σ → A[ε]} {P : MvPolynomial σ R} :
    aeval x P = 0 ↔ aeval (fst ∘ x) P = 0 ∧ derivAlong (fst ∘ x) (snd ∘ x) P = 0 := by
  have expansion := aeval_inl_add_inr (fst ∘ x) (snd ∘ x) P
  simp only [Function.comp_apply, inl_fst_add_inr_snd_eq] at expansion
  simp [expansion, TrivSqZeroExt.ext_iff]
namespace Polynomial
variable {A : Type*} [CommRing A]
theorem eval_add_inr (p : A[ε][X]) (a : A[ε]) (c : A) :
    p.eval (a + inr c) = p.eval a + p.derivative.eval a * inr c :=
  eval_add_of_sq_eq_zero p a _ (by rw [sq, inr_mul_inr])
theorem exists_eval_inl_add_inr_eq {K : Type*} [Field K] {p : K[ε][X]} {a : K} {b : K[ε]}
    (root : (p.eval (inl a)).fst = b.fst) (simple : (p.derivative.eval (inl a)).fst ≠ 0) :
    ∃ a', p.eval (inl a + inr a') = b := by
  use (b - p.eval (inl a)).snd / (p.derivative.eval (inl a)).fst
  ext <;> simp [eval_add_inr, root, mul_div_cancel₀ _ simple, -inr_eq_smul_eps]
end Polynomial
end

-- Lib.Polynomial.Multivariate.Taylor
section
namespace MvPolynomial
variable {σ R S : Type*} [CommRing R] [CommRing S] {P : MvPolynomial σ R} {x : σ → R} {t : ℕ}
noncomputable def taylor (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  .ofAlgHom (aeval fun i ↦ X i + C (x i)) (aeval fun i ↦ X i - C (x i))
    (algHom_ext (by simp)) (algHom_ext (by simp))
@[simp] theorem taylor_X (i) : taylor x (X i) = X i + C (x i) := aeval_X ..
@[simp] theorem taylor_symm_X (i) : (taylor x).symm (X i) = X i - C (x i) := aeval_X ..
@[simp] theorem taylor_C (r) : taylor x (C r) = C r := (taylor x).commutes r
theorem constantCoeff_taylor : constantCoeff (taylor x P) = eval x P := by
  induction P using induction_on <;> simp_all
theorem mem_ker_eval_pow_iff :
    P ∈ RingHom.ker (eval x) ^ t ↔ ∀ α, α.degree < t → (taylor x P).coeff α = 0 := by
  have eq : (idealOfVars σ R).comap (taylor x).toRingEquiv = RingHom.ker (eval x) := by
    ext P
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ..), mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, ← constantCoeff_taylor, constantCoeff_eq]
  rw [← mem_pow_idealOfVars_iff', ← eq, ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
  rfl
theorem map_mem_ker_eval_pow_iff {f : R →+* S} (hf : Function.Injective f) :
    map f P ∈ RingHom.ker (eval (f ∘ x)) ^ t ↔ P ∈ RingHom.ker (eval x) ^ t := by
  have commutes : taylor (f ∘ x) (map f P) = map f (taylor x P) := by
    induction P using induction_on <;> simp_all
  simp only [mem_ker_eval_pow_iff, commutes, coeff_map, map_eq_zero_iff f hf]
variable (t x P) in
def Interpolates (y : R) : Prop := P - C y ∈ RingHom.ker (eval x) ^ t
theorem Interpolates.mono {y s} (h : Interpolates P x t y) (le : s ≤ t) : Interpolates P x s y :=
  Ideal.pow_le_pow_right le h
theorem Interpolates.comp {y} (h : Interpolates P x t y) {τ : Type*} {z : τ → R}
    {φ : σ → MvPolynomial τ R} (value_eq : ∀ i, eval z (φ i) = x i) :
    Interpolates (aeval φ P) z t y := by
  have comp_eq : (aeval z).comp (aeval φ) = aeval (R := R) x := algHom_ext (by simpa)
  have comap_eq : (RingHom.ker (eval z)).comap (aeval φ) = RingHom.ker (eval x) :=
    congr(RingHom.ker $comp_eq)
  rw [Interpolates, ← comap_eq] at h
  simpa [Interpolates] using Ideal.le_comap_pow _ t h
end MvPolynomial
namespace MvPowerSeries
variable {σ A : Type*} [CommRing A] (y : σ → A)
theorem aeval_C_add_X (P : MvPolynomial σ A) :
    P.aeval (fun i ↦ (C (y i) + X i : MvPowerSeries σ A)) = P.taylor y := by
  induction P using MvPolynomial.induction_on <;> simp_all [algebraMap_apply, add_comm]
theorem algebraicIndependent_C_add_X :
    AlgebraicIndependent A fun i ↦ (C (y i) + X i : MvPowerSeries σ A) :=
  fun P Q eq ↦ (MvPolynomial.taylor y).injective (by simpa [aeval_C_add_X] using eq)
end MvPowerSeries
end

-- Definitions.NumberField.Place
section
open IsDedekindDomain
namespace NumberField
inductive Place (K : Type*) [Field K] [NumberField K]
  | infinite (v : InfinitePlace K)
  | finite (v : HeightOneSpectrum (𝓞 K))
namespace Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in
noncomputable def under : Place L → Place K
  | infinite v => infinite (v.comap (algebraMap K L))
  | finite v => finite (v.under (𝓞 K))
noncomputable def norm : Place K → K → ℝ
  | infinite v, x => v x ^ v.mult
  | finite v, x => FinitePlace.mk v x
noncomputable def logNorm : Place K → ℝ
  | infinite _ => 0
  | finite v => v.logNorm
noncomputable def bound (w : Place K) (N : ℕ+) : ℝ :=
  max (w.norm ((N : ℕ) : K)) (w.norm ((N : ℕ) : K))⁻¹
end Place
end NumberField
end

-- Lib.AsymptoticSpectrum.Tensor.Scalars
section
namespace Tensor
class ValuedSeminormedRing (K : Type) extends SeminormedCommRing K where
  abv (K) : Valuation K NNReal
  norm_one_le : ‖(1 : K)‖ ≤ 1
export ValuedSeminormedRing (abv)
@[simp] theorem abv_intCast_le_one {K : Type} [ValuedSeminormedRing K] (n : ℤ) :
    abv K n ≤ 1 :=
  intCast_mem (abv K).integer n
open NumberField
variable {K : Type} [Field K] [NumberField K]
open Classical House in
noncomputable scoped instance : ValuedSeminormedRing (𝓞 K) where
  __ := House.normedCommRing
  abv := 1
  norm_one_le := norm_one.le
theorem forall_abv_lt_exp_iff {J : Type} {z : J → 𝓞 K} {y : J → ℝ} {s : 𝓞 K} {x : ℝ} :
    (∀ t, (∀ j, abv (𝓞 K) (z j) < Real.exp (y j + t)) → abv (𝓞 K) s < Real.exp (x + t)) ↔
      ((∀ j, y j ≤ x → z j = 0) → s = 0) := by
  classical
  have lt_iff (a : 𝓞 K) (t : ℝ) : abv (𝓞 K) a < Real.exp t ↔ (t ≤ 0 → a = 0) := by
    by_cases ha : a = 0 <;> simp [abv, Valuation.one_apply_of_ne_zero, Real.exp_pos, ha]
  simp only [lt_iff]
  exact ⟨fun bound => by simpa using bound (-x),
    fun vanishes t small le => vanishes fun j cheap => small j (by linarith)⟩
end Tensor
end

-- Lib.ValuedLattice.Closure
section
open MetricLattice CompleteMetricLattice
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] {S : Sublattice L}
theorem IsClosed.sInf_mem_of_directedOn {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] {C s : Set L} (closed : IsClosed C) (subset : s ⊆ C)
    (nonempty : s.Nonempty) (directed : DirectedOn (· ≥ ·) s) : sInf s ∈ C := by
  have := nonempty.to_subtype
  have := directed.isCodirectedOrder
  have limit := InfConvergenceClass.tendsto_coe_atBot_isGLB _ s (isGLB_sInf s)
  exact closed.mem_of_tendsto limit (.of_forall fun a => subset a.2)
theorem CompleteMetricLattice.exists_minimal_of_isClosed {s : Set L} (closed : IsClosed s) :
    ∀ b ∈ s, ∃ a ≤ b, Minimal (· ∈ s) a :=
  zorn_ge_nonempty₀ s fun c subset chain b mem =>
    ⟨sInf c, closed.sInf_mem_of_directedOn subset ⟨b, mem⟩ chain.directedOn, fun _ => sInf_le⟩
noncomputable abbrev CompleteMetricLattice.ofClosure {s : Set L} (bot : ⊥ ∈ s)
    (top : ⊤ ∈ s) : CompleteMetricLattice (closure (latticeClosure s)) where
  toLattice := Subtype.lattice
    (fun _ _ ha hb => map_mem_closure₂ continuous_sup ha hb isSublattice_latticeClosure.supClosed)
    (fun _ _ ha hb => map_mem_closure₂ continuous_inf ha hb isSublattice_latticeClosure.infClosed)
  toBoundedOrder := Subtype.boundedOrder
    (subset_closure (subset_latticeClosure bot)) (subset_closure (subset_latticeClosure top))
  val a := val a.1
  val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
  dist_eq a b := dist_eq a.1 b.1
  toCompleteSpace := isClosed_closure.completeSpace_coe
  val_bot := val_bot (L := L)
theorem MetricLatticeHom.exists_extension_of_dense (dense : Dense (S : Set L)) {g : L → L'}
    (mono : Monotone g) (top_le : val (⊤ : L') ≤ val (⊤ : L))
    (val_eq : ∀ a ∈ S, val (g a) = val a) :
    ∃ f : MetricLatticeHom L L', ∀ a ∈ S, f a = g a := by
  have dist_le (a b : S) : dist (g a) (g b) ≤ dist a.1 b :=
    dist_apply_le_of_val_sub_le mono <| by
      rw [val_eq _ (S.sup_mem a.2 b.2), val_eq _ (S.inf_mem a.2 b.2)]
  replace dense := dense.denseRange_val
  obtain ⟨f, continuous, f_apply⟩ := dense.exists_continuous_extension dist_le
  have monotone : Monotone f := .of_map_inf_le_left <|
    dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun a b => by
      simpa only [f_apply ⟨_, S.inf_mem a.2 b.2⟩, f_apply] using mono inf_le_left
  have val_map (x : L) : val (f x) = val x :=
    dense.induction_on x (isClosed_eq (continuous_val.comp continuous) continuous_val) fun a => by
      rw [f_apply, val_eq _ a.2]
  have map_top' : f ⊤ = ⊤ := eq_top_of_val_top_le (top_le.trans (val_map ⊤).ge)
  exact ⟨{ toFun := f, monotone' := monotone, val_map, map_top' }, fun a ha => f_apply ⟨a, ha⟩⟩
end
