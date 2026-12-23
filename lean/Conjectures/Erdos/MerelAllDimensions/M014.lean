import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M011
import Conjectures.Erdos.MerelAllDimensions.M012

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Curve.Place
section
open IntermediateField Module Polynomial WithZero
noncomputable section
theorem WithZero.lt_exp_iff_le_exp_sub_one {a : ℤᵐ⁰} {n : ℤ} : a < exp n ↔ a ≤ exp (n - 1) := by
  rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, sub_add_cancel]
section
namespace Curve
end Curve
open Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable (k) in
def Curve.fibre (f : K) (a : k) : Set (Place k K) := {P | P.1 (f - algebraMap k K a) < 1}
section Fibre
variable {P : Place k K} {f g : K} {a b : k}
theorem Curve.mem_fibre : P ∈ fibre k f a ↔ P.1 (f - algebraMap k K a) < 1 := .rfl
theorem Curve.Place.aeval_mem_fibre {σ : Type*} {z : σ → K} {p : σ → k}
    (hP : ∀ i, P ∈ fibre k (z i) (p i)) (H : MvPolynomial σ k) :
    P ∈ fibre k (MvPolynomial.aeval z H) (MvPolynomial.eval p H) :=
  P.1.map_aeval_sub_eval_lt_one P.algebraMap_mem_ring hP H
variable (hf : P ∈ fibre k f a)
include hf
theorem Curve.fibre.valuation_le_one : P.1 f ≤ 1 := by
  simpa using P.1.map_add_le hf.le (P.algebraMap_mem_ring a)
theorem Curve.fibre.valuation_eq_one (ne : a ≠ 0) : P.1 f = 1 := by
  have unit : P.1 (algebraMap k K a) = 1 := P.2.2 a ne
  simpa using (P.1.map_add_eq_of_lt_right (hf.trans_eq unit.symm)).trans unit
theorem Curve.fibre.transcendental (ne : f ≠ algebraMap k K a) : Transcendental k f := fun algebraic ↦
  P.1.transcendental_of_ne_one k _ (sub_ne_zero.2 ne) hf.ne
    (algebraic.sub (isAlgebraic_algebraMap a))
theorem Curve.mul_mem_fibre (hg : P ∈ fibre k g b) : P ∈ fibre k (f * g) (a * b) := by
  simpa [mem_fibre] using
    P.1.map_mul_sub_mul_lt hf hg (P.algebraMap_mem_ring a) (P.algebraMap_mem_ring b)
theorem Curve.smul_mem_fibre (c : k) : P ∈ fibre k (c • f) (c * a) := by
  rw [Algebra.smul_def]
  exact mul_mem_fibre (by simp [mem_fibre]) hf
theorem Curve.pow_mem_fibre (n : ℕ) : P ∈ fibre k (f ^ n) (a ^ n) := by
  simpa [mem_fibre] using P.1.map_pow_sub_pow_lt hf (P.algebraMap_mem_ring a) n
theorem Curve.inv_mem_fibre (ne : a ≠ 0) : P ∈ fibre k f⁻¹ a⁻¹ := by
  simpa [mem_fibre] using P.1.inversion_estimate (γ := 1) (by simpa)
    (by simpa [P.2.2 a ne] using mem_fibre.1 hf)
end Fibre
section
namespace Curve.Place
end Curve.Place
open Curve.Place
variable (P : Place k K)
variable {f g : K}
theorem Curve.Place.mem_ring_iff : f ∈ P.ring ↔ P.1 f ≤ 1 := Iff.rfl
theorem Curve.Place.valuation_ring_lt_one_iff : P.ring.valuation f < 1 ↔ P.1 f < 1 :=
  P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm
theorem Curve.Place.valuation_eq_exp_neg_ord (hf : f ≠ 0) : P.1 f = exp (-P.ord f) :=
  P.1.apply_eq_exp_neg_ord hf
theorem Curve.Place.ord_eq_neg_of_valuation_eq_exp {n : ℤ} (hf : P.1 f = exp n) : P.ord f = -n := by
  rw [ord, Valuation.ord, hf, log_exp]
theorem Curve.Place.ne_zero_of_valuation_eq {n : ℤ} (hf : P.1 f = exp n) : f ≠ 0 :=
  P.1.ne_zero_iff.1 (hf.trans_ne exp_ne_zero)
theorem Curve.Place.valuation_le_exp_iff (hf : f ≠ 0) {n : ℤ} : P.1 f ≤ exp n ↔ -n ≤ P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, exp_le_exp, neg_le]
theorem Curve.Place.valuation_le_one_iff : P.1 f ≤ 1 ↔ 0 ≤ P.ord f := P.1.ord_nonneg_iff.symm
theorem Curve.Place.valuation_lt_one_iff (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.ord f := (P.1.ord_pos_iff hf).symm
theorem Curve.Place.one_lt_valuation_iff : 1 < P.1 f ↔ P.ord f < 0 := by
  simpa only [not_le] using P.valuation_le_one_iff.not
theorem Curve.Place.valuation_lt_one_of_ord_pos (pos : 0 < P.ord f) : P.1 f < 1 :=
  (P.valuation_lt_one_iff fun zero ↦ by simp [zero] at pos).2 pos
theorem Curve.Place.valuation_smul {a : k} (ha : a ≠ 0) (f : K) : P.1 (a • f) = P.1 f := by
  rw [Algebra.smul_def, map_mul, Valuation.IsTrivialOn.eq_one a ha, one_mul]
theorem Curve.Place.ord_smul {a : k} (ha : a ≠ 0) (f : K) : P.ord (a • f) = P.ord f :=
  P.1.ord_congr (P.valuation_smul ha f)
@[simp] theorem Curve.Place.valuation_uniformizer : P.1 P.uniformizer = exp (-1) :=
  (P.2.1 (exp (-1))).choose_spec
@[simp] theorem Curve.Place.ord_uniformizer : P.ord P.uniformizer = 1 :=
  P.ord_eq_neg_of_valuation_eq_exp P.valuation_uniformizer
theorem Curve.Place.uniformizer_ne_zero : P.uniformizer ≠ 0 := P.ne_zero_of_valuation_eq P.valuation_uniformizer
theorem Curve.Place.mem_ring_of_ord_eq_one (hf : P.ord f = 1) : f ∈ P.ring :=
  P.valuation_le_one_iff.2 (by omega)
theorem Curve.Place.uniformizer_mem_ring : P.uniformizer ∈ P.ring := P.mem_ring_of_ord_eq_one P.ord_uniformizer
theorem Curve.Place.valuation_mul_le_exp_iff (hg : g ≠ 0) {n : ℤ} :
    P.1 (f * g) ≤ exp n ↔ P.1 f ≤ exp (P.ord g + n) := by
  rw [map_mul, P.valuation_eq_exp_neg_ord hg, exp_neg, mul_inv_le_iff₀' exp_pos, exp_add]
theorem Curve.Place.ord_eq_zero_of_isAlgebraic (hf : IsAlgebraic k f) : P.ord f = 0 := by
  obtain rfl | hf₀ := eq_or_ne f 0
  · simp
  exact (P.1.ord_eq_zero_iff hf₀).2 (by_contra (P.1.transcendental_of_ne_one k f hf₀ · hf))
@[simp] theorem Curve.Place.ord_algebraMap (a : k) : P.ord (algebraMap k K a) = 0 :=
  P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap a)
theorem Curve.Place.transcendental_of_ord_ne_zero (hf : P.ord f ≠ 0) : Transcendental k f :=
  mt P.ord_eq_zero_of_isAlgebraic hf
theorem Curve.Place.transcendental_uniformizer : Transcendental k P.uniformizer :=
  P.transcendental_of_ord_ne_zero (by simp)
theorem Curve.Place.valuation_aeval_le_one (hf : P.1 f ≤ 1) (p : k[X]) : P.1 (aeval f p) ≤ 1 :=
  aeval_algebraMap_apply K (⟨f, hf⟩ : P.ring) p ▸ (aeval (⟨f, hf⟩ : P.ring) p).2
theorem Curve.Place.valuation_eq_exp_neg_one_of_ord_eq_one {u : K} (hu : P.ord u = 1) : P.1 u = exp (-1) := by
  rw [P.valuation_eq_exp_neg_ord (Valuation.ne_zero_of_ord_eq_one hu), hu]
theorem Curve.Place.valuation_le_exp_neg_one (hf : P.1 f < 1) : P.1 f ≤ exp (-1) :=
  (lt_exp_iff_le_exp_sub_one (n := 0)).1 hf
theorem Curve.Place.valuation_aeval_of_one_lt (hf : 1 < P.1 f) {p : k[X]} (hp : p ≠ 0) :
    P.1 (aeval f p) = P.1 f ^ p.natDegree :=
  valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X f hf hp
instance : P.1.IsNontrivial := ⟨P.uniformizer, by simp, by simp⟩
theorem Curve.Place.ring_ne_top : P.ring ≠ ⊤ := P.1.valuationSubring_eq_top_iff.not_left.2 inferInstance
instance : IsDiscreteValuationRing P.ring := P.1.valuationSubring_isDiscreteValuationRing
theorem Curve.Place.eq_of_ring_le {P Q : Place k K} (hPQ : P.ring ≤ Q.ring) : P = Q := by
  have equiv : P.1.IsEquiv Q.1 := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (ValuationSubring.eq_of_le_of_ne_top P.ring hPQ Q.ring_ne_top)
  exact Subtype.ext (equiv.eq_of_ord_eq_one P.ord_uniformizer Q.ord_uniformizer)
theorem Curve.Place.maximalIdeal_eq_span {u : P.ring} (hu : P.ord u = 1) :
    IsLocalRing.maximalIdeal P.ring = Ideal.span {u} :=
  Valuation.IsUniformizer.is_generator (v := P.1) <| by
    simp [Valuation.IsUniformizer.iff, P.valuation_eq_exp_neg_one_of_ord_eq_one hu,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective P.2.1]
theorem Curve.Place.residue_eq_zero_iff (f : P.ring) : IsLocalRing.residue P.ring f = 0 ↔ P.1 f < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact P.1.mem_maximalIdeal_iff
theorem Curve.Place.algebraMap_eq_residue_iff (a : k) (f : P.ring) :
    algebraMap k P.ResidueField a = IsLocalRing.residue P.ring f ↔ P ∈ fibre k f.1 a := by
  rw [eq_comm, ← sub_eq_zero]
  exact P.residue_eq_zero_iff (f - algebraMap k P.ring a)
theorem Curve.Place.deg_eq_one_iff : P.deg = 1 ↔ ∀ f, P.1 f ≤ 1 → ∃ a, P ∈ fibre k f a := by
  rw [deg, Algebra.finrank_eq_one_iff_bijective_algebraMap, Function.Bijective,
    and_iff_right (algebraMap k P.ResidueField).injective, Function.Surjective,
    IsLocalRing.residue_surjective.forall]
  simp only [algebraMap_eq_residue_iff, Subtype.forall, mem_ring_iff]
variable {P} in
theorem Curve.fibre.value_eq {a : k} (ha : P ∈ fibre k f a) : P.value f = a := by
  lift f to P.ring using fibre.valuation_le_one ha
  have regular : (IsScalarTower.toAlgHom k P.ring K).toLinearMap.leftInverse f = f :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 Subtype.val_injective) f
  have constant : IsScalarTower.toAlgHom k P.ring P.ResidueField f = algebraMap k _ a :=
    ((P.algebraMap_eq_residue_iff a f).2 ha).symm
  simp only [value, LinearMap.comp_apply, regular, AlgHom.toLinearMap_apply, constant]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (algebraMap k _).injective) a
variable {P} in
theorem Curve.fibre.unique {a b : k} (ha : P ∈ fibre k f a) (hb : P ∈ fibre k f b) : a = b :=
  (fibre.value_eq ha).symm.trans (fibre.value_eq hb)
theorem Curve.Place.valuation_lt_one_iff_of_mem_fibre {a : k} (ha : P ∈ fibre k f a) : P.1 f < 1 ↔ a = 0 :=
  ⟨fun hf ↦ by_contra fun ne ↦ hf.ne (fibre.valuation_eq_one ha ne),
    fun zero ↦ by simpa [mem_fibre, zero] using ha⟩
theorem Curve.Place.value_eq_zero (hf : P.1 f < 1) : P.value f = 0 :=
  fibre.value_eq (by simpa [mem_fibre])
@[simp] theorem Curve.Place.value_algebraMap (a : k) : P.value (algebraMap k K a) = a :=
  fibre.value_eq (by simp [mem_fibre])
@[simp] theorem Curve.Place.value_one : P.value 1 = 1 := by simpa using P.value_algebraMap 1
variable (hP : P.deg = 1)
include hP
theorem Curve.Place.isIntegrallyClosedIn_of_deg_eq_one : IsIntegrallyClosedIn k K := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k K).injective, fun {f} hf ↦ ?_⟩
  have regular : P.1 f ≤ 1 :=
    P.valuation_le_one_iff.mpr (P.ord_eq_zero_of_isAlgebraic hf.isAlgebraic).ge
  obtain ⟨a, value⟩ := P.deg_eq_one_iff.mp hP f regular
  exact ⟨a, by_contra fun ne ↦ fibre.transcendental value (Ne.symm ne) hf.isAlgebraic⟩
theorem Curve.Place.mem_fibre_value (hf : P.1 f ≤ 1) : P ∈ fibre k f (P.value f) := by
  obtain ⟨a, ha⟩ := P.deg_eq_one_iff.mp hP f hf
  rwa [fibre.value_eq ha]
theorem Curve.Place.value_eq_zero_iff (hf : P.1 f ≤ 1) : P.value f = 0 ↔ P.1 f < 1 :=
  (P.valuation_lt_one_iff_of_mem_fibre (P.mem_fibre_value hP hf)).symm
theorem Curve.Place.value_mul (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) : P.value (f * g) = P.value f * P.value g :=
  fibre.value_eq (mul_mem_fibre (P.mem_fibre_value hP hf) (P.mem_fibre_value hP hg))
theorem Curve.Place.isAlgHomOn_value : IsAlgHomOn k P.value P.ring where
  map_one := P.value_one
  map_add _ _ := map_add ..
  map_mul := P.value_mul hP
  algebraMap_mem := P.algebraMap_mem_ring
  map_algebraMap := P.value_algebraMap
theorem Curve.Place.value_pow (hf : P.1 f ≤ 1) (n : ℕ) : P.value (f ^ n) = P.value f ^ n :=
  (P.isAlgHomOn_value hP).map_pow hf n
theorem Curve.Place.value_ne_zero (hf : P.1 f = 1) : P.value f ≠ 0 :=
  (P.value_eq_zero_iff hP hf.le).not.2 hf.not_lt
end
end
end
end

-- Lib.Elimination.Ball
section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R']
def smallPolyValues (g : ℕ) (S : Set R) : Set R :=
  {a | IsSignedMonomialSum S (2 ^ g) g a}
noncomputable def smallPolysOver (g : ℕ) (S : Set R) (τ : Type*) : Set (MvPolynomial τ R) :=
  smallPolyValues g (C '' S ∪ range X)
noncomputable abbrev smallUnivariatePolys (g : ℕ) (S : Set R) : Set (Polynomial R) :=
  smallPolyValues g (insert .X (.C '' S))
def HasSmallRelation (g : ℕ) (S : Set R) (t : τ → R) : Prop :=
  ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ eval t P = 0
def smallPolyRoots (g : ℕ) (S : Set R) : Set R :=
  {a | ∃ P ∈ smallUnivariatePolys g S, P ≠ 0 ∧ P.IsRoot a}
def smallFractions (g : ℕ) (S : Set R) : Set R :=
  {a | ∃ p ∈ smallPolyValues g S, ∃ q ∈ smallPolyValues g S, IsUnit q ∧ q * a = p}
variable {σ : GrowthScale} {s t g g' : ℕ} {S T : Set R} {a b : R}
theorem PolySizeLE.natAbs_coeff_le {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (m : ι →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ g := by
  simpa using (Finset.sum_le_sum_of_ne_zero (s := {m}) (by simp)).trans hP.2
theorem map_mem_smallPolyValues {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F)
    {S' : Set R'}
    (hS : MapsTo φ S S') (ha : a ∈ smallPolyValues g S) : φ a ∈ smallPolyValues g S' :=
  ha.map_of_degree_one φ fun _ hx => .of_mem (hS hx)
theorem smallPolyValues_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolyValues g S ⊆ smallPolyValues g' T := fun _ ha =>
  (ha.mono_left hS).mono (by gcongr) hg
theorem mem_smallPolyValues_range_X {P : MvPolynomial ι ℤ} :
    P ∈ smallPolyValues g (range X) ↔ PolySizeLE g P :=
  isSignedMonomialSum_range_X
theorem image_smallPolyValues (φ : R →+* R') :
    φ '' smallPolyValues g S = smallPolyValues g (φ '' S) :=
  Set.ext fun _ => (IsSignedMonomialSum.image_iff φ).symm
theorem mem_smallPolyValues_iff_exists_aeval {k A τ : Type*} [CommRing k] {S : Set k} [CommRing A]
    [Algebra k A] {t : τ → A} {a : A} : a ∈ smallPolyValues g (algebraMap k A '' S ∪ range t) ↔
      ∃ P ∈ smallPolysOver g S τ, aeval t P = a := by
  have image : algebraMap k A '' S ∪ range t = (aeval t).toRingHom '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp, Function.comp_def]
  rw [image, ← image_smallPolyValues]
  rfl
theorem mem_smallPolyValues_range {x : ι → R} :
    a ∈ smallPolyValues g (range x) ↔ ∃ P : MvPolynomial ι ℤ, PolySizeLE g P ∧ aeval x P = a := by
  simpa [smallPolysOver, mem_smallPolyValues_range_X] using
    mem_smallPolyValues_iff_exists_aeval (k := ℤ) (S := ∅) (t := x)
theorem PolySizeLE.aeval_mem {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (x : ι → R) :
    aeval x P ∈ smallPolyValues g (range x) :=
  mem_smallPolyValues_range.2 ⟨P, hP, rfl⟩
theorem smallPolyValues_subset_subring {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (h : S ⊆ B) : smallPolyValues g S ⊆ B := fun _ ha => ha.mem_of_subset h
theorem mem_smallPolyValues_self (hg : 1 ≤ g) (ha : a ∈ S) : a ∈ smallPolyValues g S :=
  (IsSignedMonomialSum.of_mem ha).mono Nat.one_le_two_pow hg
theorem intCast_mem_smallPolyValues {n : ℤ} (hn : n.natAbs ≤ 2 ^ g) :
    (n : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.intCast n hn
theorem zero_mem_smallPolyValues : (0 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.zero
theorem one_mem_smallPolyValues : (1 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.one.mono Nat.one_le_two_pow le_rfl
theorem polySizeLE_one : PolySizeLE g (1 : MvPolynomial ι ℤ) :=
  mem_smallPolyValues_range_X.1 one_mem_smallPolyValues
theorem natCast_mem_smallPolyValues_of_le_two_pow {n : ℕ} (hn : n ≤ 2 ^ g) :
    (n : R) ∈ smallPolyValues g S := by
  simpa using intCast_mem_smallPolyValues (n := n) hn
theorem natCast_mem_smallPolyValues {n : ℕ} (hn : n ≤ g) : (n : R) ∈ smallPolyValues g S :=
  natCast_mem_smallPolyValues_of_le_two_pow (hn.trans Nat.lt_two_pow_self.le)
theorem mem_smallPolyValues_empty :
    a ∈ smallPolyValues g ∅ ↔ ∃ n : ℤ, n.natAbs ≤ 2 ^ g ∧ (n : R) = a := by
  refine ⟨fun ha => ?_, fun ⟨n, hn, eq⟩ => eq ▸ intCast_mem_smallPolyValues hn⟩
  rw [← range_eq_empty (Empty.elim : Empty → R), mem_smallPolyValues_range] at ha
  obtain ⟨P, hP, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := C_surjective Empty P
  exact ⟨n, by simpa only [coeff_zero_C] using hP.natAbs_coeff_le 0, by simp⟩
theorem ofNat_mem_smallPolyValues {n : ℕ} [n.AtLeastTwo] (hn : n ≤ g) :
    (ofNat(n) : R) ∈ smallPolyValues g S :=
  natCast_mem_smallPolyValues hn
theorem neg_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) : -a ∈ smallPolyValues g S :=
  ha.neg
theorem add_mem_smallPolyValues_of_lt {k : ℕ} (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) (lt : max g g' < k) : a + b ∈ smallPolyValues k S :=
  have sum : a + b ∈ smallPolyValues (max g g' + 1) S :=
    ((smallPolyValues_mono le_sup_left .rfl ha).add
      (smallPolyValues_mono le_sup_right .rfl hb)).mono (by omega) (Nat.le_succ _)
  smallPolyValues_mono lt .rfl sum
theorem sub_mem_smallPolyValues_of_lt {k : ℕ} (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) (lt : max g g' < k) : a - b ∈ smallPolyValues k S :=
  sub_eq_add_neg a b ▸ add_mem_smallPolyValues_of_lt ha (neg_mem_smallPolyValues hb) lt
theorem sub_mem_smallPolyValues_succ_of_mem (ha : a ∈ S) (hb : b ∈ smallPolyValues g S) :
    a - b ∈ smallPolyValues (g + 1) S :=
  have member : IsSignedMonomialSum S (2 ^ g) (g + 1) a :=
    .mono (.of_mem ha) Nat.one_le_two_pow g.succ_pos
  (member.sub (hb.mono le_rfl g.le_succ)).mono (by omega) le_rfl
theorem mul_mem_smallPolyValues_add (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) : a * b ∈ smallPolyValues (g + g') S :=
  (ha.mul hb).mono (pow_add 2 g g').ge le_rfl
theorem sum_mem_smallPolyValues_add {I : Finset ι} {u : ι → R} (hI : I.card ≤ 2 ^ g')
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) : ∑ i ∈ I, u i ∈ smallPolyValues (g' + g) S :=
  (IsSignedMonomialSum.sum hu).mono (by simpa [pow_add] using hI) le_add_self
theorem prod_mem_smallPolyValues_mul {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∏ i ∈ I, u i ∈ smallPolyValues (I.card * g) S :=
  (IsSignedMonomialSum.prod hu).mono (by simp [pow_mul']) (by simp)
theorem prod_pow_mem_smallPolyValues [Fintype ι] {u : ι → R} {n : ι → ℕ} (hu : ∀ i, u i ∈ S)
    (hn : ∀ i, n i ≤ g) : ∏ i, u i ^ n i ∈ smallPolyValues (Fintype.card ι * g) S :=
  prod_mem_smallPolyValues_mul fun i _ ↦
    (IsSignedMonomialSum.pow_of_mem (hu i) _).mono Nat.one_le_two_pow (hn i)
theorem eventually_mem_smallPolyValues (ha : a ∈ Subring.closure S) :
    ∀ᶠ g in Filter.atTop, a ∈ smallPolyValues g S := by
  obtain ⟨P, rfl⟩ : a ∈ (aeval (R := ℤ) (Subtype.val : S → R)).range := by
    rwa [← Algebra.adjoin_eq_range, Algebra.adjoin_int]
  let g := P.totalDegree + ∑ m ∈ P.support, (P.coeff m).natAbs
  have size : PolySizeLE g P := ⟨le_self_add, le_add_self.trans g.lt_two_pow_self.le⟩
  filter_upwards [Filter.eventually_ge_atTop g] with _ le
  exact smallPolyValues_mono le Subtype.range_coe.subset (size.aeval_mem _)
theorem pow_mem_smallPolyValues_mul (ha : a ∈ smallPolyValues g S) (n : ℕ) :
    a ^ n ∈ smallPolyValues (n * g) S :=
  (ha.pow n).mono (pow_mul' 2 n g).ge le_rfl
theorem sub_mem_smallPolyValues_one (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ smallPolyValues 1 S :=
  IsSignedMonomialSum.sub (.of_mem ha) (.of_mem hb)
theorem pow_mul_mem_smallPolyValues {δ : R} (ha : a ∈ smallPolyValues g T)
    (hδ : δ ∈ smallPolyValues g' S) (hT : ∀ u ∈ T, δ * u ∈ smallPolyValues g' S) :
    δ ^ g * a ∈ smallPolyValues (g * (g' + 1)) S :=
  (ha.pow_mul_map (RingHom.id R) hδ hT).mono
    (le_of_eq (by ring)) (Nat.mul_le_mul_left g g'.le_succ)
theorem smallPolyValues_smallPolyValues_subset :
    smallPolyValues g (smallPolyValues g' S) ⊆ smallPolyValues (g * (g' + 1)) S := fun _ ha => by
  simpa using pow_mul_mem_smallPolyValues ha one_mem_smallPolyValues (by simp)
theorem ncard_smallPolyValues_le (hS : S.Finite) :
    (smallPolyValues g S).Finite ∧
      (smallPolyValues g S).ncard ≤ 2 ^ ((g + 2) * (g + 1) ^ S.ncard) := by
  classical
  have := hS.fintype
  obtain ⟨T, card_le, mem⟩ :=
    exists_finset_card_le_of_totalDegree_le (σ := S) (Finset.Icc (-2 ^ g : ℤ) (2 ^ g)) g
  have subset : smallPolyValues g S ⊆ T.image (aeval Subtype.val) := fun a ha => by
    obtain ⟨P, size, rfl⟩ := (mem_smallPolyValues_range (x := ((↑) : S → R))).1 (by simpa using ha)
    refine Finset.mem_image_of_mem _ (mem P size.1 fun m => ?_)
    rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
    exact_mod_cast size.natAbs_coeff_le m
  have card_Icc : (Finset.Icc (-2 ^ g : ℤ) (2 ^ g)).card ≤ 2 ^ (g + 2) := by
    rw [Int.card_Icc, Int.toNat_le]
    grind [pow_add, Nat.two_pow_pos g]
  refine ⟨(Finset.finite_toSet _).subset subset, (ncard_le_ncard subset).trans ?_⟩
  calc _ ≤ T.card := by grw [ncard_coe_finset, Finset.card_image_le]
    _ ≤ (2 ^ (g + 2)) ^ (g + 1) ^ Fintype.card S := by grw [card_le, card_Icc]
    _ = _ := by rw [pow_mul, ncard_eq_toFinset_card', toFinset_card]
theorem finite_setOf_polySizeLE [Finite ι] : {P : MvPolynomial ι ℤ | PolySizeLE g P}.Finite :=
  (ncard_smallPolyValues_le (finite_range X)).1.subset fun _ ↦ mem_smallPolyValues_range_X.2
theorem ncard_smallPolyValues_le_two_pow (hS : S.Finite) (card : S.ncard ≤ σ.dim (s + 1)) :
    (smallPolyValues (σ s) S).ncard ≤ 2 ^ σ (s + 3) :=
  (ncard_smallPolyValues_le hS).2.trans <| Nat.pow_le_pow_right two_pos <| GrowthScale.mul_le
    (GrowthScale.add_le (σ.mono s.le_succ) (σ.two_le _))
    (GrowthScale.pow_le_size_succ_of_le_dim (GrowthScale.add_le le_rfl (σ.one_le s)) card)
theorem mem_smallPolyValues_of_le (ha : a ∈ smallPolyValues (σ s) S) (hst : s ≤ t) :
    a ∈ smallPolyValues (σ t) S :=
  smallPolyValues_mono (σ.mono hst) Subset.rfl ha
theorem mem_smallPolyValues_of_mem (ha : a ∈ S) :
    a ∈ smallPolyValues (σ s) S := mem_smallPolyValues_self (σ.one_le s) ha
theorem add_mem_smallPolyValues (ha : a ∈ smallPolyValues (σ s) S)
    (hb : b ∈ smallPolyValues (σ s) S) :
    a + b ∈ smallPolyValues (σ (s + 1)) S := add_mem_smallPolyValues_of_lt ha hb (by simp [σ.strictMono.lt_iff_lt])
theorem sub_mem_smallPolyValues (ha : a ∈ smallPolyValues (σ s) S)
    (hb : b ∈ smallPolyValues (σ s) S) :
    a - b ∈ smallPolyValues (σ (s + 1)) S :=
  sub_eq_add_neg a b ▸ add_mem_smallPolyValues ha (neg_mem_smallPolyValues hb)
theorem mul_mem_smallPolyValues (ha : a ∈ smallPolyValues (σ s) S)
    (hb : b ∈ smallPolyValues (σ s) S) :
    a * b ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (mul_mem_smallPolyValues_add ha hb)
theorem pow_mem_smallPolyValues {n : ℕ} (ha : a ∈ smallPolyValues (σ s) S) (hn : n ≤ σ s) :
    a ^ n ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.mul_le hn le_rfl) Subset.rfl
    (pow_mem_smallPolyValues_mul ha n)
theorem sum_mem_smallPolyValues {I : Finset ι} {u : ι → R} (hI : I.card ≤ 2 ^ σ s)
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues (σ s) S) :
    ∑ i ∈ I, u i ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (sum_mem_smallPolyValues_add hI hu)
theorem prod_mem_smallPolyValues {I : Finset ι} {u : ι → R} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues (σ s) S) :
    ∏ i ∈ I, u i ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.mul_le hI le_rfl) Subset.rfl
    (prod_mem_smallPolyValues_mul hu)
theorem det_mem_smallPolyValues_of_le [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S)
    (le : Fintype.card ι * (g + Fintype.card ι) ≤ g' := by simp) :
    M.det ∈ smallPolyValues g' S := by
  refine smallPolyValues_mono le subset_rfl ?_
  rw [Matrix.det_apply', mul_add, add_comm]
  refine sum_mem_smallPolyValues_add ?_ fun π _ => ?_
  · grw [Finset.card_univ, Fintype.card_perm, Nat.factorial_le_pow, pow_mul, ← Nat.lt_two_pow_self]
  ·
    simpa using mul_mem_smallPolyValues_add (intCast_mem_smallPolyValues (g := 0) (by simp))
      (prod_mem_smallPolyValues_mul (I := .univ) fun i _ => hM (π i) i)
theorem det_mem_smallPolyValues [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hι : Fintype.card ι ≤ σ s)
    (hM : ∀ i j, M i j ∈ smallPolyValues (σ s) S) : M.det ∈ smallPolyValues (σ (s + 2)) S :=
  det_mem_smallPolyValues_of_le hM <| GrowthScale.mul_le
    (GrowthScale.le_size_of_level_le hι s.le_succ) (GrowthScale.add_le le_rfl hι)
theorem sum_mem_smallPolyValues_add_card {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∑ i ∈ I, u i ∈ smallPolyValues (g + I.card) S := add_comm g _ ▸ sum_mem_smallPolyValues_add Nat.lt_two_pow_self.le hu
theorem mul_apply_mem_smallPolyValues_add [Fintype ι] {κ : Type*} {M : Matrix κ ι R}
    {N : Matrix ι τ R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S) (hN : ∀ i j, N i j ∈ smallPolyValues g' S) (i : κ)
    (j : τ) : (M * N) i j ∈ smallPolyValues (g + g' + Fintype.card ι) S :=
  sum_mem_smallPolyValues_add_card fun k _ => mul_mem_smallPolyValues_add (hM i k) (hN k j)
theorem mem_smallPolyValues_trans (ha : a ∈ smallPolyValues (σ s) T)
    (hT : T ⊆ smallPolyValues (σ s) S) :
    a ∈ smallPolyValues (σ (s + 2)) S :=
  smallPolyValues_mono
    (GrowthScale.mul_le (σ.mono s.le_succ) (GrowthScale.add_le le_rfl (σ.one_le s))) Subset.rfl
    (smallPolyValues_smallPolyValues_subset (smallPolyValues_mono le_rfl hT ha))
theorem derivation_mem_smallPolyValues_add {k : Type*} [CommRing k] [Algebra k R]
    (D : Derivation k R R) {G : Set R} (ha : a ∈ smallPolyValues g G) (hG : G ⊆ S)
    (hD : MapsTo D G (smallPolyValues g' S)) : D a ∈ smallPolyValues (g + g' + g) S :=
  (ha.derivation D hG hD).mono
    (by simp [pow_add, g.lt_two_pow_self.le]) le_self_add
end Size
end

-- Lib.Elimination.Polynomial.Ball
section
open MvPolynomial Set
section
namespace Size
end Size
open Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}
theorem Size.totalDegree_le_of_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) :
    P.totalDegree ≤ g :=
  hP.totalDegree_le
theorem Size.finite_smallPolysOver [Finite τ] (hS : S.Finite) : (smallPolysOver g S τ).Finite :=
  (ncard_smallPolyValues_le ((hS.image C).union (finite_range X))).1
theorem Set.ncard_range_le_card {α κ : Type*} [Fintype κ] (y : κ → α) :
    (range y).ncard ≤ Fintype.card κ :=
  (Finite.card_range_le y).trans_eq Nat.card_eq_fintype_card
theorem Size.ncard_smallPolysOver_le [Fintype τ] (hS : S.Finite) {n : ℕ}
    (card : S.ncard + Fintype.card τ ≤ n) :
    (smallPolysOver g S τ).ncard ≤ 2 ^ ((g + 2) * (g + 1) ^ n) := by
  grw [smallPolysOver, (ncard_smallPolyValues_le ((hS.image C).union (finite_range X))).2,
    ncard_union_le, ncard_image_le hS, ncard_range_le_card, card]
theorem Size.coeff_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (m : τ →₀ ℕ) :
    P.coeff m ∈ smallPolyValues g S :=
  hP.map_of_monomial (coeffAddMonoidHom m) fun n c N k hc le ↦ by
    classical
    rw [coeffAddMonoidHom_apply, coeff_monomial]
    split_ifs
    · exact hc.mono le_rfl (by omega)
    · exact .zero
theorem Size.smallPolysOver_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolysOver g S τ ⊆ smallPolysOver g' T τ :=
  smallPolyValues_mono hg (by gcongr)
theorem Size.X_mem_smallPolysOver (i : τ) : X i ∈ smallPolysOver 1 S τ :=
  mem_smallPolyValues_self le_rfl (.inr (mem_range_self i))
theorem Size.X_pow_mem_smallPolysOver (i : τ) (m : ℕ) : X i ^ m ∈ smallPolysOver m S τ := by
  simpa using! pow_mem_smallPolyValues_mul (X_mem_smallPolysOver i) m
theorem Size.C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    (C a : MvPolynomial τ R) ∈ smallPolyValues g (C '' S ∪ range X) :=
  map_mem_smallPolyValues C (fun _ hx => Or.inl (mem_image_of_mem _ hx)) ha
theorem Size.monomial_mem_smallPolysOver_add (ha : a ∈ smallPolyValues g S) {m : τ →₀ ℕ}
    (hm : m.degree ≤ g') : monomial m a ∈ smallPolysOver (g + g') S τ :=
  (ha.monomial m).mono (Nat.pow_le_pow_right two_pos le_self_add)
    (by gcongr)
theorem Size.weightedHomogeneousComponent_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (w : τ → ℕ)
    (e : ℕ) : weightedHomogeneousComponent w e P ∈ smallPolysOver g S τ :=
  hP.map_of_monomial (weightedHomogeneousComponent w e).toAddMonoidHom fun m c N k hc le ↦ by
    rw [LinearMap.toAddMonoidHom_coe,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w m c rfl)]
    split_ifs
    · exact (hc.monomial m).mono le_rfl le
    · exact .zero
theorem Size.mem_smallPolysOver_of_totalDegree_le [Fintype τ] {d : ℕ} (deg : P.totalDegree ≤ d)
    (hP : ∀ m ∈ P.support, P.coeff m ∈ smallPolyValues g S)
    (le : d * Fintype.card τ + (g + d) ≤ g') : P ∈ smallPolysOver g' S τ := by
  have few : P.support.card ≤ 2 ^ (d * Fintype.card τ) := by
    grw [card_support_le_pow_of_totalDegree_le deg, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  rw [P.as_sum]
  exact smallPolysOver_mono le subset_rfl <| sum_mem_smallPolyValues_add few fun m hm ↦
    monomial_mem_smallPolysOver_add (hP m hm) ((le_totalDegree hm).trans deg)
theorem Size.mem_smallPolysOver_coeffs [Fintype τ] {d : ℕ} (deg : P.totalDegree ≤ d)
    (le : d * Fintype.card τ + (1 + d) ≤ g) : P ∈ smallPolysOver g P.coeffs τ :=
  mem_smallPolysOver_of_totalDegree_le deg
    (fun m hm ↦ mem_smallPolyValues_self le_rfl (coeff_mem_coeffs m (mem_support_iff.1 hm))) le
theorem Size.mem_smallPolysOver_of_coeff [Fintype τ] (hτ : Fintype.card τ ≤ σ s)
    (deg : P.totalDegree ≤ σ s)
    (hP : ∀ m, P.coeff m ∈ smallPolyValues (σ s) S) : P ∈ smallPolysOver (σ (s + 2)) S τ :=
  mem_smallPolysOver_of_totalDegree_le deg (fun m _ ↦ hP m)
    (σ.add_le (σ.mul_le le_rfl hτ) (σ.add_le le_rfl le_rfl))
theorem Size.mem_smallPolysOver_univ [Fintype τ] (hτ : Fintype.card τ ≤ σ s)
    (deg : P.totalDegree ≤ σ s) : P ∈ smallPolysOver (σ (s + 2)) univ τ :=
  mem_smallPolysOver_of_coeff hτ deg fun _ ↦ mem_smallPolyValues_of_mem trivial
theorem Size.mem_smallPolysOver_singleton {F : MvPolynomial τ R} : F ∈ smallPolysOver g {a} τ ↔
    ∃ P : MvPolynomial (Option τ) ℤ, PolySizeLE g P ∧ aeval (fun o => o.elim (C a) X) P = F := by
  simpa [Option.range_eq, Function.comp_def, smallPolysOver] using!
    mem_smallPolyValues_range (x := fun o : Option τ => o.elim (C a) X)
theorem MvPolynomial.eval_aeval_optionElim (P : MvPolynomial (Option τ) ℤ) (a : R)
    (x : τ → R) :
    eval x (aeval (fun o => o.elim (C a) X) P) = aeval (fun o => o.elim a x) P := by
  rw [RingHom.map_aeval]
  congr 2 with (_ | i) <;> simp
theorem Size.eval_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (x : τ → R) :
    eval x P ∈ smallPolyValues g (S ∪ range x) := by
  simpa using (mem_smallPolyValues_iff_exists_aeval (t := x)).2 ⟨P, hP, rfl⟩
theorem Size.bind₁_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (hg' : 0 < g')
    {u : τ → MvPolynomial ι R}
    (hu : ∀ l, u l ∈ smallPolysOver g' S ι) : bind₁ u P ∈ smallPolysOver (g * (g' + 1)) S ι :=
  have generators : C '' S ∪ range u ⊆ smallPolysOver g' S ι :=
    union_subset (fun _ hc ↦ mem_smallPolyValues_self hg' (.inl hc)) (range_subset_iff.2 hu)
  smallPolyValues_smallPolyValues_subset <| smallPolyValues_mono le_rfl generators <|
    mem_smallPolyValues_iff_exists_aeval.2 ⟨P, hP, rfl⟩
theorem Size.pderiv_mem_smallPolysOver_add (hP : P ∈ smallPolysOver g S τ) (i : τ) :
    pderiv i P ∈ smallPolysOver (g + g) S τ := by
  classical
  refine derivation_mem_smallPolyValues_add (g' := 0) (pderiv i) hP .rfl ?_
  rintro _ (⟨c, -, rfl⟩ | ⟨j, rfl⟩) <;>
    simp [Pi.single_apply, apply_ite, one_mem_smallPolyValues, zero_mem_smallPolyValues]
theorem Size.pderiv_mem_smallPolysOver (hP : P ∈ smallPolysOver (σ s) S τ) (i : τ) :
    pderiv i P ∈ smallPolysOver (σ (s + 1)) S τ :=
  smallPolysOver_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (pderiv_mem_smallPolysOver_add hP i)
theorem Size.rename_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (f : τ → ι) :
    rename f P ∈ smallPolysOver g S ι :=
  map_mem_smallPolyValues (rename f) (by rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩) <;> simp [*]) hP
theorem Size.homogenize_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (b : ι) (ν : τ → ι) :
    homogenize b ν g P ∈ smallPolysOver (2 * g) S ι := by
  have component (i) : homogeneousComponent i P ∈ smallPolysOver g S τ :=
    weightedHomogeneousComponent_mem_smallPolysOver hP 1 i
  have term (i) (_ : i ∈ Finset.range (g + 1)) : IsSignedMonomialSum (C '' S ∪ range X)
      (1 * 2 ^ g) (2 * g) (X b ^ (g - i) * rename ν (homogeneousComponent i P)) :=
    ((IsSignedMonomialSum.pow_of_mem (mem_union_right _ (mem_range_self b)) _).mul
      (rename_mem_smallPolysOver (component i) ν)).mono le_rfl (by omega)
  exact (IsSignedMonomialSum.sum term).mono
    (by simpa [two_mul, pow_add] using Nat.lt_two_pow_self) le_rfl
theorem Size.image_map_smallPolysOver (φ : R →+* R') :
    map φ '' smallPolysOver g S τ = smallPolysOver g (φ '' S) τ := by
  simp [smallPolysOver, image_smallPolyValues, image_union, image_image, ← range_comp,
    Function.comp_def]
theorem Size.mem_smallPolyValues_iff_uniqueAlgEquiv {P : Polynomial R} :
    P ∈ smallUnivariatePolys g S ↔ ∃ Q ∈ smallPolysOver g S Unit, uniqueAlgEquiv R Unit Q = P := by
  simpa using! mem_smallPolyValues_iff_exists_aeval (t := fun _ : Unit ↦ Polynomial.X)
theorem Size.natDegree_le_of_mem_smallPolyValues {P : Polynomial R} (hP : P ∈ smallUnivariatePolys g S) :
    P.natDegree ≤ g := by
  obtain ⟨Q, hQ, rfl⟩ := mem_smallPolyValues_iff_uniqueAlgEquiv.1 hP
  exact (aeval_natDegree_le Q (totalDegree_le_of_mem_smallPolysOver hQ) _
    fun _ => Polynomial.natDegree_X_le).trans_eq (mul_one g)
theorem Size.polynomial_coeff_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallUnivariatePolys g S) (i : ℕ) : P.coeff i ∈ smallPolyValues g S := by
  obtain ⟨Q, hQ, rfl⟩ := mem_smallPolyValues_iff_uniqueAlgEquiv.1 hP
  rw [coeff_uniqueAlgEquiv]
  exact coeff_mem_smallPolyValues hQ _
theorem Size.polynomial_C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    Polynomial.C a ∈ smallUnivariatePolys g S :=
  map_mem_smallPolyValues Polynomial.C (fun _ hx => Or.inr (mem_image_of_mem _ hx)) ha
theorem Size.polynomial_mem_smallPolyValues_of_coeff {P : Polynomial R} {n : ℕ} (deg : P.natDegree ≤ n)
    (hP : ∀ i, P.coeff i ∈ smallPolyValues g S) : P ∈ smallUnivariatePolys (g + 2 * n) S := by
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg), show g + 2 * n = n + (g + n) by ring]
  refine sum_mem_smallPolyValues_add (by simpa using n.lt_two_pow_self) fun i hi ↦
    mul_mem_smallPolyValues_add (polynomial_C_mem_smallPolyValues (hP i)) ?_
  exact (IsSignedMonomialSum.pow_of_mem (mem_insert ..) i).mono Nat.one_le_two_pow
    (Finset.mem_range_succ_iff.1 hi)
theorem Size.reverse_mem_smallPolyValues {P : Polynomial R} (hP : P ∈ smallUnivariatePolys g S) :
    P.reverse ∈ smallUnivariatePolys (3 * g) S :=
  smallPolyValues_mono (by omega) subset_rfl <| polynomial_mem_smallPolyValues_of_coeff
    (P.reverse_natDegree_le.trans (natDegree_le_of_mem_smallPolyValues hP))
    fun i => P.coeff_reverse i ▸ polynomial_coeff_mem_smallPolyValues hP _
theorem Size.image_polynomialMap_smallPolyValues (φ : R →+* R') :
    Polynomial.map φ '' smallUnivariatePolys g S = smallUnivariatePolys g (φ '' S) := by
  simpa [smallUnivariatePolys, image_insert_eq, image_image] using
    image_smallPolyValues (Polynomial.mapRingHom φ) (S := insert .X (.C '' S))
theorem Size.PolySizeLE.mono {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (hg : g ≤ g') :
    PolySizeLE g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩
theorem Size.mem_smallPolysOver_empty {P : MvPolynomial ι ℤ} :
    P ∈ smallPolysOver g ∅ ι ↔ PolySizeLE g P := by
  simp [smallPolysOver, mem_smallPolyValues_range_X]
theorem Size.map_mem_smallPolysOver (φ : ℤ →+* R) {P : MvPolynomial τ ℤ} (hP : PolySizeLE g P) :
    map φ P ∈ smallPolysOver g S τ :=
  map_mem_smallPolyValues (map φ) (by simp [MapsTo]) (mem_smallPolyValues_range_X.2 hP)
theorem Size.PolySizeLE.pderiv {P : MvPolynomial ι ℤ} (hP : PolySizeLE (σ s) P) (j : ι) :
    PolySizeLE (σ (s + 1)) (pderiv j P) :=
  mem_smallPolysOver_empty.1 (pderiv_mem_smallPolysOver (mem_smallPolysOver_empty.2 hP) j)
theorem Size.polySizeLE_rename {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (f : ι → τ) :
    PolySizeLE g (rename f P) :=
  mem_smallPolysOver_empty.1 (rename_mem_smallPolysOver (mem_smallPolysOver_empty.2 hP) f)
theorem Size.PolySizeLE.weightedHomogeneousComponent {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P)
    {w : ι → ℕ} (e : ℕ) : PolySizeLE g (weightedHomogeneousComponent w e P) :=
  mem_smallPolysOver_empty.1
    (weightedHomogeneousComponent_mem_smallPolysOver (mem_smallPolysOver_empty.2 hP) w e)
theorem Size.exists_common_multiple_mem_smallPolyValues [IsDomain R] {n : ℕ} (finite : T.Finite)
    (few : T.ncard ≤ 2 ^ n) (small : T ⊆ smallPolyValues g S) :
    ∃ b ≠ 0, b ∈ smallPolyValues (2 ^ (n + g)) S ∧ ∀ a ∈ T, a ≠ 0 → a ∣ b := by
  classical
  lift T to Finset R using finite
  have product : ∏ a ∈ T.erase 0, a ∈ smallPolyValues ((T.erase 0).card * g) S :=
    prod_mem_smallPolyValues_mul fun _ ha ↦ small (Finset.mem_of_mem_erase ha)
  have size_le : (T.erase 0).card * g ≤ 2 ^ (n + g) := by
    grw [Finset.card_erase_le, ← ncard_coe_finset, few, pow_add, ← g.lt_two_pow_self]
  exact ⟨_, Finset.prod_ne_zero_iff.2 fun _ ↦ Finset.ne_of_mem_erase,
    smallPolyValues_mono size_le subset_rfl product,
    fun a ha ne ↦ Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨ne, ha⟩)⟩
theorem Size.exists_common_equation_of_hasSmallRelation {k : Type*} [CommRing k] [IsDomain k]
    [Fintype τ] {S : Set k} (finite : S.Finite) {n : ℕ} (card : S.ncard + Fintype.card τ ≤ n)
    (g : ℕ) :
    ∃ Q ≠ 0, Q ∈ smallPolysOver (2 ^ ((g + 2) * (g + 1) ^ n + g)) S τ ∧
      ∀ (F : Type) [CommRing F] [Algebra k F] (y : τ → F),
        HasSmallRelation g (algebraMap k F '' S) y → aeval y Q = 0 := by
  obtain ⟨Q, Q_ne, small, dvd⟩ := exists_common_multiple_mem_smallPolyValues
    (finite_smallPolysOver finite) (ncard_smallPolysOver_le finite card) subset_rfl
  refine ⟨Q, Q_ne, small, ?_⟩
  rintro F _ _ y ⟨_, relation, ne, root⟩
  obtain ⟨P, P_small, rfl⟩ := (image_map_smallPolysOver (algebraMap k F)).ge relation
  obtain ⟨P', rfl⟩ := dvd P P_small (ne_zero_of_map ne)
  rw [map_mul, aeval_def, ← eval_map, root, zero_mul]
end
end

-- Lib.Elimination.Size
section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}
theorem HasSmallRelation.mono {x : τ → R} (hx : HasSmallRelation g S x) (hg : g ≤ g') (hS : S ⊆ T) :
    HasSmallRelation g' T x := hx.imp fun _ h => ⟨smallPolysOver_mono hg hS h.1, h.2⟩
theorem hasSmallRelation_image_iff {φ : R →+* R'} (hφ : ∀ a ∈ smallPolyValues g S, φ a = 0 → a = 0)
    {x : τ → R'} :
    HasSmallRelation g (φ '' S) x ↔ ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ eval₂ φ x P = 0 := by
  have zero_iff (P) (hP : P ∈ smallPolysOver g S τ) : map φ P = 0 ↔ P = 0 := by
    simp only [MvPolynomial.ext_iff, coeff_map, AddMonoidAlgebra.coeff_zero]
    exact forall_congr' fun m ↦ ⟨hφ _ (coeff_mem_smallPolyValues hP m), by simp +contextual⟩
  rw [HasSmallRelation, ← image_map_smallPolysOver, exists_mem_image]
  exact exists_congr fun P ↦ and_congr_right fun hP ↦ by rw [Ne, zero_iff P hP, eval_map]
theorem hasSmallRelation_empty_iff [CharZero R] {x : τ → R} :
    HasSmallRelation g ∅ x ↔ HasRelationOfSize g x := by
  simpa [HasRelationOfSize, smallPolysOver, mem_smallPolyValues_range_X, and_left_comm] using!
    hasSmallRelation_image_iff (S := ∅) (φ := algebraMap ℤ R) (by simp)
theorem HasSmallRelation.of_comp {x : τ → R} {e : ι → τ} (hx : HasSmallRelation g S (x ∘ e))
    (he : Function.Injective e) : HasSmallRelation g S x := by
  obtain ⟨P, hP, ne, root⟩ := hx
  exact ⟨rename e P, rename_mem_smallPolysOver hP e,
    (map_ne_zero_iff _ (rename_injective e he)).2 ne,
    by rwa [eval_rename]⟩
theorem HasSmallRelation.comp_surjective {x : τ → R} (hx : HasSmallRelation g S x) {e : ι → τ}
    (he : Function.Surjective e) : HasSmallRelation g S (x ∘ e) := by
  refine .of_comp ?_ (Function.injective_surjInv he)
  rwa [Function.comp_assoc, Function.comp_surjInv]
theorem hasSmallRelation_map_iff {φ : R →+* R'} (hφ : Function.Injective φ) {x : τ → R} :
    HasSmallRelation g (φ '' S) (φ ∘ x) ↔ HasSmallRelation g S x := by
  rw [hasSmallRelation_image_iff fun _ _ ↦ (map_eq_zero_iff φ hφ).1]
  simp only [← eval₂_comp, map_eq_zero_iff φ hφ, HasSmallRelation]
theorem hasSmallRelation_sumElim_iff {c : ι → R} {x : τ → R} :
    HasSmallRelation g S (Sum.elim c x) ↔
      HasSmallRelation g S c ∨ HasSmallRelation g (S ∪ range c) x := by
  by_cases hc : HasSmallRelation g S c
  · exact iff_of_true (.of_comp (e := Sum.inl) hc Sum.inl_injective) (.inl hc)
  have free : ∀ Q ∈ smallPolysOver g S ι, eval c Q = 0 → Q = 0 := fun Q hQ zero ↦
    by_contra fun ne ↦ hc ⟨Q, hQ, ne, zero⟩
  have constants : S ∪ range c = eval c '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp, Function.comp_def]
  let e : MvPolynomial (ι ⊕ τ) R →+* MvPolynomial τ (MvPolynomial ι R) :=
    ((renameEquiv R (Equiv.sumComm ι τ)).trans (sumAlgEquiv R τ ι)).toRingEquiv
  have small : smallPolysOver g (C '' S ∪ range X) τ = e '' smallPolysOver g S (ι ⊕ τ) := by
    rw [smallPolysOver, smallPolysOver, image_smallPolyValues]
    simp [e, image_union, image_image, ← range_comp, Function.comp_def, Sum.range_eq, union_assoc]
  have value : (eval₂Hom (eval c) x).comp e = eval (Sum.elim c x) :=
    ringHom_ext (by simp [e]) (by simp [e])
  rw [or_iff_right hc]
  calc HasSmallRelation g S (Sum.elim c x)
      ↔ ∃ Q ∈ smallPolysOver g S (ι ⊕ τ), e Q ≠ 0 ∧ eval₂ (eval c) x (e Q) = 0 := by
        simp [HasSmallRelation, ← value, map_eq_zero_iff e (RingEquiv.injective _)]
    _ ↔ HasSmallRelation g (S ∪ range c) x := by
        rw [constants, hasSmallRelation_image_iff free, small, exists_mem_image]
theorem HasSmallRelation.exchange {c : ι → R} {x : τ → R}
    (hx : HasSmallRelation g (S ∪ range c) x) :
    HasSmallRelation g S x ∨ HasSmallRelation g (S ∪ range x) c := by
  rw [← hasSmallRelation_sumElim_iff, ← Sum.elim_swap]
  exact (hasSmallRelation_sumElim_iff.2 (.inr hx)).comp_surjective Sum.swap_leftInverse.surjective
theorem HasSmallRelation.exists_totalDegree_le {A : Type*} [CommRing A] [Algebra A R] {x : τ → R}
    {S : Set A} (hx : HasSmallRelation g (algebraMap A R '' S) x) :
    ∃ P : MvPolynomial τ A, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval x P = 0 := by
  obtain ⟨_, small, ne, root⟩ := hx
  obtain ⟨P, hP, rfl⟩ := (image_map_smallPolysOver _).ge small
  exact ⟨P, ne_zero_of_map ne, totalDegree_le_of_mem_smallPolysOver hP, by rwa [eval_map] at root⟩
theorem HasSmallRelation.not_algebraicIndependent {A : Type*} [CommRing A] [Algebra A R] {x : τ → R}
    (hx : HasSmallRelation g S x) (hS : S ⊆ range (algebraMap A R)) :
    ¬ AlgebraicIndependent A x := by
  obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.1 hS
  obtain ⟨P, ne, -, root⟩ := hx.exists_totalDegree_le
  exact fun independent => ne (independent.eq_zero_of_aeval_eq_zero P root)
theorem hasSmallRelation_iff_exists_aeval_eq_zero {k A τ : Type*} [Field k] {S : Set k} [CommRing A]
    [Nontrivial A] [Algebra k A] {t : τ → A} : HasSmallRelation g (algebraMap k A '' S) t ↔
      ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ aeval t P = 0 :=
  hasSmallRelation_image_iff (by simp)
theorem hasSmallRelation_div_of_isHomogeneous {k K : Type*} [Field k] [Field K] [Algebra k K]
    {S : Set k} {m : ℕ} {f : MvPolynomial (Option τ) k} (hf : f.IsHomogeneous m) (ne : f ≠ 0)
    (small : f ∈ smallPolysOver g S (Option τ)) {x : Option τ → K} (hx : x none ≠ 0)
    (root : aeval x f = 0) :
    HasSmallRelation g (algebraMap k K '' S) fun i ↦ x (some i) / x none := by
  refine hasSmallRelation_iff_exists_aeval_eq_zero.2 ⟨dehomogenize f,
    small.map_of_degree_one dehomogenize ?_, hf.dehomogenize_eq_zero_iff.ne.2 ne,
    by simpa [root] using hf.aeval_div_dehomogenize hx⟩
  rintro _ (⟨a, ha, rfl⟩ | ⟨_ | i, rfl⟩)
  · exact .of_mem (.inl ⟨a, ha, by simp⟩)
  · simpa [dehomogenize] using .one
  · exact .of_mem (.inr ⟨i, by simp [dehomogenize]⟩)
theorem smallPolyRoots_mono (hg : g ≤ g') (hS : S ⊆ T) : smallPolyRoots g S ⊆ smallPolyRoots g' T :=
  fun _ ha => ha.imp fun _ h => ⟨smallPolyValues_mono hg (by gcongr) h.1, h.2⟩
theorem mem_smallPolyRoots_of_le (ha : a ∈ smallPolyRoots (σ s) S) (hst : s ≤ t) :
    a ∈ smallPolyRoots (σ t) S :=
  smallPolyRoots_mono (σ.mono hst) Subset.rfl ha
theorem smallPolyRoots_smallPolyValues_subset :
    smallPolyRoots g (smallPolyValues g' S) ⊆ smallPolyRoots (g * (g' + 2)) S := by
  rintro a ⟨P, hP, ne, root⟩
  refine ⟨P, smallPolyValues_smallPolyValues_subset
    (smallPolyValues_mono le_rfl (insert_subset ?_ ?_) hP), ne, root⟩
  · exact mem_smallPolyValues_self (by omega) (mem_insert ..)
  · exact (image_smallPolyValues Polynomial.C).le.trans
      (smallPolyValues_mono g'.le_succ (subset_insert ..))
theorem mem_smallPolyRoots_of_subset_smallPolyValues (ha : a ∈ smallPolyRoots (σ s) T)
    (hT : T ⊆ smallPolyValues (σ s) S) : a ∈ smallPolyRoots (σ (s + 2)) S :=
  smallPolyRoots_mono
    (GrowthScale.mul_le (σ.mono s.le_succ) (GrowthScale.add_le le_rfl (σ.two_le s)))
    Subset.rfl (smallPolyRoots_smallPolyValues_subset (smallPolyRoots_mono le_rfl hT ha))
theorem mem_smallPolyRoots_iff_hasSmallRelation :
    a ∈ smallPolyRoots g S ↔ HasSmallRelation g S fun _ : Unit => a := by
  have root (Q : MvPolynomial Unit R) :
      (uniqueAlgEquiv R Unit Q).IsRoot a ↔ eval (fun _ => a) Q = 0 :=
    Eq.congr_left eval₂_const_uniqueAlgEquiv
  simp only [smallPolyRoots, HasSmallRelation, mem_ofPred, mem_smallPolyValues_iff_uniqueAlgEquiv,
    exists_exists_and_eq_and,
    root, EmbeddingLike.map_ne_zero_iff]
theorem hasSmallRelation_optionElim_iff {z : Option τ → R} : HasSmallRelation g S z ↔
    HasSmallRelation g S (z ∘ some) ∨ z none ∈ smallPolyRoots g (S ∪ range (z ∘ some)) := by
  let e := Equiv.optionEquivSumPUnit.{0} τ
  have reindex : z = Sum.elim (z ∘ some) (fun _ => z none) ∘ e := by
    ext (_ | _) <;> rfl
  rw [mem_smallPolyRoots_iff_hasSmallRelation, ← hasSmallRelation_sumElim_iff]
  conv_lhs => rw [reindex]
  exact ⟨(·.of_comp e.injective), (·.comp_surjective e.surjective)⟩
theorem exists_polynomial_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g S) :
    ∃ P : Polynomial R, P ≠ 0 ∧
    P.IsRoot a ∧ P.natDegree ≤ g ∧ ∀ i, P.coeff i ∈ smallPolyValues g S :=
  ha.imp fun _ h => ⟨h.2.1, h.2.2, natDegree_le_of_mem_smallPolyValues h.1,
    polynomial_coeff_mem_smallPolyValues h.1⟩
theorem map_mem_smallPolyRoots_iff {φ : R →+* R'} (hφ : Function.Injective φ) :
    φ a ∈ smallPolyRoots g (φ '' S) ↔ a ∈ smallPolyRoots g S := by
  simp only [mem_smallPolyRoots_iff_hasSmallRelation]
  exact hasSmallRelation_map_iff hφ (x := fun _ => a)
theorem map_mem_smallPolyRoots {φ : R →+* R'} (hφ : Function.Injective φ) {S' : Set R'}
    (image : φ '' S ⊆ S') (ha : a ∈ smallPolyRoots g S) : φ a ∈ smallPolyRoots g S' :=
  smallPolyRoots_mono le_rfl image ((map_mem_smallPolyRoots_iff hφ).2 ha)
theorem algebraMap_mem_smallPolyRoots {k : Type*} [CommRing k] [Algebra k R] [FaithfulSMul k R]
    {c : k} (hc : c ∈ smallPolyRoots g ∅) : algebraMap k R c ∈ smallPolyRoots g S :=
  map_mem_smallPolyRoots (FaithfulSMul.algebraMap_injective k R) (by simp) hc
theorem zero_mem_smallPolyRoots [Nontrivial R] : (0 : R) ∈ smallPolyRoots (σ s) S :=
  ⟨Polynomial.X, mem_smallPolyValues_of_mem (mem_insert _ _), Polynomial.X_ne_zero, by simp⟩
theorem mem_smallPolyRoots_of_mul_pow_mem {q : R} (n : ℕ) (hq : q ∈ smallPolyValues g S)
    (ne : q ≠ 0)
    (hp : q * a ^ n ∈ smallPolyValues g S) (le : g + n ≤ g') (pos : 0 < n := by omega) :
    a ∈ smallPolyRoots g' S := by
  let f := Polynomial.C q * Polynomial.X ^ n - Polynomial.C (q * a ^ n)
  have small : f ∈ smallUnivariatePolys (g + n) S := by
    have norm_le : 2 ^ g * 1 + 2 ^ g ≤ 2 ^ (g + n) := by
      grind [Nat.pow_le_pow_right two_pos (Nat.add_le_add_left pos g)]
    have leading := (polynomial_C_mem_smallPolyValues hq).mul (.pow_of_mem (mem_insert ..) n)
    have constant := (polynomial_C_mem_smallPolyValues hp).mono le_rfl (g.le_add_right n)
    exact (leading.sub constant).mono norm_le le_rfl
  have coeff : f.coeff n = q := by simp [f, -map_mul, Polynomial.coeff_C, pos.ne']
  have nonzero : f ≠ 0 := fun zero ↦ ne (by rw [← coeff, zero, Polynomial.coeff_zero])
  exact smallPolyRoots_mono le Subset.rfl ⟨f, small, nonzero, by simp [f]⟩
theorem mem_smallFractions_of_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    a ∈ smallFractions g S :=
  ⟨a, ha, 1, one_mem_smallPolyValues, isUnit_one, one_mul a⟩
theorem mem_smallPolyRoots_succ_of_mem_smallPolyValues [Nontrivial R]
    (ha : a ∈ smallPolyValues g S) : a ∈ smallPolyRoots (g + 1) S :=
  mem_smallPolyRoots_of_mul_pow_mem 1 one_mem_smallPolyValues one_ne_zero (by simpa) le_rfl
theorem mem_smallPolyRoots_self [Nontrivial R] (pos : 0 < g) (ha : a ∈ S) :
    a ∈ smallPolyRoots g S :=
  smallPolyRoots_mono pos Subset.rfl ⟨_, sub_mem_smallPolyValues_one (.inl rfl) (.inr ⟨a, ha, rfl⟩),
    Polynomial.X_sub_C_ne_zero a, by simp⟩
theorem mem_smallPolyRoots_of_mem [Nontrivial R] (ha : a ∈ S) : a ∈ smallPolyRoots (σ s) S :=
  mem_smallPolyRoots_self (σ.one_le s) ha
theorem mem_smallPolyRoots_of_pow_eq_one [Nontrivial R] {n : ℕ} (pos : 0 < n) (hn : n ≤ g)
    (ha : a ^ n = 1) : a ∈ smallPolyRoots g S :=
  mem_smallPolyRoots_of_mul_pow_mem (g := 0) n one_mem_smallPolyValues one_ne_zero
    (by simpa [ha] using one_mem_smallPolyValues) (by omega)
theorem one_mem_smallPolyRoots [Nontrivial R] : (1 : R) ∈ smallPolyRoots (σ s) S :=
  mem_smallPolyRoots_of_pow_eq_one one_pos (σ.one_le s) (one_pow 1)
theorem mem_smallPolyRoots_of_mem_smallFractions [Nontrivial R]
    (ha : a ∈ smallFractions (σ s) S) : a ∈ smallPolyRoots (σ (s + 1)) S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact mem_smallPolyRoots_of_mul_pow_mem 1 hq unit.ne_zero (by simpa) (σ.strictMono s.lt_succ_self)
theorem smallFractions_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallFractions g S ⊆ smallFractions g' T :=
  fun _ ⟨p, hp, q, hq, h⟩ => ⟨p, smallPolyValues_mono hg hS hp, q,
    smallPolyValues_mono hg hS hq, h⟩
theorem mem_smallFractions_of_le (ha : a ∈ smallFractions (σ s) S) (hst : s ≤ t) :
    a ∈ smallFractions (σ t) S :=
  smallFractions_mono (σ.mono hst) Subset.rfl ha
theorem smallFractions_eq_div {K : Type*} [Field K] {S : Set K} :
    smallFractions g S = image2 (· / ·) (smallPolyValues g S) (smallPolyValues g S) := by
  refine Subset.antisymm
    (fun a ⟨p, hp, q, hq, unit, eq⟩ ↦ ⟨p, hp, q, hq, by simp [← eq, unit.ne_zero]⟩) ?_
  rintro _ ⟨p, hp, q, hq, rfl⟩
  obtain rfl | ne := eq_or_ne q 0
  · simpa using mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues
  · exact ⟨p, hp, q, hq, ne.isUnit, mul_div_cancel₀ p ne⟩
theorem mem_smallPolyRoots_of_mem_smallPolyValues [Nontrivial R]
    (ha : a ∈ smallPolyValues (σ s) S) :
    a ∈ smallPolyRoots (σ (s + 1)) S :=
  mem_smallPolyRoots_of_mem_smallFractions (mem_smallFractions_of_mem_smallPolyValues ha)
theorem exists_common_denom {I : Finset ι} {z : ι → R} (hz : ∀ i ∈ I, z i ∈ smallFractions g S)
    {g' : ℕ} (le : I.card * g ≤ g') :
    ∃ d ∈ smallPolyValues g' S, IsUnit d ∧ ∀ i ∈ I, d * z i ∈ smallPolyValues g' S := by
  classical
  choose! p hp q hq q_unit q_mul using hz
  have mono := smallPolyValues_mono (S := S) le subset_rfl
  refine ⟨∏ i ∈ I, q i, mono (prod_mem_smallPolyValues_mul hq), IsUnit.prod_iff.2 q_unit,
    fun i hi ↦ mono ?_⟩
  rw [← Finset.prod_erase_mul _ _ hi, mul_assoc, q_mul i hi, ← I.card_erase_add_one hi, add_one_mul]
  exact mul_mem_smallPolyValues_add (prod_mem_smallPolyValues_mul fun j hj ↦
    hq j (I.erase_subset i hj)) (hp i hi)
theorem HasSmallRelation.of_mem_smallPolyRoots {x : τ → R} {i : τ}
    (hi : x i ∈ smallPolyRoots g (S ∪ x '' {i}ᶜ)) :
    HasSmallRelation g S x := by
  let e := (Function.Embedding.subtype (· ∈ ({i}ᶜ : Set τ))).optionElim i (by simp)
  rw [image_eq_range] at hi
  exact .of_comp (hasSmallRelation_optionElim_iff.2 (.inr hi)) e.injective
theorem exceptional_optionElim_iff {A : Type*} [CommRing A] [Algebra A R] [CharZero R] {y : ι → R}
    (hy : AlgebraicIndependent A y) :
    IsAlgebraicOfSize g y a ↔ a ∈ smallPolyRoots g (range y) := by
  have free : ¬ HasSmallRelation g ∅ y := (·.not_algebraicIndependent (empty_subset _) hy)
  rw [IsAlgebraicOfSize, ← hasSmallRelation_empty_iff, hasSmallRelation_optionElim_iff, empty_union]
  exact or_iff_right free
theorem isAlgebraic_of_mem_smallPolyRoots {C : Type*} [SetLike C R] [SubringClass C R] {A : C}
    (hS : S ⊆ A) (ha : a ∈ smallPolyRoots g S) : IsAlgebraic A a := by
  have dep := (mem_smallPolyRoots_iff_hasSmallRelation.1 ha).not_algebraicIndependent (A := A)
    fun c hc => ⟨⟨c, hS hc⟩, rfl⟩
  rwa [algebraicIndependent_unique_type_iff, Transcendental, not_not] at dep
theorem eventually_mem_smallPolyRoots_of_isAlgebraic_closure
    (ha : IsAlgebraic (Subring.closure S) a) :
    ∀ᶠ g in Filter.atTop, a ∈ smallPolyRoots g S := by
  obtain ⟨P, ne, root⟩ := ha
  let Q := P.map (Subring.closure S).subtype
  let A := Subring.closure (insert Polynomial.X (Polynomial.C '' S))
  have constants : Subring.closure S ≤ A.comap Polynomial.C :=
    Subring.closure_le.2 fun c hc ↦ Subring.subset_closure (.inr ⟨c, hc, rfl⟩)
  have mem : Q ∈ A := Q.as_sum_support_C_mul_X_pow ▸ sum_mem fun i _ ↦
    mul_mem (constants (by simp [Q])) (pow_mem (Subring.subset_closure (mem_insert ..)) i)
  filter_upwards [eventually_mem_smallPolyValues mem] with g small
  exact ⟨Q, small, (Polynomial.map_ne_zero_iff Subtype.val_injective).2 ne,
    (Polynomial.eval_map _ a).trans root⟩
theorem exists_forall_mem_smallPolyRoots {k : Type*} [CommRing k] [Algebra k R] [Finite ι]
    {y : ι → R} (hy : ∀ i, IsAlgebraic (Algebra.adjoin k S) (y i)) :
    ∃ g, ∀ i, y i ∈ smallPolyRoots g (algebraMap k R '' univ ∪ S) := by
  refine (Filter.eventually_all.2 fun i ↦ ?_ : ∀ᶠ g in Filter.atTop, _).exists
  apply eventually_mem_smallPolyRoots_of_isAlgebraic_closure
  rw [image_univ, ← Algebra.adjoin_eq_ring_closure]
  exact hy i
theorem eventually_mem_smallPolyRoots {K : Type*} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : IsAlgebraic (IntermediateField.adjoin ℚ S) a) :
    ∀ᶠ g in Filter.atTop, a ∈ smallPolyRoots g S := by
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  replace ha := (IntermediateField.isAlgebraic_adjoin_iff.1 ha).adjoin_restrictScalars ℤ
  rw [Algebra.adjoin_int] at ha
  exact eventually_mem_smallPolyRoots_of_isAlgebraic_closure ha
theorem smallPolyRoots_image_eq_iUnion_rootSet {k : Type*} [CommRing k] [Algebra k R] [IsDomain R]
    {S : Set k} :
    smallPolyRoots g (algebraMap k R '' S) = ⋃ P : smallUnivariatePolys g S, P.1.rootSet R := by
  ext
  simp [smallPolyRoots, ← image_polynomialMap_smallPolyValues,
    Polynomial.mem_rootSet', and_left_comm]
theorem ncard_smallPolyRoots_le_mul [IsDomain R] (hS : S.Finite) : (smallPolyRoots g S).Finite ∧
    (smallPolyRoots g S).ncard ≤ (smallUnivariatePolys g S).ncard * g := by
  have : Fintype (smallUnivariatePolys g S) :=
    (ncard_smallPolyValues_le ((hS.image _).insert _)).1.fintype
  have union : smallPolyRoots g S = ⋃ P : smallUnivariatePolys g S, P.1.rootSet R := by
    simpa using smallPolyRoots_image_eq_iUnion_rootSet (R := R) (S := S)
  have few_roots (P : smallUnivariatePolys g S) : (P.1.rootSet R).ncard ≤ g :=
    (P.1.ncard_rootSet_le R).trans (natDegree_le_of_mem_smallPolyValues P.2)
  rw [union]
  refine ⟨finite_iUnion fun P => P.1.rootSet_finite R, ?_⟩
  grw [ncard_iUnion_le_of_fintype, Finset.sum_le_card_nsmul _ _ _ fun P _ => few_roots P]
  simp [← Nat.card_eq_fintype_card]
theorem ncard_smallPolyRoots_le [IsDomain R] (hS : S.Finite) (card : S.ncard ≤ σ.dim s) :
    (smallPolyRoots (σ s) S).Finite ∧ (smallPolyRoots (σ s) S).ncard ≤ 2 ^ σ (s + 4) := by
  have few_generators : (insert Polynomial.X (Polynomial.C '' S)).ncard ≤ σ.dim (s + 1) :=
    (ncard_insert_le _ _).trans <| GrowthScale.add_le_dim ((ncard_image_le hS).trans card)
      (GrowthScale.le_dim_of_le_add_two (by omega))
  obtain ⟨finite, count⟩ := ncard_smallPolyRoots_le_mul (g := σ s) hS
  exact ⟨finite, count.trans <| GrowthScale.mul_le_two_pow
    (ncard_smallPolyValues_le_two_pow ((hS.image _).insert _) few_generators)
    (GrowthScale.le_two_pow_of_le (σ.mono le_self_add))⟩
end Size
end

-- Lib.Valuation.LocalAt
section
theorem ValuationSubring.ne_zero_of_valuation_eq_one {K : Type*} [Field K] {O : ValuationSubring K}
    {a : K} (ha : O.valuation a = 1) : a ≠ 0 :=
  O.valuation.ne_zero_iff.1 (ne_zero_of_eq_one ha)
namespace FunctionField
open ValuationSubring (ne_zero_of_valuation_eq_one)
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
  {A B R : Subalgebra k K} {O : ValuationSubring K}
theorem adjoin_subset_iff (hO : O.IsOver k) {w : Set K} :
    (Algebra.adjoin k w : Set K) ⊆ O ↔ w ⊆ O :=
  Algebra.adjoin_le_iff (S := hO.toSubalgebra)
theorem ne_top_of_valuation_lt_one {q : K} (hq₀ : q ≠ 0) (hq : O.valuation q < 1) : O ≠ ⊤ := by
  rintro rfl
  exact hq.ne (ValuationSubring.valuation_top_eq_one_iff.2 hq₀)
theorem Dominates.isUnitIn_iff_valuation_eq_one (h : Dominates O R) {a : K} (ha : a ∈ R) :
    IsUnitIn R a ↔ O.valuation a = 1 :=
  ⟨fun hR => hR.valuation_eq_one h.subset,
    fun hO => ⟨ne_zero_of_valuation_eq_one hO, ha, h.inv_mem a ha hO⟩⟩
theorem Dominates.isUnit_of_valuation_eq_one (h : Dominates O R) {a : R}
    (ha : O.valuation (a : K) = 1) : IsUnit a :=
  isUnitIn_iff_isUnit.1 ((h.isUnitIn_iff_valuation_eq_one a.2).2 ha)
theorem Dominates.mem_of_inv_mem (h : Dominates O R) {a : K} (haO : a ∈ O) (ha : a⁻¹ ∈ R) :
    a ∈ R := by
  obtain rfl | ha₀ := eq_or_ne a 0
  · exact zero_mem R
  have unit : O.valuation a = 1 := O.valuation_eq_one_iff_isUnitIn.2 ⟨ha₀, haO, h.subset ha⟩
  simpa using h.inv_mem _ ha (by simp [unit])
theorem Dominates.valuation_lt_one_iff_not_isUnitIn (h : Dominates O R) {a : K} (ha : a ∈ R) :
    O.valuation a < 1 ↔ ¬IsUnitIn R a := by
  rw [h.isUnitIn_iff_valuation_eq_one ha, ((O.valuation_le_one_iff a).2 (h.subset ha)).lt_iff_ne]
theorem Dominates.valuation_lt_one_of_subset (h : Dominates O R) {O' : ValuationSubring K}
    (subset : (R : Set K) ⊆ O') {a : K} (ha : a ∈ R) (small : O'.valuation a < 1) :
    O.valuation a < 1 :=
  (h.valuation_lt_one_iff_not_isUnitIn ha).2 fun unit ↦ small.ne (unit.valuation_eq_one subset)
theorem Dominates.of_valuation_lt_one (h : Dominates O R) {O' : ValuationSubring K}
    (subset : (R : Set K) ⊆ O') (small : ∀ a ∈ R, O.valuation a < 1 → O'.valuation a < 1) :
    Dominates O' R :=
  ⟨subset, fun a ha unit ↦ h.inv_mem a ha <|
    ((O.valuation_le_one_iff a).2 (h.subset ha)).eq_of_not_lt fun lt ↦ (small a ha lt).ne unit⟩
theorem Dominates.isLocalRing (h : Dominates O R) : IsLocalRing R := by
  let f : R →+* O := R.val.toRingHom.codRestrict O fun a => h.subset a.2
  have : IsLocalHom f :=
    ⟨fun a ha => h.isUnit_of_valuation_eq_one ((O.valuation_eq_one_iff (f a)).mp ha)⟩
  exact f.domain_isLocalRing
theorem Dominates.mem_maximalIdeal_iff [IsLocalRing R] (h : Dominates O R) {a : R} :
    a ∈ IsLocalRing.maximalIdeal R ↔ O.valuation (a : K) < 1 :=
  ((h.valuation_lt_one_iff_not_isUnitIn a.2).trans isUnitIn_iff_isUnit.not).symm
section Fractions
variable {N : Submonoid K} (eq : R = A.saturation (A.toSubmonoid ⊓ N) inf_le_left) (ne : 0 ∉ N)
include eq ne
theorem isLocalization_of_eq_saturation (le : A ≤ R) :
    letI := (Subalgebra.inclusion le).toAlgebra
    IsLocalization (N.comap A.val) R := by
  let := (Subalgebra.inclusion le).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun ⟨s, hs⟩ ↦ ?_, fun x ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have s_ne : (s : K) ≠ 0 := ne_of_mem_of_not_mem hs ne
    have inv_mem : (s : K)⁻¹ ∈ R := eq.ge ⟨s, ⟨s.2, hs⟩, by simp [s_ne]⟩
    exact isUnitIn_iff_isUnit.mp ⟨s_ne, le s.2, inv_mem⟩
  · obtain ⟨s, ⟨hsA, hs⟩, hsx⟩ := eq.le x.2
    exact ⟨(⟨s * x, hsx⟩, ⟨⟨s, hsA⟩, hs⟩), Subtype.ext (mul_comm (x : K) s)⟩
  · exact ⟨1, by rw [Subalgebra.inclusion_injective le hab]⟩
theorem isIntegrallyClosedIn_of_eq_saturation [IsIntegrallyClosedIn A K] :
    IsIntegrallyClosedIn R K := by
  have le : A ≤ R := A.le_saturation.trans eq.ge
  let := (Subalgebra.inclusion le).toAlgebra
  have : IsScalarTower A R K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization (N.comap A.val) R := isLocalization_of_eq_saturation eq ne le
  refine Subring.isIntegrallyClosedIn_iff.2 fun a ha ↦ ?_
  obtain ⟨⟨s, hs⟩, integral : IsIntegral A (s * a)⟩ :=
    ha.exists_multiple_integral_of_isLocalization (N.comap A.val)
  exact eq.ge ⟨s, ⟨s.2, hs⟩, Subring.isIntegrallyClosedIn_iff.1 ‹_› integral⟩
end Fractions
theorem mem_localAt {a : K} : a ∈ localAt A O ↔ ∃ s ∈ A, O.valuation s = 1 ∧ s * a ∈ A :=
  Iff.rfl
theorem le_localAt (A : Subalgebra k K) (O : ValuationSubring K) : A ≤ localAt A O :=
  fun a ha => mem_localAt.2 ⟨1, one_mem A, map_one _, by rwa [one_mul]⟩
theorem subset_localAt_adjoin {s : Set K} : s ⊆ localAt (Algebra.adjoin k s) O :=
  Algebra.subset_adjoin.trans (le_localAt _ O)
theorem localAt_subset {S : Type*} [SetLike S K] [MulMemClass S K] {D : S}
    (subset : (A : Set K) ⊆ D)
    (inverses : ∀ s ∈ A, O.valuation s = 1 → s⁻¹ ∈ D) : (localAt A O : Set K) ⊆ D := by
  rintro a ⟨s, hs, unit, cleared⟩
  simpa [ne_zero_of_valuation_eq_one unit] using mul_mem (inverses s hs unit) (subset cleared)
theorem isUnitIn_localAt_of_valuation_eq_one {a : K} (ha : a ∈ localAt A O)
    (unit : O.valuation a = 1) : IsUnitIn (localAt A O) a := by
  have ne := ne_zero_of_valuation_eq_one unit
  have ⟨s, hs, s_unit, cleared⟩ := ha
  exact ⟨ne, ha, s * a, cleared, by simp [s_unit, unit], by simpa [ne]⟩
theorem inv_mem_localAt {s : K} (hs : s ∈ A) (hO : O.valuation s = 1) : s⁻¹ ∈ localAt A O :=
  (isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) hO).inv_mem
theorem localAt_le_localAt (h : A ≤ localAt B O) : localAt A O ≤ localAt B O :=
  localAt_subset h fun _ hs unit ↦ (isUnitIn_localAt_of_valuation_eq_one (h hs) unit).inv_mem
theorem localAt_mono (hAB : A ≤ B) (O : ValuationSubring K) : localAt A O ≤ localAt B O :=
  localAt_le_localAt (hAB.trans (le_localAt B O))
theorem dominates_localAt (hA : (A : Set K) ⊆ O) : Dominates O (localAt A O) where
  subset := localAt_subset hA fun _ _ unit ↦ (O.valuation_eq_one_iff_isUnitIn.1 unit).inv_mem
  inv_mem _ ha unit := (isUnitIn_localAt_of_valuation_eq_one ha unit).inv_mem
theorem Dominates.localAt_le {k' : Type*} [CommRing k'] [Algebra k' K] {A : Subalgebra k' K}
    (h : Dominates O R) (le : (A : Set K) ⊆ R) : (localAt A O : Set K) ⊆ R :=
  localAt_subset le fun s hs ↦ h.inv_mem s (le hs)
noncomputable instance : Algebra A (localAt A O) :=
  (Subalgebra.inclusion (le_localAt A O)).toAlgebra
instance : IsScalarTower A (localAt A O) K := .of_algebraMap_eq fun _ => rfl
instance : IsScalarTower k A (localAt A O) := .of_algebraMap_eq fun _ => rfl
variable (A O) in
noncomputable abbrev valueOneSubmonoid : Submonoid A := (MonoidHom.mker O.valuation).comap A.val
instance isLocalization_localAt_valuation_eq_one (A : Subalgebra k K) (O : ValuationSubring K) :
    IsLocalization (valueOneSubmonoid A O) (localAt A O) :=
  isLocalization_of_eq_saturation (Subalgebra.copy_eq ..) (by simp) _
theorem exists_forall_mul_mem {S : Set K} (hS : S.Finite) (h : S ⊆ localAt A O) :
    ∃ s ∈ A, O.valuation s = 1 ∧ ∀ a ∈ S, s * a ∈ A := by
  have := hS.to_subtype
  obtain ⟨⟨s, unit⟩, cleared⟩ := IsLocalization.exist_integer_multiples_of_finite
    (valueOneSubmonoid A O) fun a : S ↦ (⟨a, h a.2⟩ : localAt A O)
  refine ⟨s, s.2, unit, fun a ha ↦ ?_⟩
  obtain ⟨r, eq⟩ := cleared ⟨a, ha⟩
  have numerator : r.1 = s * a := congr($eq.1)
  exact numerator ▸ r.2
instance [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (localAt A O) :=
  have : Algebra.FormallySmooth A (localAt A O) := .of_isLocalization (valueOneSubmonoid A O)
  .comp k A _
instance [Algebra.EssFiniteType k A] : Algebra.EssFiniteType k (localAt A O) :=
  have : Algebra.EssFiniteType A (localAt A O) := .of_isLocalization _ (valueOneSubmonoid A O)
  .comp k A _
instance [IsFractionRing A K] : IsFractionRing (localAt A O) K :=
  .isFractionRing_of_isDomain_of_isLocalization (valueOneSubmonoid A O) _ _
theorem localAt_localAt {O' : ValuationSubring K} (hO' : (localAt A O : Set K) ⊆ O') :
    localAt (localAt A O) O' = localAt A O' := by
  refine le_antisymm (localAt_le_localAt ?_) (localAt_mono (le_localAt A O) O')
  exact localAt_subset (le_localAt A O') fun s hs unit ↦ inv_mem_localAt hs
    ((isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) unit).valuation_eq_one hO')
theorem localAt_top_eq_top_iff : localAt A ⊤ = ⊤ ↔ IsFractionRing A K := by
  simp only [Algebra.eq_top_iff, mem_localAt, ValuationSubring.valuation_top_eq_one_iff]
  refine ⟨fun h ↦ IsFractionRing.of_field A K fun z ↦ ?_, fun _ z ↦ ?_⟩
  · obtain ⟨s, hs, hs₀, hsz⟩ := h z
    exact ⟨⟨s * z, hsz⟩, ⟨s, hs⟩, by simp [hs₀]⟩
  · obtain ⟨⟨s, ne⟩, r, eq : r.1 = s * z⟩ :=
      IsLocalization.exists_integer_multiple (nonZeroDivisors A) z
    exact ⟨s, s.2, by simpa using ne, eq ▸ r.2⟩
def centre (A : Subalgebra k K) (O : ValuationSubring K) (hA : (A : Set K) ⊆ O) : Ideal A :=
  (IsLocalRing.maximalIdeal O).comap (A.val.toRingHom.codRestrict O fun a => hA a.2)
instance (hA : (A : Set K) ⊆ O) : (centre A O hA).IsPrime := Ideal.comap_isPrime _ _
theorem mem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∈ centre A O hA ↔ O.valuation (a : K) < 1 :=
  O.valuation_lt_one_iff ⟨a, hA a.2⟩
theorem notMem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∉ centre A O hA ↔ O.valuation (a : K) = 1 := by
  rw [mem_centre, not_lt, ((O.valuation_le_one_iff a).mpr (hA a.2)).ge_iff_eq]
instance (hA : (A : Set K) ⊆ O) : IsLocalization.AtPrime (localAt A O) (centre A O hA) := by
  convert isLocalization_localAt_valuation_eq_one A O
  exact Submonoid.ext fun _ ↦ notMem_centre hA
theorem localAt_subset_of_centre_le (hA : (A : Set K) ⊆ O) {O' : ValuationSubring K}
    (hA' : (A : Set K) ⊆ O') (le : centre A O' hA' ≤ centre A O hA) :
    (localAt A O : Set K) ⊆ O' := by
  refine localAt_subset hA' fun s hs unit ↦ ?_
  have notMem : ⟨s, hs⟩ ∉ centre A O' hA' := mt (@le _) ((notMem_centre hA).2 unit)
  exact (O'.valuation_eq_one_iff_isUnitIn.1 ((notMem_centre hA').1 notMem)).inv_mem
theorem exists_eq_centre (p : Ideal A) [p.IsPrime] :
    ∃ (O : ValuationSubring K) (hA : (A : Set K) ⊆ O), p = centre A O hA := by
  obtain ⟨O, chevalley : ∀ a : A, a.1 ∈ O ∧ (O.valuation a < 1 ↔ a ∈ p)⟩ :=
    p.exists_valuationSubring_lt_one_iff A.val.toRingHom
      fun a zero ↦ by simp [show a = 0 from Subtype.ext zero]
  exact ⟨O, fun a ha ↦ (chevalley ⟨a, ha⟩).1,
    Ideal.ext fun a ↦ ((mem_centre _).trans (chevalley a).2).symm⟩
theorem mem_of_forall_mem_span_localAt {W : Type*} [AddCommGroup W] [Module K W] {M : Submodule A W}
    {w : W} (h : ∀ O : ValuationSubring K, (A : Set K) ⊆ O →
      w ∈ Submodule.span (localAt A O) (M : Set W)) : w ∈ M := by
  by_contra notMem
  obtain ⟨p, _, le⟩ := Ideal.exists_le_maximal (M.colon {w}) (by simpa [Ideal.ne_top_iff_one])
  obtain ⟨O, hA, rfl⟩ := exists_eq_centre p
  have : IsScalarTower A (localAt A O) W := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨⟨s, unit⟩, cleared⟩ :=
    multiple_mem_span_of_mem_localization_span (valueOneSubmonoid A O) _ _ w (h O hA)
  exact (notMem_centre hA).2 unit (le (by simpa using cleared))
theorem mem_of_forall_mem_localAt {a : K}
    (h : ∀ O : ValuationSubring K, (A : Set K) ⊆ O → a ∈ localAt A O) : a ∈ A := by
  simpa using mem_of_forall_mem_span_localAt (A := A) (M := 1) (w := a) fun O hA ↦ by
    simpa [Submodule.one_eq_span, Submodule.mem_span_singleton, Algebra.smul_def] using h O hA
instance [IsIntegrallyClosedIn A K] : IsIntegrallyClosedIn (localAt A O) K :=
  isIntegrallyClosedIn_of_eq_saturation (Subalgebra.copy_eq ..) (by simp)
theorem Dominates.mem_of_isAlgebraic [IsIntegrallyClosedIn R K] (h : Dominates O R) {G : Type*}
    [CommRing G] [IsDomain G] [IsBezout G] [Algebra G K] [FaithfulSMul G K]
    (mem : ∀ g, algebraMap G K g ∈ R) {a : K} (ha : a ∈ O) (algebraic : IsAlgebraic G a) :
    a ∈ R := by
  have closure : (integralClosure G K : Set K) ⊆ R :=
    have : IsIntegrallyClosedIn R.toSubring K := ‹_›
    (Subring.integralClosure_le_iff (T := R.toSubring)).2 mem
  exact h.localAt_le closure (algebraic.mem_localAt_integralClosure (fun g ↦ h.subset (mem g)) ha)
section Curve
variable {F : Type*} [Field F] [Algebra F K] {B : Subalgebra F K} [IsIntegrallyClosedIn B K]
theorem Dominates.coe_eq_of_transcendental (h : Dominates O B) (dim : Algebra.trdeg F K ≤ 1) {z : K}
    (mem : z ∈ B) (free : Transcendental F z) : (B : Set K) = O := by
  let G := Algebra.adjoin F {z}
  have independent : AlgebraicIndependent F fun _ : Unit ↦ z :=
    algebraicIndependent_unique_type_iff.2 free
  have : Algebra.IsAlgebraic G K :=
    (independent.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa)).isAlgebraic_iff.2
      fun _ ↦ .of_mem (Algebra.self_mem_adjoin_singleton F _)
  exact h.subset.antisymm fun a ha ↦ h.mem_of_isAlgebraic
    (fun g : G ↦ Algebra.adjoin_singleton_le mem g.2) ha (Algebra.IsAlgebraic.isAlgebraic a)
theorem Dominates.coe_eq_of_trdeg_le_one [IsFractionRing B K] (h : Dominates O B)
    (dim : Algebra.trdeg F K ≤ 1) : (B : Set K) = O := by
  refine h.subset.antisymm fun a ha ↦ ?_
  obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective B a
  by_cases algebraic : IsAlgebraic F (c : K)
  · simpa [div_eq_mul_inv] using mul_mem b.2 (B.inv_mem_of_algebraic algebraic)
  · exact (h.coe_eq_of_transcendental dim c.2 algebraic).ge ha
end Curve
theorem Dominates.comap_eq {F : Type*} [Field F] [Algebra F K] (h : Dominates O R)
    {O' : ValuationSubring K} (h' : Dominates O' R)
    (constants : ∀ c : F, algebraMap F K c ∈ O → algebraMap F K c ∈ R) :
    O'.comap (algebraMap F K) = O.comap (algebraMap F K) := by
  refine le_antisymm (fun c hc ↦ ?_) fun c hc ↦ h'.subset (constants c hc)
  obtain mem | inv := (O.comap (algebraMap F K)).mem_or_inv_mem c
  · exact mem
  · exact h.subset (h'.mem_of_inv_mem hc (by simpa using constants _ inv))
end FunctionField
end

-- Lib.Curve.Extension.Integral
section
open FunctionField IntermediateField IsDedekindDomain Module Polynomial ValuationSubring WithZero
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem Place.integralOver_subset (P : Place k K) {R : Type*} [CommRing R] [Algebra R k]
    [Algebra R K] [IsScalarTower R k K] {t : K} (finite : P.1 t ≤ 1) :
    (integralOver R {t} : Set K) ⊆ P.ring :=
  P.ring.integralOver_subset (.of_tower P.algebraMap_mem_ring R) (by simpa)
section
variable {t : K} [FiniteDimensional k⟮t⟯ K]
instance : IsFractionRing (integralOver k {t}) K :=
  integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {t}) k⟮t⟯ K
variable [Algebra.IsSeparable k⟮t⟯ K]
instance : IsDedekindDomain (integralOver k {t}) :=
  integralClosure.isDedekindDomain (Algebra.adjoin k {t}) k⟮t⟯ K
instance : Algebra.FiniteType k (integralOver k {t}) := Algebra.finiteType_integralClosure_adjoin k
def Place.ofPrime (p : HeightOneSpectrum (integralOver k {t})) : Place k K :=
  ⟨p.valuation K, p.valuation_surjective K, Valuation.IsTrivialOn.eq_one⟩
theorem Place.exists_ofPrime_eq (P : Place k K) (regular : P.1 t ≤ 1) :
    ∃ p : HeightOneSpectrum (integralOver k {t}), ofPrime p = P := by
  obtain ⟨p, eq⟩ := P.ring.exists_eq_valuationSubring_adic (A := integralOver k {t}) P.ring_ne_top
    fun a ↦ P.integralOver_subset regular a.2
  exact ⟨p, eq_of_ring_le eq.ge⟩
end
variable [IsFunctionField k K]
theorem eq_top_or_exists_ring_eq (V : ValuationSubring K) (hk : V.IsOver k) :
    V = ⊤ ∨ ∃ P : Place k K, P.ring = V := by
  refine or_iff_not_imp_left.2 fun hV ↦ ?_
  obtain ⟨t, htV, -, finite, separable⟩ := IsFunctionField.exists_isSeparating_mem k V
  obtain ⟨p, rfl⟩ := V.exists_eq_valuationSubring_adic (A := integralOver k {t}) hV
    fun f ↦ V.integralOver_subset hk (by simpa) f.2
  exact ⟨.ofPrime p, rfl⟩
theorem isIntegral_iff_valuation_le_one {R : Type*} [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] {f : K} : IsIntegral R f ↔
      ∀ P : Place k K, (∀ r, P.1 (algebraMap R K r) ≤ 1) → P.1 f ≤ 1 := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine ⟨fun hf P ↦ hf P.ring, fun hf V hRV ↦ ?_⟩
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq V (.of_tower hRV k)
  · exact ValuationSubring.mem_top f
  · exact hf P hRV
theorem mem_integralOver {t f : K} (regular : ∀ P : Place k K, P.1 t ≤ 1 → P.1 f ≤ 1) :
    f ∈ integralOver k {t} :=
  isIntegral_iff_valuation_le_one.2
    fun P finite ↦ regular P (finite ⟨t, Algebra.self_mem_adjoin_singleton k t⟩)
theorem isAlgebraic_iff_valuation_le_one {f : K} :
    IsAlgebraic k f ↔ ∀ P : Place k K, P.1 f ≤ 1 := by
  rw [isAlgebraic_iff_isIntegral, isIntegral_iff_valuation_le_one (k := k)]
  exact forall_congr' fun P ↦ imp_iff_right P.algebraMap_mem_ring
theorem exists_one_lt_valuation_of_transcendental {f : K} (hf : Transcendental k f) :
    ∃ P : Place k K, 1 < P.1 f := by
  simpa [Transcendental, isAlgebraic_iff_valuation_le_one] using hf
instance : Infinite (Place k K) := by
  refine ⟨fun _ ↦ ?_⟩
  obtain ⟨f, hf, largest⟩ := exists_maximalFor_of_wellFoundedGT (Transcendental k)
    (fun f : K ↦ {P : Place k K | 1 < P.1 f})
    (IsFunctionField.exists_isSeparating.imp fun _ ht ↦ ht.transcendental)
  have keeps (g : K) (P : Place k K) (pole : 1 < P.1 g) : 1 < P.1 (g + g⁻¹) := by
    rwa [P.1.map_add_eq_of_lt_left (by simpa using (inv_lt_one_of_one_lt₀ pole).trans pole)]
  obtain ⟨P, zero : 1 < P.1 f⁻¹⟩ :=
    exists_one_lt_valuation_of_transcendental (IsAlgebraic.inv_iff.not.2 hf)
  have new : 1 < P.1 (f + f⁻¹) := by simpa [add_comm] using keeps f⁻¹ P zero
  have nonconstant : Transcendental k (f + f⁻¹) :=
    fun algebraic ↦ new.not_ge (isAlgebraic_iff_valuation_le_one.1 algebraic P)
  have pole : 1 < P.1 f := largest nonconstant (keeps f) new
  exact zero.not_gt (by simpa using inv_lt_one_of_one_lt₀ pole)
theorem exists_algebraMap_eq_of_valuation_le_one [IsIntegrallyClosedIn k K] {f : K}
    (hf : ∀ P : Place k K, P.1 f ≤ 1) : ∃ a, algebraMap k K a = f :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (isAlgebraic_iff_valuation_le_one.mpr hf).isIntegral
theorem coe_localAt_eq {A B : Subalgebra k K} [IsFractionRing A K] [IsIntegrallyClosedIn A K]
    (le : A ≤ B) {W : ValuationSubring K} (hW : (B : Set K) ⊆ W) : (localAt B W : Set K) = W :=
  have eq : (localAt A W : Set K) = W :=
    (dominates_localAt (.trans le hW)).coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq k K).le
  (dominates_localAt hW).subset.antisymm (eq.ge.trans (localAt_mono le W))
instance Place.essFiniteType (P : Place k K) : Algebra.EssFiniteType k P.ring := by
  obtain ⟨t, hP, -, finite, separable⟩ := IsFunctionField.exists_isSeparating_mem k P.ring
  have eq : localAt (integralOver k {t}) P.ring = IsOver.toSubalgebra P.algebraMap_mem_ring :=
    SetLike.coe_injective (coe_localAt_eq le_rfl (P.integralOver_subset hP))
  exact congr(Algebra.EssFiniteType k $eq).mp inferInstance
theorem finite_setOf_one_lt_valuation (f : K) : {P : Place k K | 1 < P.1 f}.Finite := by
  have chart {t : K} (ht : IsSeparating k t) : {P : Place k K | P.1 t ≤ 1 ∧ 1 < P.1 f}.Finite := by
    obtain ⟨-, finite, separable⟩ := ht
    refine ((HeightOneSpectrum.Support.finite (integralOver k {t}) f).image Place.ofPrime).subset ?_
    rintro P ⟨regular, pole⟩
    obtain ⟨p, rfl⟩ := P.exists_ofPrime_eq regular
    exact ⟨p, pole, rfl⟩
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  exact ((chart ht).union (chart ht.inv)).subset fun P pole ↦ (P.ring.mem_or_inv_mem t).imp
    (⟨·, pole⟩) (⟨·, pole⟩)
theorem finite_setOf_valuationSubring_notMem (f : K) :
    {O : ValuationSubring K | O.IsOver k ∧ f ∉ O}.Finite := by
  refine ((finite_setOf_one_lt_valuation (k := k) f).image Place.ring).subset ?_
  rintro O ⟨constants, pole⟩
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq O constants
  · exact (pole trivial).elim
  · exact ⟨P, show 1 < P.1 f from lt_of_not_ge pole, rfl⟩
variable (k) in
theorem eventually_valuation_le_one (f : K) : ∀ᶠ P : Place k K in .cofinite, P.1 f ≤ 1 := by
  simpa using finite_setOf_one_lt_valuation f
theorem exists_place_ring_le_valuationSubring (O : ValuationSubring K) (constants : O.IsOver k) :
    ∃ Q : Place k K, Q.ring ≤ O := by
  obtain rfl | ⟨Q, rfl⟩ := eq_top_or_exists_ring_eq O constants
  · exact ⟨Classical.arbitrary _, le_top⟩
  · exact ⟨Q, le_rfl⟩
end Curve
end
end

-- Lib.Valuation.ZariskiRiemann.Chart
section
section
namespace FunctionField
end FunctionField
open FunctionField
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {ι : Type*} {O : ValuationSubring K}
theorem FunctionField.exists_inChart [Finite ι] {x : ι → K} (hx : x ≠ 0) (O : ValuationSubring K) :
    ∃ b, InChart x b O := by
  obtain ⟨b, ne_zero, largest⟩ := exists_ne_zero_forall_map_le O.valuation hx
  exact ⟨b, ne_zero, fun i => O.div_mem_of_valuation_le (largest i)⟩
theorem InChart.valuation_le {x : ι → K} {b : ι} (hb : InChart x b O) (i : ι) :
    O.valuation (x i) ≤ O.valuation (x b) :=
  (O.valuation_le_iff_div_mem hb.1).2 (hb.2 i)
theorem InChart.inChart_iff {x : ι → K} {b i : ι} (hb : InChart x b O) :
    InChart x i O ↔ ¬O.valuation (x i / x b) < 1 := by
  have pos : 0 < O.valuation (x b) := O.valuation.pos_iff.2 hb.1
  rw [map_div₀, div_lt_one₀ pos, not_lt]
  exact ⟨(·.valuation_le b), fun le => ⟨O.valuation.pos_iff.1 (pos.trans_le le), fun j =>
    O.div_mem_of_valuation_le ((hb.valuation_le j).trans le)⟩⟩
theorem FunctionField.div_mem_chart (x : ι → K) (i b : ι) : x i / x b ∈ chart k x b :=
  Algebra.subset_adjoin ⟨i, rfl⟩
theorem FunctionField.chart_le_iff {x : ι → K} {b : ι} {A : Subalgebra k K} :
    chart k x b ≤ A ↔ ∀ i, x i / x b ∈ A :=
  Algebra.adjoin_le_iff.trans Set.range_subset_iff
theorem InChart.dominates_localAt {x : ι → K} {b : ι} (hb : InChart x b O)
    (hO : O.IsOver k) : Dominates O (localAt (chart k x b) O) :=
  FunctionField.dominates_localAt ((adjoin_subset_iff hO).2 (Set.range_subset_iff.2 hb.2))
theorem InChart.localAt {x : ι → K} {b : ι} (hb : InChart x b O) :
    InChart x b (localAt (chart k x b) O) :=
  ⟨hb.1, fun i ↦ le_localAt _ O (div_mem_chart x i b)⟩
open MvPolynomial Filter
variable {x : ι → K} {b : ι}
theorem FunctionField.aeval_div_pow_mem_chart {F : MvPolynomial ι k} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval x F / x b ^ d ∈ chart k x b := by
  rw [← hF.aeval_div, chart, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨F, rfl⟩
theorem FunctionField.eventually_exists_isHomogeneous (hb : x b ≠ 0) {a : K} (ha : a ∈ chart k x b) :
    ∀ᶠ d : ℕ in atTop, ∃ F : MvPolynomial ι k, F.IsHomogeneous d ∧ aeval x F = x b ^ d * a := by
  rw [chart, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at ha
  obtain ⟨P, rfl⟩ := ha
  filter_upwards [eventually_ge_atTop P.totalDegree] with d degree_le
  exact ⟨homogenize b id d P, isHomogeneous_homogenize .., aeval_homogenize_of_ne_zero degree_le hb⟩
end
end

-- Lib.Valuation.Place.SpecializationExtension
section
open MvPolynomial FunctionField Set
variable {R K F σ : Type*} [CommRing R] [Field K] [Field F] [IsAlgClosed F]
  [Algebra R K] [Algebra R F] {x : σ → K} {y : σ → F}
theorem SpecializesOver.exists_placeOver (h : SpecializesOver R x y) : ∃ π :
    PlaceOver R K F, ∀ i, x i ∈ π.ring ∧ π.toSpecialization (x i) = y i := by
  obtain ⟨π, hπ⟩ := (MvPolynomial.aeval x).exists_placeOver (MvPolynomial.aeval y) h
  exact ⟨π, fun i ↦ by simpa using hπ (X i)⟩
theorem SpecializesOver.exists_algebra_values {k : Type*} (E : Type*) [Field k] [Field E]
    [Algebra k E] [Algebra k K] [Algebra k F] [Algebra E K] [IsScalarTower k E K]
    [Algebra.IsAlgebraic k E] (h : SpecializesOver k x y) :
    ∃ (_ : Algebra E F) (_ : IsScalarTower k E F), SpecializesOver E x y := by
  obtain ⟨π, hπ⟩ := h.exists_placeOver
  let j := IsScalarTower.toAlgHom k E K
  have mem : π.ring.IsOver E := .of_isIntegral π.algebraMap_mem E
  let ψ : E →ₐ[k] F := (π.isAlgHomOn.toAlgHom (range_subset_iff.2 mem)).comp j.rangeRestrict
  algebraize [ψ.toRingHom]
  have hom : IsAlgHomOn E π.toSpecialization π.toSpecialization.domain :=
    ⟨π.isAlgHomOn.1, mem, fun _ ↦ rfl⟩
  exact ⟨_, .of_algHom ψ, hom.specializesOver_of_apply_eq hπ⟩
end

-- Lib.CommAlg.IntegralExtension.Basic
section
open Polynomial
theorem IsIntegral.map_of_forall_isIntegral {S A R B : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [CommRing R] [CommRing B] [Algebra R B] {a : A}
    (ha : IsIntegral S a) (φ : A →+* B)
    (base : ∀ s, IsIntegral R (φ (algebraMap S A s))) : IsIntegral R (φ a) :=
  isIntegral_trans _ <| ha.map_of_comp_eq
    ((φ.comp (algebraMap S A)).codRestrict (integralClosure R B) base) φ rfl
theorem IsIntegral.map_of_generators {R A B E : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing E] [Algebra R B] [Algebra A E] {s : Set B} {b : B}
    (hb : IsIntegral (Algebra.adjoin R s) b) (f : B →+* E)
    (constants : ∀ c, IsIntegral A (f (algebraMap R B c)))
    (generators : ∀ a ∈ s, IsIntegral A (f a)) : IsIntegral A (f b) :=
  hb.map_of_forall_isIntegral f fun c ↦
    f.apply_mem_of_mem_adjoin (S := integralClosure A E) c.2 constants generators
theorem IsIntegral.of_adjoin_of_forall_isIntegral {R S L : Type*} [CommRing R] [CommRing S]
    [CommRing L] [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L] {s : Set L} {a : L}
    (ha : IsIntegral (Algebra.adjoin R s) a) (hs : ∀ x ∈ s, IsIntegral S x) : IsIntegral S a :=
  ha.map_of_generators (.id L)
    (fun c ↦ IsScalarTower.algebraMap_apply R S L c ▸ isIntegral_algebraMap) hs
theorem isIntegral_adjoin_range_comp_iff {R A B ι : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (injective : Function.Injective f) {t : ι → A}
    {a : A} : IsIntegral (Algebra.adjoin R (.range (f ∘ t))) (f a) ↔
      IsIntegral (Algebra.adjoin R (.range t)) a := by
  simp only [isIntegral_adjoin_range_iff_isIntegralElem, Function.comp_def,
    ← MvPolynomial.comp_aeval]
  exact RingHom.IsIntegralElem.map_iff (g := f.toRingHom) injective
theorem IsIntegrallyClosed.of_dvd {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    (dvd : ∀ (a b : R) (p : R[X]), b ≠ 0 → p.Monic →
      (∀ φ : R →+* K, φ b ≠ 0 → p.eval₂ φ (φ a / φ b) = 0) → b ∣ a) : IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff (FractionRing R)).2 fun {x} ⟨p, monic, root⟩ ↦ ?_
  obtain ⟨a, b, mem, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have cleared : (p.scaleRoots b).eval a = 0 := by
    simpa [aeval_algebraMap_apply] using
      scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective R _) root mem
  have at_point (φ : R →+* K) (ne : φ b ≠ 0) : p.eval₂ φ (φ a / φ b) = 0 := by
    simpa [mul_div_cancel₀, ne, cleared] using scaleRoots_eval₂_mul (p := p) φ (φ a / φ b) b
  have hb := nonZeroDivisors.ne_zero mem
  obtain ⟨c, rfl⟩ := dvd a b p hb monic at_point
  exact ⟨c, by simp [hb]⟩
theorem IsIntegral.isAlmostIntegral_of_mem_closure {Ω : Type*} [Field Ω] {R : Subring Ω} {s : Ω}
    (hs : IsIntegral R s) (mem : s ∈ Subfield.closure R) : IsAlmostIntegral R s := by
  obtain ⟨n, hn, d, hd, rfl⟩ := Subfield.mem_closure_iff.1 mem
  rw [R.closure_eq] at hn hd
  refine hs.isAlmostIntegral_of_exists_smul_mem_range ?_
  obtain rfl | ne := eq_or_ne d 0
  · exact ⟨1, by simp⟩
  · exact ⟨⟨d, hd⟩, by simpa [Subtype.ext_iff], ⟨n, hn⟩, (mul_div_cancel₀ n ne).symm⟩
end

-- Lib.Valuation.IntegralClosure.HeightOne
section
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {x : K}
theorem FunctionField.exists_coe_localAt_eq_and_notMem {B : Subalgebra k K} [IsFractionRing B K]
    [IsIntegrallyClosed B] [IsNoetherianRing B] (hx : x ∉ B) :
    ∃ O : ValuationSubring K, (localAt B O : Set K) = O ∧ x ∉ O := by
  let D (y : K) : Ideal B := (1 : Submodule B K).colon {y}
  have mem_D {s y} : s ∈ D y ↔ s * y ∈ B := by
    simp [D, Submodule.mem_colon_singleton, Subalgebra.smul_def]
  obtain ⟨P, minimal⟩ := (D x).nonempty_minimalPrimes (by simpa [Ideal.ne_top_iff_one, mem_D])
  obtain ⟨g, rfl : P = D g⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes minimal
  have := minimal.isPrime
  obtain ⟨O, subset, eq⟩ := exists_eq_centre (D g)
  have clears {s} (hs : s ∈ B) : s * g ∈ B ↔ O.valuation s < 1 := by
    rw [← mem_centre subset (a := ⟨s, hs⟩), ← eq, mem_D]
  have not_le (y) (hy : y ∈ O) : ¬D y ≤ D g := fun inside ↦ by
    let J := Submodule.map (Algebra.linearMap B K) (D y)
    have stable : ∀ s ∈ J, g • s ∈ J := by
      rintro _ ⟨s, hs, rfl⟩
      have mem : s * g ∈ B := mem_D.1 (inside hs)
      have mul_lt : O.valuation (s * y) < 1 :=
        mul_comm y _ ▸ O.valuation_mul_lt_one hy ((clears s.2).1 mem)
      have mul_mem : s * y * g ∈ B := (clears (mem_D.1 hs)).2 mul_lt
      exact ⟨⟨s * g, mem⟩, mem_D.2 (by rwa [mul_right_comm] at mul_mem), mul_comm ..⟩
    obtain ⟨⟨s, ne⟩, b, eq : b.1 = s * y⟩ :=
      IsLocalization.exists_integer_multiple (nonZeroDivisors B) y
    have integral : IsIntegral B g := isIntegral_of_smul_mem_submodule J
      (J.ne_bot_iff.2 ⟨s, ⟨s, mem_D.2 (eq ▸ b.2), rfl⟩, by simpa using ne⟩)
      (Submodule.FG.map _ (IsNoetherian.noetherian (D y))) g stable
    obtain ⟨b, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
    simpa using clears B.one_mem
  refine ⟨O, (dominates_localAt subset).subset.antisymm fun y hy ↦ ?_, (not_le x · minimal.le)⟩
  obtain ⟨s, hs : s ∈ D y, off : s ∉ D g⟩ := Set.not_subset.1 (not_le y hy)
  exact ⟨s, s.2, (notMem_centre subset).1 (mt (eq.ge ·) off), mem_D.1 hs⟩
end

-- Lib.Valuation.LinearAlgebra.CongruenceSubgroup
section
open Matrix AbsoluteValue
noncomputable section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι]
abbrev padicAbs (l : ℕ) [Fact l.Prime] : AbsoluteValue ℚ_[l] ℝ := NormedField.toAbsoluteValue _
instance (l : ℕ) [Fact l.Prime] : Fact (IsNonarchimedean (padicAbs l)) :=
  ⟨IsUltrametricDist.isNonarchimedean_norm⟩
theorem matrixNorm_padicAbs_le_iff {A : Matrix ι ι ℚ_[l]} {b : ℝ} (nonneg : 0 ≤ b) :
    (padicAbs l).matrixNorm A ≤ b ↔ ∀ i j, ‖A i j‖ ≤ b :=
  matrixNorm_le_iff nonneg
theorem Matrix.GeneralLinearGroup.isIntegralUpToPow_padicInt_iff {n N : ℕ}
    {g : GL (Fin n) ℚ_[l]} :
    g.IsIntegralUpToPow l N ℤ_[l] ↔ (padicAbs l).IsBoundedWithInverse (l ^ N) g := by
  have entry (a : ℚ_[l]) : l ^ N • a ∈ (algebraMap ℤ_[l] ℚ_[l]).range ↔ ‖a‖ ≤ l ^ N :=
    calc _ ↔ ‖l ^ N • a‖ ≤ 1 := ⟨fun ⟨z, eq⟩ ↦ eq ▸ z.2, fun le ↦ ⟨⟨_, le⟩, rfl⟩⟩
      _ ↔ _ := by simp [inv_mul_le_one₀, NeZero.pos]
  simp only [isBoundedWithInverse_iff (by positivity : 0 ≤ (l : ℝ) ^ N), forall_and]
  exact and_congr (forall₂_congr fun _ _ ↦ entry _) (forall₂_congr fun _ _ ↦ entry _)
open scoped Norms.Elementwise in
theorem matrixNorm_padicAbs {A : Matrix ι ι ℚ_[l]} : (padicAbs l).matrixNorm A = ‖A‖ :=
  ((matrixNorm_padicAbs_le_iff (norm_nonneg A)).2 fun _ _ ↦ norm_apply_le_norm _).antisymm
    ((norm_le_iff (padicAbs l).matrixNorm_nonneg).2 (padicAbs l).le_matrixNorm)
variable [DecidableEq ι]
theorem isBoundedWithInverse_one_iff_exists_map {g : GL ι ℚ_[l]} :
    (padicAbs l).IsBoundedWithInverse 1 g ↔ ∃ a : GL ι ℤ_[l], a.map (algebraMap _ ℚ_[l]) = g :=
  .trans (by simpa only [forall_and] using! (padicAbs l).isBoundedWithInverse_iff zero_le_one)
    Subring.mem_generalLinear_iff_exists_map
variable (l) in
def padicCongruenceSubgroup (M : ℕ) : Subgroup (GL ι ℚ_[l]) :=
  .ofDiv
    {g | (padicAbs l).IsBoundedWithInverse 1 g ∧ (padicAbs l).matrixNorm (g.1 - 1) ≤ ‖(M : ℚ_[l])‖}
    ⟨1, ⟨matrixNorm_one_le, matrixNorm_one_le⟩, by simp [matrixNorm_le_iff]⟩ <| by
      rintro g ⟨g_bounded, g_near⟩ h ⟨h_bounded, h_near⟩
      have close : (padicAbs l).matrixNorm (g.1 - h.1) ≤ ‖(M : ℚ_[l])‖ := by
        simpa using matrixNorm_sub_le_max.trans (max_le g_near h_near)
      exact ⟨by simpa using g_bounded.mul h_bounded.inv,
        by simpa [sub_mul] using matrixNorm_mul_le_mul close h_bounded.inv_le⟩
variable {M N : ℕ} {g k : GL ι ℚ_[l]}
theorem matrixNorm_le_one_of_sub_one_le {A : Matrix ι ι ℚ_[l]}
    (near : (padicAbs l).matrixNorm (A - 1) ≤ ‖(M : ℚ_[l])‖) : (padicAbs l).matrixNorm A ≤ 1 :=
  matrixNorm_le_of_sub_one_le (near.trans (IsUltrametricDist.norm_natCast_le_one _ M)) le_rfl
theorem mul_inv_mem_padicCongruenceSubgroup {b : ℝ} (hg : (padicAbs l).IsBoundedWithInverse b g)
    (hk : (padicAbs l).IsBoundedWithInverse b k)
    (close : (padicAbs l).matrixNorm (g.1 - k.1) * b ≤ ‖(M : ℚ_[l])‖) :
    g * k⁻¹ ∈ padicCongruenceSubgroup l M := by
  have near : (padicAbs l).matrixNorm ((g * k⁻¹).1 - 1) ≤ ‖(M : ℚ_[l])‖ := by
    simpa [sub_mul] using (matrixNorm_mul_le_mul le_rfl hk.inv_le).trans close
  have near_inv : (padicAbs l).matrixNorm ((g * k⁻¹)⁻¹.1 - 1) ≤ ‖(M : ℚ_[l])‖ := by
    rw [← matrixNorm_neg]
    simpa [sub_mul] using (matrixNorm_mul_le_mul le_rfl hg.inv_le).trans close
  exact ⟨⟨matrixNorm_le_one_of_sub_one_le near, matrixNorm_le_one_of_sub_one_le near_inv⟩, near⟩
theorem conj_mem_padicCongruenceSubgroup_of_mul_sq (pos : 0 < N)
    (bounded : (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ g)
    (hk : k ∈ padicCongruenceSubgroup l (M * N ^ 2)) :
    g * k * g⁻¹ ∈ padicCongruenceSubgroup l M := by
  refine mul_inv_mem_padicCongruenceSubgroup (by simpa using bounded.mul hk.1) bounded ?_
  grw [Units.val_mul, ← mul_sub_one, matrixNorm_mul_le_mul bounded.le hk.2]
  simp [sq, ← mul_assoc, mul_comm ‖(N : ℚ_[l])‖⁻¹, pos.ne']
theorem isBoundedWithInverse_inv_norm_natCast_iff (pos : 0 < N) :
    (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ g ↔
      ∀ i j, ‖N * g.1 i j‖ ≤ 1 ∧ ‖N * g⁻¹.1 i j‖ ≤ 1 := by
  have norm_pos : 0 < ‖(N : ℚ_[l])‖ := by simpa using pos.ne'
  simp only [norm_mul, ← le_inv_mul_iff₀ norm_pos, mul_one]
  exact (padicAbs l).isBoundedWithInverse_iff (inv_pos.2 norm_pos).le
end
end

-- Lib.CommAlg.Smooth.Local
section
open IsLocalRing
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
open MvPolynomial in
theorem RingHom.FormallySmooth.algebraicIndependent [FaithfulSMul R B] {σ : Type*} [Fintype σ]
    {y : σ → B} (smooth : (aeval (R := R) y).toRingHom.FormallySmooth) :
    AlgebraicIndependent R y := by
  obtain ⟨τ, expansion, -⟩ := smooth.exists_taylor_expansion (.id R B)
  refine .of_comp τ ?_
  rw [Function.comp_def, funext expansion]
  exact (MvPowerSeries.algebraicIndependent_C_add_X y).restrictScalars
    (FaithfulSMul.algebraMap_injective R B)
variable [IsLocalRing B] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B]
open KaehlerDifferential in
theorem Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top.{u} [FaithfulSMul R B]
    {κ : Type u} {y : κ → B} (span : Submodule.span B (.range fun l ↦ D R B (y l)) = ⊤) :
    ∃ (τ : Type u) (_ : Fintype τ) (I : τ → κ), AlgebraicIndependent R (y ∘ I) ∧
      Submodule.span B (.range fun i ↦ D R B (y (I i))) = ⊤ := by
  obtain ⟨τ, I, b, hb : ∀ l, b l = D R B (y (I l))⟩ := Module.exists_basis_of_span_of_flat _ span
  have := Module.Finite.finite_basis b
  cases nonempty_fintype τ
  exact ⟨τ, ‹_›, I, (formallyEtale_aeval_of_basis b hb).formallySmooth.algebraicIndependent,
    funext hb ▸ b.span_eq⟩
variable (R B) in
theorem Algebra.exists_smooth_subalgebra [IsNoetherianRing R] {S : Set B} (finite : S.Finite) :
    ∃ A : Subalgebra R B, Smooth R A ∧ S ⊆ A := by
  obtain ⟨A, Q, _, _, ⟨e⟩, embeds⟩ := EssFiniteType.exists_equiv_localization_atPrime R finite
  have : FinitePresentation R A := FinitePresentation.of_finiteType.1 ‹_›
  have : IsSmoothAt R Q := .of_equiv e
  obtain ⟨f, hf, smooth⟩ := IsSmoothAt.exists_notMem_smooth R Q
  obtain ⟨φ, injective, subset⟩ := embeds f hf
  exact ⟨φ.range, Algebra.Smooth.of_equiv (A := Localization.Away f)
    (AlgEquiv.ofInjective φ injective), subset⟩
end

-- Lib.CommAlg.Smooth.Normal
section
theorem Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed (R B : Type*) [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] [CommRing B] [IsLocalRing B] [Algebra R B]
    [FaithfulSMul R B] [EssFiniteType R B] [FormallySmooth R B] :
    IsDomain B ∧ IsIntegrallyClosed B := by
  obtain ⟨τ, _, T, independent, span⟩ :=
    exists_algebraicIndependent_span_eq_top (KaehlerDifferential.span_range_derivation R B)
  let P := MvPolynomial τ R
  algebraize [(MvPolynomial.aeval (R := R) T).toRingHom]
  have : EssFiniteType P B := .of_comp R P B
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective _ _).2 independent
  have : FormallyUnramified P B := KaehlerDifferential.formallyUnramified_of_span_eq_top span P
    fun i ↦ ⟨.X i, MvPolynomial.aeval_X T i⟩
  obtain ⟨domain, -, normal⟩ :=
    FormallyUnramified.isDomain_and_formallyEtale_and_isIntegrallyClosed P B
  exact ⟨domain, normal⟩
theorem IsIntegrallyClosed.of_formallySmooth (R B : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B]
    [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B] : IsIntegrallyClosed B :=
  .of_localization_maximal fun P _ _ ↦
    have : FaithfulSMul R (Localization.AtPrime P) := .trans R B _
    (Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed R (Localization.AtPrime P)).2
theorem Ideal.isPrime_map_of_formallySmooth (R B : Type*) [CommRing R] [CommRing B] [IsLocalRing B]
    [Algebra R B] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B] (𝔪 : Ideal R)
    [𝔪.IsMaximal] (ne_top : 𝔪.map (algebraMap R B) ≠ ⊤) : (𝔪.map (algebraMap R B)).IsPrime := by
  let F := B ⧸ 𝔪.map (algebraMap R B)
  let _ := Ideal.Quotient.field 𝔪
  have : Nontrivial F := Ideal.Quotient.nontrivial_iff.2 ne_top
  have : IsLocalRing F := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : Algebra.FormallySmooth (R ⧸ 𝔪) F :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B 𝔪).symm
  exact (Ideal.Quotient.isDomain_iff_prime _).1
    (Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed (R ⧸ 𝔪) F).1
end

-- Lib.CommAlg.Etale.Away
section
open MvPolynomial
theorem IsLocalization.of_fractions {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (injective : Function.Injective (algebraMap A R))
    (fraction : ∀ f, ∃ a w, IsUnit (algebraMap A R w) ∧ f * algebraMap A R w = algebraMap A R a) :
    IsLocalization ((IsUnit.submonoid R).comap (algebraMap A R)) R where
  map_units w := w.2
  surj f := have ⟨a, w, unit, eq⟩ := fraction f
    ⟨(a, ⟨w, unit⟩), eq⟩
  exists_of_eq eq := ⟨1, congrArg _ (injective eq)⟩
theorem RingHom.FormallyEtale.of_fractions {A R : Type} [CommRing A] [CommRing R] {φ : A →+* R}
    (injective : Function.Injective φ) (fraction : ∀ f, ∃ a w, IsUnit (φ w) ∧ f * φ w = φ a) :
    φ.FormallyEtale :=
  letI := φ.toAlgebra
  have := IsLocalization.of_fractions injective fraction
  RingHom.formallyEtale_algebraMap.2 (.of_isLocalization ((IsUnit.submonoid R).comap φ))
namespace Algebra
open KaehlerDifferential
variable {W A ι : Type} [CommRing W] [CommRing A] [Algebra W A] {t : ι → A}
theorem IsEtaleCoordinates.span_eq_top [Fintype ι] [FormallyUnramified ℤ W]
    (etale : IsEtaleCoordinates W t) {S : Type} [CommRing S] {g : A →+* S}
    (unramified : g.FormallyUnramified) :
    Submodule.span S (.range fun i ↦ D ℤ S (g (t i))) = ⊤ := by
  let R := MvPolynomial ι W
  let φ : R →+* S := g.comp (aeval t).toRingHom
  have : φ.FormallyUnramified := etale.formallyUnramified.comp unramified
  algebraize [φ]
  let N := Submodule.span S (.range fun i ↦ D ℤ S (g (t i)))
  have polynomials (P : R) : D ℤ S (g (aeval t P)) ∈ N := by
    rw [Derivation.map_map_aeval]
    exact sum_mem fun i _ ↦ N.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  exact eq_top_of_forall_D_mem <|
    (D ℤ S).map_mem_of_formallyUnramified R (.id S) (fun _ _ ↦ N.smul_mem _) polynomials
theorem Etale.mem_map_of_forall_under_eq {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Etale R S] (P : Ideal R) [P.IsPrime] {a : S}
    (mem : ∀ 𝔭 : Ideal S, 𝔭.IsPrime → 𝔭.under R = P → a ∈ 𝔭) : a ∈ P.map (algebraMap R S) := by
  have := FormallyUnramified.isReduced_of_field P.ResidueField (P.Fiber S)
  have zero : (1 ⊗ₜ a : P.Fiber S) = 0 := IsReduced.eq_zero _ <| nilpotent_iff_mem_prime.2
    fun Q _ ↦ mem (Q.comap TensorProduct.includeRight) inferInstance (Ideal.over_def _ P).symm
  replace zero : (1 : R ⧸ P) ⊗ₜ[R] a = 0 := Module.Flat.rTensor_preserves_injective_linearMap
    (IsScalarTower.toAlgHom R _ P.ResidueField).toLinearMap (IsFractionRing.injective ..) (by simpa)
  exact (Ideal.smul_top_eq_map P).le ((LinearMap.ker_tensorProductMk S).le zero)
theorem IsEtaleCoordinates.dvd (etale : IsEtaleCoordinates W t) {π : W} (prime : Prime π) {a : A}
    (mem : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → (∀ P : MvPolynomial ι W, aeval t P ∈ 𝔭 ↔ C π ∣ P) → a ∈ 𝔭) :
    algebraMap W A π ∣ a := by
  let R := MvPolynomial ι W
  algebraize [(aeval (R := W) t).toRingHom]
  have : Etale R A := etale
  have prime' : Prime (C π : R) := (prime_C_iff ι).2 prime
  have := (Ideal.span_singleton_prime prime'.ne_zero).2 prime'
  have dvd : a ∈ (Ideal.span {C π}).map (algebraMap R A) :=
    Etale.mem_map_of_forall_under_eq _ fun 𝔭 prime under ↦ mem 𝔭 prime
      fun P ↦ by rw [← Ideal.mem_span_singleton, ← under]; rfl
  simpa [Ideal.map_span, Ideal.mem_span_singleton, RingHom.algebraMap_toAlgebra] using dvd
theorem isEtaleCoordinates_of_forall_isMaximal [IsDomain W] [IsIntegrallyClosed W]
    [IsNoetherianRing W] [IsDomain A] [FiniteType W A] [Finite ι] (free : AlgebraicIndependent W t)
    (eq_zero : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal] (δ : Derivation W A (A ⧸ 𝔪)),
      (∀ i, δ (t i) = 0) → δ = 0) :
    IsEtaleCoordinates W t := by
  obtain ⟨etale, -⟩ :=
    formallyEtale_and_isIntegrallyClosed (span_range_D_eq_top_of_forall_isMaximal eq_zero) free
  algebraize [(aeval (R := W) t).toRingHom]
  exact ⟨etale, FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType W _ A)⟩
end Algebra
end

-- Lib.CommAlg.Etale.Finite
section
open MvPolynomial
universe u
variable {R B : Type*} {A : Type u} [CommRing R] [CommRing A] [CommRing B]
structure Algebra.FiniteEtaleAway {k σ : Type*} [CommRing k] [Algebra k B] (z : σ → B)
    (Δ : MvPolynomial σ k) : Prop where
  etale : IsEtaleCoordinates k z
  isUnit : IsUnit (aeval z Δ)
  exists_isIntegralElem (b : B) :
    ∃ n : ℕ, (aeval (R := k) z).toRingHom.IsIntegralElem (aeval z Δ ^ n * b)
theorem Algebra.isEtaleAt_bot [IsDomain R] [CharZero R] [IsDomain A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsAlgebraic R A] : IsEtaleAt R (⊥ : Ideal A) := by
  let K := FractionRing R
  let L := FractionRing A
  let := FractionRing.liftAlgebra R L
  have : FormallyEtale R K := .of_isLocalization (nonZeroDivisors R)
  have : FormallyEtale K L := .of_isSeparable K L
  change FormallyEtale R (Localization (⊥ : Ideal A).primeCompl)
  rw [Ideal.primeCompl_bot]
  exact .comp R K L
theorem Algebra.IsAlgebraic.exists_isIntegral_pow_smul [IsDomain R] [Algebra R A] [FiniteType R A]
    [Algebra.IsAlgebraic R A] : ∃ y ≠ (0 : R), ∀ a : A, ∃ m : ℕ, IsIntegral R (y ^ m • a) := by
  obtain ⟨S, generates⟩ := FiniteType.out (R := R) (A := A)
  obtain ⟨y, ne, integral⟩ := exists_integral_multiples R S
  refine ⟨y, ne, fun a ↦ ?_⟩
  obtain ⟨m, cleared⟩ : ∃ m : ℕ, ∀ n ≥ m, y ^ n • a ∈ integralClosure R A :=
    pow_smul_mem_of_smul_subset_of_mem_adjoin y S _ (Set.smul_set_subset_iff.2 integral)
      (generates.ge mem_top) (algebraMap_mem _ y)
  exact ⟨m, cleared m le_rfl⟩
open Algebra in
theorem IsTranscendenceBasis.exists_finiteEtaleAway {k σ : Type*} [Field k] [CharZero k] [Finite σ]
    [IsDomain A] [Algebra k A] [FiniteType k A] {z : σ → A} (hz : IsTranscendenceBasis k z)
    {g : A} (hg : g ≠ 0) : ∃ Δ : MvPolynomial σ k, aeval z Δ ≠ 0 ∧ g ∣ aeval z Δ ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
        [IsLocalization.Away (aeval z Δ) B], FiniteEtaleAway (fun i ↦ algebraMap A B (z i)) Δ := by
  let R := MvPolynomial σ k
  algebraize [(aeval (R := k) z).toRingHom]
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hz.1
  have : FinitePresentation R A :=
    FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType k R A)
  have algebraic : Algebra.IsAlgebraic R A :=
    (isAlgebraic_ringHom_iff_of_comp_eq hz.1.aevalEquiv (RingEquiv.refl A) rfl).1 hz.isAlgebraic
  have := isEtaleAt_bot (R := R) (A := A)
  obtain ⟨δ, δ_ne : δ ≠ 0, etale⟩ := exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal A)
  obtain ⟨y, y_ne, integral⟩ := algebraic.exists_isIntegral_pow_smul
  obtain ⟨r, r_ne, dvd_r⟩ : ∃ r ≠ (0 : R), g * δ ∣ aeval z r :=
    (algebraic.1 (g * δ)).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hg δ_ne))
  let c := aeval z (r * y)
  have dvd : g * δ ∣ c := dvd_r.trans (map_dvd _ (dvd_mul_right r y))
  refine ⟨r * y, (map_ne_zero_iff _ hz.1).2 (mul_ne_zero r_ne y_ne), dvd_of_mul_right_dvd dvd,
    fun B _ _ _ _ _ ↦ ?_⟩
  algebraize [(aeval (R := k) fun i ↦ algebraMap A B (z i)).toRingHom]
  have value (P : R) : algebraMap R B P = algebraMap A B (aeval z P) := aeval_algebraMap_apply B z P
  have : IsScalarTower R A B := .of_algebraMap_eq value
  have unit : IsUnit (algebraMap R B (r * y)) := value _ ▸ IsLocalization.Away.algebraMap_isUnit c
  refine ⟨RingHom.etale_algebraMap.2 ?_, unit, fun b ↦ ?_⟩
  ·
    have : Etale R (Localization.Away c) := by
      rw [← basicOpen_subset_etaleLocus_iff_etale] at etale ⊢
      exact fun p hp ↦ etale (mt (p.asIdeal.mem_of_dvd (dvd_of_mul_left_dvd dvd)) hp)
    exact .of_equiv
      ((IsLocalization.algEquiv (.powers c) (Localization.Away c) B).restrictScalars R)
  ·
    obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj c b
    obtain ⟨m, cleared⟩ := integral a
    have product : algebraMap R B (r * y) ^ (m + n) * b = algebraMap A B (r ^ m • y ^ m • a) := by
      rw [pow_add, mul_assoc, mul_comm _ b, value, eq, ← value]
      simp [mul_pow, mul_assoc, smul_def, ← IsScalarTower.algebraMap_apply]
    exact ⟨m + n, product.symm.subst (motive := IsIntegral R) (cleared.smul _).algebraMap⟩
end

-- Lib.CommAlg.IntegralExtension.FreeAction
section
open MulAction TensorProduct
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [MulSemiringAction G B]
theorem Algebra.FormallyEtale.of_directed {ι : Type} {S : ι → Subalgebra A B}
    (etale : ∀ i, FormallyEtale A (S i)) (directed : Directed (· ≤ ·) S) (mem : ∀ b, ∃ i, b ∈ S i) :
    FormallyEtale A B := by
  have := (mem 0).nonempty
  choose i mem using mem
  refine iff_comp_bijective.mpr fun C _ _ I hI ↦ ?_
  have bijective (j) := comp_bijective A (S j) I hI
  refine ⟨fun f g hfg ↦ AlgHom.ext fun b ↦ ?_, fun f ↦ ?_⟩
  · have agree : f.comp (S (i b)).val = g.comp (S (i b)).val :=
      (bijective _).injective congr(($hfg).comp _)
    exact congr($agree ⟨b, mem b⟩)
  · choose lift lift_eq using fun j ↦ (bijective j).surjective (f.comp (S j).val)
    have compatible (j l) (le : S j ≤ S l) : lift j = (lift l).comp (Subalgebra.inclusion le) := by
      apply (bijective j).injective
      rw [← AlgHom.comp_assoc, lift_eq, lift_eq]
      rfl
    let g := Subalgebra.iSupLift S directed lift compatible ⊤ fun b _ ↦ le_iSup S _ (mem b)
    have value (b) : g (toTop b) = lift _ ⟨b, mem b⟩ := Subalgebra.iSupLift_of_mem ..
    exact ⟨g.comp toTop, AlgHom.ext fun b ↦ by simpa [value] using (have eqStep1 := lift_eq _; congr(($eqStep1) ⟨b, mem b⟩))⟩
variable [TopologicalSpace G] [CompactSpace G]
  (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
include locallyConstant
theorem Algebra.formallyEtale_of_inertia_eq_bot [FaithfulSMul A B] [SMulCommClass G A B]
    [IsInvariant A B G] [Algebra.IsIntegral A B] (free : ∀ (K : Type) [Field K] (f : B →+* K)
      (g : G), (∀ b, f (g • b) = f b) → ∀ b : B, g • b = b) : FormallyEtale A B := by
  classical
  let H (s : Finset B) := stabilizer G ((↑) : s → B)
  let E (s) := FixedPoints.subalgebra A B (H s)
  have monotone : Monotone E := fun s t le e he g ↦
    he ⟨g, funext fun z ↦ congrFun g.2 ⟨z, le z.2⟩⟩
  have cover (b) : ∃ s, b ∈ E s := ⟨{b}, fun g ↦ congrFun g.2 ⟨b, by simp⟩⟩
  refine .of_directed (fun s ↦ ?_) monotone.directed_le cover
  have constant : IsLocallyConstant fun g : G ↦ g • ((↑) : s → B) :=
    (LocallyConstant.unflip fun z : s ↦ ⟨_, locallyConstant z⟩).isLocallyConstant
  have fixed : H s ≤ stabilizer G ⇑(E s).val := fun g hg ↦ funext fun e ↦ e.2 ⟨g, hg⟩
  have fixes (𝔮 : Ideal B) (_ : 𝔮.IsPrime) (g : G) (congruent : ∀ e : E s, g • e.1 - e ∈ 𝔮) :
      g • ⇑(E s).val = (E s).val := by
    let f := algebraMap B 𝔮.ResidueField
    have inertia : 𝔮.inertia G ≤ H s := fun h hh ↦
      have keeps (c) : f (h • c) = f c :=
        (RingHom.sub_mem_ker_iff f).1 (𝔮.ker_algebraMap_residueField.ge (hh c))
      funext fun z ↦ free _ f h keeps z
    exact fixed <| 𝔮.mem_of_inertia_le locallyConstant (constant.isClosed_fiber _) inertia
      fun e he ↦ congruent ⟨e, he⟩
  exact (MulSemiringAction.finite_and_etale Subtype.val_injective
    (finite_orbit_of_stabilizer_le fixed constant.range_finite) fixes).2.formallyEtale
theorem Subring.formallyEtale_of_inertia_eq_bot {R S : Subring B} [IsInvariantSubring G S]
    (free : ∀ (K : Type) [Field K] (f : S →+* K) (g : G), (∀ b, f (g • b) = f b) →
      ∀ b : S, g • b = b) (le : R ≤ S) (invariant : ∀ (g : G) (a : R), g • a.1 = a) {w : R}
    (unit : IsUnit (inclusion le w))
    (fraction : ∀ b ∈ S, (∀ g : G, g • b = b) → ∃ m : ℕ, w ^ m * b ∈ R) :
    (inclusion le).FormallyEtale := by
  replace locallyConstant (b : S) : IsLocallyConstant fun g : G ↦ g • b :=
    .desc _ Subtype.val (locallyConstant b) Subtype.val_injective
  let A := FixedPoints.subalgebra ℤ S G
  have : Algebra.IsIntegral A S := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun c ↦ (locallyConstant c).range_finite
  let φ := (inclusion le).codRestrict A fun a g ↦ Subtype.ext (invariant g a)
  replace unit : IsUnit (φ w) := .of_map (algebraMap A S) _ unit
  have lower : φ.FormallyEtale := .of_fractions (fun _ _ eq ↦ Subtype.ext congr($eq.1.1)) fun b ↦
    have ⟨m, mem⟩ := fraction b b.1.2 (congrArg Subtype.val <| b.2 ·)
    ⟨⟨_, mem⟩, w ^ m, unit.pow m, mul_comm ..⟩
  exact lower.comp (RingHom.formallyEtale_algebraMap.2
    (Algebra.formallyEtale_of_inertia_eq_bot locallyConstant free))
end
