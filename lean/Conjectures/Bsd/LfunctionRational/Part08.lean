import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part05
import Conjectures.Bsd.LfunctionRational.Part07
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Global -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section prolongation
variable {R : Type*} (L : Type*) [CommRing R] [IsDomain R]
  [Field L] [Algebra R L] [Module.IsTorsionFree R L] [IsAlgClosed L]

lemma prolong_ring (g : R ≃+* R) :
    ∃ e : L ≃+* L, ∀ x : R, e (algebraMap R L x) = algebraMap R L (g x) := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let S := Algebra.adjoin R (Set.range (Subtype.val : t → L))
  let b : MvPolynomial t R ≃ₐ[R] S := ht.1.aevalEquiv
  let h := b.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv t g).trans b.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv L L h, fun x => ?_⟩
  have hh : h (algebraMap R S x) = algebraMap R S (g x) := by
    change b (MvPolynomial.mapEquiv _ _ (b.symm _)) = _
    rw [b.symm.commutes, ← b.commutes, MvPolynomial.mapEquiv_apply]
    exact congrArg b (MvPolynomial.map_C _ _)
  rw [IsScalarTower.algebraMap_apply R S L, IsAlgClosure.equivOfEquiv_algebraMap, hh,
    ← IsScalarTower.algebraMap_apply]

lemma prolong_alg {K : Type*} [CommRing K] [Algebra K R] [Algebra K L] [IsScalarTower K R L]
    (g : R ≃ₐ[K] R) :
    ∃ e : L ≃ₐ[K] L, ∀ x : R, e (algebraMap R L x) = algebraMap R L (g x) := by
  obtain ⟨e, he⟩ := prolong_ring L g.toRingEquiv
  change ∀ x, _ = algebraMap R L (g x) at he
  refine ⟨{ e with commutes' := ?_ }, he⟩
  intro x
  change e _ = _
  rw [IsScalarTower.algebraMap_apply K R L, he, g.commutes]

end prolongation

lemma surjective_resC : Surjective resC := by
  intro g
  obtain ⟨e, he⟩ := prolong_alg ℂ g
  exact ⟨e, DFunLike.ext _ _ fun x => arch.injective ((arch_resC e x).trans (he x))⟩

section fixed
open Polynomial
variable {K L : Type*} [Field K] [Field L] [IsAlgClosed L] [Algebra K L]

lemma move_add {x : L} (hx : Transcendental K x) (c : K) :
    ∃ g : Gal(L/K), g x = x + algebraMap K L c := by
  let i : K[X] →ₐ[K] L := aeval x
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K K[X] L := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  have : Module.IsTorsionFree K[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact transcendental_iff_injective.mp hx
  obtain ⟨g, hg⟩ := prolong_alg L (algEquivAevalXAddC c)
  refine ⟨g, ?_⟩
  specialize hg X
  change g (aeval x X) = aeval x _ at hg
  simpa using hg

lemma algebraic_of_finite_orbit (K : Type*) [Field K] [Infinite K] [Algebra K L] {x : L}
    (h : (Set.range fun g : Gal(L/K) => g x).Finite) : IsAlgebraic K x := by
  by_contra hx
  exact (Set.infinite_range_of_injective
    (show Injective (fun c => x + algebraMap K L c) from fun _ _ he =>
      (algebraMap K L).injective (add_left_cancel he)))
    (h.subset (Set.range_subset_iff.mpr (fun c => move_add hx c)))

lemma of_gal_fixed (K : Type*) [Field K] [PerfectField K] [Algebra K L] {x : L}
    (h : ∀ g : Gal(L/K), g x = x) : ∃ k, algebraMap K L k = x := by
  have hx : IsAlgebraic K x := by
    by_contra hx
    obtain ⟨g, hg⟩ := move_add hx (1 : K)
    simp [h] at hg
  let y : algebraicClosure K L := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have hy (g : Gal(algebraicClosure K L/K)) : g y = y := by
    obtain ⟨σ,hσ⟩ := prolong_alg L g
    exact (algebraMap _ L).injective ((hσ y).symm.trans (h σ))
  have : IsGalois K (algebraicClosure K L) := ⟨⟩
  obtain ⟨k,hk⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed y).mpr hy)
  exact ⟨k, congrArg Subtype.val hk⟩

end fixed

variable (p : Nat.Primes)
open Polynomial

lemma dense_via : DenseRange (via p) := by
  refine Metric.denseRange_iff.mpr fun x ε hε => ?_
  let f := minpoly ℚ_[p] x
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hm : f.Monic := minpoly.monic hx
  let n := f.natDegree
  have hn : 0 < n := minpoly.natDegree_pos hx
  let r := max ‖x‖ 1
  have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right ..)
  let δ := (ε/r)^n / ((n : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hden : DenseRange (algebraMap ℚ ℚ_[p]) := Padic.denseRange_ratCast p
  obtain ⟨g,hg,hdeg,hc⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hden hm hd
  obtain ⟨y, hy, hxy⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hd
    (show aeval x f = 0 from minpoly.aeval _ _) hm (hg.map _)
    ((hg.natDegree_map _).trans hdeg.symm) hc (IsAlgClosed.splits _)
  have hy0 : aeval y g = 0 := by simpa using (mem_aroots.mp hy).2
  have hya : IsAlgebraic QB y := (show IsIntegral ℚ y from ⟨g,hg,hy0⟩).tower_top.isAlgebraic
  obtain ⟨z,rfl⟩ := descends QB hya
  refine ⟨z, ?_⟩
  rw [dist_eq_norm]
  apply hxy.trans_le

  change (((n : ℝ)+1) * δ)^((n : ℝ)⁻¹) * r ≤ ε
  have hδ : ((n : ℝ)+1) * δ = (ε/r)^n := mul_div_cancel₀ _ (by positivity)
  rw [hδ, Real.pow_rpow_inv_natCast (by positivity) hn.ne', div_mul_cancel₀ _ hr.ne']

lemma isometry_gloc {p : Nat.Primes} (g : GLoc p) : Isometry g :=
  AddMonoidHomClass.isometry_of_norm _ (norm_gloc g)

lemma injective_loc : Injective (loc p) := by
  intro g h he
  exact DFunLike.coe_injective ((dense_via p).equalizer
    (isometry_gloc g).continuous (isometry_gloc h).continuous
    (funext fun x => by simp only [comp_apply, ← via_loc, he]))
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Diagonal -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto
variable {N : ℕ} [NeZero N] {x : X} {K : Subfield ℂ}

abbrev hSeries (σ : Gal(ℂ/ℚ)) : Series →+* Series := mapH σ.toRingEquiv.toRingHom

lemma widen_auto (σ : Gal(ℂ/ℚ)) (s : ℂ⸨X⸩) :
    widen N (auto σ.toRingEquiv s) = hSeries σ (widen N s) :=
  widen_map ..

lemma auto_shape {σ : Gal(ℂ/ℚ)} {f g} (h : Conjugates N σ.toRingEquiv 0 f g) :
    hSeries σ (qxp (shape f)) = qxp (shape g) := by
  rw [shape_qxp h.left, shape_qxp h.right, ← widen_auto, h.infinity]

variable [Weighted]

lemma exists_diag_on (hx : x ∈ full N) (σ : Gal(ℂ/ℚ)) :
    ∃ y ∈ full N, qxp y = hSeries σ (qxp x) := by
  apply full_induction hx
  case weak =>
    intro f hf
    obtain ⟨g, h⟩ := hf.exists_conjugate σ.toRingEquiv
    exact ⟨_, shape_full h.right, (auto_shape h).symm⟩
  case add =>
    intro _ _ ha hb
    obtain ⟨a, ha, he⟩ := ha
    obtain ⟨b, hb, hf⟩ := hb
    exact ⟨_, add_mem ha hb, by rw [map_add, he, hf, ← map_add, map_add qxp]⟩
  case mul =>
    intro _ _ ha hb
    obtain ⟨a, ha, he⟩ := ha
    obtain ⟨b, hb, hf⟩ := hb
    exact ⟨_, mul_mem ha hb, by rw [map_mul, he, hf, ← map_mul, map_mul qxp]⟩
  case inv =>
    intro _ ha
    obtain ⟨a, ha, he⟩ := ha
    exact ⟨_, inv_mem ha, by rw [map_inv₀, he, ← map_inv₀, map_inv₀ qxp]⟩

lemma exists_diag (σ : Gal(ℂ/ℚ)) :
    ∃ f : X →+* X, ∀ x, qxp (f x) = hSeries σ (qxp x) := by
  have H (x) : ∃ y, qxp y = hSeries σ (qxp x) := by
    obtain ⟨m, hm, hx⟩ := full_cover x
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨y, _, hy⟩ := exists_diag_on hx σ
    exact ⟨y, hy⟩
  choose f hf using H
  exact ⟨{
    toFun := f
    map_zero' := qxp_inj (by rw [hf, map_zero, map_zero])
    map_one' := qxp_inj (by rw [hf, map_one, map_one])
    map_add' a b := qxp_inj (by rw [hf, map_add, map_add, map_add, hf, hf])
    map_mul' a b := qxp_inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
  }, hf⟩


def diagAct (σ : Gal(ℂ/ℚ)) : X →+* X := (exists_diag σ).choose

lemma diagAct_qxp (σ : Gal(ℂ/ℚ)) (x : X) :
    qxp (diagAct σ x) = hSeries σ (qxp x) :=
  (exists_diag σ).choose_spec x

lemma diagAct_coeff (σ : Gal(ℂ/ℚ)) (x : X) (i : ℚ) :
    (qxp (diagAct σ x)).coeff i = σ ((qxp x).coeff i) := by rw [diagAct_qxp]; rfl

lemma diagAct_const (σ : Gal(ℂ/ℚ)) (c) :
    diagAct σ (constX c) = constX (σ c) := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff, qxp_constX, qxp_constX, HahnSeries.C_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single, HahnSeries.coeff_single]
  split
  · rfl
  · exact map_zero _

lemma diagAct_mul (σ τ : Gal(ℂ/ℚ)) (x : X) :
    diagAct (σ*τ) x = diagAct σ (diagAct τ x) := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff, diagAct_coeff, diagAct_coeff]
  rfl

lemma diagAct_one (x : X) : diagAct 1 x = x := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff]; rfl

lemma diagAct_full (hx : x ∈ full N) (σ : Gal(ℂ/ℚ)) : diagAct σ x ∈ full N := by
  obtain ⟨y, hy, he⟩ := exists_diag_on hx σ
  rwa [qxp_inj ((diagAct_qxp ..).trans he.symm)]

lemma Reads.diagonal {s} (h : Reads N x s) (σ : Gal(ℂ/ℚ)) :
    Reads N (diagAct σ x) (auto σ.toRingEquiv s) := by
  unfold Reads
  rw [diagAct_qxp, widen_auto, h]

lemma diagAct_shape {σ : Gal(ℂ/ℚ)} {f g} (h : Conjugates N σ.toRingEquiv 0 f g) :
    diagAct σ (shape f) = shape g :=
  qxp_inj ((diagAct_qxp ..).trans (auto_shape h))

lemma Light.diagonal (hx : Light x) (σ : Gal(ℂ/ℚ)) : Light (diagAct σ x) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨n, _, hn⟩ := hf.level
  obtain ⟨g, h⟩ := hn.exists_conjugate σ.toRingEquiv
  rw [diagAct_shape h]
  exact (FieldChart.works h.right).light

lemma diagAct_fixed {σ : Gal(ℂ/ℚ)} (hx : x ∈ based K)
    (h : ∀ c ∈ K, σ c = c) : diagAct σ x = x := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff]
  exact h _ (mem_based.mp hx i)

omit [Weighted] in
lemma mem_of_fixed {z : ℂ}
    (h : ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → σ z = z) : z ∈ K := by
  have h' (σ : Gal(ℂ/K)) : σ z = z :=
    h (σ.restrictScalars ℚ) fun _ hc => σ.commutes ⟨_, hc⟩
  obtain ⟨k,rfl⟩ := North.of_gal_fixed K h'
  exact k.property

lemma based_of_fixed (h : ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → diagAct σ x = x) :
    x ∈ based K := by
  rw [mem_based]
  intro i
  apply mem_of_fixed
  intro σ hσ
  rw [← diagAct_coeff, h σ hσ]

lemma diagAct_based {σ : Gal(ℂ/ℚ)} {L : Subfield ℂ} (hx : x ∈ based K)
    (h : ∀ c ∈ K, σ c ∈ L) : diagAct σ x ∈ based L := by
  rw [mem_based]
  intro i
  rw [diagAct_coeff]
  exact h _ (mem_based.mp hx i)

lemma far_diag (σ : Gal(ℂ/ℚ)) (x) : far (diagAct σ x) = far x := by
  obtain ⟨m, hm, hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨s, hs⟩ := reads hx
  rw [far_def, far_def, hs.diagonal σ, hs, widen_orderTop, widen_orderTop, auto_orderTop]

omit [Weighted] in
lemma sgAct_shape (γ : SG) {f} (hf : Works f) :
    sgAct γ (shape f) = shape (SlashAction.map (0:ℤ) γ⁻¹ f) := by
  rw [sgAct, ratAct_shape _ hf]
  refine congrArg shape (funext fun τ => ?_)
  rw [slash_weight_zero, ← map_inv, sgQ_smul]


lemma diagAct_sg (hx : x ∈ full N) {σ : Gal(ℂ/ℚ)} {γ δ}
    (h : Matches N σ.toRingEquiv γ⁻¹ δ⁻¹) :
    diagAct σ (sgAct γ x) = sgAct δ (diagAct σ x) := by
  apply full_induction hx
  · intro f hf
    obtain ⟨g, he⟩ := hf.exists_conjugate σ.toRingEquiv
    rw [diagAct_shape he, sgAct_shape _ (works he.right), sgAct_shape _ (works hf)]
    apply qxp_inj
    rw [diagAct_qxp, shape_qxp (hf.slash _), shape_qxp (he.right.slash _),
      ← widen_auto, he.slash h]
  · intro _ _ ha hb
    rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
  · intro _ _ ha hb
    rw [map_mul, map_mul, ha, hb, ← map_mul, ← map_mul]
  · intro _ ha
    rw [map_inv₀, map_inv₀, ha, ← map_inv₀, ← map_inv₀]

lemma diagAct_line {u a} (h : Line u⁻¹ a 0) (σ : Gal(ℂ/ℚ)) (x) :
    diagAct σ (ratAct u x) = ratAct u (diagAct σ x) := by
  apply qxp_inj
  ext i
  rw [← mul_div_cancel₀ i h.pos.ne', diagAct_coeff, h.coeff_b0, h.coeff_b0, diagAct_coeff]

omit [Weighted] in
lemma cyc_fixed (hK : HasRoots K N) {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ K, σ c = c) :
    cyc N σ.toRingEquiv = 1 := by
  symm
  apply cyc_unique
  intro z hz
  rw [Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz, pow_one]
  exact h _ (hK _ hz)

lemma sgAct_fiber (hK : HasRoots K N) (hx : x ∈ fiber N K)
    (γ : SG) : sgAct γ x ∈ fiber N K := by
  refine ⟨sgAct_full hx.1 γ, based_of_fixed ?_⟩
  intro σ hσ
  have hm : Matches N σ.toRingEquiv γ⁻¹ γ⁻¹ := by
    rw [Matches, cyc_fixed hK hσ, twist_eq]
    have he : diag (1 : (ZMod N)ˣ) = 1 := by
      rw [diag, ← Matrix.diagonal_one]
      congr 1
      funext i; fin_cases i <;> rfl
    rw [he, one_mul, mul_one]
  rw [diagAct_sg hx.1 hm, diagAct_fixed hx.2 hσ]

lemma conjugates_fiber (hK : HasRoots K N) (hx : x ∈ fiber N K) (i) :
    (conjugates x).coeff i ∈ fiber 1 K :=
  ⟨conjugates_full _ _, conjugates_mem (based K).toSubring
    (fun γ => (sgAct_fiber hK hx γ).2) _⟩

open Polynomial hiding X



def Here (K : Subfield ℂ) (p : Polynomial ℂ) : Prop := ∀ i, p.coeff i ∈ K

variable {t : X} {p : Polynomial ℂ}

omit [Weighted] in
lemma Here.lift (hp : Here K p) :
    ∃ P : Polynomial K, P.map K.subtype = p :=
  (mem_lifts _).mp ((lifts_iff_coeff_lifts p).mpr (fun i => ⟨⟨_, hp i⟩, rfl⟩))

omit [Weighted] in
lemma Here.eval_mem (hp : Here K p) (R : Subring X)
    (hK : ∀ c ∈ K, constX c ∈ R) (ht : t ∈ R) : aeval t p ∈ R := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK _ (hp i)) (pow_mem ht _)

omit [Weighted] in
lemma Here.based (hp : Here K p) (ht : t ∈ based K) :
    aeval t p ∈ based K :=
  hp.eval_mem _ (fun _ h => constX_mem_based.mpr h) ht

omit [Weighted] [NeZero N] in
lemma eval_full (ht : t ∈ full N) (p : Polynomial ℂ) :
    aeval t p ∈ full N :=
  Here.eval_mem (K := ⊤) (fun _ => trivial) (full N).toSubring
    (fun _ _ => constX_mem_full ..) ht

omit [Weighted] [NeZero N] in
lemma Here.fiber (hp : Here K p) (ht : t ∈ fiber N K) :
    aeval t p ∈ fiber N K :=
  ⟨eval_full ht.1 p, hp.based ht.2⟩

omit [Weighted] in
lemma Light.eval (ht : Light t) (p : Polynomial ℂ) : Light (aeval t p) :=
  Here.eval_mem (K := ⊤) (fun _ => trivial) lightAlg.toSubring
    (fun _ _ => Light.const _) ht

lemma diagAct_eval (σ : Gal(ℂ/ℚ)) (t) (p : Polynomial ℂ) :
    diagAct σ (aeval t p) =
      aeval (diagAct σ t) (p.map σ.toRingEquiv.toRingHom) := by
  have e : (diagAct σ).comp (algebraMap ℂ X) =
      (algebraMap ℂ X).comp σ.toRingEquiv.toRingHom :=
    RingHom.ext (diagAct_const σ)
  rw [aeval_def, hom_eval₂, aeval_def, eval₂_map, e]

lemma here_of_eval (ht : t ∈ based K) (ht' : Transcendental ℂ t)
    (h : aeval t p ∈ based K) : Here K p := by
  intro i
  apply mem_of_fixed
  intro σ hσ
  have e := diagAct_fixed h hσ
  rw [diagAct_eval, diagAct_fixed ht hσ] at e
  have e' := transcendental_iff_injective.mp ht' e
  exact (coeff_map σ.toRingEquiv.toRingHom i).symm.trans (congrArg (fun q => q.coeff i) e')



lemma descend_denom (ht : t ∈ based K) (hx : x ∈ based K)
    (R : Subalgebra ℂ X)
    (hr : ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → ∀ y ∈ R, diagAct σ y ∈ R)
    (h : ∃ p : Polynomial ℂ, p ≠ 0 ∧ x * aeval t p ∈ R) :
    ∃ p, Here K p ∧ p ≠ 0 ∧ x * aeval t p ∈ R := by
  obtain ⟨q, ⟨hq, hqr⟩, hmin⟩ :=
    (wellFounded_lt.onFun (f := degree)).has_min {p | p ≠ 0 ∧ x * aeval t p ∈ R} h
  let p := q * C q.leadingCoeff⁻¹
  have hp : p.Monic := monic_mul_leadingCoeff_inv hq
  have hd : p.degree = q.degree :=
    degree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))
  have hpr : x * aeval t p ∈ R := by
    unfold p; rw [map_mul, ← mul_assoc, aeval_C]
    exact mul_mem hqr (R.algebraMap_mem _)
  refine ⟨p, fun i => mem_of_fixed ?_, hp.ne_zero, hpr⟩
  intro σ hσ
  let p' := p.map σ.toRingEquiv.toRingHom
  have he : p = p' := by
    by_contra hne
    have hr' := hr σ hσ _ hpr
    rw [map_mul, diagAct_eval, diagAct_fixed ht hσ, diagAct_fixed hx hσ] at hr'
    have hs : x * aeval t (p-p') ∈ R := by
      rw [map_sub, mul_sub]
      exact sub_mem hpr hr'
    exact hmin _ ⟨sub_ne_zero.mpr hne, hs⟩ ((Polynomial.degree_sub_lt_left
      (hp.degree_map _).symm hp.ne_zero (hp.trans (hp.map _).symm)).trans_eq hd)
  exact (coeff_map σ.toRingEquiv.toRingHom i).symm.trans
    (congrArg (fun q => q.coeff i) he.symm)

omit [Weighted] in
lemma eval_ne (ht : Transcendental ℂ t) (hp : p ≠ 0) : aeval t p ≠ 0 :=
  fun e => ht ⟨p, hp, e⟩

lemma descend_rat (ht : t ∈ based K) (ht' : Transcendental ℂ t)
    (hx : x ∈ based K)
    (h : ∃ p : Polynomial ℂ, p ≠ 0 ∧ x * aeval t p ∈ (aeval (R := ℂ) t).range) :
    ∃ p q, Here K p ∧ Here K q ∧ q ≠ 0 ∧ x = aeval t p / aeval t q := by
  obtain ⟨q, hq, hn, p, he⟩ := descend_denom ht hx (aeval (R := ℂ) t).range (by
    rintro σ hσ _ ⟨p, rfl⟩
    change diagAct σ (aeval t p) ∈ _
    rw [diagAct_eval, diagAct_fixed ht hσ]
    exact ⟨_, rfl⟩) h
  change aeval t p = _ at he
  refine ⟨p, q, here_of_eval ht ht' ?_, hq, hn, ?_⟩
  · rw [he]
    exact mul_mem hx (hq.based ht)
  exact (eq_div_iff (eval_ne ht' hn)).mpr he.symm

lemma denom_here (hx : x ∈ based K) :
    ∃ p, Here K p ∧ p ≠ 0 ∧ Light (x * aeval jX p) := by
  refine descend_denom (jX_mem K).2 hx lightAlg (fun σ _ _ hy => Light.diagonal hy σ) ?_
  obtain ⟨p, hp, h⟩ := denom_poly x
  exact ⟨p, fun e => hp (by rw [e, map_zero]), h⟩

omit [NeZero N] in
lemma fiber_light (hx : x ∈ fiber N K) :
    ∃ a ∈ fiber N K, ∃ b ∈ fiber N K, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  obtain ⟨p, hp, hn, hl⟩ := denom_here hx.2
  have hm := fiber_mono (one_dvd N) le_rfl (hp.fiber (jX_mem K))
  have hd := eval_ne jX_transc hn
  exact ⟨_, mul_mem hx hm, _, hm, hl, jX_light.eval _, hd, mul_div_cancel_right₀ _ hd⟩

lemma based_light (hx : x ∈ based K) :
    ∃ a ∈ based K, ∃ b ∈ based K, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  have : fiber 0 K = based K := by rw [fiber, full_zero, top_inf_eq]
  simpa only [this] using fiber_light (show x ∈ fiber 0 K by rwa [this])

lemma fiber_one_rat (hx : x ∈ fiber 1 K) :
    ∃ p q, Here K p ∧ Here K q ∧ q ≠ 0 ∧ x = aeval jX p / aeval jX q := by
  apply descend_rat (jX_mem K).2 jX_transc hx.2
  obtain ⟨p, hp, h⟩ := denom_poly x
  exact ⟨p, fun e => hp (by rw [e, map_zero]),
    h.polynomial_level_one (mul_mem hx.1 (eval_full jX_full _))⟩



lemma Light.coeff_fg (hx : Light x) :
    (Submodule.span ℤ (Set.range (qxp x).coeff)).FG := by
  obtain ⟨m, hm, hx'⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨L, hl, hc⟩ := (hx.weak hx').small
  refine hl.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  rw [hx.read hx']
  by_cases hi : i ∈ Set.range (expn m)
  · obtain ⟨j, rfl⟩ := hi
    rw [widen_coeff]
    exact hc j
  rw [widen_out _ hi]
  exact L.zero_mem

lemma Light.coeff_fin (hx : Light x) :
    ∃ s : Finset ℂ, ↑s ⊆ Set.range (qxp x).coeff ∧
      ∀ i, (qxp x).coeff i ∈ Submodule.span ℤ (s : Set ℂ) := by
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hx.coeff_fg
  refine ⟨s, hs, fun i => ?_⟩
  rw [← he]
  exact Submodule.subset_span ⟨i,rfl⟩

lemma Light.based_fin (hx : Light x) (hk : x ∈ based K) :
    ∃ s : Set ℂ, s.Finite ∧ s ⊆ K ∧ x ∈ based (Subfield.closure s) := by
  obtain ⟨s, hs, he⟩ := hx.coeff_fin
  have h : Submodule.span ℤ (s : Set ℂ) ≤
      AddSubgroup.toIntSubmodule (Subfield.closure (s : Set ℂ)).toAddSubgroup :=
    Submodule.span_le.mpr Subfield.subset_closure
  exact ⟨s, s.finite_toSet, hs.trans (Set.range_subset_iff.mpr (mem_based.mp hk)),
    mem_based.mpr fun i => h (he i)⟩

lemma based_fin (hk : x ∈ based K) :
    ∃ s : Set ℂ, s.Finite ∧ s ⊆ K ∧ x ∈ based (Subfield.closure s) := by
  obtain ⟨a, ha, b, hb, ha', hb', _, rfl⟩ := based_light hk
  obtain ⟨s, sf, sk, hs⟩ := ha'.based_fin ha
  obtain ⟨u, uf, uk, hu⟩ := hb'.based_fin hb
  exact ⟨s ∪ u, sf.union uf, Set.union_subset sk uk,
    div_mem (based_mono (Subfield.closure_mono Set.subset_union_left) hs)
      (based_mono (Subfield.closure_mono Set.subset_union_right) hu)⟩

lemma based_fg (x : X) : ∃ s : Set ℂ, s.Finite ∧ x ∈ based (Subfield.closure s) := by
  obtain ⟨s, hs, _, he⟩ := based_fin (show x ∈ based ⊤ by rw [based_top]; trivial)
  exact ⟨s, hs, he⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Normalize -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma norm_prime_ne {p q : Primes} (h : p ≠ q) :
    ‖(p.val : ℚ_[q])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.coprime_primes q.property p.property]
  exact fun e => h (Subtype.ext e.symm)

lemma exists_rat_norm (x : ∀ q : Primes, ℚ_[q]) (hne : ∀ q, x q ≠ 0)
    (hf : ∀ᶠ q : Primes in cofinite, ‖x q‖ = 1) :
    ∃ r : ℚ, 0 < r ∧ ∀ q : Primes, ‖(r : ℚ_[q])‖ = ‖x q‖ := by
  have hs : {q | ‖x q‖ ≠ 1}.Finite := hf
  refine ⟨∏ p ∈ hs.toFinset, (p.val : ℚ) ^ (x p).valuation,
    Finset.prod_pos (fun p _ => zpow_pos (by exact_mod_cast p.property.pos) _), ?_⟩
  intro q
  simp only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, norm_prod, norm_zpow]
  have hq : ‖(q.val : ℚ_[q])‖ ^ (x q).valuation = ‖x q‖ := by
    rw [Padic.norm_p, Padic.norm_eq_zpow_neg_valuation (hne q), inv_zpow, zpow_neg]
  refine (Finset.prod_eq_single q ?_ ?_).trans hq
  · intro p _ h
    rw [norm_prime_ne h, one_zpow]
  · intro h
    rw [hq]
    simpa using h

lemma mem_range_kinUnit (q : Primes) (x : ℚ_[q]ˣ) :
    x ∈ (kinUnit q).range ↔ ‖(x : ℚ_[q])‖ = 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact norm_kinUnit q v
  · intro h
    let y : ℤ_[q] := ⟨x,h.le⟩
    have u : IsUnit y := PadicInt.isUnit_iff.mpr h
    exact ⟨u.unit,Units.ext rfl⟩


def fieldUnit (q : Primes) : ℚˣ →* ℚ_[q]ˣ :=
  Units.map (Rat.castHom ℚ_[q])

@[simp] lemma val_fieldUnit (q : Primes) (r : ℚˣ) :
    (fieldUnit q r : ℚ_[q]) = (r : ℚ) := rfl

lemma exists_rat_factor (x : ∀ q : Primes, ℚ_[q]ˣ)
    (hf : ∀ᶠ q : Primes in cofinite, ‖(x q : ℚ_[q])‖ = 1) :
    ∃ r : ℚˣ, 0 < (r : ℚ) ∧ ∃ u : UnitHat, ∀ q,
      fieldUnit q r * kinUnit q (u q) = x q := by
  obtain ⟨r,hr,e⟩ := exists_rat_norm _ (fun q => (x q).ne_zero) hf
  let r' := Units.mk0 r hr.ne'
  refine ⟨r',hr,?_⟩
  have (q : Primes) : ∃ v, kinUnit q v = (fieldUnit q r')⁻¹ * x q := by
    apply (mem_range_kinUnit ..).mpr
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, val_fieldUnit, r', Units.val_mk0,
      norm_mul, norm_inv, e]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (x q).ne_zero)
  choose u hu using this
  exact ⟨u, fun q => by rw [hu, mul_inv_cancel_left]⟩

lemma rat_factor_unique {r s : ℚˣ} (hr : 0 < (r : ℚ)) (hs : 0 < (s : ℚ))
    {u v : UnitHat} (e : ∀ q, fieldUnit q r * kinUnit q (u q) =
      fieldUnit q s * kinUnit q (v q)) :
    r = s ∧ u = v := by
  have h (q : Primes) := congrArg (fun x : ℚ_[q]ˣ => ‖(x : ℚ_[q])‖) (e q)
  simp only [Units.val_mul, norm_mul, norm_kinUnit, val_fieldUnit, mul_one] at h
  have : r = s := by
    apply Units.ext
    rw [← div_eq_one_iff_eq s.ne_zero]
    apply pos_rat_unit _ (div_pos hr hs)
    intro q
    rw [Rat.cast_div, norm_div, h]
    exact div_self (norm_ne_zero_iff.mpr (by exact_mod_cast s.ne_zero))
  subst s
  exact ⟨rfl, funext fun q => kinUnit_injective q (mul_left_cancel (e q))⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Dpos -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Dpos

lemma exists_factor (g : GA) :
    ∃ z : ℚˣ × UnitHat, 0 < (z.1 : ℚ) ∧ ∀ q,
      fieldUnit q z.1 * kinUnit q (z.2 q) = (evG q g).det := by
  have h : ∀ᶠ q : Primes in cofinite, ‖((evG q g).det : ℚ_[q])‖ = 1 := by
    filter_upwards [g.eventually_integral] with q h
    exact ((mem_kin_range ..).mp h).2.2.2.2
  obtain ⟨r,hr,u,e⟩ := exists_rat_factor _ h
  exact ⟨(r,u),hr,e⟩

def factor (g : GA) := (exists_factor g).choose

lemma factor_pos (g : GA) : 0 < ((factor g).1 : ℚ) :=
  (exists_factor g).choose_spec.1

lemma factor_spec (g : GA) (q : Primes) :
    fieldUnit q (factor g).1 * kinUnit q ((factor g).2 q) = (evG q g).det :=
  (exists_factor g).choose_spec.2 q

lemma factor_eq (g : GA) (z : ℚˣ × UnitHat) (hz : 0 < (z.1 : ℚ))
    (h : ∀ q, fieldUnit q z.1 * kinUnit q (z.2 q) = (evG q g).det) :
    factor g = z := by
  obtain ⟨e,e'⟩ := rat_factor_unique (factor_pos g) hz
    (fun q => (factor_spec g q).trans (h q).symm)
  exact Prod.ext e e'

def factorHom : GA →* ℚˣ × UnitHat where
  toFun := factor
  map_one' := factor_eq _ _ (by simp) (by simp)
  map_mul' g h := by
    apply factor_eq _ _ (mul_pos (factor_pos g) (factor_pos h))
    intro q
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]
    rw [mul_mul_mul_comm, factor_spec, factor_spec]

end Dpos


def drat : GA →* ℚˣ := (MonoidHom.fst ..).comp Dpos.factorHom


def dpos : GA →* UnitHat := (MonoidHom.snd ..).comp Dpos.factorHom

lemma drat_pos (g : GA) : 0 < (drat g : ℚ) := Dpos.factor_pos g

lemma drat_mul_dpos (g : GA) (q : Primes) :
    fieldUnit q (drat g) * kinUnit q (dpos g q) = (evG q g).det :=
  Dpos.factor_spec g q

lemma drat_dpos_eq (g : GA) (r : ℚˣ) (hr : 0 < (r : ℚ)) (u : UnitHat)
    (h : ∀ q, fieldUnit q r * kinUnit q (u q) = (evG q g).det) :
    drat g = r ∧ dpos g = u :=
  Prod.ext_iff.mp (Dpos.factor_eq g (r,u) hr h)

lemma drat_dpos_congr {g h : GA} (e : ∀ q, (evG q g).det = (evG q h).det) :
    drat g = drat h ∧ dpos g = dpos h :=
  drat_dpos_eq g _ (drat_pos h) _ (fun q => by rw [drat_mul_dpos, e])

lemma drat_dpos_irat (x : QG) :
    drat (irat x) = x.m.det ∧ dpos (irat x) = 1 :=
  drat_dpos_eq _ _ x.pos 1 (by simp [fieldUnit])

@[simp] lemma drat_irat (x : QG) : drat (irat x) = x.m.det := (drat_dpos_irat x).1
@[simp] lemma dpos_irat (x : QG) : dpos (irat x) = 1 := (drat_dpos_irat x).2

lemma drat_dpos_ig (k : KA) :
    drat (ig k) = 1 ∧ dpos (ig k) = KA.det k :=
  drat_dpos_eq _ 1 (by simp) _ (by simp)

@[simp] lemma drat_ig (k : KA) : drat (ig k) = 1 := (drat_dpos_ig k).1
@[simp] lemma dpos_ig (k : KA) : dpos (ig k) = KA.det k := (drat_dpos_ig k).2

lemma dpos_surjective : Function.Surjective dpos :=
  fun u => ⟨ig (KA.diagA u), by simp⟩

lemma continuous_dpos : Continuous dpos := by
  apply continuous_of_continuousAt_one
  rw [← map_one ig, ContinuousAt, ← isOpenEmbedding_ig.map_nhds_eq, tendsto_map'_iff]
  simpa [Function.comp_def, ContinuousAt] using KA.continuous_det.continuousAt (x := 1)

@[simp] lemma drat_hereK (q : Primes) (k : Kq q) :
    drat (hereK q k) = 1 := by rw [← ig_single, drat_ig]

@[simp] lemma KA.det_single (q : Primes) (k : Kq q) :
    KA.det (KA.single q k) = Pi.mulSingle q k.det := by
  funext l
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h]

@[simp] lemma dpos_hereK (q : Primes) (k : Kq q) :
    dpos (hereK q k) = Pi.mulSingle q k.det := by rw [← ig_single, dpos_ig, KA.det_single]

lemma irat_scalar_center (z : ℚˣ) : irat (QG.scalar z) ∈ Subgroup.center GA := by
  rw [GA.mem_center]
  intro q
  rw [evG_irat, qrat_scalar]
  exact GL2.scalar_mem_center _

lemma GA.factor_center {g : GA} (h : g ∈ Subgroup.center GA) :
    ∃ z : ℚˣ, 0 < (z : ℚ) ∧ ∃ u,
      irat (QG.scalar z) * ig (KA.scalar u) = g := by
  rw [GA.mem_center] at h
  simp_rw [GL2.mem_center] at h
  choose x hx using h
  have : ∀ᶠ q : Primes in cofinite, ‖(x q : ℚ_[q])‖ = 1 := by
    filter_upwards [g.eventually_integral] with q h
    rw [← hx] at h
    have e := ((mem_kin_range ..).mp h).2.2.2.2
    rw [GL2.det_scalar, Units.val_pow_eq_pow_val, norm_pow] at e
    nlinarith [norm_nonneg (x q : ℚ_[q])]
  obtain ⟨z,hz,u,e⟩ := exists_rat_factor x this
  refine ⟨z,hz,u,GA.ext (fun q => ?_)⟩
  rw [map_mul]
  simpa [fieldUnit] using (congrArg GL2.scalar (e q)).trans (hx q)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.PrimeHat -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology



def primeHat (q : Primes) : UnitHat :=
  fun l => if h : l = q then 1 else (padic_isUnit_prime h).unit

@[simp] lemma primeHat_self (q : Primes) : primeHat q q = 1 := by simp [primeHat]

@[simp] lemma primeHat_ne {q l : Primes} (h : l ≠ q) :
    (primeHat q l : ℤ_[l]) = q.val := by simp [primeHat,h]

lemma primeHat_res {q : Primes} {N : ℕ} [NeZero N] (h : ¬ q.val ∣ N) :
    (UnitHat.res N (primeHat q) : ZMod N) = q.val := by
  rw [UnitHat.val_res]
  apply ZHat.cut_ext
  intro l
  rw [ZHat.cut_res, UnitHat.val_apply, map_natCast]
  rcases eq_or_ne l q with rfl|e
  · have : Subsingleton (ZMod (l.val ^ N.factorization l.val)) := by
      rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero]
      infer_instance
    exact Subsingleton.elim ..
  rw [primeHat_ne e, map_natCast]


def primeRat (q : Primes) : ℚˣ :=
  Units.mk0 q.val (by exact_mod_cast q.property.ne_zero)

@[simp] lemma val_primeRat (q : Primes) : (primeRat q : ℚ) = q.val := rfl

lemma primeRat_pos (q : Primes) : 0 < (primeRat q : ℚ) := by
  rw [val_primeRat]
  exact_mod_cast q.property.pos

@[simp] lemma fieldUnit_primeRat (q : Primes) :
    fieldUnit q (primeRat q) = uniformizer q := by ext; simp

lemma kinUnit_primeHat {q l : Primes} (h : l ≠ q) :
    kinUnit l (primeHat q l) = fieldUnit l (primeRat q) := by ext; simp [h]

variable (q : Primes)


def QG.primeA : QG := QG.diagA q.val (primeRat_pos q)


def QG.primeD : QG := QG.diagD q.val (primeRat_pos q)

@[simp] lemma QG.primeA_m : (primeA q).m = GL2.diagA (primeRat q) := rfl

lemma qrat_primeA (l : Primes) :
    qrat l (QG.primeA q) = GL2.diagA (fieldUnit l (primeRat q)) :=
  qrat_diagA ..

@[simp] lemma QG.primeD_m : (primeD q).m = GL2.diagD (primeRat q) := rfl

lemma qrat_primeD (l : Primes) :
    qrat l (QG.primeD q) = GL2.diagD (fieldUnit l (primeRat q)) :=
  qrat_diagD ..

lemma qrat_primeScalar (l : Primes) :
    qrat l (QG.scalar (primeRat q)) = GL2.scalar (fieldUnit l (primeRat q)) :=
  qrat_scalar ..

lemma irat_primeA :
    irat (QG.primeA q) =
      hereG q (GL2.diagA (uniformizer q)) * ig (KA.diagA (primeHat q)) := by
  apply GA.ext
  intro l
  rw [evG_irat, qrat_primeA]
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h, kinUnit_primeHat h]

lemma hereG_diagA_uniformizer :
    hereG q (GL2.diagA (uniformizer q)) =
      irat (QG.primeA q) * (ig (KA.diagA (primeHat q)))⁻¹ := by
  rw [irat_primeA, mul_inv_cancel_right]

@[simp] lemma dpos_diagA_uniformizer :
    dpos (hereG q (GL2.diagA (uniformizer q))) = (primeHat q)⁻¹ := by
  simp [hereG_diagA_uniformizer]

@[simp] lemma drat_diagA_uniformizer :
    drat (hereG q (GL2.diagA (uniformizer q))) = primeRat q := by
  simp [hereG_diagA_uniformizer]

lemma irat_primeD :
    irat (QG.primeD q) =
      hereG q (GL2.diagD (uniformizer q)) * ig (KA.diagD (primeHat q)) := by
  apply GA.ext
  intro l
  rw [evG_irat, qrat_primeD]
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h, kinUnit_primeHat h]

lemma hereG_diagD_uniformizer :
    hereG q (GL2.diagD (uniformizer q)) =
      irat (QG.primeD q) * (ig (KA.diagD (primeHat q)))⁻¹ := by
  rw [irat_primeD, mul_inv_cancel_right]

@[simp] lemma dpos_diagD_uniformizer :
    dpos (hereG q (GL2.diagD (uniformizer q))) = (primeHat q)⁻¹ := by
  simp [hereG_diagD_uniformizer]

@[simp] lemma drat_diagD_uniformizer :
    drat (hereG q (GL2.diagD (uniformizer q))) = primeRat q := by
  simp [hereG_diagD_uniformizer]

lemma irat_primeScalar :
    irat (QG.scalar (primeRat q)) =
      hereG q (GL2.scalar (uniformizer q)) * ig (KA.scalar (primeHat q)) := by
  apply GA.ext
  intro l
  rw [evG_irat, qrat_primeScalar]
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h, kinUnit_primeHat h]

lemma hereG_scalar_uniformizer :
    hereG q (GL2.scalar (uniformizer q)) =
      irat (QG.scalar (primeRat q)) * (ig (KA.scalar (primeHat q)))⁻¹ := by
  rw [irat_primeScalar, mul_inv_cancel_right]

@[simp] lemma dpos_scalar_uniformizer :
    dpos (hereG q (GL2.scalar (uniformizer q))) = (primeHat q ^ 2)⁻¹ := by
  simp [hereG_scalar_uniformizer]

@[simp] lemma drat_scalar_uniformizer :
    drat (hereG q (GL2.scalar (uniformizer q))) = primeRat q ^ 2 := by
  simp [hereG_scalar_uniformizer]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Congruence -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


private lemma exists_res_mem_aux {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {x : X} {U : Set X} (h : U ∈ 𝓝 x)
    (P : (N : ℕ) → [NeZero N] → X → Prop)
    (c : ∀ (N : ℕ) [NeZero N], IsClosed {y | P N y})
    (anti : ∀ {N M : ℕ} [NeZero N] [NeZero M], M ∣ N → ∀ y, P N y → P M y)
    (ext : ∀ y, (∀ (N : ℕ) [NeZero N], P N y) → y = x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, P N y → y ∈ U := by
  have (n : ℕ+) : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  obtain ⟨n,hn⟩ := Level.directed_contains (U := U)
    (fun n : ℕ+ => {y | P n y}) (fun _ => c _) (fun n m =>
      ⟨n*m, fun {y} => anti (N := (n*m : ℕ+)) (dvd_mul_right n.val m.val) y,
        fun {y} => anti (N := (n*m : ℕ+)) (dvd_mul_left m.val n.val) y⟩)
    (fun y hy => by
      have e := ext y (fun N i => hy ⟨N,Nat.pos_of_ne_zero i.out⟩)
      rwa [e])
  exact ⟨n,inferInstance,fun _ hy => hn hy⟩

namespace ZHat

lemma exists_res_mem {x : ZHat} {U : Set ZHat} (h : U ∈ 𝓝 x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, res N y = res N x → y ∈ U := by
  apply exists_res_mem_aux h
  · exact fun N _ => isClosed_eq (continuous_res N) continuous_const
  · intro N M _ _ d y e
    rw [← cast_res d, ← cast_res d, e]
  · exact fun _ => ext_res

end ZHat

namespace UnitHat

lemma exists_res_mem {x : UnitHat} {U : Set UnitHat} (h : U ∈ 𝓝 x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, res N y = res N x → y ∈ U := by
  apply exists_res_mem_aux h
  · exact fun N _ => isClosed_eq (continuous_res N) continuous_const
  · intro N M _ _ d y e
    rw [← cast_res d, ← cast_res d, e]
  · exact fun _ => ext_res

end UnitHat

namespace KA

lemma exists_res_mem {x : KA} {U : Set KA} (h : U ∈ 𝓝 x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, res N y = res N x → y ∈ U := by
  apply exists_res_mem_aux h
  · exact fun N _ => isClosed_eq (continuous_res N) continuous_const
  · intro N M _ _ d y e
    rw [← cast_res d, ← cast_res d, e]
  · exact fun _ => ext_res

end KA

lemma exists_large_nat_mem {x : ZHat} {U : Set ZHat} (h : U ∈ 𝓝 x) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ (n : ZHat) ∈ U := by
  obtain ⟨N,i,H⟩ := ZHat.exists_res_mem h
  refine ⟨(ZHat.res N x).val + B*N,
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero i.out)) (Nat.le_add_left ..),
    H _ ?_⟩
  simp

lemma ZHat.dense_nat : DenseRange (fun n : ℕ => (n : ZHat)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U h
  obtain ⟨n,_,hn⟩ := exists_large_nat_mem h 0
  exact ⟨_,hn,n,rfl⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Elementary -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



namespace GL2

variable {R : Type*} [CommRing R]
variable (u : Rˣ) (x : R)

lemma turn_mul_upper : turn * upper x = lower (-x) * turn := by apply GL2.ext <;> simp

lemma turn_mul_lower : turn * lower x = upper (-x) * turn := by apply GL2.ext <;> simp

lemma turn_mul_diagA : turn * diagA u = diagD u * turn := by apply GL2.ext <;> simp

lemma turn_mul_diagD : turn * diagD u = diagA u * turn := by apply GL2.ext <;> simp

lemma diagA_mul_upper :
    diagA u * upper x = upper (u * x) * diagA u := by apply GL2.ext <;> simp

lemma diagD_mul_lower :
    diagD u * lower x = lower (u * x) * diagD u := by apply GL2.ext <;> simp

lemma upper_mul_diagD :
    upper x * diagD u = diagD u * upper (u * x) := by apply GL2.ext <;> simp [mul_comm]

lemma lower_mul_diagA :
    lower x * diagA u = diagA u * lower (u * x) := by apply GL2.ext <;> simp [mul_comm]

lemma diagA_mul_lower :
    diagA u * lower x = lower (↑(u⁻¹) * x) * diagA u := by simp [lower_mul_diagA]

lemma diagD_mul_upper :
    diagD u * upper x = upper (↑(u⁻¹) * x) * diagD u := by simp [upper_mul_diagD]

lemma commute_diagA_diagD (v : Rˣ) :
    Commute (diagA u) (diagD v) := by
  unfold Commute SemiconjBy
  apply GL2.ext <;> simp

lemma ext_of_acd {g h : GL2 R} (hc : IsUnit g.c) (a : g.a = h.a)
    (c : g.c = h.c) (d : g.d = h.d) (e : det g = det h) :
    g = h := by
  refine GL2.ext a ?_ c d
  apply hc.mul_right_cancel
  have := congrArg Units.val e
  simpa [val_det, ← a, ← c, ← d] using this

lemma ext_of_abc {g h : GL2 R} (ha : IsUnit g.a) (a : g.a = h.a)
    (b : g.b = h.b) (c : g.c = h.c) (e : det g = det h) :
    g = h := by
  refine GL2.ext a b c ?_
  apply ha.mul_left_cancel
  have := congrArg Units.val e
  simpa [val_det, ← a, ← b, ← c] using this

variable (g : GL2 R)

lemma factor_of_c (hc : IsUnit g.c) (h : det g = 1) :
    ∃ x y, g = upper x * lower g.c * upper y := by
  obtain ⟨x,hx⟩ := hc.dvd (a := g.a - 1)
  obtain ⟨y,hy⟩ := hc.dvd (a := g.d - 1)
  refine ⟨x,y,ext_of_acd hc ?_ ?_ ?_ ?_⟩
  · simp; linear_combination hx
  · simp
  · simp; linear_combination hy
  · simp [h]

lemma units_of_c_zero (hc : g.c = 0) : IsUnit g.a ∧ IsUnit g.d := by
  simpa [hc] using g.unit

lemma factor_of_a (ha : IsUnit g.a) :
    ∃ x y v, g = lower x * (diagA ha.unit * diagD v) * upper y := by
  obtain ⟨x,hx⟩ := ha.dvd (a := g.c)
  obtain ⟨y,hy⟩ := ha.dvd (a := g.b)
  refine ⟨x,y,ha.unit⁻¹ * det g,ext_of_abc ha ?_ ?_ ?_ ?_⟩
  · simp [-map_mul]
  · simp [-map_mul, hy]
  · simp [-map_mul, hx, mul_comm]
  · simp

lemma factor_upper (hc : g.c = 0) :
    ∃ u v y, g = diagA u * diagD v * upper y := by
  obtain ⟨a,d⟩ := units_of_c_zero g hc
  obtain ⟨y,h⟩ := a.dvd (a := g.b)
  refine ⟨a.unit,d.unit,y,?_⟩
  apply GL2.ext <;> simp [hc,h]

variable [IsLocalRing R]

lemma units_or :
    (IsUnit g.a ∧ IsUnit g.d) ∨ (IsUnit g.b ∧ IsUnit g.c) := by
  have u := g.unit
  rw [sub_eq_add_neg] at u
  simpa using IsLocalRing.isUnit_or_isUnit_of_isUnit_add u

lemma isUnit_a_or_c : IsUnit g.a ∨ IsUnit g.c :=
  g.units_or.imp And.left And.right

lemma isUnit_d_or_c : IsUnit g.d ∨ IsUnit g.c :=
  g.units_or.imp And.right And.right

lemma exists_lower_isUnit_c :
    ∃ x : R, IsUnit (lower x * g).c := by
  by_cases hc : IsUnit g.c
  · exact ⟨0,by simpa⟩
  have ha := g.isUnit_a_or_c.resolve_right hc
  have u : IsUnit (-g.c + (lower 1 * g).c) := by simpa [add_comm g.a]
  exact ⟨1, (IsLocalRing.isUnit_or_isUnit_of_isUnit_add u).resolve_left (by simpa)⟩

lemma factor_SL (h : det g = 1) :
    ∃ w x y z, g = lower w * (upper x * lower y * upper z) := by
  obtain ⟨w,u⟩ := exists_lower_isUnit_c g
  obtain ⟨x,z,hxz⟩ := factor_of_c _ u (by simp [h])
  exact ⟨-w,x,(lower w * g).c,z,by rw [lower_neg, ← hxz, inv_mul_cancel_left]⟩


lemma SL_mem (h : det g = 1) (H : Subgroup (GL2 R))
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H) :
    g ∈ H := by
  obtain ⟨w,x,y,z,rfl⟩ := factor_SL g h
  exact H.mul_mem (l w) (H.mul_mem (H.mul_mem (u x) (l y)) (u z))

lemma mem_of_diagA (H : Subgroup (GL2 R))
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H)
    (a : diagA (det g) ∈ H) : g ∈ H := by
  have m := SL_mem ((diagA (det g))⁻¹ * g) (by simp) H u l
  simpa using H.mul_mem a m

end GL2

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Integral -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



namespace GL2

variable {R : Type*} [CommRing R] (x : GL2 R) (h : det x = 1)

def toSL (h : det x = 1) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨mat x, by simp [h]⟩

@[simp] lemma ofSL_toSL : ofSL (toSL x h) = x := rfl

end GL2

namespace SG

variable (R : Type*) [CommRing R]

def upper (n : ℤ) : SG :=
  GL2.toSL (GL2.upper n) (by simp)

@[simp] lemma ofSL_upper (n : ℤ) :
    GL2.ofSL (upper n) = GL2.upper n := rfl

@[simp] lemma sg_upper (n : ℤ) :
    sg R (upper n) = GL2.upper (n : R) := by simp [sg]

@[simp] lemma sgQ_upper (n : ℤ) :
    sgQ (upper n) = QG.upper n := QG.ext (sg_upper ℚ n)

def lower (n : ℤ) : SG :=
  GL2.toSL (GL2.lower n) (by simp)

@[simp] lemma ofSL_lower (n : ℤ) :
    GL2.ofSL (lower n) = GL2.lower n := rfl

@[simp] lemma sg_lower (n : ℤ) :
    sg R (lower n) = GL2.lower (n : R) := by simp [sg]

@[simp] lemma sgQ_lower (n : ℤ) :
    sgQ (lower n) = QG.lower n := QG.ext (sg_lower ℚ n)

def turn : SG :=
  GL2.toSL GL2.turn (by simp)

@[simp] lemma ofSL_turn :
    GL2.ofSL turn = GL2.turn := rfl

@[simp] lemma sg_turn :
    sg R turn = GL2.turn := by simp [sg]

@[simp] lemma sgQ_turn :
    sgQ turn = QG.turn := QG.ext (sg_turn ℚ)

end SG

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.StrongK -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace KA

def upper (a : ZHat) : KA := fun q => GL2.upper (a q)

@[simp] lemma upper_apply (a : ZHat) (q : Primes) :
    upper a q = GL2.upper (a q) := rfl

@[simp] lemma det_upper (a : ZHat) : det (upper a) = 1 := funext fun _ => GL2.det_upper _

lemma upper_add (a b : ZHat) : upper (a+b) = upper a * upper b :=
  funext fun _ => GL2.upper_add ..

lemma upper_neg (a : ZHat) : upper (-a) = (upper a)⁻¹ :=
  funext fun _ => GL2.upper_neg _

lemma continuous_upper : Continuous upper :=
  continuous_pi fun q => GL2.continuous_upper.comp (continuous_apply q)

@[simp] lemma sgK_upper (n : ℤ) : sgK (SG.upper n) = upper n := by
  funext q
  simp

def lower (a : ZHat) : KA := fun q => GL2.lower (a q)

@[simp] lemma lower_apply (a : ZHat) (q : Primes) :
    lower a q = GL2.lower (a q) := rfl

@[simp] lemma det_lower (a : ZHat) : det (lower a) = 1 := funext fun _ => GL2.det_lower _

lemma lower_add (a b : ZHat) : lower (a+b) = lower a * lower b :=
  funext fun _ => GL2.lower_add ..

lemma lower_neg (a : ZHat) : lower (-a) = (lower a)⁻¹ :=
  funext fun _ => GL2.lower_neg _

lemma continuous_lower : Continuous lower :=
  continuous_pi fun q => GL2.continuous_lower.comp (continuous_apply q)

@[simp] lemma sgK_lower (n : ℤ) : sgK (SG.lower n) = lower n := by
  funext q
  simp

lemma factor_SL (k : KA) (h : det k = 1) :
    ∃ w x y z, k = lower w * (upper x * lower y * upper z) := by
  choose w x y z e using fun q => GL2.factor_SL (k q) (congrFun h q)
  exact ⟨w,x,y,z,funext e⟩

lemma SL_mem (k : KA) (h : det k = 1) (H : Subgroup KA)
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H) :
    k ∈ H := by
  obtain ⟨w,x,y,z,rfl⟩ := factor_SL k h
  exact H.mul_mem (l w) (H.mul_mem (H.mul_mem (u x) (l y)) (u z))

lemma SL_mem_of_sg (H : Subgroup KA) (c : IsClosed (H : Set KA))
    (m : ∀ γ, sgK γ ∈ H) (k : KA) (h : det k = 1) : k ∈ H := by
  apply SL_mem k h
  · intro x
    refine ZHat.dense_nat.induction_on x ?_ ?_
    · exact c.preimage continuous_upper
    · intro n
      simpa using m (SG.upper n)
  · intro x
    refine ZHat.dense_nat.induction_on x ?_ ?_
    · exact c.preimage continuous_lower
    · intro n
      simpa using m (SG.lower n)

end KA

lemma closure_sgK :
    sgK.range.topologicalClosure = KA.det.ker := by
  apply le_antisymm
  · refine sgK.range.topologicalClosure_minimal ?_ (isClosed_eq KA.continuous_det continuous_const)
    rintro _ ⟨γ,rfl⟩
    exact det_sgK γ
  exact fun k h => KA.SL_mem_of_sg _ sgK.range.isClosed_topologicalClosure
    (fun γ => sgK.range.le_topologicalClosure ⟨γ,rfl⟩) k h

lemma mem_closure_sgK (k : KA) :
    k ∈ closure (Set.range sgK) ↔ KA.det k = 1 := by
  change k ∈ sgK.range.topologicalClosure ↔ _
  rw [closure_sgK]
  rfl

lemma exists_sgK_mem {k : KA} (h : KA.det k = 1)
    {U : Set KA} (m : U ∈ 𝓝 k) : ∃ γ, sgK γ ∈ U := by
  obtain ⟨_,e,γ,rfl⟩ := mem_closure_iff_nhds.mp ((mem_closure_sgK k).mpr h) U m
  exact ⟨γ,e⟩

lemma exists_sgK_res {k : KA} (h : KA.det k = 1) (N : ℕ) [NeZero N] :
    ∃ γ, KA.res N (sgK γ) = KA.res N k :=
  exists_sgK_mem h ((KA.continuous_res N).continuousAt
    ((isOpen_discrete {_}).mem_nhds (Set.mem_singleton _)))

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.StrongRes -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace KA

variable (N : ℕ) [NeZero N]

@[simp] lemma res_diagA (u : UnitHat) :
    res N (diagA u) = GL2.diagA (UnitHat.res N u) :=
  GL2.map_diagA (ZHat.res N) (UnitHat.val.toHomUnits u)

@[simp] lemma res_diagD (u : UnitHat) :
    res N (diagD u) = GL2.diagD (UnitHat.res N u) :=
  GL2.map_diagD (ZHat.res N) (UnitHat.val.toHomUnits u)

@[simp] lemma res_scalar (u : UnitHat) :
    res N (scalar u) = GL2.scalar (UnitHat.res N u) :=
  GL2.map_scalar (ZHat.res N) (UnitHat.val.toHomUnits u)

@[simp] lemma res_upper (u : ZHat) :
    res N (upper u) = GL2.upper (ZHat.res N u) :=
  GL2.map_upper (ZHat.res N) u

@[simp] lemma res_lower (u : ZHat) :
    res N (lower u) = GL2.lower (ZHat.res N u) :=
  GL2.map_lower (ZHat.res N) u

lemma exists_res_det (x : GL2 (ZMod N)) (u : UnitHat) (e : x.det = UnitHat.res N u) :
    ∃ k, res N k = x ∧ det k = u := by
  obtain ⟨k,rfl⟩ := res_surjective N x
  refine ⟨k * diagA ((det k)⁻¹ * u), ?_, ?_⟩
  · rw [det_res] at e
    rw [map_mul, res_diagA, map_mul, map_inv, e, inv_mul_cancel, map_one, mul_one]
  · rw [map_mul, det_diagA, mul_inv_cancel_left]

end KA

lemma exists_sg_lift {N : ℕ} [NeZero N] (x : GL2 (ZMod N)) (h : x.det = 1) :
    ∃ γ, sg _ γ = x := by
  obtain ⟨k,rfl,hk⟩ := KA.exists_res_det N x 1 (by simp [h])
  obtain ⟨γ,e⟩ := exists_sgK_res hk N
  exact ⟨γ, by rwa [← res_sgK]⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Contract -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma mem_iff_of_semiconj {G : Type*} [Group G] (H : Subgroup G)
    {a x y : G} (h : SemiconjBy a x y) (ha : a ∈ H) :
    x ∈ H ↔ y ∈ H := by
  rw [← H.mul_mem_cancel_left ha, h.eq, H.mul_mem_cancel_right ha]

lemma GL2.lower_mem_of_upper {R : Type*} [CommRing R] (H : Subgroup (GL2 R))
    (t : GL2.turn ∈ H) (u : ∀ x, GL2.upper x ∈ H) (x : R) : GL2.lower x ∈ H :=
  (mem_iff_of_semiconj H (GL2.turn_mul_lower x) t).mpr (u _)

lemma exists_pow_bounded {q : Primes} (a : ℚ_[q]) (ha : ‖a‖ < 1) (x : ℚ_[q]) :
    ∃ n : ℕ, ‖a ^ n * x‖ ≤ 1 := by
  have t : Tendsto (fun n => ‖a ^ n * x‖) atTop (𝓝 0) := by
    simpa [norm_mul,norm_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).mul_const ‖x‖
  exact (t.eventually (ge_mem_nhds zero_lt_one)).exists

lemma of_contract {q : Primes} (a : ℚ_[q]) (ha : ‖a‖ < 1) {P : ℚ_[q] → Prop}
    (init : ∀ x : ℤ_[q], P x) (step : ∀ x, P (a*x) → P x) (x : ℚ_[q]) :
    P x := by
  obtain ⟨n,h⟩ := exists_pow_bounded a ha x
  induction n generalizing x with
  | zero => exact init ⟨x,by simpa using h⟩
  | succ n ih => apply step; apply ih; rwa [← mul_assoc, ← pow_succ]



lemma hereG_SL_of_contract (H : Subgroup GA) (q : Primes)
    (k : ∀ x : Kq q, x.det = 1 → hereK q x ∈ H)
    (c : GA) (hc : c ∈ H) (a : ℚ_[q]) (ha : ‖a‖ < 1)
    (contract : ∀ x, SemiconjBy (evG q c) (GL2.upper x) (GL2.upper (a*x)))
    (g : Gq q) (h : g.det = 1) :
    hereG q g ∈ H := by
  have t : hereG q GL2.turn ∈ H := by
    rw [← kin_turn, hereG_kin]
    exact k _ GL2.det_turn
  have u (x : ℚ_[q]) : hereG q (GL2.upper x) ∈ H := by
    apply of_contract a ha (P := fun y => hereG q (GL2.upper y) ∈ H) _ _ x
    · intro y
      rw [← kin_upper, hereG_kin]
      exact k _ (GL2.det_upper _)
    · intro y
      exact (mem_iff_of_semiconj H (semiconj_hereG q (contract y)) hc).mpr
  exact GL2.SL_mem g h (H.comap (hereG q)) u (GL2.lower_mem_of_upper _ t u)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Truncate -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma Level.Good.eventually_mem {L : Level} (h : L.Good) (g : GA) :
    ∀ᶠ q in cofinite, evG q g ∈ (L q).map (kin q) := by
  filter_upwards [g.eventually_integral, h.eventually_top] with q hg he
  rw [he, ← MonoidHom.range_eq_map]
  exact hg

namespace GA

open scoped Classical in

def keep (S : Set Primes) : GA →* GA where
  toFun g := GA.of (fun q => if q ∈ S then evG q g else 1) (by
    filter_upwards [g.eventually_integral] with q h
    split
    · exact h
    · exact Subgroup.one_mem _)
  map_one' := GA.ext (by simp)
  map_mul' a b := GA.ext (by
    intro q
    classical
    change (if q ∈ S then evG q (a * b) else 1) = (if q ∈ S then evG q a else 1) * (if q ∈ S then evG q b else 1)
    split <;> simp)

variable {q : Primes} {S : Set Primes}

@[simp] lemma evG_keep_mem (h : q ∈ S) (g : GA) :
    evG q (keep S g) = evG q g := by
  classical
  change (if q ∈ S then evG q g else 1) = evG q g; simp [h]

@[simp] lemma evG_keep_notMem (h : q ∉ S) (g : GA) :
    evG q (keep S g) = 1 := by
  classical
  change (if q ∈ S then evG q g else 1) = 1; simp [h]


@[simp] lemma keep_empty (g : GA) : keep ∅ g = 1 :=
  GA.ext (by simp)

lemma keep_insert (h : q ∉ S) (g : GA) :
    keep (insert q S) g = hereG q (evG q g) * keep S g := by
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|n
  · simp [h]
  by_cases t : l ∈ S <;> simp [n,t]

lemma tendsto_keep (g : GA) :
    Tendsto (fun s : Finset Primes => keep s g) atTop (𝓝 g) := by
  have : Tendsto (fun s : Finset Primes => (keep s g)⁻¹ * g) atTop (𝓝 1) := by
    apply Level.full_basis_ga.tendsto_right_iff.mpr
    intro N _
    let B q := ((Level.full N) q).map (kin q)
    have e : {q | evG q g ∉ B q}.Finite := (Level.good_full N).eventually_mem g
    filter_upwards [eventually_ge_atTop e.toFinset] with s hs
    apply (Level.mem_ga_iff ..).mpr
    intro q
    by_cases h : q ∈ (s : Set Primes)
    · rw [map_mul, map_inv, evG_keep_mem h, inv_mul_cancel]
      exact Subgroup.one_mem _
    rw [map_mul, map_inv, evG_keep_notMem h, inv_one, one_mul]
    by_contra hn
    exact h (hs (e.mem_toFinset.mpr hn))
  simpa using this.inv.const_mul g

lemma mem_of_components {U : Subgroup GA} (c : IsClosed (U : Set GA))
    {g : GA} (h : ∀ q, hereG q (evG q g) ∈ U) :
    g ∈ U := by
  refine c.mem_of_tendsto (tendsto_keep g) (Eventually.of_forall fun s => ?_)
  change keep _ g ∈ U
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s n ih =>
    rw [Finset.coe_insert, keep_insert (by simpa)]
    exact U.mul_mem (h q) ih

lemma keep_mem_ga {L : Level} {g : GA} (h : g ∈ L.ga) (S : Set Primes) :
    keep S g ∈ L.ga := by
  rw [Level.mem_ga_iff] at *
  intro q
  by_cases u : q ∈ S
  · rw [evG_keep_mem u]
    exact h q
  · rw [evG_keep_notMem u]
    exact Subgroup.one_mem _

lemma continuous_keep (S : Set Primes) : Continuous (keep S) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  apply Level.full_basis_ga.tendsto_right_iff.mpr
  intro N hN
  exact (Level.full_basis_ga.eventually_iff).mpr
    ⟨N,hN,fun _ h => keep_mem_ga h S⟩

end GA

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Strong -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma mem_of_dpos_one (H : Subgroup GA) (c : IsClosed (H : Set GA))
    (rat : ∀ x, irat x ∈ H) (g : GA) (h : dpos g = 1) : g ∈ H := by
  have k (q : Primes) (x : Kq q) (hx : x.det = 1) : hereK q x ∈ H := by
    rw [← ig_single]
    refine KA.SL_mem_of_sg (H.comap ig) (c.preimage continuous_ig) ?_ _ (by simp [hx])
    intro γ
    change ig (sgK γ) ∈ H
    rw [← irat_sgQ]
    exact rat _
  let d := QG.diagA _ (drat_pos g)
  have det : d.m.det = drat g := by simp [d]
  rw [← H.mul_mem_cancel_left (H.inv_mem (rat d))]
  apply GA.mem_of_components c
  intro q
  apply hereG_SL_of_contract H q (k q) _ (rat (QG.primeA q)) _ Padic.norm_p_lt_one
  · intro x
    rw [evG_irat, qrat_primeA, fieldUnit_primeRat]
    exact GL2.diagA_mul_upper _ _
  rw [map_mul, map_inv, evG_irat, map_mul, map_inv, det_qrat,
    ← drat_mul_dpos, h, Pi.one_apply, map_one, mul_one, det, fieldUnit, inv_mul_cancel]

lemma isClosed_ker_dpos : IsClosed (dpos.ker : Set GA) :=
  isClosed_eq continuous_dpos continuous_const

lemma closure_irat :
    irat.range.topologicalClosure = dpos.ker := by
  apply le_antisymm
  · refine irat.range.topologicalClosure_minimal ?_ isClosed_ker_dpos
    rintro _ ⟨x,rfl⟩
    exact dpos_irat x
  exact fun g h => mem_of_dpos_one _ irat.range.isClosed_topologicalClosure
    (fun x => irat.range.le_topologicalClosure ⟨x,rfl⟩) g h

lemma mem_closure_irat (g : GA) :
    g ∈ closure (Set.range irat) ↔ dpos g = 1 := by
  change g ∈ irat.range.topologicalClosure ↔ _
  rw [closure_irat]
  rfl

lemma exists_irat_mem {g : GA} (h : dpos g = 1)
    {U : Set GA} (m : U ∈ 𝓝 g) : ∃ x, irat x ∈ U := by
  obtain ⟨_,e,x,rfl⟩ := mem_closure_iff_nhds.mp ((mem_closure_irat g).mpr h) U m
  exact ⟨x,e⟩

lemma factor_irat (g : GA) {k : GA} (h : dpos k = dpos g)
    {U : Set GA} (m : U ∈ 𝓝 k) :
    ∃ x, ∃ u ∈ U, irat x * u = g := by
  have t : Tendsto (fun y => y⁻¹ * g) (𝓝 (g * k⁻¹)) (𝓝 k) := by
    simpa using ((continuous_inv.mul continuous_const).tendsto (g * k⁻¹)
      (f := fun y => y⁻¹ * g))
  obtain ⟨x,hx⟩ := exists_irat_mem (by simp [h]) (t m)
  exact ⟨x,_,hx,mul_inv_cancel_left ..⟩

lemma factor_irat_ig_of_mem (g : GA) {k : KA} (h : KA.det k = dpos g)
    {U : Set KA} (m : U ∈ 𝓝 k) :
    ∃ x, ∃ u ∈ U, irat x * ig u = g := by
  obtain ⟨x,_,⟨u,hu,rfl⟩,e⟩ := factor_irat g ((dpos_ig k).trans h)
    (isOpenEmbedding_ig.isOpenMap.image_mem_nhds m)
  exact ⟨x,u,hu,e⟩

lemma factor_irat_ig (g : GA) :
    ∃ x k, irat x * ig k = g := by
  obtain ⟨x,k,_,e⟩ := factor_irat_ig_of_mem g (KA.det_diagA _) univ_mem
  exact ⟨x,k,e⟩

lemma factor_ig_irat (g : GA) :
    ∃ k x, ig k * irat x = g := by
  obtain ⟨x,k,e⟩ := factor_irat_ig g⁻¹
  exact ⟨k⁻¹,x⁻¹,by rw [map_inv,map_inv,← mul_inv_rev,e,inv_inv]⟩

lemma factor_irat_res (g : GA) {N : ℕ} [NeZero N] (r : GL2 (ZMod N))
    (h : r.det = UnitHat.res N (dpos g)) :
    ∃ x k, KA.res N k = r ∧ irat x * ig k = g := by
  obtain ⟨k,rfl,hk⟩ := KA.exists_res_det N _ _ h
  exact factor_irat_ig_of_mem g hk ((KA.continuous_res N).continuousAt
    ((isOpen_discrete {_}).mem_nhds (Set.mem_singleton _)))

namespace Level


structure FullDet (L : Level) : Prop extends Good L where
  det_surjective : ∀ u, ∃ k ∈ L.ka, KA.det k = u

lemma FullDet.factor_ka {L : Level} (h : L.FullDet) (g : GA) :
    ∃ x, ∃ k ∈ L.ka, irat x * ig k = g := by
  obtain ⟨k,m,hk⟩ := h.det_surjective (dpos g)
  exact factor_irat_ig_of_mem g hk (h.toGood.isOpen_ka.mem_nhds m)

lemma FullDet.factor {L : Level} (h : L.FullDet) (g : GA) :
    ∃ x, ∃ k ∈ L.ga, irat x * k = g := by
  obtain ⟨x,k,m,e⟩ := h.factor_ka g
  exact ⟨x,ig k,⟨k,m,rfl⟩,e⟩

lemma diagA_mem_gamma1 (N : ℕ) (u : UnitHat) :
    KA.diagA u ∈ (gamma1 N).ka :=
  (mem_ka ..).mpr fun q => diagA_mem_flagOne q _ _

lemma fullDet_gamma1 (N : ℕ) : (gamma1 N).FullDet :=
  ⟨good_gamma1 N, fun u => ⟨_,diagA_mem_gamma1 N u,KA.det_diagA u⟩⟩

lemma fullDet_gamma0 (N : ℕ) : (gamma0 N).FullDet :=
  ⟨good_gamma0 N, fun u =>
    ⟨_,ka_mono (gamma1_le_gamma0 N) (diagA_mem_gamma1 N u),KA.det_diagA u⟩⟩

end Level

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Generate -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma pos_unit_mem (H : Subgroup ℚˣ) (p : ∀ q, primeRat q ∈ H)
    (u : ℚˣ) (hu : 0 < (u : ℚ)) :
    u ∈ H := by
  have nat (n : ℕ) (hn : n ≠ 0) : ∃ z ∈ H, (z : ℚ) = n := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => exact ⟨1,H.one_mem,by simp⟩
    | prime n h => exact ⟨_,p ⟨n,h⟩,rfl⟩
    | mul a b i j =>
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨x,m,hx⟩ := i ha
      obtain ⟨y,m',hy⟩ := j hb
      exact ⟨_,H.mul_mem m m',by simp [hx,hy]⟩
  obtain ⟨d,md,hd⟩ := nat _ (u : ℚ).den_ne_zero
  have hp := Rat.num_pos.mpr hu
  obtain ⟨w,mw,hw⟩ := nat (u : ℚ).num.toNat (by omega)
  have e : u * d = w := Units.ext (by
    rw [Units.val_mul, hd, Rat.mul_den_eq_num, hw]
    exact_mod_cast (Int.toNat_of_nonneg hp.le).symm)
  exact (H.mul_mem_cancel_right md).mp (by rwa [e])

namespace QG

lemma toGL2_injective : Function.Injective toGL2 :=
  fun _ _ e => QG.ext e



lemma generated (H : Subgroup QG) (s : ∀ γ, sgQ γ ∈ H)
    (p : ∀ q, primeA q ∈ H) (x : QG) : x ∈ H := by
  let G := H.map toGL2
  have d (u : ℚˣ) (hu : 0 < (u : ℚ)) : GL2.diagA u ∈ G :=
    pos_unit_mem (G.comap GL2.diagA) (fun q => ⟨_,p q,rfl⟩) u hu
  have z (γ) : sg ℚ γ ∈ G := ⟨_,s γ,rfl⟩
  have t : GL2.turn ∈ G := by simpa using z SG.turn
  have u (y : ℚ) : GL2.upper y ∈ G := by
    have hd : 0 < (y.den : ℚ) := by exact_mod_cast y.den_pos
    rw [mem_iff_of_semiconj G (GL2.diagA_mul_upper _ y) (d (Units.mk0 _ hd.ne') hd)]
    rw [Units.val_mk0, mul_comm, Rat.mul_den_eq_num]
    simpa using z (SG.upper y.num)
  have : toGL2 x ∈ G := GL2.mem_of_diagA x.m G u (GL2.lower_mem_of_upper G t u) (d _ x.pos)
  obtain ⟨y,m,e⟩ := this
  rwa [← toGL2_injective e]

lemma induction_prime {P : QG → Prop} (x : QG)
    (sg : ∀ γ, P (sgQ γ)) (prime : ∀ q, P (primeA q))
    (mul : ∀ x y, P x → P y → P (x*y))
    (inv : ∀ x, P x → P (x⁻¹)) : P x :=
  let H : Subgroup QG := {
    carrier := {x | P x}
    one_mem' := show P 1 by simpa using sg 1
    mul_mem' := mul _ _
    inv_mem' := inv _
  }
  generated H sg prime x

open scoped OnePoint

lemma factor_upper_sg (x : QG) :
    ∃ b : QG, b.m.c = 0 ∧ ∃ γ, b * sgQ γ = x := by
  obtain ⟨γ,e⟩ := exists_sgQ_infty (x⁻¹ • (∞ : P))
  refine ⟨x * sgQ γ, ?_, γ⁻¹, by simp⟩
  rw [← smul_infty_eq, mul_smul, e, smul_inv_smul]

lemma factor_sg_upper (x : QG) :
    ∃ b : QG, b.m.c = 0 ∧ ∃ γ, sgQ γ * b = x := by
  obtain ⟨γ,e⟩ := exists_sgQ_infty (x • (∞ : P))
  refine ⟨(sgQ γ)⁻¹ * x, ?_, γ, by simp⟩
  rw [← smul_infty_eq, mul_smul, ← e, inv_smul_smul]

end QG

lemma factor_upper_ig (g : GA) :
    ∃ b : QG, b.m.c = 0 ∧ ∃ k, irat b * ig k = g := by
  obtain ⟨x,k,rfl⟩ := factor_irat_ig g
  obtain ⟨b,h,γ,rfl⟩ := x.factor_upper_sg
  exact ⟨b,h,sgK γ * k,by simp [mul_assoc]⟩

lemma factor_ig_upper (g : GA) :
    ∃ b : QG, b.m.c = 0 ∧ ∃ k, ig k * irat b = g := by
  obtain ⟨k,x,rfl⟩ := factor_ig_irat g
  obtain ⟨b,h,γ,rfl⟩ := x.factor_sg_upper
  exact ⟨b,h,k * sgK γ,by simp [mul_assoc]⟩

lemma factor_upper_kin (q : Primes) (g : Gq q) :
    ∃ b : Gq q, b.c = 0 ∧ ∃ k, b * kin q k = g := by
  obtain ⟨x,h,k,e⟩ := factor_upper_ig (hereG q g)
  exact ⟨qrat q x, by simp [h], k q, by simpa using congrArg (evG q) e⟩

lemma factor_kin_upper (q : Primes) (g : Gq q) :
    ∃ b : Gq q, b.c = 0 ∧ ∃ k, kin q k * b = g := by
  obtain ⟨x,h,k,e⟩ := factor_ig_upper (hereG q g)
  exact ⟨qrat q x, by simp [h], k q, by simpa using congrArg (evG q) e⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Beam -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto Filter Topology

variable {g h : GA} {N : ℕ} [NeZero N] {x : X}


def toward (g : GA) := comap irat (𝓝 g)

lemma toward_map (g : GA) : Tendsto irat (toward g) (𝓝 g) :=
  tendsto_comap

lemma toward_ne (hg : dpos g = 1) : (toward g).NeBot :=
  comap_neBot fun _ => exists_irat_mem hg

lemma toward_mul (g h : GA) :
    Tendsto (fun p => p.1 * p.2) (toward g ×ˢ toward h) (toward (g*h)) := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def] using
    ((toward_map g).comp tendsto_fst).mul ((toward_map h).comp tendsto_snd)

omit [NeZero N] in
lemma toward_full (g : GA) :
    ∀ᶠ u in toward g, g⁻¹ * irat u ∈ (Level.full N).ga :=
  ((toward_map g).const_mul g⁻¹).eventually
    ((Level.good_full N).isOpen_ga.mem_nhds (by rw [inv_mul_cancel]; exact one_mem _))

lemma toward_full_eq (hx : x ∈ full N) {u}
    (hu : g⁻¹ * irat u ∈ (Level.full N).ga) :
    ∀ᶠ v in toward g, ratAct v x = ratAct u x := by
  filter_upwards [toward_full (N := N) g] with v hv
  have e := mul_mem (inv_mem hu) hv
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
    ← map_inv, ← map_mul] at e
  have he := congrArg (ratAct u) (ratAct_fixed hx e)
  rwa [← ratAct_mul, mul_inv_cancel_left] at he

lemma beam_exists (hg : dpos g = 1) :
    ∃ f : X →+* X, ∀ x, ∀ᶠ u in toward g, ratAct u x = f x := by
  have := toward_ne hg
  have h (x : X) : ∃ y, ∀ᶠ u in toward g, ratAct u x = y := by
    obtain ⟨n,hn,hx⟩ := full_cover x
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨u,hu⟩ := (toward_full (N := n) g).exists
    exact ⟨_, toward_full_eq hx hu⟩
  choose f hf using h
  exact ⟨{
    toFun := f
    map_zero' := by obtain ⟨u,hu⟩ := (hf 0).exists; rw [← hu, map_zero]
    map_one' := by obtain ⟨u,hu⟩ := (hf 1).exists; rw [← hu, map_one]
    map_add' a b := by
      obtain ⟨u,ha,hb,h⟩ := ((hf a).and ((hf b).and (hf (a+b)))).exists
      rw [← ha, ← hb, ← h, map_add]
    map_mul' a b := by
      obtain ⟨u,ha,hb,h⟩ := ((hf a).and ((hf b).and (hf (a*b)))).exists
      rw [← ha, ← hb, ← h, map_mul]
  }, hf⟩


def beamAct (g : GA) : X →+* X :=
  Classical.epsilon fun f => ∀ x, ∀ᶠ u in toward g, ratAct u x = f x

lemma beam_limit (hg : dpos g = 1) (x) :
    ∀ᶠ u in toward g, ratAct u x = beamAct g x :=
  Classical.epsilon_spec (beam_exists hg) x

lemma beam_near (hg : dpos g = 1) (hx : x ∈ full N) {u}
    (hu : g⁻¹ * irat u ∈ (Level.full N).ga) :
    beamAct g x = ratAct u x := by
  have := toward_ne hg
  obtain ⟨_,h,h'⟩ := ((beam_limit hg x).and (toward_full_eq hx hu)).exists
  exact h.symm.trans h'

lemma beam_rat (u : QG) (x) : beamAct (irat u) x = ratAct u x := by
  obtain ⟨n,hn,hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  exact beam_near (dpos_irat u) hx (by rw [inv_mul_cancel]; exact one_mem _)

lemma beam_one (x) : beamAct 1 x = x := by
  rw [← map_one irat, beam_rat, ratAct_one]

lemma beam_mul (hg : dpos g = 1) (hh : dpos h = 1) (x) :
    beamAct (g*h) x = beamAct g (beamAct h x) := by
  have := toward_ne hg
  have := toward_ne hh
  have hgh : dpos (g*h) = 1 := by rw [map_mul, hg, hh, one_mul]
  obtain ⟨⟨u,v⟩,e,e₁,e₂⟩ :=
    (((toward_mul g h).eventually (beam_limit hgh x)).and
      ((tendsto_fst.eventually (beam_limit hg (beamAct h x))).and
        (tendsto_snd.eventually (beam_limit hh x)))).exists
  rw [← e, ratAct_mul, e₂, e₁]

lemma beam_fixed (hg : dpos g = 1) (hx : x ∈ full N)
    (hm : g ∈ (Level.full N).ga) : beamAct g x = x :=
  (beam_near hg hx (u := 1) (by rw [map_one, mul_one]; exact inv_mem hm)).trans
    (ratAct_one _)


lemma beam_loc (hg : dpos g = 1) (x) :
    ∀ᶠ h in 𝓝 g, dpos h = 1 → beamAct h x = beamAct g x := by
  obtain ⟨n,hn,hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  have near : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ (Level.full n).ga :=
    ((tendsto_id (α := GA) (x := 𝓝 g)).const_mul g⁻¹).eventually
      ((Level.good_full n).isOpen_ga.mem_nhds (by rw [inv_mul_cancel]; exact one_mem _))
  filter_upwards [near] with h hm hh
  have h' : dpos (g⁻¹*h) = 1 := by rw [map_mul, map_inv, hg, hh, inv_one, one_mul]
  calc
    _ = beamAct g (beamAct (g⁻¹*h) x) := by
      rw [← beam_mul hg h', mul_inv_cancel_left]
    _ = _ := by rw [beam_fixed h' hx hm]

lemma beam_sg {k} (hk : KA.det k = 1) (hx : x ∈ full N) {γ}
    (hγ : KA.res N (sgK γ) = KA.res N k) :
    beamAct (ig k) x = sgAct γ x := by
  apply beam_near ((dpos_ig k).trans hk) hx
  rw [irat_sgQ, ← map_inv, ← map_mul, Level.ig_mem_ga,
    Level.mem_full, map_mul, map_inv, hγ, inv_mul_cancel]









open OAI.NumberTheory.Transcendence.MixedTate.Modular (red)

omit [NeZero N] in
lemma red_mat (γ : SG) :
    (red N γ).val = GL2.mat (sg (ZMod N) γ) := by
  change _ = GL2.mat (GL2.map _ (GL2.ofSL γ))
  rw [GL2.mat_map, GL2.mat_ofSL]
  rfl

omit [NeZero N] in
lemma diag_mat (u : (ZMod N)ˣ) : diag u = GL2.mat (GL2.diagD u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

private lemma twist_identity {R : Type*} [CommRing R] (u : Rˣ)
    {x y : GL2 R} (h : GL2.diagA u * x * (GL2.diagA u)⁻¹ = y) :
    x⁻¹ * GL2.diagD u = GL2.diagD u * y⁻¹ := by
  apply mul_left_cancel (a := GL2.diagA u)
  rw [← mul_assoc _ (GL2.diagD u), GL2.diagA_mul_diagD, (GL2.scalar_commute ..).eq,
    ← GL2.diagA_mul_diagD, ← h]
  group

lemma matches_conj (σ : Gal(ℂ/ℚ)) (u : UnitHat)
    (hu : UnitHat.res N u = cyc N σ.toRingEquiv) {γ δ : SG}
    (he : KA.res N (sgK δ) = KA.res N (KA.diagA u * sgK γ * (KA.diagA u)⁻¹)) :
    Matches N σ.toRingEquiv γ⁻¹ δ⁻¹ := by
  rw [map_mul, map_mul, map_inv, res_sgK, res_sgK, KA.res_diagA, hu] at he
  rw [Matches, twist_eq, red_mat, red_mat, diag_mat, ← map_mul, ← map_mul, map_inv, map_inv,
    twist_identity _ he.symm]


def twistA (u : UnitHat) : GA →* GA :=
  (MulAut.conj (ig (KA.diagA u))).toMonoidHom

lemma twistA_eq (u) (g) :
    twistA u g = ig (KA.diagA u) * g * (ig (KA.diagA u))⁻¹ := rfl

lemma twistA_dpos (u) (g) : dpos (twistA u g) = dpos g := by
  rw [twistA_eq, map_mul, map_mul, map_inv, mul_comm _ (dpos g), mul_inv_cancel_right]

lemma twistA_prime (u) (q) :
    twistA u (irat (QG.primeA q)) = irat (QG.primeA q) := by
  rw [twistA_eq, mul_inv_eq_iff_eq_mul]
  apply GA.ext
  intro p
  simp
  rw [qrat_primeA, ← map_mul, ← map_mul, mul_comm]

lemma line_prime (q : Nat.Primes) : Line (QG.primeA q) q.val 0 := by
  simpa [QG.primeA, QG.diagA] using line_of_upper (QG.primeA q) (by simp [QG.primeA, QG.diagA])

variable [Weighted]
variable (σ : Gal(ℂ/ℚ)) (u : UnitHat)

lemma diag_prime (q : Nat.Primes) (x) :
    diagAct σ (ratAct (QG.primeA q) x) = ratAct (QG.primeA q) (diagAct σ x) := by
  apply (ratAct (QG.primeA q)⁻¹).injective
  rw [← diagAct_line (by rw [inv_inv]; exact line_prime q),
    ← ratAct_mul, ← ratAct_mul, inv_mul_cancel, ratAct_one, ratAct_one]

lemma diag_sg (hu : UnitHat.res N u = cyc N σ.toRingEquiv)
    (γ : SG) (hx : x ∈ full N) :
    diagAct σ (sgAct γ x) =
      beamAct (twistA u (irat (sgQ γ))) (diagAct σ x) := by
  let k := KA.diagA u * sgK γ * (KA.diagA u)⁻¹
  have hk : KA.det k = 1 := by simp [k]
  obtain ⟨δ,hδ⟩ := exists_sgK_res hk N
  rw [twistA_eq, irat_sgQ, ← map_mul, ← map_inv, ← map_mul,
    beam_sg hk (diagAct_full hx σ) hδ]
  exact diagAct_sg hx (matches_conj σ u hu hδ)

lemma diag_rat
    (hu : ∀ (n : ℕ) [NeZero n], UnitHat.res n u = cyc n σ.toRingEquiv)
    (r : QG) :
    ∀ x, diagAct σ (ratAct r x) =
      beamAct (twistA u (irat r)) (diagAct σ x) := by
  have hk (a) := (twistA_dpos u (irat a)).trans (dpos_irat a)
  induction r using QG.induction_prime with
  | sg γ =>
    intro x
    obtain ⟨n,hn,hx⟩ := full_cover x
    have : NeZero n := ⟨hn.ne'⟩
    exact diag_sg σ u (hu n) γ hx
  | prime q =>
    intro x
    rw [twistA_prime, beam_rat, diag_prime]
  | mul a b ha hb =>
    intro x
    rw [ratAct_mul, ha, hb, map_mul, map_mul, beam_mul (hk a) (hk b)]
  | inv a ha =>
    intro x
    apply (beamAct (twistA u (irat a))).injective
    rw [← ha, ← ratAct_mul, ← beam_mul (hk a) (hk a⁻¹),
      ← map_mul, ← map_mul, mul_inv_cancel, ratAct_one, map_one, map_one, beam_one]

lemma diag_beam
    (hu : ∀ (n : ℕ) [NeZero n], UnitHat.res n u = cyc n σ.toRingEquiv)
    (hg : dpos g = 1) (x) :
    diagAct σ (beamAct g x) = beamAct (twistA u g) (diagAct σ x) := by
  have := toward_ne hg
  have ht : Tendsto (fun r => twistA u (irat r)) (toward g) (𝓝 (twistA u g)) :=
    ((toward_map g).const_mul _).mul_const _
  obtain ⟨r, hr, e⟩ := ((beam_limit hg x).and
    (ht.eventually (beam_loc ((twistA_dpos u g).trans hg) (diagAct σ x)))).exists
  rw [← hr, diag_rat σ u hu, e ((twistA_dpos ..).trans (dpos_irat r))]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Axis -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section exponent
variable {M : Type*} [Monoid M] {x : M} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma root_nat (hx : x ^ n = 1) (i : ℕ) : x ^ (i : ZMod n).val = x ^ i := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod i hx]

lemma root_add (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a+b).val = x ^ a.val * x ^ b.val := by
  simpa using (root_nat hx (a.val+b.val)).trans (pow_add ..)

lemma root_mul (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a*b).val = (x ^ a.val) ^ b.val := by
  simpa using (root_nat hx (a.val*b.val)).trans (pow_mul ..)

omit [NeZero n] in
lemma root_cast (hx : x ^ n = 1) {m : ℕ} [NeZero m] (d : n ∣ m) (b : ZMod m) :
    x ^ (ZMod.castHom d (ZMod n) b).val = x ^ b.val := by
  convert root_nat hx b.val using 3
  simp

end exponent

lemma root_injective {M : Type*} [CommMonoid M] {x : M} {n : ℕ} [NeZero n]
    (hx : IsPrimitiveRoot x n) : Injective (fun a : ZMod n => x ^ a.val) :=
  fun _ _ h => ZMod.val_injective n (hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma root_neg {M : Type*} [GroupWithZero M] {x : M} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← root_add hx]; simp)

lemma root_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) : x ^ (1 : ZMod n).val = x := by simpa using root_nat hx 1

lemma zeta_conj (n : ℕ) : conjInf (zeta n) = (zeta n)⁻¹ := by
  apply arch.injective
  rw [arch_conjInf, map_inv₀, arch_zeta, ← Complex.exp_neg, ← Complex.exp_conj]
  simp [neg_div, map_ofNat]

lemma cycl_ext (g : GQ) (c : ℤ_[p])
    (h : ∀ n : ℕ, g (zeta ((p : ℕ)^n)) = zeta ((p : ℕ)^n) ^ (PadicInt.toZModPow n c).val) :
    (cycl p g : ℤ_[p]) = c := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have hz := primitive_zeta (pow_ne_zero n p.2.ne_zero)
  exact root_injective hz ((cycl_pow p g hz.pow_eq_one).symm.trans (h n))

lemma cycl_conjInf : cycl p conjInf = -1 := by
  refine Units.ext (cycl_ext p _ (-1) fun n => ?_)
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  rw [zeta_conj, map_neg, map_one, root_neg hz, root_one hz]

lemma cycl₁_conjInf : cycl₁ p conjInf = -1 := by
  ext
  rw [cycl₁_val, cycl_conjInf]
  simp

lemma cast_toZModPow_one (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self _ (by decide : (1:ℕ) ≠ 0)) (ZMod p) (PadicInt.toZModPow 1 x) =
      PadicInt.toZMod x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_of_discreteTopology).comp (continuous_toZModPow _)) continuous_toZMod) ?_
  intro n
  simp

lemma cycl₁_pow (g : GQ) {x : QB} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p g : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow p g (by simpa using hx)

lemma via_primitive (q : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (via q (zeta n)) n :=
  (primitive_zeta hn).map_of_injective (via q).injective

lemma via_contains {n : ℕ} (hn : n ≠ 0) (x : QL p) (hx : x ^ n = 1) :
    ∃ y, via p y = x := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, _, hi⟩ := (via_primitive p hn).eq_pow_of_pow_eq_one hx
  exact ⟨zeta n ^ i, by rw [map_pow, hi]⟩

lemma cycl_pow_loc (q : Nat.Primes) (g : GLoc q) {n : ℕ} {x : QL q} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p (loc q g) : ℤ_[p])).val := by
  obtain ⟨x, rfl⟩ := via_contains q (pow_ne_zero n p.2.ne_zero) x hx
  rw [← via_loc, ← map_pow]
  exact congrArg _ (cycl_pow p _ ((via q).injective (by rw [map_pow, hx, map_one])))

lemma cycl₁_pow_loc (q : Nat.Primes) (g : GLoc q) {x : QL q} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p (loc q g) : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow_loc p q g (by simpa using hx)
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.CyclHat -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

open Auto
variable {n : ℕ} [NeZero n]

lemma cyclHat_exponent (g : GQ) (a : ZMod n)
    (ha : g (zeta n) = zeta n ^ a.val) :
    (UnitHat.res n (cyclHat g) : ZMod n) = a := by
  apply ZHat.cut_ext
  intro p
  rw [UnitHat.val_res, ZHat.cut_res]
  let m := (p : ℕ)^n.factorization p
  have hm : NeZero m := inferInstanceAs (NeZero ((p : ℕ)^_))
  have d : m ∣ n := Nat.ordProj_dvd ..
  change PadicInt.toZModPow _ (cycl p g : ℤ_[p]) = ZMod.castHom d (ZMod m) a
  have hz := primitive_zeta (NeZero.ne m)
  apply root_injective hz
  dsimp only
  rw [root_cast hz.pow_eq_one, ← cycl_pow p g hz.pow_eq_one]
  have hc : zeta n ^ (n/m) = zeta m := by
    simpa only [Nat.div_mul_cancel d] using
      zeta_pow (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) d) (NeZero.pos _)).ne' m
  rw [← hc, map_pow, ha, pow_right_comm]

lemma cyclHat_zeta (g : GQ) (n : ℕ) [NeZero n] :
    g (zeta n) = zeta n ^ (UnitHat.res n (cyclHat g) : ZMod n).val := by
  have hz := primitive_zeta (NeZero.ne n)
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one
    (show g (zeta n) ^ n = 1 by rw [← map_pow, hz.pow_eq_one, map_one])
  have hc : g (zeta n) = zeta n ^ (i : ZMod n).val := by rw [root_nat hz.pow_eq_one,hi]
  rw [cyclHat_exponent g _ hc]
  exact hc

lemma cyclHat_pow (g : GQ) {x : QB} (hx : x ^ n = 1) :
    g x = x ^ (UnitHat.res n (cyclHat g) : ZMod n).val := by
  obtain ⟨i,_,rfl⟩ := (primitive_zeta (NeZero.ne n)).eq_pow_of_pow_eq_one hx
  rw [map_pow, cyclHat_zeta, pow_right_comm]

lemma cyclHat_pow_complex (g : Gal(ℂ/ℚ)) {x : ℂ} (hx : x ^ n = 1) :
    g x = x ^ (UnitHat.res n (cyclHat (resC g)) : ZMod n).val := by
  obtain ⟨i,_,rfl⟩ := ((primitive_zeta (NeZero.ne n)).map_of_injective arch.injective).eq_pow_of_pow_eq_one hx
  rw [map_pow, ← arch_resC, cyclHat_zeta, map_pow, pow_right_comm]

lemma cyclHat_pow_loc (p : Nat.Primes) (g : GLoc p) {x : QL p} (hx : x ^ n = 1) :
    g x = x ^ (UnitHat.res n (cyclHat (loc p g)) : ZMod n).val := by
  obtain ⟨i,_,rfl⟩ := (via_primitive p (NeZero.ne n)).eq_pow_of_pow_eq_one hx
  rw [map_pow, ← via_loc, cyclHat_zeta, map_pow, pow_right_comm]

open Polynomial in
lemma surjective_cyclHat_res : Surjective (fun g => UnitHat.res n (cyclHat g)) := by
  intro a
  have hz := primitive_zeta (NeZero.ne n)
  have hy := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  have hir := cyclotomic.irreducible_rat (NeZero.pos n)
  obtain ⟨g,hg⟩ : ∃ g : GQ, g (zeta n) = zeta n ^ (a : ZMod n).val :=
    minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _) (by
      rw [← hy.minpoly_eq_cyclotomic_of_irreducible hir,
        hz.minpoly_eq_cyclotomic_of_irreducible hir, minpoly.aeval])
  exact ⟨g, Units.ext (cyclHat_exponent g _ hg)⟩

lemma surjective_cyclHat : Surjective cyclHat := by
  intro a
  let S (n : ℕ+) := {g | UnitHat.res n (cyclHat g) = UnitHat.res n a}
  have hc (n : ℕ+) : IsClosed (S n) :=
    isClosed_eq ((UnitHat.continuous_res _).comp continuous_cyclHat) continuous_const
  have hm (n m : ℕ+) (d : (n : ℕ) ∣ m) : S m ⊆ S n := by
    intro g (hg : _ = _)
    show _ = _
    rw [← UnitHat.cast_res d, hg, UnitHat.cast_res]
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun n m => ⟨n*m, hm _ _ (dvd_mul_right ..), hm _ _ (dvd_mul_left ..)⟩)
    (fun _ => surjective_cyclHat_res _)
    (fun n => (hc n).isCompact) hc
  exact ⟨g, UnitHat.ext_res fun n _ => Set.mem_iInter.mp hg ⟨n,NeZero.pos n⟩⟩
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Duo -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


variable {B : Type*} [Group B]

structure Duo (χ : B →* UnitHat) where
  ga : GA
  base : B
  eqn : dpos ga = χ base

theorem Duo.ext {B : Type*} [Group B] {χ : B →* UnitHat} {x y : Duo χ}
    (h1 : x.ga = y.ga) (h2 : x.base = y.base) : x = y := by cases x; cases y; congr
theorem Duo.ext_iff {B : Type*} [Group B] {χ : B →* UnitHat} {x y : Duo χ} :
    x = y ↔ x.ga = y.ga ∧ x.base = y.base := ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Duo.ext h.1 h.2⟩


namespace Duo

variable {χ : B →* UnitHat}

instance : One (Duo χ) := ⟨⟨1,1,by simp⟩⟩

instance : Mul (Duo χ) :=
  ⟨fun x y => ⟨x.ga * y.ga, x.base * y.base, by simp [x.eqn,y.eqn]⟩⟩

instance : Inv (Duo χ) :=
  ⟨fun x => ⟨x.ga⁻¹,x.base⁻¹,by simp [x.eqn]⟩⟩

@[simp] lemma one_ga : (1 : Duo χ).ga = 1 := rfl
@[simp] lemma mul_ga (x y : Duo χ) : (x * y).ga = x.ga * y.ga := rfl
@[simp] lemma inv_ga (x : Duo χ) : (x⁻¹).ga = x.ga⁻¹ := rfl

@[simp] lemma one_base : (1 : Duo χ).base = 1 := rfl
@[simp] lemma mul_base (x y : Duo χ) : (x * y).base = x.base * y.base := rfl
@[simp] lemma inv_base (x : Duo χ) : (x⁻¹).base = x.base⁻¹ := rfl

instance : Group (Duo χ) where
  one_mul _ := Duo.ext (one_mul _) (one_mul _)
  mul_one _ := Duo.ext (mul_one _) (mul_one _)
  mul_assoc _ _ _ := Duo.ext (mul_assoc ..) (mul_assoc ..)
  inv_mul_cancel _ := Duo.ext (inv_mul_cancel _) (inv_mul_cancel _)

variable (χ)

def gaHom : Duo χ →* GA where
  toFun := ga
  map_one' := rfl
  map_mul' _ _ := rfl

def baseHom : Duo χ →* B where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma gaHom_apply (x) : gaHom χ x = x.ga := rfl
@[simp] lemma baseHom_apply (x) : baseHom χ x = x.base := rfl


def rat : QG →* Duo χ where
  toFun x := ⟨irat x,1,by simp⟩
  map_one' := Duo.ext (map_one irat) rfl
  map_mul' x y := Duo.ext (map_mul irat x y) (one_mul _).symm

@[simp] lemma rat_ga (x) : (rat χ x).ga = irat x := rfl
@[simp] lemma rat_base (x) : (rat χ x).base = 1 := rfl


def diag : B →* Duo χ where
  toFun b := ⟨ig (KA.diagA (χ b)), b, by simp⟩
  map_one' := by apply Duo.ext <;> simp
  map_mul' _ _ := by apply Duo.ext <;> simp

@[simp] lemma diag_ga (b) : (diag χ b).ga = ig (KA.diagA (χ b)) := rfl
@[simp] lemma diag_base (b) : (diag χ b).base = b := rfl


def incl : dpos.ker →* Duo χ where
  toFun g := ⟨g,1,by rw [map_one]; exact g.property⟩
  map_one' := rfl
  map_mul' _ _ := Duo.ext rfl (one_mul _).symm

@[simp] lemma incl_ga (g) : (incl χ g).ga = g := rfl
@[simp] lemma incl_base (g) : (incl χ g).base = 1 := rfl

variable {χ}

lemma exists_incl {x : Duo χ} (h : x.base = 1) : ∃ g, incl χ g = x :=
  ⟨⟨x.ga,show dpos x.ga = 1 by rw [x.eqn,h,map_one]⟩,Duo.ext rfl h.symm⟩

section

variable {C : Type*} [Group C] {ψ : C →* UnitHat}
variable (f : B →* C) (h : ∀ b, χ b = ψ (f b))

def map (h : ∀ b, χ b = ψ (f b)) : Duo χ →* Duo ψ where
  toFun x := ⟨x.ga,f x.base, x.eqn.trans (h x.base)⟩
  map_one' := Duo.ext rfl (map_one f)
  map_mul' _ _ := Duo.ext rfl (map_mul f _ _)

@[simp] lemma map_ga (x) : (map f h x).ga = x.ga := rfl
@[simp] lemma map_base (x) : (map f h x).base = f x.base := rfl

@[simp] lemma map_diag (b) : map f h (diag χ b) = diag ψ (f b) := by
  apply Duo.ext <;> simp [h]

@[simp] lemma map_rat (x) : map f h (rat χ x) = rat ψ x := Duo.ext rfl (map_one f)

@[simp] lemma map_incl (g) : map f h (incl χ g) = incl ψ g := Duo.ext rfl (map_one f)

lemma map_surjective (s : Function.Surjective f) : Function.Surjective (map f h) := by
  intro x
  obtain ⟨b,r⟩ := s x.base
  exact ⟨⟨x.ga,b,by rw [h,r,x.eqn]⟩,Duo.ext rfl r⟩

end

variable [TopologicalSpace B]

instance : TopologicalSpace (Duo χ) :=
  .induced (fun x => (x.ga,x.base)) inferInstance

lemma inducing : Topology.IsInducing (fun x : Duo χ => (x.ga,x.base)) := ⟨rfl⟩

instance [IsTopologicalGroup B] : IsTopologicalGroup (Duo χ) :=
  inducing.isTopologicalGroup ((gaHom χ).prod (baseHom χ))

lemma continuous_ga : Continuous (ga (χ := χ)) := inducing.continuous.fst

lemma continuous_base : Continuous (base (χ := χ)) := inducing.continuous.snd

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Duo χ} :
    Continuous f ↔ Continuous (fun x => (f x).ga) ∧ Continuous (fun x => (f x).base) :=
  ⟨fun h => ⟨continuous_ga.comp h, continuous_base.comp h⟩,
   fun h => inducing.continuous_iff.mpr (h.1.prodMk h.2)⟩

lemma continuous_diag (h : Continuous χ) : Continuous (diag χ) :=
  continuous_iff.mpr ⟨continuous_ig.comp (KA.continuous_diagA.comp h),continuous_id⟩

lemma continuous_incl : Continuous (incl χ) :=
  continuous_iff.mpr ⟨continuous_subtype_val,continuous_const⟩

end Duo

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Companion -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

def cyclC : Gal(ℂ/ℚ) →* UnitHat := cyclHat.comp resC


abbrev CX := Duo cyclC


abbrev CV := Duo cyclHat

def cxCV : CX →* CV := Duo.map resC (fun _ => rfl)

lemma surjective_cxCV : Function.Surjective cxCV :=
  Duo.map_surjective _ _ surjective_resC

@[simp] lemma cxCV_ga (a : CX) : (cxCV a).ga = a.ga := rfl
@[simp] lemma cxCV_base (a : CX) : (cxCV a).base = resC a.base := rfl
@[simp] lemma cxCV_diag (σ) : cxCV (Duo.diag cyclC σ) = Duo.diag cyclHat (resC σ) :=
  Duo.map_diag ..
@[simp] lemma cxCV_rat (g) : cxCV (Duo.rat cyclC g) = Duo.rat cyclHat g :=
  Duo.map_rat ..
@[simp] lemma cxCV_incl (g) : cxCV (Duo.incl cyclC g) = Duo.incl cyclHat g :=
  Duo.map_incl ..

lemma surjective_cyclC : Function.Surjective cyclC :=
  surjective_cyclHat.comp surjective_resC

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

lemma cyclC_res (n : ℕ) [NeZero n] (σ : Gal(ℂ/ℚ)) :
    UnitHat.res n (cyclC σ) = cyc n σ.toRingEquiv :=
  cyc_unique _ _ (fun _ h => cyclHat_pow_complex σ h)

def breath (a : CX) := a.ga * (ig (KA.diagA (cyclC a.base)))⁻¹

lemma breath_dpos (a : CX) : dpos (breath a) = 1 := by simp [breath, a.eqn]

lemma breath_mul (a b : CX) :
    breath (a*b) = breath a * twistA (cyclC a.base) (breath b) := by
  simp [breath, twistA_eq, mul_assoc]

variable [Weighted]

def companionAux (a : CX) : X →+* X :=
  (beamAct (breath a)).comp (diagAct a.base)

def companionTrue : CX →* (X →+* X) where
  toFun := companionAux
  map_one' := RingHom.ext fun x => by
    simp [companionAux, breath, diagAct_one, beam_one]
  map_mul' a b := RingHom.ext fun x => by
    change beamAct (breath (a*b)) (diagAct (a.base*b.base) x) =
      beamAct (breath a) (diagAct a.base (beamAct (breath b) (diagAct b.base x)))
    rw [diag_beam _ _ (fun n _ => cyclC_res n _) (breath_dpos b),
      breath_mul, diagAct_mul,
      beam_mul (breath_dpos a) ((twistA_dpos ..).trans (breath_dpos b))]

end FieldChart

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic FieldChart

open scoped Classical in
def companion : CX →* (X →+* X) :=
  stopDelta (if _ : Weighted then companionTrue else 1)

instance : MulSemiringAction CX X where
  smul a x := companion a x
  one_smul x := show companion 1 x = x by rw [map_one]; rfl
  mul_smul a b x := show companion (a*b) x = companion a (companion b x) by
    rw [map_mul]; rfl
  smul_zero a := map_zero (companion a)
  smul_one a := map_one (companion a)
  smul_add a := map_add (companion a)
  smul_mul a := map_mul (companion a)

lemma companion_apply (a) (x) : companion a x = a • x := rfl

namespace FieldChart

variable [Weighted]

lemma companion_smul (a : CX) (x : X) :
    a • x = beamAct (breath a) (diagAct a.base x) := by
  rw [← companion_apply, companion, stopDelta_eq, dite_eq_left (inferInstance : Weighted)]
  rfl

lemma companion_diag (σ) (x : X) : Duo.diag cyclC σ • x = diagAct σ x := by
  simp [companion_smul, breath, beam_one]

lemma companion_beam {a : CX} (ha : a.base = 1) (x : X) :
    a • x = beamAct a.ga x := by
  simp [companion_smul, breath, ha, diagAct_one]

lemma companion_rat (g) (x : X) : Duo.rat cyclC g • x = ratAct g x := by
  rw [companion_beam (by rfl), Duo.rat_ga, beam_rat]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Fixed -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


class AdSmooth (X : Type*) [MulAction GA X] : Prop where
  smooth (x : X) : ∀ᶠ g : GA in 𝓝 1, g • x = x

section

variable {X Y : Type*} [MulAction GA X] [MulAction GA Y]

lemma AdSmooth.eventually [AdSmooth X] (x : X) (g : GA) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  have t : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id'.tendsto g).const_mul g⁻¹
  filter_upwards [t.eventually (AdSmooth.smooth x)] with h e
  rwa [mul_smul, inv_smul_eq_iff] at e

lemma AdSmooth.isOpen [AdSmooth X] (x : X) :
    IsOpen (MulAction.stabilizer GA x : Set GA) :=
  Subgroup.isOpen_of_mem_nhds _ (AdSmooth.smooth x)

lemma AdSmooth.of_injective [AdSmooth Y] (f : X → Y)
    (hf : ∀ (g : GA) x, f (g • x) = g • f x) (hi : Function.Injective f) :
    AdSmooth X where
  smooth x := by
    filter_upwards [AdSmooth.smooth (f x)] with g e
    exact hi ((hf g x).trans e)


def Stable (q : Primes) (U : Subgroup (Kq q)) (x : X) : Prop :=
  ∀ k ∈ U, hereK q k • x = x


abbrev Sph (q : Primes) (x : X) : Prop := Stable q ⊤ x



def Fixed (L : Level) (x : X) : Prop :=
  ∀ q, Stable q (L q) x


def Centered (x : X) : Prop :=
  ∀ g ∈ Subgroup.center GA, g • x = x

variable {q : Primes} {U V : Subgroup (Kq q)} {L M : Level} {x : X}

lemma Stable.mono (h : Stable q U x) (v : V ≤ U) : Stable q V x :=
  fun _ hk => h _ (v hk)

lemma Sph.stable (h : Sph q x) (V : Subgroup (Kq q)) : Stable q V x := h.mono le_top

lemma Sph.eq (h : Sph q x) (k : Kq q) : hereK q k • x = x := h _ (Subgroup.mem_top _)

lemma Fixed.mono (h : Fixed L x) (v : M ≤ L) : Fixed M x :=
  fun q => (h q).mono (v q)

lemma Fixed.stable (h : Fixed L x) (q : Primes) : Stable q (L q) x := h q

lemma Fixed.sph (h : Fixed L x) (e : L q = ⊤) : Sph q x :=
  (h q).mono e.ge

lemma fixed_set_iff :
    Fixed (L.set q U) x ↔ Stable q U x ∧ ∀ l, l ≠ q → Stable l (L l) x := by
  constructor
  · intro h
    exact ⟨by simpa using h q, fun l n => by simpa [n] using h l⟩
  · rintro ⟨a,b⟩ l
    rcases eq_or_ne l q with rfl|n
    · simpa
    · simpa [n] using b l n

lemma Fixed.set (h : Fixed L x) (v : Stable q U x) : Fixed (L.set q U) x :=
  fixed_set_iff.mpr ⟨v,fun l _ => h l⟩

lemma Fixed.eq [AdSmooth X] (h : Fixed L x) {g : GA} (hg : g ∈ L.ga) :
    g • x = x := by
  change g ∈ MulAction.stabilizer GA x
  apply GA.mem_of_components (Subgroup.isClosed_of_isOpen _ (AdSmooth.isOpen x))
  intro q
  obtain ⟨k,hk,e⟩ := (Level.mem_ga_iff ..).mp hg q
  rw [← e, hereG_kin]
  exact h q k hk

lemma Fixed.eq_ig [AdSmooth X] (h : Fixed L x) {k : KA} (hk : k ∈ L.ka) :
    ig k • x = x := h.eq ((Level.ig_mem_ga ..).mpr hk)

lemma Fixed.of_eq (h : ∀ g ∈ L.ga, g • x = x) : Fixed L x :=
  fun _ _ hk => h _ ((Level.hereK_mem_ga ..).mpr hk)

lemma Fixed.of_eq_ig (h : ∀ k ∈ L.ka, ig k • x = x) : Fixed L x :=
  Fixed.of_eq (by rintro _ ⟨_,hk,rfl⟩; exact h _ hk)

lemma fixed_iff [AdSmooth X] :
    Fixed L x ↔ ∀ g ∈ L.ga, g • x = x :=
  ⟨fun h _ => h.eq, Fixed.of_eq⟩

lemma exists_fixed_full [AdSmooth X] (x : X) :
    ∃ N, N ≠ 0 ∧ Fixed (Level.full N) x := by
  obtain ⟨N,h,e⟩ := Level.full_basis_ga.eventually_iff.mp (AdSmooth.smooth x)
  exact ⟨N,h,Fixed.of_eq (fun _ hg => e hg)⟩

lemma eventually_sph [AdSmooth X] (x : X) : ∀ᶠ q in cofinite, Sph q x := by
  obtain ⟨N,_,h⟩ := exists_fixed_full x
  exact (Level.good_full N).eventually_top.mono fun _ => h.sph

lemma Stable.eq_hereG (h : Stable q U x) {g : Gq q}
    (hg : g ∈ U.map (kin q)) : hereG q g • x = x := by
  obtain ⟨k,hk,rfl⟩ := hg
  exact h k hk

lemma Stable.sup (hu : Stable q U x) (hv : Stable q V x) :
    Stable q (U ⊔ V) x := by
  change U ⊔ V ≤ (MulAction.stabilizer GA x).comap (hereK q)
  exact sup_le (fun _ => hu _) (fun _ => hv _)

lemma Centered.stable_center (c : Centered x) (q : Primes) :
    Stable q (Subgroup.center _) x :=
  fun _ hk => c _ (hereK_mem_center _ hk)

lemma Fixed.plus (h : Fixed L x) (c : Centered x) : Fixed L.plus x :=
  fun q => (h q).sup (c.stable_center q)

lemma Centered.shift (h : Centered x) (g : GA) : Centered (g • x) := by
  intro z hz
  rw [← mul_smul, ← (Subgroup.mem_center_iff.mp hz g), mul_smul, h z hz]

lemma Stable.map_local (h : Stable q U x)
    (f : X → Y)
    (hf : ∀ k ∈ U, f (hereK q k • x) = hereK q k • f x) :
    Stable q U (f x) := by
  intro k hk
  rw [← hf _ hk, h _ hk]

lemma Stable.map (h : Stable q U x)
    (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t) :
    Stable q U (f x) := h.map_local _ (fun _ _ => hf ..)

lemma Fixed.map (h : Fixed L x)
    (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t) :
    Fixed L (f x) := fun q => (h q).map f hf

lemma Centered.map (h : Centered x)
    (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t) :
    Centered (f x) := by
  intro g hg
  rw [← hf, h _ hg]

lemma stable_map_iff (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t)
    (hi : Function.Injective f) :
    Stable q U (f x) ↔ Stable q U x :=
  ⟨fun h _ hk => hi ((hf ..).trans (h _ hk)), fun h => h.map _ hf⟩

lemma fixed_map_iff (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t)
    (hi : Function.Injective f) :
    Fixed L (f x) ↔ Fixed L x :=
  forall_congr' fun _ => stable_map_iff f hf hi

lemma centered_map_iff (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t)
    (hi : Function.Injective f) :
    Centered (f x) ↔ Centered x :=
  ⟨fun h _ hg => hi ((hf ..).trans (h _ hg)), fun h => h.map _ hf⟩

lemma Stable.shift (h : Stable q U x) (g : GA)
    (hg : ∀ k ∈ V, (evG q g)⁻¹ * kin q k * evG q g ∈ U.map (kin q)) :
    Stable q V (g • x) := by
  intro k hk
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  have e := conjugate_hereG q g⁻¹ (kin q k)
  rw [hereG_kin, map_inv, inv_inv, inv_inv] at e
  rw [e]
  exact h.eq_hereG (hg _ hk)

lemma Stable.shift_of_one (h : Stable q U x) {g : GA} (hg : evG q g = 1) :
    Stable q U (g • x) :=
  h.shift _ (by
    intro k hk
    rw [hg, inv_one, one_mul, mul_one]
    exact ⟨_,hk,rfl⟩)

lemma Stable.away (h : Stable q U x) {l : Primes} (n : q ≠ l) (g : Gq l) :
    Stable q U (hereG l g • x) := h.shift_of_one (evG_hereG_ne n _)

lemma Stable.shift_ig (h : Stable q U x) (a : KA)
    (ha : ∀ k ∈ V, (a q)⁻¹ * k * a q ∈ U) :
    Stable q V (ig a • x) :=
  h.shift _ (fun _ hk => ⟨_,ha _ hk,by simp⟩)

lemma Fixed.shift_ig (h : Fixed L x) (a : KA)
    (ha : ∀ q k, k ∈ M q → (a q)⁻¹ * k * a q ∈ L q) :
    Fixed M (ig a • x) := fun q => (h q).shift_ig a (ha q)

lemma Fixed.shift_full {N : ℕ} (h : Fixed (Level.full N) x) (k : KA) :
    Fixed (Level.full N) (ig k • x) := by
  apply h.shift_ig
  intro q u hu
  simpa [Level.full] using (inferInstance : (ball q (N.factorization q.val)).Normal).conj_mem u hu (k q)⁻¹

lemma Fixed.set_shift (h : Fixed L x) (g : Gq q)
    (v : Stable q U (hereG q g • x)) :
    Fixed (L.set q U) (hereG q g • x) :=
  fixed_set_iff.mpr ⟨v,fun l n => (h l).away n g⟩

end

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]


section

variable {q : Primes} {U : Subgroup (Kq q)} {x y : X}

lemma Stable.zero : Stable q U (0 : X) :=
  fun _ _ => smul_zero _

lemma Stable.add (hx : Stable q U x) (hy : Stable q U y) : Stable q U (x + y) :=
  fun _ hg => by rw [smul_add, hx _ hg, hy _ hg]

lemma Stable.neg (h : Stable q U x) : Stable q U (-x) :=
  fun _ hg => by rw [smul_neg, h _ hg]

lemma Stable.sub (hx : Stable q U x) (hy : Stable q U y) : Stable q U (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def stableGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
          (q : Primes) (U : Subgroup (Kq q)) :
          AddSubgroup X where
        carrier := {x | Stable q U x}
        zero_mem' := Stable.zero
  /- -/ add_mem' := Stable.add
        neg_mem' := Stable.neg

lemma Stable.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Stable q U (f i)) :
    Stable q U (∑ i ∈ s, f i) :=
  (stableGroup X q U).sum_mem h

lemma Stable.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, Stable q U (f i)) :
    Stable q U (∑ i, f i) :=
  Stable.sum (fun i _ => h i)

lemma Stable.smul {R : Type*} [SMul R X] [SMulCommClass GA R X]
    (h : Stable q U x) (r : R) : Stable q U (r • x) :=
  fun _ hg => by rw [smul_comm _ r, h _ hg]

def stableSpace (R : Type*) [Semiring R]
          (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
          [Module R X] [SMulCommClass GA R X]
          (q : Primes) (U : Subgroup (Kq q)) :
          Submodule R X where
        carrier := {x | Stable q U x}
        zero_mem' := Stable.zero
  /- -/ add_mem' := Stable.add
        smul_mem' r _ h := Stable.smul h r

lemma mem_stableSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ stableSpace R X q U ↔ Stable q U x := Iff.rfl

end

section

variable {x y : X}

lemma Centered.zero : Centered (0 : X) :=
  fun _ _ => smul_zero _

lemma Centered.add (hx : Centered x) (hy : Centered y) : Centered (x + y) :=
  fun _ hg => by rw [smul_add, hx _ hg, hy _ hg]

lemma Centered.neg (h : Centered x) : Centered (-x) :=
  fun _ hg => by rw [smul_neg, h _ hg]

lemma Centered.sub (hx : Centered x) (hy : Centered y) : Centered (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def centeredGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X] :
          AddSubgroup X where
        carrier := {x | Centered x}
        zero_mem' := Centered.zero
  /- -/ add_mem' := Centered.add
        neg_mem' := Centered.neg

lemma Centered.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Centered (f i)) :
    Centered (∑ i ∈ s, f i) :=
  (centeredGroup X).sum_mem h

lemma Centered.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, Centered (f i)) :
    Centered (∑ i, f i) :=
  Centered.sum (fun i _ => h i)

lemma Centered.smul {R : Type*} [SMul R X] [SMulCommClass GA R X]
    (h : Centered x) (r : R) : Centered (r • x) :=
  fun _ hg => by rw [smul_comm _ r, h _ hg]

def centeredSpace (R : Type*) [Semiring R]
          (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
          [Module R X] [SMulCommClass GA R X] :
          Submodule R X where
        carrier := {x | Centered x}
        zero_mem' := Centered.zero
  /- -/ add_mem' := Centered.add
        smul_mem' r _ h := Centered.smul h r

lemma mem_centeredSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ centeredSpace R X ↔ Centered x := Iff.rfl

end

section

variable {L : Level} {x y : X}

lemma Fixed.zero : Fixed L (0 : X) :=
  fun _ => Stable.zero

lemma Fixed.add (hx : Fixed L x) (hy : Fixed L y) : Fixed L (x + y) :=
  fun q => (hx q).add (hy q)

lemma Fixed.neg (h : Fixed L x) : Fixed L (-x) :=
  fun q => (h q).neg

lemma Fixed.sub (hx : Fixed L x) (hy : Fixed L y) : Fixed L (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def fixedGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
          (L : Level) :
          AddSubgroup X where
        carrier := {x | Fixed L x}
        zero_mem' := Fixed.zero
  /- -/ add_mem' := Fixed.add
        neg_mem' := Fixed.neg

lemma Fixed.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Fixed L (f i)) :
    Fixed L (∑ i ∈ s, f i) :=
  (fixedGroup X L).sum_mem h

lemma Fixed.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, Fixed L (f i)) :
    Fixed L (∑ i, f i) :=
  Fixed.sum (fun i _ => h i)

lemma Fixed.smul {R : Type*} [SMul R X] [SMulCommClass GA R X]
    (h : Fixed L x) (r : R) : Fixed L (r • x) :=
  fun q => (h q).smul r

def fixedSpace (R : Type*) [Semiring R]
          (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
          [Module R X] [SMulCommClass GA R X]
          (L : Level) :
          Submodule R X where
        carrier := {x | Fixed L x}
        zero_mem' := Fixed.zero
  /- -/ add_mem' := Fixed.add
        smul_mem' r _ h := Fixed.smul h r

lemma mem_fixedSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ fixedSpace R X L ↔ Fixed L x := Iff.rfl

end

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Sect -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


structure Sect (X : Type*) [MulAction QG X] where
  toFun : GA → X
  equivariance : ∀ γ g, toFun (irat γ * g) = γ • toFun g
  smooth : ∀ᶠ u in 𝓝 1, ∀ g, toFun (g * u) = toFun g

namespace Sect

section

variable {X Y : Type*} [MulAction QG X] [MulAction QG Y]

instance : FunLike (Sect X) GA X where
  coe := toFun
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    cases h; rfl

@[simp] lemma toFun_eq_coe (s : Sect X) : s.toFun = s := rfl

@[simp] lemma mk_apply (f : GA → X) (e s) (g : GA) :
    (⟨f,e,s⟩ : Sect X) g = f g := rfl

lemma ext {s t : Sect X} (h : ∀ g, s g = t g) : s = t := DFunLike.ext _ _ h

lemma equiv (s : Sect X) (γ : QG) (g : GA) :
    s (irat γ * g) = γ • s g := s.equivariance γ g


def shift (a : GA) (s : Sect X) : Sect X where
  toFun g := s (g*a)
  equivariance γ g := by rw [mul_assoc, equiv]
  smooth := by
    have t : Tendsto (fun u => a⁻¹ * u * a) (𝓝 1) (𝓝 1) := by
      simpa using ((continuous_id'.tendsto (1 : GA)).const_mul a⁻¹).mul_const a
    filter_upwards [t.eventually s.smooth] with u h
    intro g
    simpa [mul_assoc] using h (g*a)

instance : MulAction GA (Sect X) where
  smul := shift
  one_smul s := Sect.ext fun g => congrArg s (mul_one g)
  mul_smul a b s := Sect.ext fun g => congrArg s (mul_assoc g a b).symm

@[simp] lemma shift_apply (a : GA) (s : Sect X) (g : GA) :
    (a • s) g = s (g * a) := rfl

instance : AdSmooth (Sect X) where
  smooth s := s.smooth.mono fun _ h => Sect.ext h

lemma locally (s : Sect X) (g : GA) : ∀ᶠ a in 𝓝 g, s a = s g := by
  filter_upwards [AdSmooth.eventually s g] with a h
  simpa using DFunLike.congr_fun h 1

lemma fixed_iff (s : Sect X) (L : Level) :
    Fixed L s ↔ ∀ u ∈ L.ga, ∀ g, s (g * u) = s g :=
  ⟨fun h _ hu g => DFunLike.congr_fun (h.eq hu) g,
    fun h => Fixed.of_eq fun u hu => Sect.ext (h u hu)⟩

def map (f : X → Y) (h : ∀ (γ : QG) x, f (γ • x) = γ • f x)
    (s : Sect X) : Sect Y where
  toFun g := f (s g)
  equivariance _ _ := by rw [equiv,h]
  smooth := s.smooth.mono fun _ e g => congrArg _ (e g)

@[simp] lemma map_apply (f : X → Y) (h) (s : Sect X) (g) :
    map f h s g = f (s g) := rfl

lemma map_shift (f : X → Y) (h) (a : GA) (s : Sect X) :
    map f h (a • s) = a • map f h s := rfl

def map₂ (f : X → X → X)
    (h : ∀ (γ : QG) x y, f (γ • x) (γ • y) = γ • f x y)
    (s t : Sect X) : Sect X where
  toFun g := f (s g) (t g)
  equivariance _ _ := by rw [equiv,equiv,h]
  smooth := (s.smooth.and t.smooth).mono fun _ e g =>
    congrArg₂ _ (e.1 g) (e.2 g)

end

variable {X Y : Type*} [AddCommGroup X] [DistribMulAction QG X]
  [AddCommGroup Y] [DistribMulAction QG Y]

instance : Zero (Sect X) :=
  ⟨⟨fun _ => 0, by simp, by simp⟩⟩

instance : Add (Sect X) := ⟨map₂ (· + ·) (by simp)⟩
instance : Neg (Sect X) := ⟨map (- ·) (by simp)⟩
instance : Sub (Sect X) := ⟨map₂ (· - ·) (by simp [smul_sub])⟩

instance {R : Type*} [Semiring R] [Module R X] [SMulCommClass QG R X] :
    SMul R (Sect X) :=
  ⟨fun r => map (r • ·) (fun _ _ => (smul_comm _ r _).symm)⟩

instance : AddCommGroup (Sect X) :=
  Function.Injective.addCommGroup (fun s : Sect X => ⇑s) DFunLike.coe_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : DistribMulAction GA (Sect X) where
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] lemma zero_apply (g : GA) : (0 : Sect X) g = 0 := rfl
@[simp] lemma add_apply (s t : Sect X) (g) : (s+t) g = s g + t g := rfl
@[simp] lemma neg_apply (s : Sect X) (g) : (-s) g = -s g := rfl
@[simp] lemma sub_apply (s t : Sect X) (g) : (s-t) g = s g - t g := rfl

def eval (g : GA) : Sect X →+ X where
  toFun s := s g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Sect X) (g : GA) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (eval g) f s

variable (R : Type*) [Semiring R] [Module R X] [SMulCommClass QG R X]

instance : Module R (Sect X) where
        one_smul _ := Sect.ext fun _ => one_smul R _
        mul_smul _ _ _ := Sect.ext fun _ => mul_smul ..
        smul_zero _ := Sect.ext fun _ => smul_zero _
        smul_add _ _ _ := Sect.ext fun _ => smul_add ..
  /- -/ add_smul _ _ _ := Sect.ext fun _ => add_smul ..
        zero_smul _ := Sect.ext fun _ => zero_smul R _

instance : SMulCommClass GA R (Sect X) where
  smul_comm _ _ _ := rfl

def evalL (g : GA) : Sect X →ₗ[R] X where
  toFun s := s g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalL_apply (g : GA) (s : Sect X) : evalL R g s = s g := rfl

variable {R}

@[simp] lemma smul_apply (r : R) (s : Sect X) (g) :
    (r • s) g = r • s g := rfl

variable [Module R Y] [SMulCommClass QG R Y]

def mapL (f : X →ₗ[R] Y) (h : ∀ (γ : QG) x, f (γ • x) = γ • f x) :
    Sect X →ₗ[R] Sect Y where
  toFun := map f h
  map_add' _ _ := Sect.ext fun _ => map_add f _ _
  map_smul' _ _ := Sect.ext fun _ => map_smul f _ _

@[simp] lemma mapL_apply (f : X →ₗ[R] Y) (h) (s : Sect X) (g) :
    mapL f h s g = f (s g) := rfl

lemma mapL_shift (f : X →ₗ[R] Y) (h) (a : GA) (s : Sect X) :
    mapL f h (a • s) = a • mapL f h s := rfl

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Components -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


section

variable {X : Type*} [MulAction QG X] {L : Level} {s t : Sect X}

lemma Fixed.sect {u : GA} (h : Fixed L s) (m : u ∈ L.ga) (g : GA) :
    s (g * u) = s g :=
  DFunLike.congr_fun (h.eq m) g

lemma Fixed.stabilizer (h : Fixed L s) (g : GA) (γ : QG)
    (m : g⁻¹ * irat γ * g ∈ L.ga) : γ • s g = s g := by
  simpa [mul_assoc, Sect.equiv] using h.sect m g

lemma Fixed.at_k {N : ℕ} (h : Fixed (Level.full N) s)
    (k : KA) (γ : QG) (m : γ ∈ GammaQ N) :
    γ • s (ig k) = s (ig k) :=
  h.stabilizer _ _ ((mem_GammaQ_iff_conj ..).mp m)

lemma Fixed.of_res {N : ℕ} [NeZero N] (h : Fixed (Level.full N) s)
    {k j : KA} (e : KA.res N k = KA.res N j) :
    s (ig k) = s (ig j) := by
  have m : ig (j⁻¹ * k) ∈ (Level.full N).ga := by
    rw [Level.ig_mem_ga, Level.mem_full, map_mul, map_inv, e, inv_mul_cancel]
  simpa using h.sect m (ig j)

lemma Sect.ext_ka (h : ∀ k, s (ig k) = t (ig k)) : s = t :=
  Sect.ext fun g => by
    obtain ⟨x,k,rfl⟩ := factor_irat_ig g
    rw [Sect.equiv,Sect.equiv,h]

lemma Sect.finite_range_ig (s : Sect X) : (Set.range (fun k => s (ig k))).Finite := by
  obtain ⟨N,e,h⟩ := exists_fixed_full s
  have : NeZero N := ⟨e⟩
  choose k hk using KA.res_surjective N
  refine (Set.finite_range (fun x => s (ig (k x)))).subset ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨_, h.of_res (hk (KA.res N j))⟩

variable {ι : Type*}

def Cover (L : Level) (r : ι → GA) : Prop :=
  ∀ g, ∃ i x, ∃ u ∈ L.ga, irat x * r i * u = g

lemma Cover.ext {r : ι → GA} (c : Cover L r)
    (hs : Fixed L s) (ht : Fixed L t) (e : ∀ i, s (r i) = t (r i)) :
    s = t := by
  apply Sect.ext
  intro g
  obtain ⟨i,x,u,m,rfl⟩ := c g
  rw [hs.sect m, ht.sect m, Sect.equiv, Sect.equiv, e]

lemma Cover.exists_sect {r : ι → GA} (c : Cover L r)
    (good : L.Good) (f : ι → X)
    (compat : ∀ i j x, (r i)⁻¹ * irat x * r j ∈ L.ga → x • f j = f i) :
    ∃ s : Sect X, Fixed L s ∧ ∀ i, s (r i) = f i := by
  choose I a v m e using c
  let F g := a g • f (I g)
  have law (g) (i) (x) (u) (hu : u ∈ L.ga) (eqn : irat x * r i * u = g) :
      F g = x • f i := by
    unfold F
    rw [← inv_smul_eq_iff, ← mul_smul]
    apply compat
    have h : (r i)⁻¹ * irat (x⁻¹ * a g) * r (I g) = u * (v g)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, map_mul, map_inv]
      simpa only [mul_assoc, inv_mul_eq_iff_eq_mul] using (e g).trans eqn.symm
    rw [h]
    exact L.ga.mul_mem hu (L.ga.inv_mem (m g))
  have eqv (γ : QG) (g) : F (irat γ * g) = γ • F g := by
    simpa only [F,mul_smul] using law (irat γ * g) (I g) (γ * a g) _ (m g)
      (by rw [map_mul, mul_assoc _ _ (r _), mul_assoc, e])
  have fix (u) (hu : u ∈ L.ga) (g) : F (g * u) = F g :=
    law _ (I g) (a g) _ (L.ga.mul_mem (m g) hu) (by rw [← mul_assoc,e])
  let S : Sect X := ⟨F,eqv,
    mem_of_superset (good.isOpen_ga.mem_nhds (Subgroup.one_mem _)) (fun _ m => fix _ m)⟩
  exact ⟨S,(S.fixed_iff L).mpr fix,fun i =>
    show F (r i) = _ by simpa using law (r i) i 1 1 (Subgroup.one_mem _) (by simp)⟩

end

section

variable (N : ℕ) [NeZero N]

def UnitHat.lift (u : (ZMod N)ˣ) : UnitHat := (UnitHat.res_surjective N u).choose

@[simp] lemma UnitHat.res_lift (u : (ZMod N)ˣ) :
    UnitHat.res N (UnitHat.lift N u) = u := (UnitHat.res_surjective N u).choose_spec


def compRep (u : (ZMod N)ˣ) : KA := KA.diagA (UnitHat.lift N u)


def compNo : GA →* (ZMod N)ˣ := (UnitHat.res N).comp dpos

lemma continuous_compNo : Continuous (compNo N) := (UnitHat.continuous_res N).comp continuous_dpos

@[simp] lemma compNo_irat (x : QG) : compNo N (irat x) = 1 := by simp [compNo]

lemma compNo_ig (k : KA) : compNo N (ig k) = (KA.res N k).det := by simp [compNo]

lemma compNo_full {g : GA} (h : g ∈ (Level.full N).ga) : compNo N g = 1 := by
  obtain ⟨k,m,rfl⟩ := h
  rw [compNo_ig, (Level.mem_full ..).mp m, map_one]

@[simp] lemma res_compRep (u : (ZMod N)ˣ) :
    KA.res N (compRep N u) = GL2.diagA u := by simp [compRep]

@[simp] lemma compNo_compRep (u : (ZMod N)ˣ) :
    compNo N (ig (compRep N u)) = u := by rw [compNo_ig, res_compRep, GL2.det_diagA]

lemma factor_of_compNo (g : GA) (r : KA) (e : compNo N (ig r) = compNo N g) :
    ∃ x, ∃ u ∈ (Level.full N).ga, irat x * ig r * u = g := by
  rw [compNo_ig] at e
  obtain ⟨x,k,hk,h⟩ := factor_irat_res g _ e
  have m : r⁻¹ * k ∈ (Level.full N).ka := by
    rw [Level.mem_full,map_mul,map_inv,hk,inv_mul_cancel]
  exact ⟨x,ig (r⁻¹ * k),⟨_,m,rfl⟩,by rwa [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]⟩

lemma cover_comp : Cover (Level.full N) (fun u => ig (compRep N u)) :=
  fun g => ⟨_,factor_of_compNo N g _ (compNo_compRep ..)⟩

lemma exists_sect_comp {X : Type*} [MulAction QG X] (f : (ZMod N)ˣ → X)
    (h : ∀ i x, x ∈ GammaQ N → x • f i = f i) :
    ∃ s : Sect X, Fixed (Level.full N) s ∧ ∀ i, s (ig (compRep N i)) = f i := by
  apply (cover_comp N).exists_sect (Level.good_full N)
  intro i j x m
  have : j = i := by simpa [inv_mul_eq_iff_eq_mul] using compNo_full N m
  subst j
  exact h i x ((mem_GammaQ_iff_conj ..).mpr m)

end

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.SectAct -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Sect

variable {B : Type*} [Group B]

section

variable (χ : B →* UnitHat) (X : Type*) [MulAction QG X] [MulAction (Duo χ) X]


structure Linked : Prop where
  rat : ∀ γ (x : X), Duo.rat χ γ • x = γ • x
  base_one : ∀ (a : Duo χ), a.base = 1 → ∀ (s : Sect X) g,
    s (a.ga * g) = a • s g

end


def ratKer : QG →* dpos.ker := irat.codRestrict dpos.ker dpos_irat

lemma dense_ratKer : DenseRange ratKer := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  exact (mem_closure_irat x.val).mpr x.property

section

variable {χ : B →* UnitHat} {X : Type*} [MulAction QG X] [MulAction (Duo χ) X]

lemma linked_of_kernel
    (rat : ∀ γ (x : X), Duo.rat χ γ • x = γ • x)
    (h : ∀ x : X, ∀ᶠ k in 𝓝 1, Duo.incl χ k • x = x) :
    Linked χ X := by
  refine ⟨rat, ?_⟩
  intro a ha s g
  obtain ⟨k,rfl⟩ := Duo.exists_incl ha
  have t : Tendsto (fun j => k⁻¹ * j) (𝓝 k) (𝓝 1) := by
    simpa using (continuous_id'.tendsto k).const_mul k⁻¹
  have u := (continuous_subtype_val.tendsto k).mul_const g
  obtain ⟨_,⟨e,f⟩,γ,rfl⟩ := mem_closure_iff_nhds.mp (dense_ratKer k) _
    ((t.eventually (h (s g))).and (u.eventually (s.locally _)))
  have e' : Duo.incl χ (ratKer γ) • s g = Duo.incl χ k • s g := by
    simpa [mul_smul,inv_smul_eq_iff] using e
  rw [Duo.incl_ga, ← e']
  change _ = Duo.rat χ γ • s g
  rw [rat, ← s.equiv]
  exact f.symm

lemma linked_of_smooth [TopologicalSpace B]
    (rat : ∀ γ (x : X), Duo.rat χ γ • x = γ • x)
    (h : ∀ x : X, ∀ᶠ a : Duo χ in 𝓝 1, a • x = x) :
    Linked χ X := by
  apply linked_of_kernel rat
  intro x
  have t : Tendsto (Duo.incl χ) (𝓝 1) (𝓝 1) := by
    simpa using (Duo.continuous_incl (χ := χ)).tendsto 1
  exact t.eventually (h x)

lemma Linked.congr (h : Linked χ X) {a b : Duo χ} (e : a.base = b.base)
    (s : Sect X) (g : GA) :
    a • s (a.ga⁻¹ * g) = b • s (b.ga⁻¹ * g) := by
  rw [← inv_smul_eq_iff, ← mul_smul, ← h.base_one (b⁻¹ * a) (by simp [e])]
  simp

def pull (h : Linked χ X) (a : Duo χ) (s : Sect X) : Sect X where
  toFun g := a • s (a.ga⁻¹ * g)
  smooth := s.smooth.mono (by
    intro u hu g
    rw [← mul_assoc]
    exact congrArg (a • ·) (hu _))
  equivariance γ g := by
    have e : a.base = (Duo.rat χ γ * a).base := by simp
    rw [h.congr e, mul_smul, h.rat, Duo.mul_ga, Duo.rat_ga]
    simp [mul_assoc]

end

variable (R : Type*) [Semiring R] (χ : B →* UnitHat) (X : Type*)
    [AddCommGroup X] [DistribMulAction QG X] [DistribMulAction (Duo χ) X]
    [Module R X] [SMulCommClass QG R X] [SMulCommClass (Duo χ) R X]

def pullL (h : Linked χ X) (a : Duo χ) : Module.End R (Sect X) where
  toFun := pull h a
  map_add' _ _ := Sect.ext fun _ => smul_add a _ _
  map_smul' r _ := Sect.ext fun _ => smul_comm a r _

lemma pullL_apply (h : Linked χ X) (a : Duo χ) (s : Sect X) (g : GA) :
    pullL R χ X h a s g = a • s (a.ga⁻¹ * g) := rfl

def pullHom (h : Linked χ X) : Duo χ →* Module.End R (Sect X) where
  toFun := pullL R χ X h
  map_one' := LinearMap.ext fun s => Sect.ext fun g => by simp [pullL_apply]
  map_mul' _ _ := LinearMap.ext fun s => Sect.ext fun g => by
    simp [pullL_apply,mul_smul,mul_assoc]

open scoped Classical in

def act : B →* Module.End R (Sect X) :=
  if h : Linked χ X then (pullHom R χ X h).comp (Duo.diag χ) else 1

lemma act_shift (b : B) (g : GA) (s : Sect X) :
    act R χ X b (g • s) = g • act R χ X b s := by
  unfold act
  split
  · next h =>
      apply Sect.ext
      intro k
      simp [pullHom,pullL_apply,mul_assoc]
  · rfl

variable {χ X}

lemma act_apply (h : Linked χ X) (a : Duo χ) (s : Sect X) (g : GA) :
    act R χ X a.base s g = a • s (a.ga⁻¹ * g) := by
  rw [act,dite_eq_left h]
  exact h.congr (Duo.diag_base χ a.base) s g

lemma act_mul_apply (h : Linked χ X) (a : Duo χ) (s : Sect X) (g : GA) :
    act R χ X a.base s (a.ga * g) = a • s g := by
  rw [act_apply R h, inv_mul_cancel_left]

variable [TopologicalSpace B]

lemma act_smooth (c : Continuous χ)
    (h : ∀ x : X, ∀ᶠ a : Duo χ in 𝓝 1, a • x = x) (s : Sect X) :
    ∀ᶠ b in 𝓝 1, act R χ X b s = s := by
  by_cases link : Linked χ X
  swap
  · rw [act,dite_eq_right link]
    exact Eventually.of_forall fun _ => rfl
  have t : Tendsto (Duo.diag χ) (𝓝 1) (𝓝 1) := by
    simpa using (Duo.continuous_diag c).tendsto 1
  have e (g : GA) : ∀ᶠ b in 𝓝 1, act R χ X b s g = s g := by
    have v : Tendsto (fun b => (Duo.diag χ b).ga⁻¹ * g) (𝓝 1) (𝓝 g) := by
      simpa [Function.comp_def] using (((Duo.continuous_ga.tendsto 1).comp t).inv.mul_const g)
    filter_upwards [t.eventually (h (s g)), v.eventually (s.locally g)] with b hb hg
    exact (act_apply R link (Duo.diag χ b) s g).trans (by rwa [hg])
  obtain ⟨N,hN,f⟩ := exists_fixed_full s
  have : NeZero N := ⟨hN⟩
  filter_upwards [eventually_all.mpr fun i => e (ig (compRep N i))] with b hb
  exact (cover_comp N).ext (f.map _ (act_shift R χ X b)) f hb

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

