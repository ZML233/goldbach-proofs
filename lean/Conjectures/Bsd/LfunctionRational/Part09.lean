import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part05
import Conjectures.Bsd.LfunctionRational.Part08
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Actions -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

variable {p : Primes}


def Respects (A : CV →* AddMonoid.End (V p)) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃w : V p⦄ ⦃f : X⦄, Rep n w f → ∀ a : CX,
    Rep n (A (cxCV a) w) (a • f)

def companionV (p : Primes) : CV →* AddMonoid.End (V p) :=
  Classical.epsilon Respects

instance : DistribMulAction CV (V p) :=
  .compHom _ (companionV p)

lemma companionV_apply (a) (w) : companionV p a w = a • w := rfl

instance : SMulCommClass CV ℤ_[p] (V p) :=
  ⟨fun a r w => Primary.map_smul (companionV p a) r (V.torsion w)⟩

instance : DistribMulAction QG (V p) :=
  .compHom _ (Duo.rat cyclHat)

lemma rat_smul (g : QG) (w : V p) : Duo.rat cyclHat g • w = g • w := rfl

instance : SMulCommClass QG ℤ_[p] (V p) :=
  ⟨fun g r w => smul_comm (Duo.rat cyclHat g) r w⟩


def viaGalois (p : Primes) : GQ →* Module.End ℤ_[p] (Sect (V p)) :=
  Sect.act ℤ_[p] cyclHat (V p)

instance : DistribMulAction GQ (Sect (V p)) :=
  .compHom _ (viaGalois p)

lemma viaGalois_apply (σ) (s) : viaGalois p σ s = σ • s := rfl

instance : SMulCommClass GQ ℤ_[p] (Sect (V p)) :=
  ⟨fun σ r s => map_smul (viaGalois p σ) r s⟩

instance : SMulCommClass GQ GA (Sect (V p)) :=
  ⟨Sect.act_shift ℤ_[p] cyclHat (V p)⟩

instance : SMulCommClass GA GQ (Sect (V p)) := .symm ..

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Generic -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic


def cycConst : Subfield ℂ :=
  Subfield.closure {x | ∃ n : ℕ, n ≠ 0 ∧ x ^ n = 1}


def Xcyc : Subfield X := based cycConst

class Generic : Prop where
  curve [DecidableEq Xcyc] :
    ∃ E : WeierstrassCurve Xcyc, ∃ _ : E.IsElliptic,
      E.IsShortNF ∧ Transcendental ℚ E.j ∧
      ∀ n : ℕ, n ≠ 0 →
        ∃ P : ZMod n × ZMod n →+ E.toAffine.Point, Function.Injective P

lemma mem_cyc_of_pow_eq_one {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    x ∈ cycConst := Subfield.subset_closure ⟨n, hn, hx⟩

lemma alg_cyc {x : ℂ} (hx : x ∈ cycConst) : IsAlgebraic ℚ x := by
  have h : cycConst ≤ (algebraicClosure ℚ ℂ).toSubfield := by
    apply Subfield.closure_le.mpr
    rintro z ⟨n, hn, hz⟩
    exact mem_algebraicClosure_iff.mpr
      (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (by rw [hz]; exact isAlgebraic_one))
  exact mem_algebraicClosure_iff.mp (h hx)

lemma Xcyc_not_const {f : Xcyc} (hf : Transcendental ℚ f) :
    (f : X) ∉ Set.range constX := by
  rintro ⟨c, hc⟩
  have hm : constX c ∈ based cycConst := hc.symm ▸ f.prop
  have ha : IsAlgebraic ℚ (constX c) := IsAlgebraic.algHom
    (IsScalarTower.toAlgHom ℚ ℂ X) (alg_cyc (constX_mem_based.mp hm))
  let i := IsScalarTower.toAlgHom ℚ Xcyc X
  exact hf ((isAlgebraic_algHom_iff i i.injective).mp (show IsAlgebraic ℚ (f : X) from hc ▸ ha))

lemma Xcyc_root (n : ℕ) (hn : n ≠ 0) : ∃ z : Xcyc, IsPrimitiveRoot z n := by
  have h := Complex.isPrimitiveRoot_exp n hn
  refine ⟨⟨_, constX_mem_based.mpr (mem_cyc_of_pow_eq_one hn h.pow_eq_one)⟩,
    (IsPrimitiveRoot.map_iff_of_injective Xcyc.subtype.injective).mp ?_⟩
  exact h.map_of_injective constX.injective

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Coast -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open FieldChart OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {x : X} {N : ℕ} [NeZero N] {a : CX} {K : Subfield ℂ}

section
variable [Weighted]

lemma smul_constX (a : CX) (c : ℂ) : a • constX c = constX (a.base c) := by
  rw [companion_smul, diagAct_const]
  have := toward_ne (breath_dpos a)
  obtain ⟨g,h⟩ := (beam_limit (breath_dpos a) (constX (a.base c))).exists
  rw [← h, ratAct_const]

lemma scalar_X (u : ℚˣ) (x : X) : Duo.rat cyclC (QG.scalar u) • x = x := by
  rw [companion_rat, ratAct_scalar]

lemma based_iff : x ∈ based K ↔
    ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → Duo.diag cyclC σ • x = x := by
  simp only [companion_diag]
  exact ⟨fun hx _ hσ => diagAct_fixed hx hσ, based_of_fixed⟩


omit [Weighted] in
lemma cyclC_res_fixed (ha : a.ga ∈ (Level.full N).ga) :
    UnitHat.res N (cyclC a.base) = 1 := by
  obtain ⟨k,hk,he⟩ := ha
  rw [← a.eqn, ← he, dpos_ig, ← KA.det_res, (Level.mem_full ..).mp hk, map_one]

lemma smul_eq_diag (hx : x ∈ full N) (ha : a.ga ∈ (Level.full N).ga) :
    a • x = Duo.diag cyclC a.base • x := by
  have h : breath a ∈ (Level.full N).ga := by
    refine mul_mem ha (inv_mem ?_)
    rw [Level.ig_mem_ga, Level.mem_full, KA.res_diagA, cyclC_res_fixed ha, map_one]
  rw [companion_diag, companion_smul, beam_fixed (breath_dpos a) (diagAct_full hx _) h]

lemma fiber_fixed (hx : x ∈ fiber N K) (ha : a.ga ∈ (Level.full N).ga)
    (h : ∀ c ∈ K, a.base c = c) : a • x = x :=
  (smul_eq_diag hx.1 ha).trans ((based_iff.mp hx.2) _ h)

lemma full_fixed (hx : x ∈ full N) (ha : a.ga ∈ (Level.full N).ga)
    (h : a.base = 1) : a • x = x := by
  rw [smul_eq_diag hx ha, h, map_one, one_smul]

lemma full_iff : x ∈ full N ↔
    ∀ a : CX, a.ga ∈ (Level.full N).ga → a.base = 1 → a • x = x :=
  ⟨fun hx _ => full_fixed hx, fun h => full_of_fixed fun g hg =>
    (companion_rat g x).symm.trans (h _ hg rfl)⟩

lemma smul_model (N : ℕ) [NeZero N] (ha : a.ga ∈ Set.range ig) :
    ∃ γ : SG, ∀ x ∈ full N, a • x = sgAct γ (diagAct a.base x) := by
  have hb : breath a ∈ ig.range := ig.range.mul_mem ha (ig.range.inv_mem ⟨_, rfl⟩)
  obtain ⟨k,hk⟩ := hb
  have hd : KA.det k = 1 := by rw [← dpos_ig, hk, breath_dpos]
  obtain ⟨γ,hγ⟩ := exists_sgK_res hd N
  exact ⟨γ, fun y hy => by
    rw [companion_smul, ← hk, beam_sg hd (diagAct_full hy _) hγ]⟩

omit [NeZero N] in
lemma smul_full (ha : a.ga ∈ Set.range ig) (hx : x ∈ full N) :
    a • x ∈ full N := by
  by_cases hn : N = 0
  · simp [hn, full_zero]
  have : NeZero N := ⟨hn⟩
  obtain ⟨γ,hγ⟩ := smul_model N ha
  rw [hγ x hx]
  exact sgAct_full (diagAct_full hx _) _

lemma smul_fiber (hr : HasRoots K N)
    (ha : a.ga ∈ Set.range ig) (h : ∀ c ∈ K, a.base c ∈ K) (hx : x ∈ fiber N K) :
    a • x ∈ fiber N K := by
  obtain ⟨γ,hγ⟩ := smul_model N ha
  rw [hγ x hx.1]
  exact sgAct_fiber hr ⟨diagAct_full hx.1 _, diagAct_based hx.2 h⟩ γ

end

open Filter Topology

lemma near_full (N : ℕ) :
    ∀ᶠ a : CX in comap Duo.ga (𝓝 1), a.ga ∈ (Level.full N).ga :=
  mem_comap.mpr ⟨_, (Level.good_full N).isOpen_ga.mem_nhds (one_mem _), le_rfl⟩

lemma near_cycl {c : ℂ} (hc : c ∈ cycConst) :
    ∀ᶠ a : CX in comap Duo.ga (𝓝 1), a.base c = c := by
  induction hc using Subfield.closure_induction with
  | mem c hc =>
    obtain ⟨n,hn,hc⟩ := hc
    have : NeZero n := ⟨hn⟩
    filter_upwards [near_full n] with a ha
    rw [cyclHat_pow_complex a.base hc]
    change c ^ (UnitHat.res n (cyclC a.base) : ZMod n).val = c
    rw [cyclC_res_fixed ha, Units.val_one, ← Nat.cast_one, root_nat hc, pow_one]
  | one => exact Eventually.of_forall fun _ => map_one _
  | add c d _ _ h k | mul c d _ _ h k =>
    filter_upwards [h,k] with a hc hd
    simp [hc, hd]
  | neg c _ h | inv c _ h =>
    filter_upwards [h] with a hc
    simp [hc]

lemma fixed_closure {s : Set ℂ} {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ s, σ c = c) :
    ∀ c ∈ Subfield.closure s, σ c = c :=
  have e : Subfield.closure s ≤ σ.toRingEquiv.toRingHom.eqLocusField (.id ℂ) :=
    Subfield.closure_le.mpr (fun _ hc => h _ hc)
  fun _ hc => e hc

variable [Weighted]

lemma Xcyc_smooth (hx : x ∈ Xcyc) :
    ∃ n, 0 < n ∧ ∀ a : CX, a.ga ∈ (Level.full n).ga → a • x = x := by
  obtain ⟨n,hn,he⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,hs,hc,hx⟩ := based_fin hx
  have hf : ∀ᶠ a : CX in comap Duo.ga (𝓝 1), ∀ c ∈ s, a.base c = c :=
    (eventually_all_finite hs).mpr fun c h => near_cycl (hc h)
  have ht : ∀ᶠ a : CX in comap Duo.ga (𝓝 1), a • x = x := by
    filter_upwards [hf, near_full n] with a h ha
    exact fiber_fixed ⟨he,hx⟩ ha (fixed_closure h)
  obtain ⟨m,hm,h⟩ := (Level.full_basis_ga.comap Duo.ga).eventually_iff.mp ht
  exact ⟨m, Nat.pos_of_ne_zero hm, fun _ ha => h ha⟩

lemma Xcyc_fixed (hx : x ∈ Xcyc) (ha : a.ga = 1) : a • x = x :=
  let ⟨_,_,h⟩ := Xcyc_smooth hx; h a (ha ▸ one_mem _)

lemma Xcyc_iff : x ∈ Xcyc ↔ ∀ a : CX, a.ga = 1 → a • x = x := by
  refine ⟨fun hx _ => Xcyc_fixed hx, fun h => based_iff.mpr fun σ hσ => h _ ?_⟩
  have : cyclC σ = 1 := UnitHat.ext_res fun n _ => by
    rw [map_one, cyclC_res]
    exact cyc_fixed (fun _ => mem_cyc_of_pow_eq_one (NeZero.ne n)) hσ
  simp [this]


def ride (v : AbsoluteValue X ℝ) (a : CX) : AbsoluteValue X ℝ :=
  v.comp (companion a).injective

omit [Weighted] in
lemma ride_apply (v) (a) (x) : ride v a x = v (a • x) := rfl

lemma XPlace.ride {v} (hv : XPlace v) (a : CX) : XPlace (ride v a) where
  nonarch x y := by
    rw [ride_apply, smul_add]
    exact hv.nonarch _ _
  trivial c hc := by
    rw [ride_apply, smul_constX, hv.trivial _ ((map_ne_zero _).mpr hc)]
  nontriv := by
    obtain ⟨x,h⟩ := hv.nontriv
    exact ⟨a⁻¹ • x, by rw [ride_apply, smul_inv_smul]; exact h⟩

lemma Horiz.smul {L L' : Subfield X} {n : ℕ}
    (hx : Horiz L n x) (h : ∀ y ∈ L, a • y ∈ L') : Horiz L' n (a • x) where
  mem := h x hx.mem
  ne := (map_ne_zero (companion a)).mpr hx.ne
  unit v hv := by
    obtain ⟨z,hz,e⟩ := hx.unit _ (hv.ride a)
    rw [ride_apply, ← companion_apply, map_div₀, map_pow] at e
    exact ⟨_, h z hz, e⟩

omit [NeZero N] in
lemma Horiz.smul_full {n : ℕ}
    (hx : Horiz (full N) n x) (ha : a.ga ∈ Set.range ig) :
    Horiz (full N) n (a • x) :=
  hx.smul fun _ => Analytic.smul_full ha


lemma smul_full_of_level {M : ℕ} [NeZero M]
    (ha : ∀ g ∈ (Level.full M).ga, a.ga⁻¹*g*a.ga ∈ (Level.full N).ga)
    (hx : x ∈ full N) : a • x ∈ full M := by
  rw [full_iff]
  intro b hb h
  have e := full_fixed hx (a := a⁻¹*b*a) (ha b.ga hb) (by simp [h])
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at e

lemma smul_level (a : CX) (N : ℕ) [NeZero N] :
    ∃ M, 0 < M ∧ ∀ y ∈ full N, a • y ∈ full M := by
  have h : ∀ᶠ g in 𝓝 (1 : GA), a.ga⁻¹*g*a.ga ∈ (Level.full N).ga :=
    ((tendsto_id.const_mul _).mul_const _).eventually
      ((Level.good_full N).isOpen_ga.mem_nhds (by simp))
  obtain ⟨m,hm,h⟩ := Level.full_basis_ga.eventually_iff.mp h
  have : NeZero m := ⟨hm⟩
  exact ⟨m, NeZero.pos m, fun _ => smul_full_of_level (fun _ hg => h hg)⟩

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Degree -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open IntermediateField
open Polynomial hiding X

abbrev baseOf (z : X) := IntermediateField.adjoin ℂ ({z} : Set X)

def LowDegree (F : Type*) {S : Type*} [Field F] [Field S] [Algebra F S] (x : S) (d : ℕ) :
    Prop := ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree ≤ d ∧ aeval x p = 0

lemma LowDegree.trans (F : Type*) {K S : Type*} [Field F] [Field K] [Field S]
    [Algebra F K] [Algebra F S] [Algebra K S] [IsScalarTower F K S] [FiniteDimensional F K]
    {x : S} {d : ℕ} (h : LowDegree K x d) : LowDegree F x (Module.finrank F K * d) := by
  obtain ⟨p, hp, hd, he⟩ := h
  have hx : IsIntegral K x := IsAlgebraic.isIntegral ⟨p, hp, he⟩
  let L := K⟮x⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional hx
  have : FiniteDimensional F L := FiniteDimensional.trans F K L
  let i := L.val.restrictScalars F
  let y : L := ⟨x, mem_adjoin_simple_self K x⟩
  refine ⟨minpoly F y, minpoly.ne_zero (IsIntegral.of_finite F y), ?_, ?_⟩
  case refine_2 =>
    change (aeval (i y)) _ = _
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  refine (minpoly.natDegree_le y).trans ?_
  rw [← Module.finrank_mul_finrank F K, adjoin.finrank hx]
  exact Nat.mul_le_mul_left _ ((natDegree_le_of_dvd (minpoly.dvd _ _ he) hp).trans hd)

lemma full_one_le {R : Subfield X} (hc : ∀ c, constX c ∈ R) (hj : jX ∈ R) :
    full 1 ≤ R := by
  have mem (p : Polynomial ℂ) : aeval jX p ∈ R := by
    induction p using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
        exact mul_mem (hc _) (pow_mem hj n)
  intro x hx
  obtain ⟨p, q, _, rfl⟩ := rational_level_one hx
  exact div_mem (mem p) (mem q)

lemma lowDegree_of_j (K : Type*) [Field K] [Algebra K X]
    (hc : ∀ c, constX c ∈ (algebraMap K X).fieldRange)
    (hj : jX ∈ (algebraMap K X).fieldRange)
    (x : X) : LowDegree K x (conjugates x).natDegree := by
  have h : conjugates x ∈ lifts (algebraMap K X) :=
    (lifts_iff_coeff_lifts _).mpr (fun i => full_one_le hc hj (conjugates_full x i))
  obtain ⟨p, hp⟩ := (mem_lifts _).mp h
  refine ⟨p, ?_, ?_, ?_⟩
  · rintro rfl
    exact (monic_conjugates x).ne_zero (hp.symm.trans (Polynomial.map_zero _))
  · rw [← hp, natDegree_map_eq_of_injective (algebraMap K X).injective]
  · rw [aeval_def, ← eval_map, hp, eval_conjugates]

lemma baseOf_const (z : X) (c) : constX c ∈ (algebraMap (baseOf z) X).fieldRange :=
  ⟨⟨_, (baseOf z).algebraMap_mem c⟩, rfl⟩

lemma isAlgebraic_j (z : X) : IsAlgebraic (baseOf jX) z := by
  obtain ⟨p, hp, _, he⟩ := lowDegree_of_j (baseOf jX) (baseOf_const jX)
    ⟨⟨_, mem_adjoin_simple_self ℂ jX⟩, rfl⟩ z
  exact ⟨p, hp, he⟩


lemma j_isAlgebraic (z : X) (hz : Transcendental ℂ z) :
    IsAlgebraic (baseOf z) jX :=
  isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton jX_transc hz
    (isAlgebraic_adjoin_iff.mp (isAlgebraic_j z)))

lemma degree (z : X) (hz : z ∉ Set.range constX) (N : ℕ) (hn : 0 < N) :
    ∃ D : ℕ, ∀ x ∈ full N, LowDegree (baseOf z) x D := by
  let K := baseOf z
  let L := IntermediateField.adjoin (↥K) ({jX} : Set X)
  have h : FiniteDimensional (↥K) L :=
    adjoin.finiteDimensional (j_isAlgebraic z (fun h => hz (const_of_alg h))).isIntegral
  have : NeZero N := ⟨hn.ne'⟩
  obtain ⟨D, hD⟩ := conjugates_degree N
  have hc (c) : constX c ∈ (algebraMap (↥L) X).fieldRange := by
    obtain ⟨y, hy⟩ := baseOf_const z c
    exact ⟨⟨_, L.algebraMap_mem y⟩, hy⟩
  refine ⟨Module.finrank (↥K) L * D, fun x hx => ?_⟩
  obtain ⟨p, hp, hd, he⟩ := lowDegree_of_j L hc
    ⟨⟨_, mem_adjoin_simple_self (↥K) jX⟩, rfl⟩ x
  exact LowDegree.trans (↥K) (K := ↥L) ⟨p, hp, hd.trans (hD x hx), he⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Globe -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open Filter Topology


class ReturnLaw : Prop extends OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted where
  descent (p : Primes) {k N : ℕ} (hN : 3 ≤ N) {z : X}
    (hz : Horiz (full N) (p.val ^ k) (z ^ (p.val ^ k))) : z ∈ full N


class Globe : Prop extends ReturnLaw where
  respects (p : Primes) : Respects (companionV p)
  smooth {p : Primes} (w : V p) : ∀ᶠ a : CV in 𝓝 1, a • w = w

variable {p : Primes} {N n k : ℕ} {x y z : X} {w : V p}

section
variable [Globe]

lemma Rep.smul (h : Rep n w x) (a : CX) :
    Rep n (cxCV a • w) (a • x) :=
  Globe.respects p h a

lemma Rep.rat (h : Rep n w x) (g : QG) :
    Rep n (g • w) (Duo.rat cyclC g • x) := by
  simpa only [cxCV_rat, rat_smul] using h.smul (Duo.rat cyclC g)

lemma At.move (h : At N w) {a : CV} (ha : a.ga ∈ Set.range ig) :
    At N (a • w) := by
  obtain ⟨b,rfl⟩ := surjective_cxCV a
  obtain ⟨k,x,hx,hx'⟩ := h
  exact ⟨k,b • x,hx.smul b,hx'.smul_full ha⟩

lemma At.fixed [NeZero N] (h : At N w) {a : CV}
    (ha : a.ga ∈ (Level.full N).ga) (hb : a.base = 1) : a • w = w := by
  obtain ⟨g,rfl⟩ := Duo.exists_incl hb
  obtain ⟨k,x,hx,hx'⟩ := h
  have h' := hx.smul (Duo.incl cyclC g)
  rw [cxCV_incl, full_fixed hx'.mem ha rfl] at h'
  exact h'.unique hx (pow_ne_zero k p.property.ne_zero)

lemma scalar_V (u : ℚˣ) (w : V p) : QG.scalar u • w = w := by
  obtain ⟨N,_,k,x,hx,_⟩ := at_cover w
  have h := hx.rat (QG.scalar u)
  rw [scalar_X] at h
  exact h.unique hx (pow_ne_zero k p.property.ne_zero)

lemma linked (p : Primes) : Sect.Linked cyclHat (V p) :=
  Sect.linked_of_smooth rat_smul Globe.smooth

lemma sect_action (a : CV) (s : Sect (V p)) (g : GA) :
    (a.base • s) (a.ga * g) = a • s g :=
  Sect.act_mul_apply ℤ_[p] (linked p) ..

lemma sect_smooth (s : Sect (V p)) : ∀ᶠ σ : GQ in 𝓝 1, σ • s = s :=
  Sect.act_smooth ℤ_[p] continuous_cyclHat Globe.smooth s

end

lemma Horiz.lower {L : Subfield X} {m : ℕ}
    (h : Horiz L (n*m) x) : Horiz L n x where
  mem := h.mem
  ne := h.ne
  unit v hv := by
    obtain ⟨z,hz,e⟩ := h.unit v hv
    exact ⟨z^m, L.pow_mem hz _, by rw [← pow_mul', e]⟩

lemma Horiz.unraise {L : Subfield X} {m : ℕ}
    (h : Horiz L (n*m) (x^m)) (hm : m ≠ 0) (hx : x ∈ L) : Horiz L n x where
  mem := hx
  ne := by rintro rfl; exact h.ne (zero_pow hm)
  unit v hv := by
    obtain ⟨z,hz,e⟩ := h.unit v hv
    rw [pow_mul, ← div_pow, map_pow] at e
    exact ⟨z,hz,(pow_left_inj₀ (v.nonneg _) zero_le_one hm).mp (by rw [one_pow,e])⟩

section
variable [ReturnLaw]

lemma descent_prime (p : Primes) (hN : 3 ≤ N)
    (hz : Horiz (full N) p.val (z ^ p.val)) : z ∈ full N :=
  ReturnLaw.descent p (k := 1) hN (by rw [pow_one]; exact hz)

lemma At.rep (h : At N w) (hN : 3 ≤ N) (hk : (p.val ^ k : ℕ) • w = 0) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (full N) (p.val ^ k) x := by
  obtain ⟨m,z,hz,hz'⟩ := h
  have hx := hz.raise (p.val ^ k)
  have hx' := hz'.raise (p.val ^ k)
  obtain ⟨x,e⟩ := (hk ▸ hx.lower : Rep (p.val ^ m) (0 : V p) _).of_zero
  rw [← e] at hx hx'
  have hm := ReturnLaw.descent p hN hx'.lower
  rw [Nat.mul_comm] at hx hx'
  have ne i := pow_ne_zero i p.property.ne_zero
  have hh := hx'.unraise (ne m) hm
  obtain ⟨v,hv⟩ := Horiz.exists_rep p hh (by omega)
  obtain rfl := hx.unique (hv.raise _) (mul_ne_zero (ne k) (ne m))
  exact ⟨x,hv,hh⟩

lemma At.rep_prime (h : At N w) (hN : 3 ≤ N) (hk : p.val • w = 0) :
    ∃ x, Rep p.val w x ∧ Horiz (full N) p.val x := by
  simpa only [pow_one] using h.rep (k := 1) hN (by rwa [pow_one])

end

open FieldChart HahnSeries


def shine : X →*₀ ℂ where
  toFun x := (qxp x).leadingCoeff
  map_zero' := by simp
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, leadingCoeff_mul]

lemma shine_apply (x) : shine x = (qxp x).leadingCoeff := rfl

lemma shine_const (c) : shine (constX c) = c := by
  rw [shine_apply, qxp_constX]
  simp

lemma shine_mem {K : Subfield ℂ} (hx : x ∈ based K) : shine x ∈ K := by
  rw [shine_apply, leadingCoeff_eq]
  exact mem_based.mp hx _

lemma shine_ext (hy : y ≠ 0) (hn : n ≠ 0)
    (e : x^n = y^n) (h : shine x = shine y) : x = y := by
  have ho : (x/y)^n = 1 := by rw [div_pow, e, div_self (pow_ne_zero _ hy)]
  obtain ⟨c,hc⟩ := const_of_alg (x := x/y) (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
    (by rw [ho]; exact isAlgebraic_one))
  have hc' := congrArg shine hc
  rw [shine_const, map_div₀, h, div_self ((map_ne_zero shine).mpr hy)] at hc'
  rw [hc', map_one] at hc
  exact (div_eq_one_iff_eq hy).mp hc.symm

section

variable [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted]
variable {K : Subfield ℂ}

lemma shine_diag (σ) (x) : shine (diagAct σ x) = σ (shine x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero (diagAct σ)).mpr hx
  have o : (qxp (diagAct σ x)).order = (qxp x).order := by
    apply le_antisymm <;> apply order_le_of_coeff_ne_zero
    · rw [diagAct_coeff]
      exact (map_ne_zero _).mpr (coeff_order_eq_zero.not.mpr ((map_ne_zero _).mpr hx))
    · apply (map_ne_zero σ).mp
      rw [← diagAct_coeff]
      exact coeff_order_eq_zero.not.mpr ((map_ne_zero _).mpr hx')
  rw [shine_apply, shine_apply, leadingCoeff_eq, leadingCoeff_eq, o, diagAct_coeff]

lemma root_based (hn : n ≠ 0) (hx : x ^ n ∈ based K) (h : shine x ∈ K) :
    x ∈ based K := by
  by_cases he : x = 0
  · simp [he]
  exact based_of_fixed fun σ hσ => shine_ext he hn (by
    rw [← map_pow, diagAct_fixed hx hσ]) (by rw [shine_diag, hσ _ h])

lemma fiber_power_const (hn : n ≠ 0) (hx : x ∈ based K)
    (r : ∃ y ∈ full N, y ^ n = x) :
    ∃ c ∈ K, ∃ z ∈ fiber N K, constX c * z ^ n = x := by
  obtain ⟨y,hy,rfl⟩ := r
  by_cases e : y = 0
  · subst y; exact ⟨1,one_mem _,0,zero_mem _,by rw [map_one, one_mul]⟩
  have hy' := (map_ne_zero shine).mpr e
  have hc := shine_mem hx
  rw [map_pow] at hc
  refine ⟨_,hc,y / constX (shine y), ⟨(full N).div_mem hy (constX_mem_full ..), root_based hn ?_ ?_⟩, ?_⟩
  · rw [div_pow, ← map_pow]
    exact div_mem hx (constX_mem_based.mpr hc)
  · rw [map_div₀, shine_const, div_self hy']
    exact one_mem _
  · rw [map_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr hy'))]

end

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Divs -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


structure DivsModel (p : Primes) where
  carrier : Type
  [group : AddCommGroup carrier]
  [modl : Module ℤ_[p] carrier]
  reduce : ℚ_[p] →ₗ[ℤ_[p]] carrier
  ker : ∀ x, reduce x = 0 ↔ ∃ y : ℤ_[p], ↑y = x
  surj : Function.Surjective reduce

variable (p : Primes)

lemma divs_exists : Nonempty (DivsModel p) := by
  let U := LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])
  refine ⟨{
    carrier := ℚ_[p] ⧸ U
    reduce := U.mkQ
    ker := fun x => ?_
    surj := U.mkQ_surjective
  }⟩
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Iff.rfl

def divsModel : DivsModel p := Classical.choice (divs_exists p)


def Divs := (divsModel p).carrier

namespace Divs

instance : AddCommGroup (Divs p) := (divsModel p).group
instance : Module ℤ_[p] (Divs p) := (divsModel p).modl


def reduce : ℚ_[p] →ₗ[ℤ_[p]] Divs p := (divsModel p).reduce

lemma reduce_surjective : Function.Surjective (reduce p) := (divsModel p).surj


lemma reduce_ker (x : ℚ_[p]) :
    reduce p x = 0 ↔ ∃ y : ℤ_[p], ↑y = x := (divsModel p).ker x

lemma reduce_zero_iff (x : ℚ_[p]) :
    reduce p x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [reduce_ker]
  exact ⟨fun ⟨y,h⟩ => h ▸ y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

@[simp] lemma reduce_coe (a : ℤ_[p]) : reduce p a = 0 :=
  (reduce_ker p _).mpr ⟨a,rfl⟩

lemma smul_reduce (a : ℤ_[p]) (x : ℚ_[p]) :
    a • reduce p x = reduce p (↑a * x) :=
  (map_smul (reduce p) a x).symm

lemma divisible (a : ℤ_[p]) (ha : a ≠ 0) (x : Divs p) :
    ∃ y, a • y = x := by
  obtain ⟨x,rfl⟩ := reduce_surjective p x
  have h : (a : ℚ_[p]) ≠ 0 := by simpa
  exact ⟨reduce p ((a : ℚ_[p])⁻¹ * x), by rw [smul_reduce, mul_inv_cancel_left₀ h]⟩

lemma torsion (x : Divs p) : ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0 := by
  obtain ⟨x,rfl⟩ := reduce_surjective p x
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  use n
  rw [← map_nsmul, reduce_zero_iff, nsmul_eq_mul, Nat.cast_pow, norm_mul,
    norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_one]
  exact h.le

variable (n : ℕ)


def coin : Divs p := reduce p ((p.val : ℚ_[p]) ^ n)⁻¹

lemma smul_coin_eq_zero (a : ℤ_[p]) :
    a • coin p n = 0 ↔ residue p n a = 0 := by
  rw [coin, smul_reduce, reduce_ker, residue_eq_zero_iff]
  simp_rw [dvd_def]
  apply exists_congr
  intro b
  rw [← div_eq_mul_inv, eq_div_iff (by simp [p.property.ne_zero]), mul_comm]
  rw [← PadicInt.coe_natCast, ← PadicInt.coe_pow, ← PadicInt.coe_mul]
  exact ⟨fun e => PadicInt.ext e.symm, fun e => by rw [← e]⟩

lemma smul_coin_eq (a b : ℤ_[p]) :
    a • coin p n = b • coin p n ↔ residue p n a = residue p n b := by
  rw [← sub_eq_zero, ← sub_smul, smul_coin_eq_zero, map_sub, sub_eq_zero]


def coins : ZMod (p.val ^ n) →+ Divs p where
  toFun a := (a.val : ℤ_[p]) • coin p n
  map_zero' := by simp
  map_add' a b := by
    rw [← add_smul, smul_coin_eq]
    simp

lemma coins_residue (a : ℤ_[p]) :
    coins p n (residue p n a) = a • coin p n :=
  (smul_coin_eq p n _ _).mpr (by simp)

lemma coins_eq (a : ZMod (p.val ^ n)) :
    coins p n a = a.val • coin p n := by
  change (a.val : ℤ_[p]) • coin p n = _
  rw [Nat.cast_smul_eq_nsmul]

@[simp] lemma coins_one : coins p n 1 = coin p n := by
  simpa using coins_residue p n 1

lemma smul_coins (a : ℤ_[p]) (b : ZMod (p.val ^ n)) :
    a • coins p n b = coins p n (residue p n a * b) := by
  obtain ⟨c,rfl⟩ := ZMod.ringHom_surjective (residue p n) b
  rw [← map_mul, coins_residue, coins_residue, mul_smul]

lemma coins_injective : Function.Injective (coins p n) := by
  intro a b h
  simpa using (smul_coin_eq p n _ _).mp (show
    (a.val : ℤ_[p]) • coin p n = (b.val : ℤ_[p]) • coin p n from h)

@[simp] lemma addOrderOf_coin : addOrderOf (coin p n) = p.val ^ n := by
  rw [← coins_one, addOrderOf_injective _ (coins_injective ..), ZMod.addOrderOf_one]

lemma exists_coins (x : Divs p) (h : (p.val ^ n : ℕ) • x = 0) :
    ∃ a, coins p n a = x := by
  obtain ⟨y,rfl⟩ := reduce_surjective p x
  rw [← map_nsmul, reduce_ker, nsmul_eq_mul, Nat.cast_pow] at h
  obtain ⟨a,ha⟩ := h
  refine ⟨residue p n a, ?_⟩
  rw [coins_residue, coin, smul_reduce, ha, mul_comm _ y,
    mul_inv_cancel_right₀ (by simp [p.property.ne_zero])]

lemma torsion_coins (a : ZMod (p.val ^ n)) :
    (p.val ^ n : ℕ) • coins p n a = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

lemma finite_torsion :
    {x : Divs p | (p.val ^ n : ℕ) • x = 0}.Finite :=
  (Set.finite_range (coins p n)).subset fun x h => exists_coins p n x h

lemma coin_add (m : ℕ) :
    (p.val ^ m : ℕ) • coin p (n + m) = coin p n := by
  have h : (p.val : ℚ_[p]) ^ m ≠ 0 := by simp [p.property.ne_zero]
  rw [coin, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow, pow_add, mul_inv_rev,
    mul_inv_cancel_left₀ h, coin]

lemma coin_succ : p.val • coin p (n + 1) = coin p n := by simpa using coin_add p n 1

@[simp] lemma coin_zero : coin p 0 = 0 := by simp [coin, reduce_zero_iff]

lemma coin_one_ne_zero : coin p 1 ≠ 0 := by
  intro h
  have := addOrderOf_coin p 1
  rw [h, addOrderOf_zero, pow_one] at this
  exact p.property.one_lt.ne this

instance : Nontrivial (Divs p) := ⟨_, _, coin_one_ne_zero p⟩

end Divs

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology



structure Par (N : ℕ) {W : Type*} [AddCommGroup W] (f : QG → W) : Prop where
  mul : ∀ γ ∈ GammaQ N, ∀ δ ∈ GammaQ N, f (γ * δ) = f γ + f δ
  vanishes : ∀ γ ∈ GammaQ N, ∀ x : P, γ • x = x → f γ = 0


abbrev GermEq {W : Type*} (f g : QG → W) :=
  Filter.EventuallyEq congrFilter f g








structure LoopLaw (p : Primes)
    {V : Type*} [AddCommGroup V] [DistribMulAction QG V] [Module ℤ_[p] V]
    (loop : V → (QG → Divs p) → Prop) : Prop where
  total (v : V) : ∃ N, N ≠ 0 ∧ ∃ f, Par N f ∧ loop v f
  surj {N : ℕ} : N ≠ 0 → ∀ f, Par N f → ∃ v, loop v f
  congr : ∀ {v f g}, loop v f → GermEq f g → loop v g
  unique : ∀ {v f w g}, loop v f → loop w g → (v = w ↔ GermEq f g)

  add : ∀ {v f w g}, loop v f → loop w g → loop (v+w) (f+g)
  smul : ∀ {v f}, loop v f → ∀ r : ℤ_[p], loop (r • v) (r • f)
  shift : ∀ {v f}, loop v f → ∀ γ : QG, loop (γ • v) (fun x => f (γ⁻¹ * x * γ))

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Sparks -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open UpperHalfPlane Filter FieldChart
open scoped Manifold

variable {p : Primes}


def chime (x : Divs p) : ℂ :=
  Classical.epsilon fun c => ∃ k a : ℕ,
    a • Divs.coin p k = x ∧ (arch (zeta (p.val ^ k))) ^ a = c


structure Flicker (w : V p) (f : QG → Divs p) (k : ℕ) (x : X) (F : ℍ → ℂ) : Prop where
  rep : Rep (p.val ^ k) w x
  light : Light x
  holo : MDiff F
  root : F ^ (p.val ^ k) = face x
  dance : ∀ᶠ γ in congrFilter, ∀ τ : ℍ, F (γ • τ) = chime (f γ) * F τ


def Loop : V p → (QG → Divs p) → Prop :=
  stopDelta (fun w f => ∃ k x F, Flicker w f k x F)

class Sparks : Prop extends Globe where
  law (p : Primes) : LoopLaw p Loop
  stage {p : Primes} {N : ℕ} {w : V p} {f : QG → Divs p}
    (hN : 3 ≤ N) (h : Loop w f) (hf : Par N f) : At N w

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Chime -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

lemma pp_nz (p : Primes) (k : ℕ) : p.val ^ k ≠ 0 :=
  pow_ne_zero _ p.property.ne_zero

variable {p : Primes} {x y : Divs p} {c d : ℂ}

private def bell (p : Primes) (k : ℕ) := arch (zeta (p.val^k))

private lemma bell_primitive (p : Primes) (k : ℕ) :
    IsPrimitiveRoot (bell p k) (p.val^k) :=
  (primitive_zeta (pp_nz p k)).map_of_injective arch.injective

private def Tone (x : Divs p) (c : ℂ) : Prop :=
  ∃ k a : ℕ, a • Divs.coin p k = x ∧ bell p k ^ a = c


private lemma tone (x : Divs p) : Tone x (chime x) := by
  change Tone x (Classical.epsilon (Tone x))
  apply Classical.epsilon_spec
  obtain ⟨k,hk⟩ := Divs.torsion p x
  obtain ⟨a,ha⟩ := Divs.exists_coins p k x hk
  rw [Divs.coins_eq] at ha
  exact ⟨_,k,_,ha,rfl⟩

private lemma Tone.deep (h : Tone x c) :
    ∀ᶠ k in Filter.atTop, ∃ a : ℕ, a • Divs.coin p k = x ∧ bell p k ^ a = c := by
  obtain ⟨k,a,rfl,rfl⟩ := h
  filter_upwards [Filter.eventually_ge_atTop k] with l hl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨a*p.val^m, by rw [mul_smul, Divs.coin_add], ?_⟩
  rw [mul_comm,pow_mul,bell,← map_pow,pow_add,mul_comm _ (p.val^m),
    zeta_pow (pp_nz p m)]
  rfl

private lemma Tone.inj (h : Tone x c) (h' : Tone y d) : c = d ↔ x = y := by
  obtain ⟨k,⟨a,rfl,rfl⟩,b,rfl,rfl⟩ := (h.deep.and h'.deep).exists
  let u := Units.mk0 (bell p k) ((bell_primitive p k).ne_zero (pp_nz p k))
  have hu : IsPrimitiveRoot ((Units.coeHom ℂ) u) (p.val^k) := bell_primitive p k
  have ho : orderOf u = p.val^k :=
    ((IsPrimitiveRoot.map_iff_of_injective Units.val_injective).mp hu).eq_orderOf.symm
  change (u:ℂ)^a = (u:ℂ)^b ↔ _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_injective.eq_iff,
    pow_eq_pow_iff_modEq,ho,nsmul_eq_nsmul_iff_modEq,Divs.addOrderOf_coin]

lemma chime_injective : Function.Injective (chime (p := p)) :=
  fun {_ _} => ((tone _).inj (tone _)).mp

private lemma chime_eq (h : Tone x c) : chime x = c :=
  ((tone x).inj h).mpr rfl

lemma chime_zero : chime (0 : Divs p) = 1 :=
  chime_eq ⟨0,0,zero_smul _ _,pow_zero _⟩

lemma chime_add (x y : Divs p) : chime (x+y) = chime x * chime y := by
  obtain ⟨k,⟨a,ha,ha'⟩,b,hb,hb'⟩ := ((tone x).deep.and (tone y).deep).exists
  exact chime_eq ⟨k,a+b, by rw [add_smul,ha,hb],by rw [pow_add,ha',hb']⟩

lemma chime_nsmul (n : ℕ) (x : Divs p) : chime (n • x) = chime x ^ n := by
  induction n with
  | zero => rw [zero_smul,chime_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,chime_add,ih,pow_succ]

lemma chime_root {k} (hc : c ^ (p.val^k) = 1) :
    ∃ x : Divs p, chime x = c := by
  obtain ⟨a,_,ha⟩ := (bell_primitive p k).eq_pow_of_pow_eq_one hc
  exact ⟨_, chime_eq ⟨k,a,rfl,ha⟩⟩

lemma norm_chime (x : Divs p) : ‖chime x‖ = 1 := by
  obtain ⟨k,hk⟩ := Divs.torsion p x
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one (pp_nz p k),
    one_pow,← norm_pow,← chime_nsmul,hk,chime_zero,norm_one]

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Near -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open scoped Manifold
open OAI.NumberTheory.Transcendence.Exponential.ME.Modular

lemma Works.holo {f} (h : Works f) : MDiff f := by
  obtain ⟨_, _, h⟩ := h.level
  exact h.holo

variable {x : X}

lemma Light.holo (h : Light x) : MDiff (face x) := h.works.holo


def tint : ℝ := (notch 1)⁻¹

lemma tint_pos : 0 < tint := inv_pos.mpr (one_pos.trans (notch_gt 1))
lemma tint_lt : tint < 1 := inv_lt_one_of_one_lt₀ (notch_gt 1)

def fade : ℕ∞ → ℝ := WithTop.recTopCoe 0 (fun n => tint ^ n)

lemma fade_top : fade ⊤ = 0 := rfl
lemma fade_coe (n : ℕ) : fade n = tint ^ n := rfl
lemma fade_zero : fade 0 = 1 := pow_zero tint

lemma fade_add (a b) : fade (a+b) = fade a * fade b := by
  cases a <;> cases b <;> simp [← ENat.natCast_add, -Nat.cast_add, fade_top, fade_coe, pow_add]

lemma fade_strictAnti : StrictAnti fade := by
  intro a b h
  cases a with
  | top => exact (not_top_lt h).elim
  | coe a =>
      cases b with
      | top => exact pow_pos tint_pos _
      | coe b => exact pow_lt_pow_right_of_lt_one₀ tint_pos tint_lt (WithTop.coe_lt_coe.mp h)

lemma exists_spot (τ : ℍ) :
    ∃ v : AbsoluteValue X ℝ, IsNonarchimedean v ∧
      ∀ x, Light x → v x = fade (ord τ (face x)) := by
  apply extend_abs
  · rw [face_zero, ord_zero, fade_top]
  · rw [face_one, (ord_eq_zero (f := 1) mdifferentiable_const).mpr one_ne_zero, fade_zero]
  · intro x hx hn
    rw [← fade_top]
    exact fade_strictAnti (lt_top_iff_ne_top.mpr (fun h =>
      hx.face_ne hn ((ord_eq_top hx.holo).mp h)))
  · intro x y hx hy
    rw [hx.face_mul hy, ord_mul hx.holo hy.holo, fade_add]
  · intro x y hx hy
    rw [hx.face_add hy, ← fade_strictAnti.antitone.map_min]
    exact fade_strictAnti.antitone le_ord_add


def spot (τ : ℍ) := (exists_spot τ).choose

lemma spot_nonarch (τ : ℍ) : IsNonarchimedean (spot τ) :=
  (exists_spot τ).choose_spec.1

lemma Light.spot_eq (hx : Light x) (τ : ℍ) :
    spot τ x = fade (ord τ (face x)) :=
  (exists_spot τ).choose_spec.2 x hx

lemma Light.spot_le (hx : Light x) (τ : ℍ) : spot τ x ≤ 1 := by
  rw [hx.spot_eq, ← fade_zero]
  exact fade_strictAnti.antitone bot_le

lemma Light.spot_one (hx : Light x) (τ : ℍ) :
    spot τ x = 1 ↔ face x τ ≠ 0 := by
  rw [hx.spot_eq, ← fade_zero, fade_strictAnti.injective.eq_iff, ord_eq_zero hx.holo]

lemma Light.spot_lt (hx : Light x) (τ : ℍ) :
    spot τ x < 1 ↔ face x τ = 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (hx.spot_le τ), Ne, hx.spot_one, not_not]

lemma Light.spot_pow (hx : Light x) (hn : x ≠ 0) (τ : ℍ) :
    ∃ n : ℕ, ord τ (face x) = n ∧ spot τ x = tint ^ n := by
  rw [hx.spot_eq]
  cases h : ord τ (face x) with
  | top => exact (hx.face_ne hn ((ord_eq_top hx.holo).mp h)).elim
  | coe n => exact ⟨n, rfl, rfl⟩

lemma spot_range (τ : ℍ) (hn : x ≠ 0) : ∃ i : ℤ, spot τ x = tint ^ i := by
  obtain ⟨a,b,ha,hb,bn,rfl⟩ := light_surj x
  obtain ⟨m,_,hm⟩ := ha.spot_pow (by rintro rfl; exact hn (zero_div _)) τ
  obtain ⟨n,_,hn'⟩ := hb.spot_pow bn τ
  exact ⟨m-n, by rw [map_div₀, hm, hn', zpow_sub₀ tint_pos.ne', zpow_natCast, zpow_natCast]⟩

open Filter Topology

lemma order_step {f g : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hc : analyticOrderAt f z = n) (hd : analyticOrderAt g z = n) :
    ∃ c, n < analyticOrderAt (fun y => f y - c * g y) z := by
  obtain ⟨a, ha, _, he⟩ := hf.analyticOrderAt_eq_natCast.mp hc
  obtain ⟨b, hb, hn, he'⟩ := hg.analyticOrderAt_eq_natCast.mp hd
  let c := a z / b z
  let r := fun y => a y / b y - c
  have ar : AnalyticAt ℂ r z := (ha.div hb hn).sub analyticAt_const
  have e : (fun y => f y - c * g y) =ᶠ[𝓝 z] g * r := by
    filter_upwards [he, he', hb.continuousAt.eventually_ne hn] with y hy hy' hny
    unfold r
    rw [Pi.mul_apply, hy, hy', smul_eq_mul, smul_eq_mul, mul_sub, mul_assoc,
      mul_div_cancel₀ _ hny, mul_comm c]
  refine ⟨c, ?_⟩
  rw [analyticOrderAt_congr e, analyticOrderAt_mul hg ar, hd]
  have hp : analyticOrderAt r z ≠ 0 :=
    fun h => (ar.analyticOrderAt_eq_zero.mp h) (sub_self _)
  cases he'' : analyticOrderAt r z with
  | top => simp
  | coe m =>
      rw [← ENat.natCast_add, ENat.natCast_lt_natCast]
      have : m ≠ 0 := fun h => hp (by rw [he'', h, Nat.cast_zero])
      omega

lemma spot_residue {τ : ℍ} (h : spot τ x ≤ 1) :
    ∃ c, spot τ (x - constX c) < 1 := by
  rcases h.lt_or_eq with hs | hs
  · exact ⟨0, by rw [map_zero, sub_zero]; exact hs⟩
  obtain ⟨a,b,ha,hb,bn,rfl⟩ := light_surj x
  obtain ⟨n,hn,_⟩ := hb.spot_pow bn τ
  have bp := (spot τ).pos bn
  rw [map_div₀, div_eq_one_iff_eq bp.ne', ha.spot_eq, hb.spot_eq,
    fade_strictAnti.injective.eq_iff, hn] at hs
  obtain ⟨c,hc⟩ := order_step (an ha.holo τ) (an hb.holo τ) hs hn
  have l := (Light.const c).mul hb
  refine ⟨c, ?_⟩
  rw [div_sub' bn, map_div₀, div_lt_one bp, hb.spot_eq, hn, mul_comm b,
    (ha.sub l).spot_eq, fade_strictAnti.lt_iff_gt, ha.face_sub l,
    (Light.const c).face_mul hb, face_const]
  exact hc


def pin : Option ℂ → X
  | none => jX⁻¹
  | some c => jX - constX c

lemma jX_ne : jX ≠ 0 := fun e => jX_transc (e.symm ▸ isAlgebraic_zero)

lemma pin_ne : ∀ a, pin a ≠ 0
  | none => inv_ne_zero jX_ne
  | some _ => sub_ne_zero.mpr fun e =>
      jX_transc (e.symm ▸ isAlgebraic_algebraMap _)

lemma pin_full : ∀ a, pin a ∈ full 1
  | none => inv_mem jX_full
  | some _ => sub_mem jX_full (constX_mem_full ..)

lemma far_pin : far (pin none) < 1 := by
  rw [pin, map_inv₀, far_jX]
  exact tint_lt

lemma spot_pin (τ : ℍ) : spot τ (pin (some (j τ))) < 1 := by
  rw [pin, (jX_light.sub (Light.const _)).spot_lt, jX_light.face_sub (Light.const _),
    face_jX, face_const, Pi.sub_apply, sub_self]

lemma spot_place (τ : ℍ) : XPlace (spot τ) where
  nonarch := spot_nonarch τ
  trivial c hc := by rwa [(Light.const c).spot_one, face_const]
  nontriv := ⟨(pin (some (j τ)))⁻¹, by
    rw [map_inv₀, one_lt_inv₀ ((spot τ).pos (pin_ne _))]
    exact spot_pin τ⟩


def anchor : Option ℂ → AbsoluteValue X ℝ
  | none => far
  | some c => spot (j_surj c).choose

lemma anchor_pin : ∀ a, anchor a (pin a) < 1
  | none => far_pin
  | some c => by simpa only [anchor, (j_surj c).choose_spec] using spot_pin (j_surj c).choose

lemma anchor_place : ∀ a, XPlace (anchor a)
  | none => far_place
  | some _ => spot_place _

lemma anchor_residue {a} (h : anchor a x ≤ 1) : ∃ c, anchor a (x - constX c) < 1 := by
  cases a with
  | none => exact ⟨_, far_sub_coeff h⟩
  | some _ => exact spot_residue h

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Thread -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane
open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Filter Topology
open scoped Manifold

variable {n : ℕ} {s : Set ℂ} {f g : ℂ → ℂ}

lemma root_scale (hn : n ≠ 0) (hs : IsOpen s) (hc : IsPreconnected s)
    (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (he : Set.EqOn (f^n) (g^n) s) :
    ∃ c : ℂ, c^n = 1 ∧ Set.EqOn f (c • g) s := by
  rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact ⟨1,one_pow _,fun _ h => h.elim⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn
  generalize (Complex.exp _) = ζ at hζ
  have h : ∀ᶠ z in 𝓝[≠] a, ∃ i : Fin n, f z = ζ ^ (i:ℕ) * g z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds ha)] with z hz
    have e : f z ^ n = g z ^ n := he hz
    by_cases h : g z = 0
    · rw [h,zero_pow hn] at e
      exact ⟨⟨0,Nat.pos_of_ne_zero hn⟩,by rw [h,mul_zero]; exact eq_zero_of_pow_eq_zero e⟩
    have : NeZero n := ⟨hn⟩
    obtain ⟨i,hi,hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := f z/g z)
      (by rw [div_pow,e,div_self (pow_ne_zero _ h)])
    exact ⟨⟨i,hi⟩,(div_eq_iff h).mp hj.symm⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp h.frequently
  exact ⟨ζ ^ (i:ℕ), by rw [pow_right_comm,hζ.pow_eq_one,one_pow],
    hf.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const.mul hg) hc ha hi⟩

def Rootable (n : ℕ) (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∃ g, AnalyticOnNhd ℂ g s ∧ Set.EqOn (g^n) f s

lemma Rootable.mono (h : Rootable n f s) {t} (e : t ⊆ s) : Rootable n f t := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg.mono e,he.mono e⟩

lemma Rootable.union (hn : n ≠ 0) (hs : IsOpen s) {t} (ht : IsOpen t)
    (hc : IsPreconnected (s ∩ t)) (u : Rootable n f s) (v : Rootable n f t) :
    Rootable n f (s ∪ t) := by
  classical
  obtain ⟨g,hg,eg⟩ := u
  obtain ⟨k,hk,ek⟩ := v
  obtain ⟨c,hc,e⟩ := root_scale hn (hs.inter ht) hc
    (hg.mono Set.inter_subset_left) (hk.mono Set.inter_subset_right)
    (fun _ h => (eg h.1).trans (ek h.2).symm)
  let G := s.piecewise g (c • k)
  have l : Set.EqOn G g s := Set.piecewise_eqOn ..
  have r : Set.EqOn G (c • k) t := by
    intro z hz
    by_cases h : z ∈ s
    · exact (l h).trans (e ⟨h,hz⟩)
    exact Set.piecewise_eq_of_notMem _ _ _ h
  refine ⟨G,?_,?_⟩
  · rintro z (h|h)
    · exact (hg z h).congr (l.symm.eventuallyEq_of_mem (hs.mem_nhds h))
    · exact (analyticAt_const.mul (hk z h)).congr
        (r.symm.eventuallyEq_of_mem (ht.mem_nhds h))
  · rintro z (h|h)
    · rw [Pi.pow_apply,l h]
      exact eg h
    · rw [Pi.pow_apply,r h,Pi.smul_apply,smul_eq_mul,mul_pow,hc,one_mul]
      exact ek h

def Tube (n : ℕ) (f : ℂ → ℂ) (x y : ℂ) : Prop :=
  ∃ u, IsOpen u ∧ Convex ℝ u ∧ Rootable n f u ∧ x ∈ u ∧ y ∈ u

lemma Tube.step (hn : n ≠ 0) (L : ℝ →ᵃ[ℝ] ℂ) (a b c : ℝ)
    (h : Tube n f (L a) (L b)) (k : Tube n f (L b) (L c)) :
    Tube n f (L a) (L c) := by
  obtain ⟨u,ou,cu,ru,ha,hb⟩ := h
  obtain ⟨v,ov,cv,rv,hb',hc⟩ := k
  have e : L '' Set.uIcc a c ⊆ u ∪ v := by
    rintro _ ⟨x,hx,rfl⟩
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := b) hx with hx | hx
    · exact Or.inl ((cu.affine_preimage L).segment_subset ha hb (by rwa [segment_eq_uIcc]))
    · exact Or.inr ((cv.affine_preimage L).segment_subset hb' hc (by rwa [segment_eq_uIcc]))
  obtain ⟨r,hr,d⟩ := (isCompact_uIcc.image L.continuous_of_finiteDimensional).exists_thickening_subset_open
    (ou.union ov) e
  exact ⟨_, Metric.isOpen_thickening, ((convex_uIcc a c).affine_image L).thickening r,
    (Rootable.union hn ou ov (cu.inter cv).isPreconnected ru rv).mono d,
    Metric.self_subset_thickening hr _ ⟨a,Set.left_mem_uIcc,rfl⟩,
    Metric.self_subset_thickening hr _ ⟨c,Set.right_mem_uIcc,rfl⟩⟩

lemma tube_connected (hn : n ≠ 0) (hs : Convex ℝ s)
    (hl : ∀ z ∈ s, Tube n f z z) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    Tube n f x y := by
  let L : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap x y
  have h : IsLocallyConstant (fun t : unitInterval => Tube n f (L 0) (L t)) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro t
    obtain ⟨u,o,c,r,m,_⟩ := hl (L t) (hs.mapsTo_lineMap hx hy t.prop)
    refine ⟨_,o.preimage (L.continuous_of_finiteDimensional.comp continuous_subtype_val),
      m, fun t' m' => propext ⟨fun h => Tube.step hn L 0 t' t h ⟨u,o,c,r,m',m⟩,
        fun h => Tube.step hn L 0 t t' h ⟨u,o,c,r,m,m'⟩⟩⟩
  have e : Tube n f x x = Tube n f x y := by
    simpa [L] using h.apply_eq_of_preconnectedSpace 0 1
  exact e ▸ hl x hx

lemma root_of_local (hn : n ≠ 0) (hs : Convex ℝ s) (ho : IsOpen s)
    (hl : ∀ z ∈ s, Tube n f z z) {x} (hx : x ∈ s) (hfx : f x ≠ 0) :
    Rootable n f s := by
  classical
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (f x) (Nat.pos_of_ne_zero hn)
  have hc' : c ≠ 0 := fun e => hfx (by rw [← hc,e,zero_pow hn])
  have ext (y) (hy : y ∈ s) :
      ∃ u g, IsOpen u ∧ Convex ℝ u ∧ AnalyticOnNhd ℂ g u ∧ Set.EqOn (g^n) f u ∧
        g x = c ∧ x ∈ u ∧ y ∈ u := by
    obtain ⟨u,o,h,⟨g,a,e⟩,mx,my⟩ := tube_connected hn hs hl hx hy
    have eg : g x ^ n = f x := e mx
    have ng : g x ≠ 0 := fun t => hfx (by rw [← eg,t,zero_pow hn])
    refine ⟨u,(c / g x) • g,o,h,analyticOnNhd_const.mul a,?_,div_mul_cancel₀ _ ng,mx,my⟩
    intro z hz
    rw [Pi.pow_apply,Pi.smul_apply,smul_eq_mul,mul_pow,div_pow,hc,eg,div_self hfx,one_mul]
    exact e hz
  choose! u g o h a e b mx my using ext
  have compare {y z} (hy : y ∈ s) (hz : z ∈ s) : Set.EqOn (g y) (g z) (u y ∩ u z) := by
    obtain ⟨d,_,ed⟩ := root_scale hn ((o y hy).inter (o z hz))
      ((h y hy).inter (h z hz)).isPreconnected
      ((a y hy).mono Set.inter_subset_left) ((a z hz).mono Set.inter_subset_right)
      (fun _ m => (e y hy m.1).trans (e z hz m.2).symm)
    have hd := ed ⟨mx y hy,mx z hz⟩
    rw [b y hy,Pi.smul_apply,b z hz,smul_eq_mul] at hd
    have de : d = 1 := mul_right_cancel₀ hc' (by rw [one_mul,← hd])
    rwa [de,one_smul] at ed
  refine ⟨fun y => g y y, fun y hy => (a y hy y (my y hy)).congr ?_, fun y hy => e y hy (my y hy)⟩
  filter_upwards [ho.mem_nhds hy, (o y hy).mem_nhds (my y hy)] with z hz hz'
  exact compare hy hz ⟨hz',my z hz⟩

lemma tube_order (hn : n ≠ 0) {x : ℂ} (hf : AnalyticAt ℂ f x) (m : ℕ)
    (h : analyticOrderAt f x = (m*n : ℕ)) : Tube n f x x := by
  obtain ⟨g,hg,hx,e⟩ := hf.analyticOrderAt_eq_natCast.mp h
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (g x) (Nat.pos_of_ne_zero hn)
  let k := fun z => (z - x)^m * (c * Complex.exp (Complex.log (g z / g x) / n))
  have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ak : AnalyticAt ℂ k x :=
    ((analyticAt_id.sub analyticAt_const).pow _).mul (analyticAt_const.mul
      ((((hg.div analyticAt_const hx).clog (by rw [Pi.div_apply,div_self hx]; exact Complex.one_mem_slitPlane)).div
        analyticAt_const ne).cexp))
  have ek : ∀ᶠ z in 𝓝 x, (k^n) z = f z := by
    filter_upwards [e,hg.continuousAt.eventually_ne hx] with z he hz
    unfold k
    rw [Pi.pow_apply,mul_pow,mul_pow,← Complex.exp_nat_mul,mul_div_cancel₀ _ ne,
      Complex.exp_log (div_ne_zero hz hx),hc,mul_div_cancel₀ _ hx,← pow_mul,he,smul_eq_mul]
  obtain ⟨r,hr,d⟩ := Metric.mem_nhds_iff.mp (ak.eventually_analyticAt.and ek)
  exact ⟨_,Metric.isOpen_ball,convex_ball x r,⟨k, fun _ h => (d h).1, fun _ h => (d h).2⟩,
    Metric.mem_ball_self hr,Metric.mem_ball_self hr⟩

open Complex

lemma proportional (hn : n ≠ 0) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (he : F^n = G^n) :
    ∃ c : ℂ, c^n = 1 ∧ F = c • G := by
  obtain ⟨c,hc,h⟩ := root_scale hn isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected (anOn hF) (anOn hG)
    (fun _ _ => congrFun he _)
  exact ⟨c,hc,funext fun z => by simpa using h z.im_pos⟩

lemma root_holo (hn : n ≠ 0) {F : ℍ → ℂ} (hF : MDiff F) (hF₀ : F ≠ 0)
    (h : ∀ z, ∃ m : ℕ, ord z F = (m*n : ℕ)) :
    ∃ G : ℍ → ℂ, MDiff G ∧ G^n = F := by
  obtain ⟨x,hx⟩ : ∃ x, F x ≠ 0 := not_forall.mp (fun e => hF₀ (funext e))
  have hl (z) (hz : z ∈ upperHalfPlaneSet) : Tube n (F ∘ ofComplex) z z := by
    obtain ⟨m,e⟩ := h ⟨_,hz⟩
    exact tube_order hn (anOn hF z hz) m e
  obtain ⟨g,a,e⟩ := root_of_local hn (convex_halfSpace_im_gt 0) isOpen_upperHalfPlaneSet hl
    x.im_pos (by simpa using hx)
  refine ⟨fun z => g z, UpperHalfPlane.mdifferentiable_iff.mpr
    (a.differentiableOn.congr (fun _ hz => ?_)), funext fun z => ?_⟩
  · rw [Function.comp_apply,ofComplex_apply_of_im_pos hz]
  · simpa using e z.im_pos

lemma horizontal_value {L : Subfield X} {x} (hn : n ≠ 0) (hx : Horiz L n x)
    {w} (hw : XPlace w) :
    ∃ y ∈ L, y ≠ 0 ∧ w x = w y ^ n := by
  obtain ⟨y,hy,e⟩ := hx.unit w hw
  have yn : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn,div_zero,map_zero] at e
    exact zero_ne_one e
  rw [map_div₀,map_pow,div_eq_one_iff_eq (pow_ne_zero n (w.pos yn).ne')] at e
  exact ⟨y,hy,yn,e⟩

lemma light_root {L : Subfield X} {x} (hn : n ≠ 0) (hx : Horiz L n x) (hl : Light x) :
    ∃ F : ℍ → ℂ, MDiff F ∧ F^n = face x := by
  apply root_holo hn hl.holo (hl.face_ne hx.ne)
  intro z
  obtain ⟨m,h,e⟩ := hl.spot_pow hx.ne z
  obtain ⟨y,_,yn,ey⟩ := horizontal_value hn hx (spot_place z)
  obtain ⟨i,hi⟩ := spot_range z yn
  rw [e,hi,← zpow_natCast,← zpow_natCast (tint ^ i),← zpow_mul] at ey
  have eq : (m : ℤ) = i * n :=
    (zpow_right_strictAnti₀ tint_pos tint_lt).injective ey
  obtain ⟨k,hk⟩ : n ∣ m := Int.natCast_dvd_natCast.mp (by rw [eq]; exact dvd_mul_left ..)
  exact ⟨k,by rw [h,hk,Nat.mul_comm]⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Pin -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Polynomial hiding X map_ne_zero

variable {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Δ]
variable {v : Valuation X Γ} {K : Subfield ℂ} {x : X}

lemma val_le_of_root {p : Polynomial X} (hm : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1)
    (hx : p.eval x = 0) : v x ≤ 1 := by
  let g := algebraMap v.valuationSubring X
  have hg : Function.Injective g := Subtype.val_injective
  have hl : p ∈ lifts g := (lifts_iff_coeff_lifts p).mpr
    fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q, rfl⟩ := (mem_lifts _).mp hl
  rw [Monic, leadingCoeff_map_of_injective hg] at hm
  rw [eval_map] at hx
  rw [← v.mem_valuationSubring_iff]
  exact Subring.isIntegrallyClosedIn_iff.mp inferInstance
    ⟨q, hg (hm.trans (map_one g).symm), hx⟩

def Flat (K : Subfield ℂ) (v : Valuation X Γ) : Prop :=
  ∀ c ∈ K, v (constX c) ≤ 1

namespace Flat

lemma alg_le (h : Flat K v) {c : ℂ} (hc : IsAlgebraic K c) :
    v (constX c) ≤ 1 := by
  obtain ⟨p, hm, he⟩ := hc.isIntegral
  refine val_le_of_root (hm.map (constX.comp K.subtype)) (fun i => ?_) ?_
  · rw [coeff_map]
    exact h _ (p.coeff i).prop
  · change eval₂ K.subtype c p = 0 at he
    rw [eval_map, ← hom_eval₂, he, map_zero]

lemma alg_eq (h : Flat K v) {c : ℂ} (hc : IsAlgebraic K c) (hn : c ≠ 0) :
    v (constX c) = 1 := by
  refine (h.alg_le hc).antisymm ?_
  have e := h.alg_le hc.inv
  rw [map_inv₀, map_inv₀,
    inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr hn))] at e
  exact e

lemma pin_finite (h : Flat K v) {a b : ℂ}
    (ha : IsAlgebraic K a) (hb : IsAlgebraic K b)
    (hne : a ≠ b) (hp : v (pin (some a)) < 1) :
    v (pin (some b)) = 1 := by
  have hd := h.alg_eq (ha.sub hb) (sub_ne_zero.mpr hne)
  rw [show pin (some b) = pin (some a) + constX (a-b) by
    rw [pin, pin, map_sub]; abel]
  exact (v.map_add_eq_of_lt_right (hp.trans_eq hd.symm)).trans hd

lemma pin_inf (h : Flat K v) {b : ℂ} (hb : IsAlgebraic K b)
    (hp : v (pin none) < 1) :
    v (pin (some b)) = v (pin none) ^ (-1 : ℤ) := by
  rw [pin, map_inv₀, inv_lt_one₀ (v.pos_iff.mpr jX_ne)] at hp
  rw [pin, pin, map_inv₀, zpow_neg_one, inv_inv]
  exact v.map_sub_eq_of_lt_left ((h.alg_le hb).trans_lt hp)

end Flat

lemma alg_of_mem {a : ℂ} (ha : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (x := (⟨a,ha⟩ : K))

lemma Here.alg_root {p : Polynomial ℂ} (hp : Here K p) {a : ℂ} (ha : a ∈ p.roots) :
    IsAlgebraic K a := by
  obtain ⟨q,rfl⟩ := hp.lift
  have hq : q ≠ 0 := by rintro rfl; simp at ha
  have e := isRoot_of_mem_roots ha
  rw [IsRoot, eval_map] at e
  exact ⟨q,hq,e⟩

variable [Weighted]



lemma j_rat_induct (hx : x ∈ fiber 1 K) (hn : x ≠ 0)
    (P : X → Prop) (const : ∀ c ∈ K, c ≠ 0 → P (constX c))
    (root : ∀ a : ℂ, IsAlgebraic K a → P (pin (some a)))
    (mul : ∀ x y, P x → P y → P (x*y))
    (div : ∀ x y, P x → P y → P (x/y)) :
    P x := by
  let L : Submonoid X := {
    carrier := {x | P x}
    one_mem' := map_one constX ▸ const _ (one_mem K) one_ne_zero
    mul_mem' := mul _ _
  }
  have eval {p} (hp : Here K p) (hp' : p ≠ 0) : P (aeval jX p) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C,
      map_multiset_prod, Multiset.map_map]
    apply mul _ _ (const _ (hp _) (leadingCoeff_ne_zero.mpr hp'))
    refine L.multiset_prod_mem _ ?_
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hy
    rw [Function.comp_apply, map_sub, aeval_X, aeval_C]
    exact root a (hp.alg_root ha)
  obtain ⟨p,q,hp,hq,hq',rfl⟩ := fiber_one_rat hx
  exact div _ _ (eval hp (by rintro rfl; simp at hn)) (eval hq hq')

def AlgPoint (K : Subfield ℂ) : Option ℂ → Prop
  | none => True
  | some a => IsAlgebraic K a



lemma pin_values (h : Flat K v) {w : Valuation X Δ} (h' : Flat K w)
    {a} (ha : AlgPoint K a) (hv : v (pin a) < 1) (hw : w (pin a) < 1)
    (hx : x ∈ fiber 1 K) (hn : x ≠ 0) :
    ∃ i : ℤ, v x = v (pin a) ^ i ∧ w x = w (pin a) ^ i := by
  have nv := (map_ne_zero v).mpr (pin_ne a)
  have nw := (map_ne_zero w).mpr (pin_ne a)
  apply j_rat_induct hx hn
  · intro c hc hc'
    exact ⟨0, by rw [zpow_zero, h.alg_eq (alg_of_mem hc) hc'],
      by rw [zpow_zero, h'.alg_eq (alg_of_mem hc) hc']⟩
  · intro b hb
    cases a with
    | none => exact ⟨-1, h.pin_inf hb hv, h'.pin_inf hb hw⟩
    | some a =>
      by_cases he : a = b
      · exact he ▸ ⟨1, (zpow_one _).symm, (zpow_one _).symm⟩
      exact ⟨0, by rw [zpow_zero, h.pin_finite ha hb he hv],
        by rw [zpow_zero, h'.pin_finite ha hb he hw]⟩
  · rintro _ _ ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
    exact ⟨i+j, by rw [map_mul, hi, hj, zpow_add₀ nv],
      by rw [map_mul, hi', hj', zpow_add₀ nw]⟩
  · rintro _ _ ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
    exact ⟨i-j, by rw [map_div₀, hi, hj, zpow_sub₀ nv],
      by rw [map_div₀, hi', hj', zpow_sub₀ nw]⟩

lemma pin_agree (h : Flat K v) {w : Valuation X Δ} (h' : Flat K w)
    {a} (ha : AlgPoint K a) (hv : v (pin a) < 1) (hw : w (pin a) < 1)
    (hx : x ∈ fiber 1 K) :
    v x ≤ 1 ↔ w x ≤ 1 := by
  by_cases hn : x = 0
  · simp [hn]
  obtain ⟨i,hi,hi'⟩ := pin_values h h' ha hv hw hx hn
  rw [hi, hi', zpow_le_one_iff_right_of_lt_one₀ (v.pos_iff.mpr (pin_ne a)) hv,
    zpow_le_one_iff_right_of_lt_one₀ (w.pos_iff.mpr (pin_ne a)) hw]

open Filter
variable (K Γ)


def pinFilter : Filter (Valuation X Γ) where
  sets := {s | ∃ A : Set (Option ℂ), A.Finite ∧
    ∀ v, Flat K v → (∀ a ∈ A, AlgPoint K a → 1 ≤ v (pin a)) → v ∈ s}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨A,hA,h⟩ hs
    exact ⟨A,hA,fun v hv hp => hs (h v hv hp)⟩
  inter_sets := by
    rintro _ _ ⟨A,hA,h⟩ ⟨B,hB,h'⟩
    exact ⟨A∪B,hA.union hB,fun v hv hp =>
      ⟨h v hv (fun a ha => hp a (.inl ha)), h' v hv (fun a ha => hp a (.inr ha))⟩⟩

variable {K}

lemma pin_eventually_one (hx : x ∈ fiber 1 K) (hn : x ≠ 0) :
    ∀ᶠ v in pinFilter Γ K, v x = 1 := by
  apply j_rat_induct hx hn
  · intro c hc hc'
    exact ⟨∅, Set.finite_empty, fun _ hv _ => hv.alg_eq (alg_of_mem hc) hc'⟩
  · intro a ha
    refine ⟨{none, some a}, by simp, fun v hv hp => le_antisymm ?_ (hp _ (by simp) ha)⟩
    have hj := hp none (by simp) trivial
    rw [pin, map_inv₀, one_le_inv₀ (v.pos_iff.mpr jX_ne)] at hj
    exact v.map_sub_le hj (hv.alg_le ha)
  · intro _ _ ha hb
    filter_upwards [ha,hb] with v ha hb
    rw [map_mul, ha, hb, mul_one]
  · intro _ _ ha hb
    filter_upwards [ha,hb] with v ha hb
    rw [map_div₀, ha, hb, div_one]

variable {N : ℕ} [NeZero N]

lemma pin_eventually_le (hK : HasRoots K N) (hx : x ∈ fiber N K) :
    ∀ᶠ v in pinFilter Γ K, v x ≤ 1 := by
  let p := conjugates x
  have h : ∀ᶠ v in pinFilter Γ K, ∀ i : p.support, v (p.coeff i) = 1 :=
    eventually_all.mpr fun i => pin_eventually_one Γ
      (conjugates_fiber hK hx i) (mem_support_iff.mp i.prop)
  filter_upwards [h] with v hv
  refine val_le_of_root (monic_conjugates x) ?_ (eval_conjugates x)
  intro i
  change v (p.coeff i) ≤ 1
  by_cases hi : p.coeff i = 0
  · simp [hi]
  exact (hv ⟨_, mem_support_iff.mpr hi⟩).le

lemma finite_pins (hK : HasRoots K N) (hx : x ∈ fiber N K) (hn : x ≠ 0) :
    ∃ A : Set (Option ℂ), A.Finite ∧
      ∀ v : Valuation X Γ, Flat K v → v x ≠ 1 →
        ∃ a ∈ A, AlgPoint K a ∧ v (pin a) < 1 := by
  have h : ∀ᶠ v in pinFilter Γ K, v x = 1 := by
    filter_upwards [pin_eventually_le Γ hK hx, pin_eventually_le Γ hK (inv_mem hx)]
      with v hv hv'
    rw [map_inv₀, inv_le_one₀ (v.pos_iff.mpr hn)] at hv'
    exact hv.antisymm hv'
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,fun v hv hne => ?_⟩
  by_contra! hc
  exact hne (h v hv hc)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Refine -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open FieldChart Auto
open scoped NNReal

variable {a b : AbsoluteValue X ℝ}

namespace XPlace

lemma trivial_le (h : XPlace a) (c : ℂ) : a (constX c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  exact (h.trivial _ hc).le

def val (h : XPlace a) : Valuation X ℝ≥0 where
  toFun x := ⟨_, a.nonneg x⟩
  map_zero' := Subtype.ext (map_zero a)
  map_one' := Subtype.ext (map_one a)
  map_mul' _ _ := Subtype.ext (map_mul a _ _)
  map_add_le_max' _ _ := h.nonarch _ _

lemma flat (h : XPlace a) (K : Subfield ℂ) : Flat K h.val :=
  fun c _ => h.trivial_le c

lemma change_vars (h : XPlace a) (f : X →+* X) (hf : Function.Surjective f)
    (hc : ∀ c, ∃ d, f (constX c) = constX d) :
    XPlace (a.comp f.injective) where
  nonarch x y := by
    change a (f (x+y)) ≤ _
    rw [map_add]
    exact h.nonarch _ _
  trivial c hn := by
    change a (f (constX c)) = 1
    obtain ⟨d,e⟩ := hc c
    rw [e]
    apply h.trivial
    rw [← map_ne_zero constX, ← e, map_ne_zero, map_ne_zero]
    exact hn
  nontriv := by
    obtain ⟨x,hx⟩ := h.nontriv
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨y,hx⟩

lemma rat (h : XPlace a) (g : QG) : XPlace (a.comp (ratAct g).injective) :=
  h.change_vars _ (fun x =>
    ⟨ratAct g⁻¹ x, by rw [← ratAct_mul, mul_inv_cancel, ratAct_one]⟩)
    (fun c => ⟨c, ratAct_const ..⟩)

end XPlace

namespace FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic


def turn (a : AbsoluteValue X ℝ) (γ : SG) : AbsoluteValue X ℝ :=
  a.comp (sgAct γ).injective

lemma turn_apply (a : AbsoluteValue X ℝ) (γ) (x) : turn a γ x = a (sgAct γ x) := rfl

lemma turn_place (h : XPlace a) (γ) : XPlace (turn a γ) := h.rat _

lemma turn_one (a : AbsoluteValue X ℝ) : turn a 1 = a :=
  DFunLike.ext _ _ fun x => by rw [turn_apply, sgAct_one]

lemma turn_mul (a : AbsoluteValue X ℝ) (γ δ) :
    turn a (γ*δ) = turn (turn a γ) δ :=
  DFunLike.ext _ _ fun x => by rw [turn_apply, sgAct_mul, turn_apply, turn_apply]

lemma turn_one_full {x} (hx : x ∈ full 1) (a : AbsoluteValue X ℝ) (γ) :
    turn a γ x = a x := by rw [turn_apply, full_one_iff.mp hx γ]

lemma cusp_turn (a : AbsoluteValue X ℝ) (γ) : Cusp (turn a γ) ↔ Cusp a := by
  rw [Cusp, turn_one_full jX_full, Cusp]


def Agree (L : Subfield X) (a b : AbsoluteValue X ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ L → (a x ≤ 1 ↔ b x ≤ 1)

namespace Agree
variable {L : Subfield X} {x : X}

lemma refl : Agree L a a := fun _ _ => .rfl

lemma symm (h : Agree L a b) : Agree L b a := fun _ hx => (h hx).symm

lemma trans {c} (h : Agree L a b) (h' : Agree L b c) : Agree L a c :=
  fun _ hx => (h hx).trans (h' hx)

lemma mono {M} (h : Agree L a b) (e : M ≤ L) : Agree M a b :=
  fun _ hx => h (e hx)

lemma ball_iff : closedUnit L a = closedUnit L b ↔ Agree L a b := by
  constructor
  · intro e x hx
    have h : x ∈ closedUnit L a ↔ x ∈ closedUnit L b := e ▸ Iff.rfl
    simpa [closedUnit, hx] using h
  · intro h
    ext x
    exact and_congr_right (fun hx => h hx)

lemma ge (h : Agree L a b) (hx : x ∈ L) : 1 ≤ a x ↔ 1 ≤ b x := by
  by_cases hn : x = 0
  · rw [hn, map_zero, map_zero]
  have hi := h (inv_mem hx)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (a.pos hn), inv_le_one₀ (b.pos hn)] at hi

lemma lt (h : Agree L a b) (hx : x ∈ L) : a x < 1 ↔ b x < 1 := by
  rw [← not_le, ← not_le, h.ge hx]

lemma unit (h : Agree L a b) (hx : x ∈ L) : a x = 1 ↔ b x = 1 := by
  rw [le_antisymm_iff, h hx, h.ge hx, ← le_antisymm_iff]

lemma eq {y : X} (h : Agree L a b) (hx : x ∈ L) (hy : y ∈ L) :
    a x = a y ↔ b x = b y := by
  by_cases hn : y = 0
  · rw [hn, map_zero, map_zero, AbsoluteValue.eq_zero, AbsoluteValue.eq_zero]
  have hd := h.unit (div_mem hx hy)
  rwa [map_div₀, map_div₀, div_eq_one_iff_eq (a.pos hn).ne',
    div_eq_one_iff_eq (b.pos hn).ne'] at hd

lemma cusp {n : ℕ} (h : Agree (full n) a b) : Cusp a ↔ Cusp b := by
  rw [Cusp, Cusp, ← not_le, ← not_le, h (full_mono (one_dvd n) jX_full)]

lemma of_imp (h : ∀ x ∈ L, a x ≤ 1 → b x ≤ 1)
    (h' : ∃ x ∈ L, 1 < b x) : Agree L a b := by
  obtain ⟨t,ht,hb⟩ := h'
  intro x hx
  refine ⟨h _ hx, fun hw => ?_⟩
  by_contra! e
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a t) e
  have hp := pow_pos (one_pos.trans e) n
  have hx' := a.pos_iff.mp (one_pos.trans e)
  have h₁ := h _ (div_mem ht (pow_mem hx n)) (by
    rw [map_div₀, map_pow, div_le_one hp]
    exact hn.le)
  rw [map_div₀, map_pow, div_le_one (pow_pos (b.pos hx') n)] at h₁
  exact (not_le.mpr hb) (h₁.trans (pow_le_one₀ (b.nonneg _) hw))

end Agree

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation X Γ} {K : Subfield ℂ}


def ballLin (h : Flat K v) (L : Subfield X) : Submodule ℚ X where
        carrier := {x | x ∈ L ∧ v x < 1}
        zero_mem' := ⟨zero_mem _, by simp⟩
  /- -/ add_mem' hx hy := ⟨add_mem hx.1 hy.1, v.map_add_lt hx.2 hy.2⟩
        smul_mem' := by
          intro q x hx
          rw [Algebra.smul_def, eq_ratCast]
          refine ⟨mul_mem (SubfieldClass.ratCast_mem L q) hx.1, ?_⟩
          rw [map_mul, ← map_ratCast constX q]
          exact (mul_le_of_le_one_left zero_le (h _ (SubfieldClass.ratCast_mem K _))).trans_lt hx.2

lemma cover_one {ι : Type*} [Finite ι] (P : Submodule ℚ X) (Q : ι → Submodule ℚ X)
    (h : ∀ x ∈ P, ∃ i, x ∈ Q i) :
    ∃ i, P ≤ Q i := by
  by_contra! hc
  let p (i) := (Q i).comap P.subtype
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p (by
    intro i hi
    apply hc i
    intro x hx
    have : (⟨x,hx⟩ : P) ∈ p i := hi.symm ▸ Submodule.mem_top
    exact this)
  obtain ⟨i,hi⟩ := h x x.prop
  exact hx i hi

variable [Weighted] {N : ℕ} [NeZero N] {x : X}

lemma refine_pointwise (hK : HasRoots K N) (ha : XPlace a)
    (h : ∀ y ∈ fiber 1 K, a y ≤ 1 → v y ≤ 1)
    (hx : x ∈ fiber N K) (hv : v x < 1) :
    ∃ γ, turn a γ x < 1 := by
  by_contra! hc
  have hn : x ≠ 0 := (turn a 1).pos_iff.mp (one_pos.trans_le (hc 1))
  let w := ha.val
  have e (γ) : sgAct γ x⁻¹ ∈ w.integer := by
    change turn a γ x⁻¹ ≤ 1
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hc γ)
  have hi := val_le_of_root (monic_conjugates x⁻¹)
    (fun i => h _ (conjugates_fiber hK (inv_mem hx) i) (conjugates_mem _ e i))
    (eval_conjugates _)
  rw [map_inv₀, inv_le_one₀ (v.pos_iff.mpr hn)] at hi
  exact (not_le.mpr hv) hi

lemma refine_turn (hK : HasRoots K N) (hv : Flat K v) (ha : XPlace a)
    (h : ∀ y ∈ fiber 1 K, a y ≤ 1 → v y ≤ 1) :
    ∃ γ, ∀ x ∈ fiber N K, turn a γ x ≤ 1 → v x ≤ 1 := by
  obtain ⟨s,hs⟩ := finite_sg N
  obtain ⟨γ,hγ⟩ := cover_one (ballLin hv (fiber N K))
    (fun γ : s => ballLin ((turn_place ha γ).flat K) (fiber N K)) (by
      rintro x ⟨hx,hv⟩
      obtain ⟨δ,hd⟩ := refine_pointwise hK ha h hx hv
      obtain ⟨γ,hγ,he⟩ := hs δ
      rw [turn_apply, he x hx.1] at hd
      exact ⟨⟨γ,hγ⟩, hx, hd⟩)
  refine ⟨γ,fun x hx hle => ?_⟩
  by_contra! hc
  have hn := v.pos_iff.mp (one_pos.trans hc)
  have e : turn a γ x⁻¹ < 1 :=
    (hγ (show x⁻¹ ∈ ballLin hv (fiber N K) from
      ⟨inv_mem hx, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc⟩)).2
  rw [map_inv₀, inv_lt_one₀ ((turn a γ).pos hn)] at e
  exact (not_le.mpr e) hle

lemma flat_pin (hK : HasRoots K N) (hv : Flat K v)
    (hn : ∃ x ∈ fiber N K, 1 < v x) :
    ∃ z, AlgPoint K z ∧ v (pin z) < 1 := by
  obtain ⟨x,hx,he⟩ := hn
  obtain ⟨_,_,h⟩ := finite_pins Γ hK hx (v.pos_iff.mp (one_pos.trans he))
  obtain ⟨z,_,hz,hp⟩ := h v hv he.ne'
  exact ⟨z,hz,hp⟩

lemma refine_center (hK : HasRoots K N) (hv : Flat K v)
    {z} (hz : AlgPoint K z) (hp : v (pin z) < 1) :
    ∃ γ, ∀ x ∈ fiber N K, turn (anchor z) γ x ≤ 1 → v x ≤ 1 :=
  refine_turn hK hv (anchor_place z)
    fun _ hx => (pin_agree hv ((anchor_place z).flat K) hz hp (anchor_pin z) hx).mpr

lemma refine_XPlace (hK : HasRoots K N) (hv : Flat K v) :
    ∃ w, XPlace w ∧ ∀ x ∈ fiber N K, w x ≤ 1 → v x ≤ 1 := by
  by_cases hn : ∃ x ∈ fiber N K, 1 < v x
  · obtain ⟨z,hz,hp⟩ := flat_pin hK hv hn
    obtain ⟨γ,hγ⟩ := refine_center hK hv hz hp
    exact ⟨_, turn_place (anchor_place z) γ, hγ⟩
  exact ⟨_, far_place, fun x hx _ => not_lt.mp fun he => hn ⟨x,hx,he⟩⟩

omit [Weighted] [NeZero N] in
lemma fiber_top : fiber N ⊤ = full N := by rw [fiber, based_top, inf_top_eq]

omit [Weighted] in
lemma algPoint_top : ∀ z, AlgPoint ⊤ z
  | none => trivial
  | some _ => alg_of_mem trivial

lemma XPlace_pin (ha : XPlace a) : ∃ z, a (pin z) < 1 := by
  obtain ⟨x,hx⟩ := ha.nontriv
  obtain ⟨n,hn,hm⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  rw [← fiber_top] at hm
  obtain ⟨z,_,hz⟩ := flat_pin (HasRoots.top n) (ha.flat ⊤) ⟨x,hm,hx⟩
  exact ⟨z,hz⟩

lemma nontriv_full (ha : XPlace a) (m : ℕ) : ∃ x ∈ full m, 1 < a x := by
  obtain ⟨z,hz⟩ := XPlace_pin ha
  refine ⟨_, inv_mem (full_mono (one_dvd m) (pin_full z)), ?_⟩
  rwa [map_inv₀, one_lt_inv₀ (a.pos (pin_ne z))]

variable (N)

lemma agree_pin (ha : XPlace a) {z} (hz : a (pin z) < 1) :
    ∃ γ, Agree (full N) a (turn (anchor z) γ) := by
  obtain ⟨γ,h⟩ := refine_center (HasRoots.top N) (ha.flat _) (algPoint_top z) hz
  rw [fiber_top] at h
  exact ⟨γ,(Agree.of_imp h (nontriv_full ha N)).symm⟩

lemma agree_cusp (ha : XPlace a) (hc : Cusp a) :
    ∃ γ, Agree (full N) a (turn far γ) :=
  agree_pin N ha (z := none) (by rw [pin, map_inv₀]; exact inv_lt_one_of_one_lt₀ hc)

lemma agree_anchor (ha : XPlace a) :
    ∃ z γ, Agree (full N) a (turn (anchor z) γ) := by
  obtain ⟨z,hz⟩ := XPlace_pin ha
  exact ⟨z,agree_pin N ha hz⟩

lemma agree_spot (ha : XPlace a) (hc : ¬ Cusp a) :
    ∃ τ γ, Agree (full N) a (turn (spot τ) γ) := by
  obtain ⟨z,hz⟩ := XPlace_pin ha
  cases z with
  | none =>
    rw [pin, map_inv₀, inv_lt_one₀ (a.pos jX_ne)] at hz
    exact (hc hz).elim
  | some _ => exact ⟨_,agree_pin N ha hz⟩

lemma residue (ha : XPlace a) (hx : a x ≤ 1) :
    ∃ c, a (x - constX c) < 1 := by
  obtain ⟨n,hn,hm⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,γ,h⟩ := agree_anchor n ha
  have hx' := (h hm).mp hx
  rw [turn_apply] at hx'
  obtain ⟨c,hc⟩ := anchor_residue hx'
  refine ⟨c,(h.lt (sub_mem hm (constX_mem_full _ c))).mpr ?_⟩
  rwa [turn_apply, map_sub, sgAct, ratAct_const]

lemma finite_support (hn : x ≠ 0) :
    (closedUnit (full N) '' {w | XPlace w ∧ w x ≠ 1}).Finite := by
  obtain ⟨m,hm,hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  rw [← fiber_top] at hx
  obtain ⟨A,hA,h⟩ := finite_pins ℝ≥0 (HasRoots.top m) hx hn
  obtain ⟨s,hs⟩ := finite_sg N
  let f (p : Option ℂ × SG) := closedUnit (full N) (turn (anchor p.1) p.2)
  refine ((hA.prod s.finite_toSet).image f).subset ?_
  rintro _ ⟨w,⟨hw,hne⟩,rfl⟩
  obtain ⟨z,hz,_,hp⟩ := h hw.val (hw.flat _) (fun he => hne (congrArg NNReal.toReal he))
  obtain ⟨γ,ha⟩ := agree_pin N hw hp
  obtain ⟨δ,hδ,he⟩ := hs γ
  refine ⟨(z,δ), ⟨hz,hδ⟩, Agree.ball_iff.mpr (Agree.symm (ha.trans ?_))⟩
  intro y hy
  change anchor z (sgAct γ y) ≤ 1 ↔ anchor z (sgAct δ y) ≤ 1
  rw [he y hy]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Glimmer -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane Filter Topology
open scoped Manifold LaurentSeries

variable {n N : ℕ}

open Complex

lemma tendsto_of_pow_tail (hn : n ≠ 0) {g : ℂ → ℂ}
    (ha : ∀ᶠ z in comap Complex.im atTop, AnalyticAt ℂ g z)
    {c : ℂ} (hc : c ≠ 0) (h : Tendsto (g ^ n) (comap Complex.im atTop) (𝓝 c)) :
    ∃ d : ℂ, d ≠ 0 ∧ Tendsto g (comap Complex.im atTop) (𝓝 d) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
  let a := fun z => g z ^ n / c
  have hl : Tendsto a (comap Complex.im atTop) (𝓝 1) :=
    div_self hc ▸ h.div_const c
  obtain ⟨t,ht,e⟩ := mem_comap.mp
    (ha.and (hl.eventually (Complex.isOpen_slitPlane.mem_nhds one_mem_slitPlane)))
  obtain ⟨b,hb⟩ := mem_atTop_sets.mp ht
  let s := {z : ℂ | b < z.im}
  have os : IsOpen s := isOpen_lt continuous_const continuous_im
  have bs {z} (hz : z ∈ s) : AnalyticAt ℂ g z ∧ a z ∈ slitPlane := e (hb _ hz.le)
  let f := fun z => r * exp (log (a z) / n)
  have tf : Tendsto f (comap Complex.im atTop) (𝓝 r) := by
    simpa using tendsto_const_nhds (x := r) |>.mul
      ((hl.clog one_mem_slitPlane).div_const (n : ℂ)).cexp
  have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have af : AnalyticOnNhd ℂ f s := by
    intro z hz
    have aa : AnalyticAt ℂ a z := ((bs hz).1.pow n).div analyticAt_const hc
    exact analyticAt_const.mul (((aa.clog (bs hz).2).div analyticAt_const ne).cexp)
  have ef : Set.EqOn (g^n) (f^n) s := by
    intro z hz
    dsimp [f]
    rw [mul_pow,hr,← exp_nat_mul,mul_div_cancel₀ _ ne,exp_log (slitPlane_ne_zero (bs hz).2)]
    exact (mul_div_cancel₀ _ hc).symm
  obtain ⟨d,hd,ed⟩ := root_scale hn os (convex_halfSpace_im_gt b).isPreconnected
    (fun _ hz => (bs hz).1) af ef
  refine ⟨d*r, fun eh => hc ?_, (tf.const_mul d).congr' ?_⟩
  · rw [← one_mul c,← hd,← hr,← mul_pow,eh,zero_pow hn]
  · exact ed.symm.eventuallyEq_of_mem (mem_comap.mpr ⟨_,Ioi_mem_atTop b,Set.Subset.rfl⟩)

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular (anOn)

lemma tendsto_of_pow (hn : n ≠ 0) {F G : ℍ → ℂ} (hf : MDiff F) (hg : MDiff G)
    {c : ℂ} (hc : c ≠ 0) (h : Tendsto ((F/G)^n) atImInfty (𝓝 c)) :
    ∃ d : ℂ, d ≠ 0 ∧ Tendsto (F/G) atImInfty (𝓝 d) := by
  have ne : ∀ᶠ τ in atImInfty, G τ ≠ 0 := by
    filter_upwards [h.eventually_ne hc] with τ hτ gτ
    exact hτ (by rw [Pi.pow_apply,Pi.div_apply,gτ,div_zero,zero_pow hn])
  have ha : ∀ᶠ z in comap Complex.im atTop, AnalyticAt ℂ ((F/G) ∘ ofComplex) z := by
    filter_upwards [tendsto_comap_im_ofComplex.eventually ne,
      tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with z hz zi
    exact (anOn hf z zi).div (anOn hg z zi) hz
  obtain ⟨d,hd,t⟩ := tendsto_of_pow_tail hn ha hc (h.comp tendsto_comap_im_ofComplex)
  exact ⟨d,hd,(t.comp tendsto_coe_atImInfty).congr (by simp [Function.comp_def])⟩

variable [NeZero N]

lemma Reads.unit_limit {x s} (h : Reads N x s) {F : ℍ → ℂ} (hF : HasExpansion N F s)
    (hx : far x = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto F atImInfty (𝓝 c) := by
  have xn : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx
  rw [h.far_eq xn, ← zpow_zero (notch N),
    (zpow_right_strictMono₀ (notch_gt N)).injective.eq_iff, neg_eq_zero] at hx
  have o : s.orderTop = 0 := by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (h.ne.mpr xn),hx]; rfl
  obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hF.atZero.meromorphicAt
    (by rw [← hF.atZero.orderTop,o])
  have t := hF.tendsto_iff.mpr hc
  exact ⟨c, by rintro rfl; exact (hF.zero_iff.mp t).ne' o,t⟩

section Rooted


structure Rooted (N n : ℕ) (x : X) (F : ℍ → ℂ) : Prop where
  ne : n ≠ 0
  horiz : Horiz (full N) n x
  light : Light x
  holo : MDiff F
  root : F^n = face x

variable {x : X} {F : ℍ → ℂ}

namespace Rooted

omit [NeZero N] in
lemma make (hn : n ≠ 0) (hx : Horiz (full N) n x) (hl : Light x) :
    ∃ F, Rooted N n x F := by
  obtain ⟨F,hF,e⟩ := light_root hn hx hl
  exact ⟨F,hn,hx,hl,hF,e⟩

lemma weak (h : Rooted N n x F) : Weak N 0 (F^n) :=
  h.root.symm ▸ h.light.weak h.horiz.mem

omit [NeZero N] in
lemma nonzero (h : Rooted N n x F) : F ≠ 0 := by
  rintro rfl
  exact h.light.face_ne h.horiz.ne (by rw [← h.root,zero_pow h.ne])

lemma dance (h : Rooted N n x F) {g} (hg : g ∈ GammaQ N) :
    ∃ c : ℂ, c^n = 1 ∧ ∀ τ, F (g • τ) = c * F τ := by
  obtain ⟨c,hc,e⟩ := proportional h.ne (h.holo.comp (mdiff_QG_smul g)) h.holo
    (funext (weak_fixed h.weak hg))
  exact ⟨c,hc,congrFun e⟩

variable [Weighted]

lemma upper (h : Rooted N n x F) {g} (hg : g ∈ GammaQ N) (hu : g.m.c = 0) (τ : ℍ) :
    F (g • τ) = F τ := by
  obtain ⟨y,my,e⟩ := h.horiz.unit far far_place
  rw [← fiber_top] at my
  obtain ⟨a,ma,b,mb,la,lb,_,rfl⟩ := fiber_light my
  rw [fiber_top] at ma mb
  rw [div_pow, div_div_eq_mul_div] at e
  have wa := la.weak ma
  have wb := lb.weak mb
  obtain ⟨c,hc,t⟩ := (((h.light.read h.horiz.mem).mul ((lb.read mb).pow n)).div
    ((la.read ma).pow n)).unit_limit
      (((h.light.weak h.horiz.mem).has.mul (wb.has.pow n)).div (wa.has.pow n)) e
  rw [← h.root,← mul_pow,← div_pow] at t
  obtain ⟨d,hd,t⟩ := tendsto_of_pow h.ne (h.holo.mul wb.holo) wa.holo hc t
  obtain ⟨z,_,hz⟩ := h.dance hg
  have e : z * d = d := tendsto_nhds_unique (t.const_mul z)
    ((t.comp (tendsto_QG_smul hu)).congr (fun s => by
      rw [Function.comp_apply,Pi.div_apply,Pi.mul_apply,Pi.div_apply,Pi.mul_apply,
        weak_fixed wa hg,weak_fixed wb hg,hz,mul_assoc,mul_div_assoc]))
  have : z = 1 := mul_right_cancel₀ hd (by rw [e,one_mul])
  rw [hz,this,one_mul]

end Rooted

lemma horiz_rotate (h : Horiz (full N) n x) (γ : SG) :
    Horiz (full N) n (sgAct γ x) where
  mem := sgAct_full h.mem γ
  ne := (map_ne_zero _).mpr h.ne
  unit w hw := by
    obtain ⟨y,my,e⟩ := h.unit _ (turn_place hw γ)
    exact ⟨_,sgAct_full my γ, by rwa [← map_pow,← map_div₀]⟩

lemma Rooted.rotate (h : Rooted N n x F) (γ : SG) :
    Rooted N n (sgAct γ x) (fun τ => F ((sgQ γ)⁻¹ • τ)) where
  ne := h.ne
  horiz := horiz_rotate h.horiz γ
  light := h.light.rat _
  holo := h.holo.comp (mdiff_QG_smul _)
  root := by rw [sgAct,h.light.face_rat,← h.root]; rfl

open scoped OnePoint

lemma Rooted.parabolic [Weighted] (h : Rooted N n x F) {g} (hg : g ∈ GammaQ N)
    {z : Auto.P} (he : g • z = z) (τ : ℍ) :
    F (g • τ) = F τ := by
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty z
  have hg' := GammaQ.conj_sgQ γ⁻¹ hg
  rw [map_inv,inv_inv] at hg'
  have hu : ((sgQ γ)⁻¹ * g * sgQ γ) • (∞ : Auto.P) = ∞ := by
    rw [mul_smul,mul_smul,he,inv_smul_smul]
  rw [QG.smul_infty_eq] at hu
  simpa only [map_inv,inv_inv,mul_smul,smul_inv_smul] using
    (h.rotate γ⁻¹).upper hg' hu ((sgQ γ)⁻¹ • τ)

end Rooted

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Geo.Analytic.SCV -/
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Metric Filter
open scoped Topology

variable {X Y E F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

section Boundary



abbrev Bdy (r : ℝ) := ↥(sphere (0 : ℂ) r)
variable {r : ℝ}

open Classical in
def extBdy (g : C(Bdy r, E)) (z : ℂ) : E :=
  if h : z ∈ sphere 0 r then g ⟨z, h⟩ else 0

omit [NormedSpace ℂ E] in
lemma extBdy_eq (g : C(Bdy r, E)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    extBdy g z = g ⟨z, hz⟩ := dite_eq_left hz

omit [NormedSpace ℂ E] in
lemma circleInt_extBdy (hr : 0 ≤ r) (g : C(Bdy r, E)) :
    CircleIntegrable (extBdy g) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun z ↦ (extBdy_eq g z.property).symm

open circleIntegral in
def bdyCLM (hr : 0 ≤ r) : C(Bdy r, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ circleIntegral (extBdy g) 0 r
      map_add' := by
        intro g h
        rw [← integral_add (circleInt_extBdy hr g) (circleInt_extBdy hr h)]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl
      map_smul' := by
        intro c g
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl }
    (2 * Real.pi * r)
    (fun g ↦ norm_integral_le_of_norm_le_const hr (fun z hz ↦ by
      rw [extBdy_eq _ hz]
      apply g.norm_coe_le_norm))

def denom (r : ℝ) (w : ℂ) : C(Bdy r, ℂ) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(Bdy r, ℂ)) - w • 1

lemma denom_apply (w : ℂ) (z : Bdy r) : denom r w z = z.val - w := by
  change z.val - w * 1 = z.val - w
  rw [mul_one]

lemma denom_isUnit {w : ℂ} (hw : w ∈ ball 0 r) : IsUnit (denom r w) := by
  have h (z : Bdy r) : denom r w z ≠ 0 := by
    rw [denom_apply, sub_ne_zero]
    rintro rfl
    exact (mem_ball.1 hw).ne z.property
  refine IsUnit.of_mul_eq_one ⟨_, (denom r w).continuous.inv₀ h⟩ ?_
  exact ContinuousMap.ext fun z ↦ mul_inv_cancel₀ (h z)

lemma inverse_denom_apply {w : ℂ} (hw : w ∈ ball 0 r) (z : Bdy r) :
    Ring.inverse (denom r w) z = (z.val - w)⁻¹ := by
  rw [← denom_apply]
  symm
  apply inv_eq_of_mul_eq_one_right
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (denom_isUnit hw)) z

def reconstruct (hr : 0 ≤ r) (w : ℂ) (g : C(Bdy r, E)) : E :=
  (2 * Real.pi * Complex.I)⁻¹ • bdyCLM hr (Ring.inverse (denom r w) • g)

lemma analytic_reconstruct (hr : 0 ≤ r) {y : Y}
    {w : Y → ℂ} {g : Y → C(Bdy r, E)}
    (hw : w y ∈ ball 0 r) (hwa : AnalyticAt ℂ w y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun t ↦ reconstruct hr (w t) (g t)) y := by
  have : IsScalarTower ℂ C(Bdy r, ℂ) C(Bdy r, E) :=
    ⟨fun c a b ↦ ContinuousMap.ext fun z ↦ smul_assoc c (a z) (b z)⟩
  have : IsBoundedSMul C(Bdy r, ℂ) C(Bdy r, E) :=
    IsBoundedSMul.of_norm_smul_le fun a b ↦
      ((a • b).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun z ↦
        (norm_smul_le (a z) (b z)).trans (mul_le_mul
          (a.norm_coe_le_norm z) (b.norm_coe_le_norm z) (norm_nonneg _) (norm_nonneg _))
  have hd : AnalyticAt ℂ (fun t ↦ denom r (w t)) y :=
    analyticAt_const.sub (hwa.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (denom r (w y)) :=
    analyticAt_inverse (denom_isUnit hw).unit
  unfold reconstruct
  exact analyticAt_const.smul <|
    ((bdyCLM (E := E) hr).analyticAt _).comp ((hi.comp_of_eq hd rfl).smul hg)

variable [CompleteSpace E] [CompleteSpace F]

lemma map_circleIntegral_aux (L : E →L[ℂ] F) {c : ℂ} {g : ℂ → E}
    (hg : CircleIntegrable g c r) :
    L (circleIntegral g c r) = circleIntegral (fun z ↦ L (g z)) c r := by
  simpa only [circleIntegral, map_smul] using (L.intervalIntegral_comp_comm hg.out).symm

lemma map_reconstruct (hr : 0 ≤ r) {w : ℂ} (hw : w ∈ ball 0 r)
    (L : E →L[ℂ] F) {g : C(Bdy r, E)} {f : ℂ → F}
    (he : ∀ z : Bdy r, L (g z) = f z.val)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) :
    L (reconstruct hr w g) = f w := by
  have h : L (bdyCLM hr (Ring.inverse (denom r w) • g)) =
      circleIntegral (fun z ↦ (z - w)⁻¹ • f z) 0 r := by
    refine (map_circleIntegral_aux L (circleInt_extBdy hr _)).trans ?_
    refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [extBdy_eq _ hz]
    change L (Ring.inverse (denom r w) ⟨z, hz⟩ • g ⟨z, hz⟩) = _
    rw [map_smul, inverse_denom_apply hw, he]
  rw [reconstruct, map_smul, h, hd.circleIntegral_sub_inv_smul hw,
    inv_smul_smul₀ Complex.two_pi_I_ne_zero]

end Boundary

lemma line_shift {f : X → E} (v : X) (x : X) (z : ℂ) :
    DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • v)) z ↔
      LineDifferentiableAt ℂ f (x + z • v) v := by
  rw [differentiableAt_iff_comp_const_add (b := z), neg_add_cancel]
  simp only [LineDifferentiableAt, add_smul, add_assoc]

lemma line_translate {f : X → E} {x d v : X} (h : LineDifferentiableAt ℂ f (x + d) v) :
    LineDifferentiableAt ℂ (fun q ↦ f (q + d)) x v := by
  simpa only [LineDifferentiableAt, add_right_comm x _ d] using h

lemma exists_box {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (d : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U := by
  have ht : Tendsto (fun p : X × ℂ ↦ p.1 + p.2 • d) (𝓝 (x, 0)) (𝓝 x) := by
    refine Continuous.tendsto' ?_ _ _ (by simp)
    fun_prop
  obtain ⟨V, W, hV, hx, hW, h0, hs⟩ := mem_nhds_prod_iff'.mp (ht hU)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds h0)
  exact ⟨V, hV, hx, r, hr, fun q hq z hz ↦ @hs (q,z) ⟨hq, hrW hz⟩⟩

omit [NormedSpace ℂ E] in
lemma exists_boundary {f : X → E} {U V : Set X} {d : X} {r : ℝ}
    (hf : ContinuousOn f U)
    (hbox : ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U) :
    ∃ g : X → C(Bdy r, E), ContinuousOn g V ∧
      ∀ q ∈ V, ∀ z : Bdy r, g q z = f (q + z.val • d) := by
  refine ⟨fun q ↦ ContinuousMap.mkD (fun z ↦ f (q + z.val • d)) 0,
    ContinuousMap.continuousOn_mkD_of_uncurry _ _ ?_, ?_⟩
  · exact hf.comp
      (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul
        continuous_const)).continuousOn
      (fun p hp ↦ hbox _ hp.1 _ (sphere_subset_closedBall p.2.property))
  · intro q hq z
    apply ContinuousMap.mkD_apply_of_continuous
    exact hf.comp_continuous (continuous_const.add (continuous_subtype_val.smul continuous_const))
      (fun t ↦ hbox _ hq _ (sphere_subset_closedBall t.property))

variable [CompleteSpace E] [CompleteSpace F]



lemma analytic_shift {ι κ : Type*}
    {v : ι → X} {s : Finset ι} {x : X} {y : Y} {w : ι → Y → ℂ}
    (hw : ∀ i, AnalyticAt ℂ (w i) y) (hwy : ∀ i, w i y = 0)
    {f : X → E} {U : Set X} (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U)
    (P : κ → E →L[ℂ] F) (sep : ∀ a b, (∀ k, P k a = P k b) → a = b)
    (hd : ∀ q ∈ U, ∀ i ∈ s, ∀ k, LineDifferentiableAt ℂ (P k ∘ f) q (v i)) :
    AnalyticAt ℂ (fun t ↦ f (x + ∑ i ∈ s, w i t • v i)) y := by
  classical
  induction s using Finset.induction_on generalizing E U κ with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert i s his ih =>
    
    obtain ⟨V, hV, hx, r, hr, hbox⟩ := exists_box hU (v i)
    obtain ⟨g, hg, he⟩ := exists_boundary hf hbox
    let Q (p : κ × Bdy r) := (P p.1).comp (ContinuousMap.evalCLM ℂ p.2)
    let u (t : Y) := x + ∑ j ∈ s, w j t • v j
    have hgu : AnalyticAt ℂ (fun t ↦ g (u t)) y := by
      
      refine ih (hV.mem_nhds hx) hg Q ?_ ?_
      · exact fun a b h ↦ ContinuousMap.ext fun z ↦ sep _ _ fun k ↦ h (k,z)
      · rintro q hq j hj ⟨k,z⟩
        have h := hd _ (hbox q hq _ (sphere_subset_closedBall z.property)) j
          (Finset.mem_insert_of_mem hj) k
        refine (line_translate h).congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds hq] with t ht
        exact congrArg (P k) (he _ ht z)
    
    have hiy : w i y ∈ ball 0 r := hwy i ▸ mem_ball_self hr
    have hu : ContinuousAt u y := by
      have hwc := fun i ↦ (hw i).continuousAt
      unfold u
      fun_prop
    have huy : u y ∈ V := by simpa [u, hwy] using hx
    refine (analytic_reconstruct hr.le hiy (hw i) hgu).congr ?_
    filter_upwards [hu (hV.mem_nhds huy), (hw i).continuousAt (isOpen_ball.mem_nhds hiy)]
      with t hut ht
    rw [Finset.sum_insert his, add_comm (w i t • v i), ← add_assoc]
    refine sep _ _ fun k ↦ map_reconstruct hr.le ht (P k)
      (f := fun z ↦ P k (f (u t + z • v i))) (fun z ↦ congrArg (P k) (he _ hut z)) ?_
    intro z hz
    exact ((line_shift _ _ _).mpr
      (hd _ (hbox _ hut z hz) _ (Finset.mem_insert_self ..) k)).differentiableWithinAt

section

variable [FiniteDimensional ℂ X] {f : X → E} {x : X} {ι κ : Type*}



theorem analyticAt_of_probe_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∀ i k, LineDifferentiableAt ℂ (P k ∘ f) y (b i)) :
    AnalyticAt ℂ f x := by
  let := Fintype.ofFinite ι
  obtain ⟨U, hU, h⟩ := eventually_iff_exists_mem.mp h
  let w (i : ι) (t : X) := b.coord i (t - x)
  have hw (i : ι) : AnalyticAt ℂ (w i) x :=
    ((b.coord i).toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine (analytic_shift (s := Finset.univ) (v := b) hw (by simp [w]) hU
    (fun y hy ↦ (h y hy).1.continuousWithinAt) P sep (fun y hy i _ ↦ (h y hy).2 i)).congr ?_
  exact Eventually.of_forall fun t ↦ by
    simp only [w, Module.Basis.coord_apply, b.sum_repr, add_sub_cancel]

theorem analyticAt_of_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, LineDifferentiableAt ℂ f y (b i)) :
    AnalyticAt ℂ f x :=
  analyticAt_of_probe_basis b (fun _ : Unit ↦ .id ℂ E)
    (fun _ _ he ↦ he ()) (h.mono fun _ hy ↦ ⟨hy.1, fun i _ ↦ hy.2 i⟩)

theorem analyticAt_of_lines
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ v, LineDifferentiableAt ℂ f y v) :
    AnalyticAt ℂ f x :=
  analyticAt_of_basis (Module.finBasis ℂ X) (h.mono fun _ hy ↦ ⟨hy.1, fun _ ↦ hy.2 _⟩)

theorem analyticAt_iff :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono (fun _ ↦ AnalyticAt.differentiableAt),
   fun h ↦ analyticAt_of_lines (h.mono fun _ hy ↦
     ⟨hy.continuousAt, fun _ ↦ hy.lineDifferentiableAt⟩)⟩

theorem analyticOnNhd_iff {s : Set X} (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨AnalyticOnNhd.differentiableOn, fun h _ hx ↦
    analyticAt_iff.2 (mem_of_superset (hs.mem_nhds hx) fun _ hy ↦
      h.differentiableAt (hs.mem_nhds hy))⟩


theorem analyticAt_iff_probe
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c) :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ k, AnalyticAt ℂ (P k ∘ f) y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono fun _ hy ↦
    ⟨hy.continuousAt, fun k ↦ ((P k).analyticAt _).comp hy⟩,
   fun h ↦ analyticAt_of_probe_basis (Module.finBasis ℂ X) P sep (h.mono fun _ hy ↦
     ⟨hy.1, fun _ k ↦ (hy.2 k).differentiableAt.lineDifferentiableAt⟩)⟩



theorem analyticAt_continuousMap_iff
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {g : X → C(K, E)} :
    AnalyticAt ℂ g x ↔ ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
      ∀ k : K, AnalyticAt ℂ (fun z ↦ g z k) y :=
  analyticAt_iff_probe (f := g) (F := E) (κ := K) (x := x)
    (ContinuousMap.evalCLM ℂ) (fun _ _ h ↦ ContinuousMap.ext h)


theorem analyticAt_pi_domain [Fintype ι] [DecidableEq ι]
    {g : (ι → ℂ) → E} {x : ι → ℂ}
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
      ∀ i, DifferentiableAt ℂ (fun z ↦ g (Function.update y i z)) (y i)) :
    AnalyticAt ℂ g x := by
  refine analyticAt_of_basis (Pi.basisFun ℂ ι) (h.mono fun y hy ↦ ⟨hy.1, fun i ↦ ?_⟩)
  have hd := hy.2 i
  rw [differentiableAt_iff_comp_const_add (b := y i), neg_add_cancel] at hd
  rw [Pi.basisFun_apply]
  have he (z : ℂ) : Function.update y i (y i + z) = y + z • Pi.single i (1 : ℂ) := by
    funext j
    obtain rfl | hn := eq_or_ne j i
    · simp
    · simp [hn]
  simp only [he] at hd
  exact hd

theorem analyticAt_prod_domain [FiniteDimensional ℂ Y] {g : X × Y → E} {x : X × Y}
    (h : ∀ᶠ p in 𝓝 x, ContinuousAt g p ∧
      DifferentiableAt ℂ (fun z ↦ g (z, p.2)) p.1 ∧ DifferentiableAt ℂ (fun z ↦ g (p.1, z)) p.2) :
    AnalyticAt ℂ g x := by
  let b := Module.finBasis ℂ X
  let c := Module.finBasis ℂ Y
  refine analyticAt_of_basis (b.prod c) (h.mono fun p hp ↦ ⟨hp.1, fun i ↦ ?_⟩)
  rw [Module.Basis.prod_apply]
  cases i with
  | inl i =>
    change DifferentiableAt ℂ (fun z : ℂ ↦ g (p.1 + z • b i, p.2 + z • 0)) 0
    simp only [smul_zero, add_zero]
    exact hp.2.1.lineDifferentiableAt (v := b i)
  | inr i =>
    change DifferentiableAt ℂ (fun z : ℂ ↦ g (p.1 + z • 0, p.2 + z • c i)) 0
    simp only [smul_zero, add_zero]
    exact hp.2.2.lineDifferentiableAt (v := c i)

end

end OAI.NumberTheory.Transcendence.Analytic
end
end

/- @MOD OAI.NumberTheory.Transcendence.Geo.Analytic.Montel -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Metric Set
open scoped Topology

variable {X E ι : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : X} {s : Set X} {g : ι → X → E} {f : X → E}


theorem analyticOnNhd_of_limit [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot] (hf : TendstoLocallyUniformlyOn g f l s)
    (hg : ∀ᶠ i in l, DifferentiableOn ℂ (g i) s) (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s := by
  have hc := hf.continuousOn (hg.mono fun _ h ↦ h.continuousOn).frequently
  intro x hx
  refine analyticAt_of_lines ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  refine ⟨hc.continuousAt (hs.mem_nhds hy), fun v ↦ ?_⟩
  let φ (z : ℂ) := y + z • v
  have hd : Differentiable ℂ φ := by unfold φ; fun_prop
  have ho := hs.preimage hd.continuous
  have ht : MapsTo φ (φ ⁻¹' s) s := fun _ h ↦ h
  have hlim := (hf.comp φ ht hd.continuous.continuousOn).differentiableOn
    (hg.mono fun _ h ↦ h.comp hd.differentiableOn ht) ho
  exact hlim.differentiableAt (ho.mem_nhds (show φ 0 ∈ s by simpa [φ] using hy))



theorem tendsto_joint_of_bdd {l : Filter ι} {C : ℝ} {a : E}
    (hb : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C)
    (ha : Tendsto (fun i ↦ g i x) l (𝓝 a)) :
    Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 a) := by
  obtain ⟨t, ht, u, hu, h⟩ := mem_prod_iff.mp hb
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hu
  have he := (tendsto_iff_dist_tendsto_zero.mp
    (show Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) from tendsto_snd)).const_mul ((C+C)/r)
  rw [mul_zero] at he
  refine (ha.comp tendsto_fst).congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ he)
  filter_upwards [prod_mem_prod ht (ball_mem_nhds x hr)]
  rintro ⟨i, y⟩ ⟨hi, hy⟩
  have hz := fun z (hz : z ∈ ball x r) ↦ @h (i,z) ⟨hi, hr' hz⟩
  rw [dist_comm]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z h' ↦ (hz z h').1.differentiableWithinAt)
    (fun z h' ↦ (dist_le_norm_add_norm ..).trans <|
/- -/ add_le_add (hz z h').2 (hz x (mem_ball_self hr)).2)
    hy


theorem tendstoLocallyUniformlyOn_of_joint
    {A B : Type*} [TopologicalSpace A] [UniformSpace B] {g : ι → A → B} {f : A → B}
    {s : Set A} {l : Filter ι} [l.NeBot] (hs : IsOpen s)
    (h : ∀ x ∈ s, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn g f l s := by
  refine hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx ↦ ?_
  have hc : Tendsto f (𝓝 x) (𝓝 (f x)) := by
    refine (closed_nhds_basis _).tendsto_right_iff.mpr ?_
    rintro T ⟨hT, hc⟩
    have hTx : ∀ᶠ y in 𝓝 x, ∀ᶠ i in l, g i y ∈ T :=
      (((h x hx).comp tendsto_prod_swap).eventually (eventually_mem_set.mpr hT)).curry
    filter_upwards [hs.mem_nhds hx, hTx] with y hy hyt
    have ht : Tendsto (fun i ↦ g i y) l (𝓝 (f y)) :=
      (h y hy).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact hc.mem_of_tendsto ht hyt
  exact ((hc.comp tendsto_snd).prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)

theorem analyticAt_of_joint [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot]
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (g p.1) p.2)
    (h : ∀ᶠ y in 𝓝 x, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 y) (𝓝 (f y))) :
    AnalyticAt ℂ f x := by
  obtain ⟨t, ht, u, hu, hd⟩ := mem_prod_iff.mp hd
  obtain ⟨V, ⟨hx, hVo⟩, hV⟩ := (nhds_basis_opens x).mem_iff.mp (inter_mem hu h)
  have htend : TendstoLocallyUniformlyOn g f l V :=
    tendstoLocallyUniformlyOn_of_joint hVo (fun _ hy ↦ (hV hy).2)
  refine analyticOnNhd_of_limit htend ?_ hVo _ hx
  filter_upwards [ht] with i hi using fun y hy ↦
    (@hd (i,y) ⟨hi, (hV hy).1⟩).differentiableWithinAt


theorem tendsto_limUnder_compact {A : Type*} [TopologicalSpace A] [Nonempty A]
    {l : Ultrafilter ι} {f : ι → A} {K : Set A}
    (hK : IsCompact K) (hf : ∀ᶠ i in (l : Filter ι), f i ∈ K) :
    Tendsto f (l : Filter ι) (𝓝 (limUnder (l : Filter ι) f)) := by
  obtain ⟨x, _, hx⟩ := hK.ultrafilter_le_nhds' (l.map f) hf
  exact tendsto_nhds_limUnder ⟨x, hx⟩

variable [FiniteDimensional ℂ E] {l : Ultrafilter ι} {C : ℝ}


theorem tendsto_ultralim
    (hb : ∀ᶠ p in (l : Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    Tendsto (Function.uncurry g) ((l : Filter ι) ×ˢ 𝓝 x)
      (𝓝 (limUnder (l : Filter ι) fun i ↦ g i x)) := by
  let := FiniteDimensional.proper ℂ E
  refine tendsto_joint_of_bdd hb
    (tendsto_limUnder_compact (isCompact_closedBall (0 : E) C) ?_)
  filter_upwards [hb.curry] with i hi
  simpa only [mem_closedBall, dist_zero_right] using hi.self_of_nhds.2


theorem analyticAt_ultralim [FiniteDimensional ℂ X]
    (hb : ∀ᶠ p in (l : Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    AnalyticAt ℂ (fun y ↦ limUnder (l : Filter ι) fun i ↦ g i y) x := by
  let := FiniteDimensional.proper ℂ E
  refine analyticAt_of_joint (hb.mono fun _ h ↦ h.1) ?_
  obtain ⟨t, ht, u, hu, h⟩ := mem_prod_iff.mp hb
  filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
  exact tendsto_ultralim (mem_prod_iff.mpr ⟨_, ht, u, hy, h⟩)

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

