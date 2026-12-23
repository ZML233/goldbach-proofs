import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosureSeedEcEnv

/-!
# Arithmetic seeds export repair (arith_seeds)

Definitions are transcribed verbatim from the source snapshot
OAI/NumberTheory/RankCircuits/ (openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2):
Place/Basic, Place/Weak, Place/Residue, Place/Inertia, Place/Uniformizer, Place/Wild,
Place/Trace, Place/Lattice, Place/Frame, Frames/Basis, Analytic/Hartley.

Canonical namespace: Conjectures.Bsd.SeedPlace (rank_seeds.json SEED-PLACE / SEED-PLACE-API
root namespace). Aliases for the batch31 seed-place-api-a / seed-place-api-b export
contracts are provided under Conjectures.Bsd.SeedPlaceApi.
EC-Env core definitions come from the verified module Conjectures.Bsd.ClosureSeedEcEnv.

Root carrier theorem: Conjectures.Goldbach.BsdClosureExportArithSeedsV2
(source Place/Lattice.lean AdFrame.card_arch, with Arch inlined; Mathlib-only).
-/

noncomputable section

open NumberField Module Filter Real
open IsLocalRing
open scoped Classical

namespace Conjectures.Bsd.SeedPlace

/-! ## Support: multiplicative order helpers (source OAI.OrderedMultiplication) -/

private theorem mul_le_one_of_nonneg_right {M : Type*} [MonoidWithZero M] [Preorder M] {a b : M}
    [MulPosMono M] (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

/-! ## Place/Basic: Cp norm identities, integral subring and cofinite lemmas -/

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using norm_algebraMap (Cp p) (x : Padic p.val)

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_nat_unit {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

lemma cp_norm_int_le_one (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ ≤ 1 :=
  cp_norm_int .. ▸ Padic.norm_int_le_one _

def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) :=
  { carrier := {x | ‖x‖ ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    mul_mem' {x y} hx hy := by
      show ‖_‖ ≤ 1
      rw [norm_mul]
      exact mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  , add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    neg_mem' {x} hx := by simpa using hx
    mem_or_inv_mem' x := by
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }

@[simp] lemma Place.arch_abs (σ : Arch K) (x : K) : (Place.arch σ).abs x = ‖σ x‖ := rfl
@[simp] lemma Place.fin_abs (e : FinPlace K) (x : K) : (Place.fin e).abs x = ‖e.2 x‖ := rfl

lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by
  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

lemma cp_norm_nat_lt {x : ℕ} : ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_p_lt (p : Nat.Primes) : ‖(p.val : Cp p)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl

open Filter

def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma fun _ => Finset.univ

@[simp] lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by simp [finPlaces]

lemma cofinite_finPlace (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p,v⟩ := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v,hv⟩ := not_forall.mp hp
    exact ⟨⟨p,v⟩,hv,rfl⟩
  · intro h
    apply (finPlaces K h.toFinset).finite_toSet.subset
    rintro ⟨p,v⟩ hp
    simp
    exact ⟨v,hp⟩

lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ|v) hv
  · exact .inl ⟨σ,rfl⟩
  · exact .inr ⟨v,hv,rfl⟩

lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p in cofinite, ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop,h,hn⟩)

lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [hu, norm_mul] using h

lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abs x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at hi)

lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abs x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]

/-! ## Place/Weak: finite places, radical, padAV -/

omit [NumberField K] in
section
abbrev FinPlace.av (v : FinPlace K) : AbsoluteValue K ℝ := (Place.fin v).abs

lemma FinPlace.int_le (v : FinPlace K) (z : ℤ) : v.av z ≤ 1 := by
  change ‖v.2 (z : K)‖ ≤ 1
  rw [show v.2 (z : K) = (z : Cp v.1) from map_intCast v.2 z]
  exact cp_norm_int_le_one v.1 z

lemma FinPlace.ultra (v : FinPlace K) (x y : K) : v.av (x + y) ≤ max (v.av x) (v.av y) := by
  change ‖v.2 (x + y)‖ ≤ max ‖v.2 x‖ ‖v.2 y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max (v.2 x) (v.2 y)
end

def finRad (s : Finset Nat.Primes) : ℤ := ∏ q ∈ s, q.val

lemma finRad_ne (s : Finset Nat.Primes) : finRad s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast q.prop.ne_zero

lemma p_dvd_rad (s : Finset Nat.Primes) : (p.val : ℤ) ∣ finRad s ↔ p ∈ s := by
  rw [finRad, (Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h => ⟨p,h,dvd_rfl⟩

abbrev padAV (v : FinEmb K p) : AbsoluteValue K ℝ := FinPlace.av ⟨p,v⟩

/-! ## Place/Residue: residue field and padCenter/padBase -/

abbrev cpRes (p : Nat.Primes) := ResidueField (cpInt p)
abbrev cpRed (p : Nat.Primes) := residue (cpInt p)

def cpIntEmb (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)

def cpResEmb (v : FinEmb K p) : 𝓞 K →+* cpRes p := (cpRed p).comp (cpIntEmb v)

def padCenter (v : FinEmb K p) : Ideal (𝓞 K) := RingHom.ker (cpResEmb v)

def padBase (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

lemma padBase_card (p : Nat.Primes) : Nat.card (ℤ ⧸ padBase p) = p.val :=
  (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (by simp [Nat.card_eq_fintype_card])

/-! ## Place/Inertia: padTwist, padInertia, padE, padF -/

abbrev padTwist (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p := v.comp σ

abbrev padInertia (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)

lemma padF_pos [IsGalois ℚ K] : 0 < padF K p := by
  have h := Nat.prime_iff_prime_int.mp p.prop
  haveI : (padBase p).IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  exact Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

/-! ## Place/Uniformizer: padRadius -/

def padRadius (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  exp (-log p.val / padE K p)

lemma padRadius_pos (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : 0 < padRadius K p :=
  exp_pos _

/-! ## Place/Wild / Place/Trace: PadTrace.stable, Index, IsDual -/

namespace PadTrace

def stable (v : FinEmb K p) : Subgroup Gal(K/ℚ) where
  carrier := {σ | ∀ x, ‖v (σ x)‖ = ‖v x‖}
  one_mem' := fun _ => rfl
  mul_mem' {σ τ} h g := fun x => (h (τ x)).trans (g x)
  inv_mem' {σ} h x := by simpa using (h (σ⁻¹ x)).symm

abbrev Index (K : Type*) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

def IsDual (p : Nat.Primes) (y : K) : Prop :=
  ∀ x : 𝓞 K, ‖(Algebra.trace ℚ K (x * y) : Cp p)‖ ≤ 1

end PadTrace

/-! ## Place/Lattice: AdFrame.lat, Chart, Healthy -/

namespace Divisor

variable (a b : Divisor K) (v : Place K)

instance : Neg (Divisor K) := ⟨fun a => {
  val := fun v => -a v
  cofinite := by simpa using a.cofinite
  consistent := by intro _ _ h; rw [a.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    exact ⟨x⁻¹, by rw [map_inv₀, norm_inv, hx, exp_neg]⟩
}⟩

instance : Sub (Divisor K) := ⟨fun a b => {
  val := fun v => a v - b v
  cofinite := by filter_upwards [a.cofinite, b.cofinite] with v ha hb; simp [ha, hb]
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    obtain ⟨y,hy⟩ := b.realized v
    exact ⟨x * y⁻¹, by simp [map_mul, map_inv₀, norm_mul, norm_inv, hx, hy, exp_sub, div_eq_mul_inv]⟩
}⟩

@[simp] lemma neg_apply : (-a) v = -a v := rfl
@[simp] lemma sub_apply : (a-b) v = a v - b v := rfl

def prin (x : K) : Divisor K where
  val v := log (v.abs x)
  cofinite := cofinite_log x
  consistent := by intro _ _ h; rw [h]
  realized v := by
    by_cases h : x = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨x, (exp_log ((Place.fin v).abs.pos h)).symm⟩

@[simp] lemma prin_apply (x : K) (v : Place K) : prin x v = log (v.abs x) := rfl

end Divisor

namespace AdFrame

def lat (a : Divisor K) : Submodule ℤ K :=
  { carrier := {x | ∀ v : FinPlace K, v.av x ≤ exp (a (.fin v))}
    zero_mem' := fun v => by rw [map_zero]; positivity
  , add_mem' hx hy v := (v.ultra ..).trans (max_le (hx v) (hy v))
    smul_mem' z x hx v := by
      rw [zsmul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)).trans (hx v) }

abbrev Chart (a : Divisor K) := Basis (Arch K) ℤ (lat a)

def Polar (a : Divisor K) (y : K) : Prop :=
  ∀ x : lat a, ∃ z : ℤ, Algebra.traceForm ℚ K x y = z

lemma card_arch : Fintype.card (Arch K) = finrank ℚ K := NumberField.Embeddings.card K ℂ

lemma polar_vector {a : Divisor K} (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ ∀ i, Algebra.traceForm ℚ K (b i) y = v i := by
  classical
  have h : LinearIndependent ℚ (fun i => (b i : K)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' (lat a).subtype (by simp))
  let c := basisOfLinearIndependentOfCardEqFinrank h card_arch
  have hc (i) : c i = b i := by simp [c, basisOfLinearIndependentOfCardEqFinrank]
  let y := ∑ j, (v j : ℚ) • c.traceDual j
  have e (i) : Algebra.traceForm ℚ K (b i) y = v i := by
    rw [← hc]
    simp only [y, map_sum, map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
    simp
  refine ⟨y,fun x => ⟨∑ i, b.repr x i * v i, ?_⟩,e⟩
  let f := (((Algebra.traceForm ℚ K).flip y).restrictScalars ℤ).comp (lat a).subtype
  change f x = _
  conv => lhs; rw [← b.sum_repr x, map_sum]
  have ef (i) : f (b i) = v i := e i
  simp only [map_smul, ef, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]

def Healthy (a : Divisor K) (x : K) : Prop :=
  ∀ p : Nat.Primes, - (finrank ℚ K : ℝ) * diffLog K p ≤
    ∑ v : FinEmb K p, (a - Divisor.prin x) (.fin ⟨p,v⟩)

end AdFrame

/-! ## Analytic/Hartley + Place/Frame: hart, coord, mat, gl, flatCost, basisFactor -/

def hart (σ : Arch K) : K →+ ℝ where
  toFun x := (σ x).re + (σ x).im
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem hart_def (σ : Arch K) (x : K) : hart σ x = (σ x).re + (σ x).im := rfl

theorem hart_star (σ : Arch K) (x : K) :
    hart (star σ) x = (σ x).re - (σ x).im := by
  simp [hart_def, sub_eq_add_neg]

section
variable [NumberField K]

private theorem sum_avg_star (f : Arch K → ℝ) :
    ∑ σ, f σ = ∑ σ, (f σ + f (star σ))/2 := by
  have h : ∑ σ, f (star σ) = ∑ σ, f σ := Equiv.sum_comp (star_involutive.toPerm _) f
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

theorem hart_pairing (x y : K) :
    ∑ σ : Arch K, hart σ x * hart (star σ) y = (Algebra.trace ℚ K (x*y) : ℝ) := by
  have h : (Algebra.trace ℚ K (x*y) : ℂ) = ∑ σ : Arch K, σ (x*y) := by
    simpa using (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x*y)).trans
      (Equiv.sum_comp (RingHom.equivRatAlgHom K ℂ).symm (fun σ : Arch K ↦ σ (x*y)))
  rw [sum_avg_star, ← Complex.ratCast_re, h, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_star, hart_star, hart_star, hart_def, hart_def, map_mul, Complex.mul_re]
  ring

end

namespace Frames

def zv {n : Type*} (x : n → ℤ) : n → ℝ := fun i => (x i : ℝ)

def basisFactor (d : ℕ) : ℝ := (8 * (d:ℝ)^4)^Nat.clog 2 d

end Frames

namespace AdFrame

open Frames Matrix

lemma arch_abs_star (σ : Arch K) :
    (Place.arch (star σ)).abs = (Place.arch σ).abs := by
  ext x
  simp [Place.arch_abs]

lemma star_apply (a : Divisor K) (σ : Arch K) : a (.arch (star σ)) = a (.arch σ) :=
  a.consistent (arch_abs_star _)

variable {a : Divisor K}

def coord (a : Divisor K) (σ : Arch K) : K →+ ℝ where
  toFun x := exp (-a (.arch σ)) * hart σ x
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

lemma coord_def (a : Divisor K) (σ : Arch K) (x : K) :
    coord a σ x = exp (-a (.arch σ)) * hart σ x := rfl

def mat (b : Chart a) : Matrix (Arch K) (Arch K) ℝ := .of fun σ i => coord a σ (b i)

lemma coord_pair (a : Divisor K) (x y : K) :
    ∑ σ, coord a σ x * coord (-a) (star σ) y = (Algebra.traceForm ℚ K x y : ℝ) := by
  rw [Algebra.traceForm_apply, ← hart_pairing]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coord_def, coord_def, Divisor.neg_apply, neg_neg, star_apply, mul_mul_mul_comm,
    ← exp_add, neg_add_cancel, exp_zero, one_mul]

lemma mat_polar (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ (mat b)ᵀ *ᵥ (fun σ => coord (-a) (star σ) y) = zv v := by
  obtain ⟨y,h,e⟩ := polar_vector b v
  refine ⟨y,h,funext fun i => ?_⟩
  simpa [e, mulVec, dotProduct, mat, zv] using coord_pair a (b i) y

lemma mat_unit (b : Chart a) : IsUnit (mat b) := by
  choose y _ h using fun j : Arch K => mat_polar b (fun i => if i = j then 1 else 0)
  rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
  refine ⟨.of (fun σ j => coord (-a) (star σ) (y j)), ?_⟩
  ext i j
  simpa [mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply,transpose_apply,zv] using congrFun (h j) i

def gl (b : Chart a) : GL (Arch K) ℝ := (mat_unit b).unit

def flatCost (K : Type*) [Field K] [NumberField K] :=
  10 * (1 + log (finrank ℚ K))^2 + rdLog K

end AdFrame

end Conjectures.Bsd.SeedPlace

/-! ## Root carrier theorem (Mathlib-only statement) -/

namespace Conjectures.Goldbach

/-- Carrier: source Place/Lattice.lean AdFrame.card_arch, with Arch inlined
(Arch K = K ->+* C). -/
theorem BsdClosureExportArithSeedsV2 (K : Type*) [Field K] [NumberField K] :
    Fintype.card (K →+* ℂ) = Module.finrank ℚ K :=
  NumberField.Embeddings.card K ℂ

end Conjectures.Goldbach

/-! ## Batch31 contract aliases: namespace Conjectures.Bsd.SeedPlaceApi -/

namespace Conjectures.Bsd.SeedPlaceApi

open Conjectures.Bsd.SeedPlace (Cp Arch FinEmb FinPlace Place)

variable {K : Type*} [Field K] [NumberField K]

abbrev cpInt (p : Nat.Primes) : ValuationSubring (Cp p) := Conjectures.Bsd.SeedPlace.cpInt p

abbrev cpRes (p : Nat.Primes) := Conjectures.Bsd.SeedPlace.cpRes p

abbrev cpRed (p : Nat.Primes) := Conjectures.Bsd.SeedPlace.cpRed p

abbrev cpIntEmb {p : Nat.Primes} (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  Conjectures.Bsd.SeedPlace.cpIntEmb v

abbrev cpResEmb {p : Nat.Primes} (v : FinEmb K p) : 𝓞 K →+* cpRes p :=
  Conjectures.Bsd.SeedPlace.cpResEmb v

abbrev padCenter {p : Nat.Primes} (v : FinEmb K p) : Ideal (𝓞 K) :=
  Conjectures.Bsd.SeedPlace.padCenter v

abbrev padBase (p : Nat.Primes) : Ideal ℤ := Conjectures.Bsd.SeedPlace.padBase p

abbrev padTwist {p : Nat.Primes} (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p :=
  Conjectures.Bsd.SeedPlace.padTwist v σ

abbrev padInertia {p : Nat.Primes} (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Conjectures.Bsd.SeedPlace.padInertia v

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  Conjectures.Bsd.SeedPlace.padE K p

abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  Conjectures.Bsd.SeedPlace.padF K p

abbrev padAV {p : Nat.Primes} (v : FinEmb K p) : AbsoluteValue K ℝ :=
  Conjectures.Bsd.SeedPlace.padAV v

abbrev padRadius (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  Conjectures.Bsd.SeedPlace.padRadius K p

abbrev finRad (s : Finset Nat.Primes) : ℤ := Conjectures.Bsd.SeedPlace.finRad s

abbrev FinPlace.av (v : FinPlace K) : AbsoluteValue K ℝ :=
  Conjectures.Bsd.SeedPlace.FinPlace.av v

namespace PadTrace

abbrev stable {p : Nat.Primes} (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Conjectures.Bsd.SeedPlace.PadTrace.stable v

abbrev Index (K : Type*) [Field K] [NumberField K] :=
  Conjectures.Bsd.SeedPlace.PadTrace.Index K

abbrev IsDual (p : Nat.Primes) (y : K) : Prop :=
  Conjectures.Bsd.SeedPlace.PadTrace.IsDual p y

end PadTrace

namespace AdFrame

open Conjectures.Bsd.SeedPlace (Divisor)

variable {a : Divisor K}

abbrev lat (a : Divisor K) : Submodule ℤ K :=
  Conjectures.Bsd.SeedPlace.AdFrame.lat a

abbrev Chart (a : Divisor K) :=
  Conjectures.Bsd.SeedPlace.AdFrame.Chart a

abbrev Healthy (a : Divisor K) (x : K) : Prop :=
  Conjectures.Bsd.SeedPlace.AdFrame.Healthy a x

abbrev coord (a : Divisor K) (σ : Arch K) : K →+ ℝ :=
  Conjectures.Bsd.SeedPlace.AdFrame.coord a σ

abbrev mat (b : Chart a) : Matrix (Arch K) (Arch K) ℝ :=
  Conjectures.Bsd.SeedPlace.AdFrame.mat b

abbrev gl (b : Chart a) : GL (Arch K) ℝ :=
  Conjectures.Bsd.SeedPlace.AdFrame.gl b

abbrev flatCost (K : Type*) [Field K] [NumberField K] :=
  Conjectures.Bsd.SeedPlace.AdFrame.flatCost K

end AdFrame

namespace Frames

abbrev basisFactor (d : ℕ) : ℝ := Conjectures.Bsd.SeedPlace.Frames.basisFactor d

end Frames

abbrev basisFactor (d : ℕ) : ℝ := Conjectures.Bsd.SeedPlace.Frames.basisFactor d

end Conjectures.Bsd.SeedPlaceApi
