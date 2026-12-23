import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring.RingNF
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M016
import Conjectures.Erdos.MerelMaximalWeil.M018
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022

section Src_DotTwoChevalleyPort036

noncomputable section

open Polynomial IsDedekindDomain WithZero IsLocalRing

open scoped Polynomial

namespace AlgebraicCurve

namespace Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

instance : v.adicValuation.IsRankOneDiscrete :=
  IsDiscreteValuationRing.isRankOneDiscrete v.toValuationSubring F

instance : v.adicValuation.IsTrivialOn K :=
  Valuation.IsTrivialOn.of_le_one v.adicValuation fun a =>
    v.mem_iff_adicValuation_le_one.mp (v.algebraMap_mem' a)

theorem isEquiv_adicValuation_of_valuationSubring_eq {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ}
    (h : w.valuationSubring = v.toValuationSubring) : w.IsEquiv v.adicValuation :=
  (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (h.trans v.adicValuation_valuationSubring.symm)

theorem mem_maximalIdeal_iff_adicValuation_lt_one (a : v.toValuationSubring) :
    a ∈ IsLocalRing.maximalIdeal v.toValuationSubring ↔ v.adicValuation (a : F) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← v.adicValuation_coe_eq_one_iff,
    lt_iff_le_and_ne]
  have hle : v.adicValuation (a : F) ≤ 1 := v.mem_iff_adicValuation_le_one.mp a.2
  tauto

theorem ord_eq_zero_iff_adicValuation_eq_one {f : F} (hf : f ≠ 0) :
    v.ord f = 0 ↔ v.adicValuation f = 1 := by
  simp only [ord, neg_eq_zero]
  constructor
  · intro h
    have h2 := exp_log (v.adicValuation_ne_zero hf)
    rw [h, exp_zero] at h2
    exact h2.symm
  · intro h
    rw [h, log_one]

section OfHeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
  [Algebra K R] [IsScalarTower K R F]

theorem isEquiv_adicValuation_ofHeightOneSpectrum (w : HeightOneSpectrum R) :
    (w.valuation F).IsEquiv (ofHeightOneSpectrum (K := K) w).adicValuation :=
  (ofHeightOneSpectrum (K := K) w).isEquiv_adicValuation_of_valuationSubring_eq rfl

theorem ofHeightOneSpectrum_injective :
    Function.Injective (ofHeightOneSpectrum (K := K) (F := F) (R := R)) := by
  intro w w' h
  refine HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F) ?_
  refine (isEquiv_adicValuation_ofHeightOneSpectrum (K := K) (F := F) w).trans ?_
  rw [h]
  exact (isEquiv_adicValuation_ofHeightOneSpectrum (K := K) (F := F) w').symm

theorem ord_ofHeightOneSpectrum_ne_zero_iff (w : HeightOneSpectrum R) {q : R} (hq : q ≠ 0) :
    (ofHeightOneSpectrum (K := K) (F := F) w).ord (algebraMap R F q) ≠ 0 ↔ q ∈ w.asIdeal := by
  have hq' : algebraMap R F q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hq
  rw [ne_eq, (ofHeightOneSpectrum (K := K) w).ord_eq_zero_iff_adicValuation_eq_one hq',
    ← (isEquiv_adicValuation_ofHeightOneSpectrum (K := K) (F := F) w).eq_one_iff_eq_one,
    HeightOneSpectrum.valuation_eq_one_iff_notMem, not_not]

end OfHeightOneSpectrum

end Place

namespace RationalFunctionField

variable (K : Type*) [Field K]

def heightOneSpectrumOfIrreducible {p : K[X]} (hp : Irreducible p) :
    HeightOneSpectrum K[X] where
  asIdeal := Ideal.span {p}
  isPrime := (PrincipalIdealRing.isMaximal_of_irreducible hp).isPrime
  ne_bot := by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
@[simp]
theorem heightOneSpectrumOfIrreducible_asIdeal {p : K[X]} (hp : Irreducible p) :
    (heightOneSpectrumOfIrreducible K hp).asIdeal = Ideal.span {p} := rfl

theorem exists_irreducible_span (w : HeightOneSpectrum K[X]) :
    ∃ p : K[X], Irreducible p ∧ w.asIdeal = Ideal.span {p} := by
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal w.asIdeal).principal
  rw [Ideal.submodule_span_eq] at hp
  refine ⟨p, ?_, hp⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact w.ne_bot (hp.trans (Ideal.span_singleton_eq_bot.mpr rfl))
  have hpr := w.isPrime
  rw [hp] at hpr
  exact ((Ideal.span_singleton_prime hp0).mp hpr).irreducible

def finitePlace {p : K[X]} (hp : Irreducible p) : Place K (RatFunc K) :=
  Place.ofHeightOneSpectrum (heightOneSpectrumOfIrreducible K hp)

theorem finitePlace_def {p : K[X]} (hp : Irreducible p) :
    finitePlace K hp = Place.ofHeightOneSpectrum (heightOneSpectrumOfIrreducible K hp) := rfl

section ResidueDegree

theorem ord_finitePlace_ne_zero_iff {p : K[X]} (hp : Irreducible p) {q : K[X]} (hq : q ≠ 0) :
    (finitePlace K hp).ord (algebraMap K[X] (RatFunc K) q) ≠ 0 ↔ p ∣ q := by
  rw [finitePlace, Place.ord_ofHeightOneSpectrum_ne_zero_iff (K := K) _ hq,
    heightOneSpectrumOfIrreducible_asIdeal, Ideal.mem_span_singleton]

theorem algebraMap_mem_ofHeightOneSpectrum (w : HeightOneSpectrum K[X]) (q : K[X]) :
    algebraMap K[X] (RatFunc K) q ∈
      (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).toValuationSubring :=
  (Place.mem_iff_adicValuation_le_one _).mpr
    ((Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := K)
      (F := RatFunc K) w).le_one_iff_le_one.mp (w.valuation_le_one q))

def residueOfHeightOneSpectrum (w : HeightOneSpectrum K[X]) :
    K[X] →+* (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ResidueField :=
  (IsLocalRing.residue _).comp
    ((algebraMap K[X] (RatFunc K)).codRestrict
      (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).toValuationSubring.toSubring
      (algebraMap_mem_ofHeightOneSpectrum K w))

theorem residueOfHeightOneSpectrum_apply (w : HeightOneSpectrum K[X]) (q : K[X]) :
    residueOfHeightOneSpectrum K w q = IsLocalRing.residue _
      ⟨algebraMap K[X] (RatFunc K) q, algebraMap_mem_ofHeightOneSpectrum K w q⟩ := rfl

theorem ker_residueOfHeightOneSpectrum (w : HeightOneSpectrum K[X]) :
    RingHom.ker (residueOfHeightOneSpectrum K w) = w.asIdeal := by
  ext q
  rw [RingHom.mem_ker, residueOfHeightOneSpectrum_apply, IsLocalRing.residue_eq_zero_iff,
    Place.mem_maximalIdeal_iff_adicValuation_lt_one,
    ← (Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := K)
      (F := RatFunc K) w).lt_one_iff_lt_one]
  exact HeightOneSpectrum.valuation_lt_one_iff_mem w q

theorem surjective_residueOfHeightOneSpectrum (w : HeightOneSpectrum K[X]) :
    Function.Surjective (residueOfHeightOneSpectrum K w) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  have hxval : w.valuation (RatFunc K) x ≤ 1 :=
    (Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := K)
      (F := RatFunc K) w).le_one_iff_le_one.mpr ((Place.mem_iff_adicValuation_le_one _).mp hx)
  have hden_ne : algebraMap K[X] (RatFunc K) x.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr x.denom_ne_zero
  have hmul : x * algebraMap K[X] (RatFunc K) x.denom = algebraMap K[X] (RatFunc K) x.num :=
    ((div_eq_iff hden_ne).mp x.num_div_denom).symm
  have hden : x.denom ∉ w.asIdeal := by
    intro hd
    have hnum : x.num ∉ w.asIdeal := by
      intro hn
      refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
      obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom x
      exact hab ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_left _ _ hd)
    have h1 : w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) x.num) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem w).mpr hnum
    refine absurd h1 (ne_of_lt ?_)
    calc w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) x.num)
        = w.valuation (RatFunc K) x
            * w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) x.denom) := by
          rw [← map_mul, hmul]
      _ ≤ w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) x.denom) :=
          mul_le_of_le_one_left' hxval
      _ < 1 := (HeightOneSpectrum.valuation_lt_one_iff_mem w x.denom).mpr hd
  have hmax : w.asIdeal.IsMaximal := IsPrime.to_maximal_ideal w.ne_bot
  obtain ⟨t, ht⟩ : ∃ t : K[X], x.denom * t - 1 ∈ w.asIdeal := by
    obtain ⟨b, c, hc, hbc⟩ := hmax.exists_inv hden
    refine ⟨b, ?_⟩
    rw [show x.denom * b - 1 = -c by linear_combination hbc]
    exact neg_mem hc
  refine ⟨x.num * t, ?_⟩
  rw [residueOfHeightOneSpectrum_apply, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, Place.mem_maximalIdeal_iff_adicValuation_lt_one]
  change (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).adicValuation
    (algebraMap K[X] (RatFunc K) (x.num * t) - x) < 1
  rw [← (Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := K)
      (F := RatFunc K) w).lt_one_iff_lt_one]
  have key : algebraMap K[X] (RatFunc K) (x.num * t) - x
      = x * algebraMap K[X] (RatFunc K) (x.denom * t - 1) := by
    rw [map_sub, map_mul, map_mul, map_one, mul_sub, mul_one, ← mul_assoc, hmul]
  rw [key, map_mul]
  calc w.valuation (RatFunc K) x
        * w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) (x.denom * t - 1))
      ≤ w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) (x.denom * t - 1)) :=
        mul_le_of_le_one_left' hxval
    _ < 1 := (HeightOneSpectrum.valuation_lt_one_iff_mem w _).mpr ht

def residueFieldEquivOfHeightOneSpectrum (w : HeightOneSpectrum K[X]) :
    (K[X] ⧸ w.asIdeal) ≃ₐ[K]
      (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ResidueField := by
  refine AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq
    (ker_residueOfHeightOneSpectrum K w).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_residueOfHeightOneSpectrum K w))) ?_
  intro a
  rw [show (algebraMap K (K[X] ⧸ w.asIdeal)) a
      = Ideal.Quotient.mk w.asIdeal (algebraMap K K[X] a) from rfl]
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, residueOfHeightOneSpectrum_apply]
  exact congrArg (IsLocalRing.residue _)
    (Subtype.ext (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) a).symm)

theorem deg_ofHeightOneSpectrum {w : HeightOneSpectrum K[X]} {p : K[X]}
    (hw : w.asIdeal = Ideal.span {p}) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).deg = p.natDegree := by
  rw [Place.deg, ← (residueFieldEquivOfHeightOneSpectrum K w).toLinearEquiv.finrank_eq, hw]
  exact finrank_quotient_span_eq_natDegree

theorem deg_finitePlace {p : K[X]} (hp : Irreducible p) :
    (finitePlace K hp).deg = p.natDegree :=
  deg_ofHeightOneSpectrum K (heightOneSpectrumOfIrreducible_asIdeal K hp)

end ResidueDegree

def placeOfPoint (a : K) : Place K (RatFunc K) :=
  finitePlace K (irreducible_X_sub_C a)

theorem placeOfPoint_def (a : K) :
    placeOfPoint K a = finitePlace K (irreducible_X_sub_C a) := rfl

theorem placeOfPoint_eq_ofHeightOneSpectrum (a : K) :
    placeOfPoint K a
      = Place.ofHeightOneSpectrum (heightOneSpectrumOfIrreducible K (irreducible_X_sub_C a)) :=
  rfl

theorem placeOfPoint_injective : Function.Injective (placeOfPoint K) := by
  intro a b h
  have h2 : heightOneSpectrumOfIrreducible K (irreducible_X_sub_C a)
      = heightOneSpectrumOfIrreducible K (irreducible_X_sub_C b) :=
    Place.ofHeightOneSpectrum_injective (K := K) (F := RatFunc K) h
  have h3 : Ideal.span {(X : K[X]) - C a} = Ideal.span {(X : K[X]) - C b} := by
    have := congrArg HeightOneSpectrum.asIdeal h2
    simpa using this
  have h4 : ((X : K[X]) - C a) ∣ (X - C b) :=
    (Ideal.span_singleton_eq_span_singleton.mp h3).dvd
  have h5 : (X - C b).IsRoot a := dvd_iff_isRoot.mp h4
  have h6 : a - b = 0 := by simpa [IsRoot] using h5
  exact sub_eq_zero.mp h6
@[simp]
theorem deg_placeOfPoint (a : K) : (placeOfPoint K a).deg = 1 := by
  rw [placeOfPoint, deg_finitePlace, natDegree_X_sub_C]

end RationalFunctionField

end AlgebraicCurve

end

end Src_DotTwoChevalleyPort036

section Src_DotTwoGroupLikePort07

section


open scoped TensorProduct

universe u v

theorem HopfAlgebra.exists_subalgebra_pow_char_pow_isReduced
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    ∃ (r : ℕ) (K' : Subalgebra k H), K' ≤ K ∧ K'.FG ∧ IsReduced ↥K' ∧
      (K' : Set H) = {y : H | ∃ x ∈ K, y = x ^ p ^ r} ∧
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') := by
  classical
  have hp : p.Prime := Fact.out
  have : Algebra.FiniteType k ↥K := ⟨(Subalgebra.fg_top K).mpr hfg⟩
  have : IsNoetherianRing ↥K := Algebra.FiniteType.isNoetherianRing k ↥K
  obtain ⟨m, hm⟩ := IsNoetherianRing.isNilpotent_nilradical ↥K
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m ≤ p ^ r := ⟨m, (Nat.lt_pow_self hp.one_lt).le⟩
  have hq0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hadd : ∀ x y : H, (x + y) ^ p ^ r = x ^ p ^ r + y ^ p ^ r := by
    rcases subsingleton_or_nontrivial H with hH | hH
    · intro x y; exact Subsingleton.elim _ _
    · have : CharP H p := charP_of_injective_algebraMap (algebraMap k H).injective p
      intro x y; exact add_pow_char_pow x y p r
  have hadd₂ : ∀ x y : H ⊗[k] H, (x + y) ^ p ^ r = x ^ p ^ r + y ^ p ^ r := by
    rcases subsingleton_or_nontrivial (H ⊗[k] H) with hH | hH
    · intro x y; exact Subsingleton.elim _ _
    · have : CharP (H ⊗[k] H) p :=
        charP_of_injective_algebraMap (algebraMap k (H ⊗[k] H)).injective p
      intro x y; exact add_pow_char_pow x y p r
  have hroot : ∀ c : k, ∃ d : k, d ^ p ^ r = c := fun c =>
    ⟨(frobeniusEquiv k p).symm^[r] c, iterate_frobeniusEquiv_symm_pow_p_pow k p c r⟩
  have hSpow (x : H) (n : ℕ) :
      HopfAlgebra.antipode k (x ^ n) = (HopfAlgebra.antipode k x) ^ n :=
    map_pow (HopfAlgebra.antipodeAlgHom k H) x n
  let K' : Subalgebra k H :=
    { carrier := {y : H | ∃ x ∈ K, y = x ^ p ^ r}
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, K.mul_mem hx hy, (mul_pow x y _).symm⟩
      one_mem' := ⟨1, K.one_mem, (one_pow _).symm⟩, add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, K.add_mem hx hy, (hadd x y).symm⟩
      zero_mem' := ⟨0, K.zero_mem, (zero_pow hq0).symm⟩
      algebraMap_mem' := fun c => by
        obtain ⟨d, hd⟩ := hroot c
        exact ⟨algebraMap k H d, K.algebraMap_mem d, by rw [← map_pow, hd]⟩ }
  have memK' : ∀ y : H, y ∈ K' ↔ ∃ x ∈ K, y = x ^ p ^ r := fun _ => Iff.rfl
  have hpowK' : ∀ x ∈ K, x ^ p ^ r ∈ K' := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨r, K', ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact K.pow_mem hx _
  · obtain ⟨t, ht⟩ := hfg
    refine ⟨t.image fun x => x ^ p ^ r, le_antisymm ?_ ?_⟩
    · apply Algebra.adjoin_le
      intro y hy
      rw [Finset.coe_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hpowK' x (ht ▸ Algebra.subset_adjoin hx)
    · rintro _ ⟨x, hx, rfl⟩
      rw [← ht] at hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
          apply Algebra.subset_adjoin
          rw [Finset.coe_image]
          exact ⟨y, hy, rfl⟩
      | algebraMap c => rw [← map_pow]; exact Subalgebra.algebraMap_mem _ _
      | add y z _ _ hy hz => rw [hadd]; exact Subalgebra.add_mem _ hy hz
      | mul y z _ _ hy hz => rw [mul_pow]; exact Subalgebra.mul_mem _ hy hz
  · refine ⟨fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := hy
    obtain ⟨x, hx, hxq⟩ := (memK' y).mp y.2
    have hyn : (y : H) ^ n = 0 := by
      exact congrArg Subtype.val hn
    have hxn : (⟨x, hx⟩ : ↥K) ∈ nilradical ↥K := by
      refine ⟨p ^ r * n, Subtype.ext ?_⟩
      change x ^ (p ^ r * n) = 0
      rw [pow_mul, ← hxq]
      exact hyn
    have hxm : x ^ m = 0 := by
      have h1 := Ideal.pow_mem_pow hxn m
      rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at h1
      exact congrArg Subtype.val h1
    apply Subtype.ext
    change (y : H) = 0
    rw [hxq, ← Nat.add_sub_cancel' hr, pow_add, hxm, zero_mul]
  · rintro _ ⟨x, hx, rfl⟩
    have hpow : ∀ t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
        t ^ p ^ r ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b} := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem s hs =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hs
          rw [Algebra.TensorProduct.tmul_pow]
          exact Submodule.subset_span ⟨_, hpowK' a ha, _, hpowK' b hb, rfl⟩
      | zero => rw [zero_pow hq0]; exact Submodule.zero_mem _
      | add s t _ _ hs ht => rw [hadd₂]; exact Submodule.add_mem _ hs ht
      | smul c s _ hs => rw [smul_pow]; exact Submodule.smul_mem _ _ hs
    have : Coalgebra.comul (R := k) (x ^ p ^ r) = (Coalgebra.comul (R := k) x) ^ p ^ r := by
      rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply]
    rw [this]
    exact hpow _ (hΔ x hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hSpow]
    exact hpowK' _ (hS x hx)

end

section


noncomputable section

theorem HopfAlgebra.isReduced_of_finiteType_of_isAlgClosed_of_charZero
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (A : Type*) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A] :
    IsReduced A := by
  refine isReduced_ofLocalizationMaximal A ?_
  intro J hJ
  obtain ⟨χ, hχ⟩ : ∃ χ : A →ₐ[K] K, J = RingHom.ker χ.toRingHom := by
    have : J.IsMaximal := hJ
    let : Field (A ⧸ J) := Ideal.Quotient.field J
    have : Algebra.FiniteType K (A ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective
    have : Module.Finite K (A ⧸ J) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ J)
    have hbij : Function.Bijective (algebraMap K (A ⧸ J)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : K ≃ₐ[K] (A ⧸ J) := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ J)) hbij
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K J), ?_⟩
    ext a
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
    rw [show ∀ x, e.symm.toAlgHom x = e.symm x from fun _ => rfl,
      map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
  subst hχ
  have : (RingHom.ker χ.toRingHom).IsPrime := RingHom.ker_isPrime χ.toRingHom
  have : IsDomain (Localization.AtPrime (RingHom.ker χ.toRingHom)) :=
    HopfAlgebra.isDomain_localization_atPrime_ker_algHom_of_finiteType_of_charZero K A χ
  infer_instance

end

end

section


open scoped TensorProduct

theorem HopfAlgebra.isReduced_of_finiteType_of_charZero
    (K : Type*) [Field K] [CharZero K]
    (A : Type*) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A] :
    IsReduced A := by
  let Ω := AlgebraicClosure K
  have : IsReduced (Ω ⊗[K] A) :=
    HopfAlgebra.isReduced_of_finiteType_of_isAlgClosed_of_charZero Ω (Ω ⊗[K] A)
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : A →ₐ[K] Ω ⊗[K] A) :=
    Algebra.TensorProduct.includeRight_injective (R := K) (A := Ω) (B := A)
      (algebraMap K Ω).injective
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : A →ₐ[K] Ω ⊗[K] A).toRingHom hinj

end

end Src_DotTwoGroupLikePort07

section Src_DotTwoNYLL09

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def nsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (x : SchemeHomOver t f) : SchemeHomOver t f :=
  Nat.rec (G.one t) (fun _ ih => G.mul t ih x) n
@[simp]
theorem nsmul_zero (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.nsmul t 0 x = G.one t :=
  rfl
@[simp]
theorem nsmul_succ (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    G.nsmul t (n + 1) x = G.mul t (G.nsmul t n x) x :=
  rfl

theorem nsmul_one_apply (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.nsmul t 1 x = x := by
  change G.mul t (G.one t) x = x
  exact G.one_mul t x

theorem nsmul_unit (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) :
    G.nsmul t n (G.one t) = G.one t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsmul_succ, ih, G.mul_one]

theorem nsmul_natural (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (n : ℕ) (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.nsmul t n x) = G.nsmul t' n (schemeHomOverComp ψ hψ x) := by
  induction n with
  | zero =>
      change schemeHomOverComp ψ hψ (G.one t) = G.one t'
      exact G.one_natural t t' ψ hψ
  | succ n ih =>
      calc schemeHomOverComp ψ hψ (G.nsmul t (n + 1) x)
          = schemeHomOverComp ψ hψ (G.mul t (G.nsmul t n x) x) := rfl
        _ = G.mul t' (schemeHomOverComp ψ hψ (G.nsmul t n x)) (schemeHomOverComp ψ hψ x) :=
            G.mul_natural t t' ψ hψ _ _
        _ = G.mul t' (G.nsmul t' n (schemeHomOverComp ψ hψ x)) (schemeHomOverComp ψ hψ x) := by
            rw [ih]
        _ = G.nsmul t' (n + 1) (schemeHomOverComp ψ hψ x) := rfl

def IsTorsionPoint (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) : Prop :=
  G.nsmul t n x = G.one t

theorem isTorsionPoint_def (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    G.IsTorsionPoint t n x ↔ G.nsmul t n x = G.one t :=
  Iff.rfl

def torsionSubset (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) : Set (SchemeHomOver t f) :=
  {x | G.IsTorsionPoint t n x}
@[simp]
theorem mem_torsionSubset (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    x ∈ G.torsionSubset t n ↔ G.IsTorsionPoint t n x :=
  Iff.rfl

theorem isTorsionPoint_unit (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) :
    G.IsTorsionPoint t n (G.one t) :=
  G.nsmul_unit t n

theorem isTorsionPoint_one_iff (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.IsTorsionPoint t 1 x ↔ x = G.one t := by
  change G.nsmul t 1 x = G.one t ↔ x = G.one t
  rw [G.nsmul_one_apply]

theorem isTorsionPoint_schemeHomOverComp (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (n : ℕ) {x : SchemeHomOver t f}
    (hx : G.IsTorsionPoint t n x) :
    G.IsTorsionPoint t' n (schemeHomOverComp ψ hψ x) := by
  change G.nsmul t' n (schemeHomOverComp ψ hψ x) = G.one t'
  rw [← G.nsmul_natural t t' ψ hψ n x, hx]
  exact G.one_natural t t' ψ hψ

theorem mapsTo_torsionSubset_schemeHomOverComp (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (n : ℕ) :
    Set.MapsTo (schemeHomOverComp ψ hψ) (G.torsionSubset t n) (G.torsionSubset t' n) :=
  fun _ hx => G.isTorsionPoint_schemeHomOverComp t t' ψ hψ n hx

abbrev idPoint : SchemeHomOver f f :=
  ⟨𝟙 A, Category.id_comp f⟩

def schemeNsmul (G : RelativeGroupLaw R f) (n : ℕ) : A ⟶ A :=
  (G.nsmul f n idPoint).1

theorem schemeNsmul_over (G : RelativeGroupLaw R f) (n : ℕ) :
    G.schemeNsmul n ≫ f = f :=
  (G.nsmul f n idPoint).2

abbrev schemeKer (G : RelativeGroupLaw R f) (n : ℕ) : Scheme.{u} :=
  pullback (G.schemeNsmul n) (G.one (𝟙 (Spec (CommRingCat.of R)))).1

abbrev schemeKerStr (G : RelativeGroupLaw R f) (n : ℕ) :
    G.schemeKer n ⟶ Spec (CommRingCat.of R) :=
  pullback.snd (G.schemeNsmul n) (G.one (𝟙 (Spec (CommRingCat.of R)))).1

section PointEvaluationPowers

variable (L : RelativeGroupLaw R f)


theorem pointGroup_pow_eq_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f)
    (n : ℕ) :
    let _ : Group (SchemeHomOver t f) := L.pointGroup t; x ^ n = L.nsmul t n x := by
  intro pointGroup
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

theorem pointEval_idPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    :
    (NeronModelInfra.schemeHomOverComp x (RelativeGroupLaw.idPoint (f := f))) = x :=
  Subtype.ext (Category.comp_id _)

end PointEvaluationPowers

end RelativeGroupLaw

end GoodReductionJacobian

end

end Src_DotTwoNYLL09

section Src_DotTwoNYLLUFD08

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsRegularLocalRing_quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem

open IsLocalRing RingTheory
open scoped Pointwise

namespace W2RLR

universe u v

theorem maximalIdeal_ne_bot_of_ringKrullDim_pos (R : Type u) [CommRing R] [IsLocalRing R] (hdim : 0
  < ringKrullDim R) :
    maximalIdeal R ≠ ⊥ := by
  intro hbot
  rw [ringKrullDim_eq_zero_of_isField
    (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)] at hdim
  exact hdim.false

namespace No4PatchingCore

section FromABFreeness
variable {R : Type u} [CommRing R]

theorem isLocalRing_quotient_span_singleton [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) :=
  RegularQuotientEngine.isLocalRing_quotient_span_singleton R hx

theorem exists_ringKrullDim_eq_natCast (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) :=
  RegularQuotientEngine.exists_ringKrullDim_eq_natCast R

end FromABFreeness

section Exchange0
variable (R : Type u) [CommRing R]

theorem exists_finite_span_eq_maximalIdeal_mem [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ S : Set R, x ∈ S ∧ S.Finite ∧ S.ncard ≤ (maximalIdeal R).spanFinrank ∧
      Ideal.span S = maximalIdeal R :=
  RegularQuotientEngine.exists_span_eq_maximalIdeal_ncard_le R hx hx2

end Exchange0

section PrimeAvoidance

theorem maximalIdeal_notMem_minimalPrimes_of_ringKrullDim_pos
    (R : Type u) [CommRing R] [IsLocalRing R] (hdim : 0 < ringKrullDim R) :
    maximalIdeal R ∉ minimalPrimes R := by
  intro hmem
  have hall : ∀ p : PrimeSpectrum R, p.asIdeal = maximalIdeal R := fun p =>
    le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
      (hmem.2 ⟨p.isPrime, bot_le⟩ (IsLocalRing.le_maximalIdeal p.isPrime.ne_top))
  have : Subsingleton (PrimeSpectrum R) :=
    ⟨fun p q => PrimeSpectrum.ext ((hall p).trans (hall q).symm)⟩
  have heq : ringKrullDim R = 0 := by
    rw [ringKrullDim]
    have : Nonempty (PrimeSpectrum R) := ⟨⟨maximalIdeal R, inferInstance⟩⟩
    let : Unique (PrimeSpectrum R) := uniqueOfSubsingleton (Classical.arbitrary _)
    exact Order.krullDim_eq_zero_of_unique
  rw [heq] at hdim
  exact hdim.false

theorem exists_parameter_notMem_minimalPrimes
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p :=
  open IsRegularLocalRing_isDomain.W2RLR.No4PatchingCore renaming
    exists_parameter_notMem_minimalPrimes → sharedProof in
  sharedProof R hdim

end PrimeAvoidance

section DimensionDrop

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem annihilator_self_eq_bot (R : Type u) [CommRing R] : Module.annihilator R R = ⊥ :=
  Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R R)

theorem ringKrullDim_quotSMulTop_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R :=
  IsLocalRing.ringKrullDim_quotSMulTop_add_one_of_forall_minimalPrimes_notMem hx hxmin

theorem ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
    hx hxmin

end DimensionDrop

section QuotientRegularity

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

theorem isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
        (maximalIdeal R).spanFinrank :=
  open IsRegularLocalRing_isDomain.W2RLR.No4PatchingCore renaming
    isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes →
      quotientRegularity in
  quotientRegularity R hx hx2 hxmin

end QuotientRegularity

section MatsumuraDomain

theorem isDomain_of_isRegularLocalRing_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → IsDomain R :=
  fun _ R _ _ _ => IsRegularLocalRing.isDomain R

theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux ((maximalIdeal R).spanFinrank) R rfl

end MatsumuraDomain

end No4PatchingCore

end W2RLR

open IsLocalRing

end IsRegularLocalRing_quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularLocalRing_quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
open IsLocalRing RingTheory
open scoped Pointwise
open IsLocalRing
theorem
  IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
    (R : Type*) [CommRing R] [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank :=
  W2RLR.No4PatchingCore.isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes R
    hx hx2 hxmin
end
end ProofImplementation

end Src_DotTwoNYLLUFD08

section Src_DotTwoNeronPort054

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Opposite

structure Scheme.TwoAffineOpenCover (X : Scheme.{u}) where

  U0 : X.Opens

  U1 : X.Opens

  isAffineOpen_U0 : IsAffineOpen U0

  isAffineOpen_U1 : IsAffineOpen U1

  sup_eq_top : U0 ⊔ U1 = ⊤

  isAffineOpen_inf : IsAffineOpen (U0 ⊓ U1)

namespace Scheme.TwoAffineOpenCover

theorem cover_ext {X : Scheme.{u}} {𝒱 𝒱' : X.TwoAffineOpenCover}
    (h0 : 𝒱.U0 = 𝒱'.U0) (h1 : 𝒱.U1 = 𝒱'.U1) : 𝒱 = 𝒱' := by
  cases 𝒱
  cases 𝒱'
  cases h0
  cases h1
  rfl

abbrev specMap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : Spec (.of A) ⟶ Spec (.of
    R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

abbrev algebraOfHom (c : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom.toAlgebra

theorem algebraMap_algebraOfHom (c : X ⟶ Spec (.of R)) (U : X.Opens) (r : R) :
    (algebraOfHom c U).algebraMap r = (c.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of
      R)).inv.hom r) :=
  rfl

def restrictAlgHom (c : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    letI := algebraOfHom c U; letI := algebraOfHom c V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  letI := algebraOfHom c U; letI := algebraOfHom c V
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun r => by
      change (c.appLE ⊤ U le_top ≫ X.presheaf.map (homOfLE h).op).hom _ = (c.appLE ⊤ V le_top).hom _
      exact congrArg
        (fun φ => φ.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))
        (Scheme.Hom.appLE_map c (U := ⊤) (V := U) le_top (homOfLE h).op) }

variable (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))

def cover : TwoChartCech.Cover.{u, u} R :=
  letI := algebraOfHom c 𝒱.U0; letI := algebraOfHom c 𝒱.U1; letI := algebraOfHom c (𝒱.U0 ⊓ 𝒱.U1)
  { A0 := Γ(X, 𝒱.U0)
    A1 := Γ(X, 𝒱.U1)
    A01 := Γ(X, 𝒱.U0 ⊓ 𝒱.U1)
    ρ0 := restrictAlgHom c inf_le_left
    ρ1 := restrictAlgHom c inf_le_right }

theorem cover_A0 : (𝒱.cover c).A0 = Γ(X, 𝒱.U0) := rfl
theorem cover_A1 : (𝒱.cover c).A1 = Γ(X, 𝒱.U1) := rfl
theorem cover_A01 : (𝒱.cover c).A01 = Γ(X, 𝒱.U0 ⊓ 𝒱.U1) := rfl
theorem cover_ρ0_apply (x : (𝒱.cover c).A0) :
    (𝒱.cover c).ρ0 x = (X.presheaf.map (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).op).hom x := rfl
theorem cover_ρ1_apply (x : (𝒱.cover c).A1) :
    (𝒱.cover c).ρ1 x = (X.presheaf.map (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).op).hom x
      := rfl

abbrev structureSheafSections : TwoChartCech.Sections (𝒱.cover c) := (𝒱.cover c).structureSheaf

abbrev lineBundleSections (t : (𝒱.cover c).A01ˣ) : TwoChartCech.Sections (𝒱.cover c) :=
  (𝒱.cover c).lineBundle t

omit [CommRing R] in
theorem res_res {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (x : Γ(X, V₁)) :
    (X.presheaf.map (homOfLE h₃₂).op).hom ((X.presheaf.map (homOfLE h₂₁).op).hom x) =
      (X.presheaf.map (homOfLE (h₃₂.trans h₂₁)).op).hom x := by
  rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem restrict_mem_H0 (s : Γ(X, ⊤)) :
    ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s,
      (X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s)
      ∈ (𝒱.structureSheafSections c).H0 := by
  refine (TwoChartCech.Sections.mem_H0_iff _ _).mpr ?_
  change (X.presheaf.map (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).op).hom
      ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s)
    = ((1 : Γ(X, 𝒱.U0 ⊓ 𝒱.U1)ˣ) : Γ(X, 𝒱.U0 ⊓ 𝒱.U1)) •
      (X.presheaf.map (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).op).hom
        ((X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s)
  rw [Units.val_one, one_smul, res_res, res_res]

def toH0 : letI := algebraOfHom c ⊤; Γ(X, ⊤) →ₗ[R] (𝒱.structureSheafSections c).H0 :=
  letI := algebraOfHom c ⊤; letI := algebraOfHom c 𝒱.U0; letI := algebraOfHom c 𝒱.U1
  LinearMap.codRestrict _
    (((restrictAlgHom c (le_top : 𝒱.U0 ≤ ⊤)).toLinearMap).prod
      ((restrictAlgHom c (le_top : 𝒱.U1 ≤ ⊤)).toLinearMap))
    (fun s => 𝒱.restrict_mem_H0 c s)

theorem toH0_apply_coe (s : Γ(X, ⊤)) :
    letI := algebraOfHom c ⊤
    ((𝒱.toH0 c s : (𝒱.structureSheafSections c).M0 × (𝒱.structureSheafSections c).M1)) =
      ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s,
        (X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s) := rfl

section Pullback

variable (A : Type u) [CommRing A] [Algebra R A]

theorem isAffineHom_fst : IsAffineHom (Limits.pullback.fst c (specMap R A)) :=
  letI : MorphismProperty.IsStableUnderBaseChange @IsAffineHom :=
    AlgebraicGeometry.isAffineHom_isStableUnderBaseChange
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback _ _).flip inferInstance

def pullback : (Limits.pullback c (specMap R A)).TwoAffineOpenCover :=
  haveI := isAffineHom_fst c A
  { U0 := (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ 𝒱.U0
    U1 := (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ 𝒱.U1
    isAffineOpen_U0 := 𝒱.isAffineOpen_U0.preimage _
    isAffineOpen_U1 := 𝒱.isAffineOpen_U1.preimage _
    sup_eq_top := by rw [← Scheme.Hom.preimage_sup, 𝒱.sup_eq_top]; rfl
    isAffineOpen_inf := by rw [← Scheme.Hom.preimage_inf]; exact 𝒱.isAffineOpen_inf.preimage _ }

@[simp] theorem pullback_U0 : (𝒱.pullback c A).U0 = (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ
    𝒱.U0 := rfl
@[simp] theorem pullback_U1 : (𝒱.pullback c A).U1 = (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ
    𝒱.U1 := rfl

end Pullback

end Scheme.TwoAffineOpenCover

end AlgebraicGeometry

end

end Src_DotTwoNeronPort054

section Src_DotTwoNeronPort083

section IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes

end IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes
theorem IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) : P.height = 1 :=
  Ideal.height_eq_one_of_isDiscreteValuationRing_localization_atPrime P
    (IsIntegrallyClosed.isDiscreteValuationRing_localization_of_mem_associatedPrimes hx P hP)
end
end ProofImplementation

end IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes

section IsIntegrallyClosed_mem_minimalPrimes_of_mem_associatedPrimes

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsIntegrallyClosed_mem_minimalPrimes_of_mem_associatedPrimes

end IsIntegrallyClosed_mem_minimalPrimes_of_mem_associatedPrimes
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsIntegrallyClosed_mem_minimalPrimes_of_mem_associatedPrimes
theorem IsIntegrallyClosed.mem_minimalPrimes_of_mem_associatedPrimes
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    {x : A} (hx : x ≠ 0) (P : Ideal A) [P.IsPrime]
    (hP : P ∈ associatedPrimes A (A ⧸ Ideal.span {x})) : P ∈ (Ideal.span {x}).minimalPrimes := by
  have h1 : P.height = 1 := IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes hx P hP
  have hle : Ideal.span {x} ≤ P := by
    have h := (show IsAssociatedPrime P (A ⧸ Ideal.span {x}) from hP).annihilator_le
    rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at h
  have hbelow : ∀ q : Ideal A, q.IsPrime → q < P → q = ⊥ := by
    intro q hq hlt
    have := hq
    have hPle : P.height ≤ ((1 : ℕ) : ℕ∞) := by rw [h1]; norm_cast
    have hlt1 : q.height < ((1 : ℕ) : ℕ∞) := (Ideal.height_le_iff.mp hPle) q hq hlt
    have h0 : q.height = 0 := by
      apply Order.lt_one_iff.mp
      exact_mod_cast hlt1
    have hmin : q ∈ (⊥ : Ideal A).minimalPrimes := Ideal.height_eq_zero_iff.mp h0
    simpa [Ideal.minimalPrimes_eq_subsingleton_self] using hmin
  refine ⟨⟨‹P.IsPrime›, hle⟩, fun q hq hqP => ?_⟩
  rcases lt_or_eq_of_le hqP with hlt | rfl
  · exfalso
    have hqbot := hbelow q hq.1 hlt
    apply hx
    have hxq : x ∈ q := hq.2 (Ideal.subset_span rfl)
    simpa [hqbot] using hxq
  · exact le_rfl
end
end ProofImplementation

end IsIntegrallyClosed_mem_minimalPrimes_of_mem_associatedPrimes

section IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one

end IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one
theorem IsIntegrallyClosed.exists_algebraMap_eq_of_forall_height_eq_one
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (x : K)
    (hx : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      ∃ r s : R, s ∉ p ∧ x * algebraMap R K s = algebraMap R K r) :
    ∃ r : R, algebraMap R K r = x := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  by_cases hab : b ∣ a
  · obtain ⟨d, rfl⟩ := hab
    exact ⟨d, by rw [map_mul, mul_div_cancel_left₀ _ hbK]⟩
  exfalso
  have ha : Ideal.Quotient.mk (Ideal.span {b}) a ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨p, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ ha
  have := hp.isPrime
  have h1 : p.height = 1 := IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes hb0 p hp
  obtain ⟨r, s, hs, hrs⟩ := hx p h1
  have hsa : s * a = b * r := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, ← hrs]
    field_simp
  refine hs (hle ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact ⟨r, hsa⟩
end
end ProofImplementation

end IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one

section IsIntegrallyClosed_mem_range_algebraMap_of_forall_height_eq_one

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsIntegrallyClosed_mem_range_algebraMap_of_forall_height_eq_one

end IsIntegrallyClosed_mem_range_algebraMap_of_forall_height_eq_one
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsIntegrallyClosed_mem_range_algebraMap_of_forall_height_eq_one
theorem IsIntegrallyClosed.mem_range_algebraMap_of_forall_height_eq_one
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (x : K)
    (hx : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ a s : R, s ∉ P ∧ x * algebraMap R K s = algebraMap R K a) :
    x ∈ Set.range (algebraMap R K) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0
  by_contra hnot
  have ha : a ∉ Ideal.span {b} := by
    intro hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact hnot ⟨c, by rw [← hc, map_mul, mul_div_assoc, div_self hbK, mul_one]⟩
  have hcls : Ideal.Quotient.mk (Ideal.span {b}) a ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hcls
  have := hP.isPrime
  have hP1 : P.height = 1 := IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes hb0 P hP
  obtain ⟨a', s, hs, hxs⟩ := hx P hP.isPrime hP1
  apply hs
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  have hK : algebraMap R K (s * a) = algebraMap R K (a' * b) := by
    rw [map_mul, map_mul, ← hxs]
    field_simp
  have hR : s * a = a' * b := hinj hK
  exact Ideal.mem_span_singleton'.mpr ⟨a', hR.symm⟩
end
end ProofImplementation

end IsIntegrallyClosed_mem_range_algebraMap_of_forall_height_eq_one

end Src_DotTwoNeronPort083

section Src_DotTwoNeronPort114

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HenselianOrthogonalIdempotents

universe u v

section hensSplitHelpers

open IsLocalRing

theorem hensSplit_comap_map_mk {S : Type v} [CommRing S] {K m : Ideal S} (hK : K ≤ m) :
    (m.map (Ideal.Quotient.mk K)).comap (Ideal.Quotient.mk K) = m := by
  rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hK]

theorem hensSplit_isMaximal_map_mk {S : Type v} [CommRing S] {K m : Ideal S} (hm : m.IsMaximal)
    (hK : K ≤ m) : (m.map (Ideal.Quotient.mk K)).IsMaximal := by
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk K)
    Ideal.Quotient.mk_surjective hm
    with h | h
  · exfalso
    apply hm.ne_top
    rw [← hensSplit_comap_map_mk hK, h, Ideal.comap_top]
  · exact h

theorem hensSplit_map_maximalIdeal_le {R : Type u} [CommRing R] [IsLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] (m : Ideal S) (hm : m.IsMaximal) :
    (maximalIdeal R).map (algebraMap R S) ≤ m := by
  rw [Ideal.map_le_iff_le_comap]
  have := hm
  have hmax : (m.comap (algebraMap R S)).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) (S := S) m
  rw [IsLocalRing.eq_maximalIdeal hmax]

theorem hensSplit_isArtinianRing_fibre {R : Type u} [CommRing R] [IsLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] :
    IsArtinianRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  set J : Ideal S := (maximalIdeal R).map (algebraMap R S) with hJ
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field _
  have hJR : ∀ r ∈ maximalIdeal R, algebraMap R (S ⧸ J) r = 0 := by
    intro r hr
    rw [IsScalarTower.algebraMap_apply R S (S ⧸ J), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr
  let : Algebra k (S ⧸ J) := (Ideal.Quotient.lift _ (algebraMap R (S ⧸ J)) hJR).toAlgebra
  have : IsScalarTower R k (S ⧸ J) := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  have : Module.Finite k (S ⧸ J) := Module.Finite.of_restrictScalars_finite R k (S ⧸ J)
  exact IsArtinianRing.of_finite k (S ⧸ J)

theorem hensSplit_finite_maximalSpectrum {R : Type u} [CommRing R] [IsLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] : Finite (MaximalSpectrum S) := by
  set J : Ideal S := (maximalIdeal R).map (algebraMap R S) with hJ
  have : IsArtinianRing (S ⧸ J) := hensSplit_isArtinianRing_fibre
  let F : MaximalSpectrum S → MaximalSpectrum (S ⧸ J) := fun m =>
    ⟨m.asIdeal.map (Ideal.Quotient.mk J),
      hensSplit_isMaximal_map_mk m.isMaximal (hensSplit_map_maximalIdeal_le (R := R) _ m.isMaximal)⟩
  refine Finite.of_injective F ?_
  intro m₁ m₂ h
  have h2 : (m₁.asIdeal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) =
      (m₂.asIdeal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := by
    have := congrArg MaximalSpectrum.asIdeal h
    simp only [F] at this
    rw [this]
  rw [hensSplit_comap_map_mk (hensSplit_map_maximalIdeal_le (R := R) _ m₁.isMaximal),
    hensSplit_comap_map_mk (hensSplit_map_maximalIdeal_le (R := R) _ m₂.isMaximal)] at h2
  exact MaximalSpectrum.ext h2

theorem hensSplit_isIdempotentElem_eq_zero_or_one {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h | h
  · right
    exact h.mul_left_cancel (by rw [mul_one]; exact ha.eq)
  · left
    have : (1 - a) * a = (1 - a) * 0 := by rw [mul_zero, sub_mul, one_mul, ha.eq, sub_self]
    exact h.mul_left_cancel this

theorem hensSplit_isIdempotentElem_eq_of_mk_eq {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] {a b : S}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) a =
      Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) b) : a = b :=
  (HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite
      (Ideal.Quotient.mk _ a) (ha.map _)).unique ⟨ha, rfl⟩ ⟨hb, h.symm⟩

theorem hensSplit_isLocalRing_quotient {S : Type v} [CommRing S] (e : S) (m : Ideal S) (hm :
  m.IsMaximal)
    (h1 : 1 - e ∈ m) (h2 : ∀ m' : Ideal S, m'.IsMaximal → m' ≠ m → e ∈ m') :
    IsLocalRing (S ⧸ Ideal.span {1 - e}) := by
  apply IsLocalRing.of_unique_max_ideal
  set K : Ideal S := Ideal.span {1 - e} with hKdef
  have hK : K ≤ m := by
    rw [hKdef, Ideal.span_le, Set.singleton_subset_iff]
    exact h1
  refine ⟨m.map (Ideal.Quotient.mk K), hensSplit_isMaximal_map_mk hm hK, ?_⟩
  intro N hN
  have hNc : (N.comap (Ideal.Quotient.mk K)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
  have heq : N.comap (Ideal.Quotient.mk K) = m := by
    by_contra hne
    have he : e ∈ N.comap (Ideal.Quotient.mk K) := h2 _ hNc hne
    have hKmem : 1 - e ∈ K := Ideal.subset_span (Set.mem_singleton _)
    have h1e : 1 - e ∈ N.comap (Ideal.Quotient.mk K) := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hKmem]
      exact N.zero_mem
    have : (1 : S) ∈ N.comap (Ideal.Quotient.mk K) := by
      have := add_mem h1e he
      rwa [sub_add_cancel] at this
    exact hNc.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  rw [← heq, Ideal.map_comap_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective]

end hensSplitHelpers
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HenselianOrthogonalIdempotents

namespace HenselianLocalRing

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HenselianOrthogonalIdempotents
universe u v

theorem exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] :
    ∃ (_ : Fintype (MaximalSpectrum S)) (e : MaximalSpectrum S → S),
      CompleteOrthogonalIdempotents e ∧
      (∀ m : MaximalSpectrum S, e m ∉ m.asIdeal) ∧
      (∀ m m' : MaximalSpectrum S, m ≠ m' → e m ∈ m'.asIdeal) ∧
      (∀ m : MaximalSpectrum S, IsLocalRing (S ⧸ Ideal.span {1 - e m})) := by
  classical
  have : Finite (MaximalSpectrum S) := hensSplit_finite_maximalSpectrum (R := R)
  let : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  set J : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S) with hJ
  have : IsArtinianRing (S ⧸ J) := hensSplit_isArtinianRing_fibre
  have hJle : ∀ m : MaximalSpectrum S, J ≤ m.asIdeal := fun m =>
    hensSplit_map_maximalIdeal_le (R := R) m.asIdeal m.isMaximal
  let P : MaximalSpectrum S → Type v := fun m => S ⧸ m.asIdeal
  let π : S →+* (∀ m, P m) := RingHom.pi fun m => Ideal.Quotient.mk m.asIdeal
  have hcop : Pairwise (Function.onFun IsCoprime fun m : MaximalSpectrum S => m.asIdeal) := by
    intro m m' h
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne m.isMaximal m'.isMaximal
      (fun h' => h (MaximalSpectrum.ext h'))
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop x
    exact ⟨r, funext hr⟩
  have hJπ : ∀ s ∈ J, π s = 0 := by
    intro s hs
    funext m
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJle m hs)
  let ψ : S ⧸ J →+* (∀ m, P m) := Ideal.Quotient.lift J π hJπ
  have hψmk : ∀ s, ψ (Ideal.Quotient.mk J s) = π s := fun s => Ideal.Quotient.lift_mk J π hJπ
  have hψ : Function.Surjective ψ := by
    intro x
    obtain ⟨s, hs⟩ := hπ x
    exact ⟨Ideal.Quotient.mk J s, by rw [hψmk, hs]⟩
  have hnil : ∀ x ∈ RingHom.ker ψ, IsNilpotent x := by
    intro x hx
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs : ∀ m : MaximalSpectrum S, s ∈ m.asIdeal := by
      intro m
      have h0 : π s = 0 := by rw [← hψmk]; exact hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 m)
    have hmem : Ideal.Quotient.mk J s ∈ Ring.jacobson (S ⧸ J) := by
      rw [← Ideal.jacobson_bot, Ideal.jacobson, Ideal.mem_sInf]
      rintro N ⟨-, hN⟩
      have := hN
      have hNc : (N.comap (Ideal.Quotient.mk J)).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      exact hs ⟨_, hNc⟩
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson (S ⧸ J)
    refine ⟨n, ?_⟩
    have := Ideal.pow_mem_pow hmem n
    rw [hn] at this
    simpa using this
  have hf : CompleteOrthogonalIdempotents fun m : MaximalSpectrum S => (Pi.single m 1 : ∀ m, P m) :=
    CompleteOrthogonalIdempotents.single P
  obtain ⟨ē, hē, hēf⟩ :=
    CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker ψ hnil hf (fun m => hψ _)
  have hex := fun m : MaximalSpectrum S =>
    (HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite (ē m) (hē.idem
      m)).exists
  choose e he hemk using hex
  have hπe : ∀ m m' : MaximalSpectrum S,
      Ideal.Quotient.mk m'.asIdeal (e m) = (Pi.single m 1 : ∀ m, P m) m' := by
    intro m m'
    have h1 : π (e m) = Pi.single m 1 := by
      rw [← hψmk, hemk]
      exact congrFun hēf m
    exact congrFun h1 m'
  have hnotMem : ∀ m : MaximalSpectrum S, e m ∉ m.asIdeal := by
    intro m hm
    have h1 := hπe m m
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, Pi.single_eq_same] at h1
    exact m.isMaximal.ne_top (Ideal.Quotient.zero_eq_one_iff.mp h1)
  have hmem : ∀ m m' : MaximalSpectrum S, m ≠ m' → e m ∈ m'.asIdeal := by
    intro m m' h
    have h1 := hπe m m'
    rw [Pi.single_eq_of_ne (Ne.symm h)] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hortho : OrthogonalIdempotents e := by
    refine ⟨he, ?_⟩
    intro m m' h
    refine hensSplit_isIdempotentElem_eq_of_mk_eq (R := R) ((he m).mul (he m'))
      (IsIdempotentElem.zero) ?_
    rw [map_mul, map_zero, hemk, hemk]
    exact hē.ortho h
  have hcomplete : ∑ m, e m = 1 := by
    refine hensSplit_isIdempotentElem_eq_of_mk_eq (R := R) hortho.isIdempotentElem_sum
      (IsIdempotentElem.one) ?_
    rw [map_sum, map_one]
    simp_rw [hemk]
    exact hē.complete
  refine ⟨inferInstance, e, ⟨hortho, hcomplete⟩, hnotMem, hmem, ?_⟩
  intro m
  refine hensSplit_isLocalRing_quotient (e m) m.asIdeal m.isMaximal ?_ ?_
  · have h1 := hπe m m
    rw [Pi.single_eq_same] at h1
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
  · intro m' hm' hne
    exact hmem m ⟨m', hm'⟩ (fun h => hne (congrArg MaximalSpectrum.asIdeal h).symm)
end HenselianLocalRing
end ProofImplementation

end Src_DotTwoNeronPort114

section Src_DotTwoNeronPort207

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

theorem ker_Spec_map_appTop {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    RingHom.ker (Spec.map φ).appTop.hom =
      (RingHom.ker φ.hom).map (ΓSpecIso R).inv.hom := by
  have hker : (RingHom.ker (Spec.map φ).appTop.hom).comap (ΓSpecIso R).inv.hom =
      RingHom.ker φ.hom := by
    calc
      (RingHom.ker (Spec.map φ).appTop.hom).comap (ΓSpecIso R).inv.hom =
          RingHom.ker (((ΓSpecIso R).inv ≫ (Spec.map φ).appTop).hom) :=
        RingHom.comap_ker _ _
      _ = RingHom.ker ((φ ≫ (ΓSpecIso S).inv).hom) :=
        congrArg (fun k : R ⟶ Γ(Spec S, ⊤) => RingHom.ker k.hom)
          (ΓSpecIso_inv_naturality φ).symm
      _ = RingHom.ker φ.hom :=
        RingHom.ker_comp_of_injective φ.hom
          (ConcreteCategory.bijective_of_isIso (ΓSpecIso S).inv).injective
  have hmap := congrArg (Ideal.map (ΓSpecIso R).inv.hom) hker
  rw [Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (ΓSpecIso R).inv).surjective] at hmap
  exact hmap

namespace Hom

theorem constToPresheaf_comp_Spec_map {R S : CommRingCat.{u}}
    {Y : Scheme.{u}} (g : Y ⟶ Spec S) (φ : R ⟶ S) (U : Y.Opens) :
    ((g ≫ Spec.map φ).constToPresheaf.app (op U)).hom =
      ((g.constToPresheaf.app (op U)).hom).comp φ.hom := by
  let aR : R ⟶ Γ(Spec R, ⊤) := (ΓSpecIso R).inv
  let aS : S ⟶ Γ(Spec S, ⊤) := (ΓSpecIso S).inv
  let b : Γ(Spec R, ⊤) ⟶ Γ(Spec S, ⊤) := (Spec.map φ).appTop
  let c : Γ(Spec S, ⊤) ⟶ Γ(Y, U) := g.appLE ⊤ U le_top
  let d : Γ(Spec R, ⊤) ⟶ Γ(Y, U) := (g ≫ Spec.map φ).appLE ⊤ U le_top
  have hd : d = b ≫ c := Hom.comp_appLE g (Spec.map φ) ⊤ U le_top
  have hb : aR ≫ b = φ ≫ aS := (ΓSpecIso_inv_naturality φ).symm
  have hcat : aR ≫ d = φ ≫ (aS ≫ c) :=
    (congrArg (fun k => aR ≫ k) hd).trans
      ((Category.assoc aR b c).symm.trans
        ((congrArg (fun k => k ≫ c) hb).trans (Category.assoc φ aS c)))
  exact congrArg CommRingCat.Hom.hom hcat

theorem constToPresheaf_comp_app {R : CommRingCat.{u}} {Y X : Scheme.{u}}
    (g : Y ⟶ X) (f : X ⟶ Spec R) (U : X.Opens) :
    (g.app U).hom.comp ((f.constToPresheaf.app (op U)).hom) =
      ((g ≫ f).constToPresheaf.app (op (g ⁻¹ᵁ U))).hom := by
  let a : R ⟶ Γ(Spec R, ⊤) := (ΓSpecIso R).inv
  let b : Γ(Spec R, ⊤) ⟶ Γ(X, U) := f.appLE ⊤ U le_top
  let c : Γ(X, U) ⟶ Γ(Y, g ⁻¹ᵁ U) := g.app U
  let d : Γ(Spec R, ⊤) ⟶ Γ(Y, g ⁻¹ᵁ U) := (g ≫ f).appLE ⊤ (g ⁻¹ᵁ U) le_top
  have hbc : b ≫ c = d :=
    (congrArg (fun k : Γ(X, U) ⟶ Γ(Y, g ⁻¹ᵁ U) => b ≫ k)
      (g.app_eq_appLE (U := U))).trans
        (Hom.appLE_comp_appLE g f ⊤ U (g ⁻¹ᵁ U) le_top le_rfl)
  have hcat : (a ≫ b) ≫ c = a ≫ d :=
    (Category.assoc a b c).trans (congrArg (fun k => a ≫ k) hbc)
  exact congrArg CommRingCat.Hom.hom hcat

theorem ker_app_of_closed_baseChange {R S : CommRingCat.{u}}
    {Y' Y : Scheme.{u}} (g : Y ⟶ Spec R) (g' : Y' ⟶ Spec S)
    (r : Y' ⟶ Y) (φ : R ⟶ S)
    (h : IsPullback r g' g (Spec.map φ)) (hφ : Function.Surjective φ.hom)
    (U : Y.Opens) (hU : IsAffineOpen U) :
    RingHom.ker (r.app U).hom =
      (RingHom.ker φ.hom).map (g.constToPresheaf.app (op U)).hom := by
  have hi : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hφ
  have hr : IsClosedImmersion r :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip hi
  have hker : r.ker = (Spec.map φ).ker.comap g := by
    calc
      r.ker = (h.isoPullback.hom ≫ pullback.fst g (Spec.map φ)).ker :=
        congrArg (fun k : Y' ⟶ Y => k.ker) h.isoPullback_hom_fst.symm
      _ = (pullback.fst g (Spec.map φ)).ker := Hom.ker_comp_of_isIso _ _
      _ = (Spec.map φ).ker.comap g :=
        IdealSheafData.ker_fst_of_isClosedImmersion (Spec.map φ) g
  calc
    RingHom.ker (r.app U).hom = r.ker.ideal ⟨U, hU⟩ := (r.ker_apply ⟨U, hU⟩).symm
    _ = ((Spec.map φ).ker.comap g).ideal ⟨U, hU⟩ :=
      congrArg (fun J : Y.IdealSheafData => J.ideal ⟨U, hU⟩) hker
    _ = ((Spec.map φ).ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩).map
        (g.appLE ⊤ U le_top).hom :=
      IdealSheafData.ideal_comap_of_le (Spec.map φ).ker g
        ⟨⊤, isAffineOpen_top (Spec R)⟩ ⟨U, hU⟩ le_top
    _ = (RingHom.ker φ.hom).map (g.constToPresheaf.app (op U)).hom := by
      let p : Γ(Spec R, ⊤) ⟶ Γ(Y, U) := g.appLE ⊤ U le_top
      have hbase : (Spec.map φ).ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩ =
          (RingHom.ker φ.hom).map (ΓSpecIso R).inv.hom :=
        ((Spec.map φ).ker_apply ⟨⊤, isAffineOpen_top (Spec R)⟩).trans (ker_Spec_map_appTop φ)
      exact (congrArg (fun J : Ideal Γ(Spec R, ⊤) => J.map p.hom) hbase).trans
        (Ideal.map_map _ _)

theorem surjective_app_of_closed_baseChange {R S : CommRingCat.{u}}
    {Y' Y : Scheme.{u}} (g : Y ⟶ Spec R) (g' : Y' ⟶ Spec S)
    (r : Y' ⟶ Y) (φ : R ⟶ S)
    (h : IsPullback r g' g (Spec.map φ)) (hφ : Function.Surjective φ.hom)
    (U : Y.Opens) (hU : IsAffineOpen U) : Function.Surjective (r.app U) := by
  have hi : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hφ
  have hr : IsClosedImmersion r :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip hi
  exact r.app_surjective U hU

theorem constToPresheaf_annihilates_of_quotient
    {A : Type u} [CommRing A] {Y : Scheme.{u}} (J : Ideal A)
    (g : Y ⟶ Spec (.of (A ⧸ J))) (U : Y.Opens) {a : A} (ha : a ∈ J) :
    (((g ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).constToPresheaf.app
      (op U)).hom) a = 0 := by
  rw [constToPresheaf_comp_Spec_map]
  change (g.constToPresheaf.app (op U)).hom (Ideal.Quotient.mk J a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

end Hom

end AlgebraicGeometry.Scheme

end

end Src_DotTwoNeronPort207

section Src_DotTwoPrimeSumLimit

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain Ideal.IsDedekindDomain
open scoped ENNReal
namespace DotTwoFrobeniusDensity.IdealSumLimit
open DotTwoFrobeniusDensity
section
variable (K : Type*) [Field K] [NumberField K]

lemma zetaTerm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ zetaTerm K s n := by
  unfold zetaTerm
  split
  · exact le_refl 0
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  simp only [idealCount]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOf_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma isBigO_sum_of_tendsto_div :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ))
      =O[atTop] (fun n => (n : ℝ) ^ (1:ℝ)) := by
  simp only [Real.rpow_one]
  rw [isBigO_iff]

  have hbdd : BddAbove (Set.range (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n)) :=
    (tendsto_sum_idealCount_div K).bddAbove_range
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg hn'.le,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  calc ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)
      = ((∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) * n := by field_simp
    _ ≤ C * n := mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) hn'.le
    _ ≤ max C 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn'.le

private lemma LSeriesSummable_idealCount {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
    ?_ (fun n => Nat.cast_nonneg _) zero_le_one (by simpa using hs)
  exact isBigO_sum_of_tendsto_div K

private lemma term_eq_ofReal_zetaTerm (s : ℝ) (n : ℕ) :
    LSeries.term (fun n => (idealCount K n : ℂ)) s n = (zetaTerm K s n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zetaTerm, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, zetaTerm, if_neg hn]
    have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le,
      Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv]

private lemma summable_zetaTerm {s : ℝ} (hs : 1 < s) : Summable (zetaTerm K s) := by
  have h : Summable fun n => ((zetaTerm K s n : ℝ) : ℂ) := by
    refine (LSeriesSummable_idealCount K hs).congr fun n => ?_
    exact term_eq_ofReal_zetaTerm K s n
  exact Complex.summable_ofReal.mp h

private def NormFiber (n : ℕ) : Type _ :=
  {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n}

private noncomputable def normFiberEquiv :
    (Σ n : ℕ, NormFiber K n) ≃ {I : Ideal (𝓞 K) // I ≠ ⊥} where
  toFun p := p.2.1
  invFun I := ⟨Ideal.absNorm I.1, I, rfl⟩
  left_inv p := by rcases p with ⟨n, I, rfl⟩; rfl
  right_inv I := rfl

private lemma tsum_normFiber (s : ℝ) (n : ℕ) :
    ∑' I : NormFiber K n, normRpow K s I.1.1 = ENNReal.ofReal (zetaTerm K s n) := by
  have hconst : ∀ I : NormFiber K n, normRpow K s I.1.1 = (n : ℝ≥0∞) ^ (-s) := fun I => by
    rw [normRpow, I.2]
  rw [tsum_congr hconst, ENNReal.tsum_const]
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (NormFiber K 0) := ⟨fun I => I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    simp [zetaTerm, ENat.card_eq_coe_natCard]
  · have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hequiv : NormFiber K n ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      { toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, fun h => hn (by rw [← I.2, h, Ideal.absNorm_bot])⟩, I.2⟩
        left_inv := fun I => rfl
        right_inv := fun I => rfl }
    have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOf_absNorm_eq n).to_subtype
    have hfin' : Finite (NormFiber K n) := Finite.of_equiv _ hequiv.symm
    rw [zetaTerm, if_neg hn, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hpos, ENat.card_eq_coe_natCard, Nat.card_congr hequiv]
    simp only [ENNReal.ofReal_natCast, idealCount]
    norm_cast

private lemma tsum_equiv' {α β : Type*} (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, f (e a) = ∑' b, f b := by
  refine le_antisymm (ENNReal.tsum_comp_le_tsum_of_injective e.injective f) ?_
  simpa using ENNReal.tsum_comp_le_tsum_of_injective e.symm.injective fun a => f (e a)

private lemma idealSum_eq_tsum_zetaTerm (s : ℝ) :
    idealSum K s = ∑' n : ℕ, ENNReal.ofReal (zetaTerm K s n) := by
  rw [idealSum, ← tsum_equiv' (normFiberEquiv K) (fun I => normRpow K s I.1),
    ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_normFiber K s n

private lemma dedekindZeta_eq_ofReal_tsum (s : ℝ) :
    dedekindZeta K s = ((∑' n, zetaTerm K s n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  exact tsum_congr fun n => term_eq_ofReal_zetaTerm K s n

private lemma idealSum_toReal_eq {s : ℝ} (hs : 1 < s) :
    (idealSum K s).toReal = ∑' n, zetaTerm K s n := by
  rw [idealSum_eq_tsum_zetaTerm,
    ← ENNReal.ofReal_tsum_of_nonneg (zetaTerm_nonneg K s) (summable_zetaTerm K hs),
    ENNReal.toReal_ofReal]
  exact tsum_nonneg (zetaTerm_nonneg K s)
end
end IdealSumLimit
end DotTwoFrobeniusDensity
section
open DotTwoFrobeniusDensity DotTwoFrobeniusDensity.IdealSumLimit
open DotTwoFrobeniusDensity
theorem DotTwoFrobeniusDensity.tendsto_sub_one_mul_idealSum_test (K : Type*) [Field K] [NumberField K] :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (idealSum K s).toReal)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (dedekindZeta_residue K)) := by
  rw [← Filter.tendsto_ofReal_iff]
  refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [idealSum_toReal_eq K hs, dedekindZeta_eq_ofReal_tsum]
  push_cast
  ring
end

end Src_DotTwoPrimeSumLimit

section Src_DotTwoTamePort040

namespace RamificationTheory

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

open scoped Pointwise Topology

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
variable [Algebra.IsAlgebraic K L]

omit [Algebra.IsAlgebraic K L] in
private theorem mem_decompositionGroup_iff_apply_mem
    (A : ValuationSubring L) (sigma : L ≃ₐ[K] L) :
    sigma ∈ decompositionGroup K A ↔
      ∀ x : L, sigma x ∈ A ↔ x ∈ A := by
  change sigma • A = A ↔ _
  constructor
  · intro hsigma x
    have hmem := congrArg (fun B : ValuationSubring L => sigma x ∈ B) hsigma
    change (sigma x ∈ sigma • A) = (sigma x ∈ A) at hmem
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] at hmem
    change (sigma⁻¹ (sigma x) ∈ A) = (sigma x ∈ A) at hmem
    have hinv : sigma⁻¹ (sigma x) = x := sigma.symm_apply_apply x
    rw [hinv] at hmem
    exact hmem.symm.to_iff
  · intro hsigma
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    simpa using (hsigma (sigma⁻¹ x)).symm

theorem decompositionGroup_isClosed
    (A : ValuationSubring L) :
    IsClosed (decompositionGroup K A : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun sigma hsigma => by
    rw [Set.mem_compl_iff, SetLike.mem_coe,
      mem_decompositionGroup_iff_apply_mem] at hsigma
    rcases Classical.not_forall.mp hsigma with ⟨x, hx⟩
    let E : IntermediateField K L := IntermediateField.adjoin K {x}
    let : FiniteDimensional K E :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral x)
    apply mem_nhds_iff.mpr
    refine ⟨sigma • (E.fixingSubgroup : Set (L ≃ₐ[K] L)), ?_, ?_, ?_⟩
    · intro tau htau
      rcases Set.mem_smul_set.mp htau with ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe,
        mem_decompositionGroup_iff_apply_mem]
      intro hmem
      apply hx
      have hgx : g x = x :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg x
          (IntermediateField.subset_adjoin (F := K) (S := {x}) (Set.mem_singleton x))
      simpa [AlgEquiv.mul_apply, hgx] using hmem x
    · exact E.fixingSubgroup_isOpen.smul sigma
    · exact ⟨1, E.fixingSubgroup.one_mem, mul_one _⟩

theorem inertiaGroupInAut_isClosed
    (A : ValuationSubring L) :
    IsClosed (inertiaGroupInAut K A : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun sigma hsigma => by
    rw [Set.mem_compl_iff, SetLike.mem_coe] at hsigma
    by_cases hD : sigma ∈ decompositionGroup K A
    · let delta : decompositionGroup K A := ⟨sigma, hD⟩
      have hdelta : delta ∉ inertiaGroup K A := by
        intro hI
        exact hsigma ⟨delta, hI, rfl⟩
      have haction : residueAction K A delta ≠ 1 := by
        simpa [← residueAction_ker (K := K) A, MonoidHom.mem_ker] using hdelta
      obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp haction
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      let E : IntermediateField K L := IntermediateField.adjoin K {(x : L)}
      let : FiniteDimensional K E :=
        IntermediateField.adjoin.finiteDimensional
          (Algebra.IsIntegral.isIntegral (x : L))
      apply mem_nhds_iff.mpr
      refine ⟨sigma • (E.fixingSubgroup : Set (L ≃ₐ[K] L)), ?_,
        E.fixingSubgroup_isOpen.smul sigma,
        ⟨1, E.fixingSubgroup.one_mem, mul_one _⟩⟩
      rintro tau ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe]
      rintro ⟨i, hi, hitau⟩
      have hgx : g (x : L) = (x : L) :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (x : L)
          (IntermediateField.subset_adjoin (F := K) (S := {(x : L)}) (Set.mem_singleton (x : L)))
      have hiAction : residueAction K A (i : decompositionGroup K A) = 1 := by
        exact MonoidHom.mem_ker.mp
          ((residueAction_ker (K := K) A).symm ▸ hi)
      apply hy
      have happ := DFunLike.congr_fun hiAction (IsLocalRing.residue A x)
      change i • IsLocalRing.residue A x = IsLocalRing.residue A x at happ
      change delta • IsLocalRing.residue A x = IsLocalRing.residue A x
      have heq := DFunLike.congr_fun hitau (x : L)
      have hsmul : i • x = delta • x := by
        apply Subtype.ext
        change
          (((i : decompositionGroup K A) : L ≃ₐ[K] L) (x : L)) =
            ((delta : L ≃ₐ[K] L) (x : L))
        simpa [AlgEquiv.mul_apply, hgx] using heq
      change
        IsLocalRing.residue A (delta • x) = IsLocalRing.residue A x
      rw [← hsmul]
      exact happ
    · apply mem_nhds_iff.mpr
      refine ⟨(decompositionGroup K A : Set (L ≃ₐ[K] L))ᶜ, ?_,
        isOpen_compl_iff.mpr (decompositionGroup_isClosed K A), ?_⟩
      · intro tau htau
        rw [Set.mem_compl_iff, SetLike.mem_coe] at htau ⊢
        rintro ⟨i, _hi, rfl⟩
        exact htau (i : decompositionGroup K A).property
      · simpa only [Set.mem_compl_iff, SetLike.mem_coe] using hD

theorem ramificationGroupInAut_isClosed
    (A : ValuationSubring L) :
    IsClosed (ramificationGroupInAut K A : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun sigma hsigma => by
    rw [Set.mem_compl_iff, SetLike.mem_coe] at hsigma
    by_cases hI : sigma ∈ inertiaGroupInAut K A
    · rcases hI with ⟨delta, hdeltaI, hdelta⟩
      subst sigma
      let i : inertiaGroup K A := ⟨delta, hdeltaI⟩
      have hiR : i ∉ ramificationGroup K A := by
        intro hR
        exact hsigma ⟨i, hR, rfl⟩
      rw [mem_ramificationGroup_iff] at hiR
      rcases Classical.not_forall.mp hiR with ⟨x, hx⟩
      let E : IntermediateField K L := IntermediateField.adjoin K {(x : L)}
      let : FiniteDimensional K E :=
        IntermediateField.adjoin.finiteDimensional
          (Algebra.IsIntegral.isIntegral (x : L))
      apply mem_nhds_iff.mpr
      refine ⟨((delta : L ≃ₐ[K] L) •
          (E.fixingSubgroup : Set (L ≃ₐ[K] L))), ?_,
        E.fixingSubgroup_isOpen.smul _,
        ⟨1, E.fixingSubgroup.one_mem, mul_one _⟩⟩
      rintro tau ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe]
      rintro ⟨j, hjR, hjtau⟩
      have hgx : g (x : L) = (x : L) :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (x : L)
          (IntermediateField.subset_adjoin (F := K) (S := {(x : L)}) (Set.mem_singleton (x : L)))
      apply hx
      have hjx := (mem_ramificationGroup_iff (K := K) A j).mp hjR x
      have heq := DFunLike.congr_fun hjtau (x : L)
      have hquot :
          automorphismUnitQuotient K A (i : decompositionGroup K A) x =
            automorphismUnitQuotient K A (j : decompositionGroup K A) x := by
        have hmap :
            Units.mapEquiv
                (((i : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x =
              Units.mapEquiv
                (((j : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x := by
          apply Units.ext
          simpa [AlgEquiv.mul_apply, hgx] using heq.symm
        unfold automorphismUnitQuotient
        rw [hmap]
      rw [hquot]
      exact hjx
    · apply mem_nhds_iff.mpr
      refine ⟨(inertiaGroupInAut K A : Set (L ≃ₐ[K] L))ᶜ, ?_,
        isOpen_compl_iff.mpr (inertiaGroupInAut_isClosed K A), ?_⟩
      · intro tau htau
        rw [Set.mem_compl_iff, SetLike.mem_coe] at htau ⊢
        rintro ⟨i, _hi, rfl⟩
        exact htau ⟨(i : inertiaGroup K A), i.property, rfl⟩
      · simpa only [Set.mem_compl_iff, SetLike.mem_coe] using hI

theorem inertiaField_fixingSubgroup_eq
    [IsGalois K L] (A : ValuationSubring L) :
    (inertiaField K A).fixingSubgroup = inertiaGroupInAut K A := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) :=
    ⟨inertiaGroupInAut K A, inertiaGroupInAut_isClosed K A⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

theorem ramificationField_fixingSubgroup_eq
    [IsGalois K L] (A : ValuationSubring L) :
    (ramificationField K A).fixingSubgroup = ramificationGroupInAut K A := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) :=
    ⟨ramificationGroupInAut K A, ramificationGroupInAut_isClosed K A⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

end ValuationSubring
end HilbertRamification

end
end RamificationTheory

end Src_DotTwoTamePort040

section Src_DotTwoTamePort056

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_exists_factor_of_coeff_mem_span_singleton
    {R : Type*} [CommRing R] {a : R} {P : R[X]}
    (hP : ∀ i : ℕ, P.coeff i ∈ Ideal.span ({a} : Set R)) :
    ∃ Q : R[X], P = Polynomial.C a * Q := by
  have hdvd : ∀ i : ℕ, a ∣ P.coeff i := by
    intro i
    simpa [Ideal.mem_span_singleton] using hP i
  exact (Polynomial.C_dvd_iff_dvd_coeff a P).2 hdvd

theorem henselFactorization_coeff_mem_span_singleton_pow_of_factor
    {R : Type*} [CommRing R] {π : R} {n : ℕ} {P Q : R[X]}
    (hfactor : P = Polynomial.C (π ^ n) * Q) :
    ∀ i : ℕ, P.coeff i ∈ Ideal.span ({π ^ n} : Set R) := by
  intro i
  rw [hfactor, Polynomial.coeff_C_mul]
  refine Ideal.mem_span_singleton'.mpr ⟨Q.coeff i, ?_⟩
  ring

theorem henselFactorization_coeff_mem_span_pow_of_factor
    {R : Type*} [CommRing R] {π : R} {n : ℕ} {P Q : R[X]}
    (hfactor : P = Polynomial.C (π ^ n) * Q) :
    ∀ i : ℕ, P.coeff i ∈ Ideal.span ({π} : Set R) ^ n := by
  intro i
  rw [Ideal.span_singleton_pow]
  exact henselFactorization_coeff_mem_span_singleton_pow_of_factor
    (π := π) (n := n) hfactor i

theorem henselFactorization_span_singleton_le_ideal_of_mem
    {R : Type*} [CommRing R] (I : Ideal R) {π : R} (hπ : π ∈ I) :
    Ideal.span ({π} : Set R) ≤ I := by
  rw [Ideal.span_le]
  intro x hx
  have hxπ : x = π := by simpa using hx
  simpa [hxπ] using hπ

theorem henselFactorization_coeff_mem_maximalIdeal_pow_of_factor_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} {P Q : R[X]}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hfactor : P = Polynomial.C (π ^ n) * Q) :
    ∀ i : ℕ, P.coeff i ∈ IsLocalRing.maximalIdeal R ^ n := by
  intro i
  have hspan :
      P.coeff i ∈ Ideal.span ({π ^ n} : Set R) :=
    henselFactorization_coeff_mem_span_singleton_pow_of_factor
      (π := π) (n := n) hfactor i
  have hπpow : π ^ n ∈ IsLocalRing.maximalIdeal R ^ n :=
    Ideal.pow_mem_pow hπ n
  have hspan_le :
      Ideal.span ({π ^ n} : Set R) ≤ IsLocalRing.maximalIdeal R ^ n :=
    henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R ^ n) hπpow
  exact hspan_le hspan

theorem henselFactorization_span_singleton_pow_mul_mem_succ
    {R : Type*} [CommRing R] {π x : R} (n : ℕ)
    (hx : x ∈ Ideal.span ({π} : Set R)) :
    π ^ n * x ∈ Ideal.span ({π ^ (n + 1)} : Set R) := by
  rcases (Ideal.mem_span_singleton'.mp hx) with ⟨c, hc⟩
  refine Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩
  rw [← hc]
  rw [pow_succ]
  ring

theorem henselFactorization_pow_mul_mem_span_singleton_of_pos
    {R : Type*} [CommRing R] {π x : R} {n : ℕ} (hn : 1 ≤ n) :
    π ^ n * x ∈ Ideal.span ({π} : Set R) := by
  refine Ideal.mem_span_singleton'.mpr ⟨π ^ (n - 1) * x, ?_⟩
  have hpow : π ^ (n - 1) * π = π ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  calc
    (π ^ (n - 1) * x) * π = (π ^ (n - 1) * π) * x := by ring
    _ = π ^ n * x := by rw [hpow]

theorem henselFactorization_span_singleton_pow_mul_pow_mem_succ_of_pos
    {R : Type*} [CommRing R] {π x : R} {n : ℕ} (hn : 1 ≤ n) :
    π ^ n * (π ^ n * x) ∈ Ideal.span ({π ^ (n + 1)} : Set R) :=
  henselFactorization_span_singleton_pow_mul_mem_succ
    (π := π) (x := π ^ n * x) n
    (henselFactorization_pow_mul_mem_span_singleton_of_pos
      (π := π) (x := x) hn)

theorem henselFactorization_correction_congruence_symm_span_singleton
    {R : Type*} [CommRing R] {π : R} {A B : R[X]}
    (hcong : ∀ i : ℕ, (A - B).coeff i ∈ Ideal.span ({π} : Set R)) :
    ∀ i : ℕ, (B - A).coeff i ∈ Ideal.span ({π} : Set R) := by
  intro i
  have hneg :
      -((A - B).coeff i) ∈ Ideal.span ({π} : Set R) :=
    (Ideal.span ({π} : Set R)).neg_mem (hcong i)
  simpa only [← Polynomial.coeff_neg, neg_sub] using hneg

theorem henselFactorization_power_update_error_coeff_mem_span_singleton
    {R : Type*} [CommRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    {f g h fn p q : R[X]}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hcorr :
      ∀ i : ℕ, (g * q + h * p - fn).coeff i ∈
        Ideal.span ({π} : Set R)) :
    ∀ i : ℕ,
      (f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q)).coeff i ∈
        Ideal.span ({π ^ (n + 1)} : Set R) := by
  intro i
  have hsymm :
      (fn - (g * q + h * p)).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_correction_congruence_symm_span_singleton
      (π := π) (A := g * q + h * p) (B := fn) hcorr i
  have hfirst :
      π ^ n * (fn - (g * q + h * p)).coeff i ∈
        Ideal.span ({π ^ (n + 1)} : Set R) :=
    henselFactorization_span_singleton_pow_mul_mem_succ (π := π) n hsymm
  have hsecond :
      π ^ n * (π ^ n * (p * q).coeff i) ∈
        Ideal.span ({π ^ (n + 1)} : Set R) :=
    henselFactorization_span_singleton_pow_mul_pow_mem_succ_of_pos
      (π := π) (x := (p * q).coeff i) hn
  have herr :
      f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q) =
        Polynomial.C (π ^ n) * (fn - (g * q + h * p)) -
          Polynomial.C (π ^ n) * (Polynomial.C (π ^ n) * (p * q)) := by
    have hf : f = Polynomial.C (π ^ n) * fn + g * h := by
      calc
        f = (f - g * h) + g * h := by ring
        _ = Polynomial.C (π ^ n) * fn + g * h := by rw [hfactor]
    rw [hf]
    ring
  have hcoeff :
      (f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q)).coeff i =
        π ^ n * (fn - (g * q + h * p)).coeff i -
          π ^ n * (π ^ n * (p * q).coeff i) := by
    rw [herr]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rw [hcoeff]
  exact (Ideal.span ({π ^ (n + 1)} : Set R)).sub_mem hfirst hsecond

theorem henselFactorization_power_update_error_factor_exists
    {R : Type*} [CommRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    {f g h fn p q : R[X]}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hcorr :
      ∀ i : ℕ, (g * q + h * p - fn).coeff i ∈
        Ideal.span ({π} : Set R)) :
    ∃ fnNext : R[X],
      f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q) =
        Polynomial.C (π ^ (n + 1)) * fnNext :=
  henselFactorization_exists_factor_of_coeff_mem_span_singleton
    (a := π ^ (n + 1))
    (P := f - (g + Polynomial.C (π ^ n) * p) *
      (h + Polynomial.C (π ^ n) * q))
    (henselFactorization_power_update_error_coeff_mem_span_singleton
      (π := π) hn hfactor hcorr)

theorem henselFactorization_correction_congruence_span_singleton_of_maximalIdeal_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {A B : R[X]}
    (hπ : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    (hcong : ∀ i : ℕ, (A - B).coeff i ∈ IsLocalRing.maximalIdeal R) :
    ∀ i : ℕ, (A - B).coeff i ∈ Ideal.span ({π} : Set R) := by
  intro i
  exact hπ (hcong i)

theorem henselFactorization_power_update_error_factor_exists_of_maximalIdeal_correction_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπ : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g h fn p q : R[X]}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hcorr :
      ∀ i : ℕ, (g * q + h * p - fn).coeff i ∈
        IsLocalRing.maximalIdeal R) :
    ∃ fnNext : R[X],
      f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q) =
        Polynomial.C (π ^ (n + 1)) * fnNext :=
  henselFactorization_power_update_error_factor_exists
    (π := π) hn hfactor
    (henselFactorization_correction_congruence_span_singleton_of_maximalIdeal_le
      (π := π) hπ hcorr)

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort056

section Src_DotTwoTamePort058

namespace ValuationTheory

noncomputable section

universe u v

namespace DiscreteValuationField

theorem ideal_smul_top_le_module_jacobson_of_le_jacobson_bot
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : I ≤ Ideal.jacobson (⊥ : Ideal R)) :
    I • (⊤ : Submodule R M) ≤ Module.jacobson R M := by
  rw [Ideal.jacobson_bot] at hI
  exact (Submodule.smul_mono hI le_rfl).trans
    (Ring.jacobson_smul_top_le R M)

theorem ideal_smul_top_le_module_jacobson_of_henselianRing
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} [HenselianRing R I] :
    I • (⊤ : Submodule R M) ≤ Module.jacobson R M := by
  apply ideal_smul_top_le_module_jacobson_of_le_jacobson_bot
  rw [Ideal.jacobson_bot]
  exact HenselianRing.jac

theorem ideal_map_restrictScalars_le_module_jacobson_of_henselianRing
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} [HenselianRing R I] :
    (I.map (algebraMap R S)).restrictScalars R ≤ Module.jacobson R S := by
  simpa [Ideal.smul_top_eq_map] using
    (ideal_smul_top_le_module_jacobson_of_henselianRing
      (R := R) (M := S) (I := I))

theorem ideal_map_le_jacobson_bot_of_le_jacobson_bot_of_moduleFinite
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] {I : Ideal R}
    (hI : I ≤ Ideal.jacobson (⊥ : Ideal R)) :
    I.map (algebraMap R S) ≤ Ideal.jacobson (⊥ : Ideal S) := by
  rw [Ideal.jacobson, le_sInf_iff]
  rintro Q ⟨-, hQmax⟩
  by_contra hle
  rw [IsConcreteLE.le_iff] at hle
  push Not at hle
  rcases hle with ⟨x, hxI, hxQ⟩
  let : Q.IsMaximal := hQmax
  let : Field (S ⧸ Q) := Ideal.Quotient.field Q
  let qlin : S →ₗ[R] S ⧸ Q := (Ideal.Quotient.mkₐ R Q).toLinearMap
  have : Module.Finite R (S ⧸ Q) :=
    Module.Finite.of_surjective qlin (Ideal.Quotient.mkₐ_surjective R Q)
  have hxQideal :
      Ideal.Quotient.mk Q x ∈ I.map (algebraMap R (S ⧸ Q)) := by
    simpa [Ideal.map_map, RingHom.comp_apply] using
      Ideal.mem_map_of_mem (Ideal.Quotient.mk Q) hxI
  have hunit : IsUnit (Ideal.Quotient.mk Q x) := by
    exact isUnit_iff_ne_zero.mpr (by
      intro hzero
      exact hxQ (Ideal.Quotient.eq_zero_iff_mem.mp hzero))
  have htop :
      (⊤ : Submodule R (S ⧸ Q)) ≤
        I • (⊤ : Submodule R (S ⧸ Q)) := by
    intro y hy
    rcases hunit with ⟨u, hu⟩
    have hyideal : y ∈ I.map (algebraMap R (S ⧸ Q)) := by
      rw [← Units.mul_inv_cancel_left u y]
      exact (I.map (algebraMap R (S ⧸ Q))).mul_mem_right
        (↑u⁻¹ * y) (by simpa [hu.symm] using hxQideal)
    simpa [Ideal.smul_top_eq_map] using hyideal
  have hbot :
      (⊤ : Submodule R (S ⧸ Q)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I
      (⊤ : Submodule R (S ⧸ Q)) Module.Finite.fg_top htop
      (by simpa only [Ideal.jacobson_bot] using hI)
  exact (top_ne_bot : (⊤ : Submodule R (S ⧸ Q)) ≠ ⊥) hbot

theorem ideal_map_le_jacobson_bot_of_henselianRing_of_moduleFinite
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] {I : Ideal R} [HenselianRing R I] :
    I.map (algebraMap R S) ≤ Ideal.jacobson (⊥ : Ideal S) := by
  apply ideal_map_le_jacobson_bot_of_le_jacobson_bot_of_moduleFinite
  rw [Ideal.jacobson_bot]
  exact HenselianRing.jac

theorem isHausdorff_map_algebraMap_of_henselianRing_of_moduleFinite
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [IsNoetherianRing S]
    {I : Ideal R} [HenselianRing R I] :
    IsHausdorff (I.map (algebraMap R S)) S :=
  IsHausdorff.of_le_jacobson
    (R := S) (M := S) (I := I.map (algebraMap R S))
    (by
      simpa only [Ideal.jacobson_bot] using
        (ideal_map_le_jacobson_bot_of_henselianRing_of_moduleFinite
          (R := R) (S := S) (I := I)))

theorem linearEquiv_comap_pow_smul_top
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    ((I ^ n • ⊤ : Submodule R N).comap (e : M →ₗ[R] N)) =
      (I ^ n • ⊤ : Submodule R M) := by
  rw [Submodule.comap_equiv_eq_map_symm]
  rw [Submodule.map_smul'']
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]

theorem linearEquiv_map_pow_smul_top
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    ((I ^ n • ⊤ : Submodule R M).map (e : M →ₗ[R] N)) =
      (I ^ n • ⊤ : Submodule R N) := by
  rw [Submodule.map_smul'']
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

theorem isHausdorff_of_linearEquiv
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    [IsHausdorff I M] : IsHausdorff I N := by
  refine ⟨fun y hy => ?_⟩
  have hsymm : e.symm y = 0 := by
    apply IsHausdorff.haus (I := I) (M := M) (show IsHausdorff I M from inferInstance)
    intro n
    have hy' : e.symm y ≡ e.symm 0
        [SMOD ((I ^ n • ⊤ : Submodule R N).comap (e : M →ₗ[R] N))] := by
      have hy0 : e (e.symm y) ≡ e (e.symm 0)
          [SMOD (I ^ n • ⊤ : Submodule R N)] := by
        simpa using hy n
      exact SModEq.comap (I ^ n • ⊤ : Submodule R N) (f := (e : M →ₗ[R] N)) hy0
    simpa [linearEquiv_comap_pow_smul_top (I := I) e n] using hy'
  exact e.symm.injective (by simpa using hsymm)

theorem isPrecomplete_of_linearEquiv
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    [IsPrecomplete I M] : IsPrecomplete I N := by
  refine ⟨fun f hf => ?_⟩
  have hcf :
      ∀ {m n : ℕ}, m ≤ n →
        e.symm (f m) ≡ e.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n hmn
    have hfn : e (e.symm (f m)) ≡ e (e.symm (f n))
        [SMOD (I ^ m • ⊤ : Submodule R N)] := by
      simpa using hf hmn
    have hcomap : e.symm (f m) ≡ e.symm (f n)
        [SMOD ((I ^ m • ⊤ : Submodule R N).comap (e : M →ₗ[R] N))] :=
      SModEq.comap (I ^ m • ⊤ : Submodule R N) (f := (e : M →ₗ[R] N)) hfn
    simpa [linearEquiv_comap_pow_smul_top (I := I) e m] using hcomap
  obtain ⟨L, hL⟩ := IsPrecomplete.prec
    (show IsPrecomplete I M from inferInstance) hcf
  refine ⟨e L, fun n => ?_⟩
  have hmap : e (e.symm (f n)) ≡ e L
      [SMOD ((I ^ n • ⊤ : Submodule R M).map (e : M →ₗ[R] N))] :=
    SModEq.map (hL n) (e : M →ₗ[R] N)
  simpa [linearEquiv_map_pow_smul_top (I := I) e n] using hmap

theorem isHausdorff_linearEquiv_iff
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsHausdorff I N ↔ IsHausdorff I M := by
  constructor
  · intro h
    let : IsHausdorff I N := h
    exact isHausdorff_of_linearEquiv I e.symm
  · intro h
    let : IsHausdorff I M := h
    exact isHausdorff_of_linearEquiv I e

theorem isPrecomplete_linearEquiv_iff
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsPrecomplete I N ↔ IsPrecomplete I M := by
  constructor
  · intro h
    let : IsPrecomplete I N := h
    exact isPrecomplete_of_linearEquiv I e.symm
  · intro h
    let : IsPrecomplete I M := h
    exact isPrecomplete_of_linearEquiv I e

theorem isAdicComplete_of_moduleFinite_sameUniverse
    {R M : Type u} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete I R] :
    IsAdicComplete I M := by
  refine AdicCompletion.of_bijective_iff.mp ?_
  let e : M ≃ₗ[R] AdicCompletion I M :=
    (TensorProduct.lid R M).symm.trans
      ((TensorProduct.congr (AdicCompletion.ofLinearEquiv I R)
        (LinearEquiv.refl R M)).trans
        ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars R))
  have heq : (e : M →ₗ[R] AdicCompletion I M) = AdicCompletion.of I M := by
    apply LinearMap.ext
    intro x
    change (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M)
        ((AdicCompletion.ofLinearEquiv I R) 1 ⊗ₜ[R] x) =
      AdicCompletion.of I M x
    have hone : (AdicCompletion.ofLinearEquiv I R) 1 =
        (1 : AdicCompletion I R) := by
      change AdicCompletion.of I R 1 = (1 : AdicCompletion I R)
      exact (AdicCompletion.algebraMap_apply (S := R) I (1 : R)).symm.trans
        (map_one (algebraMap R (AdicCompletion I R)))
    rw [hone]
    apply (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of I M x).symm
  have hebij : Function.Bijective (e : M → AdicCompletion I M) := e.bijective
  rw [← heq]
  exact hebij

theorem isAdicComplete_of_moduleFinite
    {R : Type u} {M : Type v} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete I R] :
    IsAdicComplete I M := by
  let : Small.{u} M := Module.Finite.small R M
  let : Module.Finite R (Shrink.{u} M) :=
    Module.Finite.of_surjective
      ((Shrink.linearEquiv R M).symm : M →ₗ[R] Shrink.{u} M)
      (Shrink.linearEquiv R M).symm.surjective
  have : IsAdicComplete I (Shrink.{u} M) :=
    isAdicComplete_of_moduleFinite_sameUniverse (I := I)
  exact ValuationTheory.DiscreteValuationField.isAdicComplete_of_linearEquiv
    (I := I) (Shrink.linearEquiv R M)

theorem henselianRing_map_algebraMap_of_moduleFinite_of_isAdicComplete
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} [IsNoetherianRing R] [Module.Finite R S]
    [IsAdicComplete I R] :
    HenselianRing S (I.map (algebraMap R S)) := by
  have hRS : IsAdicComplete I S :=
    isAdicComplete_of_moduleFinite (I := I) (M := S)
  have hmap : IsAdicComplete (I.map (algebraMap R S)) S :=
    (isAdicComplete_map_algebraMap_iff (I := I) (S := S)).2 hRS
  let : IsAdicComplete (I.map (algebraMap R S)) S := hmap
  infer_instance

namespace HenselianDVF

variable {K : Type u} [Field K]

theorem isHausdorff_maximalIdeal (F : HenselianDVF.{u, v} K) :
    IsHausdorff F.maximalIdeal F.valuationSubring := by
  let : IsNoetherianRing F.valuationSubring :=
    F.toDVF.valuationSubring_isNoetherianRing
  exact
    IsHausdorff.of_le_jacobson
      (R := F.valuationSubring) (M := F.valuationSubring)
      (I := F.maximalIdeal)
      HenselianRing.jac

theorem isAdicComplete_maximalIdeal_of_isPrecomplete
    (F : HenselianDVF.{u, v} K)
    [IsPrecomplete F.maximalIdeal F.valuationSubring] :
    IsAdicComplete F.maximalIdeal F.valuationSubring where
  toIsHausdorff := F.isHausdorff_maximalIdeal
  toIsPrecomplete := inferInstance

end HenselianDVF

end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort058

section Src_DotTwoTamePort059

namespace ValuationTheory

noncomputable section

universe u v w x y

namespace DiscreteValuationField
namespace HenselianDVF

variable {K : Type u} [Field K]
variable {L : Type w} [Field L] [Algebra K L]

def HasUniqueValuationExtension (base : HenselianDVF.{u, v} K)
    (target : HenselianDVF.{w, x} L) : Prop :=
  ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
      target.toDVF.valuation.IsEquiv v'

omit [Algebra K L] in

theorem valuation_isEquiv_of_valuationSubring_eq
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma')
    (hsub : target.toDVF.valuation.valuationSubring = v'.valuationSubring) :
    target.toDVF.valuation.IsEquiv v' :=
  (Valuation.isEquiv_iff_valuationSubring target.toDVF.valuation v').2 hsub

omit [Algebra K L] in

theorem valuationSubring_eq_of_valuation_isEquiv
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    {v' : Valuation L Gamma'}
    (h : target.toDVF.valuation.IsEquiv v') :
    target.toDVF.valuation.valuationSubring = v'.valuationSubring :=
  (Valuation.isEquiv_iff_valuationSubring target.toDVF.valuation v').1 h

omit [Algebra K L] in

theorem valuation_isEquiv_iff_valuationSubring_eq
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.toDVF.valuation.IsEquiv v' ↔
      target.toDVF.valuation.valuationSubring = v'.valuationSubring :=
  Valuation.isEquiv_iff_valuationSubring target.toDVF.valuation v'

omit [Algebra K L] in

theorem valuationSubring_eq_iff_mem_valuationSubring
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.toDVF.valuation.valuationSubring = v'.valuationSubring ↔
      ∀ z : L, z ∈ target.toDVF.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  constructor
  · intro h z
    rw [h]
  · intro h
    exact SetLike.ext (fun z => h z)

omit [Algebra K L] in

theorem valuation_isEquiv_iff_mem_valuationSubring
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.toDVF.valuation.IsEquiv v' ↔
      ∀ z : L, z ∈ target.toDVF.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  rw [valuation_isEquiv_iff_valuationSubring_eq base target v',
    valuationSubring_eq_iff_mem_valuationSubring base target v']

theorem hasUniqueValuationExtension_of_forall_valuationSubring_eq
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    (h :
      ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
        (v' : Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
          target.toDVF.valuation.valuationSubring = v'.valuationSubring) :
    HasUniqueValuationExtension.{u, v, w, x, y} base target := by
  intro Gamma' _ v' _
  exact valuation_isEquiv_of_valuationSubring_eq base target v' (@h Gamma' _ v' _)

theorem valuationSubring_eq_of_hasUniqueValuationExtension
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    (huniq : HasUniqueValuationExtension.{u, v, w, x, y} base target)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') [base.toDVF.valuation.HasExtension v'] :
    target.toDVF.valuation.valuationSubring = v'.valuationSubring :=
  valuationSubring_eq_of_valuation_isEquiv base target (@huniq Gamma' _ v' _)

theorem hasUniqueValuationExtension_iff_forall_valuationSubring_eq
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L) :
    HasUniqueValuationExtension.{u, v, w, x, y} base target ↔
      ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
        (v' : Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
          target.toDVF.valuation.valuationSubring = v'.valuationSubring := by
  constructor
  · intro huniq Gamma' _ v' _
    exact valuationSubring_eq_of_hasUniqueValuationExtension base target huniq v'
  · intro h
    exact hasUniqueValuationExtension_of_forall_valuationSubring_eq base target h

theorem hasUniqueValuationExtension_iff_forall_mem_valuationSubring
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L) :
    HasUniqueValuationExtension.{u, v, w, x, y} base target ↔
      ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
        (v' : Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
          ∀ z : L, z ∈ target.toDVF.valuation.valuationSubring ↔
            z ∈ v'.valuationSubring := by
  constructor
  · intro huniq Gamma' _ v' _ z
    rw [valuationSubring_eq_of_hasUniqueValuationExtension base target huniq v']
  · intro h
    rw [hasUniqueValuationExtension_iff_forall_valuationSubring_eq]
    intro Gamma' _ v' _
    exact (valuationSubring_eq_iff_mem_valuationSubring base target v').2
      (@h Gamma' _ v' _)

end HenselianDVF
end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort059

section Src_DotTwoTamePort060

namespace ValuationTheory

noncomputable section

universe u v

namespace DiscreteValuationField

theorem divByMonic_X_sub_C_eval_eq_derivative_eval
    {S : Type*} [CommRing S] (p : Polynomial S) (a : S) :
    (p /ₘ (Polynomial.X - Polynomial.C a)).eval a =
      p.derivative.eval a := by
  have h :=
    Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative
      p a
  have heval := congrArg (fun q : Polynomial S => q.eval a) h
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub] using
    heval

theorem eq_of_simple_roots_of_residue_eq
    {R : Type*} [CommRing R] [IsLocalRing R]
    {f : Polynomial R} {a b : R}
    (ha : f.IsRoot a) (hb : f.IsRoot b)
    (hres : IsLocalRing.residue R b = IsLocalRing.residue R a)
    (hderiv : IsUnit (f.derivative.eval a)) :
    b = a := by
  let q : Polynomial R := f /ₘ (Polynomial.X - Polynomial.C a)
  have hfactor : (Polynomial.X - Polynomial.C a) * q = f := by
    dsimp [q]
    rw [Polynomial.mul_divByMonic_eq_iff_isRoot]
    exact ha
  have hqEval : q.eval a = f.derivative.eval a := by
    simpa [q] using
      divByMonic_X_sub_C_eval_eq_derivative_eval f a
  have hqUnit : IsUnit (q.eval a) := by
    simpa [hqEval] using hderiv
  have hqResidue :
      IsLocalRing.residue R (q.eval b) =
        IsLocalRing.residue R (q.eval a) := by
    calc
      IsLocalRing.residue R (q.eval b) =
          (q.map (IsLocalRing.residue R)).eval
            (IsLocalRing.residue R b) := by
        exact (Polynomial.eval_map_apply
          (f := IsLocalRing.residue R) (p := q) b).symm
      _ = (q.map (IsLocalRing.residue R)).eval
            (IsLocalRing.residue R a) := by rw [hres]
      _ = IsLocalRing.residue R (q.eval a) := by
        exact Polynomial.eval_map_apply
          (f := IsLocalRing.residue R) (p := q) a
  have hqResidueNe : IsLocalRing.residue R (q.eval b) ≠ 0 := by
    rw [hqResidue]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (q.eval a)).2 hqUnit
  have hqUnitB : IsUnit (q.eval b) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (q.eval b)).1 hqResidueNe
  have hmul : (b - a) * q.eval b = 0 := by
    have hbEval : ((Polynomial.X - Polynomial.C a) * q).eval b = 0 := by
      rw [hfactor]
      exact Polynomial.IsRoot.def.mp hb
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using hbEval
  exact sub_eq_zero.mp
    (hqUnitB.mul_right_cancel (hmul.trans (zero_mul (q.eval b)).symm))

namespace HenselianDVF

open ValuationTheory.DiscreteValuationField.ResidueField

variable {K : Type u} [Field K]

theorem isCoprime_X_sub_C_of_isUnit_eval
    {R : Type u} [CommRing R] (q : Polynomial R) (a : R)
    (hq : IsUnit (q.eval a)) :
    IsCoprime (Polynomial.X - Polynomial.C a) q := by
  rcases Polynomial.X_sub_C_dvd_sub_C_eval (p := q) (a := a) with ⟨r, hr⟩
  refine ⟨-Polynomial.C hq.unit⁻¹.val * r, Polynomial.C hq.unit⁻¹.val, ?_⟩
  have hq_eq :
      q = (Polynomial.X - Polynomial.C a) * r + Polynomial.C (q.eval a) := by
    rw [← sub_eq_iff_eq_add]
    exact hr
  have hq_sub :
      q - (Polynomial.X - Polynomial.C a) * r = Polynomial.C (q.eval a) := by
    rw [← hr]
    ring
  calc
    -Polynomial.C ↑hq.unit⁻¹ * r * (Polynomial.X - Polynomial.C a) +
        Polynomial.C ↑hq.unit⁻¹ * q =
      Polynomial.C ↑hq.unit⁻¹ * (q - (Polynomial.X - Polynomial.C a) * r) := by
        ring
    _ = Polynomial.C ↑hq.unit⁻¹ * Polynomial.C (q.eval a) := by
        rw [hq_sub]
    _ = 1 := by
        rw [← Polynomial.C_mul]
        exact congrArg Polynomial.C hq.val_inv_mul

theorem linearFactor_isCoprime_quotient_of_derivative_isUnit
    {R : Type u} [CommRing R] (f q : Polynomial R) (a : R)
    (hfactor : f = (Polynomial.X - Polynomial.C a) * q)
    (hderiv : IsUnit (f.derivative.eval a)) :
    IsCoprime (Polynomial.X - Polynomial.C a) q := by
  have hq_eval : f.derivative.eval a = q.eval a := by
    rw [hfactor, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.derivative_X_sub_C, Polynomial.eval_one,
      one_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero]
  exact isCoprime_X_sub_C_of_isUnit_eval q a (hq_eval ▸ hderiv)

variable (F : HenselianDVF.{u, v} K)

theorem eq_of_isRoot_of_isRoot_of_residue_eq_of_derivative_isUnit
    {f : Polynomial F.valuationSubring} {a b : F.valuationSubring}
    (ha : f.IsRoot a) (hb : f.IsRoot b)
    (hres : F.residueMap b = F.residueMap a)
    (hderiv : IsUnit (f.derivative.eval a)) :
    b = a :=
  ValuationTheory.DiscreteValuationField.eq_of_simple_roots_of_residue_eq ha hb hres hderiv

theorem exists_linear_factor_lift
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal ∧
        f = (Polynomial.X - Polynomial.C a) * q := by
  rcases F.exists_lift_root_simple f hf a0 hroot hsimple with
    ⟨a, ha_root, ha_congruent⟩
  rcases (Polynomial.dvd_iff_isRoot.mpr ha_root) with ⟨q, hq⟩
  exact ⟨a, q, ha_root, ha_congruent, hq⟩

theorem exists_monic_linear_factor_lift
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal ∧
        (Polynomial.X - Polynomial.C a).Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  rcases F.exists_linear_factor_lift f hf a0 hroot hsimple with
    ⟨a, q, ha_root, ha_congruent, hfactor⟩
  exact ⟨a, q, ha_root, ha_congruent, Polynomial.monic_X_sub_C a, hfactor⟩

theorem exists_monic_linear_factor_lift_with_monic_quotient
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  rcases F.exists_monic_linear_factor_lift f hf a0 hroot hsimple with
    ⟨a, q, ha_root, ha_congruent, hlinear, hfactor⟩
  have hq : q.Monic := hlinear.of_mul_monic_left (hfactor ▸ hf)
  exact ⟨a, q, ha_root, ha_congruent, hlinear, hq, hfactor⟩

theorem exists_monic_linear_factor_lift_of_residue_root
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : (f.derivative.map F.residueMap).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  obtain ⟨a0, ha0⟩ := F.toDVF.residue_surjective aBar
  have hroot_residue : F.residueMap (f.eval a0) = 0 := by
    have heval :
        (f.map F.residueMap).eval (F.residueMap a0) =
          F.residueMap (f.eval a0) := by
      exact Polynomial.eval_map_apply (f := F.residueMap) (p := f) a0
    rw [← heval, ha0]
    exact hroot
  have hroot_mem : f.eval a0 ∈ F.maximalIdeal := by
    simpa [HenselianDVF.residueMap, DVF.residueMap]
      using (IsLocalRing.residue_eq_zero_iff (f.eval a0)).1 hroot_residue
  have hderivative_residue :
      F.residueMap (f.derivative.eval a0) ≠ 0 := by
    have heval :
        (f.derivative.map F.residueMap).eval (F.residueMap a0) =
          F.residueMap (f.derivative.eval a0) := by
      exact Polynomial.eval_map_apply (f := F.residueMap)
        (p := f.derivative) a0
    rw [← heval, ha0]
    exact hsimple
  have hsimple_unit :
      IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0)) := by
    change IsUnit (F.residueMap (f.derivative.eval a0))
    exact isUnit_iff_ne_zero.mpr hderivative_residue
  rcases F.exists_monic_linear_factor_lift_with_monic_quotient
      f hf a0 hroot_mem hsimple_unit with
    ⟨a, q, ha_root, ha_congruent, hlinear, hq, hfactor⟩
  have ha_residue : F.residueMap a = aBar := by
    rw [← ha0]
    exact
      (residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := F.valuationSubring) a a0).2 ha_congruent
  exact ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor⟩

theorem exists_monic_linear_factor_lift_of_reduced_simple_root
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : ((f.map F.residueMap).derivative).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  exact F.exists_monic_linear_factor_lift_of_residue_root
    f hf aBar hroot (by simpa [Polynomial.derivative_map] using hsimple)

theorem exists_monic_linear_factor_lift_of_reduced_simple_root_with_reduction
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : ((f.map F.residueMap).derivative).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q ∧
            (q.map F.residueMap).Monic ∧
              f.map F.residueMap =
                (Polynomial.X - Polynomial.C aBar) * q.map F.residueMap := by
  rcases F.exists_monic_linear_factor_lift_of_reduced_simple_root
      f hf aBar hroot hsimple with
    ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor⟩
  refine ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor,
    hq.map F.residueMap, ?_⟩
  calc
    f.map F.residueMap =
        (((Polynomial.X - Polynomial.C a) * q).map F.residueMap) := by
      rw [hfactor]
    _ = (Polynomial.X - Polynomial.C (F.residueMap a)) *
        q.map F.residueMap := by
      simp [Polynomial.map_mul, Polynomial.map_sub]
    _ = (Polynomial.X - Polynomial.C aBar) * q.map F.residueMap := by
      rw [ha_residue]

theorem exists_monic_linear_factor_lift_of_reduced_simple_root_with_coprime_quotient
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : ((f.map F.residueMap).derivative).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          IsUnit (f.derivative.eval a) ∧
            IsCoprime (Polynomial.X - Polynomial.C a) q ∧
              f = (Polynomial.X - Polynomial.C a) * q ∧
                (q.map F.residueMap).Monic ∧
                  f.map F.residueMap =
                    (Polynomial.X - Polynomial.C aBar) * q.map F.residueMap := by
  rcases F.exists_monic_linear_factor_lift_of_reduced_simple_root_with_reduction
      f hf aBar hroot hsimple with
    ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor, hqbar, hred⟩
  have hderiv_residue :
      F.residueMap (f.derivative.eval a) =
        ((f.map F.residueMap).derivative).eval aBar := by
    calc
      F.residueMap (f.derivative.eval a) =
          (f.derivative.map F.residueMap).eval (F.residueMap a) := by
        exact (Polynomial.eval_map_apply (f := F.residueMap)
          (p := f.derivative) a).symm
      _ = (f.derivative.map F.residueMap).eval aBar := by
        rw [ha_residue]
      _ = ((f.map F.residueMap).derivative).eval aBar := by
        rw [Polynomial.derivative_map]
  have hderiv_ne : F.residueMap (f.derivative.eval a) ≠ 0 := by
    rw [hderiv_residue]
    exact hsimple
  have hderiv_unit : IsUnit (f.derivative.eval a) :=
    (F.toDVF.residue_ne_zero_iff_isUnit (f.derivative.eval a)).1 hderiv_ne
  have hcoprime :
      IsCoprime (Polynomial.X - Polynomial.C a) q :=
    linearFactor_isCoprime_quotient_of_derivative_isUnit f q a hfactor hderiv_unit
  exact ⟨a, q, ha_root, ha_residue, hlinear, hq, hderiv_unit,
    hcoprime, hfactor, hqbar, hred⟩

end HenselianDVF
end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort060

section Src_DotTwoTorusNYLL10

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace AlgebraicGeometry.GroupSchemes

def latticeCharactersEquiv (M : Type u) [CommGroup M] (r : ℕ) :
    (Multiplicative (Fin r → ℤ) →* M) ≃* (Fin r → M) where
  toEquiv := MonoidHom.toAdditiveRight.trans
    ((addMonoidHomLequivInt ℤ).toEquiv.trans
      (((Pi.basisFun ℤ (Fin r)).constr ℤ).symm.toEquiv.trans
        (Equiv.piCongrRight fun _ => Additive.toMul)))
  map_mul' _ _ := by
    funext j
    rfl

theorem latticeCharactersEquiv_apply (M : Type u) [CommGroup M] (r : ℕ)
    (χ : Multiplicative (Fin r → ℤ) →* M) (j : Fin r) :
    latticeCharactersEquiv M r χ j = χ (Multiplicative.ofAdd (Pi.single j 1)) := by
  change χ (Multiplicative.ofAdd ((Pi.basisFun ℤ (Fin r)) j)) = _
  rw [Pi.basisFun_apply]

def oppositeAlgHomEquiv (R : Type u) [CommRing R] (A B : CommAlgCat.{u} R) :
    (op A ⟶ op B) ≃ (B →ₐ[R] A) where
  toFun f := f.unop.hom
  invFun f := (CommAlgCat.ofHom f).op
  left_inv _ := rfl
  right_inv _ := rfl

def characterAlgebraPointsEquiv (R A : Type u) (M : Type)
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] :
    (op (CommAlgCat.of R A) ⟶ op (CommAlgCat.of R (AddMonoidAlgebra R M))) ≃*
      (Multiplicative M →* Aˣ) where
  toEquiv := (oppositeAlgHomEquiv R (CommAlgCat.of R A)
    (CommAlgCat.of R (AddMonoidAlgebra R M))).trans
      ((AddMonoidAlgebra.lift R A M).symm.trans MonoidHom.toHomUnitsMulEquiv.toEquiv)
  map_mul' f g := by
    apply MonoidHom.ext
    intro m
    apply Units.ext
    change (f * g).unop.hom (AddMonoidAlgebra.single m.toAdd 1) =
      f.unop.hom (AddMonoidAlgebra.single m.toAdd 1) *
        g.unop.hom (AddMonoidAlgebra.single m.toAdd 1)
    simp only [Hom.mul_def, unop_comp, CommAlgCat.hom_comp,
      CommAlgCat.lift_unop_hom, CommAlgCat.mul_op_of_unop_hom, AlgHom.comp_apply]
    have hΔ : Bialgebra.comulAlgHom R (AddMonoidAlgebra R M)
        (AddMonoidAlgebra.single m.toAdd 1) =
        AddMonoidAlgebra.single m.toAdd 1 ⊗ₜ[R] AddMonoidAlgebra.single m.toAdd 1 :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) m.toAdd).comul_eq_tmul_self
    rw [hΔ, Algebra.TensorProduct.lift_tmul]

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

local instance : (algSpec (CommRingCat.of R)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of R)).toMonoidal

def splitTorusAffinePointEquiv (r : ℕ) :
    (((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) ⟶
      (splitTorus R r).X) ≃* (Fin r → Aˣ) :=
  ((algSpec.fullyFaithful (R := CommRingCat.of R)).homMulEquiv
    (X := op (CommAlgCat.of R A))
    (M := op (CommAlgCat.of R (splitTorusAlgebra R r)))).symm.trans
      ((characterAlgebraPointsEquiv R A (Fin r → ℤ)).trans (latticeCharactersEquiv Aˣ r))

theorem splitTorusAffinePointEquiv_specMap (r : ℕ)
    (φ : splitTorusAlgebra R r →ₐ[R] A) (j : Fin r) :
    ↑(splitTorusAffinePointEquiv R A r
      ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom φ).op) j) =
      φ (AddMonoidAlgebra.single (Pi.single j 1) 1) := by
  let e := (algSpec.fullyFaithful (R := CommRingCat.of R)).homMulEquiv
    (X := op (CommAlgCat.of R A))
    (M := op (CommAlgCat.of R (splitTorusAlgebra R r)))
  change (↑(latticeCharactersEquiv Aˣ r
    (characterAlgebraPointsEquiv R A (Fin r → ℤ)
      (e.symm ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom φ).op))) j) : A) = _
  rw [show e.symm ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom φ).op) =
      (CommAlgCat.ofHom φ).op from e.symm_apply_apply (CommAlgCat.ofHom φ).op]
  exact congrArg Units.val
    (latticeCharactersEquiv_apply Aˣ r
      (characterAlgebraPointsEquiv R A (Fin r → ℤ) (CommAlgCat.ofHom φ).op) j)

theorem splitTorusAffinePointEquiv_naturality (r : ℕ)
    {B : Type u} [CommRing B] [Algebra R B] (g : A →ₐ[R] B)
    (x : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ⟶
      (splitTorus R r).X) (j : Fin r) :
    splitTorusAffinePointEquiv R B r
        ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op ≫ x) j =
      Units.map g.toRingHom.toMonoidHom (splitTorusAffinePointEquiv R A r x j) := by
  let e := (algSpec.fullyFaithful (R := CommRingCat.of R)).homMulEquiv
    (X := op (CommAlgCat.of R A))
    (M := op (CommAlgCat.of R (splitTorusAlgebra R r)))
  let φ : splitTorusAlgebra R r →ₐ[R] A := (e.symm x).unop.hom
  have hx : (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom φ).op = x :=
    e.apply_symm_apply x
  have hc : (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op ≫
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom φ).op =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (g.comp φ)).op :=
    ((algSpec (CommRingCat.of R)).map_comp
      (CommAlgCat.ofHom g).op (CommAlgCat.ofHom φ).op).symm
  have hm : (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op ≫ x =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (g.comp φ)).op :=
    (congrArg
      (fun y : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ⟶
        (splitTorus R r).X => (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op ≫ y)
      hx.symm).trans hc
  apply Units.ext
  exact (congrArg (fun y => (↑(splitTorusAffinePointEquiv R B r y j) : B)) hm).trans
    ((splitTorusAffinePointEquiv_specMap R B r (g.comp φ) j).trans
      (congrArg g ((splitTorusAffinePointEquiv_specMap R A r φ j).symm.trans
        (congrArg (fun y => (↑(splitTorusAffinePointEquiv R A r y j) : A)) hx))))

end AlgebraicGeometry.GroupSchemes

end

end Src_DotTwoTorusNYLL10
