import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Cotangent.BaseChange
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Set
import Mathlib.Tactic.Tauto

section Src_DotTwoChevalleyPort018

section ProofImplementation

namespace AlgebraicCurves.Foundations.FieldTheory.Proofs
namespace IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent

private alias rootMapNeZero := map_ne_zero

open Polynomial

namespace P2mFieldBertini

section Transport

variable {R₁ R₂ L L' : Type*} [Field R₁] [Field R₂] [Field L] [Field L']
  [Algebra R₁ L] [Algebra R₂ L']

theorem isSeparable_transport (e : R₁ ≃+* R₂) (σ : L →+* L')
    (he : ∀ r, algebraMap R₂ L' (e r) = σ (algebraMap R₁ L r)) {y : L}
    (h : IsSeparable R₁ y) : IsSeparable R₂ (σ y) := by
  have hp : (minpoly R₁ y).Separable := h
  have hmap : ((minpoly R₁ y).map e.toRingHom).Separable := hp.map
  have hroot : aeval (σ y) ((minpoly R₁ y).map e.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap R₂ L').comp e.toRingHom = σ.comp (algebraMap R₁ L) :=
      RingHom.ext he
    rw [hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact hmap.of_dvd (minpoly.dvd R₂ (σ y) hroot)

end Transport

section TransportSub

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem restrictScalars_adjoin_eq (K : Type*) [Field K] [Algebra k K] [Algebra K L]
    [IsScalarTower k K L] (S : Set L) :
    (IntermediateField.adjoin K S).restrictScalars k =
      IntermediateField.adjoin k (Set.range (algebraMap K L) ∪ S) := by
  apply IntermediateField.toSubfield_injective
  rw [IntermediateField.restrictScalars_toSubfield, IntermediateField.adjoin_toSubfield,
    IntermediateField.adjoin_toSubfield]
  apply le_antisymm
  · apply Subfield.closure_mono
    exact Set.subset_union_right
  · apply Subfield.closure_le.mpr
    rintro z (⟨a, rfl⟩ | hz)
    · apply Subfield.subset_closure
      exact Or.inl ⟨algebraMap k K a, (IsScalarTower.algebraMap_apply k K L a).symm⟩
    · exact Subfield.subset_closure hz

end TransportSub

theorem separable_scaleRoots {K : Type*} [Field K] {p : K[X]} (hp : p.Separable) {c : K}
    (hc : c ≠ 0) : (p.scaleRoots c).Separable := by
  let E := AlgebraicClosure K
  have hp0 : p ≠ 0 := hp.ne_zero
  rw [← Polynomial.separable_map (algebraMap K E)] at hp ⊢
  have hlc : algebraMap K E p.leadingCoeff ≠ 0 := by
    rw [rootMapNeZero]; exact leadingCoeff_ne_zero.mpr hp0
  rw [map_scaleRoots _ _ _ hlc]
  have hp0' : p.map (algebraMap K E) ≠ 0 := Polynomial.map_ne_zero hp0
  have hc' : IsUnit (algebraMap K E c) := (IsUnit.mk0 c hc).map _
  rw [← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp0' _) (IsAlgClosed.splits _),
    roots_scaleRoots _ hc']
  exact (nodup_roots hp).map (mul_right_injective₀ hc'.ne_zero)

section SC1

variable {F M L : Type*} [Field F] [Field M] [Field L] [Algebra F L] [Algebra M L]

open IntermediateField in
theorem mem_adjoin_simple_of_isSeparable_of_transcendental [Infinite F]
    (φ : F →+* M) (hφ : ∀ a, algebraMap M L (φ a) = algebraMap F L a)
    (hsc : ∀ m : M, IsSeparable F (algebraMap M L m) → ∃ a, φ a = m)
    {t : L} (ht : Transcendental M t) {y : L} (hy : y ∈ M⟮t⟯)
    (hsep : IsSeparable F⟮t⟯ y) : y ∈ F⟮t⟯ := by
  classical
  set Ft : IntermediateField F L := F⟮t⟯ with hFt
  let ιF : F[X] →ₐ[F] L := aeval t
  let ιM : M[X] →ₐ[M] L := aeval t
  have hcompRing : (algebraMap M L).comp φ = algebraMap F L := RingHom.ext hφ
  have hcomp : ∀ p : F[X], ιM (p.map φ) = ιF p := by
    intro p
    change aeval t (p.map φ) = aeval t p
    rw [aeval_def, eval₂_map, hcompRing, ← aeval_def]
  have hιM_inj : Function.Injective ιM := transcendental_iff_injective.mp ht
  have htF : Transcendental F t := by
    rw [transcendental_iff_injective]
    intro p q hpq
    have : ιM (p.map φ) = ιM (q.map φ) := by rw [hcomp, hcomp]; exact hpq
    exact Polynomial.map_injective φ φ.injective (hιM_inj this)
  have hιF_inj : Function.Injective ιF := transcendental_iff_injective.mp htF
  have hιF_mem : ∀ p : F[X], ιF p ∈ Ft := fun p =>
    algebra_adjoin_le_adjoin F {t} (aeval_mem_adjoin_singleton F t)
  set q : Ft[X] := minpoly Ft y with hq
  have hyint : IsIntegral Ft y := hsep.isIntegral
  have hqmonic : q.Monic := minpoly.monic hyint
  have hqsep : q.Separable := hsep
  have hqy : aeval y q = 0 := minpoly.aeval Ft y
  set d : ℕ := q.natDegree with hd
  have hrep : ∀ i : ℕ, ∃ r s : F[X], ιF s ≠ 0 ∧ (q.coeff i : L) * ιF s = ιF r := by
    intro i
    have hmem : (q.coeff i : L) ∈ F⟮t⟯ := (q.coeff i).2
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff F _).mp hmem
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, ?_, ?_⟩
      · change aeval t (1 : F[X]) ≠ 0
        rw [map_one]
        exact one_ne_zero
      · rw [hrs, hs, div_zero, zero_mul]
        exact (map_zero (aeval t : F[X] →ₐ[F] L)).symm
    · refine ⟨r, s, hs, ?_⟩
      rw [hrs]; change aeval t r / aeval t s * aeval t s = aeval t r
      exact div_mul_cancel₀ _ hs
  choose r s hs hrs using hrep
  set c : F[X] := ∏ i ∈ Finset.range d, s i with hc
  have hcL : ιF c = ∏ i ∈ Finset.range d, ιF (s i) := by rw [hc, map_prod]
  have hcL0 : ιF c ≠ 0 := by
    rw [hcL]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hs i
  set qL : L[X] := q.map (algebraMap Ft L) with hqL
  have hqLmonic : qL.Monic := hqmonic.map _
  have hqLdeg : qL.natDegree = d := by rw [hqL, hqmonic.natDegree_map]
  have hqLsep : qL.Separable := hqsep.map
  set QL : L[X] := qL.scaleRoots (ιF c) with hQL
  set y₁ : L := ιF c * y with hy₁
  have hQLy₁ : aeval y₁ QL = 0 := by
    have h1 : aeval y qL = 0 := by rw [hqL, aeval_map_algebraMap]; exact hqy
    have := scaleRoots_aeval_eq_zero (r := ιF c) h1
    simpa using this
  have hQLsep : QL.Separable := separable_scaleRoots hqLsep hcL0
  have hQLmonic : QL.Monic := (monic_scaleRoots_iff _).mpr hqLmonic
  have hQLdeg : QL.natDegree = d := by rw [hQL, natDegree_scaleRoots, hqLdeg]
  have hQLlifts : QL ∈ Polynomial.lifts (ιF : F[X] →+* L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [hQL, coeff_scaleRoots, hqLdeg]
    rcases lt_trichotomy i d with hi | rfl | hi
    · have hdi : d - i = (d - 1 - i) + 1 := by omega
      have hi' : i ∈ Finset.range d := Finset.mem_range.mpr hi
      have key : (algebraMap Ft L (q.coeff i)) * ιF c =
          ιF (r i) * ∏ j ∈ (Finset.range d).erase i, ιF (s j) := by
        rw [hcL, ← Finset.mul_prod_erase _ _ hi', ← mul_assoc]
        exact congrArg (· * _) (hrs i)
      refine ⟨r i * (∏ j ∈ (Finset.range d).erase i, s j) * c ^ (d - 1 - i), ?_⟩
      change ιF _ = _
      rw [hqL, coeff_map, map_mul, map_mul, map_pow, map_prod, hdi, pow_succ', ← mul_assoc, key]
    · exact ⟨1, by
        change ιF 1 = _
        rw [map_one, Nat.sub_self, pow_zero, mul_one]
        change (1 : L) = ((q.map (algebraMap Ft L)).coeff q.natDegree)
        rw [coeff_map, hqmonic.coeff_natDegree, map_one]⟩
    · refine ⟨0, ?_⟩
      change ιF 0 = _
      rw [map_zero, coeff_eq_zero_of_natDegree_lt (hqLdeg ▸ hi), zero_mul]
  obtain ⟨Q, hQmap, -, hQmonic⟩ := lifts_and_degree_eq_and_monic hQLlifts hQLmonic
  have hQdeg : Q.natDegree = d := by
    rw [← hQLdeg, ← hQmap, hQmonic.natDegree_map]
  let KM := FractionRing M[X]
  let lamM : KM →ₐ[M] L := IsFractionRing.liftAlgHom (K := KM) hιM_inj
  have hlamM_alg : ∀ p : M[X], lamM (algebraMap M[X] KM p) = ιM p := fun p =>
    IsFractionRing.lift_algebraMap (K := KM)
      (g := (ιM : M[X] →+* L)) hιM_inj p
  have hlamM_range : lamM.fieldRange = M⟮t⟯ :=
    IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hιM_inj
      (Algebra.adjoin_singleton_eq_range_aeval M t).symm
  obtain ⟨Y, hY⟩ : ∃ Y : KM, lamM Y = y := by
    have : y ∈ lamM.fieldRange := hlamM_range ▸ hy
    exact AlgHom.mem_fieldRange.mp this
  set QM : M[X][X] := Q.map (mapRingHom φ) with hQM
  have hQMmonic : QM.Monic := hQmonic.map _
  have hcompHom : (ιM : M[X] →+* L).comp (mapRingHom φ) = (ιF : F[X] →+* L) :=
    RingHom.ext hcomp
  have hevalQM : eval₂ (ιM : M[X] →+* L) y₁ QM = 0 := by
    rw [hQM, eval₂_map, hcompHom]
    have : eval₂ (ιF : F[X] →+* L) y₁ Q = aeval y₁ (Q.map (ιF : F[X] →+* L)) := by
      rw [aeval_def, eval₂_map]; rfl
    rw [this, hQmap, hQLy₁]
  set Y₁ : KM := algebraMap M[X] KM (c.map φ) * Y with hY₁
  have hlamY₁ : lamM Y₁ = y₁ := by
    rw [hY₁, map_mul, hlamM_alg, hY, hcomp]
  have hY₁root : aeval Y₁ QM = 0 := by
    apply (lamM : KM →+* L).injective
    rw [map_zero, aeval_def, hom_eval₂]
    have : (lamM : KM →+* L).comp (algebraMap M[X] KM) = (ιM : M[X] →+* L) :=
      RingHom.ext hlamM_alg
    rw [this]
    change eval₂ _ (lamM Y₁) QM = 0
    rw [hlamY₁, hevalQM]
  obtain ⟨w, hw⟩ : ∃ w : M[X], algebraMap M[X] KM w = Y₁ :=
    isInteger_of_is_root_of_monic hQMmonic hY₁root
  have hy₁w : y₁ = ιM w := by rw [← hlamY₁, ← hw, hlamM_alg]
  have hQMw : QM.eval w = 0 := by
    apply hιM_inj
    rw [map_zero]
    change (ιM : M[X] →+* L) (QM.eval w) = 0
    rw [← eval₂_at_apply]
    change eval₂ (ιM : M[X] →+* L) (ιM w) QM = 0
    rw [← hy₁w, hevalQM]
  have hspec : ∀ a : F, eval₂ φ (w.eval (φ a)) (Q.map (evalRingHom a)) = 0 := by
    intro a
    have h1 : eval₂ (evalRingHom (φ a)) (w.eval (φ a)) QM = 0 := by
      rw [show w.eval (φ a) = evalRingHom (φ a) w from rfl, eval₂_at_apply, hQMw, map_zero]
    rw [hQM, eval₂_map] at h1
    have hcomm : (evalRingHom (φ a)).comp (mapRingHom φ) = φ.comp (evalRingHom a) := by
      apply RingHom.ext
      intro p
      change (p.map φ).eval (φ a) = φ (p.eval a)
      exact eval_map_apply φ a
    rw [hcomm, ← eval₂_map] at h1
    exact h1
  set Res : F[X] := Q.resultant (derivative Q) with hRes
  have hRes0 : Res ≠ 0 := by
    intro h0
    have h1 : (ιF : F[X] →+* L) Res = 0 := by rw [h0, map_zero]
    rw [hRes, ← resultant_map_map, ← derivative_map, hQmap] at h1
    have hle : (derivative QL).natDegree ≤ (derivative Q).natDegree := by
      rw [← hQmap, derivative_map]; exact natDegree_map_le
    obtain ⟨kk, hkk⟩ := Nat.exists_eq_add_of_le hle
    rw [hkk, resultant_add_right_deg _ _ _ _ _ le_rfl, hQdeg, ← hQLdeg,
      hQLmonic.coeff_natDegree, one_pow, one_mul] at h1
    exact resultant_ne_zero _ _ hQLsep h1
  have hgood : ∀ a : F, Res.eval a ≠ 0 → (Q.map (evalRingHom a)).Separable := by
    intro a ha
    set Qa := Q.map (evalRingHom a) with hQa
    have hQamonic : Qa.Monic := hQmonic.map _
    have hQadeg : Qa.natDegree = d := by rw [hQa, hQmonic.natDegree_map, hQdeg]
    have h1 : (evalRingHom a) Res ≠ 0 := ha
    rw [hRes, ← resultant_map_map, ← derivative_map] at h1
    have hle : (derivative Qa).natDegree ≤ (derivative Q).natDegree := by
      rw [hQa, derivative_map]; exact natDegree_map_le
    obtain ⟨kk, hkk⟩ := Nat.exists_eq_add_of_le hle
    rw [← hQa, hkk, resultant_add_right_deg _ _ _ _ _ le_rfl, hQdeg, ← hQadeg,
      hQamonic.coeff_natDegree, one_pow, one_mul] at h1
    exact (isUnit_resultant_iff_isCoprime hQamonic).mp (Ne.isUnit h1)
  have hval : ∀ a : F, Res.eval a ≠ 0 → ∃ b : F, φ b = w.eval (φ a) := by
    intro a ha
    apply hsc
    set z : L := algebraMap M L (w.eval (φ a))
    have hz : aeval z (Q.map (evalRingHom a)) = 0 := by
      rw [aeval_def, ← hcompRing]
      change eval₂ ((algebraMap M L).comp φ) (algebraMap M L (w.eval (φ a))) _ = 0
      rw [← hom_eval₂, hspec a, map_zero]
    exact (hgood a ha).of_dvd (minpoly.dvd F z hz)
  obtain ⟨S, hSsub, hScard⟩ : ∃ S : Finset F, (↑S : Set F) ⊆ {a | Res.eval a ≠ 0} ∧
      S.card = w.natDegree + 1 := by
    have hfin : {a : F | Res.eval a = 0}.Finite := by
      have : {a : F | Res.eval a = 0} ⊆ ↑Res.roots.toFinset := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha
        exact Multiset.mem_toFinset.mpr ((mem_roots hRes0).mpr ha)
      exact (Finset.finite_toSet _).subset this
    have hinf : {a : F | Res.eval a ≠ 0}.Infinite := hfin.infinite_compl
    exact hinf.exists_subset_card_eq _
  have hSgood : ∀ a ∈ S, ∃ b : F, φ b = w.eval (φ a) := fun a ha => hval a (hSsub ha)
  choose! b hb using hSgood
  set w₀ : F[X] := Lagrange.interpolate S id b with hw₀
  have hw₀deg : w₀.degree < S.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  have hw₀eval : ∀ a ∈ S, w₀.eval a = b a := fun a ha =>
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ha
  have hww₀ : w = w₀.map φ := by
    apply eq_of_degrees_lt_of_eval_finset_eq (S.image φ)
    · rw [Finset.card_image_of_injective _ φ.injective, hScard]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · rw [Finset.card_image_of_injective _ φ.injective, degree_map]
      exact hw₀deg
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_map, eval₂_at_apply, hw₀eval a ha, hb a ha]
  have hy₁mem : y₁ ∈ Ft := by
    rw [hy₁w, hww₀, hcomp]; exact hιF_mem w₀
  have : y = (ιF c)⁻¹ * y₁ := by
    rw [hy₁, ← mul_assoc, inv_mul_cancel₀ hcL0, one_mul]
  rw [this]
  exact mul_mem (inv_mem (hιF_mem c)) hy₁mem

end SC1

open IntermediateField

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

def SepClosedIn (F M : IntermediateField k L) : Prop :=
  ∀ y : L, y ∈ M → IsSeparable F y → y ∈ F

theorem SepClosedIn.mono_right {F M M' : IntermediateField k L} (h : SepClosedIn F M)
    (hM : M' ≤ M) : SepClosedIn F M' := fun y hy hs => h y (hM hy) hs

theorem adjoin_coe_adjoin_union (S T : Set L) :
    adjoin k ((adjoin k S : Set L) ∪ T) = adjoin k (S ∪ T) := by
  rw [← restrictScalars_adjoin, adjoin_adjoin_left]

theorem SepClosedIn.adjoin_transcendental [Infinite k] {F M : IntermediateField k L}
    (hFM : F ≤ M) (h : SepClosedIn F M) {t : L} (ht : Transcendental M t) :
    SepClosedIn ((adjoin F {t}).restrictScalars k) ((adjoin M {t}).restrictScalars k) := by
  intro y hy hsep
  have : Infinite F := Infinite.of_injective (algebraMap k F) (algebraMap k F).injective
  let φ : F →+* M := (IntermediateField.inclusion hFM).toRingHom
  have hφ : ∀ a, algebraMap M L (φ a) = algebraMap F L a := fun a => rfl
  have hsc : ∀ m : M, IsSeparable F (algebraMap M L m) → ∃ a, φ a = m := by
    intro m hm
    have hmF : (m : L) ∈ F := h m m.2 hm
    exact ⟨⟨m, hmF⟩, Subtype.ext rfl⟩
  have hy' : y ∈ adjoin M {t} := hy
  have hsep' : IsSeparable (adjoin F {t}) y := hsep
  exact mem_adjoin_simple_of_isSeparable_of_transcendental φ hφ hsc ht hy' hsep'

theorem SepClosedIn.adjoin_transcendental' [Infinite k] {S T : Set L}
    (hST : S ⊆ T) (h : SepClosedIn (adjoin k S) (adjoin k T)) {t : L}
    (ht : Transcendental (adjoin k T) t) :
    SepClosedIn (adjoin k (S ∪ {t})) (adjoin k (T ∪ {t})) := by
  have := h.adjoin_transcendental (adjoin.mono k _ _ hST) ht
  rwa [adjoin_adjoin_left, adjoin_adjoin_left] at this

theorem isSeparable_of_isSeparable_bot {y : L} (h : IsSeparable (⊥ : IntermediateField k L) y) :
    IsSeparable k y := by
  have := isSeparable_transport (L := L) (L' := L) (botEquiv k L).toRingEquiv (RingHom.id L)
    (fun r => ?_) h
  · simpa using this
  · obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp r.2
    have hr : r = algebraMap k (⊥ : IntermediateField k L) a := Subtype.ext ha.symm
    rw [hr]
    change algebraMap k L (botEquiv k L (algebraMap k _ a)) = (algebraMap k (⊥ : IntermediateField
      k L) a : L)
    rw [botEquiv_def]
    rfl

section Permanence

variable [Infinite k] (K : Type*) [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]

theorem sepClosedIn_adjoin_image
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {ι : Type*} (x : ι → L) (hx : AlgebraicIndependent K x) (s : Finset ι) :
    SepClosedIn (adjoin k (x '' ↑s)) (adjoin k (Set.range (algebraMap K L) ∪ x '' ↑s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y hy hsep
    have hE : adjoin k (x '' ((∅ : Finset ι) : Set ι)) = (⊥ : IntermediateField k L) := by
      rw [Finset.coe_empty, Set.image_empty, adjoin_empty]
    have hle : adjoin k (Set.range (algebraMap K L) ∪ x '' ((∅ : Finset ι) : Set ι)) ≤
        (IsScalarTower.toAlgHom k K L).fieldRange := by
      apply adjoin_le_iff.mpr
      rintro _ (⟨θ, rfl⟩ | ⟨_, h, _⟩)
      · exact ⟨θ, rfl⟩
      · exact (Finset.notMem_empty _ h).elim
    obtain ⟨θ, rfl⟩ := AlgHom.mem_fieldRange.mp (hle hy)
    rw [hE] at hsep ⊢
    have h1 : IsSeparable k (algebraMap K L θ) := isSeparable_of_isSeparable_bot hsep
    have h2 : IsSeparable k θ := IsSeparable.tower_bot h1
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (hsc θ h2)
    change algebraMap K L θ ∈ (⊥ : IntermediateField k L)
    rw [← ha, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | insert i s hi IH =>
    have ht : Transcendental (adjoin k (Set.range (algebraMap K L) ∪ x '' ↑s)) (x i) := by
      have h1 : Transcendental (Algebra.adjoin K (x '' ↑s)) (x i) :=
        hx.transcendental_adjoin (s := ↑s) (by exact_mod_cast hi)
      have h2 : Transcendental (IntermediateField.adjoin K (x '' ↑s)) (x i) :=
        IntermediateField.transcendental_adjoin_iff.mpr h1
      have h3 : Transcendental ((IntermediateField.adjoin K (x '' ↑s)).restrictScalars k) (x i) :=
        h2
      rwa [restrictScalars_adjoin_eq] at h3
    have := IH.adjoin_transcendental' (Set.subset_union_right) ht
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.union_singleton, ← Set.union_assoc]
    exact this

theorem sepClosedIn_adjoin_range
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {ι : Type*} [Finite ι] (x : ι → L) (hx : AlgebraicIndependent K x) :
    SepClosedIn (adjoin k (Set.range x)) (adjoin k (Set.range (algebraMap K L) ∪ Set.range x)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have := sepClosedIn_adjoin_image K hsc x hx Finset.univ
  simpa [Set.image_univ] using this

end Permanence

section FinSep

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem linearIndependent_powerBasis_over_adjoin {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent F x) {α : E} (hα : IsIntegral F α) :
    LinearIndependent (adjoin F (Set.range x))
      (fun i => ((adjoin.powerBasis hα).basis i : E)) := by
  classical
  set A : IntermediateField F E := F⟮α⟯
  set pb := adjoin.powerBasis hα
  have : FiniteDimensional F A := adjoin.finiteDimensional hα
  have : Algebra.IsAlgebraic F A := Algebra.IsAlgebraic.of_finite F A
  have hxA : AlgebraicIndependent A x := hx.extendScalars A
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin F (Set.range x))
    (adjoin F (Set.range x))]
  rw [linearIndependent_iff']
  intro u g hsum i hi
  let P : _ → MvPolynomial ι F := fun j => hx.aevalEquiv.symm (g j)
  have hgP : ∀ j, (g j : E) = MvPolynomial.aeval x (P j) := by
    intro j
    have : g j = hx.aevalEquiv (P j) :=
      (hx.aevalEquiv.apply_symm_apply (g j)).symm
    conv_lhs => rw [this]
    rfl
  set Q : MvPolynomial ι A :=
    ∑ j ∈ u, MvPolynomial.C (pb.basis j) * MvPolynomial.map (algebraMap F A) (P j) with hQ
  have hQ0 : MvPolynomial.aeval x Q = 0 := by
    rw [hQ, map_sum]
    have : ∀ j ∈ u, MvPolynomial.aeval x (MvPolynomial.C (pb.basis j) *
        MvPolynomial.map (algebraMap F A) (P j)) = (g j : E) * (pb.basis j : E) := by
      intro j _
      rw [map_mul, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_C, hgP, mul_comm]
      rfl
    rw [Finset.sum_congr rfl this]
    simpa [Algebra.smul_def] using hsum
  have hQzero : Q = 0 := hxA.eq_zero_of_aeval_eq_zero Q hQ0
  have hcoeff : ∀ m : ι →₀ ℕ, ∑ j ∈ u, (P j).coeff m • pb.basis j = 0 := by
    intro m
    have := congrArg (fun p : MvPolynomial ι A => p.coeff m) hQzero
    rw [hQ, MvPolynomial.coeff_sum] at this
    change (∑ j ∈ u, (MvPolynomial.C (pb.basis j) *
      (MvPolynomial.map (algebraMap F A)) (P j)).coeff m) = (0 : A) at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Algebra.smul_def, mul_comm]
  have hPzero : ∀ j ∈ u, P j = 0 := by
    intro j hj
    ext m
    have := linearIndependent_iff'.mp pb.basis.linearIndependent u (fun j => (P j).coeff m)
      (hcoeff m) j hj
    simpa using this
  have : g i = hx.aevalEquiv (P i) :=
    (hx.aevalEquiv.apply_symm_apply (g i)).symm
  rw [this, hPzero i hi, map_zero]

theorem exists_bound_finrank_adjoin_of_fg (hfg : (⊤ : IntermediateField F E).FG) :
    ∃ N : ℕ, ∀ α : E, IsIntegral F α → Module.finrank F F⟮α⟯ ≤ N := by
  classical
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis F E
  set FT : IntermediateField F E := adjoin F (Set.range (Subtype.val : T → E)) with hFT
  have halg : Algebra.IsAlgebraic FT E := hT.isAlgebraic_field
  obtain ⟨G, hG⟩ := hfg
  have hfin : FiniteDimensional FT E := by
    have h1 : adjoin FT (G : Set E) = ⊤ := by
      apply restrictScalars_injective F
      rw [restrictScalars_top, eq_top_iff, ← hG, restrictScalars_adjoin]
      exact adjoin.mono F _ _ Set.subset_union_right
    have : FiniteDimensional FT (adjoin FT (G : Set E)) :=
      finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := FT) z).isIntegral
    rw [h1] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine ⟨Module.finrank FT E, fun α hα => ?_⟩
  have hli := linearIndependent_powerBasis_over_adjoin hT.1 hα
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [(adjoin.powerBasis hα).finrank]
  exact this

theorem exists_isSeparable_forall_mem_adjoin_of_fg (hfg : (⊤ : IntermediateField F E).FG) :
    ∃ γ : E, IsSeparable F γ ∧ ∀ θ : E, IsSeparable F θ → θ ∈ F⟮γ⟯ := by
  classical
  obtain ⟨N, hN⟩ := exists_bound_finrank_adjoin_of_fg hfg
  let P : ℕ → Prop := fun n => ∃ γ : E, IsSeparable F γ ∧ n ≤ Module.finrank F F⟮γ⟯
  set m := Nat.findGreatest P N with hm
  have hP0 : P 0 := ⟨0, by
    have : (0 : E) = algebraMap F E 0 := (map_zero _).symm
    rw [this]; exact isSeparable_algebraMap (0 : F), Nat.zero_le _⟩
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨γ, hγsep, hγdeg⟩ := hPm
  refine ⟨γ, hγsep, fun θ hθ => ?_⟩
  have : Algebra.IsSeparable F F⟮γ, θ⟯ := isSeparable_adjoin_pair_of_isSeparable F E hγsep hθ
  have : FiniteDimensional F F⟮γ, θ⟯ := by
    apply finiteDimensional_adjoin
    rintro z (rfl | rfl)
    exacts [hγsep.isIntegral, hθ.isIntegral]
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element F F⟮γ, θ⟯
  have hβE : F⟮(β : E)⟯ = F⟮γ, θ⟯ := by
    rw [← lift_adjoin_simple, hβ, lift_top]
  have hβsep : IsSeparable F (β : E) := by
    have := Algebra.IsSeparable.isSeparable F β
    exact (isSeparable_map_iff (F⟮γ, θ⟯).val Subtype.val_injective).mpr this
  have hβdeg : Module.finrank F F⟮(β : E)⟯ ≤ m := by
    have hle : Module.finrank F F⟮(β : E)⟯ ≤ N := hN _ hβsep.isIntegral
    exact Nat.le_findGreatest hle ⟨β, hβsep, le_rfl⟩
  have hγle : F⟮γ⟯ ≤ F⟮(β : E)⟯ := by
    rw [hβE]
    apply adjoin.mono
    exact Set.singleton_subset_iff.mpr (Or.inl rfl)
  have : FiniteDimensional F F⟮(β : E)⟯ := adjoin.finiteDimensional hβsep.isIntegral
  have heq : F⟮γ⟯ = F⟮(β : E)⟯ :=
    eq_of_le_of_finrank_le hγle (hβdeg.trans hγdeg)
  rw [heq, hβE]
  exact subset_adjoin F _ (Or.inr rfl)

theorem exists_ne_adjoin_simple_eq {α : Type*} [Infinite α]
    (hfg : (⊤ : IntermediateField F E).FG) (θ : α → E) (hθ : ∀ a, IsSeparable F (θ a)) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ F⟮θ a₁⟯ = F⟮θ a₂⟯ := by
  classical
  obtain ⟨γ, hγsep, hγall⟩ := exists_isSeparable_forall_mem_adjoin_of_fg hfg
  set S₀ : IntermediateField F E := F⟮γ⟯ with hS₀
  have hθmem : ∀ a, θ a ∈ S₀ := fun a => hγall _ (hθ a)
  have : FiniteDimensional F S₀ := adjoin.finiteDimensional hγsep.isIntegral
  have : Algebra.IsAlgebraic F S₀ := Algebra.IsAlgebraic.of_finite _ _
  have : Finite (IntermediateField F S₀) := by
    apply Field.finite_intermediateField_of_exists_primitive_element
    refine ⟨⟨γ, mem_adjoin_simple_self F γ⟩, ?_⟩
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  let Φ : α → IntermediateField F S₀ := fun a => F⟮(⟨θ a, hθmem a⟩ : S₀)⟯
  obtain ⟨a₁, a₂, hne, hΦ⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  refine ⟨a₁, a₂, hne, ?_⟩
  have := congrArg lift hΦ
  simpa only [Φ, lift_adjoin_simple] using this

end FinSep

section Bookkeeping

variable {K : Type*} [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]

theorem map_adjoin_range_union_singleton {ι : Type*} (σ : L ≃ₐ[k] L) (x : ι → L) (b : ι → k)
    (hσx : ∀ i, σ (x i) = x i + algebraMap k L (b i)) (ξ ξ' : L) (hσξ : σ ξ = ξ') :
    (adjoin k (Set.range x ∪ {ξ})).map (σ : L →ₐ[k] L) = adjoin k (Set.range x ∪ {ξ'}) := by
  rw [adjoin_map]
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨z, hz | hz, rfl⟩
    · obtain ⟨i, rfl⟩ := hz
      change σ (x i) ∈ adjoin k (Set.range x ∪ {ξ'})
      rw [hσx]
      exact add_mem (subset_adjoin k _ (Or.inl ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      change σ z ∈ adjoin k (Set.range x ∪ {ξ'})
      rw [hσξ]
      exact subset_adjoin k _ (Or.inr rfl)
  · apply adjoin_le_iff.mpr
    rintro z (⟨i, rfl⟩ | hz)
    · have : x i = σ (x i) - algebraMap k L (b i) := by rw [hσx]; ring
      rw [this]
      exact sub_mem (subset_adjoin k _ ⟨x i, Or.inl ⟨i, rfl⟩, rfl⟩)
        (IntermediateField.algebraMap_mem _ _)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [← hσξ]
      exact subset_adjoin k _ ⟨ξ, Or.inr rfl, rfl⟩

theorem fg_top_of_adjoin_eq_top (hfg : (⊤ : IntermediateField k K).FG) {S : Set L}
    (htop : adjoin k (Set.range (algebraMap K L) ∪ S) = ⊤) (E : IntermediateField k L)
    (hS : S ⊆ E) : (⊤ : IntermediateField E L).FG := by
  classical
  obtain ⟨G, hG⟩ := hfg
  refine ⟨G.image (algebraMap K L), ?_⟩
  apply restrictScalars_injective k
  rw [restrictScalars_top, restrictScalars_adjoin, eq_top_iff, ← htop]
  apply adjoin_le_iff.mpr
  rintro z (⟨y, rfl⟩ | hz)
  · have hy : y ∈ adjoin k (G : Set K) := by rw [hG]; exact mem_top
    have : algebraMap K L y ∈ (adjoin k (G : Set K)).map (IsScalarTower.toAlgHom k K L) :=
      ⟨y, hy, rfl⟩
    rw [adjoin_map] at this
    refine adjoin.mono k _ _ ?_ this
    intro w hw
    refine Or.inr ?_
    rw [Finset.coe_image]
    exact hw
  · exact subset_adjoin k _ (Or.inl (hS hz))

theorem mem_of_two_shifts (N : IntermediateField k L) {ξ δ : L} {a₁ a₂ : k} (hne : a₁ ≠ a₂)
    (h₁ : ξ + algebraMap k L a₁ * δ ∈ N) (h₂ : ξ + algebraMap k L a₂ * δ ∈ N) :
    ξ ∈ N ∧ δ ∈ N := by
  have hα : algebraMap k L a₂ - algebraMap k L a₁ ≠ 0 := by
    rw [← map_sub]; exact (rootMapNeZero _).mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hδeq : δ = (algebraMap k L a₂ - algebraMap k L a₁)⁻¹ *
      ((ξ + algebraMap k L a₂ * δ) - (ξ + algebraMap k L a₁ * δ)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hα]; ring
  have hδN : δ ∈ N := by
    rw [hδeq]
    exact mul_mem (inv_mem (sub_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.algebraMap_mem _ _))) (sub_mem h₂ h₁)
  refine ⟨?_, hδN⟩
  have hξeq : ξ = (ξ + algebraMap k L a₁ * δ) - algebraMap k L a₁ * δ := by ring
  rw [hξeq]
  exact sub_mem h₁ (mul_mem (IntermediateField.algebraMap_mem _ _) hδN)

end Bookkeeping

section Omega

variable (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ)

noncomputable def tau (b : Fin (n + 1) → K) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (b i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (b i))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply, add_sub_cancel_right])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply,
        sub_add_cancel])

@[local simp] theorem tau_X (b : Fin (n + 1) → K) (i : Fin (n + 1)) :
    tau K n b (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (b i) := by
  exact MvPolynomial.aeval_X (R := K)
    (fun j => MvPolynomial.X j + MvPolynomial.C (b j)) i

noncomputable def sigma (b : Fin (n + 1) → K) :
    FractionRing (MvPolynomial (Fin (n + 1)) K) ≃ₐ[k] FractionRing (MvPolynomial (Fin (n + 1)) K) :=
  (IsFractionRing.algEquivOfAlgEquiv (K := FractionRing (MvPolynomial (Fin (n + 1)) K))
    (L := FractionRing (MvPolynomial (Fin (n + 1)) K)) (tau K n b)).restrictScalars k

theorem sigma_algebraMap (b : Fin (n + 1) → K) (p : MvPolynomial (Fin (n + 1)) K) :
    sigma k K n b (algebraMap _ _ p) = algebraMap _ _ (tau K n b p) := by
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap (tau K n b) p

theorem sigma_X (b : Fin (n + 1) → K) (i : Fin (n + 1)) :
    sigma k K n b (algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) =
      algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) + algebraMap K _ (b i) := by
  rw [sigma_algebraMap, tau_X, map_add]
  congr 1

theorem sigma_algebraMap_K (b : Fin (n + 1) → K) (g : K) :
    sigma k K n b (algebraMap K _ g) = algebraMap K _ g := by
  change (IsFractionRing.algEquivOfAlgEquiv _ : _ ≃ₐ[K] _) _ = _
  exact AlgEquiv.commutes _ g

theorem adjoin_range_union_range_X_eq_top :
    adjoin k (Set.range (algebraMap K (FractionRing (MvPolynomial (Fin (n + 1)) K))) ∪
      Set.range (fun i => algebraMap (MvPolynomial (Fin (n + 1)) K)
        (FractionRing (MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.X i))) = ⊤ := by
  set Ω := FractionRing (MvPolynomial (Fin (n + 1)) K)
  set N := adjoin k (Set.range (algebraMap K Ω) ∪
      Set.range (fun i => algebraMap (MvPolynomial (Fin (n + 1)) K) Ω (MvPolynomial.X i)))
  have hpoly : ∀ p : MvPolynomial (Fin (n + 1)) K, algebraMap _ Ω p ∈ N := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact subset_adjoin k _ (Or.inl ⟨a, rfl⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (subset_adjoin k _ (Or.inr ⟨i, rfl⟩))
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (n + 1)) K) z
  exact div_mem (hpoly p) (hpoly q)

end Omega

section ChangeVar

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ}

theorem transcendental_shift (x : Fin (n + 1) → Ω) (ξ δ : Ω)
    (hind : AlgebraicIndependent k (Fin.snoc (Fin.snoc x ξ) δ)) {a₁ a₂ : k} (hne : a₁ ≠ a₂) :
    Transcendental (adjoin k (Set.range x ∪ {ξ + algebraMap k Ω a₁ * δ}))
      (ξ + algebraMap k Ω a₂ * δ) := by
  classical
  set v : Fin (n + 3) → Ω := Fin.snoc (Fin.snoc x ξ) δ with hv
  set iξ : Fin (n + 3) := (Fin.last (n + 1)).castSucc with hiξ
  set iδ : Fin (n + 3) := Fin.last (n + 2) with hiδ
  have hvξ : v iξ = ξ := by simp [hv, hiξ]
  have hvδ : v iδ = δ := by simp [hv, hiδ]
  have hvx : ∀ i : Fin (n + 1), v i.castSucc.castSucc = x i := by intro i; simp [hv]
  set e : k := (a₂ - a₁)⁻¹ with he
  have hsub : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hee : (a₂ - a₁) * e = 1 := mul_inv_cancel₀ hsub
  let X : Fin (n + 3) → MvPolynomial (Fin (n + 3)) k := MvPolynomial.X
  let C : k →+* MvPolynomial (Fin (n + 3)) k := MvPolynomial.C
  set f : Fin (n + 3) → MvPolynomial (Fin (n + 3)) k :=
    Fin.snoc (Fin.snoc (fun i : Fin (n + 1) => X i.castSucc.castSucc)
      (X iξ + C a₁ * X iδ)) (X iξ + C a₂ * X iδ) with hf
  set g : Fin (n + 3) → MvPolynomial (Fin (n + 3)) k :=
    Fin.snoc (Fin.snoc (fun i : Fin (n + 1) => X i.castSucc.castSucc)
      (C (a₂ * e) * X iξ - C (a₁ * e) * X iδ)) (C e * (X iδ - X iξ)) with hg
  have hfx : ∀ i : Fin (n + 1), f i.castSucc.castSucc = X i.castSucc.castSucc := by
    intro i; simp [hf]
  have hfξ : f iξ = X iξ + C a₁ * X iδ := by simp [hf, hiξ]
  have hfδ : f iδ = X iξ + C a₂ * X iδ := by simp [hf, hiδ]
  have hgx : ∀ i : Fin (n + 1), g i.castSucc.castSucc = X i.castSucc.castSucc := by
    intro i; rw [hg, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hgξ : g iξ = C (a₂ * e) * X iξ - C (a₁ * e) * X iδ := by simp [hg, hiξ]
  have hgδ : g iδ = C e * (X iδ - X iξ) := by simp [hg, hiδ]
  have heC : C a₂ * C e - C a₁ * C e = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← sub_mul, hee, map_one]
  have hcomp : (MvPolynomial.aeval g).comp (MvPolynomial.aeval f) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
    induction i using Fin.lastCases with
    | last =>
      change MvPolynomial.aeval g (f iδ) = X iδ
      rw [hfδ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hgξ, hgδ, map_mul, map_mul]
      linear_combination (X iδ) * heC
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        change MvPolynomial.aeval g (f iξ) = X iξ
        rw [hfξ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hgξ, hgδ, map_mul, map_mul]
        linear_combination (X iξ) * heC
      | cast j =>
        rw [hfx, MvPolynomial.aeval_X, hgx]
  have hfind : AlgebraicIndependent k f := by
    change Function.Injective (MvPolynomial.aeval f)
    intro p q hpq
    have := congrArg (MvPolynomial.aeval g) hpq
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp, AlgHom.id_apply,
      AlgHom.id_apply] at this
  have hnew := hind.aeval_of_algebraicIndependent hfind
  set v' : Fin (n + 3) → Ω := fun i => MvPolynomial.aeval v (f i) with hv'
  have hv'x : ∀ i : Fin (n + 1), v' i.castSucc.castSucc = x i := by
    intro i; rw [hv']; dsimp only; rw [hfx, MvPolynomial.aeval_X, hvx]
  have hv'ξ : v' iξ = ξ + algebraMap k Ω a₁ * δ := by
    rw [hv']; dsimp only
    rw [hfξ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, hvξ, hvδ]
  have hv'δ : v' iδ = ξ + algebraMap k Ω a₂ * δ := by
    rw [hv']; dsimp only
    rw [hfδ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, hvξ, hvδ]
  have hnew' : AlgebraicIndependent k v' := hnew
  have htr : Transcendental (Algebra.adjoin k (v' '' {iδ}ᶜ)) (v' iδ) :=
    hnew'.transcendental_adjoin (s := {iδ}ᶜ) (i := iδ) (by
      intro hi
      exact hi rfl)
  rw [hv'δ] at htr
  have htr' : Transcendental (IntermediateField.adjoin k (v' '' {iδ}ᶜ))
      (ξ + algebraMap k Ω a₂ * δ) :=
    IntermediateField.transcendental_adjoin_iff.mpr htr
  apply Transcendental.of_tower_top_of_subalgebra_le
    (A := (adjoin k (Set.range x ∪ {ξ + algebraMap k Ω a₁ * δ})).toSubalgebra)
    (B := (adjoin k (v' '' {iδ}ᶜ)).toSubalgebra) ?_ htr'
  apply adjoin.mono
  rintro z (⟨i, rfl⟩ | rfl)
  · refine ⟨i.castSucc.castSucc, ?_, hv'x i⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hiδ]
    exact ne_of_lt (Fin.castSucc_lt_last _)
  · refine ⟨iξ, ?_, hv'ξ⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hiδ, hiξ]
    exact ne_of_lt (Fin.castSucc_lt_last _)

end ChangeVar

section Final

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]


theorem transcendental_restrictScalars_adjoin {L : Type*} [Field L] [Algebra k L]
    {E : IntermediateField k L} {θ t : L} (hθ : IsIntegral E θ)
    (ht : Transcendental E t) : Transcendental ((adjoin E {θ}).restrictScalars k) t := by
  change Transcendental (adjoin E {θ}) t
  intro halg
  have : FiniteDimensional E (adjoin E {θ}) := adjoin.finiteDimensional hθ
  have : Algebra.IsIntegral E (adjoin E {θ}) := Algebra.IsIntegral.of_finite _ _
  have hint : IsIntegral E t := isIntegral_trans (R := E) _ halg.isIntegral
  exact ht hint.isAlgebraic

variable [Infinite k]

theorem fieldBertini
    (hfg : (⊤ : IntermediateField k K).FG)
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {n : ℕ} (g : Fin (n + 1) → K) (c : Fin (n + 1) → k)
    (x : Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hx : ∀ i, x i = algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X i))
    (hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc x (∑ i, algebraMap K _ (g i) * x i)) (algebraMap K _ (∑ i, c i • g i))))
    (θ : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hθ : IsSeparable
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i})) θ) :
    θ ∈ IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i}) := by
  classical
  set φK : K →+* (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := algebraMap K (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) with hφK
  set ξ : (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := ∑ i, φK (g i) * x i with hξ
  set δ : (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := φK (∑ i, c i • g i) with hδ
  have hδ' : δ = ∑ i, algebraMap k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) (c i) * φK (g i) := by
    rw [hδ, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, map_mul, hφK, ← IsScalarTower.algebraMap_apply]
  set K₀ : IntermediateField k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := adjoin k (Set.range x) with hK₀
  set K₁ : IntermediateField k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := adjoin k (Set.range x ∪ {ξ}) with hK₁
  set K₂ : IntermediateField k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := adjoin k (Set.range x ∪ {ξ} ∪ {δ}) with hK₂
  have hxK₀ : ∀ i, x i ∈ K₀ := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have hK₀K₂ : K₀ ≤ K₂ := adjoin.mono k _ _ (fun z hz => Or.inl (Or.inl hz))
  have hξK₂ : ξ ∈ K₂ := subset_adjoin k _ (Or.inl (Or.inr rfl))
  have hδK₂ : δ ∈ K₂ := subset_adjoin k _ (Or.inr rfl)
  have hxK : AlgebraicIndependent K x := by
    have h0 := (MvPolynomial.algebraicIndependent_X (Fin (n + 1)) K).map
      (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin (n + 1)) K) (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))))
      (IsFractionRing.injective (MvPolynomial (Fin (n + 1)) K) (FractionRing (MvPolynomial (Fin ((n) + 1)) (K)))).injOn
    convert h0 using 1
    funext i; exact hx i
  have hxfun : (fun i => algebraMap (MvPolynomial (Fin (n + 1)) K) (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) (MvPolynomial.X i)) = x
    :=
    (funext hx).symm
  have htop : adjoin k (Set.range φK ∪ Set.range x) = ⊤ := by
    have := adjoin_range_union_range_X_eq_top k K n
    rwa [hxfun] at this
  have hK₀sc : SepClosedIn K₀ ⊤ := by
    have := sepClosedIn_adjoin_range (k := k) (L := (FractionRing (MvPolynomial (Fin ((n) + 1)) (K)))) K hsc x hxK
    rwa [htop] at this
  let σ : k → ((FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) ≃ₐ[k] (FractionRing (MvPolynomial (Fin ((n) + 1)) (K)))) := fun a => sigma k K n (fun i => algebraMap k K (a * c i))
  have hσx : ∀ a i, σ a (x i) = x i + algebraMap k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) (a * c i) := by
    intro a i
    rw [hx i]
    change sigma k K n _ _ = _
    rw [sigma_X, ← IsScalarTower.algebraMap_apply]
  have hσK : ∀ a (z : K), σ a (φK z) = φK z := fun a z => sigma_algebraMap_K k K n _ z
  set ξ_ : k → (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := fun a => ξ + algebraMap k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) a * δ with hξ_
  have hσξ : ∀ a, σ a ξ = ξ_ a := by
    intro a
    rw [hξ_]; dsimp only
    rw [hξ, map_sum, hδ', Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hσK, hσx, map_mul]
    ring
  set θ_ : k → (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := fun a => σ a θ with hθ_
  set K₁' : k → IntermediateField k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := fun a => adjoin k (Set.range x ∪ {ξ_ a}) with hK₁'
  have hK₁map : ∀ a, K₁.map (σ a : (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) →ₐ[k] (FractionRing (MvPolynomial (Fin ((n) + 1)) (K)))) = K₁' a := fun a =>
    map_adjoin_range_union_singleton (σ a) x (fun i => a * c i) (hσx a) ξ (ξ_ a) (hσξ a)
  have hθsep : ∀ a, IsSeparable (K₁' a) (θ_ a) := by
    intro a
    have h1 : IsSeparable (K₁.map (σ a : (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) →ₐ[k] (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))))) (σ a θ) :=
      isSeparable_transport (intermediateFieldMap (σ a) K₁).toRingEquiv
        (σ a : (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) →+* (FractionRing (MvPolynomial (Fin ((n) + 1)) (K)))) (fun r => rfl) hθ
    rw [hK₁map] at h1
    exact h1
  have hξ_K₂ : ∀ a, ξ_ a ∈ K₂ := fun a => add_mem hξK₂ (mul_mem (IntermediateField.algebraMap_mem _ _) hδK₂)
  have hK₁'le : ∀ a, K₁' a ≤ K₂ := by
    intro a
    apply adjoin_le_iff.mpr
    rintro z (⟨i, rfl⟩ | rfl)
    · exact hK₀K₂ (hxK₀ i)
    · exact hξ_K₂ a
  have hθsepK₂ : ∀ a, IsSeparable K₂ (θ_ a) := by
    intro a
    let : Algebra (K₁' a) K₂ := (IntermediateField.inclusion (hK₁'le a)).toAlgebra
    have : IsScalarTower (K₁' a) K₂ (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact IsSeparable.tower_top K₂ (hθsep a)
  have hfgK₂ : (⊤ : IntermediateField K₂ (FractionRing (MvPolynomial (Fin ((n) + 1)) (K)))).FG :=
    fg_top_of_adjoin_eq_top hfg htop K₂ (by rintro _ ⟨i, rfl⟩; exact hK₀K₂ (hxK₀ i))
  obtain ⟨a₁, a₂, hne, hadj⟩ := exists_ne_adjoin_simple_eq hfgK₂ θ_ hθsepK₂
  have htrans : Transcendental (K₁' a₁) (ξ_ a₂) := transcendental_shift x ξ δ hind hne
  set E₁ : IntermediateField k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := K₁' a₁ with hE₁
  set M : IntermediateField k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := (adjoin E₁ {θ_ a₁}).restrictScalars k with hM
  have hMtrans : Transcendental M (ξ_ a₂) :=
    transcendental_restrictScalars_adjoin (hθsep a₁).isIntegral htrans
  have hE₁M : E₁ ≤ M := fun z hz =>
    IntermediateField.algebraMap_mem (adjoin E₁ {θ_ a₁}) ⟨z, hz⟩
  have hK₀E₁ : K₀ ≤ E₁ := adjoin.mono k _ _ Set.subset_union_left
  have hK₀M : K₀ ≤ M := hK₀E₁.trans hE₁M
  have hscM : SepClosedIn K₀ M := hK₀sc.mono_right le_top
  have hres := hscM.adjoin_transcendental hK₀M hMtrans
  have hleft : (adjoin K₀ {ξ_ a₂}).restrictScalars k = K₁' a₂ := by
    rw [hK₀, adjoin_adjoin_left]
  have hθ₁M : θ_ a₁ ∈ M := mem_adjoin_simple_self E₁ (θ_ a₁)
  have hright : θ_ a₂ ∈ (adjoin M {ξ_ a₂}).restrictScalars k := by
    rw [restrictScalars_adjoin]
    have h1 : θ_ a₂ ∈ (adjoin K₂ {θ_ a₁}).restrictScalars k := by
      rw [mem_restrictScalars, hadj]; exact mem_adjoin_simple_self K₂ _
    rw [restrictScalars_adjoin, hK₂, adjoin_coe_adjoin_union] at h1
    refine (adjoin_le_iff.mpr ?_) h1
    set N : IntermediateField k (FractionRing (MvPolynomial (Fin ((n) + 1)) (K))) := adjoin k ((M : Set (FractionRing (MvPolynomial (Fin ((n) + 1)) (K)))) ∪ {ξ_ a₂}) with hN
    have hMN : M ≤ N := fun z hz => subset_adjoin k _ (Or.inl hz)
    have hξ₁N : ξ_ a₁ ∈ N := hMN (hE₁M (subset_adjoin k _ (Or.inr rfl)))
    have hξ₂N : ξ_ a₂ ∈ N := subset_adjoin k _ (Or.inr rfl)
    obtain ⟨hξN, hδN⟩ := mem_of_two_shifts N hne hξ₁N hξ₂N
    rintro z (((⟨i, rfl⟩ | rfl) | rfl) | rfl)
    · exact hMN (hK₀M (hxK₀ i))
    · exact hξN
    · exact hδN
    · exact hMN hθ₁M
  have hsep₂ : IsSeparable ((adjoin K₀ {ξ_ a₂}).restrictScalars k) (θ_ a₂) := by
    rw [hleft]; exact hθsep a₂
  have hfinal := hres (θ_ a₂) hright hsep₂
  rw [hleft, ← hK₁map] at hfinal
  obtain ⟨z, hz, hzθ⟩ := (IntermediateField.mem_map K₁).mp hfinal
  have : z = θ := (σ a₂).injective hzθ
  rw [← this]
  exact hz

end Final

end P2mFieldBertini

universe u v

end IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent
end AlgebraicCurves.Foundations.FieldTheory.Proofs
end ProofImplementation

universe u v
open AlgebraicCurves.Foundations.FieldTheory.Proofs AlgebraicCurves.Foundations.FieldTheory.Proofs.IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent Polynomial in
theorem IntermediateField.mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent
    {k : Type u} {K : Type v} [Field k] [Infinite k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {n : ℕ} (g : Fin (n + 1) → K) (c : Fin (n + 1) → k)
    (x : Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hx : ∀ i, x i = algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X i))
    (hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc x (∑ i, algebraMap K _ (g i) * x i)) (algebraMap K _ (∑ i, c i • g i))))
    (θ : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hθ : IsSeparable
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i})) θ) :
    θ ∈ IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i}) :=
  P2mFieldBertini.fieldBertini hfg hsc g c x hx hind θ hθ

end Src_DotTwoChevalleyPort018

section Src_DotTwoNeronPort024

section

namespace AbelianVarieties.NOSProofs.CotangentSyzygies

universe u v w w'

open scoped Pointwise

namespace KoszulSyzygies

section Alt

variable {A : Type*} [CommRing A]

def IsAlt {n : ℕ} {M : Type*} [AddCommGroup M] (d : Fin n → Fin n → M) : Prop :=
  (∀ j, d j j = 0) ∧ ∀ j l, d j l = - d l j

theorem sum_sum_smul_eq_zero_of_isAlt {n : ℕ} {M : Type*} [AddCommGroup M] [Module A M]
    (a : Fin n → A) (d : Fin n → Fin n → M) (hd : IsAlt d) :
    ∑ j, ∑ l, (a j * a l) • d j l = 0 := by
  classical
  rw [← Finset.sum_product' Finset.univ Finset.univ (fun j l => (a j * a l) • d j l)]
  refine Finset.sum_ninvolution (fun p => p.swap) ?_ ?_ (fun p => Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun p => Prod.swap_swap p)
  · rintro ⟨j, l⟩
    simp only [Prod.swap_prod_mk]
    rw [hd.2 l j, mul_comm (a l) (a j), smul_neg, add_neg_cancel]
  · rintro ⟨j, l⟩ hne heq
    apply hne
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp only [hd.1, smul_zero]
theorem exists_isAlt_lift {n : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (π : M →+ N) (hπ : Function.Surjective π) (d : Fin n → Fin n → N) (hd : IsAlt d) :
    ∃ D : Fin n → Fin n → M, IsAlt D ∧ ∀ j l, π (D j l) = d j l := by
  classical
  choose L hL using hπ
  refine ⟨fun j l => if j < l then L (d j l) else if l < j then - L (d l j) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j
    simp only [lt_self_iff_false, ite_false]
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp only [h, not_lt.mpr h.le, ite_true, ite_false, neg_neg]
    · simp only [lt_self_iff_false, ite_false, neg_zero]
    · simp only [h, not_lt.mpr h.le, ite_true, ite_false]
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp only [h, ite_true, hL]
    · simp only [lt_self_iff_false, ite_false, map_zero, hd.1]
    · simp only [h, not_lt.mpr h.le, ite_false, ite_true, map_neg, hL]
      exact (hd.2 j l).symm

def HasKoszulSyzygies {n : ℕ} (r : Fin n → A) : Prop :=
  ∀ m : Fin n → A, ∑ j, r j * m j = 0 →
    ∃ d : Fin n → Fin n → A, IsAlt d ∧ ∀ j, m j = ∑ l, r l * d j l

end Alt

end KoszulSyzygies

namespace KoszulSyzygies

section KerSq

variable {A B : Type*} [CommRing A] [CommRing B]

theorem exists_sum_eq_of_mem_span_range_mul {n : ℕ} (v : Fin n → A) (N : Ideal A) {x : A}
    (hx : x ∈ Ideal.span (Set.range v) * N) : ∃ m : Fin n → N, x = ∑ j, v j * m j := by
  classical
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp ha
    refine ⟨fun j => ⟨c j * b, N.mul_mem_left _ hb⟩, ?_⟩
    simp only [Finset.sum_mul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rintro x y ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    refine ⟨fun j => m₁ j + m₂ j, ?_⟩
    simp only [Submodule.coe_add, mul_add, Finset.sum_add_distrib]
theorem ker_inf_sq_le_ker_mul (φ : A →+* B) (hφ : Function.Surjective φ) {n : ℕ} (r : Fin n → B)
    (hsyz : HasKoszulSyzygies r) :
    RingHom.ker φ ⊓ (Ideal.comap φ (Ideal.span (Set.range r))) ^ 2 ≤
      RingHom.ker φ * Ideal.comap φ (Ideal.span (Set.range r)) := by
  classical
  choose rt hrt using fun j => hφ (r j)
  set I' := RingHom.ker φ with hI'
  set F : Ideal A := Ideal.span (Set.range rt) with hF
  have hmapF : F.map φ = Ideal.span (Set.range r) := by
    rw [hF, Ideal.map_span, ← Set.range_comp]
    have : (⇑φ ∘ rt) = r := funext fun j => hrt j
    rw [this]
  have hJ : Ideal.comap φ (Ideal.span (Set.range r)) = F ⊔ I' := by
    rw [← hmapF, Ideal.comap_map_of_surjective φ hφ, hI', ← RingHom.ker_eq_comap_bot]
  set J := Ideal.comap φ (Ideal.span (Set.range r)) with hJdef
  have hI'J : I' ≤ J := by rw [hJ]; exact le_sup_right
  have hFJ : F ≤ J := by rw [hJ]; exact le_sup_left
  have hsq : J ^ 2 ≤ I' * J ⊔ F ^ 2 := by
    rw [pow_two, pow_two]
    conv_lhs => rw [hJ]
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact le_sup_right
    · rw [mul_comm]; exact le_sup_of_le_left (Ideal.mul_mono_right hFJ)
    · exact le_sup_of_le_left (Ideal.mul_mono_right hFJ)
    · exact le_sup_of_le_left (Ideal.mul_mono_right hI'J)
  rintro x ⟨hxI, hxJ⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hsq hxJ)
  have hzI : z ∈ I' := by
    have : y ∈ I' := Ideal.mul_le_left hy
    simpa only [add_sub_cancel_left] using (Submodule.sub_mem _ hxI this)
  refine Submodule.add_mem _ hy ?_
  rw [pow_two, hF] at hz
  obtain ⟨m, rfl⟩ := exists_sum_eq_of_mem_span_range_mul rt (Ideal.span (Set.range rt)) hz
  have hrel : ∑ j, r j * φ (m j) = 0 := by
    have := (RingHom.mem_ker).mp (hI' ▸ hzI)
    simpa only [map_sum, map_mul, hrt] using this
  obtain ⟨dB, hdB, hmdB⟩ := hsyz (fun j => φ (m j)) hrel
  obtain ⟨D, hD, hDD⟩ := exists_isAlt_lift φ.toAddMonoidHom hφ dB hdB
  have he : ∀ j, (m j : A) - ∑ l, rt l * D j l ∈ I' := by
    intro j
    rw [hI', RingHom.mem_ker, map_sub, map_sum]
    simp only [map_mul, hrt]
    change φ (m j) - ∑ l, r l * φ.toAddMonoidHom (D j l) = 0
    simp only [hDD, hmdB j, sub_self]
  have hsplit : ∑ j, rt j * (m j : A) =
      ∑ j, rt j * ((m j : A) - ∑ l, rt l * D j l) + ∑ j, ∑ l, (rt j * rt l) • D j l := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, smul_eq_mul, mul_assoc]
    abel
  rw [hsplit, sum_sum_smul_eq_zero_of_isAlt rt D hD, add_zero]
  refine Ideal.sum_mem _ fun j _ => ?_
  exact Ideal.mul_mem_mul_rev (he j) (hFJ (Ideal.subset_span ⟨j, rfl⟩))
end KerSq

end KoszulSyzygies

namespace KoszulSyzygies

section Comp

open Algebra
open Algebra.Generators
open MvPolynomial
open TensorProduct
open Algebra.TensorProduct

universe w₁ w₂ u₁ u₂ u₃

variable {R : Type u₁} {S : Type u₂} {T : Type u₃} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  {ι : Type w₁} {σ : Type w₂} (Q : Generators S T ι) (P : Generators R S σ)

noncomputable abbrev compAlgebra : Algebra P.Ring (Q.comp P).Ring :=
  ((Q.toComp P).toAlgHom : P.Ring →+* (Q.comp P).Ring).toAlgebra

noncomputable local instance s4n024CompAlg : Algebra P.Ring (Q.comp P).Ring := compAlgebra Q P

lemma compAlgebra_algebraMap_apply (p : P.Ring) :
    algebraMap P.Ring (Q.comp P).Ring p = rename Sum.inr p := by
  change (Q.toComp P).toAlgHom p = _
  rw [Generators.toComp_toAlgHom]
lemma compAlgebra_smul_def (p : P.Ring) (q : (Q.comp P).Ring) :
    p • q = rename Sum.inr p * q := by
  rw [Algebra.smul_def, compAlgebra_algebraMap_apply]

noncomputable def compLinearEquiv : MvPolynomial ι P.Ring ≃ₗ[P.Ring] (Q.comp P).Ring where
  toFun := (sumRingEquiv R ι σ).symm
  invFun := sumRingEquiv R ι σ
  map_add' := map_add _
  map_smul' p f := by
    rw [RingHom.id_apply, compAlgebra_smul_def, Algebra.smul_def, map_mul,
        MvPolynomial.algebraMap_eq]
    congr 1
    change (((sumRingEquiv R ι σ).symm : MvPolynomial ι P.Ring →+* (Q.comp P).Ring).comp
        (C : P.Ring →+* MvPolynomial ι P.Ring)) p = rename Sum.inr p
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun s => ?_)
    · rw [RingHom.comp_apply, RingHom.coe_coe, sumRingEquiv_symm_C_C]
      exact (rename_C (Sum.inr (β := σ) (α := ι)) r).symm
    · rw [RingHom.comp_apply, RingHom.coe_coe, sumRingEquiv_symm_C_X]
      exact (rename_X (Sum.inr (β := σ) (α := ι)) s).symm
  left_inv p := (sumRingEquiv R ι σ).apply_symm_apply p
  right_inv p := (sumRingEquiv R ι σ).symm_apply_apply p
local instance compAlgebra_free : Module.Free P.Ring (Q.comp P).Ring :=
  Module.Free.of_equiv (compLinearEquiv Q P)

noncomputable def nu : (Q.comp P).Ring ⊗[P.Ring] P.ker →ₗ[P.Ring] (Q.comp P).Ring :=
  (TensorProduct.rid P.Ring (Q.comp P).Ring).toLinearMap ∘ₗ (P.ker.subtype.lTensor (Q.comp P).Ring)

lemma nu_tmul (q : (Q.comp P).Ring) (a : P.ker) :
    nu Q P (q ⊗ₜ a) = rename Sum.inr (a : P.Ring) * q := by
  simp only [nu, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, Submodule.coe_subtype, TensorProduct.rid_tmul, compAlgebra_smul_def]
lemma nu_injective : Function.Injective (nu Q P) := by
  refine (TensorProduct.rid P.Ring (Q.comp P).Ring).injective.comp ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap _ P.ker.injective_subtype
lemma map_toComp_le_ker : P.ker.map (Q.toComp P).toAlgHom ≤ (Q.comp P).ker := by
  rw [Q.ker_comp_eq_sup P]
  exact le_sup_left
lemma nu_mem_map (y : (Q.comp P).Ring ⊗[P.Ring] P.ker) :
    nu Q P y ∈ P.ker.map (Q.toComp P).toAlgHom := by
  induction y using TensorProduct.inductionOn with
  | tmul q a =>
    rw [nu_tmul]
    rw [← Generators.toComp_toAlgHom Q P]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (Q.toComp P).toAlgHom a.2)
  | add x y hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
lemma nu_mem_ker (y : (Q.comp P).Ring ⊗[P.Ring] P.ker) : nu Q P y ∈ (Q.comp P).ker :=
  map_toComp_le_ker Q P (nu_mem_map Q P y)

lemma algebraMap_rename_inr (p : P.Ring) :
    algebraMap (Q.comp P).Ring T (rename Sum.inr p) = algebraMap S T (algebraMap P.Ring S p) := by
  rw [Generators.algebraMap_apply, Generators.algebraMap_apply, ← toComp_toAlgHom Q P,
    Hom.algebraMap_toAlgHom]

noncomputable def thetaAux (q : (Q.comp P).Ring) :
    P.toExtension.ker →+ T ⊗[S] P.toExtension.Cotangent :=
  ((TensorProduct.mk S T P.toExtension.Cotangent)
      (algebraMap (Q.comp P).Ring T q)).toAddMonoidHom.comp
    (Extension.Cotangent.mk (P := P.toExtension)).toAddMonoidHom

lemma thetaAux_apply (q : (Q.comp P).Ring) (a : P.toExtension.ker) :
    thetaAux Q P q a = algebraMap (Q.comp P).Ring T q ⊗ₜ[S] Extension.Cotangent.mk a := rfl

noncomputable def theta : (Q.comp P).Ring ⊗[P.Ring] P.ker →+ T ⊗[S] P.toExtension.Cotangent :=
  TensorProduct.liftAddHom
    { toFun := thetaAux Q P
      map_zero' := by
        ext a
        change algebraMap (Q.comp P).Ring T 0 ⊗ₜ[S] Extension.Cotangent.mk a = 0
        rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun q q' => by
        ext a
        change algebraMap (Q.comp P).Ring T (q + q') ⊗ₜ[S] Extension.Cotangent.mk a =
          algebraMap (Q.comp P).Ring T q ⊗ₜ[S] Extension.Cotangent.mk a +
            algebraMap (Q.comp P).Ring T q' ⊗ₜ[S] Extension.Cotangent.mk a
        rw [map_add, TensorProduct.add_tmul] }
    (fun p q a => by
      let p' : P.toExtension.Ring := p
      let a' : P.toExtension.ker := a
      have hmk : Extension.Cotangent.mk (p' • a') =
          algebraMap P.Ring S p • Extension.Cotangent.mk a' :=
        (Extension.Cotangent.mk (P := P.toExtension)).map_smul p' a'
      change algebraMap (Q.comp P).Ring T (p • q) ⊗ₜ[S] Extension.Cotangent.mk a' =
        algebraMap (Q.comp P).Ring T q ⊗ₜ[S] Extension.Cotangent.mk (p' • a')
      rw [hmk, compAlgebra_smul_def, map_mul, algebraMap_rename_inr,
        ← TensorProduct.smul_tmul, Algebra.smul_def])
lemma theta_tmul (q : (Q.comp P).Ring) (a : P.ker) :
    theta Q P (q ⊗ₜ a) = algebraMap (Q.comp P).Ring T q ⊗ₜ[S] Extension.Cotangent.mk a := rfl

lemma theta_surjective : Function.Surjective (theta Q P) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul t m =>
    obtain ⟨q, rfl⟩ := (Q.comp P).algebraMap_surjective t
    obtain ⟨a, rfl⟩ := Extension.Cotangent.mk_surjective m
    exact ⟨q ⊗ₜ a, theta_tmul Q P q a⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

noncomputable abbrev alpha :
    T ⊗[S] P.toExtension.Cotangent →ₗ[T] (Q.comp P).toExtension.Cotangent :=
  (Extension.Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T

lemma alpha_theta (y : (Q.comp P).Ring ⊗[P.Ring] P.ker) :
    alpha Q P (theta Q P y) = Extension.Cotangent.mk ⟨nu Q P y, nu_mem_ker Q P y⟩ := by
  induction y using TensorProduct.inductionOn with
  | tmul q a =>
    rw [theta_tmul, LinearMap.liftBaseChange_tmul]
    let a' : P.toExtension.ker := a
    change algebraMap (Q.comp P).Ring T q •
      Extension.Cotangent.map (Q.toComp P).toExtensionHom (Extension.Cotangent.mk a') =
        Extension.Cotangent.mk ⟨nu Q P (q ⊗ₜ a), nu_mem_ker Q P (q ⊗ₜ a)⟩
    rw [Extension.Cotangent.map_mk, algebraMap_smul]
    let q' : (Q.comp P).toExtension.Ring := q
    let v : (Q.comp P).toExtension.ker :=
      ⟨nu Q P (q ⊗ₜ a), nu_mem_ker Q P (q ⊗ₜ a)⟩
    change q' • Extension.Cotangent.mk _ = Extension.Cotangent.mk v
    refine ((Extension.Cotangent.mk (P := (Q.comp P).toExtension)).map_smul q' _).symm.trans ?_
    apply congrArg (Extension.Cotangent.mk (P := (Q.comp P).toExtension))
    apply Subtype.ext
    change q * (Q.toComp P).toAlgHom (a : P.Ring) = nu Q P (q ⊗ₜ a)
    rw [Generators.toComp_toAlgHom, nu_tmul, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add]
    congr 1
    ext
    change nu Q P x + nu Q P y = nu Q P (x + y)
    exact (map_add (nu Q P) x y).symm

lemma exists_nu_eq_and_theta_eq_zero {w : (Q.comp P).Ring}
    (hw : w ∈ P.ker.map (Q.toComp P).toAlgHom * (Q.comp P).ker) :
    ∃ z, nu Q P z = w ∧ theta Q P z = 0 := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro i hi j hj
    have key : ∀ j ∈ (Q.comp P).ker, ∃ z, nu Q P z = i * j ∧ theta Q P z = 0 := by
      rw [Ideal.map] at hi
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hi
      · rintro _ ⟨a, ha, rfl⟩ j hj
        refine ⟨j ⊗ₜ ⟨a, ha⟩, ?_, ?_⟩
        · rw [nu_tmul, ← Generators.toComp_toAlgHom Q P]
        · rw [theta_tmul]
          have : algebraMap (Q.comp P).Ring T j = 0 := by
            rwa [Generators.algebraMap_apply, ← RingHom.mem_ker, ← Generators.ker_eq_ker_aeval_val]
          rw [this, TensorProduct.zero_tmul]
      · intro j _
        exact ⟨0, by rw [map_zero, zero_mul], by rw [map_zero]⟩
      · intro x y _ _ hx hy j hj
        obtain ⟨z₁, h₁, h₁'⟩ := hx j hj
        obtain ⟨z₂, h₂, h₂'⟩ := hy j hj
        exact ⟨z₁ + z₂, by rw [map_add, h₁, h₂, add_mul], by rw [map_add, h₁', h₂', add_zero]⟩
      · intro c x _ hx j hj
        obtain ⟨z, h, h'⟩ := hx (c * j) (Ideal.mul_mem_left _ c hj)
        exact ⟨z, by rw [h, smul_eq_mul]; ring, h'⟩
    exact key j hj
  · rintro x y ⟨z₁, h₁, h₁'⟩ ⟨z₂, h₂, h₂'⟩
    exact ⟨z₁ + z₂, by rw [map_add, h₁, h₂], by rw [map_add, h₁', h₂', add_zero]⟩
lemma map_ker_inf_sq_le {n : ℕ} (rs : Fin n → Q.Ring) (hrs : Q.ker = Ideal.span (Set.range rs))
    (hreg : HasKoszulSyzygies rs) :
    P.ker.map (Q.toComp P).toAlgHom ⊓ (Q.comp P).ker ^ 2 ≤
      P.ker.map (Q.toComp P).toAlgHom * (Q.comp P).ker := by
  have hker : P.ker.map (Q.toComp P).toAlgHom = RingHom.ker (Q.ofComp P).toAlgHom :=
    map_toComp_ker Q P
  have hJ : (Q.comp P).ker = Ideal.comap (Q.ofComp P).toAlgHom (Ideal.span (Set.range rs)) := by
    ext x
    rw [Ideal.mem_comap, ← hrs, Generators.ker_eq_ker_aeval_val, Generators.ker_eq_ker_aeval_val,
      RingHom.mem_ker, RingHom.mem_ker, Hom.algebraMap_toAlgHom, algebraMap_self_apply]
  rw [hker, hJ]
  exact ker_inf_sq_le_ker_mul ((Q.ofComp P).toAlgHom : (Q.comp P).Ring →+* Q.Ring)
    (toAlgHom_ofComp_surjective Q P) rs hreg
theorem alpha_injective {n : ℕ} (rs : Fin n → Q.Ring)
    (hrs : Q.ker = Ideal.span (Set.range rs)) (hreg : HasKoszulSyzygies rs) :
    Function.Injective (alpha Q P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := theta_surjective Q P x
  rw [alpha_theta, Extension.Cotangent.mk_eq_zero_iff] at hx
  have hmem : nu Q P y ∈ P.ker.map (Q.toComp P).toAlgHom ⊓ (Q.comp P).ker ^ 2 :=
    ⟨nu_mem_map Q P y, hx⟩
  obtain ⟨z, hz, hz'⟩ :=
    exists_nu_eq_and_theta_eq_zero Q P (map_ker_inf_sq_le Q P rs hrs hreg hmem)
  have hyz : y = z := nu_injective Q P (by rw [hz])
  rw [hyz, hz']
theorem h1_liftBaseChange_injective [Module.Flat S T] {n : ℕ} (rs : Fin n → Q.Ring)
    (hrs : Q.ker = Ideal.span (Set.range rs)) (hreg : HasKoszulSyzygies rs) :
    Function.Injective
      ((Extension.H1Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T) := by
  set L := (Extension.H1Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T with hL
  have hcomm : ∀ x, (Q.comp P).toExtension.h1Cotangentι (L x) =
      alpha Q P ((P.toExtension.h1Cotangentι).lTensor T x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t x =>
      rw [hL, LinearMap.liftBaseChange_tmul, map_smul, LinearMap.lTensor_tmul,
        LinearMap.liftBaseChange_tmul]
      congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  have hflat : Function.Injective ((P.toExtension.h1Cotangentι).lTensor T) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Extension.h1Cotangentι_injective
  intro x y hxy
  have h1 : alpha Q P ((P.toExtension.h1Cotangentι).lTensor T x) =
      alpha Q P ((P.toExtension.h1Cotangentι).lTensor T y) := by
    rw [← hcomm, ← hcomm, hxy]
  exact hflat (alpha_injective Q P rs hrs hreg h1)
end Comp

section Main

open Algebra
open Algebra.Generators
open MvPolynomial
open TensorProduct
open Algebra.TensorProduct

universe w₁ u₁ u₂ u₃

theorem main {R : Type u₁} {S : Type u₂} {T : Type u₃} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Module.Flat S T]
    {ι : Type w₁} (val : ι → T)
    (hval : Function.Surjective (MvPolynomial.aeval val : MvPolynomial ι S →ₐ[S] T))
    {n : ℕ} (rs : Fin n → MvPolynomial ι S)
    (hker : RingHom.ker (MvPolynomial.aeval val : MvPolynomial ι S →ₐ[S] T) =
      Ideal.span (Set.range rs))
    (hreg : HasKoszulSyzygies rs) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  let Q : Generators S T ι := Generators.ofSurjective val hval
  let P : Generators R S S := Generators.self R S
  have hrs : Q.ker = Ideal.span (Set.range rs) := by
    rw [Generators.ker_eq_ker_aeval_val]
    exact hker
  have hinj := h1_liftBaseChange_injective Q P rs hrs hreg
  let d : ((Q.comp P).toExtension).Hom (Generators.self R T).toExtension :=
    (Generators.defaultHom (Q.comp P) (Generators.self R T)).toExtensionHom
  let d' : (Generators.self R T).toExtension.Hom (Q.comp P).toExtension :=
    (Generators.defaultHom (Generators.self R T) (Q.comp P)).toExtensionHom
  have hfac : Algebra.H1Cotangent.map R R S T =
      (Extension.H1Cotangent.map d).restrictScalars S ∘ₗ
        Extension.H1Cotangent.map (Q.toComp P).toExtensionHom := by
    rw [Algebra.H1Cotangent.map, ← Extension.H1Cotangent.map_comp]
    exact Extension.H1Cotangent.map_eq _ _
  have hfac' : ∀ x, (Algebra.H1Cotangent.map R R S T).liftBaseChange T x =
      Extension.H1Cotangent.map d
        (((Extension.H1Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T) x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t x =>
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, map_smul, hfac]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hd : Function.Injective (Extension.H1Cotangent.map d) :=
    (Extension.H1Cotangent.equiv d d').injective
  intro x y hxy
  rw [hfac', hfac'] at hxy
  exact hinj (hd hxy)
end Main

end KoszulSyzygies

end AbelianVarieties.NOSProofs.CotangentSyzygies

namespace Algebra

universe u v w w'

theorem injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    {ι : Type w'} (x : ι → T)
    (hx : Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T))
    {n : ℕ} (f : Fin n → MvPolynomial ι S)
    (hf : RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T) =
      Ideal.span (Set.range f))
    (hsyz : ∀ c : Fin n → MvPolynomial ι S, ∑ j, c j * f j = 0 →
      ∃ d : Fin n → Fin n → MvPolynomial ι S,
        (∀ j, d j j = 0) ∧ (∀ j l, d j l = -d l j) ∧ ∀ j, c j = ∑ l, f l * d j l) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) :=
  AbelianVarieties.NOSProofs.CotangentSyzygies.KoszulSyzygies.main x hx f hf fun m hm => by
    obtain ⟨d, h1, h2, h3⟩ := hsyz m (by simpa only [mul_comm] using hm)
    exact ⟨d, ⟨h1, h2⟩, h3⟩

end Algebra
end

section

namespace AbelianVarieties.NOSProofs.CotangentLocalization

universe u v w w'

open scoped TensorProduct Pointwise
open RingTheory.Sequence

namespace LocalSyzygies

open AbelianVarieties.NOSProofs.CotangentSyzygies.KoszulSyzygies
  (IsAlt sum_sum_smul_eq_zero_of_isAlt exists_isAlt_lift HasKoszulSyzygies)

section Alt

variable {A : Type*} [CommRing A]

theorem exists_eq_smul_of_mem_smul_top {M : Type*} [AddCommGroup M] [Module A M]
    (r : A) {x : M} (hx : x ∈ r • (⊤ : Submodule A M)) : ∃ u : M, x = r • u := by
  obtain ⟨u, -, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists x r ⊤).mp hx
  exact ⟨u, hu.symm⟩
theorem exists_isAlt_of_sum_smul_eq_zero (n : ℕ) :
    ∀ {M : Type*} [AddCommGroup M] [Module A M] (r : Fin n → A)
      (_ : IsWeaklyRegular M (List.ofFn r)) (m : Fin n → M)
      (_ : ∑ j, r j • m j = 0),
      ∃ d : Fin n → Fin n → M, IsAlt d ∧ ∀ j, m j = ∑ l, r l • d j l := by
  induction n with
  | zero =>
    intro M _ _ r _ m _
    exact ⟨fun _ _ => 0, ⟨fun j => rfl, fun j l => by rw [neg_zero]⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro M _ _ r hr m hm
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff] at hr
    obtain ⟨hreg, hrest⟩ := hr
    let π : M →ₗ[A] QuotSMulTop (r 0) M := Submodule.mkQ _
    have hπ0 : ∀ x : M, π (r 0 • x) = 0 := fun x => by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul x (r 0) ⊤ Submodule.mem_top
    have hm' : ∑ j : Fin n, r j.succ • π (m j.succ) = 0 := by
      have h1 : π (∑ j : Fin (n + 1), r j • m j) = 0 := by rw [hm, map_zero]
      rw [Fin.sum_univ_succ, map_add, hπ0, zero_add, map_sum] at h1
      simpa only [map_smul] using h1
    obtain ⟨d', hd', hmd'⟩ := ih (fun j => r j.succ) hrest (fun j => π (m j.succ)) hm'
    obtain ⟨d, hd, hdd⟩ := exists_isAlt_lift π.toAddMonoidHom (Submodule.mkQ_surjective _) d' hd'
    have hdef : ∀ j : Fin n, ∃ u : M, m j.succ - ∑ l, r l.succ • d j l = r 0 • u := by
      intro j
      apply exists_eq_smul_of_mem_smul_top
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      change π (m j.succ) - ∑ l, π (r l.succ • d j l) = 0
      simp only [map_smul]
      change π (m j.succ) - ∑ l, r l.succ • π.toAddMonoidHom (d j l) = 0
      simp only [hdd, ← hmd' j, sub_self]
    choose u hu using hdef
    have hm0 : m 0 = - ∑ j, r j.succ • u j := by
      have h1 : r 0 • (m 0 + ∑ j, r j.succ • u j) = 0 := by
        rw [Fin.sum_univ_succ] at hm
        have h2 : ∀ j : Fin n, m j.succ = ∑ l, r l.succ • d j l + r 0 • u j := fun j => by
          rw [← hu j, add_sub_cancel]
        simp only [h2, smul_add, Finset.sum_add_distrib, Finset.smul_sum, ← mul_smul] at hm
        rw [sum_sum_smul_eq_zero_of_isAlt (fun j => r j.succ) d hd, zero_add] at hm
        rw [smul_add, Finset.smul_sum]
        simpa only [← mul_smul, mul_comm (r 0)] using hm
      have h2 : r 0 • (m 0 + ∑ j, r j.succ • u j) = r 0 • 0 := by rw [h1, smul_zero]
      have h3 := hreg h2
      exact eq_neg_of_add_eq_zero_left h3
    refine ⟨fun j l => Fin.cases (Fin.cases 0 (fun l' => - u l') l)
      (fun j' => Fin.cases (u j') (fun l' => d j' l') l) j, ⟨?_, ?_⟩, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.cases_zero]
      · simp only [Fin.cases_succ, hd.1]
    · intro j l
      refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun l' => ?_) l
      · simp only [Fin.cases_zero, neg_zero]
      · simp only [Fin.cases_zero, Fin.cases_succ]
      · simp only [Fin.cases_zero, Fin.cases_succ, neg_neg]
      · simp only [Fin.cases_succ]
        exact hd.2 _ _
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add, smul_neg,
          Finset.sum_neg_distrib, hm0]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_succ, Fin.cases_zero]
        rw [← hu j']
        abel
end Alt

section SyzLoc

variable {B : Type*} [CommRing B]

def goodIdeal {n : ℕ} (r c : Fin n → B) : Ideal B where
  carrier := {u | ∃ d : Fin n → Fin n → B, IsAlt d ∧ ∀ j, u * c j = ∑ l, r l * d j l}
  zero_mem' := ⟨fun _ _ => 0, ⟨fun _ => rfl, fun _ _ => by rw [neg_zero]⟩, fun j => by
    rw [zero_mul]; exact (Finset.sum_eq_zero fun _ _ => mul_zero _).symm⟩; add_mem' := by
    rintro u u' ⟨d, hd, hu⟩ ⟨d', hd', hu'⟩
    refine ⟨fun j l => d j l + d' j l,
      ⟨fun j => by simp only [hd.1, hd'.1, add_zero], fun j l => ?_⟩, fun j => ?_⟩
    · dsimp only; rw [hd.2 j l, hd'.2 j l]; abel
    · simp only [add_mul, hu, hu', mul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro a u ⟨d, hd, hu⟩
    refine ⟨fun j l => a * d j l,
      ⟨fun j => by simp only [hd.1, mul_zero], fun j l => ?_⟩, fun j => ?_⟩
    · dsimp only; rw [hd.2 j l]; ring
    · simp only [smul_eq_mul, mul_assoc, hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
lemma mem_goodIdeal_iff {n : ℕ} (r c : Fin n → B) (u : B) :
    u ∈ goodIdeal r c ↔ ∃ d : Fin n → Fin n → B, IsAlt d ∧ ∀ j, u * c j = ∑ l, r l * d j l :=
  Iff.rfl

lemma self_mem_goodIdeal {n : ℕ} (r c : Fin n → B) (hc : ∑ j, r j * c j = 0) (l : Fin n) :
    r l ∈ goodIdeal r c := by
  classical
  refine ⟨fun j i => (if i = l then c j else 0) - (if j = l then c i else 0), ⟨fun j => ?_,
    fun j i => ?_⟩, fun j => ?_⟩
  · exact sub_self _
  · ring
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    split_ifs with h
    · rw [hc, sub_zero, mul_comm]
    · rw [Finset.sum_const_zero, sub_zero, mul_comm]
lemma exists_isAlt_integer {n : ℕ} (M : Submonoid B) (L : Type*) [CommRing L] [Algebra B L]
    [IsLocalization M L] (D : Fin n → Fin n → L) (hD : IsAlt D) :
    ∃ (b : M) (d : Fin n → Fin n → B), IsAlt d ∧
      ∀ j l, algebraMap B L (d j l) = (b : B) • D j l := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M (fun p : Fin n × Fin n => D
      p.1 p.2)
  choose e he using hb
  refine ⟨b, fun j l => if j < l then e (j, l) else if l < j then - e (l, j) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j
    simp only [lt_self_iff_false, ite_false]
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp only [h, not_lt.mpr h.le, ite_true, ite_false, neg_neg]
    · simp only [lt_self_iff_false, ite_false, neg_zero]
    · simp only [h, not_lt.mpr h.le, ite_true, ite_false]
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp only [h, ite_true, he]
    · simp only [lt_self_iff_false, ite_false, map_zero, hD.1, smul_zero]
    · simp only [h, not_lt.mpr h.le, ite_false, ite_true, map_neg, he]
      rw [hD.2 j l, smul_neg]
theorem hasKoszulSyzygies_of_forall_isWeaklyRegular {n : ℕ} (r : Fin n → B)
    (H : ∀ (m : Ideal B) [m.IsMaximal], Ideal.span (Set.range r) ≤ m →
      IsWeaklyRegular (Localization.AtPrime m)
        (List.ofFn fun j => algebraMap B (Localization.AtPrime m) (r j))) :
    HasKoszulSyzygies r := by
  classical
  intro c hc
  suffices htop : goodIdeal r c = ⊤ by
    have h1 : (1 : B) ∈ goodIdeal r c := by rw [htop]; exact Submodule.mem_top
    obtain ⟨d, hd, hd'⟩ := h1
    exact ⟨d, hd, fun j => by simpa only [one_mul] using hd' j⟩
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  by_cases hrm : Ideal.span (Set.range r) ≤ m
  · set L := Localization.AtPrime m
    have hreg := H m hrm
    have hrel : ∑ j, algebraMap B L (r j) • algebraMap B L (c j) = 0 := by
      simp only [smul_eq_mul, ← map_mul, ← map_sum, hc, map_zero]
    obtain ⟨D, hD, hcD⟩ := exists_isAlt_of_sum_smul_eq_zero n (fun j => algebraMap B L (r j)) hreg
      (fun j => algebraMap B L (c j)) hrel
    obtain ⟨b, d, hd, hdD⟩ := exists_isAlt_integer m.primeCompl L D hD
    have heq : ∀ j, ∃ t : m.primeCompl, (t : B) * ((b : B) * c j) = (t : B) * ∑ l, r l * d j l := by
      intro j
      apply (IsLocalization.eq_iff_exists m.primeCompl L).mp
      rw [map_mul, map_sum, ← Algebra.smul_def, hcD j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hdD]
      simp only [smul_eq_mul, Algebra.smul_def]
      ring
    choose t ht using heq
    set τ : B := ∏ j, (t j : B) with hτ
    have hτm : τ ∈ m.primeCompl := by
      rw [hτ]
      exact prod_mem fun j _ => (t j).2
    have hgood : τ * (b : B) ∈ goodIdeal r c := by
      refine ⟨fun j l => τ * d j l,
        ⟨fun j => by simp only [hd.1, mul_zero], fun j l => ?_⟩, fun j => ?_⟩
      · dsimp only
        rw [hd.2 j l]
        ring
      · have hsplit : τ = (∏ i ∈ Finset.univ.erase j, (t i : B)) * (t j : B) :=
          (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
        calc τ * (b : B) * c j = (∏ i ∈ Finset.univ.erase j, (t i : B)) * ((t j : B) * ((b : B) * c
            j)) := by
                rw [hsplit]; ring
          _ = (∏ i ∈ Finset.univ.erase j, (t i : B)) *
              ((t j : B) * ∑ l, r l * d j l) := by rw [ht j]
          _ = ∑ l, r l * (τ * d j l) := by
                rw [hsplit, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ => by ring
    have : τ * (b : B) ∈ m := hle hgood
    rcases hm.isPrime.mem_or_mem this with h | h
    · exact hτm h
    · exact b.2 h
  · apply hrm
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hle (self_mem_goodIdeal r c hc l)
theorem hasKoszulSyzygies_get_of_forall_isWeaklyRegular (f : List B)
    (H : ∀ (m : Ideal B) [m.IsMaximal], Ideal.ofList f ≤ m →
      IsWeaklyRegular (Localization.AtPrime m)
        (f.map (algebraMap B (Localization.AtPrime m)))) :
    HasKoszulSyzygies f.get := by
  have hspan : Ideal.span (Set.range f.get) = Ideal.ofList f := by
    rw [Ideal.ofList]
    congr 1
    ext b
    simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_get]
  have hmap : ∀ (L : Type _) [CommRing L] [Algebra B L],
      f.map (algebraMap B L) = List.ofFn fun j => algebraMap B L (f.get j) := by
    intro L _ _
    rw [List.ofFn_comp', List.ofFn_get]
  refine hasKoszulSyzygies_of_forall_isWeaklyRegular f.get fun m _ hm => ?_
  have := H m (hspan ▸ hm)
  rwa [hmap] at this
end SyzLoc

section Functorial

open Algebra
open TensorProduct.Algebra
open TensorProduct
open Algebra.TensorProduct

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {T' : Type*} [CommRing T'] [Algebra R T'] [Algebra S T'] [Algebra T T']
    [IsScalarTower R S T'] [IsScalarTower R T T'] [IsScalarTower S T T']

lemma map_map (h : Algebra.H1Cotangent R S) :
    Algebra.H1Cotangent.map R R T T' (Algebra.H1Cotangent.map R R S T h) =
      Algebra.H1Cotangent.map R R S T' h := by
  rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
    ← (Extension.H1Cotangent.map
      (Generators.defaultHom (Generators.self R T) (Generators.self R T')).toExtensionHom
        ).coe_restrictScalars S,
    ← LinearMap.comp_apply, ← Extension.H1Cotangent.map_comp, Extension.H1Cotangent.map_eq]
variable (R S T T') in

noncomputable def phi (M : Type*) [AddCommGroup M] [Module S M] :
    T ⊗[S] M →ₗ[T] T' ⊗[S] M :=
  AlgebraTensorModule.map (Algebra.linearMap T T') LinearMap.id

lemma phi_tmul {M : Type*} [AddCommGroup M] [Module S M] (t : T) (m : M) :
    phi S T T' M (t ⊗ₜ m) = algebraMap T T' t ⊗ₜ m := rfl

lemma square (x : T ⊗[S] Algebra.H1Cotangent R S) :
    Algebra.H1Cotangent.map R R T T' ((Algebra.H1Cotangent.map R R S T).liftBaseChange T x) =
      (Algebra.H1Cotangent.map R R S T').liftBaseChange T'
        (phi S T T' (Algebra.H1Cotangent R S) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t h =>
    rw [LinearMap.liftBaseChange_tmul, map_smul, map_map, phi_tmul,
      LinearMap.liftBaseChange_tmul, algebraMap_smul]
  | add x y hx hy => simp only [map_add, hx, hy]
lemma isBaseChange_phi (M : Type*) [AddCommGroup M] [Module S M] :
    IsBaseChange T' (phi S T T' M) := by
  refine IsBaseChange.of_comp (S := T) (f := (TensorProduct.mk S T M 1))
    (TensorProduct.isBaseChange S M T) ?_
  have : ((phi S T T' M : T ⊗[S] M →ₗ[S] T' ⊗[S] M) ∘ₗ TensorProduct.mk S T M 1) =
      TensorProduct.mk S T' M 1 := by
    ext m
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      LinearMap.coe_restrictScalars, phi_tmul, map_one]
  rw [this]
  exact TensorProduct.isBaseChange S M T'
end Functorial

section Main

open Algebra
open TensorProduct.Algebra
open TensorProduct
open Algebra.TensorProduct

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

local instance isLocalizedModule_phi (g : T) (M : Type*) [AddCommGroup M] [Module S M] :
    IsLocalizedModule (Submonoid.powers g) (phi S T (Localization.Away g) M) :=
  (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) (Localization.Away g) _).mpr
    (isBaseChange_phi M)

theorem chart {T' : Type w} [CommRing T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T']
    [Module.Flat S T'] {ι : Type w'} (x : ι → T') (f : List (MvPolynomial ι S))
    (hx : Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T'))
    (hf : RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T') = Ideal.ofList f)
    (hreg : ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T').liftBaseChange T') := by
  have hsyz := hasKoszulSyzygies_get_of_forall_isWeaklyRegular f hreg
  have hspan : Ideal.ofList f = Ideal.span (Set.range f.get) := by
    rw [Ideal.ofList]
    congr 1
    ext b
    simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_get]
  refine
    injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating
    x hx f.get (hf.trans hspan) fun c hc => ?_
  obtain ⟨d, hd, hcd⟩ := hsyz c (by simpa only [mul_comm] using hc)
  exact ⟨d, hd.1, hd.2, hcd⟩
theorem main [Module.Flat S T]
    (s : Set T) (hs : Ideal.span s = ⊤)
    (H : ∀ g ∈ s, ∃ (ι : Type w') (x : ι → Localization.Away g) (f : List (MvPolynomial ι S)),
      Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) ∧
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) =
        Ideal.ofList f ∧
      ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Module.eq_zero_of_isLocalized_span s hs
    (fun g : s => Localization.Away (g : T) ⊗[S] Algebra.H1Cotangent R S)
    (fun g : s => phi S T (Localization.Away (g : T)) (Algebra.H1Cotangent R S)) x ?_
  rintro ⟨g, hg⟩
  obtain ⟨ι, y, f, hy, hf, hreg⟩ := H g hg
  have : Module.Flat S (Localization.Away g) := Module.Flat.trans S T (Localization.Away g)
  have hinj := chart (R := R) (S := S) (T' := Localization.Away g) y f hy hf hreg
  rw [injective_iff_map_eq_zero] at hinj
  refine hinj _ ?_
  rw [← square, hx, map_zero]
end Main

end LocalSyzygies

end AbelianVarieties.NOSProofs.CotangentLocalization

namespace Algebra

universe u v w w'

theorem injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    (s : Set T) (hs : Ideal.span s = ⊤)
    (H : ∀ g ∈ s, ∃ (ι : Type w') (x : ι → Localization.Away g) (f : List (MvPolynomial ι S)),
      Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) ∧
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) =
        Ideal.ofList f ∧
      ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) :=
  AbelianVarieties.NOSProofs.CotangentLocalization.LocalSyzygies.main s hs H

end Algebra
end

section

namespace AbelianVarieties.NOSProofs.CotangentEtale

universe u

open TensorProduct

namespace EtaleCharts

open Polynomial RingTheory.Sequence

theorem isWeaklyRegular_pair {B : Type*} [CommRing B] (f g : B) (hf : f ∈ nonZeroDivisors B) :
    IsWeaklyRegular B[X] [C g * X - 1, C f] := by
  classical
  refine IsWeaklyRegular.cons ?_ ((isWeaklyRegular_singleton_iff _ _).mpr ?_)
  · rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro h hh
    rw [smul_eq_mul, sub_mul, one_mul, sub_eq_zero] at hh
    have key : ∀ n, h.coeff n = 0 := by
      intro n
      induction n with
      | zero => rw [← hh, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
      | succ n ih => rw [← hh, mul_assoc, coeff_C_mul, coeff_X_mul, ih, mul_zero]
    ext n
    rw [key, coeff_zero]
  · rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro x hx
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [smul_eq_mul, smul_eq_mul] at hy
    have : IsLocalization.Away g (AdjoinRoot (C g * X - 1)) :=
      IsLocalization.adjoin_inv g
    have hfA : algebraMap B (AdjoinRoot (C g * X - 1)) f ∈ nonZeroDivisors (AdjoinRoot (C g * X -
        1)) :=
      IsLocalization.map_nonZeroDivisors_le (Submonoid.powers g) (AdjoinRoot (C g * X - 1)) ⟨f,
          hf, rfl⟩
    have h0 : AdjoinRoot.mk (C g * X - 1) (C f * x) = 0 := by
      rw [← hy, AdjoinRoot.mk_eq_zero]
      exact dvd_mul_right _ y
    rw [map_mul, AdjoinRoot.mk_C] at h0
    rw [AdjoinRoot.algebraMap_eq] at hfA
    have hx0 : AdjoinRoot.mk (C g * X - 1) x = 0 := (mem_nonZeroDivisors_iff_left.mp hfA) _ h0
    obtain ⟨z, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hx0
    exact Submodule.smul_mem_pointwise_smul z (C g * X - 1) ⊤ trivial
theorem isWeaklyRegular_pair_mv {D : Type*} [CommRing D] (f g : D[X]) (hf : f.Monic) :
    IsWeaklyRegular (MvPolynomial (Fin 2) D)
      [Bivariate.equivMvPolynomial D (C g * X - 1), Bivariate.equivMvPolynomial D (C f)] := by
  have h := isWeaklyRegular_pair f g hf.mem_nonZeroDivisors
  refine ((Bivariate.equivMvPolynomial D).toRingEquiv.toAddEquiv.isWeaklyRegular_congr ?_).mp h
  refine List.Forall₂.cons (fun x => ?_) (List.Forall₂.cons (fun x => ?_) List.Forall₂.nil)
  · change Bivariate.equivMvPolynomial D ((C g * X - 1) * x) = _ * Bivariate.equivMvPolynomial D x
    rw [map_mul]
  · change Bivariate.equivMvPolynomial D (C f * x) = _ * Bivariate.equivMvPolynomial D x
    rw [map_mul]
end EtaleCharts

open Algebra

end AbelianVarieties.NOSProofs.CotangentEtale
end

noncomputable section
namespace AbelianVarieties.NOSProofs.CotangentEtale
universe u
open TensorProduct
open Algebra
open EtaleCharts in
set_option maxHeartbeats 2000000 in
theorem s4root_Algebra_H1Cotangent_liftBaseChange_map_injective_of_etale (R D T : Type u)
    [CommRing R] [CommRing D] [CommRing T] [Algebra R D] [Algebra D T] [Algebra R T]
        [IsScalarTower R D T]
    [Algebra.Etale D T] :
    Function.Injective ((Algebra.H1Cotangent.map R R D T).liftBaseChange T) := by
  classical
  let s : Set T := {t | Algebra.IsStandardEtale D (Localization.Away t)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : m.IsPrime := hm.isPrime
    obtain ⟨t, htm, ht⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := D) m
    exact htm (hle (Ideal.subset_span ht))
  refine
    injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular
    s hs ?_
  intro t ht
  have : Algebra.IsStandardEtale D (Localization.Away t) := ht
  obtain ⟨Pr⟩ := (Algebra.IsStandardEtale.nonempty_standardEtalePresentation :
    Nonempty (StandardEtalePresentation D (Localization.Away t)))
  let Q := Pr.toPresentation
  let F : List (MvPolynomial (Fin 2) D) :=
    [Polynomial.Bivariate.equivMvPolynomial D (Polynomial.C Pr.g * Polynomial.X - 1),
      Polynomial.Bivariate.equivMvPolynomial D (Polynomial.C Pr.f)]
  have hF : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) D) F :=
      isWeaklyRegular_pair_mv Pr.f Pr.g Pr.monic_f
  refine ⟨Fin 2, Q.val, F, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := Q.algebraMap_surjective y
    exact ⟨x, by rw [← Q.algebraMap_apply]; exact hx⟩
  · rw [← Q.ker_eq_ker_aeval_val, ← Q.span_range_relation_eq_ker]
    have hrel : Q.relation = ![Polynomial.Bivariate.equivMvPolynomial D (Polynomial.C Pr.f),
        Polynomial.Bivariate.equivMvPolynomial D (Polynomial.X * Polynomial.C Pr.g - 1)] := rfl
    rw [hrel, Ideal.ofList, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, mul_comm (Polynomial.X) (Polynomial.C Pr.g)]
    congr 1
    ext p
    simp only [F, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto
  · intro m _ hm
    have : Module.Flat (MvPolynomial (Fin 2) D) (Localization.AtPrime m) :=
      IsLocalization.flat (Localization.AtPrime m) m.primeCompl
    have h2 := hF.isWeaklyRegular_lTensor (M₂ := Localization.AtPrime m)
    have h3 := ((TensorProduct.rid (MvPolynomial (Fin 2) D) (Localization.AtPrime
        m)).isWeaklyRegular_congr
      F).mp h2
    exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (Localization.AtPrime m)
      (Localization.AtPrime m) F).mpr h3

end AbelianVarieties.NOSProofs.CotangentEtale

alias Algebra.H1Cotangent.liftBaseChange_map_injective_of_etale := AbelianVarieties.NOSProofs.CotangentEtale.s4root_Algebra_H1Cotangent_liftBaseChange_map_injective_of_etale

end

section

namespace AbelianVarieties.NOSProofs.CotangentSmooth

universe u

open TensorProduct

namespace SmoothCharts

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

noncomputable local instance s4n024MvAlg {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] :
    Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial

noncomputable local instance s4n024RA {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [CommSemiring B] [Algebra R B] :
    Algebra B (A ⊗[R] B) := Algebra.TensorProduct.rightAlgebra

noncomputable def polyEquiv :
    MvPolynomial (Fin n) R ⊗[R] S ≃ₐ[MvPolynomial (Fin n) R] MvPolynomial (Fin n) S :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R (MvPolynomial (Fin n) R)
      S).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R S).toRingEquiv) (by
    intro p
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl)

theorem polyEquiv_tmul (p : MvPolynomial (Fin n) R) (s : S) :
    polyEquiv R S n (p ⊗ₜ s) = s • MvPolynomial.map (algebraMap R S) p := by
  simp only [polyEquiv, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv, Algebra.TensorProduct.comm_tmul,
        MvPolynomial.algebraTensorAlgEquiv_tmul]
theorem poly_step :
    Function.Injective ((Algebra.H1Cotangent.map R R S (MvPolynomial (Fin n) S)).liftBaseChange
      (MvPolynomial (Fin n) S)) := by
  let R' := MvPolynomial (Fin n) R
  let D := MvPolynomial (Fin n) S
  let H := Algebra.H1Cotangent R S
  let e₀ : R' ⊗[R] S ≃ₐ[R'] D := polyEquiv R S n
  let algD : Algebra (R' ⊗[R] S) D := e₀.toRingHom.toAlgebra
  have he₀ : ∀ y : R' ⊗[R] S, algebraMap (R' ⊗[R] S) D y = e₀ y := fun _ => rfl
  have he₁ : ∀ s : S, e₀ (algebraMap S (R' ⊗[R] S) s) = algebraMap S D s := by
    intro s
    change e₀ ((1 : R') ⊗ₜ[R] s) = algebraMap S D s
    rw [polyEquiv_tmul, map_one, Algebra.smul_def, mul_one]
  have : IsScalarTower R' (R' ⊗[R] S) D := ⟨fun p y d => by
    change e₀ (p • y) * d = p • (e₀ y * d)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, mul_assoc]⟩
  have : IsScalarTower S (R' ⊗[R] S) D := ⟨fun s y d => by
    change e₀ (s • y) * d = s • (e₀ y * d)
    rw [Algebra.smul_def, map_mul, he₁, Algebra.smul_def, mul_assoc]⟩
  have : IsScalarTower R (R' ⊗[R] S) D := ⟨fun r y d => by
    rw [← algebraMap_smul S r y, ← algebraMap_smul S r, smul_assoc]⟩
  let c₀ : D ⊗[S] H →ₗ[D] Algebra.H1Cotangent R D := (Algebra.H1Cotangent.map R R S
      D).liftBaseChange D
  let g : Algebra.H1Cotangent R D →ₗ[D] Algebra.H1Cotangent R' D := Algebra.H1Cotangent.map R R' D D
  let Φ : R' ⊗[R] H ≃ₗ[R'] Algebra.H1Cotangent R' (R' ⊗[R] S) := Algebra.tensorH1CotangentOfFlat R
      S R'
  let ψ : Algebra.H1Cotangent R' (R' ⊗[R] S) →ₗ[R' ⊗[R] S] Algebra.H1Cotangent R' D :=
    Algebra.H1Cotangent.map R' R' (R' ⊗[R] S) D
  have hψ : Function.Injective ψ := (Algebra.H1Cotangent.mapEquiv R' (R' ⊗[R] S) D e₀).injective
  have key₁ : ∀ x : H, g (Algebra.H1Cotangent.map R R S D x) = Algebra.H1Cotangent.map R R' S D x
      := by
    intro x
    simp only [g]
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  have key₂ : ∀ x : H, ψ (Algebra.H1Cotangent.map R R' S (R' ⊗[R] S) x) = Algebra.H1Cotangent.map
      R R' S D x := by
    intro x
    simp only [ψ]
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  let θ' : R' ⊗[R] H →ₗ[R] D ⊗[S] H :=
    TensorProduct.lift (LinearMap.mk₂ R (fun (p : R') (x : H) => algebraMap R' D p ⊗ₜ[S] x)
      (fun p q x => by simp only [map_add, TensorProduct.add_tmul])
      (fun r p x => by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
          TensorProduct.smul_tmul'])
      (fun p x y => by simp only [TensorProduct.tmul_add])
      (fun r p x => by simp only [TensorProduct.tmul_smul]))
  have hθ' : ∀ (p : R') (x : H), θ' (p ⊗ₜ x) = algebraMap R' D p ⊗ₜ[S] x := fun p x => rfl
  have hsq : ∀ y : R' ⊗[R] H, g (c₀ (θ' y)) = ψ (Φ y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul p x =>
      rw [hθ']
      simp only [c₀, Φ, LinearMap.liftBaseChange_tmul, map_smul, key₁]
      have htm := Algebra.tensorH1CotangentOfFlat_tmul R S R' p x
      have i1 : IsScalarTower (R' ⊗[R] S) D (Algebra.H1Cotangent R' D) := inferInstance
      have i2 : IsScalarTower R' D (Algebra.H1Cotangent R' D) := inferInstance
      rw [htm, ← algebraMap_smul (R' ⊗[R] S) p, map_smul, key₂]
      calc algebraMap R' D p • Algebra.H1Cotangent.map R R' S D x
          = algebraMap (R' ⊗[R] S) D (algebraMap R' (R' ⊗[R] S) p) •
              Algebra.H1Cotangent.map R R' S D x := by
            rw [← IsScalarTower.algebraMap_apply]
        _ = algebraMap R' (R' ⊗[R] S) p • Algebra.H1Cotangent.map R R' S D x :=
            IsScalarTower.algebraMap_smul D _ _
  have hθ's : Function.Surjective θ' := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      obtain ⟨y, rfl⟩ := hz; obtain ⟨y', rfl⟩ := hw
      exact ⟨y + y', map_add _ _ _⟩
    | tmul d x =>
      induction d using MvPolynomial.induction_on with
      | C s =>
        refine ⟨1 ⊗ₜ (s • x), ?_⟩
        rw [hθ', map_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
            mul_one,
          MvPolynomial.algebraMap_eq]
      | add p q hp hq =>
        obtain ⟨y, hy⟩ := hp; obtain ⟨y', hy'⟩ := hq
        exact ⟨y + y', by rw [map_add, hy, hy', TensorProduct.add_tmul]⟩
      | mul_X p i hp =>
        obtain ⟨y, hy⟩ := hp
        refine ⟨(MvPolynomial.X i : R') • y, ?_⟩
        have hsm : ∀ y : R' ⊗[R] H, θ' ((MvPolynomial.X i : R') • y) = algebraMap R' D
            (MvPolynomial.X i) • θ' y := by
          intro y
          induction y using TensorProduct.inductionOn with
          | add y z hy hz => simp only [smul_add, map_add, hy, hz]
          | tmul q x' =>
            rw [TensorProduct.smul_tmul', hθ', hθ', smul_eq_mul, map_mul, TensorProduct.smul_tmul',
              smul_eq_mul]
        rw [hsm, hy, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        congr 1
        change p * MvPolynomial.map (algebraMap R S) (MvPolynomial.X i) = _
        rw [MvPolynomial.map_X]
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := hθ's z₁
  obtain ⟨y₂, rfl⟩ := hθ's z₂
  have : ψ (Φ y₁) = ψ (Φ y₂) := by rw [← hsq, ← hsq]; exact congrArg g hz
  rw [Φ.injective (hψ this)]
theorem chart_step (R S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra
    S T]
    [Algebra R T] [IsScalarTower R S T] (m : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension m S
        T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial m S T
  let D := MvPolynomial (Fin m) S
  let algDT : Algebra D T := g.toRingHom.toAlgebra
  have : IsScalarTower S D T := IsScalarTower.of_algebraMap_eq fun s => (g.commutes s).symm
  have : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R S D, IsScalarTower.algebraMap_apply R S T,
      IsScalarTower.algebraMap_apply S D T]
  have : Algebra.Etale D T := by
    have : (algebraMap D T).Etale := hg
    exact RingHom.etale_algebraMap.mp this
  have : Module.Flat D T := inferInstance
  let H := Algebra.H1Cotangent R S
  let cD : D ⊗[S] H →ₗ[D] Algebra.H1Cotangent R D := (Algebra.H1Cotangent.map R R S
      D).liftBaseChange D
  let E : T ⊗[D] Algebra.H1Cotangent R D →ₗ[T] Algebra.H1Cotangent R T :=
    (Algebra.H1Cotangent.map R R D T).liftBaseChange T
  let PB : T ⊗[S] H →ₗ[T] T ⊗[D] Algebra.H1Cotangent R D :=
    (cD.baseChange T) ∘ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange S D T T
        H).symm.toLinearMap
  have hfun : ∀ x : H, Algebra.H1Cotangent.map R R D T (Algebra.H1Cotangent.map R R S D x) =
      Algebra.H1Cotangent.map R R S T x := by
    intro x
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  have hfac : ∀ y : T ⊗[S] H, (Algebra.H1Cotangent.map R R S T).liftBaseChange T y = E (PB y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t x =>
      simp only [E, PB, cD, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [show (TensorProduct.AlgebraTensorModule.cancelBaseChange S D T T H).symm (t ⊗ₜ x) = t ⊗ₜ
          ((1 : D) ⊗ₜ x)
        from by
          rw [LinearEquiv.symm_apply_eq,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]]
      rw [LinearMap.baseChange_tmul]
      simp only [LinearMap.liftBaseChange_tmul, one_smul, hfun]
  intro y₁ y₂ h
  rw [hfac, hfac] at h
  have hPB : Function.Injective PB :=
    (Module.Flat.lTensor_preserves_injective_linearMap _ (poly_step R S m)).comp
      (TensorProduct.AlgebraTensorModule.cancelBaseChange S D T T H).symm.injective
  exact hPB (Algebra.H1Cotangent.liftBaseChange_map_injective_of_etale R D T h)
theorem main (R S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Algebra.Smooth S T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  classical
  let H := Algebra.H1Cotangent R S
  let c : T ⊗[S] H →ₗ[T] Algebra.H1Cotangent R T := (Algebra.H1Cotangent.map R R S
      T).liftBaseChange T
  have hloc : RingHom.Locally RingHom.IsStandardSmooth (algebraMap S T) := by
    rw [← RingHom.smooth_iff_locally_isStandardSmooth, RingHom.smooth_algebraMap]; infer_instance
  obtain ⟨s, hs, hstd⟩ := hloc
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine Module.eq_zero_of_isLocalized_span s hs (fun r => Localization.Away r.1 ⊗[T] (T ⊗[S] H))
    (fun r => TensorProduct.mk T (Localization.Away r.1) (T ⊗[S] H) 1) x fun r => ?_
  let Tr := Localization.Away r.1
  have : Algebra.IsStandardSmooth S Tr := by
    have := hstd r.1 r.2
    rwa [← IsScalarTower.algebraMap_eq (R := S) (S := T) (A := Tr),
        RingHom.isStandardSmooth_algebraMap] at this
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth S Tr)
  have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension S Tr :=
      P.isStandardSmoothOfRelativeDimension rfl
  have hchart := chart_step R S Tr P.dimension
  let e : Tr ⊗[T] (T ⊗[S] H) ≃ₗ[Tr] Tr ⊗[S] H :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange S T Tr Tr H
  let cr : Tr ⊗[S] H →ₗ[Tr] Algebra.H1Cotangent R Tr := (Algebra.H1Cotangent.map R R S
      Tr).liftBaseChange Tr
  let ℓ : Algebra.H1Cotangent R T →ₗ[T] Algebra.H1Cotangent R Tr := Algebra.H1Cotangent.map R R T Tr
  have hfun : ∀ y : H, ℓ (Algebra.H1Cotangent.map R R S T y) = Algebra.H1Cotangent.map R R S Tr y
      := by
    intro y
    simp only [ℓ]
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  have hsq : ∀ y : T ⊗[S] H, cr (e ((1 : Tr) ⊗ₜ[T] y)) = ℓ (c y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul t y =>
      simp only [e, cr, c, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          LinearMap.liftBaseChange_tmul,
        LinearMap.map_smul_of_tower, hfun]
      rw [smul_assoc, one_smul]
  have h0 : cr (e ((1 : Tr) ⊗ₜ[T] x)) = 0 := by rw [hsq, hx, map_zero]
  have h1 : e ((1 : Tr) ⊗ₜ[T] x) = 0 := hchart (by rw [h0, map_zero])
  exact e.injective (h1.trans (map_zero e).symm)
end SmoothCharts

end AbelianVarieties.NOSProofs.CotangentSmooth
end

noncomputable section
namespace AbelianVarieties.NOSProofs.CotangentSmooth
universe u
open TensorProduct
theorem s4root_Algebra_H1Cotangent_liftBaseChange_map_injective_of_smooth (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
        [IsScalarTower R S T]
    [Algebra.Smooth S T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) :=
  SmoothCharts.main R S T

end AbelianVarieties.NOSProofs.CotangentSmooth

alias Algebra.H1Cotangent.liftBaseChange_map_injective_of_smooth := AbelianVarieties.NOSProofs.CotangentSmooth.s4root_Algebra_H1Cotangent_liftBaseChange_map_injective_of_smooth

end

end Src_DotTwoNeronPort024
