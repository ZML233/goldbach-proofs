import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.NoZeroSMulDivisors.Pi
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Data.Finsupp.SMul
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TermCongr
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

section Src_DotTwoChevalleyPort019

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs.GeometricIrreducibilitySpecialization

open MvPolynomial

namespace P2mBertiniNoether

universe u v w

variable {σ : Type v}

def BddExp (σ : Type v) (d : ℕ) : Type v := {α : σ →₀ ℕ // ∀ s, α s ≤ d}

scoped instance instFiniteBddExp [Finite σ] (d : ℕ) : Finite (BddExp σ d) := by
  classical
  refine Finite.of_injective (fun α : BddExp σ d => fun s : σ => (⟨α.1 s, Nat.lt_succ_of_le
    (α.2 s)⟩ : Fin (d + 1))) ?_
  intro α β h
  apply Subtype.ext
  ext s
  have := congrArg (fun f : σ → Fin (d + 1) => (f s : ℕ)) h
  simpa using this

noncomputable scoped instance instFintypeBddExp [Finite σ] (d : ℕ) : Fintype (BddExp σ d) :=
  Fintype.ofFinite _

abbrev Vars (σ : Type v) (d : ℕ) : Type v := BddExp σ d ⊕ BddExp σ d ⊕ Bool

scoped instance instFiniteVars [Finite σ] (d : ℕ) : Finite (Vars σ d) := by
  unfold Vars; infer_instance

section Sys

variable {R : Type u} [CommRing R] [Finite σ] (d : ℕ)

noncomputable def genG : MvPolynomial σ (MvPolynomial (Vars σ d) R) :=
  ∑ b : BddExp σ d, monomial b.1 (X (Sum.inl b))

noncomputable def genH : MvPolynomial σ (MvPolynomial (Vars σ d) R) :=
  ∑ b : BddExp σ d, monomial b.1 (X (Sum.inr (Sum.inl b)))

noncomputable def genRel (F : MvPolynomial σ R) : MvPolynomial σ (MvPolynomial (Vars σ d) R) :=
  genG d * genH d - map (C : R →+* MvPolynomial (Vars σ d) R) F

noncomputable def sysIdeal (F : MvPolynomial σ R) (a b : BddExp σ d) :
    Ideal (MvPolynomial (Vars σ d) R) :=
  Ideal.span (Set.range fun m : σ →₀ ℕ => (genRel d F).coeff m) ⊔
    Ideal.span {X (Sum.inr (Sum.inr false)) * X (Sum.inl a) - 1,
      X (Sum.inr (Sum.inr true)) * X (Sum.inr (Sum.inl b)) - 1}

variable {d}

noncomputable def readG {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    MvPolynomial σ E :=
  ∑ b : BddExp σ d, monomial b.1 (ψ (X (Sum.inl b)))

noncomputable def readH {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    MvPolynomial σ E :=
  ∑ b : BddExp σ d, monomial b.1 (ψ (X (Sum.inr (Sum.inl b))))

lemma map_genG {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    map ψ (genG (R := R) d) = readG ψ := by
  simp only [genG, readG, map_sum, map_monomial]

lemma map_genH {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    map ψ (genH (R := R) d) = readH ψ := by
  simp only [genH, readH, map_sum, map_monomial]

lemma map_genRel {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E)
    (F : MvPolynomial σ R) :
    map ψ (genRel d F) = readG ψ * readH ψ - map (ψ.comp C) F := by
  simp only [genRel, map_sub, map_mul, map_genG, map_genH, map_map]

lemma coeff_sum_monomial {E : Type w} [CommRing E] (c : BddExp σ d → E) (a : BddExp σ d) :
    (∑ b : BddExp σ d, monomial b.1 (c b) : MvPolynomial σ E).coeff a.1 = c a := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right]
    intro h
    exact hb (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ a) h

lemma coeff_readG {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E)
    (a : BddExp σ d) : (readG ψ).coeff a.1 = ψ (X (Sum.inl a)) :=
  coeff_sum_monomial _ a

lemma coeff_readH {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E)
    (b : BddExp σ d) : (readH ψ).coeff b.1 = ψ (X (Sum.inr (Sum.inl b))) :=
  coeff_sum_monomial _ b

lemma factor_of_forall_mem_sysIdeal {E : Type w} [CommRing E]
    (ψ : MvPolynomial (Vars σ d) R →+* E) (F : MvPolynomial σ R) (a b : BddExp σ d)
    (hψ : ∀ p ∈ sysIdeal d F a b, ψ p = 0) :
    readG ψ * readH ψ = map (ψ.comp C) F ∧
      ψ (X (Sum.inr (Sum.inr false))) * (readG ψ).coeff a.1 = 1 ∧
      ψ (X (Sum.inr (Sum.inr true))) * (readH ψ).coeff b.1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : map ψ (genRel d F) = 0 := by
      ext m
      rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact hψ _ (Ideal.mem_sup_left (Ideal.subset_span ⟨m, rfl⟩))
    rw [map_genRel] at h0
    exact sub_eq_zero.mp h0
  · rw [coeff_readG]
    have := hψ _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
    rw [map_sub, map_one, map_mul, sub_eq_zero] at this
    exact this
  · rw [coeff_readH]
    have := hψ _ (Ideal.mem_sup_right (Ideal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [map_sub, map_one, map_mul, sub_eq_zero] at this
    exact this

lemma eq_sum_monomial_of_bdd {E : Type w} [CommRing E] (g : MvPolynomial σ E)
    (hg : ∀ m ∈ g.support, ∀ s, m s ≤ d) :
    g = ∑ b : BddExp σ d, monomial b.1 (g.coeff b.1) := by
  classical
  ext m
  by_cases hm : ∀ s, m s ≤ d
  · rw [coeff_sum_monomial (fun b : BddExp σ d => g.coeff b.1) ⟨m, hm⟩]
  · rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_zero]
    · by_contra h
      exact hm (hg m (mem_support_iff.mpr h))
    · intro b _
      rw [ite_eq_right]
      intro h
      exact hm (h ▸ b.2)

lemma exists_hom_of_factor {E : Type w} [CommRing E] (φ : R →+* E) (F : MvPolynomial σ R)
    (g h : MvPolynomial σ E) (hg : ∀ m ∈ g.support, ∀ s, m s ≤ d)
    (hh : ∀ m ∈ h.support, ∀ s, m s ≤ d) (hgh : g * h = map φ F) (a b : BddExp σ d)
    (t t' : E) (ht : t * g.coeff a.1 = 1) (ht' : t' * h.coeff b.1 = 1) :
    ∃ ψ : MvPolynomial (Vars σ d) R →+* E, ψ.comp C = φ ∧ ∀ p ∈ sysIdeal d F a b, ψ p = 0 := by
  classical
  let x : Vars σ d → E := Sum.elim (fun b => g.coeff b.1)
    (Sum.elim (fun b => h.coeff b.1) (fun bb => cond bb t' t))
  refine ⟨eval₂Hom φ x, eval₂Hom_comp_C φ x, ?_⟩
  have hG : readG (eval₂Hom φ x) = g := by
    rw [readG, eq_sum_monomial_of_bdd g hg]
    simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inl]
  have hH : readH (eval₂Hom φ x) = h := by
    rw [readH, eq_sum_monomial_of_bdd h hh]
    simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inr, Sum.elim_inl]
  intro p hp
  rw [← RingHom.mem_ker]
  revert p
  change sysIdeal d F a b ≤ RingHom.ker (eval₂Hom φ x)
  rw [sysIdeal, sup_le_iff, Ideal.span_le, Ideal.span_le]
  constructor
  · rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, map_genRel, hG, hH, eval₂Hom_comp_C, hgh,
      sub_self, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hp with rfl | rfl
    · rw [map_sub, map_mul, map_one]
      simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inr, Sum.elim_inl, Bool.cond_false]
      rw [ht, sub_self]
    · rw [map_sub, map_mul, map_one]
      simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inr, Sum.elim_inl, Bool.cond_true]
      rw [ht', sub_self]

end Sys

theorem exists_C_mem_of_forall_exists_aeval_ne_zero
    {R : Type u} [CommRing R] [IsDomain R] {ι : Type v} [Finite ι]
    (J : Ideal (MvPolynomial ι R))
    (hJ : ∀ x : ι → AlgebraicClosure (FractionRing R), ∃ p ∈ J, aeval x p ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ C c ∈ J := by
  classical
  by_contra hcon
  push Not at hcon
  let : Algebra (MvPolynomial ι R) (MvPolynomial ι (FractionRing R)) :=
    MvPolynomial.algebraMvPolynomial
  have : IsLocalization ((nonZeroDivisors R).map (C : R →+* MvPolynomial ι R))
      (MvPolynomial ι (FractionRing R)) :=
    MvPolynomial.isLocalization _ _
  have hdisj : Disjoint
      (((nonZeroDivisors R).map (C : R →+* MvPolynomial ι R) : Submonoid (MvPolynomial ι R)) :
        Set (MvPolynomial ι R)) (J : Set (MvPolynomial ι R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, hc, rfl⟩ hcJ
    exact hcon c (nonZeroDivisors.ne_zero hc) hcJ
  have hne : J.map (algebraMap (MvPolynomial ι R) (MvPolynomial ι (FractionRing R))) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint
      ((nonZeroDivisors R).map (C : R →+* MvPolynomial ι R)) _ J).mpr hdisj
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hne
  have : m.IsMaximal := hm
  have hint : ((Ideal.Quotient.mk m).comp C :
      FractionRing R →+* MvPolynomial ι (FractionRing R) ⧸ m).IsIntegral := by
    let : Field (MvPolynomial ι (FractionRing R) ⧸ m) := Ideal.Quotient.field m
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing _
      Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral (FractionRing R) (MvPolynomial ι (FractionRing R) ⧸ m) :=
    ⟨fun x => hint x⟩
  have : IsDomain (MvPolynomial ι (FractionRing R) ⧸ m) := Ideal.Quotient.isDomain m
  let θ : (MvPolynomial ι (FractionRing R) ⧸ m) →ₐ[FractionRing R]
      AlgebraicClosure (FractionRing R) :=
    IsAlgClosed.lift (R := FractionRing R) (M := AlgebraicClosure (FractionRing R))
      (S := MvPolynomial ι (FractionRing R) ⧸ m)
  let f : MvPolynomial ι R →+* AlgebraicClosure (FractionRing R) :=
    θ.toRingHom.comp ((Ideal.Quotient.mk m).comp
      (MvPolynomial.map (algebraMap R (FractionRing R))))
  have hfC : ∀ r : R, f (C r) = algebraMap R (AlgebraicClosure (FractionRing R)) r := by
    intro r
    simp only [f, RingHom.coe_comp, Function.comp_apply, map_C]
    rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  set x : ι → AlgebraicClosure (FractionRing R) := fun i => f (X i) with hx
  have hfx : ∀ p, aeval x p = f p := by
    intro p
    have : (aeval x : MvPolynomial ι R →ₐ[R] _).toRingHom = f := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [hfC]
        exact MvPolynomial.aeval_C x r
      · intro i
        exact MvPolynomial.aeval_X x i
    exact congrArg (fun g : MvPolynomial ι R →+* _ => g p) this
  obtain ⟨p, hpJ, hp⟩ := hJ x
  apply hp
  rw [hfx]
  have hpm : MvPolynomial.map (algebraMap R (FractionRing R)) p ∈ m :=
    hJm (Ideal.mem_map_of_mem _ hpJ)
  simp only [f, RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hpm,
    map_zero]

section Main

variable {R : Type u} [CommRing R]

lemma exists_coeff_ne_zero_of_not_isUnit {E : Type w} [Field E] {p : MvPolynomial σ E}
    (hp0 : p ≠ 0) (hp : ¬ IsUnit p) : ∃ m : σ →₀ ℕ, m ≠ 0 ∧ p.coeff m ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hp
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  refine ⟨p.coeff 0, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero]
    intro h0
    apply hp0
    ext m
    by_cases hm : m = 0
    · rw [hm, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · rw [hcon m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · ext m
    rw [coeff_C]
    by_cases hm : m = 0
    · subst hm; rw [ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hm), hcon m hm]

lemma not_isUnit_of_coeff_ne_zero {E : Type w} [CommRing E] [IsReduced E] {p : MvPolynomial σ E}
    {m : σ →₀ ℕ} (hm : m ≠ 0) (h : p.coeff m ≠ 0) : ¬ IsUnit p := by
  classical
  intro hu
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
  obtain ⟨r, -, rfl⟩ := hu
  rw [coeff_C, ite_eq_right (Ne.symm hm)] at h
  exact h rfl

lemma totalDegree_map_le {E : Type w} [CommRing E] (φ : R →+* E) (F : MvPolynomial σ R) :
    (map φ F).totalDegree ≤ F.totalDegree :=
  Finset.sup_mono (support_map_subset φ F)

lemma bdd_of_dvd {E : Type w} [Field E] {φ : R →+* E} {F : MvPolynomial σ R}
    {g : MvPolynomial σ E} (hg : g ∣ map φ F) (hF : map φ F ≠ 0) :
    ∀ m ∈ g.support, ∀ s, m s ≤ F.totalDegree := by
  intro m hm s
  calc m s ≤ m.sum (fun _ e => e) := by
        exact Finsupp.single_eval_le_sum m (g := fun n : ℕ => n) rfl
          (fun n => Nat.zero_le n) s
    _ ≤ g.totalDegree := le_totalDegree hm
    _ ≤ (map φ F).totalDegree := totalDegree_le_of_dvd_of_isDomain hg hF
    _ ≤ F.totalDegree := totalDegree_map_le φ F

end Main

section Final

theorem bertiniNoether {R : Type u} [CommRing R] [IsDomain R] [Finite σ]
    (F : MvPolynomial σ R)
    (hF : Irreducible (map (algebraMap R (AlgebraicClosure (FractionRing R))) F)) :
    ∃ c : R, c ≠ 0 ∧ ∀ (E : Type w) [Field E] (φ : R →+* E), φ c ≠ 0 →
      Irreducible (map φ F) := by
  classical
  have hnopt : ∀ a b : BddExp σ F.totalDegree, a.1 ≠ 0 → b.1 ≠ 0 →
      ∀ x : Vars σ F.totalDegree → AlgebraicClosure (FractionRing R),
        ∃ p ∈ sysIdeal F.totalDegree F a b, aeval x p ≠ 0 := by
    intro a b ha hb x
    by_contra hcon
    push Not at hcon
    obtain ⟨hgh, ht, ht'⟩ := factor_of_forall_mem_sysIdeal
      ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R)) F a b hcon
    have hC : ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R)).comp C =
        algebraMap R (AlgebraicClosure (FractionRing R)) := by
      ext r
      exact MvPolynomial.aeval_C x r
    rw [hC] at hgh
    have hg : ¬ IsUnit (readG ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R))) :=
      not_isUnit_of_coeff_ne_zero ha (fun h0 => by
        rw [h0, mul_zero] at ht; exact zero_ne_one ht)
    have hh : ¬ IsUnit (readH ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R))) :=
      not_isUnit_of_coeff_ne_zero hb (fun h0 => by
        rw [h0, mul_zero] at ht'; exact zero_ne_one ht')
    rcases hF.isUnit_or_isUnit hgh.symm with h | h
    exacts [hg h, hh h]
  have hc : ∀ a b : BddExp σ F.totalDegree, ∃ c : R, c ≠ 0 ∧
      (a.1 ≠ 0 → b.1 ≠ 0 → C c ∈ sysIdeal F.totalDegree F a b) := by
    intro a b
    by_cases hab : a.1 ≠ 0 ∧ b.1 ≠ 0
    · obtain ⟨c, hc0, hcJ⟩ :=
        exists_C_mem_of_forall_exists_aeval_ne_zero _ (hnopt a b hab.1 hab.2)
      exact ⟨c, hc0, fun _ _ => hcJ⟩
    · exact ⟨1, one_ne_zero, fun ha hb => (hab ⟨ha, hb⟩).elim⟩
  choose cf hcf0 hcfJ using hc
  obtain ⟨m₁, hm₁, hFm₁⟩ := exists_coeff_ne_zero_of_not_isUnit hF.ne_zero hF.not_isUnit
  rw [coeff_map] at hFm₁
  have hFm₁' : F.coeff m₁ ≠ 0 := fun h => hFm₁ (by rw [h, map_zero])
  refine ⟨F.coeff m₁ * ∏ ab : BddExp σ F.totalDegree × BddExp σ F.totalDegree, cf ab.1 ab.2,
    mul_ne_zero hFm₁' (Finset.prod_ne_zero_iff.mpr fun ab _ => hcf0 ab.1 ab.2), ?_⟩
  intro E _ φ hφ
  rw [map_mul, map_prod] at hφ
  have hφ₁ : φ (F.coeff m₁) ≠ 0 := left_ne_zero_of_mul hφ
  have hφ₂ : ∀ a b : BddExp σ F.totalDegree, φ (cf a b) ≠ 0 := fun a b =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hφ)) (a, b) (Finset.mem_univ _)
  have hφF0 : map φ F ≠ 0 := fun h => hφ₁
    (by rw [← coeff_map, h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  refine irreducible_iff.mpr ⟨not_isUnit_of_coeff_ne_zero hm₁ (by rwa [coeff_map]), ?_⟩
  intro g h hgh
  by_contra hu
  push Not at hu
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hφF0 (by rw [hgh, zero_mul])
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hφF0 (by rw [hgh, mul_zero])
  obtain ⟨ma, hma, hga⟩ := exists_coeff_ne_zero_of_not_isUnit hg0 hu.1
  obtain ⟨mb, hmb, hhb⟩ := exists_coeff_ne_zero_of_not_isUnit hh0 hu.2
  have hgbd := bdd_of_dvd (Dvd.intro _ hgh.symm) hφF0
  have hhbd := bdd_of_dvd (Dvd.intro_left _ hgh.symm) hφF0
  obtain ⟨ψ, hψC, hψ⟩ := exists_hom_of_factor φ F g h hgbd hhbd hgh.symm
    ⟨ma, hgbd ma (mem_support_iff.mpr hga)⟩ ⟨mb, hhbd mb (mem_support_iff.mpr hhb)⟩
    (g.coeff ma)⁻¹ (h.coeff mb)⁻¹ (inv_mul_cancel₀ hga) (inv_mul_cancel₀ hhb)
  have := hψ _ (hcfJ ⟨ma, hgbd ma (mem_support_iff.mpr hga)⟩
    ⟨mb, hhbd mb (mem_support_iff.mpr hhb)⟩ hma hmb)
  rw [← RingHom.comp_apply, hψC] at this
  exact hφ₂ _ _ this

end Final

end P2mBertiniNoether

universe u v w

end GeometricIrreducibilitySpecialization
end Proofs
end Polynomial
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Polynomial AlgebraicCurves.Foundations.Polynomial.Proofs AlgebraicCurves.Foundations.Polynomial.Proofs.GeometricIrreducibilitySpecialization
open MvPolynomial
universe u v w
theorem
  MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure
    {R : Type u} [CommRing R] [IsDomain R] {σ : Type v} [Finite σ] (F : MvPolynomial σ R)
    (hF : Irreducible (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))) F)) :
    ∃ c : R, c ≠ 0 ∧ ∀ (E : Type w) [Field E] (φ : R →+* E), φ c ≠ 0 →
      Irreducible (MvPolynomial.map φ F) :=
  P2mBertiniNoether.bertiniNoether F hF
end
end ProofImplementation

end Src_DotTwoChevalleyPort019

section Src_DotTwoChevalleyPort029

section

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

theorem ValuationSubring.not_isField_of_ne_top (F : Type*) [Field F] {A : ValuationSubring F} (hA : A ≠ ⊤) :
    ¬IsField A := by
  intro hf
  apply hA
  refine SetLike.ext fun x => ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
  by_cases hx : x ∈ A
  · exact hx
  · exfalso
    have hx0 : x ≠ 0 := fun h => hx (h ▸ A.zero_mem)
    have hxi : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hx
    have hxi0 : (⟨x⁻¹, hxi⟩ : A) ≠ 0 := by
      simp only [ne_eq, Subtype.ext_iff]
      exact inv_ne_zero hx0
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel hxi0
    have hb' : x⁻¹ * (b : F) = 1 := by
      exact congrArg (Subtype.val) hb
    have hbx : (b : F) = x := ((inv_mul_eq_one₀ hx0).mp hb').symm
    exact hx (hbx ▸ b.2)

open scoped Pointwise in
theorem ValuationSubring.pointwise_smul_top {K F : Type*} [Field K] [Field F] [Algebra K F]
    (σ : F ≃ₐ[K] F) :
    σ • (⊤ : ValuationSubring F) = ⊤ := by
  ext x
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  exact ⟨fun _ => ValuationSubring.mem_top x, fun _ => ValuationSubring.mem_top _⟩

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

structure Place where

  toValuationSubring : ValuationSubring F

  algebraMap_mem' : ∀ a : K, algebraMap K F a ∈ toValuationSubring

  ne_top' : toValuationSubring ≠ ⊤

  isPrincipalIdealRing' : IsPrincipalIdealRing toValuationSubring

namespace Place

variable {K F}

theorem toValuationSubring_injective :
    Function.Injective (toValuationSubring (K := K) (F := F)) := by
  rintro ⟨a, _, _, _⟩ ⟨b, _, _, _⟩ (rfl : a = b)
  rfl

theorem ext {v w : Place K F} (h : v.toValuationSubring = w.toValuationSubring) : v = w :=
  toValuationSubring_injective h

variable (v : Place K F)

instance : IsPrincipalIdealRing v.toValuationSubring := v.isPrincipalIdealRing'

instance : IsDiscreteValuationRing v.toValuationSubring where
  not_a_field' := by
    rw [ne_eq, ← IsLocalRing.isField_iff_maximalIdeal_eq]
    exact ValuationSubring.not_isField_of_ne_top F v.ne_top'

instance : Algebra K v.toValuationSubring :=
  ((algebraMap K F).codRestrict v.toValuationSubring.toSubring v.algebraMap_mem').toAlgebra
@[simp]
theorem coe_algebraMap (a : K) :
    (algebraMap K v.toValuationSubring a : F) = algebraMap K F a := rfl

instance : IsScalarTower K v.toValuationSubring F :=
  IsScalarTower.of_algebraMap_eq fun a => (v.coe_algebraMap a).symm

abbrev ResidueField : Type _ := IsLocalRing.ResidueField v.toValuationSubring

def deg : ℕ := Module.finrank K v.ResidueField

class FiniteResidue : Prop where

  finite : Module.Finite K v.ResidueField

def heightOneSpectrum : HeightOneSpectrum v.toValuationSubring :=
  IsDiscreteValuationRing.maximalIdeal _
@[simp]
theorem heightOneSpectrum_asIdeal :
    v.heightOneSpectrum.asIdeal = IsLocalRing.maximalIdeal v.toValuationSubring := rfl

def adicValuation : Valuation F ℤᵐ⁰ := v.heightOneSpectrum.valuation F

theorem adicValuation_ne_zero {f : F} (hf : f ≠ 0) : v.adicValuation f ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hf

theorem adicValuation_valuationSubring :
    v.adicValuation.valuationSubring = v.toValuationSubring := by
  ext x
  rw [Valuation.mem_valuationSubring_iff]
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    exact a.2
  · intro hx
    exact v.heightOneSpectrum.valuation_le_one (⟨x, hx⟩ : v.toValuationSubring)

theorem mem_iff_adicValuation_le_one {f : F} :
    f ∈ v.toValuationSubring ↔ v.adicValuation f ≤ 1 := by
  rw [← v.adicValuation_valuationSubring]
  exact Valuation.mem_valuationSubring_iff _ _

theorem adicValuation_coe (a : v.toValuationSubring) :
    v.adicValuation (a : F) = v.heightOneSpectrum.intValuation a := by
  exact v.heightOneSpectrum.valuation_of_algebraMap (K := F) a

theorem adicValuation_coe_eq_one_iff (a : v.toValuationSubring) :
    v.adicValuation (a : F) = 1 ↔ IsUnit a := by
  rw [v.adicValuation_coe, HeightOneSpectrum.intValuation_eq_one_iff, heightOneSpectrum_asIdeal,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem adicValuation_coe_irreducible {π : v.toValuationSubring} (hπ : Irreducible π) :
    v.adicValuation (π : F) = exp (-1 : ℤ) := by
  rw [v.adicValuation_coe]
  exact HeightOneSpectrum.intValuation_singleton _ hπ.ne_zero
    (by rw [heightOneSpectrum_asIdeal, hπ.maximalIdeal_eq])

def ord (f : F) : ℤ := -(WithZero.log (v.adicValuation f))
@[simp]
theorem ord_zero : v.ord (0 : F) = 0 := by simp only [ord, map_zero, WithZero.log_zero, neg_zero]
@[simp]
theorem ord_one : v.ord (1 : F) = 0 := by simp only [ord, map_one, WithZero.log_one, neg_zero]

theorem adicValuation_eq_exp_neg_ord {f : F} (hf : f ≠ 0) :
    v.adicValuation f = exp (-v.ord f) := by
  unfold ord
  rw [neg_neg, exp_log (v.adicValuation_ne_zero hf)]

theorem ord_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    v.ord (f * g) = v.ord f + v.ord g := by
  simp only [ord, map_mul]
  rw [WithZero.log_mul (v.adicValuation_ne_zero hf) (v.adicValuation_ne_zero hg)]
  ring

theorem ord_inv (f : F) : v.ord f⁻¹ = -v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [inv_zero, ord_zero, neg_zero]
  · simp only [ord, map_inv₀, WithZero.log_inv, neg_neg]

theorem ord_coe_unit (u : v.toValuationSubringˣ) :
    v.ord ((u : v.toValuationSubring) : F) = 0 := by
  rw [ord, (v.adicValuation_coe_eq_one_iff _).mpr u.isUnit, WithZero.log_one, neg_zero]

theorem ord_coe_irreducible {π : v.toValuationSubring} (hπ : Irreducible π) :
    v.ord (π : F) = 1 := by
  rw [ord, v.adicValuation_coe_irreducible hπ, WithZero.log_exp, neg_neg]

theorem ord_zpow (f : F) (n : ℤ) : v.ord (f ^ n) = n * v.ord f := by
  simp only [ord, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem ord_unit_smul_zpow (u : v.toValuationSubringˣ) {π : v.toValuationSubring}
    (hπ : Irreducible π) (n : ℤ) :
    v.ord (((u : v.toValuationSubring) : F) * ((π : F) ^ n)) = n := by
  have hπF : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hu : ((u : v.toValuationSubring) : F) ≠ 0 :=
    fun h => u.ne_zero (Subtype.ext h)
  rw [v.ord_mul hu (zpow_ne_zero n hπF), v.ord_coe_unit u, zero_add,
    v.ord_zpow _ _, v.ord_coe_irreducible hπ, mul_one]

theorem exists_unit_mul_zpow {f : F} (hf : f ≠ 0) {π : v.toValuationSubring}
    (hπ : Irreducible π) :
    ∃ u : v.toValuationSubringˣ,
      f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (v.ord f)) := by
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := F) hπ hf
  rw [Units.smul_def, Algebra.smul_def] at hu
  have hcoe : algebraMap v.toValuationSubring F (u : v.toValuationSubring)
      = ((u : v.toValuationSubring) : F) := rfl
  have hcoe' : algebraMap v.toValuationSubring F π = (π : F) := rfl
  rw [hcoe, hcoe'] at hu
  have hn : v.ord f = n := by rw [hu]; exact v.ord_unit_smul_zpow u hπ n
  exact ⟨u, by rw [hn, hu]⟩

end Place

namespace Place

open scoped Pointwise

variable {K F}
variable (σ : F ≃ₐ[K] F)

def smulRingEquiv (A : ValuationSubring F) : A ≃+* (σ • A : ValuationSubring F) where
  toFun x := ⟨σ x, by
    simpa only [AlgEquiv.smul_def] using
      ValuationSubring.smul_mem_pointwise_smul σ (x : F) A x.2⟩
  invFun y := ⟨σ.symm y, by
    have := (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem (g := σ)
      (S := A) (x := (y : F))).mp y.2
    simpa only [AlgEquiv.smul_def, AlgEquiv.aut_inv] using this⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv y := Subtype.ext (σ.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul σ (x : F) (y : F))
  map_add' x y := Subtype.ext (map_add σ (x : F) (y : F))
@[simp]
theorem coe_smulRingEquiv_apply (A : ValuationSubring F) (x : A) :
    ((smulRingEquiv σ A x : (σ • A : ValuationSubring F)) : F) = σ x := rfl

instance : SMul (F ≃ₐ[K] F) (Place K F) where
  smul σ v :=
    { toValuationSubring := σ • v.toValuationSubring
      algebraMap_mem' := fun a => by
        have h := ValuationSubring.smul_mem_pointwise_smul σ (algebraMap K F a)
          v.toValuationSubring (v.algebraMap_mem' a)
        rwa [AlgEquiv.smul_def, σ.commutes] at h
      ne_top' := fun h => v.ne_top' <| by
        have := congrArg (σ⁻¹ • ·) h
        simpa only [inv_smul_smul, ValuationSubring.pointwise_smul_top] using this
      isPrincipalIdealRing' :=
        IsPrincipalIdealRing.of_surjective
          (smulRingEquiv σ v.toValuationSubring : _ ≃+* _)
          (smulRingEquiv σ v.toValuationSubring).surjective }

variable (v : Place K F)

@[simp]
theorem smul_toValuationSubring : (σ • v).toValuationSubring = σ • v.toValuationSubring := rfl

instance : MulAction (F ≃ₐ[K] F) (Place K F) where
  one_smul v := by
    apply Place.ext
    rw [smul_toValuationSubring, one_smul]
  mul_smul σ τ v := by
    apply Place.ext
    simp only [smul_toValuationSubring]
    rw [mul_smul]

theorem ord_smul (f : F) : (σ • v).ord (σ f) = v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, ord_zero, ord_zero]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  set n := v.ord f with hn
  set e := smulRingEquiv σ v.toValuationSubring with he
  have hπ' : Irreducible (e π) := (MulEquiv.irreducible_iff e).mpr hπ
  have hu' : IsUnit (e (u : v.toValuationSubring)) := u.isUnit.map e
  have hcoeu : ((hu'.unit : (σ • v).toValuationSubring) : F)
      = σ ((u : v.toValuationSubring) : F) := by
    rw [IsUnit.unit_spec]
    rfl
  have hcoeπ : ((e π : (σ • v).toValuationSubring) : F) = σ (π : F) := rfl
  have key : σ f = ((hu'.unit : (σ • v).toValuationSubring) : F)
      * (((e π : (σ • v).toValuationSubring) : F) ^ n) := by
    rw [hcoeu, hcoeπ, hu, map_mul, map_zpow₀]
  rw [key, (σ • v).ord_unit_smul_zpow hu'.unit hπ' n]

def smulResidueAlgEquiv : v.ResidueField ≃ₐ[K] (σ • v).ResidueField :=
  AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv
      (smulRingEquiv σ v.toValuationSubring)) <| fun a => by
    have h3 : (smulRingEquiv σ v.toValuationSubring) (algebraMap K v.toValuationSubring a)
        = algebraMap K (σ • v).toValuationSubring a := by
      ext
      rw [coe_smulRingEquiv_apply, coe_algebraMap, σ.commutes]
      rfl
    change IsLocalRing.ResidueField.mapEquiv _ (IsLocalRing.residue _ _) = IsLocalRing.residue _ _
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    exact congrArg _ h3
@[simp]
theorem deg_smul : (σ • v).deg = v.deg :=
  ((smulResidueAlgEquiv σ v).toLinearEquiv.finrank_eq).symm

end Place

namespace Place

variable {K F}
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

open IsDedekindDomain.HeightOneSpectrum in
theorem isPrincipalIdealRing_valuationSubring (w : HeightOneSpectrum R) :
    IsPrincipalIdealRing ((w.valuation F).valuationSubring) := by
  rw [show (w.valuation F).valuationSubring = valuationSubringAtPrime F w from
    (valuationSubringAtPrime_eq_valuationSubring (K := F) w).symm]
  infer_instance

open IsDedekindDomain.HeightOneSpectrum in

def ofHeightOneSpectrum [Algebra K R] [IsScalarTower K R F] (w : HeightOneSpectrum R) :
    Place K F where
  toValuationSubring := (w.valuation F).valuationSubring
  algebraMap_mem' := fun a => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply K R F]
    exact w.valuation_le_one (algebraMap K R a)
  ne_top' := by
    simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance
  isPrincipalIdealRing' := isPrincipalIdealRing_valuationSubring w
@[simp]
theorem ofHeightOneSpectrum_toValuationSubring [Algebra K R] [IsScalarTower K R F]
    (w : HeightOneSpectrum R) :
    (ofHeightOneSpectrum (K := K) w).toValuationSubring = (w.valuation F).valuationSubring :=
  rfl

end Place

end AlgebraicCurve

end

end

namespace AlgebraicCurve.Place

open IsDedekindDomain WithZero IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem adicValuation_isRankOneDiscrete : v.adicValuation.IsRankOneDiscrete :=
  IsDiscreteValuationRing.isRankOneDiscrete v.toValuationSubring F

theorem adicValuation_isTrivialOn : v.adicValuation.IsTrivialOn K :=
  Valuation.IsTrivialOn.of_le_one v.adicValuation fun a =>
    v.mem_iff_adicValuation_le_one.mp (v.algebraMap_mem' a)

theorem exists_ord_eq_one : ∃ t : F, v.ord t = 1 :=
  let ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  ⟨π, v.ord_coe_irreducible hπ⟩

theorem min_ord_le_ord_add {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (v.ord f) (v.ord g) ≤ v.ord (f + g) := by
  have hf' := v.adicValuation_ne_zero hf
  have hg' := v.adicValuation_ne_zero hg
  have hfg' := v.adicValuation_ne_zero hfg
  have hmax : v.adicValuation (f + g) ≤ max (v.adicValuation f) (v.adicValuation g) :=
    Valuation.map_add _ _ _
  unfold Place.ord
  rcases le_max_iff.mp hmax with hle | hle
  · have := (WithZero.log_le_log hfg' hf').mpr hle
    omega
  · have := (WithZero.log_le_log hfg' hg').mpr hle
    omega

theorem ord_add_eq_of_lt {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : v.ord f < v.ord g) : v.ord (f + g) = v.ord f := by
  have hval : v.adicValuation g < v.adicValuation f := by
    have hf' := v.adicValuation_ne_zero hf
    have hg' := v.adicValuation_ne_zero hg
    rw [← WithZero.log_lt_log hg' hf']
    unfold Place.ord at h
    omega
  unfold Place.ord
  rw [Valuation.map_add_eq_of_lt_left _ hval]

theorem ord_algebraMap (c : K) : v.ord (algebraMap K F c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, v.ord_zero]
  · have hu : IsUnit (algebraMap K v.toValuationSubring c) :=
      (isUnit_iff_ne_zero.mpr hc).map _
    have hval : v.adicValuation (algebraMap K F c) = 1 := by
      rw [← v.coe_algebraMap]
      exact (v.adicValuation_coe_eq_one_iff _).mpr hu
    simp only [ord, hval, log_one, neg_zero]

theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) :
    0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [v.ord_zero]
  · have hle : v.adicValuation f ≤ 1 := (v.mem_iff_adicValuation_le_one).mp hf
    rw [v.adicValuation_eq_exp_neg_ord hf0, ← exp_zero, exp_le_exp] at hle
    omega

theorem mem_iff_ord_nonneg {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f := by
  rw [v.mem_iff_adicValuation_le_one, v.adicValuation_eq_exp_neg_ord hf,
    ← exp_zero, exp_le_exp]
  omega

theorem mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring :=
  (v.mem_iff_ord_nonneg hf).mpr h

theorem mem_toValuationSubring_of_ord_nonneg {f : F} (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact zero_mem _
  · exact v.mem_of_ord_nonneg hf h

theorem mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos {f : F} (hf : f ∈ v.toValuationSubring) :
    (⟨f, hf⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring
      ↔ f = 0 ∨ 0 < v.ord f := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hu
    rcases eq_or_ne f 0 with rfl | hf0
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases lt_or_eq_of_le (v.ord_nonneg_of_mem hf) with h | h
      · exact h
      · exfalso
        apply hu
        rw [← v.adicValuation_coe_eq_one_iff ⟨f, hf⟩]
        change v.adicValuation f = 1
        rw [v.adicValuation_eq_exp_neg_ord hf0, ← h, neg_zero, WithZero.exp_zero]
  · intro h hu
    have hne : f ≠ 0 := fun h0 => hu.ne_zero (Subtype.ext h0)
    have h0 : v.ord f = 0 := by
      obtain ⟨u, hu'⟩ := hu
      have hcoe : f = ((u : v.toValuationSubring) : F) := by rw [hu']
      rw [hcoe]
      exact v.ord_coe_unit u
    rcases h with rfl | hpos
    · exact hne rfl
    · omega

theorem ord_natCast (n : ℕ) : v.ord (n : F) = 0 := by
  rw [show (n : F) = algebraMap K F n from (map_natCast (algebraMap K F) n).symm]
  exact v.ord_algebraMap n

theorem ord_smul_of_ne_zero {c : K} (hc : c ≠ 0) (x : F) : v.ord (c • x) = v.ord x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [smul_zero]
  · have halg : algebraMap K F c ≠ 0 :=
      fun h => hc ((algebraMap K F).injective (by rw [h, map_zero]))
    rw [Algebra.smul_def, v.ord_mul halg hx0, v.ord_algebraMap, zero_add]

end AlgebraicCurve.Place

end Src_DotTwoChevalleyPort029

section Src_DotTwoImageNYLL06

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced

open scoped TensorProduct

universe u v w

open TensorProduct

namespace F1

variable {A : Type u} [CommRing A]

theorem isPrime_of_mem_minimalPrimes {p : Ideal A} (hp : p ∈ minimalPrimes A) : p.IsPrime := hp.1.1

theorem sInf_minimalPrimes_eq_bot [IsReduced A] : sInf (minimalPrimes A) = (⊥ : Ideal A) := by
  have h : sInf ((⊥ : Ideal A).minimalPrimes) = (⊥ : Ideal A).radical := Ideal.sInf_minimalPrimes
  rw [minimalPrimes, h]
  exact nilradical_eq_zero A

abbrev MinP (A : Type u) [CommRing A] : Type u := ↥(minimalPrimes A)

noncomputable scoped instance fintypeMinP [IsNoetherianRing A] : Fintype (MinP A) :=
  (minimalPrimes.finite_of_isNoetherianRing (R := A)).fintype

scoped instance isPrime_minP (p : MinP A) : (p.1).IsPrime := isPrime_of_mem_minimalPrimes p.2
scoped instance isDomain_quot_minP (p : MinP A) : IsDomain (A ⧸ p.1) := Ideal.Quotient.isDomain p.1

noncomputable def toProd (k : Type v) [CommRing k] [Algebra k A] :
    A →ₐ[k] (∀ p : MinP A, FractionRing (A ⧸ p.1)) :=
  AlgHom.pi fun p => (IsScalarTower.toAlgHom k (A ⧸ p.1) (FractionRing (A ⧸ p.1))).comp
    (Ideal.Quotient.mkₐ k p.1)

theorem toProd_apply (k : Type v) [CommRing k] [Algebra k A] (a : A) (p : MinP A) :
    toProd k a p = algebraMap (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (Ideal.Quotient.mk p.1 a) := rfl

theorem toProd_injective (k : Type v) [CommRing k] [Algebra k A] [IsReduced A] :
    Function.Injective (toProd (A := A) k) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hmem : ∀ p : MinP A, a ∈ p.1 := by
    intro p
    have := congrFun ha p
    rw [toProd_apply, Pi.zero_apply, map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p.1)
      (FractionRing (A ⧸ p.1))),
      Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have : a ∈ sInf (minimalPrimes A) := by
    rw [Submodule.mem_sInf]
    exact fun p hp => hmem ⟨p, hp⟩
  rwa [sInf_minimalPrimes_eq_bot, Submodule.mem_bot] at this

theorem isReduced_tensor_of_forall_minimalPrimes {k : Type v} [Field k] {A : Type u} [CommRing A]
  [Algebra k A]
    [IsNoetherianRing A] [IsReduced A] (K : Type w) [Field K] [Algebra k K]
    (h : ∀ p ∈ minimalPrimes A, IsReduced (K ⊗[k] FractionRing (A ⧸ p))) :
    IsReduced (K ⊗[k] A) := by
  classical
  let B : MinP A → Type u := fun p => FractionRing (A ⧸ p.1)
  let e : K ⊗[k] (∀ p : MinP A, B p) ≃ₐ[K] (∀ p : MinP A, K ⊗[k] B p) :=
    Algebra.TensorProduct.piRight k K K B
  let m : K ⊗[k] A →ₐ[K] K ⊗[k] (∀ p : MinP A, B p) := Algebra.TensorProduct.map (AlgHom.id K K)
    (toProd k)
  have hm : Function.Injective m := by
    have h1 : Function.Injective ((toProd (A := A) k).toLinearMap.lTensor K) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (toProd_injective k)
    intro x y hxy
    exact h1 hxy
  have : ∀ p : MinP A, IsReduced (K ⊗[k] B p) := fun p => h p.1 p.2
  exact isReduced_of_injective (e.toAlgHom.comp m) (e.injective.comp hm)

end F1

open scoped F1

namespace F1

section DOM

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K] (ι : Type*)

noncomputable def polyToE : MvPolynomial ι k →+* FractionRing (MvPolynomial ι K) :=
  (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))).comp (MvPolynomial.map
    (algebraMap k K))

theorem polyToE_injective : Function.Injective (polyToE k K ι) :=
  (IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))).comp
    (MvPolynomial.map_injective _ (algebraMap k K).injective)

noncomputable def fracToE : FractionRing (MvPolynomial ι k) →ₐ[k] FractionRing (MvPolynomial ι K) :=
  { IsFractionRing.lift (polyToE_injective k K ι) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_ofClass]
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)),
        IsFractionRing.lift_algebraMap, polyToE, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
          MvPolynomial.map_C,
        IsScalarTower.algebraMap_apply k K (FractionRing (MvPolynomial ι K)),
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)),
          MvPolynomial.algebraMap_eq] }

theorem fracToE_algebraMap (p : MvPolynomial ι k) :
    fracToE k K ι (algebraMap (MvPolynomial ι k) _ p) = polyToE k K ι p := by
  change IsFractionRing.lift (polyToE_injective k K ι) _ = _
  exact IsFractionRing.lift_algebraMap _ _

noncomputable def liftFrac : K ⊗[k] FractionRing (MvPolynomial ι k) →ₐ[k] FractionRing
  (MvPolynomial ι K) :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k K _) (fracToE k K ι) (fun _ _ => Commute.all
    _ _)

noncomputable def inclPoly : K ⊗[k] MvPolynomial ι k →ₐ[k] K ⊗[k] FractionRing (MvPolynomial ι k) :=
  Algebra.TensorProduct.map (AlgHom.id k K) (IsScalarTower.toAlgHom k (MvPolynomial ι k) _)

theorem liftFrac_comp_inclPoly_apply (w : K ⊗[k] MvPolynomial ι k) :
    liftFrac k K ι (inclPoly k K ι w) =
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
        (MvPolynomial.algebraTensorAlgEquiv k K w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [inclPoly, liftFrac, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      IsScalarTower.coe_toAlgHom', Algebra.TensorProduct.lift_tmul, fracToE_algebraMap,
      MvPolynomial.algebraTensorAlgEquiv_tmul, Algebra.smul_def, map_mul, polyToE,
        RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem liftFrac_inclPoly_injective : Function.Injective (fun w => liftFrac k K ι (inclPoly k K ι
  w)) := by
  intro w₁ w₂ h
  simp only [liftFrac_comp_inclPoly_apply] at h
  exact (MvPolynomial.algebraTensorAlgEquiv k K).injective
    (IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) h)

theorem exists_denom (z : K ⊗[k] FractionRing (MvPolynomial ι k)) :
    ∃ s : MvPolynomial ι k, s ≠ 0 ∧ ∃ w : K ⊗[k] MvPolynomial ι k,
      ((1 : K) ⊗ₜ[k] algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) s) * z =
        inclPoly k K ι w := by
  induction z using TensorProduct.inductionOn with
  | tmul a f =>
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ι k)) f
    refine ⟨s.1, nonZeroDivisors.ne_zero s.2, a ⊗ₜ p, ?_⟩
    simp only [inclPoly, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [mul_comm, IsLocalization.mk'_spec]
  | add x y hx hy =>
    obtain ⟨s₁, hs₁, w₁, h₁⟩ := hx
    obtain ⟨s₂, hs₂, w₂, h₂⟩ := hy
    refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, ((1 : K) ⊗ₜ s₂) * w₁ + ((1 : K) ⊗ₜ s₁) * w₂, ?_⟩
    have e : ((1 : K) ⊗ₜ[k] algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (s₁ *
      s₂)) =
        ((1 : K) ⊗ₜ[k] algebraMap _ (FractionRing (MvPolynomial ι k)) s₁) *
          ((1 : K) ⊗ₜ[k] algebraMap _ (FractionRing (MvPolynomial ι k)) s₂) := by
      rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have i₁ : inclPoly k K ι ((1 : K) ⊗ₜ s₁) = (1 : K) ⊗ₜ algebraMap _ (FractionRing (MvPolynomial
      ι k)) s₁ := by
      exact Algebra.TensorProduct.map_tmul _ _ _ _
    have i₂ : inclPoly k K ι ((1 : K) ⊗ₜ s₂) = (1 : K) ⊗ₜ algebraMap _ (FractionRing (MvPolynomial
      ι k)) s₂ := by
      exact Algebra.TensorProduct.map_tmul _ _ _ _
    rw [e, mul_add, map_add, map_mul, map_mul, i₁, i₂, ← h₁, ← h₂]
    ring

theorem liftFrac_injective : Function.Injective (liftFrac k K ι) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨s, hs, w, hw⟩ := exists_denom k K ι z
  have h1 : liftFrac k K ι (inclPoly k K ι w) = 0 := by rw [← hw, map_mul, hz, mul_zero]
  have hw0 : w = 0 := liftFrac_inclPoly_injective k K ι (by simpa only [map_zero] using h1)
  rw [hw0, map_zero] at hw
  have hsF : algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) s ≠ 0 :=
    fun h => hs ((IsFractionRing.injective _ _) (by rw [h, map_zero]))
  have hunit : ((1 : K) ⊗ₜ[k] (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k))
    s)⁻¹) *
      ((1 : K) ⊗ₜ[k] algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) s) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hsF]; rfl
  calc z = (((1 : K) ⊗ₜ[k] (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) s)⁻¹) *
      ((1 : K) ⊗ₜ[k] algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) s)) * z :=
        by rw [hunit, one_mul]
    _ = 0 := by rw [mul_assoc, hw, mul_zero]

end DOM


section Interface

variable {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K] {L : Type*} [Field L] [Algebra k
  L]
  {ι : Type*} (x : ι → L) (hx : AlgebraicIndependent k x)

noncomputable def toEAlgHom : ↥(IntermediateField.adjoin k (Set.range x)) →ₐ[k] FractionRing
  (MvPolynomial ι K) :=
  (fracToE k K ι).comp (hx.aevalEquivField.symm : ↥(IntermediateField.adjoin k (Set.range x)) →ₐ[k]
    _)

noncomputable def toE : ↥(IntermediateField.adjoin k (Set.range x)) →+* FractionRing (MvPolynomial
  ι K) :=
  (toEAlgHom K x hx).toRingHom

theorem toE_algebraMap (c : k) :
    toE K x hx (algebraMap k _ c) = algebraMap k (FractionRing (MvPolynomial ι K)) c :=
  (toEAlgHom K x hx).commutes c

theorem injective_liftToE :
    Function.Injective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k K (FractionRing
      (MvPolynomial ι K)))
      (toEAlgHom K x hx) (fun _ _ => Commute.all _ _)) := by
  let e : K ⊗[k] ↥(IntermediateField.adjoin k (Set.range x)) ≃ₐ[k] K ⊗[k] FractionRing
    (MvPolynomial ι k) :=
    Algebra.TensorProduct.congr AlgEquiv.refl hx.aevalEquivField.symm
  have hfac : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k K (FractionRing (MvPolynomial ι
    K)))
      (toEAlgHom K x hx) (fun _ _ => Commute.all _ _)) = (liftFrac k K ι).comp e.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a f
    exact (congrArg (liftFrac k K ι)
      (Algebra.TensorProduct.map_tmul (AlgHom.id k K)
        hx.aevalEquivField.symm.toAlgHom a f)).symm
  rw [hfac]
  exact (liftFrac_injective k K ι).comp e.injective

end Interface


end F1


namespace F1

section FieldCase

theorem isReduced_tensor_of_isSeparable (F E L : Type*) [Field F] [Field E] [Field L] [Algebra F E]
  [Algebra F L]
    [Algebra.IsSeparable F L] [Algebra.EssFiniteType F L] : IsReduced (L ⊗[F] E) := by
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  have : Algebra.FormallyUnramified E (E ⊗[F] L) := inferInstance
  have : Algebra.EssFiniteType E (E ⊗[F] L) := inferInstance
  have : IsReduced (E ⊗[F] L) := Algebra.FormallyUnramified.isReduced_of_field E (E ⊗[F] L)
  exact isReduced_of_injective (Algebra.TensorProduct.comm F L E) (Algebra.TensorProduct.comm F L
    E).injective

theorem isReduced_tensor_of_injective {k F K E L : Type*} [Field k] [Field F] [Field K] [Field E]
  [Field L]
    [Algebra k F] [Algebra k K] [Algebra k E] [Algebra F E] [Algebra K E] [IsScalarTower k F E]
      [IsScalarTower k K E]
    [Algebra k L] [Algebra F L] [IsScalarTower k F L] [Algebra.IsSeparable F L]
      [Algebra.EssFiniteType F L]
    (hψ : Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId F E) (IsScalarTower.toAlgHom
      k K E)
      (fun _ _ => Commute.all _ _) : F ⊗[k] K →ₐ[F] E)) : IsReduced (K ⊗[k] L) := by
  have : IsReduced (L ⊗[F] E) := isReduced_tensor_of_isSeparable F E L
  set ψ : F ⊗[k] K →ₐ[F] E := Algebra.TensorProduct.lift (Algebra.ofId F E) (IsScalarTower.toAlgHom
    k K E)
      (fun _ _ => Commute.all _ _) with hψdef
  let φ : L ⊗[F] (F ⊗[k] K) →ₐ[F] L ⊗[F] E := Algebra.TensorProduct.map (AlgHom.id F L) ψ
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) ψ.toLinearMap hψ
  let e : K ⊗[k] L ≃ₐ[k] L ⊗[F] (F ⊗[k] K) :=
    (Algebra.TensorProduct.comm k K L).trans
      ((Algebra.TensorProduct.cancelBaseChange k F F L K).symm.restrictScalars k)
  exact isReduced_of_injective ((φ.restrictScalars k).comp e.toAlgHom) (hφ.comp e.injective)

theorem isReduced_tensor_of_adjoin_of_isSeparable {k : Type*} [Field k] (K : Type*) [Field K]
  [Algebra k K]
    {L : Type*} [Field L] [Algebra k L] {ι : Type*} (x : ι → L) (hx : AlgebraicIndependent k x)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) L]
    [Algebra.EssFiniteType (IntermediateField.adjoin k (Set.range x)) L] : IsReduced (K ⊗[k] L) :=
      by
  let : Algebra (IntermediateField.adjoin k (Set.range x)) (FractionRing (MvPolynomial ι K)) :=
    (toEAlgHom K x hx).toRingHom.toAlgebra
  have : IsScalarTower k (IntermediateField.adjoin k (Set.range x)) (FractionRing (MvPolynomial ι
    K)) :=
    IsScalarTower.of_algebraMap_eq (fun c => ((toEAlgHom K x hx).commutes c).symm)
  refine isReduced_tensor_of_injective (F := IntermediateField.adjoin k (Set.range x))
    (E := FractionRing (MvPolynomial ι K)) ?_
  have h1 := injective_liftToE K x hx
  set ψ := (Algebra.TensorProduct.lift (Algebra.ofId (IntermediateField.adjoin k (Set.range x))
    (FractionRing (MvPolynomial ι K)))
      (IsScalarTower.toAlgHom k K (FractionRing (MvPolynomial ι K))) (fun _ _ => Commute.all _ _) :
      (IntermediateField.adjoin k (Set.range x)) ⊗[k] K →ₐ[IntermediateField.adjoin k (Set.range
        x)] FractionRing (MvPolynomial ι K))
  have heq : ∀ z, ψ z = (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k K (FractionRing
    (MvPolynomial ι K)))
      (toEAlgHom K x hx) (fun _ _ => Commute.all _ _)) (Algebra.TensorProduct.comm k _ K z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [ψ, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.comm_tmul]
      rw [mul_comm]
      rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  intro z w hzw
  have : Algebra.TensorProduct.comm k _ K z = Algebra.TensorProduct.comm k _ K w := h1
    (by rw [← heq, ← heq, hzw])
  exact (Algebra.TensorProduct.comm k _ K).injective this

theorem isReduced_tensor_field_of_perfectField {k : Type*} [Field k] [PerfectField k] (L : Type*)
  [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] (K : Type*) [Field K] [Algebra k K] : IsReduced (K ⊗[k] L) := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  have hrange : Set.range ((↑) : s → L) = (s : Set L) := Subtype.range_coe
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → L))) L := by
    rw [hrange]; exact hsep
  have : Algebra.EssFiniteType (IntermediateField.adjoin k (Set.range ((↑) : s → L))) L :=
    Algebra.EssFiniteType.of_comp k _ L
  exact isReduced_tensor_of_adjoin_of_isSeparable K ((↑) : s → L) hs.1

end FieldCase


theorem main (k : Type*) [Field k] [PerfectField k] (A : Type*) [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]
    [IsReduced A] (K : Type*) [Field K] [Algebra k K] : IsReduced (K ⊗[k] A) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine isReduced_tensor_of_forall_minimalPrimes K (fun p hp => ?_)
  have : p.IsPrime := hp.1.1
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have : Algebra.FiniteType k (A ⧸ p) := Algebra.FiniteType.trans (S := A) inferInstance
    inferInstance
  have : Algebra.EssFiniteType k (FractionRing (A ⧸ p)) :=
    Algebra.EssFiniteType.comp k (A ⧸ p) (FractionRing (A ⧸ p))
  exact isReduced_tensor_field_of_perfectField (FractionRing (A ⧸ p)) K

end F1


end Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced
end AlgebraicCurves.Foundations.Algebra.Proofs

universe u v w

open scoped TensorProduct in
open AlgebraicCurves.Foundations.Algebra.Proofs.Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced in
theorem Algebra.TensorProduct.isReduced_of_perfectField_of_isReduced
    (k : Type u) [Field k] [PerfectField k] (A : Type v) [CommRing A] [Algebra k A]
      [Algebra.FiniteType k A] [IsReduced A]
    (K : Type w) [Field K] [Algebra k K] :
    IsReduced (K ⊗[k] A) := by
  exact F1.main k A K
end ProofImplementation

end Src_DotTwoImageNYLL06

section Src_DotTwoNeronPort172

section Hom_epi_iff_locallySurjective

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_epi_iff_locallySurjective
open SheafOfModules

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace

universe v v' u'

namespace SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

theorem epi_toSheaf_map_of_epi {M N : SheafOfModules.{v} R} (φ : M ⟶ N) [Epi φ] :
    Epi ((toSheaf R).map φ) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{v} (𝟙 R.obj)
  let G := SheafOfModules.forget.{v} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let S := PresheafOfModules.sheafification.{v} (𝟙 R.obj)
  let ψ := G.map φ
  have hcounit : IsIso adj.counit :=
    inferInstanceAs (IsIso (PresheafOfModules.sheafificationAdjunction.{v} (𝟙 R.obj)).counit)
  let εM : S.obj (G.obj M) ≅ M :=
    @asIso _ _ _ _ (adj.counit.app M) (NatIso.isIso_app_of_isIso adj.counit M)
  let εN : S.obj (G.obj N) ≅ N :=
    @asIso _ _ _ _ (adj.counit.app N) (NatIso.isIso_app_of_isIso adj.counit N)
  have hnat : S.map ψ ≫ εN.hom = εM.hom ≫ φ := adj.counit.naturality φ
  have : Epi (S.map ψ) := by
    have : S.map ψ = (εM.hom ≫ φ) ≫ εN.inv := (Iso.eq_comp_inv εN).2 hnat
    rw [this]; infer_instance
  have h0 : S.map (cokernel.π ψ) = 0 := by
    apply zero_of_epi_comp (S.map ψ)
    rw [← S.map_comp, cokernel.condition]
    exact S.map_zero _ _
  let T := PresheafOfModules.toPresheaf R.obj ⋙ presheafToSheaf J AddCommGrpCat.{v}
  have hT : ∀ {P Q : PresheafOfModules.{v} R.obj} (f : P ⟶ Q),
      T.map f = (toSheaf R).map (S.map f) := fun f => rfl
  have h0' : T.map (cokernel.π ψ) = 0 := by
    rw [hT, h0]
    exact Functor.map_zero _ _ _
  have hc := isColimitOfHasCokernelOfPreservesColimit T ψ
  have hTψ : Epi (T.map ψ) := by
    refine Preadditive.epi_of_cancel_zero _ (fun g hg => ?_)
    obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' hc g hg
    rw [← hd]
    change T.map (cokernel.π ψ) ≫ d = 0
    rw [h0', zero_comp]
  have h2 : T.map ψ ≫ ((toSheaf R).mapIso εN).hom =
      ((toSheaf R).mapIso εM).hom ≫ (toSheaf R).map φ := by
    change (toSheaf R).map (S.map ψ) ≫ (toSheaf R).map εN.hom =
      (toSheaf R).map εM.hom ≫ (toSheaf R).map φ
    rw [← Functor.map_comp, ← Functor.map_comp, hnat]
  have : (toSheaf R).map φ =
      ((toSheaf R).mapIso εM).inv ≫ T.map ψ ≫ ((toSheaf R).mapIso εN).hom :=
    (Iso.eq_inv_comp _).2 h2.symm
  rw [this]
  have : IsIso ((toSheaf R).mapIso εN).hom := ((toSheaf R).mapIso εN).isIso_hom
  have hN : Epi ((toSheaf R).mapIso εN).hom :=
    IsIso.epi_of_iso ((toSheaf R).mapIso εN).hom
  have : IsIso ((toSheaf R).mapIso εM).inv := ((toSheaf R).mapIso εM).isIso_inv
  have hM : Epi ((toSheaf R).mapIso εM).inv :=
    IsIso.epi_of_iso ((toSheaf R).mapIso εM).inv
  have h1 : Epi (T.map ψ ≫ ((toSheaf R).mapIso εN).hom) :=
    @epi_comp _ _ _ _ _ (T.map ψ) hTψ _ hN
  exact @epi_comp _ _ _ _ _ _ hM _ h1

end SheafOfModules

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace Modules
open Modules

variable {X : Scheme.{u}}

end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_Hom_epi_iff_locallySurjective
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_epi_iff_locallySurjective AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_epi_iff_locallySurjective.AlgebraicGeometry AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_epi_iff_locallySurjective.AlgebraicGeometry.Scheme AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_epi_iff_locallySurjective.AlgebraicGeometry.Scheme.Modules
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
universe v v' u'
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme
open AlgebraicGeometry
variable {X : Scheme.{u}}
theorem AlgebraicGeometry.Scheme.Modules.Hom.epi_iff_locallySurjective {M N : X.Modules} (φ :
  M ⟶ N) :
    Epi φ ↔ ∀ (U : X.Opens) (s : Γ(N, U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ N.presheaf.map (homOfLE i).op s ∈ Set.range (φ.app V) := by
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  have key : Epi φ ↔ Sheaf.IsLocallySurjective (F.map φ) := by
    constructor
    · intro hφ
      have hepi : @Epi (SheafOfModules.{u} X.ringCatSheaf) _ M N φ :=
        ⟨fun g h w => (cancel_epi φ).1 w⟩
      have : Epi (F.map φ) :=
        @SheafOfModules.epi_toSheaf_map_of_epi _ _ _ X.ringCatSheaf _ _ M N φ hepi
      exact (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u}) (φ := F.map φ)).2
          inferInstance
    · intro h
      have : Epi (F.map φ) := (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u}) (φ :=
          F.map φ)).1 h
      have hepi : @Epi (SheafOfModules.{u} X.ringCatSheaf) _ M N φ := F.epi_of_epi_map inferInstance
      exact ⟨fun g h w => (@cancel_epi _ _ _ _ _ φ hepi _ _).1 w⟩
  rw [key]
  constructor
  · intro h U s x hx
    obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
      (F.map φ).hom (U := op U) s x hx
    exact ⟨V, i.le, hxV, t, ht⟩
  · intro h
    refine ⟨fun {U} s x hx => ?_⟩
    obtain ⟨V, i, hxV, t, ht⟩ := h U s x hx
    exact ⟨V, homOfLE i, ⟨t, ht⟩, hxV⟩
end
end ProofImplementation

end Hom_epi_iff_locallySurjective

section Hom_mono_iff_injective

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_mono_iff_injective

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

end Scheme_Modules_Hom_mono_iff_injective
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_mono_iff_injective
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
theorem AlgebraicGeometry.Scheme.Modules.Hom.mono_iff_injective
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    Mono φ ↔ ∀ U : X.Opens, Function.Injective (φ.app U) := by
  constructor
  · intro hφ U
    let ev : TopCat.Presheaf Ab.{u} X ⥤ Ab.{u} := (CategoryTheory.evaluation _ Ab.{u}).obj (op U)
    have : Mono ((Scheme.Modules.toPresheaf X).map φ) :=
      preserves_mono_of_preservesLimit (Scheme.Modules.toPresheaf X) φ
    have : PreservesLimitsOfShape WalkingCospan ev := evaluation_preservesLimitsOfShape _
    have : Mono (ev.map ((Scheme.Modules.toPresheaf X).map φ)) :=
      preserves_mono_of_preservesLimit _ _
    have h : Mono (φ.app U) := this
    exact (AddCommGrpCat.mono_iff_injective (φ.app U)).1 h
  · intro h
    refine ⟨fun g g' w => ?_⟩
    refine Scheme.Modules.hom_ext g g' fun U => ?_
    ext x
    apply h U
    have := congr(($w).app U x)
    simpa [Scheme.Modules.Hom.comp_app] using this
end
end ProofImplementation

end Hom_mono_iff_injective

section Hom_isIso_of_isIso_app_of_iSup_eq_top

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_Hom_isIso_of_isIso_app_of_iSup_eq_top

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private theorem isIso_of_isIso_app_of_iSup_eq_top_s6aux {X :
  Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {ι : Type v}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (h : ∀ (i : ι) (V : X.Opens), V ≤ U i → IsIso (φ.app V)) : IsIso φ := by
  have cover : ∀ x : X, ∃ i, x ∈ U i := fun x ↦
    TopologicalSpace.Opens.mem_iSup.mp (by rw [hU]; trivial)
  let F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨M.presheaf, M.isSheaf⟩
  let G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨N.presheaf, N.isSheaf⟩
  let ψ : F ⟶ G := ⟨φ.mapPresheaf⟩
  have : (Opens.grothendieckTopology X).HasSheafCompose (forget AddCommGrpCat.{u}) :=
    inferInstance
  have hψ : IsIso ψ := by
    refine (Sheaf.isLocallyBijective_iff_isIso ψ).mp ⟨?_, ?_⟩
    · refine ⟨fun {W} x y hxy p hp ↦ ?_⟩
      obtain ⟨i, hi⟩ := cover p
      refine ⟨W.unop ⊓ U i, homOfLE inf_le_left, ?_, hp, hi⟩
      have hiso := h i (W.unop ⊓ U i) inf_le_right
      apply (ConcreteCategory.bijective_of_isIso (φ.app (W.unop ⊓ U i))).1
      change φ.mapPresheaf.app _ (M.presheaf.map _ x) = φ.mapPresheaf.app _ (M.presheaf.map _ y)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ hxy
    · refine ⟨fun {W} s p hp ↦ ?_⟩
      obtain ⟨i, hi⟩ := cover p
      refine ⟨W ⊓ U i, homOfLE inf_le_left, ?_, hp, hi⟩
      have hiso := h i (W ⊓ U i) inf_le_right
      obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (φ.app (W ⊓ U i))).2
        (N.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op s)
      exact ⟨t, ht⟩
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  have : IsIso ((sheafToPresheaf _ _).map ψ) := inferInstance
  have : IsIso (ψ.hom.app (Opposite.op V)) := by
    change IsIso (((sheafToPresheaf _ _).map ψ).app (Opposite.op V))
    infer_instance
  exact this
end Scheme_Modules_Hom_isIso_of_isIso_app_of_iSup_eq_top
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_isIso_of_isIso_app_of_iSup_eq_top
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top {X :
  Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {ι : Type v}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (h : ∀ (i : ι) (V : X.Opens), V ≤ U i → IsIso (φ.app V)) : IsIso φ := by
  apply AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_isIso_of_isIso_app_of_iSup_eq_top.isIso_of_isIso_app_of_iSup_eq_top_s6aux (X := X) (M := M) (N := N) (φ := φ) (ι := ι) (U := U) (hU := hU) (h := h) <;> assumption
end
end ProofImplementation

end Hom_isIso_of_isIso_app_of_iSup_eq_top

section isZero_of_forall_exists_isZero_pullback_obj

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace Modules
open Modules

variable {X : Scheme.{u}}

lemma sections_eq_zero_of_isZero_pullback_ι {M : X.Modules} (U : X.Opens)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj M)) (W : X.Opens) (hWU : W ≤ U)
    (s : Γ(M, W)) : s = 0 := by
  have h1 : IsZero ((restrictFunctor U.ι).obj M) :=
    hU.of_iso ((restrictFunctorIsoPullback U.ι).app M)
  have h2 : (𝟙 ((restrictFunctor U.ι).obj M) :) = 0 := h1.eq_of_src _ _
  have h4 : ∀ t : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W)), t = 0 := fun t => by
    have h3 := congrArg (fun ψ => (Scheme.Modules.Hom.app ψ (U.ι ⁻¹ᵁ W) : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ
      W)) → _) t) h2
    simp only [AlgebraicGeometry.Scheme.Modules.Hom.id_app,
      AlgebraicGeometry.Scheme.Modules.Hom.zero_app] at h3
    exact h3
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.2 hWU]
  let i : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) ⟶ W := homOfLE e.le
  let j : W ⟶ U.ι ''ᵁ (U.ι ⁻¹ᵁ W) := homOfLE e.ge
  have hij : j ≫ i = 𝟙 W := Subsingleton.elim _ _
  calc s = M.presheaf.map (𝟙 (op W)) s := by rw [M.presheaf.map_id]; rfl
    _ = M.presheaf.map (j ≫ i).op s := by rw [hij]; rfl
    _ = M.presheaf.map j.op (M.presheaf.map i.op s) := by
      rw [op_comp, M.presheaf.map_comp]; rfl
    _ = 0 := by rw [h4 (M.presheaf.map i.op s), map_zero]

end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj.AlgebraicGeometry AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj.AlgebraicGeometry.Scheme AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj.AlgebraicGeometry.Scheme.Modules
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme
open AlgebraicGeometry
variable {X : Scheme.{u}}
theorem AlgebraicGeometry.Scheme.Modules.isZero_of_forall_exists_isZero_pullback_obj (M :
  X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsZero ((Scheme.Modules.pullback U.ι).obj M)) :
    IsZero M := by
  choose U hxU hU using h
  have hsec : ∀ (W : X.Opens) (s : Γ(M, W)), s = 0 := by
    intro W s
    let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
    let V : W → X.Opens := fun x => W ⊓ U x.1
    refine F.eq_of_locally_eq' V W (fun x => homOfLE inf_le_left)
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hxU x⟩) s 0 fun x => ?_
    rw [map_zero]
    exact sections_eq_zero_of_isZero_pullback_ι (U x.1) (hU x.1) (W ⊓ U x.1) inf_le_right _
  rw [IsZero.iff_id_eq_zero]
  ext W s
  change s = 0
  exact hsec W s
end
end ProofImplementation

end isZero_of_forall_exists_isZero_pullback_obj

section Hom_isIso_of_forall_exists_isIso_pullback_map

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace Modules
open Modules

variable {X : Scheme.{u}}

lemma restrictFunctor_map_app' {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens)
    (W : (U : Scheme.{u}).Opens) :
    ((restrictFunctor U.ι).map φ).app W = φ.app (U.ι ''ᵁ W) := rfl

lemma isIso_app_of_isIso_pullback_ι_map {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens)
    (hU : IsIso ((Scheme.Modules.pullback U.ι).map φ)) (W : X.Opens) (hWU : W ≤ U) :
    IsIso (φ.app W) := by
  have h1 : IsIso ((restrictFunctor U.ι).map φ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι) φ).2 hU
  have h2 := Hom.isIso_iff_isIso_app.1 h1 (U.ι ⁻¹ᵁ W)
  rw [restrictFunctor_map_app'] at h2
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.2 hWU]
  rw [← e]
  exact h2

end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map.AlgebraicGeometry AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map.AlgebraicGeometry.Scheme AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map.AlgebraicGeometry.Scheme.Modules
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme
open AlgebraicGeometry
variable {X : Scheme.{u}}
theorem AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_forall_exists_isIso_pullback_map {M N :
  X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsIso ((Scheme.Modules.pullback U.ι).map φ)) :
    IsIso φ := by
  choose U hxU hU using h
  refine Hom.isIso_of_isIso_app_of_iSup_eq_top φ U ?_ (fun x V hV => ?_)
  · exact top_le_iff.mp fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩
  · exact isIso_app_of_isIso_pullback_ι_map φ (U x) (hU x) V hV
end
end ProofImplementation

end Hom_isIso_of_forall_exists_isIso_pullback_map

end Src_DotTwoNeronPort172

section Src_DotTwoNeronPort200

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial HomogeneousLocalization

namespace AlgebraicGeometry

private noncomputable local instance gradedAlgebraNeronPort200L1 {σ : Type*} {R : Type*} [CommSemiring R] :

    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

namespace ProjSpace

section PnSetup

variable (R : Type u) [CommRing R] (n : ℕ)


def grad0Equiv : R ≃+* ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 0) where
  toFun r := ⟨C r, (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ r)⟩
  invFun p := MvPolynomial.constantCoeff p.1
  left_inv r := by simp only [MvPolynomial.constantCoeff_C]
  right_inv p := by
    ext : 1
    have hp : p.1.IsHomogeneous 0 := (mem_homogeneousSubmodule 0 _).mp p.2
    ext d
    rcases eq_or_ne d 0 with rfl | hd
    · simp [MvPolynomial.constantCoeff]
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd)]
      by_contra h
      refine hd (Finsupp.ext fun i => ?_)
      have hdeg : (Finsupp.weight (1 : Fin (n + 1) → ℕ)) d = 0 := hp (fun h0 => h h0.symm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Finsupp.sum] at hdeg
      by_cases hi : i ∈ d.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hdeg i hi
      · exact Finsupp.notMem_support_iff.mp hi
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

def π : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫ Spec.map (CommRingCat.ofHom (grad0Equiv R n).toRingHom)

instance finiteType_mvPolynomial :
    Algebra.FiniteType ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 0) (MvPolynomial (Fin (n + 1)) R) := by
  classical
  refine ⟨⟨Finset.univ.image MvPolynomial.X, eq_top_iff.mpr fun p _ => ?_⟩⟩
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _ (⟨C r, (mem_homogeneousSubmodule 0 _).mpr
      (isHomogeneous_C _ r)⟩ : (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 0)
  | add p q hp hq => exact Subalgebra.add_mem _ (hp trivial) (hq trivial)
  | mul_X p j hp =>
    exact Subalgebra.mul_mem _ (hp trivial)
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

instance isProper_π : IsProper (π R n) := by
  unfold π
  have : IsProper (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := inferInstance
  have : IsIso (CommRingCat.ofHom (grad0Equiv R n).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (grad0Equiv R n).bijective
  have : IsIso (Spec.map (CommRingCat.ofHom (grad0Equiv R n).toRingHom)) :=
    inferInstance
  infer_instance

end PnSetup

section StdCover

open MvPolynomial AlgebraicGeometry.Proj

variable (R : Type u) [CommRing R] (n : ℕ)

private noncomputable local instance gradedAlgebraNeronPort200L2 {σ : Type*} {R : Type*} [CommSemiring R] :

    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra


theorem irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toIdeal
      ≤ Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial _ R)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi f hf
  have hf' : f.IsHomogeneous i := (MvPolynomial.mem_homogeneousSubmodule i f).mp hf
  change f ∈ MvPolynomial.idealOfVars (Fin (n + 1)) R
  rw [← pow_one (MvPolynomial.idealOfVars _ R), MvPolynomial.mem_pow_idealOfVars_iff]
  intro x hx
  rw [MvPolynomial.mem_support_iff] at hx
  have hdeg : Finsupp.degree x = i := by
    rw [Finsupp.degree_eq_weight_one]; exact hf' hx
  omega

end StdCover

section Setup

variable (R : Type u) [CommRing R] (n : ℕ)


theorem X_mem_one (j : Fin (n + 1)) :
    (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1 :=
  (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R j)

instance algebraAway (i : Fin (n + 1)) :
    Algebra R (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)) :=
  ((HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _).comp
    (grad0Equiv R n).toRingHom).toAlgebra

theorem awayι_comp_π (i : Fin (n + 1)) :
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) (X_mem_one R n i) one_pos
      ≫ π R n
      = Spec.map (CommRingCat.ofHom (algebraMap R (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)))) := by
  unfold π
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

def ratio (i k : Fin (n + 1)) : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) :=
  Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_one R n i) 1 (MvPolynomial.X k)
    (by simpa using X_mem_one R n k)

theorem ratio_self (i : Fin (n + 1)) :
    ratio R n i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [ratio, Away.val_mk, HomogeneousLocalization.val_one,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by push_cast; ring⟩

theorem val_algebraMap (i : Fin (n + 1)) (r : R) :
    (algebraMap R (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)) r).val
      = algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.C r) := by
  rfl

end Setup

section StdCover

variable (R : Type u) [CommRing R] (n : ℕ)


def affineOpenCover : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (fun j => MvPolynomial.X j)
    (fun j => X_mem_one R n j) (fun _ => one_pos)
    (irrelevant_le_span_X R n)

theorem affineOpenCover_f (j : Fin (n + 1)) :
    (affineOpenCover R n).openCover.f j
      = Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j) (X_mem_one R n j) one_pos := rfl

end StdCover

section AdjoinRatio

variable (R : Type u) [CommRing R] (n : ℕ)


theorem awayMk_monomial (i : Fin (n + 1)) (d : ℕ)
    (e : Fin (n + 1) →₀ ℕ) (hd : e.degree = d) (r : R)
    (hm : MvPolynomial.monomial e r ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (d • 1)) :
    Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_one R n i) d (MvPolynomial.monomial e r) hm
      = algebraMap R _ r * ∏ j, (ratio R n i j) ^ (e j) := by
  have hdsum : ∑ j, e j = d := by
    rw [← hd, Finsupp.degree]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
  apply HomogeneousLocalization.val_injective
  have hval : (HomogeneousLocalization.val : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i) → Localization.Away (X i))
      = (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i)) (Localization.Away (X i))) := rfl
  rw [hval, map_mul, map_prod]
  simp only [map_pow, ratio, ← hval, Away.val_mk,
    val_algebraMap, Localization.mk_pow,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_prod, Localization.mk_mul]
  congr 1
  · rw [MvPolynomial.monomial_eq, Finsupp.prod_pow]
  · refine Subtype.ext ?_
    push_cast
    simp only [Finset.prod_pow_eq_pow_sum, pow_one, one_mul, hdsum]

theorem adjoin_range_ratio (i : Fin (n + 1)) :
    Algebra.adjoin R (Set.range (ratio R n i)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_one R n i) z
  have ha' : a.IsHomogeneous d := (mem_homogeneousSubmodule d a).mp (by simpa using ha)
  have hdeg : ∀ e ∈ a.support, (e : Fin (n + 1) →₀ ℕ).degree = d := fun e he => by
    rw [Finsupp.degree_eq_weight_one]; exact ha' (MvPolynomial.mem_support_iff.mp he)
  have hsum : Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_one R n i) d a ha
      = ∑ e ∈ a.support.attach,
          Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_one R n i) d
            (MvPolynomial.monomial e.1 (a.coeff e.1))
            ((mem_homogeneousSubmodule _ _).mpr
              (isHomogeneous_monomial _
                (by simp only [smul_eq_mul, mul_one]; exact hdeg e.1 e.2))) := by
    apply HomogeneousLocalization.val_injective
    have hval : (HomogeneousLocalization.val : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i) → Localization.Away (X i))
        = (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i)) (Localization.Away (X i))) := rfl
    rw [hval, map_sum]
    simp only [← hval, Away.val_mk]
    rw [Finset.sum_attach a.support
      (fun e => Localization.mk (monomial e (a.coeff e))
        (⟨(X i)^d, ⟨d, rfl⟩⟩ :
          Submonoid.powers (X i : MvPolynomial (Fin (n+1)) R))),
      ← Localization.mk_sum]
    congr 1
    exact MvPolynomial.as_sum a
  rw [hsum]
  refine Subalgebra.sum_mem _ fun e _ => ?_
  rw [awayMk_monomial R n i d e.1 (hdeg e.1 e.2) (a.coeff e.1)]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.prod_mem _ fun j _ =>
      Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _)

end AdjoinRatio

section ProdOver

variable (R : Type u) [CommRing R]

def prodOverAux :
    ∀ {m : ℕ}, (Fin m → ℕ) → Σ (P : Scheme.{u}), P ⟶ Spec (.of R)
  | 0, _ => ⟨Spec (.of R), 𝟙 _⟩
  | m + 1, e =>
    let prev := @prodOverAux m (e ∘ Fin.succ)
    ⟨pullback (π R (e 0)) prev.2,
     pullback.fst _ _ ≫ π R (e 0)⟩

abbrev prodOver {m : ℕ} (e : Fin m → ℕ) : Scheme.{u} :=
  (prodOverAux R e).1

abbrev prodOverπ {m : ℕ} (e : Fin m → ℕ) :
    prodOver R e ⟶ Spec (.of R) :=
  (prodOverAux R e).2

theorem isProper_prodOverπ {m : ℕ} (e : Fin m → ℕ) :
    IsProper (prodOverπ R e) := by
  induction m with
  | zero => exact inferInstanceAs (IsProper (𝟙 _))
  | succ m ih =>
    have := ih (e ∘ Fin.succ)
    change IsProper (pullback.fst _ _ ≫ π R (e 0))
    infer_instance

instance instIsProperProdOverπ {m : ℕ} (e : Fin m → ℕ) : IsProper (prodOverπ R e) :=
  isProper_prodOverπ R e

def prodPr :
    ∀ {m : ℕ} (e : Fin m → ℕ) (k : Fin m),
      prodOver R e ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R)
  | _m + 1, _e, ⟨0, _⟩ => pullback.fst _ _
  | _m + 1, e, ⟨k + 1, hk⟩ =>
    pullback.snd _ _ ≫ prodPr (e ∘ Fin.succ) ⟨k, Nat.succ_lt_succ_iff.mp hk⟩

theorem prodPr_comp_π {m : ℕ} (e : Fin m → ℕ) (k : Fin m) :
    prodPr R e k ≫ π R (e k) = prodOverπ R e := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, hk⟩ =>
      let j : Fin m := ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
      have key := ih (e ∘ Fin.succ) j
      have ha := Category.assoc
        (pullback.snd (π R (e 0)) (prodOverπ R (e ∘ Fin.succ)))
        (prodPr R (e ∘ Fin.succ) j) (π R ((e ∘ Fin.succ) j))
      have hb := congrArg (fun g : prodOver R (e ∘ Fin.succ) ⟶ Spec (.of R) =>
        pullback.snd (π R (e 0)) (prodOverπ R (e ∘ Fin.succ)) ≫ g) key
      exact ha.trans (hb.trans
        (pullback.condition (f := π R (e 0)) (g := prodOverπ R (e ∘ Fin.succ))).symm)

def prodLiftAux {X : Scheme.{u}} (s : X ⟶ Spec (.of R)) :
    ∀ {m : ℕ} (e : Fin m → ℕ)
      (g : ∀ k, X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R))
      (_ : ∀ k, g k ≫ π R (e k) = s),
      Σ' (l : X ⟶ prodOver R e), l ≫ prodOverπ R e = s
  | 0, _, _, _ => ⟨s, Category.comp_id s⟩
  | m + 1, e, g, hg =>
    let prev := @prodLiftAux X s m (e ∘ Fin.succ)
      (fun k => g k.succ) (fun k => hg k.succ)
    ⟨pullback.lift (g 0) prev.1 (by rw [hg 0, prev.2]),
     by
      change pullback.lift (g 0) prev.1 _ ≫ pullback.fst _ _ ≫ π R (e 0) = s
      rw [← Category.assoc, pullback.lift_fst]; exact hg 0⟩

def prodLift {X : Scheme.{u}} (s : X ⟶ Spec (.of R)) {m : ℕ} (e : Fin m → ℕ)
    (g : ∀ k, X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R))
    (hg : ∀ k, g k ≫ π R (e k) = s) :
    X ⟶ prodOver R e :=
  (prodLiftAux R s e g hg).1

theorem prodLift_comp_prodOverπ {X : Scheme.{u}} (s : X ⟶ Spec (.of R))
    {m : ℕ} (e : Fin m → ℕ)
    (g : ∀ k, X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R))
    (hg : ∀ k, g k ≫ π R (e k) = s) :
    prodLift R s e g hg ≫ prodOverπ R e = s := by
  exact (prodLiftAux R s e g hg).2

theorem prodLift_comp_prodPr {X : Scheme.{u}} (s : X ⟶ Spec (.of R))
    {m : ℕ} (e : Fin m → ℕ)
    (g : ∀ k, X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R))
    (hg : ∀ k, g k ≫ π R (e k) = s) (k : Fin m) :
    prodLift R s e g hg ≫ prodPr R e k = g k := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    match k with
    | ⟨0, _⟩ => exact pullback.lift_fst _ _ _
    | ⟨k + 1, hk⟩ =>
      change (pullback.lift _ _ _) ≫ (pullback.snd _ _ ≫
        prodPr R (e ∘ Fin.succ) ⟨k, Nat.succ_lt_succ_iff.mp hk⟩) = _
      rw [← Category.assoc, pullback.lift_snd]
      exact ih (e ∘ Fin.succ) (fun k => g k.succ) (fun k => hg k.succ)
        ⟨k, Nat.succ_lt_succ_iff.mp hk⟩

end ProdOver

section MapGraded

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (n : ℕ)


def mvMapGraded : (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) →+*ᵍ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) where
  toRingHom := MvPolynomial.map (algebraMap R A)
  map_mem hx := (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp hx).map _)

theorem mvMapGraded_X (j : Fin (n + 1)) :
    (mvMapGraded R A n) (MvPolynomial.X j) = MvPolynomial.X j :=
  MvPolynomial.map_X _ j

theorem irrelevant_le_map_mvMapGraded :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
      ≤ HomogeneousIdeal.map (mvMapGraded R A n)
          (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := by
  intro a ha
  change a ∈ (HomogeneousIdeal.map (mvMapGraded R A n)
    (HomogeneousIdeal.irrelevant _)).toIdeal
  rw [HomogeneousIdeal.toIdeal_map, MvPolynomial.as_sum a]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd0 : d ≠ 0 := by
    rintro rfl
    refine (MvPolynomial.mem_support_iff.mp hd) ?_
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at ha
    classical
    conv_lhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin (n + 1)) A) a]
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [ha, AddMonoidAlgebra.coeff_zero]
      rfl
    · exact ((mem_homogeneousSubmodule i _).mp
        (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) A) a i).2).coeff_eq_zero
        (by simpa [Finsupp.degree] using hi0.symm)
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (Finsupp.support_eq_empty.not.mpr hd0)
  obtain ⟨q, hq⟩ : (X j : MvPolynomial (Fin (n + 1)) A) ∣ monomial d (a.coeff d) :=
    X_dvd_monomial.mpr (Or.inr (Finsupp.mem_support_iff.mp hj))
  rw [hq, show (X j : MvPolynomial (Fin (n + 1)) A)
      = (mvMapGraded R A n).toRingHom (X j) from (map_X _ j).symm]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
    ((HomogeneousIdeal.mem_irrelevant_iff _ _).mpr (by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _
        ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R j)) one_ne_zero])))

def map : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  Proj.map (mvMapGraded R A n) (irrelevant_le_map_mvMapGraded R A n)

theorem map_eq : map R A n = Proj.map (mvMapGraded R A n) (irrelevant_le_map_mvMapGraded R A n)
    := rfl

end MapGraded

end ProjSpace

section Carrier

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

structure ChowDatum where

  m : ℕ

  e : Fin m → ℕ

  V' : Scheme.{u}

  p : V' ⟶ V

  ι : V' ⟶ ProjSpace.prodOver R e

  hp_proper : IsProper p

  hι_closed : IsClosedImmersion ι

  hover : ι ≫ ProjSpace.prodOverπ R e = p ≫ π

  U : V.Opens

  hU_dense : Dense (U : Set V)

  hp_isoU : IsIso (pullback.snd p U.ι)

instance ChowDatum.instIsProperP (D : ChowDatum π) : IsProper D.p := D.hp_proper

instance ChowDatum.instIsClosedImmersionι (D : ChowDatum π) : IsClosedImmersion D.ι := D.hι_closed

instance ChowDatum.instIsIsoPullbackSnd (D : ChowDatum π) : IsIso (pullback.snd D.p D.U.ι) := D.hp_isoU

end Carrier

section CarrierProj

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

structure ChowDatumProj where

  Nd : ℕ

  V' : Scheme.{u}

  p : V' ⟶ V

  ιN : V' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (Nd + 1)) R)

  hp_proper : IsProper p

  hιN_closed : IsClosedImmersion ιN

  hoverN : ιN ≫ ProjSpace.π R Nd = p ≫ π

  U : V.Opens

  hU_dense : Dense (U : Set V)

  hp_isoU : IsIso (pullback.snd p U.ι)

instance ChowDatumProj.instIsProperP (D : ChowDatumProj π) : IsProper D.p := D.hp_proper

instance ChowDatumProj.instIsClosedImmersionιN (D : ChowDatumProj π) : IsClosedImmersion D.ιN :=
  D.hιN_closed

instance ChowDatumProj.instIsIsoPullbackSnd (D : ChowDatumProj π) : IsIso (pullback.snd D.p D.U.ι) :=
  D.hp_isoU

end CarrierProj

end AlgebraicGeometry

end

end Src_DotTwoNeronPort200

section Src_DotTwoNeronPort303

section

namespace AbelianVarieties
namespace NOSProofs
namespace DVRLatticeLength
open Module

universe u

namespace LatticeDrop

section Generic

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

abbrev SQ (A B : Submodule R M) : Type _ := ↥B ⧸ (A.comap B.subtype)

theorem length_SQ_add (A B C : Submodule R M) (hAB : A ≤ B) (hBC : B ≤ C) :
    Module.length R (SQ A C) = Module.length R (SQ A B) + Module.length R (SQ B C) := by
  let f : SQ A B →ₗ[R] SQ A C :=
    (A.comap B.subtype).mapQ (A.comap C.subtype) (Submodule.inclusion hBC) (fun _ hx => hx)
  let g : SQ A C →ₗ[R] SQ B C :=
    (A.comap C.subtype).mapQ (B.comap C.subtype) LinearMap.id (fun _ hx => hAB hx)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk (Submodule.inclusion hBC x) : SQ A C) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    change (x : M) ∈ A at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hfg : Function.Exact f g := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hy
      change (Submodule.Quotient.mk y : SQ B C) = 0 at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy
      have hyB : (y : M) ∈ B := hy
      exact ⟨Submodule.Quotient.mk ⟨(y : M), hyB⟩, rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (Submodule.Quotient.mk (Submodule.inclusion hBC x) : SQ A C) =
        Submodule.Quotient.mk y at hx
      rw [← hx]
      change (Submodule.Quotient.mk (Submodule.inclusion hBC x) : SQ B C) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr x.2
  exact Module.length_eq_add_of_exact f g hf hg hfg

variable [IsDomain R]

def sat (P : Submodule R M) : Submodule R M := (Submodule.torsion R (M ⧸ P)).comap P.mkQ

theorem mem_sat {P : Submodule R M} {x : M} : x ∈ sat P ↔ ∃ a : R, a ≠ 0 ∧ a • x ∈ P := by
  simp only [sat, Submodule.mem_comap, Submodule.mkQ_apply, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, nonZeroDivisors.ne_zero a.2, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact ha
  · rintro ⟨a, ha0, ha⟩
    refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ?_⟩
    change a • (Submodule.Quotient.mk x : M ⧸ P) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ha

theorem le_sat (P : Submodule R M) : P ≤ sat P := fun x hx =>
  mem_sat.mpr ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩

theorem length_torsion_quot (F P : Submodule R M) :
    Module.length R (Submodule.torsion R (↥F ⧸ P.comap F.subtype)) = Module.length R (SQ P (F ⊓ sat
        P)) := by
  let φ : ↥(F ⊓ sat P) →ₗ[R] (↥F ⧸ P.comap F.subtype) :=
    (P.comap F.subtype).mkQ.comp (Submodule.inclusion inf_le_left)
  have hker : LinearMap.ker φ = P.comap (F ⊓ sat P).subtype := by
    ext x
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply]
    rfl
  have hrange : LinearMap.range φ = Submodule.torsion R (↥F ⧸ P.comap F.subtype) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, ha0, ha⟩ := mem_sat.mp x.2.2
      rw [Submodule.mem_torsion_iff]
      refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ?_⟩
      change a • (P.comap F.subtype).mkQ (Submodule.inclusion inf_le_left x) = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ha
    · intro hy
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.mem_torsion_iff] at hy
      obtain ⟨a, ha⟩ := hy
      have hy' : (y : M) ∈ sat P := by
        rw [mem_sat]
        refine ⟨a, nonZeroDivisors.ne_zero a.2, ?_⟩
        have : (a : R) • Submodule.Quotient.mk (p := P.comap F.subtype) y = 0 := ha
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
        exact this
      exact ⟨⟨y, y.2, hy'⟩, rfl⟩
  rw [← hrange]
  exact ((LinearMap.quotKerEquivRange φ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker).length_eq

end Generic

section Main

open Pointwise

variable {R : Type u} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]

omit [IsDomain R] in
theorem length_torsion_quot_top (P : Submodule R M) :
    Module.length R (Submodule.torsion R (M ⧸ P)) = Module.length R (SQ P (sat P)) := by
  let φ : ↥(sat P) →ₗ[R] (M ⧸ P) := P.mkQ.comp (sat P).subtype
  have hker : LinearMap.ker φ = P.comap (sat P).subtype := by
    ext x
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
  have hrange : LinearMap.range φ = Submodule.torsion R (M ⧸ P) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [← hrange]
  exact ((LinearMap.quotKerEquivRange φ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker).length_eq

variable [NoZeroSMulDivisors R M]

omit [NoZeroSMulDivisors R M] in
theorem sat_smul_eq (a : R) (ha : a ≠ 0) (P : Submodule R M) : sat (a • P) = sat P := by
  ext x
  simp only [mem_sat]
  constructor
  · rintro ⟨b, hb0, hb⟩
    obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
    exact ⟨b, hb0, hyx ▸ P.smul_mem a hy⟩
  · rintro ⟨b, hb0, hb⟩
    refine ⟨a * b, mul_ne_zero ha hb0, ?_⟩
    rw [mul_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hb, rfl⟩

theorem length_SQ_smul (a : R) (ha : a ≠ 0) (A B : Submodule R M) :
    Module.length R (SQ (a • A) (a • B)) = Module.length R (SQ A B) := by
  let f₀ : ↥B →ₗ[R] ↥(a • B) :=
    { toFun := fun y => ⟨a • (y : M), (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, y.2,
        rfl⟩⟩
      map_add' := fun y z => by
        apply Subtype.ext
        change a • ((y : M) + (z : M)) = a • (y : M) + a • (z : M)
        exact smul_add a _ _
      map_smul' := fun c y => by
        apply Subtype.ext
        change a • (c • (y : M)) = c • (a • (y : M))
        exact smul_comm a c _ }
  have hf₀ : ∀ y : ↥B, ((f₀ y : ↥(a • B)) : M) = a • (y : M) := fun y => rfl
  let f : SQ A B →ₗ[R] SQ (a • A) (a • B) :=
    (A.comap B.subtype).mapQ ((a • A).comap (a • B).subtype) f₀ (fun y hy => by
      simp only [Submodule.mem_comap, Submodule.subtype_apply, hf₀]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy, rfl⟩)
  symm
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).length_eq
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, hf₀] at hx
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have : (z : M) = x := smul_right_injective M ha hzx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (x : M) ∈ A
    rw [← this]
    exact hz
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp y.2
    refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
    change (Submodule.Quotient.mk (f₀ ⟨z, hz⟩) : SQ (a • A) (a • B)) =
      Submodule.Quotient.mk y
    congr 1
    exact Subtype.ext hzy

omit [NoZeroSMulDivisors R M] in
theorem finrank_SQ_eq_zero [Module.Finite R M] [IsNoetherianRing R] (A B : Submodule R M) (hB : B ≤
    sat A) :
    Module.finrank R (SQ A B) = 0 := by
  rw [Module.finrank_eq_zero_iff_isTorsion]
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, ha0, ha⟩ := mem_sat.mp (hB x.2)
  refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ?_⟩
  change a • (Submodule.Quotient.mk x : SQ A B) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ha

omit [NoZeroSMulDivisors R M] in
theorem length_quot_smul_top_of_free {L : Type*} [AddCommGroup L] [Module R L] [Module.Free R L]
    [Module.Finite R L]
    (π : R) (hπ : (Ideal.span {π} : Ideal R).IsMaximal) :
    Module.length R (L ⧸ (π • (⊤ : Submodule R L))) = Module.finrank R L := by
  set ρ := Module.finrank R L
  let b := Module.finBasis R L
  let e : L ≃ₗ[R] (Fin ρ → R) := b.equivFun
  have hmap : (π • (⊤ : Submodule R L)).map (e : L →ₗ[R] (Fin ρ → R)) =
      Submodule.pi Set.univ (fun _ : Fin ρ => (Ideal.span {π} : Ideal R)) := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, true_implies,
        Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      refine ⟨e z i, ?_⟩
      rw [LinearEquiv.coe_coe, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · intro hv
      choose c hc using hv
      refine ⟨e.symm (π • c), (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨e.symm c,
          trivial, by rw [map_smul]⟩, ?_⟩
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact hc i
  have e₁ : (L ⧸ (π • (⊤ : Submodule R L))) ≃ₗ[R] ((Fin ρ → R) ⧸ Submodule.pi Set.univ (fun _ : Fin
      ρ => (Ideal.span {π} : Ideal R))) :=
    Submodule.Quotient.equiv _ _ e hmap
  have e₂ := Submodule.quotientPi (fun _ : Fin ρ => (Ideal.span {π} : Ideal R))
  rw [e₁.length_eq, e₂.length_eq, Module.length_pi_of_fintype]
  have h1 : Module.length R (R ⧸ (Ideal.span {π} : Ideal R)) = 1 := by
    rw [Module.length_eq_one_iff, isSimpleModule_iff_quot_maximal]
    exact ⟨Ideal.span {π}, hπ, ⟨LinearEquiv.refl _ _⟩⟩
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem main [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) (r n : ℕ)
    (N'' : Submodule R ((Fin r → R) × (Fin n → R)))
    (_hN : (Ideal.span {π ^ 2} : Ideal R) • N'' ≤ (⊤ : Submodule R (Fin r → R)).prod ((Ideal.span
        {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))) :
    Module.length R (Submodule.torsion R (((Fin r → R) × (Fin n → R)) ⧸ N'')) + Module.finrank R
        N'' ≤
      Module.length R (Submodule.torsion R
        (↥((⊤ : Submodule R (Fin r → R)).prod ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n
            → R)))) ⧸
          ((Ideal.span {π ^ 2} : Ideal R) • N'').comap ((⊤ : Submodule R (Fin r → R)).prod
            ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))).subtype)) := by
  set F : Submodule R ((Fin r → R) × (Fin n → R)) :=
    (⊤ : Submodule R (Fin r → R)).prod ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))
        with hF
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπ2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hπ0
  have : NoZeroSMulDivisors R ((Fin r → R) × (Fin n → R)) := ⟨fun {c x} h => by
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have h1 : c • x.1 = 0 := congrArg Prod.fst h
      have h2 : c • x.2 = 0 := congrArg Prod.snd h
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hc
      · have := congrFun h2 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hc⟩
  have hNeq : (Ideal.span {π ^ 2} : Ideal R) • N'' = (π ^ 2) • N'' :=
      Submodule.ideal_span_singleton_smul _ _
  rw [hNeq] at _hN ⊢
  have hmemF : ∀ x : (Fin r → R) × (Fin n → R), π • x ∈ F := by
    intro x
    rw [hF, Submodule.mem_prod]
    refine ⟨trivial, ?_⟩
    change π • x.2 ∈ (Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R))
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) trivial
  set L' := sat N'' with hL'
  set L := F ⊓ L' with hL
  have hsat : sat ((π ^ 2) • N'') = L' := sat_smul_eq _ hπ2 _
  have hN''L' : N'' ≤ L' := le_sat N''
  have h1 : (π ^ 2) • N'' ≤ (π ^ 2) • L' := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hN''L' hy, rfl⟩
  have h2 : (π ^ 2) • L' ≤ L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    refine ⟨?_, L'.smul_mem _ hy⟩
    rw [pow_two, mul_smul]
    exact hmemF _
  have h3 : L ≤ L' := inf_le_right
  have hπL' : π • L' ≤ L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨hmemF _, L'.smul_mem _ hy⟩
  rw [length_torsion_quot F ((π ^ 2) • N''), hsat]
  rw [length_torsion_quot_top N'']
  rw [length_SQ_add ((π ^ 2) • N'') ((π ^ 2) • L') L h1 h2, length_SQ_smul _ hπ2 _ _]
  have hdrop : Module.length R (SQ (π • L') L') ≤ Module.length R (SQ ((π ^ 2) • L') L) := by
    let g₀ : ↥L' →ₗ[R] ↥L :=
      { toFun := fun y => ⟨π • (y : (Fin r → R) × (Fin n → R)), hπL'
          ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, y.2, rfl⟩)⟩
        map_add' := fun y z => by
          apply Subtype.ext
          change π • ((y : (Fin r → R) × (Fin n → R)) + z) = π • (y : (Fin r → R) × (Fin n → R)) +
              π • (z : (Fin r → R) × (Fin n → R))
          exact smul_add π _ _
        map_smul' := fun c y => by
          apply Subtype.ext
          change π • (c • (y : (Fin r → R) × (Fin n → R))) = c • (π • (y : (Fin r → R) × (Fin n →
              R)))
          exact smul_comm π c _ }
    have hg₀ : ∀ y : ↥L', ((g₀ y : ↥L) : (Fin r → R) × (Fin n → R)) = π • (y : (Fin r → R) × (Fin n
        → R)) := fun y => rfl
    let g : SQ (π • L') L' →ₗ[R] SQ ((π ^ 2) • L') L :=
      ((π • L').comap L'.subtype).mapQ (((π ^ 2) • L').comap L.subtype) g₀ (fun y hy => by
        simp only [Submodule.mem_comap, Submodule.subtype_apply, hg₀] at hy ⊢
        obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
        refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, hz, ?_⟩
        rw [← hzy, pow_two, mul_smul])
    apply Module.length_le_of_injective g
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, hg₀] at hx
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [pow_two, mul_smul] at hzx
    have hzx' : π • z = (x : (Fin r → R) × (Fin n → R)) := smul_right_injective _ hπ0 hzx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, hz, hzx'⟩)
  have : Module.Finite R ↥L' := Module.Finite.of_injective L'.subtype L'.injective_subtype
  have : Module.Free R ↥L' := Module.free_of_finite_type_torsion_free'
  have hmax : (Ideal.span {π} : Ideal R).IsMaximal := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact IsLocalRing.maximalIdeal.isMaximal R
  have hcomap : (π • L').comap L'.subtype = π • (⊤ : Submodule R ↥L') := by
    ext y
    simp only [Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro hy
      obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨z, hz⟩, trivial, Subtype.ext hzy⟩
    · intro hy
      obtain ⟨z, -, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, z.2, congrArg Subtype.val hzy⟩
  have hlen : Module.length R (SQ (π • L') L') = Module.finrank R ↥L' := by
    change Module.length R (↥L' ⧸ (π • L').comap L'.subtype) = _
    rw [hcomap]
    exact length_quot_smul_top_of_free π hmax
  have hrank : Module.finrank R ↥L' = Module.finrank R ↥N'' := by
    have h := Submodule.finrank_quotient_add_finrank (N''.comap L'.subtype)
    rw [show Module.finrank R (↥L' ⧸ N''.comap L'.subtype) = 0 from finrank_SQ_eq_zero N'' L'
        le_rfl, zero_add,
      (Submodule.comapSubtypeEquivOfLe hN''L').finrank_eq] at h
    exact h.symm
  calc Module.length R (SQ N'' L') + (Module.finrank R ↥N'' : ℕ∞)
      = Module.length R (SQ N'' L') + Module.length R (SQ (π • L') L') := by rw [hlen, hrank]
    _ ≤ Module.length R (SQ N'' L') + Module.length R (SQ ((π ^ 2) • L') L) := add_le_add le_rfl hdrop

end Main

end LatticeDrop

end DVRLatticeLength
end NOSProofs
end AbelianVarieties
end
section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.DVRLatticeLength
open Module

universe u

theorem IsDiscreteValuationRing.length_torsion_quotient_add_finrank_le_of_sq_smul_le_prod
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (π : R') (hπ : Irreducible π) (r n : ℕ)
    (N'' : Submodule R' ((Fin r → R') × (Fin n → R')))
    (hN : (Ideal.span {π ^ 2} : Ideal R') • N'' ≤ (⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span
        {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))) :
    Module.length R' (Submodule.torsion R' (((Fin r → R') × (Fin n → R')) ⧸ N'')) + Module.finrank
        R' N'' ≤
      Module.length R' (Submodule.torsion R'
        (↥((⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R'
            (Fin n → R')))) ⧸
          ((Ideal.span {π ^ 2} : Ideal R') • N'').comap ((⊤ : Submodule R' (Fin r → R')).prod
            ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))).subtype)) :=
  LatticeDrop.main π hπ r n N'' hN
end

end Src_DotTwoNeronPort303

section Src_DotTwoStacksPadicResultant

public noncomputable section

open Polynomial Filter Topology

namespace Stacks.Polynomial

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

private theorem map_map_eq_self_of_leftInverse {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (g : B →+* A) (h : ∀ a, g (f a) = a) (F : A[X]) : (F.map f).map g = F := by
  rw [Polynomial.map_map, show g.comp f = RingHom.id A from RingHom.ext h, Polynomial.map_id]

theorem exists_eval_eq_resultant_add_C {K : Type*} [Field K] (F S : K[X]) (m n : ℕ) :
    ∃ Q : K[X], ∀ c : K, Q.eval c = F.resultant (S + C c) m n := by
  refine ⟨(F.map C).resultant (S.map C + C X) m n, fun c => ?_⟩
  rw [← coe_evalRingHom, ← resultant_map_map]
  congr 1
  · exact map_map_eq_self_of_leftInverse _ _ (fun a => by simp) F
  · rw [Polynomial.map_add, map_C]
    congr 1
    · exact map_map_eq_self_of_leftInverse _ _ (fun a => by simp) S
    · simp

private theorem tendsto_pow_prime_atTop_nhds_zero :
    Tendsto (fun s : ℕ => (ℓ : ℚ_[ℓ]) ^ s) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

theorem tendsto_resultant_add_C_pow (F S : ℚ_[ℓ][X]) (m n : ℕ) :
    Tendsto (fun s : ℕ => F.resultant (S + C ((ℓ : ℚ_[ℓ]) ^ s)) m n) atTop
      (𝓝 (F.resultant S m n)) := by
  obtain ⟨Q, hQ⟩ := exists_eval_eq_resultant_add_C F S m n
  have := (Q.continuous.tendsto 0).comp tendsto_pow_prime_atTop_nhds_zero
  simp only [Function.comp_def, hQ] at this
  rwa [C_0, add_zero] at this

theorem finite_setOf_resultant_add_C_eq_zero {K : Type*} [Field K] (T S : K[X])
    (hT : T ≠ 0) : {c : K | T.resultant (S + C c) = 0}.Finite := by
  classical
  have key : ∀ c : {c : K | T.resultant (S + C c) = 0},
      ∃ q ∈ (UniqueFactorizationMonoid.normalizedFactors T).toFinset, q ∣ S + C (c : K) := by
    rintro ⟨c, hc⟩
    have hnc := ((resultant_eq_zero_iff).1 hc).2
    by_contra hno
    push Not at hno
    refine hnc (isCoprime_of_irreducible_dvd (fun h => hT h.1) fun z hz hzT hzS => ?_)
    obtain ⟨q, hq, hzq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hT hz hzT
    exact hno q (Multiset.mem_toFinset.2 hq) (hzq.symm.dvd.trans hzS)
  choose g hg hgd using key
  have hinj : Function.Injective g := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    by_contra hne
    have hne' : c - c' ≠ 0 := sub_ne_zero.2 fun e => hne (Subtype.ext e)
    have hd := dvd_sub (hgd ⟨c, hc⟩) (h ▸ hgd ⟨c', hc'⟩)
    rw [add_sub_add_left_eq_sub, ← C_sub] at hd
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor _
      (Multiset.mem_toFinset.1 (hg ⟨c, hc⟩))
    exact hirr.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.2 (Ne.isUnit hne')))
  exact Set.finite_coe_iff.1 (Finite.of_injective
    (β := (UniqueFactorizationMonoid.normalizedFactors T).toFinset)
    (fun c => ⟨g c, hg c⟩) fun a b h => hinj (congrArg Subtype.val h))

theorem eventually_resultant_add_C_pow_ne_zero (T S : ℚ_[ℓ][X]) (hT : T ≠ 0) :
    ∀ᶠ s : ℕ in atTop, T.resultant (S + C ((ℓ : ℚ_[ℓ]) ^ s)) ≠ 0 := by
  classical
  have hfin := (finite_setOf_resultant_add_C_eq_zero T S hT).preimage
    (f := fun s : ℕ => (ℓ : ℚ_[ℓ]) ^ s) fun a _ b _ h =>
      Nat.pow_right_injective hℓ.out.two_le (Nat.cast_injective (by exact_mod_cast h))
  rw [← Nat.cofinite_eq_atTop]
  exact hfin.eventually_cofinite_notMem

theorem resultant_C_mul_add_C {K : Type*} [Field K] (Q : K[X]) (hQ : Q.Monic) (a c : K) :
    Q.resultant (C a * Q + C c) Q.natDegree Q.natDegree = c ^ Q.natDegree := by
  rw [resultant_comm, show C a * Q + C c = C c + Q * C a by ring,
    resultant_add_mul_left _ _ _ _ _ (by simp) le_rfl, resultant_C_left, hQ.coeff_natDegree,
    one_pow, mul_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem resultant_mul_left' {K : Type*} [Field K] (F G S : K[X]) (hF : F ≠ 0) (hG : G ≠ 0) :
    (F * G).resultant S = F.resultant S * G.resultant S := by
  rw [natDegree_mul hF hG, resultant_mul_left _ _ _ _ le_rfl]

theorem exists_norm_pow_mul_coeff_le_one (Q : ℚ_[ℓ][X]) :
    ∃ k : ℕ, ∀ j, ‖(ℓ : ℚ_[ℓ]) ^ k * Q.coeff j‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖)
    (by exact_mod_cast hℓ.out.one_lt : (1 : ℝ) < ℓ)
  refine ⟨k, fun j => ?_⟩
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos (by exact_mod_cast hℓ.out.pos) k
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_inv_mul, div_le_one hpos]
  by_cases hj : j ≤ Q.natDegree
  · refine le_trans ?_ hk.le
    exact Finset.single_le_sum (f := fun j => ‖Q.coeff j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), norm_zero]
    exact hpos.le

theorem dvd_of_norm_resultant_eq (χ P D Q : ℚ_[ℓ][X]) (hχ : χ.Monic) (hD : D ≠ 0)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hQχ : Q ∣ χ)
    (H : ∀ S : ℚ_[ℓ][X], (∀ k, ‖S.coeff k‖ ≤ 1) → (D * χ).resultant S ≠ 0 →
      ‖P.resultant S‖ = ‖χ.resultant S‖) : Q ∣ P := by
  obtain ⟨χ', rfl⟩ := hQχ
  have hnχ : (Q * χ').natDegree = Q.natDegree + χ'.natDegree :=
    hQm.natDegree_mul (hQm.of_mul_monic_left hχ)
  by_contra hQP
  obtain ⟨k, hk⟩ := exists_norm_pow_mul_coeff_le_one Q
  set S := C ((ℓ : ℚ_[ℓ]) ^ k) * Q with hS
  have hℓ0 : (ℓ : ℚ_[ℓ]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.out.ne_zero)
  have hSdeg : S.natDegree = Q.natDegree := natDegree_C_mul hℓ0
  have hSs : ∀ s : ℕ, (S + C ((ℓ : ℚ_[ℓ]) ^ s)).natDegree = Q.natDegree := fun s => by
    rw [natDegree_add_C, hSdeg]
  have hint : ∀ s : ℕ, ∀ j, ‖(S + C ((ℓ : ℚ_[ℓ]) ^ s)).coeff j‖ ≤ 1 := fun s j => by
    rw [coeff_add, coeff_C, hS, coeff_C_mul]
    refine (Padic.nonarchimedean _ _).trans (max_le (hk j) ?_)
    split_ifs
    · rw [norm_pow, Padic.norm_p]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hℓ.out.one_le))
    · simp
  have hcop : IsCoprime P S := by
    have h1 : IsCoprime Q P := (hQi.coprime_iff_not_dvd).2 hQP
    have h2 : IsCoprime P (C ((ℓ : ℚ_[ℓ]) ^ k)) :=
      ⟨0, C ((ℓ : ℚ_[ℓ]) ^ k)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hℓ0, C_1]⟩
    exact h2.mul_right h1.symm
  have hR : Tendsto (fun s : ℕ => (Q * χ').resultant (S + C ((ℓ : ℚ_[ℓ]) ^ s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℕ => ((ℓ : ℚ_[ℓ]) ^ s) ^ Q.natDegree) atTop (𝓝 0) := by
      have := (tendsto_pow_prime_atTop_nhds_zero (ℓ := ℓ)).pow Q.natDegree
      rwa [zero_pow hQi.natDegree_pos.ne'] at this
    have := h1.mul (tendsto_resultant_add_C_pow χ' S χ'.natDegree Q.natDegree)
    rw [zero_mul] at this
    refine this.congr fun s => ?_
    rw [hnχ, hSs, resultant_mul_left _ _ _ _ (hSs s).le, hS, resultant_C_mul_add_C Q hQm]
  have hev := (eventually_resultant_add_C_pow_ne_zero (D * (Q * χ')) S
    (mul_ne_zero hD hχ.ne_zero)).mono fun s hs => H _ (hint s) hs
  have hlim : Tendsto (fun s : ℕ => ‖P.resultant (S + C ((ℓ : ℚ_[ℓ]) ^ s))‖) atTop (𝓝 0) := by
    refine (hR.norm.congr' (hev.mono fun s hs => hs.symm)).trans ?_
    simp
  have hL' : Tendsto (fun s : ℕ => ‖P.resultant (S + C ((ℓ : ℚ_[ℓ]) ^ s))‖) atTop
      (𝓝 ‖P.resultant S‖) := by
    rw [hSdeg]
    exact (tendsto_resultant_add_C_pow P S P.natDegree Q.natDegree).norm.congr fun s => by
      rw [hSs]
  exact resultant_ne_zero P S hcop (norm_eq_zero.1 (tendsto_nhds_unique hL' hlim))

theorem eq_of_norm_resultant_eq (χ P D : ℚ_[ℓ][X]) (hχ : χ.Monic) (hP : P.Monic)
    (hdeg : P.natDegree = χ.natDegree) (hD : D ≠ 0)
    (H : ∀ S : ℚ_[ℓ][X], (∀ k, ‖S.coeff k‖ ≤ 1) → (D * χ).resultant S ≠ 0 →
      ‖P.resultant S‖ = ‖χ.resultant S‖) : P = χ := by
  induction hn : χ.natDegree using Nat.strong_induction_on generalizing χ P D with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [eq_one_of_monic_natDegree_zero hχ hn, eq_one_of_monic_natDegree_zero hP (hdeg.trans hn)]
  obtain ⟨Q, hQm, hQi, hQχ⟩ := exists_monic_irreducible_factor χ
    (fun hu => by rw [natDegree_eq_zero_of_isUnit hu] at hn; omega)
  have hQP := dvd_of_norm_resultant_eq χ P D Q hχ hD hQm hQi hQχ H
  obtain ⟨χ', rfl⟩ := hQχ
  have hχ' : χ'.Monic := hQm.of_mul_monic_left hχ
  have hdQ : 0 < Q.natDegree := hQi.natDegree_pos
  have hnχ : (Q * χ').natDegree = Q.natDegree + χ'.natDegree := hQm.natDegree_mul hχ'
  obtain ⟨P', rfl⟩ := hQP
  have hP' : P'.Monic := hQm.of_mul_monic_left hP
  have hnP : (Q * P').natDegree = Q.natDegree + P'.natDegree := hQm.natDegree_mul hP'
  have hdeg' : P'.natDegree = χ'.natDegree := by omega
  rw [ih χ'.natDegree (by omega) χ' P' (D * Q) hχ' hP' hdeg' (mul_ne_zero hD hQm.ne_zero)
    (fun S hS hres => ?_) rfl]
  have hres' : (D * (Q * χ')).resultant S ≠ 0 := by rwa [← mul_assoc]
  have h := H S hS hres'
  rw [resultant_mul_left' _ _ _ hQm.ne_zero hP'.ne_zero,
    resultant_mul_left' _ _ _ hQm.ne_zero hχ'.ne_zero, norm_mul, norm_mul] at h
  have hQS : Q.resultant S ≠ 0 := by
    intro h0
    apply hres'
    rw [resultant_mul_left' _ _ _ hD (mul_ne_zero hQm.ne_zero hχ'.ne_zero),
      resultant_mul_left' _ _ _ hQm.ne_zero hχ'.ne_zero, h0, zero_mul, mul_zero]
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hQS) h

theorem exists_intPoly_map_toZModPow_eq (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ) (S : ℤ_[ℓ][X])
    (N : ℕ) : ∃ R : ℤ[X], R.natDegree = S.natDegree ∧ ¬ (p : ℤ) ∣ R.coeff 0 ∧
      (R.map (Int.castRingHom ℤ_[ℓ])).map (PadicInt.toZModPow N) =
        S.map (PadicInt.toZModPow N) := by
  classical
  set d := S.natDegree
  let a : ℕ → ℤ := fun k => ((PadicInt.toZModPow N (S.coeff k)).val : ℤ)
  have hℓN : ¬ (p : ℤ) ∣ (ℓ : ℤ) ^ N := by
    intro h
    have h' : p ∣ ℓ ^ N := by exact_mod_cast h
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ.out).1 (hp.dvd_of_dvd_pow h'))
  let e : ℕ → ℤ := fun k =>
    if k = 0 then (if (p : ℤ) ∣ a 0 then 1 else 0) else if k = d ∧ a d = 0 then 1 else 0
  let b : ℕ → ℤ := fun k => a k + (ℓ : ℤ) ^ N * e k
  have hb : ∀ k, ((b k : ℤ) : ZMod (ℓ ^ N)) = ((a k : ℤ) : ZMod (ℓ ^ N)) := fun k => by
    have hz : (((ℓ : ℤ) ^ N : ℤ) : ZMod (ℓ ^ N)) = 0 := by
      push_cast
      exact_mod_cast ZMod.natCast_self (ℓ ^ N)
    simp only [b, Int.cast_add, Int.cast_mul, hz, zero_mul, add_zero]
  have hb0 : ¬ (p : ℤ) ∣ b 0 := by
    by_cases h : (p : ℤ) ∣ a 0
    · intro h'
      simp only [b, e, ite_true, ite_eq_left h, mul_one] at h'
      exact hℓN ((Int.dvd_add_right h).1 h')
    · simp [b, e, h]
  have hbd : b d ≠ 0 := by
    by_cases hd : d = 0
    · intro h0
      apply hb0
      rw [← hd, h0]
      exact dvd_zero _
    · by_cases h : a d = 0
      · simp only [b, e, ite_eq_right hd, h, and_self, ite_true, mul_one, zero_add]
        exact pow_ne_zero _ (by exact_mod_cast hℓ.out.ne_zero)
      · simp [b, e, hd, h]
  let R : ℤ[X] := ∑ k ∈ Finset.range (d + 1), monomial k (b k)
  have hRc : ∀ j, R.coeff j = if j ≤ d then b j else 0 := fun j => by
    simp only [R, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_iff]
  have hRdeg : R.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_) ?_
    · rw [hRc, ite_eq_right (not_le.2 hj)]
    · exact le_natDegree_of_ne_zero (by rwa [hRc, ite_eq_left le_rfl])
  refine ⟨R, hRdeg, by rwa [hRc, ite_eq_left (Nat.zero_le _)], ?_⟩
  ext j
  rw [coeff_map, coeff_map, coeff_map, hRc]
  split_ifs with hj
  · rw [eq_intCast, map_intCast, hb]
    simp [a]
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj)]
    simp

theorem continuous_resultant_sum_C_mul_X_pow {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (F : K[X]) (m n : ℕ) :
    Continuous fun c : Fin (n + 1) → K =>
      F.resultant (∑ k : Fin (n + 1), C (c k) * X ^ (k : ℕ)) m n := by
  refine (MvPolynomial.continuous_eval ((F.map MvPolynomial.C).resultant
    (∑ k : Fin (n + 1), C (MvPolynomial.X k) * X ^ (k : ℕ)) m n)).congr fun c => ?_
  rw [← resultant_map_map]
  congr 1
  · exact map_map_eq_self_of_leftInverse _ _ (fun a => by simp) F
  · simp [Polynomial.map_sum]

theorem sum_fin_C_coeff_mul_X_pow {R : Type*} [Semiring R] (S : R[X]) {n : ℕ}
    (hS : S.natDegree ≤ n) : ∑ k : Fin (n + 1), C (S.coeff k) * X ^ (k : ℕ) = S := by
  conv_rhs => rw [S.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hS)]
  exact Fin.sum_univ_eq_sum_range (fun k => C (S.coeff k) * X ^ k) (n + 1)

theorem norm_resultant_eq_of_intPoly (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ) (P T Q : ℚ_[ℓ][X])
    (H : ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 → Q.resultant (R.map (Int.castRingHom ℚ_[ℓ])) ≠ 0 →
      ‖P.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖ = ‖T.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖)
    (S : ℤ_[ℓ][X]) (hS : Q.resultant (S.map PadicInt.Coe.ringHom) ≠ 0) :
    ‖P.resultant (S.map PadicInt.Coe.ringHom)‖ = ‖T.resultant (S.map PadicInt.Coe.ringHom)‖ := by
  set n := S.natDegree
  choose R hRdeg hR0 hRS using fun N : ℕ => exists_intPoly_map_toZModPow_eq p hp hpℓ S N
  set S' := S.map PadicInt.Coe.ringHom
  have hS'deg : S'.natDegree = n := natDegree_map_eq_of_injective Subtype.val_injective S
  set R' : ℕ → ℚ_[ℓ][X] := fun N => (R N).map (Int.castRingHom ℚ_[ℓ])
  have hR'deg : ∀ N, (R' N).natDegree = n := fun N =>
    (natDegree_map_eq_of_injective (RingHom.injective_int _) _).trans (hRdeg N)

  have hconv : Tendsto (fun N => fun k : Fin (n + 1) => (R' N).coeff k) atTop
      (𝓝 fun k : Fin (n + 1) => S'.coeff k) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (g := fun N => ‖(ℓ : ℚ_[ℓ]) ^ N‖) (by
        simpa only [norm_zero] using (tendsto_pow_prime_atTop_nhds_zero (ℓ := ℓ)).norm)
    have hc := congrArg (fun F => F.coeff k) (hRS N)
    simp only [coeff_map] at hc
    have hmem : (Int.castRingHom ℤ_[ℓ] ((R N).coeff k) - S.coeff k) ∈
        RingHom.ker (PadicInt.toZModPow (p := ℓ) N) := by
      rw [RingHom.mem_ker, map_sub, hc, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    have : (R' N).coeff k - S'.coeff k = ((ℓ : ℚ_[ℓ]) ^ N) * PadicInt.Coe.ringHom y := by
      have := congrArg PadicInt.Coe.ringHom hy
      simp only [map_sub, map_mul, map_pow, map_natCast, eq_intCast, map_intCast] at this
      simp only [R', S', coeff_map, eq_intCast]
      exact this
    rw [this, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact (PadicInt.norm_coe y).trans_le (PadicInt.norm_le_one y)
  have hlim : ∀ F : ℚ_[ℓ][X], Tendsto (fun N => F.resultant (R' N)) atTop
      (𝓝 (F.resultant S')) := fun F => by
    have := ((continuous_resultant_sum_C_mul_X_pow F F.natDegree n).tendsto _).comp hconv
    simp only [Function.comp_def] at this
    rw [sum_fin_C_coeff_mul_X_pow S' hS'deg.le] at this
    rw [hS'deg]
    exact this.congr fun N => by rw [sum_fin_C_coeff_mul_X_pow _ (hR'deg N).le, hR'deg N]
  have hev : ∀ᶠ N in atTop, Q.resultant (R' N) ≠ 0 :=
    (hlim Q).eventually (isOpen_ne.mem_nhds hS)
  exact tendsto_nhds_unique ((hlim P).norm.congr' (hev.mono fun N hN => H (R N) (hR0 N) hN))
    (hlim T).norm

theorem eq_of_norm_resultant_intPoly_eq (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (χ P D : ℚ_[ℓ][X]) (hχ : χ.Monic) (hP : P.Monic) (hdeg : P.natDegree = χ.natDegree)
    (hD : D ≠ 0)
    (H : ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 →
      (D * χ).resultant (R.map (Int.castRingHom ℚ_[ℓ])) ≠ 0 →
      ‖P.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖ =
        ‖χ.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖) :
    P = χ := by
  refine eq_of_norm_resultant_eq χ P D hχ hP hdeg hD fun S hS hres => ?_
  obtain ⟨S', rfl⟩ : S ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := ℓ)) :=
    (lifts_iff_coeff_lifts S).2 fun k => ⟨⟨S.coeff k, hS k⟩, rfl⟩
  exact norm_resultant_eq_of_intPoly p hp hpℓ P χ (D * χ) H S' hres

end Stacks.Polynomial

end

end Src_DotTwoStacksPadicResultant
