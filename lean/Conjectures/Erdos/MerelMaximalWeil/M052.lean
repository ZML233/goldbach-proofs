import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.CategoryTheory.Reassoc
import Mathlib.Tactic.Choose
import Mathlib.Topology.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Irreducible
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Conjectures.Erdos.MerelMaximalWeil.M002
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M047
import Conjectures.Erdos.MerelMaximalWeil.M049

section Src_DotTwoChevalleyPort026

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_exists_mem_and_mem_and_radical_span_singleton_isPrime

universe u v

open MvPolynomial

namespace P2mIrredHyp

open AlgebraicCurves.Foundations.FieldTheory.Proofs
open IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent.P2mFieldBertini
  (isSeparable_transport)

theorem sub_mem_span_of_algHom {R : Type*} [CommRing R] {σ : Type*}
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (p : MvPolynomial σ R) :
    p - φ p ∈ Ideal.span (Set.range fun i : σ => (X i - φ (X i) : MvPolynomial σ R)) := by
  set I := Ideal.span (Set.range fun i : σ => (X i - φ (X i) : MvPolynomial σ R))
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : φ (C a) = C a := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [this, sub_self]; exact I.zero_mem
  | add p q hp hq =>
    have : p + q - φ (p + q) = (p - φ p) + (q - φ q) := by rw [map_add]; ring
    rw [this]; exact I.add_mem hp hq
  | mul_X p i hp =>
    have : p * X i - φ (p * X i) = (p - φ p) * X i + φ p * (X i - φ (X i)) := by
      rw [map_mul]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩))

theorem mem_span_X_sub_C_of_aeval_eq_zero {R : Type*} [CommRing R] {σ : Type*} (a : σ → R)
    {p : MvPolynomial σ R} (hp : MvPolynomial.aeval a p = 0) :
    p ∈ Ideal.span (Set.range fun i : σ => (X i - C (a i) : MvPolynomial σ R)) := by
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval fun i => C (a i)
  have hφX : ∀ i, φ (X i) = C (a i) :=
    fun i => MvPolynomial.aeval_X (R := R) (fun j => C (a j)) i
  have hφ : ∀ q : MvPolynomial σ R, φ q = C (MvPolynomial.aeval a q) := by
    intro q
    have h1 : φ = (IsScalarTower.toAlgHom R R (MvPolynomial σ R)).comp (MvPolynomial.aeval a) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ]
    rw [h1]; rfl
  have hmem := sub_mem_span_of_algHom φ p
  simp only [hφX] at hmem
  rwa [hφ p, hp, map_zero, sub_zero] at hmem

theorem exists_sub_algebraMap_mem (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] (t : A) :
    ∃ c : k, t - algebraMap k A c ∈ m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) := inferInstance
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)).2
    (Ideal.Quotient.mk m t)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq, ← hc, ← Ideal.Quotient.mkₐ_eq_mk k, AlgHom.commutes]

theorem mem_bot_of_isSeparable (k : Type u) [Field k] [IsAlgClosed k] {K : Type*} [Field K]
    [Algebra k K] (θ : K) (hθ : IsSeparable k θ) : θ ∈ (⊥ : IntermediateField k K) := by
  have hint : IsIntegral k θ := hθ.isIntegral
  have h1 : (minpoly k θ).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  have h2 : θ ∈ (algebraMap k K).range := minpoly.mem_range_of_degree_eq_one k θ h1
  exact IntermediateField.mem_bot.mpr h2

theorem fg_top_fractionRing (k : Type u) [Field k] (B : Type*) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] :
    (⊤ : IntermediateField k (FractionRing B)).FG := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := B)
  let ι : B →ₐ[k] FractionRing B := IsScalarTower.toAlgHom k B (FractionRing B)
  refine ⟨S.image ι, ?_⟩
  rw [eq_top_iff]
  intro z _
  have hB : ∀ b : B, ι b ∈ IntermediateField.adjoin k (↑(S.image ι) : Set (FractionRing B)) := by
    intro b
    have hb : b ∈ Algebra.adjoin k (S : Set B) := hS ▸ Algebra.mem_top
    have h1 : ι b ∈ (Algebra.adjoin k (S : Set B)).map ι := ⟨b, hb, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    have h2 : (ι '' (S : Set B)) = ↑(S.image ι) := Finset.coe_image.symm
    rw [h2] at h1
    exact IntermediateField.algebra_adjoin_le_adjoin k _ h1
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  exact div_mem (hB p) (hB q)

theorem adjoin_algebra_adjoin (k : Type u) [Field k] {L : Type*} [Field L] [Algebra k L]
    (S : Set L) :
    IntermediateField.adjoin k (↑(Algebra.adjoin k S) : Set L) = IntermediateField.adjoin k S := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    exact IntermediateField.algebra_adjoin_le_adjoin k S
  · exact IntermediateField.adjoin.mono k _ _ Algebra.subset_adjoin

theorem transcendental_add_mul {S L : Type*} [CommRing S] [IsDomain S] [Field L] [Algebra S L]
    {v : L} (hv : Transcendental S v) (c d : S) (hd : algebraMap S L d ≠ 0) :
    Transcendental S (algebraMap S L c + v * algebraMap S L d) := by
  intro halg
  apply hv
  have h1 : IsAlgebraic S (v * algebraMap S L d) := by
    have := halg.sub (isAlgebraic_algebraMap c)
    simpa using this
  have h2 : IsAlgebraic S (algebraMap S L d * v) := by rwa [mul_comm] at h1
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hd) (isAlgebraic_algebraMap d) h2

theorem two_le_height_of_mem_of_mem (k : Type u) [Field k] {σ : Type*}
    {i j : σ} (hij : i ≠ j) (a b : k) (q : Ideal (MvPolynomial σ k)) [q.IsPrime]
    (hi : (X i - C a : MvPolynomial σ k) ∈ q) (hj : (X j - C b : MvPolynomial σ k) ∈ q) :
    (2 : ℕ∞) ≤ q.height := by
  classical
  let v₁ : σ → MvPolynomial σ k := fun l => if l = i then C a else X l
  let v₂ : σ → MvPolynomial σ k := fun l => if l = i then C a else if l = j then C b else X l
  let φ₁ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := MvPolynomial.aeval v₁
  let φ₂ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := MvPolynomial.aeval v₂
  have hφ₁X : ∀ l, φ₁ (X l) = v₁ l :=
    fun l => MvPolynomial.aeval_X (R := k) v₁ l
  have hφ₂X : ∀ l, φ₂ (X l) = v₂ l :=
    fun l => MvPolynomial.aeval_X (R := k) v₂ l
  let P₁ : Ideal (MvPolynomial σ k) := RingHom.ker φ₁.toRingHom
  let P₂ : Ideal (MvPolynomial σ k) := RingHom.ker φ₂.toRingHom
  have hP₁ : P₁.IsPrime := RingHom.ker_isPrime _
  have hP₂ : P₂.IsPrime := RingHom.ker_isPrime _
  have hcomp : φ₂.comp φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, hφ₁X, v₁]
    split_ifs with h
    · subst h
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, hφ₂X]
      simp [v₂]
    · rfl
  have h12 : P₁ ≤ P₂ := by
    intro p hp
    change φ₂ p = 0
    have hp' : φ₁ p = 0 := hp
    rw [← hcomp, AlgHom.comp_apply, hp', map_zero]
  have hne1 : (X i - C a : MvPolynomial σ k) ≠ 0 := by
    intro h
    have hEval := congrArg (MvPolynomial.eval fun _ => a + 1) h
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, add_sub_cancel_left, map_zero] at hEval
    exact one_ne_zero hEval
  have hmem1 : (X i - C a : MvPolynomial σ k) ∈ P₁ := by
    change φ₁ (X i - C a) = 0
    rw [map_sub, hφ₁X]
    simp [v₁, φ₁]
  have hbot : (⊥ : Ideal (MvPolynomial σ k)) < P₁ :=
    bot_lt_iff_ne_bot.mpr fun h => hne1 (by simpa [h] using hmem1)
  have hmem2 : (X j - C b : MvPolynomial σ k) ∈ P₂ := by
    change φ₂ (X j - C b) = 0
    rw [map_sub, hφ₂X]
    simp [v₂, φ₂, hij.symm]
  have hnmem2 : (X j - C b : MvPolynomial σ k) ∉ P₁ := by
    intro h
    change φ₁ (X j - C b) = 0 at h
    rw [map_sub, hφ₁X] at h
    simp only [v₁, ite_eq_right hij.symm] at h
    have hne : (X j - C b : MvPolynomial σ k) ≠ 0 := by
      intro h'
      have hEval := congrArg (MvPolynomial.eval fun _ => b + 1) h'
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, add_sub_cancel_left, map_zero] at hEval
      exact one_ne_zero hEval
    apply hne
    simpa [φ₁] using h
  have hlt : P₁ < P₂ := lt_of_le_of_ne h12 fun h => hnmem2 (h ▸ hmem2)
  have hP₂q : P₂ ≤ q := by
    intro p hp
    have hp' : φ₂ p = 0 := hp
    have hmem := sub_mem_span_of_algHom φ₂ p
    rw [hp', sub_zero] at hmem
    refine (Ideal.span_le.mpr ?_) hmem
    rintro _ ⟨l, rfl⟩
    simp only [hφ₂X, v₂]
    split_ifs with h1 h2
    · subst h1; exact hi
    · subst h2; exact hj
    · rw [sub_self]
      exact q.zero_mem
  have : (⊥ : Ideal (MvPolynomial σ k)).IsPrime := Ideal.isPrime_bot
  have h1 : (⊥ : Ideal (MvPolynomial σ k)).height + 1 ≤ P₁.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h2 : P₁.height + 1 ≤ P₂.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h3 : P₂.height ≤ q.height := Ideal.height_mono hP₂q
  rw [Ideal.height_bot, zero_add] at h1
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ P₁.height + 1 := by gcongr
    _ ≤ P₂.height := h2
    _ ≤ q.height := h3

theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro q1 q2 hlt
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  obtain ⟨y, hy2, hy1⟩ := IsConcreteLE.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
  exact Ideal.under_lt_under_of_integral_mem_sdiff
    ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
    (Algebra.IsIntegral.isIntegral y)

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_cast

theorem exists_noether_two_le (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A) :
    ∃ s : ℕ, ∃ g : MvPolynomial (Fin s) k →ₐ[k] A, Function.Injective g ∧ g.Finite ∧ 2 ≤ s := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  refine ⟨s, g, hinj, hfin, ?_⟩
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  have h1 : ringKrullDim A ≤ s := by
    rw [← ringKrullDim_mvPolynomial_fin k s]
    exact ringKrullDim_le_of_isIntegral (R := MvPolynomial (Fin s) k) (S := A)
  have h2 : (2 : WithBot ℕ∞) ≤ s := hA.trans h1
  exact_mod_cast h2

section AvoidMinimalPrimes

variable (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem not_mem_of_mem_minimalPrimes {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hg : Function.Injective g) (hfin : g.Finite) {i j : Fin s} (hij : i ≠ j) (a a' b b' : k)
    (Q : Ideal A)
    (hQ : Q ∈ (Ideal.span {(g (X i) - algebraMap k A a) * (g (X i) - algebraMap k A
      a')}).minimalPrimes) :
    (g (X j) - algebraMap k A b) * (g (X j) - algebraMap k A b') ∉ Q := by
  classical
  have hQp : Q.IsPrime := hQ.1.1
  intro hmem
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hQh : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  let q : Ideal (MvPolynomial (Fin s) k) := Q.under (MvPolynomial (Fin s) k)
  have hqh : q.height ≤ 1 := by
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q Q
    calc q.height ≤ q.height + _ := le_self_add
      _ = Q.height := h.symm
      _ ≤ 1 := hQh
  have hmemq : ∀ (l : Fin s) (c : k), g (X l) - algebraMap k A c ∈ Q →
      (X l - C c : MvPolynomial (Fin s) k) ∈ q := by
    intro l c h
    change g.toRingHom (X l - C c) ∈ Q
    simpa [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] using h
  have hf₀ : (g (X i) - algebraMap k A a) * (g (X i) - algebraMap k A a') ∈ Q :=
    hQ.1.2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ : k, g (X i) - algebraMap k A γ ∈ Q := by
    rcases hQp.mem_or_mem hf₀ with h | h
    exacts [⟨a, h⟩, ⟨a', h⟩]
  obtain ⟨γ₂, hγ₂⟩ : ∃ γ : k, g (X j) - algebraMap k A γ ∈ Q := by
    rcases hQp.mem_or_mem hmem with h | h
    exacts [⟨b, h⟩, ⟨b', h⟩]
  have h2 : (2 : ℕ∞) ≤ q.height :=
    two_le_height_of_mem_of_mem k hij γ₁ γ₂ q (hmemq i γ₁ hγ₁) (hmemq j γ₂ hγ₂)
  have : (2 : ℕ∞) ≤ 1 := h2.trans hqh
  exact absurd this (by decide)

end AvoidMinimalPrimes

section Fields

variable (k : Type u) [Field k] [IsAlgClosed k] (A' : Type v) [CommRing A'] [IsDomain A']
  [Algebra k A'] [Algebra.FiniteType k A'] (u w : A')


noncomputable def rhoVec : Fin 3 → (MvPolynomial (Fin 2) A') := ![C u * X 0 + C w * X 1, X 0, X 1]

noncomputable def rho : (MvPolynomial (Fin 3) k) →ₐ[k] (MvPolynomial (Fin 2) A') := MvPolynomial.aeval (rhoVec A' u w)

theorem exists_ne_zero_forall_fibre
    (huw : AlgebraicIndependent k ![algebraMap A' (FractionRing A') u, algebraMap A' (FractionRing A') w]) :
    ∃ r : (MvPolynomial (Fin 3) k), r ≠ 0 ∧ ∀ n : Ideal (MvPolynomial (Fin 3) k), n.IsMaximal → r ∉ n →
      n.map (rho k A' u w).toRingHom = ⊤ ∨ (n.map (rho k A' u w).toRingHom).radical.IsPrime := by
  classical
  set U : (FractionRing A') := algebraMap A' (FractionRing A') u with hU
  set W : (FractionRing A') := algebraMap A' (FractionRing A') w with hW
  let uvK : Fin 2 → (FractionRing A') := ![U, W]
  have huvK : AlgebraicIndependent k uvK := huw
  let xΩ : Fin 2 → (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) := fun i => algebraMap (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (X i)
  have hxdef : ∀ i, xΩ i = algebraMap (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (X i) := fun _ => rfl
  set UΩ : (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) := algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) U with hUΩ
  set WΩ : (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) := algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) W with hWΩ
  have hxΩ : AlgebraicIndependent (FractionRing A') xΩ :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) (FractionRing A')).map'
      (f := IsScalarTower.toAlgHom (FractionRing A') (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) (IsFractionRing.injective (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))))
  have hbase : AlgebraicIndependent k (Sum.elim xΩ (algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) ∘ uvK)) :=
    huvK.sumElim_comp hxΩ
  let b₃ : Fin 3 → (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) := Fin.snoc xΩ UΩ
  let ι₃ : Fin 3 → Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
  have hι₃ : Function.Injective ι₃ := by decide
  have hb₃eq : Sum.elim xΩ (algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) ∘ uvK) ∘ ι₃ = b₃ := by
    funext i
    fin_cases i <;> simp [ι₃, b₃, uvK, Fin.snoc, hUΩ]
  have hb₃ : AlgebraicIndependent k b₃ := hb₃eq ▸ hbase.comp ι₃ hι₃
  have hrange : Sum.elim xΩ (algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) ∘ uvK) '' Set.range ι₃ = Set.range b₃ := by
    rw [← Set.range_comp, hb₃eq]
  have hW_tr : Transcendental (Algebra.adjoin k (Set.range b₃)) WΩ := by
    have h := hbase.transcendental_adjoin (s := Set.range ι₃) (i := Sum.inr 1)
      (by rintro ⟨j, hj⟩; fin_cases j <;> simp [ι₃] at hj)
    rw [hrange] at h
    simpa [uvK, hWΩ] using h
  set S := Algebra.adjoin k (Set.range b₃) with hS
  have hx0S : xΩ 0 ∈ S := Algebra.subset_adjoin ⟨0, by simp [b₃]⟩
  have hx1S : xΩ 1 ∈ S := Algebra.subset_adjoin ⟨1, by simp [b₃, Fin.snoc]⟩
  have h2last : (2 : Fin 3) = Fin.last 2 := rfl
  have hb₃2 : b₃ 2 = UΩ := by simp only [b₃, h2last, Fin.snoc_last]
  have hb₃0 : b₃ 0 = xΩ 0 := by simp [b₃]
  have hb₃1 : b₃ 1 = xΩ 1 := by simp [b₃, Fin.snoc]
  have hUS : UΩ ∈ S := Algebra.subset_adjoin ⟨2, hb₃2⟩
  have hx1ne : xΩ 1 ≠ 0 := hxΩ.ne_zero 1
  have hξ_tr : Transcendental S (UΩ * xΩ 0 + WΩ * xΩ 1) := by
    have h := transcendental_add_mul hW_tr ⟨UΩ * xΩ 0, S.mul_mem hUS hx0S⟩ ⟨xΩ 1, hx1S⟩
      (by simpa using hx1ne)
    simpa using h
  have hopt : AlgebraicIndependent k (fun o : Option (Fin 3) => o.elim (UΩ * xΩ 0 + WΩ * xΩ 1) b₃)
    :=
    AlgebraicIndependent.option_iff.mpr ⟨hb₃, hξ_tr⟩
  let cK : Fin 2 → k := ![1, 0]
  have hξ_eq : (∑ i, algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (uvK i) * xΩ i) = UΩ * xΩ 0 + WΩ * xΩ 1 := by
    simp [Fin.sum_univ_two, uvK, hUΩ, hWΩ]
  have hδ_eq : algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (∑ i, cK i • uvK i) = UΩ := by
    simp [Fin.sum_univ_two, uvK, cK, hUΩ]
  have hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc xΩ (∑ i, algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (uvK i) * xΩ i))
        (algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (∑ i, cK i • uvK i))) := by
    rw [hξ_eq, hδ_eq]
    refine (algebraicIndependent_equiv' (R := k) (finSuccEquiv' (2 : Fin 4))
      (f := fun o : Option (Fin 3) => o.elim (UΩ * xΩ 0 + WΩ * xΩ 1) b₃)
      (g := Fin.snoc (Fin.snoc xΩ (UΩ * xΩ 0 + WΩ * xΩ 1)) UΩ) ?_).mpr hopt
    funext i
    fin_cases i
    · have : finSuccEquiv' (2 : Fin 4) 0 = some 0 := by decide
      simp [this, b₃, Fin.snoc]
    · have : finSuccEquiv' (2 : Fin 4) 1 = some 1 := by decide
      simp [this, b₃, Fin.snoc]
    · have : finSuccEquiv' (2 : Fin 4) 2 = none := by decide
      simp [this, Fin.snoc]
    · change ((finSuccEquiv' (2 : Fin 4)) (Fin.last 3)).elim (UΩ * xΩ 0 + WΩ * xΩ 1) b₃ =
        (Fin.snoc (α := fun _ => (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) (Fin.snoc (α := fun _ => (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) xΩ (UΩ * xΩ 0 + WΩ * xΩ 1)) UΩ
          (Fin.last 3) : (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))))
      have : finSuccEquiv' (2 : Fin 4) (Fin.last 3) = some 2 := by decide
      rw [this, Fin.snoc_last]
      exact hb₃2
  set ξ' : (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) := UΩ * xΩ 0 + WΩ * xΩ 1 with hξ'
  let g_C : (MvPolynomial (Fin 2) A') →ₐ[k] (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) := (MvPolynomial.aeval (R := A') xΩ).restrictScalars k
  have hgCX : ∀ i, g_C (X i) = xΩ i :=
    fun i => MvPolynomial.aeval_X (R := A') xΩ i
  have hgCC : ∀ a : A', g_C (C a) = algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (algebraMap A' (FractionRing A') a) := by
    intro a
    simp only [g_C, AlgHom.coe_restrictScalars', MvPolynomial.algHom_C]
    exact IsScalarTower.algebraMap_apply A' (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) a
  have hgC_eq : g_C.toRingHom = (algebraMap (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))).comp (MvPolynomial.map (algebraMap A' (FractionRing A'))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.map_C]
      rw [hgCC, IsScalarTower.algebraMap_apply (FractionRing A') (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))), MvPolynomial.algebraMap_eq]
    · intro i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.map_X]
      exact hgCX i
  have hgC_inj : Function.Injective g_C := by
    have : (g_C : (MvPolynomial (Fin 2) A') → (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) = (algebraMap (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) ∘ (MvPolynomial.map (algebraMap A' (FractionRing A'))) := by
      have h := congrArg (fun f : (MvPolynomial (Fin 2) A') →+* (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) => (f : (MvPolynomial (Fin 2) A') → (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))))) hgC_eq
      simpa using h
    rw [this]
    exact (IsFractionRing.injective (MvPolynomial (Fin 2) (FractionRing A')) (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))).comp
      (MvPolynomial.map_injective _ (IsFractionRing.injective A' (FractionRing A')))
  have hgCρ : ∀ i, g_C (rhoVec A' u w i) = (![ξ', xΩ 0, xΩ 1] : Fin 3 → (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) i := by
    intro i
    match i with
    | 0 =>
      simp only [rhoVec, Matrix.cons_val_zero, map_add, map_mul]
      rw [hgCC, hgCC, hgCX, hgCX]
    | 1 => simp [rhoVec, hgCX]
    | 2 => simp [rhoVec, hgCX]
  have hρv : AlgebraicIndependent k (rhoVec A' u w) := by
    refine AlgebraicIndependent.of_comp g_C ?_
    let ι' : Fin 3 → Option (Fin 3) := ![none, some 0, some 1]
    have hι' : Function.Injective ι' := by decide
    have h := hopt.comp ι' hι'
    convert h using 1
    funext i
    simp only [Function.comp_apply, hgCρ]
    fin_cases i <;> simp [ι', hb₃0, hb₃1, hξ']
  have hρ_inj : Function.Injective (rho k A' u w) := hρv
  let : Algebra (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 2) A') := (rho k A' u w).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 2) A') :=
    IsScalarTower.of_algebraMap_eq fun c => ((rho k A' u w).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 2) A') := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 2) A')).mpr hρ_inj
  have : Algebra.FiniteType (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 2) A') := Algebra.FiniteType.of_restrictScalars_finiteType k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 2) A')
  have hfg : (⊤ : IntermediateField k (FractionRing A')).FG := fg_top_fractionRing k A'
  have hsc : ∀ θ : (FractionRing A'), IsSeparable k θ → θ ∈ (⊥ : IntermediateField k (FractionRing A')) :=
    fun θ hθ => mem_bot_of_isSeparable k θ hθ
  have hgi : ∀ θ : FractionRing (MvPolynomial (Fin 2) A'),
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap (MvPolynomial (Fin 3) k) (FractionRing (MvPolynomial (Fin 2) A'))))) θ →
        θ ∈ IntermediateField.adjoin k (Set.range (algebraMap (MvPolynomial (Fin 3) k) (FractionRing (MvPolynomial (Fin 2) A')))) := by
    intro θ hθ
    set F₁ := IntermediateField.adjoin k (Set.range (algebraMap (MvPolynomial (Fin 3) k) (FractionRing (MvPolynomial (Fin 2) A')))) with hF₁
    let j : FractionRing (MvPolynomial (Fin 2) A') →ₐ[k] (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) := IsFractionRing.liftAlgHom hgC_inj
    have hj_alg : ∀ c : (MvPolynomial (Fin 2) A'), j (algebraMap (MvPolynomial (Fin 2) A') (FractionRing (MvPolynomial (Fin 2) A')) c) = g_C c := fun c =>
      IsFractionRing.lift_algebraMap hgC_inj c
    have hF₂ : F₁.map j = IntermediateField.adjoin k (Set.range xΩ ∪ {ξ'}) := by
      rw [hF₁, IntermediateField.adjoin_map, ← Set.range_comp]
      have hcomp : (j : FractionRing (MvPolynomial (Fin 2) A') → (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) ∘ (algebraMap (MvPolynomial (Fin 3) k) (FractionRing (MvPolynomial (Fin 2) A'))) =
          (g_C : (MvPolynomial (Fin 2) A') → (FractionRing (MvPolynomial (Fin 2) (FractionRing A')))) ∘ (rho k A' u w) := by
        funext r
        simp only [Function.comp_apply]
        rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 2) A') (FractionRing (MvPolynomial (Fin 2) A')) r, hj_alg]
        rfl
      rw [hcomp]
      refine le_antisymm ?_ ?_
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨r, rfl⟩
        simp only [Function.comp_apply]
        have hr : g_C (rho k A' u w r) ∈ (g_C.comp (rho k A' u w)).range := ⟨r, rfl⟩
        rw [rho, MvPolynomial.comp_aeval, MvPolynomial.aeval_range] at hr
        refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
        refine (Algebra.adjoin_mono ?_) hr
        rintro _ ⟨i, rfl⟩
        change g_C (rhoVec A' u w i) ∈ _
        rw [hgCρ]
        fin_cases i
        · exact Or.inr rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
      · rw [IntermediateField.adjoin_le_iff]
        rintro y (⟨i, rfl⟩ | rfl)
        · refine IntermediateField.subset_adjoin k _ ⟨X i.succ, ?_⟩
          fin_cases i
          · change g_C (rho k A' u w (X 1)) = xΩ 0
            rw [rho, MvPolynomial.aeval_X, hgCρ]; rfl
          · change g_C (rho k A' u w (X 2)) = xΩ 1
            rw [rho, MvPolynomial.aeval_X, hgCρ]; rfl
        · refine IntermediateField.subset_adjoin k _ ⟨X 0, ?_⟩
          change g_C (rho k A' u w (X 0)) = ξ'
          rw [rho, MvPolynomial.aeval_X, hgCρ]; rfl
    have hθ' : IsSeparable (F₁.map j) (j θ) :=
      isSeparable_transport (IntermediateField.equivMap F₁ j).toRingEquiv j.toRingHom
        (fun r => rfl) hθ
    rw [hF₂] at hθ'
    have hθ'' : IsSeparable
        (IntermediateField.adjoin k (Set.range xΩ ∪ {∑ i, algebraMap (FractionRing A') (FractionRing (MvPolynomial (Fin 2) (FractionRing A'))) (uvK i) * xΩ i})) (j θ)
          := by
      rw [hξ_eq]; exact hθ'
    have hmem := IntermediateField.mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent
      (k := k) (K := (FractionRing A')) hfg hsc (n := 1) uvK cK xΩ hxdef hind (j θ) hθ''
    have hmem' : j θ ∈ F₁.map j := by
      rw [hF₂]; rw [hξ_eq] at hmem; exact hmem
    rw [IntermediateField.mem_map] at hmem'
    obtain ⟨θ₀, hθ₀, hθ₀eq⟩ := hmem'
    have : θ₀ = θ := j.toRingHom.injective hθ₀eq
    exact this ▸ hθ₀
  obtain ⟨r, hr0, hr⟩ :=
    Ideal.exists_ne_zero_and_forall_isMaximal_radical_map_isPrime k (R := (MvPolynomial (Fin 3) k)) (C := (MvPolynomial (Fin 2) A')) hgi
  exact ⟨r, hr0, fun n hn hrn => hr n hn hrn⟩

end Fields

theorem algebraicIndependent_ratio (k : Type u) [Field k] {L : Type*} [Field L] [Algebra k L]
    (τ : Fin 2 → L) (hτ : AlgebraicIndependent k τ) (a₁ b₁ a₂ b₂ : k) (v : L)
    (hv : v * ((τ 0 - algebraMap k L a₁) * (τ 0 - algebraMap k L b₁)) =
      (τ 1 - algebraMap k L a₂) * (τ 1 - algebraMap k L b₂)) :
    AlgebraicIndependent k ![τ 1, v] := by
  classical
  set D : L := (τ 0 - algebraMap k L a₁) * (τ 0 - algebraMap k L b₁) with hD
  set N : L := (τ 1 - algebraMap k L a₂) * (τ 1 - algebraMap k L b₂) with hN
  have hne : ∀ (i : Fin 2) (c : k), τ i - algebraMap k L c ≠ 0 := by
    intro i c h
    have halg : IsAlgebraic k (τ i) := by
      rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap c
    exact hτ.transcendental i halg
  have hD0 : D ≠ 0 := mul_ne_zero (hne 0 a₁) (hne 0 b₁)
  have hN0 : N ≠ 0 := mul_ne_zero (hne 1 a₂) (hne 1 b₂)
  have hv0 : v ≠ 0 := by
    intro h; rw [h, zero_mul] at hv; exact hN0 hv.symm
  set S₁ := Algebra.adjoin k ({τ 1} : Set L) with hS₁
  have hτ0 : Transcendental S₁ (τ 0) := by
    have h := hτ.transcendental_adjoin (s := {1}) (i := 0) (by decide)
    rwa [Set.image_singleton] at h
  have hvS : Transcendental S₁ v := by
    intro halg
    apply hτ0
    have hNS : N ∈ S₁ := by
      refine S₁.mul_mem (S₁.sub_mem (Algebra.subset_adjoin rfl) (algebraMap_mem S₁ a₂))
        (S₁.sub_mem (Algebra.subset_adjoin rfl) (algebraMap_mem S₁ b₂))
    have hDalg : IsAlgebraic S₁ D := by
      have hDeq : D = N * v⁻¹ := by
        field_simp
        rw [mul_comm] at hv
        exact hv
      rw [hDeq]
      exact (isAlgebraic_algebraMap (⟨N, hNS⟩ : S₁)).mul (IsAlgebraic.inv_iff.mpr halg)
    let P : Polynomial S₁ :=
      (Polynomial.X - Polynomial.C (algebraMap k S₁ a₁)) *
        (Polynomial.X - Polynomial.C (algebraMap k S₁ b₁))
    have hPmonic : P.Monic := (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
    have hPdeg : P.natDegree = 2 := by
      rw [(Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hPeval : Polynomial.aeval (τ 0) P = D := by
      simp only [P, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hD]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [← hPeval] at hDalg
    exact hDalg.of_aeval P (by rw [hPdeg]; norm_num)
      (by rw [hPmonic.leadingCoeff]; exact Submonoid.one_mem _)
  have h1 : AlgebraicIndependent k (fun _ : Fin 1 => τ 1) :=
    algebraicIndependent_unique_type_iff.mpr (hτ.transcendental 1)
  have h2 : AlgebraicIndependent k (fun o : Option (Fin 1) => o.elim v fun _ : Fin 1 => τ 1) := by
    refine AlgebraicIndependent.option_iff.mpr ⟨h1, ?_⟩
    have : Set.range (fun _ : Fin 1 => τ 1) = {τ 1} := Set.range_const
    rw [this]
    exact hvS
  refine (algebraicIndependent_equiv' (R := k) (finSuccEquiv' (1 : Fin 2))
    (f := fun o : Option (Fin 1) => o.elim v fun _ : Fin 1 => τ 1) (g := ![τ 1, v]) ?_).mpr h2
  funext i
  fin_cases i
  · have : finSuccEquiv' (1 : Fin 2) 0 = some 0 := by decide
    simp [this]
  · have : finSuccEquiv' (1 : Fin 2) 1 = none := by decide
    simp [this]

theorem radical_span_isPrime_of_away {A : Type v} [CommRing A] (f₀ F : A)
    (A' : Type*) [CommRing A'] [Algebra A A'] [IsLocalization.Away f₀ A']
    (hex : ((Ideal.span {F}).minimalPrimes).Nonempty)
    (havoid : ∀ P ∈ (Ideal.span {F}).minimalPrimes, f₀ ∉ P)
    (h : (Ideal.span {F}).map (algebraMap A A') = ⊤ ∨
      (((Ideal.span {F}).map (algebraMap A A')).radical).IsPrime) :
    (Ideal.span {F}).radical.IsPrime := by
  set I := Ideal.span {F} with hI
  set φ := algebraMap A A' with hφ
  rcases h with htop | hprime
  · exfalso
    have hnd : ¬ Disjoint ((Submonoid.powers f₀ : Submonoid A) : Set A) (I : Set A) := by
      intro hd
      exact ((IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers f₀) A' I).mpr
        hd) htop
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, ⟨n, rfl⟩, hxI⟩ := hnd
    obtain ⟨P, hP⟩ := hex
    have := hP.1.1
    exact havoid P hP (hP.1.1.mem_of_pow_mem n (hP.1.2 hxI))
  · set 𝔓 := (I.map φ).radical with h𝔓
    have heq : I.radical = 𝔓.comap φ := by
      refine le_antisymm ?_ ?_
      · rw [h𝔓, Ideal.comap_radical]
        exact Ideal.radical_mono Ideal.le_comap_map
      · rw [← Ideal.sInf_minimalPrimes]
        refine le_sInf fun P hP => ?_
        have hPp : P.IsPrime := hP.1.1
        have hdisj : Disjoint ((Submonoid.powers f₀ : Submonoid A) : Set A) (P : Set A) := by
          rw [Set.disjoint_left]
          rintro _ ⟨n, rfl⟩ hn
          exact havoid P hP (hPp.mem_of_pow_mem n hn)
        have : (P.map φ).IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f₀) A' P hPp hdisj
        have hunder : (P.map φ).comap φ = P := by
          have := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f₀) A' hPp hdisj
          rwa [Ideal.under_def] at this
        calc 𝔓.comap φ ≤ ((P.map φ).radical).comap φ :=
              Ideal.comap_mono (Ideal.radical_mono (Ideal.map_mono hP.1.2))
          _ = (P.map φ).comap φ := by rw [Ideal.IsPrime.radical ‹_›]
          _ = P := hunder
    rw [heq]
    exact Ideal.comap_isPrime φ 𝔓

theorem irredHyp
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (_hne : m₀ ≠ m₁) :
    ∃ f : A, f ∈ m₀ ∧ f ∈ m₁ ∧ f ≠ 0 ∧ (Ideal.span {f}).radical.IsPrime := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, g, hg, hfin, hs⟩ := exists_noether_two_le k hA
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let ι : Fin 2 → Fin s := ![i₀, i₁]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hi hab).elim
    · exact (hi hab.symm).elim
    · rfl
  let T : Fin 2 → A := fun j => g (X (ι j))
  have hT : AlgebraicIndependent k T :=
    ((MvPolynomial.algebraicIndependent_X (Fin s) k).comp ι hι).map' (f := g) hg
  set t₁ : A := g (X i₀) with ht₁
  set t₂ : A := g (X i₁) with ht₂
  have hT0 : T 0 = t₁ := by simp [T, ι, ht₁]
  have hT1 : T 1 = t₂ := by simp [T, ι, ht₂]
  obtain ⟨α₁, hα₁⟩ := exists_sub_algebraMap_mem k m₀ t₁
  obtain ⟨β₁, hβ₁⟩ := exists_sub_algebraMap_mem k m₁ t₁
  obtain ⟨α₂, hα₂⟩ := exists_sub_algebraMap_mem k m₀ t₂
  obtain ⟨β₂, hβ₂⟩ := exists_sub_algebraMap_mem k m₁ t₂
  set f₀ : A := (t₁ - algebraMap k A α₁) * (t₁ - algebraMap k A β₁) with hf₀
  set f₂ : A := (t₂ - algebraMap k A α₂) * (t₂ - algebraMap k A β₂) with hf₂
  have hf₀m₀ : f₀ ∈ m₀ := m₀.mul_mem_right _ hα₁
  have hf₀m₁ : f₀ ∈ m₁ := m₁.mul_mem_left _ hβ₁
  have hf₂m₀ : f₂ ∈ m₀ := m₀.mul_mem_right _ hα₂
  have hf₂m₁ : f₂ ∈ m₁ := m₁.mul_mem_left _ hβ₂
  have hsubne : ∀ (j : Fin 2) (c : k), T j - algebraMap k A c ≠ 0 := by
    intro j c h
    have halg : IsAlgebraic k (T j) := by
      rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap c
    exact hT.transcendental j halg
  have hf₀ne : f₀ ≠ 0 := by
    rw [hf₀, ← hT0]; exact mul_ne_zero (hsubne 0 α₁) (hsubne 0 β₁)
  have havoid₂ : ∀ Q ∈ (Ideal.span {f₀}).minimalPrimes, f₂ ∉ Q := fun Q hQ =>
    not_mem_of_mem_minimalPrimes k g hg hfin hi α₁ β₁ α₂ β₂ Q hQ
  let A' : Type v := Localization.Away f₀
  have : IsDomain A' :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀ne)
  have hinjA' : Function.Injective (algebraMap A A') :=
    IsLocalization.injective A' (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀ne)
  set t₂' : A' := algebraMap A A' t₂ with ht₂'
  set g₂ : A' := algebraMap A A' f₂ * IsLocalization.Away.invSelf (S := A') f₀ with hg₂
  have hg₂f₀ : g₂ * algebraMap A A' f₀ = algebraMap A A' f₂ := by
    rw [hg₂, mul_assoc, mul_comm (IsLocalization.Away.invSelf (S := A') f₀),
      IsLocalization.Away.mul_invSelf, mul_one]
  have huw : AlgebraicIndependent k
      ![algebraMap A' (FractionRing A') t₂', algebraMap A' (FractionRing A') g₂] := by
    let τ : Fin 2 → FractionRing A' := fun j => algebraMap A (FractionRing A') (T j)
    have hτ : AlgebraicIndependent k τ :=
      hT.map' (f := IsScalarTower.toAlgHom k A (FractionRing A'))
        ((IsFractionRing.injective A' (FractionRing A')).comp hinjA')
    have hτ1 : τ 1 = algebraMap A' (FractionRing A') t₂' := by
      simp only [τ, hT1, ht₂']
      exact IsScalarTower.algebraMap_apply A A' (FractionRing A') t₂
    rw [← hτ1]
    refine algebraicIndependent_ratio k τ hτ α₁ β₁ α₂ β₂ _ ?_
    have h := congrArg (algebraMap A' (FractionRing A')) hg₂f₀
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
    simp only [τ, hT0, hT1]
    simpa [hf₀, hf₂, ← IsScalarTower.algebraMap_apply] using h
  obtain ⟨r, hr0, hr⟩ := exists_ne_zero_forall_fibre k A' t₂' g₂ huw
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → k, MvPolynomial.eval a (X 2 * r) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : (X 2 * r : MvPolynomial (Fin 3) k) = 0 :=
      MvPolynomial.funext fun x => by rw [hcon x, map_zero]
    exact (mul_ne_zero (MvPolynomial.X_ne_zero 2) hr0) this
  rw [map_mul, MvPolynomial.eval_X] at ha
  have ha2 : a 2 ≠ 0 := left_ne_zero_of_mul ha
  have har : MvPolynomial.eval a r ≠ 0 := right_ne_zero_of_mul ha
  let n : Ideal (MvPolynomial (Fin 3) k) := RingHom.ker (MvPolynomial.eval a)
  have hn : n.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, MvPolynomial.eval_C c⟩
  have hrn : r ∉ n := har
  have hfib := hr n hn hrn
  set F : A := -(algebraMap k A (a 0)) * f₀ + algebraMap k A (a 1) * (t₂ * f₀) +
    algebraMap k A (a 2) * f₂ with hF
  have hFm₀ : F ∈ m₀ :=
    m₀.add_mem (m₀.add_mem (m₀.mul_mem_left _ hf₀m₀) (m₀.mul_mem_left _ (m₀.mul_mem_left _ hf₀m₀)))
      (m₀.mul_mem_left _ hf₂m₀)
  have hFm₁ : F ∈ m₁ :=
    m₁.add_mem (m₁.add_mem (m₁.mul_mem_left _ hf₀m₁) (m₁.mul_mem_left _ (m₁.mul_mem_left _ hf₀m₁)))
      (m₁.mul_mem_left _ hf₂m₁)
  have havoidF : ∀ Q ∈ (Ideal.span {f₀}).minimalPrimes, F ∉ Q := by
    intro Q hQ hFQ
    have hQp : Q.IsPrime := hQ.1.1
    have hf₀Q : f₀ ∈ Q := hQ.1.2 (Ideal.subset_span (Set.mem_singleton _))
    have h1 : algebraMap k A (a 2) * f₂ ∈ Q := by
      have : algebraMap k A (a 2) * f₂ =
          F - (-(algebraMap k A (a 0)) * f₀ + algebraMap k A (a 1) * (t₂ * f₀)) := by
        rw [hF]; ring
      rw [this]
      exact Q.sub_mem hFQ (Q.add_mem (Q.mul_mem_left _ hf₀Q)
        (Q.mul_mem_left _ (Q.mul_mem_left _ hf₀Q)))
    have hunit : IsUnit (algebraMap k A (a 2)) := (IsUnit.mk0 _ ha2).map _
    rcases hQp.mem_or_mem h1 with h | h
    · exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h hunit)
    · exact havoid₂ Q hQ h
  obtain ⟨Q₀, hQ₀, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {f₀}) (J := m₀)
    ((Ideal.span_singleton_le_iff_mem _).mpr hf₀m₀)
  have hFne : F ≠ 0 := fun h => havoidF Q₀ hQ₀ (h ▸ Q₀.zero_mem)
  have havoid : ∀ P ∈ (Ideal.span {F}).minimalPrimes, f₀ ∉ P := by
    intro P hP hf₀P
    have hPp : P.IsPrime := hP.1.1
    have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {f₀}) (J := P)
      ((Ideal.span_singleton_le_iff_mem _).mpr hf₀P)
    have hQp : Q.IsPrime := hQ.1.1
    have hFP : F ∈ P := hP.1.2 (Ideal.subset_span (Set.mem_singleton _))
    have hQne : Q ≠ P := fun h => havoidF Q hQ (h ▸ hFP)
    have hlt : Q < P := lt_of_le_of_ne hQP hQne
    have hbot : (⊥ : Ideal A) < Q := by
      refine bot_lt_iff_ne_bot.mpr fun h => hf₀ne ?_
      have := hQ.1.2 (Ideal.subset_span (Set.mem_singleton f₀))
      simpa [h] using this
    have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Ideal.height_bot, zero_add] at h1
    have h3 : (2 : ℕ∞) ≤ P.height :=
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ Q.height + 1 := by gcongr
        _ ≤ P.height := h2
    exact absurd (h3.trans hPh) (by decide)
  obtain ⟨P₀, hP₀, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {F}) (J := m₀)
    ((Ideal.span_singleton_le_iff_mem _).mpr hFm₀)
  set h : A' := algebraMap k A' (a 1) * t₂' + algebraMap k A' (a 2) * g₂ - algebraMap k A' (a 0)
    with hh
  have hFh : algebraMap A A' F = h * algebraMap A A' f₀ := by
    rw [hF, hh]
    simp only [map_add, map_mul, map_neg, ← IsScalarTower.algebraMap_apply k A A']
    rw [← hg₂f₀, ← ht₂']
    ring
  have hspan : (Ideal.span {F}).map (algebraMap A A') = Ideal.span {h} := by
    rw [Ideal.map_span, Set.image_singleton, hFh]
    exact Ideal.span_singleton_mul_right_unit (IsLocalization.Away.algebraMap_isUnit f₀) h
  let ρ := rho k A' t₂' g₂
  let av : Fin 2 → A' := ![algebraMap k A' (a 1), algebraMap k A' (a 2)]
  let ψ : MvPolynomial (Fin 2) A' →ₐ[A'] A' := MvPolynomial.aeval av
  have hψ : Function.Surjective ψ :=
    fun b => ⟨C b, MvPolynomial.aeval_C av b⟩
  have hρC : ∀ c : k, ρ (C c) = C (algebraMap k A' c) := by
    intro c
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply]
  have hρX0 : ρ (X 0) = C t₂' * X 0 + C g₂ * X 1 :=
    MvPolynomial.aeval_X (R := k) (rhoVec A' t₂' g₂) 0
  have hρX1 : ρ (X 1) = X 0 :=
    MvPolynomial.aeval_X (R := k) (rhoVec A' t₂' g₂) 1
  have hρX2 : ρ (X 2) = X 1 :=
    MvPolynomial.aeval_X (R := k) (rhoVec A' t₂' g₂) 2
  have hψX0 : ψ (X 0) = algebraMap k A' (a 1) :=
    MvPolynomial.aeval_X (R := A') av 0
  have hψX1 : ψ (X 1) = algebraMap k A' (a 2) :=
    MvPolynomial.aeval_X (R := A') av 1
  set J : Ideal (MvPolynomial (Fin 2) A') := n.map ρ.toRingHom with hJ
  have hnle : n ≤ Ideal.span (Set.range fun i : Fin 3 => (X i - C (a i) : MvPolynomial (Fin 3) k))
    :=
    fun p hp => mem_span_X_sub_C_of_aeval_eq_zero a
      (by
        rw [MvPolynomial.aeval_eq_eval]
        exact RingHom.mem_ker.mp hp)
  have hJle : J ≤ (Ideal.span {h}).comap ψ.toRingHom := by
    rw [hJ]
    refine (Ideal.map_mono hnle).trans ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      hρC, MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]
    fin_cases i
    · simp only [Fin.zero_eta, hρX0, map_add, map_mul, MvPolynomial.algHom_C,
        Algebra.algebraMap_self, RingHom.id_apply, hψX0, hψX1]
      refine Ideal.mem_span_singleton.mpr ⟨1, ?_⟩
      rw [hh]; ring
    · simp only [Fin.mk_one, hρX1, hψX0, sub_self]
      exact Ideal.zero_mem _
    · change ψ (ρ (X 2)) - algebraMap k A' (a 2) ∈ Ideal.span {h}
      rw [hρX2, hψX1, sub_self]
      exact Ideal.zero_mem _
  have hX0J : (X 0 - C (algebraMap k A' (a 1)) : MvPolynomial (Fin 2) A') ∈ J := by
    have : (X 0 - C (algebraMap k A' (a 1)) : MvPolynomial (Fin 2) A') = ρ (X 1 - C (a 1)) := by
      rw [map_sub, hρX1, hρC]
    rw [this]
    exact Ideal.mem_map_of_mem _ (by simp [n, RingHom.mem_ker])
  have hX1J : (X 1 - C (algebraMap k A' (a 2)) : MvPolynomial (Fin 2) A') ∈ J := by
    have : (X 1 - C (algebraMap k A' (a 2)) : MvPolynomial (Fin 2) A') = ρ (X 2 - C (a 2)) := by
      rw [map_sub, hρX2, hρC]
    rw [this]
    exact Ideal.mem_map_of_mem _ (by simp [n, RingHom.mem_ker])
  have hkerJ : RingHom.ker ψ.toRingHom ≤ J := by
    intro p hp
    have hp' : MvPolynomial.aeval av p = 0 := hp
    have hmem := mem_span_X_sub_C_of_aeval_eq_zero av hp'
    refine (Ideal.span_le.mpr ?_) hmem
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [av] using hX0J
    · simpa [av] using hX1J
  have hChJ : (C h : MvPolynomial (Fin 2) A') ∈ J := by
    have : (C h : MvPolynomial (Fin 2) A') = ρ (X 0 - C (a 0)) -
        C t₂' * (X 0 - C (algebraMap k A' (a 1))) - C g₂ * (X 1 - C (algebraMap k A' (a 2))) := by
      rw [map_sub ρ (X 0) (C (a 0)), hρX0, hρC, hh]
      simp only [map_sub, map_add, map_mul]
      ring
    rw [this]
    refine J.sub_mem (J.sub_mem ?_ (J.mul_mem_left _ hX0J)) (J.mul_mem_left _ hX1J)
    exact Ideal.mem_map_of_mem _ (by simp [n, RingHom.mem_ker])
  have hmapJ : J.map ψ.toRingHom = Ideal.span {h} := by
    refine le_antisymm ?_ ?_
    · exact (Ideal.map_mono hJle).trans Ideal.map_comap_le
    · rw [Ideal.span_singleton_le_iff_mem]
      have : ψ.toRingHom (C h) = h := MvPolynomial.aeval_C av h
      rw [← this]
      exact Ideal.mem_map_of_mem _ hChJ
  have hA' : (Ideal.span {F}).map (algebraMap A A') = ⊤ ∨
      (((Ideal.span {F}).map (algebraMap A A')).radical).IsPrime := by
    rw [hspan, ← hmapJ]
    rcases hfib with htop | hprime
    · left
      rw [show J = ⊤ from htop, Ideal.map_top]
    · right
      have : J.radical.IsPrime := hprime
      rw [← Ideal.map_radical_of_surjective hψ hkerJ]
      exact Ideal.map_isPrime_of_surjective hψ (I := J.radical) (hkerJ.trans Ideal.le_radical)
  exact ⟨F, hFm₀, hFm₁, hFne, radical_span_isPrime_of_away f₀ F A' ⟨P₀, hP₀⟩ havoid hA'⟩

end P2mIrredHyp

end Ideal_exists_mem_and_mem_and_radical_span_singleton_isPrime
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation

universe u v
open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_exists_mem_and_mem_and_radical_span_singleton_isPrime MvPolynomial in
theorem Ideal.exists_mem_and_mem_and_radical_span_singleton_isPrime
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (hne : m₀ ≠ m₁) :
    ∃ f : A, f ∈ m₀ ∧ f ∈ m₁ ∧ f ≠ 0 ∧ (Ideal.span {f}).radical.IsPrime :=
  P2mIrredHyp.irredHyp k hA m₀ m₁ hne

end Src_DotTwoChevalleyPort026

section Src_DotTwoIdentityNYLL09

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  TopologicalSpace

noncomputable section

universe u

namespace P2mIdCompField

section Maps

variable {k : Type u} [Field k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}
  (LN : RelativeGroupLaw k gN)


def const {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    SchemeHomOver t gN :=
  GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) s
@[local simp]
theorem const_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    (const t s).1 = t ≫ s.1 := rfl

theorem const_pt (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : const (𝟙 (Spec (CommRingCat.of k))) s = s :=
  Subtype.ext (Category.id_comp _)

theorem const_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (const t s) = const t' s :=
  Subtype.ext (by simp [← hψ])

theorem const_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    const t (LN.mul (𝟙 (Spec (CommRingCat.of k))) s s') = LN.mul t (const t s) (const t s') :=
  LN.mul_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t) s s'

theorem const_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    const t (LN.one (𝟙 (Spec (CommRingCat.of k)))) = LN.one t :=
  LN.one_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t gN) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) =
      LN.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  let := LN.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) *
      GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    change LN.mul t' _ _ = LN.one t'
    rw [← LN.mul_natural t t' ψ hψ, LN.inv_mul_cancel, LN.one_natural]
  exact eq_inv_of_mul_eq_one_left h

def transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : N ⟶ N :=
  (LN.mul gN (const gN s) RelativeGroupLaw.idPoint).1

theorem comp_transl {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t gN)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : x.1 ≫ transl LN s = (LN.mul t (const t s) x).1 := by
  have h := LN.mul_natural gN t x.1 x.2 (const gN s) RelativeGroupLaw.idPoint
  have h1 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (const gN s) = const t s :=
    const_transition gN t x.1 x.2 s
  have h2 : GoodReductionJacobian.schemeHomOverComp x.1 x.2
      (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) = x :=
    Subtype.ext (Category.comp_id _)
  rw [h1, h2] at h
  exact congrArg Subtype.val h

theorem transl_one : transl LN (LN.one (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 N := by
  have h := comp_transl LN (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) (LN.one (𝟙 (Spec (CommRingCat.of k))))
  rw [const_one, LN.one_mul] at h
  simpa using h

theorem transl_comp (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    transl LN s ≫ transl LN s' = transl LN (LN.mul (𝟙 (Spec (CommRingCat.of k))) s' s) := by
  have h := comp_transl LN (LN.mul gN (const gN s) RelativeGroupLaw.idPoint) s'
  rw [← LN.mul_assoc, ← const_mul] at h
  exact h

scoped instance isIso_transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : IsIso (transl LN s) := by
  let := LN.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  refine ⟨⟨transl LN (LN.inv (𝟙 (Spec (CommRingCat.of k))) s), ?_, ?_⟩⟩
  · rw [transl_comp, show LN.mul (𝟙 (Spec (CommRingCat.of k))) (LN.inv (𝟙 (Spec (CommRingCat.of k))) s) s = LN.one (𝟙 (Spec (CommRingCat.of k))) from LN.inv_mul_cancel (𝟙 (Spec (CommRingCat.of k))) s,
      transl_one]
  · rw [transl_comp, show LN.mul (𝟙 (Spec (CommRingCat.of k))) s (LN.inv (𝟙 (Spec (CommRingCat.of k))) s) = LN.one (𝟙 (Spec (CommRingCat.of k))) from LN.mul_inv_cancel (𝟙 (Spec (CommRingCat.of k))) s,
      transl_one]

abbrev clpt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : N := x.1 (IsLocalRing.closedPoint k)

theorem transl_clpt (x s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    transl LN s (clpt x) = clpt (LN.mul (𝟙 (Spec (CommRingCat.of k))) s x) := by
  have h := comp_transl LN x s
  rw [const_pt] at h
  change (x.1 ≫ transl LN s) (IsLocalRing.closedPoint k) = _
  rw [h]

theorem range_coe_eq (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : Set.range x.1 = {clpt x} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have : p = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [this]; rfl
  · rintro rfl; exact ⟨_, rfl⟩

def invN : N ⟶ N := (LN.inv gN RelativeGroupLaw.idPoint).1

theorem comp_invN {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t gN) :
    x.1 ≫ invN LN = (LN.inv t x).1 := by
  have h := inv_natural LN gN t x.1 x.2 RelativeGroupLaw.idPoint
  have h2 : GoodReductionJacobian.schemeHomOverComp x.1 x.2
      (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) = x :=
    Subtype.ext (Category.comp_id _)
  rw [h2] at h
  exact congrArg Subtype.val h

theorem invN_invN : invN LN ≫ invN LN = 𝟙 N := by
  let := LN.pointGroup gN
  have h := comp_invN LN (LN.inv gN RelativeGroupLaw.idPoint)
  rw [show LN.inv gN (LN.inv gN RelativeGroupLaw.idPoint) = RelativeGroupLaw.idPoint from
    inv_inv (RelativeGroupLaw.idPoint : SchemeHomOver gN gN)] at h
  exact h

scoped instance isIso_invN : IsIso (invN LN) := ⟨⟨invN LN, invN_invN LN, invN_invN LN⟩⟩

theorem invN_clpt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : invN LN (clpt x) = clpt (LN.inv (𝟙 (Spec (CommRingCat.of k))) x) := by
  change (x.1 ≫ invN LN) (IsLocalRing.closedPoint k) = _
  rw [comp_invN]

abbrev ePt : N := clpt (LN.one (𝟙 (Spec (CommRingCat.of k))))

theorem invN_ePt : invN LN (ePt LN) = ePt LN := by
  let := LN.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  rw [invN_clpt, show LN.inv (𝟙 (Spec (CommRingCat.of k))) (LN.one (𝟙 (Spec (CommRingCat.of k)))) = LN.one (𝟙 (Spec (CommRingCat.of k))) from inv_one]

theorem transl_ePt (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : transl LN s (ePt LN) = clpt s := by
  rw [transl_clpt, LN.mul_one]

end Maps

section Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

theorem homeomorph_image_connectedComponent (h : α ≃ₜ β) (x : α) :
    h '' connectedComponent x = connectedComponent (h x) := by
  refine Set.Subset.antisymm (h.continuous.image_connectedComponent_subset _) ?_
  intro y hy
  have h1 : h.symm '' connectedComponent (h x) ⊆ connectedComponent (h.symm (h x)) :=
    h.symm.continuous.image_connectedComponent_subset (h x)
  rw [h.symm_apply_apply] at h1
  exact ⟨h.symm y, h1 ⟨y, hy, rfl⟩, h.apply_symm_apply y⟩

theorem eq_connectedComponent_of_isClopen_of_isPreconnected {s : Set α} (hs : IsClopen s)
    (hc : IsPreconnected s) {x : α} (hx : x ∈ s) : s = connectedComponent x :=
  Set.Subset.antisymm (hc.subset_connectedComponent hx) (hs.connectedComponent_subset hx)

theorem isOpen_connectedComponent_of_finite_irreducibleComponents
    (hfin : (irreducibleComponents α).Finite) (x : α) : IsOpen (connectedComponent x) := by
  have hcompl : (connectedComponent x)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents α | Disjoint Z (connectedComponent x)}, Z := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
        mem_irreducibleComponent⟩
      rw [Set.disjoint_left]
      intro z hz hzx
      have h1 : irreducibleComponent y ⊆ connectedComponent z :=
        (isIrreducible_irreducibleComponent).isConnected.isPreconnected.subset_connectedComponent hz
      have h2 : connectedComponent x = connectedComponent z := connectedComponent_eq hzx
      exact hy (h2 ▸ h1 mem_irreducibleComponent)
    · rintro ⟨Z, ⟨-, hdis⟩, hyZ⟩ hy
      exact Set.disjoint_left.mp hdis hyZ hy
  rw [← isClosed_compl_iff, hcompl]
  exact Set.Finite.isClosed_biUnion (hfin.subset fun Z hZ => hZ.1)
    fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

end Topology

section IdComp

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)


def idC : Set G := connectedComponent (ePt L)
omit [LocallyOfFiniteType f] [QuasiCompact f] in
theorem ePt_mem_idC : ePt L ∈ idC L := mem_connectedComponent
include f in
private theorem finite_irreducibleComponents : (irreducibleComponents G).Finite := by
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian G := ⟨⟩
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

theorem isOpen_idC : IsOpen (idC L) :=
  isOpen_connectedComponent_of_finite_irreducibleComponents (finite_irreducibleComponents (f := f))
    _
omit [LocallyOfFiniteType f] [QuasiCompact f] in
theorem isClosed_idC : IsClosed (idC L) := isClosed_connectedComponent

theorem isClopen_idC : IsClopen (idC L) := ⟨isClosed_idC L, isOpen_idC L⟩
omit [LocallyOfFiniteType f] [QuasiCompact f] in
theorem isConnected_idC : IsConnected (α := _) (idC L) := isConnected_connectedComponent

def U₀ : G.Opens := ⟨idC L, isOpen_idC L⟩

abbrev G₀ : Scheme.{u} := (U₀ L : Scheme.{u})

abbrev ι₀ : G₀ L ⟶ G := (U₀ L).ι

abbrev f₀ : G₀ L ⟶ Spec (CommRingCat.of k) := ι₀ L ≫ f

theorem range_ι₀ : Set.range (ι₀ L) = idC L := (U₀ L).range_ι

theorem ι₀_apply_mem (a : G₀ L) : ι₀ L a ∈ idC L := by
  rw [← range_ι₀ L]; exact ⟨a, rfl⟩

scoped instance isClosedImmersion_ι₀ : IsClosedImmersion (ι₀ L) :=
  .of_isPreimmersion _ (by rw [range_ι₀]; exact isClosed_idC L)

scoped instance connectedSpace_G₀ : ConnectedSpace (G₀ L) := by
  have h : IsConnected (α := _) (Set.range (ι₀ L)) := by rw [range_ι₀]; exact isConnected_idC L
  have e : Set.range (ι₀ L) ≃ₜ G₀ L := ((ι₀ L).isEmbedding.toHomeomorph).symm
  have := Subtype.connectedSpace h
  exact e.connectedSpace_iff.mp inferInstance

def liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (y : SchemeHomOver t f)
    (hy : Set.range y.1 ⊆ idC L) : SchemeHomOver t (f₀ L) :=
  ⟨IsOpenImmersion.lift (ι₀ L) y.1 (by rw [range_ι₀]; exact hy), by
    rw [IsOpenImmersion.lift_fac_assoc]; exact y.2⟩
@[local simp]
theorem liftPt_coe_ι₀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (y : SchemeHomOver t f)
    (hy : Set.range y.1 ⊆ idC L) : (liftPt L y hy).1 ≫ ι₀ L = y.1 :=
  IsOpenImmersion.lift_fac _ _ _

def e₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (f₀ L) :=
  liftPt L (L.one (𝟙 (Spec (CommRingCat.of k)))) (by
    rw [range_coe_eq]; exact Set.singleton_subset_iff.mpr (ePt_mem_idC L))

end IdComp

section BaseChange

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)
  {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))


theorem one_comp_eq (L : RelativeGroupLaw k f) {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of k)) :
    (L.one s).1 = s ≫ (L.one (𝟙 (Spec (CommRingCat.of k)))).1 := by
  rw [← const_one L s, const_coe]

theorem fst_ePt_baseChange :
    pullback.fst f t (ePt (L.baseChange t)) = ePt L := by
  have h1 : ((L.baseChange t).one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ pullback.fst f t = (L.one ((𝟙 (Spec (CommRingCat.of K))) ≫ t)).1 := by
    have h := congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_one t L (𝟙 (Spec (CommRingCat.of K))))
    rw [RelativeGroupLaw.baseChangePointToBase_coe] at h
    exact h
  have h2 : (L.one ((𝟙 (Spec (CommRingCat.of K))) ≫ t)).1 = ((𝟙 (Spec (CommRingCat.of K))) ≫ t) ≫ (L.one (𝟙 (Spec (CommRingCat.of k)))).1 := one_comp_eq L _
  change (((L.baseChange t).one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ pullback.fst f t) (IsLocalRing.closedPoint K) = _
  rw [h1, h2, Category.id_comp]
  erw [Scheme.Hom.comp_apply]
  change (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (t (IsLocalRing.closedPoint K)) = (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)
  congr 1
  exact Subsingleton.elim _ _

theorem subsingleton_pullback_one_fst :
    Subsingleton ↥(pullback (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (pullback.fst f t)) := by
  let e1 : pullback (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (pullback.fst f t) ≅ pullback ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ f) t :=
    pullbackRightPullbackFstIso f t (L.one (𝟙 (Spec (CommRingCat.of k)))).1
  let e2 : pullback ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ f) t ≅ pullback (𝟙 (Spec (CommRingCat.of k))) t :=
    pullback.congrHom (L.one (𝟙 (Spec (CommRingCat.of k)))).2 rfl
  have : IsIso (pullback.snd (𝟙 (Spec (CommRingCat.of k))) t) := inferInstance
  let e3 : ↥(pullback (𝟙 (Spec (CommRingCat.of k))) t) ≃ₜ ↥(Spec (CommRingCat.of K)) :=
    (pullback.snd (𝟙 (Spec (CommRingCat.of k))) t).homeomorph
  have e : ↥(pullback (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (pullback.fst f t)) ≃ₜ ↥(Spec (CommRingCat.of K)) :=
    (e1 ≪≫ e2).hom.homeomorph.trans e3
  exact e.toEquiv.subsingleton

theorem eq_ePt_of_fst_eq {z : ↥(pullback f t)} (hz : pullback.fst f t z = ePt L) :
    z = ePt (L.baseChange t) := by
  have hr : Set.range (pullback.snd (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (pullback.fst f t)) =
      pullback.fst f t ⁻¹' {ePt L} := by
    rw [Scheme.Pullback.range_snd, range_coe_eq]
  have hz' : z ∈ Set.range (pullback.snd (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (pullback.fst f t)) := by
    rw [hr]; exact hz
  have he' : ePt (L.baseChange t) ∈ Set.range (pullback.snd (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (pullback.fst f t)) := by
    rw [hr]; exact fst_ePt_baseChange L t
  obtain ⟨a, rfl⟩ := hz'
  obtain ⟨b, hb⟩ := he'
  have := subsingleton_pullback_one_fst L t
  rw [← hb, Subsingleton.elim a b]

theorem isClopen_preimage_idC [LocallyOfFiniteType f] [QuasiCompact f] :
    IsClopen (pullback.fst f t ⁻¹' idC L) :=
  (isClopen_idC L).preimage (pullback.fst f t).continuous

theorem ePt_baseChange_mem_preimage [LocallyOfFiniteType f] [QuasiCompact f] :
    ePt (L.baseChange t) ∈ pullback.fst f t ⁻¹' idC L := by
  change pullback.fst f t (ePt (L.baseChange t)) ∈ idC L
  rw [fst_ePt_baseChange]
  exact ePt_mem_idC L

end BaseChange

section AlgClosure

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsIntegral k K]


variable (k K) in

def tb : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

scoped instance isIntegralHom_tb : IsIntegralHom (tb k K) := by
  rw [tb, IsIntegralHom.SpecMap_iff]
  intro x
  exact Algebra.IsIntegral.isIntegral (R := k) x

scoped instance surjective_tb : Surjective (tb k K) :=
  ⟨fun _ => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩

omit [QuasiCompact f] [Algebra.IsIntegral k K] in
theorem exists_mem_image_connectedComponent (y : ↥(pullback f (tb k K))) :
    ∃ s : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (pullback.snd f (tb k K)),
      y ∈ (transl (L.baseChange (tb k K)) s).homeomorph '' idC (L.baseChange (tb k K)) := by
  set L' := L.baseChange (tb k K)
  have : JacobsonSpace ↥(pullback f (tb k K)) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd f (tb k K))
  obtain ⟨z, hzZ, hz⟩ := nonempty_inter_closedPoints (connectedComponent_nonempty (x := y))
    isClosed_connectedComponent.isLocallyClosed
  let s : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (pullback.snd f (tb k K)) :=
    (pointEquivClosedPoint (pullback.snd f (tb k K))).symm ⟨z, hz⟩
  have hs : clpt s = z := by
    have h := congrArg Subtype.val
      ((pointEquivClosedPoint (pullback.snd f (tb k K))).apply_symm_apply ⟨z, hz⟩)
    simpa only [pointEquivClosedPoint_apply_coe] using h
  refine ⟨s, ?_⟩
  rw [idC, homeomorph_image_connectedComponent]
  change y ∈ connectedComponent (transl L' s (ePt L'))
  rw [transl_ePt, hs, ← connectedComponent_eq hzZ]
  exact mem_connectedComponent

theorem preimage_idC_eq_idC :
    pullback.fst f (tb k K) ⁻¹' idC L = idC (L.baseChange (tb k K)) := by
  set p := pullback.fst f (tb k K)
  set L' := L.baseChange (tb k K)
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨s, hys⟩ := exists_mem_image_connectedComponent L y
    set h := (transl L' s).homeomorph
    set E := h '' idC L'
    have hEclopen : IsClopen E :=
      ⟨h.isClosed_image.mpr (isClopen_idC L').1, h.isOpen_image.mpr (isClopen_idC L').2⟩
    have hEconn : IsPreconnected (α := _) E :=
      (isConnected_idC L').isPreconnected.image _ h.continuous.continuousOn
    have hpE_open : IsOpen (p '' E) := p.isOpenMap _ hEclopen.2
    have hpE_closed : IsClosed (p '' E) := p.isClosedMap _ hEclopen.1
    have hpE_conn : IsPreconnected (α := _) (p '' E) := hEconn.image _ p.continuous.continuousOn
    have hpE_eq : p '' E = connectedComponent (p y) :=
      eq_connectedComponent_of_isClopen_of_isPreconnected ⟨hpE_closed, hpE_open⟩ hpE_conn
        ⟨y, hys, rfl⟩
    have hidC : idC L = connectedComponent (p y) := connectedComponent_eq hy
    have he : ePt L ∈ p '' E := by rw [hpE_eq, ← hidC]; exact ePt_mem_idC L
    obtain ⟨z, hzE, hz⟩ := he
    have hz' : z = ePt L' := eq_ePt_of_fst_eq L (tb k K) hz
    have h1 : E = connectedComponent (h (ePt L')) := homeomorph_image_connectedComponent h _
    have hmem : ePt L' ∈ connectedComponent (h (ePt L')) := by rw [← h1, ← hz']; exact hzE
    have hE : E = idC L' := by rw [h1, idC]; exact connectedComponent_eq hmem
    rw [← hE]; exact hys
  · rw [idC, idC, ← fst_ePt_baseChange L (tb k K)]
    exact Set.image_subset_iff.mp (p.continuous.image_connectedComponent_subset _)

end AlgClosure

section Geometric

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)


open GoodReductionJacobian.RelativeGroupLaw in
theorem isIrreducible_idC_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] {G' : Scheme.{u}}
    {f' : G' ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType f'] [QuasiCompact f']
    (L' : RelativeGroupLaw K f') : IsIrreducible (idC L') := by
  obtain ⟨G₀', i, -, -, -, hirr, hrange, -⟩ :=
    exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      K L'
  have := hirr
  have h : idC L' = Set.range i := by rw [hrange]; rfl
  rw [h, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ i.continuous.continuousOn

theorem irreducibleSpace_G₀_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    {G' : Scheme.{u}} {f' : G' ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType f']
    [QuasiCompact f'] (L' : RelativeGroupLaw K f') : IrreducibleSpace (G₀ L') := by
  have h : IsIrreducible (Set.range (ι₀ L')) := by
    rw [range_ι₀]; exact isIrreducible_idC_of_isAlgClosed L'
  have e : Set.range (ι₀ L') ≃ₜ G₀ L' := ((ι₀ L').isEmbedding.toHomeomorph).symm
  have := Subtype.irreducibleSpace h
  exact e.irreducibleSpace_iff.mp inferInstance

theorem geometricallyIrreducible_f₀_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    {G' : Scheme.{u}} {f' : G' ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType f']
    [QuasiCompact f'] (L' : RelativeGroupLaw K f') : GeometricallyIrreducible (f₀ L') := by
  have := irreducibleSpace_G₀_of_isAlgClosed L'
  exact AlgebraicGeometry.GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed (f₀ L')

theorem geometricallyIrreducible_of_snd {X : Scheme.{u}} (h : X ⟶ Spec (CommRingCat.of k))
    {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) [Surjective t]
    [hgi : GeometricallyIrreducible (pullback.snd h t)] : GeometricallyIrreducible h := by
  refine ⟨(geometrically_iff_of_isClosedUnderIsomorphisms (P := (IrreducibleSpace ·))).mpr
    fun K' _ y => ?_⟩
  let W : Scheme.{u} := pullback y t
  have : Nonempty ↥W := by
    obtain ⟨w, -⟩ := (pullback.fst y t).surjective (IsLocalRing.closedPoint K')
    exact ⟨w⟩
  let w : ↥W := Classical.arbitrary _
  let m : Spec (W.residueField w) ⟶ W := W.fromSpecResidueField w
  have h1 : IrreducibleSpace ↥(pullback (pullback.snd h t) (m ≫ pullback.snd y t)) :=
    pullback_of_geometrically hgi.1 _ _
  have h2 : IrreducibleSpace ↥(pullback h ((m ≫ pullback.snd y t) ≫ t)) :=
    (pullbackLeftPullbackSndIso h t (m ≫ pullback.snd y t)).hom.homeomorph.irreducibleSpace_iff.mp
      h1
  have heq : (m ≫ pullback.snd y t) ≫ t = (m ≫ pullback.fst y t) ≫ y := by
    simp only [Category.assoc, pullback.condition]
  have h3 : IrreducibleSpace ↥(pullback h ((m ≫ pullback.fst y t) ≫ y)) :=
    (pullback.congrHom (rfl : h = h) heq).hom.homeomorph.irreducibleSpace_iff.mp h2
  have h4 : IrreducibleSpace ↥(pullback (pullback.snd h y) (m ≫ pullback.fst y t)) :=
    (pullbackLeftPullbackSndIso h y (m ≫ pullback.fst y t)).hom.homeomorph.irreducibleSpace_iff.mpr
      h3
  have : Surjective (m ≫ pullback.fst y t) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have hs : Function.Surjective (pullback.fst (pullback.snd h y) (m ≫ pullback.fst y t)) :=
    (pullback.fst (pullback.snd h y) (m ≫ pullback.fst y t)).surjective
  have h5 : IsIrreducible (Set.univ : Set ↥(pullback h y)) := by
    rw [← hs.range_eq, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn
  exact (irreducibleSpace_def _).mpr h5

variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsIntegral k K]

theorem range_snd_ι₀_fst :
    Set.range (pullback.snd (ι₀ L) (pullback.fst f (tb k K))) = idC (L.baseChange (tb k K)) := by
  rw [Scheme.Pullback.range_snd, range_ι₀, preimage_idC_eq_idC]

def isoG₀b : pullback (ι₀ L) (pullback.fst f (tb k K)) ≅ G₀ (L.baseChange (tb k K)) :=
  IsOpenImmersion.isoOfRangeEq (pullback.snd (ι₀ L) (pullback.fst f (tb k K)))
    (ι₀ (L.baseChange (tb k K))) (by rw [range_snd_ι₀_fst, range_ι₀])
theorem isoG₀b_hom_ι₀ :
    (isoG₀b L (K := K)).hom ≫ ι₀ (L.baseChange (tb k K)) =
      pullback.snd (ι₀ L) (pullback.fst f (tb k K)) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem isoG₀b_hom_ι₀_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    (isoG₀b L (K := K)).hom ≫ ι₀ (L.baseChange (tb k K)) ≫ hᵣ = pullback.snd (ι₀ L) (pullback.fst f (tb k K)) ≫ hᵣ := by
  rw [← Category.assoc, isoG₀b_hom_ι₀] <;> simp only [Category.assoc]

theorem snd_f₀_tb_eq :
    pullback.snd (f₀ L) (tb k K) =
      (pullbackRightPullbackFstIso f (tb k K) (ι₀ L)).inv ≫ (isoG₀b L (K := K)).hom ≫
        f₀ (L.baseChange (tb k K)) := by
  rw [Iso.eq_inv_comp, pullbackRightPullbackFstIso_hom_snd, isoG₀b_hom_ι₀_assoc]

theorem geometricallyIrreducible_snd_f₀_tb :
    GeometricallyIrreducible (pullback.snd (f₀ L) (tb k K)) := by
  have : MorphismProperty.RespectsIso (@GeometricallyIrreducible.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [snd_f₀_tb_eq,
    MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible.{u}),
    MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible.{u})]
  exact geometricallyIrreducible_f₀_of_isAlgClosed _

scoped instance geometricallyIrreducible_f₀ : GeometricallyIrreducible (f₀ L) :=
  haveI := geometricallyIrreducible_snd_f₀_tb L (K := AlgebraicClosure k)
  geometricallyIrreducible_of_snd (f₀ L) (tb k (AlgebraicClosure k))

scoped instance geometricallyConnected_f₀ : GeometricallyConnected (f₀ L) :=
  AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected (f₀ L)

scoped instance irreducibleSpace_G₀ : IrreducibleSpace (G₀ L) :=
  GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f₀ L)

end Geometric

section Compat

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)

theorem preimage_range_ι₀_eq {K : Type u} [Field K]
    (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    pullback.fst f t ⁻¹' Set.range (ι₀ L) = connectedComponent (ePt (L.baseChange t)) := by
  have hconn : IsPreconnected (α := _) (pullback.fst f t ⁻¹' Set.range (ι₀ L)) := by
    rw [← Scheme.Pullback.range_snd]
    have : ConnectedSpace ↥(pullback (ι₀ L) (pullback.fst f t)) :=
      (pullbackRightPullbackFstIso f t (ι₀ L)).hom.homeomorph.connectedSpace_iff.mpr inferInstance
    exact isPreconnected_range (pullback.snd (ι₀ L) (pullback.fst f t)).continuous
  refine eq_connectedComponent_of_isClopen_of_isPreconnected ?_ hconn ?_
  · rw [range_ι₀]; exact isClopen_preimage_idC L t
  · rw [range_ι₀]; exact ePt_baseChange_mem_preimage L t

end Compat

section Law

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)


def toG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (f₀ L)) :
    SchemeHomOver t f :=
  ⟨x.1 ≫ ι₀ L, by rw [Category.assoc]; exact x.2⟩
@[local simp]
theorem toG_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (f₀ L)) :
    (toG L x).1 = x.1 ≫ ι₀ L := rfl

theorem toG_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} :
    Function.Injective (toG L (T := T) (t := t)) := by
  intro x y h
  exact Subtype.ext ((cancel_mono (ι₀ L)).mp (congrArg Subtype.val h))

theorem toG_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t (f₀ L)) :
    toG L (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
      GoodReductionJacobian.schemeHomOverComp ψ hψ (toG L x) :=
  Subtype.ext (Category.assoc _ _ _)
@[local simp]
theorem toG_liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (y : SchemeHomOver t f)
    (hy : Set.range y.1 ⊆ idC L) : toG L (liftPt L y hy) = y :=
  Subtype.ext (liftPt_coe_ι₀ _ _ _)

def M : pullback (f₀ L) (f₀ L) ⟶ G :=
  (L.mul (pullback.fst (f₀ L) (f₀ L) ≫ f₀ L)
    ⟨pullback.fst _ _ ≫ ι₀ L, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ ι₀ L, by simpa using pullback.condition.symm⟩).1

theorem lift_M {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (a b : T ⟶ G₀ L) (ha : a ≫ f₀ L = t) (hb : b ≫ f₀ L = t) :
    pullback.lift a b (ha.trans hb.symm) ≫ M L =
      (L.mul t ⟨a ≫ ι₀ L, by simpa using ha⟩ ⟨b ≫ ι₀ L, by simpa using hb⟩).1 := by
  have hψ : pullback.lift a b (ha.trans hb.symm) ≫ (pullback.fst (f₀ L) (f₀ L) ≫ f₀ L) = t := by
    rw [pullback.lift_fst_assoc, ha]
  have hnat := L.mul_natural _ t (pullback.lift a b (ha.trans hb.symm)) hψ
    ⟨pullback.fst _ _ ≫ ι₀ L, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ ι₀ L, by simpa using pullback.condition.symm⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.fst _ _ ≫ ι₀ L, Category.assoc _ _ _⟩ : SchemeHomOver _ f) =
      ⟨a ≫ ι₀ L, by simpa using ha⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_fst])
  have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.snd _ _ ≫ ι₀ L, by simpa using pullback.condition.symm⟩ : SchemeHomOver _ f) =
      ⟨b ≫ ι₀ L, by simpa using hb⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_snd])
  rw [h1, h2] at hnat
  exact congrArg Subtype.val hnat

theorem range_M_subset : Set.range (M L) ⊆ idC L := by
  have hconn : IsPreconnected (α := _) (Set.range (M L)) := isPreconnected_range (M L).continuous
  have he : ePt L ∈ Set.range (M L) := by
    have hj := lift_M L (𝟙 (Spec (CommRingCat.of k))) (e₀ L).1 (e₀ L).1 (e₀ L).2 (e₀ L).2
    have h1 : (⟨(e₀ L).1 ≫ ι₀ L, by simpa using (e₀ L).2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) = L.one (𝟙 (Spec (CommRingCat.of k))) :=
      Subtype.ext (liftPt_coe_ι₀ _ _ _)
    rw [h1, L.mul_one] at hj
    exact ⟨pullback.lift (e₀ L).1 (e₀ L).1 (((e₀ L).2).trans ((e₀ L).2).symm)
      (IsLocalRing.closedPoint k), by erw [← Scheme.Hom.comp_apply, hj]⟩
  exact hconn.subset_connectedComponent he

theorem range_mul_toG_subset {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (f₀ L)) :
    Set.range (L.mul t (toG L x) (toG L y)).1 ⊆ idC L := by
  have h : (L.mul t (toG L x) (toG L y)).1 = pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ M L := by
    rw [lift_M L t x.1 y.1 x.2 y.2]; rfl
  rw [h, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans (range_M_subset L)
omit [LocallyOfFiniteType f] [QuasiCompact f] in
theorem range_one_subset {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    Set.range (L.one t).1 ⊆ idC L := by
  rw [← const_one L t, const_coe, Scheme.Hom.comp_base, TopCat.coe_comp]
  refine (Set.range_comp_subset_range _ _).trans ?_
  rw [range_coe_eq]
  exact Set.singleton_subset_iff.mpr (ePt_mem_idC L)

theorem range_ι₀_invN_subset : Set.range (ι₀ L ≫ invN L) ⊆ idC L := by
  let h : G ≃ₜ G := (invN L).homeomorph
  have h1 : h '' idC L = idC L := by
    rw [idC, homeomorph_image_connectedComponent]
    change connectedComponent (invN L (ePt L)) = _
    rw [invN_ePt]
  rintro _ ⟨a, rfl⟩
  rw [← h1]
  exact ⟨ι₀ L a, ι₀_apply_mem L a, rfl⟩

theorem range_inv_toG_subset {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t (f₀ L)) :
    Set.range (L.inv t (toG L x)).1 ⊆ idC L := by
  rw [← comp_invN L (toG L x), toG_coe, Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans (range_ι₀_invN_subset L)

def mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (f₀ L)) :
    SchemeHomOver t (f₀ L) :=
  liftPt L (L.mul t (toG L x) (toG L y)) (range_mul_toG_subset L t x y)

theorem toG_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (f₀ L)) :
    toG L (mulPt L t x y) = L.mul t (toG L x) (toG L y) :=
  toG_liftPt _ _ _

def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) : SchemeHomOver t (f₀ L) :=
  liftPt L (L.one t) (range_one_subset L t)

theorem toG_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    toG L (onePt L t) = L.one t :=
  toG_liftPt _ _ _

def invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (f₀ L)) :
    SchemeHomOver t (f₀ L) :=
  liftPt L (L.inv t (toG L x)) (range_inv_toG_subset L t x)

theorem toG_invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t (f₀ L)) : toG L (invPt L t x) = L.inv t (toG L x) :=
  toG_liftPt _ _ _

def law₀ : RelativeGroupLaw k (f₀ L) where
  mul t x y := mulPt L t x y
  one t := onePt L t
  inv t x := invPt L t x
  mul_assoc t x y z := by
    apply toG_injective L
    simp only [toG_mulPt]
    exact L.mul_assoc t _ _ _
  one_mul t x := by
    apply toG_injective L
    simp only [toG_mulPt, toG_onePt]
    exact L.one_mul t _
  mul_one t x := by
    apply toG_injective L
    simp only [toG_mulPt, toG_onePt]
    exact L.mul_one t _
  inv_mul_cancel t x := by
    apply toG_injective L
    simp only [toG_mulPt, toG_invPt, toG_onePt]
    exact L.inv_mul_cancel t _
  mul_natural t t' ψ hψ x y := by
    apply toG_injective L
    rw [toG_transition]
    simp only [toG_mulPt]
    rw [L.mul_natural t t' ψ hψ, toG_transition, toG_transition]

theorem toG_law₀_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (f₀ L)) :
    toG L ((law₀ L).mul t x y) = L.mul t (toG L x) (toG L y) :=
  toG_mulPt L t x y

theorem hom_ι₀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (f₀ L)) :
    NeronModelInfra.schemeHomOverComp ((law₀ L).mul t x y) (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f) =
      L.mul t (NeronModelInfra.schemeHomOverComp x (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f))
        (NeronModelInfra.schemeHomOverComp y (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f)) :=
  toG_law₀_mul L t x y

theorem isCommutative_law₀ (hc : L.IsCommutative) : (law₀ L).IsCommutative := by
  intro T t x y
  apply toG_injective L
  rw [toG_law₀_mul, toG_law₀_mul]
  exact hc t _ _

end Law

section FiniteIndex

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)


omit [LocallyOfFiniteType f] [QuasiCompact f] in
theorem clpt_mul_inv_mem_idC (x s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hs : clpt s ∈ connectedComponent (clpt x))
  :
    clpt (L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x) ∈ idC L := by
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let φ : G ≃ₜ G := (transl L (L.inv (𝟙 (Spec (CommRingCat.of k))) s)).homeomorph
  have h1 : φ (clpt s) = ePt L := by
    change transl L (L.inv (𝟙 (Spec (CommRingCat.of k))) s) (clpt s) = _
    rw [transl_clpt, show L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) s = L.one (𝟙 (Spec (CommRingCat.of k))) from inv_mul_cancel s]
  have h2 : φ (clpt x) = clpt (L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x) := by
    change transl L (L.inv (𝟙 (Spec (CommRingCat.of k))) s) (clpt x) = _
    rw [transl_clpt]
  have h3 : φ '' connectedComponent (clpt s) = idC L := by
    rw [homeomorph_image_connectedComponent, h1]; rfl
  rw [← h2, ← h3]
  refine ⟨clpt x, ?_, rfl⟩
  rw [← connectedComponent_eq hs]
  exact mem_connectedComponent

theorem exists_finite_cosets :
    ∃ S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f), S.Finite ∧
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, ∃ s ∈ S, ∃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (f₀ L),
        x = L.mul (𝟙 (Spec (CommRingCat.of k))) s (NeronModelInfra.schemeHomOverComp a (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f))
          := by
  classical
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  have : Finite (irreducibleComponents G) := (finite_irreducibleComponents (f := f)).to_subtype
  let I := {Z : irreducibleComponents G // ∃ s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, clpt s ∈ (Z : Set G)}
  choose rep hrep using fun Z : I => Z.2
  refine ⟨Set.range rep, Set.finite_range rep, fun x => ?_⟩
  let Z : irreducibleComponents G :=
    ⟨irreducibleComponent (clpt x), irreducibleComponent_mem_irreducibleComponents _⟩
  let ZI : I := ⟨Z, x, mem_irreducibleComponent⟩
  let s := rep ZI
  have hsZ : clpt s ∈ irreducibleComponent (clpt x) := hrep ZI
  have hs : clpt s ∈ connectedComponent (clpt x) :=
    irreducibleComponent_subset_connectedComponent hsZ
  have hy := clpt_mul_inv_mem_idC L x s hs
  let a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (f₀ L) :=
    liftPt L (L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x) (by
      rw [range_coe_eq]; exact Set.singleton_subset_iff.mpr hy)
  refine ⟨s, ⟨ZI, rfl⟩, a, ?_⟩
  have ha : NeronModelInfra.schemeHomOverComp a (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f) =
      L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x :=
    Subtype.ext (liftPt_coe_ι₀ _ _ _)
  rw [ha]
  change x = s * (s⁻¹ * x)
  rw [mul_inv_cancel_left]

end FiniteIndex

end P2mIdCompField

end
end RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian


open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent in
open P2mIdCompField in
theorem exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
    (k : Type u) [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f) :
    ∃ (G₀ : Scheme.{u}) (i : G₀ ⟶ G) (L₀ : RelativeGroupLaw k (i ≫ f)),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧ IrreducibleSpace G₀ ∧
      GeometricallyIrreducible (i ≫ f) ∧ GeometricallyConnected (i ≫ f) ∧
      Set.range i =
        connectedComponent ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)) ∧
      (∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)),
        pullback.fst f t ⁻¹' Set.range i =
          connectedComponent
            (((L.baseChange t).one (𝟙 (Spec (CommRingCat.of K)))).1 (IsLocalRing.closedPoint K))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      (L.IsCommutative → L₀.IsCommutative) ∧
      ∃ S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f), S.Finite ∧
        ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
          ∃ s ∈ S, ∃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f),
            x = L.mul (𝟙 (Spec (CommRingCat.of k))) s
              (NeronModelInfra.schemeHomOverComp a (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
  obtain ⟨S, hS, hcos⟩ := exists_finite_cosets L
  exact ⟨G₀ L, ι₀ L, law₀ L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, range_ι₀ L, fun K _ t => preimage_range_ι₀_eq L t, fun t x y => hom_ι₀ L t x y,
    isCommutative_law₀ L, S, hS, hcos⟩
end GoodReductionJacobian.RelativeGroupLaw
end ProofImplementation

end Src_DotTwoIdentityNYLL09

section Src_DotTwoQuotientInertiaPort01

section

namespace AbelianVarieties
namespace NOSProofs
namespace QuotientConnectedFibres

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace ConnectedFibres

variable {k : Type u} [Field k]

section grp

variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))

lemma mul_inv_mul_cancel (x y : SchemeHomOver t f) :
    L.mul t x (L.mul t (L.inv t x) y) = y := by
  rw [← L.mul_assoc, L.mul_inv_cancel, L.one_mul]

end grp

section main

variable {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G)
  {Q : Scheme.{u}} {fQ : Q ⟶ Spec (CommRingCat.of k)} (LQ : RelativeGroupLaw k fQ)
  (q : SchemeHomOver f fQ)
  (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
      LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
  (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
      ∃ y : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)

include hq in
lemma comp_one_eq_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    NeronModelInfra.schemeHomOverComp (L.one t) q = LQ.one t :=
  AbelianVarieties.NOSProofs.KernelTorsor.Torsor.map_one L LQ q hq t

include hq in
lemma comp_inv_mul_eq_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t f)
    (h : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp y q) :
    NeronModelInfra.schemeHomOverComp (L.mul t (L.inv t x) y) q = LQ.one t := by
  rw [hq, ← h, ← hq, L.inv_mul_cancel, comp_one_eq_one L LQ q hq]

include hq hker in
theorem connectedSpace_pullback [GeometricallyConnected (i ≫ f)] [Surjective q.1]
    {K : Type u} [Field K] (y : Spec (CommRingCat.of K) ⟶ Q) :
    ConnectedSpace ↑(pullback q.1 y) := by
  classical
  let F : Scheme.{u} := pullback q.1 y
  let prG : F ⟶ G := pullback.fst q.1 y
  let prK : F ⟶ Spec (CommRingCat.of K) := pullback.snd q.1 y
  have hcond : prG ≫ q.1 = prK ≫ y := pullback.condition
  have hqf : q.1 ≫ fQ = f := q.2
  obtain ⟨s0⟩ : Nonempty ↑(Spec (CommRingCat.of K)) := inferInstance
  obtain ⟨p, -⟩ := prK.surjective s0
  let pt : Spec (F.residueField p) ⟶ F := F.fromSpecResidueField p
  let σ : Spec (F.residueField p) ⟶ Spec (CommRingCat.of k) := pt ≫ prK ≫ y ≫ fQ
  let NK : Scheme.{u} := pullback (i ≫ f) σ
  have hNK : ConnectedSpace ↑NK :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := i ≫ f))
      _ σ
  let tN : NK ⟶ Spec (CommRingCat.of k) := pullback.snd (i ≫ f) σ ≫ σ
  have hNcond : pullback.fst (i ≫ f) σ ≫ i ≫ f = pullback.snd (i ≫ f) σ ≫ σ := by
    simpa only [Category.assoc] using (pullback.condition (f := i ≫ f) (g := σ))
  let x1 : SchemeHomOver tN f :=
    ⟨pullback.snd (i ≫ f) σ ≫ pt ≫ prG, by
      simp only [tN, σ, Category.assoc, ← hqf]
      have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hcond; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [hra1]⟩
  let x2 : SchemeHomOver tN f := ⟨pullback.fst (i ≫ f) σ ≫ i, by
      simp only [tN, Category.assoc]; exact hNcond⟩
  have hx2 : NeronModelInfra.schemeHomOverComp x2 q = LQ.one tN := by
    refine (hker tN x2).mpr ⟨⟨pullback.fst (i ≫ f) σ, hNcond⟩, ?_⟩
    exact Subtype.ext rfl
  let θG : NK ⟶ G := (L.mul tN x1 x2).1
  have hθG : θG ≫ q.1 = (pullback.snd (i ≫ f) σ ≫ pt ≫ prK) ≫ y := by
    have h1 : θG ≫ q.1 = (NeronModelInfra.schemeHomOverComp (L.mul tN x1 x2) q).1 := rfl
    rw [h1, hq, hx2, LQ.mul_one]
    change (pullback.snd (i ≫ f) σ ≫ pt ≫ prG) ≫ q.1 = _
    simp only [Category.assoc, hcond]
  let θ : NK ⟶ F := pullback.lift θG (pullback.snd (i ≫ f) σ ≫ pt ≫ prK) hθG
  let FK : Scheme.{u} := pullback prK (pt ≫ prK)
  let π : FK ⟶ F := pullback.fst prK (pt ≫ prK)
  have hFKcond : π ≫ prK = pullback.snd prK (pt ≫ prK) ≫ pt ≫ prK := pullback.condition
  have hπ : Function.Surjective π := π.surjective
  let tF : FK ⟶ Spec (CommRingCat.of k) := π ≫ prK ≫ y ≫ fQ
  let uu : SchemeHomOver tF f := ⟨π ≫ prG, by
      simp only [tF, Category.assoc, ← hqf]
      have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hcond; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [hra2]⟩
  let pK : SchemeHomOver tF f := ⟨pullback.snd prK (pt ≫ prK) ≫ pt ≫ prG, by
      simp only [tF, Category.assoc, ← hqf]
      have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hcond; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hFKcond; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); rw [hra3, ← hra4]⟩
  have hpu : NeronModelInfra.schemeHomOverComp pK q = NeronModelInfra.schemeHomOverComp uu q := by
    apply Subtype.ext
    change (pullback.snd prK (pt ≫ prK) ≫ pt ≫ prG) ≫ q.1 = (π ≫ prG) ≫ q.1
    simp only [Category.assoc, hcond]
    have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hFKcond; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra5); rw [← hra5]
  have hx : NeronModelInfra.schemeHomOverComp (L.mul tF (L.inv tF pK) uu) q = LQ.one tF :=
    comp_inv_mul_eq_one L LQ q hq tF pK uu hpu
  obtain ⟨n, hn⟩ := (hker tF _).mp hx
  have hn1 : n.1 ≫ i = (L.mul tF (L.inv tF pK) uu).1 := congrArg Subtype.val hn
  have hψw : n.1 ≫ i ≫ f = pullback.snd prK (pt ≫ prK) ≫ σ := by
    rw [n.2]
    simp only [tF, σ]
    have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hFKcond; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra6); rw [← hra6]
  let ψ : FK ⟶ NK := pullback.lift n.1 (pullback.snd prK (pt ≫ prK)) hψw
  have hψt : ψ ≫ tN = tF := by
    simp only [ψ, tN, pullback.lift_snd_assoc, tF, σ]
    have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hFKcond; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra7); rw [← hra7]
  have hψθG : ψ ≫ θG = π ≫ prG := by
    have hnat := L.mul_natural tN tF ψ hψt x1 x2
    have e1 : GoodReductionJacobian.schemeHomOverComp ψ hψt x1 = pK := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, x1, pK, ψ, pullback.lift_snd_assoc]
    have e2 : GoodReductionJacobian.schemeHomOverComp ψ hψt x2 = L.mul tF (L.inv tF pK) uu := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, x2, ψ, pullback.lift_fst_assoc]
      exact hn1
    have hval := congrArg Subtype.val hnat
    rw [e1, e2, mul_inv_mul_cancel L tF pK uu] at hval
    simpa only [GoodReductionJacobian.schemeHomOverComp_coe] using hval
  have hψθ : ψ ≫ θ = π := by
    apply pullback.hom_ext
    · simp only [θ, Category.assoc, pullback.lift_fst]
      exact hψθG
    · simp only [θ, Category.assoc, pullback.lift_snd]
      simp only [ψ, pullback.lift_snd_assoc]
      exact hFKcond.symm
  have hθ : Function.Surjective θ := by
    intro z
    obtain ⟨w, rfl⟩ := hπ z
    exact ⟨ψ w, by rw [← Scheme.Hom.comp_apply, hψθ]⟩
  exact hθ.connectedSpace θ.continuous

include hq hker in
theorem geometricallyConnected [GeometricallyConnected (i ≫ f)] [Surjective q.1] :
    GeometricallyConnected q.1 := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : ConnectedSpace ↑(pullback q.1 y) := connectedSpace_pullback L i LQ q hq hker y
  exact (h.isoPullback.inv.surjective).connectedSpace h.isoPullback.inv.continuous

include hq hker in
theorem connectedSpace_preimage [GeometricallyConnected (i ≫ f)] [Surjective q.1]
    (h : ℕ) [SmoothOfRelativeDimension h q.1]
    {M : Scheme.{u}} (j : M ⟶ Q) [ConnectedSpace ↑M] :
    ConnectedSpace ↑(pullback j q.1) := by
  have : GeometricallyConnected q.1 := geometricallyConnected L i LQ q hq hker
  have : Smooth q.1 := SmoothOfRelativeDimension.smooth h q.1
  have : UniversallyOpen q.1 := inferInstance
  infer_instance

end main

end ConnectedFibres

end QuotientConnectedFibres
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.QuotientConnectedFibres
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
theorem GoodReductionJacobian.RelativeGroupLaw.connectedSpace_pullback_of_comp_eq_one_iff
    (k : Type u) [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    [IsAffine N] [GeometricallyConnected (i ≫ f)]
    (h : ℕ) [SmoothOfRelativeDimension h q.1] [Surjective q.1] [QuasiCompact q.1]
    {M : Scheme.{u}} (j : M ⟶ Q) [IsClosedImmersion j] [ConnectedSpace M] :
    ConnectedSpace ↥(pullback q.1 j) := by
  have : GeometricallyConnected q.1 := ConnectedFibres.geometricallyConnected L i LQ q hq hker
  have : Smooth q.1 := SmoothOfRelativeDimension.smooth h q.1
  have : UniversallyOpen q.1 := inferInstance
  infer_instance

end

section
namespace AbelianVarieties
namespace NOSProofs
namespace QuotientConnectedFibres
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

end QuotientConnectedFibres
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace QuotientEquivalence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace SubgroupAction

open GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)}

theorem mul_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of
    R)} (h : t = t')
    (v w : T ⟶ G) (hv : v ≫ f = t) (hw : w ≫ f = t) (hv' : v ≫ f = t') (hw' : w ≫ f = t') :
    (L.mul t ⟨v, hv⟩ ⟨w, hw⟩).1 = (L.mul t' ⟨v, hv'⟩ ⟨w, hw'⟩).1 := by
  subst h; rfl

theorem inv_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of
    R)} (h : t = t')
    (v : T ⟶ G) (hv : v ≫ f = t) (hv' : v ≫ f = t') :
    (L.inv t ⟨v, hv⟩).1 = (L.inv t' ⟨v, hv'⟩).1 := by
  subst h; rfl

variable (L : RelativeGroupLaw R f) {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw R (i ≫ f))

theorem hom_one
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (LN.one t) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = L.one t :=
  AbelianVarieties.NOSProofs.KernelTorsor.Torsor.map_one LN L ⟨i, rfl⟩ hi t

theorem hom_inv
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : SchemeHomOver t (i ≫ f)) :
    NeronModelInfra.schemeHomOverComp (LN.inv t n) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      L.inv t (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) :=
  AbelianVarieties.NOSProofs.KernelTorsor.Torsor.map_inv LN L ⟨i, rfl⟩ hi t n

theorem comp_action {T : Scheme.{u}} (φ : T ⟶ pullback (i ≫ f) f) :
    φ ≫ L.action i =
      (L.mul (φ ≫ actionSource f i)
        (GoodReductionJacobian.schemeHomOverComp φ rfl (L.actionFstPoint i))
        (GoodReductionJacobian.schemeHomOverComp φ rfl (L.actionSndPoint i))).1 :=
  congrArg Subtype.val (L.mul_natural _ _ φ rfl (L.actionFstPoint i) (L.actionSndPoint i))

theorem comp_action' {T : Scheme.{u}} (φ : T ⟶ pullback (i ≫ f) f) (t : T ⟶ Spec (CommRingCat.of R))
    (ht : φ ≫ actionSource f i = t) :
    φ ≫ L.action i =
      (L.mul t ⟨φ ≫ pullback.fst (i ≫ f) f ≫ i, by rw [← ht, Category.assoc, Category.assoc,
        pullback.condition]⟩
        ⟨φ ≫ pullback.snd (i ≫ f) f, by rw [← ht, Category.assoc]⟩).1 := by
  rw [comp_action L i φ]
  exact mul_val_congr L ht _ _ _ _ _ _

end SubgroupAction

end

open SubgroupAction GoodReductionJacobian.RelativeGroupLaw in
theorem
    GoodReductionJacobian.RelativeGroupLaw.action_shear_and_equivalence_of_isClosedImmersion
    {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)} (L :
      RelativeGroupLaw R f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw R (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    L.action i ≫ f = CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ f ∧
    (∃ σ : CategoryTheory.Limits.pullback (i ≫ f) f ≅ CategoryTheory.Limits.pullback (i ≫ f) f,
      σ.hom ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = L.action i ∧
      σ.hom ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) f = CategoryTheory.Limits.pullback.fst (i ≫
        f) f) ∧
    (∀ {T : Scheme.{u}} (a b : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f),
      a ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = b ≫ CategoryTheory.Limits.pullback.snd (i ≫
        f) f → a ≫ L.action i = b ≫ L.action i → a = b) ∧
    (∀ T : Scheme.{u}, Equivalence fun x y : T ⟶ G =>
      ∃ φ : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f, φ ≫ CategoryTheory.Limits.pullback.snd (i
        ≫ f) f = x ∧ φ ≫ L.action i = y) := by
  obtain ⟨σ, hσfst, hσsnd⟩ :=
    L.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul (i ≫ f) ⟨i, rfl⟩
  have hσaction : σ.hom ≫ pullback.snd (i ≫ f) f = L.action i := by
    rw [hσsnd, L.action_def]
    exact mul_val_congr L (pullback.condition (f := i ≫ f) (g := f)) _ _ _ _ _ _
  refine ⟨L.action_over i, ⟨σ, hσaction, hσfst⟩, ?_, ?_⟩
  · intro T a b hs ht
    apply pullback.hom_ext _ hs
    let t : T ⟶ Spec (CommRingCat.of R) := a ≫ actionSource f i
    have hbt : b ≫ actionSource f i = t := by
      change b ≫ pullback.snd (i ≫ f) f ≫ f = a ≫ pullback.snd (i ≫ f) f ≫ f
      rw [← Category.assoc, ← hs, Category.assoc]
    rw [comp_action' L i a t rfl, comp_action' L i b t hbt] at ht
    let : Group (SchemeHomOver t f) := L.pointGroup t
    have hx : (⟨b ≫ pullback.snd (i ≫ f) f, by rw [← hbt, Category.assoc]⟩ : SchemeHomOver t f) =
        ⟨a ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc]⟩ := Subtype.ext hs.symm
    rw [hx] at ht
    have := mul_right_cancel (G := SchemeHomOver t f) (Subtype.ext ht)
    have h1 : (a ≫ pullback.fst (i ≫ f) f) ≫ i = (b ≫ pullback.fst (i ≫ f) f) ≫ i := by
      simpa only [Category.assoc] using congrArg Subtype.val this
    exact (cancel_mono i).mp h1
  · intro T
    refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · refine ⟨pullback.lift (LN.one (x ≫ f)).1 x (LN.one (x ≫ f)).2, pullback.lift_snd _ _ _, ?_⟩
      rw [comp_action' L i _ (x ≫ f) (by
        change pullback.lift (LN.one (x ≫ f)).1 x (LN.one (x ≫ f)).2 ≫ pullback.snd (i ≫ f) f ≫ f =
          x ≫ f
        rw [← Category.assoc, pullback.lift_snd])]
      have key : L.mul (x ≫ f) (NeronModelInfra.schemeHomOverComp (LN.one (x ≫ f)) ⟨i, rfl⟩) ⟨x,
        rfl⟩ = ⟨x, rfl⟩ := by
        rw [hom_one L i LN hi, L.one_mul]
      refine Eq.trans ?_ (congrArg Subtype.val key)
      congr 2 <;> apply Subtype.ext
      · change pullback.lift (LN.one (x ≫ f)).1 x _ ≫ pullback.fst (i ≫ f) f ≫ i = (LN.one (x ≫
        f)).1 ≫ i
        rw [← Category.assoc, pullback.lift_fst]
      · exact pullback.lift_snd _ _ _
    · obtain ⟨φ, rfl, rfl⟩ := hxy
      let t : T ⟶ Spec (CommRingCat.of R) := φ ≫ actionSource f i
      let n : SchemeHomOver t (i ≫ f) := ⟨φ ≫ pullback.fst (i ≫ f) f, by
        change (φ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = φ ≫ pullback.snd (i ≫ f) f ≫ f
        rw [Category.assoc, pullback.condition]⟩
      let x : SchemeHomOver t f := ⟨φ ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc]⟩
      have hact : φ ≫ L.action i = (L.mul t (NeronModelInfra.schemeHomOverComp n ⟨i, rfl⟩) x).1 :=
        (comp_action' L i φ t rfl).trans (mul_val_congr L rfl _ _ _ _ _ _)
      refine ⟨pullback.lift (LN.inv t n).1 (φ ≫ L.action i)
        (by rw [(LN.inv t n).2, Category.assoc, L.action_over]), pullback.lift_snd _ _ _, ?_⟩
      have hsrc : pullback.lift (LN.inv t n).1 (φ ≫ L.action i)
          (by rw [(LN.inv t n).2, Category.assoc, L.action_over]) ≫ actionSource f i = t := by
        change _ ≫ pullback.snd (i ≫ f) f ≫ f = t
        rw [← Category.assoc, pullback.lift_snd, Category.assoc, L.action_over]
      rw [comp_action' L i _ t hsrc]
      have key : L.mul t (NeronModelInfra.schemeHomOverComp (LN.inv t n) ⟨i, rfl⟩)
          (L.mul t (NeronModelInfra.schemeHomOverComp n ⟨i, rfl⟩) x) = x := by
        rw [hom_inv L i LN hi, ← L.mul_assoc, L.inv_mul_cancel, L.one_mul]
      refine Eq.trans ?_ (congrArg Subtype.val key)
      congr 2 <;> apply Subtype.ext
      · change pullback.lift (LN.inv t n).1 (φ ≫ L.action i) _ ≫ pullback.fst (i ≫ f) f ≫ i =
        (LN.inv t n).1 ≫ i
        rw [← Category.assoc, pullback.lift_fst]
      · change pullback.lift (LN.inv t n).1 (φ ≫ L.action i) _ ≫ pullback.snd (i ≫ f) f = (L.mul t _
        x).1
        rw [pullback.lift_snd, hact]
    · obtain ⟨φ, rfl, rfl⟩ := hxy
      obtain ⟨ψ, hψ, rfl⟩ := hyz
      let t : T ⟶ Spec (CommRingCat.of R) := φ ≫ actionSource f i
      let n₁ : SchemeHomOver t (i ≫ f) := ⟨φ ≫ pullback.fst (i ≫ f) f, by
        change (φ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = φ ≫ pullback.snd (i ≫ f) f ≫ f
        rw [Category.assoc, pullback.condition]⟩
      let x : SchemeHomOver t f := ⟨φ ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc]⟩
      have hψt : ψ ≫ actionSource f i = t := by
        change ψ ≫ pullback.snd (i ≫ f) f ≫ f = t
        rw [← Category.assoc, hψ, Category.assoc, L.action_over]
      let n₂ : SchemeHomOver t (i ≫ f) := ⟨ψ ≫ pullback.fst (i ≫ f) f, by
        rw [← hψt]
        change (ψ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = ψ ≫ pullback.snd (i ≫ f) f ≫ f
        rw [Category.assoc, pullback.condition]⟩
      have hact1 : φ ≫ L.action i = (L.mul t (NeronModelInfra.schemeHomOverComp n₁ ⟨i, rfl⟩) x).1 :=
        (comp_action' L i φ t rfl).trans (mul_val_congr L rfl _ _ _ _ _ _)
      have hact2 : ψ ≫ L.action i = (L.mul t (NeronModelInfra.schemeHomOverComp n₂ ⟨i, rfl⟩)
          (L.mul t (NeronModelInfra.schemeHomOverComp n₁ ⟨i, rfl⟩) x)).1 := by
        rw [comp_action' L i ψ t hψt]
        congr 2
        apply Subtype.ext
        change ψ ≫ pullback.snd (i ≫ f) f = _
        rw [hψ, hact1]
      refine ⟨pullback.lift (LN.mul t n₂ n₁).1 (φ ≫ pullback.snd (i ≫ f) f)
        (by rw [(LN.mul t n₂ n₁).2, Category.assoc]), pullback.lift_snd _ _ _, ?_⟩
      have hsrc : pullback.lift (LN.mul t n₂ n₁).1 (φ ≫ pullback.snd (i ≫ f) f)
          (by rw [(LN.mul t n₂ n₁).2, Category.assoc]) ≫ actionSource f i = t := by
        change _ ≫ pullback.snd (i ≫ f) f ≫ f = t
        rw [← Category.assoc, pullback.lift_snd, Category.assoc]
      rw [comp_action' L i _ t hsrc, hact2, ← L.mul_assoc, ← hi]
      congr 2 <;> apply Subtype.ext
      · change pullback.lift (LN.mul t n₂ n₁).1 _ _ ≫ pullback.fst (i ≫ f) f ≫ i = (LN.mul t n₂
        n₁).1 ≫ i
        rw [← Category.assoc, pullback.lift_fst]
      · exact pullback.lift_snd _ _ _

end QuotientEquivalence
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace QuotientSeparatedness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace ProductShear

variable {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)}

theorem inv_natural (L : RelativeGroupLaw R f) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) = L.inv t'
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) :=
  L.inv_natural t t' ψ hψ x

abbrev τ (f : G ⟶ Spec (CommRingCat.of R)) : pullback f f ⟶ Spec (CommRingCat.of R) := pullback.snd
    f f ≫ f

def pa (f : G ⟶ Spec (CommRingCat.of R)) : SchemeHomOver (τ f) f := ⟨pullback.fst f f,
    pullback.condition⟩

def pb (f : G ⟶ Spec (CommRingCat.of R)) : SchemeHomOver (τ f) f := ⟨pullback.snd f f, rfl⟩

def shearHom (L : RelativeGroupLaw R f) : pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.snd f f) (L.mul (τ f) (pa f) (pb f)).1 (by rw [(L.mul (τ f) (pa f) (pb
    f)).2])

def shearInv (L : RelativeGroupLaw R f) : pullback f f ⟶ pullback f f :=
  pullback.lift (L.mul (τ f) (pb f) (L.inv (τ f) (pa f))).1 (pullback.fst f f)
    (by rw [(L.mul (τ f) (pb f) (L.inv (τ f) (pa f))).2]; exact pullback.condition.symm)

@[local simp]
theorem shearHom_fst (L : RelativeGroupLaw R f) : shearHom L ≫ pullback.fst f f = pullback.snd f f
    :=
  pullback.lift_fst _ _ _
@[local simp]
theorem shearHom_snd (L : RelativeGroupLaw R f) :
    shearHom L ≫ pullback.snd f f = (L.mul (τ f) (pa f) (pb f)).1 := pullback.lift_snd _ _ _
@[local simp]
theorem shearInv_fst (L : RelativeGroupLaw R f) :
    shearInv L ≫ pullback.fst f f = (L.mul (τ f) (pb f) (L.inv (τ f) (pa f))).1 := pullback.lift_fst
      _ _ _
@[local simp]
theorem shearInv_snd (L : RelativeGroupLaw R f) : shearInv L ≫ pullback.snd f f = pullback.fst f f
    :=
  pullback.lift_snd _ _ _

theorem shearHom_τ (L : RelativeGroupLaw R f) : shearHom L ≫ τ f = τ f := by
  change shearHom L ≫ pullback.snd f f ≫ f = pullback.snd f f ≫ f
  rw [← Category.assoc, shearHom_snd, (L.mul (τ f) (pa f) (pb f)).2]

theorem shearInv_τ (L : RelativeGroupLaw R f) : shearInv L ≫ τ f = τ f := by
  change shearInv L ≫ pullback.snd f f ≫ f = pullback.snd f f ≫ f
  rw [← Category.assoc, shearInv_snd, pullback.condition]

def shear (L : RelativeGroupLaw R f) : pullback f f ≅ pullback f f where
  hom := shearHom L
  inv := shearInv L
  hom_inv_id := by
    have ha : GoodReductionJacobian.schemeHomOverComp (shearHom L) (shearHom_τ L) (pa f) = pb f :=
      Subtype.ext (shearHom_fst L)
    have hb : GoodReductionJacobian.schemeHomOverComp (shearHom L) (shearHom_τ L) (pb f) = L.mul (τ
      f) (pa f) (pb f) :=
      Subtype.ext (shearHom_snd L)
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, shearInv_fst]
      have := congrArg Subtype.val
        (L.mul_natural (τ f) (τ f) (shearHom L) (shearHom_τ L) (pb f) (L.inv (τ f) (pa f)))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this, inv_natural, ha, hb, L.mul_assoc, L.mul_inv_cancel, L.mul_one]
      rfl
    · rw [Category.id_comp, Category.assoc, shearInv_snd, shearHom_fst]
  inv_hom_id := by
    have ha : GoodReductionJacobian.schemeHomOverComp (shearInv L) (shearInv_τ L) (pa f) =
        L.mul (τ f) (pb f) (L.inv (τ f) (pa f)) := Subtype.ext (shearInv_fst L)
    have hb : GoodReductionJacobian.schemeHomOverComp (shearInv L) (shearInv_τ L) (pb f) = pa f :=
      Subtype.ext (shearInv_snd L)
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, shearHom_fst, shearInv_snd]
    · rw [Category.id_comp, Category.assoc, shearHom_snd]
      have := congrArg Subtype.val (L.mul_natural (τ f) (τ f) (shearInv L) (shearInv_τ L) (pa f) (pb
        f))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this, ha, hb, L.mul_assoc, L.inv_mul_cancel, L.mul_one]
      rfl

theorem lift_snd_action_eq (L : RelativeGroupLaw R f) {N : Scheme.{u}} (i : N ⟶ G)
    (hst : pullback.snd (i ≫ f) f ≫ f = L.action i ≫ f) :
    pullback.lift (pullback.snd (i ≫ f) f) (L.action i) hst =
      pullback.map (i ≫ f) f f f i (𝟙 G) (𝟙 _) ((Category.comp_id _).trans rfl) ((Category.comp_id
        _).trans (Category.id_comp _).symm) ≫
        (shear L).hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc]
    change _ = _ ≫ shearHom L ≫ _
    rw [shearHom_fst, pullback.lift_snd, Category.comp_id]
  · rw [pullback.lift_snd, Category.assoc]
    change _ = _ ≫ shearHom L ≫ _
    rw [shearHom_snd]
    set m := pullback.map (i ≫ f) f f f i (𝟙 G) (𝟙 _) ((Category.comp_id _).trans rfl)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hm : m ≫ τ f = GoodReductionJacobian.RelativeGroupLaw.actionSource f i := by
      change m ≫ pullback.snd f f ≫ f = pullback.snd (i ≫ f) f ≫ f
      rw [← Category.assoc, pullback.lift_snd, Category.comp_id]
    have := congrArg Subtype.val (L.mul_natural (τ f)
      (GoodReductionJacobian.RelativeGroupLaw.actionSource f i) m hm (pa f) (pb f))
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
    rw [this, L.action_def]
    congr 2
    · apply Subtype.ext
      change pullback.fst (i ≫ f) f ≫ i = m ≫ pullback.fst f f
      exact (pullback.lift_fst _ _ _).symm
    · apply Subtype.ext
      change pullback.snd (i ≫ f) f = m ≫ pullback.snd f f
      exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm

end ProductShear

end

end QuotientSeparatedness
end NOSProofs
end AbelianVarieties

namespace GoodReductionJacobian
namespace RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

open AbelianVarieties.NOSProofs.QuotientSeparatedness.ProductShear in
theorem isSeparated_and_quasiCompact_of_isPullback_action_of_surjective
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q) (hq : q ≫ fQ = f)
    [Flat q] [LocallyOfFinitePresentation q] [QuasiCompact q] [Surjective q]
    (hR : IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q q) :
    IsSeparated fQ ∧ QuasiCompact fQ := by
  constructor
  · subst hq
    have hst : pullback.snd (i ≫ q ≫ fQ) (q ≫ fQ) ≫ q ≫ fQ = L.action i ≫ q ≫ fQ := by
      have := congrArg (fun φ => φ ≫ fQ) hR.w
      simpa only [Category.assoc] using this
    let π := pullback.map (q ≫ fQ) (q ≫ fQ) fQ fQ q q (𝟙 _) (Category.comp_id _) (Category.comp_id
      _)
    let ρ := pullback.map q q (q ≫ fQ) (q ≫ fQ) (𝟙 G) (𝟙 G) fQ (Category.id_comp _).symm
      (Category.id_comp _).symm
    have hΔ := pullback_map_diagonal_isPullback q q fQ
    have : Flat π := MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance rfl rfl
    have : QuasiCompact π := MorphismProperty.pullbackMap (P := @QuasiCompact) inferInstance
      inferInstance rfl rfl
    have : MorphismProperty.IsStableUnderComposition (@Surjective.{u}) :=
      (inferInstance : MorphismProperty.IsMultiplicative
        (fun {_ _ : Scheme.{u}} h => Surjective h)).toIsStableUnderComposition
    have : Surjective π := MorphismProperty.pullbackMap (P := @Surjective.{u}) inferInstance
      inferInstance rfl rfl
    have hquot := Flat.isQuotientMap_of_surjective π
    have h1 : Set.range ρ.base = π.base ⁻¹' Set.range (pullback.diagonal fQ).base := by
      have := AlgebraicGeometry.Scheme.image_preimage_eq_of_isPullback hΔ Set.univ
      simpa only [Set.preimage_univ, Set.image_univ] using this
    have h2 : pullback.lift (pullback.snd (i ≫ q ≫ fQ) (q ≫ fQ)) (L.action i) hst =
      hR.isoPullback.hom ≫ ρ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id,
        IsPullback.isoPullback_hom_fst]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id,
        IsPullback.isoPullback_hom_snd]
    have : IsClosedImmersion (pullback.lift (pullback.snd (i ≫ q ≫ fQ) (q ≫ fQ)) (L.action i) hst)
      := by
      rw [lift_snd_action_eq L i hst]
      have : MorphismProperty.IsStableUnderComposition (@IsClosedImmersion.{u}) :=
        (inferInstance : MorphismProperty.IsMultiplicative
          (fun {_ _ : Scheme.{u}} h => IsClosedImmersion h)).toIsStableUnderComposition
      have : IsClosedImmersion (pullback.map (i ≫ q ≫ fQ) (q ≫ fQ) (q ≫ fQ) (q ≫ fQ) i (𝟙 G) (𝟙 _)
          ((Category.comp_id _).trans rfl) ((Category.comp_id _).trans (Category.id_comp _).symm))
            :=
        MorphismProperty.pullbackMap (P := @IsClosedImmersion.{u}) inferInstance inferInstance rfl
          (Category.id_comp _).symm
      infer_instance
    have h3 : IsClosed (Set.range ρ.base) := by
      have hr : Set.range (pullback.lift (pullback.snd (i ≫ q ≫ fQ) (q ≫ fQ)) (L.action i) hst).base
        = Set.range ρ.base := by
        rw [h2, Scheme.Hom.comp_base, TopCat.coe_comp]
        exact (hR.isoPullback.hom.homeomorph.surjective).range_comp _
      rw [← hr]
      exact (Scheme.Hom.isClosedEmbedding _).isClosed_range
    have h4 : IsClosed (Set.range (pullback.diagonal fQ).base) := by
      rw [← hquot.isClosed_preimage, ← h1]; exact h3
    exact ⟨IsClosedImmersion.of_isPreimmersion _ h4⟩
  · have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
    have : CompactSpace Q := ⟨by
      rw [← Set.range_eq_univ.mpr q.surjective]
      exact isCompact_range q.continuous⟩
    exact quasiCompact_of_compactSpace fQ

end RelativeGroupLaw
end GoodReductionJacobian
end

end Src_DotTwoQuotientInertiaPort01
