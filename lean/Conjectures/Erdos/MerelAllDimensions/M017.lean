import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M015
import Conjectures.Erdos.MerelAllDimensions.M016

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Ideal.Cramer
alias Up0280_funext_iff := funext_iff
section
section
namespace Size
end Size
open Size
open MvPolynomial Set
variable {k : Type*} [Field k] {σ : GrowthScale} {s g g' n : ℕ}
theorem Size.card_support_le_of_totalDegree_le {R τ : Type*} [CommSemiring R] [Fintype τ]
    {P : MvPolynomial τ R}
    (card : Fintype.card τ ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) : P.support.card ≤ σ (s + 2) :=
  (card_support_le_pow_of_totalDegree_le deg).trans <|
    GrowthScale.pow_le_size_succ_of_le_dim (GrowthScale.add_le le_rfl (σ.one_le s))
      (σ.le_dim_of_level_le card s.le_succ)
section Cramer
variable {K ι : Type*} [Field K] {S : Set K}
theorem Size.hasSmallLinearRelations_pi (ρ : Type*) (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S)
      {f : ρ → K | ∀ r, f r ∈ smallPolyValues g S} := by
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv ↦ ?_⟩
  let A : Matrix ρ (Fin m) K := (Matrix.of v).transpose
  have combination : Fintype.linearCombination K v = A.mulVecLin := by
    ext
    simp [A]
  let T := {r : Fin m → K | ∀ j, r j ∈ smallPolyValues g S}
  have units (i) : Pi.single i 1 ∈ T := by
    simp [T, Pi.single_apply, ite_mem, one_mem_smallPolyValues, zero_mem_smallPolyValues]
  refine combination ▸ (A.isSpannedBy_adjugate_col (T := T) (fun r i ↦ hv i r) units).mono ?_
  rintro _ ⟨G, entries, j, rfl⟩ i
  have size_le : m * (g + m) ≤ g' := by nlinarith
  rw [Matrix.col_apply, Matrix.adjugate_apply]
  refine det_mem_smallPolyValues_of_le (fun k l ↦ ?_) (by simpa using size_le)
  simp [Matrix.updateRow_apply, ite_mem, entries k l, units i l]
theorem GrowthScale.two_mul_sq_le (σ : GrowthScale) (s : ℕ) : 2 * σ s ^ 2 ≤ σ (s + 2) :=
  GrowthScale.mul_le (σ.two_le _) (GrowthScale.pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s))
theorem Size.hasSmallLinearRelations_repr {M : Type*} [AddCommGroup M] [Module K M]
    (b : Module.Basis ι K M) (few : n ≤ g) (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations n (smallPolyValues g' S) {v | ∀ i, b.repr v i ∈ smallPolyValues g S} :=
  have cramer := (hasSmallLinearRelations_pi ι le).of_mapsTo (.pi b.coord)
    (fun _ _ ↦ b.ext_elem ∘ congrFun) fun _ ↦ id
  ⟨cramer.zero_mem, fun m hm ↦ cramer.spans m (hm.trans few)⟩
theorem Size.hasSmallLinearRelations_smallPolysOver (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S) (smallPolysOver g S ι) :=
  (hasSmallLinearRelations_repr (basisMonomials ι K) le_rfl le).mono le_rfl
    fun _ ↦ coeff_mem_smallPolyValues
theorem HasSmallLinearRelations.of_definingConstants_subset {A : Type*} [AddCommGroup A]
    [Module K A] {V : Set A} (le : n ≤ σ s)
    (subset : definingConstants K n V ⊆ smallFractions (σ s) S) :
    HasSmallLinearRelations n (smallPolyValues (σ (s + 3)) S) V := by
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv ↦ ?_⟩
  obtain ⟨κ, j, injective, spans, basis⟩ := exists_linearIndependent' K v
  have := Fintype.ofInjective j injective
  have few : Fintype.card κ ≤ n := (Fintype.card_le_of_injective j injective).trans (by simpa)
  choose c fractions (eq : ∀ i, ∑ a, c i a • v (j a) = v i) using fun i ↦
    exists_sum_smul_eq_of_definingConstants_subset subset
      (mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues) few
      (hv <| j ·) (hv i) (spans.ge (Submodule.subset_span ⟨i, rfl⟩))
  have bound : m * σ s ≤ σ (s + 1) := σ.mul_le (hm.trans le) le_rfl
  choose q _ unit small using fun a ↦
    exists_common_denom (I := .univ) (fun i _ ↦ fractions i a) (by simpa using bound)
  lift q to κ → Kˣ using unit
  have coordinates (i) : Fintype.linearCombination K (q⁻¹ • v ∘ j) (fun a ↦ q a * c i a) = v i := by
    simp [Fintype.linearCombination_apply, Units.smul_def, smul_smul, mul_comm (q _ : K), eq]
  have cramer := (hasSmallLinearRelations_pi (S := S) κ (σ.two_mul_sq_le (s + 1))).image
    (basis.units_smul q⁻¹).fintypeLinearCombination_injective
  exact cramer.spans m (σ.le_size_of_level_le (hm.trans le) le_self_add) v
    fun i ↦ ⟨_, (small · i (by simp)), coordinates i⟩
end Cramer
section Equations
variable {A ι : Type*} [CommRing A] [Algebra k A] {S : Set k} {w : ι → A}
    {P : MvPolynomial ι k}
theorem MvPolynomial.aeval_pi_apply {ρ : Type*} (w : ι → ρ → k) (P : MvPolynomial ι k)
    (r : ρ) : aeval w P r = eval (w · r) P :=
  comp_aeval_apply w (Pi.evalAlgHom k _ r) P
section Monomials
variable {R : Type*} [CommRing R] [Algebra R A] {P : MvPolynomial ι R}
theorem Size.aeval_monomial_mem_smallPolyValues (deg : P.totalDegree ≤ g) {m : ι →₀ ℕ}
    (hm : m ∈ P.support) : aeval w (monomial m (1 : R)) ∈ smallPolyValues g (range w) :=
  map_mem_smallPolyValues (aeval w) (by simp [MapsTo]) <| zero_add g ▸
    monomial_mem_smallPolysOver_add (S := ∅) one_mem_smallPolyValues
      ((le_totalDegree hm).trans deg)
open Submodule in
theorem Size.aeval_mem_span_smallPolyValues (degree : P.totalDegree ≤ g) :
    aeval w P ∈ span R (smallPolyValues g (range w)) :=
  mapsTo_span (f := (aeval w).toLinearMap)
    (forall_mem_image.2 fun _ ↦ aeval_monomial_mem_smallPolyValues degree)
    ((basisMonomials ι R).mem_span_repr_support P)
end Monomials
theorem HasSmallLinearRelations.exists_coeff_C_mul_mem {V : Set A}
    (rel : HasSmallLinearRelations n S V) (L : MvPolynomial ι k →ₗ[k] A) (ne : P ≠ 0)
    (card : P.support.card ≤ n) (monomials : ∀ m ∈ P.support, L (monomial m 1) ∈ V)
    (minimal : ∀ Q, L Q = 0 ↔ P ∣ Q) : ∃ c ≠ 0, ∀ m, (C c * P).coeff m ∈ S := by
  have spanned := rel.mem_span_small_ker_of_map_eq_zero (basisMonomials ι k) L card monomials
    ((minimal P).2 dvd_rfl)
  obtain ⟨Q, ⟨coeff_mem, among, zero⟩, Q_ne⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned .id ne
  obtain ⟨R, constant : R.totalDegree ≤ 0, rfl⟩ := exists_totalDegree_le_and_eq_mul_of_dvd
    ((minimal Q).1 zero) ((totalDegree_le_of_support_subset among).trans le_add_self)
  rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 constant), mul_comm] at coeff_mem Q_ne
  exact ⟨_, C_ne_zero.1 (left_ne_zero_of_mul Q_ne), coeff_mem⟩
variable [Fintype ι]
theorem HasSmallLinearRelations.mem_span_smallPolysOver {M : Type*} [AddCommGroup M]
    [Module k M] {V : Set M} {t : ℕ} {L : MvPolynomial ι k →ₗ[k] M}
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S) V) (le : s ≤ t)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s)
    (monomials : ∀ m ∈ P.support, L (monomial m 1) ∈ V) (zero : L P = 0) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (t + 2)) S ι | Q.support ⊆ P.support ∧ L Q = 0} := by
  refine Submodule.span_mono ?_ <| rel.mem_span_small_ker_of_map_eq_zero (basisMonomials ι k) L
    (card_support_le_of_totalDegree_le card deg) monomials zero
  rintro Q ⟨coeff_mem : ∀ m, Q.coeff m ∈ smallPolyValues (σ t) S, support, Q_zero⟩
  have degree : Q.totalDegree ≤ σ t :=
    σ.le_size_of_level_le ((totalDegree_le_of_support_subset support).trans deg) le
  exact ⟨mem_smallPolysOver_of_coeff (σ.le_size_of_le_dim card le) degree coeff_mem,
    support, Q_zero⟩
theorem HasSmallLinearRelations.exists_aeval_eq_zero {V : Set A} {t : ℕ}
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S) V)
    (values : smallPolyValues (σ s) (range w) ⊆ V) (card : Fintype.card ι ≤ σ.dim s)
    (deg : P.totalDegree ≤ σ s) (root : aeval w P = 0) {N : Type*} [AddCommMonoid N] [Module k N]
    (f : MvPolynomial ι k →ₗ[k] N) (ne : f P ≠ 0) (le : s ≤ t := by omega) :
    ∃ Q ∈ smallPolysOver (σ (t + 2)) S ι, f Q ≠ 0 ∧ aeval w Q = 0 := by
  have spanned := rel.mem_span_smallPolysOver (L := (aeval w).toLinearMap) le card deg
    (fun _ hm ↦ values (aeval_monomial_mem_smallPolyValues deg hm)) root
  obtain ⟨Q, ⟨small, -, zero⟩, Q_ne⟩ := Submodule.exists_apply_ne_zero_of_mem_span spanned f ne
  exact ⟨Q, small, Q_ne, zero⟩
theorem HasSmallLinearRelations.mem_span_vanishingIdeal {D : Set (ι → k)} {t : ℕ}
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S)
      (smallPolyValues (σ s) (range fun i (y : D) ↦ y.1 i))) (le : s ≤ t)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) (hP : P ∈ vanishingIdeal k D) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (t + 2)) S ι | Q.support ⊆ P.support ∧ Q ∈ vanishingIdeal k D} := by
  let L := (aeval (R := k) fun i (y : D) ↦ y.1 i).toLinearMap
  have kernel (Q) : Q ∈ vanishingIdeal k D ↔ L Q = 0 := by
    simp [L, Up0280_funext_iff, aeval_pi_apply, mem_vanishingIdeal_iff]
  simp only [kernel] at hP ⊢
  exact rel.mem_span_smallPolysOver le card deg
    (fun _ ↦ aeval_monomial_mem_smallPolyValues deg) hP
theorem Size.mem_span_of_mem_vanishingIdeal {D : Set (ι → k)} (hD : ∀ y ∈ D, ∀ i, y i ∈ S)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) (hP : P ∈ vanishingIdeal k D) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (s + 8)) S ι | Q.support ⊆ P.support ∧ Q ∈ vanishingIdeal k D} := by
  have cramer : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ (s + 6)) S)
      {f : D → k | ∀ y, f y ∈ smallPolyValues (σ (s + 2)) S} :=
    hasSmallLinearRelations_pi D ((σ.two_mul_sq_le _).trans (σ.mono (by omega)))
  refine (cramer.mono le_rfl fun f hf y ↦ ?_).mem_span_vanishingIdeal le_self_add card deg hP
  exact mem_smallPolyValues_of_le
    (map_mem_smallPolyValues (Pi.evalRingHom _ y) (forall_mem_range.2 (hD y y.2)) hf) le_self_add
end Equations
end
end

-- Lib.Elimination.Variety.Perron
section
open MvPolynomial Set
variable {k ι κ τ : Type*} [Field k] [Fintype κ]
namespace Size
variable {F : Set (MvPolynomial κ k)} {φ : ι → MvPolynomial κ k} {S : Set k} {σ : GrowthScale}
    {s g : ℕ}
theorem exists_mem_smallPolysOver_aeval_eq_zero [Fintype ι] (card : Fintype.card κ ≤ σ.dim s)
    (card_eq : Fintype.card ι = Fintype.card κ + 1) (hφ : ∀ i, φ i ∈ smallPolysOver (σ s) S κ) :
    ∃ R ∈ smallPolysOver (σ (s + 8)) S ι, R ≠ 0 ∧ aeval φ R = 0 := by
  obtain ⟨W, ne, degree, root⟩ := perron_exists_relation_totalDegree_le
    (totalDegree_le_of_mem_smallPolysOver <| hφ ·) (by omega)
  set n := Fintype.card κ
  have few : n + 1 ≤ σ.dim (s + 1) := σ.add_le_dim card (one_le_two.trans (σ.two_le_dim s))
  replace degree := calc W.totalDegree
    _ ≤ ((n + 1) * (σ s + 1)) ^ n := degree
    _ ≤ (σ (s + 1) * σ (s + 1)) ^ n := by
      grw [σ.le_size_of_le_dim few le_rfl, Nat.add_one_le_of_lt (σ.strictMono s.lt_add_one)]
    _ = σ (s + 1) ^ (n + n) := by ring
    _ ≤ σ (s + 2) := σ.pow_le_size_succ_of_le_dim le_rfl (σ.add_le_dim card card)
  replace few : Fintype.card ι ≤ σ.dim (s + 2) := card_eq ▸ σ.le_dim_of_level_le few (by omega)
  have values : smallPolyValues (σ (s + 2)) (range φ) ⊆ smallPolysOver (σ (s + 4)) S κ :=
    fun _ small ↦ mem_smallPolyValues_trans small
      (range_subset_iff.2 fun i ↦ mem_smallPolyValues_of_le (hφ i) le_self_add)
  exact (hasSmallLinearRelations_smallPolysOver (σ.two_mul_sq_le _)).exists_aeval_eq_zero values
    few degree root .id ne
theorem exists_finset_span_eq (deg : ∀ f ∈ F, f.totalDegree ≤ g) : ∃ G : Finset (MvPolynomial κ k),
    ↑G ⊆ F ∧ G.card ≤ (g + 1) ^ Fintype.card κ ∧ Ideal.span ↑G = Ideal.span F := by
  have le : Submodule.span k F ≤ restrictTotalDegree κ k g :=
    Submodule.span_le.2 fun f hf ↦ (mem_restrictTotalDegree ..).2 (deg f hf)
  have := Submodule.finiteDimensional_of_le le
  have few : Module.finrank k (Submodule.span k F) ≤ (g + 1) ^ Fintype.card κ := by
    grw [Submodule.finrank_mono le, finrank_restrictTotalDegree_le]
  obtain ⟨G, subset, card, spans, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn k F
  refine ⟨G, subset, card.trans_le few, ?_⟩
  rw [Ideal.span, ← Submodule.span_span_of_tower k, spans, Submodule.span_span_of_tower, Ideal.span]
theorem exists_eq_X_pow_mul {R : Type*} [CommRing R] {S : Set R} {W : MvPolynomial (Option τ) R}
    (hW : W ∈ smallPolysOver g S (Option τ)) (ne : W ≠ 0) : ∃ Q ∈ smallPolysOver g S τ, Q ≠ 0 ∧
      ∃ n : ℕ, ∃ U, W = X none ^ n * (X none * U + rename some Q) := by
  let e := optionEquivLeft R τ
  have small : e W ∈ smallUnivariatePolys g (C '' S ∪ range X) := by
    refine map_mem_smallPolyValues _ ?_ hW
    rintro _ (⟨c, hc, rfl⟩ | ⟨_ | i, rfl⟩) <;> simp [e, *]
  obtain ⟨n, V, eq, V_ne⟩ : ∃ n : ℕ, ∃ V, e W = .X ^ n * V ∧ V.coeff 0 ≠ 0 :=
    ⟨_, by simpa [Polynomial.X_dvd_iff] using
      (e W).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (by simpa) 0⟩
  have coeff_mem : V.coeff 0 ∈ smallPolysOver g S τ := by
    simpa [eq, Polynomial.coeff_X_pow_mul'] using! polynomial_coeff_mem_smallPolyValues small n
  exact ⟨V.coeff 0, coeff_mem, V_ne, n, e.symm V.divX, calc W
    _ = e.symm (.X ^ n * (.X * V.divX + .C (V.coeff 0))) := by simp [← eq]
    _ = _ := by simp [e, optionEquivLeft_symm_apply, -Polynomial.X_mul_divX_add]⟩
section Relation
variable [Fintype τ] (card : Fintype.card κ ≤ σ.dim s) {l : List (MvPolynomial κ k)}
  (hl : ∀ f ∈ l, f ∈ smallPolysOver (σ s) S κ)
  (card_eq : Fintype.card τ + l.length = Fintype.card κ + 1)
include card hl card_eq
theorem exists_aeval_mem_iteratedSection {t : τ → MvPolynomial κ k}
    (ht : ∀ i, t i ∈ smallPolysOver (σ s) S κ) :
    ∃ Δ ∈ smallPolysOver (σ (s + 8)) S τ, Δ ≠ 0 ∧ aeval t Δ ∈ Ideal.iteratedSection l := by
  induction l generalizing τ with
  | nil => exact exists_mem_smallPolysOver_aeval_eq_zero card card_eq ht
  | cons f l ih =>
  obtain ⟨hf, hl⟩ := List.forall_mem_cons.1 hl
  obtain ⟨W, small, ne, vanishes⟩ :=
    ih hl (by simpa [add_assoc, add_comm 1]) (t := (Option.elim · f t)) (Option.rec hf ht)
  obtain ⟨Q, Q_small, Q_ne, n, U, rfl⟩ := exists_eq_X_pow_mul small ne
  let u := aeval (·.elim f t) U
  let J := Ideal.iteratedSection l
  have product : (f * u + aeval t Q) * f ^ n ∈ J := by
    simpa [aeval_rename, mul_comm, -aeval_eq_bind₁] using! vanishes
  have quotient : f * u + aeval t Q ∈ ⨆ n : ℕ, J.colon {f ^ n} :=
    Submodule.mem_iSup_of_mem n (Submodule.mem_colon_singleton.2 product)
  have multiple : f * u ∈ Ideal.span {f} := Ideal.mem_span_singleton.2 (dvd_mul_right f u)
  exact ⟨Q, Q_small, Q_ne, (Ideal.add_mem_iff_right _ (Ideal.mem_sup_right multiple)).1
    (Ideal.mem_sup_left quotient)⟩
theorem exists_rename_mem_iteratedSection (e : τ → κ) :
    ∃ Δ ∈ smallPolysOver (σ (s + 8)) S τ, Δ ≠ 0 ∧ rename e Δ ∈ Ideal.iteratedSection l := by
  simpa only [rename_eq_aeval] using exists_aeval_mem_iteratedSection card hl card_eq (t := X ∘ e)
    fun _ ↦ mem_smallPolyValues_of_mem (by simp)
end Relation
end Size
end

-- Lib.Elimination.Alike
section
open MvPolynomial Set
open scoped Polynomial in
theorem Polynomial.eval_prodMk {R R' : Type*} [Semiring R] [Semiring R'] (P : (R × R')[X]) (x y) :
    P.eval (x, y) = (P.eval₂ (.fst R R') x, P.eval₂ (.snd R R') y) :=
  Prod.ext (eval₂_at_apply (.fst R R') (x, y)).symm (eval₂_at_apply (.snd R R') (x, y)).symm
namespace Size
variable {R R' ι κ : Type*} [CommRing R] [CommRing R']
def SameSmallRelations (g : ℕ) (S : Set (R × R')) : Prop :=
  ∀ a ∈ smallPolyValues g S, a.1 = 0 ↔ a.2 = 0
def pairs (x : ι → R) (x' : ι → R') : Set (R × R') := range fun i => (x i, x' i)
variable {σ : GrowthScale} {s g g' : ℕ} {S T : Set (R × R')}
section
omit [CommRing R] [CommRing R']
@[simp] theorem fst_image_pairs (x : ι → R) (x' : ι → R') : Prod.fst '' pairs x x' = range x := by
  simp [pairs, ← range_comp, Function.comp_def]
@[simp] theorem snd_image_pairs (x : ι → R) (x' : ι → R') : Prod.snd '' pairs x x' = range x' := by
  simp [pairs, ← range_comp, Function.comp_def]
theorem swap_image_pairs (x : ι → R) (x' : ι → R') : Prod.swap '' pairs x x' = pairs x' x :=
  (range_comp _ _).symm
end
theorem SameSmallRelations.mono (h : SameSmallRelations g' T) (hg : g ≤ g') (hS : S ⊆ T) :
    SameSmallRelations g S :=
  fun a ha => h a (smallPolyValues_mono hg hS ha)
theorem SameSmallRelations.comp {x : ι → R} {x' : ι → R'} (h : SameSmallRelations g (pairs x x'))
    (m : κ → ι) : SameSmallRelations g (pairs (x ∘ m) (x' ∘ m)) :=
  h.mono le_rfl (range_comp_subset_range m fun i => (x i, x' i))
theorem sameSmallRelations_image_iff_map_eq_zero {A : Type*} [CommRing A] (φ : A →+* R)
    (ψ : A →+* R') {U : Set A} :
    SameSmallRelations g (φ.prod ψ '' U) ↔ ∀ a ∈ smallPolyValues g U, φ a = 0 ↔ ψ a = 0 := by
  simp [SameSmallRelations, ← image_smallPolyValues]
theorem SameSmallRelations.swap (h : SameSmallRelations g S) :
    SameSmallRelations g (Prod.swap '' S) :=
  (sameSmallRelations_image_iff_map_eq_zero (.snd R R') (.fst R R')).2 fun a ha ↦ (h a ha).symm
theorem sameSmallRelations_image_of_isUnit {A : Type*} [CommRing A] [Nontrivial R] [Nontrivial R']
    (φ : A →+* R) (ψ : A →+* R') {U : Set A}
    (unit : ∀ a ∈ smallPolyValues g U, a ≠ 0 → IsUnit a) :
    SameSmallRelations g (φ.prod ψ '' U) := by
  refine (sameSmallRelations_image_iff_map_eq_zero φ ψ).2 fun a ha ↦ ?_
  obtain rfl | ne := eq_or_ne a 0
  · simp
  · exact iff_of_false ((unit a ha ne).map φ).ne_zero ((unit a ha ne).map ψ).ne_zero
theorem sameSmallRelations_graph_of_injective {φ : R →+* R'} (hφ : Function.Injective φ)
    (U : Set R) :
    SameSmallRelations g (graphOn φ U) :=
  (sameSmallRelations_image_iff_map_eq_zero (RingHom.id R) φ).2 fun _ _ =>
    (map_eq_zero_iff φ hφ).symm
theorem smallPolyValues_image_union_pairs {A : Type*} [CommRing A] (φ : A →+* R) (ψ : A →+* R')
    {U : Set A} {y : κ → R} {y' : κ → R'} :
    smallPolyValues g (φ.prod ψ '' U ∪ pairs y y') =
      (eval₂Hom φ y).prod (eval₂Hom ψ y') '' smallPolysOver g U κ := by
  rw [smallPolysOver, image_smallPolyValues]
  simp [pairs, image_union, image_image, ← range_comp, Function.comp_def, funext (φ.prod_apply ψ)]
theorem sameSmallRelations_image_union_pairs_iff {A : Type*} [CommRing A] (φ : A →+* R)
    (ψ : A →+* R') {U : Set A} {y : κ → R} {y' : κ → R'} :
    SameSmallRelations g (φ.prod ψ '' U ∪ pairs y y') ↔
      ∀ P ∈ smallPolysOver g U κ, eval₂Hom φ y P = 0 ↔ eval₂Hom ψ y' P = 0 := by
  simp [SameSmallRelations, smallPolyValues_image_union_pairs]
theorem smallPolyValues_pairs {x : ι → R} {x' : ι → R'} : smallPolyValues g (pairs x x') =
    (fun P : MvPolynomial ι ℤ ↦ (aeval x P, aeval x' P)) '' {P | PolySizeLE g P} := by
  simpa only [image_empty, empty_union, Set.ext_iff, mem_image, mem_smallPolysOver_empty] using!
    smallPolyValues_image_union_pairs (algebraMap ℤ R) (algebraMap ℤ R') (U := ∅)
theorem PolySizeLE.aeval_mem_smallPolyValues_pairs {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P)
    {x : ι → R} {x' : ι → R'} (mem : ∀ i, (x i, x' i) ∈ S) :
    (aeval x P, aeval x' P) ∈ smallPolyValues g S :=
  smallPolyValues_mono le_rfl (range_subset_iff.2 mem) (smallPolyValues_pairs.ge ⟨P, hP, rfl⟩)
theorem sameSmallRelations_pairs_iff_aeval_eq_zero {x : ι → R} {x' : ι → R'} :
    SameSmallRelations g (pairs x x') ↔
    ∀ P : MvPolynomial ι ℤ, PolySizeLE g P → (aeval x P = 0 ↔ aeval x' P = 0) := by
  simp [SameSmallRelations, smallPolyValues_pairs]
open Ultrafilter.Ultraproduct in
theorem sameSmallRelations_classOf_iff [Finite ι] {𝒰 : Ultrafilter κ} {E : κ → Type*}
    [∀ p, CommRing (E p)] {y : ι → ∀ p, E p} {a : ι → R} :
    SameSmallRelations g (pairs (𝒰.classOf ∘ y) a) ↔
      ∀ᶠ p in 𝒰, SameSmallRelations g (pairs (y · p) a) := by
  simp only [sameSmallRelations_pairs_iff_aeval_eq_zero, ← RingHom.map_aeval, classOf_eq_zero_iff]
  refine .trans (forall₂_congr fun P _ ↦ ?_) finite_setOf_polySizeLE.eventually_all.symm
  have term (p) : aeval y P p = aeval (y · p) P := (Pi.evalRingHom _ p).map_aeval y P
  by_cases zero : aeval a P = 0 <;> simp [zero, term]
theorem sameSmallRelations_graph_id_union_pairs_iff {U : Set R} {y y' : κ → R} :
    SameSmallRelations g
    (graphOn id U ∪ pairs y y') ↔ ∀ P ∈ smallPolysOver g U κ, eval y P = 0 ↔ eval y' P = 0 :=
  sameSmallRelations_image_union_pairs_iff (.id R) (.id R)
theorem sameSmallRelations_image_algebraMap_union_pairs {L L' : Type*} [CommRing L] [CommRing L']
    [Algebra R L] [Algebra R' L'] {z : κ → L} {z' : κ → L'} :
    SameSmallRelations g (Prod.map (algebraMap R L) (algebraMap R' L') '' S ∪ pairs z z') ↔
      ∀ P ∈ smallPolysOver g S κ,
        aeval z (map (RingHom.fst R R') P) = 0 ↔ aeval z' (map (RingHom.snd R R') P) = 0 := by
  simpa only [aeval_def, eval₂_map] using! sameSmallRelations_image_union_pairs_iff
    ((algebraMap R L).comp (.fst R R')) ((algebraMap R' L').comp (.snd R R'))
theorem SameSmallRelations.eq_zero_iff (h : SameSmallRelations (σ s) S) {a : R} {a' : R'}
    (ha : (a, a') ∈ S) :
    a = 0 ↔ a' = 0 :=
  h _ (mem_smallPolyValues_of_mem ha)
theorem SameSmallRelations.eq_one_iff (h : SameSmallRelations (σ s) S) {a : R} {a' : R'}
    (ha : (a, a') ∈ S) :
    a = 1 ↔ a' = 1 := by
  simpa [sub_eq_zero] using h _ (smallPolyValues_mono (σ.one_le s) subset_rfl
    (IsSignedMonomialSum.sub (.of_mem ha) .one))
theorem SameSmallRelations.eq_iff_eq (h : SameSmallRelations g S) {a b : R} {a' b' : R'}
    (ha : (a, a') ∈ S)
    (hb : (b, b') ∈ S) (pos : 1 ≤ g := by apply GrowthScale.one_le) : a = b ↔ a' = b' := by
  simpa [sub_eq_zero] using h _
    (smallPolyValues_mono pos subset_rfl (sub_mem_smallPolyValues_one ha hb))
theorem SameSmallRelations.smallPolyValues (h : SameSmallRelations (σ (s + 2)) S) :
    SameSmallRelations (σ s) (smallPolyValues (σ s) S) :=
  fun a ha => h a (mem_smallPolyValues_trans ha Subset.rfl)
theorem sameSmallRelations_image_prodMap_iff {A A' : Type*} [CommRing A] [CommRing A'] {φ : R →+* A}
    {ψ : R' →+* A'} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    SameSmallRelations g (Prod.map φ ψ '' S) ↔ SameSmallRelations g S := by
  refine (sameSmallRelations_image_iff_map_eq_zero (φ.comp (.fst R R'))
    (ψ.comp (.snd R R'))).trans ?_
  simp [SameSmallRelations, map_eq_zero_iff φ hφ, map_eq_zero_iff ψ hψ]
theorem SameSmallRelations.support_map_eq (h : SameSmallRelations g S) {P : MvPolynomial κ (R × R')}
    (hP : P ∈ smallPolysOver g S κ) :
    (map (RingHom.fst R R') P).support = (map (RingHom.snd R R') P).support := by
  ext m
  simpa [coeff_map] using (h _ (coeff_mem_smallPolyValues hP m)).not
theorem SameSmallRelations.map_eq_zero_iff (h : SameSmallRelations g S)
    {P : MvPolynomial κ (R × R')} (hP : P ∈ smallPolysOver g S κ) :
    map (RingHom.fst R R') P = 0 ↔ map (RingHom.snd R R') P = 0 := by
  rw [← support_eq_empty, h.support_map_eq hP, support_eq_empty]
theorem image_eval_smallUnivariatePolys {U : Set R} (x : R) :
    Polynomial.eval x '' smallUnivariatePolys g U = smallPolyValues g (insert x U) := by
  simpa [image_insert_eq, image_image] using
    image_smallPolyValues (S := insert .X (.C '' U)) (Polynomial.evalRingHom x)
theorem SameSmallRelations.eq_zero_of_map_snd (h : SameSmallRelations g S) {P : Polynomial (R × R')}
    (small : P ∈ smallUnivariatePolys g S) (zero : P.map (.snd R R') = 0) : P = 0 := by
  ext j : 2
  have second : (P.coeff j).2 = 0 := by simpa using congr(($zero).coeff j)
  exact Prod.ext ((h _ (polynomial_coeff_mem_smallPolyValues small j)).2 second) second
theorem exists_eval₂_eq_zero_of_mem_smallPolyRoots (φ : R →+* R') {U : Set R} {a : R'}
    (ha : a ∈ smallPolyRoots g (φ '' U)) :
    ∃ P ∈ smallUnivariatePolys g U, P ≠ 0 ∧ P.eval₂ φ a = 0 := by
  obtain ⟨Q, hQ, ne, root⟩ := ha
  obtain ⟨P, hP, rfl⟩ := (image_polynomialMap_smallPolyValues φ).ge hQ
  exact ⟨P, hP, fun zero => ne (by simp [zero]), (P.eval_map ..).symm.trans root⟩
theorem SameSmallRelations.exists_lift_root {a : R} (h : SameSmallRelations g S)
    (ha : a ∈ smallPolyRoots g (Prod.fst '' S)) :
    ∃ f ∈ smallUnivariatePolys g S, f.map (.snd R R') ≠ 0 ∧ f.eval₂ (.fst R R') a = 0 :=
  have ⟨f, hf, ne, root⟩ := exists_eval₂_eq_zero_of_mem_smallPolyRoots (.fst R R') ha
  ⟨f, hf, mt (h.eq_zero_of_map_snd hf) ne, root⟩
theorem SameSmallRelations.hasSmallRelation {x : κ → R} {x' : κ → R'} {U : Set R} {U' : Set R'}
    (h : SameSmallRelations g S) (pair : pairs x x' ⊆ S)
    (partners : ∀ u ∈ U, ∃ u' ∈ U', (u, u') ∈ S) (hx : HasSmallRelation g U x) :
    HasSmallRelation g U' x' := by
  let T := {q ∈ S | q.2 ∈ U'}
  obtain ⟨_, small, ne, root⟩ : HasSmallRelation g (RingHom.fst R R' '' T) x :=
    hx.mono le_rfl fun u hu ↦ by simpa [T, and_comm] using partners u hu
  obtain ⟨P, hP, rfl⟩ := (image_map_smallPolysOver _).ge small
  have small' : map (.snd R R') P ∈ smallPolysOver g U' κ :=
    smallPolysOver_mono le_rfl (image_subset_iff.2 fun _ ↦ And.right)
      ((image_map_smallPolysOver _).le ⟨P, hP, rfl⟩)
  have alike : SameSmallRelations g (T ∪ pairs x x') :=
    h.mono le_rfl (union_subset (sep_subset ..) pair)
  have ne' : map (.snd R R') P ≠ 0 :=
    ((alike.mono le_rfl subset_union_left).map_eq_zero_iff hP).not.1 ne
  have root' : eval x' (map (.snd R R') P) = 0 :=
    (sameSmallRelations_image_algebraMap_union_pairs.1 (by simpa) P hP).1 root
  exact ⟨_, small', ne', root'⟩
theorem SameSmallRelations.mem_smallPolyRoots {a : R} {a' : R'} {U : Set R} {U' : Set R'}
    (h : SameSmallRelations g S) (pair : (a, a') ∈ S) (partners : ∀ u ∈ U, ∃ u' ∈ U', (u, u') ∈ S)
    (ha : a ∈ smallPolyRoots g U) : a' ∈ smallPolyRoots g U' :=
  mem_smallPolyRoots_iff_hasSmallRelation.2 <| h.hasSmallRelation (by simpa [pairs]) partners
    (mem_smallPolyRoots_iff_hasSmallRelation.1 ha)
end Size
end

-- Lib.Elimination.Root.Basic
section
open MvPolynomial Set
section
namespace Size
end Size
open Size
universe u v
variable {R : Type*} [CommRing R] {κ τ : Type*} [Fintype κ] {σ : GrowthScale} {s g : ℕ}
theorem GrowthScale.three_mul_le (σ : GrowthScale) (s : ℕ) : 3 * σ s ≤ σ (s + 2) :=
  GrowthScale.mul_le ((σ.two_le s).trans_lt (σ.strictMono s.lt_succ_self)) (σ.mono s.le_succ)
theorem GrowthScale.ncard_pair_le_dim (σ : GrowthScale) (s : ℕ) (a b : τ) :
    ({a, b} : Set τ).ncard ≤ σ.dim s :=
  (ncard_insert_le ..).trans (by simpa using σ.two_le_dim s)
section Ring
variable {S : Set R} {a b : R}
theorem Size.exists_forall_isRoot_of_mem_smallPolyRoots [IsDomain R] {I : Finset τ} {x : τ → R}
    (hx : ∀ i ∈ I, x i ∈ smallPolyRoots g S) {d : ℕ}
    (le : I.card * g ≤ d) : ∃ P ∈ smallUnivariatePolys d S, P ≠ 0 ∧ ∀ i ∈ I, P.IsRoot (x i) := by
  choose! P small ne root using hx
  exact ⟨∏ i ∈ I, P i, smallPolyValues_mono le subset_rfl (prod_mem_smallPolyValues_mul small),
    Finset.prod_ne_zero_iff.2 ne,
    fun i hi ↦ (root i hi).dvd (Finset.dvd_prod_of_mem P hi)⟩
theorem Size.neg_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g S) : -a ∈ smallPolyRoots g S := by
  obtain ⟨P, hP, ne, root⟩ := ha
  refine ⟨P.comp (-Polynomial.X),
    hP.map_of_degree_one (Polynomial.compRingHom (-Polynomial.X)) ?_, by simpa, ?_⟩
  · rintro _ (rfl | ⟨c, hc, rfl⟩)
    · simpa using (IsSignedMonomialSum.of_mem (mem_insert ..)).neg
    · simpa using IsSignedMonomialSum.of_mem (mem_insert_of_mem _ (mem_image_of_mem _ hc))
  · simpa [Polynomial.eval_comp] using root
end Ring
theorem Size.isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic {K Ω : Type*} [CommRing K] [IsDomain K]
    [CommRing Ω] [IsDomain Ω] [Algebra K Ω] {U : Set Ω} {x : Ω} (hU : ∀ u ∈ U, IsAlgebraic K u)
    (hx : x ∈ smallPolyRoots g U) : IsAlgebraic K x :=
  have over_closure : IsAlgebraic (Subalgebra.algebraicClosure K Ω) x :=
    isAlgebraic_of_mem_smallPolyRoots hU hx
  over_closure.restrictScalars K
theorem Size.smallPolyRoots_subset_algebraicClosure :
    smallPolyRoots g ∅ ⊆ (algebraicClosure ℚ ℂ : Set ℂ) :=
  fun _ ha => mem_algebraicClosure_iff.2
    (isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (by simp) ha)
theorem Size.isAlgebraic_adjoin_of_mem_smallPolyRoots_union {k : Type*} [CommRing k] [Algebra k R]
    {S : Set k} {U : Set R} {a : R} (ha : a ∈ smallPolyRoots g (algebraMap k R '' S ∪ U)) :
    IsAlgebraic (Algebra.adjoin k U) a :=
  isAlgebraic_of_mem_smallPolyRoots (by simp [Algebra.subset_adjoin, subset_def (s := S)]) ha
section Subfamilies
variable {ι : Type*} {S : Set R} {a : R}
theorem Size.not_hasSmallRelation_of_isEmpty [IsEmpty ι] (y : ι → R) : ¬ HasSmallRelation g S y := by
  rintro ⟨P, -, ne, root⟩
  obtain ⟨c, rfl⟩ := C_surjective _ P
  simp_all
variable [IsDomain R]
theorem Size.exists_comp_not_hasSmallRelation {g : ℕ → ℕ} (hg : Monotone g) (pos : 0 < g s)
    (S : ℕ → Set R) (x : ι → R) (c : ℕ) (N : ℕ := Nat.card ι)
    (dependent : ∀ p : Option (Fin N) ↪ ι, HasSmallRelation (g s) (S s) (x ∘ p) :=
      by exact fun p ↦ absurd (Nat.card_le_card_of_injective p p.injective) (by simp))
    (mono : Monotone S := by exact monotone_const) :
    ∃ t ∈ Icc s (s + c * N), ∃ (d : ℕ) (T : Fin d ↪ ι), d ≤ N ∧
      (∀ i, x i ∈ smallPolyRoots (g t) (S t ∪ range (x ∘ T))) ∧
        ¬ HasSmallRelation (g (t + c)) (S (t + c)) (x ∘ T) := by
  induction N using Nat.strong_induction_on generalizing s with | ind N ih => ?_
  by_cases! free : ∃ T : Fin N ↪ ι, ¬ HasSmallRelation (g (s + c)) (S (s + c)) (x ∘ T)
  ·
    obtain ⟨T, free⟩ := free
    refine ⟨s, ⟨le_rfl, le_self_add⟩, N, T, le_rfl, fun i ↦ ?_, free⟩
    by_cases mem : i ∈ range T
    · exact mem_smallPolyRoots_self pos (.inr (by grind))
    exact (hasSmallRelation_optionElim_iff.1 (dependent (T.optionElim i mem))).resolve_left
      (mt (·.mono (hg le_self_add) (mono le_self_add)) free)
  obtain _ | N := N
  · exact absurd (free .ofIsEmpty) (not_hasSmallRelation_of_isEmpty _)
  let e := (finSuccEquiv N).toEmbedding
  obtain ⟨t, ⟨lower, upper⟩, d, T, d_le, rest⟩ :=
    ih N N.lt_succ_self (pos.trans_le (hg le_self_add))
      fun p ↦ .of_comp (x := x ∘ p) (free (e.trans p)) e.injective
  exact ⟨t, ⟨by omega, by lia⟩, d, T, by omega, rest⟩
theorem Size.exists_not_hasSmallRelation_forall_mem_smallPolyRoots [Finite ι] (σ : GrowthScale) (s : ℕ)
    (S : Set R) (y : ι → R) : ∃ (d : ℕ) (T : Fin d ↪ ι),
      ¬ HasSmallRelation (σ s) S (y ∘ T) ∧ ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ T)) := by
  obtain ⟨t, level, d, T, -, roots, free⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ S) y 0
  obtain rfl : t = s := by simpa using level
  exact ⟨d, T, free, roots⟩
theorem Size.hasSmallRelation_of_not_algebraicIndependent {A : Type*} [CommRing A] [Algebra A R]
    {S : Set A} {B : Set R} {x : κ → R} (hx : AlgebraicIndependent A x) (mem : ∀ j, x j ∈ B)
    (related : ∀ u : Option κ → R, (∀ o, u o ∈ B) →
      HasSmallRelation (σ s) (algebraMap A R '' S) u)
    [Finite τ] {t : τ → R} (ht : ∀ i, t i ∈ B) (dependent : ¬ AlgebraicIndependent A t) :
    HasSmallRelation (σ s) (algebraMap A R '' S) t := by
  by_contra free
  obtain ⟨d, J, free_J, roots_x⟩ :=
    exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s (algebraMap A R '' S ∪ range t) x
  let u := Sum.elim t (x ∘ J)
  have members : ∀ i, u i ∈ B := Sum.rec ht fun j ↦ mem (J j)
  have := Fintype.ofFinite τ
  have short : Nat.card (τ ⊕ Fin d) ≤ Nat.card κ := not_lt.1 fun lt => by
    obtain ⟨e⟩ : Nonempty (Option κ ↪ τ ⊕ Fin d) :=
      Function.Embedding.nonempty_of_card_le (by simpa using lt)
    have relation : HasSmallRelation (σ s) (algebraMap A R '' S) u :=
      (related _ (members <| e ·)).of_comp e.injective
    exact (hasSmallRelation_sumElim_iff.1 relation).elim free free_J
  have algebraic (j : κ) : IsAlgebraic (Algebra.adjoin A (range u)) (x j) :=
    isAlgebraic_adjoin_of_mem_smallPolyRoots_union (by simpa [u, union_assoc] using roots_x j)
  exact dependent ((hx.of_isAlgebraic_of_card_le algebraic short).comp Sum.inl Sum.inl_injective)
end Subfamilies
theorem Size.hasSmallRelation_of_mem_minimalPrimes {k L : Type*} [Field k] [Field L] [Algebra k L]
    {S : Set k} (card : Fintype.card κ ≤ σ.dim s) {F : Set (MvPolynomial κ k)}
    (small : F ⊆ smallPolysOver (σ s) S κ) {w : κ → L}
    (minimal : RingHom.ker (aeval w) ∈ (Ideal.span F).minimalPrimes) [Finite τ] {e : τ → κ}
    (dependent : ¬ AlgebraicIndependent k (w ∘ e)) :
    HasSmallRelation (σ (s + 8)) (algebraMap k L '' S) (w ∘ e) := by
  obtain ⟨T, dim, free, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := k) w
  obtain ⟨c, codim⟩ := exists_add_of_le (pointDim_le_fintypeCard (K := k) w)
  obtain ⟨l, rfl, cut⟩ := exists_mem_zeroLocus_iteratedSection minimal codim.ge
  have related (u : Option T → L) (hu : ∀ o, u o ∈ range w) :
      HasSmallRelation (σ (s + 8)) (algebraMap k L '' S) u := by
    obtain ⟨j, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 hu)
    obtain ⟨Δ, Δ_small, ne, mem⟩ := exists_rename_mem_iteratedSection card
      (List.forall_mem_map.2 fun (f : F) (_ : f ∈ l) ↦ small f.2)
      (by simp [codim, dim, add_right_comm]) j
    exact hasSmallRelation_iff_exists_aeval_eq_zero.2
      ⟨Δ, Δ_small, ne, by rw [← aeval_rename, cut _ mem]⟩
  exact hasSmallRelation_of_not_algebraicIndependent free (by simp) related (by simp) dependent
section Field
variable {K : Type u} [Field K] {S : Set K} {a b : K}
variable {κ : Type v} [Fintype κ] {y : κ → K} {i : κ} (card : Fintype.card κ ≤ σ.dim s)
include card
theorem Size.hasSmallRelation_of_forall_specializesOver [Finite τ] {e : τ → κ}
    (dependent : ∀ (Ω : Type (max u v)) [Field Ω] [Algebra K Ω] (z : κ → Ω),
      (∀ f ∈ smallPolysOver (σ s) S κ, eval y f = 0 → aeval z f = 0) → SpecializesOver K z y →
        ¬ AlgebraicIndependent K (z ∘ e)) : HasSmallRelation (σ (s + 8)) S (y ∘ e) := by
  let F := {f ∈ smallPolysOver (σ s) S κ | eval y f = 0}
  obtain ⟨z, minimal, below⟩ :=
    exists_ker_mem_minimalPrimes (y := y) (Ideal.span_le.2 fun f (hf : f ∈ F) ↦ hf.2)
  have solves (f small zero) : aeval z f = 0 := minimal.le (Ideal.subset_span ⟨small, zero⟩)
  obtain ⟨P, P_small, ne, root⟩ := hasSmallRelation_iff_exists_aeval_eq_zero.1 <|
    hasSmallRelation_of_mem_minimalPrimes card (sep_subset ..) minimal (dependent _ z solves below)
  exact ⟨P, P_small, ne, below.comp e P root⟩
theorem Size.mem_smallPolyRoots_of_forall_isAlgebraic
    (rigid : ∀ (Ω : Type (max u v)) [Field Ω] [Algebra K Ω] (z : κ → Ω),
      (∀ f ∈ smallPolysOver (σ s) S κ, eval y f = 0 → aeval z f = 0) → SpecializesOver K z y →
        IsAlgebraic K (z i)) : y i ∈ smallPolyRoots (σ (s + 8)) S :=
  mem_smallPolyRoots_iff_hasSmallRelation.2 <| hasSmallRelation_of_forall_specializesOver card
    (e := fun _ ↦ i) fun Ω _ _ z zero below ↦ (·.transcendental () (rigid Ω z zero below))
end Field
section Field
open IntermediateField
variable {K : Type u} [Field K] {S : Set K}
theorem Size.hasSmallRelation_of_tower {κ ι : Type v} [Fintype κ] [Fintype ι] [Fintype τ] {x : κ → K}
    {y : ι → K} {t : τ → K} (few : Fintype.card (κ ⊕ ι ⊕ τ) ≤ σ.dim s)
    (lt : Fintype.card κ < Fintype.card τ) (hy : ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range x))
    (ht : ∀ j, t j ∈ smallPolyRoots (σ s) (S ∪ range y)) : HasSmallRelation (σ (s + 8)) S t := by
  let w := Sum.elim x (Sum.elim y t)
  refine hasSmallRelation_of_forall_specializesOver few (y := w) (e := .inr ∘ .inr)
    fun Ω _ _ z zero below free ↦ lt.not_ge ?_
  let G := graphOn (algebraMap K Ω) S
  have alike : SameSmallRelations (σ s) (G ∪ pairs w z) :=
    (sameSmallRelations_image_union_pairs_iff (.id _) _).2 fun Q hQ ↦ ⟨zero Q hQ, below Q⟩
  have algebraic {α : Type v} (e : α → κ ⊕ ι ⊕ τ) (i)
      (root : w i ∈ smallPolyRoots (σ s) (S ∪ range (w ∘ e))) :
      IsAlgebraic (adjoin K (range (z ∘ e))) (z i) := by
    have moved : z i ∈ smallPolyRoots (σ s) (algebraMap K Ω '' S ∪ range (z ∘ e)) := by
      refine alike.mem_smallPolyRoots (.inr ⟨i, rfl⟩) ?_ root
      rintro _ (constant | ⟨a, rfl⟩)
      · exact ⟨_, .inl ⟨_, constant, rfl⟩, .inl ⟨_, constant, rfl⟩⟩
      · exact ⟨_, .inr ⟨a, rfl⟩, .inr ⟨e a, rfl⟩⟩
    exact isAlgebraic_adjoin_iff.2 (isAlgebraic_adjoin_of_mem_smallPolyRoots_union moved)
  calc Fintype.card τ
    _ = pointDim K (z ∘ .inr ∘ .inr) := free.pointDim_eq_card.symm
    _ ≤ pointDim K (z ∘ .inr ∘ .inl) := pointDim_le_of_isAlgebraic fun j ↦ algebraic _ _ (ht j)
    _ ≤ pointDim K (z ∘ .inl) := pointDim_le_of_isAlgebraic fun i ↦ algebraic _ _ (hy i)
    _ ≤ Fintype.card κ := pointDim_le_fintypeCard _
theorem Size.hasSmallRelation_of_card_lt [Fintype τ] {x : κ → K} {t : τ → K}
    (card : Fintype.card κ ≤ σ.dim s) (lt : Fintype.card κ < Fintype.card τ)
    (ht : ∀ j, t j ∈ smallPolyRoots (σ s) (S ∪ range x)) : HasSmallRelation (σ (s + 10)) S t := by
  obtain ⟨e⟩ : Nonempty (Option κ ↪ τ) := Function.Embedding.nonempty_of_card_le (by simpa using lt)
  have few : Fintype.card (κ ⊕ κ ⊕ Option κ) ≤ σ.dim (s + 2) := by
    have grows : 2 ^ 2 * σ.dim s ≤ σ.dim (s + 2) := σ.two_pow_mul_le_dim le_rfl 2
    simpa using by linarith [σ.two_le_dim s]
  have relation : HasSmallRelation (σ (s + 10)) S (t ∘ e) :=
    hasSmallRelation_of_tower (x := x) (y := x) few (by simp)
      (fun i ↦ mem_smallPolyRoots_of_mem (.inr ⟨i, rfl⟩))
      fun j ↦ mem_smallPolyRoots_of_le (ht (e j)) le_self_add
  exact relation.of_comp e.injective
end Field
section Domain
variable [IsDomain R] {S T V : Set R} {a b : R}
theorem Size.mem_smallPolyRoots_trans {t : ℕ} (hT : T.Finite) (card : T.ncard ≤ σ.dim s)
    (ha : a ∈ smallPolyRoots (σ t) V) (roots_T : T ⊆ smallPolyRoots (σ s) S)
    (le : t ≤ s + 2 := by omega)
    (subset : V ⊆ S ∪ T := by grind) : a ∈ smallPolyRoots (σ (s + 10)) S := by
  lift T to Finset R using hT
  let K := FractionRing R
  let φ := algebraMap R K
  have injective : Function.Injective φ := IsFractionRing.injective ..
  let x : PEmpty → K := PEmpty.elim
  let y : T → K := φ ∘ (↑)
  have few : Fintype.card (PEmpty ⊕ T ⊕ Unit) ≤ σ.dim (s + 2) := by
    simpa using σ.add_le_dim (s := s + 1) (σ.le_dim_of_level_le card s.le_succ)
      (one_le_two.trans (σ.two_le_dim _))
  have lower (b : T) : y b ∈ smallPolyRoots (σ (s + 2)) (φ '' S ∪ range x) :=
    mem_smallPolyRoots_of_le
      (map_mem_smallPolyRoots injective subset_union_left (roots_T b.2)) le_self_add
  have upper : φ a ∈ smallPolyRoots (σ (s + 2)) (φ '' S ∪ range y) := by
    simpa [y, range_comp, image_union] using
      (map_mem_smallPolyRoots_iff injective).2 (smallPolyRoots_mono (σ.mono le) subset ha)
  exact (map_mem_smallPolyRoots_iff injective).1 <| mem_smallPolyRoots_iff_hasSmallRelation.2 <|
    hasSmallRelation_of_tower few (by simp) lower fun _ ↦ upper
theorem Size.mem_smallPolyRoots_trans_range {y : κ → R} (card : Fintype.card κ ≤ σ.dim s)
    (ha : a ∈ smallPolyRoots (σ s) (S ∪ range y)) (hy : ∀ i, y i ∈ smallPolyRoots (σ s) S) :
    a ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_trans (finite_range y) ((ncard_range_le_card y).trans card) ha
    (range_subset_iff.2 hy)
theorem Size.mem_smallPolyRoots_insert_trans (ha : a ∈ smallPolyRoots (σ s) (insert b S))
    (hb : b ∈ smallPolyRoots (σ s) S) :
    a ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_trans (finite_singleton b) (by simpa using one_le_two.trans (σ.two_le_dim s))
    ha (by simpa using hb)
theorem Size.HasSmallRelation.exists_forall_mem_smallPolyRoots_pred {x : τ → R} {d : ℕ}
    {T : Fin (d + 1) → τ} (dep : HasSmallRelation (σ s) S (x ∘ T))
    (roots : ∀ i, x i ∈ smallPolyRoots (σ s) (S ∪ range (x ∘ T))) :
    ∃ T' : Fin d → τ, ∀ i, x i ∈ smallPolyRoots (σ (s + 10)) (S ∪ range (x ∘ T')) := by
  obtain ⟨_, J, free, over_J⟩ := exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s S (x ∘ T)
  obtain ⟨j, notMem : j ∉ range J⟩ := not_forall.1 (mt dep.comp_surjective free)
  have others : range (x ∘ T ∘ j.succAbove) = x ∘ T '' {j}ᶜ := by
    rw [← Fin.range_succAbove, ← range_comp, Function.comp_assoc]
  have root : x (T j) ∈ smallPolyRoots (σ s) (S ∪ x ∘ T '' {j}ᶜ) :=
    smallPolyRoots_mono le_rfl (by grind) (over_J j)
  refine ⟨T ∘ j.succAbove, fun i ↦ ?_⟩
  rw [others]
  exact mem_smallPolyRoots_insert_trans (smallPolyRoots_mono le_rfl (by grind) (roots i)) root
theorem Size.ncard_le_of_subset_smallPolyRoots (hσ : σ.Absorbs id) (finite : T.Finite)
    (few : T.ncard ≤ σ.dim s) (small : S ⊆ smallPolyRoots (σ s) T) :
    S.Finite ∧ S.ncard ≤ σ (s + 6) := by
  obtain ⟨finite_roots, count⟩ := ncard_smallPolyRoots_le finite few
  exact ⟨finite_roots.subset small,
    hσ.le_of_le_two_pow ((ncard_le_ncard small finite_roots).trans count)⟩
noncomputable abbrev Size.smallPolys (g : ℕ) (τ : Type) : Set (MvPolynomial τ R) :=
  smallPolysOver g (smallPolyRoots g ∅) τ
section Pair
variable (ha : a ∈ smallPolyRoots (σ s) S) (hb : b ∈ smallPolyRoots (σ s) S)
include ha hb
theorem Size.mem_smallPolyRoots_of_mem_smallFractions_pair {c : R}
    (hc : c ∈ smallFractions (σ (s + 1)) {a, b}) : c ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_trans (toFinite _) (σ.ncard_pair_le_dim s a b)
    (mem_smallPolyRoots_of_mem_smallFractions hc) (pair_subset ha hb)
theorem Size.sub_mem_smallPolyRoots : a - b ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha hb <|
    mem_smallFractions_of_mem_smallPolyValues <|
    sub_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp))
      (mem_smallPolyValues_of_mem (by simp))
theorem Size.add_mem_smallPolyRoots : a + b ∈ smallPolyRoots (σ (s + 10)) S := by
  simpa using sub_mem_smallPolyRoots ha (neg_mem_smallPolyRoots hb)
theorem Size.mul_mem_smallPolyRoots : a * b ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha hb <|
    mem_smallFractions_of_mem_smallPolyValues <|
    mul_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp))
      (mem_smallPolyValues_of_mem (by simp))
end Pair
theorem Size.pow_mem_smallPolyRoots {n : ℕ} (ha : a ∈ smallPolyRoots (σ s) S) (hn : n ≤ σ s) :
    a ^ n ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha ha <|
    mem_smallFractions_of_mem_smallPolyValues <|
    pow_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp)) hn
theorem Size.mem_smallPolyRoots_of_pow_mem_smallPolyRoots {n : ℕ} (ha : a ^ n ∈ smallPolyRoots (σ s) S)
    (pos : 0 < n) (hn : n ≤ σ s) : a ∈ smallPolyRoots (σ (s + 12)) S := by
  have power : 1 * a ^ n ∈ smallPolyValues (σ s) (insert (a ^ n) S) :=
    mem_smallPolyValues_of_mem (by simp)
  have size_le : σ s + n ≤ σ (s + 2) := (GrowthScale.add_le le_rfl hn).trans (σ.mono (by omega))
  exact mem_smallPolyRoots_insert_trans
    (mem_smallPolyRoots_of_mul_pow_mem n one_mem_smallPolyValues one_ne_zero power size_le)
    (mem_smallPolyRoots_of_le ha (by omega))
section Family
variable {ι : Type*} {I : Finset ι} {u : ι → R} (hI : I.card ≤ σ.dim s)
  (hu : ∀ i ∈ I, u i ∈ smallPolyRoots (σ s) S)
include hI hu
theorem Size.mem_smallRoots_of_mem_smallPolyValues_image
    (ha : a ∈ smallPolyValues (σ (s + 1)) (u '' I)) : a ∈ smallPolyRoots (σ (s + 11)) S :=
  have root : a ∈ smallPolyRoots (σ (s + 10)) S :=
    mem_smallPolyRoots_trans (I.finite_toSet.image u) ((ncard_image_le).trans (by simpa))
      (mem_smallPolyRoots_of_mem_smallPolyValues ha) (image_subset_iff.2 hu)
  mem_smallPolyRoots_of_le root (by omega)
theorem Size.sum_mem_smallPolyRoots : ∑ i ∈ I, u i ∈ smallPolyRoots (σ (s + 11)) S :=
  mem_smallRoots_of_mem_smallPolyValues_image hI hu <|
    sum_mem_smallPolyValues (σ.le_two_pow_of_le (σ.le_size_of_le_dim hI le_rfl))
      fun _ hi ↦ mem_smallPolyValues_of_mem (mem_image_of_mem u hi)
theorem Size.prod_mem_smallPolyRoots : ∏ i ∈ I, u i ∈ smallPolyRoots (σ (s + 11)) S :=
  mem_smallRoots_of_mem_smallPolyValues_image hI hu <|
    prod_mem_smallPolyValues (σ.le_size_of_le_dim hI le_rfl)
      fun _ hi ↦ mem_smallPolyValues_of_mem (mem_image_of_mem u hi)
end Family
theorem Size.det_mem_smallPolyRoots [DecidableEq κ] {M : Matrix κ κ R}
    (card : Fintype.card κ ^ 2 ≤ σ.dim s)
    (hM : ∀ i j, M i j ∈ smallPolyRoots (σ s) S) : M.det ∈ smallPolyRoots (σ (s + 13)) S := by
  have over_entries :
      M.det ∈ smallPolyValues (σ (s + 2)) (S ∪ range fun p : κ × κ => M p.1 p.2) :=
    det_mem_smallPolyValues
      (GrowthScale.le_size_of_le_dim ((Nat.le_self_pow two_ne_zero _).trans card) le_rfl)
      fun i j => mem_smallPolyValues_of_mem (.inr ⟨(i, j), rfl⟩)
  exact mem_smallPolyRoots_trans_range (σ.le_dim_of_level_le (by simpa [sq] using card) le_self_add)
    (mem_smallPolyRoots_of_mem_smallPolyValues over_entries)
    fun _ ↦ mem_smallPolyRoots_of_le (hM ..) le_self_add
end Domain
section Field
variable {K : Type u} [Field K] {S : Set K} {a b : K}
theorem Size.inv_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) S) :
    a⁻¹ ∈ smallPolyRoots (σ (s + 2)) S := by
  rcases eq_or_ne a 0 with rfl | ne
  · simpa using mem_smallPolyRoots_of_le ha le_self_add
  obtain ⟨P, small, hP, root⟩ := ha
  have := invertibleOfNonzero ne
  refine smallPolyRoots_mono (σ.three_mul_le s) Subset.rfl
    ⟨P.reverse, reverse_mem_smallPolyValues small, by simpa, ?_⟩
  simpa using (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id K) a P).2 root
theorem Size.div_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) S) (hb : b ∈ smallPolyRoots (σ s) S) :
    a / b ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha hb <| smallFractions_eq_div.ge
    ⟨a, mem_smallPolyValues_of_mem (by simp), b, mem_smallPolyValues_of_mem (by simp), rfl⟩
theorem Size.mem_smallPolyRoots_of_mul_eq {c : K} (ha : a ∈ smallPolyRoots (σ s) S)
    (hb : b ∈ smallPolyRoots (σ s) S)
    (ne : b ≠ 0) (eq : b * c = a) : c ∈ smallPolyRoots (σ (s + 10)) S := by
  simpa [← eq, ne] using div_mem_smallPolyRoots ha hb
theorem Size.zpow_mem_smallPolyRoots {n : ℤ} (ha : a ∈ smallPolyRoots (σ s) S) (hn : n.natAbs ≤ σ s) :
    a ^ n ∈ smallPolyRoots (σ (s + 12)) S := by
  have power : a ^ n.natAbs ∈ smallPolyRoots (σ (s + 10)) S := pow_mem_smallPolyRoots ha hn
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using mem_smallPolyRoots_of_le power (by omega)
  · simpa using inv_mem_smallPolyRoots power
open Matrix in
theorem Size.inv_apply_mem_smallPolyRoots [DecidableEq κ] {A : Matrix κ κ K}
    (card : Fintype.card κ ^ 2 ≤ σ.dim s) (hA : ∀ i j, A i j ∈ smallPolyRoots (σ s) S) (i j : κ) :
    A⁻¹ i j ∈ smallPolyRoots (σ (s + 25)) S := by
  have cramer : A⁻¹ i j = (A.updateRow j (Pi.single i 1)).det / A.det := by
    simp [inv_def, adjugate_apply, div_eq_inv_mul]
  have entries (k l) : A.updateRow j (Pi.single i 1) k l ∈ smallPolyRoots (σ s) S := by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs <;> simp [one_mem_smallPolyRoots, zero_mem_smallPolyRoots, hA]
  rw [cramer]
  exact mem_smallPolyRoots_of_le
    (div_mem_smallPolyRoots (det_mem_smallPolyRoots card entries) (det_mem_smallPolyRoots card hA))
      (by omega)
end Field
end
end

-- Lib.Elimination.Root.Derivative
section
open MvPolynomial Set
namespace Size
variable {k R κ : Type*} [CommRing k] [CommRing R] [Algebra k R] {σ : GrowthScale} {s g : ℕ}
  {S : Set R} {a : R}
theorem iterate_derivation_mem_smallPolyValues {D : Derivation k R R} {E j l : ℕ}
    (hD : MapsTo D S (smallPolyValues E S)) (ha : a ∈ smallPolyValues g S)
    (degree_le : g + j * E ≤ 2 ^ l) : D^[j] a ∈ smallPolyValues (g + j * (E + l)) S := by
  suffices IsSignedMonomialSum S (2 ^ (g + j * (E + l))) (g + j * E) (D^[j] a) from
    this.mono le_rfl (by lia)
  induction j with
  | zero => simpa using! ha
  | succ j ih =>
    replace degree_le : g + j * E ≤ 2 ^ l := by lia
    rw [Function.iterate_succ_apply']
    refine ((ih degree_le).derivation D .rfl hD).mono ?_ (by lia)
    grw [degree_le]
    exact le_of_eq (by ring)
theorem iterate_derivative_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallUnivariatePolys g S) (l : ℕ) :
    Polynomial.derivative^[l] P ∈ smallUnivariatePolys (g * (g + 1)) S := by
  have generators : MapsTo Polynomial.derivative' (insert .X (Polynomial.C '' S))
      (smallUnivariatePolys 0 S) := by
    simp [MapsTo, one_mem_smallPolyValues, zero_mem_smallPolyValues]
  obtain le | lt := le_or_gt l g
  · exact smallPolyValues_mono (by nlinarith) subset_rfl
      (iterate_derivation_mem_smallPolyValues generators hP g.lt_two_pow_self.le)
  · rw [P.iterate_derivative_eq_zero ((natDegree_le_of_mem_smallPolyValues hP).trans_lt lt)]
    exact zero_mem_smallPolyValues
theorem iterate_derivative_mem_smallPolyValues_add_two {P : Polynomial R}
    (hP : P ∈ smallUnivariatePolys (σ s) S) (l : ℕ) :
    Polynomial.derivative^[l] P ∈ smallUnivariatePolys (σ (s + 2)) S :=
  smallPolyValues_mono (σ.mul_le (σ.mono s.le_succ) (σ.add_le le_rfl (σ.one_le s))) subset_rfl
    (iterate_derivative_mem_smallPolyValues hP l)
variable [IsDomain R] [CharZero R]
theorem exists_isRoot_derivative_ne_zero (ha : a ∈ smallPolyRoots (σ s) S) :
    ∃ P ∈ smallUnivariatePolys (σ (s + 2)) S, P.IsRoot a ∧ ¬ P.derivative.IsRoot a := by
  obtain ⟨P, hP, ne, root⟩ := ha
  obtain ⟨_, ⟨m, rfl⟩, simple⟩ := P.exists_aeval_derivative_ne_zero (x := a) ne root
  exact ⟨_, iterate_derivative_mem_smallPolyValues_add_two hP m, simple⟩
theorem exists_eval_pderiv_ne_zero {x : Option κ → R}
    (hx : x none ∈ smallPolyRoots (σ s) (S ∪ range (x ∘ some))) :
    ∃ P ∈ smallPolysOver (σ (s + 2)) S (Option κ), eval x P = 0 ∧ eval x (pderiv none P) ≠ 0 := by
  set y := x ∘ some
  obtain ⟨_, small, root, simple⟩ := exists_isRoot_derivative_ne_zero hx
  let φ := (Polynomial.mapRingHom (eval y)).comp (optionEquivLeft R κ).toRingEquiv.toRingHom
  have image : insert .X (Polynomial.C '' (S ∪ range y)) = φ '' (C '' S ∪ range X) := by
    simp [φ, image_union, image_image, ← range_comp', Option.range_eq, image_insert_eq]
  rw [smallUnivariatePolys, image, ← image_smallPolyValues] at small
  obtain ⟨P, hP, rfl⟩ := small
  have value (Q) : eval x Q = (φ Q).eval (x none) := by
    simpa only [y, Option.elim_none_some] using! aeval_optionElim Q (x none) y
  exact ⟨P, hP, (value P).trans root,
    by simpa [value, φ, optionEquivLeft_pderiv_none] using simple⟩
variable {K : Type*} [Field K] [CharZero K] [Algebra k K] {S : Set K} {a : K}
theorem derivation_mem_smallFractions (D : Derivation k K K) (ha : a ∈ smallPolyRoots (σ s) S)
    (hD : MapsTo D S (smallPolyValues (σ s) S)) :
    D a ∈ smallFractions (σ (s + 4)) (insert a S) := by
  obtain ⟨P, hP, root, simple⟩ := exists_isRoot_derivative_ne_zero ha
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  let δ := Differential.mapCoeffs (A := K)
  have chain : P.derivative.eval a * D a = -(δ P).eval a := by
    simpa [root.eq_zero, eq_neg_iff_add_eq_zero, add_comm]
      using! (Differential.deriv_aeval_eq a P).symm
  have denominator : P.derivative ∈ smallUnivariatePolys (σ (s + 4)) S :=
    iterate_derivative_mem_smallPolyValues_add_two hP 1
  have size : σ (s + 2) + σ s + σ (s + 2) ≤ σ (s + 4) := by
    linarith [σ.three_mul_le (s + 2), σ.mono (le_self_add : s ≤ s + 2)]
  have numerator : δ P ∈ smallUnivariatePolys (σ (s + 4)) S := by
    refine smallPolyValues_mono size .rfl (derivation_mem_smallPolyValues_add δ hP .rfl ?_)
    rintro _ (rfl | ⟨c, hc, rfl⟩)
    · simpa [δ] using zero_mem_smallPolyValues
    · rw [Differential.mapCoeffs_C]
      exact polynomial_C_mem_smallPolyValues (hD hc)
  rw [smallFractions, ← image_eval_smallUnivariatePolys]
  exact ⟨_, ⟨_, neg_mem_smallPolyValues numerator, rfl⟩, _, ⟨_, denominator, rfl⟩, Ne.isUnit simple,
    by simpa using chain⟩
theorem derivation_mem_smallPolyRoots (D : Derivation k K K) (ha : a ∈ smallPolyRoots (σ s) S)
    (hD : MapsTo D S (smallPolyValues (σ s) S)) : D a ∈ smallPolyRoots (σ (s + 15)) S :=
  have root : D a ∈ smallPolyRoots (σ (s + 5)) (insert a S) :=
    mem_smallPolyRoots_of_mem_smallFractions (derivation_mem_smallFractions D ha hD)
  mem_smallPolyRoots_insert_trans root (mem_smallPolyRoots_of_le ha le_self_add)
end Size
end

-- Lib.Elimination.Root.ChangeOfBasis
section
open MvPolynomial Set
namespace Size
variable {R : Type*} [CommRing R] {K : Type*} [Field K] {ι κ τ : Type*} [Fintype κ]
variable {σ : GrowthScale} {s g : ℕ}
theorem HasSmallRelation.mem_smallPolyRoots {A : Type*} [CommRing A] [Algebra A R] {S : Set A}
    {z : Option τ → R} (related : HasSmallRelation g (algebraMap A R '' S) z)
    (free : AlgebraicIndependent A (z ∘ some)) :
    z none ∈ smallPolyRoots g (algebraMap A R '' S ∪ range (z ∘ some)) :=
  (hasSmallRelation_optionElim_iff.1 related).resolve_left
    (·.not_algebraicIndependent (image_subset_range ..) free)
theorem mem_smallPolyRoots_of_degreeOf_le {k : Type*} [Field k] [Algebra k K] {a : K} {t : κ → K}
    (free : AlgebraicIndependent k t) {Q : MvPolynomial (Option κ) k} (ne : Q ≠ 0)
    (root : aeval (Option.elim · a t) Q = 0) (card : Fintype.card (Option κ) ≤ σ s)
    (degree : ∀ o, Q.degreeOf o ≤ σ s) :
    a ∈ smallPolyRoots (σ (s + 3)) (algebraMap k K '' univ ∪ range t) := by
  have total : Q.totalDegree ≤ σ (s + 1) := Finset.sup_le fun m hm ↦ by
    grw [Finsupp.sum_fintype _ _ (by simp), Q.monomial_le_degreeOf _ hm, degree]
    simpa using GrowthScale.mul_le card le_rfl
  have small : Q ∈ smallPolysOver (σ (s + 3)) univ _ :=
    mem_smallPolysOver_univ (card.trans (σ.mono s.le_succ)) total
  exact (hasSmallRelation_iff_exists_aeval_eq_zero.2 ⟨Q, small, ne, root⟩).mem_smallPolyRoots free
theorem hasSmallRelation_of_mem_smallPolyRoots {A : Type*} [CommRing A] [Algebra A K]
    {S : Set A} {x : κ → K} [Finite τ] (hx : AlgebraicIndependent A x)
    (card : Fintype.card κ ≤ σ.dim s) {t : τ → K}
    (ht : ∀ i, t i ∈ smallPolyRoots (σ s) (algebraMap A K '' S ∪ range x))
    (dependent : ¬ AlgebraicIndependent A t) :
    HasSmallRelation (σ (s + 10)) (algebraMap A K '' S) t :=
  hasSmallRelation_of_not_algebraicIndependent hx (fun j ↦ mem_smallPolyRoots_of_mem (by simp))
    (fun _ ↦ hasSmallRelation_of_card_lt card (by simp)) ht dependent
variable {a : K}
theorem mem_smallPolyRoots_of_isAlgebraic_adjoin {k ν : Type*} [Field k] [Algebra k K] [Finite ν]
    {S : Set k} {x : κ → K} (hx : AlgebraicIndependent k x) {y : ν → K}
    (card : Fintype.card κ ≤ σ.dim s)
    (hy : ∀ i, y i ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range x))
    (ha : a ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range x))
    (alg : IsAlgebraic (IntermediateField.adjoin k (range y)) a) :
    a ∈ smallPolyRoots (σ (s + 10)) (algebraMap k K '' S ∪ range y) := by
  obtain ⟨J, free, algebraic⟩ := exists_algebraicIndependent_restrict k y
  have over_J : IsAlgebraic (Algebra.adjoin k (range fun j : J ↦ y j)) a :=
    (IntermediateField.isAlgebraic_adjoin_iff.1 alg).adjoin_of_forall_isAlgebraic
      fun x hx ↦ forall_mem_range.2 algebraic x hx.1
  have related :
      HasSmallRelation (σ (s + 10)) (algebraMap k K '' S) (Option.elim · a fun j : J ↦ y j) :=
    hasSmallRelation_of_mem_smallPolyRoots hx card (Option.rec ha (hy ·))
      fun independent ↦ (AlgebraicIndependent.option_iff.1 independent).2 over_J
  exact smallPolyRoots_mono le_rfl (union_subset_union_right _ (range_comp_subset_range _ y))
    (related.mem_smallPolyRoots free)
theorem exists_le_two_pow_isIntegral_natCast_mul (ha : a ∈ smallPolyRoots g ∅) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ g ∧ IsIntegral ℤ (N * a) := by
  obtain ⟨Q, small, ne, root⟩ :=
    exists_eval₂_eq_zero_of_mem_smallPolyRoots (U := ∅) (algebraMap ℤ K) (by simpa)
  have le : Q.leadingCoeff.natAbs ≤ 2 ^ g := by
    simpa [mem_smallPolyValues_empty] using polynomial_coeff_mem_smallPolyValues small Q.natDegree
  have integral : IsIntegral ℤ (Q.leadingCoeff.sign • Q.leadingCoeff • a) :=
    (isIntegral_leadingCoeff_smul Q a root).smul _
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, natCast_zsmul, nsmul_eq_mul] at integral
  exact ⟨_, by simpa, le, integral⟩
theorem den_le_of_mem_smallPolyRoots {q : ℚ} (hq : q ∈ smallPolyRoots g ∅) : q.den ≤ 2 ^ g := by
  obtain ⟨N, pos, le, integral⟩ := exists_le_two_pow_isIntegral_natCast_mul hq
  obtain ⟨m, (eq : (m : ℚ) = N * q)⟩ := IsIntegrallyClosed.isIntegral_iff.1 integral
  have dvd : q.den ∣ N := by
    simpa [Rat.divInt_eq_div, eq, pos.ne', Int.natCast_dvd_natCast] using Rat.den_dvd m N
  exact (Nat.le_of_dvd pos dvd).trans le
theorem mem_smallPolyRoots_of_num_den_le {q : ℚ} (le : q.num.natAbs ≤ g ∧ q.den ≤ g) :
    q ∈ smallPolyRoots g ∅ := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one.2 (q.pos.trans_le le.2)
  have numerator : (q.den : ℚ) * q ^ 1 ∈ smallPolyValues g ∅ := by
    simpa using intCast_mem_smallPolyValues (le.1.trans g.lt_two_pow_self)
  exact mem_smallPolyRoots_of_mul_pow_mem 1
    (natCast_mem_smallPolyValues_of_le_two_pow (le.2.trans g.lt_two_pow_self)) (by simp)
    numerator le_rfl
end Size
end

-- Lib.Height.Absolute
section
open Module Function Real IsDedekindDomain IntermediateField Height
theorem Function.HasFiniteSupport.indicator {α M : Type*} [Zero M] {f : α → M}
    (hf : HasFiniteSupport f) (s : Set α) : HasFiniteSupport (s.indicator f) :=
  hf.subset (by simp)
theorem Real.le_exp_posLog (t : ℝ) : t ≤ exp (log⁺ t) :=
  (le_exp_log t).trans (exp_le_exp.mpr (le_max_right _ _))
theorem AbsoluteValue.iSup_apply_pos {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    {x : ι → K} (hx : x ≠ 0) : 0 < ⨆ i, w (x i) :=
  have ⟨i, hi⟩ := ne_iff.1 hx
  (w.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
theorem AbsoluteValue.log_iSup_mul {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    {c : K} (hc : c ≠ 0)
    {x : ι → K} (hx : x ≠ 0) : log (⨆ i, w (c * x i)) = log (w c) + log (⨆ i, w (x i)) := by
  simp only [map_mul, ← Real.mul_iSup_of_nonneg (w.nonneg c),
    log_mul (w.ne_zero hc) (w.iSup_apply_pos hx).ne']
theorem AbsoluteValue.log_iSup_elim_one {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    (x : ι → K) : log (⨆ o : Option ι, w (o.elim 1 x)) = log⁺ (⨆ i, w (x i)) := by
  rw [posLog_eq_log_max_one (Real.iSup_nonneg fun _ ↦ w.nonneg _)]
  refine congrArg log (eq_of_forall_ge_iff fun c ↦ ?_)
  cases isEmpty_or_nonempty ι <;> simp [ciSup_le_iff, Option.forall, -ciSup_unique]
section
namespace NumberField
end NumberField
open NumberField
instance {K : Type*} [Field K] [CharZero K] (F : IntermediateField ℚ K) [FiniteDimensional ℚ F] :
    NumberField F where
noncomputable def NumberField.absLogHeight {K ι : Type*} [Field K] [CharZero K]
    (x : ι → K) : ℝ :=
  sSup {h | ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
    (x = fun i ↦ c * y i) ∧ h = logHeight y / finrank ℚ F}
noncomputable def NumberField.affineAbsLogHeight {K ι : Type*} [Field K] [CharZero K] (x : ι → K) : ℝ :=
  absLogHeight fun o : Option ι ↦ o.elim 1 x
variable {ι κ : Type*} [Finite ι] [Finite κ]
section Relative
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
theorem NumberField.logHeight_div_finrank_eq_placeAverage (x : ι → K) :
    logHeight x / finrank ℚ K = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  rw [div_eq_iff_mul_eq (mod_cast finrank_pos.ne'), mul_comm, eq_comm]
  obtain rfl | ne := eq_or_ne x 0
  · simp
  have infinite (v : InfinitePlace K) : (⨆ i, v (x i)) ^ v.mult ≠ 0 :=
    (pow_pos (v.1.iSup_apply_pos ne) _).ne'
  have finite (v : FinitePlace K) : 0 < ⨆ i, v (x i) := v.1.iSup_apply_pos ne
  calc logHeight x = ∑ v : InfinitePlace K, log ((⨆ i, v (x i)) ^ v.mult) +
        ∑ᶠ v : FinitePlace K, log (⨆ i, v (x i)) := by
        rw [logHeight_eq_log_mulHeight, mulHeight_eq ne, ← log_finprod finite,
          ← log_prod fun v _ ↦ infinite v, log_mul (Finset.prod_ne_zero_iff.2 fun v _ ↦ infinite v)
            (finprod_ne_zero fun v ↦ (finite v).ne')]
    _ = _ := by
        have : Nonempty ι := (ne_iff.1 ne).nonempty
        rw [FinitePlace.finrank_mul_placeAverage (Place.hasFiniteSupport_log_iSup_abs x)]
        simp only [← log_pow, Real.iSup_pow fun _ ↦ apply_nonneg _ _, FinitePlace.apply_eq_abs_pow,
          Place.abs_infinite]
theorem NumberField.logHeight_map_div_finrank (φ : K →+* L) (x : ι → K) :
    logHeight (fun i ↦ φ (x i)) / finrank ℚ L = logHeight x / finrank ℚ K := by
  let := φ.toAlgebra
  rw [logHeight_div_finrank_eq_placeAverage, logHeight_div_finrank_eq_placeAverage,
    ← placeAverage_under (K := K) L (Place.hasFiniteSupport_log_iSup_abs x)]
  simp only [← Place.abs_algebraMap, φ.algebraMap_toAlgebra]
theorem NumberField.absLogHeight_mul_map_eq_div {Ω : Type*} [Field Ω] [CharZero Ω] (φ : K →+* Ω) (x : ι → K)
    {c : Ω} (hc : c ≠ 0) : absLogHeight (fun i ↦ c * φ (x i)) = logHeight x / finrank ℚ K := by
  let K' := φ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] K' := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ K' := e.toLinearEquiv.finiteDimensional
  rw [absLogHeight, ← logHeight_map_div_finrank e.toRingHom]
  refine IsGreatest.csSup_eq ⟨⟨K', {}, c, hc, _, rfl, rfl⟩, ?_⟩
  rintro _ ⟨F, _, a, ha, y, eq, rfl⟩
  obtain rfl | ne := eq_or_ne y 0
  · simpa using by positivity
  obtain ⟨j, hj : y j ≠ 0⟩ := ne_iff.1 ne
  let E := F ⊔ K'
  let y' (i) : E := inclusion le_sup_left (y i)
  let x' (i) : E := inclusion le_sup_right (e (x i))
  have value (i) : (x' i : Ω) = a / c * y' i := by
    rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm]
    exact congrFun eq i
  have multiple : x' = (x' j / y' j) • y' := funext fun i ↦ Subtype.ext (by simp [value, y', hj])
  have factor_ne : x' j / y' j ≠ 0 := by simp [Subtype.ext_iff, value, y', ha, hc, hj]
  calc logHeight y / finrank ℚ F = logHeight y' / finrank ℚ E :=
        (logHeight_map_div_finrank (inclusion le_sup_left).toRingHom y).symm
    _ = logHeight x' / finrank ℚ E := by rw [multiple, logHeight_smul_eq_logHeight _ factor_ne]
    _ ≤ _ := (logHeight_map_div_finrank (inclusion le_sup_right).toRingHom _).le
theorem NumberField.absLogHeight_eq_logHeight_div_finrank (x : ι → K) :
    absLogHeight x = logHeight x / finrank ℚ K := by
  simpa using absLogHeight_mul_map_eq_div (.id K) x one_ne_zero
theorem NumberField.absLogHeight_eq_placeAverage (x : ι → K) :
    absLogHeight x = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) :=
  (absLogHeight_eq_logHeight_div_finrank x).trans (logHeight_div_finrank_eq_placeAverage x)
end Relative
section CharZero
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
theorem NumberField.absLogHeight_nonneg (x : ι → K) : 0 ≤ absLogHeight x := by
  rw [absLogHeight]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨F, _, c, -, y, -, rfl⟩
  positivity
omit [Finite ι] in
theorem NumberField.absLogHeight_of_not_isIntegral {x : ι → K} (i j : ι) (hx : ¬IsIntegral ℚ (x i / x j)) :
    absLogHeight x = 0 := by
  rw [absLogHeight, ← Real.sSup_empty]
  refine congrArg _ (Set.eq_empty_of_forall_notMem ?_)
  rintro _ ⟨F, _, c, hc, y, rfl, -⟩
  exact hx (by simpa [mul_div_mul_left, hc] using (IsIntegral.of_finite ℚ (y i / y j)).map F.val)
theorem NumberField.exists_numberField_map_eq_of_isIntegral {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (y : ι → F), x = fun i ↦ (y i : K) :=
  have := finiteDimensional_adjoin (Set.forall_mem_range.mpr hx)
  ⟨adjoin ℚ (Set.range x), {}, fun i ↦ ⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩
omit [Finite ι] in
theorem IntermediateField.exists_eq_mul_coe_of_div_mem {E : Type*} [Field E] [Algebra E K]
    (F : IntermediateField E K) {x : ι → K} (h : ∀ i j, x i / x j ∈ F) :
    ∃ c ≠ (0 : K), ∃ y : ι → F, x = fun i ↦ c * y i := by
  by_cases! zero : ∀ i, x i = 0
  · exact ⟨1, one_ne_zero, 0, by simp [funext_iff, zero]⟩
  · obtain ⟨i, hi⟩ := zero
    exact ⟨x i, hi, fun j ↦ ⟨x j / x i, h j i⟩, funext fun j ↦ (mul_div_cancel₀ _ hi).symm⟩
theorem NumberField.exists_numberField_eq_mul_coe {x : ι → K} (hx : ∀ i j, IsIntegral ℚ (x i / x j)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
      x = fun i ↦ c * y i := by
  obtain ⟨F, _, r, eq⟩ := exists_numberField_map_eq_of_isIntegral fun p : ι × ι ↦ hx p.1 p.2
  exact ⟨F, ‹_›, F.exists_eq_mul_coe_of_div_mem fun i j ↦ (congrFun eq (i, j)).symm ▸ (r (i, j)).2⟩
theorem NumberField.absLogHeight_mul_map_comp_pow (φ : K →+* L) {f : κ → ι} (hf : Surjective f) (x : ι → K)
    {c : L} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    absLogHeight (fun j ↦ c * φ (x (f j) ^ n)) = n * absLogHeight x := by
  obtain ⟨g, section_eq⟩ := hf.hasRightInverse
  by_cases! hx : ∀ i j, IsIntegral ℚ (x i / x j)
  ·
    obtain ⟨F, _, a, ha, x, rfl⟩ := exists_numberField_eq_mul_coe hx
    have same : logHeight (x ∘ f) = logHeight x := le_antisymm (logHeight_comp_le f x) <| by
      simpa [comp_assoc, section_eq.comp_eq_id] using logHeight_comp_le g (x ∘ f)
    simp only [mul_pow, map_mul, ← mul_assoc]
    calc _ = logHeight ((x ∘ f) ^ n) / finrank ℚ F :=
          absLogHeight_mul_map_eq_div (φ.comp (algebraMap F K)) ((x ∘ f) ^ n) (by simp [hc, ha])
      _ = n * (logHeight x / finrank ℚ F) := by rw [logHeight_pow, same, mul_div_assoc]
      _ = _ := congrArg _ (absLogHeight_mul_map_eq_div (algebraMap F K) x ha).symm
  ·
    obtain ⟨i, j, hij⟩ := hx
    rw [absLogHeight_of_not_isIntegral i j hij, mul_zero,
      absLogHeight_of_not_isIntegral (g i) (g j)]
    simpa [mul_div_mul_left, hc, section_eq _, ← div_pow, IsIntegral.pow_iff hn] using
      mt (isIntegral_algHom_iff φ.toRatAlgHom φ.injective).1 hij
@[simp] theorem NumberField.absLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : absLogHeight (fun i ↦ φ (x i)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (φ : K →+* L) surjective_id x one_ne_zero one_pos
theorem NumberField.absLogHeight_comp_of_surjective {f : κ → ι} (hf : Surjective f) (x : ι → K) :
    absLogHeight (fun j ↦ x (f j)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (.id K) hf x one_ne_zero one_pos
theorem NumberField.absLogHeight_const_mul (x : ι → K) {c : K} (hc : c ≠ 0) :
    absLogHeight (fun i ↦ c * x i) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (.id K) surjective_id x hc one_pos
theorem NumberField.absLogHeight_eq_affineAbsLogHeight_div {x : ι → K} {j : ι} (hj : x j ≠ 0) :
    absLogHeight x = affineAbsLogHeight fun i ↦ x i / x j := by
  have onto : Surjective fun o : Option ι ↦ o.getD j := fun i ↦ ⟨some i, rfl⟩
  rw [← absLogHeight_const_mul x (inv_ne_zero hj), ← absLogHeight_comp_of_surjective onto,
    affineAbsLogHeight]
  congr with (_ | i) <;> simp [hj, div_eq_inv_mul]
theorem NumberField.absLogHeight₁_eq_absLogHeight (x : K) : absLogHeight₁ x = absLogHeight ![x, 1] := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have eq : ![x, 1] = fun i ↦ algebraMap ℚ⟮x⟯ K (![AdjoinSimple.gen ℚ x, 1] i) := by
      ext i
      fin_cases i <;> rfl
    rw [eq, absLogHeight_map, absLogHeight_eq_logHeight_div_finrank, ← logHeight₁_eq_logHeight,
      logHeight₁_eq_log_mulHeight₁, absLogHeight₁, absMulHeight₁, dite_eq_left hx,
      log_rpow (mulHeight₁_pos _), inv_mul_eq_div]
  · rw [absLogHeight_of_not_isIntegral 0 1 (by simpa)]
    simp [absLogHeight₁, absMulHeight₁, hx]
theorem NumberField.absLogHeight₁_eq_affineAbsLogHeight (x : K) :
    absLogHeight₁ x = affineAbsLogHeight fun _ : Fin 1 ↦ x := by
  rw [absLogHeight₁_eq_absLogHeight, affineAbsLogHeight,
    ← absLogHeight_comp_of_surjective finSuccEquivLast.surjective]
  congr with i
  fin_cases i <;> rfl
@[simp] theorem NumberField.affineAbsLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : affineAbsLogHeight (fun i ↦ φ (x i)) = affineAbsLogHeight x := by
  rw [affineAbsLogHeight, affineAbsLogHeight, ← absLogHeight_map φ]
  congr 1
  ext (_ | i) <;> simp
@[simp] theorem NumberField.absLogHeight₁_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : K) : absLogHeight₁ (φ x) = absLogHeight₁ x := by
  simp only [absLogHeight₁_eq_affineAbsLogHeight, affineAbsLogHeight_map φ fun _ ↦ x]
section Coe
variable {E Ω : Type*} [Field E] [Field Ω] [CharZero Ω] [Algebra E Ω] (F : IntermediateField E Ω)
@[simp] theorem NumberField.absLogHeight_coe (x : ι → F) : absLogHeight (fun i ↦ (x i : Ω)) = absLogHeight x :=
  absLogHeight_map F.val x
@[simp] theorem NumberField.affineAbsLogHeight_coe (x : ι → F) :
    affineAbsLogHeight (fun i ↦ (x i : Ω)) = affineAbsLogHeight x :=
  affineAbsLogHeight_map F.val x
@[simp] theorem NumberField.absLogHeight₁_coe (x : F) : absLogHeight₁ (x : Ω) = absLogHeight₁ x :=
  absLogHeight₁_map F.val x
end Coe
theorem NumberField.affineAbsLogHeight_nonneg (x : ι → K) : 0 ≤ affineAbsLogHeight x := absLogHeight_nonneg _
theorem NumberField.absLogHeight₁_nonneg (x : K) : 0 ≤ absLogHeight₁ x :=
  (absLogHeight_nonneg _).trans_eq (absLogHeight₁_eq_absLogHeight x).symm
theorem NumberField.sum_absLogHeight₁_nonneg {ι : Type*} [Fintype ι] (x : ι → K) :
    0 ≤ ∑ i, absLogHeight₁ (x i) :=
  Finset.sum_nonneg fun _ _ ↦ absLogHeight₁_nonneg _
theorem NumberField.absLogHeight₁_eq_logHeight₁_div_finrank {F : Type*} [Field F] [NumberField F] (x : F) :
    absLogHeight₁ x = logHeight₁ x / finrank ℚ F := by
  rw [absLogHeight₁_eq_absLogHeight, absLogHeight_eq_logHeight_div_finrank, logHeight₁_eq_logHeight]
theorem NumberField.affineAbsLogHeight_eq_absLogHeight_cons {n : ℕ} (x : Fin n → K) :
    affineAbsLogHeight x = absLogHeight (Fin.cons 1 x : Fin (n + 1) → K) := by
  rw [affineAbsLogHeight, ← absLogHeight_comp_of_surjective (finSuccEquiv n).surjective]
  congr with i
  cases i using Fin.cases <;> simp
@[simp] theorem NumberField.absLogHeight_zero : absLogHeight (0 : ι → K) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank,
    ← Pi.zero_def] using absLogHeight_map (algebraMap ℚ K) (0 : ι → ℚ)
@[simp] theorem NumberField.absLogHeight_one : absLogHeight (fun _ : ι ↦ (1 : K)) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank] using absLogHeight_map (algebraMap ℚ K) (1 : ι → ℚ)
theorem NumberField.absLogHeight_pow (x : ι → K) (n : ℕ) :
    absLogHeight (fun i ↦ x i ^ n) = n * absLogHeight x := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  · simpa using absLogHeight_mul_map_comp_pow (.id K) surjective_id x one_ne_zero hn
@[simp] theorem NumberField.absLogHeight₁_pow (x : K) (n : ℕ) :
    absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  simp only [absLogHeight₁_eq_absLogHeight, ← absLogHeight_pow]
  congr with i
  fin_cases i <;> simp
@[simp] theorem NumberField.absLogHeight₁_neg (x : K) : absLogHeight₁ (-x) = absLogHeight₁ x := by
  simpa only [absLogHeight₁_pow, mul_right_inj' (by simp : ((2 : ℕ) : ℝ) ≠ 0)] using
    congrArg absLogHeight₁ (neg_sq x)
@[simp] theorem NumberField.absLogHeight₁_inv (x : K) : absLogHeight₁ x⁻¹ = absLogHeight₁ x := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [inv_zero]
  simp only [absLogHeight₁_eq_absLogHeight]
  rw [← absLogHeight_const_mul _ hx, ← absLogHeight_comp_of_surjective Fin.rev_surjective]
  congr with i
  fin_cases i <;> simp [hx]
@[simp] theorem NumberField.absLogHeight₁_zpow (x : K) (n : ℤ) :
    absLogHeight₁ (x ^ n) = |(n : ℝ)| * absLogHeight₁ x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
theorem NumberField.absLogHeight₁_ratCast (q : ℚ) : absLogHeight₁ (q : K) = log (max q.num.natAbs q.den) := by
  rw [← eq_ratCast (algebraMap ℚ K), absLogHeight₁_map, absLogHeight₁_eq_logHeight₁_div_finrank,
    Rat.logHeight₁_eq_log_max]
  simp
@[simp] theorem NumberField.absLogHeight₁_natCast (n : ℕ) : absLogHeight₁ (n : K) = log n := by
  rw [← Rat.cast_natCast, absLogHeight₁_ratCast, ← log_of_nat_eq_posLog,
    posLog_eq_log_max_one n.cast_nonneg]
  simp [max_comm]
@[simp] theorem NumberField.absLogHeight₁_zero : absLogHeight₁ (0 : K) = 0 := by
  simpa using absLogHeight₁_natCast (K := K) 0
@[simp] theorem NumberField.absLogHeight₁_one : absLogHeight₁ (1 : K) = 0 := by
  simpa using absLogHeight₁_natCast (K := K) 1
@[simp] theorem NumberField.absLogHeight₁_ofNat (n : ℕ) [n.AtLeastTwo] :
    absLogHeight₁ (ofNat(n) : K) = log ofNat(n) :=
  absLogHeight₁_natCast n
@[simp] theorem NumberField.absLogHeight₁_intCast (n : ℤ) : absLogHeight₁ (n : K) = log n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
end CharZero
section NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem NumberField.finrank_mul_absLogHeight (x : ι → K) : finrank ℚ K * absLogHeight x = logHeight x := by
  rw [absLogHeight_eq_logHeight_div_finrank, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]
theorem NumberField.finrank_mul_absLogHeight₁ (x : K) : finrank ℚ K * absLogHeight₁ x = logHeight₁ x := by
  rw [absLogHeight₁_eq_logHeight₁_div_finrank, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]
theorem NumberField.affineAbsLogHeight_eq_placeAverage (x : ι → K) :
    affineAbsLogHeight x = placeAverage fun w : Place K ↦ log⁺ (⨆ i, w.abs (x i)) := by
  simp only [affineAbsLogHeight, absLogHeight_eq_placeAverage, AbsoluteValue.log_iSup_elim_one]
theorem NumberField.absLogHeight₁_eq_placeAverage (x : K) :
    absLogHeight₁ x = placeAverage fun w : Place K ↦ log⁺ (w.abs x) := by
  simp only [absLogHeight₁_eq_affineAbsLogHeight, affineAbsLogHeight_eq_placeAverage, ciSup_const]
theorem NumberField.Place.posLog_abs_finite (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    log⁺ ((finite v).abs x) = ((-v.ord x)⁺ : ℤ) * (finite v).valueGroupStep := by
  rw [posLog_apply, log_abs_finite, posPart_def, max_comm]
  simp [max_mul_of_nonneg _ _ (finite v).valueGroupStep_nonneg]
theorem NumberField.absLogHeight₁_eq_embeddings_add_primeAverage (x : K) :
    absLogHeight₁ x = (∑ σ : K →+* ℂ, log⁺ ‖σ x‖) / finrank ℚ K +
      primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ ((-v.ord x)⁺ : ℤ) := by
  rw [absLogHeight₁_eq_placeAverage,
    placeAverage_eq_embeddings_add_primeAverage (Place.posLog_abs_finite · x)
      (Place.hasFiniteSupport_log_abs x).posLog]
  simp only [Place.abs_infinite, InfinitePlace.apply]
theorem NumberField.Place.abs_le_exp_log_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_log _)
theorem NumberField.Place.abs_le_exp_posLog_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log⁺ (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_posLog _)
theorem NumberField.absLogHeight_le_placeAverage {x : ι → K} (hx : x ≠ 0) {f : Place K → ℝ}
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight x ≤ placeAverage f := by
  rw [absLogHeight_eq_placeAverage]
  refine placeAverage_mono (fun w ↦ ?_) (Place.hasFiniteSupport_log_iSup_abs x) hf_fin
  rw [log_le_iff_le_exp (w.abs.iSup_apply_pos hx)]
  exact Real.iSup_le (hf w) (exp_nonneg _)
theorem NumberField.affineAbsLogHeight_le_placeAverage {x : ι → K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    affineAbsLogHeight x ≤ placeAverage f :=
  absLogHeight_le_placeAverage (ne_iff.mpr ⟨none, one_ne_zero⟩) (by simp [Option.forall, *])
theorem NumberField.absLogHeight₁_le_placeAverage {x : K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w, w.abs x ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight₁ x ≤ placeAverage f := by
  rw [absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_le_placeAverage hf₀ fun w _ ↦ hf w
theorem NumberField.abs_log_norm_le_finrank_mul_absLogHeight₁ (x : K) (σ : K →+* ℂ) :
    |log ‖σ x‖| ≤ finrank ℚ K * absLogHeight₁ x := by
  have upper (y : K) : log ‖σ y‖ ≤ finrank ℚ K * absLogHeight₁ y := by
    grw [absLogHeight₁_eq_placeAverage,
      ← le_finrank_mul_placeAverage (fun _ ↦ posLog_nonneg) (.infinite (.mk σ))
        (Place.hasFiniteSupport_log_abs y).posLog]
    exact le_max_right _ _
  exact abs_le'.mpr ⟨upper x, by simpa using upper x⁻¹⟩
theorem NumberField.placeAverage_abs_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ |log (w.abs x)|) = 2 * absLogHeight₁ x := by
  simp only [abs_log_eq_posLog_add_posLog_inv, ← map_inv₀]
  rw [placeAverage_add (Place.hasFiniteSupport_log_abs x).posLog
      (Place.hasFiniteSupport_log_abs x⁻¹).posLog,
    ← absLogHeight₁_eq_placeAverage, ← absLogHeight₁_eq_placeAverage,
    absLogHeight₁_inv, two_mul]
theorem NumberField.primeAverage_posPart_ord_le_absLogHeight₁ (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.ord x)⁺ : ℤ)) ≤ absLogHeight₁ x := by
  rw [← absLogHeight₁_inv, absLogHeight₁_eq_embeddings_add_primeAverage]
  simp only [Valuation.ord_inv, neg_neg, le_add_iff_nonneg_left]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ posLog_nonneg) (Nat.cast_nonneg _)
theorem NumberField.primeAverage_le_absLogHeight₁ {L : Type*} [Field L] [NumberField L] [Algebra K L] {x : L}
    {b : HeightOneSpectrum (𝓞 K) → ℝ} (finite : b.HasFiniteSupport)
    (le : ∀ Q : HeightOneSpectrum (𝓞 L),
      0 < b (Q.under (𝓞 K)) → Q.asIdeal.ramificationIdx (𝓞 K) * b (Q.under (𝓞 K)) ≤ Q.ord x) :
    primeAverage b ≤ absLogHeight₁ x := by
  grw [← primeAverage_under L finite, ← primeAverage_posPart_ord_le_absLogHeight₁]
  refine primeAverage_mono (fun Q ↦ ?_) (.fun_mul_right _ (finite_preimage_under L finite))
    ((HeightOneSpectrum.hasFiniteSupport_ord (R := 𝓞 L) x).subset fun _ ↦ mt fun hz ↦ by simp [hz])
  obtain nonpos | pos := le_or_gt (b (Q.under (𝓞 K))) 0
  · grw [nonpos, mul_zero, ← posPart_nonneg, Int.cast_zero]
  · grw [le Q pos, ← le_posPart]
end NumberField
section Algebraic
instance NumberField.isAlgebraic_rat_algebraicClosure (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
  Algebra.IsAlgebraic.trans ℚ K _
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
theorem NumberField.exists_numberField_map_eq₂ (x : ι → K) (y : κ → K) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (x' : ι → F) (y' : κ → F),
      (x = fun i ↦ (x' i : K)) ∧ y = fun j ↦ (y' j : K) := by
  obtain ⟨F, hF, z, hz⟩ := exists_numberField_map_eq_of_isIntegral fun i ↦
    Algebra.IsIntegral.isIntegral (Sum.elim x y i)
  exact ⟨F, hF, z ∘ Sum.inl, z ∘ Sum.inr, congr($hz ∘ Sum.inl), congr($hz ∘ Sum.inr)⟩
end Algebraic
end
end

-- Lib.Height.Combination
section
open Module Function Real Height Matrix
namespace NumberField
variable {K ι κ α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι] [Finite κ]
theorem absLogHeight_le_of_range_subset {x : ι → K} {y : κ → K}
    (hxy : ∀ i, x i = 0 ∨ ∃ j, x i = y j) : absLogHeight x ≤ absLogHeight y := by
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  have subset : Set.range x ⊆ Set.range (Sum.elim y (0 : Unit → F)) :=
    Set.range_subset_iff.2 fun i ↦ by simpa [eq_comm, or_comm] using hxy i
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 subset
  simp only [absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
  grw [logHeight_comp_le, logHeight_sumElim_zero_eq]
theorem absLogHeight_eq_zero_of_eq_zero_or_one {x : ι → K} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    absLogHeight x = 0 :=
  (absLogHeight_nonneg x).antisymm' <|
    (absLogHeight_le_of_range_subset (by simpa)).trans_eq (absLogHeight_one (ι := Unit))
theorem absLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    absLogHeight (fun j ↦ x (f j)) ≤ absLogHeight x :=
  absLogHeight_le_of_range_subset fun j ↦ .inr ⟨f j, rfl⟩
theorem absLogHeight_le_affineAbsLogHeight (x : ι → K) : absLogHeight x ≤ affineAbsLogHeight x :=
  absLogHeight_comp_le some fun o : Option ι ↦ o.elim 1 x
theorem affineAbsLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    affineAbsLogHeight (fun j ↦ x (f j)) ≤ affineAbsLogHeight x :=
  absLogHeight_le_of_range_subset (by simp [Option.forall, Option.exists])
theorem absLogHeight₁_le_affineAbsLogHeight (x : ι → K) (i : ι) :
    absLogHeight₁ (x i) ≤ affineAbsLogHeight x := by
  rw [absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_comp_le _ x
theorem affineAbsLogHeight_div_le_absLogHeight (x : ι → K) (f : κ → ι) (j : ι) :
    affineAbsLogHeight (fun k ↦ x (f k) / x j) ≤ absLogHeight x := by
  obtain hj | hj := eq_or_ne (x j) 0
  ·
    grw [← absLogHeight_nonneg]
    exact (absLogHeight_eq_zero_of_eq_zero_or_one (by simp [Option.forall, hj])).le
  · rw [absLogHeight_eq_affineAbsLogHeight_div hj]
    exact affineAbsLogHeight_comp_le f fun i ↦ x i / x j
theorem absLogHeight₁_div_le_absLogHeight (x : ι → K) (i j : ι) :
    absLogHeight₁ (x i / x j) ≤ absLogHeight x :=
  (absLogHeight₁_eq_affineAbsLogHeight _).trans_le
    (affineAbsLogHeight_div_le_absLogHeight x (fun _ ↦ i) j)
theorem absLogHeight_mul_le (x y : ι → K) :
    absLogHeight (fun i ↦ x i * y i) ≤ absLogHeight x + absLogHeight y := by
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  simp only [← IntermediateField.coe_mul, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank,
    ← add_div]
  gcongr
  exact logHeight_mul_le x y
theorem absLogHeight₁_mul_le (x y : K) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simp only [absLogHeight₁_eq_absLogHeight]
  convert absLogHeight_mul_le ![x, 1] ![y, 1] with i
  fin_cases i <;> simp
theorem absLogHeight₁_div_le (x y : K) :
    absLogHeight₁ (x / y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simpa [div_eq_mul_inv] using absLogHeight₁_mul_le x y⁻¹
theorem absLogHeight₁_prod_le (s : Finset α) (x : α → K) :
    absLogHeight₁ (∏ a ∈ s, x a) ≤ ∑ a ∈ s, absLogHeight₁ (x a) :=
  s.apply_prod_le_sum_apply _ absLogHeight₁_one.le absLogHeight₁_mul_le
theorem absLogHeight_prod_le_sum (s : Finset α) (x : α → ι → K) :
    absLogHeight (fun i ↦ ∏ a ∈ s, x a i) ≤ ∑ a ∈ s, absLogHeight (x a) := by
  rw [← Finset.prod_fn]
  exact Finset.apply_prod_le_sum_apply s absLogHeight absLogHeight_one.le absLogHeight_mul_le
theorem absLogHeight_prod_comp_le [Fintype α] (x : ι → K) (f : α → κ → ι) :
    absLogHeight (fun j ↦ ∏ a, x (f a j)) ≤ Fintype.card α * absLogHeight x := by
  grw [absLogHeight_prod_le_sum, absLogHeight_comp_le]
  simp
theorem absLogHeight_powers_le (x : K) {n : ι → ℕ} {D : ℕ} (hn : ∀ i, n i ≤ D) :
    absLogHeight (fun i ↦ x ^ n i) ≤ D * absLogHeight₁ x := by
  simpa [absLogHeight₁_eq_absLogHeight, apply_ite ![x, 1], Finset.prod_ite,
    Fin.card_filter_val_lt, hn] using
    absLogHeight_prod_comp_le ![x, 1] fun (k : Fin D) i ↦ if k < n i then 0 else 1
theorem absLogHeight_prod_pow_le [Fintype α] (x : α → K) {n : ι → α → ℕ} {d : α → ℕ}
    (hn : ∀ i a, n i a ≤ d a) :
    absLogHeight (fun i ↦ ∏ a, x a ^ n i a) ≤ ∑ a, d a * absLogHeight₁ (x a) := by
  grw [absLogHeight_prod_le_sum]
  gcongr with a
  exact absLogHeight_powers_le (x a) (hn · a)
theorem absLogHeight_prod_finset_le [Fintype α] (x : α → K) (t : ι → Finset α) :
    absLogHeight (fun i ↦ ∏ a ∈ t i, x a) ≤ ∑ a, absLogHeight₁ (x a) := by
  classical
  simpa using absLogHeight_prod_pow_le x (d := 1) (n := fun i a ↦ if a ∈ t i then 1 else 0)
    fun _ _ ↦ by split_ifs <;> simp
section CharZero
omit [Algebra.IsAlgebraic ℚ K] [Finite ι]
variable [Fintype ι]
theorem affineAbsLogHeight_le_sum (x : ι → K) :
    affineAbsLogHeight x ≤ ∑ i, absLogHeight₁ (x i) := by
  by_cases! hx : ∀ i, IsIntegral ℚ (x i)
  ·
    obtain ⟨F, _, x, rfl⟩ := exists_numberField_map_eq_of_isIntegral hx
    have product (o : Option ι) : o.elim 1 x = ∏ i ∈ o.toFinset, x i := by
      cases o <;> simp
    rw [affineAbsLogHeight_coe]
    simpa [affineAbsLogHeight, product] using absLogHeight_prod_finset_le x Option.toFinset
  ·
    obtain ⟨i, hi⟩ := hx
    exact (absLogHeight_of_not_isIntegral (some i) none (by simpa)).trans_le
      (sum_absLogHeight₁_nonneg x)
theorem affineAbsLogHeight_le_mul {x : ι → K} {n : ℕ} {B : ℝ} (card_le : Fintype.card ι ≤ n)
    (le : ∀ i, absLogHeight₁ (x i) ≤ B) (hB : 0 ≤ B := by positivity) :
    affineAbsLogHeight x ≤ n * B := by
  grw [affineAbsLogHeight_le_sum, le, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_le]
end CharZero
theorem absLogHeight_mulVec_le [Fintype α] (A : Matrix κ α K) (x : α → K) :
    absLogHeight (A.mulVec x) ≤
      log (Fintype.card α) + absLogHeight (fun p : κ × α ↦ A p.1 p.2) + absLogHeight x := by
  obtain ⟨F, _, B, x, eq, rfl⟩ := exists_numberField_map_eq₂ (fun p : κ × α ↦ A p.1 p.2) x
  have image : A *ᵥ (fun a ↦ (x a : K)) = fun j ↦ (↑(∑ a, B (j, a) * x a) : K) := by
    simp [funext_iff, mulVec, dotProduct, ← congrFun eq]
  simp only [image, eq, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
  grw [logHeight_linearMap_apply_le, totalWeight_eq_finrank]
  simp [add_div, finrank_pos.ne']
theorem absLogHeight₁_add_le (x y : K) :
    absLogHeight₁ (x + y) ≤ absLogHeight₁ x + absLogHeight₁ y + log 2 := by
  obtain ⟨F, _, z, eq⟩ := exists_numberField_map_eq_of_isIntegral (x := ![x, y])
    fun _ ↦ Algebra.IsIntegral.isIntegral _
  obtain ⟨rfl, rfl⟩ : x = z 0 ∧ y = z 1 := ⟨congrFun eq 0, congrFun eq 1⟩
  simp only [← IntermediateField.coe_add, absLogHeight₁_coe,
    absLogHeight₁_eq_logHeight₁_div_finrank]
  grw [logHeight₁_add_le, totalWeight_eq_finrank]
  simp [add_div, finrank_pos.ne', add_rotate]
theorem absLogHeight₁_sub_le (x y : K) :
    absLogHeight₁ (x - y) ≤ absLogHeight₁ x + absLogHeight₁ y + log 2 := by
  simpa [sub_eq_add_neg] using absLogHeight₁_add_le x (-y)
end NumberField
end

-- Lib.Height.Linear
section
open Real NumberField
theorem Real.log_factorial_le_sq (n : ℕ) : log n.factorial ≤ n ^ 2 :=
  calc log n.factorial ≤ log ((n : ℝ) ^ n) :=
        log_le_log (by positivity) (mod_cast n.factorial_le_pow)
    _ = n * log n := log_pow n n
    _ ≤ n ^ 2 := by grw [log_le_self n.cast_nonneg, sq]
namespace Matrix
variable {K σ m n : Type*} [Field K] [NumberField K] [Finite σ] {H : ℝ}
theorem absLogHeight_det_le [Fintype m] [DecidableEq m] {M : σ → Matrix m m K}
    (row_le : ∀ i, absLogHeight (fun (s, j) ↦ M s i j) ≤ H) :
    absLogHeight (fun s ↦ (M s).det) ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  let x (i) : σ × m → K := fun (s, j) ↦ M s i j
  let a (w : Place K) (i) := log (⨆ k, w.abs (x i k))
  have det_le (w : Place K) (s) :
      w.abs (M s).det ≤ exp (∑ i, a w i + w.arch * log (Fintype.card m).factorial) := by
    have entry_le (i j) : w.abs (M s i j) ≤ exp (a w i + 0) := by
      simpa using w.abs_le_exp_log_iSup (x i) (s, j)
    simpa using w.abs.det_le_exp entry_le
  calc _ ≤ ∑ i, absLogHeight (x i) + log (Fintype.card m).factorial := by
        obtain zero | ne := eq_or_ne (fun s ↦ (M s).det) 0
        · rw [zero, absLogHeight_zero]
          positivity [Fintype.sum_nonneg fun i ↦ absLogHeight_nonneg (x i)]
        · have ha (i : m) : Function.HasFiniteSupport (fun w ↦ a w i) :=
            Place.hasFiniteSupport_log_iSup_abs (x i)
          have harch := Place.hasFiniteSupport_arch (K := K)
          grw [absLogHeight_le_placeAverage ne det_le, placeAverage_add, placeAverage_sum,
            placeAverage_arch_mul]
          simp only [a, absLogHeight_eq_placeAverage, le_rfl]
    _ ≤ _ := by
        grw [row_le, Nat.factorial_le_pow]
        simp [mul_add]
theorem absLogHeight₁_det_le [Fintype m] [DecidableEq m] {A : Matrix m m K}
    (hA : ∀ i, affineAbsLogHeight (A i) ≤ H) :
    absLogHeight₁ A.det ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  have row_le (i) : absLogHeight (fun (s, j) ↦ ![A, 1] s i j) ≤ H := by
    refine (absLogHeight_le_of_range_subset ?_).trans (hA i)
    simp +contextual [Option.exists, Matrix.one_apply, or_iff_not_imp_left]
  simpa using (absLogHeight₁_div_le_absLogHeight _ 0 1).trans (absLogHeight_det_le row_le)
theorem absLogHeight_adjugate_le [Fintype m] [DecidableEq m] {G : Matrix m m K}
    (hG : ∀ i, absLogHeight (G i) ≤ H) (j : m) :
    absLogHeight (G.adjugate.col j) ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  rw [show G.adjugate.col j = fun l ↦ (G.updateRow j (Pi.single l 1)).det from
    funext (adjugate_apply G · j)]
  refine absLogHeight_det_le fun i ↦ le_trans ?_ (hG i)
  obtain rfl | ne := eq_or_ne i j
  · grw [← absLogHeight_nonneg (G i)]
    exact (absLogHeight_eq_zero_of_eq_zero_or_one (by simp [Pi.single_apply, em'])).le
  · exact absLogHeight_le_of_range_subset (by simp [ne])
theorem exists_ne_zero_mulVec_eq_zero_absLogHeight_le [Fintype n] {A : Matrix m n K}
    (hH : 0 ≤ H) (hA : ∀ i, absLogHeight (A i) ≤ H) {y} (y_ne : y ≠ 0) (hy : A *ᵥ y = 0) :
    ∃ x ≠ 0, A *ᵥ x = 0 ∧ absLogHeight x ≤ Fintype.card n * (H + log (Fintype.card n)) := by
  classical
  have units (i) : absLogHeight (Pi.single i (1 : K) : n → K) ≤ H :=
    (absLogHeight_eq_zero_of_eq_zero_or_one (by grind)).trans_le hH
  have spanned : A.mulVecLin.ker.IsSpannedBy fun v ↦
      ∃ G : Matrix n n K, (∀ i, absLogHeight (G i) ≤ H) ∧ ∃ j, v = G.adjugate.col j :=
    A.isSpannedBy_adjugate_col (T := {x | absLogHeight x ≤ H}) hA units
  obtain ⟨_, ⟨solves, G, row_le, j, rfl⟩, ne⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span (spanned hy) .id y_ne
  exact ⟨_, ne, solves, absLogHeight_adjugate_le row_le j⟩
end Matrix
end

-- Lib.NumberField.Place.LogBound
section
open Real
theorem Real.exp_abs_log {x : ℝ} (hx : 0 < x) : exp |log x| = max x x⁻¹ := by
  rw [abs_eq_max_neg, exp_monotone.map_max, exp_neg, exp_log hx]
theorem AbsoluteValue.exists_apply_eq_exp_abs_log {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    (a : K) : ∃ s, w s = exp |log (w a)| := by
  obtain rfl | ne := eq_or_ne a 0
  · exact ⟨1, by simp⟩
  rw [exp_abs_log (w.pos ne), ← map_inv₀ w]
  exact max_rec' (· ∈ Set.range w) ⟨a, rfl⟩ ⟨a⁻¹, rfl⟩
namespace NumberField.Place
variable {F : Type*} [Field F] [NumberField F] (w : Place F) {m n N N' : ℕ}
theorem abs_log_abs_natCast (N : ℕ) : |log (w.abs N)| = w.arch * (2 * log N) - log (w.abs N) := by
  cases w with
  | infinite v => simp [two_mul, log_natCast_nonneg]
  | finite v =>
    have le_one : (finite v).abs N ≤ 1 := by simpa using (finite v).abs.natCast_le_pow_arch N
    simp [log_nonpos (apply_nonneg _ _) le_one]
theorem abs_log_abs_mul (hN : N ≠ 0) (hN' : N' ≠ 0) :
    |log (w.abs (N * N' : ℕ))| = |log (w.abs N)| + |log (w.abs N')| := by
  simp only [abs_log_abs_natCast]
  simp [log_mul, hN, hN']
  ring
theorem abs_log_abs_le_of_dvd (hN' : N' ≠ 0) (dvd : N ∣ N') :
    |log (w.abs N)| ≤ |log (w.abs N')| := by
  obtain ⟨m, rfl⟩ := dvd
  rw [w.abs_log_abs_mul (left_ne_zero_of_mul hN') (right_ne_zero_of_mul hN')]
  exact le_add_of_nonneg_right (abs_nonneg _)
theorem pow_arch_le_exp_abs_log_abs (N : ℕ) : (N : ℝ) ^ w.arch ≤ exp |log (w.abs N)| := by
  cases w <;> simp [abs_of_nonneg (log_natCast_nonneg N), le_exp_log]
theorem pow_arch_div_le_exp_abs_log_abs (hN : N ≠ 0) (dvd : m * n ∣ N) :
    (m : ℝ) ^ w.arch / w.abs n ≤ exp |log (w.abs N)| := by
  obtain ⟨hm, hn⟩ := mul_ne_zero_iff.1 (ne_zero_of_dvd_ne_zero hN dvd)
  have inv_le : (w.abs n)⁻¹ ≤ exp |log (w.abs n)| := by simp [exp_abs_log, hn]
  grw [← w.abs_log_abs_le_of_dvd hN dvd, w.abs_log_abs_mul hm hn, exp_add, div_eq_mul_inv, inv_le,
    w.pow_arch_le_exp_abs_log_abs m]
theorem placeAverage_abs_log_abs_natCast (N : ℕ) :
    placeAverage (fun w : Place F ↦ |log (w.abs N)|) = 2 * log N := by
  rw [placeAverage_abs_log_abs, absLogHeight₁_natCast]
end NumberField.Place
end

-- Lib.Complex.Holomorphic.ZeroSet
section
open Filter MeasureTheory Metric Set Topology
theorem AnalyticAt.eventuallyEq_of_frequently_eventuallyEq {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] {f g : E → F} {c : E} (hf : AnalyticAt 𝕜 f c)
    (hg : AnalyticAt 𝕜 g c) (eq : ∃ᶠ x in 𝓝 c, f =ᶠ[𝓝 x] g) : f =ᶠ[𝓝 c] g := by
  obtain ⟨r, pos, analytic⟩ := (hf.sub hg).exists_ball_analyticOnNhd
  obtain ⟨x, eq, mem⟩ := (eq.and_eventually (ball_mem_nhds c pos)).exists
  exact eventuallyEq_iff_sub.2 <| (analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_ball mem eq.sub_eq).eventuallyEq_of_mem (ball_mem_nhds c pos)
namespace SeveralVariables
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {U : Set E}
theorem eventuallyEq_zero_of_stable_fderiv {α ι : Type*} (b : Module.Basis ι 𝕜 E) {g : α → E → ℂ}
    {c : E} (analytic : ∀ a, AnalyticAt 𝕜 (g a) c) (zero : ∀ a, g a c = 0)
    (stable : ∀ a i, ∃ a', (fderiv 𝕜 (g a) · (b i)) =ᶠ[𝓝 c] g a') (a : α) : g a =ᶠ[𝓝 c] 0 := by
  have terms (n) : iteratedFDeriv 𝕜 n (g a) c = 0 := by
    induction n generalizing a with
    | zero => ext; simp [zero]
    | succ n ih =>
      have partials (v i) : iteratedFDeriv 𝕜 n (fderiv 𝕜 (g a)) c v (b i) = 0 := by
        obtain ⟨a', eq⟩ := stable a i
        calc _ = iteratedFDeriv 𝕜 n (fderiv 𝕜 (g a) · (b i)) c v :=
              (have eqStep1 := (ContinuousLinearMap.apply 𝕜 ℂ (b i)).iteratedFDeriv_comp_left
                (analytic a).fderiv.contDiffAt le_top; congr(($eqStep1) v)).symm
          _ = 0 := by simp [(eq.iteratedFDeriv 𝕜 n).eq_of_nhds, ih a']
      ext v
      rw [iteratedFDeriv_succ_apply_right]
      exact (have eqStep1 := b.ext (f₂ := 0) (partials (Fin.init v)); congr(($eqStep1) _))
  obtain ⟨_, r, series⟩ := analytic a
  filter_upwards [eball_mem_nhds c series.r_pos] with z hz
  have taylor := series.hasSum_iteratedFDeriv (y := z - c) (by simpa [eDist_eq_eNorm_sub] using hz)
  simpa [terms] using taylor.tsum_eq.symm
theorem eventually_eventuallyEq_zero [FiniteDimensional 𝕜 E] {l : Filter E} [CountableInterFilter l]
    (flat : ∀ g : E → ℂ, ∀ᶠ z in l, AnalyticAt 𝕜 g z → g z = 0 → fderiv 𝕜 g z = 0) (g : E → ℂ) :
    ∀ᶠ z in l, AnalyticAt 𝕜 g z → g z = 0 → g =ᶠ[𝓝 z] 0 := by
  let b := Module.finBasis 𝕜 E
  let D (w : List _) := w.foldr (fun i f ↦ (fderiv 𝕜 f · (b i))) g
  filter_upwards [eventually_countable_forall.2 fun w ↦ flat (D w)] with z flat hg zero
  have all (w) : AnalyticAt 𝕜 (D w) z ∧ D w z = 0 := by
    induction w with
    | nil => exact ⟨hg, zero⟩
    | cons i w ih => exact ⟨ih.1.fderiv_apply (b i), (have eqStep1 := flat w ih.1 ih.2; congr(($eqStep1) (b i)))⟩
  choose analytic zeros using all
  exact eventuallyEq_zero_of_stable_fderiv b analytic zeros (fun w i ↦ ⟨i :: w, .rfl⟩) []
theorem eqOn_zero_or_eqOn_zero_of_mul_eqOn_zero {f g : E → ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U)
    (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U) (zero : EqOn (f * g) 0 U) :
    EqOn f 0 U ∨ EqOn g 0 U := by
  refine or_iff_not_imp_left.2 fun nonzero ↦ ?_
  obtain ⟨c, hc, ne⟩ : ∃ c ∈ U, f c ≠ 0 := by simpa [EqOn] using nonzero
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU' hc ?_
  filter_upwards [hU.mem_nhds hc, (hf c hc).continuousAt.eventually_ne ne] with z hz hfz
  exact (mul_eq_zero.1 (zero hz)).resolve_left hfz
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]
theorem ae_fderiv_eq_zero_of_eq_zero (g : E → ℂ) :
    ∀ᵐ z, AnalyticAt ℝ g z → g z = 0 → fderiv ℝ g z = 0 := by
  let Z := {z | AnalyticAt ℝ g z ∧ g z = 0 ∧ fderiv ℝ g z ≠ 0}
  have critical : ∀ z ∈ Z, ∃ A : E →L[ℝ] E, HasFDerivWithinAt id A Z z ∧ A.det = 0 := by
    intro z hz
    obtain ⟨w, ℓ, hw⟩ : ∃ w, ∃ ℓ : StrongDual ℝ ℂ, ℓ (fderiv ℝ g z w) = 1 :=
      (DFunLike.ne_iff.1 hz.2.2).imp fun _ ↦ SeparatingDual.exists_eq_one
    let A := 1 - (ℓ ∘L fderiv ℝ g z).smulRight w
    have moved : HasFDerivAt (fun y ↦ y - ℓ (g y) • w) A z := (hasFDerivAt_id z).sub
      ((ℓ.hasFDerivAt.comp z hz.1.differentiableAt.hasFDerivAt).smul_const _)
    have singular : A.det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 <|
      (Submodule.ne_bot_iff _).2 ⟨w, by simp [A, hw], fun zero ↦ by simp [zero] at hw⟩
    exact ⟨A, moved.hasFDerivWithinAt.congr' (fun y ⟨_, zero, _⟩ ↦ by simp [zero]) hz, singular⟩
  choose! A derivative singular using critical
  have null : volume (id '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume derivative singular
  simpa [ae_iff, Z] using null
theorem ae_eq_zero_of_apply_eq_zero {g : E → ℂ} (analytic : ∀ z, AnalyticAt ℝ g z) :
    ∀ᵐ z, g z = 0 → g = 0 := by
  have germ : ∀ᵐ z, AnalyticAt ℝ g z → g z = 0 → g =ᶠ[𝓝 z] 0 :=
    eventually_eventuallyEq_zero ae_fderiv_eq_zero_of_eq_zero g
  filter_upwards [germ] with z near zero
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ analytic z) analyticOnNhd_const
    (near (analytic z) zero)
end SeveralVariables
namespace MvPolynomial
variable {σ : Type*}
theorem dense_eval_ne_zero [Fintype σ] {𝕜 : Type*} [RCLike 𝕜] {P : MvPolynomial σ 𝕜}
    (hP : P ≠ 0) : Dense {z | eval z P ≠ 0} := by
  refine fun c ↦ mem_closure_iff_frequently.2 (not_eventually.1 fun near ↦ hP ?_)
  exact MvPolynomial.funext <| congrFun <|
    (AnalyticOnNhd.eval_mvPolynomial P).eq_of_eventuallyEq analyticOnNhd_const near
theorem isPreconnected_eval_ne_zero (Δ : MvPolynomial σ ℂ) :
    IsPreconnected {ξ | eval ξ Δ ≠ 0} := by
  refine isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
  let line (t : ℂ) := a + t • (b - a)
  let Z := {t | eval (line t) Δ = 0}
  have ne : onLine a (b - a) Δ ≠ 0 := fun zero ↦
    ha (by simpa [zero] using (eval_onLine a (b - a) Δ 0).symm)
  have finite : Z.Finite := by
    simpa [Z, line, eval_onLine] using Polynomial.finite_setOfPred_isRoot ne
  have connected : IsConnected Zᶜ := finite.countable.isConnected_compl_of_one_lt_rank (by simp)
  exact ⟨line '' Zᶜ, image_subset_iff.2 subset_rfl, ⟨0, by simpa [Z, line], by simp [line]⟩,
    ⟨1, by simpa [Z, line], by simp [line]⟩, connected.isPreconnected.image _ (by fun_prop)⟩
end MvPolynomial
end

-- Lib.Complex.Holomorphic.Extension
section
open Complex Filter Metric Set Topology
namespace SeveralVariables
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {g : E → ℂ} {c : E}
theorem circleAverage_eq_of_norm_le {f : ℂ → F} {ρ M : ℝ} (centre : ContinuousAt f 0) (hρ : 0 < ρ)
    (hf : ∀ t ∈ closedBall (0 : ℂ) ρ, ∀ᶠ s in 𝓝[≠] t, AnalyticAt ℂ f s ∧ ‖f s‖ ≤ M) :
    Real.circleAverage f 0 ρ = f 0 := by
  rw [← abs_of_pos hρ] at hf
  let φ (t : ℂ) := limUnder (𝓝[≠] t) f
  have eq {t} (hf : ContinuousAt f t) : φ t = f t := hf.continuousWithinAt.limUnder_eq
  have near {t} (ht : t ∈ closedBall 0 |ρ|) : f =ᶠ[𝓝[≠] t] φ :=
    (hf t ht).mono fun s hs ↦ (eq hs.1.continuousAt).symm
  have on_circle : f =ᶠ[codiscreteWithin (sphere 0 |ρ|)] φ :=
    mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun t ht ↦ (near ht.le).mono fun _ ↦ .inl
  have hφ : AnalyticOnNhd ℂ φ (closedBall 0 |ρ|) := fun t ht ↦ by
    have limit : Tendsto f (𝓝[≠] t) (𝓝 (φ t)) :=
      tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
        ((hf t ht).mono fun s hs ↦ hs.1.differentiableAt)
        ⟨_, (hf t ht).mono fun s hs ↦ norm_sub_le_of_le hs.2 le_rfl⟩
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_iff_punctured_nhds.2 (limit.congr' (near ht)))
    filter_upwards [hf t ht, eventually_nhdsNE_eventually_nhds_iff.2 (near ht)] with s hs same
    exact (hs.1.congr same).differentiableAt
  calc Real.circleAverage f 0 ρ
      = Real.circleAverage φ 0 ρ := Real.circleAverage_congr_codiscreteWithin on_circle hρ.ne'
    _ = φ 0 := (hφ.differentiableOn.diffContOnCl_ball subset_rfl).circleAverage
    _ = f 0 := eq centre
theorem exists_analyticAt_extension_of_norm_le [FiniteDimensional ℂ E] (hg : AnalyticAt ℂ g c)
    (often : ∃ᶠ z in 𝓝 c, g z ≠ 0) {M : ℝ}
    (hf : ∀ᶠ z in 𝓝 c, g z ≠ 0 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ M) :
    ∃ h, AnalyticAt ℂ h c ∧ ∀ᶠ z in 𝓝 c, g z ≠ 0 → h z = f z := by
  obtain ⟨r, pos, on_ball⟩ := eventually_nhds_iff_ball.1 (hg.eventually_analyticAt.and hf)
  choose g_analytic f_bounded using on_ball
  have near : ball c (r / 3) ∈ 𝓝 c := ball_mem_nhds c (by positivity)
  obtain ⟨y, y_ne, hy⟩ := (often.and_eventually near).exists
  let v := y - c
  let γ (z) (t : ℂ) := z + t • v
  have disc {z} (hz : z ∈ ball c (r / 3)) : MapsTo (γ z) (ball 0 2) (ball c r) := fun t ht ↦ by
    grw [mem_ball, dist_triangle _ z, dist_self_add_left, norm_smul, (mem_ball_zero_iff.1 ht).le]
    linarith [mem_ball.1 hz, dist_eq_norm y c]
  have line (z t) : AnalyticAt ℂ (γ z) t := by fun_prop
  have isolated {z s t} (hz : z ∈ ball c (r / 3)) (hs : s ∈ ball 0 2) (ne : g (γ z s) ≠ 0)
      (ht : t ∈ ball 0 2) : ∀ᶠ u in 𝓝[≠] t, AnalyticAt ℂ f (γ z u) ∧ ‖f (γ z u)‖ ≤ M := by
    have on_disc : AnalyticOnNhd ℂ (g ∘ γ z) (ball 0 2) :=
      .comp g_analytic (fun t _ ↦ line z t) (disc hz)
    have zeros : ∀ᶠ u in 𝓝[≠] t, g (γ z u) ≠ 0 := not_frequently.1 fun often ↦
      ne (on_disc.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_ball ht often hs)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht), zeros] with u hu
      using f_bounded _ (disc hz hu)
  have centre : (0 : ℂ) ∈ ball 0 2 := mem_ball_self two_pos
  have about_c := isolated (s := 1) (mem_of_mem_nhds near) (by simp) (by simpa [γ, v]) centre
  obtain ⟨ρ, hρ, small⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 about_c).and (isOpen_ball.mem_nhds centre))
  choose punctured subset using small
  have on_circle (θ) : AnalyticAt ℂ (f ∘ γ.uncurry) (c, circleMap 0 ρ θ) :=
    (punctured (circleMap_mem_closedBall 0 hρ.le θ) (circleMap_ne_center hρ.ne')).1.comp_of_eq
      (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) rfl
  refine ⟨fun z ↦ Real.circleAverage (f ∘ γ z) 0 ρ, ?_, ?_⟩
  · exact (analyticAt_intervalIntegral (continuous_circleMap 0 ρ) fun θ _ ↦ on_circle θ).const_smul
  · filter_upwards [near] with z hz ne
    replace ne : g (γ z 0) ≠ 0 := by simpa [γ]
    have regular : AnalyticAt ℂ (f ∘ γ z) 0 := (f_bounded _ (disc hz centre) ne).1.comp (line z 0)
    simpa [γ] using! circleAverage_eq_of_norm_le regular.continuousAt hρ fun t ht ↦
      (isolated hz centre ne (subset ht)).mono fun u ↦ .imp_left (·.comp (line z u))
end SeveralVariables
end

-- New.Model.Gaussian.Profile.Frame
section
open Discrete Discrete.PartitionProfile
open scoped NNReal
noncomputable section
namespace Gaussian
abbrev Label : Type := PartitionProfile × ℝ
instance : MulAction Symmetry Label where
  smul φ p := (φ • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul φ φ' p := Prod.ext (mul_smul φ φ' p.1) rfl
@[simp] theorem Label.smul_mk (φ : Symmetry) (x : PartitionProfile) (β : ℝ) :
    φ • (x, β) = (φ • x, β) := rfl
instance : SMulCommClass Symmetry ℝ≥0 Label where
  smul_comm φ t p := Prod.ext (smul_comm φ t p.1) rfl
instance : AddAction ℝ Label where
  vadd c p := (p.1, p.2 + c)
  zero_vadd p := Prod.ext rfl (add_zero _); add_vadd c c' p := Prod.ext rfl (show p.2 + (c + c') = p.2 + c' + c by ring)
theorem Label.vadd_def (c : ℝ) (p : Label) : c +ᵥ p = (p.1, p.2 + c) := rfl
def frame (g : LocalPerm) (a : (Site →₀ ℝ) × ℝ) : Label := (g • ofCoeffs a.1, a.2)
theorem exists_frame (p : Label) : ∃ g a, frame g a = p :=
  p.1.exists_eq.imp fun _ ⟨ξ, eq⟩ => ⟨(ξ, p.2), Prod.ext eq rfl⟩
@[simp] def frames {ι : Type} (g : ι → LocalPerm) (a : ι → (Site →₀ ℝ) × ℝ) (i : ι) : Label :=
  frame (g i) (a i)
theorem exists_frames {ι : Type} (p : ι → Label) : ∃ g a, frames g a = p := by
  simpa only [funext_iff, Classical.skolem] using! (exists_frame <| p ·)
theorem frame_smul (g) (c : ℝ≥0) (a) : frame g (c • a) = c • frame g a := by
  simp [frame, nnreal_smul_smul_ofCoeffs]
theorem frames_smul {ι : Type} (g) (c : ℝ≥0) (a : ι → _) : frames g (c • a) = c • frames g a :=
  funext fun _ => frame_smul ..
@[simp] theorem frame_zero (g) (β : ℝ) : frame g (0, β) = (0, β) := by
  simp [frame, ofCoeffs_zero, PartitionProfile.smul_zero]
@[simp] theorem frame_origin (g) : frame g 0 = 0 := frame_zero g 0
@[simp] theorem frames_zero {ι : Type} (g : ι → _) : frames g 0 = 0 :=
  funext fun _ => frame_origin _
theorem exists_map_rotate_frame (g) : ∃ k, ∀ c a,
    Symmetry.rotation c • frame g a = frame k ((rotateCoeffs c).prodMap .id a) :=
  (exists_smul_rotate g).imp fun _ hk _ _ =>
    Prod.ext ((hk ..).symm.trans (congrArg _ (rotate_ofCoeffs ..))) rfl
def laplace (a : (Site →₀ ℝ) × ℝ) : ℝ := Real.exp (a.2 + siteVariance a.1 / 2)
@[simp] theorem laplace_zero (β : ℝ) : laplace (0, β) = Real.exp β := by
    simp [laplace, siteVariance]
open Filter Topology in
theorem tendsto_slope_sum_laplace {ι : Type} [Fintype ι] (a : ι → (Site →₀ ℝ) × ℝ) :
    Tendsto (fun t : ℝ => (∑ j, laplace (t • a j) - Fintype.card ι) / t) (𝓝[>] 0)
      (𝓝 (∑ j, (a j).2)) := by
  have deriv (j) : HasDerivAt (fun t : ℝ => laplace (t • a j)) (a j).2 0 := by
    simpa [laplace, mul_div_assoc] using ((hasDerivAt_mul_const (a j).2).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (siteVariance (a j).1 / 2))).exp
  simpa [inv_mul_eq_div, Prod.zero_eq_mk] using
    (HasDerivAt.fun_sum (u := .univ) fun j _ => deriv j).tendsto_slope_zero_right
end Gaussian
end
end

-- Lib.Valuation.AbsoluteValue.NormedAlgClosed
section
open Polynomial Real
theorem IsAlgClosed.transcendental_iff_notMem_range {K L : Type*} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] {x : L} : Transcendental K x ↔ x ∉ Set.range (algebraMap K L) :=
  not_congr ⟨fun algebraic ↦ algebraic.isIntegral.mem_range_algebraMap_of_minpoly_splits (splits _),
    fun ⟨a, eq⟩ ↦ eq ▸ isAlgebraic_algebraMap a⟩
namespace AbsoluteValue.IsNontrivial
variable {K : Type*} [Field K] [IsAlgClosed K] {v : AbsoluteValue K ℝ} (nontrivial : v.IsNontrivial)
include nontrivial
theorem exists_mem_Ioo {x y : ℝ} (pos : 0 < y) (lt : x < y) : ∃ c, v c ∈ Set.Ioo x y := by
  obtain ⟨b, large⟩ := nontrivial.exists_abv_gt_one
  obtain ⟨z, ⟨above, z_pos⟩, below⟩ : ∃ z, (x < z ∧ 0 < z) ∧ z < y := by
    simpa using exists_between (max_lt lt pos)
  obtain ⟨r, lower, upper⟩ := exists_rat_btwn (logb_lt_logb large z_pos below)
  rw [logb_lt_iff_lt_rpow large z_pos] at lower
  rw [lt_logb_iff_rpow_lt large pos] at upper
  obtain ⟨c, eq⟩ := IsAlgClosed.exists_apply_eq_rpow b r
  exact ⟨c, by simp [eq, above.trans lower, upper]⟩
end AbsoluteValue.IsNontrivial
end
