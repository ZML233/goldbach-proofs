import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M009
import Conjectures.Erdos.MerelAllDimensions.M014

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Combinatorics.MonomialsOfDegree
section
open Finset
theorem Finsupp.exists_finset_degree_le_card_le_pow (σ : Type*) [Fintype σ] (D : ℕ) :
    ∃ M : Finset (σ →₀ ℕ), M.card ≤ (D + 1) ^ Fintype.card σ ∧
      ∀ a, a ∈ M ↔ a ≠ 0 ∧ a.degree ≤ D := by
  classical
  refine ⟨{a ∈ univ.finsupp fun _ : σ ↦ Iic D | a ≠ 0 ∧ a.degree ≤ D},
    (card_filter_le ..).trans (by simp), fun a ↦ ?_⟩
  simpa [mem_finsupp_iff] using fun _ le i ↦ (le_degree i a).trans le
theorem Nat.succ_pow_le_factorial_mul_choose (k n : ℕ) :
    (k + 1) ^ n ≤ n.factorial * (k + n).choose n :=
  (Nat.pow_succ_le_ascFactorial _ _).trans_eq (Nat.ascFactorial_eq_factorial_mul_choose _ _)
theorem Nat.mul_add_one_pow_le (w k d : ℕ) : (w * k + 1) ^ d ≤ (w + 1) ^ d * (k + 1) ^ d := by
  rw [← mul_pow]
  gcongr
  linarith [w.zero_le, k.zero_le]
namespace MvPolynomial
variable {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M] {k d δ : ℕ}
theorem exists_isHomogeneous_map_eq_zero_of_rank_le [Fintype ι] (L : MvPolynomial ι K →ₗ[K] M)
    (W : Submodule K M) (many : d + 1 < Fintype.card ι) (large : (d + 1).factorial * δ ≤ k)
    (rank_le : Module.rank K W ≤ (δ * (k + 1) ^ d : ℕ))
    (mem : ∀ Q, Q.IsHomogeneous k → L Q ∈ W) : ∃ Q, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ L Q = 0 := by
  obtain ⟨n, card⟩ := Nat.exists_eq_add_one_of_ne_zero many.ne_bot
  let H := homogeneousSubmodule ι K k
  have : Module.Finite K H := .of_fg (homogeneousSubmodule_fg _ _ _)
  have := Module.rank_lt_aleph0_iff.1 (rank_le.trans_lt Cardinal.natCast_lt_aleph0)
  have finrank_lt : Module.finrank K W < Module.finrank K H := by
    refine Nat.lt_of_mul_lt_mul_left (a := (d + 1).factorial) ?_
    calc _ ≤ k * (k + 1) ^ d := by grw [Module.finrank_le_of_rank_le rank_le, ← mul_assoc, large]
      _ < (k + 1) ^ (d + 1) := by simp [pow_succ']
      _ ≤ (d + 1).factorial * (k + (d + 1)).choose k := by
          grw [Nat.succ_pow_le_factorial_mul_choose, Nat.choose_symm_add]
      _ ≤ (d + 1).factorial * (k + n).choose k := by
          gcongr
          omega
      _ = _ := by rw [finrank_homogeneousSubmodule card, Nat.choose_symm_add]
  obtain ⟨Q, zero, ne⟩ :=
    (Submodule.ne_bot_iff _).1 ((L.restrict mem).ker_ne_bot_of_finrank_lt finrank_lt)
  exact ⟨Q, by simpa using ne, Q.2, congrArg Subtype.val zero⟩
theorem exists_isHomogeneous_map_eq_zero_of_forall_rank_le [Fintype ι]
    (L : MvPolynomial ι K →ₗ[K] M) {V : ℕ → Submodule K M} {a n g : ℕ}
    (rank_le : ∀ D, Module.rank K (V D) ≤ (a * (g * D + 1) ^ n : ℕ)) (many : n + 1 < Fintype.card ι)
    (maps : ∀ D Q, Q.IsHomogeneous D → L Q ∈ V D) :
    ∃ Q ≠ 0, Q.IsHomogeneous ((n + 1).factorial * (a * (g + 1) ^ n)) ∧ L Q = 0 :=
  exists_isHomogeneous_map_eq_zero_of_rank_le L _ many le_rfl
    (by grw [rank_le, Nat.mul_add_one_pow_le, mul_assoc]) (maps _)
theorem finrank_restrictTotalDegree (K τ : Type*) [CommRing K] [Nontrivial K] [Fintype τ] (d : ℕ) :
    Module.finrank K (restrictTotalDegree τ K d) =
      (d + Fintype.card τ).choose (Fintype.card τ) := by
  let f := dehomogenize.toLinearMap.domRestrict (homogeneousSubmodule (Option τ) K d)
  have injective : Function.Injective f := (injective_iff_map_eq_zero f).2 fun Q zero ↦
    Subtype.ext (Q.2.dehomogenize_eq_zero_iff.1 zero)
  rw [← map_dehomogenize_homogeneousSubmodule, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj injective, finrank_homogeneousSubmodule Fintype.card_option]
theorem finrank_restrictTotalDegree_le (K τ : Type*) [CommRing K] [Nontrivial K] [Fintype τ]
    (d : ℕ) :
    Module.finrank K (restrictTotalDegree τ K d) ≤ (d + 1) ^ Fintype.card τ := by
  grw [finrank_restrictTotalDegree, Nat.choose_add_le_add_one_pow]
theorem exists_totalDegree_le_map_eq_zero_of_rank_le [Fintype ι]
    (L : MvPolynomial ι K →ₗ[K] M) {V : ℕ → Submodule K M} {a n g : ℕ}
    (rank_le : ∀ D, Module.rank K (V D) ≤ (a * (D + 1) ^ n : ℕ)) (many : n < Fintype.card ι)
    (maps : ∀ D W, W.totalDegree ≤ D → L W ∈ V (D * g)) :
    ∃ W ≠ 0, W.totalDegree ≤ (n + 1).factorial * (a * (g + 1) ^ n) ∧ L W = 0 := by
  obtain ⟨Q, ne, form, root⟩ := exists_isHomogeneous_map_eq_zero_of_forall_rank_le
    (L ∘ₗ dehomogenize.toLinearMap) (fun D ↦ rank_le (g * D)) (by simpa)
    fun D _ form ↦ mul_comm D g ▸ maps D _ form.totalDegree_dehomogenize_le
  exact ⟨_, form.dehomogenize_eq_zero_iff.ne.2 ne, form.totalDegree_dehomogenize_le, root⟩
theorem perron_exists_relation_totalDegree_le {τ : Type*} [Fintype ι] [Fintype τ] {g : ℕ}
    {f : ι → MvPolynomial τ K} (deg : ∀ i, (f i).totalDegree ≤ g)
    (card : Fintype.card τ < Fintype.card ι) : ∃ W : MvPolynomial ι K, W ≠ 0 ∧
      W.totalDegree ≤ ((Fintype.card τ + 1) * (g + 1)) ^ Fintype.card τ ∧ aeval f W = 0 := by
  set n := Fintype.card τ
  have growth (D) : Module.rank K (restrictTotalDegree τ K D) ≤ (1 * (D + 1) ^ n : ℕ) := by
    grw [← Module.finrank_eq_rank, finrank_restrictTotalDegree_le, one_mul]
  obtain ⟨W, ne, degree, root⟩ := exists_totalDegree_le_map_eq_zero_of_rank_le (g := g)
    (aeval f).toLinearMap growth card fun D W hW ↦
      (mem_restrictTotalDegree ..).2 ((totalDegree_aeval_le_mul deg W).trans (by grw [hW]))
  have factorial : (n + 1).factorial ≤ (n + 1) ^ n := by
    simpa [← Nat.factorial_mul_descFactorial n.le_succ] using (n + 1).descFactorial_le_pow n
  exact ⟨W, ne, by grw [degree, factorial, one_mul, mul_pow], root⟩
end MvPolynomial
end

-- Lib.Polynomial.Homogeneous.Direction
section
open Set
namespace MvPolynomial
variable {R K A ι : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]
theorem exists_totalDegree_le_and_eq_mul_of_dvd [IsDomain R] {G H : MvPolynomial ι R} {j : ℕ}
    (dvd : G ∣ H) (degree_le : H.totalDegree ≤ j + G.totalDegree) :
    ∃ Q : MvPolynomial ι R, Q.totalDegree ≤ j ∧ H = G * Q := by
  obtain rfl | ne := eq_or_ne H 0
  · exact ⟨0, by simp⟩
  obtain ⟨Q, rfl⟩ := dvd
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)] at degree_le
  exact ⟨Q, by omega, rfl⟩
theorem homogeneousComponent_totalDegree_ne_zero {P : MvPolynomial ι R} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨m, hm, top⟩ : ∃ m ∈ P.support, P.totalDegree = m.degree :=
    Finset.exists_mem_eq_sup _ (support_nonempty.mpr hP) _
  exact ne_zero_iff.mpr ⟨m, by simpa [coeff_homogeneousComponent, top] using hm⟩
omit [Algebra R A] in
theorem map_homogeneousComponent (φ : R →+* A) (d : ℕ) (P : MvPolynomial ι R) :
    (homogeneousComponent d P).map φ = homogeneousComponent d (P.map φ) := by
  simp [MvPolynomial.ext_iff, coeff_map, coeff_homogeneousComponent, apply_ite φ]
noncomputable def onLine (y : ι → A) (v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial A :=
  aeval fun i ↦ .C (y i) + v i • .X
@[simp]
theorem onLine_X (y : ι → A) (v : ι → R) (i : ι) :
    onLine y v (X i) = .C (y i) + v i • .X :=
  aeval_X _ _
theorem eval_onLine (y v : ι → R) (P : MvPolynomial ι R) (t : R) :
    (onLine y v P).eval t = eval (y + t • v) P := by
  rw [onLine, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
  simp [Pi.add_def, mul_comm t]
theorem coeff_zero_onLine (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff 0 = aeval y P := by
  induction P using induction_on <;> simp [*]
theorem natDegree_onLine_le (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).natDegree ≤ P.totalDegree := by
  have linear (i) : (.C (y i) + v i • .X : Polynomial A).natDegree ≤ 1 := by compute_degree
  rw [onLine, ← aeval_map_algebraMap A, ← mul_one P.totalDegree]
  exact aeval_natDegree_le _ (totalDegree_map_le _ P) _ linear
theorem IsHomogeneous.coeff_onLine (y : ι → A) (v : ι → R) {H : MvPolynomial ι R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H) := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at hH
  induction hH using Submodule.span_induction with
  | mem H product =>
    obtain ⟨f, isVariable, rfl⟩ := mem_pow_iff_prod.1 product
    choose i hi using isVariable
    simpa [← hi, Algebra.algebraMap_eq_smul_one] using Polynomial.coeff_prod_of_natDegree_le .univ
      (fun k ↦ .C (y (i k)) + v (i k) • .X) 1 fun k _ ↦ by compute_degree
  | _ => simp [*, Algebra.smul_def]
theorem coeff_onLine_totalDegree (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff P.totalDegree =
      algebraMap R A (eval v (homogeneousComponent P.totalDegree P)) := by
  nth_rw 1 [← P.sum_homogeneousComponent]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_range_succ,
    (homogeneousComponent_isHomogeneous _ P).coeff_onLine, add_eq_right]
  refine Finset.sum_eq_zero fun d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  grw [natDegree_onLine_le, (homogeneousComponent_isHomogeneous d P).totalDegree_le]
  exact Finset.mem_range.1 hd
theorem encard_le_totalDegree_of_eval_eq_zero [IsDomain R] [Finite ι] {P : MvPolynomial ι R}
    (hP : P ≠ 0) {T : Set R} (vanish : ∀ x : ι → R, (∀ i, x i ∈ T) → eval x P = 0) :
    T.encard ≤ P.totalDegree := by
  rw [← toENat_cardinalMk, Cardinal.toENat_le_natCast,
    Cardinal.mk_le_iff_forall_finset_subset_card_le]
  intro S subset
  by_contra! large
  have degree_lt (i) : P.degreeOf i < S.card := (degreeOf_le_totalDegree P i).trans_lt large
  exact hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S) degree_lt fun x mem ↦
    vanish x (subset <| mem ·))
theorem exists_apply_ne_zero_and_eval_ne_zero [IsDomain R] [Infinite R] {H : MvPolynomial ι R}
    (ne : H ≠ 0) (i : ι) : ∃ v : ι → R, v i ≠ 0 ∧ eval v H ≠ 0 := by
  simpa [not_or] using mt MvPolynomial.funext (mul_ne_zero (X_ne_zero i) ne)
theorem isIntegral_of_sub_smul_mem {P : MvPolynomial ι R} {v : ι → R}
    (unit : IsUnit (eval v (homogeneousComponent P.totalDegree P))) {x : ι → A} {t : A}
    (root : aeval x P = 0) {B : Subalgebra R A} (sheared : ∀ i, x i - v i • t ∈ B) (j : ι) :
    IsIntegral B (x j) := by
  let y (i : ι) : B := ⟨_, sheared i⟩
  have value : Polynomial.aeval t (onLine y v P) = 0 := by
    refine (comp_aeval_apply _ ((Polynomial.aeval (R := B) t).restrictScalars R) P).trans ?_
    simpa [y, AlgHom.map_smul_of_tower] using root
  obtain ⟨u, inverse⟩ := unit.exists_left_inv
  have monic : (u • onLine y v P).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
    (by grw [Polynomial.natDegree_smul_le, natDegree_onLine_le])
    (by simp [coeff_onLine_totalDegree, Algebra.smul_def, ← map_mul, inverse])
  have integral : IsIntegral B t :=
    ⟨_, monic, by simp [← Polynomial.aeval_def, AlgHom.map_smul_of_tower, value]⟩
  simpa [y] using (isIntegral_algebraMap (x := y j) (A := A)).add (integral.smul (v j))
theorem IsHomogeneous.isIntegral_of_eval_ne_zero {P : MvPolynomial (Option ι) K} {d}
    (hP : P.IsHomogeneous d) (ne : eval (·.elim 1 0) P ≠ 0) {x : Option ι → A}
    (root : P.aeval x = 0) {B : Subalgebra K A} (mem : ∀ i, x (some i) ∈ B) :
    IsIntegral B (x none) := by
  have top : IsUnit (eval (·.elim 1 0) (homogeneousComponent P.totalDegree P)) := by
    rwa [hP.totalDegree (ne_zero_of_map ne), homogeneousComponent_eq_self hP, isUnit_iff_ne_zero]
  exact isIntegral_of_sub_smul_mem (t := x none) top root (by simpa [Option.forall]) none
end MvPolynomial
end

-- Lib.Elimination.Variety.Noether
section
open Set
namespace Ideal
open MvPolynomial
variable {k A κ : Type*} {ν : Type} [CommRing k] [Fintype ν] {n D : ℕ}
def ProjectsToDegree (I : Ideal (MvPolynomial κ k)) (n D : ℕ) : Prop :=
  ∀ (ν : Type) [Fintype ν] (ℓ : ν → MvPolynomial κ k), (∀ i, (ℓ i).IsHomogeneous 1) →
    n < Fintype.card ν → ∃ Q ≠ (0 : MvPolynomial ν k), Q.IsHomogeneous D ∧ aeval ℓ Q ∈ I
theorem ProjectsToDegree.exists_rename_mem {I : Ideal (MvPolynomial κ k)}
    (related : I.ProjectsToDegree n D) (j : ν → κ) (many : n < Fintype.card ν) :
    ∃ Q ≠ 0, Q.IsHomogeneous D ∧ rename j Q ∈ I := by
  simpa only [rename_eq_aeval] using! related _ _ (fun i ↦ isHomogeneous_X k (j i)) many
theorem ProjectsToDegree.of_isHomogeneous {I J : Ideal (MvPolynomial κ k)}
    (related : I.ProjectsToDegree n D) (le : ∀ {d P}, P.IsHomogeneous d → P ∈ I → P ∈ J) :
    J.ProjectsToDegree n D := fun _ _ ℓ linear many ↦
  (related _ ℓ linear many).imp fun _ ⟨ne, form, mem⟩ ↦ ⟨ne, form, le (form.aeval ℓ linear) mem⟩
theorem ProjectsToDegree.exists_aeval_eq_zero [CommRing A] [Algebra k A] [Fintype κ] {x : κ → A}
    (related : (RingHom.ker (aeval (R := k) x)).ProjectsToDegree n D) {y : ν → A}
    (mem : ∀ o, y o ∈ Submodule.span k (range x)) (many : n < Fintype.card ν) :
    ∃ Q ≠ (0 : MvPolynomial ν k), Q.IsHomogeneous D ∧ aeval y Q = 0 := by
  choose c eq using fun o ↦ (Submodule.mem_span_range_iff_exists_fun k).1 (mem o)
  simpa [aeval_bind₁, Matrix.toMvPolynomial, aeval_monomial, ← Algebra.smul_def, eq] using
    related ν _ (Matrix.of c).toMvPolynomial_isHomogeneous many
end Ideal
namespace MvPolynomial
variable {R K A τ : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]
  [Fintype τ] {x : τ → A} {n : ℕ}
variable (R x) in
theorem exists_isIntegral_adjoin_of_card_le (le : Fintype.card τ ≤ n) :
    ∃ c : Fin n → τ → R, ∀ j, IsIntegral (Algebra.adjoin R (range (∑ l, c · l • x l))) (x j) := by
  obtain ⟨e⟩ : Nonempty (τ ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa)
  classical
  exact ⟨fun i l ↦ if e l = i then 1 else 0, fun j ↦ subset_integralOver ⟨e j, by simp⟩⟩
theorem exists_isIntegral_adjoin_of_isUnit {c : Fin (n + 1) → τ → R}
    (integral : ∀ j, IsIntegral (Algebra.adjoin R (range (∑ l, c · l • x l))) (x j))
    {P : MvPolynomial (Fin (n + 1)) R} (root : aeval (∑ l, c · l • x l) P = 0)
    {v : Fin (n + 1) → R} (first : IsUnit (v 0))
    (top : IsUnit (eval v (homogeneousComponent P.totalDegree P))) :
    ∃ c : Fin n → τ → R, ∀ j, IsIntegral (Algebra.adjoin R (range (∑ l, c · l • x l))) (x j) := by
  set y := (∑ l, c · l • x l)
  obtain ⟨u, inverse : v 0 * u = 1⟩ := first.exists_right_inv
  let c' (i : Fin n) := c i.succ - v i.succ • u • c 0
  let B := Algebra.adjoin R (range (∑ l, c' · l • x l))
  have sheared : ∀ i, y i - v i • u • y 0 ∈ B := Fin.cases (by simp [smul_smul, inverse]) fun i ↦
    Algebra.subset_adjoin ⟨i, by simp [y, c', sub_smul, mul_smul, Finset.smul_sum]⟩
  have y_integral : ∀ i, IsIntegral B (y i) := isIntegral_of_sub_smul_mem top root sheared
  exact ⟨c', fun j ↦ (integral j).of_adjoin_of_forall_isIntegral (forall_mem_range.2 y_integral)⟩
variable (K x) in
theorem exists_linear_noetherNormalization [Nontrivial A] [Infinite K] :
    ∃ (n : ℕ) (c : Fin n → τ → K), AlgebraicIndependent K (∑ l, c · l • x l) ∧
      ∀ j, IsIntegral (Algebra.adjoin K (range (∑ l, c · l • x l))) (x j) := by
  obtain ⟨c, integral⟩ := exists_isIntegral_adjoin_of_card_le K x le_rfl
  generalize Fintype.card τ = n at c integral
  induction n with
  | zero => exact ⟨0, c, algebraicIndependent_empty_type, integral⟩
  | succ n ih =>
    by_cases free : AlgebraicIndependent K (∑ l, c · l • x l)
    · exact ⟨_, c, free, integral⟩
    obtain ⟨P, root, ne⟩ : ∃ P : MvPolynomial _ K, aeval (∑ l, c · l • x l) P = 0 ∧ P ≠ 0 := by
      simpa [algebraicIndependent_iff] using free
    obtain ⟨v, first, top⟩ :=
      exists_apply_ne_zero_and_eval_ne_zero (homogeneousComponent_totalDegree_ne_zero ne) 0
    exact (exists_isIntegral_adjoin_of_isUnit integral root first.isUnit top.isUnit).elim ih
end MvPolynomial
end

-- Lib.NumberField.Place.Average
section
open Module Function Real IsDedekindDomain
open scoped BigOperators
section
namespace NumberField
end NumberField
open NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
section
namespace NumberField.Place
end NumberField.Place
open NumberField.Place
theorem NumberField.Place.finsum_eq {M : Type*} [AddCommMonoid M] {f : Place K → M} (hf : HasFiniteSupport f) :
    ∑ᶠ w, f w = ∑ v, f (infinite v) + ∑ᶠ v, f (finite v) := by
  have compl : (Set.range infinite)ᶜ = Set.range (finite (K := K)) := by ext (v | v) <;> simp
  rw [← finsum_mem_univ, ← Set.union_compl_self (Set.range infinite),
    finsum_mem_union' disjoint_compl_right (hf.inter_of_right _) (hf.inter_of_right _), compl,
    finsum_mem_range fun _ _ ↦ infinite.inj, finsum_mem_range fun _ _ ↦ finite.inj,
    finsum_eq_sum_of_fintype]
theorem NumberField.Place.hasFiniteSupport_iff_comp_finite {M : Type*} [Zero M] {f : Place K → M} :
    HasFiniteSupport f ↔ HasFiniteSupport fun v ↦ f (finite v) := by
  refine ⟨fun hf ↦ Set.Finite.preimage (fun _ _ _ _ ↦ finite.inj) hf, fun hf ↦ ?_⟩
  refine ((Set.finite_range infinite).union (hf.image finite)).subset ?_
  rintro (v | v) <;> simp
theorem NumberField.Place.hasFiniteSupport_log_abs (x : K) :
    HasFiniteSupport fun w : Place K ↦ log (w.abs x) := by
  simp only [hasFiniteSupport_iff_comp_finite, log_abs_finite]
  exact (HeightOneSpectrum.hasFiniteSupport_ord (R := 𝓞 K) x).subset fun _ ↦ mt fun hz ↦ by simp [hz]
theorem Function.HasFiniteSupport.posLog {α : Type*} {f : α → ℝ}
    (hf : HasFiniteSupport fun w ↦ log (f w)) : HasFiniteSupport fun w ↦ log⁺ (f w) := by
  simp only [posLog_apply]
  fun_prop
theorem NumberField.hasFiniteSupport_log_abs_apply {ι : Type*} [Finite ι] (x : ι → K)
    (c : Place K → ι) : HasFiniteSupport fun w : Place K ↦ log (w.abs (x (c w))) :=
  (Set.finite_iUnion fun i ↦ hasFiniteSupport_log_abs (x i)).subset fun w hw ↦
    Set.mem_iUnion.2 ⟨c w, hw⟩
theorem NumberField.Place.hasFiniteSupport_log_iSup_abs {ι : Type*} [Finite ι] (x : ι → K) :
    HasFiniteSupport fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp [HasFiniteSupport]
  choose c attained using fun w : Place K ↦ exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simpa only [attained] using hasFiniteSupport_log_abs_apply x c
theorem NumberField.Place.hasFiniteSupport_arch : HasFiniteSupport fun w : Place K ↦ (w.arch : ℝ) :=
  hasFiniteSupport_iff_comp_finite.2 (by simp [HasFiniteSupport])
variable (L) in
theorem NumberField.Place.hasFiniteSupport_comp_under {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) :
    HasFiniteSupport fun w : Place L ↦ f (w.under K) :=
  hasFiniteSupport_iff_comp_finite.2
    (finite_preimage_under L (hasFiniteSupport_iff_comp_finite.1 hf))
end
noncomputable def NumberField.placeAverage (f : Place K → ℝ) : ℝ :=
  (∑ᶠ w, w.localDegree * f w) / finrank ℚ K
variable {f g : Place K → ℝ}
@[simp] theorem NumberField.placeAverage_zero : placeAverage (fun _ : Place K ↦ 0) = 0 := by
  simp [placeAverage]
theorem NumberField.placeAverage_add (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w + g w) = placeAverage f + placeAverage g := by
  simp only [placeAverage, mul_add]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), add_div]
@[simp] theorem NumberField.placeAverage_neg : placeAverage (fun w ↦ -f w) = -placeAverage f := by
  simp only [placeAverage, mul_neg, finsum_neg_distrib, neg_div]
theorem NumberField.placeAverage_sub (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w - g w) = placeAverage f - placeAverage g := by
  simpa [sub_eq_add_neg] using placeAverage_add hf hg.fun_neg
@[simp] theorem NumberField.placeAverage_const_mul (c : ℝ) :
    placeAverage (fun w ↦ c * f w) = c * placeAverage f := by
  simp only [placeAverage, ← mul_div_assoc, mul_finsum, mul_left_comm]
theorem NumberField.placeAverage_sum {ι : Type*} {s : Finset ι} {f : ι → Place K → ℝ}
    (hf : ∀ i ∈ s, HasFiniteSupport (f i) := by fun_prop) :
    placeAverage (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, placeAverage (f i) := by
  simp only [placeAverage, Finset.mul_sum]
  rw [finsum_sum_comm s _ fun i hi ↦ (hf i hi).fun_mul_right _, Finset.sum_div]
theorem Function.HasFiniteSupport.expect {ι α : Type*} {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i, HasFiniteSupport (f i)) :
    HasFiniteSupport fun w ↦ 𝔼 i ∈ s, f i w := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_mul_inv]
  fun_prop
theorem NumberField.placeAverage_expect {ι : Type*} {s : Finset ι} {f : ι → Place K → ℝ}
    (hf : ∀ i, HasFiniteSupport (f i) := by fun_prop) :
    placeAverage (fun w ↦ 𝔼 i ∈ s, f i w) = 𝔼 i ∈ s, placeAverage (f i) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [placeAverage_const_mul, placeAverage_sum fun i _ ↦ hf i]
theorem NumberField.placeAverage_mono (hfg : ∀ w, f w ≤ g w) (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) : placeAverage f ≤ placeAverage g := by
  unfold placeAverage
  gcongr
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun w ↦ by grw [hfg]
theorem NumberField.placeAverage_nonneg (hf : ∀ w, 0 ≤ f w) : 0 ≤ placeAverage f :=
  div_nonneg (finsum_nonneg fun w ↦ by positivity [hf w]) (by positivity)
theorem NumberField.le_finrank_mul_placeAverage (nonneg : ∀ w, 0 ≤ f w) (w : Place K)
    (hf : HasFiniteSupport f := by fun_prop) : f w ≤ finrank ℚ K * placeAverage f :=
  calc f w ≤ w.localDegree * f w := le_mul_of_one_le_left (nonneg w) (mod_cast w.localDegree_pos)
    _ ≤ ∑ᶠ v, v.localDegree * f v :=
        single_le_finsum w (by fun_prop) fun v ↦ mul_nonneg (Nat.cast_nonneg _) (nonneg v)
    _ = finrank ℚ K * placeAverage f := (mul_div_cancel₀ _ (mod_cast finrank_pos.ne')).symm
theorem NumberField.placeAverage_eq_sum {T : Finset (Place K)} (hT : ∀ w ∉ T, f w = 0) :
    placeAverage f = (∑ w ∈ T, w.localDegree * f w) / finrank ℚ K := by
  rw [placeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.mpr fun w hw ↦ by simp [hT w hw]
section Divisor
variable {b : HeightOneSpectrum (𝓞 K) → ℝ}
variable (b) in
noncomputable def NumberField.Place.divisorSize : Place K → ℝ
  | infinite _ => 0
  | finite v => b v * (finite v).valueGroupStep
@[simp] theorem NumberField.Place.divisorSize_infinite (v) : divisorSize b (infinite v) = 0 := rfl
@[simp] theorem NumberField.Place.divisorSize_finite (v) :
    divisorSize b (finite v) = b v * (finite v).valueGroupStep := rfl
theorem NumberField.Place.divisorSize_nonneg (hb : ∀ v, 0 ≤ b v) : ∀ w, 0 ≤ divisorSize b w
  | infinite _ => le_rfl
  | finite v => mul_nonneg (hb v) (valueGroupStep_nonneg _)
@[simp] theorem NumberField.Place.divisorSize_mem (n : HeightOneSpectrum (𝓞 K) → ℤ) :
    ∀ w, divisorSize (n ·) w ∈ w.valueGroup
  | infinite _ => trivial
  | finite _ => ⟨_, zsmul_eq_mul ..⟩
theorem NumberField.Place.hasFiniteSupport_divisorSize (hb : HasFiniteSupport b) :
    HasFiniteSupport (divisorSize b) :=
  hasFiniteSupport_iff_comp_finite.2 (hb.mul_left _)
@[simp] theorem NumberField.placeAverage_divisorSize : placeAverage (Place.divisorSize b) = primeAverage b := by
  refine congrArg (· / _) ?_
  calc _ = ∑ᶠ w ∈ Set.range Place.finite, w.localDegree * w.divisorSize b :=
        finsum_congr fun w ↦ by cases w <;> simp
    _ = ∑ᶠ v, b v * v.logNorm := by
        rw [finsum_mem_range fun _ _ ↦ Place.finite.inj]
        simp only [Place.divisorSize, mul_left_comm _ (b _), Place.localDegree_mul_valueGroupStep]
end Divisor
theorem NumberField.InfinitePlace.sum_comp_mk_eq_sum_mult_mul (g : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) = ∑ v : InfinitePlace K, v.mult * g v := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]
theorem NumberField.placeAverage_eq_embeddings_add_primeAverage {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (hb : ∀ v, f (.finite v) = b v * (Place.finite v).valueGroupStep)
    (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage f =
      (∑ σ : K →+* ℂ, f (.infinite (InfinitePlace.mk σ))) / finrank ℚ K + primeAverage b := by
  have infinite : ∑ v, (Place.infinite v).localDegree * f (.infinite v) =
      ∑ σ : K →+* ℂ, f (.infinite (.mk σ)) :=
    (InfinitePlace.sum_comp_mk_eq_sum_mult_mul fun v ↦ f (.infinite v)).symm
  have finite (v) : (Place.finite v).localDegree * f (.finite v) = b v * v.logNorm := by
    rw [hb, mul_left_comm, Place.localDegree_mul_valueGroupStep]
  rw [placeAverage, Place.finsum_eq (by fun_prop), infinite, finsum_congr finite, add_div,
    primeAverage]
@[simp] theorem NumberField.placeAverage_arch : placeAverage (fun w : Place K ↦ (w.arch : ℝ)) = 1 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun _ ↦ 0) (by simp) Place.hasFiniteSupport_arch]
  simp [Embeddings.card, finrank_pos.ne']
@[simp] theorem NumberField.placeAverage_arch_mul (c : ℝ) :
    placeAverage (fun w : Place K ↦ w.arch * c) = c := by
  simp [mul_comm _ c, placeAverage_const_mul]
@[simp] theorem NumberField.placeAverage_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ log (w.abs x)) = 0 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun v ↦ -v.ord x)
    (fun v ↦ by rw [Place.log_abs_finite, neg_mul]) (Place.hasFiniteSupport_log_abs x)]
  simp [sum_log_norm_embedding, primeAverage_ord, normalizedLogAbsNorm]
variable (L) in
theorem NumberField.sum_embeddings_comp_div_finrank (F : (K →+* ℂ) → ℝ) :
    (∑ φ : L →+* ℂ, F (φ.comp (algebraMap K L))) / finrank ℚ L = (∑ ψ, F ψ) / finrank ℚ K := by
  classical
  have card (ψ : K →+* ℂ) :
      Fintype.card {φ : L →+* ℂ // φ.comp (algebraMap K L) = ψ} = finrank K L := by
    let := ψ.toAlgebra
    rw [← AlgHom.card K L ℂ]
    exact Fintype.card_congr
      { toFun φ := ⟨φ.1, RingHom.congr_fun φ.2⟩
        invFun φ := ⟨φ, φ.comp_algebraMap⟩ }
  rw [← Fintype.sum_fiberwise' (RingHom.comp · (algebraMap K L)), ← finrank_mul_finrank ℚ K L]
  simp [card, ← Finset.mul_sum, mul_comm (finrank ℚ K : ℝ), mul_div_mul_left, finrank_pos.ne']
variable (L) in
theorem NumberField.placeAverage_under (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage (fun w : Place L ↦ f (w.under K)) = placeAverage f := by
  let b (v : HeightOneSpectrum (𝓞 K)) := f (.finite v) / (Place.finite v).valueGroupStep
  have hb (v) : f (.finite v) = b v * (Place.finite v).valueGroupStep :=
    (div_mul_cancel₀ _ (Place.valueGroupStep_finite_pos v).ne').symm
  have finite : HasFiniteSupport b := (Place.hasFiniteSupport_iff_comp_finite.1 hf).fun_mul_left _
  rw [placeAverage_eq_embeddings_add_primeAverage hb,
    ← sum_embeddings_comp_div_finrank L, ← primeAverage_under L finite]
  refine placeAverage_eq_embeddings_add_primeAverage (fun w ↦ ?_)
    (Place.hasFiniteSupport_comp_under L hf)
  rw [Place.under_finite, hb, ← Place.under_finite, Place.valueGroupStep_under]
  ring
theorem NumberField.placeAverage_indicator_valueGroupStep (S : Set (Place K)) :
    placeAverage (S.indicator Place.valueGroupStep) = truncatedCount {v | .finite v ∈ S} := by
  rw [truncatedCount_eq_primeAverage, ← placeAverage_divisorSize]
  congr with (_ | _) <;> simp [Set.indicator]
namespace NumberField.FinitePlace
variable (v : FinitePlace K)
theorem apply_eq_abs_pow (x : K) :
    v x = (Place.finite v.maximalIdeal).abs x ^ (Place.finite v.maximalIdeal).localDegree := by
  rw [Place.abs_finite_pow_localDegree, mk_maximalIdeal]
theorem apply_le_one_iff_valuation_le_one {x : K} : v x ≤ 1 ↔ v.maximalIdeal.valuation K x ≤ 1 := by
  rw [apply_eq_abs_pow, pow_le_one_iff_of_nonneg (apply_nonneg _ x) (Place.localDegree_pos _).ne',
    Place.abs_finite_le_one_iff]
theorem hasFiniteSupport_log_abs_iff {μ : Place K → K} (ne : ∀ w, μ w ≠ 0) :
    HasFiniteSupport (fun w : Place K ↦ log (w.abs (μ w))) ↔
      {v : FinitePlace K | v (μ (.finite v.maximalIdeal)) ≠ 1}.Finite := by
  have ne_one_iff (v : FinitePlace K) (w) :
      v (μ w) ≠ 1 ↔ log ((Place.finite v.maximalIdeal).abs (μ w)) ≠ 0 := by
    simp [apply_eq_abs_pow, pow_eq_one_iff_of_nonneg, (Place.localDegree_pos _).ne',
      (neg_one_lt_zero.trans_le (apply_nonneg _ _)).ne', ne]
  simp only [Place.hasFiniteSupport_iff_comp_finite, ne_one_iff]
  exact ⟨fun h ↦ h.preimage maximalIdeal_injective.injOn,
    fun h ↦ Set.Finite.of_preimage h equivHeightOneSpectrum.surjective⟩
theorem finrank_mul_placeAverage (hf : HasFiniteSupport f := by fun_prop) :
    finrank ℚ K * placeAverage f = ∑ v : InfinitePlace K, v.mult * f (.infinite v) +
      ∑ᶠ v : FinitePlace K,
        (Place.finite v.maximalIdeal).localDegree * f (.finite v.maximalIdeal) := by
  rw [placeAverage, mul_div_cancel₀ _ (mod_cast finrank_pos.ne'), Place.finsum_eq (by fun_prop),
    ← finsum_comp_equiv equivHeightOneSpectrum]
  rfl
theorem finrank_mul_placeAverage_log_abs {μ : Place K → K}
    (hμ : HasFiniteSupport fun w : Place K ↦ log (w.abs (μ w))) :
    finrank ℚ K * placeAverage (fun w ↦ log (w.abs (μ w))) =
      ∑ v : InfinitePlace K, v.mult * log (v (μ (.infinite v))) +
        ∑ᶠ v : FinitePlace K, log (v (μ (.finite v.maximalIdeal))) := by
  simp only [finrank_mul_placeAverage hμ, apply_eq_abs_pow, log_pow, Place.abs_infinite]
end NumberField.FinitePlace
end
end

-- Lib.Circuit.Compile
section
namespace Circuit
variable {α : Type} [HasCode α] {n : ℕ}
theorem isCheckedOnPairs_of_computes {V : Type} {G : Finset (α → Bits n)} {var : V → α → Bits n}
    (computed : ∀ ν i, Computes G fun y => var ν y i)
    (inputs : ∀ q, ∃ ν i, ∀ y, var ν y i = code y q)
    (gates : ∀ w ∈ G, (∀ i, Computes G fun y => w y i) → ∃ ν, var ν = w) :
    IsCheckedOnPairs var := by
  intro η pairs
  choose holder place holder_eq using inputs
  obtain ⟨y, code_y⟩ : ∃ y : α, ∀ q, η (holder q) (place q) = code y q :=
    isCheckedOnPairs_code _ fun q q' => (pairs (holder q) (holder q')).imp (by grind)
  have follows {ν i} (μ) (F : Bits n → Bool) (holds : ∀ z, var ν z i = F (var μ z)) :
      η ν i = F (η μ) := by grind [pairs ν μ]
  have right {u} (hu : Computes G u) {ν i} (holds : ∀ z, var ν z i = u z) : η ν i = u y := by
    induction hu generalizing ν i with
    | const b => exact follows ν (fun _ => b) holds
    | input q => rw [follows (holder q) (· (place q)) (by grind), code_y]
    | gate mem reads F ih =>
      obtain ⟨gate, rfl⟩ := gates _ mem reads
      have string : η gate = var gate y := funext fun j => ih j fun _ => rfl
      rw [follows gate F holds, string]
  exact ⟨y, fun ν => funext fun i => right (computed ν i) fun _ => rfl⟩
end Circuit
end

-- New.Model.Gaussian.Profile.Copies
section
open Finset Filter Function
open scoped NNReal
noncomputable section
section
namespace Discrete
end Discrete
open Discrete
variable (e : ℕ ↪ ℕ) (a : Fin 2) {J D : Finset Site}
def Discrete.relabelSite : Site ↪ Site := .prodMap (.refl _) e
def Discrete.relabel (ω : SampleSpace) : SampleSpace := fun n => ω (relabelSite e n)
theorem Function.FactorsThrough.comp_relabel {α : Type} {X : SampleSpace → α}
    (hX : X.FactorsThrough (pattern D)) :
    (X ∘ relabel e).FactorsThrough (pattern (D.map (relabelSite e))) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨_, mem_map_of_mem _ n.2⟩)
def Discrete.indexCopy : ℕ ↪ ℕ := ⟨(2 * · + a), fun _ => by grind⟩
abbrev Discrete.siteCopy : Site ↪ Site := relabelSite (indexCopy a)
abbrev Discrete.restrictCopy : SampleSpace → SampleSpace := relabel (indexCopy a)
theorem Discrete.forall_site {p : Site → Prop} : (∀ n, p n) ↔ ∀ a m, p (siteCopy a m) :=
  ⟨fun h _ _ => h _, fun h (q, l) => Nat.div_add_mod l 2 ▸ h (.ofNat 2 l) (q, l / 2)⟩
variable {a} in
theorem Discrete.siteCopy_inj {b : Fin 2} {m n : Site} : siteCopy a m = siteCopy b n ↔ a = b ∧ m = n := by
  change (m.1, 2 * m.2 + a) = (n.1, 2 * n.2 + b) ↔ _
  grind
theorem Discrete.disjoint_map_siteCopy : Disjoint (J.map (siteCopy 0)) (D.map (siteCopy 1)) :=
  disjoint_left.2 (by simp [siteCopy_inj, -Prod.forall, -Prod.exists])
theorem Discrete.symbol_congr (ω : SampleSpace) {q l l'} (eq : l = l') : ω (q, l) = ω (q, l') := eq ▸ rfl
theorem Discrete.bijective_restrictCopy : Bijective fun (ω : SampleSpace) a => restrictCopy a ω :=
  have sites : Bijective fun p : Σ _, Site => siteCopy p.1 p.2 :=
    ⟨fun _ _ => by simp [siteCopy_inj, Sigma.ext_iff], forall_site.2 fun a n => ⟨⟨a, n⟩, rfl⟩⟩
  (((Equiv.ofBijective _ sites).piCongrLeft Discrete.Symbol).symm.trans
    (.piCurry fun _ => Discrete.Symbol)).bijective
theorem Discrete.exists_restrictCopy_inv_apply (k : Fin 2 → LocalPerm) : ∃ g : LocalPerm,
    ∀ a ω, restrictCopy a (g⁻¹.1 ω) = (k a)⁻¹.1 (restrictCopy a ω) := by
  let split := Equiv.ofBijective _ bijective_restrictCopy
  let u := split.symm.permCongr (.piCongrRight fun a => (k a)⁻¹.1)
  have acts (a ω n) : u ω (siteCopy a n) = (k a)⁻¹.1 (restrictCopy a ω) n :=
    congrFun₂ (split.apply_symm_apply _) a n
  suffices mem : u ∈ localPerms from ⟨⟨u, mem⟩⁻¹, fun a ω => funext (acts a ω)⟩
  obtain ⟨D, hk⟩ := (eventually_all.2 fun a => (k a)⁻¹.eventually_mem_localPermsOn).exists
  let I := univ.biUnion (D.map <| siteCopy ·)
  have outside (ω a n) (hn : siteCopy a n ∉ I) : u ω (siteCopy a n) = restrictCopy a ω n := by
    rw [acts, apply_eq_of_mem_localPermsOn (hk a)]
    simpa [I, siteCopy_inj, -Prod.exists] using hn
  have inside (a n) : DependsOnFinite (u · (siteCopy a n)) := by
    obtain ⟨_, known⟩ : DependsOnFinite ((k a)⁻¹.1 · n) := (dependsOnFinite_apply n).smul (k a)
    simp only [acts]
    exact ⟨_, known.comp_relabel _⟩
  exact mem_localPerms (fun ω => forall_site.2 (outside ω)) (forall_site.2 fun a n _ => inside a n)
variable (D) in
theorem Discrete.exists_localPerm_permuting_sites : ∃ g : LocalPerm,
    (∀ ω, pattern D (g⁻¹.1 ω) = pattern D (relabel e ω)) ∧
      ∀ ω ω', sitePartition Dᶜ (g⁻¹.1 ω) (g⁻¹.1 ω') ↔ sitePartition (relabelSite e '' D)ᶜ ω ω' := by
  let I := D ∪ D.map (relabelSite e)
  have extend (q) : ∃ σ : Equiv.Perm ℕ, ∀ l, ((q, l) ∈ D → σ l = e l) ∧ ((q, l) ∉ I → σ l = l) := by
    let L := I.preimage (q, ·) (Prod.mk_right_injective q).injOn
    have maps : {l : L | (q, l.1) ∈ D}.MapsTo (e ·.1) L :=
      fun _ hl => mem_preimage.2 (mem_union_right _ (mem_map_of_mem _ hl))
    obtain ⟨σ, hσ⟩ := maps.exists_equiv_extend_of_card_eq (by simp) (by simp [Set.InjOn])
    refine ⟨.ofSubtype σ, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · exact (Equiv.Perm.ofSubtype_apply_coe σ ⟨l, by grind [mem_preimage]⟩).trans (hσ _ hl)
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simpa [L])
  choose σ copied outside using extend
  let π := Equiv.prodCongrRight σ
  let read : LocalPerm := ⟨(π.piCongrLeft Discrete.Symbol).symm,
    mem_localPerms (fun ω _ hn => symbol_congr ω (outside _ _ hn)) fun n _ =>
      dependsOnFinite_apply (π n)⟩
  refine ⟨read⁻¹, fun ω => funext fun n => symbol_congr ω (copied _ _ n.2), fun ω ω' => ?_⟩
  have image : relabelSite e '' D = π '' D :=
    Set.image_congr fun n hn => Prod.ext rfl (copied _ _ hn).symm
  rw [image, ← π.image_compl, sitePartition_iff, sitePartition_iff, Set.forall_mem_image]
  rfl
variable (D) in
def Discrete.relabelOn : LocalPerm := (exists_localPerm_permuting_sites e D).choose
theorem Discrete.pattern_relabelOn_inv (ω) : pattern D ((relabelOn e D)⁻¹.1 ω) = pattern D (relabel e ω) :=
  (exists_localPerm_permuting_sites e D).choose_spec.1 ω
theorem Discrete.sitePartition_relabelOn_inv (ω ω') :
    sitePartition Dᶜ ((relabelOn e D)⁻¹.1 ω) ((relabelOn e D)⁻¹.1 ω') ↔
      sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
        sitePartition (Set.range (relabelSite e))ᶜ ω ω' := by
  refine ((exists_localPerm_permuting_sites e D).choose_spec.2 ..).trans ?_
  simp only [(relabelSite e).injective.compl_image_eq, sitePartition_iff, Set.forall_mem_union,
    Set.forall_mem_image]
  rfl
theorem Discrete.PartitionProfile.eventually_relabelOn_smul {x y : PartitionProfile}
    (read : ∀ t ω ω', y t ω ω' ↔ x t (relabel e ω) (relabel e ω') ∧
      (t ≤ 0 → sitePartition (Set.range (relabelSite e))ᶜ ω ω')) :
    ∀ᶠ D in atTop, relabelOn e D • x = y := by
  filter_upwards [x.eventually_exists_rel_pattern] with D ⟨r, normal⟩
  apply PartitionProfile.ext
  ext t ω ω'
  calc (relabelOn e D • x) t ω ω'
    _ ↔ r t (pattern D (relabel e ω)) (pattern D (relabel e ω')) ∧
        (t ≤ 0 → sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
          sitePartition (Set.range (relabelSite e))ᶜ ω ω') := by
        simp only [smul_iff, normal, pattern_relabelOn_inv, sitePartition_relabelOn_inv]
    _ ↔ y t ω ω' := by rw [read, normal, imp_and, and_assoc]
section
variable {α β : Type} {X : SampleSpace → α} {Y : SampleSpace → β}
theorem Discrete.DependsOnFinite.eventually_smul_eq (hX : DependsOnFinite X) :
    ∀ᶠ D in atTop, relabelOn e D • X = X ∘ relabel e := by
  filter_upwards [hX.eventually_factorsThrough] with D hD
  exact funext fun ω => hD (pattern_relabelOn_inv e ω)
theorem Discrete.Uniform.comp_restrictCopy (hX : Uniform X) : Uniform (X ∘ restrictCopy a) :=
  (hX.dependsOnFinite.eventually_smul_eq (indexCopy a)).exists.elim fun _ eq => eq ▸ hX.smul _
theorem Discrete.DependsOnFinite.independent_comp_restrictCopy (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    Independent (X ∘ restrictCopy 0) (Y ∘ restrictCopy 1) :=
  have ⟨⟨_, hX⟩, _, hY⟩ := And.intro hX hY
  (independent_pattern disjoint_map_siteCopy).mono (hX.comp_relabel _) (hY.comp_relabel _)
theorem Discrete.Independent.exists_smul_eq_comp_restrictCopy (h : Independent X Y) :
    ∃ g : LocalPerm, g • X = X ∘ restrictCopy 0 ∧ g • Y = Y ∘ restrictCopy 1 := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  have copies : Uniform (pair (E ∘ restrictCopy 0) (E' ∘ restrictCopy 1)) :=
    (both.fst.dependsOnFinite.independent_comp_restrictCopy both.snd.dependsOnFinite).uniform_pair
      (both.fst.comp_restrictCopy 0) (both.snd.comp_restrictCopy 1)
  exact (both.exists_smul_eq_and copies).imp fun _ => .imp (congrArg (f ∘ ·)) (congrArg (f' ∘ ·))
end
structure Discrete.UnitPair where
  toFun : Fin 2 → ℝ≥0
  sq_add_sq : toFun 0 ^ 2 + toFun 1 ^ 2 = 1
instance : CoeFun UnitPair fun _ => Fin 2 → ℝ≥0 := ⟨UnitPair.toFun⟩
theorem Discrete.UnitPair.exists_mul_sqrt_eq (s t : ℝ≥0) :
    ∃ c : UnitPair, c 0 * .sqrt (s + t) = .sqrt s ∧ c 1 * .sqrt (s + t) = .sqrt t := by
  obtain zero | ne := eq_or_ne (s + t) 0
  · exact ⟨⟨![1, 0], by simp⟩, by simp_all⟩
  · refine ⟨⟨![.sqrt (s / (s + t)), .sqrt (t / (s + t))], ?_⟩, by simp [← NNReal.sqrt_mul, ne]⟩
    simp [← add_div, ne]
variable (c : UnitPair)
def Discrete.rotateCoeffs : Module.End ℝ (Site →₀ ℝ) := ∑ a, c a • Finsupp.lmapDomain ℝ ℝ (siteCopy a)
theorem Discrete.rotateCoeffs_apply (ξ n) : rotateCoeffs c ξ (siteCopy a n) = (c a • ξ) n := by
  fin_cases a <;>
    simp [rotateCoeffs, Finsupp.mapDomain_apply, (siteCopy _).injective, siteCopy_inj, -Prod.exists]
theorem Discrete.siteVariance_rotateCoeffs (ξ) : siteVariance (rotateCoeffs c ξ) = siteVariance ξ :=
  calc _ = siteVariance ((c 0 • ξ).embDomain (siteCopy 0) + (c 1 • ξ).embDomain (siteCopy 1)) := by
        simp [rotateCoeffs, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_smul]
    _ = siteVariance (c 0 • ξ) + siteVariance (c 1 • ξ) := by
        rw [siteVariance, Finsupp.sum_add_index_of_disjoint disjoint_map_siteCopy]
        exact congrArg₂ _ Finsupp.sum_embDomain Finsupp.sum_embDomain
    _ = _ := by
        simp [NNReal.smul_def, ← add_mul, ← NNReal.coe_pow, ← NNReal.coe_add, c.sq_add_sq]
namespace Discrete.PartitionProfile
theorem ofCoeffs_rotateCoeffs_iff {ξ t ω ω'} : ofCoeffs (rotateCoeffs c ξ) t ω ω' ↔
    ∀ a, ofCoeffs (c a • ξ) t (restrictCopy a ω) (restrictCopy a ω') := by
  rw [ofCoeffs_iff, forall_site]
  simp only [rotateCoeffs_apply]
  exact forall_congr' fun _ => ofCoeffs_iff.symm
def rotate (x : PartitionProfile) : PartitionProfile where
  partitionAt t := ⨅ a, ((c a • x) t).comap (restrictCopy a)
  exists_coeffs := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, acts⟩ := exists_restrictCopy_inv_apply fun _ => g
    simp only [nnreal_smul_smul_ofCoeffs]
    refine ⟨k, rotateCoeffs c ξ, ?_⟩
    ext t ω ω'
    calc _ ↔ ∀ a, (g • ofCoeffs (c a • ξ)) t (restrictCopy a ω) (restrictCopy a ω') :=
          Setoid.iInf_iff
      _ ↔ (k • ofCoeffs (rotateCoeffs c ξ)) t ω ω' := by
          simp only [smul_iff, ofCoeffs_rotateCoeffs_iff, acts]
def Symmetry : Type := Submonoid.closure (M := Function.End PartitionProfile)
  (.range (MulAction.toEndHom (M := LocalPerm)) ∪ .range rotate)
deriving Monoid
instance : MulAction Symmetry PartitionProfile := Submonoid.mulAction _
def Symmetry.ofLocalPerm : LocalPerm →* Symmetry :=
  MulAction.toEndHom.codRestrict _ fun g => Submonoid.subset_closure (.inl ⟨g, rfl⟩)
namespace Symmetry
variable {X : Type*} [MulAction Symmetry X]
instance (priority := low) : MulAction LocalPerm X := .compHom X ofLocalPerm
theorem ofLocalPerm_smul (g : LocalPerm) (x : X) : ofLocalPerm g • x = g • x := rfl
instance [PseudoEMetricSpace X] [IsIsometricSMul Symmetry X] : IsIsometricSMul LocalPerm X :=
  ⟨(isometry_smul _ <| ofLocalPerm ·)⟩
instance [SMul ℝ≥0 X] [SMulCommClass Symmetry ℝ≥0 X] : SMulCommClass LocalPerm ℝ≥0 X :=
  ⟨(smul_comm <| ofLocalPerm ·)⟩
end Symmetry
def Symmetry.rotation : Symmetry := ⟨rotate c, Submonoid.subset_closure (.inr ⟨c, rfl⟩)⟩
open Symmetry (rotation)
theorem rotation_smul_iff {x : PartitionProfile} {t ω ω'} :
    (rotation c • x) t ω ω' ↔ ∀ a, (c a • x) t (restrictCopy a ω) (restrictCopy a ω') :=
  Setoid.iInf_iff
abbrev Symmetry.copy : Symmetry := .rotation ⟨Pi.single a 1, by fin_cases a <;> simp⟩
open Symmetry (copy)
theorem copy_smul_iff {x : PartitionProfile} {t ω ω'} :
    (copy a • x) t ω ω' ↔ x t (restrictCopy a ω) (restrictCopy a ω') ∧
      (t ≤ 0 → restrictCopy a.rev ω = restrictCopy a.rev ω') := by
  have sides : (copy a • x) t ω ω' ↔ ((1 : ℝ≥0) • x) t (restrictCopy a ω) (restrictCopy a ω') ∧
      ((0 : ℝ≥0) • x) t (restrictCopy a.rev ω) (restrictCopy a.rev ω') := by
    rw [rotation_smul_iff, Fin.forall_fin_two]
    fin_cases a
    · rfl
    · exact and_comm
  rw [sides, one_smul, zero_smul, zero_iff]
theorem Symmetry.induction_on {P : Symmetry → Prop} (φ)
    (renamed : ∀ g, P (ofLocalPerm g)) (rotated : ∀ c, P (rotation c))
    (mul : ∀ φ φ', P φ → P φ' → P (φ * φ')) : P φ := by
  refine Submonoid.closure_induction (motive := fun φ mem => P ⟨φ, mem⟩) ?_ (renamed 1)
    (fun _ _ _ _ => mul _ _) φ.2
  rintro _ (⟨g, rfl⟩ | ⟨c, rfl⟩)
  exacts [renamed g, rotated c]
theorem rotate_ofCoeffs (ξ) : rotation c • ofCoeffs ξ = ofCoeffs (rotateCoeffs c ξ) := by
  apply PartitionProfile.ext
  ext
  rw [rotation_smul_iff, ofCoeffs_rotateCoeffs_iff]
  exact forall_congr' fun a => by rw [ofCoeffs_smul]
theorem exists_smul_rotate (g : LocalPerm) : ∃ k : LocalPerm,
    ∀ (c : UnitPair) (x : PartitionProfile), k • rotation c • x = rotation c • g • x := by
  refine (exists_restrictCopy_inv_apply fun _ => g).imp fun _ acts c x => ?_
  apply PartitionProfile.ext
  ext
  rw [smul_iff, rotation_smul_iff, rotation_smul_iff]
  exact forall_congr' fun a => by rw [acts, acts, ← smul_iff, localPerm_nnreal_smul_comm]
instance : SMulCommClass Symmetry ℝ≥0 PartitionProfile where
  smul_comm φ t := by
    induction φ using Symmetry.induction_on with
    | renamed g => exact localPerm_nnreal_smul_comm g t
    | rotated c =>
      intro x
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      obtain ⟨k, moved⟩ := exists_smul_rotate g
      simp only [nnreal_smul_smul_ofCoeffs, ← moved, rotate_ofCoeffs, LinearMap.map_smul_of_tower]
    | mul _ _ left right => exact fun x => by rw [mul_smul, right, left, mul_smul]
@[simp] theorem Symmetry.smul_zero (φ : Symmetry) : φ • (0 : PartitionProfile) = 0 := by
  simpa using smul_comm φ (0 : ℝ≥0) (0 : PartitionProfile)
theorem exists_smul_copy (g : Fin 2 → LocalPerm) : ∃ k : LocalPerm,
    ∀ a (x : PartitionProfile), k • copy a • x = copy a • g a • x := by
  refine (exists_restrictCopy_inv_apply g).imp fun _ acts a x => ?_
  apply PartitionProfile.ext
  ext
  rw [smul_iff, copy_smul_iff, copy_smul_iff, smul_iff]
  simp only [acts, Equiv.apply_eq_iff_eq]
theorem eventually_smul_eq_copy (x : PartitionProfile) :
    ∀ᶠ D in atTop, relabelOn (indexCopy a) D • x = copy a • x := by
  refine eventually_relabelOn_smul _ fun t ω ω' => ?_
  have other : (Set.range (siteCopy a))ᶜ = Set.range (siteCopy a.rev) :=
    Set.ext <| forall_site.2 fun b n => by
      fin_cases a <;> fin_cases b <;> simp [siteCopy_inj, -Prod.exists]
  rw [copy_smul_iff, other, sitePartition_iff, Set.forall_mem_range, funext_iff]
  rfl
theorem exists_smul_eq_of_relabel (e : Equiv.Perm ℕ) {ι : Type} [Finite ι]
    {x y : ι → PartitionProfile}
    (read : ∀ i t ω ω', x i t (relabel e ω) (relabel e ω') ↔ y i t ω ω') :
    ∃ k : LocalPerm, ∀ i, k • x i = y i :=
  have moved (i) : ∀ᶠ D in atTop, relabelOn e D • x i = y i :=
    eventually_relabelOn_smul _ (by simp [read, sitePartition_iff, relabelSite])
  (eventually_all.2 moved).exists.elim fun _ all => ⟨_, all⟩
theorem exists_smul_copy_eq_copy_rev (z : Fin 2 → PartitionProfile) :
    ∃ k : LocalPerm, ∀ a, k • copy a • z a = copy a.rev • z a := by
  let flip (l : ℕ) := l / 2 * 2 + (1 - l % 2)
  let e := Involutive.toPerm flip fun _ => by grind
  have copies (a ω) : restrictCopy a (relabel e ω) = restrictCopy a.rev ω := funext fun n =>
    symbol_congr ω (show flip (2 * n.2 + a) = 2 * n.2 + a.rev by grind)
  exact exists_smul_eq_of_relabel e fun a t ω ω' => by simp only [copy_smul_iff, copies]
theorem exists_smul_rotate_rotate (d : UnitPair) {ι : Type} [Finite ι] (x : ι → PartitionProfile) :
    ∃ k : LocalPerm, ∀ i, k • rotation c • rotation d • x i = rotation d • rotation c • x i := by
  let swap (l : ℕ) := l / 4 * 4 + l % 2 * 2 + l / 2 % 2
  let e := Involutive.toPerm swap fun _ => by grind
  let quarter (a b ω) := restrictCopy b (restrictCopy a ω)
  have copies (a b ω) : quarter a b (relabel e ω) = quarter b a ω := funext fun n =>
    symbol_congr ω (show swap (2 * (2 * _ + b) + a) = 2 * (2 * _ + a) + b by grind)
  have quarters (c d : UnitPair) (x : PartitionProfile) (t ω ω') :
      (rotation c • rotation d • x) t ω ω' ↔
        ∀ a b, (d b • c a • x) t (quarter a b ω) (quarter a b ω') :=
    (rotation_smul_iff c).trans <| forall_congr' fun a => by
      rw [← smul_comm (rotation d), rotation_smul_iff]
  refine exists_smul_eq_of_relabel e fun i t ω ω' => ?_
  simp only [quarters, copies]
  exact forall_comm.trans (forall₂_congr fun a b => by rw [smul_comm])
end Discrete.PartitionProfile
end
end
end

-- Lib.Derivation.Jacobian
section
variable {k K L σ τ ρ : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {z u : σ → K} {D : σ → Derivation k K K}
section
namespace FunctionField
end FunctionField
open FunctionField
variable [DecidableEq σ] [DecidableEq τ]
theorem AlgebraicIndependent.partials_apply [CharZero k] (hz : AlgebraicIndependent k z)
    (i j : σ) : partials k z i (z j) = if i = j then 1 else 0 := by
  unfold partials
  convert Classical.epsilon_spec
    (Derivation.exists_apply_eq_of_algebraicIndependent hz fun j ↦ if i = j then (1 : K) else 0) j
variable [Fintype σ] [Fintype τ]
theorem FunctionField.jacobian_mem {S : Type*} [SetLike S K] [SubringClass S K] {O : S}
    (h : ∀ i j, D j (u i) ∈ O) : jacobian D u ∈ O :=
  Matrix.det_mem_of_forall_mem h
theorem FunctionField.logJacobian_mem {S : Type*} [SetLike S K] [SubringClass S K] {O : S}
    (h : ∀ j i, D j (u i) / u i ∈ O) : logJacobian D u ∈ O :=
  Matrix.det_mem_of_forall_mem fun i j ↦ h j i
theorem FunctionField.jacobian_comp_equiv (D : σ → Derivation k K K) (u : σ → K) (e : τ ≃ σ) :
    jacobian (D ∘ e) (u ∘ e) = jacobian D u :=
  Matrix.det_submatrix_equiv_self e (Derivation.jacobian D u)
theorem FunctionField.jacobian_smul (c : σ → K) (D : σ → Derivation k K K) (u : σ → K) :
    jacobian (fun i ↦ c i • D i) u = (∏ i, c i) * jacobian D u :=
  Matrix.det_mul_row c (Derivation.jacobian D u)
theorem FunctionField.jacobian_sumElim_of_apply_eq_zero {E : σ ⊕ τ → Derivation k K K}
    (const : ∀ i j, E (.inr j) (u i) = 0) (w : τ → K) :
    jacobian E (Sum.elim u w) = jacobian (E ∘ .inl) u * jacobian (E ∘ .inr) w := by
  simp only [jacobian]
  rw [← Matrix.det_fromBlocks_zero₁₂ _ (Derivation.jacobian (E ∘ .inl) w)]
  congr 1
  ext (i | i) (j | j) <;> simp [const]
theorem FunctionField.jacobian_sumElim_of_extends {E F : Type*} [Field E] [Field F] [Algebra k E] [Algebra k F]
    [Algebra E F] [Algebra E K] [Algebra F K] [IsScalarTower k F K] [IsScalarTower E F K]
    {v : τ → Derivation k E E} {θ : τ → Derivation k K K} (lifts : ∀ j, (θ j).Extends (v j))
    (δ : σ → Derivation F K K) (s : τ → E) (u : σ → K) :
    jacobian (Sum.elim θ (δ · |>.restrictScalars k)) (Sum.elim (algebraMap E K ∘ s) u) =
      algebraMap E K (jacobian v s) * jacobian δ u := by
  rw [jacobian_sumElim_of_apply_eq_zero (by simp [IsScalarTower.algebraMap_apply E F K]),
    ← jacobian_hom_comp lifts]
  rfl
theorem FunctionField.jacobian_eq_det_mul (A : Matrix σ σ K) (chain : ∀ i l, D l (u i) = ∑ j, A i j * D l (z j)) :
    jacobian D u = A.det * jacobian D z :=
  (congrArg _ (Matrix.ext chain)).trans (Matrix.det_mul ..)
theorem FunctionField.jacobian_comp_eq_mul_det {B S : Type*} [CommRing B] [CommRing S] [Algebra k B] [Algebra k S]
    (φ : B →ₐ[k] S) {V : σ → Derivation k B B} {δ : σ → Derivation k S S} {μ : Matrix σ σ S}
    (chain : ∀ i f, δ i (φ f) = ∑ l, μ i l * φ (V l f)) (x : σ → B) :
    jacobian δ (φ ∘ x) = φ (jacobian V x) * μ.det := by
  rw [jacobian, jacobian, φ.map_det, ← μ.det_transpose, ← Matrix.det_mul]
  exact congrArg _ (Matrix.ext fun j i ↦ by simp [chain, Matrix.mul_apply, mul_comm])
end
section
namespace IsTranscendenceBasis
end IsTranscendenceBasis
open IsTranscendenceBasis
open FunctionField
theorem IsTranscendenceBasis.trdeg_eq_fintypeCard [Fintype σ]
    (hz : IsTranscendenceBasis k z) : Algebra.trdeg k K = Fintype.card σ := by
  simpa using hz.lift_cardinalMk_eq_trdeg.symm
open Submodule in
theorem IsTranscendenceBasis.span_range_kaehlerDifferential_eq_top [CharZero k]
    (hz : IsTranscendenceBasis k z) :
    span K (.range fun i ↦ KaehlerDifferential.D k K (z i)) = ⊤ := by
  set N := span K (.range fun i ↦ KaehlerDifferential.D k K (z i))
  have zero : N.mkQ.compDer (KaehlerDifferential.D k K) = 0 :=
    derivation_ext hz fun i ↦ (Quotient.mk_eq_zero N).2 (subset_span ⟨i, rfl⟩)
  exact KaehlerDifferential.eq_top_of_forall_D_mem fun a ↦ (Quotient.mk_eq_zero N).1 congr($zero a)
variable [CharZero k]
theorem IsTranscendenceBasis.eq_partials [DecidableEq σ] (hz : IsTranscendenceBasis k z)
    (dual : ∀ i j, D i (z j) = if i = j then 1 else 0) : D = partials k z :=
  funext fun i ↦ derivation_ext hz fun j ↦ (dual i j).trans (hz.1.partials_apply i j).symm
theorem IsTranscendenceBasis.isCommuting_partials (hz : IsTranscendenceBasis k z) :
    Derivation.IsCommuting (partials k z) := fun i j a ↦ by
  classical
  have bracket : ⁅partials k z i, partials k z j⁆ = 0 := derivation_ext hz <| by
    simp [Derivation.commutator_apply, hz.1.partials_apply, apply_ite (partials k z _)]
  exact sub_eq_zero.1 congr($bracket a)
variable [Fintype σ]
theorem IsTranscendenceBasis.apply_eq_sum_map_smul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (hz : IsTranscendenceBasis k z) (φ : K →+* A) {δ : K → M}
    (add : ∀ a b, δ (a + b) = δ a + δ b) (mul : ∀ a b, δ (a * b) = φ a • δ b + φ b • δ a)
    (const : ∀ a, δ (algebraMap k K a) = 0) (a : K) :
    δ a = ∑ i, φ (partials k z i a) • δ (z i) := by
  classical
  let ε (a) := δ a - ∑ i, φ (partials k z i a) • δ (z i)
  refine sub_eq_zero.1 <| KaehlerDifferential.apply_mem_of_leibniz (N := (⊥ : Submodule A M))
    hz.span_range_kaehlerDifferential_eq_top φ (δ := ε) (by simp) ?add ?mul (by simp [ε, const])
    (by simp [ε, hz.1.partials_apply]) a
  all_goals simp [ε, add, mul, add_smul, mul_smul, smul_sub, Finset.sum_add_distrib,
    Finset.smul_sum, add_sub_add_comm]
theorem IsTranscendenceBasis.apply_eq_sum_smul {M : Type*} [AddCommGroup M] [Module K M] [Module k M]
    (hz : IsTranscendenceBasis k z) (δ : Derivation k K M) (a : K) :
    δ a = ∑ i, partials k z i a • δ (z i) :=
  hz.apply_eq_sum_map_smul (.id K) δ.map_add δ.leibniz δ.map_algebraMap a
theorem IsTranscendenceBasis.apply_algHom_eq_sum (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L) (δ : Derivation k L L)
    (a : K) : δ (j a) = ∑ i, j (partials k z i a) * δ (j (z i)) :=
  hz.apply_eq_sum_map_smul j.toRingHom (δ := δ ∘ j) (by simp) (by simp) (by simp) a
theorem IsTranscendenceBasis.partials_algHom {F : Type*} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L]
    {j : K →ₐ[k] L} (hz : IsTranscendenceBasis k z) (hz' : AlgebraicIndependent F (j ∘ z)) (l a) :
    partials F (j ∘ z) l (j a) = j (partials k z l a) := by
  classical
  have : CharZero F := Algebra.charZero_of_charZero k F
  have dual (i : σ) : partials F (j ∘ z) l (j (z i)) = if l = i then 1 else 0 :=
    hz'.partials_apply l i
  simpa [dual] using hz.apply_algHom_eq_sum j ((partials F (j ∘ z) l).restrictScalars k) a
theorem IsTranscendenceBasis.exists_basis_eq_partials (hz : IsTranscendenceBasis k z) :
    ∃ B : Module.Basis σ K (Derivation k K K), ⇑B = partials k z := by
  classical
  refine ⟨.mk (v := partials k z) ?_ fun δ _ ↦ ?_, Module.Basis.coe_mk _ _⟩
  ·
    exact Fintype.linearIndependent_iff.2 fun c relation j ↦ by
      simpa [hz.1.partials_apply] using congr($relation (z j))
  ·
    refine (Submodule.mem_span_range_iff_exists_fun K).2
      ⟨fun i ↦ δ (z i), Derivation.ext fun a ↦ ?_⟩
    simpa [mul_comm] using (hz.apply_eq_sum_smul δ a).symm
variable [DecidableEq σ] [DecidableEq τ] [Fintype τ]
theorem IsTranscendenceBasis.jacobian_self (hz : IsTranscendenceBasis k z) : jacobian (partials k z) z = 1 :=
  jacobian_eq_one hz.1.partials_apply
theorem IsTranscendenceBasis.jacobian_map (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L) (E : σ → Derivation k L L)
    (u : σ → K) : jacobian E (j ∘ u) = j (jacobian (partials k z) u) * jacobian E (j ∘ z) := by
  rw [jacobian.eq_def (partials k z), j.map_det]
  exact jacobian_eq_det_mul _ fun i l ↦ hz.apply_algHom_eq_sum j (E l) (u i)
theorem IsTranscendenceBasis.jacobian_sumElim_map (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L)
    (E : σ ⊕ τ → Derivation k L L) (u : σ → K) (v : τ → L) :
    jacobian E (Sum.elim (j ∘ u) v) =
      j (jacobian (partials k z) u) * jacobian E (Sum.elim (j ∘ z) v) := by
  let A : Matrix (σ ⊕ τ) (σ ⊕ τ) L :=
    .fromBlocks ((Derivation.jacobian (partials k z) u).map j) 0 0 1
  have det : j (jacobian (partials k z) u) = A.det := by simpa [A] using! j.map_det _
  rw [det]
  refine jacobian_eq_det_mul A fun i l ↦ ?_
  obtain a | b := i
  ·
    simpa [A] using hz.apply_algHom_eq_sum j (E l) (u a)
  ·
    simp [A, Matrix.one_apply]
theorem IsTranscendenceBasis.jacobian_uncurry_map {z : τ → σ → K}
    (hz : ∀ i, IsTranscendenceBasis k (z i)) (ε : τ → K →ₐ[k] L) (E : τ × σ → Derivation k L L)
    (u : σ → K) : jacobian E (Function.uncurry (ε · ∘ u)) =
      (∏ i, ε i (jacobian (partials k (z i)) u)) * jacobian E
        (Function.uncurry fun i ↦ ε i ∘ z i) := by
  let A : Matrix (σ × τ) (σ × τ) L :=
    .blockDiagonal fun i ↦ (Derivation.jacobian (partials k (z i)) u).map (ε i)
  have det : ∏ i, ε i (jacobian (partials k (z i)) u) = A.det := by
    rw [Matrix.det_blockDiagonal]
    exact Finset.prod_congr rfl fun i _ ↦ (ε i).map_det _
  rw [det, ← A.det_submatrix_equiv_self (.prodComm τ σ)]
  refine jacobian_eq_det_mul _ fun ⟨i, a⟩ l ↦ ?_
  simp [A, (hz i).apply_algHom_eq_sum (ε i) (E l) (u a), Fintype.sum_prod_type_right,
    Matrix.blockDiagonal_apply]
theorem IsTranscendenceBasis.jacobian_chain_rule (hz : IsTranscendenceBasis k z) (D : σ → Derivation k K K) (u : σ → K) :
    jacobian D u = jacobian D z * jacobian (partials k z) u :=
  (hz.jacobian_map (.id k K) D u).trans (mul_comm _ _)
theorem IsTranscendenceBasis.jacobian_mul_jacobian_eq_one (hz : IsTranscendenceBasis k z) {u : σ → K}
    (hu : IsTranscendenceBasis k u) : jacobian (partials k u) z * jacobian (partials k z) u = 1 :=
  (hz.jacobian_chain_rule _ u).symm.trans hu.jacobian_self
theorem IsTranscendenceBasis.logJacobian_map (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L) (E : σ → Derivation k L L)
    (u : σ → K) : logJacobian E (j ∘ u) = jacobian E (j ∘ z) * j (logJacobian (partials k z) u) :=
      by
  simp [logJacobian_eq_jacobian_div_prod, hz.jacobian_map j E u, mul_comm, mul_div_assoc']
section Relative
variable {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] {t : τ → F}
  {y : σ → K}
omit [CharZero k] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] in
theorem IsTranscendenceBasis.sumElim_algebraMap (ht : IsTranscendenceBasis k t)
    (hy : IsTranscendenceBasis F y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap F K ∘ t) y) := by
  simpa using (ht.sumElim_comp hy).comp_equiv (Equiv.sumComm τ σ)
theorem IsTranscendenceBasis.jacobian_sumElim_algebraMap (ht : IsTranscendenceBasis k t)
    (δ : τ ⊕ σ → Derivation k K K) (s : τ → F) (u : σ → K) :
    jacobian δ (Sum.elim (algebraMap F K ∘ s) u) =
      jacobian (partials k t) s • jacobian δ (Sum.elim (algebraMap F K ∘ t) u) :=
  (ht.jacobian_sumElim_map (IsScalarTower.toAlgHom k F K) δ s u).trans (Algebra.smul_def ..).symm
end Relative
theorem IsTranscendenceBasis.jacobian_ne_zero (hu : IsTranscendenceBasis k u)
    (hD : LinearIndependent K D) : jacobian D u ≠ 0 := by
  intro singular
  obtain ⟨c, ne_zero, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 singular
  have relation : ∑ j, c j • D j = 0 := derivation_ext hu fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  exact ne_zero (funext (Fintype.linearIndependent_iff.1 hD c relation))
theorem IsTranscendenceBasis.isTranscendenceBasis_of_jacobian_ne_zero (hz : IsTranscendenceBasis k z)
    (ne : jacobian D u ≠ 0) :
    IsTranscendenceBasis k u :=
  (Derivation.algebraicIndependent_of_det_ne_zero D ne)
    |>.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hz.trdeg_eq_fintypeCard])
theorem IsTranscendenceBasis.jacobian_ne_zero_iff (hz : IsTranscendenceBasis k z) (u : σ → K) :
    jacobian (partials k z) u ≠ 0 ↔ IsTranscendenceBasis k u :=
  ⟨hz.isTranscendenceBasis_of_jacobian_ne_zero,
    fun hu ↦ right_ne_zero_of_mul_eq_one (hz.jacobian_mul_jacobian_eq_one hu)⟩
theorem IsTranscendenceBasis.logJacobian_ne_zero_of_isTranscendenceBasis (hz : IsTranscendenceBasis k z)
    (hu : IsTranscendenceBasis k u) : logJacobian (partials k z) u ≠ 0 := by
  rw [logJacobian_eq_jacobian_div_prod]
  exact div_ne_zero ((hz.jacobian_ne_zero_iff u).2 hu)
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ hu.1.ne_zero i)
theorem IsTranscendenceBasis.exchange_induction {P : (σ → K) → Prop} (hz : IsTranscendenceBasis k z)
    (hu : IsTranscendenceBasis k u) (base : P z)
    (step : ∀ w, IsTranscendenceBasis k w → P w → ∀ j b,
      IsTranscendenceBasis k (Function.update w j b) → P (Function.update w j b)) : P u := by
  suffices ∀ S : Finset σ, (∀ l ∉ S, z l = u l) → P u from this .univ (by simp)
  intro S agree
  induction S using Finset.induction generalizing z u with
  | empty => rwa [← funext fun l ↦ agree l (Finset.notMem_empty l)]
  | insert i S _ ih =>
    have proper {w : σ → K} (hw : IsTranscendenceBasis k w) :
        (partials k w i).toLinearMap.ker ≠ ⊤ := fun top ↦ by
      simpa [hw.1.partials_apply] using top.ge (x := w i) trivial
    obtain ⟨b, z_ne, u_ne⟩ : ∃ b, partials k z i b ≠ 0 ∧ partials k u i b ≠ 0 := by
      simpa using Submodule.exists_forall_notMem_of_forall_ne_top
        ![(partials k z i).toLinearMap.ker, (partials k u i).toLinearMap.ker]
        (by simp [proper hz, proper hu])
    rw [← jacobian_update hz.1.partials_apply, hz.jacobian_ne_zero_iff] at z_ne
    rw [← jacobian_update hu.1.partials_apply, hu.jacobian_ne_zero_iff] at u_ne
    have first : P (Function.update z i b) := step z hz base i b z_ne
    have second : P (Function.update u i b) := ih z_ne u_ne first (by grind)
    simpa [hu] using step _ u_ne second i (u i)
theorem IsTranscendenceBasis.exists_comp_forall_apply_div_mem (hz : IsTranscendenceBasis k z) (O : ValuationSubring K)
    {I : Type*} [Finite I] (w ρ : I → K)
    (detect : ∀ δ : Derivation k K K, (∀ i, δ (w i) / ρ i = 0) → δ = 0) :
    ∃ e : σ → I, IsTranscendenceBasis k (w ∘ e) ∧
      ∀ a i, ρ (e a) * partials k (w ∘ e) a (w i) / ρ i ∈ O := by
  let φ : Derivation k K K →ₗ[K] I → K :=
    { toFun δ i := δ (w i) / ρ i
      map_add' _ _ := funext fun _ ↦ add_div ..
      map_smul' _ _ := funext fun _ ↦ mul_div_assoc .. }
  obtain ⟨B, -⟩ := hz.exists_basis_eq_partials
  obtain ⟨E, e, small : ∀ a i, O.valuation (E a (w i) / ρ i) ≤ 1,
      pivot : ∀ a b, E a (w (e b)) / ρ (e b) = _⟩ :=
    B.exists_echelon_le_one O.valuation
      ((injective_iff_map_eq_zero φ).2 fun δ zero ↦ detect δ (congrFun zero))
  have ne (a) : ρ (e a) ≠ 0 := fun zero ↦ by simpa [zero] using pivot a a
  let D (a) := (ρ (e a))⁻¹ • E a
  have dual (a b) : D a (w (e b)) = if a = b then 1 else 0 := by
    simp +contextual [D, (div_eq_iff (ne b)).1 (pivot a b), ne]
  have basis : IsTranscendenceBasis k (w ∘ e) :=
    hz.isTranscendenceBasis_of_jacobian_ne_zero ((jacobian_eq_one dual).trans_ne one_ne_zero)
  exact ⟨e, basis, by
    simpa [D, ← basis.eq_partials dual, ne, O.valuation_le_one_iff, -map_div₀] using small⟩
section TopForm
open exteriorPower
variable {n : ℕ} {z : Fin n → K}
noncomputable def FunctionField.formPairing (D : Fin n → Derivation k K K) :
    ⋀[K]^n Ω[K⁄k] →ₗ[K] K :=
  alternatingMapToDual K _ n fun j ↦ (D j).liftKaehlerDifferential
omit [CharZero k] in
theorem FunctionField.formPairing_topWedge (D : Fin n → Derivation k K K) (z : Fin n → K) :
    formPairing D (topWedge k z) = jacobian D z := by
  simp [topWedge, formPairing, jacobian, Derivation.jacobian]
theorem IsTranscendenceBasis.topWedge_ne_zero (hz : IsTranscendenceBasis k z) : topWedge k z ≠ 0 := fun zero ↦ by
  simpa [zero, hz.jacobian_self] using formPairing_topWedge (partials k z) z
theorem IsTranscendenceBasis.topWedge_eq_smul (hz : IsTranscendenceBasis k z) (u : Fin n → K) :
    topWedge k u = jacobian (partials k z) u • topWedge k z := by
  rw [topWedge, funext fun i ↦ hz.apply_eq_sum_smul (KaehlerDifferential.D k K) (u i)]
  exact AlternatingMap.map_sum_smul_eq_det_smul _ (Derivation.jacobian (partials k z) u) _
theorem IsTranscendenceBasis.exists_smul_topWedge_eq (hz : IsTranscendenceBasis k z) (ω : ⋀[K]^n Ω[K⁄k]) :
    ∃ φ : K, φ • topWedge k z = ω := by
  refine (Submodule.span_singleton_eq_top_iff K _).1 ?_ ω
  rw [eq_top_iff, ← ιMulti_span_of_span K n Ω[K⁄k]
    (KaehlerDifferential.span_range_derivation k K), Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 hv
  exact Submodule.mem_span_singleton.2 ⟨jacobian (partials k z) u, (hz.topWedge_eq_smul u).symm⟩
theorem IsTranscendenceBasis.formPairing_bijective (hz : IsTranscendenceBasis k z) {D : Fin n → Derivation k K K}
    (ne : jacobian D z ≠ 0) : Function.Bijective (formPairing D) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ω ↦ ?_, fun a ↦
    ⟨(a / jacobian D z) • topWedge k z, by simp [formPairing_topWedge, ne]⟩⟩
  obtain ⟨φ, rfl⟩ := hz.exists_smul_topWedge_eq ω
  simp +contextual [formPairing_topWedge, ne]
end TopForm
end
end

-- Lib.Complex.Plurisubharmonic.MaximumPrinciple
section
open Filter Topology Set Metric InnerProductSpace
section
namespace SeveralVariables
end SeveralVariables
open SeveralVariables
theorem IsCompact.exists_touchesFromAbove {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {w : E → EReal} {φ : E → ℝ} {K : Set E} {z : E} (hK : IsCompact K)
    (hw : ∀ y ∈ K, UpperSemicontinuousAt w y ∧ w y ≠ ⊤) (hφ : ∀ y ∈ K, ContDiffAt ℝ 2 φ y)
    (lt : ∀ y ∈ frontier K, w y < φ y) (hz : z ∈ K) (le : φ z ≤ w z) :
    ∃ y ∈ K, ∃ a, TouchesFromAbove (φ · + a) w y := by
  obtain ⟨y, hy, a, meets, above⟩ := hK.exists_forall_le_add hw (hφ · · |>.continuousAt) hz
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) le)
  have nonneg : 0 ≤ a := by simpa [-EReal.coe_add] using le.trans (above z hz)
  have interior : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 <| (mem_interior_iff_notMem_frontier hy).2
    fun mem ↦ nonneg.not_gt (by simpa [meets, -EReal.coe_add] using lt y mem)
  simp only [add_comm a] at meets above
  exact ⟨y, hy, a, (hφ y hy).add contDiffAt_const, eventually_of_mem interior above, meets⟩
def SeveralVariables.SuperharmonicAt (h : ℂ → ℝ) (z : ℂ) : Prop := ContDiffAt ℝ 2 h z ∧ leviFormDiag h z 1 ≤ 0
variable {w : ℂ → EReal} {h k : ℂ → ℝ} {K : Set ℂ} {z : ℂ}
theorem InnerProductSpace.HarmonicAt.superharmonicAt (hh : HarmonicAt h z) :
    SuperharmonicAt h z :=
  ⟨hh.1, (hh.leviFormDiag_eq_zero 1).le⟩
theorem SeveralVariables.SuperharmonicAt.add (hh : SuperharmonicAt h z) (hk : SuperharmonicAt k z) :
    SuperharmonicAt (fun t ↦ h t + k t) z :=
  ⟨hh.1.add hk.1, (leviFormDiag_add hh.1 hk.1 1).trans_le (add_nonpos hh.2 hk.2)⟩
theorem SeveralVariables.SuperharmonicAt.comp {g : ℂ → ℂ} (hh : SuperharmonicAt h (g z)) (hg : AnalyticAt ℂ g z) :
    SuperharmonicAt (h ∘ g) z := by
  refine ⟨hh.1.comp z (hg.contDiffAt.restrict_scalars ℝ), ?_⟩
  simpa [leviFormDiag_comp_right hh.1 hg] using (leviFormDiag_smul_right h _ (deriv g z) 1).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh.2)
namespace SeveralVariables.PlurisubharmonicOn
theorem lt_of_lt_on_frontier (hw : PlurisubharmonicOn w K) (hK : IsCompact K)
    (hh : ∀ y ∈ K, SuperharmonicAt h y) (hlt : ∀ y ∈ frontier K, w y < h y) (hz : z ∈ K) :
    w z < h z := by
  let φ (b y) := h y + b * ‖y‖ ^ 2
  have subset := hK.isClosed.frontier_subset
  have near : ∀ᶠ b in 𝓝 0, ∀ y ∈ frontier K, w y < φ b y :=
    (hK.of_isClosed_subset isClosed_frontier subset).eventually_forall_of_forall_eventually
      fun y hy ↦ ((hw y (subset hy)).1.comp continuousAt_snd).eventually_lt_coe
        ((hh y (subset hy)).1.continuousAt.snd'.add (by fun_prop)) (by simpa [φ] using hlt y hy)
  obtain ⟨b, neg, lt⟩ := near.exists_lt
  by_contra! le
  replace le : φ b z ≤ w z := by
    unfold φ
    grw [← le, neg, zero_mul, add_zero]
  choose smooth levi using fun y hy ↦ (hh y hy).1.add_mul_norm_sq b
  obtain ⟨y, hy, a, touches : TouchesFromAbove (φ b · + a) w y⟩ :=
    hK.exists_touchesFromAbove (fun y hy ↦ ⟨(hw y hy).1, (hw y hy).2⟩) smooth lt hz le
  apply lt_irrefl (0 : ℝ)
  calc 0 ≤ leviFormDiag (φ b · + a) y 1 := (hw y hy).leviFormDiag_nonneg touches 1
    _ = leviFormDiag h y 1 + b := by simpa using levi y hy
    _ < 0 := add_neg_of_nonpos_of_neg (hh y hy).2 neg
end SeveralVariables.PlurisubharmonicOn
def SeveralVariables.IsSubharmonicUpTo (ε : ℝ) (u : ℂ → EReal) (U : Set ℂ) : Prop :=
  ∀ g, AnalyticOnNhd ℂ g (ball 0 1) → MapsTo g (ball 0 1) U →
    ∀ k, (∀ z ∈ closedBall 0 2⁻¹, SuperharmonicAt k z) → (∀ z ∈ sphere 0 2⁻¹, u (g z) < k z) →
      u (g 0) ≤ (k 0 + ε : ℝ)
theorem SeveralVariables.PlurisubharmonicOn.isSubharmonicUpTo (hw : PlurisubharmonicOn w K) :
    IsSubharmonicUpTo 0 w K := by
  intro g hg maps k hk lt
  have subharmonic : PlurisubharmonicOn (w ∘ g) (closedBall 0 2⁻¹) := fun z hz ↦
    have hz := closedBall_subset_ball two_inv_lt_one hz
    (hw _ (maps hz)).comp (hg z hz)
  rw [add_zero]
  exact le_of_lt <| subharmonic.lt_of_lt_on_frontier (isCompact_closedBall ..) hk
    (fun z hz ↦ lt z (frontier_closedBall_subset_sphere hz)) (by simp)
theorem SeveralVariables.laplacianGE_of_disc_comparison {u : ℂ → EReal}
    (compare : ∀ᶠ r in 𝓝[>] 0, ∀ k, (∀ z ∈ closedBall 0 r, SuperharmonicAt k z) →
      (∀ z ∈ sphere 0 r, u z < k z) → u 0 ≤ k 0) : LaplacianGE u 0 := by
  by_contra not
  obtain ⟨ψ, meets, c, hc, near⟩ := exists_le_sub_mul_norm_sq_of_not_laplacianGE not
  obtain ⟨r, ⟨compare, disc⟩, hr : 0 < r⟩ := ((compare.and
    (nhdsWithin_le_nhds (eventually_closedBall_subset near))).and self_mem_nhdsWithin).exists
  choose smooth levi le using fun z (hz : z ∈ closedBall 0 r) ↦ disc hz
  obtain ⟨a, ha, lt⟩ := exists_between (show 0 < c * r ^ 2 by positivity)
  have centre : u 0 ≤ (ψ 0 + -a : ℝ) := compare (ψ · + -a)
    (fun z hz ↦ ⟨(smooth z hz).add contDiffAt_const, by simpa using (levi z hz).le⟩)
    fun z hz ↦ (le z hz.le).trans_lt (by grw [mem_sphere_zero_iff_norm.1 hz, ← lt, sub_eq_add_neg])
  exact ha.not_ge (by simpa [meets, -EReal.coe_add] using centre)
end
theorem Complex.exists_harmonic_eq_sub_re_sq (x : ℝ) : ∃ q : ℂ → ℝ, (∀ z, HarmonicAt q z) ∧
    q 0 = x ^ 2 + 32⁻¹ ∧ ∀ z ∈ sphere 0 2⁻¹, q z = (x - z.re / 2) ^ 2 := by
  refine ⟨fun z ↦ (x ^ 2 + 32⁻¹ - x * z + z ^ 2 / 8).re,
    fun z ↦ AnalyticAt.harmonicAt_re (by fun_prop), by simp [sq], fun z hz ↦ ?_⟩
  have norm_eq : z.re * z.re + z.im * z.im = 2⁻¹ ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
  simp [sq]
  linear_combination -norm_eq / 8
theorem Complex.exists_disc_log_infDist_compl_le {U : Set ℂ} {w : ℂ} (pos : 0 < infDist w Uᶜ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g 0 = w ∧ MapsTo g (ball 0 1) U ∧
      ∀ z ∈ ball 0 1, (infDist (g z) Uᶜ).log ≤ (infDist w Uᶜ).log + z.re / 2 := by
  obtain ⟨e, he, nearest⟩ := exists_mem_closure_infDist_eq_dist (s := Uᶜ)
    (nonempty_iff_ne_empty.2 fun empty ↦ by simp [empty] at pos) w
  let g (z) := e + (w - e) * exp (z / 2)
  have near (z) (hz : z ∈ ball 0 1) : dist w (g z) < infDist w Uᶜ := by
    have z_lt : 2 * ‖z / 2‖ < 1 := by simpa [field] using hz
    calc dist w (g z) = infDist w Uᶜ * ‖exp (z / 2) - 1‖ := by
          rw [nearest, dist_eq_norm', dist_eq_norm, ← norm_mul]
          exact congrArg norm (by ring)
      _ < _ := mul_lt_of_lt_one_right pos ((norm_exp_sub_one_le (by linarith)).trans_lt z_lt)
  refine ⟨g, by fun_prop, by simp [g],
    fun z hz ↦ ball_infDist_compl_subset (mem_ball'.2 (near z hz)), fun z hz ↦ ?_⟩
  have inside : 0 < infDist (g z) Uᶜ := by
    linarith [near z hz, infDist_le_infDist_add_dist (x := w) (y := g z) (s := Uᶜ)]
  grw [Real.log_le_iff_le_exp inside, Real.exp_add, Real.exp_log pos, ← infDist_closure,
    infDist_le_dist_of_mem he, nearest]
  simp [g, norm_exp, dist_eq_norm]
open Real SeveralVariables in
theorem Complex.le_add_of_disc_comparison {U : Set ℂ} {u : ℂ → EReal} {h : ℂ → ℝ} {B ε ρ R : ℝ}
    (pos : 0 < ε) (hu : IsSubharmonicUpTo ε u U) (hh : HarmonicOnNhd h U)
    (bounded : ∀ w ∈ U, u w ≤ (h w + B : ℝ)) (hρ : 0 < ρ)
    (inside : ∀ w ∈ U, h w < u w → infDist w Uᶜ ∈ Icc ρ R) {w : ℂ} (hw : w ∈ U) :
    u w ≤ (h w + ε * (64 * ((R / ρ).log + 2) ^ 2) : ℝ) := by
  set L := (R / ρ).log
  let x (w) := 1 + R.log - (infDist w Uᶜ).log
  let Bound (n : ℕ) := ∀ w ∈ U, u w ≤ (h w + ε * (64 * max ((L + 2) ^ 2 - x w ^ 2) 0 + n / 2) : ℝ)
  obtain ⟨N, large⟩ := exists_nat_ge (2 * (B / ε))
  have start : Bound N := fun w hw ↦ by
    grw [bounded w hw, ← le_max_right, ← large]
    exact EReal.coe_le_coe (le_of_eq (by field))
  suffices step : ∀ n, Bound (n + 1) → Bound n by
    grw [antitone_nat_of_succ_le (f := Bound) step N.zero_le start w hw,
      max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)]
    simp
  intro n bound w hw
  obtain le | lt := le_or_gt (u w) (h w)
  · exact le.trans (EReal.coe_le_coe (le_add_of_nonneg_right (by positivity)))
  obtain ⟨le_dist, dist_le⟩ := inside w hw lt
  have dist_pos : 0 < infDist w Uᶜ := hρ.trans_le le_dist
  have one_le : 1 ≤ x w := by linarith [log_le_log dist_pos dist_le]
  have x_le : x w ≤ L + 1 := by
    linarith [log_le_log hρ le_dist, log_div (dist_pos.trans_le dist_le).ne' hρ.ne']
  obtain ⟨g, hg, g_zero, maps, log_le⟩ := exists_disc_log_infDist_compl_le dist_pos
  obtain ⟨q, hq, q_zero, q_eq⟩ := exists_harmonic_eq_sub_re_sq (x w)
  have subset : closedBall (0 : ℂ) 2⁻¹ ⊆ ball 0 1 := closedBall_subset_ball two_inv_lt_one
  let k (z) := h (g z) + ε * (64 * ((L + 2) ^ 2 - q z) + (n + 2) / 2)
  have hk (z) (hz : z ∈ closedBall 0 2⁻¹) : SuperharmonicAt k z :=
    ((hh _ (maps (subset hz))).superharmonicAt.comp (hg z)).add
      (((harmonicAt_const _).sub (hq z)).const_smul.add
        (harmonicAt_const _)).const_smul.superharmonicAt
  have on_circle (z) (hz : z ∈ sphere 0 2⁻¹) : u (g z) < k z := by
    obtain ⟨le_re, re_le⟩ := abs_le.1 ((abs_re_le_norm z).trans_eq (mem_sphere_zero_iff_norm.1 hz))
    have nonneg : 0 ≤ x w - z.re / 2 := by linarith
    have le_x : x w - z.re / 2 ≤ x (g z) := by linarith [log_le z (subset hz.le)]
    have le_L : x w - z.re / 2 ≤ L + 2 := by linarith
    have barrier : max ((L + 2) ^ 2 - x (g z) ^ 2) 0 ≤ (L + 2) ^ 2 - q z := by
      rw [q_eq z hz]
      exact max_le (by grw [le_x]) (by grw [le_L, sub_self])
    grw [bound _ (maps (subset hz.le)), barrier]
    unfold k
    gcongr
    exact_mod_cast lt_add_one (n + 1)
  calc u w = u (g 0) := by rw [g_zero]
    _ ≤ (k 0 + ε : ℝ) := hu g (fun z _ ↦ hg z) maps k hk on_circle
    _ = (h w + ε * (64 * ((L + 2) ^ 2 - x w ^ 2) + n / 2) : ℝ) := by
        simp only [k, g_zero, q_zero]
        ring_nf
    _ ≤ _ := by grw [← le_max_left]
open Real SeveralVariables in
theorem Complex.le_of_disc_comparison {E U : Set ℂ} {u : ℂ → EReal} {B M r R : ℝ}
    (finite : E.Finite) (hU : U = ball 0 R \ E)
    (hu : IsSubharmonicUpTo 0 u U) (bounded : ∀ t ∈ U, u t ≤ B) (lt : r < R)
    (le : ∀ t ∈ U, r < ‖t‖ → u t ≤ M) {w : ℂ} (hw : w ∈ U) : u w ≤ M := by
  obtain ⟨f, hf, rfl⟩ : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ E = {t | f t = 0} :=
    ⟨(∏ e ∈ finite.toFinset, (· - e)), by fun_prop, by simp [Finset.prod_eq_zero_iff, sub_eq_zero]⟩
  subst hU
  set U := ball 0 R \ {t | f t = 0}
  have continuous := hf.continuous
  obtain ⟨A, f_le⟩ :=
    (isCompact_closedBall 0 R).exists_bound_of_continuousOn continuous.continuousOn
  refine EReal.le_coe_of_forall_pos_le_add_mul (A - ‖f w‖.log) fun ε hε ↦ ?_
  let h (t) := M + ε * (A - ‖f t‖.log)
  have harmonic : HarmonicOnNhd h U := fun t ht ↦ (harmonicAt_const M).add
    ((harmonicAt_const A).sub ((hf.analyticAt t).harmonicAt_log_norm ht.2)).const_smul
  have le_h {t} (ht : t ∈ U) : M ≤ h t := by
    unfold h
    grw [log_le_self (norm_nonneg _), f_le t (ball_subset_closedBall ht.1), sub_self, mul_zero, add_zero]
  let K := closedBall 0 r ∩ {t | (A - (B - M) / ε).exp ≤ ‖f t‖}
  have mem {t} (ht : t ∈ U) (lt : h t < u t) : t ∈ K := by
    have barrier : ε * (A - ‖f t‖.log) < B - M :=
      lt_sub_iff_add_lt'.2 (mod_cast lt.trans_le (bounded t ht))
    refine ⟨mem_closedBall_zero_iff.2 (le_of_not_gt fun far ↦ lt.not_ge ?_),
      (le_log_iff_exp_le (norm_pos_iff.2 ht.2)).1 ?_⟩
    · grw [le t ht far, le_h ht]
    · linarith [(lt_div_iff₀' hε).2 barrier]
  have compact : IsCompact K :=
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous.norm)
  have subset : K ⊆ U :=
    fun t ↦ .imp (closedBall_subset_ball lt ·) (norm_pos_iff.1 ∘ (exp_pos _).trans_le)
  have closed : IsClosed Uᶜ := (isOpen_ball.sdiff finite.isClosed).isClosed_compl
  have outside : Uᶜ.Nonempty := ⟨R, by simp [U, le_abs_self, ← not_le]⟩
  have distance : ContinuousOn (infDist · Uᶜ) K := by fun_prop
  obtain ⟨ρ, hρ : 0 < ρ, le_dist⟩ := compact.exists_forall_le' distance
    fun t ht ↦ (closed.notMem_iff_infDist_pos outside).1 (not_not_intro (subset ht))
  obtain ⟨D, dist_le⟩ := compact.bddAbove_image distance
  have inside (t) (ht : t ∈ K) : infDist t Uᶜ ∈ Icc ρ D := ⟨le_dist t ht, dist_le ⟨t, ht, rfl⟩⟩
  exact EReal.le_coe_of_forall_pos_le_add_mul _ fun a ha ↦ le_add_of_disc_comparison ha (B := B - M)
    (fun g hg maps k hk le ↦ by grw [hu g hg maps k hk le, ha.le]) harmonic
    (fun t ht ↦ by grw [bounded t ht, ← le_h ht, add_sub_cancel]) hρ (inside · <| mem · ·) hw
end

-- Lib.Complex.Holomorphic.Wronskian
section
open Matrix Filter Topology Metric
variable {N : ℕ} {f g : Fin (N + 1) → (Fin N → ℂ) → ℂ}
  {φ : (Fin N → ℂ) → Fin N → ℂ} {z : Fin N → ℂ}
noncomputable def firstJetsAt {ι : Type} (f : ι → (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) (l : ι) :
    Fin (N + 1) → ℂ :=
  Fin.cons (f l z) fun p ↦ fderiv ℂ (f l) z (Pi.single p 1)
variable (f z) in
noncomputable def wronskianAt : ℂ := (of (firstJetsAt f z)).det
theorem wronskianAt_congr (eq : ∀ l, f l =ᶠ[𝓝 z] g l) : wronskianAt f z = wronskianAt g z := by
  unfold wronskianAt firstJetsAt
  simp only [(eq _).eq_of_nhds, (eq _).fderiv_eq]
theorem wronskianAt_mul_comp {a} (ha : AnalyticAt ℂ a z) (hf : ∀ l, AnalyticAt ℂ (f l) (φ z))
    (hφ : AnalyticAt ℂ φ z) : wronskianAt (fun l x ↦ a x * f l (φ x)) z =
      a z ^ (N + 1) * (fderiv ℂ φ z).det * wronskianAt f (φ z) := by
  let J := (fderiv ℂ φ z).toLinearMap.toMatrix'
  let grad (h : (Fin N → ℂ) → ℂ) (x) (p : Fin N) := fderiv ℂ h x (Pi.single p 1)
  have chain (l) : grad (f l ∘ φ) z = grad (f l) (φ z) ᵥ* J := by
    ext p
    simpa [grad, J, fderiv_comp z (hf l).differentiableAt hφ.differentiableAt, vecMul, dotProduct,
      mul_comm] using! congrArg (fderiv ℂ (f l) (φ z)) (pi_eq_sum_univ' (J.col p))
  have product (l) : grad (a * f l ∘ φ) z = f l (φ z) • grad a z + a z • grad (f l ∘ φ) z := by
    ext p
    simp [grad, fderiv_mul ha.differentiableAt ((hf l).comp hφ).differentiableAt, add_comm]
  have jets : firstJetsAt (fun l ↦ a * f l ∘ φ) z = fun l ↦ Fin.cons (f l (φ z) * a z)
      (f l (φ z) • grad a z + grad (f l) (φ z) ᵥ* (a z • J)) := by
    funext l
    rw [vecMul_smul, ← chain, ← product, mul_comm]
    rfl
  calc wronskianAt (fun l ↦ a * f l ∘ φ) z
      = wronskianAt f (φ z) * (a z * (a z • J).det) := by
        rw [wronskianAt, jets, det_of_cons_smul_add_vecMul]
        rfl
    _ = a z ^ (N + 1) * (fderiv ℂ φ z).det * wronskianAt f (φ z) := by
        rw [det_smul, Fintype.card_fin, LinearMap.det_toMatrix']
        ring
theorem wronskianAt_mul {a} (ha : AnalyticAt ℂ a z) (hf : ∀ l, AnalyticAt ℂ (f l) z) :
    wronskianAt (fun l x ↦ a x * f l x) z = a z ^ (N + 1) * wronskianAt f z := by
  simpa [ContinuousLinearMap.det] using wronskianAt_mul_comp (φ := id) ha hf analyticAt_id
theorem AnalyticAt.det_fderiv (hφ : AnalyticAt ℂ φ z) :
    AnalyticAt ℂ (fun x ↦ (fderiv ℂ φ x).det) z := by
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  exact analyticAt_det fun p q ↦ analyticAt_pi_iff.1 (hφ.fderiv_apply (Pi.single q 1)) p
theorem Matrix.norm_det_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → κ → ℂ) :
    ‖(of A).det‖ ≤ (Fintype.card κ).factorial * ∏ l, ‖A l‖ := by
  let w := NormedField.toAbsoluteValue ℂ
  simpa [w.arch_eq_one Complex.norm_two] using! w.apply_det_le (A := of A)
    fun l p ↦ (norm_le_pi_norm (A l) p).trans_eq (mul_one _).symm
section Cauchy
variable {d M ε : ℝ} (pos : 0 < d) (hf : ∀ l, DifferentiableOn ℂ (f l) (ball z d))
include pos hf
theorem norm_firstJetsAt_le (le : ∀ l, ∀ x ∈ ball z d, ‖f l x‖ ≤ M) :
    ‖firstJetsAt f z‖ ≤ M * (1 + d⁻¹) := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun l ↦ ?_
  have value : ‖f l z‖ ≤ M := le l z (mem_ball_self pos)
  have cauchy : ‖fderiv ℂ (f l) z‖ ≤ M * d⁻¹ :=
    SeveralVariables.norm_fderiv_le_of_forall_mem_ball_norm_le pos (hf l) (le l)
  grw [mul_one_add, ← cauchy, ← value]
  simp [pi_norm_le_iff_of_nonempty, firstJetsAt, Fin.forall_fin_succ, le_add_of_nonneg_of_le,
    ContinuousLinearMap.unit_le_opNorm, Pi.norm_single]
theorem norm_wronskianAt_le (le : ∀ l, ∀ x ∈ ball z d, ‖f l x‖ ≤ M) :
    ‖wronskianAt f z‖ ≤ (N + 1).factorial * (M * (1 + d⁻¹)) ^ (N + 1) := by
  grw [wronskianAt, norm_det_le, norm_le_pi_norm, norm_firstJetsAt_le pos hf le]
  simp
theorem norm_wronskianAt_sub_le (hg : ∀ l, DifferentiableOn ℂ (g l) (ball z d))
    (f_le : ∀ l, ∀ x ∈ ball z d, ‖f l x‖ ≤ M) (g_le : ∀ l, ∀ x ∈ ball z d, ‖g l x‖ ≤ M)
    (sub_le : ∀ l, ∀ x ∈ ball z d, ‖f l x - g l x‖ ≤ ε) :
    ‖wronskianAt f z - wronskianAt g z‖ ≤
      (N + 1).factorial * (N + 1) * (M * (1 + d⁻¹)) ^ N * (ε * (1 + d⁻¹)) := by
  have nonneg : 0 ≤ M := (norm_nonneg _).trans (f_le 0 z (mem_ball_self pos))
  have sub : firstJetsAt f z - firstJetsAt g z = firstJetsAt (fun l ↦ f l - g l) z := by
    have near := ball_mem_nhds z pos
    simp [firstJetsAt, funext_iff, Fin.forall_fin_succ,
      fderiv_sub ((hf _).differentiableAt near) ((hg _).differentiableAt near)]
  calc _ ≤ (N + 1).factorial * (N + 1) * max ‖firstJetsAt f z‖ ‖firstJetsAt g z‖ ^ N *
          ‖firstJetsAt f z - firstJetsAt g z‖ := by
        simpa using! detRowAlternating.norm_image_sub_le_of_bound (Nat.cast_nonneg _) norm_det_le
          (firstJetsAt f z) (firstJetsAt g z)
    _ ≤ _ := by
        grw [sub, norm_firstJetsAt_le pos hf f_le, norm_firstJetsAt_le pos hg g_le, max_self,
          norm_firstJetsAt_le pos (fun l ↦ (hf l).sub (hg l)) sub_le]
end Cauchy
theorem exists_norm_le_of_pow_le_wronskianAt (N : ℕ) {w : ℕ} {R : ℝ} (hw : 0 < w) (hR : 0 < R)
    (C : ℝ) : ∃ B, ∀ {ι : Type} [Fintype ι] {u : (Fin N → ℂ) → ι → ℂ} {x},
    DifferentiableOn ℂ u (closedBall x R) →
    (∀ y ∈ closedBall x R, ∃ I : _ → ι,
      ‖u y‖ ^ ((N + 1) * w + 1) ≤ C * ‖wronskianAt (fun l z ↦ u z (I l)) y‖ ^ w) →
    ‖u x‖ ≤ B := by
  let m := (N + 1) * w
  let ε := R / 3
  have hε : 0 < ε := by positivity
  let K : ℝ := (N + 1).factorial * (2 ^ m * (ε + 1)) ^ (N + 1)
  refine ⟨|C| * K ^ w / ε ^ m, fun {ι _ u x} hu curvature ↦ ?_⟩
  let φ (z : closedBall x R) := ‖u z‖ ^ (m : ℝ)⁻¹
  have root (z) : φ z ^ m = ‖u z‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity)
  have mem : x ∈ closedBall x R := mem_closedBall_self hR.le
  obtain ⟨d, pos, y, d_le, near : dist y.1 x ≤ _, gain, doubling⟩ :=
    hofer (ϕ := φ) ⟨x, mem⟩ ε hε
      (hu.continuousOn.domRestrict.norm.rpow_const fun _ ↦ .inr (by positivity))
      fun _ ↦ by positivity
  have inside : ball y.1 d ⊆ closedBall x R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by grind))
  suffices d ^ m * ‖u y‖ ≤ |C| * K ^ w by
    grw [le_div_iff₀' (by positivity), ← this, ← root, ← root ⟨x, mem⟩, ← mul_pow, gain, mul_pow]
  obtain zero | ne := eq_or_ne (u y) 0
  · simpa [zero] using by positivity
  have bounded (z) (hz : z ∈ ball y.1 d) : ‖u z‖ ≤ 2 ^ m * ‖u y‖ := by
    grw [← root ⟨z, inside hz⟩, doubling ⟨z, inside hz⟩ (mem_ball'.1 hz).le, mul_pow, root]
  obtain ⟨I, le⟩ := curvature y y.2
  set W := ‖wronskianAt (fun l z ↦ u z (I l)) y‖
  have cauchy : W ≤ K * (‖u y‖ / d) ^ (N + 1) := calc
    W ≤ (N + 1).factorial * (2 ^ m * ‖u y‖ * (1 + d⁻¹)) ^ (N + 1) :=
        norm_wronskianAt_le pos (fun l ↦ (differentiableOn_pi.1 hu (I l)).mono inside)
          fun l z hz ↦ (norm_le_pi_norm ..).trans (bounded z hz)
    _ = (N + 1).factorial * (2 ^ m * (d + 1) * (‖u y‖ / d)) ^ (N + 1) := by field_simp
    _ ≤ _ := by grw [mul_pow, ← mul_assoc, show d + 1 ≤ ε + 1 by linarith]
  refine le_of_mul_le_mul_right (a := (‖u y‖ / d) ^ m) ?_ (by positivity)
  calc d ^ m * ‖u y‖ * (‖u y‖ / d) ^ m
      = ‖u y‖ ^ (m + 1) := by simp [div_pow, pow_succ, field]
    _ ≤ |C| * (K * (‖u y‖ / d) ^ (N + 1)) ^ w := by grw [le, le_abs_self C, cauchy]
    _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc]
theorem exists_norm_apply_le_of_mul_pow_le_wronskianAt (N : ℕ) {w : ℕ} {R : ℝ} (hw : 0 < w)
    (hR : 0 < R) (C : ℝ) : ∃ B ≥ 0, ∀ {ι : Type} [Fintype ι] {x : (Fin N → ℂ) → ι → ℂ} {z i},
    AnalyticOnNhd ℂ x (closedBall z R) →
    (∀ y ∈ closedBall z R, ∃ I : _ → ι,
      ‖x y i‖ * ‖x y‖ ^ ((N + 1) * w + 1) ≤ C * ‖wronskianAt (fun l z ↦ x z (I l)) y‖ ^ w) →
    ‖x z i‖ ≤ B := by
  obtain ⟨B, schwarz⟩ := exists_norm_le_of_pow_le_wronskianAt N hw hR C
  refine ⟨√B, B.sqrt_nonneg, fun {ι _ x z i} hx curvature ↦ Real.le_sqrt_of_sq_le ?_⟩
  let u (y) := x y i • x y
  suffices ‖u z‖ ≤ B from le_trans (by simpa [u, sq] using norm_le_pi_norm (u z) i) this
  have coord := analyticOnNhd_pi_iff.1 hx
  refine schwarz ((coord i).smul hx).differentiableOn fun y hy ↦ (curvature y hy).imp fun I le ↦ ?_
  set m := (N + 1) * w
  set W := wronskianAt (fun l z ↦ x z (I l)) y
  have wronskian : wronskianAt (fun l z ↦ u z (I l)) y = x y i ^ (N + 1) * W :=
    wronskianAt_mul (coord i y hy) fun l ↦ coord _ y hy
  calc ‖u y‖ ^ (m + 1) = ‖x y i‖ ^ m * (‖x y i‖ * ‖x y‖ ^ (m + 1)) := by
        rw [norm_smul]
        ring
    _ ≤ ‖x y i‖ ^ m * (C * ‖W‖ ^ w) := by gcongr
    _ = C * ‖wronskianAt (fun l z ↦ u z (I l)) y‖ ^ w := by
        rw [wronskian, norm_mul, norm_pow]
        ring
end

-- Lib.Complex.HermitianNorm
section
open scoped Matrix ContDiff
section
namespace SeveralVariables
end SeveralVariables
open SeveralVariables
variable {ι : Type*} [Fintype ι] {y : ι → ℂ} {n : ℕ∞ω}
noncomputable def SeveralVariables.normSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2
noncomputable def SeveralVariables.logNorm (v : ι → ℂ) : ℝ := Real.log (normSq v) / 2
theorem SeveralVariables.normSq_nonneg (v : ι → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem SeveralVariables.normSq_pos : 0 < normSq y ↔ y ≠ 0 := by
  simp [normSq, Finset.sum_pos_iff_of_nonneg, sq_pos_iff, Function.ne_iff]
theorem SeveralVariables.normSq_eq_norm_toLp (v : ι → ℂ) :
    normSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [normSq, EuclideanSpace.norm_sq_eq]
theorem SeveralVariables.ofReal_normSq (v : ι → ℂ) : (normSq v : ℂ) = star v ⬝ᵥ v := by
  simp [normSq, dotProduct, Complex.conj_mul']
theorem SeveralVariables.normSq_smul (c : ℂ) (v : ι → ℂ) : normSq (c • v) = ‖c‖ ^ 2 * normSq v := by
  simp [normSq, mul_pow, Finset.mul_sum]
theorem SeveralVariables.normSq_add (v w : ι → ℂ) : normSq (v + w) = normSq v + 2 * (star v ⬝ᵥ w).re + normSq w := by
  simpa [normSq_eq_norm_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using
    norm_add_sq (𝕜 := ℂ) (WithLp.toLp 2 v) (WithLp.toLp 2 w)
theorem SeveralVariables.norm_sq_le_normSq (v : ι → ℂ) : ‖v‖ ^ 2 ≤ normSq v := by
  grw [normSq_eq_norm_toLp,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (WithLp.toLp 2 v))]
theorem SeveralVariables.normSq_le_card_mul (v : ι → ℂ) : normSq v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  grw [normSq, norm_le_pi_norm]
  simp
theorem SeveralVariables.normSq_mulVec_eq_re (S : Matrix ι ι ℂ) (v) :
    normSq (S *ᵥ v) = (star v ⬝ᵥ (star S * S) *ᵥ v).re := by
  rw [← Complex.ofReal_re (normSq _), ofReal_normSq, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]
theorem SeveralVariables.normSq_mulVec [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v) :
    normSq (U.mulVec v) = normSq v := by
  simp [normSq_mulVec_eq_re, hU.1, ← ofReal_normSq]
theorem SeveralVariables.sum_normSq_unitary_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (A : Matrix κ ι ℂ) :
    ∑ a, normSq ((U * A) a) = ∑ a, normSq (A a) :=
  calc _ = ∑ j, normSq (U.mulVec (A · j)) := Finset.sum_comm
    _ = ∑ j, normSq (A · j) := by simp only [normSq_mulVec hU]
    _ = _ := Finset.sum_comm
theorem SeveralVariables.contDiff_normSq : ContDiff ℝ n (normSq (ι := ι)) :=
  ContDiff.sum fun i _ ↦ ContDiff.norm_sq ℂ (by fun_prop)
theorem SeveralVariables.continuous_normSq : Continuous (normSq (ι := ι)) :=
  (contDiff_normSq (n := 0)).continuous
theorem SeveralVariables.contDiffAt_logNorm (hy : y ≠ 0) : ContDiffAt ℝ n logNorm y :=
  (contDiff_normSq.contDiffAt.log (normSq_pos.2 hy).ne').div_const 2
theorem SeveralVariables.logNorm_smul {t : ℂ} (ht : t ≠ 0) (hy : y ≠ 0) :
    logNorm (t • y) = Real.log ‖t‖ + logNorm y := by
  simp [logNorm, normSq_smul, Real.log_mul, ht, (normSq_pos.2 hy).ne', add_div]
open Complex ComplexConjugate in
theorem QuadraticForm.exists_hermitian {Q : QuadraticForm ℝ (ι → ℂ)}
    (hQ : ∀ v, Q (I • v) = Q v) : ∃ H : (ι → ℂ) →L[ℝ] _ →L[ℂ] ℂ,
      (∀ u v, H u v = conj (H v u)) ∧ ∀ v, (H v v).re = Q v := by
  let S := Q.associated.toContinuousBilinearMap
  have symm : ∀ u v, S u v = S v u := QuadraticMap.associated_isSymm ℝ Q
  have invariant (u v) : S (I • u) (I • v) = S u v := by
    simp [S, QuadraticMap.associated_apply, ← smul_add, hQ]
  have rotate (u v) : S (I • u) v = -S u (I • v) := by simp [← invariant u, smul_smul]
  let H := (StrongDual.extendRCLikeL (𝕜 := ℂ)).toContinuousLinearMap ∘L S
  have H_eq (u v) : H u v = S u v - I * S u (I • v) := rfl
  exact ⟨H, fun u v ↦ by simp [H_eq, symm v, rotate, sub_eq_add_neg],
    fun v ↦ by simp [H_eq, S, Q.associated_eq_self_apply ℝ]⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ι → ℂ} {z : E}
theorem AnalyticAt.contDiffAt_normSq (hf : AnalyticAt ℂ f z) :
    ContDiffAt ℝ n (normSq <| f ·) z :=
  contDiff_normSq.contDiffAt.comp z (hf.contDiffAt.restrict_scalars ℝ)
theorem SeveralVariables.leviFormDiag_normSq (hf : AnalyticAt ℂ f z) (v : E) :
    leviFormDiag (normSq <| f ·) z v = normSq (fderiv ℂ f z v) := by
  let L := (EuclideanSpace.equiv ι ℂ).symm
  simpa [normSq_eq_norm_toLp, L.comp_fderiv] using!
    leviFormDiag_norm_sq ((L.analyticAt _).comp hf) v
theorem SeveralVariables.leviFormDiag_normSq_sub (z x v : ι → ℂ) :
    leviFormDiag (fun y ↦ normSq (y - z)) x v = normSq v := by
  simpa [fderiv_sub_const] using leviFormDiag_normSq (f := (· - z)) (by fun_prop) v
end
end

-- New.ModP.DigitProfile.Integral
section
open MeasureTheory Set
open scoped NNReal
noncomputable section
section
namespace ModP
end ModP
open ModP
def ModP.logInner (a b : DigitProfile) : ℝ := ∫ μ, ∑' i, (a i μ * b i μ : ℝ) ∂Real.mulHaar
def ModP.logMass (a : DigitProfile) : ℝ := logInner a 1
def ModP.lebesgueWeight (a : DigitProfile) : ℝ := ∫ μ in Ioi 0, ∑' i, (a i μ : ℝ)
section
namespace ModP.DigitProfile
end ModP.DigitProfile
open ModP.DigitProfile
variable {a b : DigitProfile} {n j : ℕ} {lo hi : ℝ}
theorem ModP.DigitProfile.logInner_comm (a b : DigitProfile) : logInner a b = logInner b a := by
  simp only [logInner, mul_comm]
theorem ModP.DigitProfile.logInner_smul_right (a b : DigitProfile) (c : ℝ≥0) :
    logInner a (c • b) = c * logInner a b := by
  simp [logInner, ← integral_const_mul, ← tsum_mul_left, mul_left_comm]
theorem ModP.DigitProfile.logInner_eq_lebesgueWeight (h : ∀ j μ, a j μ ≠ 0 → (b j μ : ℝ) = μ) :
    logInner a b = lebesgueWeight a := by
  have mul_eq (j μ) : (a j μ * b j μ : ℝ) = a j μ * μ := by
    by_cases zero : a j μ = 0 <;> simp [zero, h j μ]
  simp only [logInner, mul_eq, tsum_mul_right, Real.integral_mulHaar]
  exact setIntegral_congr_fun measurableSet_Ioi fun μ pos => mul_div_cancel_right₀ _ (ne_of_gt pos)
theorem ModP.DigitProfile.IsSupportedIn.ramp_eq (h : a.IsSupportedIn (window n lo hi)) (pos : 0 < lo) (j μ)
    (ne : a j μ ≠ 0) :
    (Profile.ramp hi.toNNReal μ : ℝ) = μ := by
  obtain ⟨-, lt, le⟩ := h.mem_box ne
  simp [Profile.ramp, le, (pos.trans lt).le]
theorem ModP.DigitProfile.logInner_onLowDigits (j : ℕ) (γ : Profile) (b : DigitProfile) :
    logInner (onLowDigits j γ) b = ∫ μ, γ μ * ∑ i ∈ .range j, (b i μ : ℝ) ∂Real.mulHaar := by
  refine integral_congr_ae (.of_forall fun μ => (tsum_eq_sum (s := .range j) ?_).trans ?_)
  · simp +contextual [not_lt.2]
  · simp +contextual [Finset.mul_sum, Finset.sum_congr rfl]
theorem ModP.DigitProfile.logMass_window (hlo : 0 < lo) (hhi : lo ≤ hi) :
    logMass (window j lo hi) = j * Real.log (hi / lo) := by
  simp [logMass, window, logInner_onLowDigits, integral_mul_const, integral_indicator, Measure.real,
    Real.mulHaar_Ioc hlo (hlo.trans_le hhi), Real.log_nonneg ((one_le_div hlo).2 hhi),
    mul_comm (j : ℝ)]
section Stack
variable {p r : ℕ} {f : ℝ → ℕ}
theorem ModP.DigitProfile.tsum_ofCount (hf : Measurable f) (μ : ℝ) : ∑' i, (ofCount f hf i μ : ℝ) = f μ := by
  rw [tsum_eq_sum (s := .range (f μ)) (by simp [ofCount_apply])]
  simp +contextual [ofCount_apply, apply_ite NNReal.toReal, Finset.filter_true_of_mem]
theorem FiltrationCone.IsPeriodSum.logMass_eq (h : FiltrationCone.IsPeriodSum p r a) :
    logMass a = r * Real.log p := by
  obtain @⟨_, s, t, prime, pos⟩ := h
  have measure (i) : Real.mulHaar (Ioc (t i) (p * t i)) = .ofReal (Real.log p) := by
    rw [Real.mulHaar_Ioc (pos i) (by positivity [pos i, prime.pos]),
      mul_div_cancel_right₀ _ (pos i).ne']
  calc _ = ∫ μ, ∑ i ∈ s, (Ioc (t i) (p * t i)).indicator (fun _ => (1 : ℝ)) μ ∂Real.mulHaar := by
        simp [logMass, logInner, tsum_ofCount, indicator_apply]
    _ = _ := by
        rw [integral_finsetSum _ fun i _ =>
          (integrableOn_const (by simp [measure])).integrable_indicator measurableSet_Ioc]
        simp [Measure.real, measure, Real.log_natCast_nonneg]
end Stack
theorem ModP.DigitProfile.IsSupportedIn.logInner_eq_setIntegral (h : a.IsSupportedIn (window n lo hi))
    (b : DigitProfile) :
    logInner a b = ∫ μ in Ioc lo hi, ∑ i ∈ .range n, (a i μ * b i μ : ℝ) ∂Real.mulHaar := by
  have zero (μ) (off : μ ∉ Ioc lo hi) (i) : a i μ = 0 := by_contra fun ne => off (h.mem_box ne).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by simp +contextual [zero, -mem_Ioc])]
  exact integral_congr_ae (.of_forall fun μ =>
    tsum_eq_sum (by simp +contextual [h.apply_eq_zero_of_le]))
theorem ModP.DigitProfile.IsSupportedIn.logInner_eq_sum (h : a.IsSupportedIn (window n lo hi))
    [IsFiniteMeasure (Real.mulHaar.restrict (Ioc lo hi))] (b : DigitProfile) :
    logInner a b = ∑ i ∈ .range n, ∫ μ in Ioc lo hi, (a i μ * b i μ : ℝ) ∂Real.mulHaar := by
  rw [h.logInner_eq_setIntegral, integral_finsetSum _ fun i _ => (a i).integrable_mul _ _]
end
end
namespace FiltrationCone
open ModP DigitProfile
variable {κ : Type} [Fintype κ] {a b v : κ → DigitProfile}
def profileInner (a b : κ → DigitProfile) : ℝ := ∑ k, logInner (a k) (b k)
abbrev profileNorm (a : κ → DigitProfile) : ℝ := √(profileInner a a)
def profileMass (a : κ → DigitProfile) : ℝ := ∑ k, logMass (a k)
theorem profileInner_comm (a b : κ → DigitProfile) : profileInner a b = profileInner b a :=
  Finset.sum_congr rfl fun k _ => logInner_comm (a k) (b k)
theorem profileInner_nonneg (a b : κ → DigitProfile) : 0 ≤ profileInner a b := by
  unfold profileInner logInner
  positivity
@[simp] theorem profileInner_zero_left : profileInner 0 a = 0 := by simp [profileInner, logInner]
@[simp] theorem profileInner_zero_right : profileInner a 0 = 0 := by simp [profileInner, logInner]
theorem profileNorm_sq : profileNorm a ^ 2 = profileInner a a :=
  Real.sq_sqrt (profileInner_nonneg a a)
theorem exists_profileInner_eq (ha : IsCompactlySupported a) : ∃ L : (κ → ℕ → Profile) →+o ℝ,
    ∀ c ≤ a, ∀ b, profileInner c b = L fun k i => c k i * b k i :=
  let @IsCompactlySupported.mk _ _ n lo hi pos inside := ha
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc pos hi
  ⟨{ toFun γ := ∑ k, ∑ i ∈ .range n, ∫ μ in Ioc lo hi, (γ k i μ : ℝ) ∂Real.mulHaar
     map_zero' := by simp
     map_add' := by simp [integral_add, Profile.integrable, Finset.sum_add_distrib]
     monotone' _ _ le := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      integral_mono (Profile.integrable ..) (Profile.integrable ..) (le k i) },
    fun _ le b => Finset.sum_congr rfl fun k _ => ((inside k).of_le (le k)).logInner_eq_sum (b k)⟩
theorem profileInner_add_right (ha : IsCompactlySupported a) :
    profileInner a (b + v) = profileInner a b + profileInner a v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  simp [eq _ le_rfl, mul_add, ← map_add, Pi.add_def]
theorem profileInner_add_left (h : IsCompactlySupported (a + b)) :
    profileInner (a + b) v = profileInner a v + profileInner b v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq h
  rw [eq _ le_rfl, eq a (by simp), eq b (by simp), ← map_add]
  simp [add_mul, Pi.add_def]
theorem profileInner_sum_left {ι : Type*} {S : Finset ι} {a : ι → κ → DigitProfile}
    (h : IsCompactlySupported (∑ i ∈ S, a i)) :
    profileInner (∑ i ∈ S, a i) b = ∑ i ∈ S, profileInner (a i) b := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S _ ih =>
    simp only [Finset.sum_cons] at h ⊢
    rw [profileInner_add_left h, ih (h.of_le (by simp))]
theorem profileInner_smul_right {c : ℝ≥0} : profileInner a (c • b) = c * profileInner a b := by
  simp [profileInner, logInner_smul_right, Finset.mul_sum]
theorem profileInner_smul_left {c : ℝ≥0} : profileInner (c • a) b = c * profileInner a b := by
  rw [profileInner_comm, profileInner_smul_right, profileInner_comm]
theorem profileInner_smul_smul {c : ℝ≥0} :
    profileInner (c • a) (c • b) = c ^ 2 * profileInner a b := by
  rw [profileInner_smul_left, profileInner_smul_right, sq, mul_assoc]
theorem profileNorm_smul {c : ℝ≥0} : profileNorm (c • a) = c * profileNorm a := by
  simp [profileNorm, profileInner_smul_smul]
theorem profileInner_one_right : profileInner a 1 = profileMass a := rfl
@[simp] theorem profileInner_sumElim {κ' : Type} [Fintype κ'] (a' b' : κ' → DigitProfile) :
    profileInner (Sum.elim a a') (Sum.elim b b') = profileInner a b + profileInner a' b' :=
  Fintype.sum_sum_type _
theorem profileInner_mono {a' : κ → DigitProfile} (ha : IsCompactlySupported a)
    (le : a' ≤ a) (le' : b ≤ v) : profileInner a' b ≤ profileInner a v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  rw [eq a' le, eq a le_rfl]
  exact L.monotone' fun k j μ => mul_le_mul' (le k j μ) (le' k j μ)
theorem profileInner_self_le_of_le_smul {s : ℝ≥0} (hv : IsCompactlySupported v)
    (le : a ≤ s • v) : profileInner a a ≤ s ^ 2 * profileInner v v :=
  (profileInner_mono (hv.smul s) le le).trans_eq profileInner_smul_smul
theorem profileInner_sub_le_sub {c : κ → DigitProfile} (ha : IsCompactlySupported a)
    (hc : c ≤ a) (le : ∀ k j μ, a k j μ ≠ c k j μ → b k j μ ≤ v k j μ) :
    profileInner a b - profileInner c b ≤ profileInner a v - profileInner c v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  simp only [eq _ le_rfl, eq _ hc, sub_le_sub_iff, ← map_add]
  refine L.monotone' fun k j μ => ?_
  obtain same | ne := eq_or_ne (a k j μ) (c k j μ)
  · simp [same, add_comm]
  · simpa [add_comm] using mul_add_mul_le_mul_add_mul (hc k j μ) (le k j μ ne)
theorem profileInner_le_profileInner_of_le_on_support (ha : IsCompactlySupported a)
    (le : ∀ k j μ, a k j μ ≠ 0 → b k j μ ≤ v k j μ) :
    profileInner a b ≤ profileInner a v := by
  simpa using profileInner_sub_le_sub ha zero_le le
open Filter Topology in
theorem tendsto_profileInner {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {a' b' : ι → κ → DigitProfile} (hv : IsCompactlySupported v)
    (a_le : a ≤ v) (le : ∀ n, a' n ≤ v) (le' : ∀ n, b' n ≤ v)
    (lim : ∀ᵐ μ, ∀ k i, Tendsto (a' · k i μ) l (𝓝 (a k i μ)))
    (lim' : ∀ᵐ μ, ∀ k i, Tendsto (b' · k i μ) l (𝓝 (b k i μ))) :
    Tendsto (fun n => profileInner (a' n) (b' n)) l (𝓝 (profileInner a b)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  obtain @⟨n, lo, hi, pos, inside⟩ := hv
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc pos hi
  have dominated (i n μ) : ‖(a' n k i μ * b' n k i μ : ℝ)‖ ≤ v k i μ * v k i μ := by
    simpa using mod_cast mul_le_mul' (le n k i μ) (le' n k i μ)
  have limit (i) : ∀ᵐ μ ∂Real.mulHaar,
      Tendsto (fun n => (a' n k i μ * b' n k i μ : ℝ)) l (𝓝 (a k i μ * b k i μ)) := by
    filter_upwards [Real.mulHaar_absolutelyContinuous.ae_le (lim.and lim')] with μ ⟨left, right⟩
    exact_mod_cast (left k i).mul (right k i)
  simp only [((inside k).of_le (le _ k)).logInner_eq_sum,
    ((inside k).of_le (a_le k)).logInner_eq_sum]
  exact tendsto_finsetSum _ fun i _ => tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (Profile.integrable_mul (Real.mulHaar.restrict (Ioc lo hi))
      (a' n k i) (b' n k i)).aestronglyMeasurable) (.of_forall fun n => .of_forall (dominated i n))
    (Profile.integrable_mul ..) (ae_restrict_of_ae (limit i))
theorem profileInner_congr (h : ∀ k j μ, a k j μ ≠ 0 → b k j μ = v k j μ) :
    profileInner a b = profileInner a v := by
  have mul_eq (k j μ) : (a k j μ * b k j μ : ℝ) = a k j μ * v k j μ := by
    by_cases zero : a k j μ = 0 <;> simp [zero, h k j μ]
  simp only [profileInner, logInner, mul_eq]
theorem profileInner_eq_profileMass (h : ∀ k, (a k).IsSupportedIn (b k)) :
    profileInner a b = profileMass a :=
  profileInner_congr h
theorem IsPeriodSum.profileInner_self_le {p r θ} {s : ℝ≥0} (h : IsPeriodSum p r θ)
    (le : a ≤ s • fun _ => θ) :
    profileInner a a ≤ s ^ 2 * (Fintype.card κ * (r * Real.log p)) := by
  simpa [profileInner_eq_profileMass fun _ => h.eq_one, profileMass, h.logMass_eq] using
    profileInner_self_le_of_le_smul (isCompactlySupported_of_isPeriodSum fun _ => h) le
end FiltrationCone
end
end

-- Lib.LinearAlgebra.Spectrum.Integer
section
theorem Matrix.exists_forall_eq_conjDiagonal_intCast {K ι τ : Type} [Field K]
    [Fintype ι] [DecidableEq ι] {S : Set ℤ} {A : τ → Matrix ι ι K}
    (commute : ∀ t t', Commute (A t) (A t')) (integer : ∀ t, (A t).IsDiagonalizable ((↑) '' S)) :
    ∃ (P : GL ι K) (w : ι → τ → ℤ), (∀ i t, w i t ∈ S) ∧ ∀ t, A t = conjDiagonal P (w · t) := by
  obtain ⟨P, d, eq⟩ := exists_forall_eq_conjDiagonal_of_commute integer commute
  choose w mem w_eq using fun i t ↦ (integer t).spectrum_subset (a := d t i) (by simp [eq])
  exact ⟨P, w, mem, by simpa only [w_eq] using eq⟩
end

-- Lib.Padic.Exponential.Matrix
section
open Filter Matrix NormedSpace Topology
open scoped Nat
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {g A : Matrix ι ι ℚ_[l]}
open scoped Norms.Elementwise in
theorem Matrix.norm_sub_one_lt_one_div {g : GL ι ℚ_[l]}
    (hg : g ∈ padicCongruenceSubgroup l (l ^ 2)) : ‖g.1 - 1‖ < 1 / l :=
  (matrixNorm_padicAbs.ge.trans hg.2).trans_lt (by simpa using Padic.inv_sq_lt_one_div)
theorem Matrix.exp_mem_subalgebra {S : Subalgebra ℚ_[l] (Matrix ι ι ℚ_[l])} (mem : A ∈ S) :
    exp A ∈ S :=
  exp_mem (R := ℚ_[l]) (s := S) S.toSubmodule.isClosed_of_finiteDimensional mem
namespace HasPadicLog
variable (hg : HasPadicLog l g A)
include hg
theorem mem_adjoin : A ∈ Algebra.adjoin ℚ_[l] {g} :=
  hg.mem_subalgebra (Algebra.adjoin ℚ_[l] {g}).toSubmodule.isClosed_of_finiteDimensional
    (Algebra.self_mem_adjoin_singleton _ g)
theorem mem_adjoin_pow {m : ℕ} (pos : 0 < m) : A ∈ Algebra.adjoin ℚ_[l] {g ^ m} := by
  simpa [← Nat.cast_smul_eq_nsmul ℚ_[l], pos.ne'] using
    Subalgebra.smul_mem _ (hg.pow m).mem_adjoin (m : ℚ_[l])⁻¹
open scoped Norms.Elementwise in
theorem self_mem_adjoin (small : ‖g - 1‖ < 1 / l) : g ∈ Algebra.adjoin ℚ_[l] {A} := by
  rw [← (Padic.exp_eq_of_hasPadicLog small hg).2]
  exact exp_mem_subalgebra (Algebra.self_mem_adjoin_singleton _ A)
open scoped Norms.Elementwise in
theorem exists_pow_mem_adjoin : ∃ m > 0, g ^ m ∈ Algebra.adjoin ℚ_[l] {A} := by
  obtain ⟨m, pos, -, exp_eq : exp (m • A) = g ^ m⟩ := hg.exists_exp_nsmul_eq
  refine ⟨m, pos, ?_⟩
  rw [← exp_eq]
  exact exp_mem_subalgebra (nsmul_mem (Algebra.self_mem_adjoin_singleton _ A) m)
end HasPadicLog
end

-- Lib.Birational.Dimension
section
open IntermediateField
section
namespace FunctionField
end FunctionField
open FunctionField
section
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
class FunctionField.HasDimension (n : outParam ℕ) : Prop extends Algebra.EssFiniteType k K where
  trdeg_eq : Algebra.trdeg k K = n
variable {k K} {n : ℕ}
variable (k K) in
theorem FunctionField.exists_hasDimension [Algebra.EssFiniteType k K] : ∃ n, HasDimension k K n := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)
  exact ⟨n, ⟨hn⟩⟩
variable (k K) in
theorem FunctionField.HasDimension.exists_isTranscendenceBasis [HasDimension k K n] :
    ∃ t : Fin n → K, IsTranscendenceBasis k t :=
  exists_isTranscendenceBasis_of_trdeg_eq HasDimension.trdeg_eq
theorem IsTranscendenceBasis.hasDimension {z : Fin n → K} (hz : IsTranscendenceBasis k z)
    (fg : Algebra.EssFiniteType k K) : HasDimension k K n :=
  ⟨by simpa using hz.lift_cardinalMk_eq_trdeg.symm⟩
variable (K) in
theorem FunctionField.HasDimension.of_finite [HasDimension k K n] (E : Type*) [Field E] [Algebra K E]
    [Algebra k E] [IsScalarTower k K E] [FiniteDimensional K E] : HasDimension k E n :=
  have ⟨_, ht⟩ := exists_isTranscendenceBasis k K
  ht.algebraMap_comp.hasDimension (.comp k K E)
variable (k K) in
theorem FunctionField.HasDimension.finite [HasDimension k K 0] : Module.Finite k K :=
  have : Algebra.IsAlgebraic k K := trdeg_eq_zero_iff.1 (by simpa using trdeg_eq (k := k) (K := K))
  Algebra.finite_of_essFiniteType_of_isAlgebraic
end
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
theorem AlgebraicIndependent.hasDimension_adjoin {r N : ℕ} [HasDimension k K N]
    {u : Fin r → K} (indep : AlgebraicIndependent k u) (sum : n + r = N) :
    HasDimension (adjoin k (Set.range u)) K n where
  __ := Algebra.EssFiniteType.of_comp k _ K
  trdeg_eq := by
    have tower : Algebra.trdeg (adjoin k (Set.range u)) K + r = n + r := by
      simpa [HasDimension.trdeg_eq, ← sum] using indep.trdeg_adjoin_add_card
    exact Cardinal.eq_of_add_eq_add_right tower Cardinal.natCast_lt_aleph0
theorem Transcendental.hasDimension {r : ℕ} [HasDimension k K (r + 1)] {y : K}
    (hy : Transcendental k y) : HasDimension k⟮y⟯ K r := by
  rw [← Matrix.range_cons_empty y ![]]
  exact (algebraicIndependent_iff_transcendental.2 hy).hasDimension_adjoin rfl
end
end
