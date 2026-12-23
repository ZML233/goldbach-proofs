import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Derivation.Basic
section
open MvPolynomial
section
namespace Derivation
end Derivation
open Derivation
section Semiring
variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
def Derivation.jacobian {ι κ : Type*} (D : κ → Derivation R A A) (f : ι → A) : Matrix ι κ A :=
  .of fun i j ↦ D j (f i)
@[simp] theorem Derivation.jacobian_apply {ι κ : Type*} (D : κ → Derivation R A A) (f : ι → A) (i j) :
    jacobian D f i j = D j (f i) := rfl
theorem Derivation.matrix_map_mul {l m o : Type*} [Fintype m] (δ : Derivation R A A) (M : Matrix l m A)
    (N : Matrix m o A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem Derivation.comp_mulVec {l m : Type*} [Fintype m] (δ : Derivation R A A)
    (M : Matrix l m A) (x : m → A) :
    δ ∘ M.mulVec x = (M.map δ).mulVec x + M.mulVec (δ ∘ x) :=
  (have eqStep1 := δ.matrix_map_mul M (.replicateCol Unit x); congr((($eqStep1)).col ()))
theorem Derivation.apply_mem_of_smul_mem [AddCommMonoid M] [Module A M] [Module R M] {σ S : Type*}
    [SetLike σ M] [AddSubmonoidClass σ M] [CommSemiring S] [Algebra S A] (D : Derivation R A M)
    {s : Set A} {a : A} {N : σ} (ha : a ∈ Algebra.adjoin S s)
    (stable : ∀ x ∈ Algebra.adjoin S s, ∀ m ∈ N, x • m ∈ N) (generators : ∀ x ∈ s, D x ∈ N)
    (scalars : ∀ c, D (algebraMap S A c) ∈ N := by simp) : D a ∈ N := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact generators x hx
  | algebraMap c => exact scalars c
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul x y x_mem y_mem hx hy =>
    rw [D.leibniz]
    exact add_mem (stable x x_mem _ hy) (stable y y_mem _ hx)
end Semiring
variable {R A B M ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M]
theorem Derivation.leibniz_finsetProd [DecidableEq ι] (D : Derivation R A M) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have others (i) (hi : i ∈ s) :
        ∏ j ∈ (insert a s).erase i, f j = f a * ∏ j ∈ s.erase i, f j := by
      rw [Finset.erase_insert_of_ne (by grind), Finset.prod_insert (by simp [ha])]
    simp +contextual [ha, ih, others, Finset.smul_sum, mul_smul, add_comm]
theorem Derivation.apply_det [Fintype ι] [DecidableEq ι] (D : Derivation R A A) (N : Matrix ι ι A) :
    D N.det = (N.adjugate * N.map D).trace := by
  have term (σ : Equiv.Perm ι) (j b) :
      ∏ l, N.updateCol j b (σ l) l = (∏ l ∈ Finset.univ.erase j, N (σ l) l) * b (σ j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self,
      Finset.prod_congr rfl fun l hl ↦ Matrix.updateCol_ne (Finset.ne_of_mem_erase hl)]
  calc D N.det = ∑ j, (N.updateCol j fun i ↦ D (N i j)).det := by
        simp only [Matrix.det_apply, term, Finset.sum_comm (γ := ι)]
        simp [Units.smul_def, D.leibniz_finsetProd, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun j _ ↦ congrFun (N.cramer_eq_adjugate_mulVec _) j
section Logarithmic
variable {K : Type*} [Field K] [Algebra R K] (D : Derivation R K K) {a b : K}
theorem Derivation.mul_apply_div (a : K) : a * (D a / a) = D a :=
  mul_div_cancel_of_imp' (by simp +contextual)
theorem Derivation.logDeriv_div (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  simp [D.leibniz_div, field]
theorem Derivation.logDeriv_zpow (a : K) (n : ℤ) : D (a ^ n) / a ^ n = n * (D a / a) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp [D.leibniz_zpow]
  · simp [D.leibniz_zpow, zpow_sub_one₀ ne, field]
theorem Derivation.apply_pow_eq_zero_iff [CharZero K] {n : ℕ} (hn : n ≠ 0) : D (a ^ n) = 0 ↔ D a = 0 := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [*]
theorem Derivation.logDeriv_inv (a : K) : D a⁻¹ / a⁻¹ = -(D a / a) := by
  simpa using D.logDeriv_zpow a (-1)
end Logarithmic
section Graph
variable (T : Type*) [CommRing T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [Module T M]
  [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [IsScalarTower R T M] [IsScalarTower A T M]
def Derivation.toTrivSqZeroExt (D : Derivation R A M) : A →ₐ[R] TrivSqZeroExt T M :=
  .ofLinearMap ((IsScalarTower.toAlgHom R A T).toLinearMap.prod D)
    (TrivSqZeroExt.ext (map_one (algebraMap A T)) D.map_one_eq_zero) fun a b ↦
      TrivSqZeroExt.ext (map_mul (algebraMap A T) ..) <| (D.leibniz a b).trans <| by
        rw [← algebraMap_smul T a, ← algebraMap_smul T b, ← op_smul_eq_smul (algebraMap A T b)]
        rfl
@[simp] theorem Derivation.toTrivSqZeroExt_apply (D : Derivation R A M) (a : A) :
    D.toTrivSqZeroExt T a = .inl (algebraMap A T a) + .inr (D a) :=
  (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm
end Graph
theorem MvPolynomial.eq_sum_pderiv_smul [Fintype ι] [CommRing B]
    (ψ : MvPolynomial ι B →+* A) {δ : MvPolynomial ι B → M} {a : ι → M}
    (const : ∀ c, δ (C c) = 0) (var : ∀ i, δ (X i) = a i) (add : ∀ f g, δ (f + g) = δ f + δ g)
    (mul : ∀ f g, δ (f * g) = ψ f • δ g + ψ g • δ f) (f) : δ f = ∑ i, ψ (pderiv i f) • a i := by
  classical
  induction f using MvPolynomial.induction_on <;>
    simp [*, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul,
      Pi.single_apply, apply_ite]
theorem Derivation.map_aeval_eq_sum_pderiv [Fintype ι] (D : Derivation R A M) (x : ι → A)
    (P : MvPolynomial ι R) : D (aeval x P) = ∑ i, aeval x (pderiv i P) • D (x i) := by
  apply eq_sum_pderiv_smul (aeval x).toRingHom (δ := (D <| aeval x ·)) <;> simp
open Polynomial in
theorem Polynomial.exists_aeval_derivative_ne_zero [IsDomain A] [CharZero A]
    [FaithfulSMul R A] {x : A} {p : R[X]} (ne : p ≠ 0) (root : p.aeval x = 0) :
    ∃ q ∈ Set.range (derivative^[·] p), q.aeval x = 0 ∧ q.derivative.aeval x ≠ 0 := by
  by_contra! multiple
  have vanish (m) : (derivative^[m] p).aeval x = 0 := by
    induction m with
    | zero => exact root
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact multiple _ ⟨m, rfl⟩ ih
  rw [← Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R A)] at ne
  refine (lt_rootMultiplicity_of_isRoot_iterate_derivative (t := x) ne fun m _ ↦ ?_).false
  simpa [iterate_derivative_map] using vanish m
theorem Derivation.apply_mem_of_mem_span [CommRing B] [Algebra A B] [Module R B] (D : Derivation R A B)
    {s : Set A} {J : Ideal B} (subset : s ⊆ J.comap (algebraMap A B)) (apply_mem : ∀ x ∈ s, D x ∈ J)
    {x : A} (hx : x ∈ Ideal.span s) : D x ∈ J := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact apply_mem x hx
  | zero => simp
  | add x y _ _ hx hy => simpa using J.add_mem hx hy
  | smul a x mem hx =>
    rw [smul_eq_mul, D.leibniz, Algebra.smul_def, Algebra.smul_def]
    exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_right _ (Ideal.span_le.2 subset mem))
theorem Derivation.apply_mem_pow_mul {S : Type*} [CommSemiring S] [Algebra S A] (D : Derivation R A A)
    {I J : Submodule S A} (hD : ∀ a ∈ I, D a ∈ J) (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    D a ∈ I ^ n * J := by
  induction n generalizing a with
  | zero => simpa using hD a (by simpa using ha)
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun x y hx hy ↦ ?_
    · rw [D.leibniz]
      refine add_mem (Submodule.mul_mem_mul hx (hD y hy)) ?_
      rw [pow_succ', mul_assoc]
      exact Submodule.mul_mem_mul hy (ih hx)
    · simpa using add_mem hx hy
theorem Derivation.apply_mem_pow (D : Derivation R A A) (I : Ideal A) (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    D a ∈ I ^ n := by
  simpa using D.apply_mem_pow_mul (J := ⊤) (by simp) n ha
theorem Derivation.apply_mem_of_mem_adjoin (D : Derivation R A A) {B : Subalgebra R A} {G : Set A}
    (hGB : G ⊆ B) (hD : ∀ g ∈ G, D g ∈ B) {a : A} (ha : a ∈ Algebra.adjoin R G) : D a ∈ B :=
  D.apply_mem_of_smul_mem ha (fun _ hx _ hm ↦ mul_mem (Algebra.adjoin_le hGB hx) hm) hD
theorem Derivation.pow_mul_apply_mem (δ : Derivation R A A) {S : Subalgebra R A} {u x : A} {r : ℕ}
    (hu : u ∈ S) (keeps : ∀ x ∈ S, u * δ x ∈ S) (pole : u ^ r * x ∈ S) :
    u ^ (r + 2) * δ x ∈ S := by
  have leibniz : u ^ (r + 2) * δ x = u * (u * δ (u ^ r * x)) - r • (u ^ r * x * (u * δ u)) := by
    cases r <;> simp [Derivation.leibniz_pow] <;> ring
  rw [leibniz]
  exact sub_mem (mul_mem hu (keeps _ pole)) (nsmul_mem (mul_mem pole (keeps u hu)) _)
def Derivation.restrictSubalgebra {σ : Type*} [SetLike σ A] [SubsemiringClass σ A] (D : Derivation R A A)
    (B : σ) [Algebra R B] [IsScalarTower R B A] (hB : ∀ a ∈ B, D a ∈ B) : Derivation R B B where
  toFun a := ⟨D a, hB a a.2⟩
  map_add' a b := Subtype.ext (D.map_add a b)
  map_smul' c a := by
    have coe_smul (b : B) : ((c • b : B) : A) = c • (b : A) :=
      (IsScalarTower.toAlgHom R B A).toLinearMap.map_smul c b
    ext
    simp [coe_smul]
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (D.leibniz a b)
variable (S : Type*) [CommRing S] [Algebra S A] [Module S M] [IsScalarTower S A M]
  (D : Derivation R A M) (kills : ∀ c : S, D (algebraMap S A c) = 0)
def Derivation.extendScalars : Derivation S A M :=
  { D with map_smul' c a := by simp [Algebra.smul_def, kills] }
@[simp] theorem Derivation.coe_extendScalars : ⇑(D.extendScalars S kills) = D := rfl
end
namespace Derivation
open AddMonoidAlgebra
variable {M R A : Type*} [AddCommMonoid M] [CommRing R] [CommRing A] [Algebra R A]
  (D : Derivation R A A)
noncomputable def onCoeffs : Derivation R A[M] A[M] :=
  .mk'
    { toFun := map D.toLinearMap.toAddMonoidHom
      map_add' F G := by ext; simp
      map_smul' c F := by ext; simp }
    fun F G ↦ by
      induction F using induction_linear <;> induction G using induction_linear <;>
        simp_all [mul_add, add_mul, AddMonoidAlgebra.map_add, add_add_add_comm, add_comm]
@[simp] theorem coeff_onCoeffs (F : A[M]) (m : M) : (D.onCoeffs F).coeff m = D (F.coeff m) := rfl
theorem onCoeffs_single (m : M) (a : A) : D.onCoeffs (single m a) = single m (D a) := map_single ..
@[simp] theorem onCoeffs_polynomial_C (a : A) : D.onCoeffs (Polynomial.C a) = Polynomial.C (D a) :=
  D.onCoeffs_single ..
@[simp] theorem onCoeffs_polynomial_X : D.onCoeffs Polynomial.X = 0 :=
  (D.onCoeffs_single ..).trans (by simp)
end Derivation
theorem PowerSeries.exists_derivation_coeff_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) :
    ∃ δ' : Derivation R (PowerSeries A) (PowerSeries A), ∀ f n, (δ' f).coeff n = δ (f.coeff n) := by
  let l : PowerSeries A →ₗ[R] PowerSeries A := δ.toLinearMap.compLeft _
  have coeff_eq (f n) : (l f).coeff n = δ (f.coeff n) := rfl
  refine ⟨.mk' l fun f g ↦ ?_, coeff_eq⟩
  rw [smul_eq_mul, smul_eq_mul, mul_comm g]
  ext n
  simp [coeff_eq, PowerSeries.coeff_mul, Finset.sum_add_distrib, mul_comm (δ _)]
end

-- Lib.Derivation.Taylor
section
open scoped Nat
section
namespace Derivation
end Derivation
open Derivation
section Jets
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
def Derivation.IsCommuting (δ : ι → Derivation R A A) : Prop := ∀ i j a, δ i (δ j a) = δ j (δ i a)
section Lifts
variable {L : Type*} [CommRing L] [Algebra R L] [Fintype ι]
def Derivation.lifts (δ : ι → Derivation R A A) (π : A →ₐ[R] L) : Submodule L (Derivation R L L) where
  carrier := {D | ∃ c : ι → L, ∀ a, D (π a) = ∑ i, c i * π (δ i a)}; add_mem' := fun ⟨c, hc⟩ ⟨c', hc'⟩ ↦ ⟨c + c', by simp [hc, hc', add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' f D := fun ⟨c, hc⟩ ↦ ⟨f • c, by simp [hc, Finset.mul_sum, mul_assoc]⟩
theorem Derivation.lie_mem_lifts {δ : ι → Derivation R A A} (comm : IsCommuting δ) {π : A →ₐ[R] L}
    {D D'} (hD : D ∈ lifts δ π) (hD' : D' ∈ lifts δ π) : ⁅D, D'⁆ ∈ lifts δ π := by
  obtain ⟨c, hc⟩ := hD
  obtain ⟨c', hc'⟩ := hD'
  refine ⟨D ∘ c' - D' ∘ c, fun a => ?_⟩
  have symmetric : ∑ i, c' i * D (π (δ i a)) = ∑ i, c i * D' (π (δ i a)) := by
    simp only [hc, hc', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [comm _ _ a, mul_left_comm]
  simp [commutator_apply, hc a, hc' a, Finset.sum_add_distrib, symmetric, mul_sub, mul_comm]
end Lifts
inductive Derivation.IsJet (δ : ι → Derivation R A A) (S : Set A) : ℕ → A → Prop
  | base {a} (m) : a ∈ S → IsJet δ S m a
  | deriv {m a} (j) : IsJet δ S m a → IsJet δ S (m + 1) (δ j a)
abbrev Derivation.jets (δ : ι → Derivation R A A) (S : Set A) (m : ℕ) : Set A := {a | IsJet δ S m a}
variable {δ : ι → Derivation R A A} {S : Set A}
@[simp] theorem Derivation.jets_zero : jets δ S 0 = S := Set.ext fun _ ↦ ⟨fun (.base _ ha) ↦ ha, .base 0⟩
theorem Derivation.jets_succ (m : ℕ) : jets δ S (m + 1) = S ∪ ⋃ j, δ j '' jets δ S m := by
  refine subset_antisymm ?_ (Set.union_subset (fun _ ↦ .base _) (by simpa using fun j _ ↦ .deriv j))
  rintro _ (⟨-, ha⟩ | ⟨j, ha⟩)
  · exact .inl ha
  · exact .inr (Set.mem_iUnion.2 ⟨j, _, ha, rfl⟩)
theorem Derivation.monotone_jets : Monotone (jets δ S) := monotone_nat_of_le_succ fun m a ha ↦ by
  induction ha with
  | base m ha => exact .base _ ha
  | deriv j _ ih => exact ih.deriv j
theorem Derivation.encard_jets_le [Fintype ι] (a : A) (m : ℕ) :
    (jets δ {a} m).encard ≤ ↑((Fintype.card ι + 1) ^ m : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    grw [jets_succ, Set.encard_union_le, Set.encard_iUnion_le_of_fintype, Set.encard_image_le, ih]
    simp [pow_succ', add_mul, add_comm, add_le_add_left, one_le_pow₀]
theorem Derivation.jets_singleton_map {R' B : Type*} [CommRing R'] [CommRing B] [Algebra R' B]
    {δ' : ι → Derivation R' B B} (f : A → B) (commutes : ∀ j a, δ' j (f a) = f (δ j a)) (a : A)
    (m : ℕ) : jets δ' {f a} m = f '' jets δ {a} m := by
  induction m <;> simp [jets_succ, Set.image_insert_eq, Set.image_iUnion, Set.image_image, *]
end Jets
variable {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
  (D : ι → Derivation K R R)
noncomputable def Derivation.multiIterate (α : ι →₀ ℕ) : Module.End K R :=
  (α.toMultiset.toList.map fun j ↦ (D j : Module.End K R)).prod
@[simp]
theorem Derivation.multiIterate_zero : multiIterate D 0 = 1 := by
  simp [multiIterate]
variable {D} in
theorem Derivation.IsCommuting.multiIterate_add_single (hD : IsCommuting D) (α : ι →₀ ℕ) (j : ι) (r : R) :
    multiIterate D (α + Finsupp.single j 1) r = multiIterate D α (D j r) := by
  have perm : (α + Finsupp.single j 1).toMultiset.toList.Perm (α.toMultiset.toList ++ [j]) := by
    simp [← Multiset.coe_eq_coe, ← Multiset.coe_add]
  rw [multiIterate, (perm.map _).prod_eq' <|
    List.pairwise_map.2 (List.pairwise_of_forall fun i l ↦ LinearMap.ext (hD i l))]
  simp [multiIterate]
variable [Fintype ι] {E : Type*} [CommRing E] [Algebra K E] [Algebra ℚ E] (ev : R →ₐ[K] E)
noncomputable def Derivation.taylor : R →ₗ[K] MvPowerSeries ι E :=
  .pi fun α ↦ (∏ j, ((α j)! : ℚ))⁻¹ • ev.toLinearMap ∘ₗ multiIterate D α
theorem Derivation.coeff_taylor (r : R) (α : ι →₀ ℕ) :
    (taylor D ev r).coeff α = (∏ j, ((α j)! : ℚ))⁻¹ • ev (multiIterate D α r) := rfl
theorem Derivation.factorial_smul_coeff_taylor (r : R) (α : ι →₀ ℕ) :
    (∏ j, (α j)!) • (taylor D ev r).coeff α = ev (multiIterate D α r) := by
  rw [coeff_taylor, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_prod, smul_inv_smul₀ (by positivity)]
variable {D} in
theorem Derivation.map_coeff_taylor {K' R' F : Type*} [CommRing K'] [CommRing R'] [Algebra K' R'] [Algebra ℚ R]
    [Algebra ℚ R'] [FunLike F R R'] [AddMonoidHomClass F R R'] {D' : ι → Derivation K' R' R'}
    (f : F) (comm : ∀ j a, f (D j a) = D' j (f a)) (r : R) (α : ι →₀ ℕ) :
    f ((taylor D (.id K R) r).coeff α) = (taylor D' (.id K' R') (f r)).coeff α := by
  have iterate : f (multiIterate D α r) = multiIterate D' α (f r) := by
    unfold multiIterate
    induction α.toMultiset.toList <;> simp [*]
  simp [coeff_taylor, map_rat_smul, iterate]
theorem Derivation.constantCoeff_taylor (r : R) : MvPowerSeries.constantCoeff (taylor D ev r) = ev r := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor]
variable {D}
theorem MvPowerSeries.factorial_smul_coeff_pderiv (G : MvPowerSeries ι R) (α : ι →₀ ℕ)
    (j : ι) : (∏ i, (α i)!) • (G.pderiv j).coeff α =
      (∏ i, ((α + .single j 1 : ι →₀ ℕ) i)!) • G.coeff (α + .single j 1) := by
  classical
  have factorial (i) :
      ((α + .single j 1 : ι →₀ ℕ) i)! = (α i)! * if i = j then α i + 1 else 1 := by
    by_cases hij : i = j <;> simp [hij, Nat.factorial_succ, mul_comm]
  simp only [factorial, Finset.prod_mul_distrib, Fintype.prod_ite_eq', mul_smul]
  simp [G.coeff_pderiv, mul_comm]
theorem Finsupp.induction_add_single_one {σ : Type*} {motive : (σ →₀ ℕ) → Prop}
    (zero : motive 0) (add_single : ∀ α j, motive α → motive (α + Finsupp.single j 1))
    (α : σ →₀ ℕ) : motive α := by
  classical
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective α
  induction s using Multiset.induction_on with
  | empty => simpa
  | cons j s ih => simpa [← Multiset.singleton_add, add_comm] using add_single _ j ih
theorem Derivation.IsCommuting.pderiv_taylor (hD : IsCommuting D) (j : ι) (r : R) :
    MvPowerSeries.pderiv j (taylor D ev r) = taylor D ev (D j r) := by
  have := HasUniqueDiv.of_module_rat E
  ext α
  apply nsmul_right_injective (show ∏ i, (α i)! ≠ 0 by positivity)
  simp only [MvPowerSeries.factorial_smul_coeff_pderiv, factorial_smul_coeff_taylor,
    hD.multiIterate_add_single]
theorem Derivation.IsCommuting.taylor_mul (hD : IsCommuting D) (r s : R) :
    taylor D ev (r * s) = taylor D ev r * taylor D ev s := by
  have := HasUniqueDiv.of_module_rat E
  ext α
  induction α using Finsupp.induction_add_single_one generalizing r s with
  | zero => simp [constantCoeff_taylor]
  | add_single α j ih =>
    apply nsmul_right_injective (show ∏ i, ((α + .single j 1 : ι →₀ ℕ) i)! ≠ 0 by positivity)
    simp only [← MvPowerSeries.factorial_smul_coeff_pderiv, hD.pderiv_taylor, leibniz, smul_eq_mul,
      map_add, ih]
theorem Derivation.IsCommuting.taylor_eq_C (hD : IsCommuting D) {r : R} (constant : ∀ j, D j r = 0) :
    taylor D ev r = .C (ev r) := by
  have := HasUniqueDiv.of_module_rat E
  refine MvPowerSeries.pderiv.ext (fun j => ?_) ?_
  · simp [hD.pderiv_taylor, constant]
  · simp [constantCoeff_taylor]
theorem Derivation.IsCommuting.taylor_eq_C_add_X [DecidableEq ι] (hD : IsCommuting D) {t : R} {j : ι}
    (dual : ∀ k, D k t = if k = j then 1 else 0) : taylor D ev t = .C (ev t) + .X j := by
  have := HasUniqueDiv.of_module_rat E
  refine MvPowerSeries.pderiv.ext (fun k ↦ ?_) (by simp [constantCoeff_taylor])
  by_cases eq : k = j <;>
    simp [hD.pderiv_taylor, dual, eq, hD.taylor_eq_C ev (r := 1) (by simp), MvPowerSeries.pderiv_X]
noncomputable def Derivation.IsCommuting.taylorHom (hD : IsCommuting D) : R →ₐ[K] MvPowerSeries ι E :=
  .ofLinearMap (taylor D ev) (by simp [hD.taylor_eq_C ev (r := 1) (by simp)]) (hD.taylor_mul ev)
@[simp]
theorem Derivation.IsCommuting.taylorHom_apply (hD : IsCommuting D) (r : R) :
    hD.taylorHom ev r = taylor D ev r := rfl
section One
variable {E : Type*} [Field E] [CharZero E] [Algebra K E] (δ : Derivation K R R) (ψ : R →ₐ[K] E)
theorem Derivation.isCommuting_const : IsCommuting fun _ : Unit ↦ δ := fun _ _ _ ↦ rfl
noncomputable def Derivation.taylorSeries : R →ₐ[K] PowerSeries E := δ.isCommuting_const.taylorHom ψ
theorem Derivation.coeff_taylorSeries (n : ℕ) (r : R) : (δ.taylorSeries ψ r).coeff n = ψ (δ^[n] r) / n ! := by
  refine (coeff_taylor (fun _ : Unit ↦ δ) ψ r (.single () n)).trans ?_
  simp [multiIterate, pow_apply_eq_iterate, Rat.smul_def, inv_mul_eq_div]
@[simp]
theorem Derivation.constantCoeff_taylorSeries (r : R) : (δ.taylorSeries ψ r).constantCoeff = ψ r := by
  simpa using δ.coeff_taylorSeries ψ 0 r
theorem Derivation.derivative_taylorSeries (r : R) :
    (δ.taylorSeries ψ r).derivative = δ.taylorSeries ψ (δ r) :=
  δ.isCommuting_const.pderiv_taylor ψ () r
end One
end
end

-- Lib.Derivation.Unramified
section
noncomputable section
section
namespace KaehlerDifferential
end KaehlerDifferential
open KaehlerDifferential
open Set
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {u : ι → S}
theorem KaehlerDifferential.eq_top_of_forall_D_mem {N : Submodule S Ω[S⁄R]} (mem : ∀ a, D R S a ∈ N) :
    N = ⊤ :=
  eq_top_mono (Submodule.span_le.2 (range_subset_iff.2 mem)) (span_range_derivation R S)
theorem KaehlerDifferential.eq_top_of_eq_adjoin {B : Subalgebra R S} {s : Set S} (hB : B = Algebra.adjoin R s)
    {N : Submodule B Ω[B⁄R]} (mem : ∀ b : B, ↑b ∈ s → D R B b ∈ N) : N = ⊤ := by
  subst hB
  exact eq_top_of_forall_D_mem fun b ↦ Derivation.apply_mem_of_smul_mem _
    (Algebra.adjoin_adjoin_coe_preimage.ge trivial) (fun b _ _ ↦ N.smul_mem b) mem
theorem KaehlerDifferential.span_empty_eq_top [Algebra.FormallyUnramified R S] :
    Submodule.span S (range fun i : Empty ↦ D R S i.elim) = ⊤ := Subsingleton.elim ..
theorem Derivation.eq_zero_of_span_eq_top
    (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤) {M : Type*} [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] {δ : Derivation R S M}
    (kills : ∀ i, δ (u i) = 0) : δ = 0 :=
  have zero : δ.liftKaehlerDifferential = 0 := LinearMap.ext_on_range span (by simpa)
  Derivation.ext fun a ↦ by simpa using congr($zero (D R S a))
variable {L M σ : Type*} [CommRing L] [AddCommGroup M] [Module L M] [SetLike σ M]
  [AddSubgroupClass σ M]
theorem KaehlerDifferential.apply_mem_of_leibniz (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤)
    (φ : S →+* L) {N : σ} (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) {δ : S → M}
    (add : ∀ a b, δ (a + b) - (δ a + δ b) ∈ N)
    (leibniz : ∀ a b, δ (a * b) - (φ a • δ b + φ b • δ a) ∈ N)
    (const_mem : ∀ a, δ (algebraMap R S a) ∈ N) (coord_mem : ∀ i, δ (u i) ∈ N) (b : S) :
    δ b ∈ N := by
  let : Module S M := .compHom M φ
  let : Module R M := .compHom M (algebraMap R S)
  have : IsScalarTower R S M := .of_compHom ..
  let N' : Submodule S M := { AddSubmonoid.ofClass N with smul_mem' := stable }
  let d₀ : S →+ M ⧸ N' := .mk' (N'.mkQ ∘ δ) fun a b ↦ (Submodule.Quotient.eq N').2 (add a b)
  let d : Derivation ℤ S (M ⧸ N') :=
    .mk' d₀.toIntLinearMap fun a b ↦ (Submodule.Quotient.eq N').2 (leibniz a b)
  have zero : d.extendScalars R (fun c ↦ (Submodule.Quotient.mk_eq_zero N').2 (const_mem c)) = 0 :=
    Derivation.eq_zero_of_span_eq_top span fun i ↦
      (Submodule.Quotient.mk_eq_zero N').2 (coord_mem i)
  exact (Submodule.Quotient.mk_eq_zero N').1 congr($zero b)
theorem Derivation.map_mem_of_span_eq_top {k : Type*} [CommRing k] [Algebra k L] [Module k M]
    (δ : Derivation k L M) (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤) (φ : S →+* L)
    {N : σ} (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) (const_mem : ∀ a, δ (φ (algebraMap R S a)) ∈ N)
    (coord_mem : ∀ i, δ (φ (u i)) ∈ N) (b : S) : δ (φ b) ∈ N :=
  apply_mem_of_leibniz (δ := δ ∘ φ) span φ stable (add := by simp) (leibniz := by simp) const_mem
    coord_mem b
variable (R) in
theorem Derivation.map_mem_of_formallyUnramified [Algebra.FormallyUnramified R S]
    {k : Type*} [CommRing k] [Algebra k L] [Module k M] (δ : Derivation k L M) (φ : S →+* L) {N : σ}
    (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) (const_mem : ∀ a, δ (φ (algebraMap R S a)) ∈ N) (b : S) :
    δ (φ b) ∈ N :=
  δ.map_mem_of_span_eq_top span_empty_eq_top φ stable const_mem nofun b
end
open KaehlerDifferential hiding D
section
namespace Algebra
end Algebra
open Algebra
section Lift
variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra S T] [Algebra R T]
  [AddCommGroup M] [Module R M] [Module T M]
variable (S) in
theorem Algebra.FormallyUnramified.derivation_eq_zero [FormallyUnramified S T] {D : Derivation R T M}
    (hD : ∀ s, D (algebraMap S T s) = 0) : D = 0 :=
  Derivation.ext <|
    D.map_mem_of_formallyUnramified S (.id T) (N := (⊥ : Submodule T M)) (by simp) hD
theorem Derivation.apply_ringHom_eq_zero {K : Type*} [CommRing K] [FormallyUnramified ℤ K]
    (δ : Derivation R T M) (f : K →+* T) (a : K) : δ (f a) = 0 :=
  δ.map_mem_of_formallyUnramified ℤ f (N := (⊥ : Submodule T M)) (by simp) (by simp) a
instance {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] : FormallyUnramified ℤ K :=
  have : FormallyUnramified ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : FormallyUnramified ℚ K := .of_isSeparable ℚ K
  .comp ℤ ℚ K
theorem Algebra.FormallyUnramified.of_derivation_eq_zero (zero : ∀ a, KaehlerDifferential.D R T a = 0) :
    FormallyUnramified R T :=
  ⟨(Submodule.subsingleton_iff T).1 (subsingleton_of_bot_eq_top (eq_top_of_forall_D_mem zero))⟩
variable [Algebra R S] [IsScalarTower R S T] [IsScalarTower R T M]
variable (T) in
theorem Algebra.FormallySmooth.exists_derivation_extension [FormallySmooth S T] [Module S M]
    [IsScalarTower S T M] [IsScalarTower R S M] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  have injective : Function.Injective (mapBaseChange R S T) :=
    (LinearMap.injective_iff_eq_zero_of_exact (H1Cotangent.exact_δ_mapBaseChange R S T)).2
      (Subsingleton.elim ..)
  obtain ⟨ρ, retraction⟩ : ∃ ρ, ρ ∘ₗ mapBaseChange R S T = .id :=
    (((exact_mapBaseChange_map R S T).split_tfae injective (map_surjective R S T)).out 1 2).1
      (Module.projective_lifting_property _ _ (map_surjective R S T))
  let ℓ := D.liftKaehlerDifferential.liftBaseChange T
  exact ⟨(ℓ ∘ₗ ρ).compDer (KaehlerDifferential.D R T), fun s ↦ by
    simpa [ℓ] using congr(ℓ ($retraction (1 ⊗ₜ KaehlerDifferential.D R S s)))⟩
theorem Algebra.FormallyEtale.of_bijective_mapBaseChange [FormallySmooth R T]
    (h : Function.Bijective (mapBaseChange R S T)) : FormallyEtale S T := by
  have map_eq_zero : map R S T T = 0 :=
    (LinearMap.surjective_iff_eq_zero_of_exact (exact_mapBaseChange_map R S T)).1 h.2
  have δ_eq_zero : H1Cotangent.δ R S T = 0 :=
    (LinearMap.injective_iff_eq_zero_of_exact (H1Cotangent.exact_δ_mapBaseChange R S T)).1 h.1
  constructor
  · exact subsingleton_of_forall_eq 0 <| (map_surjective R S T).forall.2 (by simp [map_eq_zero])
  · exact ((LinearMap.surjective_iff_eq_zero_of_exact (H1Cotangent.exact_map_δ R S T)).2
      δ_eq_zero).subsingleton
end Lift
section Quotient
variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [Module S M]
theorem Derivation.exists_descend {T : Type*} [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Module T M] [IsScalarTower S T M] (D : Derivation R S M)
    (surjective : Function.Surjective (algebraMap S T)) {s : Set S}
    (ker_eq : RingHom.ker (algebraMap S T) = Ideal.span s) (kills : ∀ f ∈ s, D f = 0) :
    ∃ D' : Derivation R T M, ∀ f, D' (algebraMap S T f) = D f := by
  have zero (f) (hf : f ∈ Ideal.span s) : D f = 0 := by
    induction hf using Submodule.span_induction with
    | smul a f hf => simp [*, ← algebraMap_smul T f, RingHom.mem_ker.1 (ker_eq.ge hf)]
    | _ => simp [*]
  let ℓ := LinearMap.liftOfSurjective (f := (IsScalarTower.toAlgHom R S T).toLinearMap) surjective
    ⟨D.toLinearMap, fun f hf ↦ zero f (ker_eq.le hf)⟩
  have value (f : S) : ℓ (algebraMap S T f) = D f := LinearMap.equivOfSurjective_apply ..
  have leibniz : ∀ a b, ℓ (a * b) = a • ℓ b + b • ℓ a :=
    surjective.forall₂.2 (by simp [← map_mul, value])
  exact ⟨.mk' ℓ leibniz, value⟩
theorem Derivation.eq_zero_of_formallyUnramified_quotient [IsScalarTower R S M]
    (D : Derivation R S M) (I : Ideal S) [FormallyUnramified R (S ⧸ I)] (hD : ∀ f ∈ I, D f = 0) :
    D = 0 := by
  let N := Submodule.torsionBySet S M I
  have mem (a : S) : D a ∈ N := (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨f, hf⟩ ↦ by
    simpa [hD f hf] using hD _ (I.mul_mem_right a hf)
  let D₀ : Derivation R S N := .mk' (D.toLinearMap.codRestrict (N.restrictScalars R) mem)
    fun a b ↦ Subtype.ext (D.leibniz a b)
  obtain ⟨D', descends⟩ := D₀.exists_descend (T := S ⧸ I) Ideal.Quotient.mk_surjective (s := I)
    (by simp) fun f hf ↦ Subtype.ext (hD f hf)
  obtain rfl : D' = 0 := FormallyUnramified.derivation_eq_zero R D'.map_algebraMap
  exact Derivation.ext fun a ↦ congrArg Subtype.val (descends a).symm
theorem Derivation.eq_zero_of_formallyUnramified_span {Z : Type*} [CommRing Z] [Algebra R Z]
    [Algebra S Z] [IsScalarTower R S Z] (D : Derivation R S Z) {s : Set S}
    [FormallyUnramified R (S ⧸ Ideal.span s)] (point : ∀ f ∈ s, algebraMap S Z f = 0)
    (tangent : ∀ f ∈ s, D f = 0) : D = 0 :=
  D.eq_zero_of_formallyUnramified_quotient (Ideal.span s) fun _ ↦
    D.apply_mem_of_mem_span (J := ⊥) point tangent
end Quotient
theorem Algebra.FormallyUnramified.finite_algHom (R S K : Type*) [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra R K] [FormallyUnramified R S] [EssFiniteType R S] :
    Finite (S →ₐ[R] K) := by
  have : Module.Finite K (TensorProduct R K S) :=
    FormallyUnramified.finite_of_free K (TensorProduct R K S)
  exact .of_equiv _ (AlgHom.liftEquiv R K S K).symm
end
end
end

-- Lib.CommAlg.Generators
section
open Set
theorem Subalgebra.aeval_mem {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) {a : A} (mem : a ∈ S) (P : Polynomial R) : P.aeval a ∈ S :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 mem) (P.aeval_mem_adjoin_singleton R a)
theorem Algebra.adjoin_coe_eq_span (R : Type*) {A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [SetLike σ A] [SubmonoidClass σ A] (S : σ) :
    (adjoin R (S : Set A)).toSubmodule = Submodule.span R S :=
  adjoin_eq_span_of_subset R (.trans (Submonoid.ofClass S).closure_eq.le Submodule.subset_span)
theorem Algebra.mem_span_prod_pow {R A N : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] [Fintype N] {x : N → A} {d : ℕ}
    (degree : ∀ c, (minpoly R (x c)).natDegree ≤ d) {a : A} (ha : a ∈ adjoin R (range x)) :
    a ∈ Submodule.span R (range fun ν : N → Fin d ↦ ∏ c, x c ^ (ν c : ℕ)) := by
  classical
  have lower (c) (n : ℕ) : ∃ z : Fin d → R, ∑ i, z i • x c ^ (i : ℕ) = x c ^ n :=
    (Submodule.mem_span_range_iff_exists_fun R).1 <| Submodule.span_mono
      (range_comp_subset_range (Fin.castLE (degree c)) _)
      ((IsIntegral.isIntegral _).mem_span_pow ⟨.X ^ n, by simp⟩)
  choose z power_eq using lower
  refine Submodule.span_le.2 (fun _ monomial ↦ ?_) ((adjoin_eq_span R _).le ha)
  obtain ⟨n, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 monomial
  simp only [← power_eq _ (n _), Fintype.prod_sum, Finset.prod_smul]
  exact sum_mem fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)
section EssFiniteType
variable {R A K L : Type*} [CommRing R] [CommRing A] [CommRing K] [CommRing L] [Algebra R A]
  [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
open Algebra.TensorProduct in
theorem Algebra.EssFiniteType.adjoin_range [EssFiniteType R A] (j : A →ₐ[R] L) :
    EssFiniteType K (adjoin K (Set.range j)) := by
  let φ := productLeftAlgHom (ofId K L) j
  have range_eq : φ.range = adjoin K (Set.range j) := by
    rw [← Algebra.map_top, ← adjoin_one_tmul_image_eq_top _ (adjoin_univ R A), AlgHom.map_adjoin]
    simp [φ, ← Set.range_comp']
  exact range_eq ▸ .of_surjective _ φ.rangeRestrict_surjective
theorem Algebra.EssFiniteType.adjoin_iUnion_image {I : Type*} [Finite I] {C : I → Subalgebra R A}
    (finite : ∀ i, EssFiniteType R (C i)) (j : I → A →ₐ[R] L) :
    EssFiniteType K (adjoin K (⋃ i, j i '' C i)) := by
  cases nonempty_fintype I
  rw [adjoin_iUnion, ← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun S : Subalgebra K L ↦ EssFiniteType K S) inferInstance
    (fun S _ T _ ↦ ?compositum) fun i _ ↦ ?image
  case compositum =>
    have : EssFiniteType K (TensorProduct K S T) := .comp K S _
    exact S.mulMap_range T ▸ .of_surjective _ (S.mulMap T).rangeRestrict_surjective
  case image => exact Set.image_eq_range .. ▸ adjoin_range ((j i).comp (C i).val)
end EssFiniteType
theorem RingHom.apply_mem_of_mem_adjoin {R A B σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] {s : Set A} {a : A} [SetLike σ B] [SubsemiringClass σ B]
    (φ : A →+* B) {S : σ}
    (ha : a ∈ Algebra.adjoin R s) (scalars : ∀ c : R, φ (algebraMap R A c) ∈ S)
    (generators : ∀ x ∈ s, φ x ∈ S) : φ a ∈ S :=
  (Subsemiring.closure_le (t := (Subsemiring.ofClass S).comap φ)).2
    (union_subset (range_subset_iff.2 scalars) generators) ha
namespace Valuation
variable {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ}
theorem lt_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (hγ : γ ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y < γ) : v x < γ := by
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  refine v.map_sum_lt hγ fun i _ ↦ ?_
  grw [Algebra.smul_def, v.map_mul, scalars, one_mul]
  exact generators _ (y i).2
theorem exists_le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (ne : v x ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) : ∃ y ∈ s, v x ≤ v y := by
  by_contra! small
  exact (v.lt_of_mem_span hx ne scalars small).false
theorem exists_eq_one_of_mem_span {A : Type*} [CommRing A] [Algebra A K]
    (integral : ∀ a : A, v (algebraMap A K a) ≤ 1) {s : Set A} {x : A} (mem : x ∈ Ideal.span s)
    (unit : v (algebraMap A K x) = 1) : ∃ a ∈ s, v (algebraMap A K a) = 1 := by
  obtain ⟨a, ha, le⟩ := (v.comap (algebraMap A K)).exists_le_of_mem_span mem
    (unit.trans_ne one_ne_zero) integral
  exact ⟨a, ha, (integral a).antisymm (unit.ge.trans le)⟩
theorem le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y ≤ γ) : v x ≤ γ :=
  le_of_forall_gt fun _ lt ↦
    v.lt_of_mem_span hx lt.ne_zero scalars fun y hy ↦ (generators y hy).trans_lt lt
theorem exists_forall_le_of_fg {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Algebra R K]
    [Nonempty ι] {M : Submodule R K} (fg : M.FG) (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1)
    {a : ι → K} (mem : ∀ i, a i ∈ M) : ∃ i, ∀ j, v (a j) ≤ v (a i) := by
  obtain ⟨s, subset, spans⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range a)).1
    (fg.of_le (Submodule.span_le.2 (range_subset_iff.2 mem)))
  choose g eq using fun x : s ↦ subset x.2
  obtain ⟨i, largest⟩ : ∃ i, ∀ x, v (a (g x)) ≤ v (a i) :=
    (Std.Total.directed fun i ↦ v (a i)).finite_le g
  refine ⟨i, fun j ↦ ?_⟩
  have combination : a j ∈ Submodule.span R s := spans.le (Submodule.subset_span ⟨j, rfl⟩)
  exact v.le_of_mem_span combination scalars fun y hy ↦ by simpa [eq] using largest ⟨y, hy⟩
open Submodule in
theorem exists_forall_le_map {k V ι : Type*} [Field k] [Infinite k] [Algebra k K] [AddCommGroup V]
    [Module k V] [Finite ι] (w : ι → Valuation K Γ) [∀ i, (w i).IsTrivialOn k]
    (φ : ι → V →ₗ[k] K) (f : ι → V) : ∃ g, ∀ i, w i (φ i (f i)) ≤ w i (φ i g) := by
  let small (i : {i // w i (φ i (f i)) ≠ 0}) := (span k {a | w i a < w i (φ i (f i))}).comap (φ i)
  have lt_of_mem (i g) (mem : g ∈ small i) : w i (φ i g) < w i (φ i (f i)) :=
    (w i).lt_of_mem_span mem i.2 (IsTrivialOn.valuation_algebraMap_le_one _) fun _ ↦ id
  have proper (i) : small i ≠ ⊤ := fun top ↦ (lt_of_mem i (f i) (top.ge mem_top)).false
  obtain ⟨g, large⟩ := exists_forall_notMem_of_forall_ne_top small proper
  exact ⟨g, fun i ↦ le_of_not_gt fun lt ↦ large ⟨i, lt.ne_zero⟩ (subset_span lt)⟩
end Valuation
end

-- Lib.CommAlg.Affine.IsolatedPoint
section
open Algebra PrimeSpectrum Set
theorem Algebra.QuasiFiniteAt.of_isMin_of_isMax {B C : Type*} [CommRing B] [CommRing C]
    [Algebra B C] [FiniteType B C] {q : Ideal C} [q.IsPrime]
    (least : IsMin (Ideal.primesOver.mk (q.under B) q))
    (greatest : IsMax (Ideal.primesOver.mk (q.under B) q)) : QuasiFiniteAt B q := by
  let 𝔭 := q.under B
  let e := primesOverOrderIsoFiber B C 𝔭
  let Q := e (Ideal.primesOver.mk 𝔭 q)
  have : IsJacobsonRing (𝔭.Fiber C) := isJacobsonRing_of_finiteType (A := 𝔭.ResidueField)
  have : IsNoetherianRing (𝔭.Fiber C) := FiniteType.isNoetherianRing 𝔭.ResidueField _
  have component : IsClosed {Q} ∧ StableUnderGeneralization {Q} := by
    rw [isClosed_singleton_iff_isMaximal, stableUnderGeneralization_singleton, ← isMax_iff,
      ← isMin_iff, e.isMax_apply, e.isMin_apply]
    exact ⟨greatest, least⟩
  have : QuasiFiniteAt 𝔭.ResidueField Q.asIdeal := .of_isOpen_singleton Q
    ((isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing Q).out 1 3 |>.2 component)
  exact .of_quasiFiniteAt_residueField 𝔭 q Q.asIdeal
    (congrArg Subtype.val (e.symm_apply_apply (Ideal.primesOver.mk 𝔭 q)))
theorem Ideal.exists_isIntegral_mul_of_mem_minimalPrimes {R C D : Type*} [CommRing R] [CommRing C]
    [CommRing D] [IsDomain D] [Algebra R C] {s : Set C} (finite : s.Finite) (top : adjoin R s = ⊤)
    (B : Subalgebra R C) {G : Set C} {q : Ideal C} (minimal : q ∈ (span G).minimalPrimes)
    (subset : G ⊆ B) {χ : C →+* D} (hq : q = RingHom.ker χ)
    (algebraic : ∀ y ∈ s, IsAlgebraic (B.toSubring.map χ) (χ y)) (x : C) :
    ∃ r ∉ q, IsIntegral B r ∧ IsIntegral B (r * x) := by
  have := minimal.isPrime
  have least : IsMin (primesOver.mk (q.under B) q) := fun ⟨p, prime, above⟩ le ↦
    minimal.2 ⟨prime, span_le.2 fun a ha ↦
      above.1.le (x := ⟨a, subset ha⟩) (minimal.le (subset_span ha))⟩ le
  let S := B.toSubring.map χ
  have all (x) : IsAlgebraic S (χ x) :=
    χ.apply_mem_of_mem_adjoin (S := Subalgebra.algebraicClosure S D) (top.ge trivial)
      (fun b ↦ isAlgebraic_algebraMap (⟨_, _, B.algebraMap_mem b, rfl⟩ : S)) algebraic
  have greatest : IsMax (primesOver.mk (q.under B) q) := fun ⟨p, _, above⟩ le y hy ↦ by
    by_contra notMem
    let π : B →+* S := χ.restrict B S fun _ ↦ mem_image_of_mem χ
    have kernel (b) : π b = 0 ↔ χ b = 0 := Subtype.ext_iff
    obtain ⟨P₀, ne, root⟩ := all y
    obtain ⟨P, rfl⟩ := P₀.map_surjective π fun ⟨_, b, hb, rfl⟩ ↦ ⟨⟨b, hb⟩, rfl⟩
    have ne_mod : P.map (Quotient.mk (q.under B)) ≠ 0 := by
      simpa [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff, Quotient.eq_zero_iff_mem, hq, kernel]
        using ne
    have root_mod : P.eval₂ (algebraMap B C) y ∈ q := by
      simpa [hq, P.hom_eval₂, Polynomial.aeval_def, P.eval₂_map] using! root
    exact (comap_lt_comap_of_root_mem_sdiff le ⟨hy, notMem⟩ ne_mod root_mod).ne above.1
  have : FiniteType R C := ⟨Subalgebra.fg_def.2 ⟨s, finite, top⟩⟩
  have : FiniteType B C := .of_restrictScalars_finiteType R B C
  have : QuasiFiniteAt B q := .of_isMin_of_isMax least greatest
  obtain ⟨r, notMem, integral, clears⟩ := zariskisMainProperty_iff.1 (.of_finiteType (R := B) q)
  obtain ⟨m, cleared⟩ := clears x
  exact ⟨r ^ m, q.primeCompl.pow_mem notMem m, integral.pow m, cleared⟩
theorem IsIntegral.map_of_comap {R C Ω : Type*} [CommRing R] [CommRing C] [CommRing Ω] [Algebra R C]
    [Algebra R Ω] {φ : C →ₐ[R] Ω} {E : Subalgebra R Ω} {x : C} (hx : IsIntegral (E.comap φ) x) :
    IsIntegral E (φ x) :=
  hx.map_of_comp_eq (φ.toRingHom.restrict (E.comap φ) E fun _ ↦ id) φ.toRingHom rfl
end

-- Lib.CommAlg.IntegralExtension.Conjugate
abbrev PortFinite (α : Sort*) : Prop := Finite α
section
open Polynomial
section
variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] {x : X} {y : Y}
theorem MulAction.isLocallyConstant_smul [TopologicalSpace G] [ContinuousMul G]
    (isOpen : IsOpen (stabilizer G x : Set G)) : IsLocallyConstant fun g : G ↦ g • x :=
  have := QuotientGroup.discreteTopology isOpen
  (IsLocallyConstant.of_discrete (ofQuotientStabilizer G x)).comp_continuous
    QuotientGroup.continuous_mk
theorem MulAction.finite_orbit_iff : (orbit G x).Finite ↔ (stabilizer G x).FiniteIndex :=
  (orbitEquivQuotientStabilizer G x).finite_iff.trans Subgroup.finiteIndex_iff_finite_quotient.symm
theorem MulAction.finite_orbit_of_stabilizer_le (le : stabilizer G x ≤ stabilizer G y)
    (finite : (orbit G x).Finite) : (orbit G y).Finite :=
  have := finite_orbit_iff.1 finite
  finite_orbit_iff.2 (Subgroup.finiteIndex_of_le le)
theorem MulAction.finite_orbit_pi {ι : Type*} [Finite ι] {x : ι → X}
    (finite : ∀ i, (orbit G (x i)).Finite) : (orbit G x).Finite :=
  (Set.Finite.pi' finite).subset (Set.range_subset_iff.2 fun g i ↦ mem_orbit (x i) g)
theorem MulAction.smul_out_smul {H : Subgroup G} (fixed : ∀ h : H, h • x = x) (g : G) (q : G ⧸ H) :
    g • q.out • x = (g • q).out • x := by
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul H (g • q.out)
  rw [← Quotient.mk_smul_out, eq, mul_smul, show h.1 • x = x from fixed h, smul_assoc]
end
theorem MulAction.smul_prod_X_sub_C_orbit {G B : Type*} [Group G] [CommRing B]
    [MulSemiringAction G B] {b : B} [Fintype (orbit G b)] (g : G) :
    g • ∏ c : orbit G b, (X - C c.1) = ∏ c : orbit G b, (X - C c.1) := by
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv (toPerm g) _ _ fun c ↦ by simp [smul_sub]
theorem MulAction.coeff_prod_X_sub_C_orbit_mem {G B : Type*} [Group G] [CommRing B]
    [MulSemiringAction G B] {b : B} [Fintype (orbit G b)] {S : Subring B} (subset : orbit G b ⊆ S)
    (n : ℕ) : (∏ c : orbit G b, (X - C c.1)).coeff n ∈ S ⊓ FixedPoints.subring B G := by
  have generated : ∏ c : orbit G b, (X - C c.1) ∈ lifts S.subtype :=
    prod_mem fun c _ ↦ ⟨X - C ⟨c, subset c.2⟩, by simp⟩
  exact ⟨by simpa using (lifts_iff_coeff_lifts _).1 generated n,
    fun g ↦ (have eqStep1 := smul_prod_X_sub_C_orbit g; congr(($eqStep1).coeff n))⟩
theorem MulAction.isIntegral_of_finite_orbit {G A B : Type*} [Group G] [CommRing A] [CommRing B]
    [Algebra A B] [MulSemiringAction G B] {b : B} (finite : (orbit G b).Finite) {S : Subring B}
    (subset : orbit G b ⊆ S) (invariants : S ⊓ FixedPoints.subring B G ≤ (algebraMap A B).range) :
    IsIntegral A b := by
  have := finite.fintype
  let q : B[X] := ∏ c : orbit G b, (X - C c.1)
  have lifts : q ∈ lifts (algebraMap A B) :=
    (lifts_iff_coeff_lifts _).2 fun n ↦ invariants (coeff_prod_X_sub_C_orbit_mem subset n)
  obtain ⟨p, map_eq, -, monic⟩ := lifts_and_natDegree_eq_and_monic lifts (monic_prod_X_sub_C _ _)
  refine ⟨p, monic, ?_⟩
  rw [← eval_map, map_eq, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨b, mem_orbit_self b⟩) (by simp)
theorem Algebra.IsInvariant.isIntegral_of_finite_orbit {A B : Type*} (G : Type*) [Group G]
    [CommRing A] [CommRing B] [Algebra A B] [MulSemiringAction G B] [IsInvariant A B G]
    (finite : ∀ b : B, (MulAction.orbit G b).Finite) : Algebra.IsIntegral A B :=
  ⟨fun b ↦ MulAction.isIntegral_of_finite_orbit (finite b) (S := ⊤) le_top
    fun a fixed ↦ isInvariant a fixed.2⟩
theorem IsAlgebraic.finite_orbit {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] (G : Type*) [Group G] [MulSemiringAction G B]
    [SMulCommClass G A B] {y : B} (hy : IsAlgebraic A y) : (MulAction.orbit G y).Finite :=
  have ⟨p, root⟩ := hy
  (p.rootSet_finite B).subset <| Set.range_subset_iff.2 fun g ↦
    smul_mem_rootSet g (mem_rootSet.2 root)
instance {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (G : Subgroup Gal(L/K)) : Algebra.IsIntegral (FixedPoints.subfield G L) L :=
  inferInstanceAs (Algebra.IsIntegral (IntermediateField.fixedField G) L)
theorem Algebra.IsInvariant.integralClosure {G A L : Type*} (K : Type*) [CommRing A] [Field K]
    [Field L] [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsIntegrallyClosedIn A K] [Group G] [MulSemiringAction G L] [SMulCommClass G A L]
    [IsInvariant K L G] : IsInvariant A (integralClosure A L) G where
  isInvariant := fun ⟨c, integral⟩ fixed ↦ by
    obtain ⟨t, rfl⟩ := isInvariant (A := K) c (fun t => congrArg Subtype.val (fixed t))
    obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 integral)
    exact ⟨a, Subtype.ext (IsScalarTower.algebraMap_apply A K L a)⟩
theorem integralClosure.isLocallyConstant_smul {G A L : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [Group G] [MulSemiringAction G L] [SMulCommClass G A L] [TopologicalSpace G]
    (locallyConstant : ∀ b : L, IsLocallyConstant fun g : G ↦ g • b) (c : integralClosure A L) :
    IsLocallyConstant fun g : G ↦ g • c :=
  .desc _ Subtype.val (locallyConstant c) Subtype.val_injective
namespace RingHom
variable {G B L : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing L] [IsDomain L]
  {f f' : B →+* L}
omit [IsDomain L] in
theorem map_eq_of_forall_smul_eq (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {q : B[X]}
    (fixed : ∀ g : G, g • q = q) : q.map f' = q.map f := by
  ext n
  simpa using agree (q.coeff n) fun g ↦ (have eqStep1 := fixed g; congr((($eqStep1)).coeff n))
theorem exists_apply_eq_apply_smul (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {b : B}
    (finite : (MulAction.orbit G b).Finite) : ∃ g : G, f' b = f (g • b) := by
  have := finite.fintype
  let q : B[X] := ∏ c : MulAction.orbit G b, (X - C c.1)
  have isRoot_iff (χ : B →+* L) (x : L) : (q.map χ).IsRoot x ↔ ∃ g : G, x = χ (g • b) := by
    simp [q, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
      MulAction.mem_orbit_iff]
  rw [← isRoot_iff, ← map_eq_of_forall_smul_eq agree MulAction.smul_prod_X_sub_C_orbit, isRoot_iff]
  exact ⟨1, by rw [one_smul]⟩
theorem exists_eq_comp_smul_of_eqOn_invariants [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
    (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) : ∃ g : G, ∀ b, f' b = f (g • b) := by
  classical
  have closed (b : B) : IsClosed {g : G | f' b = f (g • b)} := ⟨locallyConstant b {c | f' b = f c}ᶜ⟩
  suffices ∀ s : Finset B, ∃ g : G, ∀ b ∈ s, f' b = f (g • b) by
    simpa using CompactSpace.iInter_nonempty closed (by simpa)
  have constant (q : B[X]) : IsLocallyConstant fun g : G ↦ g • q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [smul_add] using! hp.add hq
    | monomial n b => simpa only [smul_monomial] using! (locallyConstant b).comp (monomial n)
  intro s
  let q : B[X] := ofFn s.card (s.equivFin.symm ·)
  obtain ⟨g, same : q.map f' = (g • q).map f⟩ :=
    exists_apply_eq_apply_smul (f := mapRingHom f) (f' := mapRingHom f')
      (fun _ ↦ map_eq_of_forall_smul_eq agree) (constant q).range_finite
  refine ⟨g, fun b hb ↦ ?_⟩
  simpa [q] using congr(($same).coeff (s.equivFin ⟨b, hb⟩))
theorem exists_eq_comp_smul_of_finite [PortFinite G]
    (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) :
    ∃ g : G, ∀ b, f' b = f (g • b) :=
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exists_eq_comp_smul_of_eqOn_invariants (fun _ ↦ .of_discrete _) agree
theorem exists_mem_eq_comp_smul [TopologicalSpace G] {H : Subgroup G}
    (compact : IsCompact (H : Set G))
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
    (agree : ∀ a, (∀ g ∈ H, g • a = a) → f' a = f a) : ∃ g ∈ H, ∀ b, f' b = f (g • b) := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 compact
  obtain ⟨g, eq⟩ : ∃ g : H, ∀ b, f' b = f (g • b) := exists_eq_comp_smul_of_eqOn_invariants
    (fun b ↦ (locallyConstant b).comp_continuous continuous_subtype_val)
    fun a fixed ↦ agree a (Subtype.forall.1 fixed)
  exact ⟨g, g.2, eq⟩
end RingHom
theorem Ideal.mem_of_inertia_le {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G] (𝔮 : Ideal B) [𝔮.IsPrime]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b) {N : Subgroup G}
    (closed : IsClosed (N : Set G)) (le : 𝔮.inertia G ≤ N) {g : G}
    (close : ∀ c, (∀ h : N, h • c = c) → g • c - c ∈ 𝔮) : g ∈ N := by
  let f := Quotient.mk 𝔮
  obtain ⟨h, mem, same⟩ : ∃ h ∈ N, ∀ b, f b = f (g • h • b) :=
    (f.comp (MulSemiringAction.toRingHom G B g)).exists_mem_eq_comp_smul closed.isCompact
      locallyConstant fun c fixed ↦ (Quotient.eq.2 (close c (Subtype.forall.2 fixed))).symm
  exact (mul_mem_cancel_right mem).1 (le fun b ↦ Quotient.eq.1 (by rw [mul_smul, ← same]))
theorem AlgEquiv.isLocallyConstant_smul (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] (b : Ω) : IsLocallyConstant fun σ : Gal(Ω/K) ↦ σ • b :=
  MulAction.isLocallyConstant_smul (stabilizer_isOpen_of_isIntegral b)
end

-- Lib.CommAlg.SubringNhds
section
namespace Subring
variable {K : Type*} [Field K] {R : Subring K}
def zariskiNhds (R : Subring K) : Filter (Subring K) := ⨅ a ∈ R, .principal {R' | a ∈ R'}
theorem eventually_mem {a : K} (ha : a ∈ R) : ∀ᶠ R' in R.zariskiNhds, a ∈ R' :=
  Filter.mem_iInf_of_mem a (Filter.mem_iInf_of_mem ha (Filter.mem_principal_self _))
theorem of_eventually_zariskiNhds {P : Subring K → Prop} (hP : ∀ᶠ R' in R.zariskiNhds, P R') :
    P R :=
  hP.filter_mono (le_iInf₂ fun _ ha ↦ Filter.le_principal_iff.2 ha : pure R ≤ R.zariskiNhds)
theorem exists_finset_of_eventually_zariskiNhds {P : Subring K → Prop}
    (hP : ∀ᶠ R' in R.zariskiNhds, P R') :
    ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R' := by
  obtain ⟨s, finite, subset, force⟩ := Filter.mem_biInf_principal.1 hP
  lift s to Finset K using finite
  exact ⟨s, subset, fun R' hR' ↦ force (Set.mem_iInter₂.2 hR')⟩
theorem eventually_mem_adjoin {L : Type*} [CommRing L] [Algebra K L] {s : Set L} {y : L}
    (hy : y ∈ Algebra.adjoin R s) :
    ∀ᶠ R' : Subring K in R.zariskiNhds, y ∈ Algebra.adjoin R' s := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact .of_forall fun _ ↦ Algebra.subset_adjoin hy
  | algebraMap a => exact (eventually_mem a.2).mono fun R' ha ↦ algebraMap_mem _ (⟨a, ha⟩ : R')
  | add _ _ _ _ hx hy => exact (hx.and hy).mono fun _ h ↦ add_mem h.1 h.2
  | mul _ _ _ _ hx hy => exact (hx.and hy).mono fun _ h ↦ mul_mem h.1 h.2
end Subring
end

-- Lib.CommAlg.Localization.HomOn
alias Up0169_map_sum := map_sum
alias Up0169_map_smul := map_smul
section
def Subalgebra.eval {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R (X → A)} (x : X) : S →ₐ[R] A :=
  (Pi.evalAlgHom R _ x).comp S.val
@[simp] theorem Subalgebra.eval_apply {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R (X → A)} (x : X) (f : S) : S.eval x f = f.1 x := rfl
variable {R K F S ι : Type*} [CommRing R] [SetLike S K]
structure IsRingHomOn [CommRing K] [CommRing F] (z : K → F) (A : S) : Prop where
  map_one : z 1 = 1
  map_add {f g : K} : f ∈ A → g ∈ A → z (f + g) = z f + z g
  map_mul {f g : K} : f ∈ A → g ∈ A → z (f * g) = z f * z g
variable (R) in
structure IsAlgHomOn [CommRing K] [CommRing F] [Algebra R K] [Algebra R F] (z : K → F) (A : S) :
    Prop extends IsRingHomOn z A where
  algebraMap_mem (c : R) : algebraMap R K c ∈ A
  map_algebraMap (c : R) : z (algebraMap R K c) = algebraMap R F c
namespace IsRingHomOn
section Ring
variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f g : K}
theorem of_ringHom (ψ : A →+* F) (eq : ∀ a : A, z a = ψ a) : IsRingHomOn z A where
  map_one := (eq 1).trans ψ.map_one
  map_add {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_add, ← eq, AddMemClass.coe_add]
  map_mul {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_mul, ← eq, MulMemClass.coe_mul]
variable (h : IsRingHomOn z A)
def toRingHom : A →+* F :=
  RingHom.mk' ⟨⟨fun f ↦ z f, h.map_one⟩, fun f g ↦ h.map_mul f.2 g.2⟩ fun f g ↦ h.map_add f.2 g.2
@[simp] theorem toRingHom_apply (f : A) : h.toRingHom f = z f := rfl
include h
theorem map_zero : z 0 = 0 :=
  h.toRingHom.map_zero
theorem map_neg (hf : f ∈ A) : z (-f) = -z f :=
  h.toRingHom.map_neg ⟨f, hf⟩
theorem map_sub (hf : f ∈ A) (hg : g ∈ A) : z (f - g) = z f - z g :=
  h.toRingHom.map_sub ⟨f, hf⟩ ⟨g, hg⟩
theorem map_pow (hf : f ∈ A) (n : ℕ) : z (f ^ n) = z f ^ n :=
  h.toRingHom.map_pow ⟨f, hf⟩ n
theorem map_sum {I : Finset ι} {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, u i) = ∑ i ∈ I, z (u i) := by
  rw [← I.sum_coe_sort, ← I.sum_coe_sort]
  simpa only [toRingHom_apply, AddSubmonoidClass.coe_finsetSum] using
    Up0169_map_sum h.toRingHom (fun i : I ↦ ⟨u i, hu i i.2⟩) Finset.univ
theorem map_sum_mul [Fintype ι] {u v : ι → K} (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) :
    z (∑ i, u i * v i) = ∑ i, z (u i) * z (v i) := by
  simp only [h.map_sum fun i _ ↦ mul_mem (hu i) (hv i), h.map_mul (hu _) (hv _)]
theorem map_det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (hM : ∀ i j, M i j ∈ A) :
    z M.det = (M.map z).det := by
  let N : Matrix ι ι A := .of fun i j ↦ ⟨M i j, hM i j⟩
  calc z M.det = z (N.det : A) := congrArg z ((SubringClass.subtype A).map_det N).symm
    _ = (M.map z).det := h.toRingHom.map_det N
end Ring
section Field
variable [Field K] [Field F] {z : K → F} {A : S} {f g : K} (h : IsRingHomOn z A)
include h
theorem map_mul_map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f * z f⁻¹ = 1 := by
  rw [← h.map_mul hf inv, mul_inv_cancel₀ ne, h.map_one]
theorem map_ne_zero (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.map_mul_map_inv hf inv ne)
variable [SubringClass S K]
theorem map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) : z f⁻¹ = (z f)⁻¹ := by
  obtain rfl | ne := eq_or_ne f 0
  · rw [inv_zero, h.map_zero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (h.map_mul_map_inv hf inv ne)
theorem map_div (hf : f ∈ A) (hg : g ∈ A) (inv : g⁻¹ ∈ A) : z (f / g) = z f / z g := by
  rw [div_eq_mul_inv, h.map_mul hf inv, h.map_inv hg inv, div_eq_mul_inv]
theorem map_zpow (hf : f ∈ A) (inv : f⁻¹ ∈ A) (n : ℤ) : z (f ^ n) = z f ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.map_pow hf n
  · simpa [h.map_inv hf inv] using h.map_pow inv n
end Field
end IsRingHomOn
namespace IsAlgHomOn
variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f : K}
  [Algebra R K] [Algebra R F] (h : IsAlgHomOn R z A)
def subalgebra : Subalgebra R K := { Subring.ofClass A with algebraMap_mem' := h.algebraMap_mem }
def toAlgHom {B : Subalgebra R K} (le : (B : Set K) ⊆ A) : B →ₐ[R] F where
  __ := h.toRingHom.comp (B.val.toRingHom.codRestrict A fun f ↦ le f.2)
  commutes' := h.map_algebraMap
@[simp] theorem toAlgHom_apply {B : Subalgebra R K} (le : (B : Set K) ⊆ A) (f : B) :
    h.toAlgHom le f = z f := rfl
include h
omit [SubringClass S K] in
theorem restrictScalars (R₀ : Type*) [CommRing R₀] [Algebra R₀ R] [Algebra R₀ K] [Algebra R₀ F]
    [IsScalarTower R₀ R K] [IsScalarTower R₀ R F] : IsAlgHomOn R₀ z A where
  __ := h.toIsRingHomOn
  algebraMap_mem c := IsScalarTower.algebraMap_apply R₀ R K c ▸ h.algebraMap_mem _
  map_algebraMap c := by
    rw [IsScalarTower.algebraMap_apply R₀ R K, h.map_algebraMap, ← IsScalarTower.algebraMap_apply]
theorem map_smul (c : R) (hf : f ∈ A) : z (c • f) = c • z f :=
  Up0169_map_smul (h.toAlgHom (B := h.subalgebra) subset_rfl) c ⟨f, hf⟩
theorem map_sum_smul {I : Finset ι} (c : ι → R) {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, c i • u i) = ∑ i ∈ I, c i • z (u i) := by
  rw [h.map_sum fun i hi ↦ h.subalgebra.smul_mem (hu i hi) (c i)]
  exact Finset.sum_congr rfl fun i hi ↦ h.map_smul (c i) (hu i hi)
open MvPolynomial
theorem aeval_mem {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) : aeval u P ∈ A :=
  eval₂_mem (fun _ _ ↦ h.algebraMap_mem _) hu
theorem map_aeval {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) :
    z (aeval u P) = aeval (fun i ↦ z (u i)) P := by
  lift u to ι → h.subalgebra using hu
  rw [Subalgebra.mvPolynomial_aeval_coe]
  exact comp_aeval_apply u (h.toAlgHom subset_rfl) P
end IsAlgHomOn
end

-- Lib.CommAlg.Localization.UnitIn
section
noncomputable def RingHom.equivOfRangeEq {R K S : Type*} [Semiring R] [Semiring K] [SetLike S K]
    [SubsemiringClass S K] (f : R →+* K) (hf : Function.Injective f) {A : S}
    (range_eq : Set.range f = A) : R ≃+* A :=
  .ofBijective (f.codRestrict A fun a ↦ range_eq.le ⟨a, rfl⟩)
    ⟨fun _ _ eq ↦ hf congr(($eq).1), fun a ↦ (range_eq.ge a.2).imp fun _ ↦ Subtype.ext⟩
def IsUnitIn {F S : Type*} [Field F] [SetLike S F] (A : S) (x : F) : Prop :=
  x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A
namespace IsUnitIn
variable {F S : Type*} [Field F] [SetLike S F] {A : S} {x y : F}
theorem ne_zero (hx : IsUnitIn A x) : x ≠ 0 := hx.1
theorem mem (hx : IsUnitIn A x) : x ∈ A := hx.2.1
theorem inv_mem (hx : IsUnitIn A x) : x⁻¹ ∈ A := hx.2.2
theorem mono {S' : Type*} [SetLike S' F] {B : S'} (hx : IsUnitIn A x) (hAB : (A : Set F) ⊆ B) :
    IsUnitIn B x :=
  ⟨hx.ne_zero, hAB hx.mem, hAB hx.inv_mem⟩
theorem inv (hx : IsUnitIn A x) : IsUnitIn A x⁻¹ :=
  ⟨inv_ne_zero hx.ne_zero, hx.inv_mem, by simpa using hx.mem⟩
theorem div_symm (hxy : IsUnitIn A (x / y)) : IsUnitIn A (y / x) := inv_div x y ▸ hxy.inv
variable [SubmonoidClass S F]
@[simp] theorem one : IsUnitIn A (1 : F) := ⟨one_ne_zero, one_mem A, by simp⟩
theorem mul (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x * y) :=
  ⟨mul_ne_zero hx.ne_zero hy.ne_zero, mul_mem hx.mem hy.mem,
    mul_inv x y ▸ mul_mem hx.inv_mem hy.inv_mem⟩
theorem div (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv
theorem div_trans {z : F} (hxy : IsUnitIn A (x / y)) (hyz : IsUnitIn A (y / z)) :
    IsUnitIn A (x / z) :=
  div_mul_div_cancel₀ (div_ne_zero_iff.1 hxy.ne_zero).2 ▸ hxy.mul hyz
theorem pow (hx : IsUnitIn A x) (n : ℕ) : IsUnitIn A (x ^ n) :=
  ⟨pow_ne_zero n hx.ne_zero, pow_mem hx.mem n, inv_pow x n ▸ pow_mem hx.inv_mem n⟩
theorem zpow (hx : IsUnitIn A x) (n : ℤ) : IsUnitIn A (x ^ n) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hx.pow n
  · simpa using (hx.pow n).inv
theorem mem_of_mul_mem (hx : IsUnitIn A x) (hxy : x * y ∈ A) : y ∈ A := by
  simpa [hx.ne_zero] using mul_mem hx.inv_mem hxy
end IsUnitIn
variable {F S : Type*} [Field F] [SetLike S F] [SubmonoidClass S F] {A : S} {a : A}
theorem isUnitIn_iff_isUnit : IsUnitIn A (a : F) ↔ IsUnit a := by
  simp [IsUnitIn, Submonoid.isUnit_iff_and]
theorem IsUnit.isUnitIn (ha : IsUnit a) : IsUnitIn A (a : F) := isUnitIn_iff_isUnit.2 ha
theorem IsUnitIn.mul_iff {x y : F} (hx : x ∈ A) (hy : y ∈ A) :
    IsUnitIn A (x * y) ↔ IsUnitIn A x ∧ IsUnitIn A y := by
  simpa only [← isUnitIn_iff_isUnit] using! IsUnit.mul_iff (x := (⟨x, hx⟩ : A)) (y := ⟨y, hy⟩)
theorem ValuationSubring.valuation_eq_one_iff_isUnitIn (U : ValuationSubring F) {x : F} :
    U.valuation x = 1 ↔ IsUnitIn U x :=
  ⟨fun one ↦ ((U.valuation_eq_one_iff ⟨x, U.mem_of_valuation_le_one x one.le⟩).2 one).isUnitIn,
    fun unit ↦ (U.valuation_eq_one_iff ⟨x, unit.mem⟩).1 (isUnitIn_iff_isUnit.1 unit)⟩
omit [SubmonoidClass S F] in
theorem IsUnitIn.valuation_eq_one {x : F} (hx : IsUnitIn A x) {U : ValuationSubring F}
    (hU : (A : Set F) ⊆ U) : U.valuation x = 1 :=
  U.valuation_eq_one_iff_isUnitIn.2 (hx.mono hU)
end

-- Lib.CommAlg.Etale.Trdeg
section
namespace Algebra
theorem isAlgebraic_of_formallyUnramified (D S : Type*) [CommRing D] [IsDomain D] [CommRing S]
    [IsDomain S] [Algebra D S] [FaithfulSMul D S] [FormallyUnramified D S] [EssFiniteType D S] :
    Algebra.IsAlgebraic D S := by
  let := FractionRing.liftAlgebra D (FractionRing S)
  have : FormallyUnramified (FractionRing D) (FractionRing S) := .of_restrictScalars D _ _
  have : EssFiniteType (FractionRing D) (FractionRing S) := .of_comp D _ _
  have separable := FormallyUnramified.isSeparable (FractionRing D) (FractionRing S)
  exact (IsFractionRing.isAlgebraic_iff' D S (FractionRing S)).2
    (IsFractionRing.comap_isAlgebraic_iff.2 separable.isAlgebraic)
theorem trdeg_eq_of_isAlgebraic.{u} (F : Type*) (R S : Type u) [CommRing F] [CommRing R]
    [CommRing S] [IsDomain S] [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
    [FaithfulSMul F R] [FaithfulSMul R S] [Algebra.IsAlgebraic R S] : trdeg F S = trdeg F R := by
  have : Nontrivial F := (algebraMap F S).domain_nontrivial
  rw [← trdeg_add_eq F R (A := S), trdeg_eq_zero (R := R) (A := S), add_zero]
theorem trdeg_eq_of_isFractionRing.{u} (R : Type*) (S K : Type u) [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [FaithfulSMul R S]
    [IsFractionRing S K] : trdeg R S = trdeg R K :=
  have : Nontrivial S := (algebraMap S K).domain_nontrivial
  have : Algebra.IsAlgebraic S K := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  (trdeg_eq_of_isAlgebraic R S K).symm
end Algebra
end

-- Lib.CommAlg.Affine.Nullstellensatz
section
theorem Ideal.exists_isMaximal_notMem_finite (A : Type*) {B : Type*} [CommRing A] [IsJacobsonRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] {I : Ideal B} {b : B} (hb : b ∉ I.radical) :
    ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 ∧ Module.Finite A (B ⧸ 𝔪) := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := A)
  obtain ⟨𝔪, le, maximal, notMem⟩ : ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 := by
    simpa [radical_eq_jacobson, jacobson] using hb
  let := Quotient.field 𝔪
  exact ⟨𝔪, le, maximal, notMem, finite_of_finite_type_of_isJacobsonRing A _⟩
section Points
variable (k L : Type*) {B : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [CommRing B]
  [Algebra k B] [Algebra.FiniteType k B] {I : Ideal B}
theorem IsAlgClosed.exists_algHom_apply_ne_zero {b : B} (hb : b ∉ I.radical) :
    ∃ φ : B →ₐ[k] L, I ≤ RingHom.ker φ ∧ φ b ≠ 0 := by
  obtain ⟨𝔪, le, _, notMem, _⟩ := Ideal.exists_isMaximal_notMem_finite k hb
  let := Ideal.Quotient.field 𝔪
  let φ := (IsAlgClosed.lift : B ⧸ 𝔪 →ₐ[k] L).comp (Ideal.Quotient.mkₐ k 𝔪)
  have eq_zero_iff (x : B) : φ x = 0 ↔ x ∈ 𝔪 := by simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨φ, fun x hx ↦ (eq_zero_iff x).2 (le hx), mt (eq_zero_iff b).1 notMem⟩
theorem IsAlgClosed.exists_algHom_le_ker (proper : I ≠ ⊤) :
    ∃ φ : B →ₐ[k] L, I ≤ RingHom.ker φ :=
  have one_notMem : 1 ∉ I.radical := by simpa [← Ideal.eq_top_iff_one]
  (exists_algHom_apply_ne_zero k L one_notMem).imp fun _ ↦ And.left
variable {k L}
instance [Nontrivial B] : Nonempty (B →ₐ[k] L) :=
  (IsAlgClosed.exists_algHom_le_ker k L bot_ne_top).nonempty
theorem IsAlgClosed.eq_zero_of_forall_algHom_eq_zero [IsReduced B] {b : B}
    (hb : ∀ φ : B →ₐ[k] L, φ b = 0) : b = 0 := by
  by_contra ne
  obtain ⟨φ, -, hφ⟩ := exists_algHom_apply_ne_zero k L (I := ⊥) (b := b) (by simpa)
  exact hφ (hb φ)
end Points
instance : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P _ ↦ by
  obtain rfl | ne := eq_or_ne P ⊥
  · refine eq_bot_iff.2 fun x hx ↦ show x = 0 from ?_
    obtain one | neg_one :=
      Int.isUnit_iff.1 (Ring.mem_jacobson_iff.1 (Ideal.jacobson_bot.le hx) x) <;> nlinarith
  · have := IsPrime.to_maximal_ideal ne
    exact Ideal.jacobson_eq_self_of_isMaximal
theorem Ideal.exists_finite_quotient_notMem {A : Type*} [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] {a : A} (ne : a ≠ 0) : ∃ I : Ideal A, Finite (A ⧸ I) ∧ a ∉ I := by
  obtain ⟨𝔪, -, _, notMem, _⟩ := exists_isMaximal_notMem_finite ℤ (I := ⊥) (b := a) (by simpa)
  let := Ideal.Quotient.field 𝔪
  have maximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ (A ⧸ 𝔪)
  obtain ⟨l, zero : (l : A ⧸ 𝔪) = 0, l_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField maximal Int.not_isField)
  have torsion : Module.IsTorsion ℤ (A ⧸ 𝔪) := fun _ ↦
    ⟨⟨l, mem_nonZeroDivisors_of_ne_zero l_ne⟩, by simp [zero]⟩
  exact ⟨𝔪, Module.finite_of_fg_torsion _ torsion, notMem⟩
end

-- Lib.CommAlg.WeightedNorm
section
open Finset NNReal
namespace MvPolynomial
variable (R : Type*) {ι : Type*} [SeminormedCommRing R] (r : ι → ℝ≥0)
noncomputable def majorant : RingSeminorm (MvPolynomial ι R) :=
  let N (P : MvPolynomial ι R) : MvPolynomial ι ℝ := .ofCoeff (P.coeff.mapRange norm norm_zero)
  have mono {F G : MvPolynomial ι ℝ} (le : ∀ e, F.coeff e ≤ G.coeff e) :
      eval (fun i ↦ (r i : ℝ)) F ≤ eval (fun i ↦ (r i : ℝ)) G := by
    rw [← sub_nonneg, ← map_sub, eval_eq]
    exact sum_nonneg fun e _ ↦ mul_nonneg (by simpa using le e) (by positivity)
  { toFun P := eval (fun i ↦ (r i : ℝ)) (N P)
    map_zero' := by simp [N]
    neg' P := congrArg _ (by ext; simp [N]), add_le' P Q := by
      rw [← map_add]
      exact mono fun e ↦ norm_add_le (P.coeff e) (Q.coeff e)
    mul_le' P Q := by
      classical
      rw [← map_mul]
      refine mono fun e ↦ ?_
      rw [coeff_mul]
      change ‖(P * Q).coeff e‖ ≤ ∑ x ∈ antidiagonal e, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖
      grw [coeff_mul, norm_sum_le, norm_mul_le] }
theorem majorant_apply (P : MvPolynomial ι R) :
    majorant R r P = ∑ e ∈ P.support, ‖P.coeff e‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k :=
  P.coeff.sum_mapRange_index (hf := norm_zero) (h := fun e t ↦ t * e.prod _) fun _ ↦ zero_mul _
theorem majorant_monomial (e : ι →₀ ℕ) (a : R) :
    majorant R r (monomial e a) = ‖a‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k := by
  classical
  by_cases zero : a = 0 <;> simp [majorant_apply, support_monomial, zero]
variable (ι) in
noncomputable abbrev length : RingSeminorm (MvPolynomial ι ℤ) := majorant ℤ 1
theorem length_monomial (e : ι →₀ ℕ) (c : ℤ) : length ι (monomial e c) = |(c : ℝ)| := by
  simp [majorant_monomial, Int.norm_eq_abs]
theorem length_C (c : ℤ) : length ι (C c) = |(c : ℝ)| := length_monomial 0 c
theorem abs_coeff_mul_le {R : MvPolynomial ι ℤ} {N : ℝ} (le : ∀ e, |(R.coeff e : ℝ)| ≤ N) (Q e) :
    |((R * Q).coeff e : ℝ)| ≤ N * length ι Q := by
  classical
  have term (m) (c : ℤ) : |((R * monomial m c :).coeff e : ℝ)| ≤ N * |(c : ℝ)| := by
    rw [coeff_mul_monomial']
    split_ifs
    · grw [Int.cast_mul, abs_mul, le]
    · simpa using mul_nonneg ((abs_nonneg _).trans (le 0)) (abs_nonneg _)
  conv_lhs => rw [Q.as_sum, mul_sum, coeff_sum, Int.cast_sum]
  grw [abs_sum_le_sum_abs, term, ← mul_sum]
  simp [majorant_apply, Int.norm_eq_abs]
theorem abs_coeff_le_length (P : MvPolynomial ι ℤ) (e) : |(P.coeff e : ℝ)| ≤ length ι P := by
  classical
  simpa using abs_coeff_mul_le (R := 1) (N := 1)
    (by simp [coeff_one, apply_ite abs, ite_le_one]) P e
end MvPolynomial
end

-- Lib.CommAlg.Etale.UnramifiedNormal
section
open IsLocalRing
open scoped TensorProduct
instance MvPolynomial.isIntegrallyClosed {A ι : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Finite ι] : IsIntegrallyClosed (MvPolynomial ι A) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact .of_equiv (renameEquiv A e).toRingEquiv
  | h_empty => exact .of_equiv (isEmptyRingEquiv A _).symm
  | h_option ih => exact .of_equiv (optionEquivLeft A _).toRingEquiv.symm
theorem IsLocalRing.isField_of_isIntegrallyClosedIn (O L : Type*) [CommRing O] [IsLocalRing O]
    [CommRing L] [IsSemisimpleRing L] [Algebra O L] [IsIntegrallyClosedIn O L] : IsField L := by
  have : Nontrivial L := (IsIntegralClosure.algebraMap_injective O O L).nontrivial
  refine Ring.isField_iff_isSimpleOrder_ideal.2 ⟨fun I ↦ ?_⟩
  obtain ⟨e, idempotent, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  obtain ⟨e, rfl⟩ : ∃ a, algebraMap O L a = e := IsIntegrallyClosedIn.isIntegral_iff.1
    ⟨.X * (.X - 1), by monicity!, by simp [mul_sub, idempotent.eq]⟩
  obtain unit | unit := isUnit_or_isUnit_one_sub_self e
  · exact .inr (Ideal.span_singleton_eq_top.2 (unit.map _))
  · exact .inl (Ideal.span_singleton_eq_bot.2 <|
      (unit.map (algebraMap O L)).mul_left_eq_zero.1 (by simp [mul_sub, idempotent.eq]))
theorem Algebra.Etale.isDomain_and_isIntegrallyClosed (R : Type*) {A : Type*} [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] [CommRing A] [Algebra R A] [Etale R A] (q : Ideal A)
    [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let O := Localization.AtPrime q
  let F := FractionRing R
  obtain ⟨I, _, K, _, _, e : F ⊗[R] O ≃ₐ[F] ∀ i, K i, -⟩ :=
    (FormallyEtale.iff_exists_algEquiv_prod F (F ⊗[R] O)).1 inferInstance
  have : IsSemisimpleRing (O ⊗[R] F) :=
    (e.symm.toRingEquiv.trans (TensorProduct.comm R F O).toRingEquiv).isSemisimpleRing
  have commutes : Function.Bijective (TensorProduct.toIntegralClosure R O F) :=
    TensorProduct.toIntegralClosure_bijective_of_tower (S := A)
      TensorProduct.toIntegralClosure_bijective_of_smooth
      (TensorProduct.toIntegralClosure_bijective_of_isLocalization q.primeCompl)
  have onto : Function.Surjective (algebraMap R (integralClosure R F)) := fun y ↦
    (IsIntegrallyClosed.isIntegral_iff.1 y.2).imp fun _ ↦ Subtype.ext
  have injective : Function.Injective (algebraMap O (O ⊗[R] F)) :=
    TensorProduct.includeLeft_injective (S := R) (IsFractionRing.injective R F)
  have : IsIntegrallyClosedIn O (O ⊗[R] F) := isIntegrallyClosedIn_iff.2 ⟨injective, fun {a} ha ↦
    (commutes.2.comp (TensorProduct.includeLeft_surjective R O onto) ⟨a, ha⟩).imp
      fun _ ↦ congrArg Subtype.val⟩
  let := (isField_of_isIntegrallyClosedIn O (O ⊗[R] F)).toField
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 injective
  exact ⟨injective.isDomain, .of_isIntegrallyClosedIn O (O ⊗[R] F)⟩
theorem Algebra.FormallyUnramified.algHom_ext_of_isLocalRing {R S A : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [CommRing A] [IsLocalRing A] [EssFiniteType R S]
    [FormallyUnramified R S] [Algebra R A] {f g : S →ₐ[R] A}
    (congruent : ∀ s, f s - g s ∈ maximalIdeal A) : f = g := by
  have small : 1 - equalizerIdempotent f g ∈ maximalIdeal A := by
    rwa [← Ideal.span_singleton_le_iff_mem, span_equalizerIdempotent_one_sub_eq, Ideal.span_le,
      Set.range_subset_iff]
  rw [← equalizerIdempotent_eq_one_iff,
    ← IsIdempotentElem.iff_eq_one_of_isUnit (isUnit_of_mem_nonunits_one_sub_self _ small)]
  exact isIdempotentElem_equalizerIdempotent f g
theorem ValuationSubring.algHom_ext_of_valuation_sub_lt_one {O Z Ω : Type*} [CommRing O]
    [CommRing Z] [Field Ω] [Algebra O Z] [Algebra O Ω] [Algebra.EssFiniteType O Z]
    [Algebra.FormallyUnramified O Z] (W : ValuationSubring Ω) {φ ψ : Z →ₐ[O] Ω}
    (mem : ∀ z, ψ z ∈ W) (congruent : ∀ z, W.valuation (φ z - ψ z) < 1) : φ = ψ := by
  have mem' (z) : φ z ∈ W := by
    simpa using W.add_mem _ _ (W.mem_of_valuation_le_one _ (congruent z).le) (mem z)
  let A : Subalgebra O Ω := { W with algebraMap_mem' a := ψ.commutes a ▸ mem _ }
  have : IsLocalRing A := inferInstanceAs (IsLocalRing W)
  have eq : φ.codRestrict A mem' = ψ.codRestrict A mem :=
    Algebra.FormallyUnramified.algHom_ext_of_isLocalRing
      fun z ↦ (W.valuation_lt_one_iff _).2 (congruent z)
  exact congr(A.val.comp $eq)
namespace Algebra
variable (R : Type*) {O : Type*} [CommRing R] [CommRing O] [Algebra R O]
set_option maxHeartbeats 800000 in
theorem EssFiniteType.exists_equiv_localization_atPrime [IsLocalRing O] [EssFiniteType R O]
    {T : Set O} (finite : T.Finite) :
    ∃ (A : Subalgebra (adjoin R T) O) (q : Ideal A) (_ : q.IsPrime),
      FiniteType R A ∧ Nonempty (O ≃ₐ[R] Localization.AtPrime q) ∧
        ∀ t ∉ q, ∃ ψ : Localization.Away t →ₐ[R] O, Function.Injective ψ ∧ T ⊆ ψ.range := by
  let B := adjoin R T
  have : EssFiniteType B O := .of_comp R B O
  let A := subalgebra B O
  let q := (maximalIdeal O).under A
  have : IsLocalization.AtPrime O q := by
    convert! isLocalization B O
    exact Submonoid.ext fun _ ↦ notMem_maximalIdeal
  refine ⟨A, q, _, (FiniteType.adjoin_of_finite finite).trans inferInstance,
    ⟨(IsLocalization.algEquiv q.primeCompl O _).restrictScalars R⟩, fun t ht ↦ ?_⟩
  let ψ : Localization.Away t →ₐ[R] O :=
    IsLocalization.Away.liftAlgHom t (f := A.val.restrictScalars R) (notMem_maximalIdeal.1 ht)
  have value (a : A) : ψ (algebraMap A _ a) = a := by simp [ψ]
  have zero_lift : ∀ a : A, ψ.toRingHom (algebraMap A (Localization.Away t) a) = 0 →
      algebraMap A (Localization.Away t) a = 0 := by
    intro a ha
    have h0 : a = 0 := Subtype.ext ((value a).symm.trans ha)
    rw [h0, map_zero]
  have inj := IsLocalization.injective_of_map_algebraMap_zero (M := .powers t)
    (Localization.Away t) ψ.toRingHom zero_lift
  exact ⟨ψ, inj, fun x hx ↦ ⟨_, value (algebraMap B A ⟨x, subset_adjoin hx⟩)⟩⟩
theorem FormallyUnramified.exists_standardEtalePair [IsLocalRing O] [EssFiniteType R O]
    [FormallyUnramified R O] {T : Set O} (finite : T.Finite) :
    ∃ (P : StandardEtalePair R) (φ : P.Ring →ₐ[R] O), T ⊆ φ.range := by
  obtain ⟨A, q, _, _, ⟨e⟩, embeds⟩ := EssFiniteType.exists_equiv_localization_atPrime R finite
  have : IsUnramifiedAt R q := .of_equiv e
  obtain ⟨t, ht, P, φ, surjective⟩ := IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) q
  obtain ⟨ψ, -, subset⟩ := embeds t ht
  exact ⟨P, ψ.comp φ, subset.trans (surjective.range_comp ψ).ge⟩
variable (O) [IsDomain R] [IsIntegrallyClosed R] [FaithfulSMul R O] [EssFiniteType R O]
  [FormallyUnramified R O]
theorem FormallyUnramified.isDomain_and_formallyEtale_and_isIntegrallyClosed [IsLocalRing O] :
    IsDomain O ∧ FormallyEtale R O ∧ IsIntegrallyClosed O := by
  obtain ⟨G, fraction⟩ := (essFiniteType_iff R O).1 ‹_›
  obtain ⟨P, φ, generators⟩ := FormallyUnramified.exists_standardEtalePair R G.finite_toSet
  let q := (maximalIdeal O).comap φ
  let S := Localization.AtPrime q
  let ψ : S →ₐ[R] O :=
    IsLocalization.liftAlgHom (M := q.primeCompl) (f := φ) fun a ↦ notMem_maximalIdeal.1 a.2
  have surjective : Function.Surjective ψ := (IsLocalization.lift_surjective_iff _).2 fun x ↦ by
    obtain ⟨_, denominator, unit, numerator⟩ := fraction x
    obtain ⟨b, rfl⟩ := adjoin_le generators denominator
    obtain ⟨a, eq⟩ := adjoin_le generators numerator
    exact ⟨(a, ⟨b, notMem_maximalIdeal.2 unit⟩), eq.symm⟩
  obtain ⟨domain, normal⟩ := Etale.isDomain_and_isIntegrallyClosed R q
  have algebraic := isAlgebraic_of_formallyUnramified R S
  algebraize [ψ.toRingHom]
  have injective : Function.Injective ψ :=
    algebraic.injective_tower_top S (FaithfulSMul.algebraMap_injective R O)
  let e := AlgEquiv.ofBijective ψ ⟨injective, surjective⟩
  exact ⟨e.symm.injective.isDomain, .of_equiv e, .of_equiv e.toRingEquiv⟩
theorem FormallyUnramified.formallyEtale_and_isIntegrallyClosed [IsDomain O] :
    FormallyEtale R O ∧ IsIntegrallyClosed O := by
  have (q : Ideal O) [q.IsPrime] : FaithfulSMul R (Localization.AtPrime q) := .trans R O _
  have localRing (q : Ideal O) [q.IsPrime] :=
    (isDomain_and_formallyEtale_and_isIntegrallyClosed R (Localization.AtPrime q)).2
  exact ⟨etaleLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun q ↦ (localRing q.asIdeal).1),
    .of_localization_maximal fun q _ _ ↦ (localRing q).2⟩
end Algebra
end

-- Lib.Valuation.Congruence
section
instance {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] :
    NonnegHomClass (Valuation R Γ) R Γ := ⟨fun _ _ ↦ zero_le⟩
section Size
variable {F K Γ ι : Type*} [Field K] [GroupWithZero Γ] [LinearOrder Γ] [FunLike F K Γ]
  [MonoidWithZeroHomClass F K Γ] [NonnegHomClass F K Γ] (v : F)
theorem exists_ne_zero_forall_map_le [Finite ι] {c : ι → K} (hc : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ i, v (c i) ≤ v (c j) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, largest⟩ := Finite.exists_max fun i ↦ v (c i)
  have pos : 0 < v (c i) := (apply_nonneg v _).lt_of_ne' ((map_ne_zero v).2 hi)
  exact ⟨j, (map_ne_zero v).1 (pos.trans_le (largest i)).ne', largest⟩
theorem map_eq_one_of_pow_eq_one [ZeroLEOneClass Γ] [PosMulStrictMono Γ] {n : ℕ} (hn : n ≠ 0)
    {x : K} (hx : x ^ n = 1) : v x = 1 :=
  (pow_eq_one_iff_of_nonneg (apply_nonneg v x) hn).1 (by rw [← map_pow, hx, map_one])
end Size
namespace Valuation
section Elements
variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}
theorem map_intCast_le_one (n : ℤ) : v n ≤ 1 := intCast_mem v.integer n
theorem le_one_of_isIntegral {x : R} (hx : IsIntegral ℤ x) : v x ≤ 1 :=
  (integer.integers v).mem_of_integral hx.tower_top
theorem map_natCast_le_of_dvd {m n : ℕ} (dvd : m ∣ n) : v n ≤ v m := by
  simpa using (integer.integers v).le_of_dvd (Nat.cast_dvd_cast dvd)
theorem map_natCast_eq_one_of_dvd {m n : ℕ} (dvd : m ∣ n) (unit : v n = 1) : v m = 1 :=
  le_antisymm (natCast_mem v.integer m) (unit.ge.trans (v.map_natCast_le_of_dvd dvd))
theorem map_intCast_eq_one_of_isCoprime {a b : ℤ} (coprime : IsCoprime a b) (lt : v a < 1) :
    v b = 1 := by
  simpa [lt.ne] using
    v.exists_eq_one_of_mem_span v.map_intCast_le_one (Ideal.mem_span_pair.2 coprime) (by simp)
theorem map_natCast_eq_one_iff {p : ℕ} (prime : p.Prime) (lt : v p < 1) {n : ℕ} :
    v n = 1 ↔ ¬ p ∣ n :=
  ⟨fun unit dvd ↦ lt.ne (v.map_natCast_eq_one_of_dvd dvd unit), fun not_dvd ↦ mod_cast
    v.map_intCast_eq_one_of_isCoprime (prime.coprime_iff_not_dvd.2 not_dvd).isCoprime (mod_cast lt)⟩
theorem pow_le_map_natCast {p k m : ℕ} (prime : p.Prime) (lt : v p < 1)
    (not_dvd : ¬ p ^ (k + 1) ∣ m) : v p ^ k ≤ v m := by
  obtain ⟨e, s, coprime, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m)
    (fun zero ↦ not_dvd (by simp [zero])) p prime.ne_one
  have e_le : e ≤ k := not_lt.1 fun lt ↦ not_dvd ((pow_dvd_pow p lt).mul_right s)
  simpa [(v.map_natCast_eq_one_iff prime lt).2 coprime] using
    pow_le_pow_right_of_le_one' lt.le e_le
theorem pow_le_map_factorial {m : ℕ} (hm : v m ≠ 1) (n : ℕ) : v m ^ n ≤ v n.factorial := by
  induction m using induction_on_primes with
  | zero => cases n <;> simp
  | one => simp at hm
  | prime_mul l m hl ih =>
    obtain unit | lt := (show v l ≤ 1 from natCast_mem v.integer l).eq_or_lt
    ·
      simp_all
    have few : n.factorial.factorization l < n + 1 :=
      Nat.lt_succ_of_le ((Nat.factorization_factorial_le_div_pred hl n).trans (Nat.div_le_self ..))
    grw [v.map_natCast_le_of_dvd (dvd_mul_right l m), v.pow_le_map_natCast hl lt
      (mt (hl.pow_dvd_iff_le_factorization n.factorial_ne_zero).1 few.not_ge)]
theorem map_mul_sub_mul_lt {x x' y y' : R} (hx : v (x' - x) < 1) (hy : v (y' - y) < 1)
    (x_le : v x ≤ 1) (y_le : v y ≤ 1) : v (x' * y' - x * y) < 1 := by
  have y'_le : v y' ≤ 1 := by simpa using v.map_add_le hy.le y_le
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  exact v.map_add_lt (by grw [map_mul, y'_le, mul_one, hx]) (by grw [map_mul, x_le, one_mul, hy])
theorem map_prod_sub_prod_lt {s : Finset ι} {x y : ι → R}
    (close : ∀ i ∈ s, v (x i - y i) < 1 ∧ v (y i) ≤ 1) :
    v (∏ i ∈ s, x i - ∏ i ∈ s, y i) < 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    obtain ⟨⟨lt, le⟩, rest⟩ := (Finset.forall_mem_cons ..).1 close
    simpa using v.map_mul_sub_mul_lt lt (ih rest) le (prod_mem (S := v.integer) (rest · · |>.2))
theorem map_pow_sub_pow_lt {a b : R} (lt : v (a - b) < 1) (le : v b ≤ 1) (n : ℕ) :
    v (a ^ n - b ^ n) < 1 := by
  simpa using v.map_prod_sub_prod_lt (s := .range n) fun _ _ ↦ ⟨lt, le⟩
theorem map_aeval_sub_eval_lt_one {A : Type*} [CommRing A] [Algebra A R]
    (integral : ∀ a, v (algebraMap A R a) ≤ 1) {z : ι → R} {a : ι → A}
    (close : ∀ i, v (z i - algebraMap A R (a i)) < 1) (P : MvPolynomial ι A) :
    v (P.aeval z - algebraMap A R (P.eval a)) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simpa [add_sub_add_comm] using v.map_add_lt hP hQ
  | mul_X P i hP => simpa using v.map_mul_sub_mul_lt hP (close i) (integral _) (integral _)
theorem map_sub_lt_one_of_map_mul_sub_mul_lt_one {x y b c : R} (hy : v y ≤ 1) (hc : v c = 1)
    (hbc : v (b - c) < 1) (hxy : v (x * b - y * c) < 1) : v (x - y) < 1 := by
  have hb : v b = 1 := (v.map_eq_of_sub_lt (hbc.trans_eq hc.symm)).trans hc
  calc v (x - y) = v ((x - y) * b) := by simp [hb]
    _ = v (x * b - y * c - y * (b - c)) := by ring_nf
    _ < 1 := v.map_sub_lt hxy (by simpa using Right.mul_lt_one_of_le_of_lt hy hbc)
def higherUnits (v : Valuation K Γ) (r : Γ) : Subgroup Kˣ where
  carrier := {u | v u = 1 ∧ v (u - 1) ≤ r}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    calc v (↑(a * b) - 1) = v (a * (b - 1) + (a - 1)) := by simp [mul_sub]
      _ ≤ r := v.map_add_le (by simpa [ha.1] using hb.2) ha.2
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_⟩
    calc v (↑a⁻¹ - 1) = v ((1 - a) / a) := by simp [sub_div]
      _ ≤ r := by simpa [ha.1, v.map_sub_swap 1] using ha.2
theorem mem_higherUnits (v : Valuation K Γ) (lt : r < 1) {u : Kˣ} :
    u ∈ v.higherUnits r ↔ v (u - 1) ≤ r :=
  and_iff_right_of_imp fun close ↦ by simpa using v.map_one_add_of_lt (close.trans_lt lt)
theorem mem_higherUnits_one (v : Valuation K Γ) {u : Kˣ} : u ∈ v.higherUnits 1 ↔ v u = 1 :=
  and_iff_left_of_imp fun unit ↦ v.map_sub_le unit.le v.map_one.le
theorem map_mem_higherUnits_iff {L Γ' : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ']
    {f : K →+* L} {w : Valuation L Γ'} {v : Valuation K Γ}
    (equiv : ∀ x y, w (f x) ≤ w (f y) ↔ v x ≤ v y) {u : Kˣ} {c : ℕ} :
    u.map f ∈ w.higherUnits (w c) ↔ u ∈ v.higherUnits (v c) :=
  and_congr (IsEquiv.eq_one_iff_eq_one (v₁ := w.comap f) equiv) (by simpa using equiv (u - 1) c)
theorem map_pow_sub_pow (v : Valuation K Γ) {n : ℕ} {x y : K} (lt : v (x - y) < v n * v y) :
    v (x ^ n - y ^ n) = v n * v y ^ (n - 1) * v (x - y) := by
  have hy : y ≠ 0 := fun zero ↦ by simp [zero] at lt
  obtain ⟨t, rfl⟩ : ∃ t, x = y * (1 + t) := ⟨x / y - 1, by field⟩
  replace lt : v t < v n := by simpa [mul_add, mul_comm, v.pos_iff.2 hy] using lt
  lift t to v.integer using lt.le.trans (natCast_mem v.integer n)
  obtain ⟨c, eq⟩ := sq_dvd_add_pow_sub_sub t 1 n
  have factor : (1 + t : K) ^ n - 1 = (n + t * c) * t := by
    norm_cast
    linear_combination eq
  have leading : v (n + t * c) = v n :=
    v.map_add_eq_of_lt_left (by simpa using mul_lt_of_lt_of_le_one lt c.2)
  have pos : n ≠ 0 := fun zero ↦ by simp [zero] at lt
  rw [mul_pow, ← mul_sub_one, ← mul_sub_one, factor, ← pow_sub_one_mul pos y]
  simp [leading, mul_assoc, mul_left_comm]
theorem map_natCast_mul_le_map_sub (v : Valuation K Γ) {n : ℕ} {x y : K} (pow_eq : x ^ n = y ^ n)
    (ne : x ≠ y) : v n * v y ≤ v (x - y) := by
  by_contra! lt
  simpa [pow_eq, sub_eq_zero, ne, (mul_ne_zero_iff.1 lt.ne_zero)] using v.map_pow_sub_pow lt
theorem eq_of_pow_eq_pow_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {x y : K}
    (hy : 1 ≤ v y) (pow_eq : x ^ n = y ^ n) (close : v (x - y) < 1) : x = y := by
  by_contra ne
  have far : v y ≤ v (x - y) := by simpa [unit] using v.map_natCast_mul_le_map_sub pow_eq ne
  exact close.not_ge (hy.trans far)
theorem apply_eq_pow_of_pow (v : Valuation K Γ) {F : Type*} [FunLike F K K] [MonoidHomClass F K K]
    {σ : F} {q n : ℕ} {t : K} (acts : ∀ x, v x ≤ 1 → v (σ x - x ^ q) < 1)
    (tame : v n = 1) (unit : v (t ^ n) = 1) (on_pow : σ (t ^ n) = (t ^ n) ^ q) :
    σ t = t ^ q := by
  rw [map_pow, pow_eq_one_iff_left fun zero ↦ by simp [zero] at tame] at unit
  have same_pow : σ t ^ n = (t ^ q) ^ n := by rw [← map_pow, on_pow, pow_right_comm]
  exact v.eq_of_pow_eq_pow_of_map_sub_lt_one tame (by simp [unit]) same_pow (acts t unit.le)
theorem eq_of_pow_eq_one_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {ξ ζ : K}
    (hξ : ξ ^ n = 1) (hζ : ζ ^ n = 1) (close : v (ξ - ζ) < 1) : ξ = ζ :=
  have hn : n ≠ 0 := fun zero ↦ by simp [zero] at unit
  v.eq_of_pow_eq_pow_of_map_sub_lt_one unit (map_eq_one_of_pow_eq_one v hn hζ).ge
    (by rw [hξ, hζ]) close
open Finset Polynomial in
theorem exists_map_sub_pow_le_of_isPrimitiveRoot (v : Valuation K Γ) {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {x : K} (unit : v x = 1) (close : v (x ^ n - 1) ≤ r * v n) :
    ∃ i : Fin n, v (x - ζ ^ i.1) ≤ r := by
  have factors := X_pow_sub_C_eq_prod hζ (NeZero.pos n) (one_pow n)
  let G (i : ℕ) := ∏ j ∈ (range n).erase i, (x - ζ ^ j)
  have total : n * x ^ (n - 1) = ∑ i ∈ range n, G i := by
    simpa [derivative_prod_finset, derivative_X_pow, eval_finsetSum, eval_prod, -map_pow] using
      congr(eval x (derivative $factors))
  obtain ⟨i, lt, largest⟩ := (range n).exists_max_image (v <| G ·) (by simp [NeZero.ne])
  refine ⟨⟨i, mem_range.1 lt⟩, le_of_mul_le_mul_right (close.trans' ?_) (v.pos_iff.2 hζ.neZero'.ne)⟩
  calc v (x - ζ ^ i) * v n = v (x - ζ ^ i) * v (∑ i ∈ range n, G i) := by simp [← total, unit]
    _ ≤ v (x - ζ ^ i) * v (G i) := by grw [v.map_sum_le largest]
    _ = v (∏ j ∈ range n, (x - ζ ^ j)) := by rw [← map_mul, mul_prod_erase _ (x - ζ ^ ·) lt]
    _ = v (x ^ n - 1) := by simpa [eval_prod] using congr(v (eval x $factors.symm))
end Elements
end Valuation
theorem Valuation.le_iff_exists_mul_eq {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {a b : K} : v a ≤ v b ↔ ∃ c, v c ≤ 1 ∧ c * b = a := by
  simpa [ValuationSubring.valuation_le_iff] using v.isEquiv_valuation_valuationSubring a b
theorem ValuationSubring.pow_mem_iff {K : Type*} [Field K] (O : ValuationSubring K) {x : K} {n : ℕ}
    (hn : n ≠ 0) : x ^ n ∈ O ↔ x ∈ O := by
  simp only [← O.valuation_le_one_iff, map_pow, pow_le_one_iff hn]
theorem ValuationSubring.dvd_iff_valuation_le {K : Type*} [Field K] (O : ValuationSubring K)
    {a b : O} : a ∣ b ↔ O.valuation b ≤ O.valuation a := by
  simp [O.valuation_le_iff, dvd_iff_exists_eq_mul_left, Subtype.ext_iff, eq_comm]
theorem ValuationSubring.valuation_mul_lt_one {K : Type*} [Field K] {O : ValuationSubring K}
    {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact Right.mul_lt_one_of_le_of_lt ((O.valuation_le_one_iff x).2 hx) hy
end

-- Lib.Valuation.AbsoluteValue.Basic
section
section
namespace AbsoluteValue
end AbsoluteValue
open AbsoluteValue
variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
open Real in
theorem IsAlgClosed.exists_apply_eq_rpow [IsAlgClosed K] (c : K) (r : ℚ) :
    ∃ d, ∀ v : AbsoluteValue K ℝ, v d = v c ^ (r : ℝ) :=
  (IsAlgClosed.exists_pow_nat_eq (c ^ r.num) r.den_pos).imp fun d root v ↦ by
    simpa [Rat.cast_def, div_eq_mul_inv, rpow_intCast_mul, pow_rpow_inv_natCast] using
      congr(v $root ^ (r.den : ℝ)⁻¹)
section Triangle
variable (w : AbsoluteValue K ℝ)
open Classical in
noncomputable def AbsoluteValue.arch : ℕ := if IsNonarchimedean w then 0 else 1
variable {w} in
theorem AbsoluteValue.arch_eq_one (two : w 2 = 2) : w.arch = 1 :=
  ite_eq_right fun le ↦ by simpa [one_add_one_eq_two, two] using le 1 1
theorem AbsoluteValue.add_le_add_pow_mul {x y : K} {a b B : ℝ} (hx : w x ≤ a ^ w.arch * B)
    (hy : w y ≤ b ^ w.arch * B) : w (x + y) ≤ (a + b) ^ w.arch * B := by
  unfold arch at *
  split_ifs at * with nonarchimedean
  · exact (nonarchimedean x y).trans (max_le hx hy)
  · linarith [w.add_le x y]
theorem AbsoluteValue.add_le_two_pow_arch_mul_max (x y : K) : w (x + y) ≤ 2 ^ w.arch * max (w x) (w y) := by
  rw [← one_add_one_eq_two]
  exact w.add_le_add_pow_mul (by simp) (by simp)
theorem AbsoluteValue.sub_le_two_pow_arch_mul {x y : K} {B : ℝ} (hx : w x ≤ B) (hy : w y ≤ B) :
    w (x - y) ≤ 2 ^ w.arch * B := by
  grw [sub_eq_add_neg, w.add_le_two_pow_arch_mul_max, w.map_neg, max_le hx hy]
theorem AbsoluteValue.sum_le_card_pow_arch_mul {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ∈ s, w (x i) ≤ B) : w (∑ i ∈ s, x i) ≤ s.card ^ w.arch * B := by
  induction s using Finset.cons_induction with
  | empty => simpa using mul_nonneg (pow_nonneg le_rfl _) hB
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hx
    simpa [add_comm] using w.add_le_add_pow_mul (a := 1) (by simpa using hx.1) (ih hx.2)
theorem AbsoluteValue.natCast_le_pow_arch (n : ℕ) : w n ≤ n ^ w.arch := by
  simpa using w.sum_le_card_pow_arch_mul (s := .range n) (x := 1) zero_le_one
theorem AbsoluteValue.intCast_le_pow_arch (n : ℤ) : w n ≤ |(n : ℝ)| ^ w.arch := by
  grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch, Nat.cast_natAbs, Int.cast_abs]
end Triangle
def AbsoluteValue.toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) : Valuation R NNReal where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq v.map_zero
  map_one' := NNReal.eq v.map_one
  map_mul' a b := NNReal.eq (v.map_mul a b)
  map_add_le_max' := hv
@[simp] theorem AbsoluteValue.coe_toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) (a : R) : (v.toValuation hv a : ℝ) = v a := rfl
def Valuation.toAbsoluteValue (V : Valuation K NNReal) : AbsoluteValue K ℝ where
  toFun a := V a
  map_mul' a b := by simp
  nonneg' a := (V a).coe_nonneg
  eq_zero' a := (by simp); add_le' a b := IsNonarchimedean.add_le (fun a ↦ (V a).coe_nonneg) V.map_add
theorem Valuation.exists_isEquiv_real {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] (V : Valuation K Γ) : ∃ W : Valuation K NNReal, W.IsEquiv V := by
  let := ValuativeRel.ofValuation V
  have := Valuation.Compatible.ofValuation V
  obtain ⟨⟨f, mono⟩⟩ := ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean V
  exact ⟨(ValuativeRel.valuation K).map ⟨f, mono.monotone⟩,
    (Valuation.isEquiv_map_self_of_strictMono _ mono.injective).trans (ValuativeRel.isEquiv _ V)⟩
noncomputable def Valuation.rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    Valuation K NNReal :=
  V.map { NNReal.rpowMonoidHom c with
    map_zero' := NNReal.zero_rpow hc.ne'
    monotone' := NNReal.monotone_rpow_of_nonneg hc.le }
theorem Valuation.isEquiv_rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    V.IsEquiv (V.rpow hc) :=
  fun _ _ ↦ (NNReal.rpow_le_rpow_iff hc).symm
theorem Valuation.IsEquiv.exists_rpow_eq {V W : Valuation K NNReal} (equiv : W.IsEquiv V) :
    ∃ (c : ℝ) (hc : 0 < c), W.rpow hc = V := by
  have equiv' : W.toAbsoluteValue.IsEquiv V.toAbsoluteValue := equiv
  obtain ⟨c, hc, power⟩ := isEquiv_iff_exists_rpow_eq.1 equiv'
  exact ⟨c, hc, Valuation.ext fun a ↦ NNReal.eq (congrFun power a)⟩
noncomputable def AbsoluteValue.valuationSubring : ValuationSubring K := (v.toValuation hv).valuationSubring
theorem AbsoluteValue.isEquiv_toValuation : (v.valuationSubring hv).valuation.IsEquiv (v.toValuation hv) :=
  (v.toValuation hv).isEquiv_valuation_valuationSubring.symm
variable {v hv}
@[simp] theorem AbsoluteValue.mem_valuationSubring {a : K} : a ∈ v.valuationSubring hv ↔ v a ≤ 1 := .rfl
theorem AbsoluteValue.valuation_le_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a ≤ (v.valuationSubring hv).valuation b ↔ v a ≤ v b :=
  v.isEquiv_toValuation hv a b
theorem AbsoluteValue.valuation_eq_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a = (v.valuationSubring hv).valuation b ↔ v a = v b :=
  (v.isEquiv_toValuation hv).eq_iff.trans NNReal.eq_iff
theorem AbsoluteValue.valuation_lt_one_iff {a : K} : (v.valuationSubring hv).valuation a < 1 ↔ v a < 1 :=
  (v.isEquiv_toValuation hv).lt_one_iff_lt_one
theorem AbsoluteValue.valuation_eq_one_iff {a : K} : (v.valuationSubring hv).valuation a = 1 ↔ v a = 1 :=
  (v.isEquiv_toValuation hv).eq_one_iff_eq_one.trans NNReal.eq_iff
theorem AbsoluteValue.isUnit_iff_eq_one {a : v.valuationSubring hv} : IsUnit a ↔ v a = 1 :=
  ((v.valuationSubring hv).valuation_eq_one_iff a).trans valuation_eq_one_iff
theorem IsNonarchimedean.abs_natCast_le_of_dvd (hv : IsNonarchimedean v) {m n : ℕ}
    (dvd : m ∣ n) : v n ≤ v m :=
  (v.toValuation hv).map_natCast_le_of_dvd dvd
theorem IsNonarchimedean.abs_add_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a + b) < B :=
  (hv a b).trans_lt (max_lt ha hb)
theorem IsNonarchimedean.abs_add_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a + b) ≤ B :=
  (hv a b).trans (max_le ha hb)
theorem IsNonarchimedean.abs_sub_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_le ha (by rwa [v.map_neg])
theorem IsNonarchimedean.abs_sub_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a - b) < B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_lt ha (by rwa [v.map_neg])
theorem IsNonarchimedean.abs_sum_le_of_forall_le (hv : IsNonarchimedean v) {ι : Type*}
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun _ _ ↦ hv.abs_add_le) (by simpa) hf
end
end

-- Lib.Valuation.Polynomial.Basic
section
open Polynomial
namespace Valuation
variable {R A Γ σ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)
theorem map_leadingCoeff_mul_root_le [Semiring R] {φ : R →+* A} {p : R[X]} {x : A} {M : Γ}
    (bound : ∀ i, v (φ (p.coeff i)) ≤ M) (root : p.eval₂ φ x = 0) :
    v (φ p.leadingCoeff) * v x ≤ M := by
  obtain le | lt := le_or_gt (v x) 1
  · exact mul_le_of_le_of_le_one (bound _) le
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at root
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans lt) p.natDegree)
  calc v (φ p.leadingCoeff) * v x * v x ^ p.natDegree
      = v (∑ i ∈ Finset.range p.natDegree, φ (p.coeff i) * x ^ (i + 1)) := by
        simp [pow_succ, ← mul_assoc, ← Finset.sum_mul, root, mul_right_comm _ (v x)]
    _ ≤ M * v x ^ p.natDegree := v.map_sum_le fun i hi ↦ by
        rw [map_mul, map_pow]
        exact mul_le_mul' (bound i) (pow_le_pow_right₀ lt.le (Finset.mem_range.1 hi))
theorem map_eval_le_pow {p : A[X]} {n : ℕ} (hp : ∀ j, v (p.coeff j) ≤ 1)
    (degree_le : p.natDegree ≤ n)
    (y : A) : v (p.eval y) ≤ max 1 (v y) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le degree_le)]
  refine v.map_sum_le fun j hj ↦ ?_
  grw [map_mul, map_pow, hp, one_mul, le_max_right 1 (v y)]
  exact pow_le_pow_right₀ (le_max_left ..) (Finset.mem_range_succ_iff.1 hj)
variable [CommRing R] [Algebra R A]
theorem map_aeval_le_mul_pow {P : MvPolynomial σ R} {M γ : Γ} {d : ℕ} {x : σ → A}
    (bound : ∀ ν, v (algebraMap R A (P.coeff ν)) ≤ M) (one_le : 1 ≤ γ) (hx : ∀ i, v (x i) ≤ γ)
    (degree_le : P.totalDegree ≤ d) : v (MvPolynomial.aeval x P) ≤ M * γ ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_le fun ν hν ↦ ?_
  simp only [map_mul, map_prod, map_pow]
  grw [bound, hx, Finset.prod_pow_eq_pow_sum, ← degree_le, ← MvPolynomial.le_totalDegree hν]
  exacts [le_rfl, fun _ _ ↦ zero_le]
theorem map_aeval_le {P : MvPolynomial σ R} {M : Γ}
    (bound : ∀ d, v (algebraMap R A (P.coeff d)) ≤ M) {x : σ → A} (hx : ∀ i, v (x i) ≤ 1) :
    v (MvPolynomial.aeval x P) ≤ M := by
  simpa using v.map_aeval_le_mul_pow bound le_rfl hx le_rfl
end Valuation
namespace ValuationSubring
variable {K : Type*} [Field K]
theorem mem_of_root_of_valuation_leadingCoeff_eq_one {R : Type*} [Semiring R]
    (E : ValuationSubring K) {φ : R →+* K}
    {p : R[X]} (hcoeff : ∀ i, φ (p.coeff i) ∈ E) (hlead : E.valuation (φ p.leadingCoeff) = 1)
    {x : K} (hx : p.eval₂ φ x = 0) : x ∈ E := by
  simp only [← E.valuation_le_one_iff] at hcoeff ⊢
  simpa [hlead] using E.valuation.map_leadingCoeff_mul_root_le hcoeff hx
theorem isIntegral_iff_mem {O : ValuationSubring K} {x : K} : IsIntegral O x ↔ x ∈ O := by
  simp [IsIntegrallyClosed.isIntegral_iff]
theorem map_mem_of_isIntegral {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Field L] (O : ValuationSubring L) (f : A →+* L)
    (mem : ∀ r, f (algebraMap R A r) ∈ O) {x : A} (hx : IsIntegral R x) : f x ∈ O :=
  let φ : R →+* O := (f.comp (algebraMap R A)).codRestrict O mem
  isIntegral_iff_mem.1 (hx.map_of_comp_eq φ f rfl)
theorem mem_of_isIntegral_comap {F : Type*} [Field F] [Algebra F K] {O : ValuationSubring K} {x : K}
    (hx : IsIntegral (O.comap (algebraMap F K)) x) : x ∈ O :=
  O.map_mem_of_isIntegral (.id K) (fun c : O.comap (algebraMap F K) ↦ c.2) hx
end ValuationSubring
end

-- Lib.Valuation.Discrete.Basic
section
open WithZero
namespace Valuation
variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}
def ord (x : K) : ℤ := -log (v x)
theorem ord_congr {L : Type*} [Field L] {w : Valuation L ℤᵐ⁰} {y : L} (eq : v x = w y) :
    v.ord x = w.ord y :=
  congr(-log $eq)
@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]
@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]
@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := by simp [ord]
@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := by simp [ord]
@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]
@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]
theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, log_mul, hx, hy, add_comm]
theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y := by
  rw [div_eq_mul_inv, v.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]
theorem ord_prod {ι : Type*} {s : Finset ι} {x : ι → K} (hx : ∀ i ∈ s, x i ≠ 0) :
    v.ord (∏ i ∈ s, x i) = ∑ i ∈ s, v.ord (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp_all [v.ord_mul, Finset.prod_eq_zero_iff]
theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = exp (-v.ord x) := by
  rw [ord, neg_neg, exp_log (v.ne_zero_iff.mpr hx)]
theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, exp_le_exp, neg_le_neg_iff]
theorem ord_le_ord_iff (hx : x ≠ 0) (hy : y ≠ 0) : v.ord x ≤ v.ord y ↔ v y ≤ v x := by
  rw [v.le_ord_iff hy, ← v.apply_eq_exp_neg_ord hx]
theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, exp_zero]
theorem ord_pos_iff (hx : x ≠ 0) : 0 < v.ord x ↔ v x < 1 := by
  rw [v.apply_eq_exp_neg_ord hx, ← exp_zero, exp_lt_exp, neg_lt_zero]
theorem ord_eq_zero_iff (hx : x ≠ 0) : v.ord x = 0 ↔ v x = 1 := by
  rw [v.apply_eq_exp_neg_ord hx, exp_eq_one, neg_eq_zero]
variable {v} {π ϖ : K}
theorem exists_ord_eq (onto : Function.Surjective v) (n : ℤ) : ∃ x ≠ 0, v.ord x = n := by
  obtain ⟨x, hx⟩ := onto (exp (-n))
  exact ⟨x, v.ne_zero_iff.1 (by simp [hx]), by simp [ord, hx]⟩
theorem ne_zero_of_ord_eq_one (hπ : v.ord π = 1) : π ≠ 0 := fun zero ↦ by simp [zero] at hπ
namespace IsEquiv
theorem eq_zpow_ord {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation K Γ}
    (equiv : v.IsEquiv w) (hπ : v.ord π = 1) (hx : x ≠ 0) : w x = w π ^ v.ord x := by
  rw [← map_zpow₀, ← equiv.eq_iff, v.apply_eq_exp_neg_ord hx,
    v.apply_eq_exp_neg_ord (zpow_ne_zero _ (ne_zero_of_ord_eq_one hπ)), ord_zpow, hπ, mul_one]
variable {w : Valuation K ℤᵐ⁰} (equiv : v.IsEquiv w) (hπ : v.ord π = 1)
include equiv hπ
theorem ord_pos : 0 < w.ord π := by
  have π_ne : π ≠ 0 := ne_zero_of_ord_eq_one hπ
  rw [w.ord_pos_iff π_ne, ← equiv.lt_one_iff_lt_one, ← v.ord_pos_iff π_ne, hπ]
  exact one_pos
theorem ord_eq_mul (x : K) : w.ord x = w.ord π * v.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simp [ord, equiv.eq_zpow_ord hπ hx, mul_comm]
theorem eq_of_ord_eq_one (hϖ : w.ord ϖ = 1) : v = w := by
  have unramified : w.ord π = 1 :=
    Int.eq_one_of_mul_eq_one_right (equiv.ord_pos hπ).le (equiv.ord_eq_mul hπ ϖ ▸ hϖ)
  ext x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.apply_eq_exp_neg_ord hx, w.apply_eq_exp_neg_ord hx, equiv.ord_eq_mul hπ, unramified,
      one_mul]
theorem eq_of_ord_neg (pole : v.ord x < 0) (le : v.ord x ≤ w.ord x) : v = w :=
  have unramified : w.ord π = 1 := by nlinarith [equiv.ord_pos hπ, equiv.ord_eq_mul hπ x]
  equiv.eq_of_ord_eq_one hπ unramified
end IsEquiv
end Valuation
end

-- Lib.LinearAlgebra.Determinant.Bounds
section
section
namespace Matrix
end Matrix
open Matrix
variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
section AbsoluteValue
variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ} {A : Matrix κ κ K} {a c : κ → ℝ}
variable (w) in
theorem AbsoluteValue.apply_det_le (le : ∀ i j, w (A i j) ≤ a i * c j) :
    w A.det ≤ (Fintype.card κ).factorial ^ w.arch * ((∏ i, a i) * ∏ j, c j) := by
  have term_le (σ : Equiv.Perm κ) : w (σ.sign • ∏ j, A (σ j) j) ≤ (∏ i, a i) * ∏ j, c j :=
    calc w (σ.sign • ∏ j, A (σ j) j) = ∏ j, w (A (σ j) j) := by
          rw [w.map_units_int_smul, w.map_prod]
      _ ≤ ∏ j, a (σ j) * c j := by
          gcongr with j
          exact le _ j
      _ = (∏ i, a i) * ∏ j, c j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]
  rw [det_apply, ← Fintype.card_perm]
  exact w.sum_le_card_pow_arch_mul ((w.nonneg _).trans (term_le 1)) fun σ _ ↦ term_le σ
theorem IsNonarchimedean.apply_det_le_prod (hw : IsNonarchimedean w)
    (le : ∀ i j, w (A i j) ≤ a i) : w A.det ≤ ∏ i, a i := by
  simpa [AbsoluteValue.arch, hw] using w.apply_det_le (c := 1) (by simpa using le)
end AbsoluteValue
theorem IsNonarchimedean.exists_apply_sub_mul_le {K ι κ : Type*} [Field K] [Finite ι]
    [Nonempty ι] {A : ι → κ → K} {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {ρ : ι → K}
    {c : κ → K} (hA : ∀ i j, w (A i j - ρ i * c j) ≤ 1) :
    ∃ (l : ι) (t : ι → K), ∀ i j, w (A i j - t i * A l j) ≤ 1 := by
  obtain ⟨l, largest⟩ := Finite.exists_max fun i ↦ w (ρ i)
  let t (i) := ρ i / ρ l
  refine ⟨l, t, fun i j ↦ ?_⟩
  have integral : w (t i) ≤ 1 := by simpa [t] using div_le_one_of_le₀ (largest i) (w.nonneg _)
  have multiple : t i * ρ l = ρ i :=
    div_mul_cancel_of_imp fun zero ↦ by simpa [zero] using largest i
  calc _ = w (A i j - ρ i * c j + t i * (ρ l * c j - A l j)) :=
        congrArg w (by linear_combination -c j * multiple)
    _ ≤ 1 := (hw ..).trans (max_le (hA i j) (by grw [map_mul, integral, w.map_sub, hA, mul_one]))
theorem IsNonarchimedean.apply_det_le_of_sub_mul {K : Type*} [Field K] {A : Matrix κ κ K}
    {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {ρ c : κ → K} {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ i j, w (A i j - ρ i * c j) ≤ 1) (le : ∀ i j, w (A i j) ≤ B) : w A.det ≤ B := by
  cases isEmpty_or_nonempty κ
  · simpa
  obtain ⟨l, r, integral⟩ := hw.exists_apply_sub_mul_le hA
  let t := Function.update (-r) l 0
  let A' := of fun i j ↦ A i j + t i * A l j
  have entry_le (i j) : w (A' i j) ≤ if i = l then B else 1 := by
    split_ifs with eq
    · simpa [A', t, eq] using le l j
    · simpa [A', t, eq, sub_eq_add_neg] using integral i j
  rw [← det_eq_of_forall_row_eq_smul_add_const (A := A') t l (by simp [t]) fun _ _ ↦ rfl]
  simpa using hw.apply_det_le_prod entry_le
section Subring
variable {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {Y : Matrix κ κ R}
  (hY : ∀ i j, Y i j ∈ s)
include hY
theorem Matrix.det_mem_of_forall_mem : Y.det ∈ s := by
  rw [det_apply']
  exact sum_mem fun σ _ ↦ mul_mem (intCast_mem s _) (prod_mem fun i _ ↦ hY (σ i) i)
theorem Matrix.adjugate_apply_mem (i j) : Y.adjugate i j ∈ s := by
  rw [adjugate_apply]
  exact det_mem_of_forall_mem (by simp [updateRow_apply, Pi.single_apply, ite_mem, hY])
end Subring
theorem Matrix.det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i
theorem Matrix.det_mem_pow_of_sub_mul_mem {ρ : Type*} [Fintype ρ] {I : Ideal R} {T : Matrix κ κ R}
    {C : Matrix κ ρ R}
    {D : Matrix ρ κ R}
    (congruent : ∀ i j, (T - C * D) i j ∈ I) : T.det ∈ I ^ (Fintype.card κ - Fintype.card ρ) := by
  classical
  let 𝒜 (k : ℤ) := I ^ k.toNat
  have : SetLike.GradedMonoid 𝒜 :=
    { one_mem := by simp [𝒜]
      mul_mem k l _ _ ha hb :=
        Ideal.pow_le_pow_right (by omega) (pow_add I .. ▸ Ideal.mul_mem_mul ha hb) }
  let T' := fromBlocks 1 (-D) C (T - C * D)
  have det_eq : T'.det = T.det := by simp [T', det_fromBlocks_one₁₁]
  let row : ρ ⊕ κ → ℤ := Sum.elim 0 1
  let col : ρ ⊕ κ → ℤ := Sum.elim (-1) 0
  have degree : ∀ i j, T' i j ∈ 𝒜 (row i + col j) := by simpa [T', 𝒜, row, col] using congruent
  simpa [𝒜, row, col, det_eq, ← sub_eq_add_neg] using det_mem_graded_sum_add_sum 𝒜 degree
end
end

-- Lib.LinearAlgebra.Subspace.Chain
section
open Matrix Module
namespace Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem exists_succ_le_of_monotone {F : ℕ → Submodule K V} (mono : Monotone F) :
    ∃ j ≤ finrank K V, F (j + 1) ≤ F j := by
  by_contra! grows
  have strict : StrictMonoOn (finrank K <| F ·) (.Iic (finrank K V + 1)) :=
    strictMonoOn_Iic_of_lt_succ fun j hj ↦
      finrank_lt_finrank_of_lt ((mono j.le_succ).lt_of_not_ge (grows j (by omega)))
  linarith [strict.Iic_id_le _ le_rfl, (F (finrank K V + 1)).finrank_le]
theorem exists_le_succ_of_antitone {W : ℕ → Submodule K V} (antitone : Antitone W) {k : ℕ}
    (finrank_le : finrank K V ≤ k) : ∃ j ≤ k, W j ≤ W (j + 1) :=
  (exists_succ_le_of_monotone fun _ _ le ↦ dualAnnihilator_anti (antitone le)).imp fun _ ↦
    .imp (·.trans (Subspace.dual_finrank_eq.trans_le finrank_le))
      Subspace.dualAnnihilator_le_dualAnnihilator_iff.1
end Submodule
theorem Matrix.isNilpotent_of_mulVec_mem {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} {F : ℕ → Submodule R (ι → R)} {N : ℕ}
    (bot : F 0 = ⊥) (top : F N = ⊤)
    (lowers : ∀ k : ℕ, ∀ v ∈ F (k + 1), M *ᵥ v ∈ F k) : IsNilpotent M := by
  have kills (k : ℕ) : ∀ v ∈ F k, M ^ k *ᵥ v = 0 := by
    induction k with
    | zero => simp [bot]
    | succ k ih => exact fun v hv ↦ by rw [pow_succ, ← mulVec_mulVec, ih _ (lowers k v hv)]
  exact ⟨N, ext_iff_mulVec.2 fun v ↦ by simpa [top] using kills N v⟩
end
