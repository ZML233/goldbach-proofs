import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M015
import Conjectures.Erdos.MerelAllDimensions.M046

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LinearAlgebra.BaseChange.ClosedSubgroup
section
open Matrix
variable {ι κ μ : Type} [Fintype ι] {x : ι → ℝ}
variable (κ) in
abbrev intVectors : AddSubgroup (κ → ℝ) := ((Int.castAddHom ℝ).compLeft κ).range
theorem mem_intVectors_iff {y : κ → ℝ} : y ∈ intVectors κ ↔ ∀ k, ∃ n : ℤ, n = y k := by
  simp [funext_iff, Classical.skolem]
theorem mulVec_mem_intVectors (φ : Matrix κ ι ℤ) (hx : x ∈ intVectors ι) :
    φ.map (↑) *ᵥ x ∈ intVectors κ := by
  obtain ⟨l, rfl⟩ := hx
  exact ⟨φ *ᵥ l, intCast_comp_mulVec ..⟩
abbrev Matrix.torusKer (φ : Matrix κ ι ℤ) : AddSubgroup (ι → ℝ) :=
  (intVectors κ).comap (φ.map (↑)).mulVecLin.toAddMonoidHom
theorem Matrix.mem_torusKer_nsmul {φ : Matrix κ ι ℤ} {n : ℕ} :
    x ∈ (n • φ).torusKer ↔ n • x ∈ φ.torusKer := by
  simp [Matrix.map_smul ((↑) : ℤ → ℝ) n (by simp), -nsmul_eq_mul]
theorem Matrix.mem_torusKer_mul [Fintype κ] {χ : Matrix μ κ ℤ} {φ : Matrix κ ι ℤ} :
    x ∈ (χ * φ).torusKer ↔ φ.map (↑) *ᵥ x ∈ χ.torusKer := by
  simp [map_mul_intCast]
theorem Matrix.torusKer_le_torusKer_mul [Fintype κ] (χ : Matrix μ κ ℤ) (φ : Matrix κ ι ℤ) :
    φ.torusKer ≤ (χ * φ).torusKer :=
  fun _ hx ↦ mem_torusKer_mul.2 (mulVec_mem_intVectors χ hx)
theorem exists_intCast_eq_of_mulVec_mem_intVectors {A : Matrix κ ι ℝ}
    (mem : ∀ l ∈ intVectors ι, A *ᵥ l ∈ intVectors κ) :
    ∃ ρ : Matrix κ ι ℤ, ρ.map (↑) = A :=
  exists_map_eq_of_mulVec_comp (Int.castRingHom ℝ) fun a ↦ mem _ ⟨a, rfl⟩
theorem Matrix.exists_eq_nsmul {X : Matrix κ ι ℤ} {m : ℕ} [NeZero m]
    (kills : ∀ a : ι → ℤ, (a · / m : ι → ℝ) ∈ X.torusKer) : ∃ Y, X = m • Y := by
  obtain ⟨Y, eq⟩ : ∃ Y : Matrix κ ι ℤ, Y.map (↑) = (m : ℝ)⁻¹ • X.map ((↑) : ℤ → ℝ) := by
    refine exists_intCast_eq_of_mulVec_mem_intVectors ?_
    rintro _ ⟨a, rfl⟩
    simpa [smul_mulVec, ← mulVec_smul, div_eq_inv_mul] using! kills a
  have real : X.map ((↑) : ℤ → ℝ) = (m • Y).map (↑) := by
    simp [Matrix.map_smul, eq, ← Nat.cast_smul_eq_nsmul ℝ, NeZero.ne]
  exact ⟨Y, map_injective Int.cast_injective real⟩
theorem eq_zero_of_forall_smul_mem_intVectors (mem : ∀ t : ℝ, t • x ∈ intVectors ι) : x = 0 := by
  by_contra ne
  have countable : {t : ℝ | t • x ∈ intVectors ι}.Countable :=
    (Set.countable_range _).preimage (smul_left_injective ℝ ne)
  exact Set.not_countable_univ (countable.mono fun t _ ↦ mem t)
theorem Matrix.eq_zero_of_forall_mulVec_mem_intVectors [Fintype κ] {A : Matrix κ ι ℝ}
    (mem : ∀ x, A *ᵥ x ∈ intVectors κ) : A = 0 := by
  classical
  refine ext_iff_mulVec.2 fun x ↦ (eq_zero_of_forall_smul_mem_intVectors fun t ↦ ?_).trans
    (zero_mulVec x).symm
  simpa only [mulVec_smul] using mem (t • x)
theorem eq_zero_of_relIndex_intVectors_ne_zero {H : AddSubgroup (ι → ℝ)}
    (finite : (intVectors ι).relIndex H ≠ 0) (mem : ∀ t : ℝ, t • x ∈ H) : x = 0 := by
  refine (nsmul_eq_zero_iff_right finite).1 (eq_zero_of_forall_smul_mem_intVectors fun t ↦ ?_)
  rw [smul_comm]
  exact (intVectors ι).nsmul_relIndex_mem (mem t)
open AddSubgroup in
theorem Matrix.relIndex_torusKer [DecidableEq ι] (B : Matrix ι ι ℤ) :
    (intVectors ι).relIndex B.torusKer = B.det.natAbs := by
  by_cases det_eq : B.det = 0
  ·
    obtain ⟨w, w_ne, zero⟩ : ∃ w ≠ 0, B.map ((↑) : ℤ → ℝ) *ᵥ w = 0 :=
      exists_mulVec_eq_zero_iff.2 (by simp [← Int.cast_det, det_eq])
    rw [det_eq, Int.natAbs_zero]
    by_contra finite
    exact w_ne (eq_zero_of_relIndex_intVectors_ne_zero finite (by simp [zero]))
  obtain ⟨injective, onto⟩ := bijective_mulVec_map_intCast det_eq
  let f := (B.map ((↑) : ℤ → ℝ)).mulVecLin.toAddMonoidHom
  have image : ((intVectors ι).map f).comap ((Int.castAddHom ℝ).compLeft ι) =
      B.mulVecLin.range.toAddSubgroup := by
    ext l
    simp [f, AddMonoidHom.compLeft, ← intCast_comp_mulVec, Int.cast_injective.comp_left.eq_iff]
  rw [← relIndex_map_map_of_injective (f := f) _ _ injective, map_comap_eq_self_of_surjective onto,
    ← index_comap, image]
  exact natCard_quotient_range_mulVecLin det_eq
theorem AddSubgroup.exists_eq_torusKer {H : AddSubgroup (ι → ℝ)}
    (closed : IsClosed (H : Set (ι → ℝ))) (lattice : intVectors ι ≤ H) :
    ∃ (m : ℕ) (ψ : Matrix (Fin m) ι ℤ),
      LinearIndependent ℝ (ψ.map ((↑) : ℤ → ℝ)).row ∧ H = ψ.torusKer := by
  classical
  let dual (y : ι → ℝ) := (zmultiples (1 : ℝ)).toIntSubmodule.comap (Fintype.linearCombination ℤ y)
  have mem_dual {y c} : c ∈ dual y ↔ (↑) ∘ c ⬝ᵥ y ∈ zmultiples (1 : ℝ) := by
    simp [dual, Fintype.linearCombination_apply, dotProduct, ← SetLike.mem_coe]
  let Λ := ⨅ x : H, dual x
  let b := Module.finBasis ℤ Λ
  let ψ := of (Λ.subtype ∘ b)
  have independent : LinearIndependent ℝ fun k ↦ algebraMap ℤ ℝ ∘ (Λ.subtype ∘ b) k :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' _ Λ.ker_subtype)
  have mem_iff (y) : y ∈ ψ.torusKer ↔ Λ ≤ dual y :=
    calc y ∈ ψ.torusKer ↔ ∀ k, ψ k ∈ dual y := mem_intVectors_iff.trans <| by
          simp [mem_dual, mem_zmultiples_iff, mulVec, dotProduct]
      _ ↔ Λ ≤ dual y := by
          rw [← Submodule.comap_subtype_eq_top, Submodule.eq_top_iff_forall_basis_mem b]
          rfl
  refine ⟨_, ψ, independent, le_antisymm
    (fun x hx ↦ (mem_iff x).2 (iInf_le_of_le ⟨x, hx⟩ le_rfl)) fun y hy ↦ ?_⟩
  have integer : Λ ≤ dual y := (mem_iff y).1 hy
  exact closed.closure_subset <| mem_closure_of_intCast_mem (lattice ⟨·, rfl⟩) fun l hl ↦
    mem_dual.1 (integer (by simpa [Λ, mem_dual] using hl))
end

-- Lib.Polynomial.ProjectiveLine.Expansion
section
open Polynomial OnePoint Matrix
theorem Polynomial.pow_sub_dvd_coeff {A : Type*} [CommRing A] {π : A} {c : A[X]}
    (hc : π ∣ c.coeff 0) (g : A[X]) (m l : ℕ) : π ^ (m - l) ∣ (c ^ m * g).coeff l := by
  have factor : ∀ (o : Option (Fin m)) k,
      (o.elim g fun _ => c).coeff k ∈ Ideal.span {π} ^ ((o.elim 0 fun _ => 1) - k) := by
    rintro (_ | _) (_ | k) <;> simp [Ideal.mem_span_singleton, hc]
  simpa [mul_comm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    coeff_prod_mem_ideal_pow_tsub .univ _ _ _ (fun o _ => factor o) l
namespace MvPolynomial
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {P Q : MvPolynomial ι R}
  {v : ι → R} {k : ℕ}
variable (v k) in
noncomputable def polar : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  (Polynomial.lcoeff _ k).restrictScalars R ∘ₗ (onLine X v).toLinearMap
theorem aeval_polar (y : ι → A) : aeval y (polar v k P) = (onLine y v P).coeff k := by
  have eq : (Polynomial.mapAlgHom (aeval y)).comp (onLine X v) = onLine y v :=
    algHom_ext (by simp [Algebra.smul_def])
  simp [← eq, polar]
theorem IsHomogeneous.polar [Finite ι] {d : ℕ} (hP : P.IsHomogeneous (k + d)) :
    (polar v k P).IsHomogeneous d := by
  have eq : (optionEquivLeft R ι).symm (onLine X v P) =
      P.aeval fun i => X (.some i) + C (v i) * X none := by
    rw [onLine, ← AlgEquiv.coe_toAlgHom, comp_aeval_apply]
    simp [optionEquivLeft, C_mul']
  refine .coeff_isHomogeneous_of_optionEquivLeft_symm ?_ k d (one_mul _).symm
  exact eq ▸ hP.aeval _ fun i => (isHomogeneous_X ..).add (isHomogeneous_C_mul_X ..)
theorem pow_sub_dvd_polar (j : ℕ) : Q ^ (j - k) ∣ polar v k (Q ^ j * P) := by
  simpa [polar] using Polynomial.pow_sub_dvd_coeff (c := onLine X v Q)
    (by simp [coeff_zero_onLine]) (onLine X v P) j k
end MvPolynomial
open MvPolynomial (IsHomogeneous bind₁ onLine polar isHomogeneous_X isHomogeneous_X_pow)
namespace ParabolicBundle
variable {A : Type} [CommRing A]
def IsSection (e : ℕ) (F : (MvPolynomial (Fin 2) A)) : Prop := ∃ n, n + 1 = e ∧ F.IsHomogeneous n
noncomputable def monomials (e : ℕ) (j : Fin e) : (MvPolynomial (Fin 2) A) := .X 0 ^ (j : ℕ) * .X 1 ^ (e - 1 - j)
noncomputable def expansion {ι : Type} (γ : Matrix ι (Fin 2) A) : MvPolynomial ι A →ₐ[A] A[X] :=
  onLine (γ · 1) (γ · 0)
theorem expansion_bind₁ {ι : Type} (γ : Matrix ι (Fin 2) A) (δ : Matrix (Fin 2) (Fin 2) A) (F) :
    expansion δ (bind₁ γ.toMvPolynomial F) = expansion (γ * δ) F := by
  have eq : (expansion δ).comp (bind₁ γ.toMvPolynomial) = expansion (γ * δ) := by
    ext1 i
    simp [expansion, Matrix.toMvPolynomial, Matrix.mul_apply, ← MvPolynomial.C_mul_X_eq_monomial,
      smul_eq_C_mul]
    ring
  exact congr($eq F)
variable (s : OnePoint A)
def frame : GL (Fin 2) A where
  val := s.elim !![0, 1; 1, 0] (!![1, ·; 0, 1])
  inv := s.elim !![0, 1; 1, 0] (!![1, -·; 0, 1])
  val_inv := by cases s <;> simp [one_fin_two]
  inv_val := by cases s <;> simp [one_fin_two]
theorem val_frame :
    (frame s).val = s.elim !![0, 1; 1, 0] (!![1, ·; 0, 1]) := rfl
theorem val_inv_frame :
    ((frame s)⁻¹).val = s.elim !![0, 1; 1, 0] (!![1, -·; 0, 1]) := rfl
noncomputable def localParameter : (MvPolynomial (Fin 2) A) := s.elim (.X 1) (.X 0 - .C · * .X 1)
noncomputable def localUnit : (MvPolynomial (Fin 2) A) := s.elim (.X 0) fun _ => .X 1
noncomputable def localExpansion : (MvPolynomial (Fin 2) A) →ₐ[A] A[X] := expansion (frame s).1
noncomputable def valueAt : (MvPolynomial (Fin 2) A) →ₐ[A] A := MvPolynomial.aeval (frame s · 1)
variable {e k : ℕ} {F Q : (MvPolynomial (Fin 2) A)}
@[simp] theorem coeff_zero_localExpansion : (localExpansion s F).coeff 0 = valueAt s F :=
  MvPolynomial.coeff_zero_onLine ..
theorem map_frame {B : Type} [CommRing B] (f : A →+* B) :
    (frame s).1.map f = frame (s.map f) := by
  cases s <;> simp [val_frame, ← Matrix.ext_iff]
theorem frame_smul_zero {K : Type} [Field K] [DecidableEq K] (s : OnePoint K) :
    frame s • ((0 : K) : OnePoint K) = s := by
  cases s <;> simp [smul_some_eq_ite, val_frame]
@[simp] theorem expansion_one : expansion 1 = MvPolynomial.aeval ![(X : A[X]), 1] :=
  MvPolynomial.algHom_ext (by simp [expansion])
@[simp] theorem localExpansion_coe (c : A) :
    localExpansion (c : OnePoint A) = MvPolynomial.aeval ![X + C c, 1] :=
  MvPolynomial.algHom_ext (by simp [localExpansion, expansion, val_frame, add_comm])
@[simp] theorem localExpansion_infty :
    localExpansion (∞ : OnePoint A) = MvPolynomial.aeval ![1, X] :=
  MvPolynomial.algHom_ext (by simp [localExpansion, expansion, val_frame])
theorem toMvPolynomial_inv_frame :
    (frame s)⁻¹.1.toMvPolynomial = ![localParameter s, localUnit s] := by
  cases s <;> simp [val_inv_frame, funext_iff, Matrix.toMvPolynomial, localParameter, localUnit,
    ← MvPolynomial.C_mul_X_eq_monomial, sub_eq_add_neg, -coe_units_inv]
@[simp] theorem localExpansion_localParameter : localExpansion s (localParameter s) = X := by
  cases s <;> simp [localParameter]
@[simp] theorem localExpansion_localUnit : localExpansion s (localUnit s) = 1 := by
  cases s <;> simp [localUnit]
@[simp] theorem valueAt_localUnit : valueAt s (localUnit s) = 1 := by
  simp [← coeff_zero_localExpansion]
@[simp] theorem valueAt_X (i) : valueAt s (.X i) = s.elim ![1, 0] (![·, 1]) i := by
  cases s <;> fin_cases i <;> simp [valueAt, val_frame]
@[simp] theorem valueAt_localParameter_eq_zero [Nontrivial A] {s t : OnePoint A} :
    valueAt s (localParameter t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [localParameter, sub_eq_zero]
theorem isHomogeneous_localParameter : (localParameter s).IsHomogeneous 1 := by
  simpa only [toMvPolynomial_inv_frame] using! (frame s)⁻¹.1.toMvPolynomial_isHomogeneous 0
theorem isHomogeneous_localUnit : (localUnit s).IsHomogeneous 1 :=
  s.rec (isHomogeneous_X ..) fun _ => isHomogeneous_X ..
theorem isHomogeneous_prod_localParameter {ι : Type*} (ν : ι → OnePoint A)
    (m : ι → ℕ) (I : Finset ι) :
    (∏ v ∈ I, localParameter (ν v) ^ m v).IsHomogeneous (∑ v ∈ I, m v) :=
  .prod _ _ _ fun v _ => by simpa using (isHomogeneous_localParameter (ν v)).pow (m v)
variable {s}
theorem isSection_monomials (j : Fin e) : IsSection e (monomials e j : (MvPolynomial (Fin 2) A)) :=
  ⟨_, by omega, (isHomogeneous_X_pow ..).mul (isHomogeneous_X_pow ..)⟩
theorem IsSection.mul {e' : ℕ} (hF : IsSection e F) (hQ : Q.IsHomogeneous k)
    (degree : e + k = e' := by rfl) : IsSection e' (Q * F) :=
  let ⟨_, eq, hF⟩ := hF
  ⟨_, by omega, hQ.mul hF⟩
theorem IsSection.bind₁ (hF : IsSection e F) (γ : Matrix (Fin 2) (Fin 2) A) :
    IsSection e (bind₁ γ.toMvPolynomial F) :=
  hF.imp fun _ => .imp_right fun hF => by simpa using hF.aeval _ γ.toMvPolynomial_isHomogeneous
theorem IsSection.eq_sum_monomials (hF : IsSection e F) :
    F = ∑ j : Fin e, (expansion 1 F).coeff j • monomials e j := by
  obtain ⟨n, rfl, hF⟩ := hF
  calc F = (expansion 1 F).homogenize n := (homogenize_eq_of_isHomogeneous hF (by simp)).symm
    _ = _ := by
        rw [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
        simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Algebra.smul_def, monomials]
theorem IsSection.polar {v} (hF : IsSection (e + k + 1) F) : IsSection (e + 1) (polar v k F) := by
  obtain ⟨n, degree, hF⟩ := hF
  obtain rfl : n = k + e := by omega
  exact ⟨e, rfl, hF.polar⟩
theorem polar_localParameter_infty_pow_mul (finite : s ≠ ∞) (j : ℕ) :
    polar (frame s · 0) k (localParameter ∞ ^ j * F) =
      localParameter ∞ ^ j * polar (frame s · 0) k F := by
  cases s <;> simp_all [polar, localParameter, val_frame, ← coeff_C_mul]
end ParabolicBundle
end

-- New.Model.Gaussian.Layout.Sums
section
open Finset Tensor Real Discrete Gaussian Layout TopologicalSpace MulAction
open Fintype (card)
variable {K Ω ι : Type} [ValuedSeminormedRing K] (F : GeodesicFunctional K)
namespace Tensor.GeodesicFunctional
theorem two_mul_ghzRateOn_triangle_le (p q r : Plane) :
    2 * F.ghzRateOn {p, q, r} ≤ F.dist p q + F.dist q r + F.dist r p := by
  refine le_of_mul_le_mul_right
    (le_of_forall_nat_mul_le_add (c := F.dist r p * log 2) fun n => exp_le_exp.1 ?_)
    (log_pos one_lt_two)
  let A (n : ℕ) := Fin (2 ^ n)
  let side (p q : Plane) (n : ℕ) := discreteOn {p, q} (A n)
  let L := ((side p q n).prod (side q r n)).prod (side r p (n + 1))
  let solve (w : A n × A n) : _ × A (n + 1) := (w, ⟨w.1 + w.2, by omega⟩)
  let f : Fin 3 → (A n × A n) × A (n + 1) → ℤ := ![fun ((x, _), z) => z * (z - 2 * x),
    fun ((x, y), _) => (x + y) ^ 2, fun ((_, y), z) => -2 * y * z]
  have square (x y z) : ∑ i, f i ((x, y), z) = (z - (x + y)) ^ 2 := by
    simp [f, Fin.sum_univ_three]
    ring
  have knows (i) : L.partitionAt (![p, q, r] i) ≤ .ker (f i) := by
    fin_cases i <;> simp +contextual [f, L, side, Setoid.le_def]
  calc exp (n * (2 * F.ghzRateOn {p, q, r} * log 2))
    _ = (discreteOn {p, q, r} (A n × A n)).size F 1 := by
        simp [A, size_discreteOn, ← sq]
        ring
    _ = L.size F fun s => if ∑ i, f i s = 0 then 1 else 0 := by
        refine .symm (size_eq_of_injective F (f := solve)
          (fun _ _ => congrArg Prod.fst) ?_ ?_ ?_) <;>
          simp [A, L, side, solve, square, Fin.ext_iff] <;> grind
    _ ≤ L.size F 1 := size_ite_le_of_sum_nonneg F (p := ![p, q, r]) knows
        fun _ _ => square .. ▸ sq_nonneg _
    _ = (side p q n).size F 1 * (side q r n).size F 1 * (side r p (n + 1)).size F 1 := by
        simp only [← size_prod, kron_one]
        rfl
    _ = _ := by
        simp [A, side, size_discreteOn, F.ghzRateOn_pair, ← exp_add]
        ring
end Tensor.GeodesicFunctional
namespace Gaussian.Layout
variable [Fintype Ω] [Fintype ι] {L : Layout Ω} {μ : Ω → K} {b : ℝ}
variable (L ι) in
abbrev indexed : Layout (Ω × ι) := L.prod (discreteOn L.support ι)
theorem size_indexed (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) :
    (L.indexed ι).size F (fun s => μ s.2 s.1) =
      (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  classical
  set V := F.ghzRateOn L.support
  let D := L.indexed ι
  let a (i) := L.size F (μ i) ^ V⁻¹
  have nonneg (i) : 0 ≤ a i := rpow_nonneg (size_nonneg ..) _
  let part {n} (v : Fin n → ι) (s : Fin n → Ω × ι) :=
    if rearrangements (Prod.snd ∘ s) = rearrangements v then ∏ l, μ (s l).2 (s l).1 else 0
  have copies {n} (v : Fin n → ι) : (D.pow n).size F (part v) =
      ((L.pow n).indexed (rearrangements v)).size F fun z => ∏ l, μ (v l) (z.1 l) := by
    let κ : Partitions L.support Ω := fun p => L.partitionAt p
    have power : (D.pow n).partitionAt = (Partitions.pi fun _ => κ.prod ⊥).push Subtype.val :=
      Partitions.eq_push_val (fun _ hp => partitionAt_of_notMem _ (by simpa [D] using hp))
        (by simp +contextual [D, κ])
    have sum : ((L.pow n).indexed (rearrangements v)).partitionAt =
        ((Partitions.pi fun _ => κ).prod ⊥).push Subtype.val :=
      Partitions.eq_push_val (fun _ hp => partitionAt_of_notMem _ (by simpa using hp))
        (by simp +contextual [κ])
    obtain ⟨ge, le⟩ := isSimulatedBy_pow_ite_rearrangements (κ := κ) (μ := μ) v
    apply le_antisymm <;> apply size_le_of_isSimulatedBy <;> rw [power, sum]
    · exact le.push _
    · exact ge.push _
  have type {n} (v : Fin n → ι) :
      (D.pow n).size F (part v) ^ V⁻¹ = card (rearrangements v) * ∏ l, a (v l) :=
    calc _ = ((∏ l, L.size F (μ (v l))) * exp (V * log (card (rearrangements v)))) ^ V⁻¹ := by
          rw [copies, ← size_eq_prod (X := L.pow n) F _ _ (.refl _) fun _ _ _ => .rfl,
            ← size_prod_discreteOn]
          rfl
      _ = _ := by
          rw [mul_comm, mul_comm V, exp_mul, exp_log (by positivity)]
          simp [a, mul_rpow, prod_nonneg, size_nonneg, finsetProd_rpow, rpow_nonneg, pos.ne']
  have sum_nonneg := sum_nonneg fun i (_ : i ∈ univ) => nonneg i
  apply le_antisymm
  ·
    refine size_le_of_types F (fun s => rearrangements (Prod.snd ∘ s))
      (fun σ s => orbit_smul σ (Prod.snd ∘ s)) (by positivity) fun n s => ?_
    have root : (D.pow n).size F (part (Prod.snd ∘ s)) ^ V⁻¹ ≤ (∑ i, a i) ^ n :=
      (type _).trans_le (rearrangements.card_mul_prod_le _ nonneg)
    rwa [rpow_pow_comm sum_nonneg, ← rpow_inv_le_iff_of_pos (size_nonneg ..) (by positivity) pos]
  rw [← le_rpow_inv_iff_of_pos sum_nonneg (size_nonneg ..) pos]
  refine sum_le_of_card_mul_prod_le (rpow_nonneg (size_nonneg ..) _) fun n v => ?_
  let Z := D.size F fun s => μ s.2 s.1
  have part_le : (D.pow n).size F (part v) ≤ Z ^ n := by
    have knows : (D.pow n).partitionAt L.support.nonempty.some ≤ .ker (Prod.snd ∘ ·) :=
      fun _ _ known => funext fun l => (known l).2 L.support.nonempty.some_mem
    rw [← size_pow]
    exact size_ite_le_of_le_ker F fun _ _ known => congrArg (rearrangements · = _) (knows known)
  calc _ = (D.pow n).size F (part v) ^ V⁻¹ := (type v).symm
    _ ≤ (Z ^ n) ^ V⁻¹ := rpow_le_rpow (size_nonneg ..) part_le (by positivity)
    _ = (Z ^ V⁻¹) ^ n := (rpow_pow_comm (size_nonneg ..) ..).symm
theorem size_sum_le (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) : L.size F (∑ i, μ i) ≤
    (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  rw [← size_indexed F pos]
  exact size_le_of_isSimulatedBy F (.sum μ (discreteOn L.support ι).partitionAt)
theorem rpow_sum_le_size_of_triangular {n : ℕ} {c c' : Ω → Fin n} {p q : Plane}
    (hc : L.partitionAt p ≤ .ker c) (hc' : L.partitionAt q ≤ .ker c')
    (either : ∀ z ∈ L.support, L.partitionAt z ≤ .ker c ∨ L.partitionAt z ≤ .ker c')
    (triangular : ∀ s, μ s ≠ 0 → c' s ≤ c s) (pos : 0 < F.ghzRateOn L.support) :
    (∑ m, L.size F (fun s => if c s = m ∧ c' s = m then μ s else 0) ^ (F.ghzRateOn L.support)⁻¹) ^
      F.ghzRateOn L.support ≤ L.size F μ := by
  classical
  let f : Fin 2 → Ω → ℤ := ![(c ·), (-c' ·)]
  have numbers : ∀ i, L.partitionAt (![p, q] i) ≤ .ker (f i) := Fin.forall_fin_two.2
    ⟨fun _ _ same => (have eqStep1 := hc same; congr((($eqStep1) : ℤ))), fun _ _ same => (have eqStep1 := hc' same; congr(-(($eqStep1) : ℤ)))⟩
  let ν (s : Ω) : K := if c s = c' s then μ s else 0
  have degenerate : L.size F ν ≤ L.size F μ := by
    simpa [f, add_neg_eq_zero, Fin.val_inj] using
      size_ite_le_of_sum_nonneg F numbers (by simpa [f] using triangular)
  have diagonal {s} (ne : ν s ≠ 0) : c s = c' s := (ite_ne_right_iff.1 ne).1
  have knows (z) (hz : z ∈ L.support) {s t} (hs : ν s ≠ 0) (ht : ν t ≠ 0)
      (known : L.partitionAt z s t) : c s = c t :=
    (either z hz).elim (· known) fun le => (diagonal hs).trans ((le known).trans (diagonal ht).symm)
  rw [← size_indexed F pos]
  refine (size_eq_of_injective F (f := fun s => (s, c s)) (fun _ _ => congrArg Prod.fst)
    ?support ?coeff fun z s t hs ht => ?known).trans_le degenerate
  case support => grind
  case coeff => grind
  case known => exact and_iff_left_of_imp fun known hz => knows z hz hs ht known
end Gaussian.Layout
end

-- Lib.GeometryOfNumbers.Kronecker
section
open Finset FourierTransform
open Fintype (card)
namespace Real
variable {ι : Type} [Fintype ι]
theorem fourierChar_surjective : Function.Surjective 𝐞 :=
  Circle.exp_surjective.comp (mul_left_surjective₀ two_pi_pos.ne')
theorem fourierChar_eq_one {x : ℝ} : (𝐞 x : ℂ) = 1 ↔ x ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
  rw [Circle.coe_eq_one]
  simp [fourierChar_apply', Circle.exp_eq_one, mul_comm _ x, eq_comm (a := x),
    AddSubgroup.mem_zmultiples_iff]
theorem coe_fourierChar_pow (θ : ℝ) (m : ℕ) : (𝐞 θ : ℂ) ^ m = 𝐞 (m * θ) := by
  simp [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
theorem prod_fourierChar_zpow (θ : ι → ℝ) (c : ι → ℤ) :
    ∏ i, (𝐞 (θ i) : ℂ) ^ c i = 𝐞 (∑ i, c i * θ i) := by
  simp [fourierChar_apply, ← Complex.exp_int_mul, ← Complex.exp_sum, mul_sum, sum_mul, mul_assoc,
    mul_left_comm]
theorem norm_fourierChar_sub_one_le (x : ℝ) (n : ℤ) : ‖(𝐞 x : ℂ) - 1‖ ≤ 2 * π * |x - n| :=
  calc _ = ‖(𝐞 (x - n) : ℂ) - 1‖ := by
        simp [AddChar.map_sub_eq_div, fourierChar_eq_one.2 ⟨n, zsmul_one n⟩]
    _ ≤ _ := by
        grw [fourierChar_apply, mul_comm, norm_exp_I_mul_ofReal_sub_one_le, norm_eq_abs, abs_mul,
          abs_of_pos two_pi_pos]
theorem exists_abs_add_mul_sub_le_one_div {θ : ℝ} {r : ℚ} (close : |r.den * θ - r.num| ≤ 1 / r.den)
    (u : ℝ) : ∃ m < r.den, ∃ n : ℤ, |u + m * θ - n| ≤ 1 / r.den := by
  set q := r.den
  have : NeZero q := ⟨r.den_ne_zero⟩
  set ε := q * θ - r.num with hε
  let v := q * u + q / 2 * ε
  let k := round v
  obtain ⟨a, ha⟩ : (r.num : ZMod q) ∣ -k :=
    ((ZMod.isUnit_intCast_iff_isCoprime ..).2 r.isCoprime_num_den.symm).dvd
  let m := a.val
  obtain ⟨n, hn⟩ : (q : ℤ) ∣ r.num * m + k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp [m, ← ha])
  have pos : (0 : ℝ) < q := mod_cast r.pos
  have eq : u + m * θ - n = (v - k + (m - q / 2) * ε) / q := by
    rify at hn
    rw [eq_div_iff pos.ne']
    linear_combination hn - m * hε
  have middle : |(m : ℝ) - q / 2| ≤ q / 2 :=
    abs_sub_le_iff.2 ⟨by simpa [-ZMod.natCast_val] using a.val_le, by simp⟩
  refine ⟨m, a.val_lt, n, ?_⟩
  calc _ ≤ ((1 / 2 + q / 2 * (1 / q)) / q : ℝ) := by
        grw [eq, abs_div, abs_of_pos pos, abs_add_le, abs_sub_round, abs_mul, middle, close]
    _ = 1 / q := by field
end Real
namespace Circle
open Real
variable {ι : Type} [Fintype ι] {z y : ι → Circle}
theorem exists_norm_zpow_sub_one_le {R X : ℕ} (hR : 0 < R) (hX : 0 < X)
    (gap : ∀ l : ι → ℤ, (∀ i, (l i).natAbs ≤ R) →
      ‖∏ i, (z i : ℂ) ^ l i - 1‖ ≤ 2 * π / X → ∏ i, (z i : ℂ) ^ l i = 1) (t : ℤ) :
    ∃ k : ℤ, |t - k| ≤ (card ι + 1) ^ 3 * X ∧
      ∀ i, ‖(z i : ℂ) ^ k - 1‖ ≤ 2 * π * ((card ι + 1) ^ 3 / R) := by
  classical
  obtain ⟨θ, rfl⟩ := fourierChar_surjective.comp_left z
  simp only [Function.comp_apply, prod_fourierChar_zpow, fourierChar_eq_one] at gap ⊢
  let point (k : ℝ) (x : ι → ℝ) : Option ι → ℝ := (·.elim (k / (R * X)) x)
  let f : ℤ × (ι → ℤ) →+ (Option ι → ℝ) :=
    .mk' (fun (k, a) ↦ point k fun i ↦ k * θ i + a i) fun _ _ ↦ by
      ext (_ | i) <;> simp [point, add_div, add_mul, add_add_add_comm]
  have dot_eq (c k x) :
      c ⬝ᵥ point k x = k * (c none / (R * X)) + ∑ i, c (some i) * x i := by
    simp [point, dotProduct, field]
  have dual (c : Option ι → ℝ) (le : ∀ o, |c o| ≤ R) (integer : ∀ z ∈ f.range, c ⬝ᵥ z ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
      c ⬝ᵥ point t 0 ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_one] at integer
    have coordinate (i) : ∃ n : ℤ, n = c (some i) := by
      simpa [f, dot_eq, Pi.single_apply] using integer _ ⟨(0, Pi.single i 1), rfl⟩
    choose l space using coordinate
    obtain ⟨n, time⟩ : ∃ n : ℤ, c none / (R * X) = n - ∑ i, l i * θ i := by
      simpa [f, dot_eq, space, eq_sub_iff_add_eq, eq_comm] using integer _ ⟨(1, 0), rfl⟩
    have near : |∑ i, l i * θ i - n| ≤ 1 / X := by
      grw [abs_sub_comm, ← time, abs_div, le]
      simp [field]
    obtain ⟨p, hp⟩ : ∑ i, l i * θ i ∈ (AddSubgroup.zmultiples (1 : ℝ)) := gap l (fun i ↦ by rify [space, le])
      (by grw [norm_fourierChar_sub_one_le _ n, near, mul_one_div])
    exact ⟨t * (n - p), by simp [dot_eq, time, ← hp]⟩
  obtain ⟨_, ⟨⟨k, a⟩, rfl⟩, near⟩ := f.range.exists_pi_norm_sub_le (by positivity) dual
  have close (o) : ‖(f (k, a) - point t 0) o‖ ≤ (card ι + 1) ^ 3 / R := by
    grw [norm_le_pi_norm, norm_sub_rev, near]
    simp
  refine ⟨k, ?_, fun i ↦ ?_⟩
  · simpa [f, point, ← sub_div, abs_div, field, ← Int.cast_le (R := ℝ), mul_comm, abs_sub_comm]
      using close none
  · grw [← close (some i), ← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow,
      norm_fourierChar_sub_one_le _ (-a i)]
    simp [f, point]
theorem exists_norm_pow_sub_one_le (l : Circle) {M : ℕ} (hM : 0 < M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ ‖(l : ℂ) ^ q - 1‖ ≤ 2 * π / M ∧
      ∀ ξ : Circle, ∃ m < q, ‖(ξ : ℂ) * l ^ m - 1‖ ≤ 2 * π / q := by
  obtain ⟨θ, rfl⟩ := fourierChar_surjective l
  obtain ⟨r, near, q_le⟩ := exists_rat_abs_sub_le_and_den_le θ hM
  have small : |r.den * θ - r.num| ≤ 1 / M := by
    have numerator : (r.num : ℝ) = r.den * r := mod_cast r.den_mul_eq_num.symm
    grw [numerator, ← mul_sub, abs_mul, near]
    simp [field]
  refine ⟨r.den, r.pos, q_le, ?_, fun ξ ↦ ?_⟩
  · grw [coe_fourierChar_pow, norm_fourierChar_sub_one_le _ r.num, small, mul_one_div]
  obtain ⟨u, rfl⟩ := fourierChar_surjective ξ
  obtain ⟨m, m_lt, n, close⟩ :=
    exists_abs_add_mul_sub_le_one_div (small.trans (by gcongr)) u
  refine ⟨m, m_lt, ?_⟩
  grw [coe_fourierChar_pow, ← coe_mul, ← AddChar.map_add_eq_mul, norm_fourierChar_sub_one_le _ n,
    close, mul_one_div]
theorem mem_closure_range_pow_iff : y ∈ closure (.range fun m : ℕ ↦ z ^ m) ↔
    ∀ c : ι → ℤ, ∏ i, (z i : ℂ) ^ c i = 1 → ∏ i, (y i : ℂ) ^ c i = 1 := by
  rw [← closure_range_zpow_eq_pow]
  refine ⟨fun hy (c : ι → ℤ) hc ↦ ?_, fun hy ↦ ?_⟩
  ·
    have closed : IsClosed {w : ι → Circle | ∏ i, (w i : ℂ) ^ c i = 1} :=
      isClosed_eq (by fun_prop (disch := simp)) continuous_const
    refine closure_minimal (Set.range_subset_iff.2 fun k ↦ ?_) closed hy
    simp [zpow_comm _ k, prod_zpow, hc]
  obtain ⟨θ, rfl⟩ := fourierChar_surjective.comp_left z
  obtain ⟨η, rfl⟩ := fourierChar_surjective.comp_left y
  simp only [Function.comp_apply, prod_fourierChar_zpow, fourierChar_eq_one] at hy
  let e := 𝐞.toAddMonoidHom.compLeft ι
  let H := (AddSubgroup.zmultiples (e θ)).comap e
  have lattice (a : ι → ℤ) : (↑) ∘ a ∈ H :=
    ⟨0, funext fun i ↦ Circle.ext (fourierChar_eq_one.2 ⟨a i, zsmul_one _⟩).symm⟩
  have limit : η ∈ closure H := H.mem_closure_of_intCast_mem lattice fun l integer ↦
    hy l (integer θ (AddSubgroup.mem_zmultiples _))
  exact map_mem_closure (f := (𝐞 ∘ ·)) (by fun_prop) limit fun _ ↦ id
variable (z) in
theorem bddBelow_re_sum (a : ι → ℂ) : BddBelow (.range fun m : ℕ ↦ (∑ i, a i * z i ^ m).re) :=
  ⟨-∑ i, ‖a i‖, Set.forall_mem_range.2 fun m ↦ neg_le_of_abs_le <|
    (Complex.abs_re_le_norm _).trans (norm_sum_le_of_le _ (by simp))⟩
variable (z) in
theorem iInf_re_sum_eq_sInf (a : ι → ℂ) : ⨅ m : ℕ, (∑ i, a i * z i ^ m).re =
    sInf ((fun w ↦ (∑ i, a i * w i).re) '' closure (.range fun m : ℕ ↦ z ^ m)) := by
  refine (IsGLB.csInf_eq ?_ ((Set.range_nonempty _).closure.image _)).symm
  rw [← isGLB_iff_of_subset_of_subset_closure (Set.image_mono subset_closure)
    (image_closure_subset_closure_image (by fun_prop)), ← Set.range_comp]
  exact isGLB_ciInf (bddBelow_re_sum z a)
theorem continuous_iInf_re_sum : Continuous fun a : ι → ℂ ↦ ⨅ m : ℕ, (∑ i, a i * z i ^ m).re := by
  simp only [iInf_re_sum_eq_sInf]
  exact isClosed_closure.isCompact.continuous_sInf (by fun_prop)
variable {a : ι → ℂ} (real : ∀ m : ℕ, (∑ i, a i * z i ^ m).im = 0)
include real
theorem im_sum_eq_zero (hy : y ∈ closure (.range fun m : ℕ ↦ z ^ m)) :
    (∑ i, a i * y i).im = 0 :=
  closure_minimal (t := {w : ι → Circle | (∑ i, a i * w i).im = 0}) (Set.range_subset_iff.2 real)
    (isClosed_eq (by fun_prop) continuous_const) hy
theorem sum_mul_eq_zero_of_isMinOn (hy : y ∈ closure (.range fun m : ℕ ↦ z ^ m))
    (least : IsMinOn (fun w ↦ (∑ i, a i * w i).re) (closure (.range fun m : ℕ ↦ z ^ m)) y)
    {t : ι → ℝ} (ht : ∀ c : ι → ℤ, ∏ i, (z i : ℂ) ^ c i = 1 → ∑ i, c i * t i = 0) :
    ∑ i, a i * y i * t i = 0 := by
  let γ (r : ℝ) (i) := y i * 𝐞 (r * t i)
  have mem (r) : γ r ∈ closure (.range fun m : ℕ ↦ z ^ m) := by
    rw [mem_closure_range_pow_iff] at hy ⊢
    simp +contextual [γ, mul_zpow, prod_mul_distrib, prod_fourierChar_zpow, hy,
      mul_left_comm _ r, ← mul_sum, ht]
  have velocity (i) : HasDerivAt (a i * γ · i) (a i * y i * (t i * (2 * π * .I))) 0 := by
    simpa [γ, mul_assoc] using!
      ((hasDerivAt_fourierChar _).scomp 0 (hasDerivAt_mul_const (t i))).const_mul (a i * y i)
  have critical (L : ℂ →L[ℝ] ℝ) (min : IsLocalMin (fun r ↦ L (∑ i, a i * γ r i)) 0) :
      L (∑ i, a i * y i * (t i * (2 * π * .I))) = 0 :=
    min.hasDerivAt_eq_zero (L.hasFDerivAt.comp_hasDerivAt 0 (.fun_sum fun i _ ↦ velocity i))
  have zero : ∑ i, a i * y i * (t i * (2 * π * .I)) = 0 := Complex.ext
    (critical Complex.reCLM (.of_forall fun r ↦ by simpa [γ] using least (mem r)))
    (critical Complex.imCLM (.of_forall fun r ↦ by
      simp only [Complex.imCLM_apply, im_sum_eq_zero real (mem _), le_rfl]))
  simpa [← mul_assoc, ← sum_mul] using zero
end Circle
theorem Complex.mem_closure_range_pow {ι : Type} [Fintype ι] {x z : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    (hz : ∀ i, ‖z i‖ = 1) (relations : ∀ c : ι → ℤ, ∏ i, x i ^ c i = 1 → ∏ i, z i ^ c i = 1) :
    z ∈ closure (.range fun m : ℕ ↦ x ^ m) := by
  let x' (i) : Circle := ⟨x i, mem_sphere_zero_iff_norm.2 (hx i)⟩
  let z' (i) : Circle := ⟨z i, mem_sphere_zero_iff_norm.2 (hz i)⟩
  have limit : z' ∈ closure (.range fun m : ℕ ↦ x' ^ m) :=
    Circle.mem_closure_range_pow_iff.2 relations
  exact map_mem_closure (f := fun (w : ι → Circle) i ↦ (w i : ℂ)) (by fun_prop) limit
    (Set.forall_mem_range.2 fun m ↦ ⟨m, rfl⟩)
end
