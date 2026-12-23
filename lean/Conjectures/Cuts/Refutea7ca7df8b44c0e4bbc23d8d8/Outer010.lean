import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer006
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer008
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer009
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Rows

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for equal odd parts, with a factor at 2 charged separately in each row.
-- Math: ZeHua Lu, Prime divisors of quotients of consecutive products and a problem
-- of Erdős (2026), https://doi.org/10.5281/zenodo.25519038, Sections 4–5.
-- Source: approved Singmaster modules in Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/


open Singmaster

section Src098

namespace Paired686

/-- The common odd part is large compared with the column and both cofactor
    bounds. The final assumption discards short linear relations first. -/
def Conflict (m t : ℕ) (u v : ℕ × ℕ) : Prop :=
  (0 < u.2 ∧ 2*u.2 ≤ u.1 ∧ core u.1 u.2 = t) ∧
  (0 < v.2 ∧ 2*v.2 ≤ v.1 ∧ core v.1 v.2 = t) ∧
  m+2 ≤ u.2 ∧ u.2 ≤ v.2 ∧ u.2 ≤ t ∧
  (m:ℝ) * rowCharge v.2 u.1 v.1 ≤ Real.log t ∧
  ∀ (C : ℕ) (c d : ℤ), (c ≠ 0 ∨ d ≠ 0) →
    3*(2+2*(C+c.natAbs+d.natAbs)) < m →
      C*v.2 < (c*(u.1:ℤ)+d*(v.1:ℤ)).natAbs

def Outer : Prop :=
  ¬ ∃ (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ), ∀ m, Conflict m (t m) (u m) (v m)

theorem outer_iff_cutoff : Outer ↔ ∃ m, ∀ t u v, ¬ Conflict m t u v := by
  constructor
  · intro ho
    by_contra! h
    choose t u v hs using h
    exact ho ⟨t,u,v,hs⟩
  · rintro ⟨m,hm⟩ ⟨t,u,v,h⟩
    exact hm (t m) (u m) (v m) (h m)

theorem direction_separation {m t a b k l C : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hm : 3*(2+2*(C+c.natAbs+d.natAbs)) < m) :
    C*l < (c*(a:ℤ)+d*(b:ℤ)).natAbs :=
  h.2.2.2.2.2.2 C c d hc hm

theorem shifted_direction_nonzero {m t a b k l D u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((c.natAbs+d.natAbs)*(2*D)+c.natAbs+d.natAbs)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  intro he
  have hsep := direction_separation h hc hm
  have heq : c*(a:ℤ)+d*(b:ℤ) = c*((i:ℤ)-u)+d*((j:ℤ)-v) := by
    rw [mul_add, mul_add] at he
    rw [mul_sub, mul_sub]
    omega
  apply hsep.not_ge
  rw [heq]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc c.natAbs, Nat.mul_assoc d.natAbs, Nat.mul_assoc 2]
  have h₁ := Int.natAbs_sub_le (i:ℤ) u
  have h₂ := Int.natAbs_sub_le (j:ℤ) v
  simp only [Int.natAbs_natCast] at h₁ h₂
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem bounded_direction_nonzero {m t a b k l D A u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hc' : c.natAbs ≤ A) (hd' : d.natAbs ≤ A)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((A+A)*(2*D)+A+A)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  have hprod := Nat.mul_le_mul_right (2*D) (Nat.add_le_add hc' hd')
  exact shifted_direction_nonzero h hc hu hv hi hj (by omega)

end Paired686

end Src098

section Src099

open MvPolynomial
open scoped Classical
namespace Paired686

def normalBox (A : ℕ) : Finset ℤ :=
  (Finset.range (2*A+1)).image (fun i : ℕ => (i:ℤ) - (A:ℤ))

noncomputable def normals (m n A : ℕ) : Finset (ℤ × ℤ) :=
  ((normalBox A) ×ˢ (normalBox A)).filter (fun z => Admissible m n A z.1 z.2)

theorem normalBox_mem {A : ℕ} {b : ℤ} (h : b.natAbs ≤ A) : b ∈ normalBox A := by
  refine Finset.mem_image.mpr ⟨(b+(A:ℤ)).toNat,Finset.mem_range.mpr ?_,?_⟩ <;> omega

theorem mem_normals {m n A : ℕ} {b d : ℤ} :
    (b,d) ∈ normals m n A ↔ Admissible m n A b d := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨normalBox_mem h.1,normalBox_mem h.2.1⟩,h⟩⟩

theorem normals_card_le (m n A : ℕ) :
    (normals m n A).card ≤ (2*A+1)^2 := by
  have h : (normalBox A).card ≤ 2*A+1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  rw [normals,Nat.pow_two]
  exact (Finset.card_filter_le ..).trans
    ((Finset.card_product ..).trans_le (Nat.mul_le_mul h h))

def truncOrder (A : ℕ) : ℕ := 2*A^2 + 1

def cost (A : ℕ) : ℕ := truncOrder A + (2*A+1)^2 * (A*A)

noncomputable def lineBlock (R : Type*) [CommRing R] (m n A : ℕ) (b d : ℤ) :
    MvPolynomial (Fin 2) R :=
  ∏ t ∈ normalValues m n b d,
    ((C (b:R) * X 0 + C (d:R) * X 1 - C (t:R)) ^ A)

noncomputable def allLines (R : Type*) [CommRing R] (m n A : ℕ) :
    MvPolynomial (Fin 2) R :=
  ∏ z ∈ normals m n A, lineBlock R m n A z.1 z.2

noncomputable def multiplier (R : Type*) [CommRing R] (m n A : ℕ) :
    MvPolynomial (Fin 2) R :=
  (∏ r ∈ Finset.range m, (X 0 - C (r:R))) ^ truncOrder A * allLines R m n A

theorem map_multiplier {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R)
    (m n A : ℕ) :
    MvPolynomial.map f (multiplier S m n A) = multiplier R m n A := by
  simp only [multiplier,allLines,lineBlock,map_mul,map_prod,map_pow,map_sub,map_add,
    MvPolynomial.map_X,map_natCast,map_intCast]

variable (K : Type*) [Field K]

theorem lineBlock_eq (m n A : ℕ) (b d : ℤ) :
    lineBlock K m n A b d =
      ∏ t ∈ normalValues m n b d, line₂ (b:K) (d:K) (t:K) ^ A := rfl

theorem lineBlock_mem {m n A : ℕ} {b d : ℤ} (h : Admissible m n A b d) :
    lineBlock K m n A b d ∈ box K ((A*A)*m) ((A*A)*n) := by
  rw [lineBlock_eq]
  apply mem_box_iff.mpr
  constructor
  · apply (degreeOf_prod_le ..).trans
    by_cases hb : b = 0
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0 ≤ 0 := by
        apply (degreeOf_pow_le ..).trans
        simp [line₂_degree_left,hb]
      have hh := Finset.sum_le_card_nsmul (normalValues m n b d)
        (fun t => (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0) 0 (fun t _ => hdeg t)
      exact hh.trans (by simp)
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0 ≤ A := by
        apply (degreeOf_pow_le ..).trans
        rw [line₂_degree_left]
        split <;> simp
      apply (Finset.sum_le_card_nsmul _ _ A (fun t _ => hdeg t)).trans
      rw [smul_eq_mul, Nat.mul_comm _ A, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.2.2.2.1 hb)
  · apply (degreeOf_prod_le ..).trans
    by_cases hd : d = 0
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1 ≤ 0 := by
        apply (degreeOf_pow_le ..).trans
        simp [line₂_degree_right,hd]
      have hh := Finset.sum_le_card_nsmul (normalValues m n b d)
        (fun t => (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1) 0 (fun t _ => hdeg t)
      exact hh.trans (by simp)
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1 ≤ A := by
        apply (degreeOf_pow_le ..).trans
        rw [line₂_degree_right]
        split <;> simp
      apply (Finset.sum_le_card_nsmul _ _ A (fun t _ => hdeg t)).trans
      rw [smul_eq_mul, Nat.mul_comm _ A, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.2.2.2.2 hd)

theorem allLines_mem (m n A : ℕ) :
    allLines K m n A ∈ box K (((2*A+1)^2*(A*A))*m) (((2*A+1)^2*(A*A))*n) := by
  have hh (z : ℤ × ℤ) (hz : z ∈ normals m n A) :=
    mem_box_iff.mp (lineBlock_mem K (mem_normals.mp hz))
  rw [allLines]
  apply mem_box_iff.mpr
  constructor
  · apply (degreeOf_prod_le ..).trans
    apply (Finset.sum_le_card_nsmul _ _ ((A*A)*m) (fun z hz => (hh z hz).1)).trans
    rw [smul_eq_mul, Nat.mul_assoc ((2*A+1)^2)]
    exact Nat.mul_le_mul_right _ (normals_card_le m n A)
  · apply (degreeOf_prod_le ..).trans
    apply (Finset.sum_le_card_nsmul _ _ ((A*A)*n) (fun z hz => (hh z hz).2)).trans
    rw [smul_eq_mul, Nat.mul_assoc ((2*A+1)^2)]
    exact Nat.mul_le_mul_right _ (normals_card_le m n A)

theorem multiplier_mem (m n A : ℕ) :
    multiplier K m n A ∈ box K (cost A*m) (cost A*n) := by
  have h : (gridFactor K 0 m) ^ truncOrder A ∈ box K (truncOrder A*m) (truncOrder A*n) := by
    apply mem_box_iff.mpr
    constructor
    · apply (degreeOf_pow_le ..).trans
      rw [gridFactor_degree_self]
    · apply (degreeOf_pow_le ..).trans
      rw [gridFactor_degree_other K 0 1 m (by decide),Nat.mul_zero]
      exact Nat.zero_le _
  rw [cost,Nat.add_mul,Nat.add_mul]
  exact box_mul h (allLines_mem K m n A)

theorem multiplier_integral_degree (m n A : ℕ) :
    (multiplier ℤ m n A).degreeOf 0 ≤ cost A*m ∧
    (multiplier ℤ m n A).degreeOf 1 ≤ cost A*n := by
  have h := mem_box_iff.mp (multiplier_mem ℚ m n A)
  rw [← map_multiplier (Int.castRingHom ℚ),degreeOf_def,degreeOf_def,
    degrees_map_of_injective _ (Int.cast_injective (α := ℚ))] at h
  rw [degreeOf_def, degreeOf_def]
  exact h

theorem admissible_power_dvd {m n A e : ℕ} {b d t : ℤ}
    (h : Admissible m n A b d) (ht : t ∈ normalValues m n b d) (he : e ≤ A) :
    line₂ (b:K) (d:K) (t:K) ^ e ∣ allLines K m n A := by
  have h₁ : line₂ (b:K) (d:K) (t:K) ^ A ∣ lineBlock K m n A b d := by
    rw [lineBlock_eq]
    exact Finset.dvd_prod_of_mem (fun t : ℤ => line₂ (b:K) (d:K) (t:K) ^ A) ht
  have h₂ := Finset.dvd_prod_of_mem (fun z : ℤ × ℤ => lineBlock K m n A z.1 z.2)
    (mem_normals.mpr h)
  rw [allLines]
  exact (pow_dvd_pow (line₂ (b:K) (d:K) (t:K)) he).trans (h₁.trans h₂)

end Paired686

end Src099

section Src100

namespace Paired686

private theorem exists_avoid_submodules {K M ι : Type*} [Field K] [Infinite K]
    [AddCommGroup M] [Module K M] (W : Submodule K M)
    (U : ι → Submodule K M) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ x ∈ W, x ∉ U i) :
    ∃ x ∈ W, ∀ i ∈ s, x ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx, hxs⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy, hya⟩ := h a (Finset.mem_insert_self a s)
    let B (i : ι) : Set K := {t | x + t • y ∈ U i}
    have hB : ∀ i ∈ insert a s, (B i).Finite := by
      intro i hi
      by_cases hyi : y ∈ U i
      · have hi' : i ∈ s := by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact (hya hyi).elim
          · exact hi'
        have h0 : B i = ∅ := by
          ext t
          refine ⟨fun ht => ?_, fun ht => ht.elim⟩
          have hm := (U i).sub_mem ht ((U i).smul_mem t hyi)
          rw [add_sub_cancel_right] at hm
          exact (hxs i hi' hm).elim
        simp [h0]
      · apply Set.Subsingleton.finite
        intro t ht u hu
        by_contra htu
        have H := (U i).sub_mem ht hu
        change (x + t • y) - (x + u • y) ∈ U i at H
        rw [add_sub_add_left_eq_sub, ← sub_smul] at H
        have H' := (U i).smul_mem (t-u)⁻¹ H
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr htu), one_smul] at H'
        exact hyi H'
    have hF : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), B i).Finite :=
      (Finset.finite_toSet _).biUnion hB
    obtain ⟨t, ht⟩ := hF.exists_notMem
    refine ⟨x + t • y, W.add_mem hx (W.smul_mem t hy), ?_⟩
    intro i hi hm
    exact ht (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hm⟩⟩)

section Avoidance
variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A]
    [UniqueFactorizationMonoid A]

theorem exists_isRelPrime_in_submodule {P : A} (h0 : P ≠ 0) {W : Submodule K A}
    (h : ∀ r : A, Irreducible r → r ∣ P → ∃ q ∈ W, ¬ r ∣ q) :
    ∃ Q ∈ W, IsRelPrime P Q := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  let U (r : A) : Submodule K A := (Ideal.span ({r} : Set A)).restrictScalars K
  have hU (r q : A) : q ∈ U r ↔ r ∣ q := Ideal.mem_span_singleton
  obtain ⟨Q,hQ,havoid⟩ := exists_avoid_submodules W U s (fun r hr => by
    have hm : r ∈ UniqueFactorizationMonoid.normalizedFactors P := Multiset.mem_toFinset.mp hr
    obtain ⟨q,hq,hnot⟩ := h r (UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hm)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm)
    exact ⟨q,hq,fun hu => hnot ((hU r q).mp hu)⟩)
  refine ⟨Q,hQ,(UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h0).mpr ?_⟩
  intro r hrP hrQ hr
  obtain ⟨q,hq,ha⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
    h0 hr.irreducible hrP
  exact havoid q (Multiset.mem_toFinset.mpr hq) ((hU q Q).mpr (ha.dvd'.trans hrQ))

theorem exists_nonzero_isRelPrime_in_submodule {P : A} (h0 : P ≠ 0) {W : Submodule K A}
    (hP : P ∈ W) (h : ∀ r : A, Irreducible r → r ∣ P → ∃ q ∈ W, ¬ r ∣ q) :
    ∃ Q ∈ W, Q ≠ 0 ∧ IsRelPrime P Q := by
  obtain ⟨Q,hQ,hrel⟩ := exists_isRelPrime_in_submodule h0 h
  by_cases hq : Q = 0
  · subst Q
    exact ⟨P,hP,h0,(isRelPrime_zero_right.mp hrel).isRelPrime_left⟩
  · exact ⟨Q,hQ,hq,hrel⟩
end Avoidance

theorem exists_common_factor_and_primitive_family {A ι : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Fintype ι] [Nonempty ι] (F : ι → A)
    (hF : ∀ i, F i ≠ 0) :
    ∃ D : A, ∃ G : ι → A, (∀ i, F i = D * G i) ∧
      (∀ r, Irreducible r → ∃ i, ¬ r ∣ G i) := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let D := Finset.univ.gcd F
  have hD (i : ι) : D ∣ F i := Finset.gcd_dvd (Finset.mem_univ i)
  have hD0 : D ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ne_zero_of_dvd_ne_zero (hF i) (hD i)
  choose G hG using hD
  refine ⟨D,G,hG,?_⟩
  intro r hr
  by_contra! hall
  have hd : D * r ∣ D := by
    apply Finset.dvd_gcd_iff.mpr
    intro i _
    rw [hG i, mul_dvd_mul_iff_left hD0]
    exact hall i
  have he : D*r ∣ D*1 := by simpa using hd
  rw [mul_dvd_mul_iff_left hD0] at he
  exact hr.not_isUnit (isUnit_of_dvd_one he)

end Paired686

end Src100

section Src101

open Module MvPolynomial
namespace Paired686

variable {K : Type*} [Field K]

theorem filtered_finrank {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V)
    [Module.Finite K S] :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

theorem finite_of_exhaustion {V : Type*} [AddCommGroup V] [Module K V]
    (S : ℕ → Submodule K V) [∀ n, Module.Finite K (S n)]
    (hmono : Monotone S) (hex : ∀ v : V, ∃ n, v ∈ S n) (B : ℕ)
    (hB : ∀ n, finrank K (S n) ≤ B) : Module.Finite K V ∧ finrank K V ≤ B := by
  classical
  let P : ℕ → Prop := fun m => ∃ n, finrank K (S n) = m
  have hmax : P (Nat.findGreatest P B) := Nat.findGreatest_spec (hB 0) ⟨0,rfl⟩
  obtain ⟨n,hn⟩ := hmax
  have hle (m : ℕ) : finrank K (S m) ≤ finrank K (S n) := by
    rw [hn]
    exact Nat.le_findGreatest (hB m) (show P _ from ⟨m,rfl⟩)
  have hsurj : Function.Surjective (S n).subtype := by
    intro v
    obtain ⟨m,hm⟩ := hex v
    have hs : S n = S (max n m) :=
      Submodule.eq_of_le_of_finrank_le (hmono (le_max_left _ _)) (hle _)
    have hv : v ∈ S n := hs.symm ▸ (hmono (le_max_right n m) hm)
    exact ⟨⟨v,hv⟩,rfl⟩
  exact ⟨Module.Finite.of_surjective _ hsurj,
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans (hB n)⟩

variable {P Q : MvPolynomial (Fin 2) K}

theorem intersection_multiples_le (hp : P ≠ 0) (hq : Q ≠ 0)
    (hrel : IsRelPrime P Q) (u v : ℕ) :
    multiples P (Q.degreeOf 0+u) (Q.degreeOf 1+v) ⊓
      multiples Q (P.degreeOf 0+u) (P.degreeOf 1+v) ≤ multiples (P*Q) u v := by
  intro H hH
  have hbox := multiples_le_box P _ _ hH.1
  obtain ⟨R,_,hR⟩ := mem_multiples_iff.mp hH.1
  obtain ⟨S,_,hS⟩ := mem_multiples_iff.mp hH.2
  obtain ⟨T,hT⟩ := hrel.mul_dvd (show P ∣ H from ⟨R,hR.symm⟩)
    (show Q ∣ H from ⟨S,hS.symm⟩)
  refine mem_multiples_iff.mpr ⟨T,box_of_mul_mem (mul_ne_zero hp hq) ?_,hT.symm⟩
  rw [← hT,degreeOf_mul_eq hp hq,degreeOf_mul_eq hp hq,add_assoc,add_assoc]
  exact hbox

theorem multiples_le_ker {I : Ideal (MvPolynomial (Fin 2) K)} (hP : P ∈ I)
    (u v : ℕ) : multiples P u v ≤ LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap := by
  intro H hH
  obtain ⟨R,_,rfl⟩ := mem_multiples_iff.mp hH
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right R hP)

theorem filtered_bezout {I : Ideal (MvPolynomial (Fin 2) K)}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hP : P ∈ I) (hQ : Q ∈ I) (u v : ℕ) :
    finrank K ((box K (P.degreeOf 0+(Q.degreeOf 0+u))
      (P.degreeOf 1+(Q.degreeOf 1+v))).map (Ideal.Quotient.mkₐ K I).toLinearMap) ≤
      P.degreeOf 0 * Q.degreeOf 1 + P.degreeOf 1 * Q.degreeOf 0 := by
  let A := multiples P (Q.degreeOf 0+u) (Q.degreeOf 1+v)
  let B := multiples Q (P.degreeOf 0+u) (P.degreeOf 1+v)
  let S := box K (P.degreeOf 0+(Q.degreeOf 0+u)) (P.degreeOf 1+(Q.degreeOf 1+v))
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hab : A ⊔ B ≤ S ⊓ LinearMap.ker f := by
    apply sup_le
    · exact le_inf (multiples_le_box P _ _) (multiples_le_ker hP _ _)
    · apply le_inf _ (multiples_le_ker hQ _ _)
      dsimp [S]
      rw [add_left_comm (P.degreeOf 0),add_left_comm (P.degreeOf 1)]
      exact multiples_le_box Q _ _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hmeet : finrank K ↥(A ⊓ B) ≤ (u+1)*(v+1) :=
    (Submodule.finrank_mono (intersection_multiples_le hp hq hrel u v)).trans_eq
      (finrank_multiples (mul_ne_zero hp hq) u v)
  have hsup := Submodule.finrank_mono hab
  have hmain := filtered_finrank f S
  have hA : finrank K A = (Q.degreeOf 0+u+1)*(Q.degreeOf 1+v+1) :=
    finrank_multiples hp _ _
  have hB : finrank K B = (P.degreeOf 0+u+1)*(P.degreeOf 1+v+1) :=
    finrank_multiples hq _ _
  have hS : finrank K S =
      (P.degreeOf 0+(Q.degreeOf 0+u)+1)*(P.degreeOf 1+(Q.degreeOf 1+v)+1) :=
    finrank_box K _ _
  change finrank K (S.map f) ≤ _
  nlinarith only [hsum,hmeet,hsup,hmain,hA,hB,hS]

theorem affine_bezout {I : Ideal (MvPolynomial (Fin 2) K)}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hP : P ∈ I) (hQ : Q ∈ I) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) ∧
    finrank K (MvPolynomial (Fin 2) K ⧸ I) ≤
      P.degreeOf 0 * Q.degreeOf 1 + P.degreeOf 1 * Q.degreeOf 0 := by
  let S (n : ℕ) := (box K (P.degreeOf 0+(Q.degreeOf 0+n))
    (P.degreeOf 1+(Q.degreeOf 1+n))).map (Ideal.Quotient.mkₐ K I).toLinearMap
  apply finite_of_exhaustion S _ _ _ (fun n => filtered_bezout hp hq hrel hP hQ n n)
  · intro m n hmn
    exact Submodule.map_mono (box_mono (by omega) (by omega))
  · intro x
    obtain ⟨H,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    refine ⟨H.degreeOf 0 + H.degreeOf 1, Submodule.mem_map.mpr ⟨H,?_,rfl⟩⟩
    exact mem_box_iff.mpr ⟨by omega,by omega⟩

theorem residual_colength [Infinite K] {ι : Type*} [Nonempty ι] (u v : ℕ)
    (G : ι → MvPolynomial (Fin 2) K) (hg : ∀ i, G i ≠ 0)
    (hb : ∀ i, G i ∈ box K u v)
    (hr : ∀ r, Irreducible r → ∃ i, ¬ r ∣ G i) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ∧
    finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ≤ 2*u*v := by
  let I := Ideal.span (Set.range G)
  let W := box K u v ⊓ (I.restrictScalars K)
  have hmem (i : ι) : G i ∈ W :=
    ⟨hb i, Ideal.subset_span (Set.mem_range_self i)⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨Q,hQ,hq,hrel⟩ := exists_nonzero_isRelPrime_in_submodule (hg i) (hmem i)
    (by
      intro r hir _
      obtain ⟨j,hj⟩ := hr r hir
      exact ⟨G j,hmem j,hj⟩)
  have hI : G i ∈ I := (hmem i).2
  have hJ : Q ∈ I := hQ.2
  obtain ⟨hfin,hbound⟩ := affine_bezout (hg i) hq hrel hI hJ
  obtain ⟨hi₁,hi₂⟩ := mem_box_iff.mp (hb i)
  obtain ⟨hq₁,hq₂⟩ := mem_box_iff.mp hQ.1
  refine ⟨hfin,hbound.trans ?_⟩
  calc
    _ ≤ u*v + v*u := Nat.add_le_add (Nat.mul_le_mul hi₁ hq₂) (Nat.mul_le_mul hi₂ hq₁)
    _ = 2*u*v := by ring

theorem factor_and_bound [Infinite K] {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ℕ)
    (F : ι → MvPolynomial (Fin 2) K) (hf : ∀ i, F i ≠ 0)
    (hb : ∀ i, F i ∈ box K u v) :
    ∃ D : MvPolynomial (Fin 2) K, ∃ G : ι → MvPolynomial (Fin 2) K,
      (∀ i, F i = D * G i) ∧
      Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ∧
      finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ≤ 2*u*v := by
  obtain ⟨D,G,hG,hr⟩ := exists_common_factor_and_primitive_family F hf
  refine ⟨D,G,hG, residual_colength u v G ?_ ?_ hr⟩
  · intro i hi
    exact hf i (by rw [hG,hi,mul_zero])
  · intro i
    exact box_of_dvd (hf i) ⟨D,(hG i).trans (mul_comm _ _)⟩ (hb i)

end Paired686

end Src101

section Src102

namespace Paired686
open MvPolynomial
open scoped BigOperators Pointwise

variable {K : Type*} [Field K]

noncomputable def gridShifts (m n : ℕ) (B : MvPolynomial (Fin 2) K) :
    Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K :=
  fun h => shift₂ (h.1.val:K) (h.2.val:K) B

theorem pointIdeal_isMaximal (x y : K) : (pointIdeal x y).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨C a, eval_C _⟩

theorem gridFactor_mem_pointIdeal {m : ℕ} (r : Fin m) (y : K) :
    gridFactor K 0 m ∈ pointIdeal (r.val:K) y := by
  rw [mem_pointIdeal, gridFactor, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr r.isLt)
  simp

theorem exists_shifted_residual_ideal {m n c M : ℕ}
    {B D : MvPolynomial (Fin 2) K} {G : Fin m × Fin n → MvPolynomial (Fin 2) K}
    (hG : ∀ i, shift₂ (i.1.val:K) (i.2.val:K) (shift₂ (m:K) (n:K) B) = D * G i)
    (z r : Fin m × Fin n)
    (hJ : (pointIdeal (z.1.val:K) (z.2.val:K))^c ≤
      Ideal.span (Set.range G) ⊔ (pointIdeal (z.1.val:K) (z.2.val:K))^M) :
    let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
    ∃ J : Ideal (MvPolynomial (Fin 2) K),
      (pointIdeal (r.1.val:K) (r.2.val:K))^c ≤
        J ⊔ (pointIdeal (r.1.val:K) (r.2.val:K))^M ∧
      Ideal.span ({Q D} : Set _) * J ≤ Ideal.span (Set.range (gridShifts m n B)) := by
  dsimp only
  let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
  let f := Q.toRingEquiv.toRingHom
  let I := pointIdeal (r.1.val:K) (r.2.val:K)
  let I' := pointIdeal (z.1.val:K) (z.2.val:K)
  let J := (Ideal.span (Set.range G)).map f
  have hI : I.comap f = I' := by
    dsimp only [I,I',f,Q]
    rw [comap_shift₂_pointIdeal]
    congr 1 <;> ring_nf
  have hm : I'.map f = I := by
    rw [← hI]
    exact Ideal.map_comap_of_surjective f Q.surjective I
  refine ⟨J, ?_, ?_⟩
  · have hh := Ideal.map_mono (f := f) hJ
    change (I'^c).map f ≤ ((Ideal.span (Set.range G)) ⊔ I'^M).map f at hh
    rwa [Ideal.map_sup, Ideal.map_pow, Ideal.map_pow, hm] at hh
  · change Ideal.span ({Q D} : Set _) * (Ideal.span (Set.range G)).map f ≤ _
    rw [Ideal.map_span, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hy
    have he : Q D * f (G i) = Q (D * G i) := (map_mul Q D (G i)).symm
    change Q D * f (G i) ∈ Ideal.span (Set.range (gridShifts m n B))
    rw [he, ← hG i]
    apply Ideal.subset_span
    refine ⟨(⟨z.1.val+i.1.val+m-r.1.val, by have := z.1.isLt; have := i.1.isLt; omega⟩,
      ⟨z.2.val+i.2.val+n-r.2.val, by have := z.2.isLt; have := i.2.isLt; omega⟩), ?_⟩
    have h₀ : r.1.val ≤ z.1.val+i.1.val+m := by have := r.1.isLt; omega
    have h₁ : r.2.val ≤ z.2.val+i.2.val+n := by have := r.2.isLt; omega
    dsimp [gridShifts,Q]
    rw [shift₂_add, shift₂_add, Nat.cast_sub h₀, Nat.cast_sub h₁]
    push_cast
    congr 1; ring_nf

end Paired686

end Src102

section Src103

namespace Paired686

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]

private theorem exists_dvd_mul_outside {I : Ideal A} (hI : I.IsPrime) {D V : A}
    (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V) :
    ∃ H : A, H ∉ I ∧ D ∣ H * V := by
  classical
  by_cases hV : V = 0
  · exact ⟨1, (fun h1 => hI.ne_top ((Ideal.eq_top_iff_one I).mpr h1)), by simp [hV]⟩
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := UniqueFactorizationMonoid.normalizedFactors D
  let a := s.filter (fun r => r ∈ I)
  let b := s.filter (fun r => r ∉ I)
  have ha : ∀ r ∈ a, r ∈ s := fun _ hr => (Multiset.mem_filter.mp hr).1
  have hapos : ∀ r ∈ a, Irreducible r := fun r hr =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor r (ha r hr)
  have hb : b.prod ∉ I := by
    have hh (m : Multiset A) : (∀ r ∈ m, r ∉ I) → m.prod ∉ I := by
      induction m using Multiset.induction_on with
      | empty =>
        intro _ h1
        exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr (by simpa using h1))
      | cons q m ih =>
        rw [Multiset.prod_cons]
        intro hb' ht
        rcases hI.mem_or_mem ht with hq | hbmem
        · exact hb' q (Multiset.mem_cons_self _ _) hq
        · exact ih (fun r hr => hb' r (Multiset.mem_cons_of_mem hr)) hbmem
    exact hh b (fun _ hr => (Multiset.mem_filter.mp hr).2)
  have hadd : a + b = s := by
    exact Multiset.filter_add_not (fun r => r ∈ I) s
  have ha0 : a.prod ≠ 0 := Multiset.prod_ne_zero fun hz => (hapos 0 hz).ne_zero rfl
  have hfac : UniqueFactorizationMonoid.normalizedFactors a.prod = a := by
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq a hapos]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id a)
    intro r hr
    exact UniqueFactorizationMonoid.normalize_normalized_factor r (ha r hr)
  have had : a.prod ∣ V := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors ha0 hV,
      hfac, Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ a
    · have hir := hapos r hr
      have hn := UniqueFactorizationMonoid.normalize_normalized_factor r (ha r hr)
      have hrs : r ∈ s := ha r hr
      have hrI := (Multiset.mem_filter.mp hr).2
      have hcount : a.count r = s.count r := Multiset.count_filter_of_pos hrI
      have hd : r ^ (a.count r) ∣ D := by
        apply pow_dvd_iff_le_emultiplicity.mpr
        rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hir hD, hn, hcount]
      have hv := h r hir hrI (a.count r) (Multiset.count_pos.mpr hr) hd
      have hv' := pow_dvd_iff_le_emultiplicity.mp hv
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hir hV, hn] at hv'
      exact ENat.natCast_le_natCast.mp hv'
    · simp [Multiset.count_eq_zero_of_notMem hr]
  refine ⟨b.prod,hb,?_⟩
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hD
  change Associated s.prod D at hassoc
  rw [← hadd, Multiset.prod_add, mul_comm] at hassoc
  exact hassoc.dvd'.trans (mul_dvd_mul_left _ had)

theorem mem_span_singleton_sup_pow_of_local_divisibility (I : Ideal A) (hI : I.IsMaximal)
    {D V : A} (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V)
    (M : ℕ) : V ∈ Ideal.span ({D} : Set A) ⊔ I^M := by
  obtain ⟨H,hH,hHV⟩ := exists_dvd_mul_outside hI.isPrime hD h
  have ht : Ideal.span ({H} : Set A) ⊔ I = ⊤ := by
    by_contra hne
    have he := hI.eq_of_le hne (show I ≤ Ideal.span ({H} : Set A) ⊔ I from le_sup_right)
    apply hH
    rw [he]
    exact (show Ideal.span ({H} : Set A) ≤ Ideal.span ({H} : Set A) ⊔ I from le_sup_left)
      (Ideal.subset_span (by simp))
  have htM := Ideal.sup_pow_eq_top (n := M) ht
  have h1 : (1 : A) ∈ Ideal.span ({H} : Set A) ⊔ I^M := by rw [htM]; simp
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp h1
  have hAV : a * V ∈ Ideal.span ({D} : Set A) := by
    rw [Ideal.mem_span_singleton] at ha ⊢
    exact hHV.trans (mul_dvd_mul_right ha V)
  have hBV : b * V ∈ I^M := Ideal.mul_mem_right V _ hb
  have he : a * V + b * V = V := by rw [← add_mul, hab, one_mul]
  exact Submodule.mem_sup.mpr ⟨_,hAV,_,hBV,he⟩

theorem mul_mem_span_mul_sup_pow_of_local_divisibility (I J : Ideal A) (hI : I.IsMaximal)
    {D V W : A} (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V)
    {c M : ℕ} (hW : W ∈ I^c) (hJ : I^c ≤ J ⊔ I^M) :
    W * V ∈ Ideal.span ({D} : Set A) * J ⊔ I^M := by
  have hv := mem_span_singleton_sup_pow_of_local_divisibility I hI hD h M
  have hp := Ideal.mul_mem_mul hv (hJ hW)
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup] at hp
  have he : (Ideal.span ({D} : Set A) * J ⊔ Ideal.span ({D} : Set A) * I^M) ⊔
      (I^M * J ⊔ I^M * I^M) ≤ Ideal.span ({D} : Set A) * J ⊔ I^M :=
    sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
  simpa [mul_comm V W] using he hp

end Paired686

end Src103
