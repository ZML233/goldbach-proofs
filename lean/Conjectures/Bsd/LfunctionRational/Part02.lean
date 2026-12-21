import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic -/
section
section
noncomputable section

namespace LaurentSeries
scoped instance (priority := high) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (HahnSeries ℤ A) := HahnSeries.instAlgebra
scoped instance (priority := high) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (HahnSeries ℚ A) := HahnSeries.instAlgebra
end LaurentSeries

namespace LaurentSeries

open scoped PowerSeries
open HahnSeries

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance [Algebra S R] : IsScalarTower S R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm

scoped instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]

scoped instance [Algebra S K] : IsScalarTower S K⟮X⟯ K⸨X⸩ :=
  .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩

scoped instance : FaithfulSMul R R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective

scoped instance [CharZero R] : CharZero R⸨X⸩ :=
  charZero_of_injective_ringHom (C_injective (R := R))

scoped instance (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (C_injective (R := R)) _

end Algebra




def HasOrder (x : R⸨X⸩) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ x.orderTop

variable {x y : R⸨X⸩} {m n : ℤ}

lemma hasOrder_iff : HasOrder x n ↔ ∀ i, i < n → x.coeff i = 0 := by
  simp only [HasOrder, le_orderTop_iff_forall, WithTop.coe_lt_coe]

lemma HasOrder.coeff_eq_zero (hx : HasOrder x n) {i : ℤ} (h : i < n) :
    x.coeff i = 0 := hasOrder_iff.mp hx i h

lemma HasOrder.le (hx : HasOrder x n) {i : ℤ} (hi : x.coeff i ≠ 0) :
    n ≤ i := le_of_not_gt fun h => hi (hx.coeff_eq_zero h)

lemma HasOrder.mono (hx : HasOrder x n) (h : m ≤ n) :
    HasOrder x m := (WithTop.coe_le_coe.mpr h).trans hx

lemma hasOrder_iff_of_ne_zero (hx : x ≠ 0) :
    HasOrder x n ↔ n ≤ x.order := by
  rw [HasOrder, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]

lemma hasOrder_order (x : R⸨X⸩) : HasOrder x x.order :=
  hasOrder_iff.mpr fun _ => coeff_eq_zero_of_lt_order

lemma exists_forall_hasOrder {ι : Type*} [Finite ι] (f : ι → R⸨X⸩) :
    ∃ n, ∀ i, HasOrder (f i) n := by
  obtain ⟨n, h⟩ := (Set.finite_range fun i => (f i).order).bddBelow
  exact ⟨n, fun i => (hasOrder_order _).mono (h (Set.mem_range_self i))⟩

lemma eq_zero_of_forall_hasOrder (h : ∀ n, HasOrder x n) : x = 0 := by
  ext i; exact (h (i+1)).coeff_eq_zero (by omega)

@[simp]
lemma hasOrder_zero (n : ℤ) : HasOrder (0 : R⸨X⸩) n := by
  simp [HasOrder]

lemma hasOrder_single (n : ℤ) (r : R) : HasOrder (single n r) n :=
  orderTop_single_le

lemma hasOrder_C (r : R) : HasOrder (C r) 0 :=
  hasOrder_single 0 r

lemma hasOrder_one : HasOrder (1 : R⸨X⸩) 0 :=
  hasOrder_C 1

lemma HasOrder.add (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x+y) n :=
  le_trans (le_min hx hy) min_orderTop_le_orderTop_add

lemma HasOrder.neg (hx : HasOrder x n) : HasOrder (-x) n := by
  rwa [HasOrder, orderTop_neg]

lemma HasOrder.sub (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x-y) n := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma HasOrder.mul (hx : HasOrder x m) (hy : HasOrder y n) :
    HasOrder (x*y) (m+n) := by
  rw [HasOrder, WithTop.coe_add]
  exact (add_le_add hx hy).trans orderTop_add_le_mul

lemma HasOrder.pow (hx : HasOrder x n) (k : ℕ) :
    HasOrder (x ^ k) (k * n) := by
  induction k with
  | zero => simpa using (hasOrder_one (R := R))
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma HasOrder.smul {α : Type*} [SMulZeroClass α R]
    (hx : HasOrder x n) (r : α) : HasOrder (r • x) n :=
  le_trans hx (orderTop_le_orderTop_smul ..)

lemma hasOrder_sum {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩}
    (h : ∀ i ∈ s, HasOrder (f i) n) : HasOrder (∑ i ∈ s, f i) n :=
  Finset.sum_induction f (HasOrder · n) (fun _ _ hx hy => hx.add hy) (hasOrder_zero _) h

lemma hasOrder_prod {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩} {g : ι → ℤ}
    (h : ∀ i ∈ s, HasOrder (f i) (g i)) :
    HasOrder (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasOrder_one (R := R))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma HasOrder.coeff_mul (hx : HasOrder x m) (hy : HasOrder y n) (i : ℤ) :
    (x*y).coeff i = ∑ j ∈ Finset.Icc m (i-n), x.coeff j * y.coeff (i-j) := by
  let e : ℤ ↪ (ℤ × ℤ) := ⟨fun j => (j,i-j), fun _ _ h => congrArg Prod.fst h⟩
  rw [HahnSeries.coeff_mul, Finset.sum_subset (s₂ := (Finset.Icc m (i-n)).map e), Finset.sum_map]
  · rfl
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk,he⟩ := Finset.mem_antidiagonal.mp h
    have hk' := hy.le hk
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨hx.le hj, by omega⟩,
      Prod.ext rfl (show i-j = k by omega)⟩
  · intro p hp h
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hp
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, add_sub_cancel ..⟩)

lemma HasOrder.coeff_mul_add (hx : HasOrder x m) (hy : HasOrder y n) :
    (x*y).coeff (m+n) = x.coeff m * y.coeff n := by
  simp [hx.coeff_mul hy]

@[simp]
lemma hasOrder_coe (f : R⟦X⟧) : HasOrder (f : R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi => by rw [PowerSeries.coeff_coe, ite_eq_left hi]



def regularPart (x : R⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n => x.coeff n

@[simp]
lemma coeff_regularPart (x : R⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (regularPart x) = x.coeff n :=
  PowerSeries.coeff_mk ..

@[simp]
lemma constantCoeff_regularPart (x : R⸨X⸩) :
    PowerSeries.constantCoeff (regularPart x) = x.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regularPart, Nat.cast_zero]

@[simp]
lemma regularPart_coe (f : R⟦X⟧) : regularPart (f : R⸨X⸩) = f := by
  ext i; rw [coeff_regularPart, coeff_coe_powerSeries]

lemma HasOrder.coe_regularPart (hx : HasOrder x 0) :
    (regularPart x : R⸨X⸩) = x := by
  ext i; rw [PowerSeries.coeff_coe]; split
  · exact (hx.coeff_eq_zero ‹_›).symm
  · rw [coeff_regularPart, Int.natAbs_of_nonneg (by omega)]

lemma hasOrder_zero_iff :
    HasOrder x 0 ↔ ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  ⟨fun h => ⟨_, h.coe_regularPart⟩, by rintro ⟨f,rfl⟩; exact hasOrder_coe _⟩

lemma HasOrder.exists_coe_eq (hx : HasOrder x 0) :
    ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  hasOrder_zero_iff.mp hx

lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)

lemma HasOrder.exists_single_mul_eq (hx : HasOrder x m) :
    ∃ f : R⟦X⟧, single m 1 * (f : R⸨X⸩) = x := by
  obtain ⟨f,h⟩ := (((hasOrder_single (-m) 1).mul hx).mono (m := 0) (by omega)).exists_coe_eq
  exact ⟨f, by rw [h, ← mul_assoc]; simp⟩

lemma isUnit_single_one (m : ℤ) : IsUnit (single m (1:R)) :=
  IsUnit.of_mul_eq_one (single (-m) 1) (by simp)

lemma HasOrder.isUnit (hx : HasOrder x m) (hu : IsUnit (x.coeff m)) :
    IsUnit x := by
  obtain ⟨f,rfl⟩ := hx.exists_single_mul_eq
  rw [coeff_single_mul, one_mul, sub_self, ← Nat.cast_zero, coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff] at hu
  exact (isUnit_single_one m).mul ((PowerSeries.isUnit_iff_constantCoeff.mpr hu).map _)


def mkOfBound (a : ℤ → R) (n : ℤ) (h : ∀ i < n, a i = 0) : R⸨X⸩ :=
  ofSuppBddBelow a ⟨n, fun _ hi => le_of_not_gt fun h' => hi (h _ h')⟩

@[simp]
lemma coeff_mkOfBound (a : ℤ → R) (n : ℤ) (h) (i : ℤ) :
    (mkOfBound a n h).coeff i = a i := rfl

lemma hasOrder_mkOfBound (a : ℤ → R) (n : ℤ) (h) :
    HasOrder (mkOfBound a n h) n := hasOrder_iff.mpr h



variable (f : R →+* S)

private lemma hasOrder_map (hx : HasOrder x m) : HasOrder (x.map f) m :=
  hasOrder_iff.mpr fun i hi =>
    show f (x.coeff i) = 0 by rw [hx.coeff_eq_zero hi, map_zero]


def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _
  map_one' := by
    ext i
    change f ((1 : R⸨X⸩).coeff i) = _
    simp [coeff_one, apply_ite f]
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    change f ((x*y).coeff i) = _
    rw [hx.coeff_mul hy, map_sum, (hasOrder_map f hx).coeff_mul (hasOrder_map f hy)]
    exact Finset.sum_congr rfl fun _ _ => map_mul f _ _

@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) :
    (mapHom f x).coeff i = f (x.coeff i) := rfl

@[simp]
lemma mapHom_single (i : ℤ) (r : R) :
    mapHom f (single i r) = single i (f r) := by
  ext; rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp

lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  mapHom_single ..

lemma mapHom_algebraMap (r : R) :
    mapHom f (algebraMap R R⸨X⸩ r) = algebraMap S S⸨X⸩ (f r) :=
  mapHom_C ..

lemma mapHom_coe (g : R⟦X⟧) :
    mapHom f (g : R⸨X⸩) = PowerSeries.map f g := by
  ext; rw [coeff_mapHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split
  · exact map_zero _
  · exact (PowerSeries.coeff_map ..).symm

lemma mapHom_comp (g : S →+* T) (x : R⸨X⸩) :
    mapHom (g.comp f) x = mapHom g (mapHom f x) := rfl

@[simp]
lemma mapHom_id (x : R⸨X⸩) : mapHom (RingHom.id R) x = x := rfl

lemma HasOrder.mapHom (hx : HasOrder x n) : HasOrder (mapHom f x) n :=
  hasOrder_map f hx

variable {f}

lemma mapHom_injective (hf : Function.Injective f) :
    Function.Injective (mapHom f) := by
  intro x y h; ext
  apply hf
  rw [← coeff_mapHom, ← coeff_mapHom, h]

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

lemma HasOrder.exists_mapHom {y : S⸨X⸩} (hy : HasOrder y n)
    (h : ∀ i, y.coeff i ∈ Set.range f) :
    ∃ x, HasOrder x n ∧ LaurentSeries.mapHom f x = y := by
  choose a ha using h
  refine ⟨mkOfBound (fun i => if i < n then 0 else a i) n (fun _ h => ite_eq_left h),
    hasOrder_mkOfBound .., ?_⟩
  ext i
  rw [coeff_mapHom, coeff_mkOfBound]; split
  · rw [map_zero, hy.coeff_eq_zero ‹_›]
  · exact ha i

lemma mem_range_mapHom {y : S⸨X⸩} :
    y ∈ Set.range (mapHom f) ↔ ∀ i, y.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact ⟨x.coeff i, rfl⟩
  · intro h
    obtain ⟨x, -, hx⟩ := (hasOrder_order y).exists_mapHom h
    exact ⟨x,hx⟩

lemma mapHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) :=
  fun _ => mem_range_mapHom.mpr fun _ => hf _


def mapAlgHom [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) :
    R⸨X⸩ →ₐ[T] S⸨X⸩ where
  __ := mapHom φ.toRingHom
  commutes' r := (mapHom_C _ (algebraMap T R r)).trans (congrArg C (φ.commutes r))

@[simp]
lemma mapAlgHom_apply [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (x : R⸨X⸩) :
    mapAlgHom φ x = mapHom φ.toRingHom x := rfl




def expand (e : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e : ℤ))
    (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ)))

variable (e d : ℕ+)

@[simp]
lemma coeff_expand_mul (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff ((e : ℤ) * i) = x.coeff i := by
  unfold expand; exact embDomain_coeff

lemma coeff_expand_of_not_dvd (x : R⸨X⸩) {i : ℤ} (hi : ¬ (e : ℤ) ∣ i) :
    (expand e x).coeff i = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j,h⟩
  exact hi ⟨j,h.symm⟩

lemma coeff_expand (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff i = if (e : ℤ) ∣ i then x.coeff (i / (e : ℤ)) else 0 := by
  split
  · rename_i h; obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›

@[simp]
lemma expand_single (i : ℤ) (r : R) :
    expand e (single i r) = single ((e : ℤ)*i) r :=
  embDomain_single

lemma expand_C (r : R) : expand e (C r) = C r :=
  (expand e).commutes r

lemma expand_injective : Function.Injective (expand (R := R) e) :=
  embDomain_injective

lemma orderTop_expand (x : R⸨X⸩) :
    (expand e x).orderTop = WithTop.map ((e : ℤ) * ·) x.orderTop :=
  orderTop_embDomain

lemma order_expand (x : R⸨X⸩) :
    (expand e x).order = (e : ℤ) * x.order := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hx', orderTop_expand, ← order_eq_orderTop_of_ne_zero hx,
      WithTop.map_coe]

lemma hasOrder_expand_iff :
    HasOrder (expand e x) ((e : ℤ)*n) ↔ HasOrder x n := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  rw [hasOrder_iff_of_ne_zero hx', hasOrder_iff_of_ne_zero hx, order_expand,
    mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ))]

lemma HasOrder.expand (hx : HasOrder x n) :
    HasOrder (expand e x) ((e : ℤ)*n) :=
  (hasOrder_expand_iff _).mpr hx

@[simp]
lemma expand_one (x : R⸨X⸩) : expand 1 x = x := by
  ext; simp [coeff_expand]

lemma expand_mul (x : R⸨X⸩) : expand (e*d) x = expand e (expand d x) := by
  have h : ((e*d:ℕ+) : ℤ) = (e:ℤ)*(d:ℤ) := by simp
  ext i
  by_cases hi : ((e*d:ℕ+) : ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [coeff_expand_mul, h, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  rw [coeff_expand_of_not_dvd _ _ hi]
  by_cases hi' : (e:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi'
    rw [coeff_expand_mul, coeff_expand_of_not_dvd]
    rw [h] at hi
    exact fun hj => hi (mul_dvd_mul_left _ hj)
  · rw [coeff_expand_of_not_dvd _ _ hi']

lemma mapHom_expand (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (expand e x) = expand e (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_expand, coeff_expand]
  split <;> simp

lemma expand_coe (g : R⟦X⟧) :
    expand e (g : R⸨X⸩) = PowerSeries.expand e e.pos.ne' g := by
  ext i
  by_cases hi : i < 0
  · rw [PowerSeries.coeff_coe, ite_eq_left hi]
    exact ((hasOrder_coe g).expand e).coeff_eq_zero (by simpa)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coeff_expand, ← Int.natCast_ediv, coeff_coe_powerSeries, coeff_coe_powerSeries,
      PowerSeries.coeff_expand]
  simp only [Int.natCast_dvd_natCast]


def contract (e : ℕ+) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => x.coeff ((e : ℤ)*i)) (min 0 x.order) (by
    intro i hi
    obtain ⟨hi0,hix⟩ := lt_min_iff.mp hi
    apply coeff_eq_zero_of_lt_order
    have he : 1 ≤ (e : ℤ) := by have := e.pos; omega
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_right he hi0.le) hix)

@[simp]
lemma coeff_contract (x : R⸨X⸩) (i : ℤ) :
    (contract e x).coeff i = x.coeff ((e : ℤ)*i) := rfl

@[simp]
lemma contract_expand (x : R⸨X⸩) : contract e (expand e x) = x := by
  ext; rw [coeff_contract, coeff_expand_mul]

lemma mem_range_expand :
    x ∈ Set.range (expand e) ↔ ∀ i, ¬ (e : ℤ) ∣ i → x.coeff i = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact coeff_expand_of_not_dvd e x
  · intro h
    refine ⟨contract e x, ?_⟩
    ext i; rw [coeff_expand]
    split
    · rw [coeff_contract, Int.mul_ediv_cancel' ‹_›]
    · exact (h i ‹_›).symm



namespace RescaleAux

def aux (u : Rˣ) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => ↑(u ^ i) * x.coeff i) x.order
    (fun _ h => by rw [coeff_eq_zero_of_lt_order h, mul_zero])

lemma coeff_aux (u : Rˣ) (x : R⸨X⸩) (i : ℤ) :
    (aux u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

lemma hasOrder_aux (u : Rˣ) (hx : HasOrder x n) :
    HasOrder (aux u x) n :=
  hasOrder_iff.mpr fun _ h => by rw [coeff_aux, hx.coeff_eq_zero h, mul_zero]

lemma aux_C (u : Rˣ) (r : R) : aux u (C r) = C r := by
  ext i; rw [coeff_aux, C_apply, coeff_single]
  split <;> simp [*]

end RescaleAux

open RescaleAux in

def rescale (u : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := aux u
  map_zero' := by ext; rw [coeff_aux, coeff_zero, mul_zero]
  map_one' := aux_C u 1
  map_add' _ _ := by ext; simp only [coeff_add, coeff_aux, mul_add]
  commutes' := aux_C u
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    rw [coeff_aux, hx.coeff_mul hy, (hasOrder_aux u hx).coeff_mul (hasOrder_aux u hy),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_aux, coeff_aux, mul_mul_mul_comm _ (x.coeff j), ← Units.val_mul,
      ← zpow_add, add_sub_cancel]

variable (u v : Rˣ)

@[simp]
lemma coeff_rescale (x : R⸨X⸩) (i : ℤ) :
    (rescale u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

@[simp]
lemma rescale_single (i : ℤ) (r : R) :
    rescale u (single i r) = single i (↑(u ^ i) * r) := by
  ext; rw [coeff_rescale, coeff_single, coeff_single]
  split <;> simp [*]

lemma rescale_C (r : R) : rescale u (C r) = C r :=
  (rescale u).commutes r

@[simp]
lemma hasOrder_rescale_iff : HasOrder (rescale u x) n ↔ HasOrder x n := by
  simp only [hasOrder_iff, coeff_rescale, Units.mul_right_eq_zero]

lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx

@[simp]
lemma rescale_one (x : R⸨X⸩) : rescale 1 x = x := by
  ext; simp

lemma rescale_mul (x : R⸨X⸩) :
    rescale (u*v) x = rescale u (rescale v x) := by
  ext; simp [mul_zpow, mul_assoc]


def rescaleEquiv (u : Rˣ) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
  __ := rescale u
  invFun := rescale u⁻¹
  left_inv x := by change rescale u⁻¹ (rescale u x) = x; simp [← rescale_mul]
  right_inv x := by change rescale u (rescale u⁻¹ x) = x; simp [← rescale_mul]

@[simp]
lemma rescaleEquiv_apply (x : R⸨X⸩) :
    rescaleEquiv u x = rescale u x := rfl

@[simp]
lemma rescaleEquiv_symm : (rescaleEquiv u).symm = rescaleEquiv u⁻¹ :=
  AlgEquiv.ext fun _ => rfl

lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective

lemma rescale_coe (g : R⟦X⟧) :
    rescale u (g : R⸨X⸩) = PowerSeries.rescale (u : R) g := by
  ext i
  rw [coeff_rescale, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · rw [mul_zero]
  · rw [PowerSeries.coeff_rescale, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        Int.natAbs_of_nonneg (by omega)]

lemma rescale_expand (x : R⸨X⸩) :
    rescale u (expand e x) = expand e (rescale (u ^ (e : ℕ)) x) := by
  ext i
  rw [coeff_rescale, coeff_expand, coeff_expand]
  split
  · rw [coeff_rescale, ← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel' ‹_›]
  · rw [mul_zero]

lemma mapHom_rescale (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (rescale u x) = rescale (Units.map (f : R →* S) u) (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_rescale, map_mul, coeff_rescale, ← map_zpow]
  rfl

end LaurentSeries
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Shared.TaylorSeries -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology


def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..

@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]

lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]

@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)

@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp

@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x

lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]

lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..

@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f

lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]

lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]

@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]

lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp

lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h

lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]

lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]

lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]


def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
        carrier := {f | AnalyticAt ℂ f x}
  /- -/ add_mem' := AnalyticAt.add
        mul_mem' := AnalyticAt.mul
        algebraMap_mem' _ := analyticAt_const

@[simp] lemma taylorSeries_fun_neg (x f) : taylorSeries x (fun z => -f z) = -taylorSeries x f := taylorSeries_neg x f
lemma taylorSeries_fun_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g := taylorSeries_add hf hg
lemma taylorSeries_fun_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g := taylorSeries_sub hf hg
lemma taylorSeries_fun_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g := taylorSeries_mul hf hg
lemma taylorSeries_fun_pow (hf : AnalyticAt ℂ f x) (n : ℕ) : taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n := taylorSeries_pow hf n
lemma taylorSeries_fun_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) : taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ := taylorSeries_inv hf hn
lemma taylorSeries_fun_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) : taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ := taylorSeries_div hf hg hn
lemma taylorSeries_fun_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) : taylorSeries x (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, taylorSeries x (f i) := by rw [show (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, f i from funext fun z => (Finset.prod_apply z s f).symm]; exact taylorSeries_prod h
lemma taylorSeries_fun_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) : taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by rw [show (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i from funext fun z => (Finset.sum_apply z s f).symm]; exact taylorSeries_sum h

@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl


def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r

lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl

lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]

lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩

lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl

lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

variable {a : ℕ → ℂ}


lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'

lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])

lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz

lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt

lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)

lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]

lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt

lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]

lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf

lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]

lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]

lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp

lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm



private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq

lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]

lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]

lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]

end OAI.NumberTheory.Transcendence
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex -/
section
section
noncomputable section

open HahnSeries Set Filter Topology Metric OAI.NumberTheory.Transcendence

namespace LaurentSeries



def HasSumAt (s : ℂ⸨X⸩) (z w : ℂ) : Prop :=
  HasSum (fun n : ℤ => s.coeff n * z ^ n) w

variable {s t : ℂ⸨X⸩} {z x y : ℂ}

lemma HasSumAt.unique (hs : s.HasSumAt z x) (ht : s.HasSumAt z y) : x = y :=
  HasSum.unique hs ht

lemma HasSumAt.zero : HasSumAt 0 z 0 := by simp [HasSumAt]

lemma HasSumAt.add (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s + t) z (x + y) := by
  simpa only [HasSumAt, coeff_add, add_mul] using HasSum.add hs ht

lemma HasSumAt.neg (hs : s.HasSumAt z x) : HasSumAt (-s) z (-x) := by
  simpa only [HasSumAt, coeff_neg, neg_mul] using HasSum.neg hs

lemma HasSumAt.sub (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s - t) z (x - y) := by simpa [sub_eq_add_neg] using hs.add ht.neg

lemma HasSumAt.smul (c : ℂ) (hs : s.HasSumAt z x) : HasSumAt (c • s) z (c * x) := by
  simpa only [HasSumAt, coeff_smul, smul_eq_mul, mul_assoc] using HasSum.mul_left c hs

lemma HasSumAt.single (i : ℤ) (c : ℂ) :
    HasSumAt (single i c) z (c * z ^ i) := by
  simpa [HasSumAt, coeff_single] using hasSum_single i
    (f := fun n => (HahnSeries.single i c).coeff n * z ^ n)
    (fun n hn => by simp [hn])

lemma HasSumAt.C (c : ℂ) : HasSumAt (C c) z c := by
  simpa [C_apply] using HasSumAt.single (z := z) 0 c

lemma HasSumAt.one : HasSumAt 1 z 1 := by simpa using HasSumAt.C (z := z) 1

lemma HasSumAt.mul (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) (hz : z ≠ 0) :
    HasSumAt (s*t) z (x*y) := by
  unfold HasSumAt at *
  have h := hs.mul ht (by
    apply Summable.of_norm
    simpa only [norm_mul] using hs.summable.norm.mul_of_nonneg ht.summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  let F (i : ℤ) := Finset.antidiagonal s.isPWO_support t.isPWO_support i
  let g : ((i : ℤ) × F i) → ℤ × ℤ := fun p => p.2
  have inj : Function.Injective g := by
    rintro ⟨i, ij, hi⟩ ⟨j, jk, hj⟩ (rfl : ij = jk)
    obtain rfl := (Finset.mem_antidiagonal.mp hi).2.2
    obtain rfl := (Finset.mem_antidiagonal.mp hj).2.2
    rfl
  refine ((inj.hasSum_iff ?_).mpr h).sigma fun i => ?_
  · intro p hp
    by_cases hs : s.coeff p.1 = 0
    · simp [hs]
    by_cases ht : t.coeff p.2 = 0
    · simp [ht]
    exact (hp ⟨⟨_, p, Finset.mem_antidiagonal.mpr ⟨hs, ht, rfl⟩⟩, rfl⟩).elim
  · rw [coeff_mul, Finset.sum_mul, ← Finset.sum_attach (F i)]
    refine (hasSum_fintype _).congr_fun fun j => ?_
    dsimp [g]
    rw [mul_mul_mul_comm, ← zpow_add₀ hz, (Finset.mem_antidiagonal.mp j.2).2.2]

lemma HasSumAt.pow (hs : s.HasSumAt z x) (hz : z ≠ 0) (n : ℕ) :
    HasSumAt (s ^ n) z (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hs hz

lemma HasSumAt.sum {ι : Type*} (S : Finset ι) {s : ι → ℂ⸨X⸩} {x : ι → ℂ}
    (h : ∀ i ∈ S, HasSumAt (s i) z (x i)) :
    HasSumAt (∑ i ∈ S, s i) z (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add <|
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)

open scoped PowerSeries

lemma hasSumAt_coe (p : ℂ⟦X⟧) :
    HasSumAt p z x ↔ HasSum (fun n => PowerSeries.coeff n p * z ^ n) x := by
  unfold HasSumAt
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff]
  · simp [Function.comp_def, coeff_coe_powerSeries]
  · intro i hi
    have : i < 0 := lt_of_not_ge fun h => hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    rw [(hasOrder_coe p).coeff_eq_zero this, zero_mul]

lemma hasSumAt_mapHom {R : Type*} [CommRing R] (φ : R →+* ℂ) (s : R⸨X⸩) :
    HasSumAt (mapHom φ s) z x ↔ HasSum (fun n => φ (s.coeff n) * z ^ n) x := by
  simp only [HasSumAt, coeff_mapHom]

open scoped Polynomial in
lemma HasSumAt.polynomial (p : ℂ[X]) (z : ℂ) :
    HasSumAt (p : ℂ⟦X⟧) z (p.eval z) := by
  rw [hasSumAt_coe]
  have := hasSum_taylorSeries
    (f := fun z => p.eval z)
    (fun w _ => (AnalyticOnNhd.eval_polynomial p w trivial).differentiableAt.differentiableWithinAt)
    (x := 0) (r := ‖z‖+1) (z := z) (by simp)
  simpa only [sub_zero, taylorSeries_zero_polynomial] using this

lemma hasSumAt_expand (e : ℕ+) :
    HasSumAt (expand e s) z x ↔ HasSumAt s (z ^ (e : ℕ)) x := by
  have hi : Function.Injective ((e : ℤ) * ·) :=
    mul_right_injective₀ (by positivity)
  unfold HasSumAt
  rw [← hi.hasSum_iff]
  · simp only [Function.comp_def, coeff_expand_mul, zpow_mul, zpow_natCast]
  · intro i h
    rw [coeff_expand_of_not_dvd, zero_mul]
    exact fun ⟨j, hj⟩ => h ⟨j, hj.symm⟩

lemma hasSumAt_rescale (u : ℂˣ) :
    HasSumAt (rescale u s) z x ↔ HasSumAt s (u * z) x := by
  simp [HasSumAt, coeff_rescale, mul_zpow, mul_assoc, mul_left_comm]


def Represents (s : ℂ⸨X⸩) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ ⦃z : ℂ⦄, z ≠ 0 → ‖z‖ < r → HasSumAt s z (f z)


def AtZero (s : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0:ℂ), HasSumAt s z (f z)


def punctured (r : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < r}

variable {r r' : ℝ} {f g : ℂ → ℂ}

lemma punctured_eq (r) : punctured r = ball 0 r \ {0} := by
  ext z; simp [punctured, and_comm]

lemma isOpen_punctured : IsOpen (punctured r) := by
  rw [punctured_eq]
  exact isOpen_ball.sdiff isClosed_singleton

lemma punctured_mem (hr : 0 < r) : punctured r ∈ 𝓝[≠] (0:ℂ) := by
  rw [punctured_eq]
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin

lemma Represents.atZero (hs : Represents s r f) (hr : 0 < r) : AtZero s f :=
  mem_of_superset (punctured_mem hr) fun _ h => hs h.1 h.2

lemma AtZero.exists_represents (hs : AtZero s f) : ∃ r > 0, Represents s r f := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp hs
  exact ⟨r, hr, fun z hz hzr => h ⟨by simpa using hzr, hz⟩⟩

lemma Represents.congr (hs : Represents s r f) (eq : EqOn f g (punctured r)) :
    Represents s r g :=
  fun _ hz h => eq ⟨hz, h⟩ ▸ hs hz h

lemma Represents.mono (hs : Represents s r f) (hr : r' ≤ r) : Represents s r' f :=
  fun _ hz h => hs hz (h.trans_le hr)

lemma AtZero.congr (hs : AtZero s f) (eq : f =ᶠ[𝓝[≠] 0] g) : AtZero s g :=
  (eq.and hs).mono fun _ ⟨e, h⟩ => e ▸ h

lemma Represents.zero : Represents 0 r 0 :=
  fun _ _ _ => .zero

lemma Represents.one : Represents 1 r 1 :=
  fun _ _ _ => .one

lemma Represents.single (i : ℤ) (c : ℂ) :
    Represents (single i c) r (fun z => c * z ^ i) :=
  fun _ _ _ => .single i c

lemma Represents.C (c : ℂ) :
    Represents (C c) r (fun _ => c) :=
  fun _ _ _ => .C c

lemma Represents.neg (hs : Represents s r f) :
    Represents (-s) r (-f) :=
  fun _ hz h => (hs hz h).neg

lemma Represents.add (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s + t) r (f + g) :=
  fun _ hz h => (hs hz h).add (ht hz h)

lemma Represents.sub (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s - t) r (f - g) :=
  fun _ hz h => (hs hz h).sub (ht hz h)

lemma Represents.mul (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s * t) r (f * g) :=
  fun _ hz h => (hs hz h).mul (ht hz h) hz

lemma AtZero.zero : AtZero 0 0 :=
  Eventually.of_forall fun _ => .zero

lemma AtZero.one : AtZero 1 1 :=
  Eventually.of_forall fun _ => .one

lemma AtZero.single (i : ℤ) (c : ℂ) :
    AtZero (single i c) (fun z => c * z ^ i) :=
  Eventually.of_forall fun _ => .single i c

lemma AtZero.C (c : ℂ) :
    AtZero (C c) (fun _ => c) :=
  Eventually.of_forall fun _ => .C c

lemma AtZero.neg (hs : AtZero s f) :
    AtZero (-s) (-f) := by
  unfold AtZero at *
  filter_upwards [hs] with z hs using hs.neg

lemma AtZero.add (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s + t) (f + g) := by
  unfold AtZero at *
  filter_upwards [hs, ht] with z hs ht using hs.add ht

lemma AtZero.sub (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s - t) (f - g) := by
  unfold AtZero at *
  filter_upwards [hs, ht] with z hs ht using hs.sub ht

lemma AtZero.mul (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s * t) (f * g) := by
  unfold AtZero at *
  filter_upwards [self_mem_nhdsWithin, hs, ht] with z hz hs ht using hs.mul ht hz

lemma HasSumAt.part (hs : s.HasSumAt z x) (hz : z ≠ 0) :
    HasSumAt s.powerSeriesPart z (z ^ (-s.order) * x) := by
  have eq : HahnSeries.single (-s.order) 1 * s = (s.powerSeriesPart : ℂ⸨X⸩) := by
    nth_rw 2 [← single_order_mul_powerSeriesPart s]
    rw [← mul_assoc, single_mul_single]
    simp
  simpa [eq] using (HasSumAt.single (-s.order) 1).mul hs hz

lemma hasSumAt_zero (s : ℂ⸨X⸩) : HasSumAt s 0 (s.coeff 0) := by
  simpa [HasSumAt] using hasSum_single (f := fun i => s.coeff i * 0 ^ i) 0
    (fun i h => by rw [zero_zpow _ h, mul_zero])

lemma Represents.normal (hs : Represents s r f) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 r) ∧
      EqOn f (fun z => z ^ s.order * g z) (punctured r) ∧
      g 0 = s.coeff s.order := by
  classical
  let g z := if z = 0 then s.coeff s.order else z ^ (-s.order) * f z
  refine ⟨g, ?_, ?_, ite_eq_left rfl⟩
  · apply analyticOnNhd_ball_of_hasSum (a := fun n => PowerSeries.coeff n s.powerSeriesPart)
    intro z hz
    simp only [sub_zero, ← hasSumAt_coe]
    by_cases h : z = 0
    · subst z
      simp only [g, ite_eq_left]
      have : (s.powerSeriesPart : ℂ⸨X⸩).coeff 0 = s.coeff s.order := by
        rw [show (0:ℤ) = ↑(0:ℕ) from rfl, coeff_coe_powerSeries, powerSeriesPart_coeff]
        simp
      rw [← this]
      exact hasSumAt_zero _
    · simp only [g, ite_eq_right h]
      exact (hs h (by simpa using hz)).part h
  · intro z hz
    simp [g, hz.1, mul_inv_cancel_left₀ (zpow_ne_zero _ hz.1)]

lemma AtZero.normal (hs : AtZero s f) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      f =ᶠ[𝓝[≠] 0] (fun z => z ^ s.order * g z) ∧
      g 0 = s.coeff s.order := by
  obtain ⟨r, hr, h⟩ := hs.exists_represents
  obtain ⟨g, hg, e, h₀⟩ := h.normal
  exact ⟨g, hg _ (mem_ball_self hr), e.eventuallyEq_of_mem (punctured_mem hr), h₀⟩

lemma AtZero.eventuallyEq (hs : AtZero s f) (ht : AtZero s g) :
    f =ᶠ[𝓝[≠] 0] g :=
  (Eventually.and hs ht).mono fun _ h => h.1.unique h.2

lemma AtZero.meromorphicAt (hs : AtZero s f) : MeromorphicAt f 0 := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  exact (((MeromorphicAt.id _).zpow s.order).mul hg.meromorphicAt).congr e.symm

lemma AtZero.orderTop (hs : AtZero s f) :
    s.orderTop = meromorphicOrderAt f 0 := by
  by_cases h : s = 0
  · subst s
    rw [orderTop_zero]
    exact (meromorphicOrderAt_eq_top_iff.mpr (hs.eventuallyEq .zero)).symm
  obtain ⟨g, hg, e, h₀⟩ := hs.normal
  rw [← order_eq_orderTop_of_ne_zero h]
  symm
  refine (meromorphicOrderAt_eq_int_iff hs.meromorphicAt).mpr
    ⟨g, hg, h₀ ▸ coeff_order_eq_zero.not.mpr h, ?_⟩
  simpa [EventuallyEq, smul_eq_mul] using e

lemma AtZero.unique (hs : AtZero s f) (ht : AtZero t f) : s = t := by
  have := (hs.sub ht).orderTop
  simpa [meromorphicOrderAt_eq_top_iff, sub_eq_zero] using this

lemma Represents.unique (hs : Represents s r f) (ht : Represents t r f) (hr : 0 < r) :
    s = t :=
  (hs.atZero hr).unique (ht.atZero hr)

lemma Represents.analyticOnNhd (hs : Represents s r f) :
    AnalyticOnNhd ℂ f (punctured r) := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  intro z hz
  refine AnalyticAt.congr ?_ (e.symm.eventuallyEq_of_mem (isOpen_punctured.mem_nhds hz))
  exact (analyticAt_id.zpow hz.1).mul (hg _ (by simpa using hz.2))

lemma Represents.differentiableOn (hs : Represents s r f) :
    DifferentiableOn ℂ f (punctured r) := hs.analyticOnNhd.differentiableOn

lemma Represents.taylor (hf : DifferentiableOn ℂ f (ball 0 r)) :
    Represents (taylorSeries 0 f) r f := by
  intro z _ hz
  rw [hasSumAt_coe]
  simpa using hasSum_taylorSeries hf (z := z) (by simpa using hz)

lemma AtZero.taylor (hf : AnalyticAt ℂ f 0) :
    AtZero (taylorSeries 0 f) f := by
  filter_upwards [(eventually_hasSum_taylorSeries hf).filter_mono nhdsWithin_le_nhds]
    with z hz
  simpa [hasSumAt_coe] using hz

lemma exists_represents (hf : MeromorphicAt f 0)
    (hd : DifferentiableOn ℂ f (punctured r)) :
    ∃ s, Represents s r f := by
  obtain ⟨n, h⟩ := hf
  simp only [sub_zero, smul_eq_mul] at h
  have d : DifferentiableOn ℂ (fun z => z ^ n * f z) (ball 0 r) := by
    intro z hz
    by_cases h₀ : z = 0
    · subst z; exact h.differentiableAt.differentiableWithinAt
    · have hmem : z ∈ punctured r := ⟨h₀, by simpa using hz⟩
      exact ((differentiableAt_id.pow _).mul
        (hd.differentiableAt (isOpen_punctured.mem_nhds hmem))).differentiableWithinAt
  refine ⟨_, ((Represents.single (-(n:ℤ)) 1).mul (.taylor d)).congr ?_⟩
  intro z hz
  simp [inv_mul_cancel_left₀ (pow_ne_zero n hz.1)]

lemma exists_atZero (hf : MeromorphicAt f 0) : ∃ s, AtZero s f := by
  obtain ⟨n, h⟩ := hf
  simp only [sub_zero, smul_eq_mul] at h
  refine ⟨_, ((AtZero.single (-(n:ℤ)) 1).mul (.taylor h)).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [inv_mul_cancel_left₀ (pow_ne_zero n (show z ≠ 0 from hz))]

lemma AtZero.represents (hs : AtZero s f) (hd : DifferentiableOn ℂ f (punctured r)) :
    Represents s r f := by
  intro z hz hz'
  obtain ⟨t, ht⟩ := LaurentSeries.exists_represents hs.meromorphicAt hd
  rw [hs.unique (ht.atZero ((norm_nonneg z).trans_lt hz'))]
  exact ht hz hz'

lemma AtZero.eventually_ne (hs : AtZero s f) (hn : s ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hs.meromorphicAt).mp <| by
    rw [← hs.orderTop]
    simpa

lemma AtZero.inv (hs : AtZero s f) : AtZero s⁻¹ f⁻¹ := by
  by_cases hn : s = 0
  · subst s
    rw [inv_zero]
    exact AtZero.zero.congr <| (hs.eventuallyEq .zero).mono fun z hz => by simp [hz]
  obtain ⟨t, ht⟩ := exists_atZero hs.meromorphicAt.inv
  have : t * s = 1 := (ht.mul hs).unique <| AtZero.one.congr <|
    (hs.eventually_ne hn).mono fun z hz => by simp [hz]
  rwa [← eq_inv_of_mul_eq_one_left this]

lemma Represents.inv (hs : Represents s r f) (hne : ∀ z ∈ punctured r, f z ≠ 0) :
    Represents s⁻¹ r f⁻¹ := by
  intro z hz h
  exact (hs.atZero ((norm_nonneg z).trans_lt h)).inv.represents
    (hs.differentiableOn.inv hne) hz h

lemma meromorphicAt_of_moderate
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f z)
    (n : ℕ) (C : ℝ)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ ^ n * ‖f z‖ ≤ C) :
    MeromorphicAt f 0 := by
  refine ⟨n+1, ?_⟩
  simp only [sub_zero, smul_eq_mul]
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · exact hd.mono fun _ h => (differentiableAt_id.pow _).mul h
  · unfold ContinuousAt
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul]
    refine squeeze_zero_norm' (a := fun z => ‖z‖ * C) ?_ ?_
    · apply eventually_nhdsWithin_iff.mp at h
      filter_upwards [h] with z hz
      by_cases e : z = 0
      · simp [e]
      rw [norm_mul, norm_pow, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (hz e) (norm_nonneg _)
    · simpa using (tendsto_id (x := 𝓝 (0:ℂ))).norm.mul_const C

lemma exists_represents_of_moderate (hr : 0 < r) (hd : DifferentiableOn ℂ f (punctured r))
    (n : ℕ) (C : ℝ) (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ ^ n * ‖f z‖ ≤ C) :
    ∃ s, Represents s r f := by
  refine exists_represents (meromorphicAt_of_moderate ?_ n C h) hd
  filter_upwards [punctured_mem hr] with _ hz
  exact hd.differentiableAt (isOpen_punctured.mem_nhds hz)


def sumAt (s : ℂ⸨X⸩) (z : ℂ) : ℂ := ∑' n, s.coeff n * z ^ n

lemma HasSumAt.sumAt (hs : HasSumAt s z x) : s.sumAt z = x := HasSum.tsum_eq hs

lemma Represents.canonical (hs : Represents s r f) : Represents s r s.sumAt :=
  hs.congr fun _ h => (hs h.1 h.2).sumAt.symm

lemma AtZero.canonical (hs : AtZero s f) : AtZero s s.sumAt :=
  hs.congr (Eventually.mono hs fun _ h => h.sumAt.symm)

variable {e : ℕ+}

lemma Represents.expand (hs : Represents s (r ^ (e:ℕ)) f) :
    Represents (LaurentSeries.expand e s) r (fun z => f (z ^ (e:ℕ))) := by
  intro z hz h
  rw [hasSumAt_expand]
  apply hs (pow_ne_zero _ hz)
  rw [norm_pow]
  exact pow_lt_pow_left₀ h (norm_nonneg _) e.pos.ne'

lemma Represents.of_expand (hs : Represents (LaurentSeries.expand e s) r f) (hr : 0 ≤ r) :
    Represents s (r ^ (e:ℕ)) s.sumAt := by
  intro z hz h
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z e.pos
  have hw : w ≠ 0 := by
    rintro rfl
    exact hz (zero_pow e.pos.ne')
  rw [norm_pow] at h
  have := hs hw (lt_of_pow_lt_pow_left₀ _ hr h)
  rw [hasSumAt_expand] at this
  rwa [this.sumAt]



lemma coeff_derivative_complex (s : ℂ⸨X⸩) (n : ℤ) :
    (derivative ℂ s).coeff n = (n+1 : ℂ) * s.coeff (n+1) := by
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]

lemma derivative_complex_coe (p : ℂ⟦X⟧) :
    derivative ℂ (p : ℂ⸨X⸩) = PowerSeries.derivative p := by
  ext n
  rw [coeff_derivative_complex]
  rcases le_or_gt 0 n with h | h
  · lift n to ℕ using h
    rw [← Nat.cast_succ, coeff_coe_powerSeries, coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast
    ring
  · rw [(hasOrder_coe _).coeff_eq_zero h]
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with h | rfl
    · rw [(hasOrder_coe _).coeff_eq_zero (by omega), mul_zero]
    · simp

lemma derivative_complex_shift (i : ℤ) (s : ℂ⸨X⸩) :
    derivative ℂ (single i 1 * s) =
      single (i - 1) (i:ℂ) * s + single i 1 * derivative ℂ s := by
  ext n
  simp only [coeff_add, coeff_derivative_complex, coeff_single_mul]
  rw [show n-(i-1) = n+1-i by omega, show n-i+1 = n+1-i by omega]
  push_cast
  ring

lemma AtZero.derivative (hs : AtZero s f) : AtZero (derivative ℂ s) (deriv f) := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  generalize s.order = i at e
  have tg := AtZero.taylor hg
  have eq := hs.unique (((AtZero.single i 1).mul tg).congr (by simpa [EventuallyEq] using e.symm))
  rw [eq, derivative_complex_shift, derivative_complex_coe, ← taylorSeries_deriv]
  refine (((AtZero.single _ _).mul tg).add
    ((AtZero.single i 1).mul (.taylor hg.deriv))).congr ?_
  filter_upwards [eventually_eventually_nhdsWithin.mpr e, self_mem_nhdsWithin,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z dz hz hg
  have d := (hasDerivAt_zpow i z (Or.inl hz)).mul hg.differentiableAt.hasDerivAt
  rw [isClosed_singleton.isOpen_compl.nhdsWithin_eq hz] at dz
  simpa using (d.congr_of_eventuallyEq dz).deriv.symm

lemma Represents.derivative (hs : Represents s r f) :
    Represents (derivative ℂ s) r (deriv f) := by
  intro z hz h
  exact (hs.atZero ((norm_nonneg z).trans_lt h)).derivative.represents
    (fun w hw => (hs.analyticOnNhd w hw).deriv.differentiableAt.differentiableWithinAt) hz h




def Converges (s : ℂ⸨X⸩) : Prop := AtZero s s.sumAt

lemma AtZero.converges (hs : AtZero s f) : Converges s := hs.canonical

lemma Converges.atZero (hs : Converges s) : AtZero s s.sumAt := hs

lemma Converges.derivative (hs : Converges s) : Converges (derivative ℂ s) :=
  hs.atZero.derivative.converges


def convergentField : Subfield ℂ⸨X⸩ where
        carrier := {s | s.Converges}
        zero_mem' := AtZero.zero.converges
        one_mem' := AtZero.one.converges
  /- -/ add_mem' {_ _} hs ht := (AtZero.add hs ht).converges
        neg_mem' {_} hs := (AtZero.neg hs).converges
        mul_mem' {_ _} hs ht := (AtZero.mul hs ht).converges
        inv_mem' {_} hs := (AtZero.inv hs).converges

lemma mem_convergentField : s ∈ convergentField ↔ s.Converges := Iff.rfl


def eulerPrim (s : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  ⟨fun n => s.coeff n / n, s.isPWO_support.mono <| by
    intro i hi
    exact fun h => hi (by change s.coeff i / i = 0; rw [h, zero_div])⟩

lemma coeff_eulerPrim (s : ℂ⸨X⸩) (n : ℤ) :
    s.eulerPrim.coeff n = s.coeff n / n := rfl

lemma eulerPrim_eqn (s : ℂ⸨X⸩) :
    single (1:ℤ) 1 * derivative ℂ s.eulerPrim = s - single 0 (s.coeff 0) := by
  ext n
  rw [coeff_single_mul, coeff_derivative_complex, coeff_eulerPrim, sub_add_cancel,
    coeff_sub, coeff_single]
  push_cast
  by_cases hn : n = 0
  · subst n; simp
  · have : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp [hn]
    field_simp

lemma Converges.eulerPrim (hs : Converges s) : Converges s.eulerPrim := by
  unfold Converges AtZero HasSumAt at *
  filter_upwards [hs] with z hz
  apply Summable.hasSum
  refine hz.summable.norm.of_norm_bounded fun n => ?_
  rw [coeff_eulerPrim, div_mul_eq_mul_div, norm_div]
  by_cases hn : n = 0
  · subst n; simp
  · refine div_le_self (norm_nonneg _) ?_
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn

lemma HasSumAt.of_norm_le (hs : HasSumAt s z x) {w : ℂ} (hw : ‖w‖ ≤ ‖z‖) :
    HasSumAt s w (s.sumAt w) := by
  by_cases hz : w = 0
  · subst w; rw [(hasSumAt_zero s).sumAt]; exact hasSumAt_zero _
  have hz' : z ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le hw)
  let p := s.powerSeriesPart
  have tsum : Summable (fun n => PowerSeries.coeff n p * w ^ n) := by
    refine ((hasSumAt_coe p).mp (hs.part hz')).summable.norm.of_norm_bounded fun n => ?_
    simp only [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
  have h := (HasSumAt.single s.order 1).mul ((hasSumAt_coe _).mpr tsum.hasSum) hz
  dsimp [p] at h
  rw [single_order_mul_powerSeriesPart] at h
  rwa [h.sumAt]

lemma HasSumAt.represents (hs : HasSumAt s z x) : Represents s ‖z‖ s.sumAt :=
  fun _ _ h => hs.of_norm_le h.le

lemma HasSumAt.converges (hs : HasSumAt s z x) (hz : z ≠ 0) : Converges s :=
  (hs.represents.atZero (norm_pos_iff.mpr hz)).converges

end LaurentSeries
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveExpansion -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane LaurentSeries Function Filter Topology

variable {N : ℕ} {f g : ℍ → ℂ} {s t : ℂ⸨X⸩}

def q (N : ℕ) (z : ℍ) : ℂ :=
  Periodic.qParam N z

def HasExpansion (N : ℕ) (f : ℍ → ℂ) (s : ℂ⸨X⸩) : Prop :=
  ∀ᶠ z in atImInfty, HasSumAt s (q N z) (f z)

def Expands (N : ℕ) (f : ℍ → ℂ) : Prop := ∃ s, HasExpansion N f s

def expansion (N : ℕ) (f : ℍ → ℂ) : ℂ⸨X⸩ :=
  Classical.epsilon (HasExpansion N f)

lemma HasExpansion.expands (hs : HasExpansion N f s) : Expands N f := ⟨_, hs⟩

lemma Expands.has (hf : Expands N f) : HasExpansion N f (expansion N f) :=
  Classical.epsilon_spec hf

lemma level_pos (N : ℕ) [NeZero N] : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)

lemma q_ne (N : ℕ) (z : ℍ) : q N z ≠ 0 := Periodic.qParam_ne_zero _

lemma q_mem (N : ℕ) [NeZero N] (z : ℍ) : q N z ∈ punctured 1 :=
  ⟨q_ne N z, norm_qParam_lt_one ..⟩

lemma q_mul_pow (N d : ℕ) [NeZero d] (z : ℍ) : q (N * d) z ^ d = q N z := by
  unfold q Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

lemma q_pow (N : ℕ) [NeZero N] (z : ℍ) : q N z ^ N = q 1 z := by
  simpa using q_mul_pow 1 N z

lemma tendsto_q (N : ℕ) [NeZero N] : Tendsto (q N) atImInfty (𝓝[≠] 0) :=
  (Periodic.qParam_tendsto (level_pos N)).comp tendsto_coe_atImInfty

lemma tendsto_q_zero (N : ℕ) [NeZero N] : Tendsto (q N) atImInfty (𝓝 0) :=
  (tendsto_q N).mono_right nhdsWithin_le_nhds

lemma transfer_disk [NeZero N] {P : ℂ → ℂ → Prop}
    (h : ∀ᶠ z in atImInfty, P (q N z) (f z)) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), P x (cuspFunction N f x) := by
  have hp := level_pos N
  have ht := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hp)
  filter_upwards [ht.eventually h, punctured_mem zero_lt_one] with x h' hx
  dsimp only [comp_apply] at h'
  have eq : q N (ofComplex (Periodic.invQParam N x)) = x := by
    unfold q
    rw [ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one hp hx.2 hx.1)]
    exact Periodic.qParam_right_inv hp.ne' hx.1
  rw [cuspFunction, Periodic.cuspFunction_eq_of_ne_zero _ _ hx.1]
  rwa [eq] at h'

namespace HasExpansion

lemma atZero [NeZero N] (hs : HasExpansion N f s) : AtZero s (cuspFunction N f) :=
  transfer_disk hs

lemma unique [NeZero N] (hs : HasExpansion N f s) (ht : HasExpansion N f t) : s = t :=
  hs.atZero.unique ht.atZero

lemma eq [NeZero N] (hs : HasExpansion N f s) : expansion N f = s :=
  hs.expands.has.unique hs

lemma eventuallyEq (hs : HasExpansion N f s) (ht : HasExpansion N g s) :
    f =ᶠ[atImInfty] g :=
  (Eventually.and hs ht).mono fun _ h => h.1.unique h.2

lemma congr (hs : HasExpansion N f s) (h : f =ᶠ[atImInfty] g) : HasExpansion N g s :=
  (h.and hs).mono fun _ hz => hz.1 ▸ hz.2

lemma ofDisk [NeZero N] {p : ℂ → ℂ} (hp : AtZero s p) : HasExpansion N (p ∘ q N) s :=
  (tendsto_q N).eventually hp

lemma ofDisk_taylor [NeZero N] {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) :
    HasExpansion N (p ∘ q N) (taylorSeries 0 p) :=
  ofDisk (.taylor hp)

lemma zero : HasExpansion N 0 0 :=
  Eventually.of_forall fun _ => .zero

lemma one : HasExpansion N 1 1 :=
  Eventually.of_forall fun _ => .one

lemma C (c : ℂ) : HasExpansion N (fun _ => c) (HahnSeries.C c) :=
  Eventually.of_forall fun _ => .C c

lemma single (i : ℤ) : HasExpansion N (fun z => q N z ^ i) (HahnSeries.single i 1) :=
  Eventually.of_forall fun z => by
    simpa using HasSumAt.single (z := q N z) i 1

lemma add (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f + g) (s + t) :=
  (Eventually.and hs ht).mono fun _ h => h.1.add h.2

lemma neg (hs : HasExpansion N f s) : HasExpansion N (-f) (-s) :=
  Eventually.mono hs fun _ h => h.neg

lemma sub (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f - g) (s - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hs.add ht.neg

lemma mul (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f * g) (s * t) :=
  (Eventually.and hs ht).mono fun z h => h.1.mul h.2 (q_ne N z)

lemma smul (c : ℂ) (hs : HasExpansion N f s) : HasExpansion N (c • f) (c • s) :=
  Eventually.mono hs fun _ h => h.smul c

lemma pow (hs : HasExpansion N f s) (n : ℕ) : HasExpansion N (f ^ n) (s ^ n) :=
  Eventually.mono hs fun z h => h.pow (q_ne N z) n

lemma expand (hs : HasExpansion N f s) (d : ℕ+) :
    HasExpansion (N * d) f (LaurentSeries.expand d s) :=
  Eventually.mono hs fun z h => by
    rw [hasSumAt_expand, q_mul_pow]; exact h

variable [NeZero N]

lemma comp_q (hs : HasExpansion N f s) : cuspFunction N f ∘ q N =ᶠ[atImInfty] f :=
  (ofDisk hs.atZero).eventuallyEq hs

lemma eventually_ne (hs : HasExpansion N f s) (hs₀ : s ≠ 0) :
    ∀ᶠ z in atImInfty, f z ≠ 0 := by
  filter_upwards [hs.comp_q, (tendsto_q N).eventually (hs.atZero.eventually_ne hs₀)]
  rintro z hz h
  exact hz ▸ h

lemma inv (hs : HasExpansion N f s) : HasExpansion N f⁻¹ s⁻¹ :=
  (ofDisk hs.atZero.inv).congr hs.comp_q.inv

lemma div (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f / g) (s / t) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hs.mul ht.inv

lemma zpow (hs : HasExpansion N f s) (n : ℤ) : HasExpansion N (f ^ n) (s ^ n) := by
  cases n with
  | ofNat n => simpa using hs.pow n
  | negSucc n => simpa using (hs.pow (n+1)).inv

lemma tendsto_iff (hs : HasExpansion N f s) {L : Filter ℂ} :
    Tendsto f atImInfty L ↔ Tendsto (cuspFunction N f) (𝓝[≠] 0) L :=
  ⟨fun h S hS => transfer_disk (P := fun _ y => y ∈ S) (h hS),
    fun h => (h.comp (tendsto_q N)).congr' hs.comp_q⟩

lemma bounded_iff (hs : HasExpansion N f s) :
    IsBoundedAtImInfty f ↔ 0 ≤ s.orderTop := by
  rw [hs.atZero.orderTop]
  constructor
  · intro h
    by_contra! hneg
    have ht := tendsto_norm_atTop_iff_cobounded.mpr
      (hs.tendsto_iff.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hneg))
    obtain ⟨B, hB⟩ := (Asymptotics.isBigO_one_iff ℝ).mp h
    change ∀ᶠ z in atImInfty, ‖f z‖ ≤ B at hB
    obtain ⟨_, h₁, h₂⟩ := (hB.and (ht.eventually (eventually_gt_atTop B))).exists
    exact h₂.not_ge h₁
  · intro h
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs.atZero.meromorphicAt h
    exact (hs.tendsto_iff.mpr hc).isBigO_one ℝ

lemma zero_iff (hs : HasExpansion N f s) :
    IsZeroAtImInfty f ↔ 0 < s.orderTop := by
  change Tendsto _ _ _ ↔ _
  rw [hs.tendsto_iff, hs.atZero.orderTop,
    tendsto_zero_iff_meromorphicOrderAt_pos hs.atZero.meromorphicAt]

lemma q_one : HasExpansion N (q 1) (HahnSeries.single (N : ℤ) 1) := by
  simpa [q_pow] using single (N := N) N

end HasExpansion

lemma orderTop_pow (s : ℂ⸨X⸩) (n : ℕ) : (s ^ n).orderTop = n • s.orderTop := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

private lemma order_shift (a b : WithTop ℤ) (hb : 0 < b) :
    ∃ n : ℕ, 0 ≤ a + n • b := by
  induction a with
  | top => exact ⟨0, by simp⟩
  | coe a =>
    induction b with
    | top => exact ⟨1, by simp⟩
    | coe b =>
      obtain ⟨n, hn⟩ := Archimedean.arch (-a) (WithTop.coe_pos.mp hb)
      exact ⟨n, by exact_mod_cast (neg_le_iff_add_nonneg'.mp hn)⟩

namespace Expands

lemma mul (hf : Expands N f) (hg : Expands N g) : Expands N (f * g) :=
  (hf.has.mul hg.has).expands

lemma add (hf : Expands N f) (hg : Expands N g) : Expands N (f + g) :=
  (hf.has.add hg.has).expands

lemma sub (hf : Expands N f) (hg : Expands N g) : Expands N (f - g) :=
  (hf.has.sub hg.has).expands

lemma neg (hf : Expands N f) : Expands N (-f) :=
  hf.has.neg.expands

lemma pow (hf : Expands N f) (n : ℕ) : Expands N (f ^ n) :=
  (hf.has.pow n).expands

lemma smul (hf : Expands N f) (c : ℂ) : Expands N (c • f) :=
  (hf.has.smul c).expands

lemma congr (hf : Expands N f) (h : f =ᶠ[atImInfty] g) : Expands N g :=
  (hf.has.congr h).expands

variable [NeZero N]

lemma inv (hf : Expands N f) : Expands N f⁻¹ :=
  hf.has.inv.expands

lemma div (hf : Expands N f) (hg : Expands N g) : Expands N (f / g) :=
  (hf.has.div hg.has).expands

lemma mul_pow (hf : Expands N f) (hg : Expands N g) (hg₀ : IsZeroAtImInfty g) :
    ∃ n : ℕ, IsBoundedAtImInfty (f * g ^ n) := by
  obtain ⟨n, hn⟩ := order_shift (expansion N f).orderTop _ (hg.has.zero_iff.mp hg₀)
  use n
  rwa [(hf.has.mul (hg.has.pow n)).bounded_iff, HahnSeries.orderTop_mul, orderTop_pow]

end Expands


def Slow (f : ℍ → ℂ) : Prop := ∃ n : ℕ, IsBoundedAtImInfty (f * q 1 ^ n)

lemma Expands.slow [NeZero N] (hf : Expands N f) : Slow f :=
  hf.mul_pow HasExpansion.q_one.expands (tendsto_q_zero 1)

def Period (N : ℕ) (f : ℍ → ℂ) : Prop :=
  Periodic (f ∘ ofComplex) ((N : ℝ) : ℂ)

variable [NeZero N]
open scoped Manifold

set_option maxHeartbeats 800000 in
lemma cusp_diff (hp : Period N f) (hd : MDiff f) :
    DifferentiableOn ℂ (cuspFunction N f) (punctured 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [← Periodic.qParam_right_inv (level_pos N).ne' hz.1]
  refine Periodic.differentiableAt_cuspFunction (level_pos N).ne' hp ?_
  exact UpperHalfPlane.mdifferentiableAt_iff.mp (hd ⟨_, Periodic.im_invQParam_pos_of_norm_lt_one
    (level_pos N) hz.2 hz.1⟩)

lemma HasExpansion.hasSum (hs : HasExpansion N f s) (hp : Period N f) (hd : MDiff f)
    (z : ℍ) : HasSumAt s (q N z) (f z) := by
  rw [← eq_cuspFunction z (level_pos N).ne' hp]
  exact hs.atZero.represents (cusp_diff hp hd) (q_ne N z) (q_mem N z).2

lemma Slow.expands (hf : Slow f) (hp : Period N f) (hd : MDiff f) : Expands N f := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨C, hC⟩ := (Asymptotics.isBigO_one_iff ℝ).mp hn
  have h : ∀ᶠ z in atImInfty, ‖q N z‖ ^ (N * n) * ‖f z‖ ≤ C := by
    change ∀ᶠ z in atImInfty, ‖f z * q 1 z ^ n‖ ≤ C at hC
    filter_upwards [hC] with z hz
    rwa [← norm_pow, pow_mul, q_pow, mul_comm, ← norm_mul]
  obtain ⟨s, hs⟩ := exists_represents_of_moderate zero_lt_one (cusp_diff hp hd) _ _
    (transfer_disk (P := fun x y => ‖x‖ ^ (N * n) * ‖y‖ ≤ C) h)
  refine ⟨s, Eventually.of_forall fun z => ?_⟩
  rw [← eq_cuspFunction z (level_pos N).ne' hp]
  exact hs (q_ne N z) (q_mem N z).2

lemma hasExpansion_qExpansion (hp : Period N f) (hd : MDiff f) (hb : IsBoundedAtImInfty f) :
    HasExpansion N f (qExpansion N f) :=
  Eventually.of_forall fun z => (hasSumAt_coe _).mpr
    (hasSum_qExpansion (level_pos N) hp hd hb z)

lemma hasExpansion_one (hp : Period 1 f) (hd : MDiff f) (hb : IsBoundedAtImInfty f) :
    HasExpansion 1 f (qExpansion 1 f) := by
  simpa using hasExpansion_qExpansion hp hd hb

lemma HasExpansion.expand_one (hs : HasExpansion 1 f s) (N : ℕ) [NeZero N] :
    HasExpansion N f (LaurentSeries.expand ⟨N, NeZero.pos N⟩ s) := by
  simpa using hs.expand ⟨N, NeZero.pos N⟩

lemma HasExpansion.expand_coeff (hs : HasExpansion 1 f s) (N : ℕ) [NeZero N] (i : ℤ) :
    (expansion N f).coeff (N * i) = s.coeff i := by
  rw [(hs.expand_one N).eq]
  exact coeff_expand_mul ⟨N, NeZero.pos N⟩ _ _

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Basic -/
section
namespace OAI.NumberTheory.Transcendence


public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ



instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD -/
section
open UpperHalfPlane ModularForm MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ)

noncomputable def sample (s : Finset ℍ) : ModularForm Γ k →ₗ[ℂ] (s → ℂ) where
  toFun f z := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_one : ∃ s : Finset ℍ,
    ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ s, f z = 0) → f = 0 := by
  classical
  let K (s : Finset ℍ) := LinearMap.ker (sample 𝒮ℒ k s)
  have mem (s : Finset ℍ) (f : ModularForm 𝒮ℒ k) : f ∈ K s ↔ ∀ z ∈ s, f z = 0 := by
    unfold K
    rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  let d (s : Finset ℍ) := Module.finrank ℂ (K s)
  obtain ⟨s, hs⟩ := Nat.sInf_mem (Set.range_nonempty d)
  refine ⟨s, fun f hf => ?_⟩
  ext z
  have he : K (insert z s) = K s := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro g hg
      rw [mem] at hg ⊢
      exact fun v hv => hg v (Finset.mem_insert_of_mem hv)
    · change d s ≤ d _
      rw [hs]
      exact Nat.sInf_le (Set.mem_range_self _)
  have hh := (mem s f).mpr hf
  rw [← he, mem] at hh
  exact hh z (Finset.mem_insert_self ..)

theorem finiteDim_ModularForm [Γ.IsArithmetic] :
    FiniteDimensional ℂ (ModularForm Γ k) := by
  obtain ⟨s, hs⟩ := sample_one (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  apply FiniteDimensional.of_injective (sample Γ k s)
  rw [injective_iff_map_eq_zero]
  intro f hf
  suffices ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff]
  apply hs
  intro z hz
  
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa⟩

theorem finiteDim_CuspForm [Γ.IsArithmetic] :
    FiniteDimensional ℂ (CuspForm Γ k) :=
  letI := finiteDim_ModularForm Γ k
  FiniteDimensional.of_injective CuspForm.toModularFormₗ CuspForm.toModularFormₗ_injective

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.SL -/
section
open Matrix SpecialLinearGroup MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hs : Function.Surjective φ)


private theorem lift_mul {A : SL(2, S)} (B : SL(2, R))
    (h : ∃ C, SpecialLinearGroup.map φ C = A * SpecialLinearGroup.map φ B) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * B⁻¹, by rw [map_mul, map_inv, hC, mul_inv_cancel_right]⟩


include hs in
private theorem lift_one (A : SL(2, S)) (hA : A 0 1 = 1) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨x, hx⟩ := hs (A 0 0)
  obtain ⟨y, hy⟩ := hs (A 1 1)
  have hdet := A.2
  rw [Matrix.det_fin_two, hA, one_mul] at hdet
  refine ⟨⟨!![x, 1; x * y - 1, y], by simp⟩, ?_⟩
  ext i j
  change φ (!![x, 1; x * y - 1, y] i j) = _
  fin_cases i <;> fin_cases j <;> simp [hx, hy, hA, sub_eq_iff_eq_add.mpr
    (sub_eq_iff_eq_add'.mp hdet)]

include hs in
private theorem lift_zero (A : SL(2, S)) (hA : A 0 1 = 0) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨y, hy⟩ := hs (A 1 1)
  have hdet := A.2
  rw [Matrix.det_fin_two, hA, zero_mul, sub_zero] at hdet
  apply lift_mul φ ⟨!![1, y; 0, 1], by simp⟩
  apply lift_one φ hs
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, zero_mul, add_zero]
  change A 0 0 * φ y = 1
  rw [hy, hdet]

theorem SL2_surjective {T : Type*} [EuclideanDomain T]
    (f : T →+* S) (hf : Function.Surjective f) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin 2) f) := by
  intro A
  obtain ⟨y, hy⟩ := hf (A 0 1)
  induction y using (EuclideanDomain.r_wellFounded (R := T)).induction generalizing A with
  | h y ih =>
    by_cases he : y = 0
    · apply lift_zero f hf A
      rw [← hy, he, map_zero]
    obtain ⟨x, hx⟩ := hf (A 0 0)
    apply lift_mul f ⟨!![0, 1; -1, -(x / y)], by simp⟩
    apply ih (x % y) (EuclideanDomain.mod_lt _ he)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change f (x % y) = A 0 0 * f 1 + A 0 1 * f (-(x / y))
    rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, hx, hy, map_one, map_neg, mul_one,
      mul_neg, sub_eq_add_neg]

theorem SL2_surjective_mod (N : ℕ) :
    Function.Surjective
      (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) :=
  SL2_surjective _ (ZMod.ringHom_surjective _)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform -/
section
section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

abbrev Forms (N : ℕ) := CuspForm (Gamma1 N) 2


def coeff (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

abbrev G := GL (Fin 2) ℚ
abbrev toReal : G →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)


def gl (m : Matrix (Fin 2) (Fin 2) ℚ) : G :=
  if h : m.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero m h else 1

def W (N : ℕ) : G := gl !![0, -1; N, 0]


def fricke (N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[(2:ℤ)] toReal (W N)




def TraceZero (K : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (γ : Fin r → SL(2, ℤ)), (∀ i, γ i ∈ Gamma1 K) ∧
    ∑ i, f ∣[(2:ℤ)] γ i = 0


def IsNew (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N →
    TraceZero (N / p) f ∧ TraceZero (N / p) (fricke N f)


def HasCharacter {N : ℕ} (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[(2:ℤ)] γ = ε (γ 1 1) • f



def Hecke {N : ℕ} (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
    ∑ d ∈ (m.gcd n).divisors, (d : ℂ) * ε d * a (m / d * (n / d))



structure Newform where
  level : ℕ
  positive : 0 < level
  form : Forms level
  eps : DirichletCharacter ℂ level
  normalized : coeff form 1 = 1
  diamond : HasCharacter form eps
  hecke : Hecke eps (coeff form)
  isNew : IsNew level form

namespace Newform

instance (f : Newform) : NeZero f.level := ⟨f.positive.ne'⟩
instance : CoeFun Newform (fun _ => ℍ → ℂ) := ⟨fun f => f.form⟩


abbrev a (f : Newform) : ℕ → ℂ := coeff f



def L (f : Newform) (n : ℕ) : ℂ := LSeries f.a n


def w (f : Newform) : ℂ := -coeff (fricke f.level f) 1


def Related (f g : Newform) : Prop :=
  f.level = g.level ∧ ∃ σ : Gal(ℂ/ℚ), ∀ n, σ (f.a n) = g.a n



def gal (σ : Gal(ℂ/ℚ)) (f : Newform) : Newform :=
  letI : Nonempty Newform := ⟨f⟩
  Classical.epsilon fun g => f.level = g.level ∧ ∀ n, σ (f.a n) = g.a n

abbrev conjQ : Gal(ℂ/ℚ) := Complex.conjAe.restrictScalars ℚ


def bar (f : Newform) : Newform := gal conjQ f

def setoid : Setoid Newform where
  r := Related
  iseqv := by
    refine ⟨fun f => ⟨rfl, 1, fun _ => rfl⟩, ?_, ?_⟩
    · rintro f g ⟨l, σ, e⟩
      exact ⟨l.symm, σ.symm, fun n => by rw [← e, σ.symm_apply_apply]⟩
    · rintro f g h ⟨l, σ, e⟩ ⟨l', σ', e'⟩
      exact ⟨l.trans l', σ' * σ, fun n => by rw [AlgEquiv.mul_apply, e, e']⟩

end Newform


def Orbit := Quotient Newform.setoid
def Newform.orbit (f : Newform) : Orbit := Quotient.mk _ f

theorem orbit_eq {f g : Newform} : f.orbit = g.orbit ↔ f.Related g :=
  ⟨Quotient.exact, @Quotient.sound _ Newform.setoid f g⟩


structure Orbit.Member (O : Orbit) where
  val : Newform
  property : val.orbit = O

theorem Orbit.Member.ext {O : Orbit} {x y : Orbit.Member O} (hv : x.val = y.val) : x = y := by
  cases x; cases y; congr
theorem Orbit.Member.ext_iff {O : Orbit} {x y : Orbit.Member O} : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, Orbit.Member.ext⟩


instance : CoeSort Orbit Type := ⟨Orbit.Member⟩

namespace Orbit

variable (O : Orbit)

def rep : O := ⟨Quotient.out O, Quotient.out_eq O⟩

instance : Nonempty O := ⟨O.rep⟩

def level : ℕ := Quotient.lift (s := Newform.setoid) Newform.level (fun _ _ h => h.1) O

variable {O}

@[simp] theorem level_orbit (f : Newform) : f.orbit.level = f.level := rfl

theorem level_eq (f : O) : f.val.level = O.level :=
  (level_orbit f.val).symm.trans (congrArg level f.property)

instance : NeZero O.level := by
  rw [← level_eq O.rep]
  infer_instance

end Orbit



class GaloisTheory : Prop where
  
  a_injective : Function.Injective Newform.a
  level_ge_two (f : Newform) : 2 ≤ f.level
  gal_level (σ : Gal(ℂ/ℚ)) (f : Newform) : (f.gal σ).level = f.level
  gal_a (σ : Gal(ℂ/ℚ)) (f : Newform) (n : ℕ) : (f.gal σ).a n = σ (f.a n)
  gal_eps (σ : Gal(ℂ/ℚ)) (f : Newform) (d : ℤ) : (f.gal σ).eps d = σ (f.eps d)
  algebraic (f : Newform) (n : ℕ) : f.a n ∈ qbar

namespace Newform
open GaloisTheory

variable [GaloisTheory] (σ σ' : Gal(ℂ/ℚ)) (f : Newform)

theorem gal_orbit : (f.gal σ).orbit = f.orbit :=
  (orbit_eq.mpr ⟨(gal_level σ f).symm, σ, fun n => (gal_a σ f n).symm⟩).symm

theorem gal_mul : f.gal (σ * σ') = (f.gal σ').gal σ := by
  apply a_injective
  funext n
  rw [gal_a, gal_a, gal_a, AlgEquiv.mul_apply]

theorem gal_one : f.gal 1 = f :=
  a_injective (funext (gal_a 1 f))

theorem bar_a (n : ℕ) : f.bar.a n = conj (f.a n) := gal_a _ f n

theorem bar_bar : f.bar.bar = f := by
  apply a_injective
  funext n
  rw [bar_a, bar_a, starRingEnd_self_apply]

theorem bar_L (n : ℕ) : f.bar.L n = conj (f.L n) := by
  simp only [L, LSeries, LSeries.term, bar_a, Complex.conj_tsum, apply_ite (starRingEnd ℂ),
    map_zero, Complex.cpow_natCast, map_div₀, map_pow, map_natCast]

end Newform

namespace Orbit

variable (O : Orbit)


def gal (σ : Gal(ℂ/ℚ)) : Equiv.Perm O :=
  Classical.epsilon fun g => ∀ f, (g f).val = f.val.gal σ

def bar : Equiv.Perm O := O.gal Newform.conjQ

variable [GaloisTheory] (σ σ' : Gal(ℂ/ℚ))

theorem gal_val (f : O) : (O.gal σ f).val = f.val.gal σ := by
  refine Classical.epsilon_spec (p := fun g : Equiv.Perm O =>
    ∀ f, (g f).val = f.val.gal σ) ?_ f
  let g (σ : Gal(ℂ/ℚ)) (f : O) : O :=
    ⟨f.val.gal σ, (f.val.gal_orbit σ).trans f.property⟩
  have h (σ σ' : Gal(ℂ/ℚ)) (h : σ' * σ = 1) (f : O) : g σ' (g σ f) = f := by
    apply Member.ext
    change (f.val.gal σ).gal σ' = _
    rw [← Newform.gal_mul, h, Newform.gal_one]
  exact ⟨⟨g σ, g σ⁻¹, h _ _ (inv_mul_cancel _), h _ _ (mul_inv_cancel _)⟩, fun _ => rfl⟩

theorem bar_val (f : O) : (O.bar f).val = f.val.bar := gal_val O _ f

theorem bar_bar (f : O) : O.bar (O.bar f) = f := by
  apply Member.ext
  rw [bar_val, bar_val, Newform.bar_bar]

theorem gal_mul (f : O) : O.gal (σ * σ') f = O.gal σ (O.gal σ' f) := by
  apply Member.ext
  rw [gal_val, gal_val, gal_val, Newform.gal_mul]

theorem gal_one (f : O) : O.gal 1 f = f := by
  apply Member.ext
  rw [gal_val, Newform.gal_one]

theorem transitive (f g : O) : ∃ σ : Gal(ℂ/ℚ), O.gal σ f = g := by
  obtain ⟨-, σ, h⟩ := orbit_eq.mp (f.property.trans g.property.symm)
  refine ⟨σ, Member.ext ?_⟩
  rw [gal_val]
  exact GaloisTheory.a_injective (funext fun n => (GaloisTheory.gal_a σ f.val n).trans (h n))

end Orbit

class FrickeTheory : Prop where
  w_ne_zero (f : Newform) : f.w ≠ 0
  w_alg (f : Newform) : f.w ∈ qbar
  scalar (f : Newform) : fricke f.level f = (-f.w) • (f.bar : ℍ → ℂ)
  transform (f : Newform) (z : ℍ) :
    f (ofComplex (-1 / (f.level * (z : ℂ)))) = -f.w * f.level * (z : ℂ)^2 * f.bar z
  gal_bar (σ : Gal(ℂ/ℚ)) (f : Newform) : f.bar.gal σ = (f.gal σ).bar
  gal_w (σ : Gal(ℂ/ℚ)) (f : Newform) (u : ℕ)
    (hu : ∀ z : ℂ, z ^ f.level = 1 → σ z = z ^ u) :
    σ f.w = ((f.gal σ).eps u)⁻¹ * (f.gal σ).w



open Filter Topology

namespace Newform


def eichler (f : Newform) (z : ℂ) : ℂ :=
  ∑' d : ℕ, f.a d / d * Complex.exp (2 * Real.pi * Complex.I * z * d)


def J (f : Newform) {M : ℕ} (r : ZMod M) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun y => f.eichler (r.val / (M : ℂ) + y * Complex.I))


def period (f : Newform) (γ : SL(2, ℤ)) : ℂ :=
  f.eichler ((γ • I : ℍ) : ℂ) - f.eichler I

end Newform

class EichlerTheory : Prop where
  summable (f : Newform) {z : ℂ} (hz : 0 < z.im) :
    Summable fun d : ℕ => f.a d / d * Complex.exp (2 * Real.pi * Complex.I * z * d)
  deriv (f : Newform) (z : ℍ) :
    HasDerivAt f.eichler (2 * Real.pi * Complex.I * f z) z
  infinity (f : Newform) : Tendsto (fun z : ℍ => f.eichler z) atImInfty (𝓝 0)
  cusp (f : Newform) {M : ℕ} [NeZero M] (a : ℤ) :
    Tendsto (fun y : ℝ => f.eichler (a / (M : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (f.J (a : ZMod M)))



open Function.Periodic ModularFormClass

section Expansion

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ}

theorem qSum (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (f : CuspForm Γ k) (z : ℍ) :
    HasSum (fun m : ℕ => (qExpansion h f).coeff m * qParam h z ^ m) (f z) :=
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  hasSum_qExpansion hh (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (holo f) (bdd_at_infty f) z

def qLinear [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (n : ℕ) :
    CuspForm Γ k →ₗ[ℂ] ℂ where
  toFun f := (qExpansion h f).coeff n
  map_add' f g := by rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ, map_add]
  map_smul' z f := by
    change (qExpansion h (z • (f : ℍ → ℂ))).coeff n = z • _
    rw [ModularForm.qExpansion_smul hh hΓ, map_smul]

theorem q_ext (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {f g : CuspForm Γ k}
    (he : ∀ m, (qExpansion h f).coeff m = (qExpansion h g).coeff m) : f = g := by
  refine CuspForm.ext (fun z => (qSum hh hΓ f z).unique ?_)
  simp_rw [he]
  exact qSum hh hΓ g z

end Expansion

theorem one_period (N : ℕ) :
    1 ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

def coeffLinear (N n : ℕ) : Forms N →ₗ[ℂ] ℂ := qLinear one_pos (one_period N) n

variable {N : ℕ}

theorem coeff_zero (f : Forms N) : coeff f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos (one_period N)

theorem coeff_ext {f g : Forms N} (he : ∀ n, 0 < n → coeff f n = coeff g n) : f = g := by
  apply q_ext one_pos (one_period N)
  rintro (_ | n)
  · exact (coeff_zero f).trans (coeff_zero g).symm
  · exact he _ (Nat.succ_pos n)

namespace Newform

theorem a_zero (f : Newform) : f.a 0 = 0 := coeff_zero _
theorem a_one (f : Newform) : f.a 1 = 1 := f.normalized

theorem hasSum (f : Newform) (z : ℍ) :
    HasSum (fun m : ℕ => f.a m * qParam 1 z ^ m) (f z) :=
  qSum one_pos (one_period _) f.form z

theorem ne_zero (f : Newform) : (f : ℍ → ℂ) ≠ 0 := by
  intro h
  have : coeff f 1 = 0 := by rw [h, coeff, qExpansion_zero, map_zero]
  exact one_ne_zero (f.normalized.symm.trans this)

end Newform



open Matrix

theorem diamond_lift (d : ZMod N) (hd : IsUnit d) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ (γ 1 1 : ZMod N) = d := by
  obtain ⟨u, rfl⟩ := hd
  let s : SL(2, ZMod N) := ⟨!![↑u⁻¹, 0; 0, ↑u], by simp⟩
  obtain ⟨γ, hγ⟩ := Elliptic.SL2_surjective_mod N s
  exact ⟨γ, Gamma0_mem.mpr (congrArg (fun t : SL(2, ZMod N) => t 1 0) hγ),
    congrArg (fun t : SL(2, ZMod N) => t 1 1) hγ⟩

theorem HasCharacter.unique {f : ℍ → ℂ} {ε ε' : DirichletCharacter ℂ N} (h : HasCharacter f ε)
    (hf : f ≠ 0) (h' : HasCharacter f ε') : ε = ε' := by
  ext u
  obtain ⟨γ, hγ, e⟩ := diamond_lift (u : ZMod N) u.isUnit
  apply smul_left_injective ℂ hf
  rw [← e]
  exact (h γ hγ).symm.trans (h' γ hγ)

theorem Newform.ext {f g : Newform} (hl : f.level = g.level)
    (he : ∀ n, 0 < n → f.a n = g.a n) : f = g := by
  have h := f.diamond
  have h' := g.diamond
  have hf := f.ne_zero
  rcases f with ⟨N, hN, f, ε, _⟩
  rcases g with ⟨M, hM, g, ε', _⟩
  change N = M at hl
  subst M
  have : f = g := coeff_ext he
  subst g
  have : ε = ε' := h.unique hf h'
  subst ε'
  rfl





theorem linearIndependent_of_scaling
    {ι α V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (a : ι → α → ℂ) (ha : Function.Injective a)
    (h : ∀ (s : Finset ι) (b : ι → ℂ), ∑ i ∈ s, b i • v i = 0 →
      ∀ t, ∑ i ∈ s, (b i * a i t) • v i = 0) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro b hb
    have aux (j) (hj : j ∈ s) : b j = 0 := by
      have : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨t, ht⟩ := Function.ne_iff.mp (ha.ne this)
      let c k := b k * (a k t - a i t)
      have ci : c i = 0 := by simp [c]
      have hc : ∑ k ∈ insert i s, c k • v k = 0 := by
        simp only [c, mul_sub, sub_smul, Finset.sum_sub_distrib, h _ _ hb]
        simp_rw [mul_comm _ (a i t), mul_smul]
        rw [← Finset.smul_sum, hb, smul_zero, sub_self]
      rw [Finset.sum_insert hi, ci, zero_smul, zero_add] at hc
      exact (mul_eq_zero.mp (ih c hc j hj)).resolve_right (sub_ne_zero.mpr ht)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun k hk => by rw [aux k hk, zero_smul]),
  /- -/ add_zero] at hb
      exact (smul_eq_zero.mp hb).resolve_right (hv _)
    · exact aux j hj


def coeLinear (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ) :
    CuspForm Γ k →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Stable

variable {ι : Type*} (f : ι → Forms N) (ε : ι → DirichletCharacter ℂ N)
    (s : Finset ι) (b : ι → ℂ) (hb : ∑ i ∈ s, b i • f i = 0)

include hb

theorem sum_coeff_eq_zero (n : ℕ) :
    ∑ i ∈ s, b i * coeff (f i) n = 0 := by
  have h := congrArg (coeffLinear N n) hb
  simp only [map_sum, map_smul, map_zero] at h
  exact h

theorem sum_eps_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i)) (d : ZMod N) :
    ∑ i ∈ s, (b i * ε i d) • f i = 0 := by
  by_cases hd : IsUnit d
  · obtain ⟨γ, hγ, rfl⟩ := diamond_lift d hd
    let L := coeLinear (Gamma1 N) 2
    have linj : Function.Injective L := DFunLike.coe_injective
    apply linj
    have h := congrArg (fun v => L v ∣[(2:ℤ)] γ) hb
    beta_reduce at h
    simp only [map_sum, map_smul, map_zero, SlashAction.sum_slash, SL_smul_slash,
      SlashAction.zero_slash] at h ⊢
    have h' (i) : L (f i) ∣[(2:ℤ)] γ = ε i _ • L (f i) := hε i γ hγ
    simpa only [h', ← mul_smul] using h
  · simp [MulChar.map_nonunit _ hd]

theorem sum_hecke_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i))
    (h : ∀ i, Hecke (ε i) (coeff (f i))) (m : ℕ) :
    ∑ i ∈ s, (b i * coeff (f i) m) • f i = 0 := by
  obtain rfl|hm := Nat.eq_zero_or_pos m
  · simp [coeff_zero]
  refine coeff_ext (fun n hn => ?_)
  change coeffLinear N n _ = coeffLinear N n 0
  simp only [map_sum, map_zero, map_smul]
  change ∑ i ∈ s, b i * coeff (f i) m * coeff (f i) n = 0
  simp only [mul_assoc, fun i => h i m n hm hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  have h' := sum_eps_eq_zero f ε s b hb hε d
  have h'' := sum_coeff_eq_zero f s _ h' (m / d * (n / d))
  rw [← mul_zero (d : ℂ), ← h'', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end Stable

namespace Newform


def atLevel (f : Newform) (e : f.level = N) : Forms N :=
  Eq.mp (congrArg Forms e) f.form

theorem coe_atLevel (f : Newform) (e : f.level = N) : ⇑(f.atLevel e) = ⇑f := by subst N; rfl

variable {ι : Type*} (f : ι → Newform) (hf : Function.Injective f)
    (e : ∀ i, (f i).level = N)

include hf

theorem linearIndependent_atLevel :
    LinearIndependent ℂ (fun i => (f i).atLevel (e i)) := by
  have aux (g : Newform) (eg : g.level = N) :
      ∃ ε : DirichletCharacter ℂ N, HasCharacter (g.atLevel eg) ε ∧ Hecke ε (coeff (g.atLevel eg)) := by
    subst N
    exact ⟨_, g.diamond, g.hecke⟩
  choose ε hε h using fun i => aux (f i) (e i)
  refine linearIndependent_of_scaling _ ?_ (fun i => coeff ((f i).atLevel (e i))) ?_
    (fun s b hb => sum_hecke_eq_zero _ ε s b hb hε h)
  · exact fun i h => (f i).ne_zero (((f i).coe_atLevel (e i)).symm.trans (congrArg DFunLike.coe h))
  · intro i j h
    refine hf (Newform.ext ((e i).trans (e j).symm) ?_)
    beta_reduce at h
    rw [coe_atLevel, coe_atLevel] at h
    exact fun n _ => congrFun h n

include e

theorem linearIndependent :
    LinearIndependent ℂ (fun i => (f i : ℍ → ℂ)) := by
  have h := (linearIndependent_atLevel f hf e).map' (coeLinear _ _)
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  change LinearIndependent ℂ (fun i => ⇑((f i).atLevel (e i))) at h
  simpa only [coe_atLevel] using h

end Newform

namespace Orbit

theorem val_injective {O : Orbit} : Function.Injective (fun f : O => f.val) :=
  fun _ _ => Member.ext

theorem linearIndependent (O : Orbit) :
    LinearIndependent ℂ (fun f : O => (f.val : ℍ → ℂ)) :=
  Newform.linearIndependent _ val_injective level_eq

theorem finite (O : Orbit) : Finite O :=
  have : FiniteDimensional ℂ (Forms O.level) := Elliptic.finiteDim_CuspForm _ _
  (Newform.linearIndependent_atLevel _ val_injective level_eq).finite

instance (O : Orbit) : Fintype O :=
  have := finite O
  Fintype.ofFinite O

end Orbit

end OAI.NumberTheory.Transcendence.MixedTate.Modular
end
end
end

