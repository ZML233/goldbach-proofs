import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat
import Conjectures.Bsd.ClosureRadcomCubeLaw.AgCore
import Conjectures.Bsd.ClosureRadcomCubeLaw.AtlasDivide

/-!
Ported and adapted from openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0 License), OAI/NumberTheory/BSD/RADCOM/EC/*, adapted to
Conjectures.Bsd.SeedEcTower and toolchain v4.36.0.
-/

noncomputable section

section

/-!
# Finite chart and its coordinate algebra
-/

namespace Conjectures.Bsd.SeedEcTower.Curve

open Polynomial (C)
open scoped Polynomial
open CategoryTheory AG AG.Space

variable (E : Curve) (A : Type) [CommRing A]

def cubicPoly : A[X] :=
  Polynomial.X ^ 3 + (E.a : A[X]) * Polynomial.X + (E.b : A[X])

abbrev Coord := Double (E.cubicPoly A)

def coordX : E.Coord A := Double.incl _ Polynomial.X
def coordY : E.Coord A := Double.gen _

theorem map_cubic {S : Type} [CommRing S] (f : A[X] →+* S) :
    f (E.cubicPoly A) = f Polynomial.X ^ 3 + E.a * f Polynomial.X + E.b := by
  simp only [cubicPoly, map_add, map_mul, map_pow, map_intCast]

theorem on_coord : E.On (E.coordX A) (E.coordY A) := by
  exact (Double.gen_sq _).trans (map_cubic ..)

namespace Coord

variable {E A}
variable {B : Type} [CommRing B]

def ringLift (f : A →+* B) (x y : B) (h : E.On x y) : E.Coord A →+* B :=
  Double.lift (m := E.cubicPoly A) (Polynomial.eval₂RingHom f x) y (by
    rw [map_cubic]
    simpa [On] using h)

@[simp] theorem ringLift_X (f : A →+* B) (x y : B) (h : E.On x y) :
    ringLift f x y h (E.coordX A) = x := by simp [ringLift, coordX]

@[simp] theorem ringLift_Y (f : A →+* B) (x y : B) (h : E.On x y) :
    ringLift f x y h (E.coordY A) = y :=
  Double.lift_gen ..

@[simp] theorem ringLift_algebraMap (f : A →+* B) (x y : B) (h : E.On x y) (a : A) :
    ringLift f x y h (algebraMap A _ a) = f a := by
  rw [← Double.incl_C]
  simp [ringLift]

theorem ringHom_ext {f g : E.Coord A →+* B}
    (hc : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hx : f (E.coordX A) = g (E.coordX A))
    (hy : f (E.coordY A) = g (E.coordY A)) :
    f = g :=
  Double.ringHom_ext_poly hc hx hy

def map (E : Curve) (f : A →+* B) : E.Coord A →+* E.Coord B :=
  ringLift ((algebraMap B _).comp f) _ _ (E.on_coord B)

@[simp] theorem map_X (f : A →+* B) : map E f (E.coordX A) = E.coordX B :=
  ringLift_X ..

@[simp] theorem map_Y (f : A →+* B) : map E f (E.coordY A) = E.coordY B :=
  ringLift_Y ..

@[simp] theorem map_algebraMap (f : A →+* B) (a : A) :
    map E f (algebraMap A _ a) = algebraMap B _ (f a) :=
  ringLift_algebraMap ..

variable [Algebra A B]

def lift (A : Type) [CommRing A] [Algebra A B] (x y : B) (h : E.On x y) :
    E.Coord A →ₐ[A] B :=
  ⟨ringLift (algebraMap A B) x y h, ringLift_algebraMap _ _ _ h⟩

@[simp] theorem lift_X (x y : B) (h : E.On x y) :
    lift A x y h (E.coordX A) = x :=
  ringLift_X _ x y h

@[simp] theorem lift_Y (x y : B) (h : E.On x y) :
    lift A x y h (E.coordY A) = y :=
  ringLift_Y _ x y h

theorem algHom_ext {f g : E.Coord A →ₐ[A] B}
    (hx : f (E.coordX A) = g (E.coordX A))
    (hy : f (E.coordY A) = g (E.coordY A)) :
    f = g :=
  Double.algHom_ext_poly hx hy

theorem on_map (f : E.Coord A →ₐ[A] B) :
    E.On (f (E.coordX A)) (f (E.coordY A)) :=
  Proj.on_map f.toRingHom _ _ (E.on_coord A)

end Coord

/-- Finite-chart map from the spectrum of the coordinate ring. -/
def chart : Spec A (E.Coord A) ⟶ E.X A where
  app f := Proj.affine _ _ (Coord.on_map f)
  natural g f := by
    symm
    refine (Proj.grid_eq' g _ ?_).1
    exact Raw.ext rfl rfl (map_one g)

def finiteSub : (E.X A).Subspace := (E.theta A).D (E.sz_mem A)

variable {E A} {R : LR A}

@[simp] theorem chart_x (f : Spec A (E.Coord A) R) :
    (E.chart A f).x = f (E.coordX A) := rfl
@[simp] theorem chart_y (f : Spec A (E.Coord A) R) :
    (E.chart A f).y = f (E.coordY A) := rfl
@[simp] theorem chart_z (f : Spec A (E.Coord A) R) :
    (E.chart A f).z = 1 := rfl

@[simp] theorem finiteSub_apply (P : E.X A R) : E.finiteSub A P ↔ IsUnit P.z := Iff.rfl

theorem chart_injective :
    Function.Injective (fun f : Spec A (E.Coord A) R => E.chart A f) :=
  fun _ _ h => Coord.algHom_ext
    (congrArg (fun P => P.x) h) (congrArg (fun P => P.y) h)

theorem chart_lift (x y : R) (h : E.On x y) :
    E.chart A (Coord.lift A x y h) = Proj.affine x y h := by
  apply Proj.ext <;> simp

theorem chart_surj (P : E.X A R) (h : IsUnit P.z) :
    ∃ f, E.chart A (R := R) f = P :=
  ⟨Coord.lift A P.x P.y (P.on h), (chart_lift ..).trans (P.affine_xy h)⟩

variable (E A)

def chartIso : Spec A (E.Coord A) ≅ (E.finiteSub A).space :=
  ((E.finiteSub A).lift (E.chart A) (fun _ => isUnit_one)).isoOfBijective (fun _ =>
    ⟨fun _ _ h => chart_injective (congrArg Subtype.val h), fun P => by
      obtain ⟨f, hf⟩ := chart_surj P.val P.property
      exact ⟨f, Subtype.ext hf⟩⟩)

theorem finiteSub_isAffine : (E.finiteSub A).space.IsAffine :=
  ⟨_, _, _, ⟨(E.chartIso A).symm⟩⟩

@[simp] theorem pull_theta_chart : (E.theta A).pull (E.chart A) = 0 :=
  theta_of_affine _ (fun _ => isUnit_one)

end Conjectures.Bsd.SeedEcTower.Curve

end


section

/-! Schematic density of the finite chart via the regular lifting property. -/

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space
open scoped nonZeroDivisors

variable {E : Curve} {A : Type} [CommRing A] {R : LR A}

/-- Regular lifting property for z with arbitrary spectator parameters. -/
theorem reg_lift (P : E.X A R) :
    ∃ (S : LR A) (i : R →ₐ[A] S) (g : S →ₐ[A] R) (Q : E.X A S),
      IsLocalHom g ∧ g.comp i = .id A R ∧ (E.X A).mapOne g Q = P ∧ Q.z ∈ S⁰ := by
  obtain ⟨B,_,_,i,g,Q,hg,he,hq,hz⟩ := Proj.regular_lift P
  letI := (i.comp (algebraMap A R)).toAlgebra
  have hei := DFunLike.congr_fun he
  refine ⟨LR.of A B, ⟨i, fun _ => rfl⟩,
    ⟨g, fun a => DFunLike.congr_fun he (algebraMap A R a)⟩, Q,
    ⟨fun b => hg.map_nonunit b⟩, AlgHom.ext hei, hq,hz⟩

private theorem test_regular {z : R} (hz : z ∈ R⁰) (r : R)
    (h : ∀ (S : LR A) (f : R →ₐ[A] S), IsUnit (f z) → f r = 0) : r = 0 := by
  let B := Localization.Away z
  apply IsLocalization.injective B (Submonoid.powers_le.mpr hz)
  apply Spec.coord_injective R B
  refine Fn.ext _ _ fun {T} f => ?_
  rw [Spec.coord_apply, Spec.coord_apply, map_zero, map_zero]
  let S := T.restrict (algebraMap A R)
  have he := f.commutes
  rw [he]
  apply h S (R.up T)
  exact (he z) ▸ (IsLocalization.Away.algebraMap_isUnit z).map f

variable {Z : (E.X A).Subspace}

/-- Finite chart detects containment in any pointwise closed subfunctor. -/
theorem of_finiteSub (hc : Z.PointClosed) (h : E.finiteSub A ≤ Z)
    (P : E.X A R) : Z P := by
  obtain ⟨S,_,g,Q,_,_,rfl,hz⟩ := reg_lift P
  suffices hq : Z Q from Z.map_mem (.one g) (fun _ => hq)
  apply hc.detect
  intro r hr
  apply test_regular hz
  intro T f hf
  apply hr T f
  apply h
  rw [finiteSub_apply, mapOne_X]
  change IsUnit (f.toRingHom Q.z) at hf
  rw [Q.map_z] at hf
  exact isUnit_of_mul_isUnit_left hf

theorem of_chart (hc : Z.PointClosed)
    (h : ∀ {S} (f : Spec A (E.Coord A) S), Z (E.chart A f)) (P : E.X A R) : Z P := by
  refine of_finiteSub hc ?_ P
  intro S Q hq
  obtain ⟨f,rfl⟩ := chart_surj Q hq
  apply h

theorem eq_of_chart {L : Line (E.X A)} {s t : (E.X A).Fn}
    (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (h : (E.chart A).comap s = (E.chart A).comap t) :
    s = t := by
  apply sub_eq_zero.mp
  apply Fn.ext
  intro R P
  apply of_chart (Line.pointClosed_V (L.sects.sub_mem hs ht))
  intro S f
  change ((E.chart A).comap (s-t)) f = 0
  rw [map_sub,h,sub_self]
  rfl

end Conjectures.Bsd.SeedEcTower.Curve

end


section

/-!
# Monomials indexed by pole orders
-/

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

/-- Pole orders possible up to n. -/
def Pole (n : ℕ) := {p : ℕ // p ≠ 1 ∧ p ≤ n}

namespace Pole

variable {n m : ℕ}

def val (p : Pole n) : ℕ := Subtype.val p

instance : CoeOut (Pole n) ℕ := ⟨val⟩

@[simp] theorem val_mk (p : ℕ) (h : p ≠ 1 ∧ p ≤ n) : val (n := n) ⟨p,h⟩ = p := rfl

theorem ext {p q : Pole n} (h : p.val = q.val) : p = q := Subtype.ext h

theorem ext_iff {p q : Pole n} : p = q ↔ p.val = q.val := Subtype.ext_iff

theorem ne_one (p : Pole n) : p.val ≠ 1 := p.2.1
theorem le (p : Pole n) : p.val ≤ n := p.2.2

instance : LinearOrder (Pole n) := LinearOrder.lift' val fun _ _ => ext

instance : Zero (Pole n) := ⟨⟨0,by omega⟩⟩

@[simp] theorem val_zero : (0 : Pole n).val = 0 := rfl

def top (h : n ≠ 1) : Pole n := ⟨n,h,le_rfl⟩

@[simp] theorem val_top (h : n ≠ 1) : (top h).val = n := rfl

def lift (p : Pole n) (h : n ≤ m) : Pole m := ⟨p,p.ne_one,p.le.trans h⟩

@[simp] theorem val_lift (p : Pole n) (h : n ≤ m) : (p.lift h).val = p := rfl

def equivFin (n : ℕ) : Pole n ≃ Fin (max n 1) where
  toFun p := ⟨p.val - 1, by have := p.le; omega⟩
  invFun i := ⟨if i.val = 0 then 0 else i.val + 1, by split <;> omega⟩
  left_inv p := by
    apply ext
    simp only [val_mk]
    have := p.ne_one
    split <;> omega
  right_inv i := by
    apply Fin.ext
    simp only [val_mk]
    split <;> omega

instance : Fintype (Pole n) := Fintype.ofEquiv _ (equivFin n).symm

@[simp] theorem card (n : ℕ) : Fintype.card (Pole n) = max n 1 :=
  (Fintype.card_congr (equivFin n)).trans (Fintype.card_fin _)

theorem card_of_pos (hn : 0 < n) : Fintype.card (Pole n) = n := by rw [card, max_eq_left hn]

end Pole

/-- Exponents of y and x at a possible pole order p. -/
def yp (p : ℕ) : ℕ := p % 2
def xp (p : ℕ) : ℕ := p / 2 - p % 2

theorem xp_yp {p : ℕ} (hp : p ≠ 1) : 2 * xp p + 3 * yp p = p := by unfold xp yp; omega

theorem yp_le (p : ℕ) : yp p ≤ 1 := by unfold yp; omega

@[simp] theorem xp_zero : xp 0 = 0 := rfl
@[simp] theorem yp_zero : yp 0 = 0 := rfl

theorem xp_even (i : ℕ) : xp (2*i) = i := by unfold xp; omega
theorem yp_even (i : ℕ) : yp (2*i) = 0 := by unfold yp; omega
theorem xp_odd (i : ℕ) : xp (2*i+3) = i := by unfold xp; omega
theorem yp_odd (i : ℕ) : yp (2*i+3) = 1 := by unfold yp; omega


theorem pole_induction {motive : ℕ → Prop}
    (even : ∀ i, motive (2*i)) (odd : ∀ i, motive (2*i+3))
    (p : ℕ) (hp : p ≠ 1) : motive p := by
  have h := xp_yp hp
  have := yp_le p
  rcases (show yp p = 0 ∨ yp p = 1 by omega) with h0 | h1
  · rw [← h, h0, mul_zero, add_zero]; apply even
  · rw [← h, h1, mul_one]; apply odd

variable (E : Curve) (A : Type) [CommRing A] {n m : ℕ}

/-- Monomial section. -/
def mono (p : Pole n) : (E.X A).Fn :=
  E.sx A ^ xp p * E.sy A ^ yp p * E.sz A ^ (n-p.val)

theorem mono_mem (p : Pole n) :
    E.mono A p ∈ (n • E.theta A).sects := by
  have h := Line.mul_mem
    (Line.mul_mem (Line.pow_mem (E.sx_mem A) (xp p))
      (Line.pow_mem (E.sy_mem A) (yp p)))
    (Line.pow_mem (E.sz_mem A) (n-p.val))
  rw [← mul_nsmul, ← mul_nsmul, ← add_nsmul, ← add_nsmul,
    xp_yp p.ne_one,
    Nat.add_sub_of_le p.le] at h
  exact h

theorem mono_zero : E.mono A (0 : Pole n) = E.sz A ^ n := by
  simp [mono]

theorem mono_lift (p : Pole n) (h : n ≤ m) :
    E.mono A (p.lift h) = E.mono A p * E.sz A ^ (m-n) := by
  have he : m-p.val = (n-p.val)+(m-n) := by have := p.le; omega
  rw [mono, mono, Pole.val_lift, he, pow_add, ← mul_assoc]

variable {A}

theorem mono_apply (p : Pole n) {R : LR A} (P : E.X A R) :
    E.mono A p P = P.x ^ xp p * P.y ^ yp p * P.z ^ (n-p.val) := by
  simp [mono]

theorem mono_origin (p : Pole n) (R : LR A) :
    E.mono A p (R := R) 0 = if p.val = n then 1 else 0 := by
  rw [mono_apply]
  by_cases h : p.val = n
  · simp [h]
  · have he : n-p.val ≠ 0 := by have := p.le; omega
    simp [h, he]

theorem extend_mono {B : Type} [CommRing B] (φ : A →+* B) (p : Pole n) :
    (E.X A).extend φ (E.mono A p) = E.mono B p := by
  rfl

end Conjectures.Bsd.SeedEcTower.Curve

end


section

/-!
# Monomial basis of sections of n θ

Restrict a section to the finite chart and write as a polynomial. Clearing to
a sufficiently high twist gives a global identity by schematic density.
Evaluation at the origin then shows that no pole above n can occur.
-/

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A : Type} [CommRing A] {n : ℕ}

namespace Coord

open scoped Polynomial

/-- Coefficient at pole index p ≠ 1. -/
def coeff (p : ℕ) : E.Coord A →ₗ[A] A :=
  (Polynomial.lcoeff A (xp p)).comp
    ((if yp p = 0 then QuadraticAlgebra.reₗ _ _ else QuadraticAlgebra.imₗ _ _).restrictScalars A)

theorem coeff_even (i : ℕ) (a : E.Coord A) : coeff (2*i) a = a.re.coeff i := by
  simp only [coeff, xp_even, yp_even, ite_true]
  rfl

theorem coeff_odd (i : ℕ) (a : E.Coord A) : coeff (2*i+3) a = a.im.coeff i := by
  simp only [coeff, xp_odd, yp_odd, one_ne_zero, ite_false]
  rfl

theorem coeff_ext {a b : E.Coord A} (h : ∀ p, p ≠ 1 → coeff p a = coeff p b) :
    a = b := by
  apply QuadraticAlgebra.ext <;> apply Polynomial.ext <;> intro i
  · rw [← coeff_even, ← coeff_even, h _ (by omega)]
  · rw [← coeff_odd, ← coeff_odd, h _ (by omega)]

def Bounded (a : E.Coord A) (n : ℕ) : Prop :=
  ∀ p, p ≠ 1 → n < p → coeff p a = 0

theorem exists_bound (a : E.Coord A) (k : ℕ) : ∃ n ≥ k, a.Bounded n := by
  refine ⟨k + 2*a.re.natDegree + 2*a.im.natDegree + 3, by omega, fun p hp => ?_⟩
  refine pole_induction (motive := fun p => _ < p → coeff p a = 0) ?_ ?_ p hp
  · intro i hi
    rw [coeff_even]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro i hi
    rw [coeff_odd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

def monomial (E : Curve) (A : Type) [CommRing A] (p : ℕ) : E.Coord A :=
  E.coordX A ^ xp p * E.coordY A ^ yp p

theorem coeff_monomial {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1) :
    coeff p (monomial E A q) = if p = q then 1 else 0 := by
  have me (i) : monomial E A (2*i) =
      Double.incl _ (Polynomial.X ^ i) := by
    rw [monomial, xp_even, yp_even, pow_zero, mul_one, map_pow]
    rfl
  have mo (i) : monomial E A (2*i+3) =
      Double.incl _ (Polynomial.X ^ i) * Double.gen _ := by
    rw [monomial, xp_odd, yp_odd, pow_one, map_pow]
    rfl
  refine pole_induction (motive := fun p => coeff p (monomial E A q) = if p = q then 1 else 0)
    ?_ ?_ p hp <;> intro i <;>
    refine pole_induction (motive := fun q => coeff _ (monomial E A q) = if _ = q then 1 else 0)
    ?_ ?_ q hq <;> intro j
  · rw [coeff_even, me, Double.re_incl, Polynomial.coeff_X_pow]
    simp
  · rw [coeff_even, mo, ite_eq_right (by omega)]; simp [-map_pow]
  · rw [coeff_odd, me, ite_eq_right (by omega)]; simp [-map_pow]
  · rw [coeff_odd, mo]
    simp [-map_pow, Polynomial.coeff_X_pow]

theorem expansion {a : E.Coord A} (h : a.Bounded n) :
    a = ∑ p : Pole n, coeff p a • monomial E A p := by
  apply coeff_ext
  intro k hk
  rw [map_sum]
  have hm (p : Pole n) : coeff k (monomial E A p) =
      if k = p.val then 1 else 0 := coeff_monomial hk p.ne_one
  simp_rw [map_smul, hm]
  by_cases he : k ≤ n
  · let i : Pole n := ⟨k,hk,he⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro p _ hn
      rw [ite_eq_right (fun e : k = p.val => hn (Pole.ext e.symm)), smul_zero]
    · simp
  · rw [Finset.sum_eq_zero, h k hk (lt_of_not_ge he)]
    intro p _
    rw [ite_eq_right (fun e : k = p.val => he (e ▸ p.le)), smul_zero]

theorem monomial_eq (E : Curve) (A : Type) [CommRing A] (p : ℕ) :
    monomial E A p = E.coordX A ^ xp p * E.coordY A ^ yp p := by unfold monomial; exact Eq.refl _

end Coord

variable (E A)

def monoSect (p : Pole n) : (n • E.theta A).sects :=
  ⟨E.mono A p, E.mono_mem A p⟩

private def chartRes (n : ℕ) :
    (n • E.theta A).sects →ₗ[A] (Spec A (E.Coord A)).Reg where
  toFun s := ⟨(E.chart A).comap s.val, by
    simpa using (n • E.theta A).comap_mem (E.chart A) s.property⟩
  map_add' s t := Subtype.ext (map_add (E.chart A).comap s.val t.val)
  map_smul' r s := Subtype.ext (map_smul (E.chart A).comap r s.val)

/-- Restriction to the finite chart. -/
def asPoly (n : ℕ) : (n • E.theta A).sects →ₗ[A] E.Coord A :=
  (Spec.regEquiv A _).symm.toLinearMap.comp (E.chartRes A n)

theorem coord_asPoly (s : (n • E.theta A).sects) :
    Spec.coord A _ (E.asPoly A n s) = (E.chart A).comap s.val :=
  congrArg Subtype.val ((Spec.regEquiv A _).apply_symm_apply (E.chartRes A n s))

theorem asPoly_injective (n : ℕ) : Function.Injective (E.asPoly A n) := by
  intro s t h
  apply Subtype.ext
  apply eq_of_chart s.property t.property
  rw [← coord_asPoly, ← coord_asPoly, h]

theorem asPoly_mono (p : Pole n) :
    E.asPoly A n (E.monoSect A p) = Coord.monomial E A p := by
  apply Spec.coord_injective A
  rw [coord_asPoly]
  apply Fn.ext
  intro R f
  simp [monoSect, mono_apply, Coord.monomial]

theorem expansion_of_bounded (s : (n • E.theta A).sects)
    (hs : (E.asPoly A n s).Bounded n) :
    s = ∑ p : Pole n, Coord.coeff p (E.asPoly A n s) • E.monoSect A p := by
  apply E.asPoly_injective
  simpa only [map_sum, map_smul, asPoly_mono] using Coord.expansion hs

private theorem top_coeff_zero (hn : n ≠ 1) (s : (n • E.theta A).sects)
    (hs : (E.asPoly A n s).Bounded n)
    (hz : ∀ R : LR A, s.val (R := R) 0 = 0) :
    Coord.coeff n (E.asPoly A n s) = 0 := by
  let a : Pole n → A := fun p => Coord.coeff p (E.asPoly A n s)
  change a (Pole.top hn) = 0
  apply Spec.coord_injective A
  apply Fn.ext
  intro R f
  rw [Spec.coord_apply, Spec.coord_apply, map_zero]
  have e : ∀ r, f r = algebraMap A R r := fun r => f.commutes r
  rw [e]
  have he : s.val = ∑ p : Pole n, a p • E.mono A p := by
    calc
      _ = (∑ p : Pole n, a p • E.monoSect A p).val :=
        congrArg Subtype.val (E.expansion_of_bounded A s hs)
      _ = _ := by rw [Submodule.coe_sum]; rfl
  specialize hz R
  rw [he] at hz
  simp only [Fn.sum_apply, Fn.smul_apply, mono_origin] at hz
  rw [Finset.sum_eq_single (Pole.top hn)] at hz
  · simpa [Algebra.smul_def] using hz
  · intro p _ hp
    rw [ite_eq_right (fun e : p.val = n => hp (Pole.ext e)), smul_zero]
  · simp

theorem asPoly_bounded (s : (n • E.theta A).sects) : (E.asPoly A n s).Bounded n := by
  classical
  let a := E.asPoly A n s
  let m := Nat.find (a.exists_bound n)
  obtain ⟨hle,hb⟩ : n ≤ m ∧ a.Bounded m := Nat.find_spec (a.exists_bound n)
  rcases hle.eq_or_lt with e|hlt
  · exact (congrArg a.Bounded e).mpr hb
  let t : (m • E.theta A).sects := ⟨s.val * E.sz A ^ (m-n), by
    have h := Line.mul_mem s.property (Line.pow_mem (E.sz_mem A) (m-n))
    rw [← add_nsmul, Nat.add_sub_of_le hle] at h
    exact h⟩
  have ht : E.asPoly A m t = a := by
    apply Spec.coord_injective A
    rw [coord_asPoly, show Spec.coord A _ a = _ from E.coord_asPoly A s]
    apply Fn.ext
    intro _ _
    simp [t]
  have hz (R : LR A) : t.val (R := R) 0 = 0 := by
    simp [t, show m-n ≠ 0 by omega]
  have hm (hne : m ≠ 1) : Coord.coeff m a = 0 := by
    rw [← ht]
    exact E.top_coeff_zero A hne t (ht.symm ▸ hb) hz
  exfalso
  apply Nat.find_min (a.exists_bound n) (show m-1 < m by omega)
  refine ⟨by omega, fun p hp h => ?_⟩
  by_cases e : p = m
  · subst p; exact hm hp
  · exact hb p hp (by omega)

private theorem coeff_delta (p q : Pole n) :
    Coord.coeff p (E.asPoly A n (E.monoSect A q)) = if p = q then 1 else 0 := by
  rw [asPoly_mono, Coord.coeff_monomial p.ne_one q.ne_one]
  simp only [Pole.ext_iff]

theorem monoSect_linearIndependent (n : ℕ) :
    LinearIndependent A (E.monoSect A (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h p
  have e := congrArg (Coord.coeff p) (congrArg (E.asPoly A n) h)
  simpa [coeff_delta] using e

theorem monoSect_span (n : ℕ) :
    ⊤ ≤ Submodule.span A (Set.range (E.monoSect A (n := n))) := by
  intro s _
  rw [E.expansion_of_bounded A s (E.asPoly_bounded A s)]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

/-- Basis indexed by possible pole orders. -/
def monoBasis (n : ℕ) : Module.Basis (Pole n) A (n • E.theta A).sects :=
  Module.Basis.mk (E.monoSect_linearIndependent A n) (E.monoSect_span A n)

theorem monoBasis_apply (p : Pole n) :
    E.monoBasis A n p = E.monoSect A p :=
  Module.Basis.mk_apply ..

@[simp] theorem monoBasis_val (p : Pole n) :
    (E.monoBasis A n p).val = E.mono A p := by
  rw [monoBasis_apply]; rfl

theorem mono_expansion {s : (E.X A).Fn} (h : s ∈ (n • E.theta A).sects) :
    ∃ c : Pole n → A, s = ∑ p, c p • E.mono A p := by
  let t : (n • E.theta A).sects := ⟨s,h⟩
  refine ⟨fun p => Coord.coeff p (E.asPoly A n t),
    (congrArg Subtype.val (E.expansion_of_bounded A t (E.asPoly_bounded A t))).trans ?_⟩
  rw [Submodule.coe_sum]
  rfl

theorem mono_linearIndependent (n : ℕ) :
    LinearIndependent A (E.mono A (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  apply Fintype.linearIndependent_iff.mp (E.monoSect_linearIndependent A n)
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact h

theorem reg_scalar {s : (E.X A).Fn} (h : s ∈ (E.X A).Reg) :
    ∃ a : A, s = algebraMap A _ a := by
  have h0 : s ∈ (0 • E.theta A).sects := by simpa using h
  obtain ⟨c,rfl⟩ := E.mono_expansion A h0
  refine ⟨c 0, ?_⟩
  rw [Finset.sum_eq_single 0]
  · rw [mono_zero, pow_zero, Algebra.smul_def, mul_one]
  · intro p _ hp
    exact (hp (Pole.ext (Nat.eq_zero_of_le_zero p.le))).elim
  · simp

end Conjectures.Bsd.SeedEcTower.Curve

end


section

/-! All regular functions are constant on the curve. -/

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG.Space

instance (E : Curve) (A : Type) [CommRing A] : (E.X A).ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    obtain ⟨a,h⟩ := E.reg_scalar B hs
    change s = _ at h
    subst s
    rfl

end Conjectures.Bsd.SeedEcTower.Curve

end


section

/-! The chart x invertible is affine via even-weight coordinate presentation. -/

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory
open scoped Polynomial

variable (E : Curve) (A : Type) [CommRing A]

def secondSub : (E.X A).Subspace := Line.D _ (E.sx_mem A)

namespace Second

def poly : A[X] := Polynomial.X *
  (1 + (E.a : A[X]) * Polynomial.X^2 + (E.b : A[X]) * Polynomial.X^3)

abbrev Ring := Double (poly E A)
abbrev Sp := Spec A (Ring E A)

variable {E A} {R : LR A}

def triple (f : Sp E A R) : Kum R :=
  ⟨1, f (Double.incl _ Polynomial.X), f (Double.gen _)⟩

theorem prim (f : Sp E A R) : (triple f).Prim :=
  (Kum.prim_iff _).mpr (.inl isUnit_one)

theorem exists_rep (f : Sp E A R) :
    ∃ P : E.Proj R, (triple f).Rep P.kum := by
  apply Kum.exists_rep (prim f)
  simp only [Kum.Eqn, Kum.cubic, triple, ← map_pow, Double.gen_sq]
  unfold Sp Ring poly at *; simp

def point (f : Sp E A R) := (exists_rep f).choose

theorem rep (f : Sp E A R) : (triple f).Rep (point f).kum :=
  (exists_rep f).choose_spec

theorem mem (f : Sp E A R) : IsUnit (point f).x := by
  obtain ⟨a,h⟩ := rep f
  exact IsUnit.of_mul_eq_one a (congrArg Kum.x h.symm)

def hom : Sp E A ⟶ (E.secondSub A).space where
  app f := ⟨point f, mem f⟩
  natural g f := by
    apply Subtype.ext
    refine Proj.unique_of_rep (prim _) (rep _) ?_
    have e : (triple ((Sp E A).map g f)) = (Kum.pi fun i => triple (f i)).map g :=
      Kum.ext (map_one g).symm rfl rfl
    rw [e]
    exact ((Kum.pi_rep fun i => rep (f i)).map g.toRingHom).trans
      ⟨_,Proj.grid_kum g _⟩

theorem inj {f g : Sp E A R} (h : point f = point g) : f = g := by
  obtain ⟨a,ha⟩ := rep f
  rw [h] at ha
  obtain ⟨b,hb⟩ := rep g
  have xa : (point g).x * a = 1 := congrArg Kum.x ha.symm
  have xb : (point g).x * b = 1 := congrArg Kum.x hb.symm
  obtain rfl := (mem g).mul_left_cancel (xa.trans xb.symm)
  exact Double.algHom_ext_poly (congrArg Kum.u (ha.trans hb.symm))
    (congrArg Kum.v (ha.trans hb.symm))

theorem surj (P : E.Proj R) (h : IsUnit P.x) : ∃ f : Sp E A R, point f = P := by
  let K := P.kum.scale (h.unit⁻¹ : Rˣ)
  have hx : K.x = 1 := h.mul_val_inv
  let e : A[X] →ₐ[A] R := Polynomial.aeval K.u
  have hv : K.v ^ 2 = e (poly E A) := by
    rw [show K.v ^ 2 = K.u * K.cubic E from P.kum_eqn.scale _]
    simp [Kum.cubic, hx, e, poly]
  refine ⟨Double.liftAlg e _ hv, Proj.unique_of_rep (prim _) (rep _) ⟨(h.unit⁻¹ : Rˣ),?_⟩⟩
  change _ = K
  apply Kum.ext hx.symm
  · exact (Double.liftAlg_incl ..).trans (Polynomial.aeval_X _)
  · exact Double.liftAlg_gen ..

def iso : Sp E A ≅ (E.secondSub A).space :=
  hom.isoOfBijective (fun _ =>
    ⟨fun _ _ e => inj (congrArg Subtype.val e), fun P => by
      obtain ⟨f,h⟩ := surj P.val P.property
      exact ⟨f,Subtype.ext h⟩⟩)

end Second

theorem secondSub_isAffine : (E.secondSub A).space.IsAffine :=
  ⟨_,_,_,⟨Second.iso.symm⟩⟩

end Conjectures.Bsd.SeedEcTower.Curve

end


section

/-! Ample atlas of the curve. -/

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space

variable (E : Curve) (A : Type) [CommRing A]

theorem ampleCover : (E.theta A).AmpleCover := by
  refine .mk (fun b : Bool => if b then E.finiteSub A else E.secondSub A) ?_ ?_ ?_
  · intro R P
    rcases P.x_or_z with h|h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro (_|_)
    · exact E.secondSub_isAffine A
    · exact E.finiteSub_isAffine A
  · rintro (_|_)
    · exact ⟨2, by decide, _, E.sx_mem A, rfl⟩
    · exact Line.opens_D _ (E.sz_mem A)

instance : (E.X A).Admissible := (E.ampleCover A).admissible

end Conjectures.Bsd.SeedEcTower.Curve

end
