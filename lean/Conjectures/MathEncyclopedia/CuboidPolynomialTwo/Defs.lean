import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Sharipov's Second Cuboid Polynomial

This module defines the shared polynomials, hyperelliptic curve models, affine coordinate rings,
Mumford divisor pairs, and ideal-equivalence contract for proving
`Conjectures.MathEncyclopedia.CuboidPolynomialTwo`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial

/-- Sharipov's second cuboid polynomial `Q_{a,b}(t) ∈ ℤ[t]`. -/
noncomputable def QPoly (a b : ℤ) : Polynomial ℤ :=
  Polynomial.X ^ 10
    + Polynomial.C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * Polynomial.X ^ 8
    + Polynomial.C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * Polynomial.X ^ 6
    - Polynomial.C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * Polynomial.X ^ 4
    - Polynomial.C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * Polynomial.X ^ 2
    - Polynomial.C (b ^ 10 * a ^ 10)

/-- Normalized second cuboid quintic `P_s(x) ∈ ℚ[x]`. -/
noncomputable def PQuintic (s : ℚ) : Polynomial ℚ :=
  Polynomial.X ^ 5
    + Polynomial.C ((2 + s) * (3 - 2 * s)) * Polynomial.X ^ 4
    + Polynomial.C (1 + 10 * s + 4 * s ^ 2 - 14 * s ^ 3 + s ^ 4) * Polynomial.X ^ 3
    - Polynomial.C (s * (1 - 14 * s + 4 * s ^ 2 + 10 * s ^ 3 + s ^ 4)) * Polynomial.X ^ 2
    - Polynomial.C (s ^ 3 * (1 + 2 * s) * (-2 + 3 * s)) * Polynomial.X
    - Polynomial.C (s ^ 5)

/-- Reciprocal quintic `R_s(x) = -(x^5 / s^5) P_s(s^2 / x) ∈ ℚ[x]`. -/
noncomputable def RRecip (s : ℚ) : Polynomial ℚ :=
  Polynomial.X ^ 5
    + Polynomial.C ((1 + 2 * s) * (-2 + 3 * s)) * Polynomial.X ^ 4
    + Polynomial.C (1 - 14 * s + 4 * s ^ 2 + 10 * s ^ 3 + s ^ 4) * Polynomial.X ^ 3
    - Polynomial.C (s * (1 + 10 * s + 4 * s ^ 2 - 14 * s ^ 3 + s ^ 4)) * Polynomial.X ^ 2
    - Polynomial.C (s ^ 3 * (2 + s) * (3 - 2 * s)) * Polynomial.X
    - Polynomial.C (s ^ 5)

/-- Genus-2 curve polynomial on the `z`-model: `y^2 = fCurve(z)`. -/
noncomputable def fCurve : Polynomial ℚ :=
  Polynomial.C (-16 : ℚ) * Polynomial.X ^ 5
    + Polynomial.C (48 : ℚ) * Polynomial.X ^ 4
    + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3
    + Polynomial.C (16 : ℚ) * Polynomial.X ^ 2
    + Polynomial.X

/-- Direct rational evaluation of `fCurve`. -/
def fEval (z : ℚ) : ℚ :=
  -16 * z ^ 5 + 48 * z ^ 4 - 48 * z ^ 3 + 16 * z ^ 2 + z

lemma eval_fCurve (z : ℚ) : fCurve.eval z = fEval z := by
  simp [fCurve, fEval]
  ring

/-- Quartic factor `q_u(u) = u^4 + 16 u^3 - 48 u^2 + 48 u - 16` of the monic `u`-model. -/
noncomputable def qU : Polynomial ℚ :=
  Polynomial.X ^ 4
    + Polynomial.C (16 : ℚ) * Polynomial.X ^ 3
    + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 2
    + Polynomial.C (48 : ℚ) * Polynomial.X
    + Polynomial.C (-16 : ℚ)

/-- Monic odd degree-5 curve polynomial on the `u`-model: `w^2 = FCurve(u) = u * qU(u)`. -/
noncomputable def FCurve : Polynomial ℚ :=
  Polynomial.X * qU

/-- Direct rational evaluation of `FCurve`. -/
def FEval (u : ℚ) : ℚ :=
  u * (u ^ 4 + 16 * u ^ 3 - 48 * u ^ 2 + 48 * u - 16)

lemma eval_FCurve (u : ℚ) : FCurve.eval u = FEval u := by
  simp only [FCurve, qU, FEval, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  ring

/-- Minimal polynomial `h(x) = x^4 + 2 x^3 - 1` of the quartic field `K` (`disc = -688`). -/
noncomputable def hQuarticInt : Polynomial ℤ :=
  Polynomial.X ^ 4 + Polynomial.C (2 : ℤ) * Polynomial.X ^ 3 - 1

/-- Rational version `h(x) = x^4 + 2 x^3 - 1 ∈ ℚ[x]`. -/
noncomputable def hQuartic : Polynomial ℚ :=
  Polynomial.X ^ 4 + Polynomial.C (2 : ℚ) * Polynomial.X ^ 3 - 1

/-- Double-cover polynomial `W(u, Y)` on the horizontal-pair curve `X`. -/
def WPoly (u Y : ℚ) : ℚ :=
  2 * u * (10 * Y * u ^ 2 - 6 * Y * u + 44 * u ^ 4 - 44 * u ^ 3 + 8 * u ^ 2 + 1)

/-- Affine rational-point predicate for `C : y^2 = fCurve(z)`. -/
def OnCurveC (z y : ℚ) : Prop :=
  y ^ 2 = fEval z

/-- Affine rational-point predicate for the horizontal-pair curve `X`. -/
def OnCurveX (u Y v : ℚ) : Prop :=
  Y ^ 2 = 20 * u ^ 4 - 16 * u ^ 3 + 1 ∧ v ^ 2 = 1 - WPoly u Y

/-- Concrete quadratic coordinate ring `ℚ[X, Y] / (Y^2 - F(X))` represented as pairs `(a, b)`
    standing for `a + b * w` with `w^2 = F`. -/
structure CoordRing (F : Polynomial ℚ) where
  re : Polynomial ℚ
  im : Polynomial ℚ

namespace CoordRing

variable {F : Polynomial ℚ}

lemma ext {x y : CoordRing F} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

noncomputable instance : Zero (CoordRing F) := ⟨⟨0, 0⟩⟩
noncomputable instance : One (CoordRing F) := ⟨⟨1, 0⟩⟩
noncomputable instance : Add (CoordRing F) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
noncomputable instance : Neg (CoordRing F) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
noncomputable instance : Sub (CoordRing F) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
noncomputable instance : Mul (CoordRing F) :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im * F, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : CoordRing F).re = 0 := rfl
@[simp] lemma zero_im : (0 : CoordRing F).im = 0 := rfl
@[simp] lemma one_re : (1 : CoordRing F).re = 1 := rfl
@[simp] lemma one_im : (1 : CoordRing F).im = 0 := rfl
@[simp] lemma add_re (x y : CoordRing F) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : CoordRing F) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : CoordRing F) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : CoordRing F) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : CoordRing F) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : CoordRing F) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : CoordRing F) : (x * y).re = x.re * y.re + x.im * y.im * F := rfl
@[simp] lemma mul_im (x y : CoordRing F) : (x * y).im = x.re * y.im + x.im * y.re := rfl

noncomputable instance : CommRing (CoordRing F) :=
  { zero_add := fun a => by apply ext <;> simp
    , add_assoc := fun a b c => by apply ext <;> simp <;> ring
    , add_zero := fun a => by apply ext <;> simp
    , nsmul := nsmulRec
    , zsmul := zsmulRec
    , neg_add_cancel := fun a => by apply ext <;> simp
    , add_comm := fun a b => by apply ext <;> simp <;> ring
    , mul_assoc := fun a b c => by apply ext <;> simp <;> ring
    , one_mul := fun a => by apply ext <;> simp
    , mul_one := fun a => by apply ext <;> simp
    , left_distrib := fun a b c => by apply ext <;> simp <;> ring
    , right_distrib := fun a b c => by apply ext <;> simp <;> ring
    , zero_mul := fun a => by apply ext <;> simp
    , mul_zero := fun a => by apply ext <;> simp
    , mul_comm := fun a b => by apply ext <;> simp <;> ring
    , sub_eq_add_neg := fun a b => by apply ext <;> simp [sub_eq_add_neg] }

instance : Nontrivial (CoordRing F) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg CoordRing.re h)⟩⟩

/-- Embed `Polynomial ℚ` into `CoordRing F`. -/
noncomputable def ofPoly : Polynomial ℚ →+* CoordRing F where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := by apply ext <;> simp
  map_zero' := rfl
  map_add' p q := by apply ext <;> simp

noncomputable instance : Algebra (Polynomial ℚ) (CoordRing F) :=
  ofPoly.toAlgebra

/-- The generator `w = (0, 1)` with `w^2 = ofPoly F`. -/
noncomputable def genW : CoordRing F := ⟨0, 1⟩

@[simp] lemma genW_sq : (genW : CoordRing F) ^ 2 = ofPoly F := by
  rw [sq]
  apply ext <;> simp [genW, ofPoly]

/-- Hyperelliptic involution `conj (a + b w) = a - b w`. -/
noncomputable def conj : CoordRing F →+* CoordRing F where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by apply ext <;> simp
  map_mul' x y := by apply ext; simp; simp; ring
  map_zero' := by apply ext <;> simp
  map_add' x y := by apply ext; simp; simp; ring

/-- Algebraic norm `N(a + b w) = a^2 - b^2 * F ∈ ℚ[X]`. -/
noncomputable def normPoly (x : CoordRing F) : Polynomial ℚ :=
  x.re ^ 2 - x.im ^ 2 * F

lemma mul_conj (x : CoordRing F) : x * conj x = ofPoly (normPoly x) := by
  apply ext <;> simp [conj, normPoly, ofPoly] <;> ring

lemma normPoly_mul (x y : CoordRing F) : normPoly (x * y) = normPoly x * normPoly y := by
  simp only [normPoly, mul_re, mul_im]
  ring

end CoordRing

/-- Reduced Mumford representation `(U, V)` of a divisor on `y^2 = F(x)` with `deg U ≤ 2`. -/
structure Mumford (F : Polynomial ℚ) where
  U : Polynomial ℚ
  V : Polynomial ℚ
  monic : U.Monic
  degU : U.natDegree ≤ 2
  degV : V = 0 ∨ V.natDegree < U.natDegree
  dvd : U ∣ F - V ^ 2

/-- Ideal `⟨U, w - V⟩` in `CoordRing F` associated with a Mumford pair `(U, V)`. -/
noncomputable def Mumford.toIdeal {F : Polynomial ℚ} (m : Mumford F) : Ideal (CoordRing F) :=
  Ideal.span {CoordRing.ofPoly m.U, CoordRing.genW - CoordRing.ofPoly m.V}

/-- Concrete ideal-class equivalence `⟨a⟩ * I = ⟨b⟩ * J` with nonzero `a, b`. -/
def IdealEquiv {F : Polynomial ℚ} (I J : Ideal (CoordRing F)) : Prop :=
  ∃ a b : CoordRing F, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J

/-- Single finite point `(x₀, y₀)` on `y^2 = F(x)` as a degree-1 Mumford ideal `⟨X - x₀, w - y₀⟩`. -/
noncomputable def pointIdeal {F : Polynomial ℚ} (x₀ y₀ : ℚ) : Ideal (CoordRing F) :=
  Ideal.span {CoordRing.ofPoly (Polynomial.X - Polynomial.C x₀),
              CoordRing.genW - CoordRing.ofPoly (Polynomial.C y₀)}

/-- Base infinite-order divisor `A = [(1/2, 1) - ∞]` on the `z`-model `fCurve`. -/
noncomputable def A_z_ideal : Ideal (CoordRing fCurve) :=
  pointIdeal (1 / 2 : ℚ) (1 : ℚ)

/-- Singularity-free base divisor `E₀ = [(1, 1) + (1/2, 1) - 2∞]` on the `z`-model `fCurve`. -/
noncomputable def E0_z_ideal : Ideal (CoordRing fCurve) :=
  pointIdeal (1 : ℚ) (1 : ℚ) * pointIdeal (1 / 2 : ℚ) (1 : ℚ)

/-- Rank `≤ 1` contract passed from `TwoDescent` to `ThreeAdicLog`: every nonzero ideal in
    `CoordRing fCurve` is `ℤ`-dependent with `A_z_ideal` up to principal ideals. -/
def RankLeOneOnFZ : Prop :=
  ∀ I : Ideal (CoordRing fCurve), I ≠ ⊥ →
    ∃ m k : ℕ, 0 < m ∧
      (IdealEquiv (I ^ m) (A_z_ideal ^ k) ∨ IdealEquiv (I ^ m * A_z_ideal ^ k) ⊤)

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
