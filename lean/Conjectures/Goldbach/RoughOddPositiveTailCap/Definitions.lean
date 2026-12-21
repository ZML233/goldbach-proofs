import Mathlib

/-! # Simplex masses, ordered kernels and the integer quadrature operators -/

section OTBasePart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

variable {l k : ℕ}

def vec (y : Fin l → ℝ) (i : Fin (l+1)) :=
  if h : i.val < l then y ⟨i.val,h⟩ else 1 - ∑ j, y j

@[simp] lemma vec_cast (y : Fin l → ℝ) (i : Fin l) : vec y i.castSucc = y i := by
  simp [vec, i.isLt]

@[simp] lemma vec_last (y : Fin l → ℝ) : vec y (Fin.last l) = 1 - ∑ j, y j := by
  simp [vec]

lemma vec_sum (y : Fin l → ℝ) : ∑ i, vec y i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

def v (x : Fin (k+1) → ℝ) :=
  ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
    (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2

def mass (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) :=
  let x := vec y
  if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0

def absolute (k : ℕ) := mass (k := k) (fun x => |v x|)

def positive (k : ℕ) := mass (k := k) (fun x => max (v x) 0)

def Cap : Prop :=
  (∀ k : ℕ, 8 ≤ k → Even k → Integrable (positive k)) ∧
  ∀ n : ℕ, (∑ j ∈ Finset.range n, ∫ y, positive (2*j+8) y) ≤ 0.01275

def gammaF (δ x : ℝ) := if 0 < x then exp (-x) * x^(δ-1) else 0

def sineF (δ x : ℝ) := if 0 < x then x ^ (-δ) / x * (4 * sin x ^ 2) else 0

end OTail
end

end OTBasePart

section OTWeightPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

variable {k : ℕ}

def gp (W : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :=
  if ∀ i, 0 < x i then W x * ∏ i, (exp (-(x i)) / x i) else 0

def sp (W : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :=
  if ∀ i, 0 < x i then (W x)⁻¹ * ∏ i, (4 * sin (x i)^2 / x i) else 0

def okWeight (W : (Fin k → ℝ) → ℝ) : Prop :=
  Measurable W ∧
  (∀ x : Fin k → ℝ, (∀ i, 0 < x i) → 0 < W x) ∧
  (∀ (x : Fin k → ℝ) (s : ℝ), (∀ i, 0 < x i) → 0 < s → W (s • x) = s^5 * W x) ∧
  Integrable (gp W) ∧ Integrable (sp W)

def WeightedBound : Prop :=
  ∀ (k : ℕ), 8 ≤ k → Even k → ∀ W : (Fin k → ℝ) → ℝ, okWeight W →
    (∫ y, absolute k y) ≤
      sqrt ((31/160) / (3 * π * (k.factorial:ℝ)^2) * (∫ x, gp W x) * (∫ x, sp W x))

end OTail
end

end OTWeightPart

section OCBasePart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

def ranks (k : ℕ) : List ℕ :=
  [16,15,12,4] ++ List.replicate (k-8) 0 ++ [1,4,7,21]

def powers (q : Bool) (k : ℕ) := if q then (ranks k).reverse else ranks k

def F (q : Bool) (c : ℕ) (t : ℝ) :=
  if q then if t < 0 then 4 * sin (-t)^2 * (-t)^(-((c:ℝ)/16)-1) else 0
  else if 0 < t then exp (-t) * t^((c:ℝ)/16-1) else 0

lemma Fnn (q : Bool) (c : ℕ) (t : ℝ) : 0 ≤ F q c t := by
  unfold F
  split_ifs with he ht ht
  · have : 0 < -t := neg_pos.mpr ht
    positivity
  · exact le_rfl
  · positivity
  · exact le_rfl

lemma Fmeas (q : Bool) (c : ℕ) : Measurable (F q c) := by
  cases q
  · change Measurable (fun t : ℝ => if 0 < t then exp (-t) * t^((c:ℝ)/16-1) else 0)
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · change Measurable (fun t : ℝ => if t < 0 then 4 * sin (-t)^2 * (-t)^(-((c:ℝ)/16)-1) else 0)
    exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

def ord (q : Bool) : List ℕ → ℝ → ℝ≥0∞
  | [], _ => 1
  | c :: cs, b => ∫⁻ x in Set.Iic b, ENNReal.ofReal (F q c x) * ord q cs x

lemma ord_mono (q : Bool) (cs : List ℕ) : Monotone (ord q cs) := by
  intro b d h
  cases cs with
  | nil => exact le_rfl
  | cons c cs => exact lintegral_mono_set (Iic_subset_Iic.mpr h)

lemma ord_meas (q : Bool) (cs : List ℕ) : Measurable (ord q cs) :=
  (ord_mono q cs).measurable

def Cert (q : Bool) (k : ℕ) (p : ℝ) : Prop :=
  0 ≤ p ∧ ∀ b : ℝ, ord q (powers q k).reverse b ≤ ENNReal.ofReal p

end OC
end OTail
end

end OCBasePart

section OCNPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

def T : ℕ := 10^8
def D : ℕ := T^16
def U : ℕ := 10^30
def tol : ℕ := 10^6
def scale : ℕ := 10^48

structure Node where
  t : ℕ
  i : ℕ
  j : ℕ

def Node.x (a : Node) : ℕ := a.t^16
def Node.val (a : Node) : ℝ := (a.x : ℝ) / D

def Node.cut (a : Node) (q : Bool) : ℝ := if q then -a.val else a.val

def m0 (a b : Node) : ℕ := b.i + 2 * tol - a.i
def leftW (a b : Node) : ℕ := b.x * m0 a b + (a.j + 2 * tol) * D - b.j * D
def rightW (a b : Node) : ℕ :=
  (b.j + 2 * tol) * D + a.x * (a.i + 2 * tol) - (a.j * D + a.x * b.i)

def negMass (a b : Node) (s : ℕ) : ℕ :=
  1 + T^s * (leftW a b * b.t^s + rightW a b * a.t^s) * scale /
    (U * (b.x - a.x) * a.t^s * b.t^s)

def negMax (a b : Node) (s : ℕ) : ℕ :=
  1 + T^s * m0 a b * scale / (U * a.t^s)

def posMax (a b : Node) (s : ℕ) : ℕ :=
  1 + b.t^s * m0 a b * scale / (U * T^s)

def cell (q : Bool) (a b : Node) (c : ℕ) : ℕ × ℕ :=
  if q then (negMass b a (16+c), negMax b a (16+c))
  else if c ≤ 16 then (negMass a b (16-c), negMax a b (16-c))
  else (posMax a b (c-16), posMax a b (c-16))

def jump (w : ℕ × ℕ) (v r : ℕ) : ℕ :=
  1 + (2 * w.1 * v + w.2 * r) / (2 * scale)

def slope (w : ℕ × ℕ) (v r : ℕ) : ℕ :=
  1 + w.2 * (2 * v + r) / (2 * scale)

def row (w : ℕ → ℕ × ℕ) : List ℕ → List ℕ → ℕ → ℕ → List ℕ
  | c :: cs, x :: xs, v, r =>
    (x + jump (w c) v r) :: row w cs xs x (slope (w c) v r)
  | _, _, _, _ => []

def run (q : Bool) (cs : List ℕ) : Node → List Node → List ℕ → List ℕ
  | _, [], xs => xs
  | a, b :: bs, xs => run q cs b bs (row (cell q a b) cs xs scale 0)

def triple (z : ℕ) :=
  (28*D^3 + 24*D*z^2 - (45*D^2*z + 4*z^3)) / D^2

def tri : ℕ → ℕ → ℕ
  | 0, z => z
  | n+1, z => triple (tri n z)

def sn (x : ℕ) :=
  tri 52 (2*D + x / 3^52 - x^3 / (6*D^2*(3^52)^3))

def sqrep : ℕ → ℕ → ℕ
  | 0, z => z
  | n+1, z => (sqrep n z)^2 / D

def ex (x : ℕ) := sqrep 124 (D - x / 2^124)

def nearN (a b : ℕ) : Bool := a ≤ b + D * D ∧ b ≤ a + D * D

def nodeTest (q : Bool) (a : Node) : Bool :=
  let x := a.x
  let i := a.i * D * D
  let j := a.j * D * D
  if q then
    let s := sn (2*x)
    let z := sn x
    decide (0 < a.t ∧ x ≤ 100000*D) &&
    nearN (i + s * U * D) ((2*x + 4*D) * U * D) &&
    nearN (j + (s*x + 4*D*z) * U) ((x^2 + 2*x*D + z^2 + 6*D^2) * U)
  else
    let e := ex x
    decide (0 < a.t ∧ x ≤ 20*D) &&
    nearN (i + e * U * D) (U * D^2) &&
    nearN (j + e * (D+x) * U) (2*U*D^2)

end OC

end OTail
end

end OCNPart

section OCAPIPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

def num (n : ℕ) : ℝ := (n : ℝ) / scale

def Bounds (q : Bool) (b : ℝ) : List ℕ → List ℕ → List ℕ → Prop
  | _, [], [] => True
  | ps, c :: cs, x :: xs =>
    ord q (c :: ps) b ≤ ENNReal.ofReal (num x) ∧ Bounds q b (c :: ps) cs xs
  | _, _, _ => False

def initial (q : Bool) (t : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | c :: cs, n, v =>
    let z := if q then 1 + v * 64 * T^c / (t^c * (n+c))
      else 1 + v * 16 * t^c / (T^c * (n+c))
    z :: initial q t cs (n+c) z

def lastVal (q : Bool) (t : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, v => v
  | _, [], v => v
  | c :: cs, x :: xs, v =>
    let z := x + 1 + if q then v * 64 * t^(32-c) / ((32-c) * T^(32-c))
      else v * 19 / 65000000
    lastVal q t cs xs z

def density (q : Bool) (t : ℝ) : ℝ := if q then 4 * sin (-t)^2 else exp (-t)

def prim (q : Bool) (x : ℝ) : ℝ :=
  if q then 2*x+2 - sin (2*x) else 1 - exp (-x)

def moment (q : Bool) (x : ℝ) : ℝ :=
  if q then x^2+2 - x*sin (2*x) + sin x^2 else 2 - (1+x)*exp (-x)

def Accurate (q : Bool) (a : Node) : Prop :=
  0 < a.t ∧ |(a.i:ℝ) - (U:ℝ)*prim q a.val| ≤ (tol:ℝ) ∧
    |(a.j:ℝ) - (U:ℝ)*moment q a.val| ≤ (tol:ℝ)

def normF (q : Bool) (a b : Node) (t : ℝ) :=
  let m := if q then m0 b a else m0 a b
  density q t / ((m:ℝ)/U)

def Valid (q : Bool) (a b : Node) : Prop :=
  a.cut q < b.cut q ∧
  (∀ t, 0 ≤ normF q a b t) ∧
  Continuous (normF q a b) ∧
  (∫ t in a.cut q..b.cut q, normF q a b t) ≤ 1 ∧
  ∀ c, ContinuousOn (F q c) (Icc (a.cut q) (b.cut q)) ∧
    (∫ t in a.cut q..b.cut q, F q c t) ≤ num (cell q a b c).1 ∧
    ∀ t ∈ Icc (a.cut q) (b.cut q), F q c t ≤ num (cell q a b c).2 * normF q a b t

def Paths (q : Bool) : Node → List Node → Prop
  | _, [] => True
  | a, b :: bs => Valid q a b ∧ Paths q b bs

def Tests (q : Bool) : Node → List Node → Bool
  | _, [] => true
  | a, b :: bs =>
    (if q then decide (b.t < a.t) else decide (a.t < b.t)) &&
      decide (0 < (if q then m0 b a else m0 a b)) && nodeTest q b && Tests q b bs

end OC

end OTail
end

end OCAPIPart

section OCChunkPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

def far : Node → List Node → Node
  | a, [] => a
  | _, b :: bs => far b bs

def Segment (q : Bool) (a b : Node) (cs xs ys : List ℕ) : Prop :=
  ∃ bs : List Node, nodeTest q a = true ∧ Tests q a bs = true ∧
    far a bs = b ∧ run q cs a bs xs = ys

def Part (q : Bool) (a b : Node) (bs : List Node) : Prop :=
  nodeTest q a = true ∧ Tests q a bs = true ∧ far a bs = b

lemma segment_of_part {q : Bool} {a b : Node} {bs : List Node} {cs xs ys : List ℕ}
    (h : Part q a b bs) (he : run q cs a bs xs = ys) :
    Segment q a b cs xs ys :=
  ⟨bs, h.1, h.2.1, h.2.2, he⟩

end OC

end OTail
end

end OCChunkPart
