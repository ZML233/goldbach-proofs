import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext

/-!
BSD desk C06Ext2: EC Tower layer and C06 Pen/Tests/Chart vocabulary, built on the verified
C06Ext, C04b, TowerBridge, C03ext2/C03ext, C03V2, C02 and C07C08 modules.
Carrier: Color.axis_div_two from EC/Tower/Color.lean, inlined as a natural-number identity.
Exports: SeedC04 qi/qComplex/qRatH/qRatI; SeedC03 Color, Color.coeff/tintCoeff, QMat.Graded,
QMat.Allowed/Ray/TintRay, HMat.Graded/Allowed/Tint/Width/Step; SeedC06 Curve and Color.curve;
SeedC06 Tower with Bpf/Pencil/tensorMul/curve/BasicLaws/Laws; SeedC06 Pen, Tests,
Diagonal.Pairable and Diagonal.Chart. Integral/Standard/Doubled, QMat.Ren, Pairable.chart,
Padded, Stages, MarkCover and IsStd stay blocked; see REPORT for exact gaps.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped TensorProduct

namespace Conjectures.Bsd

/-- Carrier: halving a canonical color axis recovers its index. -/
theorem ClosureExportRadcomC06Ext2 :
    ∀ (c : Bool) (n : ℕ), (if c then 2 * n else 2 * n + 1) / 2 = n := by
  intro c n
  cases c <;> simp <;> omega

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC04

/-- Quaternionic unit in the i direction. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩

/-- Complex quaternions: real and i parts only. -/
def qComplex : QField :=
  { toSubfield :=
      { carrier := {x | x.imJ = 0 ∧ x.imK = 0},
        zero_mem' := by simp,
        one_mem' := by simp, add_mem' := by rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩; simp [h1, h2, h3, h4],
        neg_mem' := by rintro x ⟨h1, h2⟩; simp [h1, h2],
        mul_mem' := by rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩; simp [h1, h2, h3, h4],
        inv_mem' := by
          rintro x ⟨h1, h2⟩
          simp [Quaternion.inv_def, Quaternion.normSq_def', h1, h2] },
    star_mem' := by rintro x ⟨h1, h2⟩; simp [h1, h2] }

/-- Quaternions with all four coordinates in a given real subfield. -/
def overField (s : Subfield ℝ) : QField :=
  { toSubfield :=
      { carrier := {x | x.re ∈ s ∧ x.imI ∈ s ∧ x.imJ ∈ s ∧ x.imK ∈ s},
        zero_mem' := by simp,
        one_mem' := by simp, add_mem' := by rintro x y ⟨xr, xi, xj, xk⟩ ⟨yr, yi, yj, yk⟩; exact ⟨add_mem xr yr, add_mem xi yi, add_mem xj yj, add_mem xk yk⟩,
        neg_mem' := by
          rintro x ⟨xr, xi, xj, xk⟩
          exact ⟨neg_mem xr, neg_mem xi, neg_mem xj, neg_mem xk⟩,
        mul_mem' := by
          rintro x y ⟨xr, xi, xj, xk⟩ ⟨yr, yi, yj, yk⟩
          simp only [Set.mem_ofPred_eq, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul]
          refine ⟨?_, ?_, ?_, ?_⟩
          all_goals repeat' first | apply sub_mem | apply add_mem | apply mul_mem | assumption,
        inv_mem' := by
          rintro x ⟨xr, xi, xj, xk⟩
          have h : Quaternion.normSq x ∈ s := by
            rw [Quaternion.normSq_def']
            repeat' first | apply add_mem | apply pow_mem | assumption
          simp [Quaternion.inv_def]
          refine ⟨?_, ?_, ?_, ?_⟩
          all_goals exact mul_mem (inv_mem h) ‹_› },
    star_mem' := by rintro x ⟨xr, xi, xj, xk⟩; simp [xr, xi, xj, xk] }

/-- Quaternions with rational coordinates. -/
def qRatH : QField := overField (Rat.castHom ℝ).fieldRange

/-- Rationals adjoined i: coefficients of the auxiliary curve color. -/
def qRatI : QField := qRatH ⊓ qComplex

lemma qRatI_le_qComplex : qRatI ≤ qComplex := inf_le_right

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC03

open Conjectures.Bsd.SeedC04 (qReal qRat qRatI qComplex QField qRat_le qRatI_le_qComplex)

inductive Color
  | E
  | M
deriving DecidableEq, Inhabited

instance : Fintype Color := ⟨{.E, .M}, by rintro (_|_) <;> simp⟩

/-- Canonical color of a natural-number axis. -/
def color (i : ℕ) : Color := if i % 2 = 0 then .E else .M

@[simp] lemma color_zero : color 0 = .E := rfl
@[simp] lemma color_one : color 1 = .M := rfl

/-- Axis of a given color. -/
def Color.axis (c : Color) (n : ℕ) : ℕ :=
  match c with
  | .E => 2 * n
  | .M => 2 * n + 1

@[simp] lemma color_axis (c : Color) (n : ℕ) : color (c.axis n) = c := by
  cases c <;> simp [Color.axis, color, Nat.add_mod]

@[simp] lemma Color.axis_div_two (c : Color) (n : ℕ) : c.axis n / 2 = n := by
  cases c <;> unfold Color.axis <;> dsimp <;> omega

@[simp] lemma axis_color (i : ℕ) : (color i).axis (i / 2) = i := by
  unfold color
  split <;> simp only [Color.axis] <;> omega

instance (c : Color) : Infinite {i : ℕ // color i = c} :=
  Infinite.of_injective (fun n => ⟨c.axis n, color_axis _ _⟩) <| by
    intro n m h
    exact (c.axis_div_two n).symm.trans
      ((congrArg (fun i => i.val / 2) h).trans (c.axis_div_two m))

namespace Color

/-- Coefficients for the division tower. -/
def coeff : Color → QField
  | .E => qRat
  | .M => qRatI

/-- Coefficients extending to real scalars. -/
def tintCoeff : Color → QField
  | .E => qReal
  | .M => qComplex

@[simp] lemma coeff_E : coeff .E = qRat := rfl
@[simp] lemma coeff_M : coeff .M = qRatI := rfl
@[simp] lemma tintCoeff_E : tintCoeff .E = qReal := rfl
@[simp] lemma tintCoeff_M : tintCoeff .M = qComplex := rfl

lemma coeff_le_tintCoeff (c : Color) : c.coeff ≤ c.tintCoeff := by
  cases c
  · exact qRat_le _
  · exact qRatI_le_qComplex

end Color

namespace QMat

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

/-- Entries vanish across colors; in each color belong to K of that color. -/
structure Graded (A : QMat ι κ) (K : C → S) (c : ι → C) (d : κ → C) : Prop where
  color ⦃i j⦄ : A i j ≠ 0 → c i = d j
  mem (i j) : A i j ∈ K (c i)

/-- Entries vanish across colors (no coefficient condition). -/
abbrev Colored (A : QMat ι κ) (c : ι → C) (d : κ → C) : Prop :=
  A.Graded (fun _ => (⊤ : QField)) c d

/-- Coefficients for the division tower. -/
abbrev Allowed (A : QMat ℕ ℕ) : Prop := A.Graded Color.coeff color color

/-- Coefficients for the division tower, extending to real scalars. -/
abbrev Tint (A : QMat ℕ ℕ) : Prop := A.Graded Color.tintCoeff color color

/-- Row with division tower coefficients and given color (zero permitted). -/
abbrev Ray (x : QRow ℕ) (c : Color) : Prop :=
  x.Graded Color.coeff (fun _ => c) color

/-- Row with real-extended division tower coefficients and given color. -/
abbrev TintRay (x : QRow ℕ) (c : Color) : Prop :=
  x.Graded Color.tintCoeff (fun _ => c) color

namespace Graded

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : QMat ι κ}

lemma mono {S' : Type} [SetLike S' ℍ] {K' : C → S'}
    (h : A.Graded K c d) (hle : ∀ i, (K i : Set ℍ) ⊆ K' i) :
    A.Graded K' c d :=
  ⟨h.color, fun i j => hle _ (h.mem i j)⟩

lemma colored (h : A.Graded K c d) : A.Colored c d :=
  ⟨h.color, fun _ _ => trivial⟩

lemma eq_zero (h : A.Graded K c d) {i j} (hne : c i ≠ d j) : A i j = 0 :=
  not_ne_iff.mp (fun nz => hne (h.color nz))

end Graded

end QMat

namespace HMat

variable {ι : Type} {S : Type} [SetLike S ℍ] {C : Type}

/-- Entries vanish across colors; in each color belong to K of that color. -/
def Graded (A : HMat ι) (K : C → S) (c : ι → C) : Prop :=
  A.mat.Graded K c c

/-- Entries vanish across colors (no coefficient condition). -/
abbrev Colored (A : HMat ι) (c : ι → C) : Prop :=
  A.Graded (fun _ => (⊤ : QField)) c

/-- Coefficients for the division tower. -/
abbrev Allowed (A : HMat ℕ) : Prop := A.Graded Color.coeff color

/-- Coefficients for the division tower, extending to real scalars. -/
abbrev Tint (A : HMat ℕ) : Prop := A.Graded Color.tintCoeff color

/-- Division tower width on given axes (may have any sign). -/
structure Width (A : HMat ℕ) (s : Finset ℕ) : Prop where
  allowed : A.Allowed
  on : A.On s

/-- Division tower width for a rank-one step (zero width permitted). -/
def Step (A : HMat ℕ) : Prop :=
  ∃ (c : Color) (u : QRow ℕ) (q : ℚ), u.Ray c ∧ 0 < q ∧ A = (q : ℝ) • u.sq

namespace Graded

variable {K : C → S} {c : ι → C} {A B : HMat ι}

lemma mat (h : A.Graded K c) : A.mat.Graded K c c := h

lemma mem (h : A.Graded K c) (i j) : A i j ∈ K (c i) := h.mat.mem i j

lemma color (h : A.Graded K c) ⦃i j⦄ (nz : A i j ≠ 0) : c i = c j := h.mat.color nz

lemma mono {S' : Type} [SetLike S' ℍ] {K' : C → S'}
    (h : A.Graded K c) (hle : ∀ i, (K i : Set ℍ) ⊆ K' i) :
    A.Graded K' c := h.mat.mono hle

lemma colored (h : A.Graded K c) : A.Colored c := h.mat.colored

lemma width {A : HMat ℕ} {s} (h : A.Allowed) (hs : A.On s) : A.Width s := ⟨h, hs⟩

end Graded

end HMat

end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedC06

open Conjectures.Bsd.SeedC03

/-- Short integral nonsingular Weierstrass equation. -/
structure Curve where
  a : ℤ
  b : ℤ
  disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

namespace Curve

/-- The auxiliary curve M. -/
def aux : Curve := ⟨-1, 0, by decide⟩

variable (E : Curve)

/-- Our smooth bases (also excluding characteristics two and three). -/
class Smooth (R : Type*) [CommRing R] : Prop where
  two : IsUnit (2 : R)
  three : IsUnit (3 : R)
  discr : IsUnit ((↑(4 * E.a ^ 3 + 27 * E.b ^ 2 : ℤ) : R))

variable {R S : Type*} [CommRing R] [CommRing S]

theorem smooth_map (E : Curve) (f : R →+* S) [h : E.Smooth R] : E.Smooth S where
  two := by simpa only [map_ofNat] using h.two.map f
  three := by simpa only [map_ofNat] using h.three.map f
  discr := by simpa only [map_intCast] using h.discr.map f

instance {E : Curve} {F : Type*} [Field F] [CharZero F] : E.Smooth F where
  two := isUnit_iff_ne_zero.mpr (by norm_num)
  three := isUnit_iff_ne_zero.mpr (by norm_num)
  discr := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr E.disc)

lemma smooth_aux (E : Curve) {R : Type*} [CommRing R] [h : E.Smooth R] :
    aux.Smooth R where
  two := h.two
  three := h.three
  discr := by
    rw [show 4 * aux.a ^ 3 + 27 * aux.b ^ 2 = -(2 ^ 2) by decide]
    rw [Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
    exact (h.two.pow _).neg

end Curve

end Conjectures.Bsd.SeedC06

namespace Conjectures.Bsd.SeedC03.Color

open Conjectures.Bsd.SeedC06 (Curve)

/-- Curve of a given color. -/
def curve (c : Color) (E : Curve) : Curve :=
  match c with
  | .E => E
  | .M => Curve.aux

@[simp] lemma curve_E (E : Curve) : Color.E.curve E = E := rfl
@[simp] lemma curve_M (E : Curve) : Color.M.curve E = Curve.aux := rfl

instance smooth_curve (c : Color) (E : Curve) {R : Type*} [CommRing R] [h : E.Smooth R] :
    (c.curve E).Smooth R := by
  cases c
  · exact h
  · exact E.smooth_aux

end Conjectures.Bsd.SeedC03.Color

namespace Conjectures.Bsd.SeedC06

open Conjectures.Bsd.SeedC03

/-- A division tower over a curve. -/
structure Tower where
  E : Curve
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra KB A]
  [nontrivial : Nontrivial A]
  [countable : Countable A]
  H : HMat ℕ → Submodule KB A
  level : ℕ → HMat ℕ → Submodule KB A
  pull : QMat ℕ ℕ → A →ₐ[KB] A
  pts : Set (A →ₐ[KB] KB)
  sx : ℕ → A
  sy : ℕ → A
  sz : ℕ → A

namespace Tower

instance (T : Tower) : CommRing T.A := T.commRing
instance (T : Tower) : Algebra KB T.A := T.algebra
instance (T : Tower) : Nontrivial T.A := T.nontrivial
instance (T : Tower) : Countable T.A := T.countable

variable (T : Tower)

/-- No common zero. -/
def Bpf (s t : T.A) : Prop :=
  ∀ p ∈ T.pts, p s ≠ 0 ∨ p t ≠ 0

/-- Two sections with no common zero; no explicit width condition. -/
structure Pencil (W : HMat ℕ) (s t : T.A) : Prop where
  left : s ∈ T.H W
  right : t ∈ T.H W
  bpf : T.Bpf s t

/-- Multiplication, factored through the tensor product. -/
def tensorMul (W V : HMat ℕ) :
    ((T.H W) ⊗[KB] (T.H V)) →ₗ[KB] T.A :=
  (LinearMap.mul' KB T.A).comp (TensorProduct.map (T.H W).subtype (T.H V).subtype)

@[simp] lemma tensorMul_tmul {W V : HMat ℕ} (s : T.H W) (t : T.H V) :
    T.tensorMul W V (s ⊗ₜ t) = (s : T.A) * (t : T.A) := by
  simp [tensorMul]

abbrev curve (i : ℕ) := (color i).curve T.E

class BasicLaws : Prop where
  pts_ext {s t : T.A} : (∀ p ∈ T.pts, p s = p t) → s = t
  H_zero : T.H 0 = 1
  mul_mem {W V} {s t} : s ∈ T.H W → t ∈ T.H V → s * t ∈ T.H (W+V)
  allowed {W} {s} : s ∈ T.H W → s ≠ 0 → W.Allowed
  pull_mem {P : QMat ℕ ℕ} {W} {s} : P.Allowed → s ∈ T.H W → T.pull P s ∈ T.H (W.pull P)

  pull_pts {P : QMat ℕ ℕ} {p} : P.Allowed → p ∈ T.pts → p.comp (T.pull P) ∈ T.pts
  pull_pull {P Q : QMat ℕ ℕ} (hQ : Q.Allowed) (hP : P.Allowed) (s) :
    T.pull Q (T.pull P s) = T.pull (P * Q) s
  pull_diagId {W : HMat ℕ} {I} {s} : W.On I → s ∈ T.H W → T.pull (.diagId I) s = s

  sx_mem (i) : T.sx i ∈ T.H ((2:ℕ) • HMat.diagId {i})
  sy_mem (i) : T.sy i ∈ T.H ((3:ℕ) • HMat.diagId {i})
  sz_mem (i) : T.sz i ∈ T.H (.diagId {i})
  sx_bpf (i) : T.Bpf (T.sx i) (T.sz i)
  sy_bpf (i) : T.Bpf (T.sy i) (T.sz i)
  s_equation (i) : T.sy i ^ 2 =
    T.sx i ^ 3 + (T.curve i).a * T.sx i * T.sz i ^ 4 + (T.curve i).b * T.sz i ^ 6
  pull_coords {P : QMat ℕ ℕ} {i j} :
    P.Allowed → QMat.unitRow i * P = QMat.unitRow j →
    T.pull P (T.sx i) = T.sx j ∧ T.pull P (T.sy i) = T.sy j ∧ T.pull P (T.sz i) = T.sz j

  /-- Kunneth surjectivity. -/
  tensorMul_range {W V : HMat ℕ} {I J} :
    W.Width I → V.Width J → Disjoint I J → (T.tensorMul W V).range = T.H (W+V)
  tensorMul_injective {W V : HMat ℕ} {I J} :
    W.Width I → V.Width J → Disjoint I J → Function.Injective (T.tensorMul W V)

export BasicLaws (pts_ext H_zero mul_mem allowed pull_mem pull_pts pull_pull pull_diagId
  sx_mem sy_mem sz_mem sx_bpf sy_bpf s_equation pull_coords tensorMul_range tensorMul_injective)

class Laws : Prop extends T.BasicLaws where
  nonneg {W} {s} : s ∈ T.H W → s ≠ 0 → 0 ≤ W
  pull_congr {P Q : QMat ℕ ℕ} {W} {s} :
    P.Allowed → Q.Allowed → s ∈ T.H W → W.mat * P = W.mat * Q → T.pull P s = T.pull Q s
  exists_pencil {W : HMat ℕ} : W.Step → ∃ s t, T.Pencil W s t
  /-- Exactness at the middle of the pencil Koszul complex. -/
  pencil_kernel {W V} {s t a b} : T.Pencil W s t → a ∈ T.H V → b ∈ T.H V →
    s*b = t*a → ∃ u ∈ T.H (V-W), a = s*u ∧ b = t*u
  /-- Exactness at the right under strict positivity in the pencil direction. -/
  pencil_lift {W V} {s t a} : T.Pencil W s t → W.Step → a ∈ T.H V →
    (∃ r : ℝ, 2 < r ∧ r • W ≤ V) →
    ∃ u ∈ T.H (V-W), ∃ v ∈ T.H (V-W), a = s*u + t*v

export Laws (nonneg pull_congr exists_pencil pencil_kernel pencil_lift)

end Tower

/-- The underlying pencil system, with no laws presumed. -/
structure Pen (T : Tower) (C : Sheet) where
  /-- Axes. -/
  supp : Finset ℕ
  /-- Domain of widths. -/
  dom : Set (HMat ℕ)
  obj : HMat ℕ → C.Ob
  map : HMat ℕ → HMat ℕ → T.A → C.Arr
  map_on (u v s) : (map u v s).On (obj u) (obj v)

namespace Pen

/-- A set of allowed widths supported on S. -/
structure Widths (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop where
  width {u} : u ∈ D → u.Width S

/-- An open upper domain. It can be empty. In particular it is always
open along negative scalar diagonal steps. -/
structure Domain (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop
    extends Widths S D where
  upper {u v} : u ∈ D → v.Width S → u ≤ v → v ∈ D
  lower {u} : u ∈ D → ∃ q : ℚ, 0 < q ∧ u - (q : ℝ) • HMat.diagId S ∈ D

/-- Open width set closed under adding positive coordinate lengths.
Unlike Domain, need not be fully upward. -/
structure Grid (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop
    extends Widths S D where
  lower {u} : u ∈ D → ∃ q : ℚ, 0 < q ∧ u - (q : ℝ) • HMat.diagId S ∈ D
  step {u i} : u ∈ D → i ∈ S → ∀ {q : ℚ}, 0 ≤ q →
    u + (q : ℝ) • HMat.diagId {i} ∈ D

/-- Cofinality: many arbitrarily large widths in a set. -/
def Cofinal (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop :=
  ∀ u : HMat ℕ, u.Width S → ∃ v ∈ D, v.Width S ∧ u ≤ v

/-- Upper closure among widths supported on S. -/
def hull (S : Finset ℕ) (D : Set (HMat ℕ)) : Set (HMat ℕ) :=
  {v | v.Width S ∧ ∃ u ∈ D, u ≤ v}

/-- Domain of all widths on S. -/
def all (S : Finset ℕ) : Set (HMat ℕ) :=
  {u | u.Width S}

variable {T : Tower} {C : Sheet} (F G : Pen T C)

@[simp] lemma src_map (u v s) : (F.map u v s).src = F.obj u := (F.map_on ..).src
@[simp] lemma tgt_map (u v s) : (F.map u v s).tgt = F.obj v := (F.map_on ..).tgt

/-- Koszul column at a pencil step. -/
def col (u d : HMat ℕ) (s t : T.A) : C.Arr :=
  (F.map u (u + d) s).pair (F.map u (u + d) t)

/-- Koszul row after the column (so source is at u+d). -/
def row (u d : HMat ℕ) (s t : T.A) : C.Arr :=
  (-F.map (u + d) (u + d + d) t).copair (F.map (u + d) (u + d + d) s)

/-- Section action laws. No linearity presumed. -/
structure Act : Prop extends Widths F.supp F.dom where
  map_one {u} : u ∈ F.dom → F.map u u 1 = (F.obj u).id
  map_add {u v s t} : u ∈ F.dom → v ∈ F.dom → s ∈ T.H (v-u) → t ∈ T.H (v-u) →
    F.map u v (s+t) = F.map u v s + F.map u v t
  map_comp {u v w s t} : u ∈ F.dom → v ∈ F.dom → w ∈ F.dom →
    s ∈ T.H (v-u) → t ∈ T.H (w-v) →
    (F.map v w t).comp (F.map u v s) = F.map u w (t*s)

/-- Transformation on D (typically used with D subset of F.dom and G.dom). -/
structure HomOn (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) : Prop where
  on {u} : u ∈ D → (a u).On (F.obj u) (G.obj u)
  natural {u v s} : u ∈ D → v ∈ D → s ∈ T.H (v-u) →
    (G.map u v s).comp (a u) = (a v).comp (F.map u v s)

structure IsoOn (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) : Prop extends F.HomOn G a D where
  isIso {u} : u ∈ D → (a u).Iso

abbrev Hom (a : HMat ℕ → C.Arr) : Prop := F.HomOn G a (F.dom ∩ G.dom)
abbrev Iso (a : HMat ℕ → C.Arr) : Prop := F.IsoOn G a (F.dom ∩ G.dom)

structure EqOn (D : Set (HMat ℕ)) : Prop where
  obj {u} : u ∈ D → F.obj u = G.obj u
  map {u v s} : u ∈ D → v ∈ D → s ∈ T.H (v-u) → F.map u v s = G.map u v s

def id (u : HMat ℕ) : C.Arr := (F.obj u).id

/-- Width substitution with an optional offset in original coordinates. -/
def pull (S : Finset ℕ) (P : QMat ℕ ℕ) (b : HMat ℕ) : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u.pull P + b ∈ F.dom}
  obj u := F.obj (u.pull P + b)
  map u v s := F.map (u.pull P + b) (v.pull P + b) (T.pull P s)
  map_on _ _ _ := F.map_on ..

/-- Restrict to a slice on smaller support and translate. -/
def slice (S : Finset ℕ) (b : HMat ℕ) : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u + b ∈ F.dom}
  obj u := F.obj (u + b)
  map u v s := F.map (u + b) (v + b) s
  map_on _ _ _ := F.map_on ..

abbrev shift (b : HMat ℕ) : Pen T C := F.slice F.supp b

/-- Apply a functor on all values. -/
def push {C' : Sheet} (L : C.Map C') : Pen T C' where
  supp := F.supp
  dom := F.dom
  obj u := L.ob (F.obj u)
  map u v s := L.arr (F.map u v s)
  map_on _ _ _ := ⟨by rw [L.src_arr, src_map], by rw [L.tgt_arr, tgt_map]⟩

/-- Object-values satisfy P. -/
def All (P : C.Ob → Prop) : Prop := ∀ ⦃u⦄, u ∈ F.dom → P (F.obj u)

/-- Constructor allowing junk on ill-typed maps. -/
def of (S : Finset ℕ) (D : Set (HMat ℕ)) (X : HMat ℕ → C.Ob)
    (f : HMat ℕ → HMat ℕ → T.A → C.Arr) : Pen T C where
  supp := S
  dom := D
  obj := X
  map u v s :=
    if h : (f u v s).On (X u) (X v) then f u v s else (X u).zero (X v)
  map_on u v s := by
    split
    · assumption
    · exact ⟨rfl, rfl⟩

lemma of_map {S : Finset ℕ} {D : Set (HMat ℕ)} {X : HMat ℕ → C.Ob}
    {f : HMat ℕ → HMat ℕ → T.A → C.Arr} {u v s}
    (h : (f u v s).On (X u) (X v)) : (of S D X f).map u v s = f u v s := by
  unfold of; dsimp; rw [if_pos h]

end Pen

/-- Proposed quaternionic tests, including their products indexed by edge batches. -/
abbrev Tests (T : Tower) (C : Sheet) :=
  Finset Eul.Edge → Pen T C

namespace Tests

variable {T : Tower} {C : Sheet} (Y : Tests T C)

/-- Push to another sheet; for use in particular along strong extensions. -/
def push {C' : Sheet} (L : C.Map C') : Tests T C' :=
  fun S => (Y S).push L

end Tests

namespace Diagonal

open Conjectures.Bsd.SeedC04 (qRat)

/-- The axes from which we transfer, and to which. -/
structure Pairable (l r : Finset ℕ) : Prop where
  disj : Disjoint l r
  card : l.card = r.card
  color ⦃i j⦄ : i ∈ l → j ∈ r → color i = color j

/-- Common coordinates for a comparison. P moves right rows to left rows, preserving color. -/
structure Chart where
  l : Finset ℕ
  r : Finset ℕ
  /-- Ambient non-left axes. -/
  env : Finset ℕ
  sub : r ⊆ env
  disj : Disjoint l env
  P : QMat ℕ ℕ
  rows : P.Rows r
  cols : P.Cols l
  iso : P * P.adj = QMat.diagId r
  rat : P.EntriesIn qRat
  allowed : P.Allowed

namespace Chart

variable (g : Chart) {p : Finset ℕ}

theorem disjLR : Disjoint g.l g.r := g.disj.mono_right g.sub

/-- Intermediate non-left axes. -/
structure Scope (p : Finset ℕ) : Prop where
  lower : g.r ⊆ p
  upper : p ⊆ g.env

theorem minScope : g.Scope g.r := ⟨Finset.Subset.refl _, g.sub⟩
theorem maxScope : g.Scope g.env := ⟨g.sub, Finset.Subset.refl _⟩

theorem Scope.disj {g} (h : Scope g p) : Disjoint g.l p := g.disj.mono_right h.upper

end Chart

end Diagonal

end Conjectures.Bsd.SeedC06
