import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Bsd.ClosureExportRadcomC05Ext
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Bsd.ClosureExportRadcomC06Ext2
import Conjectures.Bsd.ClosureExportRadcomC10C13

/-!
BSD desk C10C13b: extension of the C10-C13 base export (C10C13).
Carrier: rational-ray affine interpolation (source C13/RatConvex.lean,
affine_q), inlined to a Mathlib-only statement.

Exported pieces: stack flag helpers (boxFlag, chargeFlag, width, dispSign),
PermObj with event, Shift, dispersion, pooledWidth; C10 query layer Signal,
Pins, Ind, Fees; sheet layer tenFinset, word, word_unary, Shell, Chart, Lat.
Blocked pieces (Raw, Grid, WordGrid, Reindex, IsProd, StageA, Room, Kit,
Rig, CalBase, Words/Quat column shells) are listed with exact missing
dependencies in REPORT_c10c13b.md.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators Quaternion Topology Classical

namespace Conjectures.Bsd

/-- Midpoint equality on a rational ray: chord equality for three points. -/
private theorem mid_chord_aux {f : ℚ → ℝ} {a x y z : ℚ}
    (h : ∀ ⦃x' t : ℚ⦄, a ≤ x' → 0 < t → f (x' + t) + f (x' + t) = f x' + f (x' + t + t))
    (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    ((z : ℝ) - (x : ℝ)) * (f y - f x) = ((y : ℝ) - (x : ℝ)) * (f z - f x) := by
  obtain rfl | hxz := (hxy.trans hyz).eq_or_lt
  · obtain rfl := hxy.antisymm hyz
    simp
  have ez := sub_pos.mpr hxz
  let q := (y - x) / (z - x)
  have qp : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxy) ez.le
  have qu : q ≤ 1 := (div_le_one ez).mpr (sub_le_sub_right hyz _)
  let m := q.num.toNat
  let n := q.den
  have np : (0 : ℚ) < n := by exact_mod_cast q.den_pos
  have qmn : (m : ℚ) / n = q := by
    have mq : (m : ℚ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr qp)
    rw [mq]; exact q.num_div_den
  have mn : m ≤ n := by
    have hm := (div_le_one np).mp (qmn ▸ qu)
    exact_mod_cast hm
  let t := (z - x) / n
  have tp : 0 < t := div_pos ez np
  have nz : n * t = z - x := mul_div_cancel₀ _ np.ne'
  have my : m * t = y - x := by
    calc
      _ = (m : ℚ) / n * (z - x) := by dsimp only [t]; ring
      _ = _ := qmn ▸ div_mul_cancel₀ _ ez.ne'
  let F := fun i : ℕ => f (x + i * t)
  have hf (i : ℕ) : F (i + 1) + F (i + 1) = F i + F (i + 2) := by
    have u : a ≤ x + i * t := hx.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) tp.le))
    simpa only [F, show i + 2 = i + 1 + 1 from rfl, Nat.cast_add, Nat.cast_one,
      one_mul, add_mul, ← add_assoc] using h u tp
  have hQ (i : ℕ) : F i = F 0 + (i : ℝ) * (F 1 - F 0) ∧
      F (i + 1) = F 0 + ((i : ℝ) + 1) * (F 1 - F 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs := hf i
      constructor
      · simpa [Nat.cast_succ] using ih.2
      · have h2 : F (i + 2) = 2 * F (i + 1) - F i := by linarith [hs]
        have hcast : ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
        rw [h2, ih.1, ih.2, hcast]; ring
  have hmy' : (m : ℝ) * t = y - (x : ℝ) := by exact_mod_cast my
  have hnz' : (n : ℝ) * t = z - (x : ℝ) := by exact_mod_cast nz
  have hmy : f y = F 0 + (m : ℝ) * (F 1 - F 0) := by
    have h1 := (hQ m).1
    have hx' : x + (m : ℚ) * t = y := by rw [my]; ring
    dsimp only [F] at h1
    rw [hx'] at h1
    exact h1
  have hnz : f z = F 0 + (n : ℝ) * (F 1 - F 0) := by
    have h1 := (hQ n).1
    have hx' : x + (n : ℚ) * t = z := by rw [nz]; ring
    dsimp only [F] at h1
    rw [hx'] at h1
    exact h1
  have hF0 : F 0 = f x := by dsimp only [F]; simp
  have hF1 : F 1 = f (x + t) := by dsimp only [F]; simp
  rw [hmy, hnz, hF0, hF1]
  rw [← hnz', ← hmy']
  ring

private theorem mid_affine_eq {f : ℚ → ℝ} {a x y : ℚ}
    (h : ∀ ⦃x' t : ℚ⦄, a ≤ x' → 0 < t → f (x' + t) + f (x' + t) = f x' + f (x' + t + t))
    (hx : a ≤ x) (hy : a ≤ y) :
    f y = f x + ((y : ℝ) - (x : ℝ)) * (f (x + 1) - f x) := by
  rcases le_total y x with hyx | hxy
  · have H := mid_chord_aux h hy hyx (lt_add_one x).le
    push_cast at H
    linear_combination -H
  rcases le_total y (x + 1) with hyx | hxy'
  · have H := mid_chord_aux h hx hxy hyx
    push_cast at H
    linear_combination H
  · have H := mid_chord_aux h hx (lt_add_one x).le hxy'
    push_cast at H
    linear_combination -H

private theorem mid_affine_zero {f : ℚ → ℝ} {a y : ℚ}
    (h : ∀ ⦃x' t : ℚ⦄, a ≤ x' → 0 < t → f (x' + t) + f (x' + t) = f x' + f (x' + t + t))
    (h0 : a ≤ 0) (hy : a ≤ y) : f y = f 0 + (y : ℝ) * (f 1 - f 0) := by
  simpa using mid_affine_eq h h0 hy

/-- Carrier: affine interpolation on a rational ray (source
C13/RatConvex.lean, affine_q). -/
theorem ClosureExportRadcomC10C13b (f : ℚ → ℝ)
    (h : ∀ x y : ℚ, 0 ≤ x → 0 < y → f x + f (x + y + y) = f (x + y) + f (x + y))
    {t : ℚ} (ht : 0 ≤ t) : f t = f 0 + (t : ℝ) * (f 1 - f 0) :=
  mid_affine_zero (a := 0) (fun x y u v => (h x y u v).symm) le_rfl ht

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC10C13b

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC05
open Conjectures.Bsd.SeedC10C13

/-! ### C05 stack flag helpers (C05/Geom/StackFlag.lean) -/

namespace StackHelpers

variable {C : Sheet} [C.Length] [C.Complete] {ι : Type*} [Finite ι]

/-- Direct sum of flags over a stack. -/
def boxFlag (s : C.Stack ι) (x : ∀ i, (s.part i).Flag) : s.total.Flag :=
  s.total.ofCuts fun t => s.box fun i => (x i).atCut t

/-- Charge flag from real labels. -/
def chargeFlag (s : C.Stack ι) (c : ι → ℝ) : s.total.Flag :=
  boxFlag s fun i => anchor (c i)

/-- Width against the charge, unnormalized. -/
def width (s : C.Stack ι) (x : s.total.Flag) (c : ι → ℝ) : ℝ :=
  -pair x (chargeFlag s c) - pair x (chargeFlag s (-c))

/-- Sign displacement, unnormalized. -/
def dispSign (s : C.Stack ι) (x : s.total.Flag) (a : ι → ZMod 2) : ℝ :=
  dist x ((s.diagSign a).pushFlag s.total x)

end StackHelpers

/-! ### PermObj (C05/Perm/Defs.lean:18-64) -/

/-- Flag on the total object of a stack labelled by permutations. -/
structure PermObj (C : Sheet) [C.Length] [C.Complete] (ι : Type*) (I : Type*) [Finite ι] where
  X : C.Stack ι
  π : ι → Equiv.Perm I
  F : X.total.Flag

namespace PermObj

variable {C : Sheet} [C.Length] [C.Complete] {ι : Type*} {I : Type*} [Finite ι]
variable (P : PermObj C ι I)

/-- Event projector. -/
def event (i j : I) : C.Arr :=
  P.X.diagInd {s | P.π s i = j}

/-- Shift bound on all event projectors. -/
def Shift (L : ℝ) : Prop :=
  ∀ i j t, (P.event i j).map (P.F.atCut t) ≤ P.F.atCut (t - L)

variable [Fintype I] [DecidableEq I]

/-- Unnormalized mean square parity displacement. -/
def dispersion : ℝ :=
  𝔼 z : PermCharge.Signs I,
    (StackHelpers.dispSign P.X P.F fun s => PermCharge.parity (P.π s) z) ^ 2

/-- Unnormalized width at pooled signs. -/
def pooledWidth (n : ℕ) : ℝ :=
  𝔼 z : Fin n → PermCharge.Signs I,
    StackHelpers.width P.X P.F fun s => PermCharge.pooled (P.π s) z

end PermObj

/-! ### C10 query layer: Signal, Pins, Ind, Fees -/

namespace C10Q

variable {I I' : Type}

/-- Bounded query signal; allows windows moving farther right. -/
structure Signal where
  val : NW → Pulse
  norm_bdd : ∃ C : ℝ, ∀ x, ‖(val x).q‖ ≤ C
  offset_bdd : ∃ C : ℝ, ∀ x, C ≤ (val x).offset

namespace Signal

def const (p : Pulse) : Signal := ⟨fun _ => p, ⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩⟩

instance : Zero Signal := ⟨const 0⟩

@[simp] lemma val_zero (x) : (0 : Signal).val x = 0 := rfl

@[simp] lemma val_const (p : Pulse) (x) : (const p).val x = p := rfl

@[simp] lemma const_zero : const 0 = 0 := rfl

def std (q : Quaternion ℝ) : Signal := const ⟨q, 0, fun _ => rfl⟩

@[simp] lemma std_zero : std 0 = 0 := rfl

end Signal

/-- Query matrix on anchors I, column indices J bundled in. -/
structure Pins (I : Type) where
  J : Type
  [fin : Fintype J]
  mat : QMat I J

instance pinFintype (P : Pins I) : Fintype P.J := P.fin

namespace Pins

/-- Empty list of pins. -/
def empty (I : Type) : Pins I := ⟨Empty, 0⟩

/-- Change anchors along an embedding, padding queries by zero. -/
def map (P : Pins I) [Finite I] (f : I ↪ I') : Pins I' :=
  ⟨P.J, (QMat.select f).adj * P.mat⟩

/-- Bare precision after installing. -/
def base (P : Pins I) [Finite I] : HMat I := 1 - P.mat.cov

end Pins

/-- Individual vertex querying anchors. -/
structure Ind (I : Type) where
  ask : I → Signal
  b : ℝ
  h : ℝ
  nonneg : 0 ≤ b
  fits : b ≤ h

namespace Ind

def map (v : Ind I) (f : I ↪ I') : Ind I' where
  ask := Function.extend f v.ask 0
  b := v.b
  h := v.h
  nonneg := v.nonneg
  fits := v.fits

end Ind

/-- Width-cost functions incident to each anchor. -/
structure Fees where
  sprFee : Quaternion ℝ → NW → ℝ
  indFee : Signal → NW → ℝ
  sprFee_zero : sprFee 0 = 0
  indFee_zero : indFee 0 = 0
  sprFee_nonneg (q) : 0 ≤ sprFee q
  indFee_nonneg (q) : 0 ≤ indFee q

namespace Fees

variable (s : Fees) {I : Type} [Fintype I]

def sprWidth (P : Pins I) (j : P.J) : NW → ℝ :=
  1 + ∑ i, s.sprFee (P.mat i j)

def indWidth (v : Ind I) : NW → ℝ :=
  (fun _ => v.b) + ∑ i, s.indFee (v.ask i)

/-- Spread plug at parameter r. -/
def sprPlug (P : Pins I) (j : P.J) (r : ℝ) : Plug :=
  .spr (s.sprWidth P j) r

/-- Individual plug at portion [l, r). -/
def indPlug (v : Ind I) (l r : ℝ) : Plug :=
  .ind (s.indWidth v) l r

end Fees

end C10Q

/-! ### Sheet, shell, chart and word layer (C09/Chart/Defs.lean, C11/World/Word.lean) -/

/-- Lattice of cuts at an object: the interval below full. -/
abbrev Lat {C : Sheet} (W : C.Ob) : Type 1 := ↥(Set.Iic W.full)

/-- A shell over a sheet: frames, their objects and a carrier-preserving sum. -/
structure Shell (G : Sheet) where
  F : Type 1
  Ok : F → Prop
  η : F → G.Ob
  plus : F → F → F
  ok_plus {A B} : Ok A → Ok B → Ok (plus A B)
  eta_plus (A B) : η (plus A B) = Conjectures.Bsd.SeedC03.Sheet.Ob.plus (η A) (η B)

/-- Degree charts over a shell. -/
structure Chart {G : Sheet} (S : Shell G) (V : Type*) where
  D : S.F → Deg G.Cut V

namespace Chart

variable {G : Sheet} {S : Shell G} {V : Type*} (c : Chart S V)

/-- Regularity on a frame. -/
abbrev Reg (A : S.F) : G.Cut → Prop := (c.D A).Reg

/-- Degree on a frame. -/
abbrev deg (A : S.F) : G.Cut → V := (c.D A).deg

/-- Degree at the full cut of a frame. -/
def d (A : S.F) : V := c.deg A (S.η A).full

/-- Postcomposition of values. -/
def map {W : Type*} (f : V → W) : Chart S W where
  D A := (c.D A).map f

/-- Agreement, including regularity off valid frames. -/
def Same (c' : Chart S V) : Prop :=
  ∀ A, (c.D A).Same (c'.D A)

end Chart

/-- Degree on the cut lattice at an object. -/
abbrev chartLat {G : Sheet} {S : Shell G} {V : Type*} (c : Chart S V) (A : S.F) :
    Deg (Lat (S.η A)) V :=
  (c.D A).comap Subtype.val

/-- Ordered product over a finite set in a monoid (source Finset.ten). -/
def tenFinset {ι A : Type*} [Monoid A] (s : Finset ι) (f : ι → A) : A :=
  (s.toList.map f).prod

end Conjectures.Bsd.SeedC10C13b

namespace Conjectures.Bsd.SeedC03.Sheet.Ob

open Conjectures.Bsd.SeedC10C13b

variable {C : Sheet} [C.Tensor]

/-- Word object: tensor power of the letter at a finite nonempty shape. -/
def word (W : C.Ob) (I : Type) [Fintype I] : C.Ob :=
  tenFinset Finset.univ (fun _ : I => W)

theorem word_unary (W : C.Ob) : W.word Unit = W := by
  unfold word tenFinset
  rw [Finset.univ_unique]
  simp

end Conjectures.Bsd.SeedC03.Sheet.Ob
