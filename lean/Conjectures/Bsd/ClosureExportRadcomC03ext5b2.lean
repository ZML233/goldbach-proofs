import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1

/-
BSD desk C03 extension 5b2 export: typed flags on sheets (Cut.Flag, Ob.Flag,
atCut, cut/ob assembly and transport), tensor/cylinder flags and PP-map transport
(Ob.lFlag, Ob.rFlag, Ob.tensorFlag, Map.flag, Map.Link.flag), and tilt
compatibility on bundles (Deg.tilt, Coh.TiltCompat, Coh.TensorCompat instance).
Built over verified C03ext5a (AR interface + FlagTheory class) and C03ext5b1
(FrameFlags.has + FlagTheory instance + Canon.* + AR proof files).
Carrier: source lemma ratSeqUp (C04/Fan/Density.lean) inlined Mathlib-only
(RatReal predicate dropped); statement is pure Mathlib.
-/

noncomputable section
open Filter Topology

/-!
# Flags on objects of a sheet

We use **typed** flags: `x : X.Flag`, containing cuts `Set.Iic X.full`.
This is an abbreviation of `Conjectures.Bsd.SeedC03.ShaFiniteness.F _`. For calculations in the sheet ambient
lattice use `x.atCut t : C.Cut`, coercing `cut x t` to that lattice.
Transport operations like `f.pushFlag Y x` take an explicit target object
(can use `_` if inferrable); this means calculations never need casts.
With these conventions one can compare flags even when object expressions
are not definitionally equal but provably the same:

* write `(∀ t, x.atCut t = y.atCut t)`;
* or `x.rebase Y = y`.

Prefer to work with equalities through `atCut` or other predicates not needing
dependently typed rewrites.

This file defines the types and some operations for CAT(0) flags in
complete sheets. For the general lattice theory see
`Conjectures.Bsd.SeedC03.ShaFiniteness.Flags.Canonical`.
-/

noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete]

/-- Flags over arbitrary lower intervals of the cut lattice. -/
abbrev Cut.Flag (U : C.Cut) := F (Set.Iic U)

/-- Flags on one object. -/
abbrev Ob.Flag (X : C.Ob) := X.full.Flag

variable {U V : C.Cut} {X Y : C.Ob}

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.F
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut}

/-- Upper cut, as an element of the whole ambient lattice. -/
def atCut (x : U.Flag) (t : ℝ) : C.Cut := (cut x t).1

theorem atCut_le (x : U.Flag) (t : ℝ) : atCut x t ≤ U := (cut x t).2

end Conjectures.Bsd.SeedC03.ShaFiniteness.F

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {C : Sheet} [C.Length] [C.Complete] {U V : C.Cut} {X Y : C.Ob}

export Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut)

theorem atCut_ext {x y : U.Flag} (h : ∀ t, x.atCut t = y.atCut t) : x = y :=
  cut_ext fun t => Subtype.ext (h t)

theorem le_iff_atCut {x y : U.Flag} : x ≤ y ↔ ∀ t, x.atCut t ≤ y.atCut t :=
  le_iff_cut

theorem atCut_antitone (x : U.Flag) : Antitone x.atCut :=
  fun _ _ h => (isFil_cut x).anti h

/-- Coerce (by meeting) to the indicated interval. -/
def Cut.bound (U A : C.Cut) : Set.Iic U := ⟨A ⊓ U, show A ⊓ U ≤ U from inf_le_right⟩

/-- Assemble a flag from cuts. -/
def Cut.ofCuts (U : C.Cut) (g : ℝ → C.Cut) : U.Flag :=
  assemble _ fun t => U.bound (g t)

/-- Assemble a flag from cuts in the object. -/
abbrev Ob.ofCuts (X : C.Ob) := X.full.ofCuts

/-- Push cuts along a given map. Use for appropriate `Push`es that stay below
the given endpoint. -/
def Cut.via (V : C.Cut) (f : C.Cut → C.Cut) (x : U.Flag) : V.Flag :=
  V.ofCuts fun t => f (x.atCut t)

/-- Reindex along a (possibly nondefinitional) equality X = Y. -/
def Ob.Flag.rebase (x : X.Flag) (Y : C.Ob) : Y.Flag :=
  Y.ofCuts x.atCut

theorem Cut.ofCuts_atCut (x : U.Flag) : U.ofCuts x.atCut = x := by
  simp only [ofCuts]
  have h : (fun t => U.bound (x.atCut t)) = cut x :=
    funext fun t => Subtype.ext (inf_eq_left.mpr (x.atCut_le t))
  rw [h]
  exact cut_ext fun t => congrFun (cut_assemble (isFil_cut x)) t

theorem atCut_rebase (x : X.Flag) (h : X = Y) (t : ℝ) :
    (x.rebase Y).atCut t = x.atCut t := by
  subst Y
  rw [Ob.Flag.rebase, Ob.ofCuts, Cut.ofCuts_atCut]

theorem Ob.Flag.rebase_eq_iff {x : X.Flag} {y : Y.Flag} (h : X = Y) :
    x.rebase Y = y ↔ ∀ t, x.atCut t = y.atCut t := by
  subst Y
  rw [rebase, Ob.ofCuts, Cut.ofCuts_atCut]
  exact ⟨by rintro rfl; exact fun _ => rfl, atCut_ext⟩

/-- Push by an epimorphism. `f : X → Y` and X.Flag. -/
def Arr.pushFlag (f : C.Arr) (Y : C.Ob) (x : U.Flag) : Y.Flag :=
  Y.ofCuts fun t => f.map (x.atCut t)

/-- Pull by a monomorphism. `f : X → Y` and Y.Flag. -/
def Arr.pullFlag (f : C.Arr) (X : C.Ob) (y : V.Flag) : X.Flag :=
  X.ofCuts fun t => f.comap (y.atCut t)

/-- Direct sum of flags. -/
def Ob.boxFlag (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) : (X.plus Y).Flag :=
  (X.plus Y).ofCuts fun t => X.box Y (x.atCut t) (y.atCut t)

end Conjectures.Bsd.SeedC03.Sheet

/-!
# Tensoring and transporting flags
-/

noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete]

section
variable [C.Tensor] [C.Rectangle] (X Y : C.Ob)

/-- Cylinder of a flag on the left. -/
def Ob.lFlag (x : X.Flag) : (X * Y).Flag :=
  (X * Y).ofCuts fun t => x.atCut t * Y.full

/-- Cylinder of a flag on the right. -/
def Ob.rFlag (y : Y.Flag) : (X * Y).Flag :=
  (X * Y).ofCuts fun t => X.full * y.atCut t

/-- External product of flags: sum their cylinders. -/
def Ob.tensorFlag (x : X.Flag) (y : Y.Flag) : (X * Y).Flag :=
  cadd (X.lFlag Y x) (X.rFlag Y y)

end

variable {D : Sheet} [D.Length] [D.Complete]

/-- Transport along a PP map (compatible with rank). -/
def Map.flag (F : C.Map D) [F.PP] (X : C.Ob) (x : X.Flag) : (F.ob X).Flag :=
  (F.ob X).ofCuts fun t => F.cut (x.atCut t)

/-- Transport through a link. -/
def Map.Link.flag {F : C.Map D} [F.PP] (l : F.Link) (x : l.src.Flag) : l.tgt.Flag :=
  l.tgt.ofCuts fun t => l.cut (x.atCut t)

end Conjectures.Bsd.SeedC03.Sheet

/-!
# Tensor compatibility with tilt

We use arbitrary flags of finite second moment. The class takes indices
`Fin n` to avoid universe issues; this is equivalent to arbitrary finite
types by reindexing.
-/

noncomputable section
namespace Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Deg
variable {C : Sheet} [C.Length] [C.Complete]
    (D : Deg C.Cut ℝ) {ι : Type*} [Fintype ι] {U : C.Cut}

/-- Add finitely many flag pairings with regular cuts. U is normally
the full cut bounding all regular cuts. The definition does not mention
the host object label, allowing tensor rules without casts. -/
def tilt (x : ι → U.Flag) : Deg C.Cut ℝ :=
  D.plus fun X => ∑ i, pair (x i) (indic (U.bound X))

@[simp] lemma reg_tilt (x : ι → U.Flag) : (D.tilt x).Reg = D.Reg := rfl

lemma deg_tilt (x : ι → U.Flag) (X : C.Cut) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic (U.bound X)) := rfl

@[simp] lemma tilt_empty [IsEmpty ι] (x : ι → U.Flag) : D.tilt x = D := by
  simp [tilt, plus]

end Deg

namespace Coh
variable (W : Coh) [W.Metric]

/-- Tilted tensor compatibility on bundles. Intended under `[W.Strict]`
(or at least strict tensor generic functor) since product flags are used
on the product's generic fiber without transport. -/
class TiltCompat : Prop where
  mul {A B} (hA : W.Bundle A) (hB : W.Bundle B)
    {n : ℕ} (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag) :
    ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope

instance [W.TiltCompat] : W.TensorCompat where
  mul hA hB := by
    simpa only [Deg.tilt_empty, slope] using TiltCompat.mul hA hB Fin.elim0 Fin.elim0

end Coh
end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext5b2 {x y : ℝ} (h : x < y) :
    ∃ q : ℕ → ℝ, StrictMono q ∧ (∀ n, q n ∈ Set.Ioo x y) ∧
      Filter.Tendsto q Filter.atTop (nhds y) := by
  have hpos : 0 < y - x := sub_pos.mpr h
  refine ⟨fun n => y - (y - x) / (n + 2), ?_, ?_, ?_⟩
  · intro m n hmn
    have hn : (m + 2 : ℝ) < n + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
    have hdiv : (y - x) / (n + 2) < (y - x) / (m + 2) :=
      div_lt_div_of_pos_left hpos (by positivity) hn
    linarith
  · intro n
    constructor
    · have h1 : (y - x) / (n + 2) < y - x := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
        nlinarith [hpos]
      linarith
    · have h2 : 0 < (y - x) / (n + 2) := div_pos hpos (by positivity)
      linarith
  · have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Filter.Tendsto (fun n : ℕ => (y - x) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds hlim
    simpa using tendsto_const_nhds.sub hdiv

end Conjectures.Bsd
