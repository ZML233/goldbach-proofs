import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Goldbach.BsdClosureExportTowerV2
import Conjectures.Bsd.ClosureTowerUnified.Iso

noncomputable section

open scoped Classical

namespace Conjectures.Bsd.TowerUnified

/-! Unified C06 vocabulary (Pen, Tests, Pairable, Chart, Padded, Stage data) on the
EC tower type SeedEcTower.Tower, whose Levels/Bridge/Existence are available.
The sheet type and all wall/tensor structures remain the SeedC03/SeedC04 ones;
HMat/Color/coefficient conditions use the SeedEcTower copies, which Iso relates
to the SeedC03 copies by explicit equivalences. -/

/-! ### Pens -/

/-- A division pen over an EC tower and a sheet. -/
structure Pen (T : Conjectures.Bsd.SeedEcTower.Tower) (C : Conjectures.Bsd.SeedC03.Sheet) where
  /-- Axes. -/
  supp : Finset ℕ
  /-- Domain of widths. -/
  dom : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)
  obj : Conjectures.Bsd.SeedEcTower.HMat ℕ → C.Ob
  map : Conjectures.Bsd.SeedEcTower.HMat ℕ → Conjectures.Bsd.SeedEcTower.HMat ℕ → T.A → C.Arr
  map_on (u v s) : (map u v s).On (obj u) (obj v)

namespace Pen

/-- A set of allowed widths supported on S. -/
structure Widths (S : Finset ℕ) (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) : Prop where
  width {u} : u ∈ D → u.Width S

/-- An open upper domain. It can be empty. In particular it is always
open along negative scalar diagonal steps. -/
structure Domain (S : Finset ℕ) (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) : Prop
    extends Widths S D where
  upper {u v} : u ∈ D → v.Width S → u ≤ v → v ∈ D
  lower {u} : u ∈ D →
    ∃ q : ℚ, 0 < q ∧ u - (q : ℝ) • Conjectures.Bsd.SeedEcTower.HMat.diagId S ∈ D

/-- Open width set closed under adding positive coordinate lengths.
Unlike Domain, need not be fully upward. -/
structure Grid (S : Finset ℕ) (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) : Prop
    extends Widths S D where
  lower {u} : u ∈ D →
    ∃ q : ℚ, 0 < q ∧ u - (q : ℝ) • Conjectures.Bsd.SeedEcTower.HMat.diagId S ∈ D
  step {u i} : u ∈ D → i ∈ S → ∀ {q : ℚ}, 0 ≤ q →
    u + (q : ℝ) • Conjectures.Bsd.SeedEcTower.HMat.diagId {i} ∈ D

/-- Cofinality: many arbitrarily large widths in a set. -/
def Cofinal (S : Finset ℕ) (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) : Prop :=
  ∀ u : Conjectures.Bsd.SeedEcTower.HMat ℕ, u.Width S →
    ∃ v ∈ D, v.Width S ∧ u ≤ v

/-- Upper closure among widths supported on S. -/
def hull (S : Finset ℕ) (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) :
    Set (Conjectures.Bsd.SeedEcTower.HMat ℕ) :=
  {v | v.Width S ∧ ∃ u ∈ D, u ≤ v}

/-- Domain of all widths on S. -/
def all (S : Finset ℕ) : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ) :=
  {u | u.Width S}

variable {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet}
  (F G : Pen T C)

@[simp] lemma src_map (u v s) : (F.map u v s).src = F.obj u := (F.map_on ..).src
@[simp] lemma tgt_map (u v s) : (F.map u v s).tgt = F.obj v := (F.map_on ..).tgt

/-- Koszul column at a pencil step. -/
def col (u d : Conjectures.Bsd.SeedEcTower.HMat ℕ) (s t : T.A) : C.Arr :=
  (F.map u (u + d) s).pair (F.map u (u + d) t)

/-- Koszul row after the column (so source is at u+d). -/
def row (u d : Conjectures.Bsd.SeedEcTower.HMat ℕ) (s t : T.A) : C.Arr :=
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
structure HomOn (a : Conjectures.Bsd.SeedEcTower.HMat ℕ → C.Arr)
    (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) : Prop where
  on {u} : u ∈ D → (a u).On (F.obj u) (G.obj u)
  natural {u v s} : u ∈ D → v ∈ D → s ∈ T.H (v-u) →
    (G.map u v s).comp (a u) = (a v).comp (F.map u v s)

structure IsoOn (a : Conjectures.Bsd.SeedEcTower.HMat ℕ → C.Arr)
    (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) : Prop extends F.HomOn G a D where
  isIso {u} : u ∈ D → (a u).Iso

abbrev Hom (a : Conjectures.Bsd.SeedEcTower.HMat ℕ → C.Arr) : Prop :=
  F.HomOn G a (F.dom ∩ G.dom)

abbrev Iso (a : Conjectures.Bsd.SeedEcTower.HMat ℕ → C.Arr) : Prop :=
  F.IsoOn G a (F.dom ∩ G.dom)

structure EqOn (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) : Prop where
  obj {u} : u ∈ D → F.obj u = G.obj u
  map {u v s} : u ∈ D → v ∈ D → s ∈ T.H (v-u) → F.map u v s = G.map u v s

def id (u : Conjectures.Bsd.SeedEcTower.HMat ℕ) : C.Arr := (F.obj u).id

/-- Width substitution with an optional offset in original coordinates. -/
def pull (S : Finset ℕ) (P : Conjectures.Bsd.SeedEcTower.QMat ℕ ℕ)
    (b : Conjectures.Bsd.SeedEcTower.HMat ℕ) : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u.pull P + b ∈ F.dom}
  obj u := F.obj (u.pull P + b)
  map u v s := F.map (u.pull P + b) (v.pull P + b) (T.pull P s)
  map_on _ _ _ := F.map_on ..

/-- Restrict to a slice on smaller support and translate. -/
def slice (S : Finset ℕ) (b : Conjectures.Bsd.SeedEcTower.HMat ℕ) : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u + b ∈ F.dom}
  obj u := F.obj (u + b)
  map u v s := F.map (u + b) (v + b) s
  map_on _ _ _ := F.map_on ..

abbrev shift (b : Conjectures.Bsd.SeedEcTower.HMat ℕ) : Pen T C := F.slice F.supp b

/-- Apply a functor on all values. -/
def push {C' : Conjectures.Bsd.SeedC03.Sheet} (L : C.Map C') : Pen T C' where
  supp := F.supp
  dom := F.dom
  obj u := L.ob (F.obj u)
  map u v s := L.arr (F.map u v s)
  map_on _ _ _ := ⟨by rw [L.src_arr, src_map], by rw [L.tgt_arr, tgt_map]⟩

/-- Object-values satisfy P. -/
def All (P : C.Ob → Prop) : Prop := ∀ ⦃u⦄, u ∈ F.dom → P (F.obj u)

/-- Constructor allowing junk on ill-typed maps. -/
def of (S : Finset ℕ) (D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)) (X : Conjectures.Bsd.SeedEcTower.HMat ℕ → C.Ob)
    (f : Conjectures.Bsd.SeedEcTower.HMat ℕ → Conjectures.Bsd.SeedEcTower.HMat ℕ → T.A → C.Arr) : Pen T C where
  supp := S
  dom := D
  obj := X
  map u v s :=
    if h : (f u v s).On (X u) (X v) then f u v s else (X u).zero (X v)
  map_on u v s := by
    split
    · assumption
    · exact ⟨rfl, rfl⟩

lemma of_map {S : Finset ℕ} {D : Set (Conjectures.Bsd.SeedEcTower.HMat ℕ)}
    {X : Conjectures.Bsd.SeedEcTower.HMat ℕ → C.Ob}
    {f : Conjectures.Bsd.SeedEcTower.HMat ℕ → Conjectures.Bsd.SeedEcTower.HMat ℕ → T.A → C.Arr}
    {u v s} (h : (f u v s).On (X u) (X v)) : (of S D X f).map u v s = f u v s := by
  unfold of; dsimp; simp [h]

end Pen

/-! ### Tests -/

/-- Quaternionic tests indexed by edge batches, each carrying a pen. -/
abbrev Tests (T : Conjectures.Bsd.SeedEcTower.Tower) (C : Conjectures.Bsd.SeedC03.Sheet) :=
  Finset Conjectures.Bsd.SeedC06.Eul.Edge → Pen T C

namespace Tests

variable {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} (Y : Tests T C)

/-- Push to another sheet; for use in particular along strong extensions. -/
def push {C' : Conjectures.Bsd.SeedC03.Sheet} (L : C.Map C') : Tests T C' :=
  fun S => (Y S).push L

end Tests

/-! ### Diagonal pairing and charts -/

namespace Diagonal

open Conjectures.Bsd.SeedEcTower (color)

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
  P : Conjectures.Bsd.SeedEcTower.QMat ℕ ℕ
  rows : P.Rows r
  cols : P.Cols l
  iso : P * P.adj = Conjectures.Bsd.SeedEcTower.QMat.diagId r
  rat : P.EntriesIn Conjectures.Bsd.SeedEcTower.qRat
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

/-! ### Markers, padded systems and stage data -/

/-- Marker action: one section of grade H acts on objects at width A.
The grade uses the SeedC03 HMat type, matching the wall/tensor layer. -/
abbrev MarkMap (T : Conjectures.Bsd.SeedEcTower.Tower) (C : Conjectures.Bsd.SeedC03.Sheet) :=
  Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.HMat ℕ → T.A → C.Arr

/-- Section space of the unified tower at a SeedC03 grade, via the HMat equivalence. -/
def towerH (T : Conjectures.Bsd.SeedEcTower.Tower) (H : Conjectures.Bsd.SeedC03.HMat ℕ) :
    Submodule Conjectures.Bsd.SeedEcTower.KB T.A :=
  T.H (HMatEquiv ℕ H)

/-- Pencil at a SeedC03 grade, via the HMat equivalence. -/
def towerPencil (T : Conjectures.Bsd.SeedEcTower.Tower) (W : Conjectures.Bsd.SeedC03.HMat ℕ)
    (s t : T.A) : Prop :=
  s ∈ towerH T W ∧ t ∈ towerH T W ∧ T.Bpf s t

variable {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet}

/-- Padded system raw data: tensor walls plus a marker action. -/
structure Padded (T : Conjectures.Bsd.SeedEcTower.Tower) (C : Conjectures.Bsd.SeedC03.Sheet)
    extends Conjectures.Bsd.SeedC04.TensorWalls C where
  mark : Finset ℕ → MarkMap T C

namespace Padded

variable (W : Padded T C) {C' : Conjectures.Bsd.SeedC03.Sheet}

/-- Apply a (strict monoidal) functor. -/
def map (F : C.Map C') : Padded T C' where
  toTensorWalls := W.toTensorWalls.map F
  mark s H A u := F.arr (W.mark s H A u)

end Padded

/-- Marker action laws for a wall representation, at SeedC03 grades. -/
structure MarkLaws {C : Conjectures.Bsd.SeedC03.Sheet} {J : Type}
    (W : Conjectures.Bsd.SeedC04.WallRep C J)
    {T : Conjectures.Bsd.SeedEcTower.Tower}
    (D : Conjectures.Bsd.SeedC04.WallDom) (P : Conjectures.Bsd.SeedC03.HMat ℕ → Prop)
    (m : MarkMap T C) : Prop where
  on {A H s} : D.Valid A → P H → s ∈ towerH T H →
    (m H A s).On (W.X A) (W.X (A + H))
  one {A} : D.Valid A → m 0 A 1 = (W.X A).id
  add {A H s t} : D.Valid A → P H → s ∈ towerH T H → t ∈ towerH T H →
    m H A (s + t) = m H A s + m H A t
  mul {A H K s t} : D.Valid A → P H → P K → s ∈ towerH T H → t ∈ towerH T K →
    m (H + K) A (t * s) = (m K (A + H) t).comp (m H A s)
  comm {A H s} {p : Conjectures.Bsd.SeedC04.Wall J} :
    D.Valid A → P H → s ∈ towerH T H → D.Step p →
    (m H (A + p.wt) s).comp (W.d p A) = (W.d p (A + H)).comp (m H A s)

/-- Linearity of marker actions (compatibility with scalar action). -/
def MarkLinear {C : Conjectures.Bsd.SeedC03.Sheet} {J : Type}
    (W : Conjectures.Bsd.SeedC04.WallRep C J)
    {T : Conjectures.Bsd.SeedEcTower.Tower} [C.Linear Conjectures.Bsd.SeedC03.KB]
    (D : Conjectures.Bsd.SeedC04.WallDom) (m : MarkMap T C) : Prop :=
  ∀ ⦃A⦄, D.Valid A → ∀ a : Conjectures.Bsd.SeedC03.KB,
    m 0 A (algebraMap Conjectures.Bsd.SeedC03.KB T.A a) = (W.X A).sca a

/-- Spanning with a basepoint-free pair at a step if the two-steps-back object is nonzero. -/
def MarkCover {C : Conjectures.Bsd.SeedC03.Sheet} {J : Type}
    (W : Conjectures.Bsd.SeedC04.WallRep C J)
    {T : Conjectures.Bsd.SeedEcTower.Tower}
    (D : Conjectures.Bsd.SeedC04.WallDom) (P : Conjectures.Bsd.SeedC03.HMat ℕ → Prop)
    (m : MarkMap T C) : Prop :=
  ∀ ⦃A H s t⦄, D.Valid A → P H → H.Step → towerPencil T H s t →
    (W.X A).full ≠ ⊥ →
    (m H (A + H) t).im ⊔ (m H (A + H) s).im = (W.X (A + H + H)).full

namespace Padded

variable {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet}
  (W : Padded T C)

variable [C.Tensor]

/-- Marker compatibility (additional clause to right action). -/
def MarkCompat (pool : Set ℕ) (D E : Finset ℕ → Conjectures.Bsd.SeedC04.WallDom)
    (P : Finset ℕ → Conjectures.Bsd.SeedC03.HMat ℕ → Prop)
    (Y : Conjectures.Bsd.SeedC04.TensorWalls C) : Prop :=
  ∀ ⦃s t : Finset ℕ⦄ ⦃A B H u⦄,
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    P s H → u ∈ towerH T H →
    (W.mul s t (A + H) B).comp (W.mark s H A u * (Y.X t B).id) =
      (W.mark (s ∪ t) H (A + B) u).comp (W.mul s t A B)

variable [C.Linear Conjectures.Bsd.SeedC03.KB]

/-- Laws and compatibility, independent of cover or lex. -/
structure Laws (pool : Set ℕ) (D E : Finset ℕ → Conjectures.Bsd.SeedC04.WallDom)
    (P : Finset ℕ → Conjectures.Bsd.SeedC03.HMat ℕ → Prop)
    (Y : Conjectures.Bsd.SeedC04.TensorWalls C) : Prop where
  action : W.toTensorWalls.RightAction pool D E Y
  compat : W.MarkCompat pool D E P Y
  laws {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Laws (D s)
  markLaws {s : Finset ℕ} : ↑s ⊆ pool →
    Conjectures.Bsd.TowerUnified.MarkLaws (W.wall s) (D s) (P s) (W.mark s)
  linear {s : Finset ℕ} : ↑s ⊆ pool →
    Conjectures.Bsd.TowerUnified.MarkLinear (W.wall s) (D s) (W.mark s)

/-- Laws and covers. -/
structure CoverLaws (pool : Set ℕ) (D E : Finset ℕ → Conjectures.Bsd.SeedC04.WallDom)
    (P : Finset ℕ → Conjectures.Bsd.SeedC03.HMat ℕ → Prop)
    (Y : Conjectures.Bsd.SeedC04.TensorWalls C) : Prop
    extends W.Laws pool D E P Y where
  cover {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Cover (D s)
  markCover {s : Finset ℕ} : ↑s ⊆ pool →
    Conjectures.Bsd.TowerUnified.MarkCover (W.wall s) (D s) (P s) (W.mark s)

end Padded

/-- Stage-level core data: one EC tower with C06 laws, EC levels and existence. -/
class StageCore (T : Conjectures.Bsd.SeedEcTower.Tower) : Prop where
  laws : T.Laws
  levels : T.Levels
  existence : Conjectures.Bsd.SeedEcTower.Tower.Existence

/-- Bundled stage data: one tower carrying Laws, Levels, CoreBridge, Bridge and
Existence together with a C06 pen/test family on a sheet. -/
structure StageData (T : Conjectures.Bsd.SeedEcTower.Tower)
    (C : Conjectures.Bsd.SeedC03.Sheet) where
  laws : T.Laws
  levels : T.Levels
  core : T.CoreBridge
  bridge : T.Bridge
  existence : Conjectures.Bsd.SeedEcTower.Tower.Existence
  tests : Tests T C

namespace StageData

variable {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet}

/-- The empty test batch as a pen. -/
def pen (d : StageData T C) : Pen T C := d.tests ∅

/-- The stage core carried by a stage bundle. -/
theorem toCore (d : StageData T C) : StageCore T :=
  ⟨d.laws, d.levels, d.existence⟩

end StageData

end Conjectures.Bsd.TowerUnified
