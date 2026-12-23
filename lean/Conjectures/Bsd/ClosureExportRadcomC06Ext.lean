import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b
import Conjectures.Bsd.ClosureExportTowerBridge

/-!
BSD desk C06 nearest-vocabulary export, built on the verified C04b, TowerBridge, C03ext2/C03ext,
C03V2, C02 and C07C08 modules.
Carrier: Edge.card_supp from C06/QGram/Edge.lean, inlined as a Finset pair-cardinality statement.
Exports under Conjectures.Bsd.SeedC06.Eul: Edge, footprint, Batch, Fresh and their API.
Exports under Conjectures.Bsd.SeedC04: RatReal, QField/qReal/qRat, Wall, WallDom, WallRep and
TensorWalls (the wall vocabulary that Tower/Stages/Padded need).
Tower, Pen, Tests, Padded, Chart and Stages stay blocked; see REPORT for the exact gaps.
-/

noncomputable section

open scoped Quaternion
open scoped Classical

namespace Conjectures.Bsd

/-- Carrier: a pair of distinct natural numbers has two-element Finset cardinality. -/
theorem ClosureExportRadcomC06Ext :
    ∀ a b : ℕ, a ≠ b → ({a, b} : Finset ℕ).card = 2 := by
  intro a b h
  exact Finset.card_pair h

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC06

namespace Eul

/-- A request for a quaternionic test: tail a, head b, unit label q. -/
structure Edge where
  a : ℕ
  b : ℕ
  q : ℍ
  ne : a ≠ b
  unit : ‖q‖ = 1

namespace Edge

instance : DecidableEq Edge := Classical.typeDecidableEq _

variable (e : Edge)

/-- Marker footprint. -/
def supp : Finset ℕ := {e.a, e.b}

@[simp] lemma a_mem : e.a ∈ e.supp := by simp [supp]
@[simp] lemma b_mem : e.b ∈ e.supp := by simp [supp]

lemma supp_nonempty : e.supp.Nonempty := ⟨_, e.a_mem⟩

@[simp] lemma card_supp : e.supp.card = 2 := by simp [supp, e.ne]

lemma ne_of_disjoint {e f : Edge} (h : Disjoint e.supp f.supp) : e ≠ f := by
  rintro rfl
  exact Finset.disjoint_left.mp h e.a_mem e.a_mem

/-- Reverse edge. -/
def rev : Edge := ⟨e.b, e.a, star e.q, e.ne.symm, by rw [Quaternion.norm_star, e.unit]⟩

@[simp] lemma rev_a : e.rev.a = e.b := rfl
@[simp] lemma rev_b : e.rev.b = e.a := rfl
@[simp] lemma rev_q : e.rev.q = star e.q := rfl

@[simp] lemma rev_rev : e.rev.rev = e := by
  cases e
  simp [rev]

@[simp] lemma rev_supp : e.rev.supp = e.supp := by ext; simp [supp, or_comm]

/-- f is one of the two possible readings of e. -/
def Reads (e f : Edge) : Prop := f = e ∨ f = e.rev

lemma reads_self : e.Reads e := .inl rfl
lemma reads_rev : e.Reads e.rev := .inr rfl

variable {e f : Edge}

lemma Reads.supp (h : e.Reads f) : f.supp = e.supp := by rcases h with rfl | rfl <;> simp
lemma Reads.rev (h : e.Reads f) : e.Reads f.rev := by
  rcases h with rfl | rfl
  · exact reads_rev _
  rw [rev_rev]
  exact reads_self _

end Edge

/-- Footprint of a set of tests. -/
def footprint (S : Finset Edge) : Finset ℕ := S.biUnion Edge.supp

variable {s t : Finset ℕ} {S T : Finset Edge} {e : Edge}

lemma supp_subset (h : e ∈ S) : e.supp ⊆ footprint S := fun _ hi =>
  Finset.mem_biUnion.mpr ⟨e, h, hi⟩

lemma footprint_mono (h : S ⊆ T) : footprint S ⊆ footprint T := by
  intro i hi
  obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hi
  exact supp_subset (h he) hi

lemma disjoint_of_footprint (h : Disjoint (footprint S) (footprint T)) : Disjoint S T :=
  Finset.disjoint_left.mpr fun e he he' =>
    Finset.disjoint_left.mp h (supp_subset he e.a_mem) (supp_subset he' e.a_mem)

@[simp] lemma footprint_empty : footprint ∅ = ∅ := by simp [footprint]
@[simp] lemma footprint_singleton (e : Edge) : footprint {e} = e.supp := by simp [footprint]
@[simp] lemma footprint_union (S T : Finset Edge) : footprint (S ∪ T) = footprint S ∪ footprint T :=
  Finset.union_biUnion
@[simp] lemma footprint_insert (e : Edge) (S : Finset Edge) :
    footprint (insert e S) = e.supp ∪ footprint S := by simp [footprint]

/-- Valid batch of tests: footprints pairwise disjoint. -/
def Batch (S : Finset Edge) : Prop := (S : Set Edge).PairwiseDisjoint Edge.supp

/-- Fresh batch, avoiding old markers s. -/
structure Fresh (s : Finset ℕ) (S : Finset Edge) : Prop where
  batch : Batch S
  disjoint : Disjoint s (footprint S)

namespace Batch

lemma subset (hT : Batch T) (h : S ⊆ T) : Batch S :=
  Set.PairwiseDisjoint.subset hT h

@[simp] lemma empty : Batch ∅ := by simp [Batch]
@[simp] lemma singleton (e : Edge) : Batch {e} := by simp [Batch]

lemma union (hS : Batch S) (hT : Batch T) (hd : Disjoint (footprint S) (footprint T)) :
    Batch (S ∪ T) := by
  rw [Batch, Finset.coe_union, Set.pairwiseDisjoint_union]
  exact ⟨hS, hT, fun _ hi _ hj _ => hd.mono (supp_subset hi) (supp_subset hj)⟩

lemma insert (hS : Batch S) (hd : Disjoint e.supp (footprint S)) : Batch (insert e S) := by
  have := (singleton e).union hS (by simpa)
  simpa using this

lemma disjoint_footprint (h : Batch (S ∪ T)) (hd : Disjoint S T) :
    Disjoint (footprint S) (footprint T) := by
  refine Finset.disjoint_left.mpr fun i his hit => ?_
  obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp his
  obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.mp hit
  have hne : e ≠ f := by
    rintro rfl
    exact Finset.disjoint_left.mp hd he hf
  have hef : Disjoint e.supp f.supp :=
    h (Finset.mem_union_left T he) (Finset.mem_union_right S hf) hne
  exact Finset.disjoint_left.mp hef hie hif

lemma fresh (h : Batch S) : Fresh ∅ S := ⟨h, by simp⟩

end Batch

namespace Fresh

lemma subset (hT : Fresh s T) (h : S ⊆ T) : Fresh s S :=
  ⟨hT.batch.subset h, hT.disjoint.mono_right (footprint_mono h)⟩

lemma mono (h : Fresh t S) (hst : s ⊆ t) : Fresh s S :=
  ⟨h.batch, h.disjoint.mono_left hst⟩

@[simp] lemma old_empty : Fresh ∅ S ↔ Batch S := ⟨batch, Batch.fresh⟩
@[simp] lemma empty (s) : Fresh s ∅ := ⟨Batch.empty, by simp⟩
@[simp] lemma singleton : Fresh s {e} ↔ Disjoint s e.supp :=
  ⟨fun h => by simpa using h.disjoint, fun h => ⟨Batch.singleton _, by simpa⟩⟩

@[simp] lemma old_union : Fresh (s ∪ t) S ↔ Fresh s S ∧ Fresh t S := by
  constructor
  · exact fun h => ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right⟩
  · rintro ⟨h, k⟩
    exact ⟨h.batch, Finset.disjoint_union_left.mpr ⟨h.disjoint, k.disjoint⟩⟩

lemma union (h : Fresh s S) (k : Fresh s T)
    (hd : Disjoint (footprint S) (footprint T)) : Fresh s (S ∪ T) := by
  refine ⟨h.batch.union k.batch hd, ?_⟩
  rw [footprint_union, Finset.disjoint_union_right]
  exact ⟨h.disjoint, k.disjoint⟩

lemma append (h : Fresh s S) (k : Fresh (s ∪ footprint S) T) : Fresh s (S ∪ T) :=
  h.union (old_union.mp k).1 (old_union.mp k).2.disjoint

lemma tail (h : Fresh s (S ∪ T)) (hd : Disjoint S T) : Fresh (s ∪ footprint S) T :=
  let ht := h.subset Finset.subset_union_right
  old_union.mpr ⟨ht, ht.batch, h.batch.disjoint_footprint hd⟩

lemma insert (h : Fresh s S) (hd : Disjoint (s ∪ footprint S) e.supp) :
    Fresh s (insert e S) := by
  have ha := h.append (singleton.mpr hd)
  rw [Finset.union_comm] at ha
  simpa using ha

end Fresh

end Eul

end Conjectures.Bsd.SeedC06

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03 (Sheet)

/-- A real number belonging to the rational numbers. -/
def RatReal (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace RatReal

@[simp] theorem cast (q : ℚ) : RatReal (q : ℝ) := ⟨q, rfl⟩
@[simp] theorem intCast (n : ℤ) : RatReal (n : ℝ) := ⟨n, Rat.cast_intCast n⟩
@[simp] theorem natCast (n : ℕ) : RatReal (n : ℝ) := ⟨n, Rat.cast_natCast n⟩
@[simp] theorem zero : RatReal 0 := ⟨0, Rat.cast_zero⟩
@[simp] theorem one : RatReal 1 := ⟨1, Rat.cast_one⟩
@[simp] theorem ofNat (n : ℕ) [n.AtLeastTwo] : RatReal ofNat(n) := natCast n

variable {x y : ℝ}

theorem neg (hx : RatReal x) : RatReal (-x) :=
  let ⟨a, ha⟩ := hx
  ⟨-a, by rw [Rat.cast_neg, ha]⟩

@[simp] theorem neg_iff : RatReal (-x) ↔ RatReal x :=
  ⟨fun h => neg_neg x ▸ h.neg, neg⟩

theorem inv (hx : RatReal x) : RatReal x⁻¹ :=
  let ⟨a, ha⟩ := hx
  ⟨a⁻¹, by rw [Rat.cast_inv, ha]⟩

@[simp] theorem inv_iff : RatReal x⁻¹ ↔ RatReal x :=
  ⟨fun h => inv_inv x ▸ h.inv, inv⟩

@[simp] theorem add (hx : RatReal x) (hy : RatReal y) : RatReal (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, Rat.cast_add a b⟩

@[simp] theorem sub (hx : RatReal x) (hy : RatReal y) : RatReal (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, Rat.cast_sub a b⟩

@[simp] theorem mul (hx : RatReal x) (hy : RatReal y) : RatReal (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, Rat.cast_mul a b⟩

@[simp] theorem div (hx : RatReal x) (hy : RatReal y) : RatReal (x / y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a / b, Rat.cast_div a b⟩

end RatReal

/-- Quaternionic coefficient fields. -/
structure QField extends Subfield ℍ where
  star_mem' : ∀ {q}, q ∈ carrier → star q ∈ carrier

namespace QField

instance : SetLike QField ℍ where
  coe K := K.carrier
  coe_injective := by
    rintro ⟨F, h⟩ ⟨G, k⟩ he
    have : F = G := SetLike.ext' he
    cases this; rfl

instance : PartialOrder QField := .ofSetLike QField

instance : SubfieldClass QField ℍ where
  one_mem S := S.one_mem'
  zero_mem S := S.zero_mem'; add_mem {S} := S.add_mem'
  neg_mem {S} := S.neg_mem'
  mul_mem {S} := S.mul_mem'
  inv_mem {S} := S.inv_mem' _

instance : StarMemClass QField ℍ where
  star_mem := @star_mem'

lemma ext {F G : QField} (h : ∀ q, q ∈ F ↔ q ∈ G) : F = G := SetLike.ext h

instance : OrderTop QField where
  top := ⟨⊤, fun _ => trivial⟩
  le_top _ := fun _ _ => trivial

@[simp] lemma mem_top (x : ℍ) : x ∈ (⊤ : QField) := trivial

instance : SemilatticeInf QField where
  inf F G := ⟨F.toSubfield ⊓ G.toSubfield, fun h => ⟨F.star_mem' h.1, G.star_mem' h.2⟩⟩
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ h k := fun _ he => ⟨h he, k he⟩

end QField

/-- Real quaternions. -/
def qReal : QField where
  toSubfield := (algebraMap ℝ ℍ).fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (Quaternion.star_coe _).symm⟩

/-- Rational quaternions. -/
def qRat : QField where
  toSubfield := (Rat.castHom ℍ).fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (star_ratCast _).symm⟩

lemma mem_qReal {x : ℍ} : x ∈ qReal ↔ ∃ y : ℝ, ↑y = x := Iff.rfl
lemma mem_qRat {x : ℍ} : x ∈ qRat ↔ ∃ y : ℚ, ↑y = x := Iff.rfl

@[simp] lemma coe_mem_qReal (x : ℝ) : (x : ℍ) ∈ qReal := ⟨_, rfl⟩

lemma qRat_le (F : QField) : qRat ≤ F := by
  rintro _ ⟨x, rfl⟩; exact SubfieldClass.ratCast_mem _ _

/-- A wall label and thickness. Usually J = ℤ. -/
structure Wall (J : Type) where
  v : QRow ℕ
  j : J
  t : ℝ

namespace Wall

variable {J : Type}

/-- Matrix grade. -/
def wt (p : Wall J) : HMat ℕ := p.t • p.v.sq

/-- Same label. -/
def Same (p q : Wall J) : Prop := p.v = q.v ∧ p.j = q.j

/-- Two distinct labels on the same row. -/
def Alt (p q : Wall J) : Prop := p.v = q.v ∧ p.j ≠ q.j

/-- Keep label and change thickness. -/
def setT (p : Wall J) (t : ℝ) : Wall J := { p with t := t }

/-- Add thicknesses, keeping left label. -/
instance : Add (Wall J) := ⟨fun p q => p.setT (p.t + q.t)⟩

/-- Subtract thicknesses, keeping left label. -/
instance : Sub (Wall J) := ⟨fun p q => p.setT (p.t - q.t)⟩

/-- Scale thickness. -/
instance {R : Type} [SMul R ℝ] : SMul R (Wall J) := ⟨fun r p => p.setT (r • p.t)⟩

end Wall

/-- Domain parameters for walls. Does not restrict site indices. -/
structure WallDom where
  Valid : HMat ℕ → Prop
  Ray : QRow ℕ → Prop
  Scalar : ℝ → Prop

namespace WallDom

/-- Allowed wall with thickness. -/
structure Step {J : Type} (D : WallDom) (p : Wall J) : Prop where
  ray : D.Ray p.v
  scalar : D.Scalar p.t
  nonneg : 0 ≤ p.t

/-- Domain closed under shifts along allowed rays, with scalars forming an additive group
containing the rationals. -/
structure Closed (D : WallDom) : Prop where
  rat {s} : RatReal s → D.Scalar s
  add {s t} : D.Scalar s → D.Scalar t → D.Scalar (s + t)
  neg {s} : D.Scalar s → D.Scalar (-s)
  step' {A v t} : D.Valid A → D.Ray v → D.Scalar t → D.Valid (A + t • v.sq)

/-- Domain inclusion. -/
structure Subdom (D D' : WallDom) : Prop where
  valid {A} : D.Valid A → D'.Valid A
  ray {v} : D.Ray v → D'.Ray v
  scalar {t} : D.Scalar t → D'.Scalar t

instance : LE WallDom := ⟨Subdom⟩

/-- Scalars: all real (true) or rational (false). -/
def scalar : Bool → ℝ → Prop
  | true => fun _ => True
  | false => RatReal

/-- Width entry field: real (true) or rational (false). -/
def field : Bool → QField
  | true => qReal
  | false => qRat

/-- Standard domain on a finite set of axes. -/
def axes (s : Finset ℕ) (rw : Bool) : WallDom where
  Valid A := A.On s ∧ A.EntriesIn (field rw)
  Ray v := v.Cols s ∧ v.EntriesIn qRat ∧ v ≠ 0
  Scalar := scalar rw

/-- Rational widths and thicknesses. -/
abbrev rat (s : Finset ℕ) : WallDom := axes s false

/-- Real widths and thicknesses. -/
abbrev real (s : Finset ℕ) : WallDom := axes s true

end WallDom

/-- A width-graded system with wall action. -/
structure WallRep (C : Sheet) (J : Type) where
  X : HMat ℕ → C.Ob
  d : Wall J → HMat ℕ → C.Arr

namespace WallRep

variable {C : Sheet} {J : Type} (W : WallRep C J)

/-- Same action, specified by target width. -/
def into (p : Wall J) (A : HMat ℕ) : C.Arr := W.d p (A - p.wt)

/-- Image at given target width. -/
def im (p : Wall J) (A : HMat ℕ) : C.Cut := (W.into p A).im

/-- Translate the Width parameter. -/
def shift (B : HMat ℕ) : WallRep C J where
  X A := W.X (B + A)
  d p A := W.d p (B + A)

/-- Strict equality on a domain. -/
structure Agree (D : WallDom) (W' : WallRep C J) : Prop where
  X {A} : D.Valid A → W.X A = W'.X A
  d {A} {p : Wall J} : D.Valid A → D.Step p → W.d p A = W'.d p A

end WallRep

/-- Tensor wall data. -/
structure TensorWalls (C : Sheet) where
  wall : Finset ℕ → WallRep C ℤ
  mul : Finset ℕ → Finset ℕ → HMat ℕ → HMat ℕ → C.Arr

namespace TensorWalls

variable {C C' : Sheet} (W : TensorWalls C)

abbrev X (s : Finset ℕ) (A : HMat ℕ) : C.Ob := (W.wall s).X A

abbrev d (s : Finset ℕ) (p : Wall ℤ) (A : HMat ℕ) : C.Arr := (W.wall s).d p A

/-- Apply a (strict monoidal) functor. -/
def map (F : Sheet.Map C C') : TensorWalls C' where
  wall s := {
    X A := F.ob (W.X s A)
    d p A := F.arr (W.d s p A) }
  mul s t A B := F.arr (W.mul s t A B)

/-- Strict agreement on valid arguments. -/
structure Agree (pool : Set ℕ) (D : Finset ℕ → WallDom) (W' : TensorWalls C) : Prop where
  wall {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Agree (D s) (W'.wall s)
  mul {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (D t).Valid B →
    W.mul s t A B = W'.mul s t A B

end TensorWalls

end Conjectures.Bsd.SeedC04
