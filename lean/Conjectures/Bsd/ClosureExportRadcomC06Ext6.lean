import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext5

/-!
BSD desk C06Ext6: the kinds layer (Kinds, Pairs, two-kind walls), the total-free
PaddedBasic lemmas (triangle restriction, right-action and coherence restriction,
standard-system monotonicity, extension is rational), TensorTriangles and
Padded.IsTwo, built on C06Ext5.
Carrier: qj * qk = qi from ST/QScalar.lean, inlined as a quaternion identity.
Cat/UP (UPTheory/UP/FreeUl), PaddedMap, Naturality and Stages seat/Seat/Ink stay
blocked; see REPORT for the measured closure and the split plan.
-/

noncomputable section

open scoped Quaternion
open scoped Classical

namespace Conjectures.Bsd

/-- Carrier: the quaternionic units j and k multiply to i. -/
theorem ClosureExportRadcomC06Ext6 :
    (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 0, 0, 1⟩ = ⟨0, 1, 0, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC05

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (WallDom qRat)

/-- Axes are divided into two kinds: false and true. -/
structure Kinds where
  kind : ℕ → Bool

namespace Kinds

instance : CoeFun Kinds (fun _ => ℕ → Bool) where
  coe := kind

theorem ext {k l : Kinds} (h : ∀ i, k i = l i) : k = l := by
  cases k
  cases l
  congr
  funext i
  exact h i

variable (k : Kinds)

/-- Axes of kind c within s. -/
def part (c : Bool) (s : Finset ℕ) : Finset ℕ := s.filter (fun i => k i = c)

/-- All axes in s have kind c. -/
def Mono (c : Bool) (s : Finset ℕ) : Prop := ∀ ⦃i⦄, i ∈ s → k i = c

/-- Widths block diagonal by kind, no support condition. -/
abbrev Width (rw : Bool) (A : HMat ℕ) : Prop :=
  HMat.Graded A (fun _ => WallDom.field rw) k

/-- Rays rational nonzero and of a single kind. -/
def Ray (v : QRow ℕ) : Prop :=
  v ≠ 0 ∧ ∃ c, QMat.Graded v (fun _ => qRat) (fun _ => c) k

/-- Marker grades: rational symmetric and on true axes only. -/
structure Mark (H : HMat ℕ) : Prop where
  entries : HMat.EntriesIn H qRat
  kind ⦃i j⦄ : H i j ≠ 0 → k j = true

structure Valid (s : Finset ℕ) (rw : Bool) (A : HMat ℕ) : Prop where
  on : HMat.On A s
  width : k.Width rw A

structure RayOn (s : Finset ℕ) (v : QRow ℕ) : Prop where
  cols : v.Cols s
  ray : k.Ray v

structure Allows (s : Finset ℕ) (H : HMat ℕ) : Prop where
  on : HMat.On H s
  mark : k.Mark H

/-- The two-kind wall domain on s. -/
def dom (s : Finset ℕ) (rw : Bool) : WallDom where
  Valid := k.Valid s rw
  Ray := k.RayOn s
  Scalar := WallDom.scalar rw

end Kinds

/-- A sequence of pairs of axes, and padding axes. -/
structure Pairs where
  axis : Bool → ℕ → ℕ
  pad : Finset ℕ

namespace Pairs

variable (p : Pairs)

def axisSet (c : Bool) (n : ℕ) : Finset ℕ := (Finset.range n).image (p.axis c)

def axes (n : ℕ) : Finset ℕ := p.axisSet false n ∪ p.axisSet true n

/-- Unreserved axes in pool. -/
def work (pool : Set ℕ) : Set ℕ :=
  {i ∈ pool | i ∉ p.pad ∧ ∀ c n, i ≠ p.axis c n}

/-- All axes and padding in the pool, with distinct axes of correct kinds. -/
structure Valid (k : Kinds) (pool : Set ℕ) : Prop where
  axis_mem (c n) : p.axis c n ∈ pool
  axis_injective (c) : Function.Injective (p.axis c)
  kind_axis (c n) : k (p.axis c n) = c
  pad_sub : ↑p.pad ⊆ pool
  pad_kind : k.Mono false p.pad
  axis_notMem_pad (c n) : p.axis c n ∉ p.pad
  infinite (c : Bool) : {i ∈ p.work pool | k i = c}.Infinite

/-- Coordinate projection onto an initial segment of the axis sequence of one kind. -/
def proj (c : Bool) (n : ℕ) : QMat (Fin n) ℕ :=
  QMat.select (fun i => p.axis c i.1)

/-- Pairing matrix, false rows and true columns. -/
def pairing (n : ℕ) : QMat ℕ ℕ := (p.proj false n).adj * p.proj true n

/-- Symmetric form from the pairing (sum with transpose). -/
def form (n : ℕ) : HMat ℕ :=
  ⟨p.pairing n + (p.pairing n).adj, by simp [add_comm]⟩

end Pairs

end Conjectures.Bsd.SeedC05

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03 (Sheet)

namespace TensorWalls

variable {C : Sheet} {Y W : TensorWalls C} {pool pool' : Set ℕ}

theorem Triangle.mono (h : Y.Triangle pool) (hsub : pool' ⊆ pool) :
    Y.Triangle pool' :=
  fun _ _ hi hj => h (hsub hi) (hsub hj)

theorem Triangle.triangle (h : Y.Triangle pool) {s : Finset ℕ}
    (hs : ↑s ⊆ pool) (hcard : s.card ≤ 2) : (Y.wall s).Triangle s := by
  intro i j hi hj hij
  have e : ({i, j} : Finset ℕ) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption
    · simpa [hij]
  rw [← e]
  exact h (hs hi) (hs hj) hij

theorem Triangle.pair (h : Y.Triangle pool) {i j} (hi : i ∈ pool) (hj : j ∈ pool) :
    (Y.wall {i, j}).Triangle {i, j} := by
  apply h.triangle
  · simpa using Set.pair_subset_iff.mpr ⟨hi, hj⟩
  · exact Finset.card_le_two

variable [C.Tensor] {D D' E E' : Finset ℕ → WallDom}

private theorem step_mono {d e : WallDom} (h : d ≤ e) {p : Wall ℤ}
    (hp : d.Step p) : e.Step p :=
  ⟨h.ray hp.ray, h.scalar hp.scalar, hp.nonneg⟩

theorem RightAction.restrict (h : W.RightAction pool D E Y) (hsub : pool' ⊆ pool)
    (hd : ∀ ⦃s : Finset ℕ⦄, ↑s ⊆ pool' → D' s ≤ D s)
    (he : ∀ ⦃s : Finset ℕ⦄, ↑s ⊆ pool' → E' s ≤ E s) :
    W.RightAction pool' D' E' Y where
  on hs ht st ha hb := h.on (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb)
  iso hs ht st ha hb := h.iso (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb)
  mul_unit hs ha := h.mul_unit (hs.trans hsub) ((hd hs).valid ha)
  assoc hs ht hu st su tu ha hb hg :=
    h.assoc (hs.trans hsub) (ht.trans hsub) (hu.trans hsub) st su tu
      ((hd hs).valid ha) ((he ht).valid hb) ((he hu).valid hg)
  d_left hs ht st ha hb hp := h.d_left (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb) (step_mono (hd hs) hp)
  d_right hs ht st ha hb hp := h.d_right (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb) (step_mono (he ht) hp)

theorem Coherent.restrict (h : Y.Coherent pool D) (hsub : pool' ⊆ pool)
    (hd : ∀ ⦃s : Finset ℕ⦄, ↑s ⊆ pool' → D' s ≤ D s) :
    Y.Coherent pool' D' where
  toRightAction := h.toRightAction.restrict hsub hd hd
  unit := h.unit
  comm hs ht st ha hb := h.comm (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((hd ht).valid hb)

private theorem dom_refl (d : WallDom) : d ≤ d :=
  ⟨fun h => h, fun h => h, fun h => h⟩

theorem RightAction.mono (h : W.RightAction pool D E Y) (hsub : pool' ⊆ pool) :
    W.RightAction pool' D E Y :=
  h.restrict hsub (fun _ _ => dom_refl _) (fun _ _ => dom_refl _)

theorem Coherent.mono (h : Y.Coherent pool D) (hsub : pool' ⊆ pool) :
    Y.Coherent pool' D :=
  h.restrict hsub (fun _ _ => dom_refl _)

theorem IsStd.mono [C.Length] {rw} (h : Y.IsStd pool rw) (hsub : pool' ⊆ pool) :
    Y.IsStd pool' rw where
  coherent := h.coherent.mono hsub
  std hs := h.std (hs.trans hsub)

end TensorWalls

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC06

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (TensorWalls WallDom)
open Conjectures.Bsd.SeedC05 (Kinds Pairs)

/-- Triangle on each single-kind pair. -/
def TensorTriangles {C : Sheet} (Y : TensorWalls C) (k : Kinds) (pool : Set ℕ) : Prop :=
  ∀ c, Y.Triangle {i ∈ pool | k i = c}

namespace Padded

variable {T : Tower} {C : Sheet} (W : Padded T C)

variable [C.Tensor] [C.Linear KB] [C.Length]

/-- Tensor walls of two kinds, with a marker on the true-kind axes. -/
structure IsTwo (k : Kinds) (pool : Set ℕ) (rw : Bool) : Prop
    extends W.CoverLaws pool (fun s => k.dom s rw) (fun s => k.dom s rw)
      (fun s => k.Allows s) W.toTensorWalls where
  coherent : W.toTensorWalls.Coherent pool (fun s => k.dom s rw)
  rk {s : Finset ℕ} {A} :
    ↑s ⊆ pool → k.Valid s rw A → (W.X s A).rk = (A.restr s).detP

variable {Y : TensorWalls C}

theorem IsExtension.isRat {z p s} (h : W.IsExtension z p Y) (hs : s ⊆ p) :
    (W.wall s).IsRat (z ∪ s) 1 where
  laws := h.laws hs
  cover := h.cover hs
  rk ha := (h.rk hs ha).trans (one_mul _).symm

end Padded

end Conjectures.Bsd.SeedC06
