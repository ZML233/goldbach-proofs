import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext4

/-!
BSD desk C06Ext5: the map layer that does not need totality (WallRep.map,
MarkMap.map, Agree.map), triangle vocabulary (triWidth, TriangleAt, Triangle,
TensorWalls.Triangle), and Padded.IsExtension, built on C06Ext4.
Carrier: qj * qj = -1 from ST/QScalar.lean, inlined as a quaternion identity.
PaddedMap, Naturality and Stages seat/Seat/Ink stay blocked; see REPORT for the
exact closure (Cat.Maps/Cat.Length/Cat.Tensor map stack, KindsBasic, UPTheory).
-/

noncomputable section

open scoped Quaternion
open scoped Classical

namespace Conjectures.Bsd

/-- Carrier: the quaternionic unit j squares to minus one. -/
theorem ClosureExportRadcomC06Ext5 :
    (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = -1 := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03 (Sheet)

namespace WallRep

variable {C C' : Sheet} {J : Type} (W : WallRep C J) (F : C.Map C')

/-- Raw image of a wall system under a functor. -/
def map : WallRep C' J where
  X A := F.ob (W.X A)
  d p A := F.arr (W.d p A)

@[simp] theorem map_X (A) : (W.map F).X A = F.ob (W.X A) := rfl

@[simp] theorem map_d (p A) : (W.map F).d p A = F.arr (W.d p A) := rfl

theorem map_into (p A) : (W.map F).into p A = F.arr (W.into p A) := rfl

theorem map_shift (B) : (W.shift B).map F = (W.map F).shift B := rfl

/-- Agreement transports under the functor. -/
theorem Agree.map {D : WallDom} {W' : WallRep C J} (h : W.Agree D W') :
    (W.map F).Agree D (W'.map F) where
  X ha := congrArg F.ob (h.X ha)
  d ha hp := congrArg F.arr (h.d ha hp)

end WallRep

namespace WallRep

section Triangle

variable {C : Sheet} (W : WallRep C ℤ)

/-- Width used in the triangle incidence condition. Identity on the other axes. -/
def triWidth (s : Finset ℕ) (i j : ℕ) : HMat ℕ :=
  Conjectures.Bsd.SeedC03.HMat.diagId s + (3 : ℝ) • Conjectures.Bsd.SeedC03.HMat.diagId {i, j}

/-- A single orientation and target width for the triangle incidence. -/
def TriangleAt (i j : ℕ) (A : HMat ℕ) : Prop :=
  ∀ (k : ℤ) ⦃t⦄, RatReal t → 0 < t → t < 1 →
    W.im ⟨Conjectures.Bsd.SeedC03.QMat.unitRow i + Conjectures.Bsd.SeedC03.QMat.unitRow j, 0, 1⟩ A ≤
      W.im ⟨Conjectures.Bsd.SeedC03.QMat.unitRow i, k, t⟩ A ⊔
        W.im ⟨Conjectures.Bsd.SeedC03.QMat.unitRow j, -k, 1 - t⟩ A

def Triangle (s : Finset ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ s → j ∈ s → i ≠ j → W.TriangleAt i j (triWidth s i j)

end Triangle

end WallRep

namespace TensorWalls

variable {C : Sheet} (Y : TensorWalls C) (pool : Set ℕ)

/-- Triangle on each axis pair. -/
def Triangle : Prop :=
  ∀ ⦃i j⦄, i ∈ pool → j ∈ pool → i ≠ j →
    (Y.wall {i, j}).TriangleAt i j (WallRep.triWidth {i, j} i j)

end TensorWalls

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC06

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (TensorWalls WallDom)

namespace MarkMap

variable {T : Tower} {C C' : Sheet} (m : MarkMap T C) (F : C.Map C')

/-- Apply a functor to marker values. -/
def map : MarkMap T C' := fun H A s => F.arr (m H A s)

@[simp] theorem map_apply (H A s) : m.map F H A s = F.arr (m H A s) := rfl

theorem map_shift (B) : (m.shift B).map F = (m.map F).shift B := rfl

theorem Agree.map {D : WallDom} {P : HMat ℕ → Prop} {m' : MarkMap T C}
    (h : m.Agree D P m') : (m.map F).Agree D P (m'.map F) :=
  fun _ _ _ ha hv hu => congrArg F.arr (h ha hv hu)

end MarkMap

namespace Padded

variable {T : Tower} {C : Sheet} (W : Padded T C)

variable [C.Tensor] [C.Linear KB] [C.Length]

/-- Extension by a further pool z: rational walls on z ∪ s, marker rational on z. -/
structure IsExtension (z p : Finset ℕ) (Y : TensorWalls C) : Prop
    extends W.CoverLaws p (fun s => WallDom.rat (z ∪ s)) WallDom.rat
      (fun _ => (WallDom.rat z).Valid) Y where
  rk {s : Finset ℕ} {A} :
    s ⊆ p → (WallDom.rat (z ∪ s)).Valid A →
    (W.X s A).rk = (A.restr (z ∪ s)).detP

end Padded

end Conjectures.Bsd.SeedC06
