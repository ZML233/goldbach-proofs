import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext3

/-!
BSD desk C06Ext4: local detP closure (QMat real-linear column map, gdet, HMat.det/detP),
WallRep.IsStd/IsRat/IsReal, TensorWalls.Coherent/IsStd, Padded.IsMarked/Marked, Chart.dom
(Freeze), eps/thin/scale, and the Stages structure, built on C06Ext3.
Carrier: qi * qj = qk from ST/QScalar.lean, inlined as a quaternion identity.
PaddedMap, Naturality and the non-structure Stages theorems stay blocked; see REPORT.
-/

noncomputable section

open scoped Quaternion
open scoped Classical

namespace Conjectures.Bsd

/-- Carrier: the quaternionic units i and j multiply to k. -/
theorem ClosureExportRadcomC06Ext4 :
    (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03

namespace QMat

/-- Transport a matrix to its matrix of entries, linearly over the reals. -/
def toMatrixLin {ι κ : Type} : QMat ι κ →ₗ[ℝ] Matrix ι κ ℍ where
  toFun A := A.toMatrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Matrices over the quaternions form a finite-dimensional real vector space. -/
noncomputable instance finiteDim {ι κ : Type} [Finite ι] [Finite κ] :
    FiniteDimensional ℝ (QMat ι κ) :=
  FiniteDimensional.of_injective (toMatrixLin (ι := ι) (κ := κ)) toMatrix_injective

/-- Left multiplication by a matrix, on real column spaces. -/
noncomputable def mulLinear {ι κ γ : Type} : QMat ι κ →ₗ[ℝ] QMat κ γ →ₗ[ℝ] QMat ι γ :=
  LinearMap.mk₂ ℝ (fun A B => A * B) (fun A B C => QMat.add_mul A B C)
    (fun r A B => QMat.smul_mul r A B) (fun A B C => QMat.mul_add A B C)
    (fun r A B => QMat.mul_smul A r B)

/-- Action on the real column space of width one. -/
noncomputable def colMap {ι κ : Type} (X : QMat ι κ) : QMat κ Unit →ₗ[ℝ] QMat ι Unit :=
  mulLinear X

/-- Determinant: fourth root of absolute determinant on the real column space. -/
noncomputable def gdet {γ : Type} [Finite γ] (X : QMat γ γ) : ℝ :=
  Real.sqrt (Real.sqrt |LinearMap.det (colMap X : QMat γ Unit →ₗ[ℝ] QMat γ Unit)|)

lemma gdet_nonneg {γ : Type} [Finite γ] (X : QMat γ γ) : 0 ≤ X.gdet :=
  Real.sqrt_nonneg _

end QMat

namespace HMat

variable {ι : Type} [Finite ι]

/-- Unsigned determinant. -/
noncomputable def det (A : HMat ι) : ℝ := A.mat.gdet

lemma det_nonneg (A : HMat ι) : 0 ≤ A.det := A.mat.gdet_nonneg

/-- Clipped determinant, set to zero unless positive definite. -/
noncomputable def detP (A : HMat ι) : ℝ := if A.PosDef then A.det else 0

lemma detP_nonneg (A : HMat ι) : 0 ≤ A.detP := by
  rw [detP]; split
  · exact A.det_nonneg
  · exact le_rfl

lemma detP_of_not_posDef {A : HMat ι} (h : ¬ A.PosDef) : A.detP = 0 := by
  simp [detP, h]

lemma PosDef.detP_eq {A : HMat ι} (h : A.PosDef) : A.detP = A.det := by
  simp [detP, h]

end HMat

end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03 (Sheet)

namespace WallRep

variable {C : Sheet} {J : Type} (W : WallRep C J)

/-- Standard determinant wall system on axes s in a rank category.
The flag rw selects real vs. rational widths; rays stay rational. -/
structure IsStd [C.Length] (s : Finset ℕ) (rw : Bool) (c : ℝ) : Prop where
  laws : W.Laws (WallDom.axes s rw)
  cover : W.Cover (WallDom.axes s rw)
  rk {A} : (WallDom.axes s rw).Valid A → (W.X A).rk = c * (A.restr s).detP

/-- Rational widths and thicknesses. -/
abbrev IsRat [C.Length] (s : Finset ℕ) (c : ℝ) : Prop :=
  W.IsStd s false c

/-- Real widths and thicknesses. -/
abbrev IsReal [C.Length] (s : Finset ℕ) (c : ℝ) : Prop :=
  W.IsStd s true c

end WallRep

namespace TensorWalls

variable {C : Sheet} (W : TensorWalls C) (pool : Set ℕ) (D : Finset ℕ → WallDom)
variable [C.Tensor]

/-- Tensor coherence over pool, including strict unit. -/
structure Coherent : Prop extends W.RightAction pool D D W where
  unit : W.X ∅ 0 = 1
  comm {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (D t).Valid B →
    (W.mul t s B A).comp ((W.X s A).swap (W.X t B)) = W.mul s t A B

end TensorWalls

namespace TensorWalls

variable {C : Sheet} (Y : TensorWalls C)

/-- Standard tensor wall system on a pool of axes. Rational (false) or real (true). -/
structure IsStd [C.Tensor] [C.Length] (pool : Set ℕ) (rw : Bool) : Prop where
  coherent : Y.Coherent pool (fun s => WallDom.axes s rw)
  std {s : Finset ℕ} : ↑s ⊆ pool → (Y.wall s).IsStd s rw 1

end TensorWalls

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC06

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (TensorWalls WallDom)

namespace Padded

variable {T : Tower} {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]

/-- Rational tensor walls with marker (grades on all axes). -/
structure IsMarked (W : Padded T C) (pool : Set ℕ) : Prop
    extends W.CoverLaws pool WallDom.rat WallDom.rat (fun s => (WallDom.rat s).Valid)
      W.toTensorWalls where
  std : W.toTensorWalls.IsStd pool false

end Padded

/-- Alias for Padded.IsMarked. -/
abbrev Marked {T : Tower} {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]
    (W : Padded T C) (pool : Set ℕ) : Prop :=
  W.IsMarked pool

namespace Diagonal

namespace Chart

/-- Wall-domain at a width supported on p, over the persistent axes. -/
abbrev dom (g : Chart) (p : Finset ℕ) : Conjectures.Bsd.SeedC04.WallDom :=
  Conjectures.Bsd.SeedC04.WallDom.rat (g.l ∪ p)

end Chart

/-- Thin factor used on persistent axes. -/
def eps (i : ℕ) : ℝ := (i + (1 : ℝ))⁻¹

theorem eps_pos (i : ℕ) : 0 < eps i := by
  unfold eps; positivity

theorem eps_rat (i : ℕ) : Conjectures.Bsd.SeedC04.RatReal (eps i) := by
  simp [eps]

/-- Left-thin width on persistent axes. -/
def thin (l : Finset ℕ) (i : ℕ) : HMat ℕ :=
  eps i • HMat.diagId l

/-- Determinant scaling of thin widths. -/
def scale (l : Finset ℕ) (i : ℕ) : ℝ :=
  (eps i ^ l.card)⁻¹

theorem scale_pos (l : Finset ℕ) (i : ℕ) : 0 < scale l i :=
  inv_pos.mpr (pow_pos (eps_pos i) _)

section Stages

variable {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]

/-- Coupled diagonal stages: stage wall systems over persistent axes g.l. -/
structure Stages (T : Tower) (g : Chart) (Y : TensorWalls C) where
  W : ℕ → Padded T C
  stdY : Y.IsStd g.env false
  laws (i : ℕ) :
    (W i).Laws g.env g.dom WallDom.rat (fun _ => (WallDom.rat g.l).Valid) Y
  markCover (i : ℕ) {p : Finset ℕ} : p ⊆ g.env →
    ((W i).wall p).MarkCover (g.dom p) (WallDom.rat g.l).Valid ((W i).mark p)
  std (i : ℕ) {p : Finset ℕ} : p ⊆ g.env →
    ((W i).wall p).IsRat (g.l ∪ p) (scale g.l i)

namespace Stages

variable {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]
variable {T : Tower} {g : Chart} {Y : TensorWalls C}

abbrev systems (s : Stages T g Y) (p : Finset ℕ) (i : ℕ) := (s.W i).wall p

def core (s : Stages T g Y) (i : ℕ) : C.Ob := (s.W i).X ∅ (thin g.l i)

def identify (s : Stages T g Y) (p : Finset ℕ) (A : HMat ℕ) (i : ℕ) : C.Arr :=
  (s.W i).mul ∅ p (thin g.l i) A

end Stages

end Stages

end Diagonal

end Conjectures.Bsd.SeedC06
