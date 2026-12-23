import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext2

/-!
BSD desk C06Ext3: Standard/coefficient layer (QSubring, qInt, qIntI, Color.intCoeff,
HMat.Integral/Standard/Doubled, QMat/HMat Graded coeff/tint/entriesIn), WallRep
Laws/Cover/Hom/Iso, marker stack (MarkMap, MarkClosed, MarkSteps, MarkLaws,
MarkLinear, MarkCover, MarkMap Intertwine/Agree/shift), and C05 Padded with
RightAction/MarkCompat/Laws/CoverLaws, built on C06Ext2.
Carrier: qi * qi = -1 from ST/QScalar.lean, inlined as a quaternion identity.
WallRep.IsStd/IsRat/IsReal (needs HMat.detP), Padded.IsMarked, Stages and
TensorWalls.Coherent stay blocked; see REPORT.
-/

noncomputable section

open scoped Quaternion
open scoped Classical

namespace Conjectures.Bsd

/-- Carrier: the quaternionic unit i squares to minus one. -/
theorem ClosureExportRadcomC06Ext3 :
    (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩ = -1 := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC06

open Conjectures.Bsd.SeedC03 (Sheet HMat)

/-- Marker action: one section of grade H acts on objects at width A. -/
abbrev MarkMap (T : Tower) (C : Sheet) :=
  HMat ℕ → HMat ℕ → T.A → C.Arr

end Conjectures.Bsd.SeedC06

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03 (Sheet)

/-- Subring of the quaternions closed under adjoint. -/
structure QSubring extends Subring ℍ where
  star_mem' : ∀ {q}, q ∈ carrier → star q ∈ carrier

namespace QSubring

instance : SetLike QSubring ℍ where
  coe K := K.carrier
  coe_injective := by
    rintro ⟨F, h⟩ ⟨G, k⟩ he
    have : F = G := SetLike.ext' he
    cases this; rfl

instance : PartialOrder QSubring := .ofSetLike QSubring

instance : SubringClass QSubring ℍ :=
  { one_mem := fun S => S.one_mem',
    zero_mem := fun S => S.zero_mem', add_mem := fun {S} => S.add_mem',
    neg_mem := fun {S} => S.neg_mem',
    mul_mem := fun {S} => S.mul_mem' }

instance : StarMemClass QSubring ℍ :=
  { star_mem := fun {S} {q} h => S.star_mem' h }

lemma ext {F G : QSubring} (h : ∀ q, q ∈ F ↔ q ∈ G) : F = G := SetLike.ext h

end QSubring

/-- Integral quaternions. -/
def qInt : QSubring :=
  { toSubring := (Int.castRingHom ℍ).range,
    star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (star_intCast _).symm⟩ }

/-- Gaussian integers inside the quaternions. -/
def qIntI : QSubring :=
  { carrier := {x | ∃ a b : ℤ, (a : ℍ) + (b : ℍ) * qi = x},
    zero_mem' := ⟨0, 0, by simp⟩,
    one_mem' := ⟨1, 0, by simp⟩, add_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, by ext <;> simp [qi] <;> ring⟩,
    neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by ext <;> simp [qi] <;> ring⟩,
    mul_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a * c - b * d, a * d + b * c, by ext <;> simp [qi] <;> ring⟩,
    star_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨a, -b, by ext <;> simp [qi] <;> ring⟩ }

lemma mem_qInt {x : ℍ} : x ∈ qInt ↔ ∃ a : ℤ, (a : ℍ) = x := Iff.rfl

lemma mem_qIntI {x : ℍ} : x ∈ qIntI ↔ ∃ a b : ℤ, (a : ℍ) + (b : ℍ) * qi = x := Iff.rfl

lemma qInt_le (F : QSubring) : qInt ≤ F := by
  rintro _ ⟨x, rfl⟩; exact intCast_mem _ _

@[simp] lemma qi_mem_qIntI : qi ∈ qIntI := mem_qIntI.mpr ⟨0, 1, by simp⟩

lemma qi_mem_qComplex : qi ∈ qComplex := ⟨rfl, rfl⟩

lemma qi_mem_qRatH : qi ∈ qRatH :=
  ⟨zero_mem _, one_mem _, zero_mem _, zero_mem _⟩

lemma qi_mem_qRatI : qi ∈ qRatI := ⟨qi_mem_qRatH, qi_mem_qComplex⟩

lemma qInt_subset_qRat : (qInt : Set ℍ) ⊆ qRat := by
  rintro _ ⟨x, rfl⟩; exact intCast_mem _ _

lemma qIntI_subset_qRatI : (qIntI : Set ℍ) ⊆ qRatI := by
  rintro _ ⟨a, b, rfl⟩
  exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) qi_mem_qRatI)

namespace WallRep

variable {C : Sheet} {J : Type} (W : WallRep C J)

/-- Algebraic laws at valid starting widths. -/
structure Laws (D : WallDom) : Prop where
  on {A} {p : Wall J} : D.Valid A → D.Step p →
    (W.d p A).On (W.X A) (W.X (A + p.wt))
  zero {A} {p : Wall J} : D.Valid A → D.Step p → p.t = 0 →
    W.d p A = (W.X A).id
  add {A} {p q : Wall J} : D.Valid A → D.Step p → D.Step q → p.Same q →
    W.d (p + q) A = (W.d q (A + p.wt)).comp (W.d p A)
  comm {A} {p q : Wall J} : D.Valid A → D.Step p → D.Step q →
    (W.d q (A + p.wt)).comp (W.d p A) = (W.d p (A + q.wt)).comp (W.d q A)

/-- Cover condition. Require the final two arrows of the Koszul square
to be jointly epi, if the first object is nonzero. -/
def Cover (D : WallDom) : Prop :=
  ∀ ⦃A⦄ ⦃p q : Wall J⦄, D.Valid A → D.Step p → D.Step q → p.Alt q →
    (W.X A).full ≠ ⊥ →
    (W.d q (A + p.wt)).im ⊔ (W.d p (A + q.wt)).im = (W.X (A + p.wt + q.wt)).full

/-- Morphism of wall systems on a domain. -/
structure Hom (D : WallDom) (W' : WallRep C J) (f : HMat ℕ → C.Arr) : Prop where
  on {A} : D.Valid A → (f A).On (W.X A) (W'.X A)
  comm {A} {p : Wall J} : D.Valid A → D.Step p →
    (f (A + p.wt)).comp (W.d p A) = (W'.d p A).comp (f A)

/-- Isomorphism of wall systems on a domain. -/
structure Iso (D : WallDom) (W' : WallRep C J) (f : HMat ℕ → C.Arr) : Prop
    extends W.Hom D W' f where
  iso {A} : D.Valid A → (f A).Iso

end WallRep

namespace TensorWalls

variable {C : Sheet} (W : TensorWalls C) (pool : Set ℕ) (D : Finset ℕ → WallDom)
variable [C.Tensor]

/-- Right-action coherence, as for a padded system W with padding axes pool. -/
structure RightAction (E : Finset ℕ → WallDom) (Y : TensorWalls C) : Prop where
  on {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (W.mul s t A B).On (W.X s A * Y.X t B) (W.X (s ∪ t) (A + B))
  iso {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (W.mul s t A B).Iso
  mul_unit {s : Finset ℕ} {A} :
    ↑s ⊆ pool → (D s).Valid A → W.mul s ∅ A 0 = (W.X s A).id
  assoc {s t u : Finset ℕ} {A B H} :
    ↑s ⊆ pool → ↑t ⊆ pool → ↑u ⊆ pool → Disjoint s t → Disjoint s u → Disjoint t u →
    (D s).Valid A → (E t).Valid B → (E u).Valid H →
    (W.mul (s ∪ t) u (A + B) H).comp (W.mul s t A B * (Y.X u H).id) =
      (W.mul s (t ∪ u) A (B + H)).comp ((W.X s A).id * Y.mul t u B H)
  d_left {s t : Finset ℕ} {A B} {p : Wall ℤ} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (D s).Step p →
    (W.mul s t (A + p.wt) B).comp (W.d s p A * (Y.X t B).id) =
      (W.d (s ∪ t) p (A + B)).comp (W.mul s t A B)
  d_right {s t : Finset ℕ} {A B} {p : Wall ℤ} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (E t).Step p →
    (W.mul s t A (B + p.wt)).comp ((W.X s A).id * Y.d t p B) =
      (W.d (s ∪ t) p (A + B)).comp (W.mul s t A B)

end TensorWalls

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC03

open Conjectures.Bsd.SeedC04 (QSubring qInt qIntI qRatI qComplex qi qInt_le qInt_subset_qRat qIntI_subset_qRatI)

namespace Color

open scoped Classical in
/-- Integral coefficients: Gaussian allowed only for color M if gauss holds. -/
def intCoeff (gauss : Prop) (c : Color) : QSubring :=
  match c with
  | .E => qInt
  | .M => if gauss then qIntI else qInt

@[simp] lemma intCoeff_E (g : Prop) : intCoeff g .E = qInt := rfl

variable {g : Prop}

lemma intCoeff_M (hg : g) : intCoeff g .M = qIntI := by simp [intCoeff, hg]

lemma intCoeff_of_not (hg : ¬g) (c) : intCoeff g c = qInt := by
  cases c <;> simp [intCoeff, hg]

@[simp] lemma intCoeff_true_M : intCoeff True .M = qIntI := intCoeff_M trivial

@[simp] lemma intCoeff_false (c) : intCoeff False c = qInt :=
  intCoeff_of_not not_false c

lemma intCoeff_mono {g h : Prop} (gh : g → h) (c) : intCoeff g c ≤ intCoeff h c := by
  by_cases hg : g
  · have : g = h := propext ⟨gh, fun _ => hg⟩
    rw [this]
  · rw [intCoeff_of_not hg]; apply qInt_le

lemma intCoeff_subset (c) : (intCoeff g c : Set ℍ) ⊆ c.coeff := by
  refine Set.Subset.trans (intCoeff_mono (h := True) (fun _ => trivial) c) ?_
  cases c
  · exact qInt_subset_qRat
  · rw [intCoeff_true_M]; exact qIntI_subset_qRatI

end Color

namespace QMat

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

/-- Integral coefficients. Gaussian allowed only for color M if gauss holds. -/
abbrev Integral (A : QMat ι κ) (gauss : Prop) (c : ι → Color) (d : κ → Color) : Prop :=
  A.Graded (Color.intCoeff gauss) c d

namespace Graded

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : QMat ι κ}

lemma coeff {c : ι → Color} {d : κ → Color} {g : Prop}
    (h : A.Integral g c d) : A.Graded Color.coeff c d :=
  h.mono Color.intCoeff_subset

lemma tint {c : ι → Color} {d : κ → Color}
    (h : A.Graded Color.coeff c d) : A.Graded Color.tintCoeff c d :=
  h.mono Color.coeff_le_tintCoeff

lemma entriesIn {S' : Type} [SetLike S' ℍ] {F : S'}
    (h : A.Graded K c d) (hle : ∀ i, (K i : Set ℍ) ⊆ F) : A.EntriesIn F :=
  fun i j => hle _ (h.mem i j)

end Graded

end QMat

namespace HMat

variable {ι : Type} {S : Type} [SetLike S ℍ] {C : Type}

/-- Integral coefficients. Gaussian allowed only for color M if gauss holds. -/
abbrev Integral (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop :=
  A.Graded (Color.intCoeff gauss) c

/-- Widths permitted by ordinary standard line API. -/
structure Standard (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  integral : A.Integral gauss c
  offdiag ⦃i j⦄ : i ≠ j → (2 : ℝ)⁻¹ • A i j ∈ Color.intCoeff gauss (c i)

/-- All coefficients even. -/
structure Doubled (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  half : ((2 : ℝ)⁻¹ • A).Integral gauss c

namespace Graded

variable {K : C → S} {c : ι → C} {A B : HMat ι}

lemma coeff {c : ι → Color} {g : Prop} (h : A.Integral g c) :
    A.Graded Color.coeff c := h.mat.coeff

lemma tint {c : ι → Color} (h : A.Graded Color.coeff c) :
    A.Graded Color.tintCoeff c := h.mat.tint

lemma entriesIn {S' : Type} [SetLike S' ℍ] {F : S'}
    (h : A.Graded K c) (hle : ∀ i, (K i : Set ℍ) ⊆ F) : A.EntriesIn F :=
  h.mat.entriesIn hle

end Graded

end HMat

end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC06 (Tower MarkMap)

namespace WallDom

/-- A standard closure hypothesis for marker grades. -/
structure MarkClosed (D : WallDom) (P : HMat ℕ → Prop) : Prop where
  zero : P 0
  add {H H'} : P H → P H' → P (H + H')
  valid {A H} : D.Valid A → P H → D.Valid (A + H)

/-- Marker steps have backing walls. -/
def MarkSteps (D : WallDom) (P : HMat ℕ → Prop) : Prop :=
  ∀ ⦃H⦄, P H → H.Step → H ≠ 0 →
    ∃ v t, D.Ray v ∧ D.Scalar t ∧ 0 < t ∧ H = t • v.sq

end WallDom

namespace WallRep

variable {T : Tower} {C : Sheet} {J : Type} (W : WallRep C J)

/-- Laws of additive section action commuting with walls. -/
structure MarkLaws (D : WallDom) (P : HMat ℕ → Prop) (m : MarkMap T C) : Prop where
  on {A H s} : D.Valid A → P H → s ∈ T.H H →
    (m H A s).On (W.X A) (W.X (A + H))
  one {A} : D.Valid A → m 0 A 1 = (W.X A).id
  add {A H s t} : D.Valid A → P H → s ∈ T.H H → t ∈ T.H H →
    m H A (s + t) = m H A s + m H A t
  mul {A H K s t} : D.Valid A → P H → P K → s ∈ T.H H → t ∈ T.H K →
    m (H + K) A (t * s) = (m K (A + H) t).comp (m H A s)
  comm {A H s} {p : Wall J} : D.Valid A → P H → s ∈ T.H H → D.Step p →
    (m H (A + p.wt) s).comp (W.d p A) = (W.d p (A + H)).comp (m H A s)

/-- Linearity (named for its usual consequence); compatibility with scalar action. -/
def MarkLinear [C.Linear KB] (D : WallDom) (m : MarkMap T C) : Prop :=
  ∀ ⦃A⦄, D.Valid A → ∀ a : KB, m 0 A (algebraMap KB T.A a) = (W.X A).sca a

/-- Spanning with a basepoint-free pair at a step if two-steps-back object is nonzero. -/
def MarkCover (D : WallDom) (P : HMat ℕ → Prop) (m : MarkMap T C) : Prop :=
  ∀ ⦃A H s t⦄, D.Valid A → P H → H.Step → T.Pencil H s t →
    (W.X A).full ≠ ⊥ →
    (m H (A + H) t).im ⊔ (m H (A + H) s).im = (W.X (A + H + H)).full

end WallRep

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC06

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (TensorWalls WallDom)

namespace MarkMap

variable {T : Tower} {C : Sheet} (m : MarkMap T C)

/-- Intertwining marker action. Intended to be used with WallRep.Hom. -/
def Intertwine (D : WallDom) (P : HMat ℕ → Prop)
    (m' : MarkMap T C) (f : HMat ℕ → C.Arr) : Prop :=
  ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H →
    (f (A + H)).comp (m H A s) = (m' H A s).comp (f A)

/-- Agreeing on domain. -/
def Agree (D : WallDom) (P : HMat ℕ → Prop) (m' : MarkMap T C) : Prop :=
  ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H → m H A s = m' H A s

/-- Translate input, as in WallRep.shift. -/
def shift (B : HMat ℕ) : MarkMap T C :=
  fun H A => m H (B + A)

end MarkMap

/-- Padded system raw data. Also used for tensor walls with marker. -/
structure Padded (T : Tower) (C : Sheet) extends TensorWalls C where
  mark : Finset ℕ → MarkMap T C

namespace Padded

variable {T : Tower} {C C' : Sheet} (W : Padded T C)

/-- Apply a (strict monoidal) functor. -/
def map (F : C.Map C') : Padded T C' where
  toTensorWalls := W.toTensorWalls.map F
  mark s H A u := F.arr (W.mark s H A u)

variable [C.Tensor]

/-- Marker compatibility (additional clause to right action). -/
def MarkCompat (pool : Set ℕ) (D E : Finset ℕ → WallDom)
    (P : Finset ℕ → HMat ℕ → Prop) (Y : TensorWalls C) : Prop :=
  ∀ ⦃s t : Finset ℕ⦄ ⦃A B H u⦄,
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    P s H → u ∈ T.H H →
    (W.mul s t (A + H) B).comp (W.mark s H A u * (Y.X t B).id) =
      (W.mark (s ∪ t) H (A + B) u).comp (W.mul s t A B)

variable [C.Linear KB]

/-- Laws and compatibility, independent of cover or lex. -/
structure Laws (pool : Set ℕ) (D E : Finset ℕ → WallDom)
    (P : Finset ℕ → HMat ℕ → Prop) (Y : TensorWalls C) : Prop where
  action : W.toTensorWalls.RightAction pool D E Y
  compat : W.MarkCompat pool D E P Y
  laws {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Laws (D s)
  markLaws {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).MarkLaws (D s) (P s) (W.mark s)
  linear {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).MarkLinear (D s) (W.mark s)

/-- Laws and covers. -/
structure CoverLaws (pool : Set ℕ) (D E : Finset ℕ → WallDom)
    (P : Finset ℕ → HMat ℕ → Prop) (Y : TensorWalls C) : Prop
    extends W.Laws pool D E P Y where
  cover {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Cover (D s)
  markCover {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).MarkCover (D s) (P s) (W.mark s)

end Padded

end Conjectures.Bsd.SeedC06
