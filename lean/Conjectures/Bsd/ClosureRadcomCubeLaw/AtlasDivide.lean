import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat
import Conjectures.Bsd.ClosureRadcomCubeLaw.AgCore

/-!
Ported and adapted from openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0 License), OAI/NumberTheory/BSD/RADCOM/EC/*, adapted to
Conjectures.Bsd.SeedEcTower and toolchain v4.36.0.
-/

noncomputable section

section

/-! Basic subspaces and regularity of divisor sections. -/


namespace Conjectures.Bsd.SeedEcTower.AG
open CategoryTheory Space
variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A}

/-- A subspace is basic if the nonvanishing locus of a section of some line. -/
def Space.Subspace.Basic (U : X.Subspace) : Prop :=
  ∃ (L : Line X) (s : X.Fn) (hs : s ∈ L.sects), U = L.D hs

namespace Line
variable {s t : X.Fn}

lemma basic_D (L : Line X) (hs : s ∈ L.sects) : (L.D hs).Basic := ⟨L,s,hs,rfl⟩

variable {L M : Line X}

lemma D_mul (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    (L+M).D (mul_mem hs ht) = L.D hs ⊓ M.D ht := by
  apply Subspace.ext; intro _ _; rw [D_apply, Fn.mul_apply, IsUnit.mul_iff]; exact Iff.rfl

lemma D_pow (hs : s ∈ L.sects) {n : ℕ} (hn : n ≠ 0) :
    (n • L).D (pow_mem hs n) = L.D hs := by
  apply Subspace.ext; intro _ _; rw [D_apply, Fn.pow_apply, isUnit_pow_iff hn, D_apply]

lemma D_eq_top (hs : s ∈ L.sects) : L.D hs = ⊤ ↔ IsUnit s := by
  rw [eq_top_iff, Fn.isUnit_iff]
  exact ⟨fun h _ x => h x trivial,fun h _ x _ => h x⟩

lemma D_one : (0 : Line X).D one_mem = ⊤ := (D_eq_top _).2 isUnit_one

lemma pull_D (hs : s ∈ L.sects) (f : Y ⟶ X) :
    (L.D hs).pull f = (L.pull f).D (L.comap_mem f hs) := rfl

lemma base_D (hs : s ∈ L.sects) (φ : A →+* B) :
    (L.D hs).base φ = (L.base φ).D (L.extend_mem φ hs) := rfl

lemma pull_V (hs : s ∈ L.sects) (f : Y ⟶ X) :
    (L.V hs).pull f = (L.pull f).V (L.comap_mem f hs) := rfl

lemma base_V (hs : s ∈ L.sects) (φ : A →+* B) :
    (L.V hs).base φ = (L.base φ).V (L.extend_mem φ hs) := rfl

end Line
namespace Space.Subspace.Basic
variable {U V : X.Subspace}

lemma top : (⊤ : X.Subspace).Basic := ⟨_,_,Line.one_mem,Line.D_one.symm⟩

lemma inf (h : U.Basic) (k : V.Basic) : (U ⊓ V).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h; obtain ⟨_,_,ht,rfl⟩ := k
  exact ⟨_,_,_,(Line.D_mul hs ht).symm⟩

lemma pull (h : U.Basic) (f : Y ⟶ X) : (U.pull f).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h
  exact ⟨_,_,_,Line.pull_D hs f⟩

lemma base (h : U.Basic) (φ : A →+* B) : (U.base φ).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h
  exact ⟨_,_,_,Line.base_D hs φ⟩

lemma mapOne_iff (h : U.Basic) {R S : LR A} (f : R →ₐ[A] S) [IsLocalHom f] (x : X R) :
    U (X.mapOne f x) ↔ U x := by
  obtain ⟨_,_,hs,rfl⟩ := h
  rw [Line.D_apply, mapOne, Line.mem_sects_grid.mp hs, Grid.one_apply,
    IsUnit.mul_iff, and_iff_right (Units.isUnit _), isUnit_map_iff, Line.D_apply]

end Space.Subspace.Basic

namespace Space
variable {ι κ : Type}

/-- Pointwise-covering family of subspaces. -/
def Covers (T : ι → X.Subspace) : Prop := ∀ ⦃R⦄ (x : X R), ∃ i, T i x

variable {T : ι → X.Subspace}

namespace Covers
lemma pull (h : Covers T) (f : Y ⟶ X) : Covers (fun i => (T i).pull f) :=
  fun _ x => h (f x)
lemma base (h : Covers T) (φ : A →+* B) : Covers (fun i => (T i).base φ) :=
  fun R => @h (R.restrict φ)
lemma mono (h : Covers T) {S : κ → X.Subspace} (f : ι → κ) (k : ∀ i, T i ≤ S (f i)) :
    Covers S := by
  intro R x; obtain ⟨i, hi⟩ := h x; exact ⟨_, k i x hi⟩
lemma top [Nonempty ι] : Covers (fun _ : ι => (⊤ : X.Subspace)) :=
  fun _ _ => ⟨Classical.ofNonempty, trivial⟩
lemma inf (h : Covers T) {S : κ → X.Subspace} (k : Covers S) :
    Covers (fun p : ι × κ => T p.1 ⊓ S p.2) := by
  intro R x; obtain ⟨i, hi⟩ := h x; obtain ⟨j, hj⟩ := k x; exact ⟨(i,j), hi,hj⟩
end Covers

/-- Finite covering family by basic subspaces. -/
structure BasicCover (T : ι → X.Subspace) : Prop where
  finite : Finite ι
  basic i : (T i).Basic
  covers : Covers T

namespace BasicCover
lemma pull (h : BasicCover T) (f : Y ⟶ X) : BasicCover (fun i => (T i).pull f) :=
  ⟨h.finite, fun i => (h.basic i).pull f, h.covers.pull f⟩
lemma base (h : BasicCover T) (φ : A →+* B) : BasicCover (fun i => (T i).base φ) :=
  ⟨h.finite, fun i => (h.basic i).base φ, h.covers.base φ⟩
lemma top [Finite ι] [Nonempty ι] : BasicCover (fun _ : ι => (⊤ : X.Subspace)) :=
  ⟨inferInstance, fun _ => .top, .top⟩
lemma inf (h : BasicCover T) {S : κ → X.Subspace} (k : BasicCover S) :
    BasicCover (fun p : ι × κ => T p.1 ⊓ S p.2) :=
  have := h.finite
  have := k.finite
  ⟨inferInstance, fun _ => (h.basic _).inf (k.basic _), h.covers.inf k.covers⟩
end BasicCover

/-- Through every point there is a local germ where `s` evaluates to
a regular element. Used for effective Cartier divisor sections. -/
def Cartier (X : Space A) (s : X.Fn) : Prop :=
  ∀ ⦃R⦄ (x : X R), ∃ (S : LR A) (y : X S) (f : S →ₐ[A] R),
    IsLocalHom f ∧ X.mapOne f y = x ∧ IsRegular (s y)

namespace Cartier
variable {s t : X.Fn}

lemma of_isUnit (hs : IsUnit s) : X.Cartier s := fun R x =>
  ⟨R, x, .id _ _, ⟨fun _ => id⟩, mapOne_id _, ((Fn.isUnit_iff s).1 hs x).isRegular⟩

lemma one : X.Cartier 1 := of_isUnit isUnit_one

lemma pow (hs : X.Cartier s) (n : ℕ) : X.Cartier (s^n) := by
  intro R x
  obtain ⟨S, y, f, hf, rfl, hy⟩ := hs x
  exact ⟨S, y, f, hf, rfl, by rw [Fn.pow_apply]; exact hy.pow n⟩

lemma mul_unit (hs : X.Cartier s) (ht : IsUnit t) : X.Cartier (s*t) := by
  intro R x
  obtain ⟨S, y, f, hf, rfl, hy⟩ := hs x
  exact ⟨S, y, f, hf, rfl, hy.mul ((Fn.isUnit_iff t).1 ht y).isRegular⟩

lemma iso (hs : X.Cartier s) (e : Y ≅ X) : Y.Cartier (e.hom.comap s) := by
  intro R x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs (e.hom x)
  exact ⟨S, e.inv y, f, hf, by rw [← Hom.natural_one,he,inv_hom_apply],
    by rwa [Hom.comap_apply, hom_inv_apply]⟩

lemma restrict (hs : X.Cartier s) {U : X.Subspace} (h : U.Basic) :
    U.space.Cartier (U.ι.comap s) := by
  intro R x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs x.1
  exact ⟨S, ⟨y, (h.mapOne_iff f y).mp (he.symm ▸ x.2)⟩, f, hf, Subtype.ext he, hy⟩

lemma of_cover (h : Covers T) (hs : ∀ i, (T i).space.Cartier ((T i).ι.comap s)) :
    X.Cartier s := by
  intro R x
  obtain ⟨i, hx⟩ := h x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs i (R := R) ⟨x,hx⟩
  exact ⟨S, y.1, f, hf, congrArg Subtype.val he, hy⟩

end Cartier
end Space
end Conjectures.Bsd.SeedEcTower.AG

end


section

/-!
# Admissible spaces and ample covers

A space is admissible if it admits a finite cover by affine basic
(nonvanishing of a line section) subspaces. A line has the ample cover
property if there is such a cover using only sections of positive multiples
of that line.
-/


namespace Conjectures.Bsd.SeedEcTower.AG
open CategoryTheory Space
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {X Y : Space A}

namespace Space

namespace Subspace

/-- Map of a preimage to the original subspace. -/
def pullHom (U : X.Subspace) (f : Y ⟶ X) : (U.pull f).space ⟶ U.space :=
  U.lift ((U.pull f).ι ≫ f) (fun x => x.2)

@[simp] lemma pullHom_apply (U : X.Subspace) (f : Y ⟶ X) {R} (x : (U.pull f).space R) :
    U.pullHom f x = ⟨f x.1, x.2⟩ := rfl

def pullIso (U : X.Subspace) (e : Y ≅ X) : (U.pull e.hom).space ≅ U.space where
  hom := U.pullHom e.hom
  inv := (U.pull e.hom).lift (U.ι ≫ e.inv) (fun x => show U (e.hom (e.inv x.1)) by
    rw [hom_inv_apply]; exact x.2)
  hom_inv_id := Hom.ext _ _ (fun x => Subtype.ext (inv_hom_apply e x.1))
  inv_hom_id := Hom.ext _ _ (fun x => Subtype.ext (hom_inv_apply e x.1))

@[simp] lemma pullIso_hom (U : X.Subspace) (e : Y ≅ X) :
    (U.pullIso e).hom = U.pullHom e.hom := rfl

def isoOfEq (U V : X.Subspace) (h : U = V) : U.space ≅ V.space where
  hom := U.incl V h.le
  inv := V.incl U h.ge
  hom_inv_id := rfl
  inv_hom_id := rfl

def isoOfTop {U : X.Subspace} (h : U = ⊤) : U.space ≅ X where
  hom := U.ι
  inv := U.lift (𝟙 X) (fun _ => h.ge _ trivial)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma isoOfTop_hom {U : X.Subspace} (h : U = ⊤) :
    (isoOfTop h).hom = U.ι := rfl

def topIso (X : Space A) : (⊤ : X.Subspace).space ≅ X := isoOfTop rfl

def infIso (U V : X.Subspace) : (U ⊓ V).space ≅ (V.pull U.ι).space where
  hom := (V.pull U.ι).lift ((U ⊓ V).incl U inf_le_left) (fun x => x.2.2)
  inv := (U ⊓ V).lift ((V.pull U.ι).ι ≫ U.ι) (fun x => ⟨x.1.2, x.2⟩)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma infIso_hom_apply (U V : X.Subspace) {R} (x : (U ⊓ V).space R) :
    (U.infIso V).hom x = ⟨⟨x.1,x.2.1⟩,x.2.2⟩ := rfl

@[simp] lemma infIso_inv_apply (U V : X.Subspace) {R} (x : (V.pull U.ι).space R) :
    (U.infIso V).inv x = ⟨x.1.1,x.1.2,x.2⟩ := rfl

def swapIso (U V : X.Subspace) : (V.pull U.ι).space ≅ (U.pull V.ι).space :=
  (U.infIso V).symm ≪≫ isoOfEq _ _ (inf_comm ..) ≪≫ V.infIso U

/-- An affine-basic chart. -/
structure IsChart (U : X.Subspace) : Prop where
  basic : U.Basic
  affine : U.space.IsAffine

lemma IsChart.top (h : X.IsAffine) : (⊤ : X.Subspace).IsChart :=
  ⟨.top,h.of_iso (topIso X).symm⟩

end Subspace

variable {ι : Type}

/-- Finite cover by affine-basic charts. -/
structure Atlas (T : ι → X.Subspace) : Prop extends BasicCover T where
  affine i : (T i).space.IsAffine

/-- A space admitting an atlas. -/
class Admissible (X : Space A) : Prop where
  exists_atlas : ∃ (ι : Type) (T : ι → X.Subspace), Atlas T

variable {T : ι → X.Subspace}

lemma Atlas.chart (h : Atlas T) (i : ι) : (T i).IsChart :=
  ⟨h.basic i, h.affine i⟩

lemma Atlas.of_charts [Finite ι] (h : ∀ i, (T i).IsChart) (hc : Covers T) : Atlas T :=
  ⟨⟨inferInstance, fun i => (h i).basic, hc⟩, fun i => (h i).affine⟩

lemma Atlas.admissible (h : Atlas T) : X.Admissible := ⟨ι,T,h⟩

lemma Atlas.top [Finite ι] [Nonempty ι] (h : X.IsAffine) :
    Atlas (fun _ : ι => (⊤ : X.Subspace)) :=
  .of_charts (fun _ => .top h) .top

lemma IsAffine.admissible (h : X.IsAffine) : X.Admissible :=
  (Atlas.top (ι := Unit) h).admissible

instance instPtAdmissible : (pt A).Admissible := (IsAffine.pt A).admissible
instance instSpecAdmissible [Algebra A B] : (Spec A B).Admissible := (IsAffine.spec A B).admissible

variable {Y' : Space B} {φ : A →+* B}

/-- Preimage of every affine-basic chart is affine (thus an affine-basic chart). -/
def ChartAffine (f : Y' ⟶ X.base φ) : Prop :=
  ∀ ⦃U : X.Subspace⦄, U.IsChart → ((U.base φ).pull f).space.IsAffine

/-- Fixed-base version of `ChartAffine`. -/
def ChartAffine' (f : Y ⟶ X) : Prop :=
  ChartAffine (φ := RingHom.id A) f

lemma ChartAffine'.iff (f : Y ⟶ X) : ChartAffine' f ↔
    ∀ ⦃U : X.Subspace⦄, U.IsChart → (U.pull f).space.IsAffine := .rfl

lemma Subspace.IsChart.pre {U : X.Subspace} (h : U.IsChart) {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : ((U.base φ).pull f).IsChart :=
  ⟨(h.basic.base φ).pull f,hf h⟩

lemma Subspace.IsChart.pull {U : X.Subspace} (h : U.IsChart) {f : Y ⟶ X}
    (hf : ChartAffine' f) : (U.pull f).IsChart :=
  ⟨h.basic.pull f,hf h⟩

lemma Atlas.pre (h : Atlas T) {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : Atlas (fun i => ((T i).base φ).pull f) :=
  ⟨(h.toBasicCover.base φ).pull f, fun i => hf (h.chart i)⟩

lemma Atlas.pull (h : Atlas T) {f : Y ⟶ X}
    (hf : ChartAffine' f) : Atlas (fun i => (T i).pull f) :=
  h.pre hf

lemma ChartAffine.comp {f : Y' ⟶ X.base φ} {ψ : B →+* C} {Z : Space C}
    {g : Z ⟶ Y'.base ψ} (hf : ChartAffine f) (hg : ChartAffine g) :
    ChartAffine (φ := ψ.comp φ) (g ≫ f.base ψ) :=
  fun _ h => hg (h.pre hf)

lemma ChartAffine'.comp {f : Y ⟶ X} {Z : Space A}
    {g : Z ⟶ Y} (hf : ChartAffine' f) (hg : ChartAffine' g) :
    ChartAffine' (g ≫ f) :=
  fun _ h => hg (h.pull hf)

lemma ChartAffine'.iso (e : Y ≅ X) : ChartAffine' e.hom :=
  fun U h => h.affine.of_iso (U.pullIso e).symm

lemma ChartAffine'.id (X : Space A) : ChartAffine' (𝟙 X) := .iso (.refl _)

lemma ChartAffine.admissible [h : X.Admissible] {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : Y'.Admissible := by
  obtain ⟨_,_,hT⟩ := h.exists_atlas
  exact (hT.pre hf).admissible

lemma ChartAffine'.admissible [X.Admissible] {f : Y ⟶ X}
    (hf : ChartAffine' f) : Y.Admissible :=
  ChartAffine.admissible hf

lemma Admissible.of_iso [X.Admissible] (e : X ≅ Y) : Y.Admissible :=
  (ChartAffine'.iso e.symm).admissible

end Space

namespace Line

/-- A nonvanishing locus for a positive multiple. -/
def Opens (L : Line X) (U : X.Subspace) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (s : X.Fn) (hs : s ∈ (n • L).sects), U = (n • L).D hs

/-- There is an atlas by nonvanishing loci for positive multiples. -/
def AmpleCover (L : Line X) : Prop :=
  ∃ (ι : Type) (T : ι → X.Subspace), Atlas T ∧ ∀ i, L.Opens (T i)

variable {L : Line X} {U : X.Subspace}

lemma opens_D (L : Line X) {s : X.Fn} (hs : s ∈ L.sects) : L.Opens (L.D hs) :=
  ⟨1,one_pos,s,by rwa [one_smul],Subspace.ext (fun _ => .rfl)⟩

lemma Opens.top_zero : (0 : Line X).Opens ⊤ :=
  D_one (X := X) ▸ opens_D _ one_mem

lemma Opens.basic (h : L.Opens U) : U.Basic := by
  obtain ⟨_,_,_,hs,rfl⟩ := h; exact basic_D _ hs

lemma Opens.pull (h : L.Opens U) (f : Y ⟶ X) : (L.pull f).Opens (U.pull f) := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,f.comap s,by rw [← pull_nsmul]; exact comap_mem _ f hs,rfl⟩

lemma Opens.base (h : L.Opens U) (φ : A →+* B) : (L.base φ).Opens (U.base φ) := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,X.extend φ s,by rw [← base_nsmul]; exact extend_mem _ φ hs,rfl⟩

lemma Opens.nsmul (h : L.Opens U) {m : ℕ} (hm : 0 < m) : (m • L).Opens U := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,s ^ m,by rw [smul_comm]; exact pow_mem hs m, (D_pow hs hm.ne').symm⟩

lemma Opens.of_nsmul {m : ℕ} (h : (m • L).Opens U) (hm : 0 < m) : L.Opens U := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n*m,Nat.mul_pos hn hm,s,by rwa [mul_smul],rfl⟩

lemma Opens.add (h : L.Opens U) {M : Line X} {V : X.Subspace} (k : M.Opens V) :
    (L+M).Opens (U ⊓ V) := by
  obtain ⟨m,hm,s,hs,rfl⟩ := h; obtain ⟨n,hn,t,ht,rfl⟩ := k
  refine ⟨m*n,Nat.mul_pos hm hn,s^n*t^m,by
    rw [smul_add,mul_smul,mul_smul,smul_comm m n L]
    exact mul_mem (pow_mem hs n) (pow_mem ht m), ?_⟩
  rw [← D_pow hs hn.ne', ← D_pow ht hm.ne', ← D_mul]
  rfl

lemma Opens.inf (h : L.Opens U) {V : X.Subspace} (k : L.Opens V) : L.Opens (U ⊓ V) := by
  apply Opens.of_nsmul (m := 2) _ (by decide)
  rw [two_smul]
  exact h.add k

namespace AmpleCover

lemma admissible (h : L.AmpleCover) : X.Admissible := by
  obtain ⟨_,_,hT,_⟩ := h; exact hT.admissible

lemma mk {ι : Type} [Finite ι] (T : ι → X.Subspace) (h : Covers T)
    (ha : ∀ i, (T i).space.IsAffine) (ho : ∀ i, L.Opens (T i)) : L.AmpleCover :=
  ⟨ι,T,⟨⟨inferInstance, fun i => (ho i).basic,h⟩,ha⟩,ho⟩

lemma affine_zero (h : X.IsAffine) : (0 : Line X).AmpleCover :=
  ⟨Unit, _, Atlas.top h, fun _ => .top_zero⟩

lemma pre (h : L.AmpleCover) {Y' : Space B} {φ : A →+* B} {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : ((L.base φ).pull f).AmpleCover := by
  obtain ⟨_,_,hT,ho⟩ := h
  exact ⟨_,_,hT.pre hf, fun i => ((ho i).base φ).pull f⟩

lemma pull (h : L.AmpleCover) {f : Y ⟶ X}
    (hf : ChartAffine' f) : (L.pull f).AmpleCover :=
  by exact h.pre (φ := RingHom.id A) (f := f) hf

lemma mono (h : L.AmpleCover) {M : Line X}
    (k : ∀ U, L.Opens U → M.Opens U) : M.AmpleCover := by
  obtain ⟨_,_,hT,ho⟩ := h; exact ⟨_,_,hT, fun i => k _ (ho i)⟩

lemma nsmul (h : L.AmpleCover) {m : ℕ} (hm : 0 < m) : (m • L).AmpleCover :=
  h.mono fun _ k => k.nsmul hm

lemma of_nsmul {m : ℕ} (h : (m • L).AmpleCover) (hm : 0 < m) : L.AmpleCover :=
  h.mono fun _ k => k.of_nsmul hm

end AmpleCover
end Line
end Conjectures.Bsd.SeedEcTower.AG

end


section

/-! # Admissibility under base change and products -/


namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Space

lemma ChartAffine.base (X : Space A) (φ : A →+* B) : ChartAffine (𝟙 (X.base φ)) :=
  fun _ h => h.affine.base φ

lemma Subspace.IsChart.base {U : X.Subspace} (h : U.IsChart) (φ : A →+* B) :
    (U.base φ).IsChart :=
  ⟨h.basic.base φ, h.affine.base φ⟩

lemma Atlas.base {T : ι → X.Subspace} (h : Atlas T) (φ : A →+* B) :
    Atlas (fun i => (T i).base φ) :=
  h.pre (ChartAffine.base X φ)

instance Admissible.base [X.Admissible] (φ : A →+* B) :
    (X.base φ).Admissible :=
  (ChartAffine.base X φ).admissible

namespace Subspace

def box (U : X.Subspace) (V : Y.Subspace) : (X.prod Y).Subspace :=
  U.pull (fst X Y) ⊓ V.pull (snd X Y)

@[simp] lemma box_apply (U : X.Subspace) (V : Y.Subspace) {R} (z : X.prod Y R) :
    box U V z ↔ U z.1 ∧ V z.2 := Iff.rfl

def boxIso (U : X.Subspace) (V : Y.Subspace) : U.space.prod V.space ≅ (U.box V).space where
  hom := (U.box V).lift (U.ι.prod V.ι) (fun z => ⟨z.1.2,z.2.2⟩)
  inv := (U.lift ((U.box V).ι ≫ fst _ _) (fun z => z.2.1)).pair
    (V.lift ((U.box V).ι ≫ snd _ _) (fun z => z.2.2))
  hom_inv_id := rfl
  inv_hom_id := rfl

def prodLeftIso (U : X.Subspace) (Y : Space A) :
    U.space.prod Y ≅ (U.pull (fst X Y)).space where
  hom := (U.pull (fst X Y)).lift (U.ι.prod (𝟙 Y)) (fun z => z.1.2)
  inv := (U.pullHom (fst X Y)).pair ((U.pull (fst X Y)).ι ≫ snd X Y)
  hom_inv_id := rfl
  inv_hom_id := rfl

def prodRightIso (X : Space A) (V : Y.Subspace) :
    X.prod V.space ≅ (V.pull (snd X Y)).space where
  hom := (V.pull (snd X Y)).lift (Hom.prod (𝟙 X) V.ι) (fun z => z.2.2)
  inv := ((V.pull (snd X Y)).ι ≫ fst X Y).pair (V.pullHom (snd X Y))
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma Basic.box {U : X.Subspace} {V : Y.Subspace} (h : U.Basic) (k : V.Basic) :
    (U.box V).Basic :=
  (h.pull _).inf (k.pull _)

lemma IsChart.box {U : X.Subspace} {V : Y.Subspace} (h : U.IsChart) (k : V.IsChart) :
    (U.box V).IsChart :=
  ⟨h.basic.box k.basic,(h.affine.prod k.affine).of_iso (boxIso _ _)⟩
end Subspace

lemma Atlas.box {S : ι → X.Subspace} {T : κ → Y.Subspace} (h : Atlas S) (k : Atlas T) :
    Atlas (fun ij : ι × κ => (S ij.1).box (T ij.2)) :=
  ⟨(h.toBasicCover.pull _).inf (k.toBasicCover.pull _),
    fun _ => ((h.chart _).box (k.chart _)).affine⟩

lemma ChartAffine'.fst (X : Space A) (h : Y.IsAffine) : ChartAffine' (fst X Y) :=
  fun U hU => (hU.affine.prod h).of_iso (U.prodLeftIso Y)

lemma ChartAffine'.snd (h : X.IsAffine) (Y : Space A) : ChartAffine' (snd X Y) :=
  fun V hV => (h.prod hV.affine).of_iso (V.prodRightIso X)

instance Admissible.prod [h : X.Admissible] [k : Y.Admissible] : (X.prod Y).Admissible := by
  obtain ⟨_,_,hs⟩ := h.exists_atlas
  obtain ⟨_,_,ht⟩ := k.exists_atlas
  exact (hs.box ht).admissible

instance Admissible.pi [Finite ι] (F : ι → Space A) [h : ∀ i, (F i).Admissible] :
    (Space.pi F).Admissible := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have := @ih (fun i => F (e i)) (fun i => h (e i))
    exact of_iso (piIndexIso e F).symm
  | h_empty => exact of_iso (piEmptyIso F).symm
  | h_option ih =>
    have := @ih (fun i => F (some i)) (fun i => h (some i))
    exact of_iso (piOptionIso F).symm

end Space

namespace Line

lemma AmpleCover.base {L : Line X} (h : L.AmpleCover) (φ : A →+* B) :
    (L.base φ).AmpleCover := by
  obtain ⟨_,_,hs,ht⟩ := h
  exact ⟨_,_,hs.base φ,fun i => (ht i).base φ⟩

lemma AmpleCover.extProd {L : Line X} {M : Line Y} (h : L.AmpleCover) (k : M.AmpleCover) :
    (L.pull (fst X Y) + M.pull (snd X Y)).AmpleCover := by
  obtain ⟨_,_,hs,hs'⟩ := h
  obtain ⟨_,_,ht,ht'⟩ := k
  exact ⟨_,_,hs.box ht, fun _ => ((hs' _).pull _).add ((ht' _).pull _)⟩

end Line
end Conjectures.Bsd.SeedEcTower.AG

end


section

/-!
# Common generizations of points
-/

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory IsLocalRing

variable {A : Type} [CommRing A] {X : Space A} {R S T : LR A}

/-- A point receives a generic generization through which all local lifts
factor. (The chosen arrow to `x` need not be local.) -/
theorem generic_lift [X.Admissible] (x : X R) :
    ∃ S, ∃ z : X S, ∃ f : S →ₐ[A] R, X.mapOne f z = x ∧
      ∀ T (y : X T) (g : T →ₐ[A] R), IsLocalHom g → X.mapOne g y = x →
        ∃ h : S →ₐ[A] T, X.mapOne h z = y ∧ g.comp h = f := by
  obtain ⟨ι,U,hU⟩ := Admissible.exists_atlas (X := X)
  obtain ⟨i,hi⟩ := hU.covers x
  obtain ⟨B,_,_,⟨e⟩⟩ := hU.affine i
  let x' : Spec A B R := e.hom ⟨x,hi⟩
  let p := (maximalIdeal R).comap x'
  have hu (d : p.primeCompl) : IsUnit (x' d) := notMem_maximalIdeal.mp d.property
  obtain ⟨f,hf⟩ := Spec.exists_germ p x' hu
  let j := e.inv ≫ (U i).ι
  refine ⟨_, j (Spec.germ A p), f, ?_, ?_⟩
  · rw [← j.natural_one, hf]
    exact congrArg Subtype.val (inv_hom_apply e ⟨x,hi⟩)
  intro T y g hg he
  have hy := ((hU.basic i).mapOne_iff g y).mp (by rw [he]; exact hi)
  let y' := e.hom (R := T) ⟨y,hy⟩
  have eq : (Spec A B).mapOne g y' = x' :=
    (e.hom.natural_one g ⟨y,hy⟩).symm.trans
      (congrArg (fun t : (U i).space R => e.hom t)
        (show (U i).space.mapOne g ⟨y,hy⟩ = ⟨x,hi⟩ from Subtype.ext he))
  obtain ⟨h,hh⟩ := Spec.exists_germ p y' fun d => (isUnit_map_iff g _).mp (by
    change IsUnit (((Spec A B).mapOne g y') d)
    rw [eq]; apply hu)
  refine ⟨h, ?_, ?_⟩
  · rw [← j.natural_one, hh]
    exact congrArg Subtype.val (inv_hom_apply e ⟨y,hy⟩)
  · exact IsLocalization.algHom_ext (L := Localization.AtPrime p) p.primeCompl
      (show (Spec A B).mapOne g ((Spec A B).mapOne h (Spec.germ A p)) =
        (Spec A B).mapOne f (Spec.germ A p) by rw [hh, eq, hf])


variable {ι : Type} {U : ι → LR A}

theorem factor_regular (g : Grid U S) :
    ∃ (T : LR A) (k : Grid U T) (f : T →ₐ[A] S),
      IsLocalHom f ∧ f.comp k = g ∧
      ∀ z : ∀ i, U i, (∀ i, IsRegular (z i)) → IsRegular (k z) := by
  let D := ∀ i, U i
  let p := (maximalIdeal S).comap g
  have hu (x : p.primeCompl) : IsUnit (g x) := notMem_maximalIdeal.mp x.property
  obtain ⟨f,he⟩ := Spec.exists_germ p (show Spec A D S from g) hu
  let L := Localization.AtPrime p
  refine ⟨_, Spec.germ A p, f, ?_, he, ?_⟩
  · constructor
    intro x hx
    have he' (a : D) : f (algebraMap D L a) = g a := DFunLike.congr_fun he a
    obtain ⟨⟨y,d⟩,hd⟩ := IsLocalization.surj p.primeCompl (S := L) x
    change x * algebraMap D L d = algebraMap D L y at hd
    have hh : IsUnit (g y) := by
      rw [← he', ← hd, map_mul, he']
      exact hx.mul (hu d)
    have hy := (IsLocalization.AtPrime.isUnit_to_map_iff L p y).mpr
      (notMem_maximalIdeal.mpr hh)
    rw [← hd] at hy
    exact isUnit_of_mul_isUnit_left hy
  · intro z hz
    have hr : IsRegular z := ⟨fun _ _ h => funext (fun i => (hz i).1 (congrFun h i)),
      fun _ _ h => funext (fun i => (hz i).2 (congrFun h i))⟩
    rw [isRegular_iff_mem_nonZeroDivisors] at hr ⊢
    exact IsLocalization.nonZeroDivisors_le_comap p.primeCompl L hr

variable {Y : Space A} {L : Line X} {s : X.Fn}

/-- A total relation, single-valued whenever a Cartier section is regular,
has a global solution. -/
theorem Cartier.solve [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (Z : (X.prod Y).Subspace) (he : ∀ R (x : X R), ∃ y, Z (x,y))
    (hu : ∀ R (x : X R) {y y'}, IsRegular (s x) → Z (x,y) → Z (x,y') → y = y') :
    ∃ f : X ⟶ Y, ∀ R (x : X R), Z (x, f x) := by
  have mapOne {R S : LR A} {x : X R} {y} (h : Z (x,y)) (g : R →ₐ[A] S) :
      Z (X.mapOne g x, Y.mapOne g y) :=
    Z.map_mem (.one g) fun _ => h
  have key (R) (x : X R) : ∃ y, Z (x,y) ∧
      ∀ T (x' : X T) (f : T →ₐ[A] R) y',
      IsLocalHom f → X.mapOne f x' = x → IsRegular (s x') → Z (x',y') →
        Y.mapOne f y' = y := by
    obtain ⟨S,z,g,rfl,hg⟩ := generic_lift x
    obtain ⟨w,hw⟩ := he S z
    refine ⟨_,mapOne hw g, ?_⟩
    intro T x' f y' hf he' hr hy'
    obtain ⟨h,rfl,eq⟩ := hg T x' f hf he'
    rw [hu T _ hr hy' (mapOne hw h), ← mapOne_comp, eq]
  choose f hf hkey using key
  refine ⟨⟨fun {R} => f R, ?_⟩, hf⟩
  intro ι R S g x
  choose U z p hp he hr using fun i => hc (x i)
  let y := fun i => f (U i) (z i)
  obtain ⟨T,k,q,hq,hk,hkr⟩ := factor_regular (g.preOne p)
  have reg : IsRegular (s (X.map k z)) := by
    rw [Line.mem_sects_grid.mp hs]
    exact (Units.isUnit _).isRegular.mul (hkr _ hr)
  have hz : X.mapOne q (X.map k z) = X.map g x := by
    rw [← map_post, hk, map_preOne, funext he]
  have hy : Z (X.map k z, Y.map k y) :=
    Z.map_mem k (x := fun i => (z i,y i)) (fun i => hf _ _)
  rw [← hkey S _ T _ _ _ hq hz reg hy, ← map_post, hk, map_preOne]
  refine congrArg (Y.map g) (funext fun i => ?_)
  exact hkey _ _ _ _ _ _ (hp i) (he i) (hr i) (hf _ _)

end Conjectures.Bsd.SeedEcTower.AG.Space

end


section

/-!
# Division by Cartier sections

Elementary `H⁰` exactness at the first two terms for restriction to a
Cartier divisor, independent of higher cohomology.
-/

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A : Type} [CommRing A] {X : Space A} {L M : Line X} {s t : X.Fn}
variable {m : Type} [Fintype m] [DecidableEq m]
  {V : Bundle X m} {b : Matrix m Unit X.Fn}

private def total (V : Bundle X m) : Space A where
  pts R := X R × Matrix m Unit R
  map g x :=
    let z := fun i => (x i).1
    (X.map g z, V.act ⟨g,z⟩ * g.mat (fun i => (x i).2))
  map_proj R i x := Prod.ext (map_proj ..) (by
    dsimp
    have := V.proj R i (fun i => (x i).1)
    rw [this, Matrix.one_mul]
    rfl)
  map_thenMap f g x := Prod.ext (map_thenMap ..) (by
    dsimp
    rw [V.comp, Matrix.mul_assoc, g.mat_mul]
    rfl)

private def divRel (hs : s ∈ L.sects) (hb : b ∈ (V.twist L).sects) :
    (X.prod (total V)).Subspace where
  mem p := p.1 = p.2.1 ∧ s p.1 • p.2.2 = b.map (Fn.eval p.1)
  map_mem := by
    intro ι R S g p h
    let x := fun i => (p i).1
    let y := fun i => (p i).2.2
    have e : x = fun i => (p i).2.1 := funext fun i => (h i).1
    refine ⟨congrArg _ e, ?_⟩
    change s (X.map g x) • (V.act ⟨g,_⟩ * g.mat y) = b.map (Fn.eval (X.map g x))
    have hh : b.map (Fn.eval (X.map g x)) =
        (V.twist L).act ⟨g,x⟩ * g.mat (fun i => s (x i) • y i) := by
      have eq : (fun i => s (x i) • y i) = (fun i => b.map (Fn.eval (x i))) :=
        funext fun i => (h i).2
      rw [eq]
      exact Bundle.mem_sects.mp hb ⟨g,x⟩
    rw [hh, ← e, g.mat_smul, Bundle.twist_act, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Line.mem_sects_grid.mp hs]

private theorem exists_at (hs : s ∈ L.sects) (hb : b ∈ V.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0)
    {R} (x : X R) :
    ∃ y : Matrix m Unit R, s x • y = b.map (Fn.eval x) := by
  have h (S : LR A) (f : R →ₐ[A] S) (hf : f (s x) = 0) :
      (b.map (Fn.eval x)).map f = 0 := by
    have e := hz (X.mapOne f x) (by rw [L.map_sect_one hs, hf, mul_zero])
    rw [V.map_sect_one hb] at e
    replace e := congrArg ((↑(V.unit (.one f x)).unit⁻¹ : Matrix m m S) * ·) e
    rwa [← Matrix.mul_assoc, (V.unit _).val_inv_mul, Matrix.one_mul,
      Matrix.mul_zero] at e
  have hd (i j) : s x ∣ b i j x := by
    let I := Ideal.span {s x}
    refine Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ?_)
    apply Spec.coord_injective A _
    refine Fn.ext _ _ fun {S} y => ?_
    rw [Spec.coord_apply, Spec.coord_apply, map_zero]
    let f : R →ₐ[A] S := y.comp (Ideal.Quotient.mkₐ A I)
    have hf : f (s x) = 0 := by
      change y (Ideal.Quotient.mk I (s x)) = _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    exact Matrix.ext_iff.mpr (h S f hf) i j
  choose y hy using hd
  exact ⟨Matrix.of y, Matrix.ext fun i j => (hy i j).symm⟩


namespace Space.Cartier

theorem divide_twist [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (hb : b ∈ (V.twist L).sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0) :
    ∃ a ∈ V.sects, s • a = b := by
  have he : ∀ R (x : X R), ∃ y, divRel hs hb (x,y) := by
    intro R x
    obtain ⟨y,e⟩ := exists_at hs hb hz x
    exact ⟨(x,y),rfl,e⟩
  obtain ⟨f,hf⟩ := hc.solve hs (divRel hs hb) he (by
    intro R x y z hr hy hz
    refine Prod.ext (hy.1.symm.trans hz.1) (Matrix.ext fun i j => hr.1 ?_)
    exact Matrix.ext_iff.mpr (hy.2.trans hz.2.symm) i j)
  refine ⟨Mat.fn (fun x => (f x).2), Bundle.mem_sects.mpr ?_, ?_⟩
  · rintro S ⟨g,x⟩
    change (f (X.map g x)).2 = V.act ⟨g,x⟩ * g.mat (fun i => (f (x i)).2)
    rw [f.natural]
    have e : V.act ⟨g,x⟩ = V.act ⟨g,fun i => (f (x i)).1⟩ :=
      congrArg (fun z => V.act ⟨g,z⟩) (funext fun _ => (hf _ _).1)
    rw [e]
    rfl
  · exact Mat.fn_ext fun x => (hf _ x).2

theorem divide_sect [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (hb : b ∈ V.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0) :
    ∃ a ∈ (V.twist (-L)).sects, s • a = b :=
  hc.divide_twist hs (by rw [Bundle.twist_twist, neg_add_cancel, Bundle.twist_zero]; exact hb) hz

theorem cancel_sect (hc : X.Cartier s) (hb : b ∈ V.sects)
    (h : s • b = 0) : b = 0 := by
  apply Mat.fn_ext
  intro R x
  obtain ⟨S,y,f,_,rfl,hr⟩ := hc x
  have hz : b.map (Fn.eval y) = 0 := by
    ext i j
    apply hr.1
    simp only [Matrix.zero_apply, mul_zero]
    exact congrArg (fun u : X.Fn => u y) (Matrix.ext_iff.mpr h i j)
  rw [V.map_sect_one hb, hz, Mat.map_zero, Matrix.mul_zero, Mat.map_zero]

theorem divide_line [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (ht : t ∈ M.sects) (hz : ∀ {R} (x : X R), s x = 0 → t x = 0) :
    ∃ u ∈ (M - L).sects, s * u = t := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects :=
    (M.mem_bundle_sects).mpr ht
  obtain ⟨a,ha,e⟩ := hc.divide_sect hs hb (fun x h => Matrix.ext fun _ _ => hz x h)
  rw [Line.twist_bundle, add_comm, ← sub_eq_add_neg, Line.mem_bundle_sects] at ha
  exact ⟨_,ha,Matrix.ext_iff.mpr e () ()⟩

theorem cancel_line (hc : X.Cartier s) (ht : t ∈ M.sects)
    (h : s * t = 0) : t = 0 := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects :=
    (M.mem_bundle_sects).mpr ht
  exact Matrix.ext_iff.mpr (hc.cancel_sect hb (Matrix.ext fun _ _ => h)) () ()

end Space.Cartier

end Conjectures.Bsd.SeedEcTower.AG

end
