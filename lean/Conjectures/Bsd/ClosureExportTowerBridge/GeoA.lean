import Mathlib
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Goldbach.BsdClosureExportTowerV2

noncomputable section

open scoped Quaternion

theorem root_map_zero {M N F : Type*} [Zero M] [Zero N] [FunLike F M N] [ZeroHomClass F M N]
    (f : F) : f 0 = 0 := map_zero f
theorem root_map_add {M N F : Type*} [Add M] [Add N] [FunLike F M N] [AddHomClass F M N]
    (f : F) (x y : M) : f (x + y) = f x + f y := map_add f x y
theorem root_map_neg {G H F : Type*} [FunLike F G H] [AddGroup G] [SubtractionMonoid H] [AddMonoidHomClass F G H]
    (f : F) (a : G) : f (-a) = -f a := map_neg f a
theorem root_map_sub {G H F : Type*} [FunLike F G H] [AddGroup G] [SubtractionMonoid H] [AddMonoidHomClass F G H]
    (f : F) (a b : G) : f (a - b) = f a - f b := map_sub f a b
theorem root_map_nsmul {G H F : Type*} [FunLike F G H] [AddMonoid G] [AddMonoid H] [AddMonoidHomClass F G H]
    (f : F) (n : ℕ) (a : G) : f (n • a) = n • f a := map_nsmul f n a
theorem root_map_zsmul {G H F : Type*} [FunLike F G H] [AddGroup G] [SubtractionMonoid H] [AddMonoidHomClass F G H]
    (f : F) (n : ℤ) (g : G) : f (n • g) = n • f g := map_zsmul f n g
theorem root_map_sum {ι M N G : Type*} [AddCommMonoid M] [AddCommMonoid N] [FunLike G M N] [AddMonoidHomClass G M N]
    (g : G) (f : ι → M) (s : Finset ι) : g (∑ x ∈ s, f x) = ∑ x ∈ s, g (f x) := map_sum g f s
theorem root_map_mul {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]
    (f : F) (x y : M) : f (x * y) = f x * f y := map_mul f x y
theorem root_mul_comm {α : Type*} [CommSemigroup α] (a b : α) : a * b = b * a := mul_comm a b
theorem root_mul_assoc {α : Type*} [Semigroup α] (a b c : α) : a * b * c = a * (b * c) := mul_assoc a b c

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {R S : Type*} [CommRing R] [CommRing S]
variable {F L : Type*} [Field F] [Field L]
variable (E : Curve)

abbrev weier (E : Curve) (R : Type*) [CommRing R] := Conjectures.Bsd.SeedEC.Curve.weier E R
abbrev integral (E : Curve) := Conjectures.Bsd.SeedEC.Curve.integral E
abbrev Point (E : Curve) (F : Type*) [Field F] := Conjectures.Bsd.SeedEC.Curve.Point E F

instance [h : E.Smooth R] : (Conjectures.Bsd.SeedEC.Curve.weier E R).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Conjectures.Bsd.SeedEC.Curve.weier, WeierstrassCurve.map_Δ,
    Conjectures.Bsd.SeedEC.Curve.integral_delta,
    map_mul, map_neg, map_ofNat, show (16:R) = 2^4 by norm_num]
  exact (h.two.pow _).neg.mul h.discr

theorem smooth_map (f : R →+* S) [h : E.Smooth R] : E.Smooth S where
  two := by simpa only [map_ofNat] using h.two.map f
  three := by simpa only [map_ofNat] using h.three.map f
  discr := by simpa only [map_intCast] using h.discr.map f

instance [CharZero F] : E.Smooth F where
  two := isUnit_iff_ne_zero.mpr (by norm_num)
  three := isUnit_iff_ne_zero.mpr (by norm_num)
  discr := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr E.disc)

 

def On (x y : R) : Prop := y ^ 2 = x ^ 3 + E.a * x + E.b

theorem equation_iff (x y : R) : (E.weier R).toAffine.Equation x y ↔ E.On x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [On, weier, Conjectures.Bsd.SeedEC.Curve.weier, integral, Conjectures.Bsd.SeedEC.Curve.integral, WeierstrassCurve.toAffine]

 
def affine [E.Smooth F] (x y : F) (h : E.On x y) : E.Point F :=
  WeierstrassCurve.Affine.Point.mk ((E.equation_iff x y).mpr h)

@[simp]
theorem affine_ne_zero [E.Smooth F] (x y : F) (h : E.On x y) :
    E.affine x y h ≠ 0 := nofun

theorem cases [E.Smooth F] {motive : E.Point F → Prop}
    (zero : motive 0)
    (affine : ∀ x y h, motive (E.affine x y h))
    (P : E.Point F) : motive P := by
  cases P with
  | zero => exact zero
  | some x y h => exact affine x y ((E.equation_iff _ _).mp h.1)

def map (f : F →+* L) : E.Point F →+ E.Point L := by
  classical
  exact WeierstrassCurve.Affine.Point.map (W' := E.integral.toAffine) f.toIntAlgHom

theorem map_injective (f : F →+* L) : Function.Injective (E.map f) := by
  classical
  exact WeierstrassCurve.Affine.Point.map_injective (W' := E.integral.toAffine) f.toIntAlgHom

@[simp]
theorem map_eq_zero (f : F →+* L) (P : E.Point F) : E.map f P = 0 ↔ P = 0 := by
  rw [← map_zero (E.map f), (E.map_injective f).eq_iff]

@[simp]
theorem map_id (P : E.Point F) : E.map (RingHom.id F) P = P := by
  cases P <;> rfl

theorem map_map {M : Type*} [Field M] (f : F →+* L) (g : L →+* M) (P : E.Point F) :
    E.map g (E.map f P) = E.map (g.comp f) P := by
  cases P <;> rfl

variable {E}

namespace Point

def x : E.Point F → F
  | .zero => 0
  | .some x _ _ => x

def y : E.Point F → F
  | .zero => 0
  | .some _ y _ => y

theorem on {P : E.Point F} (h : P ≠ 0) : E.On P.x P.y := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hn => exact (E.equation_iff _ _).mp hn.1

@[simp] theorem x_zero : (0 : E.Point F).x = 0 := rfl
@[simp] theorem y_zero : (0 : E.Point F).y = 0 := rfl

@[simp] theorem x_affine [E.Smooth F] (x y : F) (h : E.On x y) : (E.affine x y h).x = x := rfl
@[simp] theorem y_affine [E.Smooth F] (x y : F) (h : E.On x y) : (E.affine x y h).y = y := rfl

theorem affine_xy [E.Smooth F] {P : E.Point F} (h : P ≠ 0) :
    E.affine P.x P.y (on h) = P := by
  cases P
  · exact (h rfl).elim
  · rfl

theorem ext {P Q : E.Point F} (h : P = 0 ↔ Q = 0) (hx : P.x = Q.x) (hy : P.y = Q.y) :
    P = Q := by
  cases P with
  | zero => exact (h.mp rfl).symm
  | some x y _ =>
    cases Q with
    | zero => exact h.mpr rfl
    | some u v _ =>
      obtain rfl : x = u := hx
      obtain rfl : y = v := hy
      rfl

@[simp] theorem x_map (f : F →+* L) (P : E.Point F) : (E.map f P).x = f P.x := by
  cases P
  · exact (map_zero f).symm
  · rfl

@[simp] theorem y_map (f : F →+* L) (P : E.Point F) : (E.map f P).y = f P.y := by
  cases P
  · exact (map_zero f).symm
  · rfl

@[simp] theorem x_neg (P : E.Point F) : (-P).x = P.x := by cases P <;> rfl

@[simp] theorem y_neg (P : E.Point F) : (-P).y = -P.y := by
  cases P with
  | zero => exact neg_zero.symm
  | some x y _ =>
    change (E.weier F).toAffine.negY x y = -y
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, weier, Conjectures.Bsd.SeedEC.Curve.weier, integral, Conjectures.Bsd.SeedEC.Curve.integral]

end Point

end Conjectures.Bsd.SeedEcTower.Curve

namespace Conjectures.Bsd.SeedEcTower

lemma Curve.smooth_aux (E : Curve) {R : Type*} [CommRing R] [h : E.Smooth R] :
    Curve.aux.Smooth R where
  two := h.two
  three := h.three
  discr := by
    rw [show 4 * Curve.aux.a ^ 3 + 27 * Curve.aux.b ^ 2 = -(2^2) by decide]
    rw [Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
    exact (h.two.pow _).neg

instance Color.smooth_curve (c : Color) (E : Curve) {R : Type*} [CommRing R] [h : E.Smooth R] :
    (c.curve E).Smooth R := by
  cases c
  · exact h
  · exact Curve.smooth_aux E

end Conjectures.Bsd.SeedEcTower

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

 

structure LR (A : Type) [CommRing A] where
  carrier : Type
  [ring : CommRing carrier]
  [loc : IsLocalRing carrier]
  [alg : Algebra A carrier]

namespace LR

instance : CoeSort (LR A) Type := ⟨carrier⟩
instance (R : LR A) : CommRing R := R.ring
instance (R : LR A) : IsLocalRing R := R.loc
instance (R : LR A) : Algebra A R := R.alg

abbrev of (A R : Type) [CommRing A] [CommRing R] [IsLocalRing R] [Algebra A R] : LR A :=
  ⟨R⟩

 

def restrict (R : LR B) (f : A →+* B) : LR A where
  carrier := R
  alg := {
    smul := fun a => (f a • ·)
    algebraMap := (algebraMap B R).comp f
    commutes' := fun a x => Algebra.commutes (f a) x
    smul_def' := fun a x => Algebra.smul_def (f a) x
  }

end LR

 

abbrev Grid {ι : Type} (R : ι → LR A) (S : LR A) := ((i : ι) → R i) →ₐ[A] S

namespace Grid

variable {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}

def proj (R : ι → LR A) (i : ι) : Grid R (R i) := Pi.evalAlgHom _ _ i

def thenMap (f : ∀ j, Grid R (S j)) (g : Grid S T) : Grid R T :=
  g.comp (AlgHom.pi f)

def one {R : LR A} (f : R →ₐ[A] T) : Grid (fun _ : Unit => R) T :=
  f.comp (proj (fun _ : Unit => R) ())

@[simp] lemma one_apply {R : LR A} (f : R →ₐ[A] T) (x : Unit → R) :
    one f x = f (x ()) := rfl

def restrict {R : ι → LR B} {S : LR B} (f : Grid R S) (φ : A →+* B) :
    Grid (fun i => (R i).restrict φ) (S.restrict φ) :=
  ⟨f.toRingHom, fun a => f.commutes (φ a)⟩

end Grid

 

structure Space (A : Type) [CommRing A] where
  pts (R : LR A) : Type
  map {ι : Type} {R : ι → LR A} {S : LR A} :
    Grid R S → (∀ i, pts (R i)) → pts S
  map_proj {ι : Type} (R : ι → LR A) (i : ι) (x : ∀ i, pts (R i)) :
    map (.proj R i) x = x i
  map_thenMap {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x : ∀ i, pts (R i)) :
    map (.thenMap f g) x = map g fun j => map (f j) x

namespace Space

instance : CoeFun (Space A) (fun _ => LR A → Type) := ⟨pts⟩

@[simp] theorem map_proj_simp {X : Space A} {ι : Type} (R : ι → LR A) (i : ι) (x : ∀ i, X (R i)) :
    X.map (.proj R i) x = x i := X.map_proj R i x

@[simp] theorem map_thenMap_simp {X : Space A} {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x : ∀ i, X (R i)) :
    X.map (.thenMap f g) x = X.map g (fun j => X.map (f j) x) := X.map_thenMap f g x

variable {X Y Z : Space A}

def mapOne (X : Space A) {R S : LR A} (f : R →ₐ[A] S) (x : X R) : X S :=
  X.map (.one f) fun _ => x

@[simp] lemma mapOne_id {R : LR A} (x : X R) : X.mapOne (.id A R) x = x :=
  X.map_proj (fun _ : Unit => R) () (fun _ => x)

 

structure Hom (X Y : Space A) where
  app {R : LR A} : X R → Y R
  natural {ι : Type} {R : ι → LR A} {S} (f : Grid R S) (x) : app (X.map f x) = Y.map f fun i => app (x i)

instance : Category (Space A) where
  Hom := Hom
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.app (f.app x), fun _ _ => by rw [f.natural, g.natural]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : CoeFun (X ⟶ Y) (fun _ => ∀ {R}, X R → Y R) := ⟨Hom.app⟩

lemma Hom.ext (f g : X ⟶ Y) (h : ∀ {R} (x : X R), f x = g x) : f = g := by
  change Hom X Y at f g
  cases f; cases g
  congr
  funext
  exact h _

@[simp] lemma Hom.natural_one (f : X ⟶ Y) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    f (X.mapOne φ x) = Y.mapOne φ (f x) := f.natural (.one φ) (fun _ => x)

@[simp] lemma id_apply {R} (x : X R) : (𝟙 X) x = x := rfl

@[simp] lemma comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) {R} (x : X R) :
    (f ≫ g) x = g (f x) := rfl

@[simp] lemma inv_hom_apply (e : X ≅ Y) {R} (x : X R) : e.inv (e.hom x) = x := by
  rw [← comp_apply, e.hom_inv_id, id_apply]

@[simp] lemma hom_inv_apply (e : X ≅ Y) {R} (x : Y R) : e.hom (e.inv x) = x := by
  rw [← comp_apply, e.inv_hom_id, id_apply]

section

variable (pts : LR B → Type)
  (map : ∀ {ι : Type} {R : ι → LR B} {S : LR B},
    Grid R S → (∀ i, pts (R i)) → pts S)

def ProjLaw : Prop := ∀ {ι : Type} (R : ι → LR B) (i : ι) (x : ∀ i, pts (R i)),
    map (.proj R i) x = x i

def CompLaw : Prop := ∀ {ι κ : Type} {R : ι → LR B} {S : κ → LR B} {T : LR B}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x : ∀ i, pts (R i)),
    map (.thenMap f g) x = map g fun j => map (f j) x

 

abbrev mkFast (h : ProjLaw pts map) (k : CompLaw pts map) : Space B :=
  @Space.mk _ _ pts @map (@id (ProjLaw pts map) @h) (@id (CompLaw pts map) @k)

end

 

def base (X : Space A) (φ : A →+* B) : Space B :=
  mkFast (fun R => X (R.restrict φ)) (fun f => X.map (f.restrict φ))
    (fun {_} _ => X.map_proj _)
    (fun {_ _ _ _ _} f g => X.map_thenMap (fun j => (f j).restrict φ) (g.restrict φ))

def Hom.base (f : X ⟶ Y) (φ : A →+* B) : X.base φ ⟶ Y.base φ :=
  ⟨fun {R} => @Hom.app _ _ X Y f (R.restrict φ), fun g => f.natural (g.restrict φ)⟩

def baseIso (e : X ≅ Y) (φ : A →+* B) : X.base φ ≅ Y.base φ where
  hom := e.hom.base φ
  inv := e.inv.base φ
  hom_inv_id := congrArg (Hom.base · φ) e.hom_inv_id
  inv_hom_id := congrArg (Hom.base · φ) e.inv_hom_id

 

def pt (A : Type) [CommRing A] : Space A where
  pts _ := Unit
  map _ _ := ()
  map_proj _ _ _ := rfl
  map_thenMap _ _ _ := rfl

instance (R : LR A) : Unique (pt A R) := inferInstanceAs (Unique Unit)

def toPt (X : Space A) : X ⟶ pt A :=
  ⟨fun _ => (), fun _ _ => rfl⟩

instance : Unique (X ⟶ pt A) := ⟨⟨X.toPt⟩, fun _ => Hom.ext _ _ (fun _ => rfl)⟩

 

def prod (X Y : Space A) : Space A where
  pts R := X R × Y R
  map f x := (X.map f (fun i => (x i).1), Y.map f (fun i => (x i).2))
  map_proj _ _ _ := Prod.ext (by simp) (by simp)
  map_thenMap _ _ _ := Prod.ext (by simp) (by simp)

def fst (X Y : Space A) : X.prod Y ⟶ X :=
  ⟨fun x => x.1, fun _ _ => rfl⟩

def snd (X Y : Space A) : X.prod Y ⟶ Y :=
  ⟨fun x => x.2, fun _ _ => rfl⟩

def Hom.pair (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ X.prod Y :=
  ⟨fun z => (f z, g z), fun u z => Prod.ext (f.natural u z) (g.natural u z)⟩

def Hom.prod {W : Space A} (f : X ⟶ Y) (g : Z ⟶ W) : X.prod Z ⟶ Y.prod W :=
  Hom.pair (fst _ _ ≫ f) (snd _ _ ≫ g)

section

variable {ι : Type} {F : ι → Space A}

def pi (F : ι → Space A) : Space A where
  pts R := ∀ i, F i R
  map f x i := (F i).map f fun j => x j i
  map_proj _ _ _ := funext fun _ => by simp
  map_thenMap _ _ _ := funext fun _ => by simp

def proj (F : ι → Space A) (i : ι) : pi F ⟶ F i :=
  ⟨fun x => x i, fun _ _ => rfl⟩

def Hom.pi (f : ∀ i, X ⟶ F i) : X ⟶ pi F :=
  ⟨fun x i => f i x, fun g x => funext fun i => (f i).natural g x⟩

@[simp] lemma Hom.pi_apply (f : ∀ i, X ⟶ F i) {R} (x : X R) (i : ι) :
    Hom.pi f x i = f i x := rfl

end

 

structure Subspace (X : Space A) where
  mem {R} (x : X R) : Prop
  map_mem {ι : Type} {R : ι → LR A} {S : LR A} (f : Grid R S) {x} :
    (∀ i, mem (x i)) → mem (X.map f x)

namespace Subspace

instance : CoeFun X.Subspace (fun _ => ∀ {R}, X R → Prop) := ⟨mem⟩

lemma ext {U V : X.Subspace} (h : ∀ {R} (x : X R), U x ↔ V x) : U = V := by
  cases U; cases V
  congr
  funext
  exact propext (h _)

instance : PartialOrder X.Subspace where
  le U V := ∀ ⦃R⦄ (x : X R), U x → V x
  le_refl _ _ _ := id
  le_trans _ _ _ h k _ x a := k x (h x a)
  le_antisymm _ _ h k := ext fun x => ⟨h x, k x⟩

instance : OrderTop X.Subspace where
  top := ⟨fun _ => True, fun _ _ _ => trivial⟩
  le_top _ _ _ _ := trivial

instance : SemilatticeInf X.Subspace where
  inf U V := ⟨fun x => U x ∧ V x, fun f _ h =>
    ⟨U.map_mem f (fun i => (h i).1), V.map_mem f (fun i => (h i).2)⟩⟩
  inf_le_left _ _ _ _ := And.left
  inf_le_right _ _ _ _ := And.right
  le_inf _ _ _ h k _ x a := ⟨h x a, k x a⟩

def space (U : X.Subspace) : Space A where
  pts R := {x : X R // U x}
  map f x := ⟨X.map f fun i => (x i).1, U.map_mem f (fun i => (x i).2)⟩
  map_proj _ _ _ := Subtype.ext (by simp)
  map_thenMap _ _ _ := Subtype.ext (by simp)

 

def ι (U : X.Subspace) : U.space ⟶ X := ⟨fun x => x.1, fun _ _ => rfl⟩

def lift (U : X.Subspace) (f : Y ⟶ X) (h : ∀ {R} (y : Y R), U (f y)) : Y ⟶ U.space :=
  ⟨fun y => ⟨f y, h y⟩, fun g x => Subtype.ext (f.natural g x)⟩

@[simp] lemma lift_apply (U : X.Subspace) (f : Y ⟶ X) (h : ∀ {R} (y : Y R), U (f y))
    {R} (x : Y R) : U.lift f h x = ⟨f x, h x⟩ := rfl

def incl (U V : X.Subspace) (h : U ≤ V) : U.space ⟶ V.space :=
  V.lift U.ι (fun y => h _ y.2)

def pull (U : X.Subspace) (f : Y ⟶ X) : Y.Subspace where
  mem y := U (f y)
  map_mem g := by
    intro x h
    rw [f.natural]
    exact U.map_mem g h

def base (U : X.Subspace) (φ : A →+* B) : (X.base φ).Subspace where
  mem {R} := U.mem (R := R.restrict φ)
  map_mem f := U.map_mem (f.restrict φ)

end Subspace

end Space

end Conjectures.Bsd.SeedEcTower.AG

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Space

 

def Fn (X : Space A) := ∀ ⦃R : LR A⦄, X R → R

variable {X Y Z : Space A} {R : LR A}

instance : CommRing X.Fn := inferInstanceAs (CommRing (∀ R : LR A, X R → R))

instance : Algebra A X.Fn := inferInstanceAs (Algebra A (∀ R : LR A, X R → R))

namespace Fn

variable (f g : X.Fn) (x : X R)

lemma ext (h : ∀ {R} (x : X R), f x = g x) : f = g := by funext; exact h _

@[simp] lemma one_apply : (1 : X.Fn) x = 1 := rfl

@[simp] lemma add_apply : (f + g : X.Fn) x = f x + g x := rfl

@[simp] lemma neg_apply : (-f : X.Fn) x = -f x := rfl

@[simp] lemma mul_apply : (f * g : X.Fn) x = f x * g x := rfl

def eval (x : X R) : X.Fn →ₐ[A] R where
  toFun g := g x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma pow_apply (n : ℕ) :
    (f ^ n : X.Fn) x = f x ^ n := map_pow (eval x) f n

end Fn

def Hom.comap (f : X ⟶ Y) : Y.Fn →ₐ[A] X.Fn where
  toFun s _ x := s (f x)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma Hom.comap_apply (f : X ⟶ Y) (s : Y.Fn) (x : X R) :
    f.comap s x = s (f x) := rfl

def extend (X : Space A) (φ : A →+* B) : X.Fn →+* (X.base φ).Fn where
  toFun s R := @s (R.restrict φ)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

structure Test (X : Space A) (S : LR A) where
  {ι : Type}
  {R : ι → LR A}
  grid : Grid R S
  x : ∀ i, X (R i)

namespace Test

variable {S : LR A}

def src (t : Test X S) : X.Fn →ₐ[A] S :=
  t.grid.comp (AlgHom.pi fun i => Fn.eval (t.x i))

def tgt (t : Test X S) : X.Fn →ₐ[A] S :=
  Fn.eval (X.map t.grid t.x)

abbrev post (t : Test X S) (f : X ⟶ Y) : Test Y S :=
  ⟨t.grid, fun i => f (t.x i)⟩

lemma src_post (t : Test X S) (f : X ⟶ Y) (s : Y.Fn) :
    (t.post f).src s = t.src (f.comap s) := rfl

lemma tgt_post (t : Test X S) (f : X ⟶ Y) (s : Y.Fn) :
    (t.post f).tgt s = t.tgt (f.comap s) := by
  change s (Y.map t.grid _) = s (f (X.map t.grid _))
  rw [f.natural]

def restrict {φ : A →+* B} {T} (t : Test (X.base φ) T) : Test X (T.restrict φ) :=
  ⟨t.grid.restrict φ, t.x⟩

end Test

 

def Reg (X : Space A) : Subalgebra A X.Fn :=
  { carrier := {s | ∀ ⦃S⦄ (t : X.Test S), t.tgt s = t.src s}, add_mem' := by
      intro a b h k S t; rw [map_add, map_add, h t, k t]
    mul_mem' := by
      intro a b h k S t; rw [map_mul, map_mul, h t, k t]
    algebraMap_mem' := by
      intro a S t; rw [AlgHom.commutes, AlgHom.commutes] }

lemma mem_Reg_test {s : X.Fn} : s ∈ X.Reg ↔ ∀ ⦃S⦄ (t : X.Test S), t.tgt s = t.src s := Iff.rfl

lemma mem_Reg {s : X.Fn} : s ∈ X.Reg ↔
    ∀ {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S) (x),
      s (X.map g x) = g (fun i => s (x i)) :=
  ⟨fun h _ _ _ g x => h ⟨g,x⟩, fun h _ t => h t.grid t.x⟩

lemma Hom.comap_reg (f : X ⟶ Y) {s : Y.Fn} (h : s ∈ Y.Reg) :
    f.comap s ∈ X.Reg := by
  intro S t
  exact (t.tgt_post f s).symm.trans ((h (t.post f)).trans (t.src_post f s))

lemma extend_reg (φ : A →+* B) {s : X.Fn} (h : s ∈ X.Reg) :
    X.extend φ s ∈ (X.base φ).Reg :=
  fun _ t => h t.restrict

def Hom.reg (f : X ⟶ Y) : Y.Reg →ₐ[A] X.Reg :=
  (f.comap.comp Y.Reg.val).codRestrict _ fun s => f.comap_reg s.2

def extendReg (X : Space A) (φ : A →+* B) : X.Reg →+* (X.base φ).Reg where
  toFun s := ⟨X.extend φ s, extend_reg φ s.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Space

end Conjectures.Bsd.SeedEcTower.AG

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

structure Line (X : Space A) where
  act : ∀ {S} (_ : X.Test S), Sˣ
  proj {ι : Type} (R : ι → LR A) (i : ι) (x) :
    (act ⟨.proj R i,x⟩ : R i) = 1
  comp {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x) :
    (act ⟨.thenMap f g,x⟩ : T) =
      (act ⟨g,fun j => X.map (f j) x⟩ : T) * g (fun j => act ⟨f j,x⟩)

namespace Line

lemma ext {L M : Line X} (h : ∀ {S} (t : X.Test S), L.act t = M.act t) : L = M := by
  cases L; cases M; congr; funext; exact h _

variable (L M : Line X)

instance : Zero (Line X) := ⟨{
  act _ := 1
  proj _ _ _ := rfl
  comp _ g _ := by simp; exact (map_one g).symm
}⟩

instance : Add (Line X) where
  add P Q := {
    act t := P.act t * Q.act t
    proj R i x := by rw [Units.val_mul, P.proj, Q.proj, mul_one]
    comp f g x := by
      rw [Units.val_mul, P.comp, Q.comp, mul_mul_mul_comm, ← map_mul]
      rfl
  }

instance : Neg (Line X) where
  neg P := {
    act t := (P.act t)⁻¹
    proj R i x := by rw [show P.act ⟨.proj R i,x⟩ = 1 from Units.ext (P.proj ..)]; simp
    comp f g x := by
      apply (P.act ⟨.thenMap f g,x⟩).isUnit.mul_left_cancel
      rw [Units.mul_inv, P.comp, mul_mul_mul_comm, ← map_mul]
      rw [Units.mul_inv, one_mul]
      rw [← map_one g]
      congr 1
      exact funext fun _ => (Units.mul_inv _).symm
  }

@[simp] lemma zero_act {S} (t : X.Test S) : (0 : Line X).act t = 1 := rfl

@[simp] lemma add_act {S} (t : X.Test S) : (L+M).act t = L.act t * M.act t := rfl

@[simp] lemma neg_act {S} (t : X.Test S) : (-L).act t = (L.act t)⁻¹ := rfl

instance : AddCommGroup (Line X) :=
  { zero_add := fun _ => ext fun _ => one_mul _, add_zero := fun _ => ext fun _ => mul_one _, add_assoc := fun _ _ _ => ext fun _ => mul_assoc _ _ _, neg_add_cancel := fun _ => ext fun _ => inv_mul_cancel _, add_comm := fun _ _ => ext fun _ => mul_comm _ _
    nsmul := nsmulRec
    zsmul := zsmulRec }

@[simp] lemma nsmul_act (n : ℕ) {S} (t : X.Test S) : (n • L).act t = L.act t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_act, ih, pow_succ]

def sects : Submodule X.Reg X.Fn :=
  { carrier := {s | ∀ ⦃S⦄ (t : X.Test S), t.tgt s = L.act t * t.src s}, add_mem' := by
      intro a b h k S t; rw [map_add, map_add, h, k, mul_add]
    zero_mem' := by
      intro S t; simp
    smul_mem' := by
      intro r x h S t
      change t.tgt (↑r * x) = _ * t.src (↑r * x)
      rw [map_mul, map_mul, r.property t, h, mul_left_comm] }

variable {L M} {s p : X.Fn}

lemma mem_sects : s ∈ L.sects ↔ ∀ ⦃S⦄ (t : X.Test S), t.tgt s = L.act t * t.src s := Iff.rfl

lemma mem_sects_grid : s ∈ L.sects ↔
    ∀ {ι : Type} {R : ι → LR A} {S} (g : Grid R S) (x),
      s (X.map g x) = (L.act ⟨g,x⟩ : S) * g (fun i => s (x i)) :=
  ⟨fun h _ _ _ g x => h ⟨g,x⟩,fun h _ t => h t.grid t.x⟩

@[simp] lemma mem_zero : s ∈ (0 : Line X).sects ↔ s ∈ X.Reg := by
  simp [mem_sects, mem_Reg_test]

lemma mul_mem (hs : s ∈ L.sects) (hp : p ∈ M.sects) :
    s*p ∈ (L+M).sects := by
  intro _ t
  rw [map_mul, map_mul, hs t, hp t, mul_mul_mul_comm]
  rfl

lemma one_mem : 1 ∈ (0 : Line X).sects := mem_zero.mpr X.Reg.one_mem

lemma pow_mem (hs : s ∈ L.sects) (n : ℕ) : s ^ n ∈ (n • L).sects := by
  intro _ t
  rw [map_pow,map_pow,hs t,mul_pow,nsmul_act,Units.val_pow_eq_pow_val]

lemma inv_mem_of_mul (hs : s ∈ L.sects) (e : s * p = 1) :
    p ∈ (-L).sects := by
  intro _ t
  have u : IsUnit s := ⟨⟨s,p,e,(mul_comm _ _).trans e⟩,rfl⟩
  apply (u.map t.tgt).mul_left_cancel
  rw [← map_mul, e, map_one, hs t, mul_mul_mul_comm, neg_act, Units.mul_inv,
      one_mul, ← map_mul, e, map_one]

lemma inv_mem {u : X.Fnˣ} (h : (u:X.Fn) ∈ L.sects) : (↑(u⁻¹) : X.Fn) ∈ (-L).sects :=
  inv_mem_of_mul h (Units.mul_inv u)

variable (L)

 

def pull (f : Y ⟶ X) : Line Y where
  act t := L.act (t.post f)
  proj _ _ _ := L.proj ..
  comp {ι κ R S T} g h x := by
    change (L.act ⟨.thenMap g h, fun i => f (x i)⟩).val =
      (L.act ⟨h,fun j => f (Y.map (g j) x)⟩).val * _
    have e := congrArg (fun z : ∀ j, X (S j) => (L.act ⟨h,z⟩ : T))
      (funext fun j => f.natural (g j) x)
    exact (L.comp g h _).trans (congrArg (· * _) e.symm)

def pullAdd (f : Y ⟶ X) : Line X →+ Line Y where
  toFun P := P.pull f
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma pull_neg (f : Y ⟶ X) : (-L).pull f = -L.pull f := rfl

@[simp] lemma pull_sub (M : Line X) (f : Y ⟶ X) :
    (L-M).pull f = L.pull f - M.pull f := rfl

lemma comap_mem (f : Y ⟶ X) (hs : s ∈ L.sects) :
    f.comap s ∈ (L.pull f).sects := by
  intro _ t
  rw [← t.tgt_post]
  exact hs _

section

variable (act : ∀ {S} (_ : X.Test S), Sˣ)

def ProjLaw : Prop := ∀ {ι : Type} (R : ι → LR A) (i : ι) (x),
    (act ⟨.proj R i,x⟩ : R i) = 1

def CompLaw : Prop := ∀ {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x),
    (act ⟨.thenMap f g,x⟩ : T) =
      (act ⟨g,fun j => X.map (f j) x⟩ : T) * g (fun j => act ⟨f j,x⟩)

 

abbrev mkFast (h : ProjLaw act) (k : CompLaw act) : Line X :=
  @Line.mk _ _ _ @act (@id (ProjLaw act) @h) (@id (CompLaw act) @k)

end

def base (φ : A →+* B) : Line (X.base φ) :=
  mkFast (fun t => L.act t.restrict)
    (fun {_} _ _ _ => L.proj ..)
    (fun {_ _ _ _ _} f g x => L.comp (fun j => (f j).restrict φ) (g.restrict φ) x)

def baseAdd (φ : A →+* B) : Line X →+ Line (X.base φ) where
  toFun P := P.base φ
  map_zero' := rfl
  map_add' _ _ := rfl

lemma extend_mem (φ : A →+* B) (hs : s ∈ L.sects) :
    X.extend φ s ∈ (L.base φ).sects :=
  fun _ t => hs t.restrict

 

def D (hs : s ∈ L.sects) : X.Subspace where
  mem x := IsUnit (s x)
  map_mem g x h := by
    rw [mem_sects_grid.mp hs g x]
    refine (Units.isUnit _).mul (IsUnit.map g ?_)
    exact ⟨⟨_, fun i => ↑((h i).unit⁻¹),
      funext (fun i => Units.mul_inv (h i).unit), funext (fun i => Units.inv_mul (h i).unit)⟩, rfl⟩

 

def V (hs : s ∈ L.sects) : X.Subspace where
  mem x := s x = 0
  map_mem g x h := by
    rw [mem_sects_grid.mp hs g x, show (fun i => s (x i)) = 0 from funext h, map_zero, mul_zero]

end Line

end Conjectures.Bsd.SeedEcTower.AG

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

namespace Line

def trivials (X : Space A) : AddSubgroup (Line X) :=
  { carrier := {L | ∃ s ∈ L.sects, IsUnit s}, add_mem' := by
      rintro _ _ ⟨s,hs,us⟩ ⟨t,ht,ut⟩
      exact ⟨_, mul_mem hs ht, us.mul ut⟩
    zero_mem' := ⟨1, one_mem, isUnit_one⟩
    neg_mem' := by
      rintro _ ⟨_,hs,u⟩
      exact ⟨_, inv_mem (u := u.unit) hs, Units.isUnit _⟩ }

end Line

 

def Space.Pic (X : Space A) := Line X ⧸ Line.trivials X

instance : AddCommGroup X.Pic := inferInstanceAs (AddCommGroup (Line X ⧸ Line.trivials X))

namespace Line

 

def pic : Line X →+ X.Pic := QuotientAddGroup.mk' (trivials X)

lemma pic_surjective : Function.Surjective (pic (X := X)) :=
  QuotientAddGroup.mk'_surjective _

lemma pic_eq_zero {L : Line X} : L.pic = 0 ↔ ∃ s ∈ L.sects, IsUnit s :=
  QuotientAddGroup.eq_zero_iff (N := trivials X) _

lemma pic_eq {L M : Line X} : L.pic = M.pic ↔ ∃ s ∈ (M-L).sects, IsUnit s := by
  rw [← pic_eq_zero, map_sub, sub_eq_zero, eq_comm]

end Line

namespace Space

lemma Pic.induction {P : X.Pic → Prop} (x : X.Pic) (step : ∀ L : Line X, P L.pic) : P x := by
  obtain ⟨L,rfl⟩ := Line.pic_surjective x
  exact step L

def Hom.pic (f : Y ⟶ X) : X.Pic →+ Y.Pic :=
  QuotientAddGroup.map (Line.trivials X) (Line.trivials Y) (Line.pullAdd f) (by
    rintro L ⟨s,hs,u⟩
    exact ⟨_, L.comap_mem f hs, u.map f.comap⟩)

def extendPic (X : Space A) (φ : A →+* B) : X.Pic →+ (X.base φ).Pic :=
  QuotientAddGroup.map (Line.trivials X) (Line.trivials _) (Line.baseAdd φ) (by
    rintro L ⟨s,hs,u⟩
    exact ⟨_, L.extend_mem φ hs, u.map (X.extend φ)⟩)

end Space

namespace Line

variable (L : Line X)

def Γpull (f : Y ⟶ X) : L.sects →ₗ[A] (L.pull f).sects where
  toFun s := ⟨f.comap s, L.comap_mem f s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Γbase (φ : A →+* B) : L.sects →ₛₗ[φ] (L.base φ).sects where
  toFun s := ⟨X.extend φ s, L.extend_mem φ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {L} {M : Line X} {s t : X.Fn}

lemma mul_mem_sub (hs : s ∈ (M-L).sects) (ht : t ∈ L.sects) : s*t ∈ M.sects := by
  simpa only [sub_add_cancel] using mul_mem hs ht

def Γmap (hs : s ∈ (M-L).sects) : L.sects →ₗ[A] M.sects where
  toFun t := ⟨s * t.val, mul_mem_sub hs t.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

def Γequiv (hs : s ∈ (M-L).sects) (u : IsUnit s) : L.sects ≃ₗ[A] M.sects :=
  LinearEquiv.ofLinearMap (Γmap hs) (Γmap (s := (u.unit⁻¹ : X.Fnˣ).val) (by
    rw [← neg_sub M L]
    exact inv_mem hs))
    (LinearMap.ext fun t => Subtype.ext (Units.mul_inv_cancel_left u.unit t.val))
    (LinearMap.ext fun t => Subtype.ext (Units.inv_mul_cancel_left u.unit t.val))

def Γmul (L M : Line X) : L.sects →ₗ[A] M.sects →ₗ[A] (L+M).sects where
  toFun s := Γmap (s := s.val) (by rw [add_sub_cancel_right]; exact s.property)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (add_mul ..)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (smul_mul_assoc ..)

def zeroEquiv (X : Space A) : (0 : Line X).sects ≃ₗ[A] X.Reg where
  toFun s := ⟨s.val, mem_zero.mp s.property⟩
  invFun s := ⟨s.val, mem_zero.mpr s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L)

def Γeval {R} (x : X R) : L.sects →ₗ[A] R where
  toFun s := s.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_id : L.pull (𝟙 X) = L := rfl

lemma pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    L.pull (g ≫ f) = (L.pull f).pull g := rfl

def Γiso (e : Y ≅ X) : L.sects ≃ₗ[A] (L.pull e.hom).sects where
  __ := L.Γpull e.hom
  invFun s := ⟨e.inv.comap s, by
    have h := (L.pull e.hom).comap_mem e.inv s.property
    rw [← pull_comp, e.inv_hom_id, pull_id] at h
    exact h⟩
  left_inv s := Subtype.ext (Space.Fn.ext _ _ fun x =>
    congrArg _ (Space.hom_inv_apply e x))
  right_inv s := Subtype.ext (Space.Fn.ext _ _ fun x =>
    congrArg _ (Space.inv_hom_apply e x))

variable {L}

def Γcongr (h : L = M) : L.sects ≃ₗ[A] M.sects where
  toFun s := ⟨s.val, h ▸ s.property⟩
  invFun s := ⟨s.val, h.symm ▸ s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Line

end Conjectures.Bsd.SeedEcTower.AG

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

namespace LR

 

abbrev self (A : Type) [CommRing A] [IsLocalRing A] : LR A := of A A

 

def up (R : LR A) (S : LR R) :
    R →ₐ[A] S.restrict (algebraMap A R) :=
  ⟨algebraMap R S, fun _ => rfl⟩

theorem self_restrict_eq (R : LR A) :
    (self R).restrict (algebraMap A R) = R :=
  congrArg (@LR.mk A _ R _ _) (Algebra.algebra_ext _ _ (fun _ => rfl))

theorem induction_self {motive : LR A → Prop}
    (step : ∀ (B : Type) [CommRing B] [IsLocalRing B] (φ : A →+* B),
      motive ((self B).restrict φ))
    (R : LR A) : motive R := by
  rw [← R.self_restrict_eq]
  apply step

end LR

namespace Space

variable {X Y : Space A} {R : LR A}

 

def around (x : X R) : pt R ⟶ X.base (algebraMap A R) where
  app {S} _ := X.mapOne (R.up S) x
  natural := by
    intro ι S T g _
    change X.mapOne (R.up T) x = X.map (g.restrict _) (fun i => X.mapOne (R.up (S i)) x)
    have h : Grid.thenMap (fun i => Grid.one (R.up (S i))) (g.restrict (algebraMap A R)) =
        Grid.one (R.up T) := by
      apply AlgHom.ext
      intro a
      exact g.commutes (a ())
    rw [mapOne, ← h, map_thenMap]
    rfl

section Local

variable [IsLocalRing A]

 

def value (p : pt A ⟶ X) : X (LR.self A) := p (R := LR.self A) ()

def ofValue (x : X (LR.self A)) : pt A ⟶ X :=
  around x

@[simp] theorem value_ofValue (x : X (LR.self A)) : value (ofValue x) = x :=
  mapOne_id x

@[simp] theorem ofValue_value (p : pt A ⟶ X) : ofValue (value p) = p := by
  apply Hom.ext; intro R o
  exact (p.natural_one (R := LR.self A) (S := R) (Algebra.ofId A R) ()).symm

end Local

end Space

end Conjectures.Bsd.SeedEcTower.AG

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

 

class ProperConnected (X : Space A) : Prop where
  base_const : ∀ {B : Type} [CommRing B] (φ : A →+* B)
    (s : (X.base φ).Fn), s ∈ (X.base φ).Reg →
    ∀ {R} (x y : X.base φ R), s x = s y

variable {X Y Z : Space A}

instance [X.ProperConnected] (φ : A →+* B) : (X.base φ).ProperConnected where
  base_const ψ := ProperConnected.base_const (X := X) (ψ.comp φ)

theorem reg_const [X.ProperConnected] {s : X.Fn} (h : s ∈ X.Reg)
    {R} (x y : X R) : s x = s y :=
  ProperConnected.base_const (X := X) (.id A) s h x y

theorem reg_comap_const [X.ProperConnected] {s : X.Fn} (h : s ∈ X.Reg)
    (f g : Y ⟶ X) : f.comap s = g.comap s :=
  Fn.ext _ _ fun _ => reg_const h _ _

instance : (pt A).ProperConnected where
  base_const _ _ _ _ _ _ := rfl

 

theorem properConnected_of_local
    (h : ∀ (B : Type) [CommRing B] [IsLocalRing B] (φ : A →+* B)
      (s : (X.base φ).Fn), s ∈ (X.base φ).Reg →
      ∀ x y : pt B ⟶ X.base φ, s (value x) = s (value y)) :
    X.ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    induction R using LR.induction_self with
    | step C ψ =>
      let f := ψ.comp φ
      have hh := h C f ((X.base φ).extend ψ s) (extend_reg ψ hs)
        (ofValue (X := X.base f) x) (ofValue (X := X.base f) y)
      have hx : value (ofValue (X := X.base f) x) = x := value_ofValue (X := X.base f) x
      have hy : value (ofValue (X := X.base f) y) = y := value_ofValue (X := X.base f) y
      rw [hx, hy] at hh
      exact hh

private theorem prod_aux [X.ProperConnected] [Y.ProperConnected] [IsLocalRing A]
    {s : (X.prod Y).Fn} (h : s ∈ (X.prod Y).Reg)
    (x y : pt A ⟶ X.prod Y) : s (value x) = s (value y) :=
  calc
    _ = s (R := LR.self A) ((value y).1, (value x).2) :=
      reg_const ((Hom.pair (𝟙 X) (X.toPt ≫ x ≫ snd _ _)).comap_reg h)
        (value x).1 (value y).1
    _ = _ := reg_const ((Hom.pair (Y.toPt ≫ y ≫ fst _ _) (𝟙 Y)).comap_reg h)
      (value x).2 (value y).2

instance [X.ProperConnected] [Y.ProperConnected] : (X.prod Y).ProperConnected :=
  properConnected_of_local fun _ _ _ φ _ hs => prod_aux (X := X.base φ) (Y := Y.base φ) hs

variable {ι : Type} {F : ι → Space A} {R : LR A}

open Filter

private theorem germ_local (U : Ultrafilter ι) [IsLocalRing A] :
    IsLocalRing (Germ (U : Filter ι) A) := by
  classical
  let l : Filter ι := U
  have unit (a : ι → A) (h : ∀ᶠ i in l, IsUnit (a i)) :
      IsUnit (a : Germ l A) := by
    let b := fun i => if hu : IsUnit (a i) then (↑hu.unit⁻¹ : A) else 0
    refine IsUnit.of_mul_eq_one b ?_
    change ((a * b : ι → A) : Germ l A) = ↑(1 : ι → A)
    exact Germ.coe_eq.mpr (h.mono fun i hi => by
      change a i * b i = 1
      simpa only [b, dite_eq_left hi] using hi.mul_val_inv)
  constructor
  intro a b
  refine Germ.inductionOn₂ a b ?_
  intro f g e
  have he : f + g =ᶠ[l] 1 := Germ.coe_eq.mp e
  have hor : ∀ᶠ i in l, IsUnit (f i) ∨ IsUnit (g i) :=
    he.mono fun _ hi => IsLocalRing.isUnit_or_isUnit_of_add_one hi
  exact (Ultrafilter.eventually_or.mp hor).imp (unit f) (unit g)

 

theorem grid_pi_limit (x : pi F R) (z : Finset ι → pi F R)
    (h : ∀ t i, i ∈ t → z t i = x i) :
    ∃ (S : LR A) (g : Grid (fun _ : Finset ι => R) S),
      Function.Injective (fun a : R => g (fun _ => a)) ∧
        (pi F).map g z = (pi F).map g (fun _ => x) := by
  classical
  let U : Ultrafilter (Finset ι) := Ultrafilter.of atTop
  let l : Filter (Finset ι) := U
  let q : (Finset ι → R) →+* Germ l R := Germ.coeRingHom l
  let S : LR A := {
    carrier := Germ l R
    loc := germ_local U
    alg := (q.comp (algebraMap A (Finset ι → R))).toAlgebra
  }
  let src := fun _ : Finset ι => R
  let : Algebra A S := S.alg
  let g : Grid src S := ⟨q, fun _ => rfl⟩
  refine ⟨S, g, ?_, ?_⟩
  · intro a b e
    have he : (fun _ => a) =ᶠ[l] fun _ => b := Germ.coe_eq.mp e
    exact he.exists.choose_spec
  · funext i
    change (F i).map g (fun t => z t i) = (F i).map g (fun _ => x i)
    let p : ∀ t, Grid src (src t) := fun t => Grid.proj src (insert i t)
    have hg : Grid.thenMap p g = g := by
      apply AlgHom.ext
      intro a
      change q (fun t => a (insert i t)) = q a
      apply Germ.coe_eq.mpr
      apply (Ultrafilter.of_le _)
      change ∀ᶠ t : Finset ι in atTop, a (insert i t) = a t
      refine (eventually_ge_atTop ({i} : Finset ι)).mono fun t ht => ?_
      have hi := Finset.singleton_subset_iff.mp ht
      rw [Finset.insert_eq_of_mem hi]
    calc
      _ = (F i).map (Grid.thenMap p g) (fun t => z t i) := by rw [hg]
      _ = _ := by
        rw [map_thenMap]
        congr 1
        funext t
        rw [show p t = Grid.proj src (insert i t) from rfl, map_proj]
        exact h _ _ (Finset.mem_insert_self _ _)

 

def vary (x : pt A ⟶ pi F) (j : ι) : F j ⟶ pi F := by
  classical
  exact Hom.pi (Function.update (fun i => (F j).toPt ≫ x ≫ proj F i) j (𝟙 (F j)))

@[simp] theorem vary_same (x : pt A ⟶ pi F) (j : ι) (y : F j R) :
    vary x j y j = y := by
  classical
  simp [vary]

theorem vary_ne (x : pt A ⟶ pi F) {i j : ι} (h : i ≠ j) (y : F j R) :
    vary x j y i = x (R := R) () i := by
  classical
  simp [vary, h]
  rfl

theorem vary_eq [IsLocalRing A] (x y : pi F (LR.self A)) (j : ι)
    (h : ∀ i, i ≠ j → x i = y i) :
    vary (ofValue x) j (y j) = y := by
  funext i
  by_cases he : i = j
  · subst i; exact vary_same ..
  rw [vary_ne _ he]
  change value (ofValue x) i = _
  rw [value_ofValue]
  exact h i he

private theorem pi_aux [∀ i, (F i).ProperConnected] [IsLocalRing A]
    {s : (pi F).Fn} (hs : s ∈ (pi F).Reg)
    (x y : pi F (LR.self A)) : s x = s y := by
  classical
  let z : Finset ι → pi F (LR.self A) :=
    fun t i => if i ∈ t then x i else y i
  have hz (t : Finset ι) : s (z t) = s y := by
    induction t using Finset.induction_on with
    | empty =>
      have e : z ∅ = y := by funext i; simp [z]
      rw [e]
    | @insert j t _ ih =>
      have e := reg_const ((vary (ofValue (z t)) j).comap_reg hs)
        (z (insert j t) j) (z t j)
      have h (i : ι) (hne : i ≠ j) : z t i = z (insert j t) i := by
        simp [z, hne]
      rw [Hom.comap_apply, Hom.comap_apply, vary_eq _ _ _ h,
        vary_eq _ _ _ (fun _ _ => rfl)] at e
      exact e.trans ih
  obtain ⟨S,g,hinj,he⟩ := grid_pi_limit x z (fun _ _ h => ite_eq_left h)
  apply hinj
  change g (fun _ => s x) = g (fun _ => s y)
  rw [← mem_Reg.mp hs g (fun _ => x), ← he, mem_Reg.mp hs]
  exact congrArg g (funext hz)

instance [∀ i, (F i).ProperConnected] : (pi F).ProperConnected :=
  properConnected_of_local fun _ _ _ φ _ hs x y =>
    pi_aux (F := fun i => (F i).base φ) hs (value x) (value y)

end Conjectures.Bsd.SeedEcTower.AG.Space

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

variable {W X Y Z : Space A} {ι : Type}

 

protected class Group {X : Space A} where
  [pts (R : LR A) : AddCommGroup (X R)]
  map_add {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S) (x y) :
    X.map g (x + y) = X.map g x + X.map g y

instance (X : Space A) [Space.Group (X := X)] (R : LR A) : AddCommGroup (X R) := Space.Group.pts (X := X) R

@[simp] theorem Group.map_add_simp {X : Space A} [Space.Group (X := X)] {ι : Type} {R : ι → LR A} {S : LR A}
    (g : Grid R S) (x y : ∀ i, X (R i)) :
    X.map g (x + y) = X.map g x + X.map g y := Group.map_add g x y

instance : Space.Group (X := pt A) where
  pts _ := inferInstanceAs (AddCommGroup Unit)
  map_add _ _ _ := rfl

instance [Space.Group (X := X)] (φ : A →+* B) : Space.Group (X := X.base φ) where
  pts R := inferInstanceAs (AddCommGroup (X (R.restrict φ)))
  map_add g x y := Group.map_add (g.restrict φ) x y

instance [Space.Group (X := X)] [Space.Group (X := Y)] : Space.Group (X := X.prod Y) where
  pts R := inferInstanceAs (AddCommGroup (X R × Y R))
  map_add g x y := Prod.ext
    (Group.map_add g (fun i => (x i).1) (fun i => (y i).1))
    (Group.map_add g (fun i => (x i).2) (fun i => (y i).2))

instance {F : ι → Space A} [∀ i, Space.Group (X := F i)] : Space.Group (X := pi F) where
  pts R := inferInstanceAs (AddCommGroup (∀ i, F i R))
  map_add g x y := funext fun j =>
    Group.map_add g (fun i => x i j) (fun i => y i j)

section Map

variable (X) [Space.Group (X := X)] {R : ι → LR A} {S T : LR A}

def mapAddHom (g : Grid R S) : (∀ i, X (R i)) →+ X S :=
  .mk' (X.map g) (Group.map_add g)

def mapOneAddHom (f : S →ₐ[A] T) : X S →+ X T :=
  .mk' (X.mapOne f) (fun x y => Group.map_add (.one f) (fun _ => x) (fun _ => y))

variable {X}

@[simp] theorem Group.map_zero (u : Grid R S) :
    X.map u (0) = 0 :=
  root_map_zero (X.mapAddHom u)

@[simp] theorem Group.map_neg (u : Grid R S) (f : ∀ i, X (R i)) :
    X.map u (-f) = -X.map u f :=
  root_map_neg (X.mapAddHom u) f

@[simp] theorem Group.map_sub (u : Grid R S) (f g : ∀ i, X (R i)) :
    X.map u (f - g) = X.map u f - X.map u g :=
  root_map_sub (X.mapAddHom u) f g

@[simp] theorem Group.map_nsmul (u : Grid R S) (n : ℕ) (f : ∀ i, X (R i)) :
    X.map u (n • f) = n • X.map u f :=
  root_map_nsmul (X.mapAddHom u) n f

@[simp] theorem Group.map_zsmul (u : Grid R S) (n : ℤ) (f : ∀ i, X (R i)) :
    X.map u (n • f) = n • X.map u f :=
  root_map_zsmul (X.mapAddHom u) n f

end Map

section Morphisms

variable [Space.Group (X := Y)]

instance : Zero (X ⟶ Y) :=
  ⟨⟨fun _ => 0, fun u _ => (Group.map_zero u).symm⟩⟩

instance : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨fun x => f x + g x, fun u x => by
    rw [f.natural, g.natural]
    exact (Group.map_add u (fun i => f (x i)) (fun i => g (x i))).symm⟩⟩

instance : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨fun x => -f x, fun u x => by
    rw [f.natural]
    exact (Group.map_neg u (fun i => f (x i))).symm⟩⟩

instance : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨fun x => f x - g x, fun u x => by
    rw [f.natural, g.natural]
    exact (Group.map_sub u (fun i => f (x i)) (fun i => g (x i))).symm⟩⟩

instance : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨fun x => n • f x, fun u x => by
    rw [f.natural]
    exact (Group.map_nsmul u n (fun i => f (x i))).symm⟩⟩

instance : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨fun x => n • f x, fun u x => by
    rw [f.natural]
    exact (Group.map_zsmul u n (fun i => f (x i))).symm⟩⟩

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup
    (fun f (R : LR A) (x : X R) => f x)
    (fun _ _ h => Hom.ext _ _ fun {R} x => congrFun (congrFun h R) x)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def evalAddHom (Y : Space A) [Space.Group (X := Y)] {R : LR A} (x : X R) : (X ⟶ Y) →+ Y R :=
  .mk' (fun f => f x) (fun _ _ => rfl)

@[simp] theorem Hom.add_apply (f g : X ⟶ Y) {R : LR A} (x : X R) :
    (f + g) x = f x + g x := rfl

@[simp] theorem Hom.neg_apply (f : X ⟶ Y) {R : LR A} (x : X R) :
    (-f) x = -f x := rfl

def precompAddHom (Y : Space A) [Space.Group (X := Y)] (u : W ⟶ X) : (X ⟶ Y) →+ (W ⟶ Y) :=
  .mk' (u ≫ ·) (fun _ _ => rfl)

@[simp] theorem Hom.comp_zero (u : W ⟶ X) :
    u ≫ (0 : X ⟶ Y) = 0 := rfl

def baseAddHom (X Y : Space A) [Space.Group (X := Y)] (φ : A →+* B) :
    (X ⟶ Y) →+ (X.base φ ⟶ Y.base φ) :=
  .mk' (fun f => f.base φ) (fun _ _ => rfl)

end Morphisms

section Value

variable [IsLocalRing A] [Space.Group (X := X)]

def valueEquiv (X : Space A) [Space.Group (X := X)] : (pt A ⟶ X) ≃+ X (LR.self A) where
  toFun := value
  invFun := ofValue
  left_inv := ofValue_value
  right_inv := value_ofValue
  map_add' _ _ := rfl

end Value

section Translation

variable [Space.Group (X := X)]

 

def translate (p : pt A ⟶ X) : X ⟶ X := 𝟙 X + (toPt X ≫ p)

@[simp] theorem translate_zero : translate (0 : pt A ⟶ X) = 𝟙 X := by
  simp [translate]

theorem translate_add (p q : pt A ⟶ X) :
    translate (p + q) = translate p ≫ translate q :=
  Hom.ext _ _ fun _ => (add_assoc ..).symm

def translateIso (p : pt A ⟶ X) : X ≅ X where
  hom := translate p
  inv := translate (-p)
  hom_inv_id := by rw [← translate_add]; simp
  inv_hom_id := by rw [← translate_add]; simp

instance (p : pt A ⟶ X) : IsIso (translate p) :=
  inferInstanceAs (IsIso (translateIso p).hom)

end Translation

section Additive

variable [Space.Group (X := X)] [Space.Group (X := Y)] [Space.Group (X := Z)]

 

def Hom.Additive (u : X ⟶ Y) : Prop :=
  ∀ ⦃R : LR A⦄ (x x' : X R), u (x + x') = u x + u x'

namespace Hom.Additive

section Map

variable {u : X ⟶ Y} (h : u.Additive)

def addHom (h : u.Additive) (R : LR A) : X R →+ Y R := .mk' (fun x => u x) (@h R)

def postcompAddHom (h : u.Additive) (W : Space A) : (W ⟶ X) →+ (W ⟶ Y) :=
  .mk' (· ≫ u) (fun _ _ => Hom.ext _ _ fun _ => h _ _)

include h

variable {R : LR A}

theorem map_zero :
    u (0 : X R) = 0 :=
  root_map_zero (h.addHom R)

theorem map_add (f g : X R) :
    u (f + g) = u f + u g :=
  root_map_add (h.addHom R) f g

theorem map_neg (f : X R) :
    u (-f) = -u f :=
  root_map_neg (h.addHom R) f

theorem map_sub (f g : X R) :
    u (f - g) = u f - u g :=
  root_map_sub (h.addHom R) f g

theorem map_nsmul (n : ℕ) (f : X R) :
    u (n • f) = n • u f :=
  root_map_nsmul (h.addHom R) n f

theorem map_zsmul (n : ℤ) (f : X R) :
    u (n • f) = n • u f :=
  root_map_zsmul (h.addHom R) n f

end Map

theorem zero : (0 : X ⟶ Y).Additive :=
  fun _ _ _ => (add_zero _).symm

theorem add {u v : X ⟶ Y} (hu : u.Additive) (hv : v.Additive) :
    (u + v).Additive := by
  intro R x y
  simp only [Hom.add_apply, hu.map_add, hv.map_add]
  exact add_add_add_comm ..

theorem neg {u : X ⟶ Y} (hu : u.Additive) : (-u).Additive := by
  intro R x y
  rw [Hom.neg_apply, hu, neg_add]
  rfl

end Hom.Additive

 

def additives (X Y : Space A) [Space.Group (X := X)] [Space.Group (X := Y)] : AddSubgroup (X ⟶ Y) :=
  { carrier := {u | u.Additive}, add_mem' := Hom.Additive.add
    zero_mem' := Hom.Additive.zero
    neg_mem' := Hom.Additive.neg }

namespace Hom.Additive

theorem nsmul {u : X ⟶ Y} (hu : u.Additive) (n : ℕ) : (n • u).Additive :=
  (additives X Y).nsmul_mem hu n

theorem zsmul {u : X ⟶ Y} (hu : u.Additive) (n : ℤ) : (n • u).Additive :=
  (additives X Y).zsmul_mem hu n

theorem id : Hom.Additive (𝟙 X) := fun _ _ _ => rfl

theorem comp {u : X ⟶ Y} {v : Y ⟶ Z} (hu : u.Additive) (hv : v.Additive) :
    (u ≫ v).Additive := by
  intro R x y
  simp only [comp_apply, hu.map_add, hv.map_add]

theorem base {u : X ⟶ Y} (hu : u.Additive) (φ : A →+* B) :
    (u.base φ).Additive :=
  fun {R} => @hu (R.restrict φ)

theorem inv {e : X ≅ Y} (he : e.hom.Additive) : e.inv.Additive := by
  intro R x y
  calc
    e.inv (x + y) = e.inv (e.hom (e.inv x + e.inv y)) := by
      rw [he, hom_inv_apply, hom_inv_apply]
    _ = _ := inv_hom_apply ..

theorem toPt : X.toPt.Additive := fun _ _ _ => rfl

theorem fst : (Space.fst X Y).Additive := fun _ _ _ => rfl

theorem snd : (Space.snd X Y).Additive := fun _ _ _ => rfl

theorem pair {u : X ⟶ Y} {v : X ⟶ Z} (hu : u.Additive) (hv : v.Additive) :
    (u.pair v).Additive :=
  fun _ x y => Prod.ext (hu x y) (hv x y)

theorem prod [Space.Group (X := W)] {u : W ⟶ X} {v : Y ⟶ Z} (hu : u.Additive) (hv : v.Additive) :
    (u.prod v).Additive :=
  (fst.comp hu).pair (snd.comp hv)

variable {F : ι → Space A} [∀ i, Space.Group (X := F i)]

theorem proj {i : ι} : (Space.proj F i).Additive := fun _ _ _ => rfl

theorem pi {u : ∀ i, X ⟶ F i} (hu : ∀ i, (u i).Additive) : (Hom.pi u).Additive :=
  fun _ x y => funext fun i => hu i x y

end Hom.Additive

end Additive

section Projections

variable {R : LR A} [Space.Group (X := X)] [Space.Group (X := Y)]

variable {F : ι → Space A} [∀ i, Space.Group (X := F i)]

end Projections

end Conjectures.Bsd.SeedEcTower.AG.Space

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

variable {R S : Type} [CommRing R] [CommRing S]

abbrev Double (m : R) := QuadraticAlgebra R m 0

namespace Double

variable (m : R)

def incl : R →+* Double m := algebraMap R _

def gen : Double m := QuadraticAlgebra.omega

theorem gen_sq : gen m ^ 2 = incl m m := by
  rw [sq]
  exact QuadraticAlgebra.omega_mul_omega_eq_mk

@[simp] theorem re_gen : (gen m).re = 0 := rfl

@[simp] theorem im_gen : (gen m).im = 1 := rfl

@[simp] theorem re_incl (x : R) : (incl m x).re = x := rfl

@[simp] theorem im_incl (x : R) : (incl m x).im = 0 := rfl

variable {m}

theorem incl_regular {x : R} (h : x ∈ nonZeroDivisors R) :
    incl m x ∈ nonZeroDivisors (Double m) :=
  QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr h

def lift (f : R →+* S) (y : S) (h : y^2 = f m) : Double m →+* S where
  toFun z := f z.re + f z.im * y
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' := by intros; simp; ring
  map_mul' := by intros; simp; rw [← h]; ring

theorem lift_apply (f : R →+* S) (y : S) (h : y^2 = f m) (z : Double m) :
    lift f y h z = f z.re + f z.im * y := rfl

@[simp] theorem lift_gen (f : R →+* S) (y : S) (h : y^2 = f m) :
    lift f y h (gen m) = y := by simp [lift_apply]

@[simp] theorem lift_incl (f : R →+* S) (y : S) (h : y^2 = f m) (x : R) :
    lift f y h (incl m x) = f x := by simp [lift_apply]

section Algebra

variable {A : Type} [CommRing A] [Algebra A R] [Algebra A S]

def liftAlg (f : R →ₐ[A] S) (y : S) (h : y^2 = f m) : Double m →ₐ[A] S :=
  ⟨lift f.toRingHom y h, fun x =>
    (lift_incl f.toRingHom y h (algebraMap A R x)).trans (f.commutes x)⟩

end Algebra

theorem domain [IsDomain R]
    (hm : ∀ x y : R, x^2 = m * y^2 → y = 0) :
    IsDomain (Double m) := by
  have hn (z : Double m) (hz : QuadraticAlgebra.norm z = 0) : z = 0 := by
    rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero,
        mul_assoc, ← sq, ← sq, sub_eq_zero] at hz
    have hi := hm _ _ hz
    rw [hi, zero_pow (by decide), mul_zero, sq_eq_zero_iff] at hz
    exact QuadraticAlgebra.ext hz hi
  have : NoZeroDivisors (Double m) := by
    constructor
    intro x y h
    have e := congrArg QuadraticAlgebra.norm h
    rw [map_mul, QuadraticAlgebra.norm_zero, mul_eq_zero] at e
    exact e.imp (hn _) (hn _)
  exact NoZeroDivisors.to_isDomain _

section Poly

open Polynomial

theorem domain_poly [IsDomain R] {p : R[X]} (hp : Odd p.natDegree) :
    IsDomain (Double p) := by
  apply domain
  intro x y h
  by_contra hy
  obtain ⟨k,hk⟩ := hp
  have hp' : p ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hk
    omega
  have e := congrArg natDegree h
  rw [natDegree_pow, natDegree_mul hp' (pow_ne_zero _ hy), natDegree_pow, hk] at e
  omega

variable {p : R[X]}

end Poly

end Double

end Conjectures.Bsd.SeedEcTower

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

 

structure Raw (R : Type) where
  x : R
  y : R
  z : R

theorem Raw.ext {R : Type} {p q : Raw R} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; simp_all

theorem Raw.ext_iff {R : Type} {p q : Raw R} : p = q ↔ p.x = q.x ∧ p.y = q.y ∧ p.z = q.z :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩, fun h => Raw.ext h.1 h.2.1 h.2.2⟩

section Raw

variable {R S T : Type}

 

def Raw.map (f : R → S) (p : Raw R) : Raw S := ⟨f p.x, f p.y, f p.z⟩

@[simp] theorem Raw.map_x (f : R → S) (p : Raw R) : (Raw.map f p).x = f p.x := rfl
@[simp] theorem Raw.map_y (f : R → S) (p : Raw R) : (Raw.map f p).y = f p.y := rfl
@[simp] theorem Raw.map_z (f : R → S) (p : Raw R) : (Raw.map f p).z = f p.z := rfl

variable {ι : Type} {A : ι → Type}

def Raw.pi (p : ∀ i, Raw (A i)) : Raw (∀ i, A i) :=
  ⟨fun i => (p i).x, fun i => (p i).y, fun i => (p i).z⟩

@[simp] theorem Raw.pi_x (p : ∀ i, Raw (A i)) : (Raw.pi p).x = fun i => (p i).x := rfl
@[simp] theorem Raw.pi_y (p : ∀ i, Raw (A i)) : (Raw.pi p).y = fun i => (p i).y := rfl
@[simp] theorem Raw.pi_z (p : ∀ i, Raw (A i)) : (Raw.pi p).z = fun i => (p i).z := rfl

variable [CommRing R] [CommRing S]

namespace Raw

def scale (p : Raw R) (u : R) : Raw R :=
  ⟨p.x * u ^ 2, p.y * u ^ 3, p.z * u⟩

@[simp] theorem scale_x (p : Raw R) (u : R) : (p.scale u).x = p.x * u ^ 2 := rfl
@[simp] theorem scale_y (p : Raw R) (u : R) : (p.scale u).y = p.y * u ^ 3 := rfl
@[simp] theorem scale_z (p : Raw R) (u : R) : (p.scale u).z = p.z * u := rfl

@[simp] theorem scale_one (p : Raw R) : p.scale 1 = p := by simp [scale]

theorem scale_scale (p : Raw R) (u v : R) :
    (p.scale u).scale v = p.scale (u * v) := by
  simp [scale, mul_assoc, mul_pow]

theorem map_scale (f : R →+* S) (p : Raw R) (u : R) :
    (p.scale u).map f = (p.map f).scale (f u) := by
  simp [scale, Raw.map]

variable {E : Curve}

 

structure Good (p : Raw R) (E : Curve) : Prop where
  eqn : p.y ^ 2 = p.x ^ 3 + E.a * p.x * p.z ^ 4 + E.b * p.z ^ 6
  prim : IsCoprime p.x p.z

theorem Good.map {p : Raw R} (hp : p.Good E) (f : R →+* S) : (p.map f).Good E where
  eqn := by simpa using congrArg f hp.eqn
  prim := hp.prim.map f

variable [∀ i, CommRing (A i)]

theorem pi_good (p : ∀ i, Raw (A i)) (h : ∀ i, (p i).Good E) : (pi p).Good E where
  eqn := by
    funext i
    simpa using (h i).eqn
  prim := by
    choose r s hrs using fun i => (h i).prim
    exact ⟨r, s, funext hrs⟩

theorem Good.eqn_scale {p : Raw R} (hp : p.Good E) (u : R) :
    let q := p.scale u
    q.y ^ 2 = q.x ^ 3 + E.a * q.x * q.z ^ 4 + E.b * q.z ^ 6 := by
  simp only [scale_y, scale_x, scale_z]
  rw [mul_pow, hp.eqn]
  ring

end Raw

theorem coprime_left {x y : R} (hx : IsUnit x) : IsCoprime x y :=
  ⟨↑hx.unit⁻¹, 0, by rw [zero_mul, add_zero]; exact hx.val_inv_mul⟩

theorem unit_or [IsLocalRing R] {x y : R} (h : IsCoprime x y) : IsUnit x ∨ IsUnit y := by
  obtain ⟨_, _, e⟩ := h
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one e).imp
    isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right

end Raw

 

structure Proj (E : Curve) (R : Type) [CommRing R] extends Raw R where
  eqn : y ^ 2 = x ^ 3 + E.a * x * z ^ 4 + E.b * z ^ 6
  normal : z = 1 ∨ (¬ IsUnit z ∧ IsUnit x ∧ y = x)

variable {E : Curve} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Proj

theorem toRaw_injective : Function.Injective (toRaw : E.Proj R → Raw R) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

theorem ext {P Q : E.Proj R} (hx : P.x = Q.x) (hy : P.y = Q.y) (hz : P.z = Q.z) :
    P = Q := toRaw_injective (Raw.ext hx hy hz)

theorem ext_iff {P Q : E.Proj R} : P = Q ↔ P.x = Q.x ∧ P.y = Q.y ∧ P.z = Q.z :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩, fun h => ext h.1 h.2.1 h.2.2⟩

theorem z_eq_one (P : E.Proj R) (h : IsUnit P.z) : P.z = 1 :=
  P.normal.resolve_right fun hh => hh.1 h

theorem near (P : E.Proj R) (h : ¬ IsUnit P.z) : IsUnit P.x ∧ P.y = P.x :=
  (P.normal.resolve_left fun hz => h (hz ▸ isUnit_one)).2

theorem x_or_z (P : E.Proj R) : IsUnit P.x ∨ IsUnit P.z := by
  by_cases h : IsUnit P.z
  · exact .inr h
  · exact .inl (P.near h).1

theorem good (P : E.Proj R) : P.toRaw.Good E :=
  ⟨P.eqn, P.x_or_z.elim coprime_left (fun h => (coprime_left h).symm)⟩

 

theorem scale_unique {P Q : E.Proj R} {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (h : P.scale a = Q.scale b) : P = Q ∧ a = b := by
  obtain ⟨hx, hy, hz⟩ := Raw.ext_iff.mp h
  simp only [Raw.scale_x, Raw.scale_y, Raw.scale_z] at hx hy hz
  have iff_z : IsUnit P.z ↔ IsUnit Q.z :=
    ⟨fun hp => isUnit_of_mul_isUnit_left (hz ▸ hp.mul ha : IsUnit (Q.z * b)),
     fun hq => isUnit_of_mul_isUnit_left (hz ▸ hq.mul hb : IsUnit (P.z * a))⟩
  have e : a = b := by
    by_cases hp : IsUnit P.z
    · rwa [P.z_eq_one hp, Q.z_eq_one (iff_z.mp hp), one_mul, one_mul] at hz
    obtain ⟨hu, he⟩ := P.near hp
    rw [he, (Q.near (iff_z.not.mp hp)).2, pow_succ, pow_succ b, ← mul_assoc,
      ← mul_assoc, ← hx] at hy
    exact (hu.mul (ha.pow 2)).mul_left_cancel hy
  subst b
  exact ⟨ext ((ha.pow 2).mul_right_cancel hx) ((ha.pow 3).mul_right_cancel hy)
    (ha.mul_right_cancel hz), rfl⟩

variable [IsLocalRing R]

instance : Zero (E.Proj R) :=
  ⟨⟨⟨1,1,0⟩, by simp, Or.inr ⟨not_isUnit_zero, isUnit_one, rfl⟩⟩⟩

@[simp] theorem x_zero : (0 : E.Proj R).x = 1 := rfl

@[simp] theorem y_zero : (0 : E.Proj R).y = 1 := rfl

@[simp] theorem z_zero : (0 : E.Proj R).z = 0 := rfl

@[simp] theorem z_eq_zero (P : E.Proj R) : P.z = 0 ↔ P = 0 := by
  refine ⟨fun hz => ?_, fun h => h ▸ z_zero⟩
  obtain ⟨hu, he⟩ := P.near (hz ▸ not_isUnit_zero)
  have e : P.x ^ 2 = P.x ^ 3 := by simpa [he, hz] using P.eqn
  have hx : P.x = 1 := (hu.pow 2).mul_left_cancel (by rw [mul_one, ← pow_succ]; exact e.symm)
  exact ext hx (he.trans hx) hz

end Proj

namespace Raw

open IsLocalRing

variable [IsLocalRing R] {p : Raw R}

theorem Good.near (hp : p.Good E) (h : ¬ IsUnit p.z) : IsUnit p.x ∧ IsUnit p.y := by
  have hx := (unit_or hp.prim).resolve_right h
  refine ⟨hx, ?_⟩
  rw [← residue_ne_zero_iff_isUnit] at hx h ⊢
  rw [not_ne_iff] at h
  intro hy
  have e := congrArg (residue R) hp.eqn
  simp [h, hy] at e
  exact pow_ne_zero _ hx e.symm

theorem Good.exists_scale (hp : p.Good E) : ∃ t : E.Proj R × Rˣ, p = t.1.scale t.2 := by
  by_cases hz : IsUnit p.z
  · let u := hz.unit
    let P : E.Proj R := ⟨p.scale ↑u⁻¹, hp.eqn_scale _, .inl hz.mul_val_inv⟩
    refine ⟨(P,u), ?_⟩
    change p = (p.scale ↑u⁻¹).scale u
    rw [scale_scale, Units.inv_mul, scale_one]
  obtain ⟨hx, hy⟩ := hp.near hz
  let u := hy.unit⁻¹ * hx.unit
  have e : p.y * ↑u = p.x := by
    dsimp only [u]
    rw [Units.val_mul, ← mul_assoc, hy.mul_val_inv, one_mul]
    exact hx.unit_spec
  have he : (p.scale u).y = (p.scale u).x := by
    rw [scale_y, scale_x, pow_succ', ← mul_assoc, e]
  let P : E.Proj R := ⟨p.scale u, hp.eqn_scale _,
    .inr ⟨fun h => hz (isUnit_of_mul_isUnit_left h), hx.mul (u.isUnit.pow 2), he⟩⟩
  refine ⟨(P,u⁻¹), ?_⟩
  change p = (p.scale u).scale ↑u⁻¹
  rw [scale_scale, Units.mul_inv, scale_one]

 

def normalize (p : Raw R) (hp : p.Good E) : E.Proj R :=
  hp.exists_scale.choose.1

 

def factor (p : Raw R) (hp : p.Good E) : Rˣ :=
  hp.exists_scale.choose.2

theorem normalize_spec (hp : p.Good E) :
    p = (p.normalize hp).scale (p.factor hp) :=
  hp.exists_scale.choose_spec

theorem normalize_eq (hp : p.Good E) {P : E.Proj R} {a : R} (ha : IsUnit a)
    (h : p = P.scale a) : p.normalize hp = P ∧ (p.factor hp : R) = a :=
  Proj.scale_unique (p.factor hp).isUnit ha ((normalize_spec hp).symm.trans h)

theorem normalize_eq' (hp : p.Good E) {P : E.Proj R}
    (h : p = P.toRaw) : p.normalize hp = P ∧ (p.factor hp : R) = 1 :=
  normalize_eq hp isUnit_one (by rw [scale_one]; exact h)

end Raw

namespace Proj

variable [IsLocalRing S]

 

def map (f : R →+* S) (P : E.Proj R) : E.Proj S :=
  (P.toRaw.map f).normalize (P.good.map f)

def factor (f : R →+* S) (P : E.Proj R) : Sˣ :=
  (P.toRaw.map f).factor (P.good.map f)

theorem map_spec (f : R →+* S) (P : E.Proj R) :
    P.toRaw.map f = (P.map f).scale (P.factor f) :=
  Raw.normalize_spec _

theorem map_eq (f : R →+* S) (P : E.Proj R) {Q : E.Proj S} {a : S} (ha : IsUnit a)
    (h : P.toRaw.map f = Q.scale a) : P.map f = Q ∧ (P.factor f : S) = a :=
  Raw.normalize_eq _ ha h

theorem map_eq' (f : R →+* S) (P : E.Proj R) {Q : E.Proj S}
    (h : P.toRaw.map f = Q.toRaw) : P.map f = Q ∧ (P.factor f : S) = 1 :=
  Raw.normalize_eq' _ h

theorem map_comp_spec [IsLocalRing T] (f : R →+* S) (g : S →+* T) (P : E.Proj R) :
    P.map (g.comp f) = (P.map f).map g ∧
      (P.factor (g.comp f) : T) = ↑((P.map f).factor g) * g (P.factor f) := by
  apply P.map_eq _ ((Units.isUnit _).mul ((P.factor f).isUnit.map g))
  change (P.toRaw.map f).map g = _
  rw [P.map_spec f, Raw.map_scale, (P.map f).map_spec g, Raw.scale_scale]

theorem map_map [IsLocalRing T] (f : R →+* S) (g : S →+* T) (P : E.Proj R) :
    (P.map f).map g = P.map (g.comp f) :=
  (P.map_comp_spec f g).1.symm

theorem factor_eq_one_of_local (f : R →+* S) [IsLocalHom f] (P : E.Proj R) :
    P.factor f = 1 := by
  let Q : E.Proj S :=
    ⟨P.toRaw.map f, (P.good.map f).eqn, by
      rcases P.normal with h | ⟨hn, hu, he⟩
      · exact .inl (by simp [h])
      · exact .inr ⟨(isUnit_map_iff f _).not.mpr hn, hu.map f, congrArg f he⟩⟩
  exact Units.ext (P.map_eq' f (Q := Q) rfl).2

theorem toRaw_map_of_local (f : R →+* S) [IsLocalHom f] (P : E.Proj R) :
    (P.map f).toRaw = P.toRaw.map f := by
  simpa [P.factor_eq_one_of_local f] using (P.map_spec f).symm

private theorem raw_map_zero [IsLocalRing R] (f : R →+* S) :
    (0 : E.Proj R).toRaw.map f = (0 : E.Proj S).toRaw := by
  apply Raw.ext <;> simp

@[simp] theorem map_zero [IsLocalRing R] (f : R →+* S) :
    map f (0 : E.Proj R) = 0 :=
  (map_eq' _ _ (raw_map_zero f)).1

def affine (x y : R) (h : E.On x y) : E.Proj R :=
  ⟨⟨x,y,1⟩, by simpa [On] using h, .inl rfl⟩

@[simp] theorem x_affine (x y : R) (h : E.On x y) : (affine x y h).x = x := rfl

@[simp] theorem y_affine (x y : R) (h : E.On x y) : (affine x y h).y = y := rfl

@[simp] theorem z_affine (x y : R) (h : E.On x y) : (affine x y h).z = 1 := rfl

theorem on (P : E.Proj R) (hz : IsUnit P.z) : E.On P.x P.y := by
  simpa [On, P.z_eq_one hz] using P.eqn

theorem affine_xy (P : E.Proj R) (hz : IsUnit P.z) : affine P.x P.y (P.on hz) = P :=
  ext rfl rfl (P.z_eq_one hz).symm

@[simp] theorem affine_ne_zero [IsLocalRing R] (x y : R) (h : E.On x y) :
    affine x y h ≠ 0 := by
  rw [Ne, ← z_eq_zero]
  exact one_ne_zero

variable {F : Type} [Field F]

theorem cases {motive : E.Proj F → Prop} (zero : motive 0)
    (affine : ∀ x y h, motive (affine x y h))
    (P : E.Proj F) : motive P := by
  by_cases hz : P.z = 0
  · rw [(P.z_eq_zero).mp hz]; exact zero
  · rw [← P.affine_xy (isUnit_iff_ne_zero.mpr hz)]
    apply affine

end Proj

variable {F L : Type} [Field F] [Field L]

def Point.toProj : E.Point F → E.Proj F
  | .zero => 0
  | .some x y h => Proj.affine x y ((E.equation_iff x y).mp h.1)

@[simp] theorem Point.toProj_zero : (0 : E.Point F).toProj = 0 := rfl

@[simp] theorem Point.toProj_affine [E.Smooth F] (x y : F) (h : E.On x y) :
    (E.affine x y h).toProj = Proj.affine x y h := rfl

theorem Point.toProj_bijective [E.Smooth F] :
    Function.Bijective (Point.toProj : E.Point F → E.Proj F) := by
  constructor
  · intro P Q
    induction P using E.cases (F := F) <;> induction Q using E.cases (F := F)
    · simp
    · simp only [toProj_zero, toProj_affine]
      rw [eq_comm]
      simp
    · simp
    · intro h
      simp only [Point.toProj_affine, Proj.ext_iff, Proj.x_affine, Proj.y_affine] at h
      obtain ⟨rfl,rfl,_⟩ := h
      rfl
  · intro P
    induction P using Proj.cases with
    | zero => exact ⟨0,rfl⟩
    | affine x y h => exact ⟨E.affine x y h,rfl⟩

namespace Proj

def neg (P : E.Proj R) : E.Proj R := by
  classical
  exact if h : IsUnit P.z then
    ⟨⟨P.x, -P.y, P.z⟩, by simpa using P.eqn, .inl (P.z_eq_one h)⟩
  else
    ⟨⟨P.x, P.y, -P.z⟩, by dsimp; rw [P.eqn]; ring,
      .inr ⟨by simpa using h, P.near h⟩⟩

instance : Neg (E.Proj R) := ⟨neg⟩

theorem toRaw_neg_of_isUnit (P : E.Proj R) (h : IsUnit P.z) :
    (-P).toRaw = ⟨P.x, -P.y, P.z⟩ := by
  change P.neg.toRaw = _
  simp [neg, h]

theorem toRaw_neg_of_nonunit (P : E.Proj R) (h : ¬ IsUnit P.z) :
    (-P).toRaw = ⟨P.x, P.y, -P.z⟩ := by
  change P.neg.toRaw = _
  simp [neg, h]

@[simp] theorem x_neg (P : E.Proj R) : (-P).x = P.x := by
  change P.neg.x = _
  unfold neg; split <;> rfl

theorem z_neg_sq (P : E.Proj R) : (-P).z ^ 2 = P.z ^ 2 := by
  change P.neg.z ^ 2 = _
  unfold neg; split <;> simp

theorem yz_neg (P : E.Proj R) : (-P).y * (-P).z = -(P.y * P.z) := by
  change P.neg.y * P.neg.z = _
  unfold neg; split <;> simp

end Proj

theorem neg_affine_eq [E.Smooth F] (x y : F) (h : E.On x y) :
    -(E.affine x y h) = E.affine x (-y) (by simpa [On] using h) := by
  apply Point.ext <;> simp

theorem Point.toProj_neg [E.Smooth F] (P : E.Point F) :
    (-P).toProj = -P.toProj := by
  apply Proj.toRaw_injective
  induction P using E.cases (F := F) with
  | zero =>
    rw [neg_zero, toProj_zero, Proj.toRaw_neg_of_nonunit _ (by simp)]
    rw [Proj.z_zero, neg_zero]
    rfl
  | affine =>
    rw [neg_affine_eq, toProj_affine, toProj_affine, Proj.toRaw_neg_of_isUnit _ (by simp)]
    rfl

end Conjectures.Bsd.SeedEcTower.Curve

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

 

structure Kum (R : Type) where
  x : R
  u : R
  v : R

theorem Kum.ext {R : Type} {K L : Kum R} (hx : K.x = L.x) (hu : K.u = L.u) (hv : K.v = L.v) : K = L := by
  cases K; cases L; simp_all

theorem Kum.ext_iff {R : Type} {K L : Kum R} : K = L ↔ K.x = L.x ∧ K.u = L.u ∧ K.v = L.v :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩, fun h => Kum.ext h.1 h.2.1 h.2.2⟩

variable {R S : Type} {ι : Type} {A : ι → Type} {E : Curve}

namespace Kum

def map (f : R → S) (K : Kum R) : Kum S := ⟨f K.x, f K.u, f K.v⟩

@[simp] theorem map_x (f : R → S) (K : Kum R) : (map f K).x = f K.x := rfl
@[simp] theorem map_u (f : R → S) (K : Kum R) : (map f K).u = f K.u := rfl
@[simp] theorem map_v (f : R → S) (K : Kum R) : (map f K).v = f K.v := rfl

theorem map_injective {f : R → S} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro K L h
  exact Kum.ext (hf (congrArg x h)) (hf (congrArg u h)) (hf (congrArg v h))

def pi (K : ∀ i, Kum (A i)) : Kum (∀ i, A i) :=
  ⟨fun i => (K i).x, fun i => (K i).u, fun i => (K i).v⟩

@[simp] theorem pi_x (K : ∀ i, Kum (A i)) : (Kum.pi K).x = fun i => (K i).x := rfl
@[simp] theorem pi_u (K : ∀ i, Kum (A i)) : (Kum.pi K).u = fun i => (K i).u := rfl
@[simp] theorem pi_v (K : ∀ i, Kum (A i)) : (Kum.pi K).v = fun i => (K i).v := rfl

 

def pair (K : Kum R) : Bool → R
  | false => K.x
  | true => K.u

@[simp] theorem pair_false (K : Kum R) : K.pair false = K.x := rfl

@[simp] theorem pair_true (K : Kum R) : K.pair true = K.u := rfl

@[simp] theorem map_pair (K : Kum R) (f : R → S) (i) :
    (K.map f).pair i = f (K.pair i) := by cases i <;> rfl

end Kum

variable [CommRing R] [CommRing S] [∀ i, CommRing (A i)]

namespace Kum

 

def Prim (K : Kum R) : Prop := ∃ i, IsUnit (K.pair i)

theorem prim_iff (K : Kum R) : K.Prim ↔ IsUnit K.x ∨ IsUnit K.u := by
  simp [Prim]

theorem Prim.map {K : Kum R} (h : K.Prim) (f : R →+* S) : (K.map f).Prim := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simpa using hi.map f⟩

theorem prim_map_iff (K : Kum R) (f : R →+* S) [IsLocalHom f] :
    (K.map f).Prim ↔ K.Prim := by
  simp only [Prim, map_pair, isUnit_map_iff f]

def scale (K : Kum R) (a : R) : Kum R :=
  ⟨K.x * a, K.u * a, K.v * a ^ 2⟩

@[simp] theorem scale_x (K : Kum R) (a : R) : (K.scale a).x = K.x * a := rfl
@[simp] theorem scale_u (K : Kum R) (a : R) : (K.scale a).u = K.u * a := rfl
@[simp] theorem scale_v (K : Kum R) (a : R) : (K.scale a).v = K.v * a ^ 2 := rfl

@[simp] theorem scale_pair (K : Kum R) (a i) :
    (K.scale a).pair i = K.pair i * a := by cases i <;> rfl

@[simp] theorem scale_one (K : Kum R) : K.scale 1 = K := by simp [scale]

theorem scale_scale (K : Kum R) (a b) :
    (K.scale a).scale b = K.scale (a * b) := by
  simp [scale, mul_assoc, mul_pow]

theorem map_scale (K : Kum R) (f : R →+* S) (a) :
    (K.scale a).map f = (K.map f).scale (f a) := by
  simp [scale, Kum.map]

theorem prim_scale_iff (K : Kum R) (a) :
    (K.scale a).Prim ↔ K.Prim ∧ IsUnit a := by
  simp only [Prim, scale_pair, IsUnit.mul_iff, exists_and_right]

 

def Rep (K L : Kum R) : Prop := ∃ a, K = L.scale a

variable {K L M : Kum R}

theorem Rep.refl (K : Kum R) : K.Rep K := ⟨1, (K.scale_one).symm⟩

theorem Rep.map (h : K.Rep L) (f : R →+* S) : (K.map f).Rep (L.map f) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨f a, map_scale ..⟩

theorem Rep.trans (h : K.Rep L) (g : L.Rep M) : K.Rep M := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨b*a, scale_scale ..⟩

theorem Rep.of_scale {a} (ha : IsUnit a) (h : (K.scale a).Rep L) : K.Rep L := by
  refine Rep.trans ⟨↑ha.unit⁻¹, ?_⟩ h
  rw [scale_scale, ha.mul_val_inv, scale_one]

theorem pi_rep {K L : ∀ i, Kum (A i)} (h : ∀ i, (K i).Rep (L i)) :
    (pi K).Rep (pi L) := by
  choose a ha using h
  have hh : K = fun i => (L i).scale (a i) := funext ha
  subst K
  exact ⟨a, rfl⟩

theorem rep_of_map (hl : L.Prim) {f : R →+* S} (hf : Function.Injective f)
    (h : (K.map f).Rep (L.map f)) : K.Rep L := by
  obtain ⟨i, hi⟩ := hl
  let a := ↑hi.unit⁻¹ * K.pair i
  have he : L.pair i * a = K.pair i := by
    rw [show a = _ * _ from rfl, ← mul_assoc, hi.mul_val_inv, one_mul]
  obtain ⟨b, hb⟩ := h
  have e : f a = b := by
    apply (hi.map f).mul_left_cancel
    rw [← map_mul, he, ← K.map_pair f, hb, scale_pair, map_pair]
  exact ⟨a, map_injective hf (by rw [map_scale, e]; exact hb)⟩

def cubic (K : Kum R) (E : Curve) : R :=
  K.x ^ 3 + E.a * K.x * K.u ^ 2 + E.b * K.u ^ 3

theorem cubic_scale (K : Kum R) (E : Curve) (a) :
    (K.scale a).cubic E = K.cubic E * a ^ 3 := by
  simp only [cubic, scale_x, scale_u]
  ring

theorem cubic_map (K : Kum R) (E : Curve) (f : R →+* S) :
    (K.map f).cubic E = f (K.cubic E) := by
  simp [cubic]

def Eqn (K : Kum R) (E : Curve) : Prop := K.v ^ 2 = K.u * K.cubic E

theorem Eqn.scale (h : K.Eqn E) (a) : (K.scale a).Eqn E := by
  rw [Eqn, scale_v, mul_pow, h, scale_u, cubic_scale]
  ring

theorem Rep.eqn (h : K.Rep L) (h' : L.Eqn E) : K.Eqn E := by
  obtain ⟨_, rfl⟩ := h
  apply h'.scale

theorem eqn_of_map {f : R →+* S} (hf : Function.Injective f)
    (h : (K.map f).Eqn E) : K.Eqn E := by
  apply hf
  rw [map_pow, map_mul, ← cubic_map]
  exact h

end Kum

namespace Proj

def kum (P : E.Proj R) : Kum R := ⟨P.x, P.z ^ 2, P.y * P.z⟩

@[simp] theorem kum_x (P : E.Proj R) : (kum P).x = P.x := rfl
@[simp] theorem kum_u (P : E.Proj R) : (kum P).u = P.z ^ 2 := rfl
@[simp] theorem kum_v (P : E.Proj R) : (kum P).v = P.y * P.z := rfl

theorem kum_cubic (P : E.Proj R) : P.kum.cubic E = P.y ^ 2 := by
  rw [Kum.cubic, kum_x, kum_u, ← pow_mul, ← pow_mul]
  exact P.eqn.symm

theorem kum_eqn (P : E.Proj R) : P.kum.Eqn E := by
  rw [Kum.Eqn, kum_cubic, kum_v, kum_u, mul_pow, mul_comm]

theorem kum_prim (P : E.Proj R) : P.kum.Prim :=
  (Kum.prim_iff _).mpr (P.x_or_z.imp id (·.pow 2))

 

theorem kum_scale_unique {P Q : E.Proj R} {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (h : P.kum.scale a = Q.kum.scale b) : P = Q ∧ a = b := by
  obtain ⟨hx, hu, hv⟩ := Kum.ext_iff.mp h
  simp only [Kum.scale_x, Kum.scale_u, Kum.scale_v, kum_x, kum_u, kum_v] at hx hu hv
  have hz : IsUnit P.z ↔ IsUnit Q.z := by
    simpa [IsUnit.mul_iff, ha, hb] using (congrArg IsUnit hu).to_iff
  by_cases hp : IsUnit P.z
  · have h1 := P.z_eq_one hp
    have h2 := Q.z_eq_one (hz.mp hp)
    simp only [h1, h2, one_pow, one_mul, mul_one] at hu hv
    subst b
    exact ⟨ext (ha.mul_right_cancel hx) ((ha.pow 2).mul_right_cancel hv)
      (h1.trans h2.symm), rfl⟩
  obtain ⟨hxp, he⟩ := P.near hp
  obtain ⟨_, he'⟩ := Q.near (hz.not.mp hp)
  have hc := congrArg (fun K => K.cubic E) h
  rw [Kum.cubic_scale, Kum.cubic_scale, kum_cubic, kum_cubic, he, he',
    pow_succ a, pow_succ b, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← hx] at hc
  have hab := ((hxp.mul ha).pow 2).mul_left_cancel hc
  subst b
  have hx' := ha.mul_right_cancel hx
  rw [he, he', ← hx'] at hv
  exact ⟨ext hx' (he.trans (hx'.trans he'.symm))
    (hxp.mul_left_cancel ((ha.pow 2).mul_right_cancel hv)), rfl⟩

theorem unique_of_rep {P Q : E.Proj R} {K : Kum R} (h : K.Prim)
    (hp : K.Rep P.kum) (hq : K.Rep Q.kum) : P = Q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact (kum_scale_unique (((Kum.prim_scale_iff ..).mp (ha ▸ h)).2)
    (((Kum.prim_scale_iff ..).mp (hb ▸ h)).2) (ha.symm.trans hb)).1

theorem kum_of_raw {P : E.Proj R} {x y z a : R} (h : (⟨x,y,z⟩ : Raw R) = P.scale a) :
    (⟨x,z^2,y*z⟩ : Kum R) = P.kum.scale (a^2) := by
  obtain ⟨hx, hy, hz⟩ := Raw.ext_iff.mp h
  simp only [Raw.scale_x, Raw.scale_y, Raw.scale_z] at hx hy hz
  subst x y z
  apply Kum.ext
  · rfl
  · exact mul_pow _ _ _
  · change P.y * a^3 * (P.z * a) = P.y * P.z * (a^2)^2
    ring

variable [IsLocalRing S]

theorem map_kum (P : E.Proj R) (f : R →+* S) :
    P.kum.map f = (P.map f).kum.scale ((P.factor f : S)^2) := by
  simp only [Kum.map, kum_x, kum_u, kum_v, map_pow, map_mul]
  exact kum_of_raw (P.map_spec f)

theorem rep_map {P : E.Proj R} {K : Kum R} (h : K.Rep P.kum) (f : R →+* S) :
    (K.map f).Rep (P.map f).kum :=
  (h.map f).trans ⟨_, P.map_kum f⟩

theorem rep_of_map {P : E.Proj R} {K : Kum R} {f : R →+* S} (hf : Function.Injective f)
    (h : (K.map f).Rep (P.map f).kum) : K.Rep P.kum := by
  apply Kum.rep_of_map P.kum_prim hf
  apply h.trans
  apply Kum.Rep.of_scale ((P.factor f).isUnit.pow 2)
  rw [← map_kum]
  exact .refl _

theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (Proj.map (E := E) f) := by
  intro P Q h
  apply unique_of_rep P.kum_prim (.refl _)
  apply rep_of_map hf
  rw [← h]
  exact ⟨_, P.map_kum f⟩

theorem kum_neg (P : E.Proj R) :
    (-P).kum = ⟨P.kum.x, P.kum.u, -P.kum.v⟩ :=
  Kum.ext P.x_neg P.z_neg_sq P.yz_neg

theorem map_neg (f : R →+* S) (P : E.Proj R) : (-P).map f = -(P.map f) := by
  refine (kum_scale_unique (((-P).factor f).isUnit.pow 2)
    ((P.factor f).isUnit.pow 2) ?_).1
  rw [← map_kum, kum_neg, kum_neg]
  obtain ⟨hx, hu, hv⟩ := Kum.ext_iff.mp (P.map_kum f)
  refine Kum.ext hx hu ?_
  simp only [Kum.map_v, root_map_neg, Kum.scale_v, neg_mul] at hv ⊢
  rw [hv]

end Proj

namespace Kum

variable {K : Kum R}

private theorem reconstruct_affine (h : K.Eqn E) (hu : K.u = 1) :
    ∃ P : E.Proj R, K = P.kum := by
  have hon : E.On K.x K.v := by simpa [Eqn, cubic, hu, On] using h
  exact ⟨Proj.affine K.x K.v hon, by apply Kum.ext <;> simp [hu]⟩

private theorem reconstruct_near (h : K.Eqn E) (hx : IsUnit K.x) (hu : ¬ IsUnit K.u)
    (hc : K.cubic E = K.x ^ 2) :
    ∃ P : E.Proj R, K = P.kum := by
  let z := K.v * ↑hx.unit⁻¹
  have hv : K.v = K.x * z := by
    rw [show z = _ * _ from rfl, mul_left_comm, hx.mul_val_inv, mul_one]
  have hz : K.u = z ^ 2 := by
    apply (hx.pow 2).mul_right_cancel
    rw [← hc, ← h, hc, hv, mul_pow, mul_comm]
  have hn : ¬ IsUnit z := fun h' => hu (hz ▸ h'.pow _)
  let P : E.Proj R :=
    ⟨⟨K.x, K.x, z⟩, by simpa [cubic, hz, ← pow_mul] using hc.symm,
      .inr ⟨hn, hx, rfl⟩⟩
  exact ⟨P, Kum.ext rfl hz hv⟩

private theorem of_reconstruct {a : R} (ha : IsUnit a)
    (h : ∃ P : E.Proj R, K.scale a = P.kum) :
    ∃ P : E.Proj R, K.Rep P.kum := by
  obtain ⟨P,hp⟩ := h
  exact ⟨P, Rep.of_scale ha (by rw [hp]; exact .refl _)⟩

open IsLocalRing in
theorem exists_rep [IsLocalRing R] (hp : K.Prim) (h : K.Eqn E) :
    ∃ P : E.Proj R, K.Rep P.kum := by
  by_cases hu : IsUnit K.u
  · exact of_reconstruct hu.unit⁻¹.isUnit
      (reconstruct_affine (h.scale _) hu.mul_val_inv)
  have hx := ((prim_iff _).mp hp).resolve_right hu
  have hc : IsUnit (K.cubic E) := by
    rw [← residue_ne_zero_iff_isUnit] at hu hx ⊢
    rw [not_ne_iff] at hu
    simpa [cubic, hu] using pow_ne_zero 3 hx
  let a := K.x ^ 2 * ↑hc.unit⁻¹
  have ha : IsUnit a := (hx.pow 2).mul (Units.isUnit _)
  apply of_reconstruct ha
  apply reconstruct_near (h.scale a) (hx.mul ha)
    (fun hh => hu (isUnit_of_mul_isUnit_left hh))
  have e : K.cubic E * a = K.x ^ 2 := by
    rw [show a = _ * _ from rfl, mul_left_comm, hc.mul_val_inv, mul_one]
  rw [cubic_scale, pow_succ', ← mul_assoc, e, scale_x, mul_pow K.x]

end Kum

end Conjectures.Bsd.SeedEcTower.Curve
