import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge

/-!
Ported and adapted from openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0 License), OAI/NumberTheory/BSD/RADCOM/EC/*, adapted to
Conjectures.Bsd.SeedEcTower and toolchain v4.36.0.
-/

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

section SpaceCompat

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {W X Y Z : Space A} {R S T : LR A}

namespace Space

@[simp] lemma fst_apply (x : X.prod Y R) : fst X Y x = x.1 := rfl
@[simp] lemma snd_apply (x : X.prod Y R) : snd X Y x = x.2 := rfl
@[simp] lemma Hom.pair_apply (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z R) :
    f.pair g z = (f z, g z) := rfl
@[simp] lemma Hom.prod_apply (f : X ⟶ Y) (g : Z ⟶ W) (z : X.prod Z R) :
    f.prod g z = (f z.1, g z.2) := rfl

namespace Subspace

@[simp] lemma inf_apply (U V : X.Subspace) {R} (x : X R) :
    (U ⊓ V : X.Subspace) x ↔ U x ∧ V x := Iff.rfl
@[simp] lemma top_apply {R} (x : X R) : (⊤ : X.Subspace) x := trivial
@[simp] lemma incl_apply (U V : X.Subspace) (h : U ≤ V) {R} (x : U.space R) :
    (U.incl V h x).1 = x.1 := rfl
@[simp] lemma pull_apply (U : X.Subspace) (f : Y ⟶ X) {R} (y : Y R) :
    U.pull f y ↔ U (f y) := Iff.rfl

end Subspace

namespace Fn

variable (f g : X.Fn) (x : X R)

@[simp] lemma zero_apply : (0 : X.Fn) x = 0 := rfl
@[simp] lemma sub_apply : (f - g : X.Fn) x = f x - g x := rfl
@[simp] lemma eval_apply : eval x f = f x := rfl
@[simp] lemma smul_apply (a : A) : (a • f : X.Fn) x = a • f x := rfl
@[simp] lemma algebraMap_apply (a : A) :
    (algebraMap A X.Fn a) x = algebraMap A R a := rfl
@[simp] lemma natCast_apply (n : ℕ) : (n : X.Fn) x = n := map_natCast (eval x) n
@[simp] lemma intCast_apply (n : ℤ) : (n : X.Fn) x = n := map_intCast (eval x) n
@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : X.Fn) x = ofNat(n) := natCast_apply x n
@[simp] lemma sum_apply {ι : Type*} (t : Finset ι) (s : ι → X.Fn) :
    (∑ i ∈ t, s i) x = ∑ i ∈ t, s i x := map_sum (eval x) s t
@[simp] lemma prod_apply {ι : Type*} (t : Finset ι) (s : ι → X.Fn) :
    (∏ i ∈ t, s i) x = ∏ i ∈ t, s i x := map_prod (eval x) s t

lemma isUnit_iff : IsUnit f ↔ ∀ {R} (x : X R), IsUnit (f x) := by
  constructor
  · intro h R x; exact h.map (eval x)
  · intro h
    let g : X.Fn := fun _ x => ↑((h x).unit⁻¹)
    have : f * g = 1 := Fn.ext _ _ fun _ => (h _).unit.val_inv
    exact ⟨⟨f, g, this, (mul_comm _ _).trans this⟩, rfl⟩

end Fn

lemma extend_apply (φ : A →+* B) (s : X.Fn) {R} (x : X.base φ R) :
    X.extend φ s x = @s (R.restrict φ) x := rfl

lemma extend_smul (φ : A →+* B) (s : X.Fn) (a : A) :
    X.extend φ (a • s) = φ a • X.extend φ s := rfl

@[simp] lemma Hom.reg_val (f : X ⟶ Y) (s : Y.Reg) :
    (f.reg s).val = f.comap s := rfl

@[simp] lemma extendReg_val (φ : A →+* B) (s : X.Reg) :
    (X.extendReg φ s).val = X.extend φ s := rfl

end Space

namespace Line

variable (L M : Line X)

@[simp] lemma sub_act {S} (t : X.Test S) : (L - M).act t = L.act t * (M.act t)⁻¹ := rfl
@[simp] lemma zsmul_act (n : ℤ) {S} (t : X.Test S) : (n • L).act t = L.act t ^ n := by
  cases n with
  | ofNat n => simpa using nsmul_act L n t
  | negSucc n => simp [zpow_negSucc]

@[simp] lemma pull_zero (f : Y ⟶ X) : (0 : Line X).pull f = 0 := rfl
@[simp] lemma pull_add (f : Y ⟶ X) : (L + M).pull f = L.pull f + M.pull f := rfl
@[simp] lemma pull_nsmul (n : ℕ) (f : Y ⟶ X) : (n • L).pull f = n • L.pull f :=
  map_nsmul (pullAdd f) n L
@[simp] lemma pull_zsmul (n : ℤ) (f : Y ⟶ X) : (n • L).pull f = n • L.pull f :=
  map_zsmul (pullAdd f) n L

@[simp] lemma base_zero (φ : A →+* B) : (0 : Line X).base φ = 0 := rfl
@[simp] lemma base_add (φ : A →+* B) : (L + M).base φ = L.base φ + M.base φ := rfl
@[simp] lemma base_neg (φ : A →+* B) : (-L).base φ = -L.base φ := rfl
@[simp] lemma base_sub (φ : A →+* B) : (L - M).base φ = L.base φ - M.base φ := rfl
@[simp] lemma base_nsmul (n : ℕ) (φ : A →+* B) : (n • L).base φ = n • L.base φ :=
  map_nsmul (baseAdd φ) n L
@[simp] lemma base_zsmul (n : ℤ) (φ : A →+* B) : (n • L).base φ = n • L.base φ :=
  map_zsmul (baseAdd φ) n L

@[simp] lemma D_apply {s : X.Fn} (hs : s ∈ L.sects) {R} (x : X R) :
    L.D hs x ↔ IsUnit (s x) := Iff.rfl

@[simp] lemma V_apply {s : X.Fn} (hs : s ∈ L.sects) {R} (x : X R) :
    L.V hs x ↔ s x = 0 := Iff.rfl

@[simp] lemma pic_pull (f : Y ⟶ X) : (L.pull f).pic = f.pic L.pic := rfl

@[simp] lemma pic_base (φ : A →+* B) : (L.base φ).pic = X.extendPic φ L.pic := rfl

end Line

namespace Space

@[simp] lemma id_pic (x : X.Pic) : Hom.pic (𝟙 X) x = x := by
  obtain ⟨L, rfl⟩ := Line.pic_surjective x
  rfl

@[simp] lemma comp_pic (g : Z ⟶ Y) (f : Y ⟶ X) (x : X.Pic) :
    (g ≫ f).pic x = g.pic (f.pic x) := by
  obtain ⟨L, rfl⟩ := Line.pic_surjective x
  rfl

section GroupCompat

variable [Space.Group (X := X)]

@[simp] theorem mapOne_zero (u : S →ₐ[A] T) : X.mapOne u 0 = 0 :=
  map_zero (X.mapOneAddHom u)

@[simp] theorem mapOne_add (u : S →ₐ[A] T) (f g : X S) :
    X.mapOne u (f + g) = X.mapOne u f + X.mapOne u g :=
  map_add (X.mapOneAddHom u) f g

@[simp] theorem mapOne_neg (u : S →ₐ[A] T) (f : X S) :
    X.mapOne u (-f) = -X.mapOne u f :=
  map_neg (X.mapOneAddHom u) f

@[simp] theorem mapOne_sub (u : S →ₐ[A] T) (f g : X S) :
    X.mapOne u (f - g) = X.mapOne u f - X.mapOne u g :=
  map_sub (X.mapOneAddHom u) f g

end GroupCompat

section GroupHomCompat

variable [Space.Group (X := Y)]

@[simp] theorem Hom.zero_apply {R : LR A} (x : X R) :
    (0 : X ⟶ Y) x = 0 := rfl

@[simp] theorem Hom.sub_apply (f g : X ⟶ Y) {R : LR A} (x : X R) :
    (f - g) x = f x - g x := rfl

@[simp] theorem Hom.comp_add (u : W ⟶ X) (f g : X ⟶ Y) :
    u ≫ (f + g) = (u ≫ f) + (u ≫ g) := rfl

@[simp] theorem Hom.comp_neg (u : W ⟶ X) (f : X ⟶ Y) :
    u ≫ (-f) = -(u ≫ f) := rfl

@[simp] theorem Hom.comp_sub (u : W ⟶ X) (f g : X ⟶ Y) :
    u ≫ (f - g) = (u ≫ f) - (u ≫ g) := rfl

@[simp] theorem Hom.base_add (f g : X ⟶ Y) (φ : A →+* B) :
    (f + g).base φ = f.base φ + g.base φ := rfl

theorem Hom.Additive.sub [Space.Group (X := X)] {u v : X ⟶ Y}
    (hu : u.Additive) (hv : v.Additive) : (u - v).Additive :=
  (additives X Y).sub_mem hu hv

end GroupHomCompat

end Space

end SpaceCompat

end Conjectures.Bsd.SeedEcTower.AG

section

/-! # Matrix bundles

Frames are chosen at every point; a bundle is its transition cocycle
on grid tests, and bundle maps are raw matrices satisfying naturality. -/



namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p : Type}

private lemma ringHom_map_zero {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (φ : F) : φ 0 = 0 :=
  map_zero φ

private lemma ringHom_map_one {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (φ : F) : φ 1 = 1 :=
  map_one φ

private lemma ringHom_map_add {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (φ : F) (x y : R) : φ (x + y) = φ x + φ y :=
  map_add φ x y

namespace Mat

section
variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S] (φ : F)

lemma map_zero : (0 : Matrix m n R).map φ = 0 :=
  Matrix.map_zero _ (ringHom_map_zero φ)

lemma map_one [DecidableEq m] : (1 : Matrix m m R).map φ = 1 :=
  Matrix.map_one _ (ringHom_map_zero φ) (ringHom_map_one φ)

lemma map_add (x y : Matrix m n R) : (x + y).map φ = x.map φ + y.map φ :=
  Matrix.map_add _ (ringHom_map_add φ) _ _

lemma map_smul (r : R) (x : Matrix m n R) : (r • x).map φ = φ r • x.map φ := by
  ext
  exact map_mul φ _ _

end

lemma fn_ext {f g : Matrix m n X.Fn}
    (h : ∀ {R} (x : X R), f.map (Fn.eval x) = g.map (Fn.eval x)) : f = g := by
  ext i j
  exact Fn.ext _ _ fun {R} x => Matrix.ext_iff.mpr (h x) i j

def fn (f : ∀ {R}, X R → Matrix m n R) : Matrix m n X.Fn :=
  Matrix.of fun i j => fun _ x => f x i j

@[simp] lemma fn_eval (f : ∀ {R}, X R → Matrix m n R) {R} (x : X R) :
    (fn f).map (Fn.eval x) = f x := rfl

end Mat

namespace Grid

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

def mat (M : ∀ i, Matrix m n (R i)) : Matrix m n S :=
  Matrix.of fun j k => g fun i => M i j k

lemma mat_apply (M : ∀ i, Matrix m n (R i)) (j k) :
    g.mat M j k = g (fun i => M i j k) := rfl

@[simp] lemma mat_one [DecidableEq m] :
    g.mat (fun _ => (1 : Matrix m m _)) = 1 := by
  ext j k
  simp only [mat_apply, Matrix.one_apply]
  split
  · exact map_one g
  · exact map_zero g

lemma mat_mul [Fintype n] (M : ∀ i, Matrix m n (R i)) (N : ∀ i, Matrix n p (R i)) :
    g.mat (fun i => M i * N i) = g.mat M * g.mat N := by
  ext j k
  simp only [mat_apply, Matrix.mul_apply]
  simp_rw [← map_mul, ← map_sum]
  congr 1
  ext
  simp

lemma mat_smul (r : ∀ i, R i) (M : ∀ i, Matrix m n (R i)) :
    g.mat (fun i => r i • M i) = g r • g.mat M := by
  ext j k
  exact map_mul g r _

end Grid

structure Bundle (X : Space A) (m : Type) [Fintype m] [DecidableEq m] where
  act : ∀ {S} (_ : X.Test S), Matrix m m S
  unit {S} (t : X.Test S) : IsUnit (act t)
  proj {ι : Type} (R : ι → LR A) (i : ι) (x) :
    act ⟨.proj R i,x⟩ = 1
  comp {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x) :
    act ⟨.thenMap f g,x⟩ =
      act ⟨g,fun j => X.map (f j) x⟩ * g.mat (fun j => act ⟨f j,x⟩)

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

namespace Bundle

lemma ext {V W : Bundle X m}
    (h : ∀ {S} (t : X.Test S), V.act t = W.act t) : V = W := by
  cases V; cases W; congr; funext S t; exact h _

def free (X : Space A) (m : Type) [Fintype m] [DecidableEq m] : Bundle X m where
  act _ := 1
  unit _ := isUnit_one
  proj _ _ _ := rfl
  comp _ _ _ := by simp

@[simp] lemma free_act {S} (t : X.Test S) : (free X m).act t = 1 := rfl

variable (V : Bundle X m) (W : Bundle X n) (P : Bundle X p)

def hom : Submodule X.Reg (Matrix n m X.Fn) :=
  { carrier := {f | ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt * V.act t = W.act t * f.map t.src}
    zero_mem' := fun _ t => by rw [Mat.map_zero, Mat.map_zero, Matrix.zero_mul, Matrix.mul_zero]
    , add_mem' := fun h k _ t => by
      rw [Mat.map_add, Mat.map_add, Matrix.add_mul, Matrix.mul_add, h t, k t]
    smul_mem' := fun r f h _ t => by
      change (r.val • f).map t.tgt * _ = _ * (r.val • f).map t.src
      rw [Mat.map_smul, Mat.map_smul, Matrix.smul_mul, Matrix.mul_smul, h t, r.property t] }

abbrev sects : Submodule X.Reg (Matrix m Unit X.Fn) := (free X Unit).hom V

lemma one_mem : 1 ∈ V.hom V := by
  intro S t
  rw [Mat.map_one, Mat.map_one, Matrix.one_mul, Matrix.mul_one]

variable {V W P} {f : Matrix n m X.Fn}

/-- Regularity condition for a raw matrix. -/
lemma mem_hom : f ∈ V.hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt * V.act t = W.act t * f.map t.src := Iff.rfl

lemma mem_hom_grid : f ∈ V.hom W ↔
    ∀ {ι : Type} {R : ι → LR A} {S} (g : Grid R S) (x),
      f.map (Fn.eval (X.map g x)) * V.act ⟨g,x⟩ =
        W.act ⟨g,x⟩ * g.mat (fun i => f.map (Fn.eval (x i))) :=
  ⟨fun h _ _ _ g x => h ⟨g,x⟩, fun h _ t => h t.grid t.x⟩

lemma mem_from_free : f ∈ (free X m).hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt = W.act t * f.map t.src := by
  simp [mem_hom]

lemma mem_sects {s : Matrix m Unit X.Fn} : s ∈ V.sects ↔
    ∀ ⦃S⦄ (t : X.Test S), s.map t.tgt = V.act t * s.map t.src := mem_from_free

lemma mem_free_free : f ∈ (free X m).hom (free X n) ↔ ∀ i j, f i j ∈ X.Reg := by
  simp only [mem_from_free, free_act, Matrix.one_mul]
  exact ⟨fun h i j _ t => Matrix.ext_iff.mpr (h t) i j,
    fun h _ t => Matrix.ext fun i j => h i j t⟩

lemma mul_mem {g : Matrix p n X.Fn} (hg : g ∈ W.hom P) (hf : f ∈ V.hom W) :
    g * f ∈ V.hom P := by
  intro S t
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, hf t,
    ← Matrix.mul_assoc, hg t, Matrix.mul_assoc]

lemma inv_mem (hf : f ∈ V.hom W) {g : Matrix m n X.Fn}
    (h : g * f = 1) (k : f * g = 1) : g ∈ W.hom V := by
  intro S t
  calc
    _ = (g.map t.tgt * W.act t) * (f * g).map t.src := by rw [k, Mat.map_one, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W.act t),
        ← hf t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, h,
        Mat.map_one, Matrix.one_mul]

variable (V)

def pull (u : Y ⟶ X) : Bundle Y m where
  act t := V.act (t.post u)
  unit _ := V.unit _
  proj _ _ _ := V.proj ..
  comp {ι κ R S T} g h x := by
    change V.act ⟨.thenMap g h, fun i => u (x i)⟩ =
      V.act ⟨h,fun j => u (Y.map (g j) x)⟩ * _
    rw [V.comp]
    simp_rw [u.natural]

section

variable (act : ∀ {S} (_ : X.Test S), Matrix m m S)

def UnitLaw : Prop := ∀ {S} (t : X.Test S), IsUnit (act t)

def ProjLaw : Prop := ∀ {ι : Type} (R : ι → LR A) (i : ι) (x),
    act ⟨.proj R i,x⟩ = 1

def CompLaw : Prop := ∀ {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x),
    act ⟨.thenMap f g,x⟩ =
      act ⟨g,fun j => X.map (f j) x⟩ * g.mat (fun j => act ⟨f j,x⟩)

/-- Constructor with proof fields factored as in `Space.mkFast`. -/
abbrev mkFast (h : UnitLaw act) (k : ProjLaw act) (l : CompLaw act) : Bundle X m :=
  @Bundle.mk _ _ _ _ _ _ @act
    (@id (UnitLaw act) @h) (@id (ProjLaw act) @k) (@id (CompLaw act) @l)

end

def base (φ : A →+* B) : Bundle (X.base φ) m :=
  mkFast (fun t => V.act t.restrict) (fun _ => V.unit _) (fun _ _ _ => V.proj ..)
    (fun g h x => V.comp (fun j => (g j).restrict φ) (h.restrict φ) x)

@[simp] lemma pull_act (u : Y ⟶ X) {S} (t : Y.Test S) :
    (V.pull u).act t = V.act (t.post u) := rfl

lemma base_act (φ : A →+* B) {S} (t : (X.base φ).Test S) :
    (V.base φ).act t = V.act t.restrict := rfl

lemma pull_free (u : Y ⟶ X) : (free X m).pull u = free Y m := rfl

lemma base_free (φ : A →+* B) : (free X m).base φ = free (X.base φ) m := rfl

variable {V}

lemma comap_mem (u : Y ⟶ X) (hf : f ∈ V.hom W) :
    f.map u.comap ∈ (V.pull u).hom (W.pull u) := by
  intro S t
  rw [show (f.map u.comap).map t.tgt = f.map (t.post u).tgt from
    Matrix.ext (fun _ _ => (t.tgt_post u _).symm)]
  exact hf _

lemma extend_mem (φ : A →+* B) (hf : f ∈ V.hom W) :
    f.map (X.extend φ) ∈ (V.base φ).hom (W.base φ) :=
  fun _ t => hf t.restrict

def mulLeft (hf : f ∈ V.hom W) (P : Bundle X p) :
    P.hom V →ₗ[X.Reg] P.hom W where
  toFun s := ⟨f * s.val, mul_mem hf s.property⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add ..)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul ..)

def mulRight (hf : f ∈ V.hom W) (P : Bundle X p) :
    W.hom P →ₗ[X.Reg] V.hom P where
  toFun s := ⟨s.val * f, mul_mem s.property hf⟩
  map_add' _ _ := Subtype.ext (Matrix.add_mul ..)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul ..)

variable (V W)

def homPull (u : Y ⟶ X) : V.hom W →ₗ[A] (V.pull u).hom (W.pull u) where
  toFun s := ⟨s.val.map u.comap, comap_mem u s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homBase (φ : A →+* B) : V.hom W →ₛₗ[φ] (V.base φ).hom (W.base φ) where
  toFun s := ⟨s.val.map (X.extend φ), extend_mem φ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Γpull (u : Y ⟶ X) : V.sects →ₗ[A] (V.pull u).sects :=
  homPull (free X Unit) V u

def Γbase (φ : A →+* B) : V.sects →ₛₗ[φ] (V.base φ).sects :=
  homBase (free X Unit) V φ

variable {V W}

def Γmap (hf : f ∈ V.hom W) : V.sects →ₗ[A] W.sects :=
  (mulLeft hf (free X Unit)).restrictScalars A

@[simp] lemma mulLeft_val (hf : f ∈ V.hom W) (s : P.hom V) :
    (mulLeft hf P s).val = f * s.val := rfl

@[simp] lemma mulRight_val (hf : f ∈ V.hom W) (s : W.hom P) :
    (mulRight hf P s).val = s.val * f := rfl

@[simp] lemma homPull_val (u : Y ⟶ X) (s : V.hom W) :
    (homPull V W u s).val = s.val.map u.comap := rfl

@[simp] lemma homBase_val (φ : A →+* B) (s : V.hom W) :
    (homBase V W φ s).val = s.val.map (X.extend φ) := rfl

@[simp] lemma Γpull_val (u : Y ⟶ X) (s : V.sects) :
    (Γpull V u s).val = s.val.map u.comap := rfl

@[simp] lemma Γbase_val (φ : A →+* B) (s : V.sects) :
    (Γbase V φ s).val = s.val.map (X.extend φ) := rfl

@[simp] lemma Γmap_val (hf : f ∈ V.hom W) (s : V.sects) :
    (Γmap hf s).val = f * s.val := rfl

variable (V)

/-- Tensor with a line, keeping the index type. -/
def twist (L : Line X) : Bundle X m where
  act {S} t := (L.act t : S) • V.act t
  unit {S} t := by
    rw [Algebra.smul_def]
    exact ((L.act t).isUnit.map (algebraMap S _)).mul (V.unit t)
  proj R i x := by rw [V.proj, L.proj, one_smul]
  comp g h x := by
    rw [V.comp, L.comp, Grid.mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

@[simp] lemma twist_act (L : Line X) {S} (t : X.Test S) :
    (V.twist L).act t = (L.act t : S) • V.act t := rfl

lemma twist_zero : V.twist 0 = V := ext fun _ => one_smul _ _

lemma twist_twist (L M : Line X) : (V.twist L).twist M = V.twist (L+M) := by
  apply ext
  intro S t
  rw [twist_act, twist_act, twist_act, smul_smul, mul_comm]
  rfl

lemma pull_twist (L : Line X) (u : Y ⟶ X) :
    (V.twist L).pull u = (V.pull u).twist (L.pull u) := rfl

lemma base_twist (L : Line X) (φ : A →+* B) :
    (V.twist L).base φ = (V.base φ).twist (L.base φ) := rfl

variable {V}

lemma twist_mem (L : Line X) (hf : f ∈ V.hom W) :
    f ∈ (V.twist L).hom (W.twist L) := by
  intro S t
  rw [twist_act, twist_act, Matrix.mul_smul, Matrix.smul_mul, hf t]

lemma hom_twist_twist (V : Bundle X m) (W : Bundle X n) (L : Line X) :
    (V.twist L).hom (W.twist L) = V.hom W := by
  apply le_antisymm
  · intro f hf
    simpa only [twist_twist, add_neg_cancel, twist_zero] using twist_mem (-L) hf
  · exact fun _ hf => twist_mem L hf

lemma smul_mem {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) (hf : f ∈ V.hom W) :
    s • f ∈ V.hom (W.twist L) := by
  intro S t
  rw [Mat.map_smul, Mat.map_smul, twist_act, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hf t, hs t]

lemma twist_left (V : Bundle X m) (W : Bundle X n) (L : Line X) :
    (V.twist L).hom W = V.hom (W.twist (-L)) := by
  rw [← hom_twist_twist (V.twist L) W (-L), twist_twist, add_neg_cancel, twist_zero]

end Bundle

namespace Line

variable (L M : Line X)

def bundle : Bundle X Unit where
  act t := Matrix.of fun _ _ => (L.act t).val
  unit t := by
    rw [show Matrix.of (fun (_ _ : Unit) => (L.act t).val) =
      (L.act t).val • 1 by ext; simp]
    exact ((Bundle.free X Unit).twist L).unit t
  proj _ _ _ := Matrix.ext fun _ _ => L.proj ..
  comp _ _ _ := by
    ext
    simp [Matrix.mul_apply]
    exact L.comp ..

@[simp] lemma bundle_act {S} (t : X.Test S) (i j : Unit) :
    L.bundle.act t i j = (L.act t : S) := rfl

lemma bundle_zero : (0 : Line X).bundle = Bundle.free X Unit := rfl

lemma pull_bundle (u : Y ⟶ X) :
    L.bundle.pull u = (L.pull u).bundle := rfl

lemma base_bundle (φ : A →+* B) :
    L.bundle.base φ = (L.base φ).bundle := rfl

lemma twist_bundle : L.bundle.twist M = (M+L).bundle := rfl

lemma mem_bundle_sects {s : Matrix Unit Unit X.Fn} :
    s ∈ L.bundle.sects ↔ s () () ∈ L.sects := by
  simp [Bundle.mem_sects, mem_sects, ← Matrix.ext_iff, Matrix.mul_apply]
  exact ⟨fun h _ t => h t (), fun h _ t _ => h t⟩

lemma free_twist : (Bundle.free X Unit).twist L = L.bundle := by
  rw [← bundle_zero, twist_bundle, add_zero]

lemma hom_bundle_left (V : Bundle X m) :
    L.bundle.hom V = (V.twist (-L)).sects := by
  rw [← free_twist, Bundle.twist_left]

lemma mem_bundle_hom {s : Matrix Unit Unit X.Fn} :
    s ∈ L.bundle.hom M.bundle ↔ s () () ∈ (M-L).sects := by
  rw [hom_bundle_left, twist_bundle, mem_bundle_sects, sub_eq_add_neg, add_comm]

def sectsEquivReg : L.sects ≃ₗ[X.Reg] L.bundle.sects where
  toFun s := ⟨Matrix.of fun _ _ => s.val, (mem_bundle_sects L).mpr s.property⟩
  invFun s := ⟨s.val () (), (mem_bundle_sects L).mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectsEquiv : L.sects ≃ₗ[A] L.bundle.sects :=
  L.sectsEquivReg.restrictScalars A

@[simp] lemma sectsEquiv_val (s : L.sects) :
    (L.sectsEquiv s).val = Matrix.of fun _ _ => s.val := rfl

@[simp] lemma sectsEquiv_symm_val (s : L.bundle.sects) :
    (L.sectsEquiv.symm s).val = s.val () () := rfl

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

section DoubleAndCurveCompat

namespace Conjectures.Bsd.SeedEcTower

namespace Double

variable {R S : Type} [CommRing R] [CommRing S] {m : R}

theorem decomp (z : Double m) :
    incl m z.re + incl m z.im * gen m = z := by
  ext <;> simp

theorem ringHom_ext {f g : Double m →+* S}
    (hincl : ∀ x, f (incl m x) = g (incl m x))
    (hgen : f (gen m) = g (gen m)) : f = g :=
  RingHom.ext fun z => by rw [← decomp z]; simp only [map_add, map_mul, hincl, hgen]

section Algebra

variable {A : Type} [CommRing A] [Algebra A R] [Algebra A S]

@[simp] theorem liftAlg_gen (f : R →ₐ[A] S) (y : S) (h : y ^ 2 = f m) :
    liftAlg f y h (gen m) = y :=
  lift_gen f.toRingHom y h

@[simp] theorem liftAlg_incl (f : R →ₐ[A] S) (y : S) (h : y ^ 2 = f m) (x : R) :
    liftAlg f y h (incl m x) = f x :=
  lift_incl f.toRingHom y h x

theorem algHom_ext {f g : Double m →ₐ[A] S}
    (hincl : ∀ x, f (incl m x) = g (incl m x))
    (hgen : f (gen m) = g (gen m)) : f = g :=
  AlgHom.toRingHom_injective (ringHom_ext hincl hgen)

end Algebra

section Poly

open Polynomial

variable {p : R[X]}

theorem incl_C (p : R[X]) (r : R) :
    incl p (C r) = algebraMap R (Double p) r := by
  rw [← Polynomial.algebraMap_eq]
  rfl

theorem ringHom_ext_poly {f g : Double p →+* S}
    (hc : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hx : f (incl p X) = g (incl p X))
    (hy : f (gen p) = g (gen p)) : f = g := by
  refine Double.ringHom_ext ?_ hy
  have h : f.comp (incl p) = g.comp (incl p) :=
    Polynomial.ringHom_ext (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, incl_C]
      exact hc r) hx
  exact DFunLike.congr_fun h

theorem algHom_ext_poly [Algebra R S] {f g : Double p →ₐ[R] S}
    (hx : f (incl p X) = g (incl p X))
    (hy : f (gen p) = g (gen p)) : f = g :=
  AlgHom.toRingHom_injective
    (ringHom_ext_poly (fun r => (f.commutes r).trans (g.commutes r).symm) hx hy)

end Poly

end Double

namespace Curve

open CategoryTheory AG AG.Space
open scoped nonZeroDivisors

variable {E : Curve} {R S : Type} [CommRing R] [CommRing S]

namespace Kum

@[simp] theorem pi_pair {ι : Type} {A : ι → Type} (K : ∀ i, Kum (A i)) (j i) :
    (pi K).pair j i = (K i).pair j := by cases j <;> rfl

end Kum

namespace Proj

theorem on_map (f : R →+* S) (x y : R) (h : E.On x y) :
    E.On (f x) (f y) := by
  unfold On at h ⊢
  simpa using congrArg f h

theorem map_x [IsLocalRing S] (f : R →+* S) (P : E.Proj R) :
    f P.x = (P.map f).x * (P.factor f : S) ^ 2 :=
  congrArg Raw.x (P.map_spec f)

theorem map_y [IsLocalRing S] (f : R →+* S) (P : E.Proj R) :
    f P.y = (P.map f).y * (P.factor f : S) ^ 3 :=
  congrArg Raw.y (P.map_spec f)

theorem map_z [IsLocalRing S] (f : R →+* S) (P : E.Proj R) :
    f P.z = (P.map f).z * (P.factor f : S) :=
  congrArg Raw.z (P.map_spec f)

@[simp] theorem pair_neg (P : E.Proj R) (i) : (-P).kum.pair i = P.kum.pair i := by
  rw [kum_neg]; cases i <;> rfl

theorem col_neg_pair (P Q : E.Proj R) (i j) :
    (P.col (-Q) i).pair j = (P.col Q j).pair i := by
  cases i <;> cases j <;> simp [col, colK, Kum.col, kum_neg, Kum.g, Kum.h, Kum.r]
  rw [sub_eq_add_neg]

end Proj

section RegularLift

variable {D : Type} [CommRing D]

private def RawEqnLocal (p : Raw D) (E : Curve) : Prop :=
  p.y ^ 2 = p.x ^ 3 + E.a * p.x * p.z ^ 4 + E.b * p.z ^ 6

private theorem RawEqnLocal.map {p : Raw D} (h : RawEqnLocal p E) (f : D →+* R) :
    RawEqnLocal (p.map f) E := by
  simpa [RawEqnLocal] using congrArg f (show p.y ^ 2 = _ from h)

open Polynomial in
private theorem raw_lift_local (f : D →+* R) (P : E.Proj R) :
    ∃ (B : Type) (_ : CommRing B) (i : D →+* B) (g : B →+* R) (p : Raw B),
      g.comp i = f ∧ p.map g = P.toRaw ∧ RawEqnLocal p E ∧ p.z ∈ B⁰ ∧
      (IsDomain D → IsDomain B) := by
  let z : D[X][X] := C Polynomial.X
  let m : D[X][X] := Polynomial.X ^ 3 + (E.a : D[X][X]) * Polynomial.X * z ^ 4 + (E.b : D[X][X]) * z ^ 6
  let e := eval₂RingHom (eval₂RingHom f P.z) P.x
  have ez : e z = P.z := by simp [e, z]
  have ex : e Polynomial.X = P.x := by simp [e]
  have ey : P.y ^ 2 = e m := by simpa [m, ex, ez] using P.eqn
  let p : Raw (Double m) := ⟨Double.incl m Polynomial.X, Double.gen m, Double.incl m z⟩
  refine ⟨Double m, inferInstance, (Double.incl m).comp (C.comp C),
    Double.lift e P.y ey, p, ?_, ?_, ?_, ?_, ?_⟩
  · ext d
    simp [e]
  · apply Raw.ext <;> simp [p, ex, ez]
  · simpa [p, m, RawEqnLocal] using Double.gen_sq m
  · apply Double.incl_regular
    apply mem_nonZeroDivisors_of_coeff_mem 0
    simpa [z] using (X_mem_nonZeroDivisors (R := D))
  · intro h
    apply Double.domain_poly
    have deg : m.natDegree = 3 := by
      unfold m z
      compute_degree!
    rw [deg]
    decide

variable [IsLocalRing R]

open IsLocalRing in
private theorem localize_lift_local (f : D →+* R) :
    ∃ (S : Type) (_ : CommRing S) (i : D →+* S) (g : S →+* R),
      IsLocalRing S ∧ IsLocalHom g ∧ g.comp i = f ∧
      (∀ x : D, x ∈ D⁰ → i x ∈ S⁰) ∧ (IsDomain D → IsDomain S) := by
  let p := Ideal.comap f (maximalIdeal R)
  let S := Localization.AtPrime p
  have hunit (x : D) : x ∈ p.primeCompl ↔ IsUnit (f x) := not_not
  have hu (x : p.primeCompl) : IsUnit (f x) := (hunit x).mp x.property
  let g : S →+* R := IsLocalization.lift hu
  have he (x) : g (algebraMap D S x) = f x := IsLocalization.lift_eq hu x
  refine ⟨S, inferInstance, algebraMap D S, g, inferInstance, ?_, RingHom.ext he,
    fun _ hx => IsLocalization.nonZeroDivisors_le_comap p.primeCompl S hx,
    fun _ => IsLocalization.isDomain_of_atPrime S p⟩
  constructor
  intro x hx
  obtain ⟨⟨y, d⟩, hd⟩ := IsLocalization.surj p.primeCompl x
  change x * algebraMap D S d = algebraMap D S y at hd
  have hh : IsUnit (f y) := by
    rw [← he, ← hd, map_mul, he]
    exact hx.mul (hu d)
  have hy := (IsLocalization.AtPrime.isUnit_to_map_iff S p y).mpr ((hunit y).mpr hh)
  rw [← hd] at hy
  exact isUnit_of_mul_isUnit_left hy

private theorem normalize_lift_local [IsLocalRing D] (g : D →+* R) [IsLocalHom g]
    {p : Raw D} (h : RawEqnLocal p E) {P : E.Proj R} (he : p.map g = P.toRaw)
    (hz : p.z ∈ D⁰) :
    ∃ Q : E.Proj D, Q.map g = P ∧ Q.z ∈ D⁰ := by
  have hp : p.Good E := by
    refine ⟨h, ?_⟩
    have ex : g p.x = P.x := congrArg Raw.x he
    have ez : g p.z = P.z := congrArg Raw.z he
    rcases P.x_or_z with hx | hz
    · exact coprime_left ((isUnit_map_iff g _).mp (ex.symm ▸ hx))
    · exact (coprime_left ((isUnit_map_iff g _).mp (ez.symm ▸ hz))).symm
  obtain ⟨⟨Q, a⟩, ha⟩ := hp.exists_scale
  change p = Q.scale a at ha
  rw [ha, Raw.scale_z, mul_mem_nonZeroDivisors] at hz
  rw [ha, Raw.map_scale, ← Q.toRaw_map_of_local g] at he
  exact ⟨Q, (Proj.scale_unique (a.isUnit.map g) isUnit_one
    (he.trans (Raw.scale_one _).symm)).1, hz.1⟩

private theorem lift_step_local (f : D →+* R) (P : E.Proj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (i : D →+* S) (g : S →+* R) (Q : E.Proj S),
      IsLocalHom g ∧ g.comp i = f ∧ Q.map g = P ∧ Q.z ∈ S⁰ ∧
      (IsDomain D → IsDomain S) := by
  obtain ⟨B, _, j, f', p, rfl, hp, he, hz, hd⟩ := raw_lift_local f P
  obtain ⟨S, _, i, g, _, hg, rfl, hz', hd'⟩ := localize_lift_local f'
  obtain ⟨Q, hq, hzq⟩ := normalize_lift_local g (he.map i) hp (hz' p.z hz)
  exact ⟨S, _, inferInstance, i.comp j, g, Q, hg, rfl, hq, hzq, fun h => hd' (hd h)⟩

theorem Proj.regular_lift (P : E.Proj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (i : R →+* S) (g : S →+* R) (Q : E.Proj S),
      IsLocalHom g ∧ g.comp i = RingHom.id R ∧ Q.map g = P ∧ Q.z ∈ S⁰ := by
  obtain ⟨S, _, _, i, g, Q, hg, he, hq, hz, _⟩ := lift_step_local (RingHom.id R) P
  exact ⟨S, _, inferInstance, i, g, Q, hg, he, hq, hz⟩

end RegularLift

section CurveSpaceCompat

variable (E : Curve) {A : Type} [CommRing A] {R S : LR A}

@[simp] theorem sx_apply (P : E.X A R) : E.sx A P = P.x := rfl
@[simp] theorem sy_apply (P : E.X A R) : E.sy A P = P.y := rfl
@[simp] theorem sz_apply (P : E.X A R) : E.sz A P = P.z := rfl

theorem mapOne_X (f : R →ₐ[A] S) (P : E.X A R) :
    (E.X A).mapOne f P = Proj.map f.toRingHom P := rfl

theorem theta_act (t : (E.X A).Test S) :
    (E.theta A).act t = (Proj.gridFactor t.grid t.x)⁻¹ := rfl

theorem theta_act_one (f : R →ₐ[A] S) (P : E.X A R) :
    (E.theta A).act ⟨.one f, fun _ => P⟩ = (Proj.factor f.toRingHom P)⁻¹ := rfl

private theorem mem_pow_theta_local (n : ℕ) (s : (E.X A).Fn)
    (h : ∀ {S} (t : (E.X A).Test S),
      t.src s = t.tgt s * (Proj.gridFactor t.grid t.x : S) ^ n) :
    s ∈ (n • E.theta A).sects := by
  intro S t
  rw [h, Line.nsmul_act, theta_act, inv_pow, mul_left_comm,
    ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]

variable (A)

theorem sx_mem : E.sx A ∈ (2 • E.theta A).sects :=
  E.mem_pow_theta_local _ _ fun t => congrArg Raw.x (Proj.grid_spec t.grid t.x)

theorem sy_mem : E.sy A ∈ (3 • E.theta A).sects :=
  E.mem_pow_theta_local _ _ fun t => congrArg Raw.y (Proj.grid_spec t.grid t.x)

theorem sz_mem : E.sz A ∈ (E.theta A).sects := by
  intro S t
  have h : t.src (E.sz A) = t.tgt (E.sz A) * (Proj.gridFactor t.grid t.x : S) :=
    congrArg Raw.z (Proj.grid_spec t.grid t.x)
  rw [h, theta_act, mul_left_comm, Units.inv_mul, mul_one]

@[simp] theorem origin_apply {R : LR A} (o : pt A R) :
    E.origin A o = (0 : E.Proj R) := rfl

@[simp] theorem theta_origin : (E.theta A).pull (E.origin A) = 0 := by
  apply Line.ext
  intro S t
  have h : Proj.gridFactor (E := E) t.grid (fun _ => 0) = 1 :=
    Units.ext (grid_zero E A t.grid).2
  change (Proj.gridFactor (E := E) t.grid (fun _ => 0))⁻¹ = 1
  rw [h, inv_one]

variable {E A} {Y : Space A}

theorem theta_of_affine (f : Y ⟶ E.X A)
    (h : ∀ {R} (y : Y R), IsUnit (f y).z) :
    (E.theta A).pull f = 0 := by
  have e : f.comap (E.sz A) = 1 :=
    Fn.ext _ _ fun y => (f y).z_eq_one (h y)
  have hm := (E.theta A).comap_mem f (E.sz_mem A)
  rw [e] at hm
  apply Line.ext
  intro S t
  apply Units.ext
  simpa using (hm t).symm

@[simp] theorem pull_zero_theta [E.Smooth A] (Y : Space A) :
    (E.theta A).pull (0 : Y ⟶ E.X A) = 0 := by
  change ((E.theta A).pull (E.origin A)).pull (Y.toPt) = 0
  rw [theta_origin]
  rfl

variable (E) [E.Smooth A]

theorem pic_poincare (x y : Y ⟶ E.X A) :
    (E.poincare x y).pic =
      (x + y).pic (E.theta A).pic - (x.pic (E.theta A).pic + y.pic (E.theta A).pic) := by
  rw [poincare, map_sub, map_add, Line.pic_pull, Line.pic_pull, Line.pic_pull]

@[simp] theorem pic_theta_zero :
    (0 : Y ⟶ E.X A).pic (E.theta A).pic = 0 := by
  rw [← Line.pic_pull, pull_zero_theta, map_zero]

end CurveSpaceCompat

end Curve

end Conjectures.Bsd.SeedEcTower

end DoubleAndCurveCompat
