import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat

/-!
Ported and adapted from openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0 License), OAI/NumberTheory/BSD/RADCOM/EC/*, adapted to
Conjectures.Bsd.SeedEcTower and toolchain v4.36.0.
-/

noncomputable section

section

/-! # Grid calculus and finite covers

A grid factors through any piece of the index set whose idempotent
maps to a unit. Given a finite cover, some piece qualifies. Hence tests
on sections, bundle maps, etc. localize to any finite covering family,
not even required monic. -/



namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {ι κ : Type} {R : ι → LR A} {S : LR A}
  {m : Type} [Fintype m] [DecidableEq m]

namespace Grid

/-- Inflate along a change of arity, projecting to a family of indices. -/
def pre (R : ι → LR A) (a : κ → ι) (g : Grid (fun j => R (a j)) S) : Grid R S :=
  thenMap (fun j => proj R (a j)) g

@[simp] lemma pre_apply (a : κ → ι) (g : Grid (fun j => R (a j)) S) (x : ∀ i, R i) :
    pre R a g x = g (fun j => x (a j)) := rfl

end Grid

section reindex

variable (a : κ → ι) (g : Grid (fun j => R (a j)) S) (x : ∀ i, X (R i))

@[simp] lemma Space.map_pre :
    X.map (Grid.pre R a g) x = X.map g (fun j => x (a j)) := by
  simp [Grid.pre]

@[simp] lemma Bundle.act_pre (V : Bundle X m) :
    V.act ⟨Grid.pre R a g,x⟩ = V.act ⟨g,fun j => x (a j)⟩ := by
  simp [Grid.pre, V.comp, V.proj]

@[simp] lemma Line.act_pre (L : Line X) :
    L.act ⟨Grid.pre R a g,x⟩ = L.act ⟨g,fun j => x (a j)⟩ :=
  Units.ext (Matrix.ext_iff.mpr (L.bundle.act_pre a g x) () ())

end reindex

namespace Grid

/-- Index subset selected by the grid. -/
def Large (g : Grid R S) (p : ι → Prop) : Prop :=
  ∃ h : Grid (fun i : Subtype p => R i) S, g = Grid.pre R Subtype.val h

lemma large_of_unit (g : Grid R S) (p : ι → Prop) (x : ∀ i, R i)
    (h : IsUnit (g x)) (hx : ∀ i, ¬ p i → x i = 0) : g.Large p := by
  classical
  let z (y : ∀ i : Subtype p, R i) (i : ι) : R i :=
    if hi : p i then y ⟨i,hi⟩ else 0
  have e (y : ∀ i, R i) : g y = g (z (fun i => y i)) := by
    apply h.mul_left_cancel
    rw [← map_mul, ← map_mul]
    congr 1
    ext i
    by_cases hi : p i
    · simp [z, hi]
    · simp [hx _ hi]
  let f : Grid (fun i : Subtype p => R i) S := {
    toFun y := g (z y)
    map_zero' := (e 0).symm.trans (map_zero g)
    map_one' := (e 1).symm.trans (map_one g)
    commutes' a := (e _).symm.trans (g.commutes a)
    map_add' _ _ := by
      rw [← map_add]; congr 1; ext i; by_cases hi : p i <;> simp [z,hi]
    map_mul' _ _ := by
      rw [← map_mul]; congr 1; ext i; by_cases hi : p i <;> simp [z,hi]
  }
  exact ⟨f, AlgHom.ext e⟩

lemma exists_large {J : Type*} [Finite J] (g : Grid R S)
    (p : J → ι → Prop) (h : ∀ i, ∃ j, p j i) : ∃ j, g.Large (p j) := by
  classical
  choose a ha using h
  letI := Fintype.ofFinite J
  let e (j : J) (i : ι) : R i := if a i = j then 1 else 0
  have : ∑ j, e j = (1 : ∀ i, R i) := by ext; simp [e]
  have : IsUnit (∑ j, g (e j)) := by rw [← map_sum, this, map_one]; exact isUnit_one
  obtain ⟨j,_,u⟩ := IsLocalRing.exists_of_isUnit_sum this
  refine ⟨j, g.large_of_unit _ _ u (fun i hi => ?_)⟩
  exact ite_eq_right (by rintro rfl; exact hi (ha i))

lemma arity_nonempty (g : Grid R S) : Nonempty ι := by
  by_contra! h
  exact zero_ne_one (α := S) (by rw [← map_zero g, ← map_one g, Subsingleton.elim 0 1])

end Grid

section covers

variable {J : Type*} [Finite J] {W : J → Space A}
  (u : ∀ j, W j ⟶ X)
  (cov : ∀ ⦃T⦄ (x : X T), ∃ j y, u j y = x)

include cov

/-- Reduce any tuple and grid to a lifted tuple after a change of arity. -/
lemma Space.exists_lift_grid (g : Grid R S) (x : ∀ i, X (R i)) :
    ∃ (j : J) (k : Type) (a : k → ι) (d : Grid (fun i => R (a i)) S)
      (y : ∀ i, W j (R (a i))),
      g = Grid.pre R a d ∧ (fun i => x (a i)) = fun i => u j (y i) := by
  let p (j : J) (i : ι) := ∃ y, u j y = x i
  obtain ⟨j,d,e⟩ := g.exists_large p (fun i => cov (x i))
  have : ∀ i : Subtype (p j), ∃ y, u j y = x i := fun i => i.2
  choose y hy using this
  exact ⟨j, _, Subtype.val, d, y, e, (funext hy).symm⟩

lemma Space.natural_of_cover (f : ∀ {T}, X T → Y T) (F : ∀ j, W j ⟶ Y)
    (h : ∀ j {T} (y : W j T), f (u j y) = F j y)
    (g : Grid R S) (x : ∀ i, X (R i)) :
    f (X.map g x) = Y.map g (fun i => f (x i)) := by
  obtain ⟨j,k,a,d,y,rfl,e⟩ := exists_lift_grid u cov g x
  rw [map_pre, map_pre, e, ← (u j).natural, h, (F j).natural]
  congr 1
  funext i
  exact (h j (y i)).symm.trans (congrArg f (congrFun e i).symm)

variable {n : Type} [Fintype n] [DecidableEq n] {V : Bundle X m} {P : Bundle X n}

lemma Bundle.mem_hom_of_family {f : Matrix n m X.Fn}
    (hf : ∀ j, f.map (u j).comap ∈ (V.pull (u j)).hom (P.pull (u j))) :
    f ∈ V.hom P := by
  rw [mem_hom_grid]
  intro ι R S g x
  obtain ⟨j,k,a,d,y,rfl,e⟩ := exists_lift_grid u cov g x
  rw [map_pre, act_pre, act_pre]
  suffices ∀ z : ∀ i, X (R (a i)), z = (fun i => u j (y i)) →
     f.map (Fn.eval (X.map d z)) * V.act ⟨d,z⟩ =
       P.act ⟨d,z⟩ * d.mat (fun i => f.map (Fn.eval (z i))) from this _ e
  rintro _ rfl
  rw [← (u j).natural]
  exact mem_hom_grid.mp (hf j) d y

lemma Line.mem_sects_of_family {L : Line X} {s : X.Fn}
    (hs : ∀ j, (u j).comap s ∈ (L.pull (u j)).sects) :
    s ∈ L.sects := by
  let f : Matrix Unit Unit X.Fn := Matrix.of fun _ _ => s
  apply (L.mem_bundle_sects (s := f)).mp
  exact Bundle.mem_hom_of_family u cov fun j => ((L.pull (u j)).mem_bundle_sects).mpr (hs j)

end covers

section

variable {n : Type} [Fintype n] [DecidableEq n] {V : Bundle X m} {P : Bundle X n}
  {f : Matrix n m X.Fn} {L : Line X} {s : X.Fn}

lemma Bundle.mem_hom_of_surjective (u : Y ⟶ X)
    (h : ∀ T, Function.Surjective (u (R := T)))
    (hf : f.map u.comap ∈ (V.pull u).hom (P.pull u)) : f ∈ V.hom P :=
  Bundle.mem_hom_of_family (W := fun _ : Unit => Y) (fun _ => u)
    (fun T x => ⟨(), h T x⟩) (fun _ => hf)

lemma Line.mem_sects_of_surjective (u : Y ⟶ X)
    (h : ∀ T, Function.Surjective (u (R := T)))
    (hs : u.comap s ∈ (L.pull u).sects) : s ∈ L.sects :=
  Line.mem_sects_of_family (W := fun _ : Unit => Y) (fun _ => u)
    (fun T x => ⟨(), h T x⟩) (fun _ => hs)

variable {J : Type*} (U : J → X.Subspace)
  (cov : ∀ ⦃T⦄ (x : X T), ∃ j, U j x)
include cov

lemma Space.Subspace.exists_lift ⦃T⦄ (x : X T) : ∃ j y, (U j).ι y = x := by
  obtain ⟨j,h⟩ := cov x
  exact ⟨j, ⟨x,h⟩, rfl⟩

variable [Finite J]

lemma Bundle.mem_hom_of_cover
    (hf : ∀ j, f.map (U j).ι.comap ∈ (V.pull (U j).ι).hom (P.pull (U j).ι)) :
    f ∈ V.hom P :=
  Bundle.mem_hom_of_family (fun j => (U j).ι) (Subspace.exists_lift U cov) hf

lemma Line.mem_sects_of_cover
    (hs : ∀ j, (U j).ι.comap s ∈ (L.pull (U j).ι).sects) :
    s ∈ L.sects :=
  Line.mem_sects_of_family (fun j => (U j).ι) (Subspace.exists_lift U cov) hs

lemma Space.mem_Reg_of_cover
    (hs : ∀ j, (U j).ι.comap s ∈ (U j).space.Reg) : s ∈ X.Reg :=
  Line.mem_zero.mp (Line.mem_sects_of_cover U cov (fun j => Line.mem_zero.mpr (hs j)))

end

namespace Space.Subspace

/-- Pointwise image. -/
def image (u : Y ⟶ X) : X.Subspace where
  mem x := ∃ y, u y = x
  map_mem g _ h := by
    choose y e using h
    exact ⟨Y.map g y, (u.natural g y).trans (congrArg _ (funext e))⟩

lemma image_apply (u : Y ⟶ X) {T} (x : X T) : image u x ↔ ∃ y, u y = x := Iff.rfl

/-- Equalizer. -/
def equalizer (u v : X ⟶ Y) : X.Subspace where
  mem x := u x = v x
  map_mem g _ h := by rw [u.natural, v.natural]; exact congrArg _ (funext h)

@[simp] lemma equalizer_apply (u v : X ⟶ Y) {T} (x : X T) :
    equalizer u v x ↔ u x = v x := Iff.rfl

instance : OrderBot X.Subspace where
  bot := ⟨fun _ => False, fun g _ h => h g.arity_nonempty.some⟩
  bot_le _ _ _ := False.elim

@[simp] lemma bot_apply {T} (x : X T) : ¬ (⊥ : X.Subspace) x := id

lemma map_mem_of_large (U : X.Subspace) (g : Grid R S) (x : ∀ i, X (R i))
    (h : g.Large (fun i => U (x i))) : U (X.map g x) := by
  obtain ⟨d,rfl⟩ := h
  rw [map_pre]
  exact U.map_mem d (fun i => i.2)

instance : SemilatticeSup X.Subspace where
  sup U V := {
    mem x := U x ∨ V x
    map_mem g x h := by
      let W : Bool → X.Subspace | false => U | true => V
      have : ∀ i, ∃ b, W b (x i) := fun i =>
        (h i).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
      obtain ⟨b,hb⟩ := g.exists_large _ this
      cases b
      · exact .inl (U.map_mem_of_large g x hb)
      · exact .inr (V.map_mem_of_large g x hb)
  }
  le_sup_left _ _ _ _ := Or.inl
  le_sup_right _ _ _ _ := Or.inr
  sup_le _ _ _ h k _ x a := Or.elim a (h x) (k x)

@[simp] lemma sup_apply (U V : X.Subspace) {T} (x : X T) :
    (U ⊔ V : X.Subspace) x ↔ U x ∨ V x := Iff.rfl

instance : DistribLattice X.Subspace where
  le_sup_inf U V W _ x := by simp [or_and_left]

instance : BoundedOrder X.Subspace where

end Space.Subspace

section unary

variable {T : LR A}

lemma Space.map_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    X.map (f.comp g) x = X.mapOne f (X.map g x) :=
  X.map_thenMap (fun _ => g) (.one f) x

variable {D : LR A}

lemma Space.mapOne_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    X.mapOne (g.comp f) x = X.mapOne g (X.mapOne f x) :=
  X.map_post (.one f) g (fun _ => x)

namespace Space

def Test.one (f : D →ₐ[A] S) (x : X D) : X.Test S := ⟨.one f,fun _ => x⟩

lemma Test.src_one (f : D →ₐ[A] S) (x : X D) (s : X.Fn) :
    (Test.one f x).src s = f (s x) := rfl

lemma Test.tgt_one (f : D →ₐ[A] S) (x : X D) (s : X.Fn) :
    (Test.one f x).tgt s = s (X.mapOne f x) := rfl

end Space

namespace Bundle

variable (V : Bundle X m)

lemma act_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    V.act ⟨f.comp g,x⟩ = V.act (.one f (X.map g x)) * (V.act ⟨g,x⟩).map f :=
  V.comp (fun _ => g) (.one f) x

@[simp] lemma act_one_id (x : X D) : V.act (.one (.id A D) x) = 1 :=
  V.proj (fun _ : Unit => D) () _

lemma act_one_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    V.act (.one (g.comp f) x) =
      V.act (.one g (X.mapOne f x)) * (V.act (.one f x)).map g :=
  V.act_post (.one f) g (fun _ => x)

lemma map_sect_one {s : Matrix m Unit X.Fn} (hs : s ∈ V.sects)
    (f : D →ₐ[A] S) (x : X D) :
    s.map (Fn.eval (X.mapOne f x)) =
      V.act (.one f x) * (s.map (Fn.eval x)).map f :=
  mem_sects.mp hs (.one f x)

end Bundle

namespace Line

variable (L : Line X)

lemma act_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    (L.act ⟨f.comp g,x⟩ : T) =
      (L.act (.one f (X.map g x)) : T) * f (L.act ⟨g,x⟩) :=
  L.comp (fun _ => g) (.one f) x

@[simp] lemma act_one_id (x : X D) : L.act (.one (.id A D) x) = 1 :=
  Units.ext (L.proj (fun _ : Unit => D) () _)

lemma act_one_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    (L.act (.one (g.comp f) x) : T) =
      (L.act (.one g (X.mapOne f x)) : T) * g (L.act (.one f x)) :=
  L.act_post (.one f) g (fun _ => x)

lemma map_sect_one {s : X.Fn} (hs : s ∈ L.sects) (f : D →ₐ[A] S) (x : X D) :
    s (X.mapOne f x) = (L.act (.one f x) : S) * f (s x) :=
  hs (.one f x)

end Line

variable {P : ι → LR A}

def Grid.preOne (g : Grid P S) (f : ∀ i, R i →ₐ[A] P i) : Grid R S :=
  Grid.thenMap (fun i => (f i).comp (Grid.proj R i)) g

variable (g : Grid P S) (f : ∀ i, R i →ₐ[A] P i) (x : ∀ i, X (R i))

@[simp] lemma Grid.preOne_apply (z : ∀ i, R i) :
    g.preOne f z = g (fun i => f i (z i)) := rfl

lemma Space.map_preOne :
    X.map (g.preOne f) x = X.map g (fun i => X.mapOne (f i) (x i)) := by
  simp [Grid.preOne, map_post]

lemma Bundle.act_preOne (V : Bundle X m) :
    V.act ⟨g.preOne f,x⟩ =
      V.act ⟨g,fun i => X.mapOne (f i) (x i)⟩ *
        g.mat (fun i => V.act (.one (f i) (x i))) := by
  simp [Grid.preOne, V.comp, act_post, map_post, V.proj]

lemma Line.act_preOne (L : Line X) :
    (L.act ⟨g.preOne f,x⟩ : S) =
      (L.act ⟨g,fun i => X.mapOne (f i) (x i)⟩ : S) *
        g (fun i => L.act (.one (f i) (x i))) := by
  simp [Grid.preOne, L.comp, act_post, map_post, L.proj]

end unary

end Conjectures.Bsd.SeedEcTower.AG

end


section

/-! # Affine spaces and their universal property -/



namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

namespace Space

/-- A morphism bijective on points yields an isomorphism. -/
def Hom.isoOfBijective (f : X ⟶ Y) (h : ∀ R, Function.Bijective (f (R := R))) : X ≅ Y where
  hom := f
  inv := {
    app {R} := (Equiv.ofBijective _ (h R)).symm
    natural {ι R S} g x := by
      apply (h S).1
      rw [f.natural]
      have e (T) (y : Y T) : f ((Equiv.ofBijective _ (h T)).symm y) = y :=
        Equiv.apply_symm_apply (Equiv.ofBijective _ (h T)) y
      simp_rw [e]
  }
  hom_inv_id := Hom.ext _ _ fun {_} x =>
    Equiv.symm_apply_apply (Equiv.ofBijective _ (h _)) x
  inv_hom_id := Hom.ext _ _ fun {_} x =>
    Equiv.apply_symm_apply (Equiv.ofBijective _ (h _)) x

@[simp] lemma Hom.isoOfBijective_hom (f : X ⟶ Y)
    (h : ∀ R, Function.Bijective (f (R := R))) : (f.isoOfBijective h).hom = f := rfl

lemma bijective_hom (e : X ≅ Y) (R) : Function.Bijective (e.hom (R := R)) :=
  ⟨Function.LeftInverse.injective (g := e.inv (R := R)) (inv_hom_apply e),
    fun y => ⟨_, hom_inv_apply e y⟩⟩

def prodIso {W : Space A} (e : X ≅ Y) (d : Z ≅ W) : X.prod Z ≅ Y.prod W where
  hom := e.hom.prod d.hom
  inv := e.inv.prod d.inv
  hom_inv_id := Hom.ext _ _ fun x => Prod.ext (inv_hom_apply e x.1) (inv_hom_apply d x.2)
  inv_hom_id := Hom.ext _ _ fun x => Prod.ext (hom_inv_apply e x.1) (hom_inv_apply d x.2)

def evalReg {R} (x : X R) : X.Reg →ₐ[A] R := (Fn.eval x).comp X.Reg.val

@[simp] lemma evalReg_apply {R} (x : X R) (s : X.Reg) : evalReg x s = s.val x := rfl

end Space

open Space

/-- Affine spectrum of an algebra. -/
abbrev Spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Space A where
  pts R := B →ₐ[A] R
  map g x := g.comp (AlgHom.pi x)
  map_proj _ _ _ := rfl
  map_thenMap _ _ _ := rfl

namespace Spec

variable [Algebra A B] [Algebra A C]

/-- Raw coordinates on an affine. -/
def coord (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] (Spec A B).Fn where
  toFun b _ x := x b
  map_one' := Fn.ext _ _ fun x => map_one x
  map_zero' := Fn.ext _ _ fun x => map_zero x
  map_mul' b c := Fn.ext _ _ fun x => map_mul x b c
  map_add' b c := Fn.ext _ _ fun x => map_add x b c
  commutes' a := Fn.ext _ _ fun x => x.commutes a

@[simp] lemma coord_apply {R} (b : B) (x : Spec A B R) : coord A B b x = x b := rfl

lemma coord_mem (A : Type) [CommRing A] [Algebra A B] (b : B) :
    coord A B b ∈ (Spec A B).Reg :=
  fun _ _ => rfl

def reg (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] (Spec A B).Reg :=
  (coord A B).codRestrict _ (coord_mem A)

@[simp] lemma reg_val (A : Type) [CommRing A] [Algebra A B] (b : B) :
    (reg A B b).val = coord A B b := rfl

def lift (φ : B →ₐ[A] X.Reg) : X ⟶ Spec A B where
  app x := (evalReg x).comp φ
  natural g x := AlgHom.ext fun b => (φ b).prop ⟨g,x⟩

@[simp] lemma lift_apply (φ : B →ₐ[A] X.Reg) {R} (x : X R) (b : B) :
    lift φ x b = (φ b).val x := rfl

def homEquiv : (X ⟶ Spec A B) ≃ (B →ₐ[A] X.Reg) where
  toFun f := f.reg.comp (reg A B)
  invFun := lift
  left_inv _ := rfl
  right_inv _ := rfl

def map (φ : B →ₐ[A] C) : Spec A C ⟶ Spec A B where
  app x := x.comp φ
  natural _ _ := rfl

@[simp] lemma map_apply (φ : B →ₐ[A] C) {R} (x : Spec A C R) :
    map φ x = x.comp φ := rfl

def iso (e : B ≃ₐ[A] C) : Spec A C ≅ Spec A B where
  hom := map e.toAlgHom
  inv := map e.symm.toAlgHom
  hom_inv_id := Hom.ext _ _ fun x => AlgHom.ext fun b =>
    congrArg (fun c => x c) (e.apply_symm_apply b)
  inv_hom_id := Hom.ext _ _ fun x => AlgHom.ext fun b =>
    congrArg (fun c => x c) (e.symm_apply_apply b)

/-- Tautological point. -/
def taut (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    pt B ⟶ (Spec A B).base (algebraMap A B) where
  app {R} _ := ⟨algebraMap B R, fun _ => rfl⟩
  natural g _ := AlgHom.ext fun b => (g.commutes b).symm

/-- Graph of the tautological point. -/
def pair (B : Type) [CommRing B] [Algebra A B] (X : Space A) :
    X.base (algebraMap A B) ⟶ ((Spec A B).prod X).base (algebraMap A B) :=
  Hom.pair (toPt _ ≫ taut A B) (𝟙 _)

/-- Affine chart associated to a tuple. -/
def chart {ι : Type} {R : ι → LR A} (x : ∀ i, X (R i)) :
    Spec A (∀ i, R i) ⟶ X where
  app g := X.map g x
  natural g y := X.map_thenMap y g x

@[simp] lemma chart_apply {ι : Type} {R : ι → LR A} (x : ∀ i, X (R i))
    {S} (g : Spec A (∀ i, R i) S) :
    chart x g = X.map g x := rfl

def atPt {R : LR A} (x : X R) : Spec A R ⟶ X where
  app f := X.mapOne f x
  natural g y := X.map_thenMap (fun i => Grid.one (y i)) g _

@[simp] lemma atPt_apply {R : LR A} (x : X R) {S} (f : Spec A R S) :
    atPt x f = X.mapOne f x := rfl

def ptIso (A : Type) [CommRing A] : pt A ≅ Spec A A where
  hom := taut A A
  inv := toPt _
  hom_inv_id := rfl
  inv_hom_id := Hom.ext _ _ fun x => AlgHom.ext fun a =>
    (x.commutes a).symm

end Spec

namespace Space

/-- Isomorphic to an affine spectrum. -/
def IsAffine (X : Space A) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Nonempty (X ≅ Spec A B)

lemma IsAffine.of_iso (h : X.IsAffine) (e : X ≅ Y) : Y.IsAffine := by
  obtain ⟨B, _, _, ⟨d⟩⟩ := h
  exact ⟨B, _, _, ⟨e.symm ≪≫ d⟩⟩

lemma IsAffine.spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (Spec A B).IsAffine :=
  ⟨B, _, _, ⟨Iso.refl _⟩⟩

lemma IsAffine.pt (A : Type) [CommRing A] : (pt A).IsAffine :=
  ⟨A, _, _, ⟨Spec.ptIso A⟩⟩

variable {φ : A →+* B} {W : Space B}

def sigmaPts (f : W ⟶ X.base φ) : (Σ (R : LR B), W R) → Σ (R : LR A), X R :=
  fun ⟨R,x⟩ => ⟨R.restrict φ, f x⟩

def sigmaTest (f : W ⟶ X.base φ) :
    (Σ (R : LR B), W.Test R) → Σ (R : LR A), X.Test R :=
  fun ⟨R,t⟩ => ⟨R.restrict φ, (t.post f).restrict⟩

/-- A morphism presenting the same space over a different base. -/
structure IsRelIso (f : W ⟶ X.base φ) : Prop where
  pts : Function.Bijective (sigmaPts f)
  tests : Function.Surjective (sigmaTest f)

end Space

end Conjectures.Bsd.SeedEcTower.AG

end


section

/-! # Regular functions on affine spectra

If a scalar vanishes on all local-ring tests where a given submonoid is
invertible, it is killed by one denominator. Testing grids yields the
same conclusion with a uniform denominator for functions on spaces.

Apply to show the ideal of denominators clearing a regular function on
an affine spectrum is not contained in any maximal ideal. -/



namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {D : Type} [Monoid D]

namespace Spec

variable [Algebra A B]

abbrev stalk (A : Type) [CommRing A] [Algebra A B]
    (p : Ideal B) [p.IsPrime] : LR A :=
  LR.of A (Localization.AtPrime p)

def germ (A : Type) [CommRing A] [Algebra A B] (p : Ideal B) [p.IsPrime] :
    Spec A B (stalk A p) :=
  IsScalarTower.toAlgHom A B (Localization.AtPrime p)

lemma exists_mul_eq_zero (s : D →* B) (z : B)
    (h : ∀ {R} (x : Spec A B R), (∀ d, IsUnit (x (s d))) → x z = 0) :
    ∃ d, s d * z = 0 := by
  by_contra! hn
  let I : Ideal B := LinearMap.ker (LinearMap.mulRight B z)
  obtain ⟨p,hp,hle,hdis⟩ := I.exists_le_prime_disjoint (MonoidHom.mrange s)
    (Set.disjoint_left.mpr (by rintro _ hx ⟨d,rfl⟩; exact hn d hx))
  have eval := h (germ A p) fun d =>
    IsLocalization.map_units (Localization.AtPrime p)
      (⟨s d, fun hd => Set.disjoint_left.mp hdis hd ⟨d,rfl⟩⟩ : p.primeCompl)
  obtain ⟨w,hw⟩ :=
    (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) z).mp eval
  exact w.property (hle hw)

lemma coord_injective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    Function.Injective (coord A B) := by
  rw [injective_iff_map_eq_zero]
  intro b h
  obtain ⟨_,e⟩ := exists_mul_eq_zero (A := A) (1 : Unit →* B) b (fun x _ =>
    congrArg (Fn.eval x) h |>.trans (map_zero _))
  simpa using e

end Spec

namespace Space

/-- Uniform annihilation: if every grid sending all denominators to units
sends a raw function to zero, one denominator annihilates it globally. -/
lemma Fn.exists_mul_eq_zero (s : D →* X.Fn) (f : X.Fn)
    (h : ∀ {S} (t : X.Test S), (∀ d, IsUnit (t.src (s d))) → t.src f = 0) :
    ∃ d, s d * f = 0 := by
  by_contra! hn
  have : ∀ d, ∃ R, ∃ x : X R, s d x * f x ≠ 0 := by
    intro d
    by_contra! k
    exact hn d (Fn.ext _ _ fun _ => k _ _)
  choose R x hx using this
  let ev := AlgHom.pi fun d => Fn.eval (x d)
  obtain ⟨d,hd⟩ := Spec.exists_mul_eq_zero (A := A) (ev.toMonoidHom.comp s) (ev f)
    (fun g => h ⟨g,x⟩)
  exact hx d (congrFun hd d)

end Space

namespace Spec

variable [Algebra A B]
variable {f : (Spec A B).Fn}

/-- Factorization through the stalk point. -/
lemma exists_germ (p : Ideal B) [p.IsPrime] {S} (x : Spec A B S)
    (h : ∀ d : p.primeCompl, IsUnit (x d)) :
    ∃ g : stalk A p →ₐ[A] S, (Spec A B).mapOne g (germ A p) = x := by
  let g : Localization.AtPrime p →ₐ[A] S := IsLocalization.liftAlgHom h
  refine ⟨g, AlgHom.ext fun b => ?_⟩
  change g (algebraMap B (Localization.AtPrime p) b) = x b
  exact IsLocalization.lift_eq (g := x.toRingHom) h b

lemma exists_mul_eq_zero_of_germ (hf : f ∈ (Spec A B).Reg)
    (p : Ideal B) [p.IsPrime] (h : f (germ A p) = 0) :
    ∃ d : p.primeCompl, coord A B d * f = 0 := by
  refine Fn.exists_mul_eq_zero ((coord A B).toMonoidHom.comp p.primeCompl.subtype) f ?_
  rintro S ⟨g,x⟩ u
  rw [← hf]
  obtain ⟨k,e⟩ := exists_germ p ((Spec A B).map g x) u
  change f ((Spec A B).map g x) = 0
  rw [← e]
  exact (hf ⟨.one k,fun _ => germ A p⟩).trans
    (show k (f (germ A p)) = 0 from (congrArg k h).trans (map_zero k))

end Spec

/-- Ideal-of-denominators argument. -/
lemma clear_to_one {R : Type*} [CommRing R] (P : R → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P b → P (a*b))
    (loc : ∀ (p : Ideal R) [p.IsMaximal], ∃ d : p.primeCompl, P d) : P 1 := by
  let I : Ideal R := { carrier := {r | P r}, zero_mem' := zero, add_mem' := add _ _, smul_mem' := mul }
  by_contra h
  have hI : I ≠ ⊤ := fun e => h (show 1 ∈ I by rw [e]; trivial)
  obtain ⟨p,hp,hle⟩ := I.exists_le_maximal hI
  obtain ⟨d,hd⟩ := loc p
  exact d.property (hle hd)

namespace Spec

variable [Algebra A B] {f : (Spec A B).Fn}

lemma exists_coord (hf : f ∈ (Spec A B).Reg) : ∃ b, coord A B b = f := by
  let P := fun d => ∃ b, coord A B b = coord A B d * f
  suffices P 1 by simpa [P]
  apply clear_to_one
  · exact ⟨0, by rw [map_zero, zero_mul]⟩
  · rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by rw [map_add, hx, hy, map_add, add_mul]⟩
  · rintro a b ⟨x,hx⟩
    exact ⟨a*x, by rw [map_mul, hx, map_mul, mul_assoc]⟩
  · intro p hp
    obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj p.primeCompl
      (S := Localization.AtPrime p) (f (germ A p))
    obtain ⟨e,he⟩ := exists_mul_eq_zero_of_germ
      ((Spec A B).Reg.sub_mem ((Spec A B).Reg.mul_mem (coord_mem A (d : B)) hf)
        (coord_mem A b))
      p (sub_eq_zero.mpr ((mul_comm _ _).trans hd))
    exact ⟨e*d, e*b, by
      rw [mul_sub, sub_eq_zero] at he
      rw [map_mul, Submonoid.coe_mul, map_mul, mul_assoc, he]⟩

lemma reg_bijective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    Function.Bijective (reg A B) := by
  refine ⟨fun _ _ h => coord_injective A B (congrArg Subtype.val h), fun f => ?_⟩
  obtain ⟨b,h⟩ := exists_coord f.property
  exact ⟨b, Subtype.ext h⟩

def regEquiv (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B ≃ₐ[A] (Spec A B).Reg :=
  AlgEquiv.ofBijective _ (reg_bijective A B)

@[simp] lemma regEquiv_apply (b : B) : regEquiv A B b = reg A B b := rfl

end Spec

namespace Space

def regIso (e : X ≅ Y) : Y.Reg ≃ₐ[A] X.Reg where
  __ := e.hom.reg
  invFun := e.inv.reg
  left_inv _ := Subtype.ext (Fn.ext _ _ fun y =>
    congrArg _ (hom_inv_apply e y))
  right_inv _ := Subtype.ext (Fn.ext _ _ fun x =>
    congrArg _ (inv_hom_apply e x))

/-- Affine coordinates along an isomorphism. -/
def coordinates [Algebra A B] (e : X ≅ Spec A B) : B ≃ₐ[A] X.Reg :=
  (Spec.regEquiv A B).trans (regIso e)

@[simp] lemma coordinates_apply [Algebra A B] (e : X ≅ Spec A B) (b : B)
    {R} (x : X R) : (coordinates e b).val x = e.hom x b := rfl

lemma IsAffine.small (h : X.IsAffine) : Small.{0} X.Reg := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  exact small_of_surjective (coordinates e).surjective

open Function

lemma IsAffine.bijective (h : X.IsAffine) (R : LR A) :
    Bijective (evalReg (X := X) (R := R)) := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  rw [← ((coordinates e).symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.of_comp_iff']
  exact bijective_hom e R

def isoOfEval [Algebra A B] (e : B ≃ₐ[A] X.Reg)
    (h : ∀ R, Bijective (evalReg (X := X) (R := R))) :
    X ≅ Spec A B :=
  (Spec.lift e.toAlgHom).isoOfBijective fun R =>
    (e.symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.comp (h R)

lemma isAffine_iff :
    X.IsAffine ↔ Small.{0} X.Reg ∧ ∀ R, Bijective (evalReg (X := X) (R := R)) := by
  refine ⟨fun h => ⟨h.small,h.bijective⟩, ?_⟩
  rintro ⟨_,h⟩
  exact ⟨_, _, _, ⟨isoOfEval (Shrink.algEquiv A X.Reg) h⟩⟩

lemma pt_reg_bijective (A : Type) [CommRing A] :
    Bijective (algebraMap A (pt A).Reg) :=
  (coordinates (Spec.ptIso A)).bijective

lemma IsAffine.reg_injective (h : X.IsAffine) :
    Injective (fun f : Y ⟶ X => f.reg) := by
  intro f g e
  apply Hom.ext
  intro R y
  apply (h.bijective R).1
  exact congrArg (fun u => (evalReg y).comp u) e

lemma IsAffine.exists_hom (h : X.IsAffine) (u : X.Reg →ₐ[A] Y.Reg) :
    ∃ f : Y ⟶ X, f.reg = u := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  let g := Spec.lift (u.comp (coordinates e).toAlgHom)
  refine ⟨g ≫ e.inv, AlgHom.ext ?_⟩
  intro s
  obtain ⟨b,rfl⟩ := (coordinates e).surjective s
  refine Subtype.ext (Fn.ext _ _ fun y => ?_)
  exact congrArg (fun x => x b) (hom_inv_apply e (g y))

def IsAffine.isoOfReg (h : X.IsAffine) (k : Y.IsAffine)
    (f : Y ⟶ X) (hf : Bijective f.reg) : Y ≅ X :=
  f.isoOfBijective (by
    intro R
    rw [← (h.bijective R).of_comp_iff']
    exact ((AlgEquiv.ofBijective f.reg hf).symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.comp
      (k.bijective R))

end Space

namespace Space

/-- Generated by a tuple. -/
def Bounded (X : Space A) : Prop :=
  ∃ (ι : Type) (R : ι → LR A) (x : ∀ i, X (R i)),
    ∀ ⦃S⦄ (y : X S), ∃ g : Grid R S, X.map g x = y

lemma Bounded.of_surjective (h : X.Bounded) (u : X ⟶ Y)
    (hu : ∀ S, Function.Surjective (u (R := S))) : Y.Bounded := by
  obtain ⟨ι,R,x,hx⟩ := h
  refine ⟨ι,R,fun i => u (x i), ?_⟩
  intro S y
  obtain ⟨z,rfl⟩ := hu S y
  obtain ⟨g,rfl⟩ := hx z
  exact ⟨g, (u.natural g x).symm⟩

lemma Bounded.spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (Spec A B).Bounded := by
  let I := {p : Ideal B // p.IsPrime}
  let R := fun p : I => @Spec.stalk B _ A _ _ p.val p.property
  let x := fun p : I => @Spec.germ B _ A _ _ p.val p.property
  refine ⟨I,R,x,?_⟩
  intro S y
  let p := (IsLocalRing.maximalIdeal S).comap y
  let i : I := ⟨p,inferInstance⟩
  obtain ⟨g,hg⟩ := Spec.exists_germ p y
    (fun d => IsLocalRing.notMem_maximalIdeal.mp d.property)
  exact ⟨g.comp (Grid.proj R i),hg⟩

lemma IsAffine.bounded (h : X.IsAffine) : X.Bounded := by
  obtain ⟨B,_,_,⟨e⟩⟩ := h
  exact (Bounded.spec A B).of_surjective e.inv fun S => (bijective_hom e.symm S).2

lemma Bounded.exists_affine (h : X.Bounded) :
    ∃ (Y : Space A) (u : Y ⟶ X), Y.IsAffine ∧ ∀ S, Function.Surjective (u (R := S)) := by
  obtain ⟨ι,R,x,hx⟩ := h
  exact ⟨_, Spec.chart x, IsAffine.spec .., @hx⟩

lemma Bounded.of_cover {J : Type} (U : J → X.Subspace)
    (cov : ∀ ⦃S⦄ (x : X S), ∃ j, U j x)
    (h : ∀ j, (U j).space.Bounded) : X.Bounded := by
  choose ι R x hx using h
  let T : (Σ j, ι j) → LR A := fun p => R p.1 p.2
  let y : ∀ p, X (T p) := fun p => (x p.1 p.2).1
  refine ⟨_, T,y,?_⟩
  intro S z
  obtain ⟨j,hj⟩ := cov z
  obtain ⟨g,hg⟩ := hx j ⟨z,hj⟩
  refine ⟨Grid.thenMap (fun i => Grid.proj T ⟨j,i⟩) g, ?_⟩
  simp only [map_thenMap,map_proj]
  exact congrArg Subtype.val hg

lemma Bounded.small (h : X.Bounded) : Small.{0} X.Reg := by
  obtain ⟨Y,u,hY,h⟩ := h.exists_affine
  have := hY.small
  apply small_of_injective (f := u.reg)
  intro s t e
  refine Subtype.ext (Fn.ext _ _ ?_)
  intro R x
  obtain ⟨y,rfl⟩ := h R x
  exact congrArg (evalReg y) e

end Space

end Conjectures.Bsd.SeedEcTower.AG

end


section

/-! # Operations on affine spaces -/



namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

namespace Space
open Function
open scoped TensorProduct

/-- Obtain affineness and compute regular functions by expressing points
as algebra maps (large coordinate algebra version). -/
lemma affine_of_rep {R : Type*} [CommRing R] [Algebra A R] [Small.{0} R]
    (u : R →ₐ[A] X.Reg)
    (h : ∀ S, Bijective (fun x : X S => (evalReg x).comp u)) :
    X.IsAffine ∧ Bijective u := by
  let e := Shrink.algEquiv.{0} A R
  let iso := (Spec.lift (u.comp e.toAlgHom)).isoOfBijective (fun S =>
    (e.symm.arrowCongr (AlgEquiv.refl (A₁ := S))).bijective.comp (h S))
  exact ⟨⟨_, _, _, ⟨iso⟩⟩, (e.bijective.of_comp_iff u).mp (coordinates iso).bijective⟩

def prodReg (X Y : Space A) : X.Reg ⊗[A] Y.Reg →ₐ[A] (X.prod Y).Reg :=
  Algebra.TensorProduct.lift (fst X Y).reg (snd X Y).reg (fun _ _ => Commute.all ..)

lemma prodReg_tmul (x : X.Reg) (y : Y.Reg) :
    prodReg X Y (x ⊗ₜ y) = (fst X Y).reg x * (snd X Y).reg y := by
  apply Algebra.TensorProduct.lift_tmul

open Algebra.TensorProduct in
private lemma prod_aux (hX : X.IsAffine) (hY : Y.IsAffine) :
    (X.prod Y).IsAffine ∧ Bijective (prodReg X Y) := by
  have := hX.small
  have := hY.small
  apply affine_of_rep
  intro S
  let f := fun x : X.prod Y S => (evalReg x).comp (prodReg X Y)
  have left (x) : (f x).comp includeLeft = evalReg x.1 := by
    apply AlgHom.ext
    intro a
    simp only [f, AlgHom.comp_apply, includeLeft_apply, prodReg_tmul, map_one, mul_one]
    rfl
  have right (x) : (f x).comp includeRight = evalReg x.2 := by
    apply AlgHom.ext
    intro a
    simp only [f, AlgHom.comp_apply, includeRight_apply, prodReg_tmul, map_one, one_mul]
    rfl
  change Bijective f
  constructor
  · intro x y e
    exact Prod.ext ((hX.bijective S).1 (by rw [← left, ← left, e]))
      ((hY.bijective S).1 (by rw [← right, ← right, e]))
  · intro g
    obtain ⟨x,hx⟩ := (hX.bijective S).2 (g.comp includeLeft)
    obtain ⟨y,hy⟩ := (hY.bijective S).2 (g.comp includeRight)
    exact ⟨(x,y), Algebra.TensorProduct.ext ((left _).trans hx) ((right _).trans hy)⟩

lemma IsAffine.prod (hX : X.IsAffine) (hY : Y.IsAffine) : (X.prod Y).IsAffine :=
  (prod_aux hX hY).1

lemma IsAffine.prodReg_bijective (hX : X.IsAffine) (hY : Y.IsAffine) :
    Bijective (prodReg X Y) :=
  (prod_aux hX hY).2

section

def baseReg (X : Space A) (B : Type) [CommRing B] [Algebra A B] :
    B ⊗[A] X.Reg →ₐ[B] (X.base (algebraMap A B)).Reg :=
  let φ := algebraMap A B
  letI : Algebra A (X.base φ).Reg := ((algebraMap B _).comp φ).toAlgebra
  have : IsScalarTower A B (X.base φ).Reg := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  AlgHom.liftEquiv A B X.Reg (X.base φ).Reg ⟨X.extendReg φ, fun _ => rfl⟩

variable [Algebra A B]

lemma baseReg_tmul (b : B) (x : X.Reg) :
    X.baseReg B (b ⊗ₜ x) = b • X.extendReg (algebraMap A B) x := rfl

private lemma base_aux (h : X.IsAffine) :
    (X.base (algebraMap A B)).IsAffine ∧ Bijective (X.baseReg B) := by
  have := h.small
  apply affine_of_rep
  intro S
  letI : Algebra A S := (S.restrict (algebraMap A B)).alg
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← (AlgHom.liftEquiv A B X.Reg S).symm.bijective.of_comp_iff']
  refine (congrArg Bijective (funext ?_)).mp (h.bijective (S.restrict (algebraMap A B)))
  intro x
  apply AlgHom.ext
  intro a
  exact congrArg (evalReg x) (show X.extendReg (algebraMap A B) a = X.baseReg B (1 ⊗ₜ a) by
    rw [baseReg_tmul, one_smul])

lemma IsAffine.baseReg_bijective (h : X.IsAffine)
    (B : Type) [CommRing B] [Algebra A B] : Bijective (X.baseReg B) :=
  (base_aux h).2

end

lemma IsAffine.base (h : X.IsAffine) (φ : A →+* B) : (X.base φ).IsAffine :=
  letI := φ.toAlgebra
  (base_aux (B := B) h).1

lemma Bounded.prod (hX : X.Bounded) (hY : Y.Bounded) : (X.prod Y).Bounded := by
  obtain ⟨_,u,H,h⟩ := hX.exists_affine
  obtain ⟨_,v,K,k⟩ := hY.exists_affine
  refine (H.prod K).bounded.of_surjective (u.prod v) ?_
  rintro S ⟨x,y⟩
  obtain ⟨x,rfl⟩ := h S x
  obtain ⟨y,rfl⟩ := k S y
  exact ⟨(x,y),rfl⟩

lemma Bounded.base (h : X.Bounded) (φ : A →+* B) : (X.base φ).Bounded := by
  obtain ⟨_,u,H,k⟩ := h.exists_affine
  exact (H.base φ).bounded.of_surjective (u.base φ) (fun S => k (S.restrict φ))

section pi

variable {I J : Type}

def piEmptyIso (F : I → Space A) [IsEmpty I] : pi F ≅ pt A :=
  (toPt _).isoOfBijective (fun _ =>
    ⟨fun _ _ _ => funext isEmptyElim, fun _ => ⟨fun i => isEmptyElim i, rfl⟩⟩)

def piOptionIso (F : Option I → Space A) :
    pi F ≅ (F none).prod (pi fun i => F (some i)) :=
  ((proj F none).pair (Hom.pi (fun i => proj F (some i)))).isoOfBijective
    (fun S => (Equiv.piOptionEquivProd (β := fun i => F i S)).bijective)

def piIndexIso (e : I ≃ J) (F : J → Space A) :
    pi F ≅ pi (fun i => F (e i)) :=
  (Hom.pi (fun i => proj F (e i))).isoOfBijective
    (fun S => (Equiv.piCongrLeft (fun j => F j S) e).symm.bijective)

lemma IsAffine.pi [Finite I] (F : I → Space A) (h : ∀ i, (F i).IsAffine) :
    (pi F).IsAffine := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    exact (ih _ (fun i => h (e i))).of_iso (piIndexIso e F).symm
  | h_empty =>
    exact (IsAffine.pt A).of_iso (piEmptyIso F).symm
  | h_option ih =>
    exact ((h none).prod (ih _ (fun i => h (some i)))).of_iso (piOptionIso F).symm

end pi

section closed

/-- Common zero locus. -/
def closed (s : Set X.Reg) : X.Subspace where
  mem x := ∀ f ∈ s, evalReg x f = 0
  map_mem g x h f hf := by
    exact (f.property ⟨g,x⟩).trans (show g (fun i => evalReg (x i) f) = 0 by
      rw [show (fun i => evalReg (x i) f) = 0 from funext fun i => h i f hf, map_zero])

lemma closed_apply (s : Set X.Reg) {S} (x : X S) :
    closed s x ↔ ∀ f ∈ s, evalReg x f = 0 := Iff.rfl

lemma closed_span_le (s : Set X.Reg) :
    Ideal.span s ≤ RingHom.ker (closed s).ι.reg :=
  Ideal.span_le.mpr (fun _ hf =>
    show (closed s).ι.reg _ = 0 from Subtype.ext (Fn.ext _ _ fun x => x.2 _ hf))

private lemma closed_aux (h : X.IsAffine) (s : Set X.Reg) :
    (closed s).space.IsAffine ∧ Surjective (closed s).ι.reg ∧
      RingHom.ker (closed s).ι.reg = Ideal.span s := by
  have := h.small
  have : Small.{0} (X.Reg ⧸ Ideal.span s) :=
    small_of_surjective (Ideal.Quotient.mkₐ_surjective A _)
  let π := Ideal.Quotient.mkₐ A (Ideal.span s)
  let u := Ideal.Quotient.liftₐ _ (closed s).ι.reg (fun _ hf => closed_span_le s hf)
  have hz (f) : π f = 0 ↔ f ∈ Ideal.span s := Ideal.Quotient.eq_zero_iff_mem
  have hh : (closed s).space.IsAffine ∧ Bijective u := by
    apply affine_of_rep
    intro S
    constructor
    · intro x y e
      exact Subtype.ext ((h.bijective S).1 (congrArg (AlgHom.comp · π) e))
    · intro g
      obtain ⟨x,e⟩ := (h.bijective S).2 (g.comp π)
      have hx : closed s x := by
        intro f hf
        rw [e, AlgHom.comp_apply, (hz f).mpr (Ideal.subset_span hf), map_zero]
      exact ⟨⟨x,hx⟩, Ideal.Quotient.algHom_ext A e⟩
  refine ⟨hh.1, hh.2.2.comp (Ideal.Quotient.mkₐ_surjective A _),
    le_antisymm ?_ (closed_span_le s)⟩
  intro f hf
  apply (hz f).mp
  exact hh.2.1 (hf.trans (map_zero u).symm)

lemma IsAffine.closed (h : X.IsAffine) (s : Set X.Reg) :
    (closed s).space.IsAffine :=
  (closed_aux h s).1

lemma IsAffine.closed_surjective (h : X.IsAffine) (s : Set X.Reg) :
    Surjective (Space.closed s).ι.reg :=
  (closed_aux h s).2.1

lemma IsAffine.closed_ker (h : X.IsAffine) (s : Set X.Reg) :
    RingHom.ker (Space.closed s).ι.reg = Ideal.span s :=
  (closed_aux h s).2.2

end closed

section invert

/-- Locus inverting a submonoid. -/
def invert (M : Submonoid X.Reg) : X.Subspace where
  mem x := ∀ f ∈ M, IsUnit (evalReg x f)
  map_mem g x h f hf := by
    have e : evalReg (X.map g x) f = g (fun i => evalReg (x i) f) :=
      f.property ⟨g,x⟩
    rw [e]
    apply IsUnit.map
    exact ⟨⟨_,fun i => ↑((h i f hf).unit⁻¹), funext (fun i => Units.mul_inv (h i f hf).unit),
      funext (fun i => Units.inv_mul (h i f hf).unit)⟩,rfl⟩

lemma invert_apply (M : Submonoid X.Reg) {S} (x : X S) :
    invert M x ↔ ∀ f ∈ M, IsUnit (evalReg x f) := Iff.rfl

lemma reg_unit_iff (f : X.Reg) :
    IsUnit f ↔ ∀ ⦃S⦄ (x : X S), IsUnit (evalReg x f) := by
  refine ⟨fun h _ x => h.map (evalReg x), fun h => ?_⟩
  have u : IsUnit f.val := (Fn.isUnit_iff _).mpr (@h)
  let g := (u.unit⁻¹).val
  have e : f.val * g = 1 := Units.mul_inv u.unit
  have hg : g ∈ X.Reg := by
    intro S t
    apply (u.map t.tgt).mul_left_cancel
    rw [← map_mul, e, map_one, f.property t, ← map_mul, e, map_one]
  have eg : f * (⟨g,hg⟩ : X.Reg) = 1 := Subtype.ext e
  exact ⟨⟨f, _, eg, (mul_comm _ _).trans eg⟩,rfl⟩

private lemma invert_aux (h : X.IsAffine) (M : Submonoid X.Reg) :
    (invert M).space.IsAffine ∧
      (letI := (invert M).ι.reg.toRingHom.toAlgebra; IsLocalization M (invert M).space.Reg) := by
  have := h.small
  have : Small.{0} (Localization M) := small_of_surjective Localization.mkHom_surjective
  let π := Algebra.algHom A X.Reg (Localization M)
  have um (f : M) : IsUnit ((invert M).ι.reg f) :=
    (reg_unit_iff _).mpr (fun _ x => x.2 _ f.property)
  let u : Localization M →ₐ[A] (invert M).space.Reg := IsLocalization.liftAlgHom um
  have eu (f : X.Reg) : u (π f) = (invert M).ι.reg f :=
    IsLocalization.lift_eq (g := (invert M).ι.reg.toRingHom) um f
  have hh : (invert M).space.IsAffine ∧ Bijective u := by
    apply affine_of_rep
    intro S
    have e (x : (invert M).space S) :
        ((evalReg x).comp u).comp π = evalReg x.1 :=
      AlgHom.ext fun f => congrArg (evalReg x) (eu f)
    constructor
    · intro x y k
      exact Subtype.ext ((h.bijective S).1
        ((e x).symm.trans ((congrArg (AlgHom.comp · π) k).trans (e y))))
    · intro g
      obtain ⟨x,hx⟩ := (h.bijective S).2 (g.comp π)
      have k : invert M x := by
        intro f hf
        rw [hx, AlgHom.comp_apply]
        exact (IsLocalization.map_units (Localization M) (⟨f,hf⟩ : M)).map g
      exact ⟨⟨x,k⟩, IsLocalization.algHom_ext M ((e _).trans hx)⟩
  letI := (invert M).ι.reg.toRingHom.toAlgebra
  let g : Localization M →ₐ[X.Reg] (invert M).space.Reg := ⟨u.toRingHom, eu⟩
  exact ⟨hh.1, IsLocalization.isLocalization_of_algEquiv M (AlgEquiv.ofBijective g hh.2)⟩

lemma IsAffine.invert (h : X.IsAffine) (M : Submonoid X.Reg) :
    (invert M).space.IsAffine := (invert_aux h M).1

lemma IsAffine.isLocalization (h : X.IsAffine) (M : Submonoid X.Reg) :
    letI := (Space.invert M).ι.reg.toRingHom.toAlgebra
    IsLocalization M (Space.invert M).space.Reg := (invert_aux h M).2

end invert

end Space

end Conjectures.Bsd.SeedEcTower.AG

end


section

/-!
# Pointwise closed subfunctors

A minimal closedness predicate: after pullback to each local-ring point,
membership is given by equations in the ring. Useful for density arguments.
-/

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A} {R S : LR A}

namespace Space.Subspace

/-- Membership is given by equations on local-ring charts. -/
def PointClosed (Z : X.Subspace) : Prop :=
  ∀ ⦃R⦄ (x : X R), ∃ s : Set R, ∀ {S : LR A} (f : R →ₐ[A] S),
    Z (X.mapOne f x) ↔ ∀ r ∈ s, f r = 0

namespace PointClosed

variable {Z : X.Subspace}

theorem pull (h : Z.PointClosed) (p : Y ⟶ X) : (Z.pull p).PointClosed := by
  intro R y
  obtain ⟨s, hs⟩ := h (p y)
  exact ⟨s, fun f => by rw [pull_apply, p.natural_one, hs]⟩

theorem base (h : Z.PointClosed) (φ : A →+* B) : (Z.base φ).PointClosed := by
  intro R x
  obtain ⟨s, hs⟩ := h (R := R.restrict φ) x
  refine ⟨s, fun {S} f => ?_⟩
  exact hs (S := S.restrict φ) ⟨f.toRingHom, fun a => f.commutes (φ a)⟩

theorem top : (⊤ : X.Subspace).PointClosed :=
  fun _ _ => ⟨∅, fun _ => by simp⟩

/-- Reflect membership by a collectively detecting family. -/
theorem detect (h : Z.PointClosed) (x : X R)
    (hd : ∀ r : R, (∀ (S : LR A) (f : R →ₐ[A] S), Z (X.mapOne f x) → f r = 0) → r = 0) :
    Z x := by
  obtain ⟨s, hs⟩ := h x
  rw [← mapOne_id x, hs]
  intro r hr
  exact hd r (fun S f hf => (hs f).mp hf r hr)

theorem of_mapOne (h : Z.PointClosed) {x : X R} {f : R →ₐ[A] S}
    (hf : Function.Injective f) (hx : Z (X.mapOne f x)) : Z x :=
  h.detect x fun _ hr => hf ((hr S f hx).trans (map_zero f).symm)

end PointClosed
end Space.Subspace

namespace Line

variable {L : Line X} {s : X.Fn}

theorem pointClosed_V (hs : s ∈ L.sects) : (L.V hs).PointClosed := by
  intro R x
  refine ⟨{s x}, ?_⟩
  intro S f
  let t : X.Test S := ⟨.one f, fun _ => x⟩
  change t.tgt s = 0 ↔ _
  rw [hs t, (L.act t).isUnit.mul_right_eq_zero]
  simp only [Set.mem_singleton_iff, forall_eq]
  rfl

end Line

end Conjectures.Bsd.SeedEcTower.AG

end
