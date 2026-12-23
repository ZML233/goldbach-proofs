import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Bsd.ClosureP01SheetUpTheory.Sheet

noncomputable section

private theorem pOneSubtraction {source target : Type*} [AddCommGroup source]
    [AddCommGroup target] (arrow : source →+ target) (left right : source) :
    arrow (left - right) = arrow left - arrow right := map_sub arrow left right

private theorem pOneAddition {source target : Type*} [AddCommGroup source]
    [AddCommGroup target] (arrow : source →+ target) (left right : source) :
    arrow (left + right) = arrow left + arrow right := map_add arrow left right

section P01BuilderSeed

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w

structure Preadd (O : Type u) (Hom : O → O → Type v)
    [∀ A B, AddCommGroup (Hom A B)] where
  id (A) : Hom A A
  comp {A B C} : Hom B C → Hom A B → Hom A C
  plus : O → O → O
  inl (A B) : Hom A (plus A B)
  inr (A B) : Hom B (plus A B)
  fst (A B) : Hom (plus A B) A
  snd (A B) : Hom (plus A B) B
  id_comp {A B} (f : Hom A B) : comp (id B) f = f
  comp_id {A B} (f : Hom A B) : comp f (id A) = f
  comp_assoc {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp (comp h g) f = comp h (comp g f)
  comp_add {A B C} (h : Hom B C) (f g : Hom A B) :
    comp h (f + g) = comp h f + comp h g
  distributeAfter {A B C} (f g : Hom B C) (h : Hom A B) :
    comp (f + g) h = comp f h + comp g h
  fst_inl (A B) : comp (fst A B) (inl A B) = id A
  fst_inr (A B) : comp (fst A B) (inr A B) = 0
  snd_inl (A B) : comp (snd A B) (inl A B) = 0
  snd_inr (A B) : comp (snd A B) (inr A B) = id B
  biprod (A B) : comp (inl A B) (fst A B) + comp (inr A B) (snd A B) = id (plus A B)

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

structure Seed (P : Preadd O Hom) (Cut : O → Type w)
    [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)] where
  map {A B} : Hom A B → Cut A → Cut B
  comap {A B} : Hom A B → Cut B → Cut A
  gc {A B} (f : Hom A B) (u v) : map f u ≤ v ↔ u ≤ comap f v
  map_id {A} (u : Cut A) : map (P.id A) u = u
  map_comp {A B C} (f : Hom B C) (g : Hom A B) (u) :
    map (P.comp f g) u = map f (map g u)
  map_zero (A B) (u) : map (0 : Hom A B) u = ⊥
  map_sub {A B} (f g : Hom A B) (u) : map (f - g) u ≤ map f u ⊔ map g u


namespace Preadd

variable (system : Preadd O Hom)

@[simp] theorem identityLeft {source target} (arrow : Hom source target) :
    system.comp (system.id target) arrow = arrow := system.id_comp arrow

@[simp] theorem identityRight {source target} (arrow : Hom source target) :
    system.comp arrow (system.id source) = arrow := system.comp_id arrow

@[simp] theorem simplify_fst_inl (left right) :
    system.comp (system.fst left right) (system.inl left right) = system.id left :=
  system.fst_inl left right

@[simp] theorem simplify_fst_inr (left right) :
    system.comp (system.fst left right) (system.inr left right) = 0 :=
  system.fst_inr left right

@[simp] theorem simplify_snd_inl (left right) :
    system.comp (system.snd left right) (system.inl left right) = 0 :=
  system.snd_inl left right

@[simp] theorem simplify_snd_inr (left right) :
    system.comp (system.snd left right) (system.inr left right) = system.id right :=
  system.snd_inr left right

end Preadd

section
variable {preadd : Preadd O Hom} {cuts : O → Type w}
  [∀ index, Lattice (cuts index)] [∀ index, BoundedOrder (cuts index)] (seedData : Seed preadd cuts)

@[simp] theorem Seed.mapIdentity {point} (entry : cuts point) :
    seedData.map (preadd.id point) entry = entry := seedData.map_id entry

@[simp] theorem Seed.mapZero (source target) (entry : cuts source) :
    seedData.map (0 : Hom source target) entry = ⊥ := seedData.map_zero source target entry

end

namespace Seed

variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

def WeakPB (s : Seed P Cut) : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A C) (g : Hom B C) (u : Cut A) (v : Cut B),
    s.map f u ≤ s.map g v →
      ∃ (D : O) (p : Hom D A) (q : Hom D B) (w : Cut D),
        s.map p w = u ∧ s.map q w ≤ v ∧ s.map (P.comp f p - P.comp g q) w = ⊥

universe x

structure Model (s : Seed P Cut) where
  El : O → Type x
  [group : ∀ A, AddCommGroup (El A)]
  act {A B} : Hom A B → El A →+ El B
  sub {A} : Cut A → AddSubgroup (El A)
  act_id (A) : act (P.id A) = AddMonoidHom.id _
  act_comp {A B C} (f : Hom B C) (g : Hom A B) :
    act (P.comp f g) = (act f).comp (act g)
  act_add {A B} (f g : Hom A B) : act (f + g) = act f + act g
  sub_le {A} (u v : Cut A) : sub u ≤ sub v ↔ u ≤ v
  sub_top (A) : sub (⊤ : Cut A) = ⊤
  sub_bot (A) : sub (⊥ : Cut A) = ⊥
  sub_inf {A} (u v : Cut A) : sub (u ⊓ v) = sub u ⊓ sub v
  sub_map {A B} (f : Hom A B) (u : Cut A) : sub (s.map f u) = (sub u).map (act f)
  sub_comap {A B} (f : Hom A B) (v : Cut B) : sub (s.comap f v) = (sub v).comap (act f)

instance {seedInfo : Seed P Cut} (modelValue : Model seedInfo) (point : O) :
    AddCommGroup (modelValue.El point) := modelValue.group point

def Model.Intersection {s : Seed P Cut} (m : Model s) : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ a, (∀ w ∈ S, a ∈ m.sub w) → a ∈ m.sub v

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeed

section P01BuilderSeedBasic

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd

variable (P : Preadd O Hom) {A B C : O}

def compL (h : Hom B C) : Hom A B →+ Hom A C :=
  AddMonoidHom.mk' _ (P.comp_add h)

def compR (h : Hom A B) : Hom B C →+ Hom A C :=
  AddMonoidHom.mk' (fun f => P.comp f h) (fun f g => P.distributeAfter f g h)

@[simp] theorem comp_zero (h : Hom B C) (A) :
    P.comp h (0 : Hom A B) = 0 := map_zero (P.compL h)

@[simp] theorem zero_comp (h : Hom A B) (C) :
    P.comp (0 : Hom B C) h = 0 := map_zero (P.compR h)

theorem comp_sub (h : Hom B C) (f g : Hom A B) :
    P.comp h (f - g) = P.comp h f - P.comp h g := map_sub (P.compL h) f g

theorem sub_comp (f g : Hom B C) (h : Hom A B) :
    P.comp (f - g) h = P.comp f h - P.comp g h := map_sub (P.compR h) f g

theorem comp_neg (h : Hom B C) (f : Hom A B) :
    P.comp h (-f) = -P.comp h f := map_neg (P.compL h) f

theorem neg_comp (f : Hom B C) (h : Hom A B) :
    P.comp (-f) h = -P.comp f h := map_neg (P.compR h) f

end Preadd

namespace Seed
variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B : O}

theorem galois (f : Hom A B) : GaloisConnection (s.map f) (s.comap f) := fun u v => s.gc f u v

theorem monotone_map (f : Hom A B) : Monotone (s.map f) := (s.galois f).monotone_l
theorem monotone_comap (f : Hom A B) : Monotone (s.comap f) := (s.galois f).monotone_u

@[simp] theorem map_bot (f : Hom A B) : s.map f ⊥ = ⊥ := (s.galois f).l_bot
@[simp] theorem comap_top (f : Hom A B) : s.comap f ⊤ = ⊤ := (s.galois f).u_top

theorem map_sup (f : Hom A B) (u v) : s.map f (u ⊔ v) = s.map f u ⊔ s.map f v :=
  (s.galois f).l_sup

@[simp] theorem map_neg (f : Hom A B) (u) : s.map (-f) u = s.map f u := by
  have a (g : Hom A B) : s.map (-g) u ≤ s.map g u := by
    simpa [s.map_zero] using s.map_sub 0 g u
  exact le_antisymm (a f) (by simpa using a (-f))

theorem map_add (f g : Hom A B) (u) : s.map (f + g) u ≤ s.map f u ⊔ s.map g u := by
  simpa using s.map_sub f (-g) u

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedBasic

section P01BuilderPreaddPlus

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd
variable (P : Preadd O Hom)
variable {A B C D : O}

def pair (f : Hom C A) (g : Hom C B) : Hom C (P.plus A B) :=
  P.comp (P.inl A B) f + P.comp (P.inr A B) g

def copair (f : Hom A C) (g : Hom B C) : Hom (P.plus A B) C :=
  P.comp f (P.fst A B) + P.comp g (P.snd A B)

@[simp] theorem fst_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.fst A B) (P.pair f g) = f := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem snd_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.snd A B) (P.pair f g) = g := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem copair_inl (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inl A B) = f := by
  simp [copair, distributeAfter, comp_assoc]

@[simp] theorem copair_inr (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inr A B) = g := by
  simp [copair, distributeAfter, comp_assoc]

theorem pair_comp (f : Hom C A) (g : Hom C B) (h : Hom D C) :
    P.comp (P.pair f g) h = P.pair (P.comp f h) (P.comp g h) := by
  simp [pair, distributeAfter, comp_assoc]

theorem comp_copair (h : Hom C D) (f : Hom A C) (g : Hom B C) :
    P.comp h (P.copair f g) = P.copair (P.comp h f) (P.comp h g) := by
  simp [copair, comp_add, comp_assoc]

theorem copair_pair (f : Hom A D) (g : Hom B D) (i : Hom C A) (j : Hom C B) :
    P.comp (P.copair f g) (P.pair i j) = P.comp f i + P.comp g j := by
  simp [copair, distributeAfter, comp_assoc]

@[simp] theorem pair_fst_snd (A B) :
    P.pair (P.fst A B) (P.snd A B) = P.id _ := P.biprod A B

@[simp] theorem copair_inl_inr (A B) :
    P.copair (P.inl A B) (P.inr A B) = P.id _ := P.biprod A B

@[simp] theorem pair_eta (f : Hom C (P.plus A B)) :
    P.pair (P.comp (P.fst A B) f) (P.comp (P.snd A B) f) = f := by
  rw [← pair_comp, pair_fst_snd, id_comp]

@[simp] theorem copair_eta (f : Hom (P.plus A B) C) :
    P.copair (P.comp f (P.inl A B)) (P.comp f (P.inr A B)) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id]

theorem pair_ext {f g : Hom C (P.plus A B)}
    (h₁ : P.comp (P.fst A B) f = P.comp (P.fst A B) g)
    (h₂ : P.comp (P.snd A B) f = P.comp (P.snd A B) g) : f = g := by
  rw [← P.pair_eta f, h₁, h₂, pair_eta]

theorem copair_ext {f g : Hom (P.plus A B) C}
    (h₁ : P.comp f (P.inl A B) = P.comp g (P.inl A B))
    (h₂ : P.comp f (P.inr A B) = P.comp g (P.inr A B)) : f = g := by
  rw [← P.copair_eta f, h₁, h₂, copair_eta]

def plusMap (f : Hom A C) (g : Hom B D) : Hom (P.plus A B) (P.plus C D) :=
  P.pair (P.comp f (P.fst A B)) (P.comp g (P.snd A B))

@[simp] theorem fst_plusMap (f : Hom A C) (g : Hom B D) :
    P.comp (P.fst C D) (P.plusMap f g) = P.comp f (P.fst A B) := P.fst_pair ..

@[simp] theorem snd_plusMap (f : Hom A C) (g : Hom B D) :
    P.comp (P.snd C D) (P.plusMap f g) = P.comp g (P.snd A B) := P.snd_pair ..

@[simp] theorem plusMap_inl (f : Hom A C) (g : Hom B D) :
    P.comp (P.plusMap f g) (P.inl A B) = P.comp (P.inl C D) f := by
  simp [plusMap, pair, distributeAfter, comp_assoc]

@[simp] theorem plusMap_inr (f : Hom A C) (g : Hom B D) :
    P.comp (P.plusMap f g) (P.inr A B) = P.comp (P.inr C D) g := by
  simp [plusMap, pair, distributeAfter, comp_assoc]

@[simp] theorem plusMap_pair (f : Hom A C) (g : Hom B D)
    {X} (i : Hom X A) (j : Hom X B) :
    P.comp (P.plusMap f g) (P.pair i j) = P.pair (P.comp f i) (P.comp g j) := by
  simp [plusMap, pair_comp, comp_assoc]

@[simp] theorem copair_plusMap {X} (i : Hom C X) (j : Hom D X) (f : Hom A C) (g : Hom B D) :
    P.comp (P.copair i j) (P.plusMap f g) = P.copair (P.comp i f) (P.comp j g) := by
  simp [copair, distributeAfter, comp_assoc]

@[simp] theorem plusMap_id (A B) :
    P.plusMap (P.id A) (P.id B) = P.id _ := by simp [plusMap]

theorem plusMap_comp {E F} (i : Hom C E) (j : Hom D F) (f : Hom A C) (g : Hom B D) :
    P.plusMap (P.comp i f) (P.comp j g) = P.comp (P.plusMap i j) (P.plusMap f g) := by
  simp [plusMap, pair_comp, comp_assoc]

end Preadd

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderPreaddPlus

section P01BuilderSeedPlus

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

theorem unit (f : Hom A B) (u) : u ≤ s.comap f (s.map f u) :=
  (s.gc f _ _).mp le_rfl

theorem counit (f : Hom A B) (v) : s.map f (s.comap f v) ≤ v :=
  (s.gc f _ _).mpr le_rfl

theorem comap_inf (f : Hom A B) (v w) :
    s.comap f (v ⊓ w) = s.comap f v ⊓ s.comap f w := (s.galois f).u_inf

@[simp] theorem comap_id (v : Cut A) : s.comap (P.id A) v = v :=
  eq_of_forall_le_iff fun u => by rw [← s.gc, map_id]

theorem comap_comp (f : Hom B C) (g : Hom A B) (v) :
    s.comap (P.comp f g) v = s.comap g (s.comap f v) :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_comp]

@[simp] theorem comap_zero (A B) (v) : s.comap (0 : Hom A B) v = ⊤ :=
  eq_top_iff.mpr ((s.gc _ _ _).mp (by simp))

@[simp] theorem comap_neg (f : Hom A B) (v) : s.comap (-f) v = s.comap f v :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_neg]

def box (u : Cut A) (v : Cut B) :=
  s.comap (P.fst A B) u ⊓ s.comap (P.snd A B) v

theorem le_box (z) (u : Cut A) (v : Cut B) :
    z ≤ s.box u v ↔ s.map (P.fst A B) z ≤ u ∧ s.map (P.snd A B) z ≤ v := by
  rw [box, le_inf_iff, s.gc, s.gc]

theorem box_eq (u : Cut A) (v : Cut B) :
    s.box u v = s.map (P.inl A B) u ⊔ s.map (P.inr A B) v := by
  apply le_antisymm
  · obtain ⟨h,k⟩ := (s.le_box ..).mp (show s.box u v ≤ _ from le_rfl)
    have e := s.map_add (P.comp (P.inl A B) (P.fst A B))
      (P.comp (P.inr A B) (P.snd A B)) (s.box u v)
    rw [P.biprod, map_id, map_comp, map_comp] at e
    exact e.trans (sup_le_sup (s.monotone_map _ h) (s.monotone_map _ k))
  · simp [le_box, map_sup, ← map_comp]

@[simp] theorem map_fst_box (u : Cut A) (v : Cut B) :
    s.map (P.fst A B) (s.box u v) = u := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem map_snd_box (u : Cut A) (v : Cut B) :
    s.map (P.snd A B) (s.box u v) = v := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem comap_inl_box (u : Cut A) (v : Cut B) :
    s.comap (P.inl A B) (s.box u v) = u := by
  simp [box, comap_inf, ← comap_comp]

@[simp] theorem comap_inr_box (u : Cut A) (v : Cut B) :
    s.comap (P.inr A B) (s.box u v) = v := by
  simp [box, comap_inf, ← comap_comp]

@[simp] theorem map_copair_box (f : Hom A C) (g : Hom B C) (u) (v) :
    s.map (P.copair f g) (s.box u v) = s.map f u ⊔ s.map g v := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem comap_pair_box (f : Hom C A) (g : Hom C B) (u) (v) :
    s.comap (P.pair f g) (s.box u v) = s.comap f u ⊓ s.comap g v := by
  simp [box, comap_inf, ← comap_comp]

theorem sup_eq_map (u v : Cut A) :
    u ⊔ v = s.map (P.copair (P.id A) (P.id A)) (s.box u v) := by simp

theorem inf_eq_comap (u v : Cut A) :
    u ⊓ v = s.comap (P.pair (P.id A) (P.id A)) (s.box u v) := by simp

theorem map_inl (B) (u : Cut A) :
    s.map (P.inl A B) u = s.box u ⊥ := by simp [box_eq]

theorem map_inr (A) (v : Cut B) :
    s.map (P.inr A B) v = s.box ⊥ v := by simp [box_eq]

theorem comap_fst (B) (u : Cut A) :
    s.comap (P.fst A B) u = s.box u ⊤ := by simp [box]

theorem comap_snd (A) (v : Cut B) :
    s.comap (P.snd A B) v = s.box ⊤ v := by simp [box]

@[simp] theorem box_le_box (u u' : Cut A) (v v' : Cut B) :
    s.box u v ≤ s.box u' v' ↔ u ≤ u' ∧ v ≤ v' := by simp [le_box]

@[simp] theorem box_bot_bot (A B) : s.box (⊥ : Cut A) (⊥ : Cut B) = ⊥ := by simp [box_eq]

@[simp] theorem box_top_top (A B) : s.box (⊤ : Cut A) (⊤ : Cut B) = ⊤ := by simp [box]

theorem box_inf (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊓ u') (v ⊓ v') = s.box u v ⊓ s.box u' v' := by
  simp only [box, comap_inf]
  exact inf_inf_inf_comm ..

theorem box_sup (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊔ u') (v ⊔ v') = s.box u v ⊔ s.box u' v' := by
  simp only [box_eq, map_sup]
  exact sup_sup_sup_comm ..

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedPlus

section P01BuilderSeedPullback

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

def Excision : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A B) (g : Hom A C) (u : Cut A),
    s.map f (u ⊓ s.comap g ⊥) = s.map f u →
      s.map g (u ⊓ s.comap f ⊥) = s.map g u

theorem Excision.weakPB {s : Seed P Cut} (h : s.Excision) : s.WeakPB := by
  intro A B C f g u v huv
  let k := P.copair f (-g)
  refine ⟨_, P.fst A B, P.snd A B, s.box u v ⊓ s.comap k ⊥, ?_, ?_, ?_⟩
  · have e : s.map k (s.box u v ⊓ s.comap (P.fst A B) ⊥) = s.map k (s.box u v) := by
      rw [comap_fst, ← box_inf]
      simp [k, huv]
    rw [h _ _ _ e, map_fst_box]
  · exact (s.monotone_map _ inf_le_left).trans_eq (s.map_snd_box u v)
  · have e : P.comp f (P.fst A B) - P.comp g (P.snd A B) = k := by
      simp [k, Preadd.copair, P.neg_comp, sub_eq_add_neg]
    rw [e, ← le_bot_iff, s.gc]
    exact inf_le_right

theorem excision_of_rank {M : Type*} [AddCancelCommMonoid M]
    (dim : ∀ {A}, Cut A → M)
    (strict : ∀ {A} {u v : Cut A}, u ≤ v → dim u = dim v → u = v)
    (rn : ∀ {A B} (f : Hom A B) (u),
      dim (s.map f u) + dim (u ⊓ s.comap f ⊥) = dim u) : s.Excision := by
  intro A B C f g u h
  apply strict (s.monotone_map g inf_le_left)
  let tail := dim (s.map f u) + dim (u ⊓ s.comap f ⊥ ⊓ s.comap g ⊥)
  apply add_right_cancel (b := tail)
  calc
    dim (s.map g (u ⊓ s.comap f ⊥)) + tail = dim u := by
      unfold tail
      rw [add_left_comm, rn, rn]
    _ = dim (s.map g u) + tail := by
      unfold tail
      rw [← h, inf_right_comm, rn, rn]

theorem weakPB_of_rank {M : Type*} [AddCancelCommMonoid M] [Preorder M]
    (dim : ∀ {A}, Cut A → M)
    (strict : ∀ A, StrictMono (@dim A))
    (rn : ∀ {A B} (f : Hom A B) (u),
      dim (s.map f u) + dim (u ⊓ s.comap f ⊥) = dim u) : s.WeakPB :=
  (s.excision_of_rank dim
    (fun h e => h.eq_or_lt.resolve_right (fun l => (strict _ l).ne e))
    rn).weakPB

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedPullback

section P01BuilderDisplay

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed

open Sheet

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Display (s : Seed P Cut) (C : Sheet) where
  obj : O → C.Ob
  arr {A B} : Hom A B → C.Arr
  cut {A} : Cut A → C.Cut
  arr_on {A B} (f : Hom A B) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (arr f) (obj A) (obj B))
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B D} (g : Hom B D) (f : Hom A B) : arr (P.comp g f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (arr g) (arr f))
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  cut_top (A) : cut (⊤ : Cut A) = (obj A).full
  cut_bot (A) : cut (⊥ : Cut A) = ⊥
  cut_inf {A} (u v : Cut A) : cut (u ⊓ v) = cut u ⊓ cut v
  cut_map {A B} (f : Hom A B) (u) : cut (s.map f u) = (arr f).map (cut u)
  cut_comap {A B} (f : Hom A B) (v) : cut (s.comap f v) = (arr f).comap (cut v)

namespace Display
variable {s : Seed P Cut} {C : Sheet} (F : Display s C)

structure Strict : Prop where
  obj_plus (A B) : F.obj (P.plus A B) = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (F.obj A) (F.obj B))
  arr_inl (A B) : F.arr (P.inl A B) = (F.obj A).inl (F.obj B)
  arr_inr (A B) : F.arr (P.inr A B) = (F.obj A).inr (F.obj B)
  arr_fst (A B) : F.arr (P.fst A B) = (F.obj A).fst (F.obj B)
  arr_snd (A B) : F.arr (P.snd A B) = (F.obj A).snd (F.obj B)

structure ExactCopy : Prop where
  cut_le {A} (u v : Cut A) : F.cut u ≤ F.cut v ↔ u ≤ v
  cut_surj {A} {U} (h : U ≤ (F.obj A).full) : ∃ u : Cut A, F.cut u = U

structure Simulation : Prop extends F.Strict, F.ExactCopy where
  obj_bij : Function.Bijective F.obj

def Intersection : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ x ∈ (F.obj A).full, (∀ w ∈ S, x ∈ F.cut w) → x ∈ F.cut v

end Display

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderDisplay

section P01BuilderDisplayAPI

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Display
open Sheet

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O}

@[simp] theorem src_arr (f : Hom A B) : (F.arr f).src = F.obj A := (F.arr_on f).src
@[simp] theorem tgt_arr (f : Hom A B) : (F.arr f).tgt = F.obj B := (F.arr_on f).tgt

theorem arr_par (f g : Hom A B) : (F.arr f).Par (F.arr g) :=
  (F.arr_on f).par (F.arr_on g)

def run (A B) : Hom A B →+ (C.El →+ C.El) :=
  AddMonoidHom.mk' (fun f => (F.arr f).run) fun f g => by
    apply AddMonoidHom.ext
    intro x
    change F.arr (f + g) x = _
    rw [F.arr_add]
    exact Arr.add_apply (F.arr_par ..) x

@[simp] theorem arr_zero (A B) :
    F.arr (0 : Hom A B) = (F.obj A).zero (F.obj B) :=
  Arr.ext (F.src_arr _) (F.tgt_arr _) (DFunLike.congr_fun (F.run A B).map_zero)

theorem arr_neg (f : Hom A B) : F.arr (-f) = -F.arr f :=
  Arr.ext (F.arr_par (-f) f).src (F.arr_par (-f) f).tgt
    (DFunLike.congr_fun ((F.run A B).map_neg f))

theorem arr_sub (f g : Hom A B) : F.arr (f - g) = F.arr f - F.arr g := by
  rw [sub_eq_add_neg, arr_add, arr_neg]; rfl

theorem cut_mono : Monotone (F.cut (A := A)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← cut_inf, inf_eq_left.mpr h])

theorem cut_full (u : Cut A) : F.cut u ≤ (F.obj A).full := by
  rw [← F.cut_top]
  exact F.cut_mono le_top

theorem cut_sup (u v : Cut A) : F.cut (u ⊔ v) = F.cut u ⊔ F.cut v := by
  refine le_antisymm ?_ (sup_le (F.cut_mono le_sup_left) (F.cut_mono le_sup_right))
  rw [s.sup_eq_map, cut_map, Seed.box, cut_inf, cut_comap, cut_comap]
  rw [Preadd.copair, P.id_comp, P.id_comp, F.arr_add]
  rintro _ ⟨x,hx,rfl⟩
  rw [Arr.add_apply (F.arr_par ..)]
  exact Sheet.Cut.add_mem_sup hx.1.2 hx.2.2

theorem im_arr (f : Hom A B) : (F.arr f).im = F.cut (s.map f ⊤) := by
  rw [Arr.im, src_arr, cut_map, cut_top]

theorem ker_arr (f : Hom A B) : (F.arr f).ker = F.cut (s.comap f ⊥) := by
  rw [Arr.ker, cut_comap, cut_bot]

theorem arr_eq (f g : Hom A B) : F.arr f = F.arr g ↔ F.cut (s.map (f - g) ⊤) = ⊥ := by
  rw [cut_map, arr_sub, ← le_bot_iff, Arr.map_le_iff, cut_top]
  constructor
  · intro h x _
    simp [h]
  · intro h
    exact (F.arr_on f).ext (F.arr_on g) fun x hx => by simpa [sub_eq_zero] using h x hx

variable {F}

namespace Strict
variable (h : F.Strict)
include h

theorem arr_pair (f : Hom K A) (g : Hom K B) :
    F.arr (P.pair f g) = (F.arr f).pair (F.arr g) := by
  simp [Preadd.pair, arr_add, arr_comp, h.arr_inl, h.arr_inr, Arr.pair]

theorem arr_copair (f : Hom A K) (g : Hom B K) :
    F.arr (P.copair f g) = (F.arr f).copair (F.arr g) := by
  simp [Preadd.copair, arr_add, arr_comp, h.arr_fst, h.arr_snd, Arr.copair]

theorem cut_box (u : Cut A) (v : Cut B) :
    F.cut (s.box u v) = (F.obj A).box (F.obj B) (F.cut u) (F.cut v) := by
  rw [s.box_eq, cut_sup, cut_map, cut_map, h.arr_inl, h.arr_inr, Ob.box]

theorem cut_graph (f : Hom A B) :
    F.cut (s.map (P.pair (P.id A) f) ⊤) = (F.arr f).graph := by
  rw [← im_arr, h.arr_pair, arr_id, Arr.graph, src_arr]

end Strict

namespace ExactCopy
variable (h : F.ExactCopy)
include h

theorem cut_inj (u v : Cut A) : F.cut u = F.cut v ↔ u = v := by
  simp [le_antisymm_iff, h.cut_le]

theorem arr_eq (f g : Hom A B) :
    F.arr f = F.arr g ↔ s.map (f - g) ⊤ = ⊥ := by
  rw [F.arr_eq, ← F.cut_bot B, h.cut_inj]

theorem arr_eq_of (G : Display s D) {f g : Hom A B} (e : F.arr f = F.arr g) :
    G.arr f = G.arr g := by rw [G.arr_eq, (h.arr_eq ..).mp e, cut_bot]

theorem mono_arr (f : Hom A B) :
    (F.arr f).Mono ↔ s.comap f ⊥ = ⊥ := by
  rw [Arr.Mono, ker_arr, ← h.cut_inj _ (⊥ : Cut A), cut_bot]

theorem epi_arr (f : Hom A B) :
    (F.arr f).Epi ↔ s.map f ⊤ = ⊤ := by
  rw [Arr.Epi, im_arr, tgt_arr, ← F.cut_top, h.cut_inj]

def back (h : F.ExactCopy) (A) (U : C.Cut) : Cut A :=
  (h.cut_surj (show U ⊓ (F.obj A).full ≤ _ from inf_le_right)).choose

theorem cut_back (A U) : F.cut (h.back A U) = U ⊓ (F.obj A).full :=
  (h.cut_surj inf_le_right).choose_spec

theorem cut_back_of_le {U} (hu : U ≤ (F.obj A).full) : F.cut (h.back A U) = U := by
  rw [h.cut_back, inf_eq_left.mpr hu]

@[simp] theorem back_cut (u : Cut A) : h.back A (F.cut u) = u := by
  rw [← h.cut_inj, h.cut_back_of_le (F.cut_full _)]

def cutIso (h : F.ExactCopy) (A) : Cut A ≃o Set.Iic (F.obj A).full where
  toFun u := ⟨F.cut u, F.cut_full u⟩
  invFun U := h.back A U.1
  left_inv := h.back_cut
  right_inv U := Subtype.ext (h.cut_back_of_le U.2)
  map_rel_iff' := h.cut_le ..

@[simp] theorem cutIso_apply (u : Cut A) : (h.cutIso A u).val = F.cut u := rfl

theorem cutIso_symm_apply (U) : (h.cutIso A).symm U = h.back A U.val := rfl

end ExactCopy

namespace Simulation

def label (h : F.Simulation) (X : C.Ob) : O := (h.obj_bij.2 X).choose

@[simp] theorem obj_label (h : F.Simulation) (X) : F.obj (h.label X) = X :=
  (h.obj_bij.2 X).choose_spec

@[simp] theorem label_obj (h : F.Simulation) (A) : h.label (F.obj A) = A :=
  h.obj_bij.1 (h.obj_label _)

end Simulation
end Seed.Display

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderDisplayAPI

section P01BuilderTest

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}

structure Test (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop where
  mid : a.src = b.src
  src : a.tgt = f.src
  tgt : b.tgt = f.tgt
  full : U ≤ a.src.full
  eq (x) : x ∈ U → f (a x) = b x

structure Cover (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop extends Test f U a b where
  surj : a.map U = f.src.full

theorem Test.graph (h : Test f U a b) : (a.pair b).map U ≤ f.graph := by
  rw [map_le_iff]
  intro x hx
  rw [pair_apply h.mid, h.src, h.tgt, ← h.eq x hx]
  exact mem_graph_apply ..

theorem Test.ker (h : Test f U a b) : U ⊓ a.ker ≤ b.ker := by
  intro x hx
  rw [mem_ker, ← h.mid, ← h.eq x hx.1, (mem_ker.mp hx.2).2, map_zero]
  exact ⟨h.full hx.1,rfl⟩

namespace Cover
variable (h : Cover f U a b)
include h

theorem lift {y} (hy : y ∈ f.src.full) : ∃ x ∈ U, a x = y := by
  rw [← h.surj] at hy; exact hy

theorem ext (p : f.Par g) (e : ∀ x ∈ U, g (a x) = b x) : f = g := by
  refine Arr.ext_mem p ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.lift hy
  exact (h.eq x hx).trans (e x hx).symm

theorem unique (t : Test g U a b) : f = g :=
  h.ext ⟨h.src.symm.trans t.src,h.tgt.symm.trans t.tgt⟩ t.eq

theorem map (hv : V ≤ f.src.full) : f.map V = b.map (U ⊓ a.comap V) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := h.lift (hv hy)
    exact ⟨x, ⟨hx,h.full hx,hy⟩, (h.eq x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨a x,hx.2.2,h.eq x hx.1⟩

theorem comap (V) : f.comap V = a.map (U ⊓ b.comap V) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.lift hy.1
    refine ⟨x, ⟨hx,?_⟩, rfl⟩
    change x ∈ b.comap V
    rw [mem_comap, ← h.mid, ← h.eq x hx]
    exact ⟨h.full hx,hy.2⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_comap, ← h.src, h.eq x hx.1]
    exact ⟨a.apply_mem x,hx.2.2⟩

omit h
theorem graph (f : C.Arr) : Cover f f.graph (f.src.fst f.tgt) (f.src.snd f.tgt) where
  mid := rfl
  src := rfl
  tgt := rfl
  full := f.graph_le_full
  eq _ hx := (mem_graph.mp hx).2
  surj := f.isGraph.total

theorem self (f : C.Arr) : Cover f f.src.full f.src.id f where
  mid := rfl
  src := rfl
  tgt := rfl
  full := le_rfl
  eq _ _ := apply_id rfl _
  surj := im_id _

theorem exists_of_ker (mid : a.src = b.src) (hu : U ≤ a.src.full)
    (surj : a.map U = a.tgt.full) (ker : U ⊓ a.ker ≤ b.ker) :
    ∃ f, Cover f U a b := by
  have hg : a.tgt.IsGraph b.tgt ((a.pair b).map U) := by
    refine ⟨map_le_full .., ?_, le_bot_iff.mp ?_⟩
    · rw [← map_comp, fst_comp_pair rfl rfl, surj]
    · intro y hy
      obtain ⟨hy, x,hx,e⟩ := mem_comap.mp hy
      have ea : a x = 0 := by simpa using congrArg (a.tgt.fst b.tgt) e
      change y ∈ b.tgt.full at hy
      have eb : b x = y := by simpa [mid, id_apply hy] using congrArg (a.tgt.snd b.tgt) e
      exact eb ▸ (mem_ker.mp (ker ⟨hx,hu hx,ea⟩)).2
  obtain ⟨f,hf,he⟩ := hg.exists_arr
  refine ⟨f, ⟨mid,hf.src.symm,hf.tgt.symm,hu,?_⟩, by rw [surj, hf.src]⟩
  intro x hx
  rw [← hf.zip_mem_graph (b.apply_mem x), he]
  exact ⟨x,hx,pair_apply mid x⟩

end Cover

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderTest

section P01BuilderWires

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet

structure Wires (C : Sheet) where
  Has : C.Arr → Prop
  id (X : C.Ob) : Has X.id
  zero (X Y : C.Ob) : Has (X.zero Y)
  neg {f} : Has f → Has (-f)
  add {f g : C.Arr} : f.Par g → Has f → Has g → Has (f + g)
  comp {g f : C.Arr} : f.tgt = g.src → Has g → Has f → Has ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f))
  inl (X Y : C.Ob) : Has (X.inl Y)
  inr (X Y : C.Ob) : Has (X.inr Y)
  fst (X Y : C.Ob) : Has (X.fst Y)
  snd (X Y : C.Ob) : Has (X.snd Y)

namespace Wires
variable {C D : Sheet} (w : Wires C)

structure Laws (ob : C.Ob → D.Ob) (arr : C.Arr → D.Arr)
    (cut : C.Ob → C.Cut → D.Cut) : Prop where
  arr_on {f} : w.Has f → (Conjectures.Bsd.SeedC03.Sheet.Arr.On (arr f) (ob f.src) (ob f.tgt))
  arr_id (X : C.Ob) : arr X.id = (ob X).id
  arr_add {f g : C.Arr} : f.Par g → w.Has f → w.Has g → arr (f + g) = arr f + arr g
  arr_comp {g f : C.Arr} :
    f.tgt = g.src → w.Has g → w.Has f → arr ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (arr g) (arr f))
  cut_bot (X) : cut X ⊥ = ⊥
  cut_full (X) : cut X X.full = (ob X).full
  cut_inf {X : C.Ob} {U V} :
    U ≤ X.full → V ≤ X.full → cut X (U ⊓ V) = cut X U ⊓ cut X V
  cut_map {f U} : w.Has f → U ≤ f.src.full →
    cut f.tgt (f.map U) = (arr f).map (cut f.src U)
  cut_comap {f U} : w.Has f → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (arr f).comap (cut f.tgt U)

structure Action (D : Sheet) where
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  cut : C.Ob → C.Cut → D.Cut
  laws : w.Laws ob arr cut

structure Action.Extends {w} (a : Action w D) (F : C.Map D) [F.PP] : Prop where
  ob (X) : F.ob X = a.ob X
  arr {f} : w.Has f → F.arr f = a.arr f
  cut {X : C.Ob} {U} : U ≤ X.full → F.cut U = a.cut X U

def all (C : Sheet) : Wires C where
  Has _ := True
  id _ := trivial
  zero _ _ := trivial
  neg _ := trivial
  add _ _ _ := trivial
  comp _ _ _ := trivial
  inl _ _ := trivial
  inr _ _ := trivial
  fst _ _ := trivial
  snd _ _ := trivial

end Wires

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderWires

section P01BuilderWireTests

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

theorem comp_any (wg : w.Has g) (wf : w.Has f) : w.Has ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) := by
  by_cases e : g.src = f.tgt
  · exact w.comp e.symm wg wf
  · rw [comp_of_ne e]; exact w.zero ..

theorem pair (mid : a.src = b.src) (wa : w.Has a) (wb : w.Has b) : w.Has (a.pair b) :=
  w.add ⟨mid,rfl⟩ (w.comp_any (w.inl ..) wa) (w.comp_any (w.inr ..) wb)

theorem exists_cover (f : C.Arr) :
    ∃ U a b, w.Has a ∧ w.Has b ∧ Cover f U a b :=
  ⟨_,_,_, w.fst .., w.snd .., Cover.graph f⟩

theorem simultaneous (mid : f.src = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ Cover f U a b ∧ Cover g U a c := by
  obtain ⟨U,a,d,wa,wd,h⟩ := w.exists_cover (f.pair g)
  refine ⟨U, a, (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.fst g.tgt) d), (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.snd g.tgt) d), wa,
    w.comp_any (w.fst ..) wd, w.comp_any (w.snd ..) wd,
    ⟨⟨h.mid,h.src,rfl,h.full,?_⟩, h.surj⟩,
    ⟨⟨h.mid,h.src.trans mid,rfl,h.full,?_⟩, by rw [← mid]; exact h.surj⟩⟩
  · intro x hx
    rw [comp_apply, ← h.eq x hx, fst_comp_pair_apply rfl rfl]
  · intro x hx
    rw [comp_apply, ← h.eq x hx, snd_comp_pair_apply rfl rfl mid]

theorem add_cover (p : f.Par g) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ b.Par c ∧
      Cover f U a b ∧ Cover g U a c ∧ Cover (f + g) U a (b + c) := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous p.src
  have q : b.Par c := ⟨h.mid.symm.trans k.mid,h.tgt.trans (p.tgt.trans k.tgt.symm)⟩
  refine ⟨_,_,_,_,wa,wb,wc,q,h,k, ⟨h.mid,h.src,h.tgt,h.full,?_⟩, h.surj⟩
  intro x hx
  rw [add_apply p, h.eq x hx, k.eq x hx, add_apply q]

theorem comp_cover (mid : f.tgt = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧
      Cover f U a b ∧ Test g U b c ∧ Cover ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) U a c := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous (show f.src = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).src from rfl)
  refine ⟨_,_,_,_,wa,wb,wc,h,
    ⟨h.mid.symm.trans k.mid, h.tgt.trans mid, k.tgt, h.mid ▸ h.full, ?_⟩, k⟩
  intro x hx
  rw [← h.eq x hx]
  exact k.eq x hx

end Wires

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderWireTests

section P01BuilderDisplayWires

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O} {a b : C.Arr}

def Wire (a : C.Arr) : Prop :=
  ∃ (A B : O) (f : Hom A B), F.arr f = a

theorem wire (f : Hom A B) : F.Wire (F.arr f) := ⟨_,_,_,rfl⟩

namespace Simulation
variable {F} (h : F.Simulation)
include h

theorem lift_wire (on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a (F.obj A) (F.obj B))) (wa : F.Wire a) :
    ∃ f : Hom A B, F.arr f = a := by
  obtain ⟨A',B',f,rfl⟩ := wa
  obtain rfl : A' = A := h.obj_bij.1 (by simpa using on.src)
  obtain rfl : B' = B := h.obj_bij.1 (by simpa using on.tgt)
  exact ⟨f,rfl⟩

theorem wire_par (p : a.Par b) (wa : F.Wire a) (wb : F.Wire b) :
    ∃ (A B : O) (f g : Hom A B), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨g,rfl⟩ := h.lift_wire
    (show (Conjectures.Bsd.SeedC03.Sheet.Arr.On b (F.obj A) (F.obj B)) by simpa using p.symm) wb
  exact ⟨_,_,f,g,rfl,rfl⟩

theorem wire_mid (m : a.tgt = b.src) (wb : F.Wire b) (wa : F.Wire a) :
    ∃ (A B K : O) (f : Hom A B) (g : Hom B K), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨B',K,g,rfl⟩ := wb
  obtain rfl : B = B' := h.obj_bij.1 (by simpa using m)
  exact ⟨_,_,_,f,g,rfl,rfl⟩

def wires (h : F.Simulation) : Wires C where
  Has := F.Wire
  id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    exact ⟨_,_,_,F.arr_id A⟩
  zero X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,F.arr_zero A B⟩
  neg := by
    rintro _ ⟨A,B,f,rfl⟩
    exact ⟨_,_,_,F.arr_neg f⟩
  add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    exact ⟨_,_,_,F.arr_add f g⟩
  comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    exact ⟨_,_,_,F.arr_comp g f⟩
  inl X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inl A B⟩
  inr X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inr A B⟩
  fst X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_fst A B⟩
  snd X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_snd A B⟩

variable (G : Display s D)

open Classical in

def push (_h : F.Simulation) (G : Display s D) (a : C.Arr) : D.Arr :=
  if w : F.Wire a then G.arr w.choose_spec.choose_spec.choose
  else (0 : D.Ob).id

theorem push_arr (f : Hom A B) : h.push G (F.arr f) = G.arr f := by
  have aux (A' B') (g : Hom A' B') (e : F.arr g = F.arr f) : G.arr g = G.arr f := by
    obtain rfl : A' = A := h.obj_bij.1 (by simpa using congrArg Arr.src e)
    obtain rfl : B' = B := h.obj_bij.1 (by simpa using congrArg Arr.tgt e)
    exact h.arr_eq_of G e
  rw [push, dite_eq_left (F.wire f)]
  exact aux _ _ _ (F.wire f).choose_spec.choose_spec.choose_spec

def carry (h : F.Simulation) (G : Display s D) (X : C.Ob) (U : C.Cut) : D.Cut :=
  G.cut (h.back (h.label X) U)

theorem carry_cut (u : Cut A) : h.carry G (F.obj A) (F.cut u) = G.cut u := by
  rw [carry, label_obj, ExactCopy.back_cut]

theorem laws : h.wires.Laws (fun X => G.obj (h.label X)) (h.push G) (h.carry G) where
  arr_on := by
    rintro _ ⟨A,B,f,rfl⟩
    simp [push_arr]
  arr_id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.arr_id, push_arr, G.arr_id, label_obj]
  arr_add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    rw [← F.arr_add, push_arr, push_arr, push_arr, G.arr_add]
  arr_comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    rw [← F.arr_comp, push_arr, push_arr, push_arr, G.arr_comp]
  cut_bot X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_bot A, carry_cut, G.cut_bot]
  cut_full X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_top, carry_cut, G.cut_top, label_obj]
  cut_inf {X _ _} hu hv := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    obtain ⟨v,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, carry_cut, carry_cut, carry_cut, G.cut_inf]
  cut_map := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [src_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_map, carry_cut, carry_cut, push_arr, G.cut_map]
  cut_comap := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [tgt_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_comap, carry_cut, carry_cut, push_arr, G.cut_comap]

def action (h : F.Simulation) (G : Display s D) : h.wires.Action D where
  ob X := G.obj (h.label X)
  arr := h.push G
  cut := h.carry G
  laws := h.laws G

end Simulation
end Seed.Display

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderDisplayWires

section P01BuilderBarr

namespace Conjectures.Bsd.SeedC03.Builder

open Filter

universe u v w
namespace Seed

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Probe (s : Seed P Cut) where
  X : O
  c : Cut X

variable (s : Seed P Cut)

structure Edge (j k : s.Probe) where
  p : Hom k.X j.X
  hit : s.map p k.c = j.c

inductive Path : s.Probe → Type (max u v w)
  | root (j) : Path j
  | step {j k} (p : Path j) (e : s.Edge j k) : Path k

structure Node where
  j : s.Probe
  p : s.Path j

namespace Node

variable {s}

abbrev child (a : s.Node) {k} (e : s.Edge a.j k) : s.Node := ⟨_, a.p.step e⟩

def Next (a b : s.Node) : Prop :=
  ∃ k, ∃ e : s.Edge a.j k, b = a.child e

instance : Preorder s.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_child (a : s.Node) {k} (e : s.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

theorem induction {a : s.Node} {P : s.Node → Prop}
    (ha : P a)
    (step : ∀ b ≥ a, P b → ∀ k (e : s.Edge b.j k), P (b.child e)) :
    ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩ := g
    exact step _ h ih k e

end Node

def denseFilter : Filter s.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩ := h a
    let ⟨d,hd,j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

theorem eventually_denseFilter {p : s.Node → Prop} :
    (∀ᶠ a in s.denseFilter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c := Iff.rfl

abbrev DataAt (X : O) (a : s.Node) := Hom a.j.X X

def Compat {X : O} (x : ∀ a, s.DataAt X a) (a : s.Node) : Prop :=
  ∀ (k) (e : s.Edge a.j k), x (a.child e) = P.comp (x a) e.p

abbrev restrictData {X : O} {a : s.Node} (v : s.DataAt X a)
    {k} (e : s.Edge a.j k) : s.DataAt X (a.child e) := P.comp v e.p

theorem section_rec (D : s.Node → Type v)
    (base : ∀ j, D ⟨_, .root j⟩)
    (step : ∀ (a : s.Node) (k) (e : s.Edge a.j k), D a → D (a.child e)) :
    ∃ x : ∀ a, D a,
      (∀ j, x ⟨_, .root j⟩ = base j) ∧
      ∀ a k (e : s.Edge a.j k), x (a.child e) = step a k e (x a) :=
  ⟨fun a => Path.rec (motive := fun j p => D ⟨j,p⟩) base
    (fun p e => step ⟨_,p⟩ _ e) a.p, fun _ => rfl, fun _ _ _ => rfl⟩

theorem patch {X : O} (Q : ∀ a, s.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, Q b v)
    (persists : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e)) :
    ∃ x : ∀ a, s.DataAt X a, ∀ᶠ a in s.denseFilter, Q a (x a) ∧ s.Compat x a := by
  classical
  let fixAt (a) (v) :=
    if Q a v then v else if h : ∃ v, Q a v then h.choose else v
  have spec a v (h : ∃ v, Q a v) : Q a (fixAt a v) := by
    dsimp only [fixAt]
    rw [dite_eq_left h]; split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩ := s.section_rec (s.DataAt X) (fun _ => fixAt _ 0)
    (fun _ _ e v => fixAt _ (s.restrictData v e))
  have xp a (h : ∃ v, Q a v) : Q a (x a) := by
    rcases a with ⟨j,p⟩
    cases p with
    | root => rw [xroot]; exact spec _ _ h
    | step p e =>
      change Q _ (x ((Node.mk _ p).child e))
      rw [xstep]; exact spec _ _ h
  refine ⟨x, s.eventually_denseFilter.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩ := s.eventually_denseFilter.mp persists a
  obtain ⟨b,hb,v,hv⟩ := exists_loc a'
  have pk : ∀ c ≥ b, Q c (x c) := by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_, H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b, haa.trans hb, fun c hc => ⟨pk c hc, fun k e => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]

variable {A B : O}

def sec (A) : AddSubgroup ((a : s.Node) → s.DataAt A a) := by
  refine { carrier := {x | ∀ᶠ a in s.denseFilter, s.Compat x a},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact fun {x y} hx hy => (show (∀ᶠ a in s.denseFilter, s.Compat (x+y) a) from
      ((show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).and hy).mono (by
        rintro a ⟨hx,hy⟩ k e
        rw [Pi.add_apply, Pi.add_apply, hx, hy, P.distributeAfter]))
  · exact by
      simp only [Set.mem_ofPred_eq]
      exact Eventually.of_forall (fun _ _ _ => (P.zero_comp _ _).symm)
  · exact fun {x} hx => (show (∀ᶠ a in s.denseFilter, s.Compat (-x) a) from
      (show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).mono (by
        intro a hx k e
        rw [Pi.neg_apply, Pi.neg_apply, hx, P.neg_comp]))

theorem ever (x : s.sec A) : ∀ᶠ a in s.denseFilter, s.Compat x.1 a := x.2

def secAct (f : Hom A B) : s.sec A →+ s.sec B :=
  AddMonoidHom.mk'
    (fun x => ⟨fun a => P.comp f (x.1 a), (show (∀ᶠ a in s.denseFilter, s.Compat _ a) from
      (s.ever x).mono (by intro a hx k e; dsimp; rw [hx, P.comp_assoc]))⟩)
    (fun _ _ => Subtype.ext (funext (fun _ => P.comp_add ..)))

def secCut (u : Cut A) : AddSubgroup (s.sec A) := by
  refine { carrier := {x | ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at *
      exact (hx.and hy).mono (fun _ h => (s.map_add _ _ _).trans (sup_le h.1 h.2))
  · exact by simp
  · exact fun {x} hx => by
      simpa using hx

theorem secCut_mem (u : Cut A) (x : s.sec A) : x ∈ s.secCut u ↔
    ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u := Iff.rfl

theorem secCut_mono : Monotone (s.secCut (A := A)) := by
  intro _ _ h _ hx
  exact (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 hx).mono (fun _ hx => hx.trans h))

theorem secCut_act (f : Hom A B) (u : Cut A) (x : s.sec A) (h : x ∈ s.secCut u) :
    s.secAct f x ∈ s.secCut (s.map f u) := by
  refine (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 h).mono (fun a ha => ?_))
  exact (s.map_comp f (x.1 a) _).le.trans (s.monotone_map f ha)

def Stable (x : s.sec A) (a : s.Node) := ∀ b ≥ a, s.Compat x.1 b

theorem stable_mem (x : s.sec A) (a : s.Node) (h : s.Stable x a) (u : Cut A)
    (hx : x ∈ s.secCut u) :
    s.map (x.1 a) a.j.c ≤ u := by
  have same : ∀ b ≥ a, s.map (x.1 b) b.j.c = s.map (x.1 a) a.j.c := by
    apply Node.induction
    · rfl
    intro b hba eq k e
    rw [h b hba k e, s.map_comp, e.hit, eq]
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp ((s.secCut_mem _ _).mp hx) a
  exact (same b hba).symm.le.trans (H b le_rfl)

theorem mem_of_stable (x : s.sec A) (u : Cut A)
    (h : ∀ a, s.Stable x a → s.map (x.1 a) a.j.c ≤ u) :
    x ∈ s.secCut u := by
  apply (s.secCut_mem _ _).2
  apply s.eventually_denseFilter.mpr
  intro a
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp (s.ever x) a
  exact ⟨b,hba,fun c hcb => h c (fun d hdc => H d (hcb.trans hdc))⟩

theorem generic (j : s.Probe) :
    ∃ x : s.sec j.X, x ∈ s.secCut j.c ∧ ∀ v, x ∈ s.secCut v → j.c ≤ v := by
  classical
  let D (a : s.Node) := {f : Hom a.j.X j.X // s.map f a.j.c ≤ j.c}
  let base (k : s.Probe) : {f : Hom k.X j.X // s.map f k.c ≤ j.c} :=
    if h : j = k then
      h ▸ (show {f : Hom j.X j.X // s.map f j.c ≤ j.c} from ⟨P.id _, by simp⟩)
    else ⟨0, by simp⟩
  obtain ⟨d,rt,st⟩ := s.section_rec D base (fun _ _ e f =>
    ⟨P.comp f.1 e.p, by rw [s.map_comp, e.hit]; exact f.2⟩)
  let x (a : s.Node) := (d a).1
  have hx (a) : s.Compat x a := fun k e => congrArg Subtype.val (st a k e)
  let x0 : s.sec j.X := ⟨x, show ∀ᶠ a in s.denseFilter, s.Compat x a from Eventually.of_forall hx⟩
  refine ⟨x0,(s.secCut_mem _ _).2 (Eventually.of_forall (fun a => (d a).2)),?_⟩
  intro v hv
  have h := s.stable_mem x0 ⟨j,.root j⟩ (fun _ _ => hx _) v hv
  change s.map ((d ⟨j,.root j⟩).1) j.c ≤ v at h
  rw [rt] at h
  simpa [base] using h

theorem lifts (pb : s.WeakPB) (f : Hom A B) (u : Cut A) (y : s.sec B)
    (hy : y ∈ s.secCut (s.map f u)) :
    ∃ x ∈ s.secCut u, y - s.secAct f x ∈ s.secCut ⊥ := by
  let Q (a : s.Node) (v : s.DataAt A a) : Prop :=
    s.map v a.j.c ≤ u ∧ s.map (y.1 a - P.comp f v) a.j.c ≤ ⊥
  have loc (a : s.Node) : ∃ c ≥ a, ∃ v, Q c v := by
    obtain ⟨b,hba,hb⟩ := s.eventually_denseFilter.mp
      ((s.ever y).and ((s.secCut_mem _ _).1 hy)) a
    obtain ⟨compat,image⟩ := hb b le_rfl
    obtain ⟨D,p,q,w,hp,hq,hh⟩ := pb (y.1 b) f _ _ image
    let e : s.Edge b.j ⟨D,w⟩ := ⟨p,hp⟩
    refine ⟨_, hba.trans (b.le_child e), q, hq, ?_⟩
    rw [compat _ e]
    exact hh.le
  have persist : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e) := by
    refine (s.ever y).mono ?_
    rintro a hy v ⟨h1,h2⟩ k e
    unfold Q restrictData
    rw [s.map_comp, e.hit, hy _ e, ← P.comp_assoc, ← P.sub_comp, s.map_comp, e.hit]
    exact ⟨h1,h2⟩
  obtain ⟨x,hx⟩ := s.patch Q loc persist
  let x0 : s.sec A := ⟨x,hx.mono (fun _ h => h.2)⟩
  exact ⟨x0, (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.1)),
    (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.2))⟩

abbrev point (A) := s.sec A ⧸ s.secCut ⊥
abbrev proj (A) : s.sec A →+ s.point A := QuotientAddGroup.mk' _

def pointAct (f : Hom A B) : s.point A →+ s.point B :=
  QuotientAddGroup.map _ _ (s.secAct f) (by
    intro x hx
    change s.secAct f x ∈ s.secCut ⊥
    simpa using s.secCut_act f ⊥ x hx)

theorem pointAct_proj (f : Hom A B) (x : s.sec A) :
    s.pointAct f (s.proj A x) = s.proj B (s.secAct f x) := rfl

def pointCut (u : Cut A) : AddSubgroup (s.point A) := (s.secCut u).map (s.proj A)

theorem pointCut_proj (u : Cut A) (x : s.sec A) :
    s.proj A x ∈ s.pointCut u ↔ x ∈ s.secCut u := by
  constructor
  · rintro ⟨y,hy,h⟩
    have diff : y - x ∈ s.secCut ⊥ := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact (pOneSubtraction (s.proj A) y x).trans (sub_eq_zero.mpr h)
    simpa using (s.secCut u).sub_mem hy (s.secCut_mono bot_le diff)
  · exact fun h => ⟨x,h,rfl⟩

theorem surj_proj (A) : Function.Surjective (s.proj A) := QuotientAddGroup.mk'_surjective _

theorem pointCut_map (pb : s.WeakPB) (f : Hom A B) (u : Cut A) :
    s.pointCut (s.map f u) = (s.pointCut u).map (s.pointAct f) := by
  ext b
  obtain ⟨y,rfl⟩ := s.surj_proj B b
  constructor
  · rw [s.pointCut_proj]
    intro h
    obtain ⟨x,hx,hd⟩ := s.lifts pb f u y h
    refine ⟨s.proj A x,(s.pointCut_proj _ _).mpr hx,?_⟩
    rw [s.pointAct_proj]
    symm
    rw [← sub_eq_zero, ← pOneSubtraction]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hd
  · rintro ⟨a,ha,h⟩
    rw [← h]
    obtain ⟨x,rfl⟩ := s.surj_proj A a
    replace ha := (s.pointCut_proj _ _).mp ha
    rw [s.pointAct_proj, s.pointCut_proj]
    exact s.secCut_act f u x ha

theorem pointCut_comap (f : Hom A B) (v : Cut B) :
    s.pointCut (s.comap f v) = (s.pointCut v).comap (s.pointAct f) := by
  ext b
  obtain ⟨x,rfl⟩ := s.surj_proj A b
  rw [s.pointCut_proj, AddSubgroup.mem_comap, s.pointAct_proj, s.pointCut_proj,
    s.secCut_mem, s.secCut_mem]
  apply eventually_congr
  exact Eventually.of_forall fun a =>
    ((s.gc f _ _).symm.trans (by rw [← s.map_comp]; rfl))

def realize (pb : s.WeakPB) : Model s where
  El := s.point
  act := s.pointAct
  sub := s.pointCut
  act_id A := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.id_comp _)))
  act_comp f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.comp_apply, pointAct_proj, pointAct_proj, pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.comp_assoc _ _ _)))
  act_add f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.add_apply, pointAct_proj, pointAct_proj, pointAct_proj, ← pOneAddition]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.distributeAfter _ _ _)))
  sub_le {A} u v := by
    constructor
    · intro h
      obtain ⟨x,hx,det⟩ := s.generic ⟨A,u⟩
      exact det v ((s.pointCut_proj _ _).mp (h ((s.pointCut_proj _ _).mpr hx)))
    · intro h
      exact AddSubgroup.map_mono (s.secCut_mono h)
  sub_top A := by
    apply top_unique
    intro a _
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointCut_proj, secCut_mem]
    exact Eventually.of_forall (fun _ => le_top)
  sub_bot A := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    rw [AddSubgroup.mem_bot]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  sub_inf u v := by
    ext a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    simp only [AddSubgroup.mem_inf, pointCut_proj, secCut_mem, le_inf_iff, eventually_and]
  sub_map := s.pointCut_map pb
  sub_comap := s.pointCut_comap

theorem WeakPB.exists_model {s : Seed P Cut} (pb : s.WeakPB) :
    ∃ m : Model.{u,v,w,max u v w} s, m.Intersection := by
  refine ⟨s.realize pb, ?_⟩
  intro A v S h
  change ∀ a : s.point A, (∀ u ∈ S, a ∈ s.pointCut u) → a ∈ s.pointCut v
  intro a
  obtain ⟨x,rfl⟩ := s.surj_proj _ a
  simp only [pointCut_proj]
  intro hx
  exact s.mem_of_stable _ _ (fun _ ha => h _ (fun u hu => s.stable_mem _ _ ha u (hx u hu)))

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderBarr

section P01BuilderModel

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Model

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  (m : s.Model)
variable {A B C : O}

@[simp] theorem identityAction (point : O) :
    m.act (P.id point) = AddMonoidHom.id _ := m.act_id point

@[simp] theorem subOrder {point : O} (left right : Cut point) :
    m.sub left ≤ m.sub right ↔ left ≤ right := m.sub_le left right

@[simp] theorem subGreatest (point : O) :
    m.sub (⊤ : Cut point) = ⊤ := m.sub_top point

@[simp] theorem subLeast (point : O) :
    m.sub (⊥ : Cut point) = ⊥ := m.sub_bot point

def actHom (A B) : Hom A B →+ (m.El A →+ m.El B) :=
  AddMonoidHom.mk' m.act m.act_add

@[simp] theorem act_zero (A B) : m.act (0 : Hom A B) = 0 :=
  (m.actHom A B).map_zero

theorem act_neg (f : Hom A B) : m.act (-f) = -m.act f :=
  (m.actHom A B).map_neg f

theorem act_sub (f g : Hom A B) : m.act (f - g) = m.act f - m.act g :=
  (m.actHom A B).map_sub f g

theorem act_act (f : Hom B C) (g : Hom A B) (x) :
    m.act f (m.act g x) = m.act (P.comp f g) x := by rw [act_comp]; rfl

def pair (A B) : m.El A × m.El B ≃+ m.El (P.plus A B) where
  toFun z := m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2
  invFun z := (m.act (P.fst A B) z, m.act (P.snd A B) z)
  left_inv z := by simp [act_act]
  right_inv z := by
    dsimp only
    rw [act_act, act_act, ← AddMonoidHom.add_apply, ← m.act_add]
    simp [P.biprod]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, pOneAddition]
    exact add_add_add_comm ..

theorem pair_apply (A B z) :
    m.pair A B z = m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2 := rfl

theorem pair_symm_apply (A B z) :
    (m.pair A B).symm z = (m.act (P.fst A B) z, m.act (P.snd A B) z) := rfl

@[simp] theorem fst_pair (A B z) : m.act (P.fst A B) (m.pair A B z) = z.1 :=
  congrArg Prod.fst ((m.pair A B).symm_apply_apply z)

@[simp] theorem snd_pair (A B z) : m.act (P.snd A B) (m.pair A B z) = z.2 :=
  congrArg Prod.snd ((m.pair A B).symm_apply_apply z)

@[simp] theorem pair_zero_right (A B x) :
    m.pair A B (x, 0) = m.act (P.inl A B) x := by simp [pair_apply]

@[simp] theorem pair_zero_left (A B y) :
    m.pair A B (0, y) = m.act (P.inr A B) y := by simp [pair_apply]

theorem act_pair (f : Hom C A) (g : Hom C B) (x) :
    m.act (P.pair f g) x = m.pair A B (m.act f x, m.act g x) := by
  simp [Preadd.pair, m.act_add, m.act_comp, pair_apply]

@[simp] theorem act_copair (f : Hom A C) (g : Hom B C) (z) :
    m.act (P.copair f g) (m.pair A B z) = m.act f z.1 + m.act g z.2 := by
  simp [Preadd.copair, m.act_add, m.act_comp]

theorem sub_mono : Monotone (m.sub (A := A)) :=
  fun _ _ e => (m.sub_le ..).mpr e

@[simp] theorem sub_inj (u v : Cut A) : m.sub u = m.sub v ↔ u = v := by
  simp [le_antisymm_iff]

theorem subsingleton_el (h : (⊤ : Cut A) = ⊥) : Subsingleton (m.El A) := by
  have e (x : m.El A) : x = 0 := by
    have e : x ∈ m.sub ⊤ := by rw [sub_top]; trivial
    rwa [h, sub_bot] at e
  exact ⟨fun x y => (e x).trans (e y).symm⟩

@[simp] theorem pair_mem_box (u : Cut A) (v : Cut B) (z) :
    m.pair A B z ∈ m.sub (s.box u v) ↔ z.1 ∈ m.sub u ∧ z.2 ∈ m.sub v := by
  simp [box, sub_inf, sub_comap]

theorem sub_sup (u v : Cut A) : m.sub (u ⊔ v) = m.sub u ⊔ m.sub v := by
  apply le_antisymm _ (sup_le (m.sub_mono le_sup_left) (m.sub_mono le_sup_right))
  rw [s.sup_eq_map, sub_map]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,rfl⟩ := (m.pair A A).surjective x
  have hx := (m.pair_mem_box ..).mp hx
  rw [act_copair, act_id]
  exact AddSubgroup.mem_sup.mpr ⟨_,hx.1,_,hx.2,rfl⟩

theorem act_mem_map (f : Hom A B) {u} {x} (hx : x ∈ m.sub u) :
    m.act f x ∈ m.sub (s.map f u) := by rw [sub_map]; exact ⟨x,hx,rfl⟩

theorem map_le (f : Hom A B) (u v) :
    s.map f u ≤ v ↔ ∀ x ∈ m.sub u, m.act f x ∈ m.sub v := by
  rw [s.gc, ← m.sub_le, m.sub_comap]
  exact ⟨fun h _ e => h e, fun h _ e => h _ e⟩

theorem act_eq_zero (f : Hom A B) :
    m.act f = 0 ↔ s.map f ⊤ = ⊥ := by
  rw [← le_bot_iff, m.map_le, sub_top, sub_bot]
  exact ⟨fun h _ _ => by rw [h]; rfl,
    fun h => AddMonoidHom.ext fun x => h x trivial⟩

theorem act_eq (f g : Hom A B) :
    m.act f = m.act g ↔ s.map (f - g) ⊤ = ⊥ := by
  rw [← m.act_eq_zero, act_sub, sub_eq_zero]

end Seed.Model

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderModel

section P01BuilderRaw

namespace Conjectures.Bsd.SeedC03.Builder

structure Raw (O : Type 1) (E : O → Type 1) [∀ A, AddCommGroup (E A)] where
  zero : O
  plus : O → O → O
  pair (A B) : E A × E B ≃+ E (plus A B)
  wire (A B) : AddSubgroup (E A →+ E B)
  good {A} : AddSubgroup (E A) → Prop

  zero_subsingleton : Subsingleton (E zero)
  wire_id (A) : AddMonoidHom.id _ ∈ wire A A
  wire_comp {A B C} {f : E B →+ E C} {g : E A →+ E B}
      (hf : f ∈ wire B C) (hg : g ∈ wire A B) :
    f.comp g ∈ wire A C
  wire_inl (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) ∈ wire A (plus A B)
  wire_inr (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) ∈ wire B (plus A B)
  wire_fst (A B) :
    (AddMonoidHom.fst _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) A
  wire_snd (A B) :
    (AddMonoidHom.snd _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) B

  good_top (A) : good (⊤ : AddSubgroup (E A))
  good_bot (A) : good (⊥ : AddSubgroup (E A))
  good_inf {A} {U V : AddSubgroup (E A)} (hu : good U) (hv : good V) :
    good (U ⊓ V)
  good_map {A B} {f : E A →+ E B} {U : AddSubgroup (E A)}
      (hf : f ∈ wire A B) (hu : good U) : good (U.map f)
  good_comap {A B} {f : E A →+ E B} {V : AddSubgroup (E B)}
      (hf : f ∈ wire A B) (hv : good V) : good (V.comap f)

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRaw

section P01BuilderRawBasic

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

def inl (A B) : E A →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _)

def inr (A B) : E B →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _)

def fst (A B) : E (r.plus A B) →+ E A :=
  (AddMonoidHom.fst _ _).comp (r.pair A B).symm.toAddMonoidHom

def snd (A B) : E (r.plus A B) →+ E B :=
  (AddMonoidHom.snd _ _).comp (r.pair A B).symm.toAddMonoidHom

def both (f : E C →+ E A) (g : E C →+ E B) : E C →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (f.prod g)

theorem inl_apply (A B) (x) : r.inl A B x = r.pair A B (x, 0) := rfl
theorem inr_apply (A B) (y) : r.inr A B y = r.pair A B (0, y) := rfl
theorem both_apply (f : E C →+ E A) (g : E C →+ E B) (z) :
    r.both f g z = r.pair A B (f z, g z) := rfl

@[simp] theorem fst_pair (A B) (z) : r.fst A B (r.pair A B z) = z.1 :=
  congrArg Prod.fst ((r.pair A B).symm_apply_apply z)

@[simp] theorem snd_pair (A B) (z) : r.snd A B (r.pair A B z) = z.2 :=
  congrArg Prod.snd ((r.pair A B).symm_apply_apply z)

@[simp] theorem pair_fst_snd (A B) (x) :
    r.pair A B (r.fst A B x, r.snd A B x) = x :=
  (r.pair A B).apply_symm_apply x

theorem inl_add_inr (A B) (x y) :
    r.inl A B x + r.inr A B y = r.pair A B (x, y) := by
  rw [inl_apply, inr_apply, ← map_add]
  simp

theorem inl_wire (A B) : r.inl A B ∈ r.wire _ _ := r.wire_inl A B
theorem inr_wire (A B) : r.inr A B ∈ r.wire _ _ := r.wire_inr A B
theorem fst_wire (A B) : r.fst A B ∈ r.wire _ _ := r.wire_fst A B
theorem snd_wire (A B) : r.snd A B ∈ r.wire _ _ := r.wire_snd A B

theorem both_wire {f : E C →+ E A} {g : E C →+ E B}
    (hf : f ∈ r.wire C A) (hg : g ∈ r.wire C B) :
    r.both f g ∈ r.wire _ _ := by
  have h : r.both f g = (r.inl A B).comp f + (r.inr A B).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [h]
  exact (r.wire _ _).add_mem (r.wire_comp (r.inl_wire ..) hf) (r.wire_comp (r.inr_wire ..) hg)

def PP (p : E A → Prop) : Prop := ∃ U, r.good U ∧ ∀ x, p x ↔ x ∈ U

theorem pp_iff (U : AddSubgroup (E A)) : r.PP (· ∈ U) ↔ r.good U := by
  refine ⟨?_, fun h => ⟨U,h,fun _ => .rfl⟩⟩
  rintro ⟨V,hv,e⟩
  exact (show U = V from SetLike.ext e) ▸ hv

theorem pp_mem {U : AddSubgroup (E B)} (h : r.good U)
    {f} (hf : f ∈ r.wire A B) : r.PP (fun x => f x ∈ U) :=
  ⟨_, r.good_comap hf h, fun _ => .rfl⟩

variable {r}

theorem PP.congr {p q : E A → Prop} (hp : r.PP p) (e : ∀ x, p x ↔ q x) : r.PP q :=
  (show p = q from funext fun x => propext (e x)) ▸ hp

theorem PP.and {p q : E A → Prop} (hp : r.PP p) (hq : r.PP q) :
    r.PP (fun x => p x ∧ q x) := by
  obtain ⟨U,hu,ep⟩ := hp
  obtain ⟨V,hv,eq⟩ := hq
  exact ⟨_, r.good_inf hu hv, fun x => and_congr (ep x) (eq x)⟩

variable (r)

theorem pp_ex (p : E A → E B → Prop)
    (h : r.PP (fun z => p (r.fst A B z) (r.snd A B z))) :
    r.PP (fun x => ∃ y, p x y) := by
  obtain ⟨U,hu,e⟩ := h
  refine ⟨_, r.good_map (r.fst_wire A B) hu, fun x => ?_⟩
  constructor
  · rintro ⟨y,hxy⟩
    exact ⟨r.pair A B (x, y), (e _).mp (by simpa), by simp⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, (e z).mpr hz⟩

theorem good_sup {U V : AddSubgroup (E A)} (hu : r.good U) (hv : r.good V) :
    r.good (U ⊔ V) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => y ∈ U ∧ x - y ∈ V)
    ((r.pp_mem hu (r.snd_wire ..)).and
      (r.pp_mem hv ((r.wire _ _).sub_mem (r.fst_wire ..) (r.snd_wire ..))))).congr ?_
  intro x
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy,hv⟩
    exact ⟨y,hy,_,hv,add_sub_cancel y x⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,by simpa⟩

def graph (f : E A →+ E B) : AddSubgroup (E (r.plus A B)) :=
  (⊥ : AddSubgroup (E B)).comap (f.comp (r.fst A B) - r.snd A B)

theorem mem_graph (f : E A →+ E B) (z) :
    z ∈ r.graph f ↔ f (r.fst A B z) = r.snd A B z := sub_eq_zero

@[simp] theorem pair_mem_graph (f : E A →+ E B) (x y) :
    r.pair A B (x, y) ∈ r.graph f ↔ f x = y := by simp [mem_graph]

theorem graph_eq_map (f : E A →+ E B) :
    r.graph f = (⊤ : AddSubgroup (E A)).map (r.both (AddMonoidHom.id _) f) := by
  ext z
  constructor
  · intro hz
    refine ⟨r.fst A B z, trivial, ?_⟩
    simp [both_apply, (r.mem_graph f z).mp hz]
  · rintro ⟨x,_,rfl⟩
    simp [both_apply]

def Admits (f : E A →+ E B) : Prop := r.good (r.graph f)

theorem admits_wire {f} (hf : f ∈ r.wire A B) : r.Admits f :=
  r.good_comap ((r.wire _ _).sub_mem (r.wire_comp hf (r.fst_wire A B)) (r.snd_wire A B))
    (r.good_bot _)

theorem admits_id (A) : r.Admits (AddMonoidHom.id (E A)) := r.admits_wire (r.wire_id A)

theorem admits_zero (A B) : r.Admits (0 : E A →+ E B) :=
  r.admits_wire (r.wire A B).zero_mem

variable {r}
namespace Admits
variable {f : E A →+ E B}

theorem pp (hf : r.Admits f) {p q}
    (hp : p ∈ r.wire C A) (hq : q ∈ r.wire C B) :
    r.PP (fun x => f (p x) = q x) :=
  (r.pp_mem hf (r.both_wire hp hq)).congr fun _ => r.pair_mem_graph ..

theorem map (hf : r.Admits f) {U} (hu : r.good U) : r.good (U.map f) :=
  (r.pp_iff _).mp <|
    r.pp_ex (fun y x => x ∈ U ∧ f x = y)
      ((r.pp_mem hu (r.snd_wire ..)).and (hf.pp (r.snd_wire ..) (r.fst_wire ..)))

theorem comap (hf : r.Admits f) {V} (hv : r.good V) : r.good (V.comap f) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => f x = y ∧ y ∈ V)
    ((hf.pp (r.fst_wire ..) (r.snd_wire ..)).and (r.pp_mem hv (r.snd_wire ..)))).congr ?_
  intro x
  simp

theorem neg (hf : r.Admits f) : r.Admits (-f) := by
  rw [Admits, ← pp_iff]
  refine (hf.pp (r.fst_wire ..) ((r.wire _ _).neg_mem (r.snd_wire ..))).congr ?_
  intro z
  rw [mem_graph]
  exact neg_eq_iff_eq_neg.symm

theorem add (hf : r.Admits f) {g : E A →+ E B} (hg : r.Admits g) :
    r.Admits (f + g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    f (r.fst A B z) = y ∧ g (r.fst A B z) = r.snd A B z - y) ?_).congr ?_
  · have hp := r.wire_comp (r.fst_wire A B) (r.fst_wire _ B)
    have hq := r.wire_comp (r.snd_wire A B) (r.fst_wire _ B)
    exact (hf.pp hp (r.snd_wire ..)).and
      (hg.pp hp ((r.wire _ _).sub_mem hq (r.snd_wire ..)))
  · intro z
    simp [mem_graph, eq_sub_iff_add_eq, add_comm]

theorem comp (hf : r.Admits f) {g : E C →+ E A} (hg : r.Admits g) :
    r.Admits (f.comp g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    g (r.fst C B z) = y ∧ f y = r.snd C B z) ?_).congr ?_
  · exact (hg.pp (r.wire_comp (r.fst_wire ..) (r.fst_wire ..)) (r.snd_wire ..)).and
      (hf.pp (r.snd_wire ..) (r.wire_comp (r.snd_wire ..) (r.fst_wire ..)))
  · intro z
    simp [mem_graph]

end Admits
end Raw

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRawBasic

section P01BuilderRawSheet

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

abbrev Amb (_r : Raw O E) := ∀ A, E A

open Classical in
def inj (A) : E A →+ r.Amb := AddMonoidHom.single E A

def atObj (A) : r.Amb →+ E A := Pi.evalAddMonoidHom E A

def pr (A : O) : r.Amb →+ r.Amb := (r.inj A).comp (r.atObj A)

def embed (U : AddSubgroup (E A)) : AddSubgroup r.Amb := U.map (r.inj A)

def down (A) (U : AddSubgroup r.Amb) : AddSubgroup (E A) := U.map (r.atObj A)

def fiber (A : O) : AddSubgroup r.Amb := r.embed (⊤ : AddSubgroup (E A))

theorem pr_apply (A x) : r.pr A x = r.inj A (r.atObj A x) := rfl

theorem amb_ext {x y : r.Amb} (h : ∀ A, r.atObj A x = r.atObj A y) : x = y := funext h

open Classical in
@[simp] theorem atObj_inj (A x) : r.atObj A (r.inj A x) = x := Pi.single_eq_same A x

open Classical in
theorem atObj_inj_ne (h : A ≠ B) (x) : r.atObj A (r.inj B x) = 0 :=
  Pi.single_eq_of_ne h x

theorem inj_injective (A) : Function.Injective (r.inj A) :=
  Function.LeftInverse.injective (r.atObj_inj A)

@[simp] theorem inj_mem_embed (U : AddSubgroup (E A)) (x) :
    r.inj A x ∈ r.embed U ↔ x ∈ U := by
  simp [embed, AddSubgroup.mem_map, (r.inj_injective A).eq_iff]

theorem inj_mem (A x) : r.inj A x ∈ r.fiber A := ⟨x, trivial, rfl⟩

theorem pr_self (A) {x} (hx : x ∈ r.fiber A) : r.pr A x = x := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj]

theorem pr_ne (e : A ≠ B) {x} (hx : x ∈ r.fiber B) : r.pr A x = 0 := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj_ne _ e, map_zero]

@[simp] theorem down_embed (U : AddSubgroup (E A)) : r.down A (r.embed U) = U := by
  have e : (r.atObj A).comp (r.inj A) = AddMonoidHom.id _ := by ext; simp
  simp [down, embed, AddSubgroup.map_map, e]

theorem down_embed_ne (e : A ≠ B) (U : AddSubgroup (E B)) :
    r.down A (r.embed U) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  exact r.atObj_inj_ne e x

theorem fiber_zero : r.fiber r.zero = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,_,rfl⟩
  rw [r.zero_subsingleton.allEq x 0, map_zero]
  rfl

structure Adm (U : AddSubgroup r.Amb) : Prop where
  closed : ∀ A, ∀ x ∈ U, r.pr A x ∈ U
  down_good : ∀ A, r.good (r.down A U)
  small : ∃ s : Finset O, ∀ x ∈ U, ∀ A ∉ s, r.atObj A x = 0

theorem adm_embed {U : AddSubgroup (E A)} (h : r.good U) : r.Adm (r.embed U) where
  closed B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [pr_apply]
    by_cases e : B = A
    · subst B
      simpa
    · rw [atObj_inj_ne _ e, map_zero]
      exact AddSubgroup.zero_mem _
  down_good B := by
    by_cases e : B = A
    · subst B
      simpa
    · rw [down_embed_ne _ e]
      exact r.good_bot B
  small := by
    refine ⟨{A},?_⟩
    rintro _ ⟨x,_,rfl⟩ B e
    exact r.atObj_inj_ne (by simpa using e) x

theorem adm_bot : r.Adm ⊥ := by
  simpa [embed] using r.adm_embed (r.good_bot r.zero)

namespace Adm
variable {r} {U V : AddSubgroup r.Amb}

theorem mem_down (h : r.Adm U) (A x) : x ∈ r.down A U ↔ r.inj A x ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h.closed A x hx
  · intro hx
    exact ⟨_, hx, r.atObj_inj A x⟩

theorem finite (h : r.Adm U) :
    ∃ s : Finset O, ∀ x ∈ U, ∑ A ∈ s, r.pr A x = x := by
  obtain ⟨s,hs⟩ := h.small
  refine ⟨s, fun x hx => r.amb_ext fun A => ?_⟩
  rw [map_sum, Finset.sum_eq_single A]
  · simp [pr_apply]
  · exact fun _ _ e => r.atObj_inj_ne (Ne.symm e) _
  · intro ha
    exact (r.atObj_inj A _).trans (hs x hx A ha)

theorem down_inf (hu : r.Adm U) (hv : r.Adm V) (A) :
    r.down A (U ⊓ V) = r.down A U ⊓ r.down A V := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨y,h.1,rfl⟩, ⟨y,h.2,rfl⟩⟩
  · rintro ⟨u,v⟩
    exact ⟨r.inj A x, ⟨(hu.mem_down ..).mp u, (hv.mem_down ..).mp v⟩, r.atObj_inj A x⟩

theorem inf (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊓ V) where
  closed A x hx := ⟨hu.closed A x hx.1, hv.closed A x hx.2⟩
  down_good A := by
    rw [hu.down_inf hv]
    exact r.good_inf (hu.down_good A) (hv.down_good A)
  small := by
    obtain ⟨s,hs⟩ := hu.small
    exact ⟨s, fun x hx => hs x hx.1⟩

theorem sup (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊔ V) where
  closed A x hx := by
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr
      ⟨_, hu.closed A y hy, _, hv.closed A z hz, (map_add ..).symm⟩
  down_good A := by
    rw [down, AddSubgroup.map_sup]
    exact r.good_sup (hu.down_good A) (hv.down_good A)
  small := by
    classical
    obtain ⟨s,hs⟩ := hu.small
    obtain ⟨t,ht⟩ := hv.small
    refine ⟨s ∪ t, fun x hx A ha => ?_⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [Finset.mem_union, not_or] at ha
    rw [map_add, hs y hy A ha.1, ht z hz A ha.2, add_zero]

end Adm

def block (f : E A →+ E B) : r.Amb →+ r.Amb :=
  (r.inj B).comp (f.comp (r.atObj A))

theorem block_apply (f : E A →+ E B) (x) :
    r.block f x = r.inj B (f (r.atObj A x)) := rfl

theorem block_id (A) : r.block (AddMonoidHom.id (E A)) = r.pr A := rfl

theorem block_zero (A B) : r.block (0 : E A →+ E B) = 0 := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_add (f g : E A →+ E B) : r.block (f + g) = r.block f + r.block g := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_neg (f : E A →+ E B) : r.block (-f) = -r.block f := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_comp (f : E B →+ E C) (g : E A →+ E B) :
    r.block (f.comp g) = (r.block f).comp (r.block g) := by
  apply AddMonoidHom.ext; simp [block_apply]

def entry (A B) (g : r.Amb →+ r.Amb) : E A →+ E B :=
  (r.atObj B).comp (g.comp (r.inj A))

@[simp] theorem entry_block (f : E A →+ E B) : r.entry A B (r.block f) = f := by
  ext; simp [entry, block_apply]

theorem block_entry (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B) :
    r.block (r.entry A B g) = g := by
  apply AddMonoidHom.ext
  intro x
  exact (r.pr_self B (ht (r.pr A x))).trans (hs x)

theorem map_block (U) (f : E A →+ E B) :
    AddSubgroup.map (r.block f) U = r.embed ((r.down A U).map f) := by
  rw [embed, down, AddSubgroup.map_map _ f, AddSubgroup.map_map]
  rfl

theorem comap_block {V} (hv : r.Adm V) (f : E A →+ E B) :
    r.fiber A ⊓ V.comap (r.block f) = r.embed ((r.down B V).comap f) := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨r.atObj A x, (hv.mem_down ..).mpr hy, r.pr_self A hx⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨r.inj_mem A x, ?_⟩
    change r.block f (r.inj A x) ∈ V
    rw [block_apply, atObj_inj]
    exact (hv.mem_down ..).mp hx

theorem block_pair (A B) (x y) :
    r.block (r.inl A B) x + r.block (r.inr A B) y =
      r.inj _ (r.pair A B (r.atObj A x, r.atObj B y)) := by
  rw [block_apply, block_apply, ← map_add, inl_add_inr]

theorem block_graph (f : E A →+ E B) :
    (r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp (r.block f)) =
      r.embed (r.graph f) := by
  have e : r.inl A B + (r.inr A B).comp f = r.both (AddMonoidHom.id _) f := by
    ext; simp [both_apply, inl_add_inr]
  rw [← block_comp, ← block_add, e, map_block, fiber, down_embed, graph_eq_map]

def arrows (A B : O) : AddSubgroup (r.Amb →+ r.Amb) := by
  refine { carrier := {g | ∃ f : E A →+ E B, r.Admits f ∧ r.block f = g},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact by
      rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
      exact ⟨_, hf.add hg, r.block_add f g⟩
  · exact ⟨_, r.admits_zero A B, r.block_zero A B⟩
  · exact by
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨_, hf.neg, r.block_neg f⟩

theorem graph_rule (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B)
    (h : r.Adm ((r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp g))) :
    g ∈ r.arrows A B := by
  have e := r.block_entry A B g hs ht
  refine ⟨_, ?_, e⟩
  rw [← e, block_graph] at h
  simpa [Admits] using h.down_good (r.plus A B)

def sheet : Sheet where
  Ob := O
  El := r.Amb
  adm := r.Adm
  fiber := r.fiber
  pr := r.pr
  arrows := r.arrows
  zero := r.zero
  plus := r.plus
  fst A B := r.block (r.fst A B)
  snd A B := r.block (r.snd A B)
  inl A B := r.block (r.inl A B)
  inr A B := r.block (r.inr A B)
  adm_bot := r.adm_bot
  adm_inf := Adm.inf
  adm_sup := Adm.sup
  adm_fiber A := r.adm_embed (r.good_top A)
  pr_mem A x := r.inj_mem A _
  pr_self := r.pr_self
  pr_ne e hx := r.pr_ne e hx
  adm_closed := Adm.closed
  adm_finite := Adm.finite
  src_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    simp [block_apply, pr_apply]
  tgt_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    exact r.inj_mem _ _
  adm_map := by
    rintro A B _ U ⟨f,hf,rfl⟩ hu
    rw [map_block]
    exact r.adm_embed (hf.map (hu.down_good A))
  adm_comap := by
    rintro A B _ V ⟨f,hf,rfl⟩ hv
    rw [comap_block _ hv]
    exact r.adm_embed (hf.comap (hv.down_good B))
  id_rule A := ⟨_, r.admits_id A, r.block_id A⟩
  comp_rule := by
    rintro A B C _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hg.comp hf, r.block_comp g f⟩
  fiber_zero := r.fiber_zero
  fst_rule A B := ⟨_, r.admits_wire (r.fst_wire A B), rfl⟩
  snd_rule A B := ⟨_, r.admits_wire (r.snd_wire A B), rfl⟩
  inl_rule A B := ⟨_, r.admits_wire (r.inl_wire A B), rfl⟩
  inr_rule A B := ⟨_, r.admits_wire (r.inr_wire A B), rfl⟩
  fst_pair A B x y := by rw [block_pair, block_apply, atObj_inj, fst_pair]; rfl
  snd_pair A B x y := by rw [block_pair, block_apply, atObj_inj, snd_pair]; rfl
  pair_fst_snd A B z := by
    rw [block_pair]
    simp [block_apply, pr_apply]
  graph_rule := r.graph_rule

end Raw

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRawSheet

section P01BuilderRawAPI

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

open Sheet

def obj (A : O) : r.sheet.Ob := A

def lab (X : r.sheet.Ob) : O := X

@[simp] theorem lab_obj (A) : r.lab (r.obj A) = A := rfl
@[simp] theorem obj_lab (X) : r.obj (r.lab X) = X := rfl

theorem obj_injective : Function.Injective r.obj := fun _ _ h => h
theorem obj_surjective : Function.Surjective r.obj := fun X => ⟨r.lab X, rfl⟩

@[simp] theorem obj_inj (A B) : r.obj A = r.obj B ↔ A = B := .rfl
theorem obj_zero : r.obj r.zero = 0 := rfl
theorem obj_plus (A B) : r.obj (r.plus A B) = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (r.obj A) (r.obj B)) := rfl

def single (A) : E A →+ r.sheet.El := r.inj A

def eval (A) : r.sheet.El →+ E A := r.atObj A

@[simp] theorem eval_single (A x) : r.eval A (r.single A x) = x := r.atObj_inj A x

theorem eval_single_ne (h : A ≠ B) (x) : r.eval A (r.single B x) = 0 := r.atObj_inj_ne h x

theorem single_injective (A) : Function.Injective (r.single A) := r.inj_injective A

@[simp] theorem single_inj (A x y) : r.single A x = r.single A y ↔ x = y :=
  (r.single_injective A).eq_iff

@[simp] theorem single_mem (A x) : r.single A x ∈ (r.obj A).full := r.inj_mem A x

theorem single_eval (A x) : r.single A (r.eval A x) = (r.obj A).id x := rfl

theorem single_eval_of_mem {x} (hx : x ∈ (r.obj A).full) :
    r.single A (r.eval A x) = x := Ob.id_apply hx

theorem mem_full (A x) : x ∈ (r.obj A).full ↔ ∃ y, r.single A y = x :=
  ⟨fun h => ⟨_, r.single_eval_of_mem h⟩, by rintro ⟨y,rfl⟩; exact r.single_mem A y⟩

theorem eval_ext {x y} (h : ∀ A, r.eval A x = r.eval A y) : x = y := r.amb_ext h

theorem obj_zip (A B x y) :
    (r.obj A).zip (r.obj B) x y = r.single _ (r.pair A B (r.eval A x, r.eval B y)) :=
  r.block_pair A B x y

theorem single_pair (A B x y) : r.single _ (r.pair A B (x, y)) =
    (r.obj A).zip (r.obj B) (r.single A x) (r.single B y) := by
  simp [obj_zip]

def cut (U : AddSubgroup (E A)) (h : r.good U) : r.sheet.Cut :=
  ⟨r.embed U, r.adm_embed h⟩

def piece (A) (U : r.sheet.Cut) : AddSubgroup (E A) := r.down A U.sg

section Cuts
variable (U V : AddSubgroup (E A))

theorem mem_cut (h : r.good U) (x) :
    x ∈ r.cut U h ↔ ∃ y ∈ U, r.single A y = x := .rfl

@[simp] theorem single_mem_cut (h : r.good U) (x) :
    r.single A x ∈ r.cut U h ↔ x ∈ U := r.inj_mem_embed U x

theorem cut_le {U : AddSubgroup (E A)} (h : r.good U) :
    r.cut U h ≤ (r.obj A).full := AddSubgroup.map_mono le_top

@[simp] theorem cut_top (A) : r.cut _ (r.good_top A) = (r.obj A).full := rfl

@[simp] theorem cut_bot (A) : r.cut _ (r.good_bot A) = ⊥ :=
  Cut.sg_injective (AddSubgroup.map_bot (r.single A))

theorem cut_inf (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_inf hu hv) = r.cut U hu ⊓ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_inf U V _ (r.single_injective A))

theorem cut_sup (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_sup hu hv) = r.cut U hu ⊔ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_sup U V (r.single A))

theorem cut_congr {U V : AddSubgroup (E A)} {hu : r.good U} {hv : r.good V}
    (e : U = V) : r.cut U hu = r.cut V hv := by subst e; rfl

theorem piece_good (A S) : r.good (r.piece A S) :=
  (show r.Adm S.sg from S.adm).down_good A

theorem mem_piece (A S x) : x ∈ r.piece A S ↔ r.single A x ∈ S :=
  (show r.Adm S.sg from S.adm).mem_down A x

theorem eval_mem_piece (A) {S x} (hx : x ∈ S) : r.eval A x ∈ r.piece A S := ⟨x,hx,rfl⟩

theorem piece_mono (A) : Monotone (r.piece A) := fun _ _ h => AddSubgroup.map_mono h

@[simp] theorem piece_bot (A) : r.piece A ⊥ = ⊥ := AddSubgroup.map_bot (r.eval A)

theorem piece_inf (A S T) : r.piece A (S ⊓ T) = r.piece A S ⊓ r.piece A T :=
  (show r.Adm S.sg from S.adm).down_inf T.adm A

theorem piece_sup (A S T) : r.piece A (S ⊔ T) = r.piece A S ⊔ r.piece A T :=
  AddSubgroup.map_sup S.sg T.sg (r.eval A)

@[simp] theorem piece_cut (h : r.good U) : r.piece A (r.cut U h) = U := r.down_embed U

theorem piece_cut_ne (e : B ≠ A) (h : r.good U) :
    r.piece B (r.cut U h) = ⊥ := r.down_embed_ne e U

@[simp] theorem piece_full (A) : r.piece A (r.obj A).full = ⊤ :=
  r.piece_cut _ (r.good_top A)

theorem cut_le_iff (h : r.good U) (S) : r.cut U h ≤ S ↔ U ≤ r.piece A S := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa using r.piece_mono A e
  · rintro _ ⟨x,hx,rfl⟩
    exact (r.mem_piece A S x).mp (e hx)

@[simp] theorem cut_le_cut (hu : r.good U) (hv : r.good V) :
    r.cut U hu ≤ r.cut V hv ↔ U ≤ V := by rw [cut_le_iff, piece_cut]

@[simp] theorem cut_inj (hu : r.good U) (hv : r.good V) :
    r.cut U hu = r.cut V hv ↔ U = V := by simp [le_antisymm_iff]

theorem cut_piece (A S) :
    r.cut _ (r.piece_good A S) = S ⊓ (r.obj A).full := by
  refine le_antisymm (le_inf ((r.cut_le_iff ..).mpr le_rfl) (r.cut_le _)) ?_
  rintro x ⟨hx,xa⟩
  exact ⟨_, r.eval_mem_piece A hx, r.single_eval_of_mem xa⟩

theorem cut_piece_of_le {S} (h : S ≤ (r.obj A).full) :
    r.cut _ (r.piece_good A S) = S := (r.cut_piece A S).trans (inf_eq_left.mpr h)

theorem exists_cut {S} (h : S ≤ (r.obj A).full) :
    ∃ (U : AddSubgroup (E A)) (hu : r.good U), r.cut U hu = S :=
  ⟨_, _, r.cut_piece_of_le h⟩

end Cuts

def arrow (f : E A →+ E B) (h : r.Admits f) : r.sheet.Arr :=
  ⟨r.obj A, r.obj B, r.block f, ⟨f,h,rfl⟩⟩

abbrev wireArr (f : E A →+ E B) (h : f ∈ r.wire A B) : r.sheet.Arr :=
  r.arrow f (r.admits_wire h)

def hom (A B) (f : r.sheet.Arr) : E A →+ E B := r.entry A B f.run

section Arrows
variable (f : E A →+ E B) (hf : r.Admits f)

@[simp] theorem src_arrow : (r.arrow f hf).src = r.obj A := rfl
@[simp] theorem tgt_arrow : (r.arrow f hf).tgt = r.obj B := rfl
theorem arrow_on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (r.arrow f hf) (r.obj A) (r.obj B)) := ⟨rfl,rfl⟩

theorem arrow_apply (x) : r.arrow f hf x = r.single B (f (r.eval A x)) := rfl

@[simp] theorem arrow_single (x) :
    r.arrow f hf (r.single A x) = r.single B (f x) := by simp [arrow_apply]

theorem arrow_congr {f g : E A →+ E B} {hf : r.Admits f} {hg : r.Admits g}
    (e : f = g) : r.arrow f hf = r.arrow g hg := by subst e; rfl

@[simp] theorem arrow_id (A) :
    r.arrow _ (r.admits_id A) = (r.obj A).id := rfl

@[simp] theorem arrow_zero (A B) :
    r.arrow _ (r.admits_zero A B) = (r.obj A).zero (r.obj B) :=
  Arr.ext rfl rfl fun _ => map_zero (r.single B)

theorem arrow_add (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow _ (hf.add hg) = r.arrow f hf + r.arrow g hg := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.add_apply ((r.arrow_on f hf).par (r.arrow_on g hg))]
  simp [arrow_apply]

theorem arrow_neg : r.arrow _ hf.neg = -r.arrow f hf := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [arrow_apply]

theorem arrow_comp (g : E C →+ E A) (hg : r.Admits g) :
    r.arrow _ (hf.comp hg) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (r.arrow f hf) (r.arrow g hg)) := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [arrow_apply]

@[simp] theorem arrow_fst (A B) :
    r.arrow _ (r.admits_wire (r.fst_wire A B)) = (r.obj A).fst (r.obj B) := rfl

@[simp] theorem arrow_snd (A B) :
    r.arrow _ (r.admits_wire (r.snd_wire A B)) = (r.obj A).snd (r.obj B) := rfl

@[simp] theorem arrow_inl (A B) :
    r.arrow _ (r.admits_wire (r.inl_wire A B)) = (r.obj A).inl (r.obj B) := rfl

@[simp] theorem arrow_inr (A B) :
    r.arrow _ (r.admits_wire (r.inr_wire A B)) = (r.obj A).inr (r.obj B) := rfl

theorem hom_apply (A B a x) : r.hom A B a x = r.eval B (a (r.single A x)) := rfl

@[simp] theorem hom_arrow : r.hom A B (r.arrow f hf) = f := r.entry_block f

@[simp] theorem arrow_inj (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow f hf = r.arrow g hg ↔ f = g :=
  ⟨fun e => by simpa using congrArg (r.hom A B) e, fun e => r.arrow_congr e⟩

theorem exists_arrow {a} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a (r.obj A) (r.obj B))) :
    ∃ (f : E A →+ E B) (hf : r.Admits f), r.arrow f hf = a := by
  have h : a.run ∈ r.sheet.arrows (r.obj A) (r.obj B) := by
    rw [← ha.src, ← ha.tgt]
    exact a.good
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf, Arr.ext ha.src.symm ha.tgt.symm (DFunLike.congr_fun e)⟩

theorem admits_hom (A B a) : r.Admits (r.hom A B a) := by
  obtain ⟨f,hf,e⟩ := r.exists_arrow
    (a := (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((r.obj B).id) (Conjectures.Bsd.SeedC03.Sheet.Arr.comp a ((r.obj A).id)))) (A := A) (B := B) ⟨rfl,rfl⟩
  suffices r.hom A B a = f from this ▸ hf
  ext x
  apply r.single_injective
  rw [← r.arrow_single f hf, e, Arr.comp_apply, Arr.comp_apply, Ob.id_apply (r.single_mem ..)]
  rfl

theorem arrow_hom_of_on {a} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a (r.obj A) (r.obj B))) :
    r.arrow _ (r.admits_hom A B a) = a := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  exact r.arrow_congr (r.hom_arrow f hf)

theorem arrow_hom (A B a) :
    r.arrow _ (r.admits_hom A B a) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((r.obj B).id) (Conjectures.Bsd.SeedC03.Sheet.Arr.comp a ((r.obj A).id))) :=
  Arr.ext rfl rfl fun _ => rfl

theorem map_arrow (S) :
    (r.arrow f hf).map S = r.cut _ (hf.map (r.piece_good A S)) :=
  Cut.sg_injective (r.map_block S.sg f)

theorem comap_arrow (T) :
    (r.arrow f hf).comap T = r.cut _ (hf.comap (r.piece_good B T)) :=
  Cut.sg_injective (r.comap_block T.adm f)

theorem cut_map (U) (hu : r.good U) :
    r.cut _ (hf.map hu) = (r.arrow f hf).map (r.cut U hu) := by
  rw [map_arrow]
  exact r.cut_congr (by simp)

theorem cut_comap (V) (hv : r.good V) :
    r.cut _ (hf.comap hv) = (r.arrow f hf).comap (r.cut V hv) := by
  rw [comap_arrow]
  exact r.cut_congr (by simp)

theorem piece_map {a} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a (r.obj A) (r.obj B))) (S) :
    r.piece B (a.map S) = (r.piece A S).map (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [map_arrow, piece_cut, hom_arrow]

theorem piece_comap {a} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a (r.obj A) (r.obj B))) (T) :
    r.piece A (a.comap T) = (r.piece B T).comap (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [comap_arrow, piece_cut, hom_arrow]

theorem ker_arrow :
    (r.arrow f hf).ker = r.cut _ (hf.comap (r.good_bot B)) := by
  rw [r.cut_comap f hf _ (r.good_bot B), cut_bot]; rfl

theorem im_arrow :
    (r.arrow f hf).im = r.cut _ (hf.map (r.good_top A)) :=
  (r.cut_map f hf _ (r.good_top A)).symm

theorem mono_arrow : (r.arrow f hf).Mono ↔ Function.Injective f := by
  rw [Arr.Mono, ker_arrow, ← r.cut_bot A, cut_inj, ← le_bot_iff, injective_iff_map_eq_zero]
  exact ⟨fun h x hx => h (show x ∈ _ from hx), fun h x hx => h x hx⟩

theorem epi_arrow : (r.arrow f hf).Epi ↔ Function.Surjective f := by
  rw [Arr.Epi, im_arrow, tgt_arrow, ← cut_top, cut_inj]
  refine ⟨fun h y => ?_, AddSubgroup.map_top_of_surjective f⟩
  have hy : y ∈ (⊤ : AddSubgroup (E A)).map f := by rw [h]; trivial
  obtain ⟨x,_,e⟩ := hy
  exact ⟨x,e⟩

theorem Admits.both {r : Raw O E} {f : E A →+ E B} (hf : r.Admits f) {g : E A →+ E C} (hg : r.Admits g) :
    r.Admits (r.both f g) := by
  have e : r.both f g = (r.inl B C).comp f + (r.inr B C).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [e]
  exact ((r.admits_wire (r.inl_wire ..)).comp hf).add ((r.admits_wire (r.inr_wire ..)).comp hg)

theorem arrow_both (g : E A →+ E C) (hg : r.Admits g) :
    r.arrow _ (hf.both hg) = (r.arrow f hf).pair (r.arrow g hg) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [(r.arrow_on f hf).pair_apply (r.arrow_on g hg)]
  simp [arrow_apply, both_apply, obj_zip]

theorem cut_graph :
    r.cut (r.graph f) hf = (r.arrow f hf).graph := by
  rw [Arr.graph, src_arrow, ← arrow_id, ← arrow_both, im_arrow]
  exact r.cut_congr (r.graph_eq_map f)

theorem piece_graph {a} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a (r.obj A) (r.obj B))) :
    r.piece (r.plus A B) a.graph = r.graph (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [← cut_graph, hom_arrow]
  exact piece_cut _ _ _

end Arrows
end Raw

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRawAPI

section P01BuilderModelRaw

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Model

universe v w
variable {O : Type 1} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} (m : Model.{1,v,w,1} s)
  (Z : O) (hz : (⊤ : Cut Z) = ⊥)
variable {A B C : O}

theorem pair_inl (A B) :
    m.act (P.inl A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_right ..).symm

theorem pair_inr (A B) :
    m.act (P.inr A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_left ..).symm

def wires (A B) : AddSubgroup (m.El A →+ m.El B) := by
  refine { carrier := Set.range m.act,
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact by
      rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
      exact ⟨_, m.act_add f g⟩
  · exact ⟨0, m.act_zero A B⟩
  · exact by
      rintro _ ⟨f,rfl⟩
      exact ⟨_, m.act_neg f⟩

def raw (Z : O) (hz : (⊤ : Cut Z) = ⊥) : Raw O m.El where
  zero := Z
  plus := P.plus
  pair := m.pair
  wire := m.wires
  good U := U ∈ Set.range m.sub
  zero_subsingleton := m.subsingleton_el hz
  wire_id A := ⟨_, m.act_id A⟩
  wire_comp := by
    rintro A B C _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_comp f g⟩
  wire_inl A B := ⟨_, m.pair_inl A B⟩
  wire_inr A B := ⟨_, m.pair_inr A B⟩
  wire_fst A B := ⟨P.fst A B, rfl⟩
  wire_snd A B := ⟨P.snd A B, rfl⟩
  good_top A := ⟨_, m.sub_top A⟩
  good_bot A := ⟨_, m.sub_bot A⟩
  good_inf := by
    rintro A _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, m.sub_inf u v⟩
  good_map := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_map f u⟩
  good_comap := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_comap f u⟩

theorem admits (f : Hom A B) : (m.raw Z hz).Admits (m.act f) := (m.raw Z hz).admits_wire ⟨f,rfl⟩

theorem good (u : Cut A) : (m.raw Z hz).good (m.sub u) := ⟨u,rfl⟩

def display : s.Display (m.raw Z hz).sheet where
  obj := (m.raw Z hz).obj
  arr f := (m.raw Z hz).arrow _ (m.admits Z hz f)
  cut u := (m.raw Z hz).cut _ (m.good Z hz u)
  arr_on _ := (m.raw Z hz).arrow_on ..
  arr_id A :=
    ((m.raw Z hz).arrow_congr (m.act_id A)).trans ((m.raw Z hz).arrow_id _)
  arr_comp g f :=
    ((m.raw Z hz).arrow_congr (m.act_comp g f)).trans
      ((m.raw Z hz).arrow_comp _ (m.admits Z hz g) _ (m.admits Z hz f))
  arr_add f g :=
    ((m.raw Z hz).arrow_congr (m.act_add f g)).trans
      ((m.raw Z hz).arrow_add _ (m.admits Z hz f) _ (m.admits Z hz g))
  cut_top A :=
    ((m.raw Z hz).cut_congr (m.sub_top A)).trans ((m.raw Z hz).cut_top _)
  cut_bot A :=
    ((m.raw Z hz).cut_congr (m.sub_bot A)).trans ((m.raw Z hz).cut_bot _)
  cut_inf u v :=
    ((m.raw Z hz).cut_congr (m.sub_inf u v)).trans ((m.raw Z hz).cut_inf _ _ (m.good Z hz u) (m.good Z hz v))
  cut_map f u :=
    ((m.raw Z hz).cut_congr (m.sub_map f u)).trans ((m.raw Z hz).cut_map _ (m.admits Z hz f) _ (m.good Z hz u))
  cut_comap f v :=
    ((m.raw Z hz).cut_congr (m.sub_comap f v)).trans ((m.raw Z hz).cut_comap _ (m.admits Z hz f) _ (m.good Z hz v))

theorem simulation : (m.display Z hz).Simulation where
  obj_plus _ _ := rfl
  arr_inl A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inl A B)
    exact (m.raw Z hz).arrow_congr (hf := m.admits Z hz _) (m.pair_inl A B)
  arr_inr A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inr A B)
    exact (m.raw Z hz).arrow_congr (hf := m.admits Z hz _) (m.pair_inr A B)
  arr_fst _ _ := rfl
  arr_snd _ _ := rfl
  cut_le u v :=
    ((m.raw Z hz).cut_le_cut _ _ (m.good Z hz u) (m.good Z hz v)).trans (m.sub_le u v)
  cut_surj {A} {_} h := by
    obtain ⟨U,hU,rfl⟩ := (m.raw Z hz).exists_cut (A := A) h
    obtain ⟨u,rfl⟩ := hU
    exact ⟨u,rfl⟩
  obj_bij := ⟨(m.raw Z hz).obj_injective, (m.raw Z hz).obj_surjective⟩

theorem display_zero : (m.display Z hz).obj Z = 0 := rfl

theorem intersection (h : m.Intersection) : (m.display Z hz).Intersection := by
  intro A v S hv x hx hall
  obtain ⟨x,rfl⟩ := ((m.raw Z hz).mem_full A x).mp hx
  refine ((m.raw Z hz).single_mem_cut _ (m.good Z hz v) _).mpr (h v S hv x ?_)
  exact fun w hw => ((m.raw Z hz).single_mem_cut _ (m.good Z hz w) _).mp (hall w hw)

end Seed.Model

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderModelRaw

section P01BuilderSimulation

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
variable {O : Type 1} {Hom : O → O → Type 1} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type 1}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}

theorem WeakPB.exists_simulation (pb : s.WeakPB)
    (Z : O) (hz : (⊤ : Cut Z) = ⊥) :
    ∃ (C : Sheet) (F : s.Display C),
      F.Simulation ∧ F.obj Z = 0 ∧ F.Intersection := by
  obtain ⟨m,h⟩ := pb.exists_model
  exact ⟨_, _, m.simulation Z hz, m.display_zero Z hz, m.intersection Z hz h⟩

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSimulation

end

/-
Adapted from OpenAI, openai/math, family 386, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/Cat
Source modules under Cat/Builder. The proof uses the verified SeedC03 definitions,
expands the operators and replaces project tactics with explicit proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
