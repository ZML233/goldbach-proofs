import Mathlib

/-
The Formal Conjectures Authors, Apache License 2.0, OPIT II 344.
The countable supports and projection argument are based on B. Tsaban,
A solution of the D-space Problem, Sections 2 and 3.
The selection uses a variant of Lemma 1 of D. Soukup and P. Szeptycki,
The union of two D-spaces need not be D.
-/
namespace Double344

open Set Filter

universe u
variable {X : Type u}

def Conv (s : X → Set X) (f : ℕ → X) (z : X) : Prop :=
  ∀ a : X, ∀ᶠ n in atTop, a ∈ s (f n) ↔ a ∈ s z

structure Ground (X : Type u) where
  s : X → Set X
  rk : X → Ordinal.{0}
  cnt : ∀ x, (s x).Countable
  inj : Function.Injective s
  small : ∀ x, rk x < Ordinal.omega 1
  lower : ∀ x y, y ∈ s x → rk y < rk x
  down : ∀ x (t : Set X), t ⊆ s x → ∃ y, s y = t ∧ rk y ≤ rk x
  sep : ∀ x y, rk y < rk x → ∀ f : ℕ → X, Function.Injective f →
    (∀ n, f n ∈ s x) → Conv s f y → False
  realize : ∀ D : Set X, D.Countable →
    (∀ f : ℕ → X, Function.Injective f → (∀ n, f n ∈ D) →
      ∀ y, Conv s f y → False) → ∃ x, s x = D

def DProp (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ V : X → Set X, (∀ x, IsOpen (V x) ∧ x ∈ V x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, V x) = Set.univ

def Mark (g : Ground X) (a : X) : Set (X × Bool) :=
  {p | a ∉ g.s p.1}

def PathSet (i : Bool) (f : ℕ → X) (z : X) : Set (X × Bool) :=
  Set.range (fun n => (f n, i)) ∪ {(z, !i)}

abbrev buildTop (g : Ground X) : TopologicalSpace (X × Bool) :=
  TopologicalSpace.generateFrom {U |
    (∃ a : X, U = Mark g a) ∨
    (∃ p : X × Bool, U = ({p} : Set (X × Bool))ᶜ) ∨
    ∃ (i : Bool) (f : ℕ → X) (z : X), Function.Injective f ∧
      Conv g.s f z ∧ U = (PathSet i f z)ᶜ}

abbrev sideTop (g : Ground X) (i : Bool) : TopologicalSpace X :=
  TopologicalSpace.induced (fun x => (x, i)) (buildTop g)

def row (X : Type u) (i : Bool) : Set (X × Bool) := {p | p.2 = i}

def SeqOK (g : Ground X) [TopologicalSpace X] : Prop :=
  ∀ (f : ℕ → X) (z : X), Function.Injective f → Conv g.s f z →
    IsClosed (Set.range f) ∧ IsDiscrete (Set.range f)

def Fits (g : Ground X) (V : X → Set X) (F : X → Finset X) (E : X → Set X) : Prop :=
  ∀ x, Disjoint (F x : Set X) (g.s x) ∧ (E x).Countable ∧
    ∀ y, Disjoint (F x : Set X) (g.s y) → y ∉ E x → y ∈ V x

abbrev Job (X : Type u) := Finset X ⊕ X

def seeks (F : X → Finset X) (y : X) : Job X → Prop
  | Sum.inl d => d ⊆ F y
  | Sum.inr p => y = p

def cost (F : X → Finset X) (y : X) : Job X → ℕ
  | Sum.inl d => (F y).card + 1 - d.card
  | Sum.inr _ => 0

def Step [TopologicalSpace X] (V : X → Set X) (F : X → Finset X) : Prop :=
  ∀ (R : Set X) (q : Job X), ∃ B : Set X, B ⊆ R ∧ B.Countable ∧
    IsClosed B ∧ IsDiscrete B ∧ ∃ Q : Set (Job X), Q.Countable ∧
      ∀ y ∈ R, seeks F y q → (∀ x ∈ B, y ∉ V x) →
        ∃ q' ∈ Q, seeks F y q' ∧ cost F y q' < cost F y q

end Double344

namespace Double344
open Set Filter
universe u

private inductive StageTree : Type
  | empty
  | node (f : ℕ → StageTree)

private def stageChild : StageTree → Set StageTree
  | .empty => ∅
  | .node f => Set.range f

private noncomputable def stageRank : StageTree → Ordinal.{0}
  | .empty => 0
  | .node f => ⨆ i : ℕ, Order.succ (stageRank (f i))

private theorem stage_lt {x y : StageTree} (h : y ∈ stageChild x) :
    stageRank y < stageRank x := by
  cases x with
  | empty => exact (Set.notMem_empty _ h).elim
  | node f =>
    obtain ⟨i, rfl⟩ := h
    rw [stageRank]
    exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun j => Order.succ (stageRank (f j))) i)

private theorem stage_mono {x y : StageTree} (h : stageChild x ⊆ stageChild y) :
    stageRank x ≤ stageRank y := by
  cases x with
  | empty => rw [stageRank]; exact bot_le
  | node f =>
    rw [stageRank]
    exact Ordinal.iSup_le fun i => Order.succ_le_of_lt (stage_lt (h ⟨i, rfl⟩))

private theorem stage_small (x : StageTree) : stageRank x < Ordinal.omega 1 := by
  induction x with
  | empty => rw [stageRank]; exact Ordinal.omega_pos _
  | node f ih =>
    rw [stageRank]
    exact Ordinal.iSup_lt_omega_one fun i => (Cardinal.isSuccLimit_omega 1).succ_lt (ih i)

private theorem stage_count (x : StageTree) : (stageChild x).Countable := by
  cases x with
  | empty => exact Set.countable_empty
  | node f => exact Set.countable_range f

private noncomputable def stageCanon (S : Set StageTree) : StageTree := by
  classical
  exact if h : ∃ x, stageChild x = S then h.choose else .empty

private theorem stage_canon {S : Set StageTree} (h : S.Countable) :
    stageChild (stageCanon S) = S := by
  have hx : ∃ x, stageChild x = S := by
    rcases S.eq_empty_or_nonempty with e | ne
    · exact ⟨.empty, e.symm⟩
    obtain ⟨f, hf⟩ := h.exists_eq_range ne
    exact ⟨.node f, hf.symm⟩
  rw [stageCanon, dite_eq_left hx]
  exact hx.choose_spec

private def stageGood (x : StageTree) : Prop :=
  x = stageCanon (stageChild x) ∧ (∀ y ∈ stageChild x, stageGood y) ∧
  ∀ y, stageRank y < stageRank x → stageGood y → ∀ f : ℕ → StageTree,
    Function.Injective f → (∀ n, f n ∈ stageChild x) → Conv stageChild f y → False
termination_by stageRank x
decreasing_by
  all_goals first | assumption | apply stage_lt; assumption

private theorem stage_good_child {x y : StageTree} (hx : stageGood x) (hy : y ∈ stageChild x) :
    stageGood y := by
  rw [stageGood] at hx
  exact hx.2.1 y hy

private abbrev StageX := ULift.{u} {x : StageTree // stageGood x}

private def stageOut (x : StageX.{u}) : StageTree := x.down.val

private theorem stage_inj : Function.Injective stageOut.{u} := by
  intro x y h
  exact ULift.ext (Subtype.ext h)

private def stageS (x : StageX.{u}) : Set StageX.{u} := stageOut ⁻¹' stageChild (stageOut x)

private theorem stage_image (x : StageX.{u}) :
    stageOut '' stageS x = stageChild (stageOut x) := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro ha
    exact ⟨ULift.up ⟨a, stage_good_child x.down.property ha⟩, ha, rfl⟩

private theorem stage_sep (x y : StageX.{u}) (hlt : stageRank (stageOut y) < stageRank (stageOut x))
    (f : ℕ → StageX.{u}) (hinj : Function.Injective f) (hm : ∀ n, f n ∈ stageS x)
    (hc : Conv stageS f y) : False := by
  have hx : stageGood (stageOut x) := x.down.property
  rw [stageGood] at hx
  apply hx.2.2 (stageOut y) hlt y.down.property (stageOut ∘ f) (stage_inj.comp hinj) hm
  intro a
  by_cases ha : stageGood a
  · exact hc (ULift.up ⟨a, ha⟩)
  · exact Eventually.of_forall fun n =>
      iff_of_false (fun h => ha (stage_good_child (f n).down.property h))
        (fun h => ha (stage_good_child y.down.property h))


private theorem stage_create (D : Set StageX.{u}) (hc : D.Countable)
    (h : ∀ y : StageX.{u}, stageRank (stageOut y) < stageRank (stageCanon (stageOut '' D)) →
      ∀ f : ℕ → StageX.{u}, Function.Injective f → (∀ n, f n ∈ D) → Conv stageS f y → False) :
    ∃ x, stageS x = D ∧ stageOut x = stageCanon (stageOut '' D) := by
  let c := stageCanon (stageOut '' D)
  have he : stageChild c = stageOut '' D := stage_canon (hc.image stageOut)
  have hg : stageGood c := by
    rw [stageGood]
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
    · intro y hy
      rw [he] at hy
      obtain ⟨a, _, rfl⟩ := hy
      exact a.down.property
    · intro y hlt hy f hi hm hcv
      rw [he] at hm
      choose g hg heq using hm
      have hegf : stageOut ∘ g = f := funext heq
      rw [← hegf] at hi hcv
      exact h (ULift.up ⟨y, hy⟩) hlt g (Function.Injective.of_comp hi) hg
        (fun a => hcv (stageOut a))
  refine ⟨ULift.up ⟨c, hg⟩, ?_, rfl⟩
  change stageOut ⁻¹' stageChild c = D
  rw [he, Set.preimage_image_eq _ stage_inj]

private theorem stage_s_inj : Function.Injective stageS.{u} := by
  intro x y h
  have hx : stageGood (stageOut x) := x.down.property
  have hy : stageGood (stageOut y) := y.down.property
  rw [stageGood] at hx hy
  apply stage_inj
  exact hx.1.trans ((congrArg stageCanon (by rw [← stage_image x, ← stage_image y, h])).trans hy.1.symm)

private theorem stage_down (x : StageX.{u}) (D : Set StageX.{u}) (hs : D ⊆ stageS x) :
    ∃ y, stageS y = D ∧ stageRank (stageOut y) ≤ stageRank (stageOut x) := by
  have hc : D.Countable := ((stage_count (stageOut x)).preimage stage_inj).mono hs
  have hl : stageRank (stageCanon (stageOut '' D)) ≤ stageRank (stageOut x) := by
    apply stage_mono
    rw [stage_canon (hc.image stageOut), ← stage_image]
    exact Set.image_mono hs
  obtain ⟨y, hy, he⟩ := stage_create D hc (fun z hz f hi hf =>
    stage_sep x z (hz.trans_le hl) f hi (fun n => hs (hf n)))
  exact ⟨y, hy, he.symm ▸ hl⟩

theorem stage_build : ∃ X : Type u, Nonempty (Ground X) := by
  refine ⟨StageX.{u}, ⟨⟨stageS, fun x => stageRank (stageOut x),
    fun x => (stage_count (stageOut x)).preimage stage_inj, stage_s_inj,
    fun x => stage_small (stageOut x), fun _ _ h => stage_lt h, stage_down, stage_sep, ?_⟩⟩⟩
  intro D hc h
  obtain ⟨x, he, _⟩ := stage_create D hc (fun y _ f hi hm => h f hi hm y)
  exact ⟨x, he⟩

end Double344

namespace Double344
open Set Filter
universe u
variable {X : Type u}

private theorem pick_extend {I : Type u} (S : X → Set I) (hS : ∀ x, (S x).Countable)
    (T : Set X) (A : {s : Set X // s.Countable}) :
    ∃ B : {s : Set X // s.Countable}, A.val ⊆ B.val ∧
      ∀ F : Set I, F.Finite → F ⊆ ⋃ x ∈ A.val, S x → ∀ t ∈ T, t ∉ A.val →
      ∃ x ∈ T, x ∈ B.val ∧ x ∉ A.val ∧ ∀ i ∈ F, (i ∈ S x ↔ i ∈ S t) := by
  classical
  let D : Set I := ⋃ x ∈ A.val, S x
  have hd : D.Countable := A.property.biUnion fun x _ => hS x
  let P : Set (Set I) := {F | F.Finite ∧ F ⊆ D}
  let : Countable P := (Set.countable_ofPred_finite_subset hd).to_subtype
  let V (p : P × P) (x : X) := x ∈ T ∧ x ∉ A.val ∧ p.1.val ∩ S x = p.2.val
  let W := {p : P × P // ∃ x, V p x}
  let w : W → X := fun p => Classical.choose p.property
  refine ⟨⟨A.val ∪ Set.range w, A.property.union (Set.countable_range w)⟩,
    Set.subset_union_left, ?_⟩
  intro F hfin hsub t ht hta
  let p : P × P :=
    (⟨F, hfin, hsub⟩, ⟨F ∩ S t, hfin.inter_of_left _, Set.inter_subset_left.trans hsub⟩)
  let q : W := ⟨p, t, ht, hta, rfl⟩
  have hw : V p (w q) := Classical.choose_spec q.property
  refine ⟨w q, hw.1, Or.inr (Set.mem_range_self q), hw.2.1, ?_⟩
  have he : F ∩ S (w q) = F ∩ S t := hw.2.2
  intro i hi
  exact ⟨fun h => (show i ∈ F ∩ S t from he ▸ ⟨hi, h⟩).2,
    fun h => (show i ∈ F ∩ S (w q) from he.symm ▸ ⟨hi, h⟩).2⟩

private theorem pick_diag {I : Type u} (S : X → Set I) (hS : ∀ x, (S x).Countable)
    (T : Set X) (hT : ¬ T.Countable) :
    ∃ (f : ℕ → X) (t : X) (V : Set I), Function.Injective f ∧
      (∀ n, f n ∈ T) ∧ t ∈ T ∧ ∀ i, ∀ᶠ n in atTop, (i ∈ S (f n) ↔ i ∈ V ∩ S t) := by
  classical
  choose next hn using pick_extend S hS T
  let C : ℕ → {s : Set X // s.Countable} :=
    Nat.rec ⟨∅, Set.countable_empty⟩ (fun _ A => next A)
  let A : ℕ → Set X := fun n => (C n).val
  have hm : Monotone A := monotone_nat_of_le_succ fun n => (hn (C n)).1
  have hU : (⋃ n, A n).Countable := Set.countable_iUnion fun n => (C n).property
  obtain ⟨t, ht, hta⟩ := Set.not_subset.mp (show ¬ T ⊆ ⋃ n, A n from
    fun h => hT (hU.mono h))
  let D : ℕ → Set I := fun n => ⋃ x ∈ A n, S x
  let V : Set I := ⋃ n, D n
  have hV : V.Countable := Set.countable_iUnion fun n =>
    (C n).property.biUnion fun x _ => hS x
  let : Countable V := hV.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  let K (n : ℕ) : Set I := Subtype.val '' (e ⁻¹' {i | i ≤ n})
  have hk (n : ℕ) : (K n).Finite := ((Set.finite_le_nat n).preimage he.injOn).image _
  have hs (n : ℕ) : ∃ x ∈ T, x ∈ A (n+1) ∧ x ∉ A n ∧
      ∀ i ∈ K n ∩ D n, (i ∈ S x ↔ i ∈ S t) :=
    (hn (C n)).2 _ ((hk n).inter_of_left _) Set.inter_subset_right t ht
      (fun h => hta (Set.mem_iUnion.mpr ⟨n, h⟩))
  choose f hf hfa hna hh using hs
  have hlt {i j : ℕ} (h : i < j) : f i ≠ f j := by
    intro hij
    exact hna j (hij ▸ hm h (hfa i))
  refine ⟨f, t, V, ?_, hf, ht, ?_⟩
  · intro i j hij
    exact le_antisymm (le_of_not_gt fun h => hlt h hij.symm)
      (le_of_not_gt fun h => hlt h hij)
  intro i
  by_cases hi : i ∈ V
  · obtain ⟨m, x, hx, hix⟩ : ∃ m, ∃ x ∈ A m, i ∈ S x := by
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp hi
      obtain ⟨x, hx, hix⟩ := Set.mem_iUnion₂.mp hm'
      exact ⟨m, x, hx, hix⟩
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (e ⟨i, hi⟩)] with n hmn hen
    have hki : i ∈ K n := ⟨⟨i, hi⟩, hen, rfl⟩
    have hdi : i ∈ D n := Set.mem_biUnion (hm hmn hx) hix
    exact (hh n i ⟨hki, hdi⟩).trans ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  · exact Filter.Eventually.of_forall fun n =>
      ⟨fun h => False.elim (hi (Set.mem_iUnion.mpr
        ⟨n+1, Set.mem_biUnion (hfa n) h⟩)), fun h => False.elim (hi h.1)⟩

theorem pick_seq (g : Ground X) (T : Set X) (hT : ¬ T.Countable)
    {k : ℕ} (a : X → Fin k → X) :
    ∃ (f : ℕ → X) (x : X) (t : X) (z : Fin k → X),
      Function.Injective f ∧ (∀ n, f n ∈ T) ∧ Conv g.s f x ∧ t ∈ T ∧
      ∀ j, Conv g.s (fun n => a (f n) j) (z j) ∧ g.rk (z j) ≤ g.rk (a t j) := by
  classical
  let b (x : X) (j : Option (Fin k)) : X := j.elim x (a x)
  let S : X → Set (Option (Fin k) × X) := fun x => {p | p.2 ∈ g.s (b x p.1)}
  have hs (x : X) : (S x).Countable := by
    apply Set.Countable.mono _ (Set.countable_iUnion (fun j =>
      (g.cnt (b x j)).image (fun y => (j, y))))
    exact fun p hp => Set.mem_iUnion.mpr ⟨p.1, p.2, hp, rfl⟩
  obtain ⟨f, t, V, hf, hft, ht, hv⟩ := pick_diag S hs T hT
  let L (j : Option (Fin k)) : Set X := {y | (j, y) ∈ V ∩ S t}
  have hl (j : Option (Fin k)) : L j ⊆ g.s (b t j) := fun _ hy => hy.2
  choose z hz hr using fun j => g.down (b t j) (L j) (hl j)
  have hc (j : Option (Fin k)) : Conv g.s (fun n => b (f n) j) (z j) := by
    intro y
    rw [hz j]
    exact hv (j, y)
  exact ⟨f, z none, t, fun j => z (some j), hf, hft, hc none, ht,
    fun j => ⟨hc (some j), hr (some j)⟩⟩
end Double344

namespace Double344
open Set Filter
universe u
variable {X : Type u}

private theorem petal_fiber {A : Type*} [Countable A] (T : Set X)
    (hT : ¬ T.Countable) (c : X → A) :
    ∃ i, ¬ {x | x ∈ T ∧ c x = i}.Countable := by
  by_contra h
  have hc : ∀ i, {x | x ∈ T ∧ c x = i}.Countable := fun i =>
    by_contra fun hi => h ⟨i, hi⟩
  apply hT
  refine (Set.countable_iUnion (t := fun i => {x | x ∈ T ∧ c x = i}) hc).mono ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨c x, hx, rfl⟩

private theorem petal_enum (P : X → Finset X) (k : ℕ) :
    ∃ a : X → Fin k → X, ∀ t, (P t).card = k → Set.range (a t) = (P t : Set X) := by
  classical
  have aux : ∀ t, ∃ b : Fin k → X, (P t).card = k → Set.range b = (P t : Set X) := by
    intro t
    by_cases ht : (P t).card = k
    · let e := Finset.equivFinOfCardEq ht
      refine ⟨fun j => (e.symm j).val, fun _ => ?_⟩
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact (e.symm j).property
      · intro hx
        exact ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩
    · exact ⟨fun _ => t, fun h => (ht h).elim⟩
  choose a ha using aux
  exact ⟨a, ha⟩

private theorem petal_miss (g : Ground X) (T : Set X) (P : X → Finset X)
    (hp : T.Pairwise fun x y => Disjoint (P x) (P y)) {k : ℕ}
    (a : X → Fin k → X) (f : ℕ → X) (z : Fin k → X)
    (hf : Function.Injective f) (ht : ∀ n, f n ∈ T)
    (he : ∀ n, Set.range (a (f n)) = (P (f n) : Set X))
    (hc : ∀ j, Conv g.s (fun n => a (f n) j) (z j))
    (y : X) (hl : ∀ n j, a (f n) j ∈ g.s y → g.rk (z j) < g.rk y) :
    ∃ n, Disjoint (P (f n) : Set X) (g.s y) := by
  have avoid : ∀ᶠ n in atTop, ∀ j, a (f n) j ∉ g.s y := by
    refine Filter.eventually_all.mpr ?_
    intro j
    have hm : ∀ n, a (f n) j ∈ P (f n) := by
      intro n
      change a (f n) j ∈ (P (f n) : Set X)
      rw [← he n]
      exact Set.mem_range_self j
    have hi : Function.Injective (fun n => a (f n) j) := by
      intro n m h
      change a (f n) j = a (f m) j at h
      by_contra hne
      have hd := hp (ht n) (ht m) (hf.ne hne)
      exact Finset.disjoint_left.mp hd (hm n) (h.symm ▸ hm m)
    by_contra h
    obtain ⟨φ, hφ, hsub⟩ := Filter.extraction_of_frequently_atTop
      (P := fun n => a (f n) j ∈ g.s y) h
    exact g.sep y (z j) (hl _ _ (hsub 0)) _ (hi.comp hφ.injective) hsub
      (fun b => hφ.tendsto_atTop.eventually (hc j b))
  obtain ⟨n, hn⟩ := avoid.exists
  refine ⟨n, Set.disjoint_left.mpr ?_⟩
  intro b hb
  rw [← he n] at hb
  obtain ⟨j, rfl⟩ := hb
  exact hn j

private theorem petal_uniform (g : Ground X) (S : Set X) (hS : ¬ S.Countable)
    {k : ℕ} (a : X → Fin k → X) (z : Fin k → X) :
    ∃ U : Set X, U ⊆ S ∧ ¬ U.Countable ∧
      ∀ t ∈ U, ∀ t' ∈ U, ∀ j i, g.rk (a t j) < g.rk (z i) →
        g.rk (a t j) = g.rk (a t' j) := by
  classical
  let B := ⋃ i, Set.Iio (g.rk (z i))
  have hB : B.Countable :=
    Set.countable_iUnion fun i => Cardinal.countable_Iio_of_lt_omega_one (g.small (z i))
  have : Countable B := hB.to_subtype
  let tag : Ordinal.{0} → Option B := fun r => if h : r ∈ B then some ⟨r,h⟩ else none
  let c : X → Fin k → Option B := fun t j => tag (g.rk (a t j))
  obtain ⟨b, hb⟩ := petal_fiber S hS c
  refine ⟨{t | t ∈ S ∧ c t = b}, fun _ h => h.1, hb, ?_⟩
  intro t ht t' ht' j i h
  have htB : g.rk (a t j) ∈ B := Set.mem_iUnion.mpr ⟨i, h⟩
  have eq : tag (g.rk (a t j)) = tag (g.rk (a t' j)) :=
    congrFun (ht.2.trans ht'.2.symm) j
  simp only [tag, dite_eq_left htB] at eq
  by_cases ht'B : g.rk (a t' j) ∈ B
  · rw [dite_eq_left ht'B] at eq
    exact congrArg Subtype.val (Option.some.inj eq)
  · rw [dite_eq_right ht'B] at eq
    contradiction

theorem petal_two (g : Ground X) (T : Set X) (hT : ¬ T.Countable)
    (P : X → Finset X) (hp : T.Pairwise fun x y => Disjoint (P x) (P y)) :
    ∃ (f₁ f₂ : ℕ → X) (x₁ x₂ : X), Function.Injective f₁ ∧ Function.Injective f₂ ∧
      Conv g.s f₁ x₁ ∧ Conv g.s f₂ x₂ ∧ (Set.range f₁ ∪ Set.range f₂) ⊆ T ∧
      ∀ y : X, ∃ t ∈ Set.range f₁ ∪ Set.range f₂, Disjoint (P t : Set X) (g.s y) := by
  obtain ⟨k, hk⟩ := petal_fiber T hT (fun t => (P t).card)
  let S := {t | t ∈ T ∧ (P t).card = k}
  obtain ⟨a, ha⟩ := petal_enum P k
  obtain ⟨f₁, x₁, _, z₁, hi₁, ht₁, hc₁, _, hz₁⟩ := pick_seq g S hk a
  obtain ⟨U, hu, hU, heq⟩ := petal_uniform g S hk a z₁
  obtain ⟨f₂, x₂, t₂, z₂, hi₂, ht₂, hc₂, ht, hz₂⟩ := pick_seq g U hU a
  have hm₁ : ∀ n, f₁ n ∈ T := fun n => (ht₁ n).1
  have hm₂ : ∀ n, f₂ n ∈ T := fun n => (hu (ht₂ n)).1
  refine ⟨f₁, f₂, x₁, x₂, hi₁, hi₂, hc₁, hc₂,
    Set.union_subset (Set.range_subset_iff.mpr hm₁) (Set.range_subset_iff.mpr hm₂), ?_⟩
  intro y
  by_cases h : ∀ j, g.rk (z₁ j) < g.rk y
  · obtain ⟨n, hn⟩ := petal_miss g T P hp a f₁ z₁ hi₁ hm₁
      (fun n => ha _ (ht₁ n).2) (fun j => (hz₁ j).1) y (fun _ j _ => h j)
    exact ⟨f₁ n, Or.inl (Set.mem_range_self n), hn⟩
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have low : ∀ n j, a (f₂ n) j ∈ g.s y → g.rk (z₂ j) < g.rk y := by
      intro n j hj
      have hl := g.lower y _ hj
      have e := heq _ (ht₂ n) _ ht j i (hl.trans_le (le_of_not_gt hi))
      exact lt_of_le_of_lt (hz₂ j).2 (e ▸ hl)
    obtain ⟨n, hn⟩ := petal_miss g T P hp a f₂ z₂ hi₂ hm₂
      (fun n => ha _ (hu (ht₂ n)).2) (fun j => (hz₂ j).1) y low
    exact ⟨f₂ n, Or.inr (Set.mem_range_self n), hn⟩

end Double344

namespace Double344
open Set Filter
universe u
variable {X : Type u}

private lemma batch_family (R : Set X) (P : X → Finset X) :
    ∃ T ⊆ R, (T.Pairwise fun x y => Disjoint (P x) (P y)) ∧
      ∀ y ∈ R, y ∉ T → ∃ a ∈ P y, a ∈ ⋃ t ∈ T, (P t : Set X) := by
  classical
  let S : Set (Set X) := {T | T ⊆ R ∧ T.Pairwise fun x y => Disjoint (P x) (P y)}
  have hz : ∃ T, Maximal (· ∈ S) T := by
    apply zorn_subset
    intro c hc hd
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · exact Set.sUnion_subset fun _ ht => (hc ht).1
    · exact (Set.pairwise_sUnion hd.directedOn).2 fun _ ht => (hc ht).2
  obtain ⟨T, hT, hmax⟩ := hz
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro y hy hyn
  have hhit : ∃ t ∈ T, ¬ Disjoint (P y) (P t) := by
    by_contra hn
    have hp : ∀ t ∈ T, Disjoint (P y) (P t) := fun t ht =>
      by_contra fun h => hn ⟨t, ht, h⟩
    have hi : insert y T ∈ S :=
      ⟨Set.insert_subset hy hT.1, hT.2.insert fun t ht _ => ⟨hp t ht, (hp t ht).symm⟩⟩
    have he : insert y T ⊆ T := hmax hi (Set.subset_insert y T)
    exact hyn (he (Set.mem_insert y T))
  obtain ⟨t, ht, hnt⟩ := hhit
  obtain ⟨a, ha, hat⟩ := Finset.not_disjoint_iff.mp hnt
  exact ⟨a, ha, Set.mem_iUnion₂.mpr ⟨t, ht, hat⟩⟩

theorem batch_step (g : Ground X) [TopologicalSpace X] [T1Space X] (hs : SeqOK g)
    (V : X → Set X) (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x)
    (F : X → Finset X) (E : X → Set X) (h : Fits g V F E) : Step V F := by
  classical
  intro R q
  cases q with
  | inr p =>
    have hf : (R ∩ {p}).Finite := (Set.finite_singleton p).subset Set.inter_subset_right
    refine ⟨R ∩ {p}, Set.inter_subset_left, hf.countable, hf.isClosed, hf.isDiscrete,
      ∅, Set.countable_empty, ?_⟩
    intro y hy he hn
    exact (hn y ⟨hy, he⟩ (hV y).2).elim
  | inl d =>
    let P : X → Finset X := fun x => F x \ d
    obtain ⟨T, hTR, hp, hhit⟩ := batch_family R P
    by_cases hT : T.Countable
    · let H := ⋃ t ∈ T, (P t : Set X)
      have hH : H.Countable := hT.biUnion fun t _ => (P t).finite_toSet.countable
      let grow : X → Job X := fun a => Sum.inl (insert a d)
      refine ⟨∅, Set.empty_subset _, Set.countable_empty, isClosed_empty,
        Set.finite_empty.isDiscrete, Sum.inr '' T ∪ grow '' H,
        (hT.image Sum.inr).union (hH.image grow), ?_⟩
      intro y hy hd _
      change d ⊆ F y at hd
      have hcard := Finset.card_le_card hd
      by_cases hyt : y ∈ T
      · refine ⟨Sum.inr y, Or.inl ⟨y, hyt, rfl⟩, rfl, ?_⟩
        simp only [cost]
        omega
      obtain ⟨a, ha, haH⟩ := hhit y hy hyt
      obtain ⟨haf, had⟩ := Finset.mem_sdiff.mp ha
      refine ⟨grow a, Or.inr ⟨a, haH, rfl⟩, Finset.insert_subset_iff.mpr ⟨haf, hd⟩, ?_⟩
      simp only [grow, cost, Finset.card_insert_of_notMem had]
      omega
    · obtain ⟨f₁, f₂, x₁, x₂, hi₁, hi₂, hc₁, hc₂, hBT, havoid⟩ :=
        petal_two g T hT P hp
      let B := Set.range f₁ ∪ Set.range f₂
      have hB : B.Countable := (Set.countable_range f₁).union (Set.countable_range f₂)
      obtain ⟨hcl₁, his₁⟩ := hs f₁ x₁ hi₁ hc₁
      obtain ⟨hcl₂, his₂⟩ := hs f₂ x₂ hi₂ hc₂
      have hE : (⋃ x ∈ B, E x).Countable := hB.biUnion fun x _ => (h x).2.1
      refine ⟨B, hBT.trans hTR, hB, hcl₁.union hcl₂, his₁.union his₂ hcl₁ hcl₂,
        Sum.inr '' (⋃ x ∈ B, E x), hE.image Sum.inr, ?_⟩
      intro y _ hd hn
      change d ⊆ F y at hd
      obtain ⟨t, ht, hty⟩ := havoid y
      have hdis : Disjoint (F t : Set X) (g.s y) := by
        refine Set.disjoint_left.mpr ?_
        intro a ha has
        by_cases had : a ∈ d
        · exact Set.disjoint_left.mp (h y).1 (hd had) has
        · exact Set.disjoint_left.mp hty (Finset.mem_sdiff.mpr ⟨ha, had⟩) has
      have hye : y ∈ E t := by
        by_contra hnE
        exact hn t ht ((h t).2.2 y hdis hnE)
      refine ⟨Sum.inr y, ⟨y, Set.mem_iUnion₂.mpr ⟨t, ht, hye⟩, rfl⟩, rfl, ?_⟩
      have hcard := Finset.card_le_card hd
      simp only [cost]
      omega
end Double344

namespace Double344
open Set Filter
universe u
variable {X : Type u}

private theorem queue_step [TopologicalSpace X] (V : X → Set X) (F : X → Finset X)
    (h : Step V F) (R : Set X) (q : Job X) :
    ∃ (B : Set X) (L : ℕ → Job X), B ⊆ R ∧ IsClosed B ∧ IsDiscrete B ∧
      ∀ y ∈ R, seeks F y q → (∀ x ∈ B, y ∉ V x) →
        ∃ i, seeks F y (L i) ∧ cost F y (L i) < cost F y q := by
  obtain ⟨B, hB, _, hc, hd, Q, hQ, hq⟩ := h R q
  obtain ⟨L, hL⟩ := (hQ.insert q).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨B, L, hB, hc, hd, ?_⟩
  intro y hy hs hm
  obtain ⟨q', hq', hs', hl⟩ := hq y hy hs hm
  have hmem : q' ∈ Set.range L := by
    rw [← hL]
    exact Set.mem_insert_of_mem _ hq'
  obtain ⟨i, rfl⟩ := hmem
  exact ⟨i, hs', hl⟩

private theorem queue_schedule (V : X → Set X)
    (B : Set X → Job X → Set X) (L : Set X → Job X → ℕ → Job X) :
    ∃ (R : ℕ → Set X) (q : ℕ → Job X), R 0 = Set.univ ∧ q 0 = Sum.inl ∅ ∧
      (∀ n, R (n + 1) = {y | y ∈ R n ∧ ∀ x ∈ B (R n) (q n), y ∉ V x}) ∧
      ∀ n i, q (Nat.pair n i + 1) = L (R n) (q n) i := by
  let advance : ℕ → Set X × (ℕ → Job X) → Set X × (ℕ → Job X) := fun n s =>
    ({y | y ∈ s.1 ∧ ∀ x ∈ B s.1 (s.2 n), y ∉ V x},
     fun k => if (Nat.unpair (k - 1)).1 = n then
       L s.1 (s.2 n) (Nat.unpair (k - 1)).2 else s.2 k)
  let aux : ℕ → Set X × (ℕ → Job X) :=
    Nat.rec (motive := fun _ => Set X × (ℕ → Job X))
      (Set.univ, fun _ => Sum.inl ∅) advance
  refine ⟨fun n => (aux n).1, fun n => (aux n).2 n, rfl, rfl, fun _ => rfl, ?_⟩
  intro n i
  have he (m : ℕ) : aux (m + 1) = advance m (aux m) := rfl
  have hslot (m : ℕ) (hm : n < m) :
      (aux m).2 (Nat.pair n i + 1) = L (aux n).1 ((aux n).2 n) i := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [he]
      by_cases hn : n = m
      · subst m
        simp only [advance, Nat.add_sub_cancel, Nat.unpair_pair, ite_true]
      · simpa only [advance, Nat.add_sub_cancel, Nat.unpair_pair, hn, ite_false] using
          (ih (by omega))
  exact hslot _ (Nat.lt_succ_of_le (Nat.left_le_pair n i))

private theorem queue_cover (V : X → Set X) (F : X → Finset X)
    (R B : ℕ → Set X) (q : ℕ → Job X) (hr : R 0 = Set.univ) (hq : q 0 = Sum.inl ∅)
    (hn : ∀ n, R (n + 1) = {y | y ∈ R n ∧ ∀ x ∈ B n, y ∉ V x})
    (hs : ∀ n, ∀ y ∈ R n, seeks F y (q n) → (∀ x ∈ B n, y ∉ V x) →
        ∃ m, seeks F y (q m) ∧ cost F y (q m) < cost F y (q n)) :
    ∀ y, ∃ n, ∃ x ∈ B n, y ∈ V x := by
  intro y
  by_contra h
  have hm (n : ℕ) : ∀ x ∈ B n, y ∉ V x := fun x hx hy => h ⟨n, x, hx, hy⟩
  have hy (n : ℕ) : y ∈ R n := by
    induction n with
    | zero => rw [hr]; exact Set.mem_univ _
    | succ n ih => rw [hn]; exact ⟨ih, hm n⟩
  have h0 : seeks F y (q 0) := by rw [hq]; exact Finset.empty_subset _
  obtain ⟨n, hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun m => seeks F y (q m))
    (fun m => cost F y (q m)) ⟨0, h0⟩
  obtain ⟨m, hseek, hlt⟩ := hs n y (hy n) hmin.1 (hm n)
  exact (not_le_of_gt hlt) (hmin.2 hseek hlt.le)

private theorem queue_closed [TopologicalSpace X] (B : ℕ → Set X)
    (hc : ∀ n, IsClosed (B n)) (hd : ∀ n, IsDiscrete (B n)) (hf : LocallyFinite B) :
    IsClosed (⋃ n, B n) ∧ IsDiscrete (⋃ n, B n) := by
  have hall (s : Set X) (hs : s ⊆ ⋃ n, B n) : IsClosed s := by
    have hf' : LocallyFinite (fun n => s ∩ B n) := hf.subset fun _ => Set.inter_subset_right
    have hu := hf'.isClosed_iUnion (fun n =>
      isClosed_of_subset_discrete_closed Set.inter_subset_right (hd n) (hc n))
    rwa [← Set.inter_iUnion, Set.inter_eq_self_of_subset_left hs] at hu
  exact ⟨hall _ Set.Subset.rfl, isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun s hs => ⟨s, hall s hs, Set.inter_eq_self_of_subset_left hs⟩⟩

private theorem queue_finish [TopologicalSpace X] (V : X → Set X)
    (hV : ∀ x, IsOpen (V x)) (R B : ℕ → Set X)
    (hn : ∀ n, R (n + 1) = {y | y ∈ R n ∧ ∀ x ∈ B n, y ∉ V x})
    (hb : ∀ n, B n ⊆ R n) (hc : ∀ n, IsClosed (B n)) (hd : ∀ n, IsDiscrete (B n))
    (hs : ∀ y, ∃ n, ∃ x ∈ B n, y ∈ V x) :
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, V x) = Set.univ := by
  have hr : Antitone R := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hn]
    exact fun _ hy => hy.1
  have hf : LocallyFinite B := by
    intro y
    obtain ⟨n, x, hx, hy⟩ := hs y
    refine ⟨V x, (hV x).mem_nhds hy, (Set.finite_Iic n).subset ?_⟩
    rintro m ⟨z, hz, hv⟩
    show m ≤ n
    by_contra! hlt
    have hzr : z ∈ R (n + 1) := hr hlt (hb m hz)
    rw [hn] at hzr
    exact hzr.2 x hx hv
  obtain ⟨hcl, hdis⟩ := queue_closed B hc hd hf
  refine ⟨⋃ n, B n, hcl, hdis, Set.eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨n, x, hx, hy⟩ := hs y
  exact Set.mem_iUnion₂.mpr ⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩, hy⟩

theorem queue_run [TopologicalSpace X] (V : X → Set X) (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x)
    (F : X → Finset X) (h : Step V F) :
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, V x) = Set.univ := by
  choose B L hBL using queue_step V F h
  obtain ⟨R, q, hr, hq, hn, hpair⟩ := queue_schedule V B L
  let C : ℕ → Set X := fun n => B (R n) (q n)
  apply queue_finish V (fun x => (hV x).1) R C hn (fun n => (hBL (R n) (q n)).1)
    (fun n => (hBL (R n) (q n)).2.1) (fun n => (hBL (R n) (q n)).2.2.1)
  apply queue_cover V F R C q hr hq hn
  intro n y hy hs hm
  obtain ⟨i, hi⟩ := (hBL (R n) (q n)).2.2.2 y hy hs hm
  refine ⟨Nat.pair n i + 1, ?_⟩
  rw [hpair]
  exact hi

end Double344

namespace Double344
open Set Filter
universe u
variable {X : Type u}

private lemma layer_t1 (g : Ground X) (i : Bool) : @T1Space X (sideTop g i) := by
  let : TopologicalSpace (X × Bool) := buildTop g
  let : TopologicalSpace X := sideTop g i
  refine ⟨fun x => ?_⟩
  apply isClosed_induced_iff.mpr
  refine ⟨{(x, i)}, isOpen_compl_iff.mp ?_, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl ⟨(x, i), rfl⟩))
  · ext y
    simp

private lemma layer_closed (g : Ground X) (i : Bool) {f : ℕ → X} {z : X}
    (hf : Function.Injective f) (hz : Conv g.s f z) :
    @IsClosed X (sideTop g i) (Set.range f) := by
  let : TopologicalSpace (X × Bool) := buildTop g
  apply isClosed_induced_iff.mpr
  refine ⟨PathSet i f z, isOpen_compl_iff.mp ?_, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inr (Or.inr ⟨i, f, z, hf, hz, rfl⟩))
  · ext y
    cases i <;> simp [PathSet]

private lemma layer_sequences (g : Ground X) (i : Bool) : @SeqOK X g (sideTop g i) := by
  let : TopologicalSpace X := sideTop g i
  let : T1Space X := layer_t1 g i
  intro f z hf hz
  refine ⟨layer_closed g i hf hz, isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_⟩
  rintro _ ⟨m, rfl⟩
  let h : ℕ → X := fun n => f (n + (m + 1))
  have hi : Function.Injective h := fun _ _ he => Nat.add_right_cancel (hf he)
  have hc : Conv g.s h z := fun a => (tendsto_add_atTop_nat (m + 1)).eventually (hz a)
  have hA : IsClosed (f '' Set.Iio m) := ((Set.finite_Iio m).image f).isClosed
  refine ⟨(f '' Set.Iio m ∪ Set.range h)ᶜ, (hA.union (layer_closed g i hi hc)).isOpen_compl, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨hu, n, rfl⟩
    rcases lt_trichotomy n m with hl | rfl | hg
    · exact False.elim (hu (Or.inl ⟨n, hl, rfl⟩))
    · exact rfl
    · exact False.elim (hu (Or.inr ⟨n - (m + 1), congrArg f (Nat.sub_add_cancel hg)⟩))
  · refine Set.singleton_subset_iff.mpr ⟨?_, Set.mem_range_self m⟩
    rintro (⟨n, hn, he⟩ | ⟨n, he⟩)
    · exact (ne_of_lt (show n < m from hn)) (hf he)
    · have : n + (m + 1) = m := hf he
      omega

private lemma layer_basic (g : Ground X) (i : Bool) (x : X) {U : Set (X × Bool)}
    (hU : @IsOpen (X × Bool) (buildTop g) U) :
    (x, i) ∈ U → ∃ (F : Finset X) (E : Set X), Disjoint (F : Set X) (g.s x) ∧
      E.Countable ∧ ∀ y, Disjoint (F : Set X) (g.s y) → y ∉ E → (y, i) ∈ U := by
  classical
  induction hU with
  | basic U hb =>
    intro hx
    rcases hb with ⟨a, rfl⟩ | ⟨p, rfl⟩ | ⟨j, f, z, _, _, rfl⟩
    · refine ⟨{a}, ∅, ?_, Set.countable_empty, ?_⟩
      · rw [Finset.coe_singleton, Set.disjoint_singleton_left]
        exact hx
      · intro y hy _
        rw [Finset.coe_singleton, Set.disjoint_singleton_left] at hy
        exact hy
    · refine ⟨∅, {p.1}, by simp, Set.countable_singleton _, ?_⟩
      intro y _ hy he
      exact hy (congrArg Prod.fst (show (y, i) = p from he))
    · have hc : (PathSet j f z).Countable :=
        (Set.countable_range _).union (Set.countable_singleton _)
      have hi : Function.Injective (fun y : X => (y, i)) := fun _ _ he => congrArg Prod.fst he
      exact ⟨∅, _, by simp, hc.preimage hi, fun _ _ hy => hy⟩
  | univ =>
    exact fun _ => ⟨∅, ∅, by simp, Set.countable_empty, fun _ _ _ => Set.mem_univ _⟩
  | inter _ _ _ _ ha hb =>
    intro hx
    obtain ⟨F, E, hF, hE, hFE⟩ := ha hx.1
    obtain ⟨G, D, hG, hD, hGD⟩ := hb hx.2
    refine ⟨F ∪ G, E ∪ D, ?_, hE.union hD, ?_⟩
    · rw [Finset.coe_union, Set.disjoint_union_left]
      exact ⟨hF, hG⟩
    · intro y hy he
      rw [Finset.coe_union, Set.disjoint_union_left] at hy
      exact ⟨hFE y hy.1 (fun h => he (Or.inl h)), hGD y hy.2 (fun h => he (Or.inr h))⟩
  | sUnion _ _ ih =>
    rintro ⟨V, hV, hx⟩
    obtain ⟨F, E, hF, hE, h⟩ := ih V hV hx
    exact ⟨F, E, hF, hE, fun y hy he => ⟨V, hV, h y hy he⟩⟩

theorem layer_data (g : Ground X) (i : Bool) :
    letI : TopologicalSpace X := sideTop g i
    T1Space X ∧ SeqOK g ∧ ∀ V : X → Set X, (∀ x, IsOpen (V x) ∧ x ∈ V x) →
      ∃ (F : X → Finset X) (E : X → Set X), Fits g V F E := by
  let : TopologicalSpace X := sideTop g i
  let : TopologicalSpace (X × Bool) := buildTop g
  refine ⟨layer_t1 g i, layer_sequences g i, ?_⟩
  intro V hV
  have h (x : X) : ∃ (F : Finset X) (E : Set X), Disjoint (F : Set X) (g.s x) ∧
      E.Countable ∧ ∀ y, Disjoint (F : Set X) (g.s y) → y ∉ E → y ∈ V x := by
    obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp (hV x).1
    rw [← he]
    exact layer_basic g i x hU (show x ∈ (fun y => (y, i)) ⁻¹' U from he.symm ▸ (hV x).2)
  choose F E he using h
  exact ⟨F, E, he⟩
end Double344

namespace Double344
open Set Filter
universe u
variable {X : Type u}

private theorem whole_avoid {f : ℕ → X} (hf : Function.Injective f) (x : X) :
    ∀ᶠ n in atTop, f n ≠ x := by
  by_cases hx : ∃ n, f n = x
  · obtain ⟨n, rfl⟩ := hx
    filter_upwards [eventually_gt_atTop n] with m hm he
    exact hm.ne' (hf he)
  · exact Eventually.of_forall fun n hn => hx ⟨n, hn⟩

private theorem whole_finite {f : ℕ → X} (hf : Function.Injective f) (v : ℕ → X) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ m < N, f n ≠ v m := by
  induction N with
  | zero => exact Eventually.of_forall fun _ m hm => (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    filter_upwards [ih, whole_avoid hf (v N)] with n hn he m hm
    rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with h | h
    · exact h.symm ▸ he
    · exact hn m h

private theorem whole_disjoint (g : Ground X) {f v : ℕ → X} {z w : X}
    (hf : Function.Injective f) (hz : Conv g.s f z) (hw : Conv g.s v w) (hne : z ≠ w) :
    ∀ᶠ n in atTop, f n ∉ Set.range v := by
  have hdiff : ∃ a : X, ¬ (a ∈ g.s z ↔ a ∈ g.s w) := by
    by_contra! he
    exact hne (g.inj (Set.ext he))
  obtain ⟨a, ha⟩ := hdiff
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw a)
  filter_upwards [hz a, whole_finite hf v N] with n hn he
  rintro ⟨m, hm⟩
  rcases lt_or_ge m N with h | h
  · exact he m h hm.symm
  · have hu := hN m h
    rw [hm] at hu
    exact ha (hn.symm.trans hu)

private theorem whole_tendsto (g : Ground X) (i : Bool) {f : ℕ → X} {z : X}
    (hf : Function.Injective f) (hz : Conv g.s f z) :
    Tendsto (fun n => (f n, i)) atTop (@nhds (X × Bool) (buildTop g) (z, !i)) := by
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  intro U hU hu
  change ∀ᶠ n in atTop, (f n, i) ∈ U
  rcases hU with ⟨a, rfl⟩ | ⟨p, rfl⟩ | ⟨j, v, w, _, hw, rfl⟩
  · filter_upwards [hz a] with n hn
    exact fun h => hu (hn.mp h)
  · filter_upwards [whole_avoid hf p.1] with n hn
    exact fun h => hn (congrArg Prod.fst (Set.mem_singleton_iff.mp h))
  · have hr : ∀ᶠ n in atTop, (f n, i) ∉ Set.range (fun m => (v m, j)) := by
      by_cases hij : i = j
      · subst j
        have hne : z ≠ w := by
          intro he
          apply hu
          exact Or.inr (Set.mem_singleton_iff.mpr (congrArg (fun x => (x, !i)) he))
        filter_upwards [whole_disjoint g hf hz hw hne] with n hn
        rintro ⟨m, hm⟩
        exact hn ⟨m, congrArg Prod.fst hm⟩
      · refine Eventually.of_forall ?_
        rintro n ⟨m, hm⟩
        exact hij (congrArg Prod.snd hm.symm)
    filter_upwards [hr, whole_avoid hf w] with n hn he
    rintro (h | h)
    · exact hn h
    · exact he (congrArg Prod.fst (Set.mem_singleton_iff.mp h))

theorem whole_bad (g : Ground X) :
    letI : TopologicalSpace (X × Bool) := buildTop g
    T1Space (X × Bool) ∧ ¬ DProp (X × Bool) := by
  let : TopologicalSpace (X × Bool) := buildTop g
  constructor
  · refine ⟨fun p => isOpen_compl_iff.mp ?_⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl ⟨p, rfl⟩))
  intro hD
  let V : X × Bool → Set (X × Bool) := fun p => Mark g p.1
  have hV (p : X × Bool) : IsOpen (V p) ∧ p ∈ V p := by
    constructor
    · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨p.1, rfl⟩)
    · exact fun h => lt_irrefl _ (g.lower p.1 p.1 h)
  obtain ⟨D, hc, hd, hcover⟩ := hD V hV
  let C : Set X := Prod.fst '' D
  have hnone : ∀ f : ℕ → X, Function.Injective f → (∀ n, f n ∈ C) →
      ∀ z, Conv g.s f z → False := by
    intro f hf hmem z hz
    have off (i : Bool) : ∀ᶠ n in atTop, (f n, i) ∉ D := by
      let A : Set (X × Bool) := {p | p ∈ D ∧ p.2 = i}
      have hA : IsClosed A := isClosed_of_subset_discrete_closed (fun _ h => h.1) hd hc
      have hnot : (z, !i) ∈ Aᶜ := by
        intro h
        have he : (!i) = i := h.2
        cases i <;> contradiction
      have he : ∀ᶠ n in atTop, (f n, i) ∈ Aᶜ :=
        (whole_tendsto g i hf hz) (hA.isOpen_compl.mem_nhds hnot)
      exact he.mono fun _ hn h => hn ⟨h, rfl⟩
    obtain ⟨n, h0, h1⟩ := ((off false).and (off true)).exists
    obtain ⟨⟨x, b⟩, hx, he⟩ := hmem n
    change x = f n at he
    subst x
    cases b
    · exact h0 hx
    · exact h1 hx
  have hcount : C.Countable := by
    by_contra hn
    obtain ⟨f, z, _, _, hf, hmem, hz, _, _⟩ :=
      pick_seq g C hn (fun x (_ : Fin 0) => x)
    exact hnone f hf hmem z hz
  obtain ⟨x, hx⟩ := g.realize C hcount hnone
  have h : (x, false) ∈ ⋃ p ∈ D, V p := by
    rw [hcover]
    exact Set.mem_univ _
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
  obtain ⟨hpd, hpv⟩ := Set.mem_iUnion.mp hp
  apply hpv
  change p.1 ∈ g.s x
  rw [hx]
  exact ⟨p, hpd, rfl⟩
end Double344

namespace Double344
open Set Filter
universe u
variable {X : Type u}

theorem transfer_along {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Topology.IsInducing f) (hs : Function.Surjective f)
    (h : DProp X) : DProp Y := by
  intro V hV
  obtain ⟨D, hcl, hd, hc⟩ := h (fun x => f ⁻¹' V (f x))
    (fun x => ⟨(hV (f x)).1.preimage hf.continuous, (hV (f x)).2⟩)
  have hr : IsClosed (Set.range f) := by rw [hs.range_eq]; exact isClosed_univ
  refine ⟨f '' D, hf.isClosedMap hr _ hcl, hd.image hf, Set.eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨d, hdD, hxd⟩ := Set.mem_iUnion₂.mp (hc.symm ▸ Set.mem_univ x)
  exact Set.mem_iUnion₂.mpr ⟨f d, ⟨d, hdD, rfl⟩, hxd⟩

theorem transfer_side (g : Ground X) (i : Bool)
    (h : @DProp X (sideTop g i)) :
    letI : TopologicalSpace (X × Bool) := buildTop g
    DProp (row X i) := by
  let : TopologicalSpace (X × Bool) := buildTop g
  let : TopologicalSpace X := sideTop g i
  have hi : Topology.IsInducing (fun x : X => (x, i)) := ⟨rfl⟩
  have hm (x : X) : (x, i) ∈ row X i := rfl
  refine transfer_along _ (hi.codRestrict hm) ?_ h
  rintro ⟨⟨x, b⟩, hx⟩
  change b = i at hx
  subst b
  exact ⟨x, rfl⟩

end Double344

namespace Double344
universe u

theorem obstruction (h : ∀ (X : Type u) (_ : TopologicalSpace X), T1Space X →
    (∃ A B : Set X, A ∪ B = Set.univ ∧ DProp A ∧ DProp B) → DProp X) : False := by
  obtain ⟨X, ⟨g⟩⟩ := stage_build.{u}
  let : TopologicalSpace (X × Bool) := buildTop g
  obtain ⟨ht, hn⟩ := whole_bad g
  apply hn
  apply h _ _ ht
  have both (i : Bool) : DProp (row X i) := by
    apply transfer_side g i
    let : TopologicalSpace X := sideTop g i
    obtain ⟨h1, hs, hv⟩ := layer_data g i
    let : T1Space X := h1
    intro V hV
    obtain ⟨F, E, he⟩ := hv V hV
    exact queue_run V hV F (batch_step g hs V hV F E he)
  refine ⟨row X false, row X true, ?_, both false, both true⟩
  exact Set.eq_univ_of_forall fun ⟨_, b⟩ => by cases b <;> simp [row]

end Double344

theorem Conjectures.Cuts.Refute2592909116fff9395c96e103 : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T1Space X → (∃ A B : Set X, A ∪ B = Set.univ ∧ (∀ N : (A) → Set (A), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (A), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ) ∧ (∀ N : (B) → Set (B), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (B), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) → (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  exact Double344.obstruction
