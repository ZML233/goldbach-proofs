import Mathlib

/-
The Formal Conjectures Authors, Apache License 2.0, OPIT II 344.
The countable supports and projection argument are based on B. Tsaban,
A solution of the D-space Problem, Sections 2 and 3.
The selection uses a variant of Lemma 1 of D. Soukup and P. Szeptycki,
The union of two D-spaces need not be D.
This work refines our two-colour construction for the T1 version of 344.
-/
namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}

def Conv (s : X → Set X) (lab : X → ℝ) (f : ℕ → X) (z : X) : Prop :=
  Tendsto (fun n => lab (f n)) atTop (𝓝 (lab z)) ∧
    ∀ a : X, ∀ᶠ n in atTop, a ∈ s (f n) ↔ a ∈ s z

structure Ground (X : Type u) where
  s : X → Set X
  K : X → Set X
  lab : X → ℝ
  rk : X → Ordinal.{0}
  cnt : ∀ x, (K x).Countable
  sub : ∀ x, s x ⊆ K x
  same : ∀ x y, lab x = lab y → K x = K y
  inj : ∀ x y, lab x = lab y → s x = s y → x = y
  small : ∀ x, rk x < Ordinal.omega 1
  lower : ∀ x y, y ∈ s x → rk y < rk x
  full : ∀ x (t : Set X), t ⊆ K x → ∃ y, s y = t ∧ lab y = lab x ∧ rk y ≤ rk x
  sep : ∀ x y, rk y < rk x → ∀ f : ℕ → X, Function.Injective f →
    (∀ n, f n ∈ s x) → Conv s lab f y → False
  realize : ∀ D : Set X, D.Countable →
    (∀ f : ℕ → X, Function.Injective f → (∀ n, f n ∈ D) →
      ∀ y, Conv s lab f y → False) → ∃ x, s x = D

def DProp (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ V : X → Set X, (∀ x, IsOpen (V x) ∧ x ∈ V x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, V x) = Set.univ

noncomputable def bit (p : Prop) : Bool := by
  classical
  exact decide p

noncomputable def code (g : Ground X) (p : X × Bool) : (X ⊕ ℝ) → Bool
  | .inl a => bit (a ∈ g.s p.1)
  | .inr t => bit (t < g.lab p.1 ∨ t = g.lab p.1 ∧ p.2 = true)

noncomputable abbrev buildTop (g : Ground X) : TopologicalSpace (X × Bool) :=
  TopologicalSpace.induced (code g) inferInstance

noncomputable abbrev sideTop (g : Ground X) (i : Bool) : TopologicalSpace X :=
  TopologicalSpace.induced (fun x => (x, i)) (buildTop g)

def row (X : Type u) (i : Bool) : Set (X × Bool) := {p | p.2 = i}

noncomputable def oriented (g : Ground X) (i : Bool) (x : X) : ℝ :=
  if i then g.lab x else -g.lab x

structure Side (g : Ground X) (r : X → ℝ) [TopologicalSpace X] : Prop where
  t1 : T1Space X
  eq : ∀ x y, r x = r y ↔ g.lab x = g.lab y
  interval : ∀ a b : ℝ, IsOpen {x : X | a ≤ r x ∧ r x < b}
  agree_open : ∀ a x : X, IsOpen {y : X | a ∈ g.s x ↔ a ∈ g.s y}
  local_base : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ b : ℝ, r x < b ∧
    ∃ F : Finset X, ∀ y : X, r x ≤ r y → r y < b →
      (∀ z ∈ F, z ∈ g.s x ↔ z ∈ g.s y) → y ∈ U

def Gap (L : Set ℝ) : Prop :=
  ∀ a : ℝ, ∃ b : ℝ, a < b ∧ ∀ t ∈ L, a < t → b ≤ t

def fiber (r : X → ℝ) (t : ℝ) : Set X := {x | r x = t}

def halo (V : X → Set X) (D : Set X) : Set X := ⋃ x ∈ D, V x

structure Offer (X : Type u) where
  tag : ℝ
  test : Finset X
  ctr : Set X

def pool (g : Ground X) (r : X → ℝ) (V : X → Set X) (A R : Set X) (p q : ℚ) :
    Set (Offer X) :=
  {w | (p : ℝ) ≤ w.tag ∧ w.tag < (q : ℝ) ∧ w.ctr.Finite ∧
    w.ctr ⊆ R ∩ fiber r w.tag ∧
    ∀ y ∈ A, w.tag ≤ r y → r y < (q : ℝ) → Disjoint (w.test : Set X) (g.s y) →
      y ∈ halo V w.ctr}

def Narrow (d : Finset X) (W : Set (Offer X)) : Prop :=
  ∃ (L : Set ℝ) (H : Set X), L.Countable ∧ H.Countable ∧
    ∀ w ∈ W, w.tag ∈ L ∨ ∃ a ∈ H, a ∈ w.test ∧ a ∉ d

noncomputable def cut (d : Finset X) (p q : ℚ) (W : Set (Offer X)) : ℝ :=
  sInf (insert (q : ℝ) {b : ℝ | (p : ℝ) ≤ b ∧ b ≤ (q : ℝ) ∧
    ¬ Narrow d {w ∈ W | w.tag < b}})

abbrev Job (X : Type u) := (ℚ × ℚ × Finset X) ⊕ ℝ

def seeks (p q : ℚ) (w : Offer X) : Job X → Prop
  | .inl (a,b,d) => a = p ∧ b = q ∧ d ⊆ w.test
  | .inr t => w.tag = t

def cost (w : Offer X) : Job X → ℕ
  | .inl (_,_,d) => w.test.card + 1 - d.card
  | .inr _ => 0

def Step (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (V : X → Set X) : Prop :=
  ∀ A : Set X, IsClosed A → ∀ j : Job X, ∃ B : Set X, B ⊆ A ∧
    IsClosed B ∧ IsDiscrete B ∧ ∃ Q : Set (Job X), Q.Countable ∧
      ∀ y ∈ A \ halo V B, ∀ (p q : ℚ) (w : Offer X),
        w ∈ pool g r V A (A \ halo V B) p q → w.tag = r y →
        Disjoint (w.test : Set X) (g.s y) → seeks p q w j →
        ∃ j' ∈ Q, seeks p q w j' ∧ cost w j' < cost w j

def Stable (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (V : X → Set X) : Prop :=
  ∀ A : ℕ → Set X, Antitone A → (∀ n, IsClosed (A n)) → ∀ y ∈ ⋂ n, A n,
    ∃ (p q : ℚ) (w : Offer X), w.tag = r y ∧ Disjoint (w.test : Set X) (g.s y) ∧
      ∀ᶠ n in atTop, w ∈ pool g r V (A n) (A (n+1)) p q

end Split344

namespace Split344
open Set Filter Topology
universe u

private inductive StageTree : Type
  | empty
  | node (f : ℕ → StageTree) (b : ℕ → Bool)

private def stageCode : StageTree → List ℕ → Bool
  | .empty => fun _ => false
  | .node f b => fun
    | [] => true
    | 0 :: js => b (js.headD 0)
    | (i+1) :: js => stageCode (f i) js

private theorem stage_code_inj : Function.Injective stageCode := by
  intro x y h
  induction x generalizing y with
  | empty =>
    cases y with
    | empty => rfl
    | node _ _ => have h0 := congrFun h []; simp [stageCode] at h0
  | node f b ih =>
    cases y with
    | empty => have h0 := congrFun h []; simp [stageCode] at h0
    | node g c =>
      have hf : f = g := by
        funext i
        apply ih i
        funext js
        simpa only [stageCode] using congrFun h ((i+1) :: js)
      have hb : b = c := by
        funext j
        simpa [stageCode] using congrFun h [0,j]
      rw [hf, hb]

private theorem stage_embed : Nonempty (StageTree ↪ ℝ) := by
  obtain ⟨q, hq⟩ := exists_surjective_nat (List ℕ)
  refine ⟨⟨fun t => Cardinal.cantorFunction (1/3) (stageCode t ∘ q), ?_⟩⟩
  intro x y h
  have he := Cardinal.cantorFunction_injective (c := 1/3) (by norm_num) (by norm_num) h
  apply stage_code_inj
  funext l
  obtain ⟨n, rfl⟩ := hq l
  exact congrFun he n

private def stageChild : StageTree → Set StageTree
  | .empty => ∅
  | .node f _ => Set.range f

private def stageUse : StageTree → Set StageTree
  | .empty => ∅
  | .node f b => f '' {i | b i = true}

private theorem stage_sub (x : StageTree) : stageUse x ⊆ stageChild x := by
  cases x with
  | empty => exact Set.Subset.rfl
  | node f b =>
    rintro _ ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

private noncomputable def stageRank : StageTree → Ordinal.{0}
  | .empty => 0
  | .node f _ => ⨆ i : ℕ, Order.succ (stageRank (f i))

private theorem stage_lt {x y : StageTree} (h : y ∈ stageChild x) :
    stageRank y < stageRank x := by
  cases x with
  | empty => exact (Set.notMem_empty _ h).elim
  | node f _ =>
    obtain ⟨i, rfl⟩ := h
    rw [stageRank]
    exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun j => Order.succ (stageRank (f j))) i)

private theorem stage_mono {x y : StageTree} (h : stageChild x ⊆ stageChild y) :
    stageRank x ≤ stageRank y := by
  cases x with
  | empty => rw [stageRank]; exact bot_le
  | node f _ =>
    rw [stageRank]
    exact Ordinal.iSup_le fun i => Order.succ_le_of_lt (stage_lt (h ⟨i, rfl⟩))

private theorem stage_small (x : StageTree) : stageRank x < Ordinal.omega 1 := by
  induction x with
  | empty => rw [stageRank]; exact Ordinal.omega_pos _
  | node f _ ih =>
    rw [stageRank]
    exact Ordinal.iSup_lt_omega_one fun i => (Cardinal.isSuccLimit_omega 1).succ_lt (ih i)

private theorem stage_count (x : StageTree) : (stageChild x).Countable := by
  cases x with
  | empty => exact Set.countable_empty
  | node f _ => exact Set.countable_range f

private noncomputable def stageCanon (K S : Set StageTree) : StageTree := by
  classical
  exact if h : ∃ x, stageChild x = K ∧ stageUse x = S then h.choose else .empty

private theorem stage_canon {K S : Set StageTree} (h : K.Countable) (hs : S ⊆ K) :
    stageChild (stageCanon K S) = K ∧ stageUse (stageCanon K S) = S := by
  classical
  have hx : ∃ x, stageChild x = K ∧ stageUse x = S := by
    rcases K.eq_empty_or_nonempty with e | ne
    · subst K
      exact ⟨.empty, rfl, (Set.eq_empty_of_subset_empty hs).symm⟩
    obtain ⟨f, hf⟩ := h.exists_eq_range ne
    refine ⟨.node f (fun i => decide (f i ∈ S)), hf.symm, ?_⟩
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact of_decide_eq_true hi
    · intro hx
      have hy := hs hx
      rw [hf] at hy
      obtain ⟨i, rfl⟩ := hy
      exact ⟨i, decide_eq_true hx, rfl⟩
  rw [stageCanon, dite_eq_left hx]
  exact hx.choose_spec

private noncomputable def stageLab (x : StageTree) : ℝ :=
  (Classical.choice stage_embed) (stageCanon (stageChild x) (stageChild x))

private theorem stage_same {x y : StageTree} (h : stageLab x = stageLab y) :
    stageChild x = stageChild y := by
  have hc := (Classical.choice stage_embed).injective h
  exact (stage_canon (stage_count x) Set.Subset.rfl).1.symm.trans
    ((congrArg stageChild hc).trans (stage_canon (stage_count y) Set.Subset.rfl).1)

private def stageGood (x : StageTree) : Prop :=
  x = stageCanon (stageChild x) (stageUse x) ∧ (∀ y ∈ stageChild x, stageGood y) ∧
  ∀ y, stageRank y < stageRank x → stageGood y → ∀ f : ℕ → StageTree,
    Function.Injective f → (∀ n, f n ∈ stageChild x) → Conv stageUse stageLab f y → False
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

private def stageK (x : StageX.{u}) : Set StageX.{u} := stageOut ⁻¹' stageChild (stageOut x)
private def stageS (x : StageX.{u}) : Set StageX.{u} := stageOut ⁻¹' stageUse (stageOut x)
private noncomputable def stageTag (x : StageX.{u}) : ℝ := stageLab (stageOut x)

private theorem stage_image (x : StageX.{u}) (T : Set StageTree)
    (h : T ⊆ stageChild (stageOut x)) : stageOut '' (stageOut.{u} ⁻¹' T) = T := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro ha
    exact ⟨ULift.up ⟨a, stage_good_child x.down.property (h ha)⟩, ha, rfl⟩

private theorem stage_sep (x y : StageX.{u}) (hlt : stageRank (stageOut y) < stageRank (stageOut x))
    (f : ℕ → StageX.{u}) (hinj : Function.Injective f) (hm : ∀ n, f n ∈ stageK x)
    (hc : Conv stageS stageTag f y) : False := by
  have hx : stageGood (stageOut x) := x.down.property
  rw [stageGood] at hx
  refine hx.2.2 (stageOut y) hlt y.down.property (stageOut ∘ f) (stage_inj.comp hinj) hm ⟨hc.1, ?_⟩
  intro a
  by_cases ha : stageGood a
  · exact hc.2 (ULift.up ⟨a, ha⟩)
  · exact Eventually.of_forall fun n =>
      iff_of_false (fun h => ha (stage_good_child (f n).down.property (stage_sub _ h)))
        (fun h => ha (stage_good_child y.down.property (stage_sub _ h)))

private theorem stage_create (K D : Set StageX.{u}) (hc : K.Countable) (hs : D ⊆ K)
    (h : ∀ y : StageX.{u}, stageRank (stageOut y) <
      stageRank (stageCanon (stageOut '' K) (stageOut '' D)) →
      ∀ f : ℕ → StageX.{u}, Function.Injective f → (∀ n, f n ∈ K) → Conv stageS stageTag f y → False) :
    ∃ x, stageS x = D ∧ stageChild (stageOut x) = stageOut '' K := by
  let c := stageCanon (stageOut '' K) (stageOut '' D)
  obtain ⟨he, hd⟩ := stage_canon (hc.image stageOut) (Set.image_mono hs)
  have hg : stageGood c := by
    rw [stageGood]
    refine ⟨?_, ?_, ?_⟩
    · rw [he, hd]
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
        ⟨hcv.1, fun a => hcv.2 (stageOut a)⟩
  refine ⟨ULift.up ⟨c, hg⟩, ?_, he⟩
  change stageOut ⁻¹' stageUse c = D
  rw [hd, Set.preimage_image_eq _ stage_inj]

private theorem stage_s_inj (x y : StageX.{u}) (h : stageTag x = stageTag y)
    (hs : stageS x = stageS y) : x = y := by
  have hx : stageGood (stageOut x) := x.down.property
  have hy : stageGood (stageOut y) := y.down.property
  rw [stageGood] at hx hy
  have hK : stageChild (stageOut x) = stageChild (stageOut y) := stage_same h
  have hS : stageUse (stageOut x) = stageUse (stageOut y) := by
    rw [← stage_image x _ (stage_sub _), ← stage_image y _ (stage_sub _)]
    exact congrArg (Set.image stageOut) hs
  apply stage_inj
  exact hx.1.trans ((congrArg₂ stageCanon hK hS).trans hy.1.symm)

private theorem stage_full (x : StageX.{u}) (D : Set StageX.{u}) (hs : D ⊆ stageK x) :
    ∃ y, stageS y = D ∧ stageTag y = stageTag x ∧ stageRank (stageOut y) ≤ stageRank (stageOut x) := by
  have hc : (stageK x).Countable := (stage_count (stageOut x)).preimage stage_inj
  have he : stageOut '' stageK x = stageChild (stageOut x) := stage_image x _ Set.Subset.rfl
  have hl : stageRank (stageCanon (stageOut '' stageK x) (stageOut '' D)) ≤ stageRank (stageOut x) :=
    stage_mono (((stage_canon (hc.image stageOut) (Set.image_mono hs)).1.trans he).subset)
  obtain ⟨y, hy, hk⟩ := stage_create (stageK x) D hc hs (fun z hz => stage_sep x z (hz.trans_le hl))
  refine ⟨y, hy, ?_, stage_mono (hk.trans he).subset⟩
  unfold stageTag stageLab
  rw [hk, he]

theorem stage_build : ∃ X : Type u, Nonempty (Ground X) := by
  refine ⟨StageX.{u}, ⟨⟨stageS, stageK, stageTag, fun x => stageRank (stageOut x),
    fun x => (stage_count (stageOut x)).preimage stage_inj,
    fun x _ h => stage_sub (stageOut x) h, ?_, stage_s_inj, fun x => stage_small (stageOut x),
    fun x _ h => stage_lt (stage_sub (stageOut x) h), stage_full, ?_, ?_⟩⟩⟩
  · intro x y h
    exact congrArg (Set.preimage stageOut) (stage_same h)
  · intro x y hlt f hi hm
    exact stage_sep x y hlt f hi (fun n => stage_sub (stageOut x) (hm n))
  · intro D hc h
    obtain ⟨x, he, _⟩ := stage_create D D hc Set.Subset.rfl (fun y _ f hi hm => h f hi hm y)
    exact ⟨x, he⟩

end Split344

namespace Split344
open Set Filter Topology
universe u v
variable {X : Type u}

private theorem pick_low {U : Type v} (r : U → ℝ) (V : Set U) :
    ∃ L : Set U, L.Countable ∧ ∀ t ∈ V, ∃ x ∈ L, x ∈ V ∧ r x ≤ r t := by
  classical
  by_cases h : ∃ x ∈ V, ∀ t ∈ V, r x ≤ r t
  · obtain ⟨x, hx, he⟩ := h
    exact ⟨{x}, Set.countable_singleton _, fun t ht => ⟨x, rfl, hx, he t ht⟩⟩
  let Q := {q : ℚ // ∃ x ∈ V, r x < (q : ℝ)}
  let w : Q → U := fun q => Classical.choose q.property
  refine ⟨Set.range w, Set.countable_range w, ?_⟩
  intro t ht
  have hlt : ∃ y ∈ V, r y < r t := by
    by_contra he
    exact h ⟨t, ht, fun y hy => le_of_not_gt fun h' => he ⟨y, hy, h'⟩⟩
  obtain ⟨y, hy, hyt⟩ := hlt
  obtain ⟨q, hyq, hqt⟩ := exists_rat_btwn hyt
  let b : Q := ⟨q, y, hy, hyq⟩
  have hw : w b ∈ V ∧ r (w b) < (q : ℝ) := Classical.choose_spec b.property
  exact ⟨w b, Set.mem_range_self b, hw.1, (hw.2.trans hqt).le⟩

private theorem pick_extend {U : Type v} {I : Type u} (S : U → Set I)
    (hS : ∀ x, (S x).Countable) (J : Set I) (hJ : J.Countable) (r : U → ℝ)
    (T : Set U) (A : {s : Set U // s.Countable}) :
    ∃ B : {s : Set U // s.Countable}, A.val ⊆ B.val ∧
      ∀ F : Set I, F.Finite → F ⊆ J ∪ (⋃ x ∈ A.val, S x) → ∀ t ∈ T, t ∉ A.val →
      ∃ x ∈ T, x ∈ B.val ∧ x ∉ A.val ∧ r x ≤ r t ∧ ∀ i ∈ F, (i ∈ S x ↔ i ∈ S t) := by
  classical
  let D : Set I := J ∪ ⋃ x ∈ A.val, S x
  have hd : D.Countable := hJ.union (A.property.biUnion fun x _ => hS x)
  let P : Set (Set I) := {F | F.Finite ∧ F ⊆ D}
  let : Countable P := (Set.countable_ofPred_finite_subset hd).to_subtype
  let V (p : P × P) := {x | x ∈ T ∧ x ∉ A.val ∧ p.1.val ∩ S x = p.2.val}
  choose W hw hlow using fun p => pick_low r (V p)
  refine ⟨⟨A.val ∪ ⋃ p, W p, A.property.union (Set.countable_iUnion hw)⟩,
    Set.subset_union_left, ?_⟩
  intro F hfin hsub t ht hta
  let p : P × P :=
    (⟨F, hfin, hsub⟩, ⟨F ∩ S t, hfin.inter_of_left _, Set.inter_subset_left.trans hsub⟩)
  obtain ⟨x, hx, ⟨hxt, hxa, he⟩, hr⟩ := hlow p t ⟨ht, hta, rfl⟩
  refine ⟨x, hxt, Or.inr (Set.mem_iUnion.mpr ⟨p, hx⟩), hxa, hr, ?_⟩
  change F ∩ S x = F ∩ S t at he
  intro i hi
  exact ⟨fun h => (show i ∈ F ∩ S t from he ▸ ⟨hi, h⟩).2,
    fun h => (show i ∈ F ∩ S x from he.symm ▸ ⟨hi, h⟩).2⟩

private theorem pick_diag {U : Type v} {I : Type u} (S : U → Set I)
    (hS : ∀ x, (S x).Countable) (J : Set I) (hJ : J.Countable) (r : U → ℝ)
    (T : Set U) (hT : ¬ T.Countable) :
    ∃ (f : ℕ → U) (t : U) (V : Set I), Function.Injective f ∧
      (∀ n, f n ∈ T) ∧ t ∈ T ∧ (∀ n, f n ≠ t ∧ r (f n) ≤ r t) ∧ J ⊆ V ∧
      ∀ i, ∀ᶠ n in atTop, (i ∈ S (f n) ↔ i ∈ V ∩ S t) := by
  classical
  choose next hn using pick_extend S hS J hJ r T
  let C : ℕ → {s : Set U // s.Countable} :=
    Nat.rec ⟨∅, Set.countable_empty⟩ (fun _ A => next A)
  let A : ℕ → Set U := fun n => (C n).val
  have hm : Monotone A := monotone_nat_of_le_succ fun n => (hn (C n)).1
  have hU : (⋃ n, A n).Countable := Set.countable_iUnion fun n => (C n).property
  obtain ⟨t, ht, hta⟩ := Set.not_subset.mp (show ¬ T ⊆ ⋃ n, A n from
    fun h => hT (hU.mono h))
  let D : ℕ → Set I := fun n => J ∪ ⋃ x ∈ A n, S x
  let V : Set I := ⋃ n, D n
  have hV : V.Countable := Set.countable_iUnion fun n =>
    hJ.union ((C n).property.biUnion fun x _ => hS x)
  let : Countable V := hV.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  let K (n : ℕ) : Set I := Subtype.val '' (e ⁻¹' {i | i ≤ n})
  have hk (n : ℕ) : (K n).Finite := ((Set.finite_le_nat n).preimage he.injOn).image _
  have hs (n : ℕ) : ∃ x ∈ T, x ∈ A (n+1) ∧ x ∉ A n ∧ r x ≤ r t ∧
      ∀ i ∈ K n ∩ D n, (i ∈ S x ↔ i ∈ S t) :=
    (hn (C n)).2 _ ((hk n).inter_of_left _) Set.inter_subset_right t ht
      (fun h => hta (Set.mem_iUnion.mpr ⟨n, h⟩))
  choose f hf hfa hna hr hh using hs
  have hlt {i j : ℕ} (h : i < j) : f i ≠ f j := by
    intro hij
    exact hna j (hij ▸ hm h (hfa i))
  refine ⟨f, t, V, ?_, hf, ht, ?_, fun _ h => Set.mem_iUnion.mpr ⟨0, Or.inl h⟩, ?_⟩
  · intro i j hij
    exact le_antisymm (le_of_not_gt fun h => hlt h hij.symm)
      (le_of_not_gt fun h => hlt h hij)
  · exact fun n => ⟨fun h => hta (Set.mem_iUnion.mpr ⟨n+1, h ▸ hfa n⟩), hr n⟩
  intro i
  by_cases hi : i ∈ V
  · obtain ⟨m, him⟩ := Set.mem_iUnion.mp hi
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (e ⟨i, hi⟩)] with n hmn hen
    have hki : i ∈ K n := ⟨⟨i, hi⟩, hen, rfl⟩
    have hdi : i ∈ D n := by
      rcases him with h | h
      · exact Or.inl h
      obtain ⟨x, hx, hix⟩ := Set.mem_iUnion₂.mp h
      exact Or.inr (Set.mem_biUnion (hm hmn hx) hix)
    exact (hh n i ⟨hki, hdi⟩).trans ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  · exact Filter.Eventually.of_forall fun n =>
      ⟨fun h => False.elim (hi (Set.mem_iUnion.mpr
        ⟨n+1, Or.inr (Set.mem_biUnion (hfa n) h)⟩)), fun h => False.elim (hi h.1)⟩

private theorem pick_cut {f : ℕ → ℝ} {x : ℝ}
    (h : ∀ q : ℚ, ∀ᶠ n in atTop, ((q : ℝ) < f n ↔ (q : ℝ) < x)) :
    Tendsto f atTop (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨q, hbq, hqx⟩ := exists_rat_btwn hb
    exact (h q).mono fun _ hn => hbq.trans (hn.mpr hqx)
  · intro b hb
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hb
    exact (h q).mono fun _ hn => lt_of_le_of_lt (le_of_not_gt fun e =>
      (not_lt_of_ge hxq.le) (hn.mp e)) hqb

private theorem pick_subseq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x))
    (hl : ∀ n, f n < x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (f ∘ φ) := by
  have aux (n : ℕ) : ∃ m, n < m ∧ f n < f m :=
    ((eventually_gt_atTop n).and ((tendsto_order.mp h).1 (f n) (hl n))).exists
  choose σ hσ using aux
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ m => σ m)
  exact ⟨φ, strictMono_nat_of_lt_succ fun n => (hσ (φ n)).1,
    strictMono_nat_of_lt_succ fun n => (hσ (φ n)).2⟩

theorem pick_seq {U : Type v} (g : Ground X) (T : Set U) (hT : ¬ T.Countable)
    (r : U → ℝ) {k : ℕ} (a : U → Fin k → X) :
    ∃ (f : ℕ → U) (t : U) (z : Fin k → X),
      Function.Injective f ∧ (∀ n, f n ∈ T) ∧ t ∈ T ∧
      (Set.InjOn r T → StrictMono (r ∘ f)) ∧
      ∀ j, Conv g.s g.lab (fun n => a (f n) j) (z j) ∧ g.rk (z j) ≤ g.rk (a t j) := by
  classical
  let I := (Fin k × X) ⊕ (Option (Fin k) × ℚ)
  let J : Set I := Set.range Sum.inr
  let b (t : U) (i : Option (Fin k)) : ℝ := i.elim (r t) (fun j => g.lab (a t j))
  let S (t : U) : Set I := {i | Sum.elim (fun p => p.2 ∈ g.s (a t p.1))
    (fun p => (p.2 : ℝ) < b t p.1) i}
  have hj : J.Countable := Set.countable_range _
  have hs (x : U) : (S x).Countable := by
    apply Set.Countable.mono _ (hj.union (Set.countable_iUnion (fun j =>
      (g.cnt (a x j)).image (fun y => Sum.inl (j, y)))))
    rintro (⟨j,y⟩ | p) hp
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, y, g.sub _ hp, rfl⟩)
    · exact Or.inl (Set.mem_range_self p)
  obtain ⟨f, t, V, hf, hft, ht, hr, hjv, hv⟩ := pick_diag S hs J hj r T hT
  have hb (i : Option (Fin k)) : Tendsto (fun n => b (f n) i) atTop (𝓝 (b t i)) := by
    apply pick_cut
    intro q
    have him : Sum.inr (i, q) ∈ V := hjv (Set.mem_range_self (i,q))
    exact (hv (Sum.inr (i, q))).mono fun _ h =>
      h.trans ⟨fun e => e.2, fun e => ⟨him, e⟩⟩
  have ex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Set.InjOn r T → StrictMono ((r ∘ f) ∘ φ)) := by
    by_cases hi : Set.InjOn r T
    · have hlt (n : ℕ) : r (f n) < r t :=
        lt_of_le_of_ne (hr n).2 (fun h => (hr n).1 (hi (hft n) ht h))
      obtain ⟨φ, hφ, hm⟩ := pick_subseq (f := r ∘ f) (x := r t) (hb none) hlt
      exact ⟨φ, hφ, fun _ => hm⟩
    · exact ⟨id, strictMono_id, fun h => (hi h).elim⟩
  obtain ⟨φ, hφ, hm⟩ := ex
  let L (j : Fin k) : Set X := {y | Sum.inl (j, y) ∈ V ∩ S t}
  have hl (j : Fin k) : L j ⊆ g.K (a t j) := fun _ hy => g.sub _ hy.2
  choose z hz he hrk using fun j => g.full (a t j) (L j) (hl j)
  refine ⟨f ∘ φ, t, z, hf.comp hφ.injective, fun n => hft (φ n), ht, hm, ?_⟩
  intro j
  refine ⟨⟨?_, ?_⟩, hrk j⟩
  · rw [he j]
    exact (hb (some j)).comp hφ.tendsto_atTop
  · intro y
    rw [hz j]
    exact hφ.tendsto_atTop.eventually (hv (Sum.inl (j,y)))
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}

private theorem petal_fiber {A : Type*} [Countable A] (T : Set ℝ)
    (hT : ¬ T.Countable) (c : ℝ → A) :
    ∃ i, ¬ {x | x ∈ T ∧ c x = i}.Countable := by
  by_contra h
  have hc : ∀ i, {x | x ∈ T ∧ c x = i}.Countable := fun i =>
    by_contra fun hi => h ⟨i, hi⟩
  apply hT
  refine (Set.countable_iUnion (t := fun i => {x | x ∈ T ∧ c x = i}) hc).mono ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨c x, hx, rfl⟩

private theorem petal_enum (g : Ground X) (P : ℝ → Finset X) (k : ℕ) :
    ∃ a : ℝ → Fin k → X, ∀ t, (P t).card = k → Set.range (a t) = (P t : Set X) := by
  classical
  obtain ⟨x₀, _⟩ := g.realize ∅ Set.countable_empty
    (fun _ _ hf => (Set.notMem_empty _ (hf 0)).elim)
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
    · exact ⟨fun _ => x₀, fun h => (ht h).elim⟩
  choose a ha using aux
  exact ⟨a, ha⟩

private theorem petal_miss (g : Ground X) (T : Set ℝ) (P : ℝ → Finset X)
    (hp : T.Pairwise fun x y => Disjoint (P x) (P y)) {k : ℕ}
    (a : ℝ → Fin k → X) (f : ℕ → ℝ) (z : Fin k → X)
    (hf : Function.Injective f) (ht : ∀ n, f n ∈ T)
    (he : ∀ n, Set.range (a (f n)) = (P (f n) : Set X))
    (hc : ∀ j, Conv g.s g.lab (fun n => a (f n) j) (z j))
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
      ⟨(hc j).1.comp hφ.tendsto_atTop, fun b => hφ.tendsto_atTop.eventually ((hc j).2 b)⟩
  obtain ⟨n, hn⟩ := avoid.exists
  refine ⟨n, Set.disjoint_left.mpr ?_⟩
  intro b hb
  rw [← he n] at hb
  obtain ⟨j, rfl⟩ := hb
  exact hn j

private theorem petal_uniform (g : Ground X) (S : Set ℝ) (hS : ¬ S.Countable)
    {k : ℕ} (a : ℝ → Fin k → X) (z : Fin k → X) :
    ∃ U : Set ℝ, U ⊆ S ∧ ¬ U.Countable ∧
      ∀ t ∈ U, ∀ t' ∈ U, ∀ j i, g.rk (a t j) < g.rk (z i) →
        g.rk (a t j) = g.rk (a t' j) := by
  classical
  let B := ⋃ i, Set.Iio (g.rk (z i))
  have hB : B.Countable :=
    Set.countable_iUnion fun i => Cardinal.countable_Iio_of_lt_omega_one (g.small (z i))
  have : Countable B := hB.to_subtype
  let tag : Ordinal.{0} → Option B := fun r => if h : r ∈ B then some ⟨r,h⟩ else none
  let c : ℝ → Fin k → Option B := fun t j => tag (g.rk (a t j))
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

private theorem petal_gap {f : ℕ → ℝ} (hf : StrictMono f) : Gap (Set.range f) := by
  intro a
  by_cases h : ∃ n, a < f n
  · refine ⟨f (Nat.find h), Nat.find_spec h, ?_⟩
    rintro _ ⟨n, rfl⟩ hn
    exact hf.monotone (Nat.find_min' h hn)
  · refine ⟨a + 1, lt_add_one a, ?_⟩
    rintro _ ⟨n, rfl⟩ hn
    exact (h ⟨n, hn⟩).elim

private theorem petal_union {S T : Set ℝ} (hs : Gap S) (ht : Gap T) :
    Gap (S ∪ T) := by
  intro a
  obtain ⟨b, hb, hb'⟩ := hs a
  obtain ⟨c, hc, hc'⟩ := ht a
  refine ⟨min b c, lt_min hb hc, ?_⟩
  rintro t (h | h) h'
  · exact (min_le_left b c).trans (hb' t h h')
  · exact (min_le_right b c).trans (hc' t h h')

theorem petal_two (g : Ground X) (T : Set ℝ) (hT : ¬ T.Countable)
    (P : ℝ → Finset X) (hp : T.Pairwise fun x y => Disjoint (P x) (P y)) :
    ∃ L ⊆ T, Gap L ∧ ∀ y : X, ∃ t ∈ L, Disjoint (P t : Set X) (g.s y) := by
  obtain ⟨k, hk⟩ := petal_fiber T hT (fun t => (P t).card)
  let S := {t | t ∈ T ∧ (P t).card = k}
  obtain ⟨a, ha⟩ := petal_enum g P k
  obtain ⟨f₁, _, z₁, hi₁, ht₁, _, hm₁', hz₁⟩ := pick_seq g S hk id a
  obtain ⟨U, hu, hU, heq⟩ := petal_uniform g S hk a z₁
  obtain ⟨f₂, t₂, z₂, hi₂, ht₂, ht, hm₂', hz₂⟩ := pick_seq g U hU id a
  have hm₁ : ∀ n, f₁ n ∈ T := fun n => (ht₁ n).1
  have hm₂ : ∀ n, f₂ n ∈ T := fun n => (hu (ht₂ n)).1
  have h₁ : StrictMono f₁ := hm₁' (fun _ _ _ _ h => h)
  have h₂ : StrictMono f₂ := hm₂' (fun _ _ _ _ h => h)
  refine ⟨Set.range f₁ ∪ Set.range f₂,
    Set.union_subset (Set.range_subset_iff.mpr hm₁) (Set.range_subset_iff.mpr hm₂),
    petal_union (petal_gap h₁) (petal_gap h₂), ?_⟩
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

end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}

private theorem whole_bit (p q : Prop) : bit p = bit q ↔ (p ↔ q) := by
  unfold bit
  exact decide_eq_decide

private theorem whole_color (g : Ground X) (x : X) (i : Bool) :
    code g (x, i) (.inr (g.lab x)) = i := by
  cases i <;> simp [code, bit]

private theorem whole_inj (g : Ground X) : Function.Injective (code g) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ he
  have hs : g.s x = g.s y := Set.ext fun a =>
    (whole_bit _ _).mp (congrFun he (.inl a))
  have ht (t : ℝ) : (t < g.lab x ∨ t = g.lab x ∧ i = true) ↔
      (t < g.lab y ∨ t = g.lab y ∧ j = true) :=
    (whole_bit _ _).mp (congrFun he (.inr t))
  have hl : g.lab x = g.lab y := by
    rcases lt_trichotomy (g.lab x) (g.lab y) with h | h | h
    · obtain ⟨t, hx, hy⟩ := exists_between h
      exact (hx.not_ge (((ht t).mpr (Or.inl hy)).elim le_of_lt fun en => en.1.le)).elim
    · exact h
    · obtain ⟨t, hy, hx⟩ := exists_between h
      exact (hy.not_ge (((ht t).mp (Or.inl hx)).elim le_of_lt fun en => en.1.le)).elim
  have hxy := g.inj x y hl hs
  subst y
  have hij := congrFun he (.inr (g.lab x))
  rw [whole_color, whole_color] at hij
  exact Prod.ext rfl hij

private theorem whole_tendsto (g : Ground X) (i j : Bool) {f : ℕ → X} {z : X}
    (hz : Conv g.s g.lab f z)
    (hb : ∀ n, code g (f n, i) (.inr (g.lab z)) = j) :
    Tendsto (fun n => (f n, i)) atTop (@nhds (X × Bool) (buildTop g) (z, j)) := by
  let : TopologicalSpace (X × Bool) := buildTop g
  have hi : IsInducing (code g) := ⟨rfl⟩
  refine hi.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr ?_)
  intro a
  suffices h : ∀ᶠ n in atTop, code g (z, j) a = code g (f n, i) a from
    tendsto_const_nhds.congr' h
  rcases a with a | t
  · filter_upwards [hz.2 a] with n hn
    exact (whole_bit _ _).mpr hn.symm
  · rcases lt_trichotomy t (g.lab z) with hl | rfl | hr
    · filter_upwards [hz.1.eventually (Ioi_mem_nhds hl)] with n hn
      change t < g.lab (f n) at hn
      simp [code, hl, hn]
    · exact Eventually.of_forall fun n => (whole_color g z j).trans (hb n).symm
    · filter_upwards [hz.1.eventually (Iio_mem_nhds hr)] with n hn
      change g.lab (f n) < t at hn
      simp [code, hr.not_gt, hr.ne', hn.not_gt, hn.ne']

private theorem whole_avoid {f : ℕ → X} (hf : Function.Injective f) (x : X) :
    ∀ᶠ n in atTop, f n ≠ x := by
  by_cases hx : ∃ n, f n = x
  · obtain ⟨n, rfl⟩ := hx
    filter_upwards [eventually_gt_atTop n] with m hm he
    exact hm.ne' (hf he)
  · exact Eventually.of_forall fun n hn => hx ⟨n, hn⟩

theorem whole_bad (g : Ground X) :
    letI : TopologicalSpace (X × Bool) := buildTop g
    T35Space (X × Bool) ∧ ¬ DProp (X × Bool) := by
  let : TopologicalSpace (X × Bool) := buildTop g
  have emb : IsEmbedding (code g) := ⟨⟨rfl⟩, whole_inj g⟩
  refine ⟨emb.t35Space, ?_⟩
  intro hD
  let V : X × Bool → Set (X × Bool) :=
    fun p => {q | code g q (.inl p.1) = false}
  have hV (p : X × Bool) : IsOpen (V p) ∧ p ∈ V p := by
    constructor
    · exact (isOpen_discrete ({false} : Set Bool)).preimage
        ((continuous_apply (.inl p.1)).comp emb.continuous)
    · have hp : p.1 ∉ g.s p.1 := fun h => lt_irrefl _ (g.lower p.1 p.1 h)
      change code g p (.inl p.1) = false
      simp [code, bit, hp]
  obtain ⟨D, hc, hd, hcover⟩ := hD V hV
  let C : Set X := Prod.fst '' D
  have hnone : ∀ f : ℕ → X, Function.Injective f → (∀ n, f n ∈ C) →
      ∀ z, Conv g.s g.lab f z → False := by
    intro f hf hmem z hz
    have hp : ∃ᶠ n in atTop, ∃ i j : Bool,
        (f n, i) ∈ D ∧ code g (f n, i) (.inr (g.lab z)) = j := by
      refine Frequently.of_forall ?_
      intro n
      obtain ⟨⟨x, i⟩, hx, he⟩ := hmem n
      change x = f n at he
      subst x
      exact ⟨i, _, hx, rfl⟩
    obtain ⟨i, hi⟩ := frequently_exists.mp hp
    obtain ⟨j, hj⟩ := frequently_exists.mp hi
    obtain ⟨φ, hφ, hh⟩ := exists_seq_forall_of_frequently hj
    have hlim : Conv g.s g.lab (f ∘ φ) z :=
      ⟨hz.1.comp hφ, fun a => hφ.eventually (hz.2 a)⟩
    have ht := whole_tendsto g i j hlim (fun n => (hh n).2)
    let E : Set (X × Bool) := {p | p ∈ D ∧ p.1 ≠ z}
    have hE : IsClosed E := isClosed_of_subset_discrete_closed (fun _ h => h.1) hd hc
    have hm : ∀ᶠ n in atTop, (f (φ n), i) ∈ E :=
      (hφ.eventually (whole_avoid hf z)).mono fun n hn => ⟨(hh n).1, hn⟩
    exact (hE.mem_of_tendsto ht hm).2 rfl
  have hcount : C.Countable := by
    by_contra hn
    obtain ⟨f, _, z, hf, hm, _, _, hz⟩ :=
      pick_seq g C hn (fun _ => 0) (fun x (_ : Fin 1) => x)
    exact hnone f hf hm (z 0) (hz 0).1
  obtain ⟨x, hx⟩ := g.realize C hcount hnone
  obtain ⟨p, hp, hv⟩ := Set.mem_iUnion₂.mp (hcover.symm ▸ Set.mem_univ (x, false))
  have h : p.1 ∈ g.s x := by rw [hx]; exact ⟨p, hp, rfl⟩
  change code g (x, false) (.inl p.1) = false at hv
  simp [code, bit, h] at hv
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}

private lemma layer_cut (g : Ground X) (i : Bool) (x : X) (t : ℝ) :
    code g (x, i) (.inr t) = i ↔ (if i then t else -t) ≤ oriented g i x := by
  cases i
  · simp [code, bit, oriented]
  · simp [code, bit, oriented, le_iff_lt_or_eq]

private lemma layer_bit {p q : Prop} : bit p = bit q ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]

private lemma layer_one (g : Ground X) (i : Bool) (x : X) (c : X ⊕ ℝ) :
    ∃ b : ℝ, oriented g i x < b ∧ ∃ F : Finset X, ∀ y : X,
      oriented g i x ≤ oriented g i y → oriented g i y < b →
      (∀ z ∈ F, z ∈ g.s x ↔ z ∈ g.s y) → code g (x, i) c = code g (y, i) c := by
  cases c with
  | inl a =>
    refine ⟨_, lt_add_one _, {a}, fun y _ _ he => ?_⟩
    exact layer_bit.mpr (he a (Finset.mem_singleton_self a))
  | inr t =>
    rcases le_or_gt (if i then t else -t) (oriented g i x) with h | h
    · refine ⟨_, lt_add_one _, ∅, fun y hy _ _ => ?_⟩
      exact ((layer_cut g i x t).mpr h).trans ((layer_cut g i y t).mpr (h.trans hy)).symm
    · refine ⟨_, h, ∅, fun y _ hy _ => ?_⟩
      have aux (u v : Bool) : (u = i ↔ v = i) → u = v := by
        cases i <;> cases u <;> cases v <;> simp
      apply aux
      rw [layer_cut, layer_cut]
      exact iff_of_false (not_le.mpr h) (not_le.mpr hy)

private lemma layer_fin (g : Ground X) (i : Bool) (x : X) (I : Finset (X ⊕ ℝ)) :
    ∃ b : ℝ, oriented g i x < b ∧ ∃ F : Finset X, ∀ y : X,
      oriented g i x ≤ oriented g i y → oriented g i y < b →
      (∀ z ∈ F, z ∈ g.s x ↔ z ∈ g.s y) →
        ∀ c ∈ I, code g (x, i) c = code g (y, i) c := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨_, lt_add_one _, ∅, by simp⟩
  | @insert c I _ ih =>
    obtain ⟨a, ha, F, hf⟩ := layer_one g i x c
    obtain ⟨b, hb, G, hg⟩ := ih
    refine ⟨min a b, lt_min ha hb, F ∪ G, ?_⟩
    intro y hy hlt he d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hf y hy (lt_min_iff.mp hlt).1 (fun z hz => he z (Finset.mem_union_left G hz))
    · exact hg y hy (lt_min_iff.mp hlt).2 (fun z hz => he z (Finset.mem_union_right F hz)) d hd

theorem layer_data (g : Ground X) (i : Bool) :
    letI : TopologicalSpace X := sideTop g i
    Side g (oriented g i) := by
  let : TopologicalSpace (X × Bool) := buildTop g
  let : TopologicalSpace X := sideTop g i
  let : T35Space (X × Bool) := (whole_bad g).1
  have hi : Continuous (fun x : X => (x, i)) := continuous_induced_dom
  have hc : Continuous (code g) := continuous_induced_dom
  have he (c : X ⊕ ℝ) : Continuous (fun x : X => code g (x, i) c) :=
    (continuous_apply c).comp (hc.comp hi)
  refine ⟨t1Space_of_injective_of_continuous (fun _ _ h => congrArg Prod.fst h) hi, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases i <;> simp [oriented]
  · intro a b
    have hh (t : ℝ) : IsClopen {x : X | t ≤ oriented g i x} := by
      have h := (isClopen_discrete {i}).preimage (he (.inr (if i then t else -t)))
      convert h using 1
      ext x
      change t ≤ oriented g i x ↔ code g (x, i) (.inr (if i then t else -t)) = i
      rw [layer_cut]
      cases i <;> simp
    convert (hh a).isOpen.inter (hh b).compl.isOpen using 1
    ext x
    simp
  · intro a x
    have h := (isOpen_discrete {code g (x, i) (.inl a)}).preimage (he (.inl a))
    convert h using 1
    ext y
    change (a ∈ g.s x ↔ a ∈ g.s y) ↔ bit (a ∈ g.s y) = bit (a ∈ g.s x)
    rw [layer_bit]
    exact iff_comm
  · intro U hU x hx
    obtain ⟨W, ⟨O, ho, rfl⟩, rfl⟩ := hU
    change code g (x, i) ∈ O at hx
    obtain ⟨I, t, ht, hs⟩ := isOpen_pi_iff.mp ho _ hx
    obtain ⟨b, hb, F, hF⟩ := layer_fin g i x I
    refine ⟨b, hb, F, fun y hy hlt heq => ?_⟩
    change code g (y, i) ∈ O
    apply hs
    intro c hc
    rw [← hF y hy hlt heq c hc]
    exact (ht c hc).2

end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}
theorem fiber_compact (g : Ground X) (r : X → ℝ) [TopologicalSpace X]
    (h : Side g r) (t : ℝ) : IsCompact (fiber r t) := by
  classical
  rcases (fiber r t).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he]
    exact isCompact_empty
  change r x = t at hx
  let S : (X → Bool) → Set X := fun f => {a | a ∈ g.K x ∧ f a = true}
  choose v hv using fun f => g.full x (S f) (fun _ ha => ha.1)
  have hr (f : X → Bool) : r (v f) = r x := (h.eq _ _).2 (hv f).2.1
  have e : range v = fiber r t := by
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨f, rfl⟩
      exact (hr f).trans hx
    · intro hy
      have hl := (h.eq y x).1 (Eq.trans (show r y = t from hy) hx.symm)
      refine ⟨fun a => decide (a ∈ g.s y), g.inj _ _ ((hv _).2.1.trans hl.symm) ?_⟩
      rw [(hv _).1]
      ext a
      change (a ∈ g.K x ∧ decide (a ∈ g.s y) = true) ↔ a ∈ g.s y
      rw [decide_eq_true_eq, ← g.same y x hl]
      exact ⟨And.right, fun ha => ⟨g.sub y ha, ha⟩⟩
  rw [← e]
  apply isCompact_range
  refine continuous_def.2 fun U ho => isOpen_iff_mem_nhds.2 fun f hf => ?_
  obtain ⟨b, hb, F, hF⟩ := h.local_base U ho (v f) hf
  have ev : ∀ᶠ w in 𝓝 f, ∀ a ∈ F, w a = f a := by
    refine (eventually_all_finset F).2 fun a _ => ?_
    have hp := (continuousAt_apply (A := fun _ : X => Bool) a f).tendsto
    rw [nhds_discrete Bool] at hp
    exact tendsto_pure.1 hp
  apply ev.mono
  intro w hw
  have he := (hr f).trans (hr w).symm
  refine hF (v w) he.le (he ▸ hb) fun a ha => ?_
  rw [(hv f).1, (hv w).1]
  change (a ∈ g.K x ∧ f a = true) ↔ (a ∈ g.K x ∧ w a = true)
  rw [hw a ha]

theorem fiber_near (g : Ground X) (r : X → ℝ) [TopologicalSpace X]
    (h : Side g r) (x : X) (U : Set X) (ho : IsOpen U) (hu : fiber r (r x) ⊆ U) :
    ∃ (q : ℚ) (F : Finset X), r x < (q : ℝ) ∧ Disjoint (F : Set X) (g.s x) ∧
      ∀ y : X, r x ≤ r y → r y < (q : ℝ) → Disjoint (F : Set X) (g.s y) → y ∈ U := by
  classical
  have aux (z : fiber r (r x)) : ∃ (b : ℝ) (F : Finset X), r x < b ∧
      ∀ y : X, r x ≤ r y → r y < b → (∀ a ∈ F, a ∈ g.s z ↔ a ∈ g.s y) → y ∈ U := by
    obtain ⟨b, hb, F, hF⟩ := h.local_base U ho z (hu z.2)
    rw [show r z = r x from z.2] at hb hF
    exact ⟨b, F, hb, hF⟩
  choose b F hb hF using aux
  let C := fun z : fiber r (r x) => ⋂ a ∈ F z, {w : X | a ∈ g.s z ↔ a ∈ g.s w}
  have co (z) : IsOpen (C z) := isOpen_biInter_finset fun a _ => h.agree_open a z
  have sub : fiber r (r x) ⊆ ⋃ z, C z := by
    intro w hw
    exact mem_iUnion.2 ⟨⟨w, hw⟩, mem_iInter₂.2 fun _ _ => Iff.rfl⟩
  obtain ⟨D, hD⟩ := (fiber_compact g r h (r x)).elim_finite_subcover C co sub
  obtain ⟨z₀, hz₀, _⟩ := mem_iUnion₂.1 (hD (show x ∈ fiber r (r x) from rfl))
  obtain ⟨i, _, hi⟩ := D.exists_min_image b ⟨z₀, hz₀⟩
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn (hb i)
  let A := (D.biUnion F).filter (fun a => a ∉ g.K x)
  refine ⟨q, A, hq, disjoint_left.2 (fun a ha hx =>
    (Finset.mem_filter.1 ha).2 (g.sub x hx)), ?_⟩
  intro y hxy hy hA
  obtain ⟨w, hw, hl, _⟩ := g.full x (g.s y ∩ g.K x) inter_subset_right
  obtain ⟨z, hz, hc⟩ := mem_iUnion₂.1 (hD (show w ∈ fiber r (r x) from (h.eq w x).2 hl))
  refine hF z y hxy (hy.trans (hqb.trans_le (hi z hz))) fun a ha => ?_
  refine (show a ∈ g.s z ↔ a ∈ g.s w from mem_iInter₂.1 hc a ha).trans ?_
  rw [hw]
  refine ⟨And.left, fun hay => ⟨hay, ?_⟩⟩
  by_contra hn
  exact disjoint_left.1 hA (Finset.mem_filter.2
    ⟨Finset.mem_biUnion.2 ⟨z, hz, ha⟩, hn⟩) hay
end Split344

namespace Split344
open Set Filter Topology
theorem zorn_gap (f : Set ℝ → ℝ) (hf : Monotone f) :
    ∃ L : Set ℝ, Gap L ∧ f L ∈ L := by
  let P := {L : Set ℝ // Gap L ∧ ∀ s ∈ L, s ≤ f L}
  let E (L M : Set ℝ) := L ⊆ M ∧ ∀ t ∈ M, ∀ s ∈ L, t < s → t ∈ L
  let R (L M : P) := E L.val M.val
  have tr : ∀ {L M N : P}, R L M → R M N → R L N := by
    intro L M N h k
    refine ⟨h.1.trans k.1, ?_⟩
    intro t ht s hs hts
    exact h.2 t (k.2 t ht s (h.1 hs) hts) s hs hts
  have ub : ∀ C : Set P, IsChain R C → ∃ M, ∀ L ∈ C, R L M := by
    intro C hc
    let U : Set ℝ := {t | ∃ L ∈ C, t ∈ L.val}
    have extU : ∀ L ∈ C, E L.val U := by
      intro L hl
      refine ⟨fun t ht => ⟨L, hl, ht⟩, ?_⟩
      rintro t ⟨M, hm, ht⟩ s hs hts
      by_cases e : L = M
      · exact e.symm ▸ ht
      rcases hc hl hm e with h | h
      · exact h.2 t ht s hs hts
      · exact h.1 ht
    have g : Gap U := by
      intro a
      by_cases h : ∃ s ∈ U, a < s
      · obtain ⟨s, ⟨L, hl, hs⟩, has⟩ := h
        obtain ⟨b, hab, hb⟩ := L.property.1 a
        refine ⟨min b s, lt_min hab has, ?_⟩
        intro t ht hat
        rcases lt_or_ge t s with hts | hst
        · exact (min_le_left _ _).trans (hb t ((extU L hl).2 t ht s hs hts) hat)
        · exact (min_le_right _ _).trans hst
      · obtain ⟨b, hab⟩ := exists_gt a
        exact ⟨b, hab, fun t ht hat => (h ⟨t, ht, hat⟩).elim⟩
    have bd : ∀ t ∈ U, t ≤ f U := by
      rintro t ⟨L, hl, ht⟩
      exact (L.property.2 t ht).trans (hf (extU L hl).1)
    exact ⟨⟨U, g, bd⟩, extU⟩
  obtain ⟨L, hL⟩ := exists_maximal_of_chains_bounded ub tr
  let x := f L.val
  have g : Gap (insert x L.val) := by
    intro a
    obtain ⟨b, hab, hb⟩ := L.property.1 a
    by_cases h : a < x
    · refine ⟨min x b, lt_min h hab, ?_⟩
      rintro t (rfl | ht) hat
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hb t ht hat)
    · refine ⟨b, hab, ?_⟩
      rintro t (rfl | ht) hat
      · exact (h hat).elim
      · exact hb t ht hat
  have bd : ∀ t ∈ insert x L.val, t ≤ f (insert x L.val) := by
    have hx : x ≤ f (insert x L.val) := hf (subset_insert x L.val)
    rintro t (rfl | ht)
    · exact hx
    · exact (L.property.2 t ht).trans hx
  let M : P := ⟨insert x L.val, g, bd⟩
  have h : R L M := by
    refine ⟨subset_insert _ _, ?_⟩
    rintro t (rfl | ht) s hs hts
    · exact (not_lt_of_ge (L.property.2 s hs) hts).elim
    · exact ht
  exact ⟨L.val, L.property.1, (hL M h).1 (mem_insert _ _)⟩
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}
theorem threshold_mono (d : Finset X) (p q : ℚ) (W W' : Set (Offer X)) (h : W' ⊆ W) :
    cut d p q W ≤ cut d p q W' := by
  unfold cut
  apply csInf_le_csInf _ (insert_nonempty _ _)
  · intro b hb
    rcases hb with rfl | ⟨h₁, h₂, hn⟩
    · exact mem_insert _ _
    apply mem_insert_of_mem
    refine ⟨h₁, h₂, ?_⟩
    rintro ⟨L, H, hL, hH, hw⟩
    exact hn ⟨L, H, hL, hH, fun w h' => hw w ⟨h h'.1, h'.2⟩⟩
  · refine ⟨min (p : ℝ) (q : ℝ), ?_⟩
    rintro b (rfl | ⟨h₁, _⟩)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans h₁

theorem threshold_data (d : Finset X) (p q : ℚ) (hpq : p < q) (W : Set (Offer X))
    (hl : ∀ w ∈ W, (p : ℝ) ≤ w.tag) :
    Narrow d {w ∈ W | w.tag ≤ cut d p q W} ∧
    ∀ b : ℝ, cut d p q W < b → b < (q : ℝ) →
      ¬ Narrow d {w ∈ W | cut d p q W < w.tag ∧ w.tag < b} := by
  classical
  let T : Set ℝ := insert (q : ℝ) {b : ℝ | (p : ℝ) ≤ b ∧ b ≤ (q : ℝ) ∧
    ¬ Narrow d {w ∈ W | w.tag < b}}
  let a := sInf T
  have hT : BddBelow T := by
    refine ⟨(p : ℝ), ?_⟩
    rintro b (rfl | ⟨h, _⟩)
    · exact_mod_cast hpq.le
    · exact h
  have haq : a ≤ (q : ℝ) := csInf_le hT (mem_insert _ _)
  have low : Narrow d {w ∈ W | w.tag ≤ a} := by
    let I := {r : ℚ // (p : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < a}
    have hn : ∀ r : I, Narrow d {w ∈ W | w.tag < (r.val : ℝ)} := by
      intro r
      by_contra hw
      have hm : (r.val : ℝ) ∈ T :=
        mem_insert_of_mem _ ⟨r.property.1, r.property.2.le.trans haq, hw⟩
      exact r.property.2.not_ge (csInf_le hT hm)
    unfold Narrow at hn
    choose L H hLH using hn
    refine ⟨insert a (⋃ i, L i), ⋃ i, H i, (countable_iUnion fun i => (hLH i).1).insert a,
      countable_iUnion fun i => (hLH i).2.1, ?_⟩
    rintro w ⟨hw, hwa⟩
    rcases hwa.eq_or_lt with he | hlt
    · exact Or.inl (mem_insert_iff.mpr (Or.inl he))
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hlt
    let i : I := ⟨r, (hl w hw).trans hr.le, hr'⟩
    rcases (hLH i).2.2 w ⟨hw, hr⟩ with h | ⟨x, hx, hx'⟩
    · exact Or.inl (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, h⟩))
    · exact Or.inr ⟨x, mem_iUnion.mpr ⟨i, hx⟩, hx'⟩
  refine ⟨low, ?_⟩
  rintro b hb hbq ⟨L, H, hL, hH, hw⟩
  apply hb.not_ge
  apply le_csInf (insert_nonempty _ _)
  rintro t (rfl | ⟨_, _, hn⟩)
  · exact hbq.le
  by_contra! ht
  obtain ⟨L', H', hL', hH', hw'⟩ := low
  apply hn
  refine ⟨L' ∪ L, H' ∪ H, hL'.union hL, hH'.union hH, ?_⟩
  rintro w ⟨hm, hwt⟩
  rcases le_or_gt w.tag a with h | h
  · rcases hw' w ⟨hm, h⟩ with h' | ⟨x, hx, hx'⟩
    · exact Or.inl (Or.inl h')
    · exact Or.inr ⟨x, Or.inl hx, hx'⟩
  · rcases hw w ⟨hm, h, hwt.trans ht⟩ with h' | ⟨x, hx, hx'⟩
    · exact Or.inl (Or.inr h')
    · exact Or.inr ⟨x, Or.inr hx, hx'⟩
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}
private theorem sparse_union {ι : Type*} [TopologicalSpace X] (B : ι → Set X)
    (hc : ∀ i, IsClosed (B i)) (hd : ∀ i, IsDiscrete (B i)) (hf : LocallyFinite B) :
    IsClosed (⋃ i, B i) ∧ IsDiscrete (⋃ i, B i) := by
  have hall (s : Set X) (hs : s ⊆ ⋃ i, B i) : IsClosed s := by
    have hf' : LocallyFinite (fun i => s ∩ B i) := hf.subset fun _ => Set.inter_subset_right
    have hu := hf'.isClosed_iUnion (fun i =>
      isClosed_of_subset_discrete_closed Set.inter_subset_right (hd i) (hc i))
    rwa [← Set.inter_iUnion, Set.inter_eq_self_of_subset_left hs] at hu
  exact ⟨hall _ Set.Subset.rfl, isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun s hs => ⟨s, hall s hs, Set.inter_eq_self_of_subset_left hs⟩⟩

theorem sparse_gap (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (h : Side g r)
    (B : Set X) (L : Set ℝ) (hl : Gap L) (hs : r '' B ⊆ L)
    (hf : ∀ t : ℝ, (B ∩ fiber r t).Finite) : IsClosed B ∧ IsDiscrete B := by
  let : T1Space X := h.t1
  have he : B = ⋃ t : ℝ, B ∩ fiber r t := by
    refine Set.Subset.antisymm (fun x hx => Set.mem_iUnion.mpr ⟨r x, hx, rfl⟩) ?_
    exact Set.iUnion_subset fun _ => Set.inter_subset_left
  rw [he]
  apply sparse_union _ (fun t => (hf t).isClosed) (fun t => (hf t).isDiscrete)
  intro x
  obtain ⟨b, hb, ht⟩ := hl (r x)
  refine ⟨_, (h.interval (r x) b).mem_nhds ⟨le_rfl, hb⟩, (Set.finite_singleton (r x)).subset ?_⟩
  rintro t ⟨y, ⟨hy, hyt⟩, hlo, hhi⟩
  change r y = t at hyt
  subst t
  exact le_antisymm (le_of_not_gt fun hlt => hhi.not_ge (ht _ (hs ⟨y, hy, rfl⟩) hlt)) hlo

theorem sparse_limit (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (h : Side g r)
    (R : Set X) (hr : IsClosed R) (a : ℝ) (he : ∀ y ∈ R, r y ≠ a)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 a)) (B : ℕ → Set X)
    (hs : ∀ n, B n ⊆ R) (hc : ∀ n, IsClosed (B n)) (hd : ∀ n, IsDiscrete (B n))
    (hi : ∀ n, ∀ y ∈ B n, a < r y ∧ r y < b n) :
    IsClosed (⋃ n, B n) ∧ IsDiscrete (⋃ n, B n) := by
  apply sparse_union B hc hd
  intro x
  by_cases hx : x ∈ R
  · rcases (he x hx).lt_or_gt with hlt | hgt
    · refine ⟨_, (h.interval (r x) a).mem_nhds ⟨le_rfl, hlt⟩, Set.finite_empty.subset ?_⟩
      rintro n ⟨y, hy, _, hya⟩
      exact ((hi n y hy).1.asymm hya).elim
    · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hb).2 (r x) hgt)
      refine ⟨_, (h.interval (r x) (r x + 1)).mem_nhds ⟨le_rfl, lt_add_one _⟩,
        (Set.finite_Iio N).subset ?_⟩
      rintro n ⟨y, hy, hxy, _⟩
      exact lt_of_not_ge fun hn => (hN n hn).not_ge (hxy.trans (hi n y hy).2.le)
  · refine ⟨Rᶜ, hr.isOpen_compl.mem_nhds hx, Set.finite_empty.subset ?_⟩
    rintro n ⟨y, hy, hny⟩
    exact (hny (hs n hy)).elim
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}

private theorem wide_family [DecidableEq X] (d : Finset X) (W : Set (Offer X))
    (hw : ¬ Narrow d W) :
    ∃ (T : Set ℝ) (f : ℝ → Offer X), ¬ T.Countable ∧
      (∀ t ∈ T, f t ∈ W ∧ (f t).tag = t) ∧
      T.Pairwise fun s t => Disjoint ((f s).test \ d) ((f t).test \ d) := by
  classical
  let P : Offer X → Finset X := fun w => w.test \ d
  let S : Set (Set (Offer X)) := {C | C ⊆ W ∧
    C.Pairwise fun v w => v.tag ≠ w.tag ∧ Disjoint (P v) (P w)}
  have hz : ∃ C, Maximal (· ∈ S) C := by
    apply zorn_subset
    intro c hc hd
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · exact Set.sUnion_subset fun _ ht => (hc ht).1
    · exact (Set.pairwise_sUnion hd.directedOn).2 fun _ ht => (hc ht).2
  obtain ⟨C, hC, hmax⟩ := hz
  let T := Offer.tag '' C
  have hT : ¬ T.Countable := by
    intro ht
    have hinj : Set.InjOn Offer.tag C := by
      intro v hv w hw' he
      exact by_contra fun hne => (hC.2 hv hw' hne).1 he
    have hc := Set.countable_of_injective_of_countable_image hinj ht
    apply hw
    refine ⟨T, ⋃ v ∈ C, (P v : Set X), ht,
      hc.biUnion fun v _ => (P v).finite_toSet.countable, ?_⟩
    intro w hw'
    by_cases ht' : w.tag ∈ T
    · exact Or.inl ht'
    right
    by_contra hn
    have hi : insert w C ∈ S := by
      refine ⟨Set.insert_subset hw' hC.1, hC.2.insert ?_⟩
      intro v hv _
      have hne : w.tag ≠ v.tag := fun e => ht' ⟨v, hv, e.symm⟩
      have hd : Disjoint (P w) (P v) := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hxy
        exact hn ⟨x, Set.mem_iUnion₂.mpr ⟨v, hv, hxy⟩, Finset.mem_sdiff.mp hx⟩
      exact ⟨⟨hne, hd⟩, ⟨hne.symm, hd.symm⟩⟩
    have hs : insert w C ⊆ C := hmax hi (Set.subset_insert w C)
    exact ht' ⟨w, hs (Set.mem_insert w C), rfl⟩
  have ex : ∀ t : ℝ, ∃ w : Offer X, t ∈ T → w ∈ C ∧ w.tag = t := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨w, hw', he⟩ := ht
      exact ⟨w, fun _ => ⟨hw', he⟩⟩
    · exact ⟨⟨t, ∅, ∅⟩, fun h => (ht h).elim⟩
  choose f hf using ex
  refine ⟨T, f, hT, fun t ht => ⟨hC.1 (hf t ht).1, (hf t ht).2⟩, ?_⟩
  intro s hs t ht hne
  exact (hC.2 (hf s hs).1 (hf t ht).1 fun e =>
    hne ((hf s hs).2.symm.trans ((congrArg Offer.tag e).trans (hf t ht).2))).2

theorem wide_block (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (h : Side g r)
    (V : X → Set X) (A R : Set X) (p q : ℚ) (d : Finset X) (a b : ℝ)
    (hw : ¬ Narrow d {w ∈ pool g r V A R p q | a < w.tag ∧ w.tag < b}) :
    ∃ B ⊆ R, IsClosed B ∧ IsDiscrete B ∧ (∀ x ∈ B, a < r x ∧ r x < b) ∧
      ∀ y ∈ A, b ≤ r y → r y < (q : ℝ) →
        Disjoint (d : Set X) (g.s y) → y ∈ halo V B := by
  classical
  obtain ⟨T, f, hT, hf, hpair⟩ := wide_family d _ hw
  obtain ⟨L, hL, hgap, hmiss⟩ := petal_two g T hT (fun t => (f t).test \ d) hpair
  let B := ⋃ t ∈ L, (f t).ctr
  have hx (x : X) (hxb : x ∈ B) : r x ∈ L ∧ x ∈ R ∧ x ∈ (f (r x)).ctr := by
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hxb
    obtain ⟨hw', he⟩ := hf t (hL ht)
    have hxt' := hw'.1.2.2.2.1 hxt
    have hrt : r x = t := Eq.trans hxt'.2 he
    rw [hrt]
    exact ⟨ht, hxt'.1, hxt⟩
  have hs : r '' B ⊆ L := by
    rintro _ ⟨x, hxb, rfl⟩
    exact (hx x hxb).1
  have hfin (t : ℝ) : (B ∩ fiber r t).Finite := by
    by_cases ht : t ∈ L
    · apply (hf t (hL ht)).1.1.2.2.1.subset
      rintro x ⟨hxb, he⟩
      change r x = t at he
      rw [← he]
      exact (hx x hxb).2.2
    · apply Set.finite_empty.subset
      rintro x ⟨hxb, he⟩
      change r x = t at he
      exact (ht (he ▸ (hx x hxb).1)).elim
  obtain ⟨hc, hd⟩ := sparse_gap g r h B L hgap hs hfin
  refine ⟨B, fun x hxb => (hx x hxb).2.1, hc, hd, ?_, ?_⟩
  · intro x hxb
    obtain ⟨hw', he⟩ := hf _ (hL (hx x hxb).1)
    exact he ▸ hw'.2
  intro y hy hby hq hdy
  obtain ⟨t, ht, hm⟩ := hmiss y
  obtain ⟨hw', _⟩ := hf t (hL ht)
  have hj : Disjoint ((f t).test : Set X) (g.s y) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxt hxy
    by_cases hxd : x ∈ d
    · exact Set.disjoint_left.mp hdy hxd hxy
    · exact Set.disjoint_left.mp hm (Finset.mem_sdiff.mpr ⟨hxt, hxd⟩) hxy
  have hy' := hw'.1.2.2.2.2 y hy (hw'.2.2.le.trans hby) hq hj
  obtain ⟨x, hxt, hv⟩ := Set.mem_iUnion₂.mp hy'
  exact Set.mem_iUnion₂.mpr ⟨x, Set.mem_iUnion₂.mpr ⟨t, ht, hxt⟩, hv⟩
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}
theorem pivot_base (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (h : Side g r)
    (V : X → Set X) (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x)
    (A : Set X) (hA : IsClosed A) (p q : ℚ) (hpq : p < q) (d : Finset X) :
    ∃ (B : Set X) (a : ℝ), B ⊆ A ∧ IsClosed B ∧ IsDiscrete B ∧
      IsClosed (A \ halo V B) ∧ (∀ y ∈ A \ halo V B, r y ≠ a) ∧
      Narrow d {w ∈ pool g r V A (A \ halo V B) p q | w.tag ≤ a} ∧
      ∀ b : ℝ, a < b → b < (q : ℝ) →
        ¬ Narrow d {w ∈ pool g r V A (A \ halo V B) p q | a < w.tag ∧ w.tag < b} := by
  classical
  have hc (t : ℝ) : ∃ C ⊆ A ∩ fiber r t, C.Finite ∧ A ∩ fiber r t ⊆ halo V C := by
    have hk := (fiber_compact g r h t).inter_left hA
    have hu : A ∩ fiber r t ⊆ ⋃ x ∈ A ∩ fiber r t, V x :=
      fun x hx => mem_iUnion₂.mpr ⟨x, hx, (hV x).2⟩
    exact hk.elim_finite_subcover_image (fun x _ => (hV x).1) hu
  choose C hC hfin hcov using hc
  let B (L : Set ℝ) : Set X := {x | r x ∈ L ∧ x ∈ C (r x)}
  let W (L : Set ℝ) := pool g r V A (A \ halo V (B L)) p q
  let f (L : Set ℝ) := cut d p q (W L)
  have hm : Monotone f := by
    intro L M hLM
    refine threshold_mono d p q (W L) (W M) ?_
    rintro w ⟨hl, hu, hf, hs, hw⟩
    refine ⟨hl, hu, hf, ?_, hw⟩
    intro x hx
    obtain ⟨⟨ha, he⟩, ht⟩ := hs hx
    refine ⟨⟨ha, fun hv => he ?_⟩, ht⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hv
    exact mem_iUnion₂.mpr ⟨z, ⟨hLM hz.1, hz.2⟩, hxz⟩
  obtain ⟨L, hgap, hL⟩ := zorn_gap f hm
  have hs : r '' B L ⊆ L := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  have hf (t : ℝ) : (B L ∩ fiber r t).Finite := by
    refine (hfin t).subset ?_
    rintro x ⟨hx, ht⟩
    have he : r x = t := ht
    exact he ▸ hx.2
  obtain ⟨hcl, hd⟩ := sparse_gap g r h (B L) L hgap hs hf
  have ho : IsOpen (halo V (B L)) := isOpen_biUnion fun x _ => (hV x).1
  refine ⟨B L, f L, fun x hx => (hC _ hx.2).1, hcl, hd, hA.sdiff ho, ?_, ?_⟩
  · rintro y ⟨hy, hn⟩ he
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hcov (f L) ⟨hy, he⟩)
    apply hn
    refine mem_iUnion₂.mpr ⟨x, ?_, hxy⟩
    have ht : r x = f L := (hC _ hx).2
    change r x ∈ L ∧ x ∈ C (r x)
    rw [ht]
    exact ⟨hL, hx⟩
  exact threshold_data d p q hpq (W L) (fun _ hw => hw.1)
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}
theorem tail_cover (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (h : Side g r)
    (V : X → Set X) (A R : Set X) (hr : IsClosed R) (a : ℝ) (he : ∀ y ∈ R, r y ≠ a)
    (p q : ℚ) (d : Finset X)
    (hw : ∀ b : ℝ, a < b → b < (q : ℝ) →
      ¬ Narrow d {w ∈ pool g r V A R p q | a < w.tag ∧ w.tag < b}) :
    ∃ B ⊆ R, IsClosed B ∧ IsDiscrete B ∧ ∀ y ∈ A, a < r y → r y < (q : ℝ) →
      Disjoint (d : Set X) (g.s y) → y ∈ halo V B := by
  by_cases haq : a < (q : ℝ)
  · obtain ⟨b, _, hm, hb⟩ := exists_seq_strictAnti_tendsto' haq
    choose B hs hc hd hi hh using fun n : ℕ =>
      wide_block g r h V A R p q d a (b n) (hw _ (hm n).1 (hm n).2)
    obtain ⟨hcl, hdis⟩ := sparse_limit g r h R hr a he b hb B hs hc hd hi
    refine ⟨⋃ n, B n, iUnion_subset hs, hcl, hdis, ?_⟩
    intro y hy hay hyq hdy
    have hev : ∀ᶠ n in atTop, b n < r y := hb.eventually (Iio_mem_nhds hay)
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hh n y hy hn.le hyq hdy)
    exact mem_iUnion₂.mpr ⟨x, mem_iUnion.mpr ⟨n, hx⟩, hyx⟩
  · let : T1Space X := h.t1
    refine ⟨∅, empty_subset _, isClosed_empty, finite_empty.isDiscrete, ?_⟩
    intro y _ hay hyq _
    exact (haq (hay.trans hyq)).elim
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}
theorem batch_step (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (h : Side g r)
    (V : X → Set X) (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x) : Step g r V := by
  classical
  let := h.t1
  intro A hA j
  rcases j with ⟨p, q, d⟩ | t
  · by_cases hpq : p < q
    · obtain ⟨B, a, hBA, hBc, hBd, hR, he, ⟨L, H, hL, hH, hh⟩, hw⟩ :=
        pivot_base g r h V hV A hA p q hpq d
      obtain ⟨C, hCR, hCc, hCd, hc⟩ :=
        tail_cover g r h V A (A \ halo V B) hR a he p q d hw
      let grow : X → Job X := fun x => Sum.inl (p, q, insert x d)
      refine ⟨B ∪ C, union_subset hBA (fun _ hx => (hCR hx).1),
        hBc.union hCc, hBd.union hCd hBc hCc, Sum.inr '' L ∪ grow '' H,
        (hL.image Sum.inr).union (hH.image grow), ?_⟩
      intro y hy p' q' w hpool ht hs hj
      obtain ⟨ep, eq, hd⟩ : p = p' ∧ q = q' ∧ d ⊆ w.test := hj
      subst p' q'
      have hB : halo V B ⊆ halo V (B ∪ C) := biUnion_subset_biUnion_left subset_union_left
      have hC : halo V C ⊆ halo V (B ∪ C) := biUnion_subset_biUnion_left subset_union_right
      obtain ⟨hlo, hhi, hf, hsub, hv⟩ := hpool
      have hin : w ∈ pool g r V A (A \ halo V B) p q := by
        refine ⟨hlo, hhi, hf, ?_, hv⟩
        intro x hx
        obtain ⟨⟨hxa, hxb⟩, hxt⟩ := hsub hx
        exact ⟨⟨hxa, fun hz => hxb (hB hz)⟩, hxt⟩
      have hwa : w.tag ≤ a := by
        by_contra! hgt
        rw [ht] at hgt hhi
        exact hy.2 (hC (hc y hy.1 hgt hhi (hs.mono_left (Finset.coe_subset.mpr hd))))
      have hcard := Finset.card_le_card hd
      rcases hh w ⟨hin, hwa⟩ with htag | ⟨x, hx, hxt, hxd⟩
      · refine ⟨Sum.inr w.tag, Or.inl ⟨w.tag, htag, rfl⟩, rfl, ?_⟩
        simp only [cost]
        omega
      · refine ⟨grow x, Or.inr ⟨x, hx, rfl⟩,
          ⟨rfl, rfl, Finset.insert_subset_iff.mpr ⟨hxt, hd⟩⟩, ?_⟩
        simp only [grow, cost, Finset.card_insert_of_notMem hxd]
        omega
    · refine ⟨∅, empty_subset _, isClosed_empty, Set.finite_empty.isDiscrete, ∅,
        countable_empty, ?_⟩
      intro y _ p' q' w hw _ _ hj
      obtain ⟨ep, eq, _⟩ : p = p' ∧ q = q' ∧ d ⊆ w.test := hj
      subst p' q'
      have hlt : (p : ℝ) < (q : ℝ) := lt_of_le_of_lt hw.1 hw.2.1
      exact (hpq (by exact_mod_cast hlt)).elim
  · let D := A ∩ fiber r t
    have hk : IsCompact D := (fiber_compact g r h t).inter_left hA
    have hu : D ⊆ ⋃ x ∈ D, V x := fun x hx => mem_iUnion₂.mpr ⟨x, hx, (hV x).2⟩
    obtain ⟨B, hB, hf, hc⟩ := hk.elim_finite_subcover_image (fun x _ => (hV x).1) hu
    refine ⟨B, hB.trans inter_subset_left, hf.isClosed, hf.isDiscrete, ∅,
      countable_empty, ?_⟩
    intro y hy p q w _ ht _ hj
    exact (hy.2 (hc ⟨hy.1, ht.symm.trans hj⟩)).elim
end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}

private theorem queue_step (g : Ground X) (r : X → ℝ) [TopologicalSpace X]
    (V : X → Set X) (h : Step g r V) (A : Set X) (j : Job X) :
    ∃ (B : Set X) (L : ℕ → Job X), IsClosed A →
      B ⊆ A ∧ IsClosed B ∧ IsDiscrete B ∧
      (∀ p q : ℚ, ∃ i, L i = Sum.inl (p, q, ∅)) ∧
      ∀ y ∈ A \ halo V B, ∀ (p q : ℚ) (w : Offer X),
        w ∈ pool g r V A (A \ halo V B) p q → w.tag = r y →
        Disjoint (w.test : Set X) (g.s y) → seeks p q w j →
        ∃ i, seeks p q w (L i) ∧ cost w (L i) < cost w j := by
  by_cases ha : IsClosed A
  · obtain ⟨B, hb, hc, hd, Q, hQ, hq⟩ := h A ha j
    let root : ℚ × ℚ → Job X := fun z => Sum.inl (z.1, z.2, ∅)
    obtain ⟨L, hL⟩ := (hQ.union (Set.countable_range root)).exists_eq_range
      ⟨root (0, 0), Or.inr (Set.mem_range_self _)⟩
    refine ⟨B, L, fun _ => ⟨hb, hc, hd, ?_, ?_⟩⟩
    · intro p q
      change root (p, q) ∈ Set.range L
      rw [← hL]
      exact Or.inr (Set.mem_range_self _)
    · intro y hy p q w hw ht hu hs
      obtain ⟨j', hj', hs', hl⟩ := hq y hy p q w hw ht hu hs
      have hm : j' ∈ Set.range L := by rw [← hL]; exact Or.inl hj'
      obtain ⟨i, rfl⟩ := hm
      exact ⟨i, hs', hl⟩
  · exact ⟨∅, fun _ => Sum.inr 0, fun h' => (ha h').elim⟩

private theorem queue_schedule (V : X → Set X)
    (B : Set X → Job X → Set X) (L : Set X → Job X → ℕ → Job X) :
    ∃ (R : ℕ → Set X) (j : ℕ → Job X), R 0 = Set.univ ∧
      (∀ n, R (n + 1) = R n \ halo V (B (R n) (j n))) ∧
      ∀ n i, j (Nat.pair n i + 1) = L (R n) (j n) i := by
  let advance : ℕ → Set X × (ℕ → Job X) → Set X × (ℕ → Job X) := fun n s =>
    (s.1 \ halo V (B s.1 (s.2 n)),
     fun k => if (Nat.unpair (k - 1)).1 = n then
       L s.1 (s.2 n) (Nat.unpair (k - 1)).2 else s.2 k)
  let aux : ℕ → Set X × (ℕ → Job X) :=
    Nat.rec (motive := fun _ => Set X × (ℕ → Job X))
      (Set.univ, fun _ => Sum.inr 0) advance
  refine ⟨fun n => (aux n).1, fun n => (aux n).2 n, rfl, fun _ => rfl, ?_⟩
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

private theorem queue_descent (j : ℕ → Job X) (p q : ℚ) (w : Offer X)
    (hr : ∀ n, ∃ m > n, j m = Sum.inl (p, q, ∅))
    (hs : ∀ᶠ n in atTop, seeks p q w (j n) →
      ∃ m > n, seeks p q w (j m) ∧ cost w (j m) < cost w (j n)) : False := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hs
  obtain ⟨m, hm, he⟩ := hr k
  have h0 : seeks p q w (j m) := by rw [he]; exact ⟨rfl, rfl, Finset.empty_subset _⟩
  obtain ⟨n, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun i => k ≤ i ∧ seeks p q w (j i)) (fun i => cost w (j i)) ⟨m, hm.le, h0⟩
  obtain ⟨l, hl, hl', hlt⟩ := hk n hmin.1.1 hmin.1.2
  exact (not_le_of_gt hlt) (hmin.2 (j := l) ⟨hmin.1.1.trans hl.le, hl'⟩ hlt.le)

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
    (hV : ∀ x, IsOpen (V x)) (R B : ℕ → Set X) (hr : Antitone R)
    (hn : ∀ n, R (n + 1) = R n \ halo V (B n))
    (hb : ∀ n, B n ⊆ R n) (hc : ∀ n, IsClosed (B n)) (hd : ∀ n, IsDiscrete (B n))
    (hs : ∀ y, ∃ n, y ∈ halo V (B n)) :
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, V x) = Set.univ := by
  have hf : LocallyFinite B := by
    intro y
    obtain ⟨n, hy⟩ := hs y
    have ho : IsOpen (halo V (B n)) := isOpen_biUnion fun x _ => hV x
    refine ⟨halo V (B n), ho.mem_nhds hy, (Set.finite_Iic n).subset ?_⟩
    rintro m ⟨z, hz, hv⟩
    show m ≤ n
    by_contra! hlt
    have hzr : z ∈ R (n + 1) := hr hlt (hb m hz)
    rw [hn] at hzr
    exact hzr.2 hv
  obtain ⟨hcl, hdis⟩ := queue_closed B hc hd hf
  refine ⟨⋃ n, B n, hcl, hdis, Set.eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨n, hm⟩ := hs y
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hm
  exact Set.mem_iUnion₂.mpr ⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩, hy⟩

theorem queue_run (g : Ground X) (r : X → ℝ) [TopologicalSpace X]
    (V : X → Set X) (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x)
    (hs : Stable g r V) (h : Step g r V) :
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, V x) = Set.univ := by
  choose B L hBL using queue_step g r V h
  obtain ⟨R, j, h0, hn, hpair⟩ := queue_schedule V B L
  let C : ℕ → Set X := fun n => B (R n) (j n)
  have hr : Antitone R := antitone_nat_of_succ_le fun n => by
    rw [hn]
    exact Set.sdiff_subset
  have hc (n : ℕ) : IsClosed (R n) := by
    induction n with
    | zero => rw [h0]; exact isClosed_univ
    | succ n ih =>
      rw [hn]
      exact ih.sdiff (isOpen_biUnion fun x _ => (hV x).1)
  have ht (n : ℕ) := hBL (R n) (j n) (hc n)
  apply queue_finish V (fun x => (hV x).1) R C hr hn (fun n => (ht n).1)
    (fun n => (ht n).2.1) (fun n => (ht n).2.2.1)
  intro y
  by_contra hmiss
  have hy (n : ℕ) : y ∈ R n := by
    induction n with
    | zero => rw [h0]; exact Set.mem_univ _
    | succ n ih => rw [hn]; exact ⟨ih, fun h' => hmiss ⟨n, h'⟩⟩
  obtain ⟨p, q, w, hw, hu, he⟩ := hs R hr hc y (Set.mem_iInter.mpr hy)
  apply queue_descent j p q w
  · intro n
    obtain ⟨i, hi⟩ := (ht n).2.2.2.1 p q
    exact ⟨Nat.pair n i + 1, Nat.lt_succ_of_le (Nat.left_le_pair n i), (hpair n i).trans hi⟩
  · filter_upwards [he] with n hpool hseek
    have hy' := hy (n+1)
    rw [hn] at hy' hpool
    obtain ⟨i, hi⟩ := (ht n).2.2.2.2 y hy' p q w hpool hw hu hseek
    refine ⟨Nat.pair n i + 1, Nat.lt_succ_of_le (Nat.left_le_pair n i), ?_⟩
    rw [hpair]
    exact hi

end Split344

namespace Split344
open Set Filter Topology
universe u
variable {X : Type u}
theorem stable_end (g : Ground X) (r : X → ℝ) [TopologicalSpace X] (h : Side g r)
    (V : X → Set X) (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x) : Stable g r V := by
  intro A hanti hcl y _
  let D := (⋂ n, A n) ∩ fiber r (r y)
  have hfi := fiber_compact g r h (r y)
  have hD : IsCompact D := hfi.inter_left (isClosed_iInter hcl)
  have hu : D ⊆ ⋃ x ∈ D, V x := fun x hx => mem_iUnion₂.mpr ⟨x, hx, (hV x).2⟩
  obtain ⟨C, hC, hfin, hcover⟩ :=
    hD.elim_finite_subcover_image (fun x _ => (hV x).1) hu
  let W (n : ℕ) : Set X := (A n)ᶜ ∪ halo V C
  have ho (n : ℕ) : IsOpen (W n) :=
    (hcl n).isOpen_compl.union (isOpen_biUnion fun x _ => (hV x).1)
  have hm : Monotone W := fun _ _ hmn =>
    union_subset_union (compl_subset_compl.mpr (hanti hmn)) Set.Subset.rfl
  have hall : fiber r (r y) ⊆ ⋃ n, W n := by
    intro x hx
    by_cases hs : ∀ n, x ∈ A n
    · exact mem_iUnion.mpr ⟨0, Or.inr (hcover ⟨mem_iInter.mpr hs, hx⟩)⟩
    obtain ⟨n, hn⟩ := not_forall.mp hs
    exact mem_iUnion.mpr ⟨n, Or.inl hn⟩
  obtain ⟨n, hn⟩ := hfi.elim_directed_cover W ho hall hm.directed_le
  obtain ⟨q, F, hq, hd, hw⟩ := fiber_near g r h y _ (ho n) hn
  obtain ⟨p, hp⟩ := exists_rat_lt (r y)
  refine ⟨p, q, ⟨r y, F, C⟩, rfl, hd, ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm'
  refine ⟨hp.le, hq, hfin, ?_, ?_⟩
  · exact fun x hx => ⟨mem_iInter.mp (hC hx).1 _, (hC hx).2⟩
  intro x hx hxy hxq hxd
  exact (hw x hxy hxq hxd).resolve_left (fun h => h (hanti hm' hx))
end Split344

namespace Split344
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

end Split344

namespace Split344
universe u
theorem obstruction (h : ∀ (X : Type u) (_ : TopologicalSpace X), T35Space X →
    (∃ A B : Set X, A ∪ B = Set.univ ∧ DProp A ∧ DProp B) → DProp X) : False := by
  obtain ⟨X, ⟨g⟩⟩ := stage_build.{u}
  let : TopologicalSpace (X × Bool) := buildTop g
  obtain ⟨ht, hn⟩ := whole_bad g
  apply hn
  apply h _ _ ht
  have both (i : Bool) : DProp (row X i) := by
    apply transfer_side g i
    let : TopologicalSpace X := sideTop g i
    have hs := layer_data g i
    intro V hV
    exact queue_run g _ V hV (stable_end g _ hs V hV) (batch_step g _ hs V hV)
  refine ⟨row X false, row X true, ?_, both false, both true⟩
  exact Set.eq_univ_of_forall fun ⟨_, b⟩ => by cases b <;> simp [row]

end Split344

theorem Conjectures.Cuts.Refute0e4504c8e14fd56ec2e362af : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X → (∃ A B : Set X, A ∪ B = Set.univ ∧ (∀ N : (A) → Set (A), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (A), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ) ∧ (∀ N : (B) → Set (B), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (B), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) → (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  exact Split344.obstruction
