import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Tree

/- SPDX-License-Identifier: Apache-2.0

Countable traces on the tree of histories and countable closures.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

theorem countable_increasing {I X : Type*} [LinearOrder I] [WellFoundedLT I]
    {S : Set X} (hs : S.Countable) {f : I → Set X} (hf : Monotone f) :
    (range (fun i => S ∩ f i)).Countable := by
  let a : I → Set X := fun i => S ∩ f i
  have hm : Monotone a := fun _ _ ij => inter_subset_inter_right _ (hf ij)
  let b : X → Set X := fun x => ⋃ j, ⋃ (_ : x ∉ a j), a j
  apply ((hs.image b).insert (⋃ i, a i)).mono
  rintro _ ⟨i,rfl⟩
  change a i ∈ _
  by_cases h : ∃ j, ¬a j ⊆ a i
  · let t := {j | ¬a j ⊆ a i}
    let k := wellFounded_lt.min t h
    obtain ⟨x,hx,hxi⟩ := not_subset.mp (show ¬a k ⊆ a i from wellFounded_lt.min_mem t h)
    right
    refine ⟨x,hx.1,Set.Subset.antisymm ?_ (subset_iUnion_of_subset i
      (subset_iUnion_of_subset hxi (Subset.refl _)))⟩
    refine iUnion_subset fun j => iUnion_subset fun hj => ?_
    have hj' : j < k := lt_of_not_ge fun e => hj (hm e hx)
    exact by_contra fun g => wellFounded_lt.not_lt_min (s := t) (x := j) g hj'
  · left
    exact Set.Subset.antisymm (subset_iUnion a i)
      (iUnion_subset fun j => by_contra fun e => h ⟨j,e⟩)

theorem countable_decreasing {I X : Type*} [LinearOrder I] [WellFoundedLT I]
    {S : Set X} (hs : S.Countable) {f : I → Set X} (hf : Antitone f) :
    (range (fun i => S ∩ f i)).Countable := by
  have h : Monotone fun i => (f i)ᶜ := fun _ _ e => compl_subset_compl.mpr (hf e)
  apply ((countable_increasing hs h).image (fun t => S \ t)).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨_,⟨i,rfl⟩,?_⟩
  change S \ (S ∩ (f i)ᶜ) = S ∩ f i
  ext x
  simp only [Set.mem_sdiff,mem_inter_iff,mem_compl_iff]
  tauto

namespace K
variable {x y z u v : K} {S : Set K} {i j : O}

def prior (x : K) (i : O) : Set K :=
  {y | i ≤ y.len ∧ ∀ j < i, y.w j = x.w j}

theorem prefix_anti (x : K) : Antitone (prior x) :=
  fun _ _ h _ hy => ⟨h.trans hy.1, fun _ l => hy.2 _ (l.trans_le h)⟩

theorem level_prefix (h : Through u x) : Level u = prior x u.len := by
  ext y
  exact ⟨fun g => ⟨g.1, fun _ hi => (g.2 _ hi).trans (h.2 _ hi).symm⟩,
    fun g => ⟨g.1, fun _ hi => (g.2 _ hi).trans (h.2 _ hi)⟩⟩

def critical (x y : K) (i : O) : Prop :=
  y ∈ prior x i ∧ y ∉ prior x (i+1)

theorem critical_unique (x y : K) : Set.Subsingleton {i | critical x y i} := by
  have le {i j : O} (hi : critical x y i) (hj : critical x y j) : j ≤ i :=
    le_of_not_gt fun h => hi.2 (prefix_anti x (Order.succ_le_iff.mpr h) hj.1)
  exact fun _ hi _ hj => le_antisymm (le hj hi) (le hi hj)

def bit (u : K) (n : ℕ) (p : ZMod 3) : Set K :=
  {x | read u x n = p}

theorem clopen_bit (u : K) (n : ℕ) (p : ZMod 3) : IsClopen (bit u n p) :=
  (isClopen_discrete {p}).preimage ((continuous_apply n).comp (read_cont u))

def rays (x : K) (i : O) (d : D) :=
  {y | y ∈ prior x i ∧ i < y.len ∧ (y.w i).1 = (x.w i).1 ∧ Fits (y.w i).2 d}

theorem rays_mono (x : K) (i : O) : Monotone (fun j : J => rays x i (.inr j)) := by
  intro j k hj y hy
  exact ⟨hy.1,hy.2.1,hy.2.2.1,fits_trans hy.2.2.2 hj⟩

def marks (S : Set K) (x : K) (i : O) : Set (Set K) :=
  range (fun t : ℕ × ZMod 3 => S ∩ {y | y ∈ prior x i ∧ (y.w i).1 t.1 = t.2}) ∪
  range (fun d => S ∩ rays x i d)

theorem countable_marks (h : S.Countable) (x : K) (i : O) : (marks S x i).Countable := by
  unfold marks
  apply Set.Countable.union (countable_range _)
  refine ((countable_range (fun n => S ∩ rays x i (.inl n))).union
    (countable_increasing h (rays_mono x i))).mono ?_
  rintro _ ⟨n|j,rfl⟩
  · exact Or.inl ⟨n,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

def pool (S : Set K) : Set (Set K) :=
  insert ∅ (⋃ x ∈ S, (range (fun i => S ∩ prior x i)) ∪
    ⋃ y ∈ S, ⋃ i ∈ {i | critical x y i}, marks S x i)

theorem pool_countable (h : S.Countable) : (pool S).Countable := by
  apply Set.Countable.insert
  apply h.biUnion
  intro x _
  refine (countable_decreasing h (prefix_anti x)).union (h.biUnion fun y _ => ?_)
  exact (critical_unique x y).countable.biUnion fun i _ => countable_marks h x i

theorem in_pool {A : Set K} {i : O} (h : ∀ x ∈ A, A ⊆ prior x i ∧
    prior x (i+1) ⊆ A ∧ S ∩ A ∈ marks S x i) : S ∩ A ∈ pool S := by
  rcases (S ∩ A).eq_empty_or_nonempty with e | ⟨x,hx,hxa⟩
  · rw [e]
    exact mem_insert _ _
  right
  refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h x hxa
  by_cases g : S ∩ prior x i ⊆ A
  · left
    exact ⟨i,Set.Subset.antisymm (fun y hy => ⟨hy.1,g hy⟩)
      fun y hy => ⟨hy.1,h₁ hy.2⟩⟩
  obtain ⟨y,hy,hya⟩ := not_subset.mp g
  exact Or.inr (mem_iUnion₂.mpr ⟨y,hy.1,mem_iUnion₂.mpr
    ⟨i,⟨hy.2,fun e => hya (h₂ e)⟩,h₃⟩⟩)

theorem prefix_tracks {x y : K} (h : y ∈ prior x (i+1)) : y ∈ tracks x i :=
  ⟨Order.succ_le_iff.mp h.1,fun _ e => h.2 _ (Order.lt_succ_iff.mpr e)⟩

theorem cap_pool (S : Set K) (u : K) (d : D) : S ∩ Cap u d ∈ pool S := by
  apply in_pool (i := u.len)
  intro x hx
  have he : rays x u.len d = Cap u d := by
    ext y
    simp only [rays,mem_ofPred_eq,← level_prefix hx.1,mem_cap,hx.2.2.1]
    rfl
  refine ⟨?_,fun y hy => (tracks_cap (prefix_tracks hy) hx.2.1 le_rfl d).mpr hx,
    Or.inr ⟨d,congrArg (S ∩ ·) he⟩⟩
  rw [← level_prefix hx.1]
  exact fun _ h => h.1


theorem bit_pool (S : Set K) (u : K) (n : ℕ) {p : ZMod 3} (hp : p ≠ 0) :
    S ∩ bit u n p ∈ pool S := by
  apply in_pool (i := u.len)
  have ht (x : K) (hx : x ∈ bit u n p) : Through u x := by
    by_contra e
    exact hp (hx.symm.trans (congrFun (read_none e) n))
  intro x hx
  have he : {y | y ∈ prior x u.len ∧ (y.w u.len).1 n = p} = bit u n p := by
    rw [← level_prefix (ht x hx)]
    ext y
    constructor
    · rintro ⟨h,g⟩
      exact (congrFun (read_at h) n).trans g
    · intro h
      exact ⟨ht _ h,(congrFun (read_at (ht _ h)) n).symm.trans h⟩
  refine ⟨?_,?_,Or.inl ⟨(n,p),congrArg (S ∩ ·) he⟩⟩
  · rw [← level_prefix (ht _ hx)]
    exact fun y => ht _
  · intro y hy
    rw [← he]
    exact ⟨prefix_anti _ (Order.lt_succ _).le hy, by
      rw [(prefix_tracks hy).2 _ le_rfl]
      exact (congrFun (read_at (ht _ hx)) n).symm.trans hx⟩

def lamp (A : Set K) : K → ℕ := A.indicator (fun _ => 1)

theorem lamp_cont {A : Set K} (h : IsClopen A) : Continuous (lamp A) :=
  h.continuous_indicator continuous_const

theorem lamp_iff {A : Set K} (h : lamp A x = lamp A y) : x ∈ A ↔ y ∈ A := by
  by_cases e : x ∈ A <;> by_cases g : y ∈ A <;> simp [lamp,e,g] at *

def board (S : Set K) : Set (Set K) :=
  {t | t ∈ pool S ∧ ∃ A, IsClopen A ∧ S ∩ A = t}

def pick (S : Set K) (t : board S) : Set K := t.property.2.choose

theorem pick_ok (S : Set K) (t : board S) : IsClopen (pick S t) ∧ S ∩ pick S t = t.val :=
  t.property.2.choose_spec

def display (S : Set K) (x : K) : board S → ℕ := fun t => lamp (pick S t) x

theorem display_cont (S : Set K) : Continuous (display S) :=
  continuous_pi fun t => lamp_cont (pick_ok S t).1


theorem display_iff {A : Set K} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (h : display S x = display S y) (hA : IsClopen A) (hm : S ∩ A ∈ pool S) :
    x ∈ A ↔ y ∈ A := by
  let t : board S := ⟨S ∩ A,hm,A,hA,rfl⟩
  obtain ⟨h₁,h₂⟩ := pick_ok S t
  have ht : EqOn (lamp (pick S t)) (lamp A) S := by
    change S ∩ pick S t = S ∩ A at h₂
    intro z hz
    have e : z ∈ pick S t ↔ z ∈ A :=
      ⟨fun a => (show z ∈ S ∩ A from h₂ ▸ (show z ∈ S ∩ pick S t from ⟨hz,a⟩)).2,
       fun a => (show z ∈ S ∩ pick S t by rw [h₂]; exact ⟨hz,a⟩).2⟩
    simp [lamp,indicator,e]
  have hh := ht.closure (lamp_cont h₁) (lamp_cont hA)
  exact lamp_iff ((hh hx).symm.trans ((congrFun h t).trans (hh hy)))

theorem display_inj (S : Set K) : InjOn (display S) (closure S) := by
  intro x hx y hy e
  apply tests_injective
  refine Prod.ext (funext fun u => funext fun n => ?_) ?_
  · change read u x n = read u y n
    have E (p : ZMod 3) (hp : p ≠ 0) : read u x n = p ↔ read u y n = p :=
      display_iff hx hy e (clopen_bit u n p) (bit_pool S u n hp)
    by_cases h : read u x n = 0
    · by_cases g : read u y n = 0
      · exact h.trans g.symm
      exact (E _ g).mpr rfl
    exact ((E _ h).mp rfl).symm
  · funext ⟨u,d⟩
    exact decide_eq_decide.mpr (display_iff hx hy e (clopen_cap u d) (cap_pool S u d))

theorem metric_closure (h : S.Countable) : TopologicalSpace.MetrizableSpace (closure S) := by
  let : CompactSpace (closure S) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let : Countable (board S) := ((pool_countable h).mono (show board S ⊆ pool S from fun _ g => g.1)).to_subtype
  exact (((display_cont S).comp (continuous_subtype_val (p := fun x => x ∈ closure S))).isClosedEmbedding
    (fun u v e => Subtype.ext (display_inj S u.property v.property e))).isEmbedding.metrizableSpace


end K

def zeroJ : J := ⟨0,longW.pos⟩

instance inhabitedJ : Inhabited J := ⟨zeroJ⟩

instance noMaxJ : NoMaxOrder J :=
  ⟨fun i => ⟨⟨i.val+1,longW.lim.succ_lt i.property⟩,Order.lt_succ i.val⟩⟩

theorem bound_seq (s : ℕ → J) : ∃ i, ∀ n, s n ≤ i :=
  ⟨⟨⨆ n, (s n).val, iSup_lt_omega_one (fun n => (s n).property)⟩,
    fun n => Ordinal.le_iSup _ n⟩

namespace K

theorem legal_ray {u : K} (h : ¬Long u.len) (j : J) : Legal u (.inr j) :=
  ⟨free_of_short h,fun g => (h g).elim⟩

def shoot (j : J) : K := child base (.inr j) (legal_ray not_long_zero j)

theorem tendsto_shoot : Tendsto shoot atTop (𝓝 base) := by
  apply tendsto_tip
  · exact fun _ h => (not_lt_of_ge (show (0 : O) ≤ _ from bot_le) h).elim
  · apply tendsto_nhds_of_eventually_eq
    refine Eventually.of_forall fun j => ?_
    have hj : shoot j ∈ Exact base (.inr j) := child_exact _
    rw [read_at hj.1,hj.2.2]
  · intro v d hv
    have h (j : J) (g : shoot j ∈ Cap v d) : Fits (.inr j) d := by
      have e := g.2.2.2
      rw [hv,show (shoot j).w base.len = _ from (child_exact _).2.2] at e
      exact e
    cases d with
    | inl n => exact Eventually.of_forall fun j hj => h j hj
    | inr i => exact (eventually_gt_atTop i).mono fun j hj hg => hj.not_ge (h j hg)

theorem not_first : ¬FirstCountableTopology K := by
  intro h
  obtain ⟨s,hs⟩ := Filter.exists_antitone_basis (𝓝 base)
  have hh (n : ℕ) : ∃ i, ∀ j ≥ i, shoot j ∈ s n :=
    eventually_atTop.mp (tendsto_shoot.eventually (hs.mem n))
  choose f hf using hh
  obtain ⟨i,hi⟩ := bound_seq f
  have ne : base ≠ shoot i := fun e => (show (0 : O) ≠ 0+1 from (Order.lt_succ _).ne) (congrArg K.len e)
  obtain ⟨n,hn⟩ := hs.mem_iff.mp (isOpen_compl_singleton.mem_nhds ne)
  exact hn (hf n i (hi n)) rfl

end K
end BranchSpace
