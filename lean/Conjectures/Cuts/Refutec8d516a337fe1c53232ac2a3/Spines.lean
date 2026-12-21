import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Charts

/- SPDX-License-Identifier: Apache-2.0

The principal ordered family at a vertex. At a limit of successive blocks
only the distinguished point of the new block can be approached from below.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

section Limits
variable {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {s : Set X} {t : Set Y} {f : X → Y}

omit [TopologicalSpace X] in
theorem tendsto_map_lim [CompactSpace Y] (f : X → Y) (F : Ultrafilter X) :
    Tendsto f (F : Filter X) (𝓝 (F.map f).lim) := by
  rw [Tendsto,← Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

theorem cont_joint [CompactSpace Y]
    (h : ∀ (z : X), z ∈ s → ∀ (F : Ultrafilter X), (F : Filter X) ≤ 𝓝 z →
      s ∈ (F : Filter X) → ∀ w, Tendsto f (F : Filter X) (𝓝 w) → w = f z) :
    ContinuousOn f s := by
  intro z hz
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro F hF
  have g := tendsto_map_lim f F
  rwa [← h z hz F (hF.trans nhdsWithin_le_nhds) (hF self_mem_nhdsWithin) _ g]

theorem clopen_limit {l : Filter A} {g : A → X} (h : IsClopen s)
    (hg : Tendsto g l (𝓝 x)) :
    ∀ᶠ i in l, g i ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · exact (hg.eventually_mem (h.2.mem_nhds hx)).mono fun _ hi => iff_of_true hi hx
  exact (hg.eventually_mem (h.1.isOpen_compl.mem_nhds hx)).mono
    fun _ hi => iff_of_false hi hx

theorem same_clopen_limit {l : Filter A} [l.NeBot] {g : A → X} {k : A → Y}
    (hs : IsClopen s) (ht : IsClopen t) (hg : Tendsto g l (𝓝 x))
    (hk : Tendsto k l (𝓝 y)) (e : ∀ᶠ i in l, g i ∈ s ↔ k i ∈ t) : x ∈ s ↔ y ∈ t := by
  obtain ⟨_,h₁,h₂,h₃⟩ := ((clopen_limit hs hg).and ((clopen_limit ht hk).and e)).exists
  exact h₁.symm.trans (h₃.trans h₂)

theorem limit_val [T2Space Y] {l : Filter X} [l.NeBot]
    (h : ContinuousOn f s) (hx : x ∈ s)
    (g : l ≤ 𝓝 x) (k : Tendsto f l (𝓝 y)) (m : s ∈ l) :
    y = f x :=
  tendsto_nhds_unique k ((h x hx).mono_left
    (le_inf g (Filter.le_principal_iff.mpr m)))

end Limits

namespace K

structure Spine (x : K) where
  block : J → Set K
  chart : ∀ i, Chart K (block i)
  cut : J → Set K
  clopen : ∀ i, IsClopen (cut i)
  index : ∀ i j z, z ∈ block i → (z ∈ cut j ↔ i ≤ j)
  out : ∀ j, x ∉ cut j
  inner : ∀ i z, z ∈ block i → z ≠ chart i base → block i ∈ 𝓝 z

namespace Spine

variable {x y z w : K} (a : Spine x) (b : Spine y)

def support := insert x (⋃ i, a.block i)

theorem mem : x ∈ a.support := mem_insert _ _

theorem block_out (i : J) : x ∉ a.block i :=
  fun hz => a.out i ((a.index i i _ hz).mpr le_rfl)

theorem within (i : J) : a.block i ⊆ a.support :=
  fun _ hz => Or.inr (mem_iUnion.mpr ⟨i,hz⟩)

theorem unique {i j : J} {z : K} (hi : z ∈ a.block i) (hj : z ∈ a.block j) : i = j :=
  le_antisymm ((a.index i j _ hi).mp ((a.index j j _ hj).mpr le_rfl))
    ((a.index j i _ hj).mp ((a.index i i _ hi).mpr le_rfl))

theorem cases_on {z : K} (hz : z ∈ a.support) : z = x ∨ ∃ i, z ∈ a.block i :=
  hz.imp_right mem_iUnion.mp

theorem split : Split a.support {x} a.block :=
  ⟨singleton_subset_iff.mpr a.mem,a.within,by rintro _ rfl; exact a.block_out,
    fun _ => a.cases_on,fun _ _ _ => a.unique⟩

theorem same_index {i : J} (hw : w ∈ b.support) (hz : z ∈ a.block i)
    (h : ∀ j, z ∈ a.cut j ↔ w ∈ b.cut j) : w ∈ b.block i := by
  rcases b.cases_on hw with rfl|⟨j,hj⟩
  · exact (b.out i ((h i).mp ((a.index i i _ hz).mpr le_rfl))).elim
  have e : i = j := le_antisymm
    ((a.index i j _ hz).mp ((h j).mpr ((b.index j j _ hj).mpr le_rfl)))
    ((b.index j i _ hj).mp ((h i).mp ((a.index i i _ hz).mpr le_rfl)))
  exact e.symm ▸ hj

theorem same_top (hw : w ∈ b.support) (h : ∀ j, x ∈ a.cut j ↔ w ∈ b.cut j) :
    w = y := by
  rcases b.cases_on hw with rfl|⟨i,hi⟩
  · rfl
  exact (a.out i ((h i).mpr ((b.index i i _ hi).mpr le_rfl))).elim

def branchIso (i : J) : IsoOn (a.block i) (b.block i) :=
  IsoOn.via (a.chart i) (b.chart i)

theorem branch_base (i : J) :
    a.branchIso b i (a.chart i base) = b.chart i base :=
  congrArg (b.chart i).val ((a.chart i).back_apply _)


theorem match_cont (hc : IsClosed b.support) {f : K → K} (e : f x = y)
    (h : ∀ i, EqOn f (a.branchIso b i) (a.block i))
    (g : BijOn f a.support b.support) : ContinuousOn f a.support := by
  have bi (i : J) : BijOn f (a.block i) (b.block i) := (a.branchIso b i).bij.congr (h i).symm
  have cb (i : J) : ContinuousOn f (a.block i) := (a.branchIso b i).cont.congr (h i)
  have eq (z : K) (hz : z ∈ a.support) (i : J) : z ∈ a.cut i ↔ f z ∈ b.cut i := by
    rcases a.cases_on hz with rfl|⟨j,hj⟩
    · rw [e]
      exact iff_of_false (a.out i) (b.out i)
    exact (a.index j i _ hj).trans (b.index j i _ ((bi j).mapsTo hj)).symm
  refine cont_joint fun z hz F hF hs w hw => ?_
  have tm : Tendsto id (F : Filter K) (𝓝 z) := tendsto_id.mono_right hF
  have h' : ∀ᶠ v in (F : Filter K), v ∈ a.support := hs
  have hcut (i : J) : z ∈ a.cut i ↔ w ∈ b.cut i :=
    same_clopen_limit (a.clopen _) (b.clopen _) tm hw (h'.mono fun v hv => eq _ hv i)
  have hwb := hc.mem_of_tendsto hw (h'.mono fun _ hv => g.mapsTo hv)
  rcases a.cases_on hz with rfl|⟨i,hz⟩
  · rw [e]
    exact a.same_top b hwb hcut
  have hi := a.same_index b hwb hz hcut
  by_cases m : a.block i ∈ (F : Filter K)
  · exact limit_val (cb i) hz hF hw m
  have ez : z = a.chart i base := by_contra fun n => m (hF (a.inner _ _ hz n))
  have ew : w = b.chart i base := by
    by_contra n
    apply m
    filter_upwards [hs,hw.eventually_mem (b.inner _ _ hi n)] with v hv hv'
    obtain ⟨u,hu,he⟩ := (bi i).surjOn hv'
    exact g.injOn (a.within _ hu) hv he ▸ hu
  rw [h i hz,ez,ew,branch_base]

theorem compare (hc : IsClosed b.support) :
    ∃ f : IsoOn a.support b.support, f x = y := by
  obtain ⟨f,h,k⟩ := split_exists a.split (fun _ => y) (fun i => (a.branchIso b i).val)
  have e : f x = y := h rfl
  have hf : BijOn f {x} {y} := by
    rw [← e]
    exact bijOn_singleton.mpr rfl
  have hg := split_bij a.split b.split hf (fun i => (a.branchIso b i).bij.congr (k i).symm)
  exact ⟨⟨f,a.match_cont b hc e k hg,hg⟩,e⟩

end Spine


variable {x y z u v : K} {S T : Set K} {i j : O}

theorem level_nhds (h : Through u x) (e : u.len < x.len ∨ x.endLab ≠ 0) :
    Level u ∈ 𝓝 x := by
  rcases h.1.eq_or_lt with he|he
  · have hn := e.resolve_left he.not_lt
    have hh : read u x ≠ 0 := by rwa [read_at h,he]
    have ho := (read_cont u).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hh)
    refine mem_of_superset ho fun z hz => ?_
    by_contra g
    exact hz (read_none g)
  · have a := exact_cap (exact_head x he)
    have g := (clopen_cap _ _).2.mem_nhds a
    exact mem_of_superset g fun z hz => (h.earlier (through_head x he.le) le_rfl).trans hz.1

theorem level_inner (h : Through u x) (e : u.endLab = 0) (n : x ≠ u) : Level u ∈ 𝓝 x :=
  level_nhds h (h.1.lt_or_eq.imp_right fun l g => n (h.same l (g.trans e.symm)))

def startSpine (x : K) (h : ¬Long x.len) : Spine x where
  block := fun j => x.Exact (.inr j)
  chart := fun j => childChart x (.inr j) (legal_ray h j)
  cut := fun j => x.Cap (.inr j)
  clopen := fun _ => clopen_cap _ _
  index := by
    intro i j z hz
    constructor
    · intro g
      have a := g.2.2.2
      rw [hz.2.2] at a
      exact a
    · intro g
      exact ⟨hz.1,hz.2.1, by rw [hz.2.2]; exact ⟨rfl,g⟩⟩
  out := fun _ e => (lt_irrefl _) e.2.1
  inner := by
    intro i z hz n
    let g := legal_ray h i
    rw [childChart_base] at n
    exact mem_of_superset (level_inner ((child_through g).mpr hz) (child_end g) n)
      fun _ a => (child_through g).mp a

theorem small_down {i : O} (hi : i < W) : Countable (Iio i) := by
  rw [← Cardinal.mk_le_aleph0_iff,Ordinal.cardinalMk_Iio,Cardinal.lift_le_aleph0]
  exact belowW.mp hi

theorem small_init (i : J) : Countable (Iio i) := by
  let := small_down (mem_Iio.mp i.property)
  let f : Iio i → Iio i.val := fun j => ⟨j.val.val,j.property⟩
  exact (show Injective f from fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun t : Iio i.val => t.val) e))).countable

theorem cofinal_short {a : O} (h : ¬Long a) :
    ∃ s : Set (Iio a), s.Countable ∧ IsCofinal s := by
  obtain ⟨s,hs,hc⟩ := Order.exists_cof_eq (Iio a)
  refine ⟨s,?_,hs⟩
  rw [← countable_coe_iff,← Cardinal.mk_le_aleph0_iff,hc,Ordinal.cof_Iio,
    ← Ordinal.lift_cof,Cardinal.lift_le_aleph0]
  exact le_of_not_gt h

theorem cofinal_long {a : O} (h : Long a) (ha : a < topO) :
    ∃ f : J → O, StrictMono f ∧ (∀ i, f i < a) ∧ ∀ j < a, ∃ i, j ≤ f i := by
  obtain ⟨s,hs,hc⟩ := Ordinal.exists_ord_cof_eq (Iio a)
  have he : typeLT J = typeLT s := by
    rw [hc,Ordinal.cof_Iio,← Ordinal.lift_cof,h.eq ha,← Cardinal.lift_ord,ord_aleph]
    exact Ordinal.type_lt_Iio _
  let e : J ≃o s := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp he).some
  refine ⟨fun i => (e i).val.val, fun i j hij => e.strictMono hij,
    fun i => (e i).val.property,fun j hj => ?_⟩
  obtain ⟨v,hv,hjv⟩ := hs ⟨j,hj⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
  exact ⟨i,by dsimp only; rw [hi];exact hjv⟩

def CountTests (S : Set K) : Prop :=
  ∃ A : Set (Set K), A.Countable ∧ (∀ U ∈ A, IsClopen U) ∧
    ∀ z, z ∈ S ↔ ∀ U ∈ A, z ∈ U

theorem CountTests.single (h : IsClopen S) : CountTests S :=
  ⟨{S},countable_singleton _,by rintro _ rfl; exact h,by simp⟩

theorem CountTests.inter (h : CountTests S) (g : CountTests T) : CountTests (S ∩ T) := by
  obtain ⟨A,ha,hac,hA⟩ := h
  obtain ⟨B,hb,hbc,hB⟩ := g
  refine ⟨A ∪ B,ha.union hb,fun U h => h.elim (hac U) (hbc U),fun z => ?_⟩
  rw [mem_inter_iff,hA,hB]
  exact ⟨fun e U h => h.elim (e.1 _) (e.2 _),
    fun e => ⟨fun U h => e U (Or.inl h),fun U h => e U (Or.inr h)⟩⟩

theorem CountTests.all {I : Type*} [Countable I] {f : I → Set K}
    (h : ∀ i, CountTests (f i)) : CountTests (⋂ i, f i) := by
  choose A ha hc he using h
  refine ⟨⋃ i, A i,countable_iUnion ha,?_,?_⟩
  · intro U hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact hc i _ hi
  intro z
  rw [mem_iInter]
  refine ⟨fun h U hu => ?_, fun h i => (he i _).mpr fun U hu =>
    h _ (mem_iUnion.mpr ⟨i,hu⟩)⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  exact (he i z).mp (h i) U hi

theorem CountTests.seq (h : CountTests S) :
    ∃ A : ℕ → Set K, (∀ i, IsClopen (A i)) ∧ ∀ z, z ∈ S ↔ ∀ i, z ∈ A i := by
  obtain ⟨a,hc,ho,he⟩ := h
  obtain ⟨A,ha⟩ := (hc.insert Set.univ).exists_eq_range (insert_nonempty _ _)
  refine ⟨A,fun i => ?_,fun z => ?_⟩
  · have h : A i ∈ insert Set.univ a := ha.symm ▸ mem_range_self i
    rcases h with e|h
    · rw [show A i = _ from e]
      exact isClopen_univ
    exact ho _ h
  have h (z : K) : (∀ i, z ∈ A i) ↔ ∀ U ∈ range A, z ∈ U := by simp
  rw [he,h,← ha]
  simp

theorem count_exact (u : K) (d : D) : CountTests (Exact u d) := by
  cases d with
  | inl n => exact CountTests.single (clopen_ord u n)
  | inr i =>
    let := small_init i
    let A := fun j : Iio i => (Cap u (.inr j.val))ᶜ
    have e : Exact u (.inr i) = Cap u (.inr i) ∩ ⋂ j, A j := by
      ext x
      constructor
      · intro h
        refine ⟨exact_cap h,mem_iInter.mpr fun j hj => ?_⟩
        have g := hj.2.2.2
        rw [h.2.2] at g
        exact (mem_Iio.mp j.property).not_ge g
      · rintro ⟨h,hx⟩
        have g := h.2.2.2
        apply cap_eq_exact h
        cases he : (x.w u.len).2 with
        | inl n => simp [he,Fits] at g
        | inr j =>
          rw [he] at g
          apply le_of_not_gt
          intro l
          exact mem_iInter.mp hx ⟨j,l⟩ ⟨h.1,h.2.1,h.2.2.1,by rw [he];exact fits_self _⟩
    rw [e]
    exact (CountTests.single (clopen_cap _ _)).inter (CountTests.all fun j =>
      CountTests.single (clopen_cap _ _).compl)


theorem count_level (h : ¬Long x.len) : CountTests x.Level := by
  obtain ⟨s,hc,hs⟩ := cofinal_short h
  let := hc.to_subtype
  have e : x.Level = ⋂ i : s, x.tracks i.val.val := by
    ext y
    constructor
    · intro g
      exact mem_iInter.mpr fun i =>
        ⟨(mem_Iio.mp i.val.property).trans_le g.1,
          fun _ hj => g.2 _ (hj.trans_lt i.val.property)⟩
    · intro g
      have hg (j : O) (hj : j < x.len) : y ∈ x.tracks j := by
        obtain ⟨k,hk,h⟩ := hs ⟨j,hj⟩
        exact tracks_earlier (mem_iInter.mp g ⟨k,hk⟩) h
      exact ⟨le_of_not_gt fun l => lt_irrefl _ (hg _ l).1,fun _ l => (hg _ l).2 _ le_rfl⟩
  rw [e]
  refine CountTests.all fun i => ?_
  rw [tracks_exact x (mem_Iio.mp i.val.property)]
  exact count_exact _ _

def Labeled (x : K) := {z | Through x z ∧ (z.w x.len).1 = x.endLab}

theorem count_labeled (h : ¬Long x.len) : CountTests x.Labeled := by
  have e : x.Labeled = x.Level ∩ ⋂ n, x.bit n (x.endLab n) := by
    ext y
    exact ⟨fun g => ⟨g.1,mem_iInter.mpr fun n => congrFun ((read_at g.1).trans g.2) n⟩,
      fun g => ⟨g.1,(read_at g.1).symm.trans (funext (mem_iInter.mp g.2))⟩⟩
  rw [e]
  exact (count_level h).inter (CountTests.all fun _ => CountTests.single (clopen_bit _ _ _))


theorem labeled_eq (h : ¬Long x.len) {z : K} :
    z ∈ x.Labeled ↔ z ∈ (x.startSpine h).support ∨ ∃ n, z ∈ x.Wings n := by
  constructor
  · rintro ⟨a,b⟩
    rcases a.1.eq_or_lt with e|e
    · have ez : z.endLab = x.endLab := by rwa [endLab,← e]
      rw [a.same e ez]
      exact Or.inl (Spine.mem _)
    have g : z ∈ Exact x (z.w x.len).2 := ⟨a,e,Prod.ext b rfl⟩
    cases k : (z.w x.len).2 with
    | inl n => rw [k] at g; exact Or.inr ⟨n,g⟩
    | inr i =>
      rw [k] at g
      exact Or.inl ((x.startSpine h).within i g)
  rintro (g|⟨n,g⟩)
  · rcases (x.startSpine h).cases_on g with rfl|⟨i,hi⟩
    · exact ⟨self _,rfl⟩
    exact ⟨hi.1,by rw [hi.2.2]⟩
  exact ⟨g.1,by rw [g.2.2]⟩

theorem outside_ord (h : ¬Long x.len) (hz : z ∈ (x.startSpine h).support) (n : ℕ) :
    z ∉ x.Wings n := by
  rcases (x.startSpine h).cases_on hz with rfl|⟨i,hi⟩
  · exact exact_out _
  intro g
  have e := exact_unique (show z ∈ Exact x (.inr i) from hi) g
  contradiction

theorem support_nhds (a : Spine x) (h : ∀ i, a.cut i ⊆ a.support)
    (hz : z ∈ a.support) (ne : z ≠ x) : a.support ∈ 𝓝 z := by
  obtain ⟨i,hi⟩ := (a.cases_on hz).resolve_left ne
  exact mem_of_superset ((a.clopen i).2.mem_nhds ((a.index i i z hi).mpr le_rfl)) (h i)

theorem start_nhds (h : ¬Long x.len) (hz : z ∈ (x.startSpine h).support)
    (ne : z ≠ x) : (x.startSpine h).support ∈ 𝓝 z := by
  apply support_nhds _ _ hz ne
  intro i w hw
  let g : w ∈ Cap x (.inr i) := hw
  have a : w ∈ x.Labeled := ⟨g.1,g.2.2.1⟩
  apply ((labeled_eq h).mp a).resolve_right
  rintro ⟨n,hn⟩
  have e := g.2.2.2
  rw [hn.2.2] at e
  exact e


theorem shrinks_complement {a : ℕ → Set K} (hc : ∀ i, IsClopen (a i))
    (hd : ∀ ⦃i j z⦄, z ∈ a i → z ∈ a j → i = j)
    (hi : ∀ z ∈ outside a, z ≠ x → outside a ∈ 𝓝 z) : Shrinks x a := by
  intro U hu
  let T := (interior U ∪ interior (outside a))ᶜ
  have ht : IsCompact T := (isOpen_interior.union isOpen_interior).isClosed_compl.isCompact
  have h : T ⊆ ⋃ i, a i := by
    intro z hz
    by_contra g
    have he : z ∈ outside a := fun i h => g (mem_iUnion.mpr ⟨_,h⟩)
    by_cases ne : z = x
    · subst z
      exact hz (Or.inl (mem_interior_iff_mem_nhds.mpr hu))
    exact hz (Or.inr (mem_interior_iff_mem_nhds.mpr (hi _ he ne)))
  obtain ⟨s,hs⟩ := ht.elim_finite_subcover _ (fun i => (hc i).2) h
  apply eventually_cofinite.mpr
  refine s.finite_toSet.subset ?_
  intro i he
  obtain ⟨z,hz,hz'⟩ := not_subset.mp he
  have hzt : z ∈ T := fun h => h.elim (fun e => hz' (interior_subset e))
    (fun e => (show z ∈ outside a from interior_subset e) i hz)
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (hs hzt)
  exact (hd hz hj').symm ▸ hj

def delta (a : ℕ → Set K) (i : ℕ) : Set K :=
  (⋂ j ∈ Finset.range i, a j) ∩ (a i)ᶜ

theorem delta_clopen {a : ℕ → Set K} (h : ∀ i, IsClopen (a i)) (n : ℕ) :
    IsClopen (delta a n) :=
  (isClopen_biInter_finset fun i _ => h i).inter (h n).compl

theorem delta_disjoint {a : ℕ → Set K} {n m : ℕ} (hn : z ∈ delta a n)
    (hm : z ∈ delta a m) : n = m :=
  le_antisymm
    (le_of_not_gt fun g => hm.2 (mem_iInter₂.mp hn.1 _ (Finset.mem_range.mpr g)))
    (le_of_not_gt fun g => hn.2 (mem_iInter₂.mp hm.1 _ (Finset.mem_range.mpr g)))

theorem delta_avoid {a : ℕ → Set K} : z ∈ outside (delta a) ↔ ∀ n, z ∈ a n := by
  refine ⟨fun h n => ?_,fun h i hi => hi.2 (h i)⟩
  by_contra g
  have e : ∃ m, z ∉ a m := ⟨n,g⟩
  exact h (Nat.find e) ⟨mem_iInter₂.mpr fun j hj =>
    not_not.mp (Nat.find_min e (Finset.mem_range.mp hj)), Nat.find_spec e⟩

def WithWings (a : Spine x) : Prop :=
  ∃ B : ℕ → Set K, Islands x B ∧ outside B = a.support ∧ ∀ i, Nonempty (Chart K (B i))

theorem start_with_wings (h : ¬Long x.len) : WithWings (x.startSpine h) := by
  obtain ⟨a,hc,he⟩ := (count_labeled h).seq
  let B := fun n => delta a n ∪ x.Wings n
  have cl (i : ℕ) : IsClopen (B i) := (delta_clopen hc i).union (clopen_ord _ _)
  have hd {i j : ℕ} {z : K} (hi : z ∈ delta a i) (hj : z ∈ x.Wings j) : False :=
    hi.2 ((he _).mp ((labeled_eq h).mpr (Or.inr ⟨_,hj⟩)) _)
  have sp : ∀ ⦃i j z⦄, z ∈ B i → z ∈ B j → i = j := by
    rintro i j z (g|g) (e|e)
    · exact delta_disjoint g e
    · exact (hd g e).elim
    · exact (hd e g).elim
    exact (ord_islands (free_of_short h)).sep g e
  have r : outside B = (x.startSpine h).support := by
    ext z
    constructor
    · intro hz
      have g : z ∈ outside (delta a) := fun i hi => hz i (Or.inl hi)
      exact ((labeled_eq h).mp ((he _).mpr (delta_avoid.mp g))).resolve_right
        fun ⟨i,hi⟩ => hz i (Or.inr hi)
    · intro hz i hi
      exact hi.elim (fun e => e.2 ((he _).mp ((labeled_eq h).mpr (Or.inl hz)) _))
        (outside_ord h hz i)
  have ht : ∀ z ∈ outside B, z ≠ x → outside B ∈ 𝓝 z := by
    rw [r]
    exact fun _ hz => start_nhds h hz
  refine ⟨B,⟨cl,sp,by rw [r]; exact Spine.mem _,shrinks_complement cl sp ht⟩,r,fun i => ?_⟩
  exact chart_of_clopen (cl i) ⟨_,Or.inr (child_exact (x.legal_ord (free_of_short h) i))⟩


def tip (x : K) (i : O) (h : i ≤ x.len) : K :=
  pack i x.w 0 (fun j _ => x.ok j) (fun _ => rfl) (fun j hj => x.valid j (hj.trans_le h))

theorem tip_len (x : K) {i : O} (h : i ≤ x.len) : (tip x i h).len = i := rfl
theorem tip_end (x : K) {i : O} (h : i ≤ x.len) : (tip x i h).endLab = 0 := by
  simp [tip,pack,endLab]
theorem through_tip (x : K) {i : O} (h : i ≤ x.len) : Through (tip x i h) x :=
  ⟨h,fun _ g => (ite_eq_left g).symm⟩

def pin (x : K) (i : O) (h : i < x.len) :=
  Cap (x.headAt i h.le) (x.w i).2

theorem pin_clopen (x : K) {i : O} (h : i < x.len) : IsClopen (x.pin i h) := clopen_cap _ _

theorem pin_self (x : K) {i : O} (h : i < x.len) : x ∈ x.pin i h :=
  exact_cap (exact_head x h)

theorem pin_gt {h : i < x.len} (hz : z ∈ x.pin i h) : i < z.len := hz.2.1

theorem pin_prior {h : i < x.len} (hz : z ∈ x.pin i h) (l : j < i) :
    z.w j = x.w j := (hz.1.2 _ l).trans (head_w _ _ l)

theorem pin_tracks {h : i < x.len} (hz : z ∈ x.pin i h) (l : j < i) :
    z ∈ x.tracks j :=
  ⟨l.trans (pin_gt hz),fun _ h => pin_prior hz (h.trans_lt l)⟩

theorem tracks_pin {h : i < x.len} (hz : z ∈ x.tracks i) : z ∈ x.pin i h := by
  rw [tracks_exact _ h] at hz
  exact exact_cap hz

theorem pin_anti (h : i < x.len) (g : j < x.len) (l : i ≤ j) : x.pin j g ⊆ x.pin i h := by
  rcases l.eq_or_lt with rfl|l
  · exact Subset.refl _
  exact fun _ hz => tracks_pin (pin_tracks hz l)

structure Approach (x : K) where
  step : J → O
  strict : StrictMono step
  below : ∀ i, step i < x.len
  cofinal : ∀ j < x.len, ∃ i, j ≤ step i

namespace Approach

variable (r : Approach x)

def keep (i : J) := x.pin (r.step i) (r.below i)
def before (i : J) := {z | ∀ j < i, z ∈ r.keep j}
def cell (i : J) := r.before i ∩ (r.keep i)ᶜ

theorem clopen (i : J) : IsClopen (r.keep i) := pin_clopen _ _

theorem anti : Antitone r.keep :=
  fun _ _ h => pin_anti _ _ (r.strict.monotone h)

theorem misses {i : J} (h : z ∈ r.cell i) (j : J) :
    z ∈ (r.keep j)ᶜ ↔ i ≤ j := by
  constructor
  · intro g
    exact le_of_not_gt fun l => g (h.1 j l)
  exact fun l g => h.2 (r.anti l g)

theorem reaches : (∀ i, z ∈ r.keep i) ↔ Through x z := by
  constructor
  · intro h
    have hw (i : O) (hi : i < x.len) : z ∈ x.tracks i := by
      obtain ⟨j,hj⟩ := r.cofinal i hi
      obtain ⟨k,hk⟩ := exists_gt j
      exact pin_tracks (h k) (hj.trans_lt (r.strict hk))
    exact ⟨le_of_not_gt fun l => lt_irrefl _ (hw _ l).1,fun _ l => (hw _ l).2 _ le_rfl⟩
  · exact fun h i => through_cap h (pin_self x (r.below i))

theorem outside_cells : z ∈ outside r.cell ↔ Through x z := by
  rw [← r.reaches]
  refine ⟨fun h i => ?_,fun h i hi => hi.2 (h i)⟩
  by_contra g
  let t := {j | z ∉ r.keep j}
  have ht : t.Nonempty := ⟨i,g⟩
  let k := wellFounded_lt.min t ht
  refine h k ⟨fun j hj => ?_,wellFounded_lt.min_mem t ht⟩
  exact by_contra fun n => wellFounded_lt.not_lt_min (s := t) (x := j) n hj

theorem nonempty (i : J) : (r.cell i).Nonempty := by
  let a := tip x (r.step i) (r.below i).le
  have he : Through a x := through_tip _ _
  refine ⟨a,?_,fun g => lt_irrefl _ (pin_gt g)⟩
  intro j hj
  have e : r.step j < a.len := r.strict hj
  exact tracks_pin ⟨e,fun _ h => (he.2 _ (h.trans_lt e)).symm⟩

def height (i : J) := ⨆ j : Iio i, r.step j.val + 1

theorem height_le (i : J) : r.height i ≤ r.step i :=
  Ordinal.iSup_le fun j => Order.succ_le_iff.mpr (r.strict j.property)

theorem height_short (i : J) : ¬Long (r.height i) := by
  have := small_init i
  have h := Ordinal.cof_lift_iSup_add_one_le (fun j : Iio i => r.step j.val)
  rw [← Ordinal.lift_cof] at h
  exact not_lt_of_ge (Cardinal.lift_le_aleph0.mp (h.trans Cardinal.mk_le_aleph0))


def low (i : J) := tip x (r.height i) ((r.height_le i).trans (r.below i).le)

theorem low_len (i : J) : (r.low i).len = r.height i := rfl

theorem before_limit (i : J) (h : ∀ j < i, ∃ k < i, j < k) :
    r.before i = (r.low i).Level := by
  have ht : Through (r.low i) x := through_tip _ _
  ext z
  constructor
  · intro hz
    have g (k : O) (hk : k < (r.low i).len) : z ∈ x.tracks k := by
      obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp (show k < r.height i from hk)
      obtain ⟨l,hli,hl⟩ := h _ j.property
      exact pin_tracks (hz l hli) ((Order.lt_succ_iff.mp hj).trans_lt (r.strict hl))
    exact ⟨le_of_not_gt fun e => lt_irrefl _ (g _ e).1,
      fun k e => ((g k e).2 _ le_rfl).trans (ht.2 _ e)⟩
  · intro hz j hj
    have g : r.step j < (r.low i).len :=
      Order.succ_le_iff.mp (Ordinal.le_iSup (fun l : Iio i => r.step l.val+1) ⟨j,hj⟩)
    exact tracks_pin ⟨g.trans_le hz.1,fun _ l =>
      (hz.2 _ (l.trans_lt g)).trans (ht.2 _ (l.trans_lt g)).symm⟩

theorem cell_chart (i : J) : ∃ e : Chart K (r.cell i),
    ∀ z ∈ r.cell i, z ≠ e base → r.cell i ∈ 𝓝 z := by
  by_cases h : ∀ j < i, ∃ k < i, j < k
  · rw [cell, r.before_limit i h]
    let a := r.low i
    have hg : ¬Long a.len := r.height_short i
    let e := levelChart a hg
    have he : e base = a := graft_base hg (tip_end _ _)
    have no : a ∉ r.keep i := fun g => (r.height_le i).not_gt (pin_gt g)
    have c : IsClopen (e ⁻¹' (r.keep i)ᶜ) := (r.clopen i).compl.preimage e.cont
    obtain ⟨f,hf⟩ := chart_at_base c (show e base ∈ (r.keep i)ᶜ from he.symm ▸ no)
    have eq : e '' (e ⁻¹' (r.keep i)ᶜ) = Level (r.low i) ∩ (r.keep i)ᶜ := by
      rw [image_preimage_eq_inter_range,e.onto,inter_comm]
    refine ⟨(e.comp f).change eq,fun z hz hn => ?_⟩
    have nz : z ≠ a := by
      change z ≠ e (f base) at hn
      rwa [hf,he] at hn
    exact inter_mem (level_inner hz.1 (tip_end _ _) nz) ((r.clopen i).compl.2.mem_nhds hz.2)
  push Not at h
  obtain ⟨j,hj,hm⟩ := h
  have e : r.before i = r.keep j := Set.Subset.antisymm
    (fun _ g => g _ hj) (fun _ g k hk => r.anti (hm k hk) g)
  have c : IsClopen (r.cell i) := by
    rw [cell,e]
    exact (r.clopen _).inter (r.clopen _).compl
  exact ⟨(chart_of_clopen c (r.nonempty i)).some,fun _ hz _ => c.2.mem_nhds hz⟩


def spine : Spine x where
  block := r.cell
  chart := fun i => (r.cell_chart i).choose
  cut := fun i => (r.keep i)ᶜ
  clopen := fun i => (r.clopen i).compl
  index := fun _ _ _ h => r.misses h _
  out := fun i h => h (pin_self x (r.below i))
  inner := fun i => (r.cell_chart i).choose_spec

theorem support : r.spine.support = insert x (x.Level)ᶜ := by
  have h : (⋃ i, r.cell i) = x.Levelᶜ := by
    ext z
    simp only [mem_iUnion,mem_compl_iff,show z ∈ x.Level ↔ z ∈ outside r.cell from
      r.outside_cells.symm, outside,mem_ofPred_eq,not_forall,not_not]
  exact congrArg (insert x) h

theorem support_compl (h : Long x.len) :
    outside x.Wings = r.spine.support := by
  rw [r.support]
  ext z
  constructor
  · intro hz
    by_cases g : Through x z
    · obtain e|e := g.1.eq_or_lt
      · have hl : Long z.len := e ▸ h
        exact Or.inl (g.same e ((z.lab_long hl).trans (x.lab_long h).symm))
      obtain ⟨n,hn⟩ := (z.ok x.len h).2
      exact (hz n ⟨g,e,Prod.ext ((z.ok _ h).1.trans (x.lab_long h).symm) hn⟩).elim
    exact Or.inr g
  rintro (rfl|g) i hi
  · exact exact_out _ hi
  exact g hi.1

theorem free_wings (h : Long x.len) (g : x.free) : WithWings r.spine :=
  ⟨x.Wings,ord_islands g,r.support_compl h,fun i => ⟨wing x g i⟩⟩

theorem terminal (h : Long x.len) (g : ¬x.free) : r.spine.support = Set.univ := by
  rw [← r.support_compl h]
  exact eq_univ_of_forall fun z i hi => g (legal_exact hi).1

end Approach


theorem shape (x : K) : ∃ s : Spine x, WithWings s ∨ s.support = Set.univ := by
  by_cases h : Long x.len
  · obtain ⟨f,hf,g,hg⟩ := cofinal_long h x.bound
    let r : Approach x := ⟨f,hf,g,hg⟩
    exact ⟨r.spine,(Classical.em x.free).imp (r.free_wings h) (r.terminal h)⟩
  exact ⟨_,Or.inl (start_with_wings h)⟩

theorem closed_outside {I : Type*} {B : I → Set K} (h : Islands x B) : IsClosed (outside B) := by
  rw [outside,ofPred_forall]
  exact isClosed_iInter fun i => (h.clopen i).2.isClosed_compl

theorem WithWings.closed {a : Spine x} (h : WithWings a) : IsClosed a.support := by
  obtain ⟨_,hs,e,_⟩ := h
  exact e ▸ closed_outside hs

theorem compare_wings {a : Spine x} {b : Spine y} (ha : WithWings a) (hb : WithWings b) :
    ∃ e : K ≃ₜ K, e x = y := by
  obtain ⟨p,hp⟩ := a.compare b hb.closed
  obtain ⟨A,hA,ea,ca⟩ := ha
  obtain ⟨B,hB,eb,cb⟩ := hb
  let f := p.change ((univ_inter _).trans ea).symm ((univ_inter _).trans eb).symm
  let w (i : ℕ) := IsoOn.via (ca i).some (cb i).some
  obtain ⟨e,he,_⟩ := hA.glue hB (mem_univ _) (fun _ => subset_univ _)
    (fun _ => subset_univ _) f hp w
  exact ⟨e.toHomeo,(he ⟨mem_univ _,hA.out⟩).trans hp⟩

theorem compare_plain {a : Spine x} {b : Spine y} (ha : a.support = Set.univ)
    (hb : b.support = Set.univ) : ∃ e : K ≃ₜ K, e x = y := by
  obtain ⟨f,hf⟩ := a.compare b (by rw [hb];exact isClosed_univ)
  exact ⟨(f.change ha hb).toHomeo,hf⟩

structure Removal (x y : K) where
  part : ℕ → Set K
  iso : IsoOn (outside part) (Set.univ : Set K)
  send : iso x = y
  small : Islands x part
  chart : ∀ i, Chart K (part i)

theorem removal {a : Spine x} {b : Spine y} (ha : WithWings a)
    (hb : b.support = Set.univ) : Nonempty (Removal x y) := by
  obtain ⟨f,hf⟩ := a.compare b (by rw [hb];exact isClosed_univ)
  obtain ⟨A,hA,ea,ca⟩ := ha
  exact ⟨⟨A,f.change ea.symm hb,hf,hA,fun i => (ca i).some⟩⟩

theorem comparison (x y : K) :
    (∃ f : K ≃ₜ K, f x = y) ∨ Nonempty (Removal x y) ∨ Nonempty (Removal y x) := by
  obtain ⟨a,ha|ha⟩ := shape x <;> obtain ⟨b,hb|hb⟩ := shape y
  · exact Or.inl (compare_wings ha hb)
  · exact Or.inr (Or.inl (removal ha hb))
  · exact Or.inr (Or.inr (removal hb ha))
  exact Or.inl (compare_plain ha hb)

end K
end BranchSpace

