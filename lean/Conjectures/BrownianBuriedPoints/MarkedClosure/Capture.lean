import Conjectures.BrownianBuriedPoints.MarkedClosure.Planar

-- SPDX-License-Identifier: Apache-2.0

section
/-!
# Countable ranks for compact subsets of a union of closed patches

A step removes all open pieces covered by finitely many patches.
A countable limit takes intersections. Stages are compared by inclusion
of their remainders uniformly in the closed set and the patch sequence.
-/
open Set Filter Topology TopologicalSpace MeasureTheory
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel

abbrev Patches := ℕ → Set ℂ

inductive Tier where
  | start
  | step : Tier → Tier
  | limit : (ℕ → Tier) → Tier

namespace Tier

variable {P : Patches} {K L U : Set ℂ}

def group (P : Patches) (s : Finset ℕ) := ⋃ i ∈ s, P i

lemma group_subset {s t : Finset ℕ} (h : s ⊆ t) : group P s ⊆ group P t := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨i,h hi,hz⟩

def peel (P : Patches) (K : Set ℂ) : Set ℂ :=
  {x ∈ K | ∀ i : Base, x ∈ cell i → ∀ s, ¬ K ∩ cell i ⊆ group P s}

theorem peel_local (ho : IsOpen U) (hs : K ∩ U ⊆ L) : peel P K ∩ U ⊆ peel P L := by
  rintro x ⟨⟨hx,h⟩,hu⟩
  refine ⟨hs ⟨hx,hu⟩,?_⟩
  intro i hi s hsub
  obtain ⟨j,hj,hj'⟩ := refine_cell (ho.inter (cell_open i)) (show x ∈ U ∩ cell i from ⟨hu,hi⟩)
  exact h j hj s (fun _ hz => hsub ⟨hs ⟨hz.1,(hj' hz.2).1⟩,(hj' hz.2).2⟩)

lemma peel_mono (hs : K ⊆ L) : peel P K ⊆ peel P L :=
  fun z hz => peel_local isOpen_univ (inter_subset_left.trans hs) ⟨hz,mem_univ z⟩

lemma peel_single (i : ℕ) (hs : K ⊆ P i) : peel P K = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨j,hj,_⟩ := refine_cell isOpen_univ (mem_univ x)
  exact hx.2 j hj {i} (fun _ h => mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,hs h.1⟩)

lemma peel_repr (P : Patches) (K : Set ℂ) (hk : IsClosed K) :
    peel P K = {x | ∀ i : Base, x ∈ cell i → ∀ s, ¬ K ∩ cell i ⊆ group P s} := by
  refine Set.ext fun x => ⟨fun hx => hx.2,fun h => ⟨?_,h⟩⟩
  by_contra hn
  obtain ⟨i,hi,hs⟩ := refine_cell hk.isOpen_compl (show x ∈ Kᶜ from hn)
  exact h i hi ∅ (fun _ h' => (hs h'.2 h'.1).elim)

lemma peel_closed (P : Patches) (hk : IsClosed K) : IsClosed (peel P K) := by
  rw [peel_repr P K hk]
  let A := fun (i : Base) => { _q : Unit | ∀ s, ¬ K ∩ cell i ⊆ group P s}
  exact closed_outside A ()

lemma peel_union (P : Patches) (hk : IsClosed K) (hl : IsClosed L) :
    peel P (K ∪ L) ⊆ peel P K ∪ peel P L := by
  intro x hx
  by_contra h
  rw [peel_repr P K hk,peel_repr P L hl,mem_union,not_or] at h
  obtain ⟨h1,h2⟩ := h
  simp only [mem_ofPred_eq] at h1 h2
  push Not at h1 h2
  obtain ⟨i,hi,s,hs⟩ := h1
  obtain ⟨j,hj,t,ht⟩ := h2
  obtain ⟨k,hk',hs'⟩ := refine_cell ((cell_open i).inter (cell_open j))
    (show x ∈ cell i ∩ cell j from ⟨hi,hj⟩)
  apply hx.2 k hk' (s ∪ t)
  rintro z ⟨hz|hz,hz'⟩
  · exact group_subset Finset.subset_union_left (hs ⟨hz,(hs' hz').1⟩)
  · exact group_subset Finset.subset_union_right (ht ⟨hz,(hs' hz').2⟩)

theorem peel_cover (hk : IsCompact K) (he : peel P K = ∅) :
    ∃ s : Finset ℕ, K ⊆ group P s := by
  classical
  have he' (x : K) : ∃ i : Base, x.val ∈ cell i ∧ ∃ s, K ∩ cell i ⊆ group P s := by
    by_contra! h
    have hh : x.val ∈ peel P K := ⟨x.property,h⟩
    rw [he] at hh
    exact hh
  choose i hi s hs using he'
  have hc : K ⊆ ⋃ x : K, cell (i x) := fun _ hx => mem_iUnion.mpr ⟨⟨_,hx⟩,hi ⟨_,hx⟩⟩
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover _ (fun x : K => cell_open (i x)) hc
  refine ⟨t.biUnion s,?_⟩
  intro y hy
  obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (ht hy)
  exact group_subset (fun _ h => Finset.mem_biUnion.mpr ⟨x,hx,h⟩) (hs x ⟨hy,hx'⟩)

/-- We allow arbitrary countable meets. All remainders of the same set
form a chain, so this gives the usual countable limit operation. -/
def rest : Tier → Patches → Set ℂ → Set ℂ
  | start, _, K => K
  | step a, P, K => peel P (rest a P K)
  | limit f, P, K => ⋂ n, rest (f n) P K

def Low (a : Tier) (P : Patches) (K : Set ℂ) := a.rest P K = ∅

variable (a : Tier)

lemma sub : a.rest P K ⊆ K := by
  induction a with
  | start => exact Subset.rfl
  | step _ ih => exact fun _ hx => ih hx.1
  | limit f ih => exact (iInter_subset (fun n => (f n).rest P K) 0).trans (ih 0)

lemma closed (hk : IsClosed K) : IsClosed (a.rest P K) := by
  induction a with
  | start => exact hk
  | step _ ih => exact peel_closed _ ih
  | limit _ ih => exact isClosed_iInter ih

lemma compact (hk : IsCompact K) : IsCompact (a.rest P K) :=
  hk.of_isClosed_subset (a.closed hk.isClosed) a.sub

lemma localize (ho : IsOpen U) (hs : K ∩ U ⊆ L) :
    a.rest P K ∩ U ⊆ a.rest P L := by
  induction a with
  | start => exact hs
  | step _ ih => exact peel_local ho ih
  | limit f ih =>
    rw [rest,rest]
    exact fun _ h => mem_iInter.mpr fun n => ih n ⟨mem_iInter.mp h.1 n,h.2⟩

lemma mono (h : K ⊆ L) : a.rest P K ⊆ a.rest P L :=
  fun x hx => a.localize isOpen_univ (inter_subset_left.trans h) ⟨hx,mem_univ x⟩

def Before (a b : Tier) : Prop := ∀ (P : Patches) (K : Set ℂ), b.rest P K ⊆ a.rest P K

lemma total (b : Tier) : Before a b ∨ Before b a := by
  induction a generalizing b with
  | start => exact Or.inl fun _ _ => b.sub
  | limit f ih =>
    by_cases h : ∀ n, Before (f n) b
    · exact Or.inl fun P K => subset_iInter fun n => h n P K
    push Not at h
    obtain ⟨n,hn⟩ := h
    exact Or.inr fun P K => (iInter_subset (fun j => (f j).rest P K) n).trans
      ((ih n b).resolve_left hn P K)
  | step c ih =>
    induction b with
    | start => exact Or.inr fun _ _ => (step c).sub
    | step d _ =>
      rcases ih d with h|h
      · exact Or.inl fun P K => peel_mono (h P K)
      exact Or.inr fun P K => peel_mono (h P K)
    | limit f hi =>
      by_cases h : ∀ n, Before (f n) (step c)
      · exact Or.inr fun P K => subset_iInter fun n => h n P K
      push Not at h
      obtain ⟨n,hn⟩ := h
      exact Or.inl fun P K => (iInter_subset (fun j => (f j).rest P K) n).trans
        ((hi n).resolve_right hn P K)

lemma union (P : Patches) (hk : IsClosed K) (hl : IsClosed L) :
    a.rest P (K ∪ L) ⊆ a.rest P K ∪ a.rest P L := by
  induction a with
  | start => exact Subset.rfl
  | step c ih => exact (peel_mono ih).trans (peel_union P (c.closed hk) (c.closed hl))
  | limit f ih =>
    rw [rest,rest,rest]
    intro x hx
    by_contra hn
    obtain ⟨h1,h2⟩ := not_or.mp hn
    obtain ⟨i,hi⟩ := not_forall.mp (mt mem_iInter.mpr h1)
    obtain ⟨j,hj⟩ := not_forall.mp (mt mem_iInter.mpr h2)
    rcases (f i).total (f j) with h|h
    · exact hj ((ih j (mem_iInter.mp hx j)).resolve_left fun e => hi (h P K e))
    exact hi ((ih i (mem_iInter.mp hx i)).resolve_right fun e => hj (h P L e))

def after : Tier → Tier → Tier
  | start, b => b
  | step c, b => step (after c b)
  | limit f, b => limit (fun n => after (f n) b)

lemma rest_after (b : Tier) (P : Patches) (K : Set ℂ) :
    (a.after b).rest P K = a.rest P (b.rest P K) := by
  induction a with
  | start => rfl
  | step c ih => rw [after,rest,rest,ih]
  | limit f ih => simp only [after,rest,ih]

variable {a b : Tier}

lemma Before.refl (a : Tier) : Before a a := fun _ _ => Subset.rfl

lemma Before.trans {c : Tier} (h : Before a b) (k : Before b c) : Before a c :=
  fun P K => (k P K).trans (h P K)

lemma Before.step (a : Tier) : Before a a.step :=
  fun _ _ _ hx => hx.1

lemma Before.limit (f : ℕ → Tier) (n : ℕ) : Before (f n) (Tier.limit f) :=
  fun P K => iInter_subset (fun i => (f i).rest P K) n

lemma Before.after (b a : Tier) : Before a (b.after a) := by
  intro P K
  rw [rest_after]
  exact b.sub

lemma upper {ι : Type*} [Countable ι] (f : ι → Tier) :
    ∃ a, ∀ i, Before (f i) a := by
  obtain ⟨g,hg⟩ := ((Set.countable_range f).insert start).exists_eq_range ⟨start,mem_insert _ _⟩
  refine ⟨limit g,?_⟩
  intro i
  have hi : f i ∈ range g := hg ▸ mem_insert_of_mem _ (mem_range_self i)
  obtain ⟨n,hn⟩ := hi
  rw [← hn]
  exact Before.limit _ _

lemma Low.up (h : Low a P K) (h' : Before a b) : Low b P K :=
  eq_empty_of_subset_empty ((h' P K).trans h.le)

lemma Low.subset (h : Low a P K) (hs : L ⊆ K) : Low a P L :=
  eq_empty_of_subset_empty ((a.mono hs).trans h.le)

lemma Low.union (h : Low a P K) (h' : Low a P L) (hk : IsClosed K) (hl : IsClosed L) :
    Low a P (K ∪ L) :=
  eq_empty_of_subset_empty ((a.union P hk hl).trans (union_subset h.le h'.le))

lemma Low.local (h : Low a P L) (ho : IsOpen U) (hs : K ∩ U ⊆ L) :
    Disjoint (a.rest P K) U :=
  disjoint_iff_inter_eq_empty.mpr (eq_empty_of_subset_empty ((a.localize ho hs).trans h.le))

lemma Low.empty (a : Tier) (P : Patches) : Low a P ∅ := eq_empty_of_subset_empty a.sub

lemma Low.of_patch (h : Before start.step a) (i : ℕ) (hs : K ⊆ P i) :
    Low a P K :=
  Low.up (show Low start.step P K from peel_single i hs) h

lemma Low.at_limit {f : ℕ → Tier} (h : Low (limit f) P K) (hk : IsCompact K) :
    ∃ n, Low (f n) P K := by
  by_contra! he
  let M n := (f n).rest P K
  have hd : Directed (· ⊇ ·) M := by
    intro i j
    rcases (f i).total (f j) with hi|hi
    · exact ⟨j,hi P K,Subset.rfl⟩
    exact ⟨i,Subset.rfl,hi P K⟩
  have hm (n) : IsCompact (M n) := (f n).compact hk
  exact (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed M hd
    (fun i => nonempty_iff_ne_empty.mpr (he i)) hm (fun n => (hm n).isClosed)).ne_empty h

def realm (P : Patches) := ⋃ n, P n

theorem keep (a : Tier) {x : ℂ} (hx : x ∈ K) (he : x ∉ realm P) : x ∈ a.rest P K := by
  induction a with
  | start => exact hx
  | step _ ih =>
    refine ⟨ih,?_⟩
    intro i hi s hs
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp (hs ⟨ih,hi⟩)
    exact he (mem_iUnion.mpr ⟨n,hn⟩)
  | limit _ ih => exact mem_iInter.mpr ih

theorem Low.safe (h : Low a P K) : K ⊆ realm P := by
  intro x hx
  by_contra he
  exact (show x ∈ (∅ : Set ℂ) from h.le (keep a hx he))

theorem extinct (hc : ∀ n, IsClosed (P n)) (hk : IsCompact K) (hs : K ⊆ realm P)
    (h : K ⊆ peel P K) : K = ∅ := by
  by_contra hn
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Nonempty K := (nonempty_iff_ne_empty.mpr hn).to_subtype
  let C n := (Subtype.val : K → ℂ) ⁻¹' P n
  have hcl (n) : IsClosed (C n) := (hc n).preimage continuous_subtype_val
  have hcov : ⋃ n, C n = univ := eq_univ_of_forall fun x => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs x.property)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp (show IsOpen (interior (C i)) from isOpen_interior)
  obtain ⟨j,hj,hj'⟩ := refine_cell hu (show x.val ∈ U from
    show x ∈ Subtype.val ⁻¹' U from he.symm ▸ hx)
  apply (h x.property).2 j hj {i}
  rintro y ⟨hy,hy'⟩
  have hm : (⟨y,hy⟩ : K) ∈ Subtype.val ⁻¹' U := hj' hy'
  rw [he] at hm
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,show (⟨y,hy⟩ : K) ∈ C i from interior_subset hm⟩

theorem exhaust (hc : ∀ n, IsClosed (P n)) (hk : IsCompact K) (hs : K ⊆ realm P) :
    ∃ a, Low a P K := by
  let W (a : Tier) := (a.rest P K)ᶜ
  obtain ⟨s,hc',he⟩ := isOpen_iUnion_countable W (fun i => (i.closed hk.isClosed).isOpen_compl)
  have : Countable s := countable_coe_iff.mpr hc'
  obtain ⟨a,ha⟩ := upper (fun i : s => i.val)
  refine ⟨a,extinct hc (a.compact hk) (a.sub.trans hs) ?_⟩
  intro x hx
  by_contra hn
  have ht : x ∈ ⋃ b, W b := mem_iUnion.mpr ⟨a.step,hn⟩
  rw [← he] at ht
  obtain ⟨b,hb,ht⟩ := mem_iUnion₂.mp ht
  exact ht (ha ⟨b,hb⟩ P K hx)

end Tier
namespace Panel
variable {Z : Type*} [MeasurableSpace Z] {A B : Z → Set ℂ}

lemma Effros.restrict_open (ha : Effros A) {V : Set ℂ} (hv : IsOpen V) :
    Effros (fun z => A z ∩ V) := by
  intro U hu
  simpa only [Hit,inter_assoc] using ha _ (hv.inter hu)

lemma Effros.meet {ι : Type*} [Countable ι] {C : ι → Z → Set ℂ} (h : ∀ i, Effros (C i))
    (hc : ∀ i z, IsClosed (C i z)) : Effros (fun z => ⋂ i, C i z) := by
  let M (j : Base) := ⋂ i, Hit (C i) (cell j)
  have he : (fun z => ⋂ i, C i z) = outside M := by
    funext z
    ext x
    constructor
    · intro hx j hj
      exact mem_iInter.mpr fun i => ⟨x,mem_iInter.mp hx i,hj⟩
    · intro hx
      refine mem_iInter.mpr fun i => ?_
      by_contra hn
      obtain ⟨j,hj,hs⟩ := refine_cell (hc i z).isOpen_compl hn
      obtain ⟨y,hy,hy'⟩ := mem_iInter.mp (hx j hj) i
      exact hs hy' hy
  rw [he]
  exact effros_outside fun j => MeasurableSet.iInter fun i => h i _ (cell_open j)

lemma Effros.const (K : Set ℂ) : Effros (fun _ : Z => K) := by
  intro U _
  by_cases h : (K ∩ U).Nonempty <;> simp [Hit,h]

lemma Effros.union (ha : Effros A) (hb : Effros B) : Effros (fun z => A z ∪ B z) := by
  intro U hu
  have he : Hit (fun z => A z ∪ B z) U = Hit A U ∪ Hit B U := by
    ext z
    simp [Hit,union_inter_distrib_right]
  rw [he]
  exact (ha _ hu).union (hb _ hu)

lemma Effros.empty (ha : Effros A) : MeasurableSet {z | A z = ∅} := by
  have he : {z | A z = ∅} = (Hit A univ)ᶜ := by
    ext z
    simp [Hit,not_nonempty_iff_eq_empty]
  rw [he]
  exact (ha _ isOpen_univ).compl

lemma Effros.nonempty (ha : Effros A) : MeasurableSet {z | (A z).Nonempty} := by
  simpa only [Hit,inter_univ] using ha univ isOpen_univ

lemma cover_le_null {μ : Measure Z} [IsFiniteMeasure μ] {s t : Set Z}
    (ht : NullMeasurableSet t μ) (h : s ≤ᵐ[μ] t) : toMeasurable μ s ≤ᵐ[μ] t := by
  have he := ht.toMeasurable_ae_eq
  exact (cover_le μ (measurableSet_toMeasurable μ t) (h.trans (he.mono fun _ hz => hz.mpr))).trans (he.mono fun _ hz => hz.mp)

end Panel

namespace Tier

variable {Z : Type*} [MeasurableSpace Z] {P : Z → Patches} {A : Z → Set ℂ}

structure Family (P : Z → Patches) : Prop where
  meas : ∀ i, Effros (fun z => P z i)
  closed : ∀ z i, IsClosed (P z i)

namespace Family

lemma pull {Y : Type*} [MeasurableSpace Y] {f : Y → Z} (h : Family P)
    (hf : Measurable f) : Family (fun y => P (f y)) :=
  ⟨fun i => (h.meas i).pull hf,fun _ i => h.closed _ i⟩

lemma union_closed (h : Family P) (s : Finset ℕ) (z : Z) : IsClosed (group (P z) s) :=
  s.finite_toSet.isClosed_biUnion fun i _ => h.closed z i

lemma union_meas (h : Family P) (s : Finset ℕ) : Effros (fun z => group (P z) s) := by
  induction s using Finset.induction_on with
  | empty => simpa [group] using (Effros.const (Z := Z) (∅ : Set ℂ))
  | @insert i s _ ih =>
    have he (z) : group (P z) (insert i s) = P z i ∪ group (P z) s := by simp [group]
    simp only [he]
    exact (h.meas i).union ih

lemma peel_meas (h : Family P) (ha : Effros A) (hc : ∀ z, IsClosed (A z)) :
    Effros (fun z => peel (P z) (A z)) := by
  let L (i : Base) := ⋂ s : Finset ℕ, {z | A z ∩ cell i ⊆ group (P z) s}ᶜ
  have he : (fun z => peel (P z) (A z)) = outside L := by
    funext z
    rw [peel_repr _ _ (hc z)]
    exact Set.ext fun _ => ⟨fun ht i hi => mem_iInter.mpr (ht i hi),
      fun ht i hi => mem_iInter.mp (ht i hi)⟩
  rw [he]
  exact effros_outside fun i => MeasurableSet.iInter fun s =>
    ((ha.restrict_open (cell_open i)).sub (h.union_meas s) (h.union_closed s)).compl

lemma rest_meas (h : Family P) (a : Tier) (ha : Effros A) (hc : ∀ z, IsClosed (A z)) :
    Effros (fun z => a.rest (P z) (A z)) := by
  induction a with
  | start => exact ha
  | step c ih => exact h.peel_meas ih fun z => c.closed (hc z)
  | limit f ih => exact Effros.meet ih fun n z => (f n).closed (hc z)

lemma low_meas (h : Family P) (a : Tier) (ha : Effros A) (hc : ∀ z, IsClosed (A z)) :
    MeasurableSet {z | a.Low (P z) (A z)} := (h.rest_meas a ha hc).empty

end Family

variable {μ : Measure Z} [IsFiniteMeasure μ]

/-- Each of a countable collection of increasing families of events
attains its essential maximum at a common countable stage. -/
theorem stabilize {ι : Type*} [Countable ι] (μ : Measure Z) [IsFiniteMeasure μ]
    (S : ι → Tier → Set Z) (hmono : ∀ i a b, Before a b → S i a ⊆ S i b)
    (hnull : ∀ i a, NullMeasurableSet (S i a) μ) :
    ∃ a, Before start.step a ∧ ∀ b, Before a b → ∀ᵐ z ∂μ, ∀ i, z ∈ S i b → z ∈ S i a := by
  let E (i : ι) (b : Tier) := Iio (μ (S i b))
  choose W hw he using fun i : ι => isOpen_iUnion_countable (E i) fun _ => isOpen_Iio
  let T := insert start.step (⋃ i, W i)
  have : Countable T := countable_coe_iff.mpr ((countable_iUnion hw).insert _)
  obtain ⟨a,ha⟩ := upper (fun j : T => j.val)
  refine ⟨a,ha ⟨_,mem_insert _ _⟩,fun b hab => ae_all_iff.mpr fun i => ?_⟩
  have hle : μ (S i b) ≤ μ (S i a) := by
    apply le_of_not_gt
    intro h
    have hm : μ (S i a) ∈ ⋃ b, E i b := mem_iUnion.mpr ⟨b,h⟩
    rw [← he i] at hm
    obtain ⟨c,hc,hh⟩ := mem_iUnion₂.mp hm
    have hct : c ∈ T := mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hc⟩)
    exact (not_lt.mpr (measure_mono (hmono i c a (ha ⟨c,hct⟩)))) hh
  have h := ae_eq_of_subset_of_measure_ge (hmono i a b hab) hle (hnull i a) (measure_ne_top μ _)
  filter_upwards [h] with z hz
  exact hz.mpr

theorem Family.bounded (h : Family P) (μ : Measure Z) [IsFiniteMeasure μ]
    (ha : Effros A) (hc : ∀ z, IsClosed (A z)) :
    ∃ a, ∀ᵐ z ∂μ, IsCompact (A z) → A z ⊆ realm (P z) → Low a (P z) (A z) := by
  let S (i : Base) (a : Tier) := (Hit (fun z => a.rest (P z) (A z)) (cell i))ᶜ
  have hm (i : Base) (a b : Tier) (hab : Before a b) : S i a ⊆ S i b := by
    rintro z hz ⟨x,hx,hx'⟩
    exact hz ⟨x,hab _ _ hx,hx'⟩
  obtain ⟨a,_,he⟩ := stabilize μ S hm fun i b =>
    ((h.rest_meas b ha hc _ (cell_open i)).compl).nullMeasurableSet
  refine ⟨a,?_⟩
  filter_upwards [he a.step (Before.step a)] with z hz hk hs
  apply extinct (h.closed z) (a.compact hk) (a.sub.trans hs)
  intro x hx
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := refine_cell (a.step.closed (P := P z) (hc z)).isOpen_compl
    (show x ∈ (a.step.rest (P z) (A z))ᶜ from hn)
  exact hz i (fun ⟨_,hy,hy'⟩ => hi' hy' hy) ⟨x,hx,hi⟩

end Tier

end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-! # Local connections of bounded rank

A patch has finitely many connected pieces near any given point at
each fixed scale. Consequently, points of the patch sufficiently
nearby can be joined inside that scale. These local pieces give
countable labels for the classes in an open region.
-/

open Set Filter Topology TopologicalSpace MeasureTheory Metric
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel Transverse

theorem Transverse.Fine.star {P U : Set ℂ} (hf : Fine P)
    (hu : IsOpen U) {x : ℂ} (hx : x ∈ P ∩ U) :
    ∃ i : Base, x ∈ cell i ∧ ∃ T, IsCompact T ∧ IsPreconnected T ∧
      P ∩ cell i ⊆ T ∧ T ⊆ P ∩ U := by
  classical
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx.2)
  obtain ⟨F,hf',hc,hcov⟩ := hf x r hr
  let G := {T ∈ F | x ∈ T}
  let B := {T ∈ F | x ∉ T}
  have hg : G.Finite := hf'.subset fun _ h => h.1
  have hb : B.Finite := hf'.subset fun _ h => h.1
  let J := {T // T ∈ G}
  have : Finite J := hg
  have hkc (T : J) : IsCompact T.val :=
    (isCompact_closedBall _ _).of_isClosed_subset (hc T.val T.property.1).1
      ((hc T.val T.property.1).2.2.trans inter_subset_left)
  have hcl : IsClosed (⋃ T ∈ B, T) := hb.isClosed_biUnion fun T ht => (hc T ht.1).1
  have hxB : x ∉ ⋃ T ∈ B, T := by
    intro he
    obtain ⟨T,hT,hxT⟩ := mem_iUnion₂.mp he
    exact hT.2 hxT
  obtain ⟨i,hi,hi'⟩ := refine_cell (isOpen_ball.sdiff hcl)
    (show x ∈ ball x (r/8) \ (⋃ T ∈ B, T) from ⟨mem_ball_self (by positivity),hxB⟩)
  refine ⟨i,hi,⋃ T : J, T.val,isCompact_iUnion hkc,
    isPreconnected_iUnion ⟨x,mem_iInter.mpr fun T => T.property.2⟩
      (fun T => (hc T.val T.property.1).2.1),?_,?_⟩
  · rintro y ⟨hy,hy'⟩
    obtain ⟨T,ht,hyt⟩ := hcov y (hi' hy').1 hy
    have hxt : x ∈ T := by
      by_contra h
      exact (hi' hy').2 (mem_iUnion₂.mpr ⟨T,⟨ht,h⟩,hyt⟩)
    exact mem_iUnion.mpr ⟨⟨T,ht,hxt⟩,hyt⟩
  exact iUnion_subset fun T z hz =>
    ⟨((hc T.val T.property.1).2.2 hz).2,hs ((hc T.val T.property.1).2.2 hz).1⟩

namespace Tier

structure Link (a : Tier) (P : Patches) (U K : Set ℂ) : Prop where
  compact : IsCompact K
  conn : IsPreconnected K
  sub : K ⊆ U
  low : a.Low P K

def band (a : Tier) (P : Patches) (U : Set ℂ) (x : ℂ) :=
  {y | ∃ K, Link a P U K ∧ x ∈ K ∧ y ∈ K}

abbrev Site := ℕ × Base

def site (P : Patches) (s : Site) := P s.1 ∩ cell s.2

def Charts (P : Patches) := ∀ i, Fine (P i)

variable {a b : Tier} {P : Patches} {U V K L : Set ℂ} {x y z : ℂ}

theorem Link.up (h : Link a P U K) (hab : Before a b) : Link b P U K :=
  ⟨h.compact,h.conn,h.sub,h.low.up hab⟩

theorem Link.mono (h : Link a P U K) (hu : U ⊆ V) : Link a P V K :=
  ⟨h.compact,h.conn,h.sub.trans hu,h.low⟩

theorem Link.join (h : Link a P U K) (g : Link a P U L) (hx : x ∈ K) (hy : x ∈ L) :
    Link a P U (K ∪ L) :=
  ⟨h.compact.union g.compact,h.conn.union x hx hy g.conn,union_subset h.sub g.sub,
    h.low.union g.low h.compact.isClosed g.compact.isClosed⟩

theorem Link.fills (h : Link a P U K) (hx : x ∈ K) : K ⊆ a.band P U x :=
  fun _ hy => ⟨K,h,hx,hy⟩

theorem band_sub : a.band P U x ⊆ realm P ∩ U := by
  rintro _ ⟨K,h,_,hy⟩
  exact ⟨h.low.safe hy,h.sub hy⟩

theorem band_self (h : Before start.step a) (hx : x ∈ realm P ∩ U) :
    x ∈ a.band P U x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  exact ⟨{x},⟨isCompact_singleton,isPreconnected_singleton,singleton_subset_iff.mpr hx.2,
    Low.of_patch h i (singleton_subset_iff.mpr hi)⟩,mem_singleton _,mem_singleton _⟩

theorem band_flip (h : y ∈ a.band P U x) : x ∈ a.band P U y := by
  obtain ⟨K,h,hx,hy⟩ := h
  exact ⟨K,h,hy,hx⟩

theorem band_step (hu : U ⊆ V) (h : y ∈ a.band P V x) :
    a.band P U y ⊆ a.band P V x := by
  obtain ⟨K,h,hx,hy⟩ := h
  rintro z ⟨L,g,hy',hz⟩
  exact ⟨_,h.join (g.mono hu) hy hy',Or.inl hx,Or.inr hz⟩

theorem band_eq (h : y ∈ a.band P U x) : a.band P U y = a.band P U x :=
  Subset.antisymm (band_step Subset.rfl h) (band_step Subset.rfl (band_flip h))

theorem band_joined (hx : x ∈ a.band P U z) (hy : y ∈ a.band P U z) :
    ∃ K, Link a P U K ∧ K ⊆ a.band P U z ∧ x ∈ K ∧ y ∈ K := by
  obtain ⟨K,hK,hxK,hyK⟩ := (show y ∈ a.band P U x from (band_eq hx).symm ▸ hy)
  exact ⟨K,hK,by rw [← band_eq hx]; exact hK.fills hxK,hxK,hyK⟩

theorem star (h : Before start.step a) (hp : Charts P) (ho : IsOpen U)
    (i : ℕ) (hx : x ∈ P i ∩ U) :
    ∃ s : Base, x ∈ cell s ∧ ∃ T, Link a P U T ∧ P i ∩ cell s ⊆ T := by
  obtain ⟨s,hx',T,hk,hc,hT,hT'⟩ := (hp i).star ho hx
  exact ⟨s,hx',T,⟨hk,hc,hT'.trans inter_subset_right,
    Low.of_patch h i (hT'.trans inter_subset_left)⟩,hT⟩

theorem label (h : Before start.step a) (hp : Charts P) (ho : IsOpen U)
    (hx : x ∈ realm P ∩ U) :
    ∃ s : Site, x ∈ site P s ∧ ∃ T, Link a P U T ∧ site P s ⊆ T := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  obtain ⟨s,hx',hs⟩ := star h hp ho i ⟨hi,hx.2⟩
  exact ⟨(i,s),⟨hi,hx'⟩,hs⟩

lemma band_patch (h : Before start.step a) (hp : Charts P) (hc : ∀ i, IsClosed (P i))
    (ho : IsOpen U) (i : ℕ) : U ∩ closure (P i ∩ a.band P U x) ⊆ a.band P U x := by
  rintro y ⟨hy,hc'⟩
  have hyp := closure_minimal inter_subset_left (hc i) hc'
  obtain ⟨s,hs,T,hT,ht⟩ := star h hp ho i ⟨hyp,hy⟩
  obtain ⟨z,hz,hz',hz''⟩ := mem_closure_iff.mp hc' _ (cell_open s) hs
  exact band_step Subset.rfl hz'' (hT.fills (ht ⟨hz',hz⟩) (ht ⟨hyp,hs⟩))

theorem partition (h : Before start.step a) (hp : Charts P) (hc : ∀ i, IsClosed (P i))
    (ho : IsOpen U) (hs : K ⊆ realm P ∩ U) (x : ℂ) :
    ∃ M : ℕ → Set ℂ, (∀ i, IsClosed (M i)) ∧ K ⊆ ⋃ i, M i ∧
      ∀ i, (K ∩ M i ∩ a.band P U x).Nonempty → K ∩ M i ⊆ a.band P U x := by
  classical
  obtain ⟨b,_,_⟩ := refine_cell isOpen_univ (mem_univ (0 : ℂ))
  have : Nonempty Base := ⟨b⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Site
  let M (s : Site) := if ∃ T, Link a P U T ∧ P s.1 ∩ closure (cell s.2) ⊆ T
    then P s.1 ∩ closure (cell s.2) else ∅
  refine ⟨M ∘ f,?_,?_,?_⟩
  · intro i
    dsimp [M]
    split
    · exact (hc _).inter isClosed_closure
    exact isClosed_empty
  · intro z hz
    obtain ⟨s,hs',T,ht,ht'⟩ := label h hp ho (hs hz)
    obtain ⟨b,hb,_,hsub⟩ := compact_cell (cell_open s.2) hs'.2
    obtain ⟨n,hn⟩ := hf (s.1,b)
    have ht'' : P s.1 ∩ closure (cell b) ⊆ T :=
      (inter_subset_inter_right _ hsub).trans ht'
    refine mem_iUnion.mpr ⟨n,?_⟩
    dsimp only [Function.comp_apply]
    rw [hn]
    dsimp [M]
    rw [ite_eq_left (show ∃ L, Link a P U L ∧ P s.1 ∩ closure (cell b) ⊆ L from
      ⟨T,ht,ht''⟩)]
    exact ⟨hs'.1,subset_closure hb⟩
  · rintro i ⟨z,⟨_,hz⟩,he⟩ _ ⟨_,hy⟩
    simp only [Function.comp_apply,M] at hz hy
    split at hz
    · rename_i h'
      rw [ite_eq_left h'] at hy
      obtain ⟨T,ht,ht'⟩ := h'
      exact band_step Subset.rfl he (ht.fills (ht' hz) (ht' hy))
    exact False.elim hz

def network (h : Before start.step a) (hp : Charts P) (hc : ∀ i, IsClosed (P i)) :
    Network (realm P) where
  patch := P
  closed := hc
  cover := Subset.rfl
  band := a.band P
  sub := fun {_ _} => band_sub
  refl := fun {_ _} => band_self h
  step := fun {_ _ _ _} hu hx => band_step hu hx
  piece := fun {_ _} ho i => band_patch h hp hc ho i
  partition := fun {_ _ _} ho hs => partition h hp hc ho hs _

lemma network_linked (h : Before start.step a) (hp : Charts P) (hc : ∀ i, IsClosed (P i)) :
    (network h hp hc).Linked := by
  intro U _ x u v hu hv
  obtain ⟨K,hK,hs,hu',hv'⟩ := band_joined (a := a) (P := P) (U := U) (z := x) hu hv
  exact ⟨K,hK.compact,hK.conn,hu',hs,hv'⟩

def Captures (a : Tier) (P : Patches) (K : Set ℂ) :=
  ∀ U, IsOpen U → K ⊆ U → ∀ x ∈ K, K ⊆ a.band P U x

def NoLoss (R : Network (realm P)) :=
  ∀ ⦃K B : Set ℂ⦄, K ⊆ realm P → R.Away K B → IsClosed B → R.Frame K B → False

lemma band_patch_out (h : Before start.step a) (hp : Charts P) (hc : ∀ i, IsClosed (P i))
    (ho : IsOpen U) (i : ℕ) : U ∩ closure (P i ∩ (a.band P U x)ᶜ) ⊆ (a.band P U x)ᶜ := by
  rintro y ⟨hy,hc'⟩ he
  have hyp := closure_minimal inter_subset_left (hc i) hc'
  obtain ⟨s,hs,T,hT,ht⟩ := star h hp ho i ⟨hyp,hy⟩
  obtain ⟨z,hz,hz',hz''⟩ := mem_closure_iff.mp hc' _ (cell_open s) hs
  exact hz'' (band_step Subset.rfl he (hT.fills (ht ⟨hyp,hs⟩) (ht ⟨hz',hz⟩)))

lemma finite_closed {A W : Set ℂ} {s : Finset ℕ} (ha : IsClosed A)
    (hs : A ⊆ group P s) (hu : A ⊆ U) (hc : ∀ i, U ∩ closure (P i ∩ W) ⊆ W) :
    IsClosed (A ∩ W) := by
  have he : A ∩ W = A ∩ ⋃ i ∈ s, closure (P i ∩ W) := by
    refine Subset.antisymm (fun z hz => ⟨hz.1,?_⟩) ?_
    · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs hz.1)
      exact mem_iUnion₂.mpr ⟨i,hi,subset_closure ⟨hi',hz.2⟩⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hz'
    exact ⟨hz,hc i ⟨hu hz,hi⟩⟩
  rw [he]
  exact ha.inter (s.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)

variable {h : Before start.step a} {hp : Charts P} {hc : ∀ i, IsClosed (P i)}

lemma touch (hn : NoLoss (network h hp hc)) {A : Set ℂ}
    (hK : K ⊆ realm P) (ha : (network h hp hc).Away K A) (hd : IsClosed A)
    (ho : IsOpen U) (hu : K ⊆ U)
    (hl : L ⊆ K) (hk : IsCompact L) (hL : IsConnected L)
    (hx : x ∈ L) (hy : y ∈ L) (hne : y ∉ a.band P U x) :
    (L ∩ A ∩ a.band P U x).Nonempty := by
  by_cases hm : (L ∩ A).Nonempty
  case neg =>
    have he : L ⊆ K \ A := fun z hz => ⟨hl hz,fun e => hm ⟨z,hz,e⟩⟩
    exact False.elim (hne (ha hk hL.isPreconnected he ho (hl.trans hu) x hx hy))
  by_contra hm'
  obtain ⟨s,hls,hsu⟩ := refine_region hk ho (hl.trans hu)
  let B := L ∩ A
  have hb : IsClosed B := hk.isClosed.inter hd
  obtain ⟨M,hM,hM'⟩ := Passage.trim hk hL isClosed_singleton hb
    ⟨x,hx,mem_singleton _⟩ (hm.mono (subset_inter inter_subset_left Subset.rfl))
  obtain ⟨w,hw,rfl⟩ := hM'.start
  have haway : (network h hp hc).Away L B := by
    intro Z O hZ hZ' hs
    exact ha hZ hZ' (fun _ hz => ⟨hl (hs hz).1,fun e => (hs hz).2 ⟨(hs hz).1,e⟩⟩)
  apply hn (hl.trans hK) haway hb
  refine ⟨s,M,w,hM,hM.trans hls,hw,hM',disjoint_left.mpr ?_⟩
  rintro z ⟨C,hC,h1,h2⟩ hz
  exact hm' ⟨z,hz,C,hC.mono hsu,h1,h2⟩

lemma capture_step (hn : NoLoss (network h hp hc)) {A : Set ℂ}
    (hK : K ⊆ realm P) (ha : (network h hp hc).Away K A)
    (hk : IsCompact K) (hL : IsConnected K) (hd : IsClosed A)
    (hs : A ⊆ K) {s : Finset ℕ} (ht : A ⊆ group P s) : Captures a P K := by
  intro U ho hu x hx y hy
  by_contra hxy
  let W := a.band P U x
  have hxW : x ∈ W := band_self h ⟨hK hx,hu hx⟩
  have hleft : IsClosed (A ∩ W) := finite_closed hd ht (hs.trans hu)
    (fun i => band_patch h hp hc ho i)
  have hright : IsClosed (A ∩ Wᶜ) := finite_closed hd ht (hs.trans hu)
    (fun i => band_patch_out h hp hc ho i)
  have cross {M : Set ℂ} (hm : M ⊆ K) (hk' : IsCompact M) (hc' : IsConnected M)
      {w z} (hw : w ∈ M) (hw' : w ∈ W) (hz : z ∈ M) (hz' : z ∉ W) :
      (M ∩ (A ∩ Wᶜ)).Nonempty ∧ (M ∩ (A ∩ W)).Nonempty := by
    have hne : z ∉ a.band P U w := by rw [band_eq hw']; exact hz'
    obtain ⟨u,⟨huM,huA⟩,hu'⟩ := touch hn hK ha hd ho hu hm hk' hc' hz hw
      (fun e => hne (band_flip e))
    obtain ⟨v,⟨hvM,hvA⟩,hv'⟩ := touch hn hK ha hd ho hu hm hk' hc' hw hz hne
    exact ⟨⟨u,huM,huA,fun e => hz' (band_step Subset.rfl e (band_flip hu'))⟩,
      ⟨v,hvM,hvA,band_step Subset.rfl hw' hv'⟩⟩
  have hhit := (cross Subset.rfl hk hL hx hxW hy hxy).1
  have hcarry : ∀ w ∈ W, links (K \ (A ∩ Wᶜ)) w ⊆ W := by
    rintro w hw z ⟨M,hm,hc',hwM,hsub,hz⟩
    by_contra hz'
    obtain ⟨u,hu,hu'⟩ := (cross (hsub.trans sdiff_subset) hm ⟨⟨w,hwM⟩,hc'⟩ hwM hw hz hz').1
    exact (hsub hu).2 hu'
  obtain ⟨Q,hQ,hQ',hq⟩ := partition h hp hc ho (subset_inter hK hu) x
  obtain ⟨M,hm,hm',hmc,⟨z,hz,_,hz'⟩,⟨w,hw,hw'⟩,hdis⟩ :=
    Passage.pass hk hL hright hhit
      (disjoint_left.mpr (fun _ hw he => he.2 hw)) hcarry Q hQ hQ' hq hleft
      (fun _ hz => hz.2.2) ⟨x,hx,hxW⟩
  exact (cross hm hm' hmc hw hw' hz hz').2.ne_empty (disjoint_iff_inter_eq_empty.mp hdis)

theorem capture_low (hn : NoLoss (network h hp hc)) (b : Tier)
    (hb : Low b P K) (hk : IsCompact K) (hL : IsConnected K) : Captures a P K := by
  induction b generalizing K with
  | start =>
    obtain ⟨x,hx⟩ := hL.nonempty
    exact False.elim (show x ∈ (∅ : Set ℂ) from hb.le hx)
  | step c ih =>
    obtain ⟨s,hs⟩ := peel_cover (P := P) (c.compact hk) hb
    apply capture_step hn hb.safe _ hk hL (c.closed hk.isClosed) c.sub hs
    intro M O hm hm' hin ho hs'
    by_cases he : M.Nonempty
    · have hl : Low c P M := by
        apply eq_empty_of_forall_notMem
        intro z hz
        exact (hin (c.sub hz)).2 (c.mono (hin.trans sdiff_subset) hz)
      exact ih hl hm ⟨he,hm'⟩ O ho hs'
    exact fun z hz => False.elim (he ⟨z,hz⟩)
  | limit f ih =>
    obtain ⟨n,hl⟩ := hb.at_limit hk
    exact ih n hl hk hL

theorem capture_all (hn : NoLoss (network h hp hc))
    (he : K ⊆ realm P) (hk : IsCompact K) (hL : IsConnected K) : Captures a P K := by
  obtain ⟨b,hb⟩ := exhaust hc hk he
  exact capture_low hn b hb hk hL

/-- A countable chain of connections can be closed up at a new compact
limit. One rank bound is used on the pieces and a second on the limit. -/
lemma glue {D : ℕ → Set ℂ} {J : Set ℂ}
    (hD : ∀ n, Link a P U (D n)) (hc : ∀ n, (D n ∩ D (n+1)).Nonempty)
    (hj : IsCompact J) (hp : IsPreconnected J) (hju : J ⊆ U) (hb : b.Low P J)
    (hlim : ∀ V, IsOpen V → J ⊆ V → ∃ n, ∀ m ≥ n, D m ⊆ V) :
    Link (b.after a) P U ((⋃ n, D n) ∪ J) := by
  let S := ⋃ n, D n
  let F (n : ℕ) := ⋃ k ∈ Finset.range n, D k
  have hF (n) : IsCompact (F n) := (Finset.range n).isCompact_biUnion fun k _ => (hD k).compact
  have hlow (n) : Low a P (F n) := by
    induction n with
    | zero => simpa [F] using Low.empty a P
    | succ n ih =>
      have he : F (n+1) = D n ∪ F n := by
        unfold F
        rw [Finset.range_add_one]
        simp
      rw [he]
      exact (hD n).low.union ih (hD n).compact.isClosed (hF n).isClosed
  have hbound (V : Set ℂ) (hv : IsOpen V) (hs : J ⊆ V) : ∃ n, S ∪ J ⊆ F n ∪ V := by
    obtain ⟨n,hn⟩ := hlim _ hv hs
    refine ⟨n,union_subset (iUnion_subset fun m => ?_) (hs.trans subset_union_right)⟩
    rcases lt_or_ge m n with e|e
    · exact fun _ hm => Or.inl (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr e,hm⟩)
    exact (hn _ e).trans subset_union_right
  have hloc {x} (hx : x ∉ J) : ∃ (n : ℕ) (V : Set ℂ), IsOpen V ∧ x ∈ V ∧ (S ∪ J) ∩ V ⊆ F n := by
    obtain ⟨V,W,hv,hw,hx',hj',hd⟩ := normal_separation isClosed_singleton hj.isClosed
      (disjoint_singleton_left.mpr hx)
    obtain ⟨n,hn⟩ := hbound W hw hj'
    exact ⟨n,V,hv,hx' (mem_singleton _),fun _ hz => (hn hz.1).resolve_right
      (disjoint_left.mp hd hz.2)⟩
  have hcl : IsClosed (S ∪ J) := by
    apply isClosed_of_closure_subset
    intro x hx
    by_cases he : x ∈ J
    · exact Or.inr he
    obtain ⟨n,V,hv,hx',hs⟩ := hloc he
    have hxf := closure_minimal hs (hF n).isClosed (hv.closure_inter ⟨hx,hx'⟩)
    obtain ⟨m,_,hm⟩ := mem_iUnion₂.mp hxf
    exact Or.inl (mem_iUnion.mpr ⟨m,hm⟩)
  have hk : IsCompact (S ∪ J) := by
    obtain ⟨L,hl,hl',_⟩ := exists_compact_between hj isOpen_univ (subset_univ _)
    obtain ⟨n,hn⟩ := hbound _ isOpen_interior hl'
    exact ((hF n).union hl).of_isClosed_subset hcl
      (hn.trans (union_subset_union Subset.rfl interior_subset))
  have hin : (closure S ∩ J).Nonempty := by
    by_contra hn
    obtain ⟨n,ht⟩ := hlim _ isClosed_closure.isOpen_compl (fun x hx he => hn ⟨x,he,hx⟩)
    obtain ⟨x,hx,_⟩ := hc n
    exact ht n le_rfl hx (subset_closure (mem_iUnion.mpr ⟨n,hx⟩))
  have hsp : IsPreconnected S := IsPreconnected.iUnion_of_chain (fun n => (hD n).conn) hc
  have hpc : IsPreconnected (S ∪ J) := by
    have hs : closure S ⊆ S ∪ J := closure_minimal subset_union_left hcl
    have he : S ∪ J = closure S ∪ J :=
      Subset.antisymm (union_subset_union subset_closure Subset.rfl) (union_subset hs subset_union_right)
    rw [he]
    obtain ⟨x,hx,hx'⟩ := hin
    exact hsp.closure.union _ hx hx' hp
  refine ⟨hk,hpc,union_subset (iUnion_subset fun _ => (hD _).sub) hju,?_⟩
  rw [Low,rest_after]
  apply hb.subset
  intro x hx
  by_contra he
  obtain ⟨n,V,hv,hx',hs⟩ := hloc he
  exact disjoint_left.mp ((hlow n).local hv hs) hx hx'

def Reflects (a b : Tier) (P : Patches) : Prop :=
  ∀ (s : Finset Base) (x : ℂ), b.band P (region s) x ⊆ a.band P (region s) x

lemma layer_not_low (hr : Reflects a (b.after a) P)
    {B : Set ℂ} (L : (network h hp hc).Layer K B) : ¬ b.Low P L.J := by
  intro hb
  obtain ⟨m,he⟩ := L.separated
  let R := network h hp hc
  let O n := region (L.site (m+n))
  let w n := L.a (m+n)
  have step (n) : ∃ D, Link a P (O n) D ∧ D ⊆ L.wing (m+n) ∧ w n ∈ D ∧ w (n+1) ∈ D :=
    band_joined (a := a) (P := P) (U := O n) (z := w n) (L.visit _)
      (L.chain (Nat.le_succ (m+n)) (L.visit _))
  choose D hD hd hs ht using step
  have hst (n) : D n ⊆ L.wing m := (hd n).trans (L.chain (Nat.le_add_right _ _))
  have hl (n) : Link a P (region (L.site m)) (D n) :=
    ⟨(hD n).compact,(hD n).conn,(hst n).trans (R.sub.trans inter_subset_right),(hD n).low⟩
  have hlim (V : Set ℂ) (ho : IsOpen V) (hj : L.J ⊆ V) : ∃ n, ∀ k ≥ n, D k ⊆ V := by
    obtain ⟨n,hn⟩ := L.approx _ ho hj
    exact ⟨n,fun k hk _ hz => hn (R.sub
      (L.chain (hk.trans (Nat.le_add_left k m)) (hd k hz))).2⟩
  have hg := glue hl (fun n => ⟨w (n+1),ht n,hs (n+1)⟩) L.compact L.connected.isPreconnected
    (L.base m) hb hlim
  obtain ⟨z,hz⟩ := L.connected.nonempty
  have h0 : L.a m ∈ (⋃ n, D n) ∪ L.J := Or.inl (mem_iUnion.mpr ⟨0,hs 0⟩)
  exact disjoint_left.mp he hz (hr _ _ (hg.fills h0 (Or.inr hz)))

end Tier
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-! # Countable observations of compact connections -/

open Set Filter Metric Topology TopologicalSpace MeasureTheory
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel Transverse

namespace Panel

abbrev Name := ℕ × Code

def read (c : Name) := closedBall (0 : ℂ) (c.1 : ℝ) \ showOpen c.2

lemma read_compact (c : Name) : IsCompact (read c) :=
  (isCompact_closedBall _ _).diff (open_show _)

lemma read_all {K : Set ℂ} (hk : IsCompact K) : ∃ c, read c = K := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨c,hc⟩ := code_exists hk.isClosed.isOpen_compl
  refine ⟨(n,c),?_⟩
  dsimp [read]
  rw [hc,sdiff_compl,inter_eq_self_of_subset_right (hr.trans (closedBall_subset_closedBall hn.le))]

lemma read_meas : Effros read := by
  let A (n : ℕ) := closedBall (0 : ℂ) (n : ℝ)
  have ha : Effros A := fun _ _ => MeasurableSet.of_discrete
  have h := effros_gap (ha.pull (measurable_fst (β := Code))) (fun _ => isClosed_closedBall)
    measurable_snd measurable_snd
  have he : read = gap (fun c : Name => A c.1) Prod.snd Prod.snd := by
    funext c
    simp only [gap,union_self,A,read]
  rw [he]
  exact h

variable {Z : Type} [MeasurableSpace Z] {A B : Z → Set ℂ}

/-- Measurability after arbitrary measurable substitutions of the sample
and an observed compact set. -/
def Test (Q : Z → Set ℂ → Prop) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] {g : Y → Z} {A : Y → Set ℂ},
    Measurable g → Effros A → (∀ y, IsCompact (A y)) →
      MeasurableSet {y | Q (g y) (A y)}

lemma Effros.inter_open_hit (ha : Effros A) (hb : Effros B) (hca : ∀ z, IsClosed (A z))
    (hcb : ∀ z, IsClosed (B z)) {U : Set ℂ} (ho : IsOpen U) :
    MeasurableSet {z | (A z ∩ (B z ∩ U)).Nonempty} := by
  simpa only [Hit,inter_assoc] using ha.inter_closed hb hca hcb U ho

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z]

lemma Test.project {Q : Z → Set ℂ → Prop} (h : Test Q) (μ : Measure Z) [IsFiniteMeasure μ] :
    NullMeasurableSet {z | ∃ K, IsCompact K ∧ Q z K} μ := by
  let T := {p : Z × Name | Q p.1 (read p.2)}
  have hm : MeasurableSet T :=
    h measurable_fst (read_meas.pull measurable_snd) (fun p => read_compact p.2)
  have he : {z | ∃ K, IsCompact K ∧ Q z K} = {z | ∃ i, (z,i) ∈ T} := by
    ext z
    constructor
    · rintro ⟨K,hk,hq⟩
      obtain ⟨i,rfl⟩ := read_all hk
      exact ⟨i,hq⟩
    rintro ⟨i,hq⟩
    exact ⟨_,read_compact i,hq⟩
  rw [he]
  exact null_projection μ hm

end Panel

namespace Tier

variable {Z : Type} [MeasurableSpace Z] {P : Z → Patches}
variable {Y : Type} [MeasurableSpace Y] {A : Y → Set ℂ} {g : Y → Z}

lemma Family.test_link (h : Family P) (a : Tier) {U : Set ℂ} (ho : IsOpen U) :
    Test (fun z K => Link a (P z) U K) := by
  intro B _ f K hf hk hc
  have he : {y | Link a (P (f y)) U (K y)} =
      {y | IsPreconnected (K y)} ∩ {y | K y ⊆ U} ∩ {y | Low a (P (f y)) (K y)} :=
    Set.ext fun y => ⟨fun e => ⟨⟨e.conn,e.sub⟩,e.low⟩,fun e => ⟨hc y,e.1.1,e.1.2,e.2⟩⟩
  rw [he]
  exact ((hk.preconnected hc).inter (hk.in_open hc ho)).inter
    ((h.pull hf).low_meas _ hk (fun y => (hc y).isClosed))

lemma Family.hit_site (h : Family P) (s : Site) (hg : Measurable g) (ha : Effros A)
    (hc : ∀ y, IsCompact (A y)) :
    MeasurableSet {y | (A y ∩ site (P (g y)) s).Nonempty} :=
  ha.inter_open_hit ((h.meas s.1).pull hg) (fun y => (hc y).isClosed)
    (fun _ => h.closed _ _) (cell_open _)

lemma Family.hold_site (h : Family P) (s : Site) (hg : Measurable g) (ha : Effros A)
    (hc : ∀ y, IsCompact (A y)) :
    MeasurableSet {y | site (P (g y)) s ⊆ A y} :=
  (((h.meas s.1).pull hg).restrict_open (cell_open _)).sub ha (fun y => (hc y).isClosed)

abbrev Question := Finset Base × Site × Site

def answer (P : Patches) (q : Question) (a : Tier) :=
  ∃ K, Link a P (region q.1) K ∧ (K ∩ site P q.2.1).Nonempty ∧ (K ∩ site P q.2.2).Nonempty

lemma answer_mono {P : Patches} {q : Question} {a b : Tier} (hab : Before a b)
    (h : answer P q a) : answer P q b := by
  obtain ⟨K,hK,hK'⟩ := h
  exact ⟨K,hK.up hab,hK'⟩

lemma reflects_of_answers {P : Patches} {a b : Tier} (hs : Before start.step a)
    (hp : Charts P) (h : ∀ q, answer P q b → answer P q a) : Reflects a b P := by
  rintro s x y ⟨K,hK,hx,hy⟩
  have he := subset_inter hK.low.safe hK.sub
  obtain ⟨i,hxi,H,hh,hH⟩ := label hs hp (region_open _) (he hx)
  obtain ⟨j,hyj,J,hj,hJ⟩ := label hs hp (region_open _) (he hy)
  obtain ⟨M,hm,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ :=
    h (s,i,j) ⟨K,hK,⟨x,hx,hxi⟩,⟨y,hy,hyj⟩⟩
  exact band_step Subset.rfl (hh.fills (hH hxi) (hH hu')) (band_step Subset.rfl
    (hm.fills hu hv) (hj.fills (hJ hv') (hJ hyj)))

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z]

lemma Family.answers (h : Family P) (μ : Measure Z) [IsFiniteMeasure μ] (q : Question)
    (a : Tier) : NullMeasurableSet {z | answer (P z) q a} μ := by
  let Q z K := Link a (P z) (region q.1) K ∧
    (K ∩ site (P z) q.2.1).Nonempty ∧ (K ∩ site (P z) q.2.2).Nonempty
  have ht : Test Q := by
    intro B _ f K hf hk hc
    exact (h.test_link a (region_open _) hf hk hc).inter
      ((h.hit_site _ hf hk hc).inter (h.hit_site _ hf hk hc))
  have he : {z | answer (P z) q a} = {z | ∃ K, IsCompact K ∧ Q z K} := by
    ext z
    exact ⟨fun ⟨K,hk,h'⟩ => ⟨K,hk.compact,hk,h'⟩,fun ⟨K,_,h'⟩ => ⟨K,h'⟩⟩
  rw [he]
  exact ht.project μ

theorem Family.reflection (h : Family P) (μ : Measure Z) [IsFiniteMeasure μ] :
    ∃ a, Before start.step a ∧ ∀ b, Before a b →
      ∀ᵐ z ∂μ, Charts (P z) → Reflects a b (P z) := by
  obtain ⟨a,ha,hc⟩ := stabilize μ (fun q c => {z | answer (P z) q c})
    (fun _ _ _ hab _ hx => answer_mono hab hx) (h.answers μ)
  refine ⟨a,ha,fun b hb => ?_⟩
  filter_upwards [hc b hb] with z hz hP
  exact reflects_of_answers ha hP hz

end Tier
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-!
# Compact intersections determined by finite observations

Take the measure hull of the existence event for each finite pattern of
open hits and closed misses. The complement of all possible misses is a
measurable closed set, contained in each actual compact with the pattern.
If a family cannot be covered by two such sets, each of three patterns can
be enlarged in turn to have a private disk. This is excluded by planarity.
-/

open Set Filter Topology TopologicalSpace Metric MeasureTheory
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel Triple

namespace Signs

abbrev Disk := ℕ × ℚ
def inner (d : Disk) := ball (denseSeq ℂ d.1) (d.2 : ℝ)
def shell (d : Disk) := closedBall (denseSeq ℂ d.1) (d.2 : ℝ)

lemma disk {x : ℂ} {U : Set ℂ} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ d : Disk, x ∈ inner d ∧ shell d ⊆ U := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp ho x hx
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open (isOpen_ball (x := x) (ε := r/2))
    ⟨x,mem_ball_self (by positivity)⟩
  have h0 : dist (denseSeq ℂ n) x < r/2 := hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show dist (denseSeq ℂ n) x < r/2 from h0)
  refine ⟨(n,q),show dist x (denseSeq ℂ n) < q by rw [dist_comm]; exact hq,?_⟩
  intro z hz
  have hz' : dist z (denseSeq ℂ n) ≤ q := hz
  exact hs (mem_ball.mpr (by linarith [dist_triangle z (denseSeq ℂ n) x]))

abbrev Tag := Finset Disk × Finset Base

def avoid (t : Tag) := ⋃ i ∈ t.2, closure (cell i)

lemma avoid_closed (t : Tag) : IsClosed (avoid t) :=
  t.2.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure

def hit (t : Tag) (d : Disk) : Tag := (insert d t.1,t.2)

open scoped Classical in
def miss (t : Tag) (i : Base) : Tag := (t.1,insert i t.2)

lemma avoid_miss (t : Tag) (i : Base) :
    avoid (miss t i) = closure (cell i) ∪ avoid t := by
  classical
  simp [avoid,miss]

lemma shrink (t : Tag) (i : Base) : avoid t ⊆ avoid (miss t i) := by
  rw [avoid_miss]
  exact subset_union_right

lemma include_cell (t : Tag) (i : Base) : cell i ⊆ avoid (miss t i) := by
  rw [avoid_miss]
  exact subset_closure.trans subset_union_left

def Describes (t : Tag) (K : Set ℂ) :=
  Disjoint K (avoid t) ∧ ∀ d ∈ t.1, (K ∩ inner d).Nonempty

lemma Describes.hit {K : Set ℂ} {t : Tag} (h : Describes t K)
    {d : Disk} (hd : (K ∩ inner d).Nonempty) : Describes (hit t d) K := by
  refine ⟨h.1,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|e
  · exact hd
  exact h.2 j e

lemma Describes.miss {K : Set ℂ} {t : Tag} (h : Describes t K)
    {i : Base} (hd : Disjoint K (closure (cell i))) : Describes (miss t i) K :=
  ⟨by rw [avoid_miss]; exact disjoint_union_right.mpr ⟨hd,h.1⟩,h.2⟩

def Divide (F : Tag → Prop) (t u v : Tag) :=
  ∃ (d : Disk) (i j : Base), Disjoint (shell d) (avoid t) ∧
    shell d ⊆ cell i ∩ cell j ∧ F (hit t d) ∧ F (miss u i) ∧ F (miss v j)

theorem three {I : Set ℂ} {y : ℂ} {P : Set (Set ℂ)}
    (hP : Pads P I y) (F : Tag → Prop)
    (hdiv : ∀ t u v, F t → F u → F v → Divide F t u v)
    (hnear : ∀ t, F t → y ∉ avoid t)
    (hpass : ∀ t, F t → ∀ d ∈ t.1, Admits P I y (shell d) (avoid t)) :
    ∀ t, ¬ F t := by
  intro t ht
  obtain ⟨a,i,j,_,ha,ha₁,hb₁,hc₁⟩ := hdiv _ _ _ ht ht ht
  obtain ⟨b,k,l,hb,hb',hb₂,ha₂,hc₂⟩ := hdiv _ _ _ hb₁ ha₁ hc₁
  obtain ⟨c,m,n,hc,hc',hc₃,ha₃,hb₃⟩ := hdiv _ _ _ hc₂ ha₂ hb₂
  let A := miss (miss (hit t a) k) m
  let B := miss (hit (miss t i) b) n
  let C := hit (miss (miss t j) l) c
  have ab : shell a ⊆ avoid (miss t i) := ha.trans (inter_subset_left.trans (include_cell _ _))
  have ac : shell a ⊆ avoid (miss (miss t j) l) :=
    ha.trans (inter_subset_right.trans ((include_cell _ _).trans (shrink _ _)))
  have ba : shell b ⊆ avoid A := hb'.trans (inter_subset_left.trans
    ((include_cell _ _).trans (shrink _ _)))
  have bc : shell b ⊆ avoid (miss (miss t j) l) :=
    hb'.trans (inter_subset_right.trans (include_cell _ _))
  have ca : shell c ⊆ avoid A := hc'.trans (inter_subset_left.trans (include_cell _ _))
  have cb : shell c ⊆ avoid B := hc'.trans (inter_subset_right.trans (include_cell _ _))
  have ab' : shell a ⊆ avoid B := ab.trans (shrink (hit (miss t i) b) _)
  have dba := hb.mono_right ab
  have dca := hc.mono_right ac
  have dcb := hc.mono_right bc
  let d : Idx → Disk := ![a,b,c]
  let st : Idx → Tag := ![A,B,C]
  have hs : ∀ i j, i ≠ j → Disjoint (shell (d i)) (shell (d j)) := by
    intro r s he
    fin_cases r <;> fin_cases s <;> first | exact False.elim (he rfl) | exact dba | exact dba.symm | exact dca | exact dca.symm | exact dcb | exact dcb.symm
  have hm : ∀ i j, i ≠ j → shell (d j) ⊆ avoid (st i) := by
    intro r s he
    fin_cases r <;> fin_cases s <;> first | exact False.elim (he rfl) | exact ab' | exact ac | exact ba | exact bc | exact ca | exact cb
  have hF : ∀ i, F (st i) := by
    intro r
    fin_cases r <;> first | exact ha₃ | exact hb₃ | exact hc₃
  have hmem : ∀ i, d i ∈ (st i).1 := by
    intro r
    fin_cases r
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_self _ _
  apply conflict hP (D := fun i => shell (d i)) (fun _ => isCompact_closedBall _ _)
    (fun _ => (convex_closedBall _ _).isPreconnected) hs _ hm
    (fun i => hpass _ (hF i) _ (hmem i))
  intro r hy
  obtain ⟨s,hne⟩ := exists_ne r
  exact hnear _ (hF s) (hm s r hne hy)

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
  (Q : Z → Set ℂ → Prop)

def actual (t : Tag) := {z | ∃ K, Q z K ∧ Describes t K}

def flag (t : Tag) := toMeasurable μ (actual Q t)

def core (t : Tag) := outside (fun i => (flag μ Q (miss t i))ᶜ)

lemma flag_meas (t : Tag) : MeasurableSet (flag μ Q t) := measurableSet_toMeasurable _ _

lemma core_meas (t : Tag) : Effros (core μ Q t) :=
  effros_outside fun _ => (flag_meas _ _ _).compl

lemma core_closed (t : Tag) (z : Z) : IsClosed (core μ Q t z) := closed_outside _ _

lemma activate {z : Z} {K : Set ℂ} {t : Tag} (hk : Q z K) (h : Describes t K) :
    z ∈ flag μ Q t := subset_toMeasurable _ _ ⟨K,hk,h⟩

lemma inside {z : Z} {K : Set ℂ} {t : Tag} (hK : Q z K) (hk : IsCompact K)
    (h : Describes t K) : core μ Q t z ⊆ K := by
  intro x hx
  by_contra hn
  obtain ⟨i,hi,_,hs⟩ := compact_cell hk.isClosed.isOpen_compl (show x ∈ Kᶜ from hn)
  exact hx i hi (activate μ Q hK (h.miss (disjoint_right.mpr fun _ hz => hs hz)))

lemma divide_meas (t u v : Tag) :
    MeasurableSet {z | Divide (fun w => z ∈ flag μ Q w) t u v} := by
  simp only [Divide,ofPred_exists]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases h : Disjoint (shell d) (avoid t) ∧ shell d ⊆ cell i ∩ cell j
  · simp only [h.1,h.2,true_and]
    exact (flag_meas _ _ _).inter ((flag_meas _ _ _).inter (flag_meas _ _ _))
  simp only [← and_assoc,h, false_and,ofPred_false,MeasurableSet.empty]

lemma divide {z : Z} {t u v : Tag} {K : Set ℂ} (hK : Q z K) (h : Describes t K)
    (hne : ¬ K ⊆ core μ Q u z ∪ core μ Q v z) :
    Divide (fun w => z ∈ flag μ Q w) t u v := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hne
  have aux (w : Tag) (hw : x ∉ core μ Q w z) :
      ∃ i, x ∈ cell i ∧ z ∈ flag μ Q (miss w i) := by
    by_contra! e
    exact hw e
  obtain ⟨i,hi,hi'⟩ := aux u fun e => hx' (Or.inl e)
  obtain ⟨j,hj,hj'⟩ := aux v fun e => hx' (Or.inr e)
  obtain ⟨d,hd,hd'⟩ := disk (((cell_open i).inter (cell_open j)).sdiff (avoid_closed t))
    (show x ∈ (cell i ∩ cell j) \ avoid t from ⟨⟨hi,hj⟩,disjoint_left.mp h.1 hx⟩)
  exact ⟨d,i,j,disjoint_left.mpr (fun _ e => (hd' e).2),hd'.trans sdiff_subset,
    activate μ Q hK (h.hit ⟨_,hx,hd⟩),hi',hj'⟩

open Tier
variable [IsFiniteMeasure μ]

/-- All three refinements are legitimate at once. No measurability of Q
is assumed. A successful finite pattern forces a measurable common closed
subset of the unknown compact, and hence a rank bound for that subset. -/
theorem ae_divide {P : Z → Patches} (hp : Family P)
    (hk : ∀ᵐ z ∂μ, ∀ K, Q z K → IsCompact K ∧ K ⊆ realm (P z))
    (hbad : ∀ b : Tier, ∀ᵐ z ∂μ, ∀ K, Q z K → ¬ b.Low (P z) K) :
    ∀ᵐ z ∂μ, ∀ t u v, z ∈ flag μ Q t → z ∈ flag μ Q u → z ∈ flag μ Q v →
      Divide (fun w => z ∈ flag μ Q w) t u v := by
  choose b hb using fun t => hp.bounded μ (core_meas μ Q t) (core_closed μ Q t)
  obtain ⟨a,ha⟩ := upper b
  have hlow (t : Tag) : ∀ᵐ z ∂μ, z ∈ flag μ Q t → a.Low (P z) (core μ Q t z) := by
    apply cover_le μ (hp.low_meas a (core_meas μ Q t) (core_closed μ Q t))
    filter_upwards [hb t,hk] with z hz h ⟨K,hK,hK'⟩
    have hs := inside μ Q hK (h K hK).1 hK'
    exact (hz ((h K hK).1.of_isClosed_subset (core_closed μ Q t z) hs)
      (hs.trans (h K hK).2)).up (ha t)
  refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ?_
  let E := (flag μ Q u)ᶜ ∪ (flag μ Q v)ᶜ ∪
    {z | Divide (fun w => z ∈ flag μ Q w) t u v}
  have he : MeasurableSet E :=
    ((flag_meas μ Q u).compl.union (flag_meas μ Q v).compl).union (divide_meas μ Q t u v)
  have him : actual Q t ≤ᵐ[μ] E := by
    filter_upwards [hlow u,hlow v,hbad a] with z hu hv hz ⟨K,hK,hK'⟩
    by_cases hzu : z ∈ flag μ Q u
    · by_cases hzv : z ∈ flag μ Q v
      · have hl := (hu hzu).union (hv hzv) (core_closed μ Q u z) (core_closed μ Q v z)
        exact Or.inr (divide μ Q hK hK' fun hs => hz K hK (hl.subset hs))
      exact Or.inl (Or.inr hzv)
    exact Or.inl (Or.inl hzu)
  filter_upwards [cover_le μ he him] with z hz ht hu hv
  exact (hz ht).resolve_left fun e => e.elim (fun hn => hn hu) (fun hn => hn hv)

/-- Universal compact clearance is a measurable implication that passes
from genuine patterns to their measure hulls. -/
theorem eliminate {P : Z → Patches} (hp : Family P)
    (hk : ∀ᵐ z ∂μ, ∀ K, Q z K → IsCompact K ∧ K ⊆ realm (P z))
    (hbad : ∀ b : Tier, ∀ᵐ z ∂μ, ∀ K, Q z K → ¬ b.Low (P z) K)
    {M : Z → Set (Set ℂ)} {I : Z → Set ℂ} {y : Z → ℂ}
    (hy : Measurable y)
    (ht : ∀ d t, NullMeasurableSet {z | Admits (M z) (I z) (y z) (shell d) (avoid t)} μ)
    (hnear : ∀ᵐ z ∂μ, ∀ K, Q z K → y z ∈ K)
    (hpass : ∀ᵐ z ∂μ, ∀ K, Q z K → ∀ t, Describes t K → ∀ d ∈ t.1,
       Admits (M z) (I z) (y z) (shell d) (avoid t)) :
    ∀ᵐ z ∂μ, Pads (M z) (I z) (y z) → ∀ K, ¬ Q z K := by
  have h1 : ∀ᵐ z ∂μ, ∀ t, z ∈ flag μ Q t → y z ∉ avoid t := by
    refine ae_all_iff.mpr fun t => ?_
    apply cover_le μ ((avoid_closed t).measurableSet.compl.preimage hy)
    filter_upwards [hnear] with z hz ⟨K,hK,hK'⟩
    exact disjoint_left.mp hK'.1 (hz K hK)
  have h2 : ∀ᵐ z ∂μ, ∀ t, z ∈ flag μ Q t → ∀ d ∈ t.1,
      Admits (M z) (I z) (y z) (shell d) (avoid t) := by
    have h2' : ∀ᵐ z ∂μ, ∀ t d, d ∈ t.1 → z ∈ flag μ Q t →
        Admits (M z) (I z) (y z) (shell d) (avoid t) := by
      refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun d => ?_
      by_cases hd : d ∈ t.1
      · have hsub : actual Q t ≤ᵐ[μ] {z | Admits (M z) (I z) (y z) (shell d) (avoid t)} := by
          filter_upwards [hpass] with z hz ⟨K,hK,hK'⟩
          exact hz K hK t hK' d hd
        exact (cover_le_null (ht d t) hsub).mono fun _ he _ => he
      exact Eventually.of_forall fun _ he => (hd he).elim
    exact h2'.mono fun _ h t e d hd => h t d hd e
  filter_upwards [ae_divide μ Q hp hk hbad,h1,h2] with z hz ha hb hP K hK
  have h₀ : Describes (∅,∅) K := by simp [Describes,avoid]
  exact three hP (fun t => z ∈ flag μ Q t) hz ha hb _ (activate μ Q hK h₀)

end Signs
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-!
# Measurability of avoiding prescribed compact sets

For each fixed rational open region the existence of a route in the
region is an analytic test. After those countably many observations
are made, a blocking compact set is itself an analytic witness.
-/

open Set Filter Topology TopologicalSpace MeasureTheory Metric
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel Triple

namespace Panel

variable {Z : Type} [MeasurableSpace Z] {A : Z → Set ℂ} {w : Z → ℂ}

lemma Effros.moving (h : Effros A) (hw : Measurable w) (r : ℝ) :
    MeasurableSet {z | (A z ∩ ball (w z) r).Nonempty} := by
  let R := {p : ℂ × ℂ | dist p.1 p.2 < r}
  let V := {t : Base × Base // cell t.1 ×ˢ cell t.2 ⊆ R}
  have he : {z | (A z ∩ ball (w z) r).Nonempty} =
      ⋃ i : V, Hit A (cell i.val.1) ∩ w ⁻¹' cell i.val.2 := by
    ext z
    constructor
    · rintro ⟨x,hx,hx'⟩
      have ho : IsOpen R := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
      obtain ⟨U,W,hU,hW,hxU,hxW,hs⟩ := isOpen_prod_iff.mp ho x (w z) hx'
      obtain ⟨i,hi,hi'⟩ := refine_cell hU hxU
      obtain ⟨j,hj,hj'⟩ := refine_cell hW hxW
      exact mem_iUnion.mpr ⟨⟨(i,j),(prod_mono hi' hj').trans hs⟩,⟨x,hx,hi⟩,hj⟩
    intro hz
    obtain ⟨i,⟨x,hx,hx'⟩,hw'⟩ := mem_iUnion.mp hz
    exact ⟨x,hx,i.property (show (x,w z) ∈ cell i.val.1 ×ˢ cell i.val.2 from ⟨hx',hw'⟩)⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (h _ (cell_open _)).inter
    ((cell_open _).measurableSet.preimage hw)

lemma Effros.countable {f : ℕ → Z → Set ℂ} (h : ∀ n, Effros (f n)) {g : Z → ℕ}
    (hg : Measurable g) : Effros (fun z => f (g z) z) := by
  intro U ho
  have he : Hit (fun z => f (g z) z) U = ⋃ n, g ⁻¹' {n} ∩ Hit (f n) U := by
    ext z
    simp [Hit]
  rw [he]
  exact MeasurableSet.iUnion fun n => ((measurableSet_singleton n).preimage hg).inter (h n _ ho)

end Panel

abbrev PadCode := Name × ℕ

structure Schedule (Z : Type) [MeasurableSpace Z] where
  valid : Set (Z × PadCode)
  meas : MeasurableSet valid
  value : Z × PadCode → Set ℂ
  observed : Effros value
  compact : ∀ p, IsCompact (value p)

namespace Schedule

variable {Z : Type} [MeasurableSpace Z] (S : Schedule Z)

def stack (z : Z) : Set (Set ℂ) :=
  {K | ∃ c, (z,c) ∈ S.valid ∧ K = S.value (z,c)}

lemma stored {z : Z} {K : Set ℂ} (hk : K ∈ S.stack z) : IsCompact K := by
  obtain ⟨c,_,rfl⟩ := hk
  exact S.compact _

def near (I : Z → Set ℂ) (y : Z → ℂ) (B : Set ℂ) (n : ℕ) (s : Finset Base) :=
  {z | ∃ L : Set ℂ, IsCompact L ∧ IsPreconnected L ∧ (∃ M ∈ S.stack z, L ⊆ M) ∧
    (L ∩ B).Nonempty ∧ L ⊆ region s ∧ (L ∩ (I z ∩ ball (y z) (1 / (n+1 : ℝ)))).Nonempty}

lemma test {I : Z → Set ℂ} {y : Z → ℂ} {B : Set ℂ} (hB : IsClosed B)
    (hy : Measurable y) {f : ℕ → Z → Set ℂ} (hi : ∀ z, I z = ⋃ j, f j z)
    (hm : ∀ j, Effros (f j)) (hc : ∀ j z, IsClosed (f j z))
    (n : ℕ) (s : Finset Base) :
    MeasurableSet {q : Z × (PadCode × Name) | (q.1,q.2.1) ∈ S.valid ∧
      IsPreconnected (Panel.read q.2.2) ∧ Panel.read q.2.2 ⊆ S.value (q.1,q.2.1) ∧
      (Panel.read q.2.2 ∩ B).Nonempty ∧ Panel.read q.2.2 ⊆ region s ∧
      (Panel.read q.2.2 ∩ (I q.1 ∩ ball (y q.1) (1 / (n+1 : ℝ)))).Nonempty} := by
  let Y := Z × (PadCode × Name)
  let L (q : Y) := Panel.read q.2.2
  let v (q : Y) := (q.1,q.2.1)
  have hv : Measurable v := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hL : Effros L := read_meas.pull (measurable_snd.comp measurable_snd)
  have hK (q) : IsCompact (L q) := read_compact _
  have hC (q) := (hK q).isClosed
  have hmid : MeasurableSet {q : Y | (L q ∩
      (I q.1 ∩ ball (y q.1) (1 / (n+1 : ℝ)))).Nonempty} := by
    have he : {q : Y | (L q ∩ (I q.1 ∩ ball (y q.1) (1 / (n+1 : ℝ)))).Nonempty} =
        ⋃ j, {q : Y | ((L q ∩ f j q.1) ∩ ball (y q.1) (1 / (n+1 : ℝ))).Nonempty} := by
      ext q
      constructor
      · rintro ⟨x,hx,hxI,hx'⟩
        rw [hi] at hxI
        obtain ⟨j,hj⟩ := mem_iUnion.mp hxI
        exact mem_iUnion.mpr ⟨j,x,⟨hx,hj⟩,hx'⟩
      intro h
      obtain ⟨j,x,⟨hx,hj⟩,hx'⟩ := mem_iUnion.mp h
      exact ⟨x,hx,by rw [hi]; exact mem_iUnion.mpr ⟨j,hj⟩,hx'⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => (hL.inter_closed ((hm j).pull measurable_fst)
      hC (fun _ => hc j _)).moving (hy.comp measurable_fst) _
  exact (S.meas.preimage hv).inter ((hL.preconnected hK).inter
    ((hL.sub (S.observed.pull hv) (fun _ => (S.compact _).isClosed)).inter
      ((hL.inter_closed (Effros.const B) hC (fun _ => hB)).nonempty.inter
        ((hL.in_open hK (region_open s)).inter hmid))))

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z] (μ : Measure Z) [IsFiniteMeasure μ]

theorem near_null {I : Z → Set ℂ} {y : Z → ℂ} {B : Set ℂ} (hB : IsClosed B)
    (hy : Measurable y) {f : ℕ → Z → Set ℂ} (hi : ∀ z, I z = ⋃ j, f j z)
    (hm : ∀ j, Effros (f j)) (hc : ∀ j z, IsClosed (f j z))
    (n : ℕ) (s : Finset Base) : NullMeasurableSet (S.near I y B n s) μ := by
  refine (null_projection μ (S.test hB hy hi hm hc n s)).congr (Eventually.of_forall ?_)
  intro z
  constructor
  · rintro ⟨⟨c,k⟩,hv,hl,hsub,hrest⟩
    exact ⟨_,read_compact k,hl,⟨_,⟨c,hv,rfl⟩,hsub⟩,hrest⟩
  rintro ⟨L,hk,hc,⟨M,⟨c,hv,rfl⟩,hsub⟩,hrest⟩
  obtain ⟨k,rfl⟩ := read_all hk
  exact ⟨(c,k),hv,hc,hsub,hrest⟩

theorem admits_null {I : Z → Set ℂ} {y : Z → ℂ} {B A : Set ℂ} (hB : IsClosed B)
    (hA : IsClosed A) (hy : Measurable y) {f : ℕ → Z → Set ℂ}
    (hi : ∀ z, I z = ⋃ j, f j z) (hm : ∀ j, Effros (f j)) (hc : ∀ j z, IsClosed (f j z)) :
    NullMeasurableSet {z | Admits (S.stack z) (I z) (y z) B A} μ := by
  let T n s := toMeasurable μ (S.near I y B n s)
  have hT : ∀ᵐ z ∂μ, ∀ n s, z ∈ T n s ↔ z ∈ S.near I y B n s :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun s =>
      (S.near_null μ hB hy hi hm hc n s).toMeasurable_ae_eq
  let Good := ⋂ n : ℕ, ⋃ s : Finset Base, {p | Disjoint (S.value p ∪ A) (region s)} ∩
    Prod.fst ⁻¹' T n s
  have hg : MeasurableSet Good := MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s =>
    ((S.observed.union (Effros.const A)).misses (region_open _)).inter
      ((measurableSet_toMeasurable _ _).preimage measurable_fst)
  refine (null_projection μ (S.meas.inter hg.compl)).compl.congr ?_
  filter_upwards [hT] with z hz
  constructor
  · intro h K hK n
    obtain ⟨c,hv,rfl⟩ := hK
    have hgood : (z,c) ∈ Good := by
      by_contra he
      exact h ⟨c,hv,he⟩
    obtain ⟨s,hd,ht⟩ := mem_iUnion.mp (mem_iInter.mp hgood n)
    obtain ⟨L,hk,hp,hpad,hb,hs,hx⟩ := (hz n s).mp ht
    exact ⟨L,hk,hp,hpad,hb,(disjoint_iff_inter_eq_empty.mpr
      (disjoint_iff_inter_eq_empty.mp hd)).symm.mono_left hs,hx⟩
  rintro h ⟨c,hv,hg'⟩
  apply hg'
  refine mem_iInter.mpr fun n => ?_
  obtain ⟨L,hk,hp,hpad,hb,hd,hx⟩ := h _ ⟨c,hv,rfl⟩ n
  obtain ⟨s,hs,hs'⟩ := refine_region hk ((S.compact _).isClosed.union hA).isOpen_compl
    (fun _ e => disjoint_left.mp hd e)
  exact mem_iUnion.mpr ⟨s,disjoint_right.mpr (fun _ he => hs' he),
    (hz n s).mpr ⟨L,hk,hp,hpad,hb,hs,hx⟩⟩

end Schedule
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-! # A countable family of transverse intervals

From a rational point on a rational line, move in one of the two
directions to the first hit of a closed patch. Compact subintervals
of the half-open interval have a cofinal countable family.
-/

open Set Filter Metric Topology TopologicalSpace MeasureTheory
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel Triple Transverse IntersectionAux

abbrev Sight := Bool × ℚ × Bool × ℚ × ℕ

namespace Sight

def turn (e : Bool) (t : ℝ) := if e then -t else t

lemma turn_invol (e : Bool) (t : ℝ) : turn e (turn e t) = t := by cases e <;> simp [turn]

lemma turn_dist (e : Bool) (t u : ℝ) : dist (turn e t) (turn e u) = dist t u := by
  cases e <;> simp [turn]

lemma axis_dist (d : Bool) (z w : ℂ) : dist (axis d z) (axis d w) = dist z w := by
  cases d
  · rfl
  simp [axis,Complex.dist_eq,Complex.norm_def,Complex.normSq_apply,add_comm]

theorem line_dist (d : Bool) (v : ℚ) (t u : ℝ) : dist (line d v t) (line d v u) = dist t u := by
  rw [line,line,axis_dist,dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← sub_mul,norm_mul,
    Complex.norm_I,mul_one,← Complex.ofReal_sub,Complex.norm_real]

variable (s : Sight)

def pos (t : ℝ) := line s.1 s.2.1 (turn s.2.2.1 t)
def coord (x : ℂ) := turn s.2.2.1 (axis s.1 x).im
def start : ℝ := (s.2.2.2.1 : ℝ)
def stop : ℝ := (s.2.2.2.2 : ℝ)

lemma pos_dist (t u : ℝ) : dist (s.pos t) (s.pos u) = dist t u := by
  rw [pos,pos,line_dist,turn_dist]

lemma continuous_pos : Continuous s.pos := (isometry_iff_dist_eq.mpr s.pos_dist).continuous

lemma continuous_coord : Continuous s.coord := by
  have he : Continuous (turn s.2.2.1) := by unfold turn; split <;> fun_prop
  exact he.comp (Complex.continuous_im.comp (axis_continuous s.1))

lemma inverse (t : ℝ) : s.coord (s.pos t) = t := by
  rw [coord,pos,line_im,turn_invol]

def candidates (A : Set ℂ) := insert s.stop {t : ℝ | s.start ≤ t ∧ s.pos t ∈ A}
def last (A : Set ℂ) := sInf (s.candidates A)
def head (A : Set ℂ) := s.pos (s.last A)
def trace (A : Set ℂ) := s.pos '' Ico s.start (s.last A)

lemma cand_nonempty (A : Set ℂ) : (s.candidates A).Nonempty := ⟨_,mem_insert _ _⟩

lemma below (A : Set ℂ) : BddBelow (s.candidates A) := by
  refine ⟨min s.start s.stop,?_⟩
  rintro t (rfl|ht)
  · exact min_le_right _ _
  exact (min_le_left _ _).trans ht.1

lemma last_eq {A : Set ℂ} {u : ℝ} (h : s.start ≤ u) (h' : u ≤ s.stop)
    (hh : s.pos u ∈ A) (ha : ∀ t ∈ Ico s.start u, s.pos t ∉ A) : s.last A = u := by
  refine le_antisymm (csInf_le (s.below _) (Or.inr ⟨h,hh⟩)) (le_csInf (s.cand_nonempty _) ?_)
  rintro t (rfl|ht)
  · exact h'
  exact not_lt.mp fun e => ha t ⟨ht.1,e⟩ ht.2

variable {Z : Type} [MeasurableSpace Z] {A : Z → Set ℂ}

lemma last_meas (ha : Effros A) (hc : ∀ z, IsClosed (A z)) :
    Measurable (fun z => s.last (A z)) := by
  apply measurable_of_Iio
  intro r
  by_cases hr : s.stop < r
  · have he : (fun z => s.last (A z)) ⁻¹' Iio r = univ := eq_univ_of_forall fun z =>
      (csInf_le (s.below _) (mem_insert _ _)).trans_lt hr
    rw [he]
    exact MeasurableSet.univ
  let J := {q : ℚ // (q : ℝ) < r}
  let D (q : J) := s.pos '' Icc s.start (q.val : ℝ)
  have he : (fun z => s.last (A z)) ⁻¹' Iio r = ⋃ q : J, Hit A (D q) := by
    ext z
    change sInf (s.candidates (A z)) < r ↔ _
    rw [csInf_lt_iff (s.below _) (s.cand_nonempty _)]
    constructor
    · rintro ⟨t,h|ht,ht'⟩
      · exact False.elim (hr ((mem_singleton_iff.mp h) ▸ ht'))
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht'
      exact mem_iUnion.mpr ⟨⟨q,hq'⟩,s.pos t,ht.2,t,⟨ht.1,hq.le⟩,rfl⟩
    intro hz
    obtain ⟨q,_,hx,t,ht,rfl⟩ := mem_iUnion.mp hz
    exact ⟨t,Or.inr ⟨ht.1,hx⟩,ht.2.trans_lt q.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    (ha.inter_closed (Effros.const (D q)) hc
      (fun _ => (isCompact_Icc.image s.continuous_pos).isClosed)).nonempty

lemma head_meas (ha : Effros A) (hc : ∀ z, IsClosed (A z)) :
    Measurable (fun z => s.head (A z)) := s.continuous_pos.measurable.comp (s.last_meas ha hc)

def clip (A : Set ℂ) (r : ℚ) :=
  if (r : ℝ) < s.last A then s.pos '' Icc s.start (r : ℝ) else ∅

lemma clip_compact (A : Set ℂ) (r : ℚ) : IsCompact (s.clip A r) := by
  unfold clip
  split
  · exact isCompact_Icc.image s.continuous_pos
  exact isCompact_empty

lemma clip_meas (ha : Effros A) (hc : ∀ z, IsClosed (A z)) (r : ℚ) :
    Effros (fun z => s.clip (A z) r) := by
  intro U _
  by_cases h : ((s.pos '' Icc s.start (r : ℝ)) ∩ U).Nonempty
  · have he : Hit (fun z => s.clip (A z) r) U = {z | (r : ℝ) < s.last (A z)} := by
      ext z
      simp only [Hit,clip,mem_ofPred_eq]
      split <;> simp_all
    rw [he]
    exact measurableSet_lt measurable_const (s.last_meas ha hc)
  have he : Hit (fun z => s.clip (A z) r) U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z
    simp only [Hit,clip,mem_ofPred_eq]
    split <;> simp_all
  rw [he]
  exact MeasurableSet.empty

lemma clip_sub (A : Set ℂ) (r : ℚ) : s.clip A r ⊆ s.trace A := by
  unfold clip
  split
  · rename_i h
    exact image_mono fun _ e => ⟨e.1,e.2.trans_lt h⟩
  exact empty_subset _

lemma clip_empty (A : Set ℂ) : ∃ r, s.clip A r = ∅ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s.last A)
  exact ⟨n,ite_eq_right (not_lt.mpr (by exact_mod_cast hn.le))⟩

lemma clip_advance (A : Set ℂ) (r t : ℚ) :
    ∃ q, s.clip A r ∪ s.clip A t = s.clip A q := by
  by_cases hr : (r : ℝ) < s.last A
  · by_cases ht : (t : ℝ) < s.last A
    · rcases le_total (r : ℝ) t with e|e
      · refine ⟨t,union_eq_self_of_subset_left ?_⟩
        simp only [clip,ite_eq_left ht,ite_eq_left hr]
        exact image_mono (Icc_subset_Icc_right e)
      refine ⟨r,union_eq_self_of_subset_right ?_⟩
      simp only [clip,ite_eq_left ht,ite_eq_left hr]
      exact image_mono (Icc_subset_Icc_right e)
    exact ⟨r,by simp [clip,ht]⟩
  exact ⟨t,by simp [clip,hr]⟩

lemma clip_cover {A K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ s.trace A) :
    ∃ r, K ⊆ s.clip A r := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨0,h.symm ▸ empty_subset _⟩
  obtain ⟨z,hz,hz'⟩ := hk.exists_isMaxOn h s.continuous_coord.continuousOn
  obtain ⟨t,ht,rfl⟩ := hs hz
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ht.2
  refine ⟨r,?_⟩
  rw [clip,ite_eq_left hr']
  intro y hy
  obtain ⟨u,hu,rfl⟩ := hs hy
  have he : s.coord (s.pos u) ≤ s.coord (s.pos t) := hz' hy
  rw [inverse,inverse] at he
  exact ⟨u,⟨hu.1,he.trans hr.le⟩,rfl⟩

lemma joined (A : Set ℂ) (r : ℝ) : Joined (s.trace A ∩ ball (s.head A) r) := by
  rintro _ ⟨⟨t,ht,rfl⟩,hr⟩ _ ⟨⟨u,hu,rfl⟩,hu'⟩
  rw [head,mem_ball,pos_dist] at hr hu'
  have hi : uIcc t u ⊆ Ico s.start (s.last A) ∩ ball (s.last A) r :=
    (ordConnected_Ico.inter (convex_ball _ _).ordConnected).uIcc_subset ⟨ht,hr⟩ ⟨hu,hu'⟩
  refine ⟨_,isCompact_uIcc.image s.continuous_pos,isPreconnected_uIcc.image _
    s.continuous_pos.continuousOn,mem_image_of_mem _ left_mem_uIcc,?_,
    mem_image_of_mem _ right_mem_uIcc⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨mem_image_of_mem _ (hi hv).1,by rw [head,mem_ball,pos_dist]; exact (hi hv).2⟩

lemma head_free (A : Set ℂ) : s.head A ∉ s.trace A := by
  rintro ⟨t,ht,he⟩
  have he' := congrArg s.coord he
  rw [head,inverse,inverse] at he'
  exact ht.2.ne he'

noncomputable def rat : ℕ → ℚ := (exists_surjective_nat ℚ).choose
lemma rat_onto : Function.Surjective rat := (exists_surjective_nat ℚ).choose_spec

lemma trace_eq (A : Set ℂ) : s.trace A = ⋃ n, s.clip A (rat n) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => s.clip_sub _ _)
  obtain ⟨r,hr⟩ := s.clip_cover isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨n,rfl⟩ := rat_onto r
  exact mem_iUnion.mpr ⟨n,hr (mem_singleton _)⟩

def oriented (d : Bool) (v : ℚ) (e : Bool) (t : ℝ) := line d v (turn e t)

lemma from_side {A J U : Set ℂ} {W : ℕ → Set ℂ}
    {d : Bool} {v : ℚ} {e : Bool} {l u : ℝ} (hlt : l < u)
    (hy : oriented d v e u ∈ A ∩ J ∩ U)
    (ho : IsOpen U) (hj : J ∩ U ⊆ A)
    (hmiss : ∀ t ∈ Ioo l u, oriented d v e t ∉ A)
    (hw : ∀ n, oriented d v e u ∈ closure (W n ∩ (oriented d v e '' Ioo l u))) :
    ∃ s : Sight, s.head A ∈ J ∧ Disjoint J (s.trace A) ∧
      ∀ n, s.head A ∈ closure (W n ∩ s.trace A) := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp ho _ hy.2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hlt (sub_lt_self u hr))
  obtain ⟨m,hm⟩ := exists_nat_gt u
  let b : Sight := (d,v,e,q,m)
  have he : b.last A = u :=
    b.last_eq hq'.le hm.le hy.1.1 (fun t ht => hmiss t ⟨((max_lt_iff.mp hq).1).trans_le ht.1,ht.2⟩)
  have hx : b.head A = b.pos u := congrArg b.pos he
  refine ⟨b,hx.symm ▸ hy.1.2,?_,?_⟩
  · rw [trace,he]
    refine disjoint_right.mpr ?_
    rintro _ ⟨t,ht,rfl⟩ h
    have ht' : (q : ℝ) ≤ t := ht.1
    apply hmiss t ⟨((max_lt_iff.mp hq).1).trans_le ht',ht.2⟩
    apply hj
    refine ⟨h,hs ?_⟩
    change dist (b.pos t) (b.pos u) < r
    rw [pos_dist,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    linarith [(max_lt_iff.mp hq).2]
  intro n
  rw [trace,hx,he]
  have hb : b.pos u ∈ closure (W n ∩ (b.pos '' Ioo l u)) := hw n
  have hv := isOpen_ball.closure_inter ⟨hb,mem_ball_self (sub_pos.mpr hq')⟩
  refine closure_mono ?_ hv
  rintro _ ⟨⟨hz,t,ht,rfl⟩,hbt⟩
  rw [mem_ball,pos_dist,Real.dist_eq] at hbt
  exact ⟨hz,t,⟨show (q : ℝ) ≤ t by linarith [(abs_lt.mp hbt).1],ht.2⟩,rfl⟩

lemma from_gap {A J U : Set ℂ} {W : ℕ → Set ℂ} {d : Bool} {v : ℚ}
    {l r a b : ℝ} {z : ℂ} (hg : Gap (line d v) A l r a b)
    (hz : z ∈ A ∩ J ∩ U) (ho : IsOpen U) (hj : J ∩ U ⊆ A)
    (hw : ∀ n, z ∈ closure (W n ∩ (line d v '' Ioo a b))) :
    ∃ s : Sight, s.head A ∈ J ∧ Disjoint J (s.trace A) ∧
      ∀ n, s.head A ∈ closure (W n ∩ s.trace A) := by
  have him : z ∈ line d v '' Icc a b :=
    closure_minimal (inter_subset_right.trans (image_mono Ioo_subset_Icc_self))
      (isCompact_Icc.image (line_continuous d v)).isClosed (hw 0)
  obtain ⟨t,ht,rfl⟩ := him
  rcases ht.1.eq_or_lt with h|h
  · subst t
    have he : oriented d v true (-a) = line d v a := by simp [oriented,turn]
    have hi : line d v '' Ioo a b ⊆ oriented d v true '' Ioo (-b) (-a) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨-x,⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩,by simp [oriented,turn]⟩
    apply from_side (neg_lt_neg hg.lt) (show oriented d v true (-a) ∈ A ∩ J ∩ U by rw [he]; exact hz)
      ho hj
    · intro x hx
      exact hg.free (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    intro n
    rw [he]
    exact closure_mono (inter_subset_inter_right _ hi) (hw n)
  have he : t = b := ht.2.eq_or_lt.resolve_right fun ht' => hg.free t ⟨h,ht'⟩ hz.1.1
  subst t
  exact from_side (d := d) (v := v) (e := false) hg.lt hz ho hj hg.free hw

end Sight
namespace Network.Layer

variable {E K B : Set ℂ} {R : Network E} (L : R.Layer K B)

/-- A nondegenerate limiting set comes with a mark and an interval
from a countable list. Its endpoint belongs to the limit, but the
whole half-open interval misses the limit. -/
theorem sight (he : K ⊆ E) (hf : ∀ j, Fine (R.patch j)) (hr : R.Linked)
    (hne : L.J.Nontrivial) :
    ∃ (j : ℕ) (s : Sight), s.head (R.patch j) ∈ L.J ∧
      Disjoint L.J (s.trace (R.patch j)) ∧
      ∀ n, s.head (R.patch j) ∈ closure (L.wing n ∩ s.trace (R.patch j)) := by
  obtain ⟨j,i,⟨w,hw,hw'⟩,hsub⟩ := interior_cell (L.sub.trans he) L.compact L.connected.nonempty R
  obtain ⟨y,hy,hy'⟩ := hne.exists_ne w
  have hwo : w ∈ cell i ∩ ({y} : Set ℂ)ᶜ := ⟨hw',Ne.symm hy'⟩
  obtain ⟨r,hp,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (((cell_open i).inter isOpen_compl_singleton).mem_nhds hwo)
  have hfar : y ∉ closedBall w r := fun h => (hs h).2 (mem_singleton _)
  have hnear : ((⋂ n, closure (L.wing n)) ∩ closedBall w r) ⊆ R.patch j := by
    rw [L.limit]
    exact fun _ h => hsub ⟨h.1,(hs h.2).1⟩
  have hmiss : ∀ᶠ n in atTop, Disjoint (L.wing n) (R.patch j) :=
    (eventually_ge_atTop (j+1)).mono fun _ hn => (L.escape j).mono_left (L.chain hn)
  obtain ⟨d,v,l,r',a,b,hg,t,ht,hg'⟩ := transverse (isCompact_closedBall w r) L.chain
    (hf j) hnear hmiss (by positivity : 0 < r/2) (L.local_links hr hp hw hy hfar)
  have ht' : t ∈ closedBall w r :=
    closure_minimal (inter_subset_left.trans inter_subset_right) isClosed_closedBall (hg' 0)
  have htJ : t ∈ L.J := by
    rw [← L.limit]
    exact mem_iInter.mpr fun n =>
      closure_mono (inter_subset_left.trans inter_subset_left) (hg' n)
  exact ⟨j,Sight.from_gap (W := L.wing) hg ⟨⟨ht.2,htJ⟩,(hs ht').1⟩
    (cell_open i) hsub (fun n => closure_mono
      (inter_subset_inter_left _ inter_subset_left) (hg' n))⟩

end Network.Layer

end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-! # Applying the private disk argument to a decreasing family of classes -/

open Set Filter Metric Topology TopologicalSpace MeasureTheory
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel Triple Transverse Signs

namespace Tier

abbrev View := Finset Base × Site × ℕ × Sight

namespace View

variable (v : View)

def interval (P : Patches) := v.2.2.2.trace (P v.2.2.1)
def point (P : Patches) := v.2.2.2.head (P v.2.2.1)
def bar (P : Patches) (r : ℚ) := v.2.2.2.clip (P v.2.2.1) r

def marked (a : Tier) (P : Patches) (K : Set ℂ) :=
  K = ∅ ∨ Link a P (region v.1) K ∧ (K ∩ site P v.2.1).Nonempty ∧ site P v.2.1 ⊆ K

def stock (a : Tier) (P : Patches) :=
  {M | ∃ K, v.marked a P K ∧ ∃ r, M = K ∪ v.bar P r}

variable {P : Patches} {a : Tier} {K L : Set ℂ}

lemma marked_empty (P : Patches) (a : Tier) : v.marked a P ∅ := Or.inl rfl

lemma marked_compact (hk : v.marked a P K) : IsCompact K := by
  rcases hk with rfl|h
  · exact isCompact_empty
  exact h.1.compact

lemma marked_union (hk : v.marked a P K) (hl : v.marked a P L) : v.marked a P (K ∪ L) := by
  rcases hk with rfl|⟨hK,⟨x,hx,hx'⟩,hk⟩
  · rw [empty_union]; exact hl
  rcases hl with rfl|⟨hL,_,hl⟩
  · rw [union_empty]; exact Or.inr ⟨hK,⟨_,hx,hx'⟩,hk⟩
  exact Or.inr ⟨hK.join hL hx (hl hx'),⟨x,Or.inl hx,hx'⟩,hk.trans subset_union_left⟩

lemma stock_empty (a : Tier) (P : Patches) : ∅ ∈ v.stock a P := by
  obtain ⟨r,hr⟩ := v.2.2.2.clip_empty (P v.2.2.1)
  exact ⟨∅,v.marked_empty P a,r,by rw [empty_union,bar,hr]⟩

lemma stock_compact (hk : K ∈ v.stock a P) : IsCompact K := by
  obtain ⟨L,hl,r,rfl⟩ := hk
  exact (v.marked_compact hl).union (Sight.clip_compact _ _ _)

lemma stock_union (hk : K ∈ v.stock a P) (hl : L ∈ v.stock a P) :
    K ∪ L ∈ v.stock a P := by
  obtain ⟨K,hK,r,rfl⟩ := hk
  obtain ⟨L,hL,t,rfl⟩ := hl
  obtain ⟨q,hq⟩ := v.2.2.2.clip_advance (P v.2.2.1) r t
  refine ⟨_,v.marked_union hK hL,q,?_⟩
  unfold bar
  rw [← hq]
  ac_rfl

lemma stock_line (hs : K ⊆ v.interval P) (hk : IsCompact K) :
    ∃ M ∈ v.stock a P, K ⊆ M := by
  obtain ⟨r,hr⟩ := v.2.2.2.clip_cover hk hs
  exact ⟨_,⟨∅,v.marked_empty _ _,r,rfl⟩,hr.trans subset_union_right⟩

lemma pads (h : ∀ K ∈ v.stock a P, v.point P ∉ K) :
    Pads (v.stock a P) (v.interval P) (v.point P) :=
  ⟨v.stock_empty _ _,fun _ hk => (v.stock_compact hk).isClosed,h,
    fun _ hk _ hl => v.stock_union hk hl,fun _ => v.stock_line,
    fun r _ => Sight.joined _ _ r⟩

def matchSet (a : Tier) (P : Patches) (J : Set ℂ) :=
  Charts P ∧ IsCompact J ∧ J ⊆ realm P ∧ v.point P ∈ J ∧
    (∀ t, Describes t J → ∀ d ∈ t.1,
      Admits (v.stock a P) (v.interval P) (v.point P) (shell d) (avoid t)) ∧
    ∀ b, Reflects a (b.after a) P → ¬ Low b P J

variable {Z : Type} [MeasurableSpace Z] {R : Z → Patches}

lemma marked_test (h : Family R) (a : Tier) :
    Test (fun z K => v.marked a (R z) K) := by
  intro Y _ g A hg ha hc
  exact ha.empty.union ((h.test_link _ (region_open _) hg ha hc).inter
    ((h.hit_site _ hg ha hc).inter (h.hold_site _ hg ha hc)))

lemma bars (h : Family R) (n : ℕ) : Effros (fun z => v.bar (R z) (Sight.rat n)) :=
  v.2.2.2.clip_meas (h.meas _) (fun _ => h.closed _ _) _

lemma tip (h : Family R) : Measurable (fun z => v.point (R z)) :=
  v.2.2.2.head_meas (h.meas _) (fun _ => h.closed _ _)

def schedule (h : Family R) (a : Tier) : Schedule Z where
  valid := {p | v.marked a (R p.1) (Panel.read p.2.1)}
  meas := v.marked_test h a measurable_fst
    (read_meas.pull (measurable_fst.comp measurable_snd)) (fun p => read_compact p.2.1)
  value := fun p => Panel.read p.2.1 ∪ v.bar (R p.1) (Sight.rat p.2.2)
  observed := (read_meas.pull (measurable_fst.comp measurable_snd)).union
    (Effros.countable (fun n => (v.bars h n).pull measurable_fst) (measurable_snd.comp measurable_snd))
  compact := fun _ => (read_compact _).union (Sight.clip_compact _ _ _)

lemma eq_stack (h : Family R) (a : Tier) (z : Z) :
    (v.schedule h a).stack z = v.stock a (R z) := by
  ext K
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,hc,Sight.rat c.2,rfl⟩
  rintro ⟨L,hL,r,rfl⟩
  obtain ⟨n,rfl⟩ := Sight.rat_onto r
  obtain ⟨c,rfl⟩ := read_all (v.marked_compact hL)
  exact ⟨(c,n),hL,rfl⟩

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z] (μ : Measure Z) [IsFiniteMeasure μ]

lemma route (h : Family R) (a : Tier) (d : Disk) (t : Tag) :
    NullMeasurableSet {z | Admits (v.stock a (R z)) (v.interval (R z))
        (v.point (R z)) (shell d) (avoid t)} μ := by
  have he := (v.schedule h a).admits_null (I := fun z => v.interval (R z)) μ
    (isClosed_closedBall (x := denseSeq ℂ d.1) (ε := (d.2 : ℝ))) (avoid_closed t)
    (v.tip h) (fun z => Sight.trace_eq _ _) (v.bars h)
    (fun j z => (Sight.clip_compact _ _ _).isClosed)
  simp_rw [v.eq_stack h] at he
  exact he

lemma forbid (h : Family R) {a : Tier}
    (href : ∀ b, Before a b → ∀ᵐ z ∂μ, Charts (R z) → Reflects a b (R z)) :
    ∀ᵐ z ∂μ, (∀ K ∈ v.stock a (R z), v.point (R z) ∉ K) →
      ∀ J, ¬ v.matchSet a (R z) J := by
  let Q (z : Z) := v.matchSet a (R z)
  have hbad : ∀ b, ∀ᵐ z ∂μ, ∀ K, Q z K → ¬ Low b (R z) K := by
    intro b
    filter_upwards [href (b.after a) (Before.after _ _)] with z hz K hk
    exact hk.2.2.2.2.2 b (hz hk.1)
  have he := eliminate μ Q h (Eventually.of_forall fun _ _ h' => ⟨h'.2.1,h'.2.2.1⟩)
    hbad (v.tip h) (v.route μ h a) (Eventually.of_forall fun _ _ h' => h'.2.2.2.1)
    (Eventually.of_forall fun _ _ h' => h'.2.2.2.2.1)
  exact he.mono fun _ hz h' => hz (v.pads h')

end View
namespace View
variable {P : Patches} {a : Tier} {v : View} {x : ℂ} {J H : Set ℂ}

lemma clear_stock (hxi : x ∈ site P v.2.1) (hs : Disjoint J (a.band P (region v.1) x))
    (hi : Disjoint J (v.interval P)) (hH : H ∈ v.stock a P) : Disjoint J H := by
  obtain ⟨K,hK,r,rfl⟩ := hH
  refine disjoint_union_right.mpr ⟨?_,hi.mono_right (Sight.clip_sub _ _ _)⟩
  rcases hK with rfl|⟨hl,_,ht⟩
  · exact disjoint_empty _
  exact hs.mono_right (hl.fills (ht hxi))

lemma store (hxi : x ∈ site P v.2.1)
    (hh : ∃ T, Link a P (region v.1) T ∧ site P v.2.1 ⊆ T)
    (hH : Link a P (region v.1) H) (hs : H ⊆ a.band P (region v.1) x) (he : H.Nonempty) :
    ∃ M ∈ v.stock a P, H ⊆ M := by
  obtain ⟨T,ht,ht'⟩ := hh
  obtain ⟨w,hw⟩ := he
  obtain ⟨A,hA,hxA,hwA⟩ := hs hw
  have hL := (ht.join hA (ht' hxi) hxA).join hH (Or.inr hwA) hw
  have hm : v.marked a P (T ∪ A ∪ H) :=
    Or.inr ⟨hL,⟨x,Or.inl (Or.inl (ht' hxi)),hxi⟩,ht'.trans
      (subset_union_left.trans subset_union_left)⟩
  exact ⟨_,⟨_,hm,0,rfl⟩,subset_union_right.trans subset_union_left⟩

end View

variable {a : Tier} {P : Patches} {K B : Set ℂ}
  {h : Before start.step a} {hp : Charts P} {hc : ∀ i, IsClosed (P i)}

theorem inventory (L : (network h hp hc).Layer K B) (he : K ⊆ realm P)
    (hn : L.J.Nontrivial) :
    ∃ v : View, (∀ H ∈ v.stock a P, v.point P ∉ H) ∧ v.matchSet a P L.J := by
  obtain ⟨m,hsep⟩ := L.separated
  obtain ⟨j,s,hj,hoff,hnear⟩ := L.sight he hp (network_linked h hp hc) hn
  let O n := region (L.site n)
  have hwm : L.a m ∈ realm P ∩ O m := (network h hp hc).sub (L.visit m)
  obtain ⟨i,hxi,hh⟩ := label h hp (region_open _) hwm
  let v : View := (L.site m,i,j,s)
  have hv {H} (hH : H ∈ v.stock a P) : Disjoint L.J H :=
    View.clear_stock (v := v) hxi hsep hoff hH
  refine ⟨v,fun _ hH => disjoint_left.mp (hv hH) hj,hp,L.compact,L.sub.trans he,hj,?_,
    fun _ hr => layer_not_low hr L⟩
  intro t ht d hd H hH n
  have hclosed := (v.stock_compact hH).isClosed.union (avoid_closed t)
  have hdis : Disjoint L.J (H ∪ avoid t) := disjoint_union_right.mpr ⟨hv hH,ht.1⟩
  obtain ⟨k,hk⟩ := L.approx _ hclosed.isOpen_compl (fun _ h' => disjoint_left.mp hdis h')
  let b := max m k
  have hbm : L.wing b ⊆ a.band P (O m) (L.a m) := L.chain (le_max_left m k)
  have hbk : L.wing b ⊆ (H ∪ avoid t)ᶜ :=
    fun _ hz => hk ((network h hp hc).sub (L.chain (le_max_right m k) hz)).2
  obtain ⟨x,hx,hxw,hxi'⟩ := mem_closure_iff.mp (hnear b) _ isOpen_ball
    (mem_ball_self (show 0 < 1 / (n+1 : ℝ) by positivity))
  obtain ⟨z,hz,hz'⟩ := ht.2 d hd
  obtain ⟨w,hw,hww⟩ := mem_closure_iff.mp (L.adhere b hz) _ (isOpen_ball (x := denseSeq ℂ d.1)) hz'
  obtain ⟨T,hT,hs,hxT,hwT⟩ := band_joined (a := a) (P := P) (U := O b) (z := L.a b) hxw hww
  have hs' := hs.trans hbm
  have hT' : Link a P (O m) T :=
    ⟨hT.compact,hT.conn,hs'.trans (band_sub.trans inter_subset_right),hT.low⟩
  exact ⟨T,hT.compact,hT.conn,View.store (v := v) hxi hh hT' hs' ⟨x,hxT⟩,
    ⟨w,hwT,ball_subset_closedBall hw⟩,disjoint_left.mpr (fun _ e => hbk (hs e)),⟨x,hxT,hxi',hx⟩⟩

def Complete (a : Tier) (P : Patches) :=
  ∀ ⦃K : Set ℂ⦄, K ⊆ realm P → IsCompact K → IsConnected K → Captures a P K

theorem complete_of_forbid (h : Before start.step a) (hp : Charts P) (hc : ∀ i, IsClosed (P i))
    (hr : Reflects a (start.step.after a) P)
    (hv : ∀ v : View, (∀ H ∈ v.stock a P, v.point P ∉ H) → ∀ J, ¬ v.matchSet a P J) :
    Complete a P := by
  have hand : NoLoss (network h hp hc) := by
    intro K B he ha hb F
    obtain ⟨L⟩ := Network.layer he ha hb F
    have hn : L.J.Nontrivial := by
      by_contra hn
      obtain ⟨x,hx⟩ := L.connected.nonempty
      obtain ⟨i,hi⟩ := mem_iUnion.mp (he (L.sub hx))
      have hs : L.J ⊆ P i := by
        intro y hy
        have hxy : x = y := by_contra fun e => hn ⟨x,hx,y,hy,e⟩
        exact hxy ▸ hi
      exact layer_not_low hr L (Low.of_patch (Before.refl _) i hs)
    obtain ⟨v,h1,h2⟩ := inventory L he hn
    exact hv v h1 _ h2
  exact fun _ hK hk hL => capture_all hand hK hk hL

variable {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z]
  [OpensMeasurableSpace Z] [T2Space Z] [StandardBorelSpace Z] [SecondCountableTopology Z]
  {R : Z → Patches}

/-- Under any given finite law, a single countable patch rank captures
all compact connections inside all open regions, almost surely. -/
theorem Family.complete (h : Family R) (μ : Measure Z) [IsFiniteMeasure μ] :
    ∃ a, Before start.step a ∧ ∀ᵐ z ∂μ, Charts (R z) → Complete a (R z) := by
  obtain ⟨a,ha,href⟩ := h.reflection μ
  have hv := ae_all_iff.mpr fun v : View => v.forbid μ h href
  refine ⟨a,ha,?_⟩
  filter_upwards [href _ (Before.after start.step a),hv] with z hz hw hp
  exact complete_of_forbid ha hp (h.closed z) (hz hp) hw

end Tier
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
