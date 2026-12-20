import Conjectures.BenGreen.GowersFixed.Leading

-- SPDX-License-Identifier: Apache-2.0

/-! Physical sublists and operations in the multilinear ideal. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

section
omit [Field K] [AddCommGroup V] [Module K V]

def core (E : SystemEq ι K V) (s : Finset ι) := E.filter (·.1 ⊆ s)
def low (E : SystemEq ι K V) (s : Finset ι) := E.filter (·.1 ⊂ s)
def level (E : SystemEq ι K V) (s : Finset ι) := E.filter (·.1 = s)

@[simp] lemma mem_core : e ∈ core E s ↔ e ∈ E ∧ e.1 ⊆ s := mem_filter
@[simp] lemma mem_low : e ∈ low E s ↔ e ∈ E ∧ e.1 ⊂ s := mem_filter
@[simp] lemma mem_level : e ∈ level E s ↔ e ∈ E ∧ e.1 = s := mem_filter

lemma core_sub : core E s ⊆ E := filter_subset _ _
lemma low_sub : low E s ⊆ E := filter_subset _ _
lemma level_sub : level E s ⊆ E := filter_subset _ _

lemma core_mono (h : E ⊆ F) : core E s ⊆ core F s := filter_subset_filter _ h
lemma low_mono (h : E ⊆ F) : low E s ⊆ low F s := filter_subset_filter _ h
lemma level_mono (h : E ⊆ F) : level E s ⊆ level F s := filter_subset_filter _ h

end

lemma core_valid (h : Valid s E) (t : Finset ι) : Valid t (core E t) :=
  fun _ he => ⟨(h _ (core_sub he)).1,(mem_core.mp he).2,(h _ (core_sub he)).2.2⟩

lemma low_proper (h : Valid s E) (t : Finset ι) : Proper t (low E t) := by
  refine ⟨fun e he => ⟨(h _ (low_sub he)).1,(mem_low.mp he).2.1,(h _ (low_sub he)).2.2⟩,
    fun e he => ne_of_ssubset (mem_low.mp he).2⟩

lemma proper_sub (h : Proper s E) (hF : F ⊆ E) : Proper s F :=
  ⟨h.1.mono Subset.rfl hF,fun _ hf => h.2 _ (hF hf)⟩

lemma proper_union (he : Proper s E) (hf : Proper s F) : Proper s (E ∪ F) :=
  ⟨he.1.union hf.1,fun e h => (mem_union.mp h).elim (he.2 e) (hf.2 e)⟩

lemma proper_empty : Proper s (∅ : SystemEq ι K V) := by simp [Proper,Valid]

lemma proper_lt (he : Proper s E) (ha : a ∈ E) : a.1 ⊂ s :=
  Finset.ssubset_iff_subset_ne.mpr ⟨(he.1 _ ha).2.1,he.2 _ ha⟩

lemma proper_up (h : Valid s E) (hs : s ⊂ t) : Proper t E :=
  ⟨h.mono hs.1 Subset.rfl,fun _ he => ne_of_ssubset (Finset.ssubset_of_subset_of_ssubset
    (h _ he).2.1 hs)⟩

lemma slots_mul (hf : Slots K s f) (hg : Slots K t g) (hd : Disjoint s t) :
    Slots K (s ∪ t) (f*g) := hf.times hg hd

lemma slot_one : Slots K ∅ (1 : (ι → V) → K) := by constructor <;> simp

lemma slot_const (hf : Slots K ∅ f) : f = f 0 • (1 : (ι → V) → K) := by
  ext x
  simpa using hf.same x 0 (by simp)

lemma belong_mem (he : e ∈ E) : Belongs E e.1 e.2 := by
  simpa only [mul_one] using Belongs.prod (s := e.1) (u := 1) he Subset.rfl
    (by rw [sdiff_self]; exact slot_one)

lemma belong_core (hf : Belongs E s f) : Belongs (core E s) s f := by
  induction hf with
  | zero => exact .zero
  | prod hx hi hu => exact .prod (mem_core.mpr ⟨hx,hi⟩) hi hu
  | add _ _ h h' => exact h.add h'

lemma belong_sub (hf : Belongs E s f) (hg : Belongs E s g) : Belongs E s (f-g) :=
  (ideal E s).sub_mem hf hg

lemma belong_mul (hf : Belongs E s f) (hg : Slots K t g) (hd : Disjoint s t) :
    Belongs E (s ∪ t) (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | @prod I a b hx hi hu =>
    rw [mul_assoc]
    apply Belongs.prod hx (hi.trans subset_union_left)
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.symm.mono_right hi)]
    exact slots_mul hu hg (hd.mono_left sdiff_subset)
  | add _ _ h h' => rw [add_mul]; exact h.add h'

lemma belong_times (hf : Belongs E t f) (ht : t ⊆ s) (hg : Slots K (s \ t) g) :
    Belongs E s (f*g) := by
  simpa only [union_sdiff_of_subset ht] using belong_mul hf hg sdiff_disjoint.symm

lemma belong_split (h : Belongs (E ∪ F) s f) :
    ∃ g h, Belongs E s g ∧ Belongs F s h ∧ f = g+h := by
  induction h with
  | zero => exact ⟨0,0,.zero,.zero,(zero_add _).symm⟩
  | @prod I a b hx hi hu =>
    rcases mem_union.mp hx with hx|hx
    · exact ⟨_,0,.prod hx hi hu,.zero,(add_zero _).symm⟩
    · exact ⟨0,_,.zero,.prod hx hi hu,(zero_add _).symm⟩
  | add _ _ h h' =>
    obtain ⟨g,h,hg,hh,rfl⟩ := h
    obtain ⟨a,b,ha,hb,rfl⟩ := h'
    exact ⟨_,_,hg.add ha,hh.add hb,by abel⟩

lemma belong_empty (h : Belongs (∅ : SystemEq ι K V) s f) : f = 0 := by
  induction h with
  | zero => rfl
  | prod hx _ _ => simp at hx
  | add _ _ h h' => rw [h,h',zero_add]

def Covers (F E : SystemEq ι K V) := ∀ e ∈ E, Belongs F e.1 e.2

lemma Covers.of_sub (h : E ⊆ F) : Covers F E := fun _ he => belong_mem (h he)
lemma Covers.refl (E : SystemEq ι K V) : Covers E E := .of_sub Subset.rfl

lemma Covers.apply (h : Covers F E) (hf : Belongs E s f) : Belongs F s f := by
  induction hf with
  | zero => exact .zero
  | prod hx hi hu => exact belong_times (h _ hx) hi hu
  | add _ _ h h' => exact h.add h'

lemma Covers.trans (h : Covers F E) (h' : Covers E G) : Covers F G :=
  fun _ he => h.apply (h' _ he)

lemma Covers.mono (h : Covers F E) (hF : F ⊆ G) (hE : D ⊆ E) : Covers G D :=
  fun _ he => (h _ (hE he)).extend hF

lemma Covers.join (h : Covers F E) (h' : Covers F G) : Covers F (E ∪ G) :=
  fun _ he => (mem_union.mp he).elim (h _) (h' _)

lemma Covers.low (h : Covers F E) (s : Finset ι) :
    Covers (Tensor.low F s) (Tensor.low E s) := by
  intro e he
  obtain ⟨he,hs⟩ := mem_low.mp he
  refine (belong_core (h _ he)).extend fun a ha => ?_
  obtain ⟨ha,ht⟩ := mem_core.mp ha
  exact mem_low.mpr ⟨ha,Finset.ssubset_of_subset_of_ssubset ht hs⟩

end BGFixed.Tensor

end

/-! Grouping a multilinear ideal expression by its generators. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

abbrev Form (ι K V : Type) := (ι → V) → K
abbrev Coeff (ι K V : Type) := Eqn ι K V → Form ι K V

def Good (E : SystemEq ι K V) (s : Finset ι) (P : Coeff ι K V) : Prop :=
  ∀ e ∈ E, Slots K (s \ e.1) (P e)

def comb (E : SystemEq ι K V) (P : Coeff ι K V) : Form ι K V :=
  ∑ e ∈ E, e.2 * P e

variable {P Q R : Coeff ι K V}

lemma Good.mono (h : Good E s P) (hF : F ⊆ E) : Good F s P :=
  fun _ he => h _ (hF he)

lemma Good.add (h : Good E s P) (h' : Good E s Q) : Good E s (P+Q) :=
  fun e he => (h e he).plus (h' e he)

lemma Good.sub (h : Good E s P) (h' : Good E s Q) : Good E s (P-Q) :=
  fun e he => (h e he).minus (h' e he)

lemma good_zero : Good E s 0 := fun _ _ => Slots.const_zero _

lemma comb_belong (hv : Valid s E) (h : Good E s P) (hf : Covers F E) :
    Belongs F s (comb E P) :=
  Belongs.sum fun e he => belong_times (hf _ he) (hv e he).2.1 (h e he)

lemma comb_slots (hv : Valid s E) (h : Good E s P) :
    Slots K s (comb E P) := (comb_belong hv h (.refl E)).slots hv

section
omit [DecidableEq ι] [AddCommGroup V] [Module K V]

lemma comb_add (E : SystemEq ι K V) (P Q : Coeff ι K V) :
    comb E (P+Q) = comb E P + comb E Q := by simp [comb,mul_add,sum_add_distrib]

lemma comb_sub (E : SystemEq ι K V) (P Q : Coeff ι K V) :
    comb E (P-Q) = comb E P - comb E Q := by simp [comb,mul_sub,sum_sub_distrib]

end
section
omit [AddCommGroup V] [Module K V]

lemma comb_union (P : Coeff ι K V) (hd : Disjoint E F) :
    comb (E ∪ F) P = comb E P + comb F P := sum_union hd

lemma comb_sdiff (P : Coeff ι K V) (hd : F ⊆ E) :
    comb (E \ F) P + comb F P = comb E P := sum_sdiff hd

lemma comb_erase (P : Coeff ι K V) (he : e ∈ E) :
    e.2 * P e + comb (E.erase e) P = comb E P :=
  Finset.add_sum_erase E (fun a => a.2 * P a) he

lemma comb_single (he : e ∈ E) (g : Form ι K V) :
    comb E (Pi.single e g) = e.2 * g := by
  rw [comb,sum_eq_single_of_mem _ he]
  · simp
  intro a _ ha
  rw [Pi.single_eq_of_ne ha,mul_zero]

omit [DecidableEq ι] in
lemma comb_zero : comb E (0 : Coeff ι K V) = 0 := by simp [comb]
end

lemma good_single (hg : Slots K (s \ e.1) g) : Good E s (Pi.single e g) := by
  intro a _
  by_cases ha : a = e
  · subst a
    simpa
  rw [Pi.single_eq_of_ne ha]
  exact Slots.const_zero _

lemma expand (hf : Belongs E s f) : ∃ P : Coeff ι K V, Good E s P ∧ f = comb E P := by
  induction hf with
  | zero => exact ⟨_,good_zero,comb_zero.symm⟩
  | @prod I a b hx _ hu => exact ⟨_,good_single (e := (I,a)) hu,(comb_single hx _).symm⟩
  | add _ _ h h' =>
    obtain ⟨P,hP,rfl⟩ := h
    obtain ⟨Q,hQ,rfl⟩ := h'
    exact ⟨_,hP.add hQ,(comb_add E P Q).symm⟩

lemma peel (hf : Belongs E s f) (he : e ∈ E) (hv : Valid s E) :
    ∃ u, Slots K (s \ e.1) u ∧ Belongs (E.erase e) s (f-e.2*u) := by
  obtain ⟨P,hP,rfl⟩ := expand hf
  refine ⟨_,hP e he,?_⟩
  rw [← comb_erase P he,add_sub_cancel_left]
  exact comb_belong (hv.mono Subset.rfl (erase_subset _ _))
    (hP.mono (erase_subset _ _)) (.refl _)

lemma belong_partition (hf : Belongs E s f) (hE : E ⊆ F ∪ G) :
    ∃ g, Belongs F s g ∧ Belongs G s (f-g) := by
  obtain ⟨g,h,hg,hh,rfl⟩ := belong_split (hf.extend hE)
  exact ⟨_,hg,by rwa [add_sub_cancel_left]⟩

lemma comb_scale (hv : Valid s E) (h : Good E s P) (ht : Slots K t g)
    (hd : Disjoint s t) : Good E (s ∪ t) (fun a => P a*g) := by
  intro a ha
  rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.symm.mono_right (hv a ha).2.1)]
  exact slots_mul (h a ha) ht (hd.mono_left sdiff_subset)

omit [DecidableEq ι] [AddCommGroup V] [Module K V] in
lemma comb_mul (E : SystemEq ι K V) (P : Coeff ι K V) (g : Form ι K V) :
    comb E (fun a => P a * g) = comb E P * g := by
  simp only [comb,sum_mul,mul_assoc]

end BGFixed.Tensor

end

/-! Relative partition rank, defined using only witnesses of bounded length. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

def Short (E : SystemEq ι K V) (s : Finset ι) (f : Form ι K V) (r : ℕ) : Prop :=
  ∃ F, Proper s F ∧ F.card ≤ r ∧ Belongs (E ∪ F) s f

abbrev SmallPR (s : Finset ι) (f : Form ι K V) (r : ℕ) := Short ∅ s f r

lemma short_zero : Short E s 0 r := ⟨∅,proper_empty,by simp,.zero⟩

lemma short_mem (h : Belongs E s f) : Short E s f r :=
  ⟨∅,proper_empty,by simp,h.extend subset_union_left⟩

lemma short_iff : Short E s f 0 ↔ Belongs E s f := by
  refine ⟨?_,short_mem⟩
  rintro ⟨F,_,hF,hf⟩
  rw [Nat.le_zero,card_eq_zero] at hF
  simpa [hF] using hf

lemma Short.le (h : Short E s f m) (h' : m ≤ n) : Short E s f n := by
  obtain ⟨F,hF,hc,hf⟩ := h
  exact ⟨F,hF,hc.trans h',hf⟩

lemma Short.cover (h : Short E s f m) (h' : Covers F E) : Short F s f m := by
  obtain ⟨G,hG,hc,hf⟩ := h
  exact ⟨G,hG,hc,((h'.mono subset_union_left Subset.rfl).join
    (.of_sub subset_union_right)).apply hf⟩

lemma Short.extend (h : Short E s f m) (h' : E ⊆ F) : Short F s f m :=
  h.cover (.of_sub h')

lemma Short.slots (h : Short E s f r) (he : Valid t E) : Slots K s f := by
  obtain ⟨F,hF,_,hf⟩ := h
  exact hf.slots ((he.mono (subset_union_left (s₂ := s)) Subset.rfl).union
    (hF.1.mono subset_union_right Subset.rfl))

lemma Short.scale (h : Short E s f r) (c : K) : Short E s (c • f) r := by
  obtain ⟨F,hF,hc,hf⟩ := h
  exact ⟨F,hF,hc,hf.scale c⟩

lemma Short.add (h : Short E s f m) (h' : Short E s g n) : Short E s (f+g) (m+n) := by
  obtain ⟨F,hF,hc,hf⟩ := h
  obtain ⟨G,hG,hc',hg⟩ := h'
  exact ⟨F ∪ G,proper_union hF hG,(card_union_le ..).trans (Nat.add_le_add hc hc'),
    (hf.extend (union_subset_union Subset.rfl subset_union_left)).add
      (hg.extend (union_subset_union Subset.rfl subset_union_right))⟩

lemma Short.neg (h : Short E s f m) : Short E s (-f) m := by
  simpa using h.scale (-1)

lemma Short.sub (h : Short E s f m) (h' : Short E s g n) : Short E s (f-g) (m+n) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma Short.shift (h : Short E s f m) (h' : Belongs E s (g-f)) : Short E s g m := by
  simpa using (short_mem (r := 0) h').add h

lemma smallPR (hp : Proper s F) (hf : Belongs F s f) : SmallPR s f F.card :=
  ⟨F,hp,le_rfl,hf.extend subset_union_right⟩

lemma SmallPR.out (h : SmallPR s f r) : ∃ F, Proper s F ∧ F.card ≤ r ∧ Belongs F s f := by
  simpa only [SmallPR,Short,empty_union] using h

lemma Short.split (h : Short E s f r) :
    ∃ g, Belongs E s (f-g) ∧ SmallPR s g r := by
  obtain ⟨F,hF,hc,hf⟩ := h
  obtain ⟨g,a,hg,ha,rfl⟩ := belong_split hf
  exact ⟨a,by simpa using hg,(smallPR hF ha).le hc⟩

lemma short_unary (hs : s.card ≤ 1) (h : Short E s f r) : Belongs E s f := by
  obtain ⟨F,hF,_,hf⟩ := h
  apply hf.extend
  refine union_subset Subset.rfl fun a ha => ?_
  have := card_pos.mpr (hF.1 _ ha).1
  have := card_lt_card (proper_lt hF ha)
  omega

lemma Short.lower (hf : Short E s f r) (hs : s ⊂ t) (hg : Slots K (t \ s) g) :
    Short E t (f*g) r := by
  obtain ⟨F,hF,hc,h⟩ := hf
  exact ⟨F,proper_up hF.1 hs,hc,belong_times h hs.1 hg⟩

lemma Short.sum {α : Type} {S : Finset α} {Z : α → Form ι K V} {w : α → ℕ}
    (hz : ∀ x ∈ S, Short E s (Z x) (w x)) :
    Short E s (∑ x ∈ S, Z x) (∑ x ∈ S, w x) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact short_zero
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (hz _ (mem_insert_self ..)).add (ih fun _ hx => hz _ (mem_insert_of_mem hx))

lemma smallPR_pair (ha : Slots K I f) (hb : Slots K (s \ I) g) (h : I ⊂ s)
    (hi : I.Nonempty) : SmallPR s (f*g) 1 := by
  have hp : Proper s {((I,f) : Eqn ι K V)} := by
    constructor
    · intro e he
      rw [mem_singleton.mp he]
      exact ⟨hi,h.1,ha⟩
    intro e he
    rw [mem_singleton.mp he]
    exact ne_of_ssubset h
  exact (smallPR hp (.prod (mem_singleton_self _) h.1 hb)).le (by simp)

end BGFixed.Tensor

end

/-! Independence measured by the cost of eliminating arbitrary sets of pivots. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

def Robust (E : SystemEq ι K V) (I : Finset ι) (L : ℕ) : Prop :=
  ∀ D, D ⊆ level E I → ∀ {X : Type} [AddCommGroup X] [Module K X] [Fintype X]
    (Z : X →ₗ[K] Form ι K V) (r : ℕ),
    (∀ x, Short (low E I) I (Z x) r) →
    (∀ e ∈ D, ∃ x, Belongs (E \ D) I (e.2 - Z x)) →
    r ≤ L*D.card → D = ∅

def Strong (E : SystemEq ι K V) (L : ℕ) : Prop := ∀ I, Robust E I L

def Det (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V] (L C : ℕ) : Prop :=
  ∀ E : SystemEq ι K V, Proper s E → Strong E L →
  ∀ {X : Type} [AddCommGroup X] [Module K X] [Fintype X]
    (Z : X →ₗ[K] Form ι K V) (r : ℕ), (∀ x, Short E s (Z x) r) →
  ∃ F, Proper s F ∧ F.card ≤ C*r ∧ ∀ x, Belongs (E ∪ F) s (Z x)

def DetUp (ι K V : Type) [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
    (d L C : ℕ) : Prop := ∀ s : Finset ι, s.card ≤ d → Det s K V L C

lemma Robust.mono (h : Robust E I m) (hF : F ⊆ E) (hn : n ≤ m) : Robust F I n := by
  intro D hD X _ _ _ Z r hz hd hc
  apply h D (hD.trans (level_mono hF)) Z r (fun x => (hz x).extend (low_mono hF)) _
    (hc.trans (Nat.mul_le_mul_right _ hn))
  intro e he
  obtain ⟨x,hx⟩ := hd e he
  exact ⟨x,hx.extend (sdiff_subset_sdiff hF Subset.rfl)⟩

lemma Strong.mono (h : Strong E m) (hF : F ⊆ E) (hn : n ≤ m) : Strong F n :=
  fun I => (h I).mono hF hn

lemma Strong.sub (h : Strong E m) (hF : F ⊆ E) : Strong F m := h.mono hF le_rfl

lemma Robust.trivial (h : ∀ e ∈ E, e.1 ≠ I) : Robust E I m := by
  intro D hD _ _ _ _ _ _ _ _ _
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨he,hI⟩ := mem_level.mp (hD he)
  exact h e he hI

lemma strong_empty : Strong (∅ : SystemEq ι K V) m :=
  fun _ => .trivial (by simp)

lemma strong_inside (h : ∀ I, I ⊂ s → Robust E I m) : Strong (low E s) m := by
  intro I
  by_cases hi : I ⊂ s
  · exact (h I hi).mono low_sub le_rfl
  refine .trivial fun e he heq => hi ?_
  rw [← heq]
  exact (mem_low.mp he).2

lemma Det.mono (h : Det s K V m n) (hk : m ≤ k) (hr : n ≤ r) : Det s K V k r := by
  intro E hp hs X _ _ _ Z a hz
  obtain ⟨F,hF,hc,hz'⟩ := h E hp (hs.mono Subset.rfl hk) Z a hz
  exact ⟨F,hF,hc.trans (Nat.mul_le_mul_right _ hr),hz'⟩

lemma det_one (h : s.card ≤ 1) : Det s K V m n := by
  intro E _ _ X _ _ _ Z r hz
  exact ⟨∅,proper_empty,by simp,fun x => (short_unary h (hz x)).extend subset_union_left⟩

lemma Robust.bound (h : Robust E I m) (hD : D ⊆ level E I)
    {X : Type} [AddCommGroup X] [Module K X] [Fintype X] (Z : X →ₗ[K] Form ι K V)
    (hz : ∀ x, Short (low E I) I (Z x) r)
    (hd : ∀ e ∈ D, ∃ x, Belongs (E \ D) I (e.2 - Z x)) :
    m * D.card ≤ r := by
  by_cases hr : r ≤ m * D.card
  · rw [h _ hD Z r hz hd hr]
    simp
  omega

lemma Robust.independent (h : Robust E I m) (he : e ∈ E) (hi : e.1 = I) :
    ¬ Belongs (E.erase e) I e.2 := by
  intro hb
  have hm : ({e} : SystemEq ι K V) ⊆ level E I := singleton_subset_iff.mpr
    (mem_level.mpr ⟨he,hi⟩)
  have heq := h _ hm (0 : (Fin 0 → K) →ₗ[K] Form ι K V) 0
    (fun _ => short_zero) (by
      intro a ha
      rw [mem_singleton.mp ha]
      exact ⟨0,by simpa [sdiff_singleton_eq_erase] using hb⟩) (Nat.zero_le _)
  simp at heq

lemma Strong.independent (h : Strong E m) (he : e ∈ E) :
    ¬ Belongs (E.erase e) e.1 e.2 := (h _).independent he rfl

lemma not_robust (h : ¬ Robust E I m) :
    ∃ D, D ⊆ level E I ∧ D.Nonempty ∧
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module K X) (_ : Fintype X)
        (Z : X →ₗ[K] Form ι K V),
        (∀ x, Short (low E I) I (Z x) (m*D.card)) ∧
        ∀ e ∈ D, ∃ x, Belongs (E \ D) I (e.2 - Z x) := by
  unfold Robust at h
  push Not at h
  obtain ⟨D,hD,X,ha,hb,hc,Z,r,hz,hd,hr,hne⟩ := h
  exact ⟨D,hD,hne,X,ha,hb,hc,Z,fun x => (hz x).le hr,hd⟩

end BGFixed.Tensor

end

/-! Two weighted counts, on all rows and on the rows outside a lower set. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

def Down (L : Finset ι → Prop) := ∀ ⦃I J⦄, L I → J ⊆ I → L J

def outside (L : Finset ι → Prop) (E : SystemEq ι K V) : SystemEq ι K V :=
  E.filter fun a => ¬ L a.1

def price (b : ℕ) (E : SystemEq ι K V) : ℕ := ∑ e ∈ E, b ^ e.1.card

variable {L : Finset ι → Prop} {b : ℕ}
section
omit [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]

@[simp] lemma mem_outside : e ∈ outside L E ↔ e ∈ E ∧ ¬ L e.1 := mem_filter
lemma outside_sub : outside L E ⊆ E := filter_subset _ _
lemma outside_mono (h : E ⊆ F) : outside L E ⊆ outside L F := filter_subset_filter _ h

lemma price_mono (b : ℕ) (h : E ⊆ F) : price b E ≤ price b F := sum_le_sum_of_subset h
lemma price_empty : price b (∅ : SystemEq ι K V) = 0 := sum_empty

lemma card_price (hb : 0 < b) (E : SystemEq ι K V) : E.card ≤ price b E := by
  calc E.card = ∑ _ ∈ E, 1 := (by simp)
       _ ≤ _ := sum_le_sum fun _ _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hb.ne')

lemma price_bound (hb : 0 < b) (h : ∀ e ∈ E, e.1.card ≤ n) :
    price b E ≤ b^n * E.card := by
  simpa only [price,smul_eq_mul,mul_comm] using sum_le_card_nsmul E
    (fun e => b ^ e.1.card) (b^n) fun e he => Nat.pow_le_pow_right hb (h e he)

lemma price_uniform (b : ℕ) (h : ∀ e ∈ E, e.1 = I) :
    price b E = b^I.card * E.card := by
  unfold price
  rw [sum_congr rfl (g := fun _ => b^I.card) fun e he => by rw [h e he],sum_const,
    smul_eq_mul,mul_comm]

lemma price_drop (hb : 0 < b) (hD : ∀ e ∈ D, e.1 = I) (hne : D.Nonempty)
    (hF : ∀ e ∈ F, e.1 ⊂ I) (h : F.card ≤ k*D.card) (hk : k < b) :
    price b F < price b D := by
  rw [price_uniform b hD]
  by_cases hi : I.card = 0
  · have hf : F = ∅ := eq_empty_of_forall_notMem fun e he => by
      have := card_lt_card (hF e he)
      omega
    simpa [hf,price,hi] using card_pos.mpr hne
  calc price b F ≤ b^(I.card-1) * F.card := price_bound hb fun e he => by
         have := card_lt_card (hF e he)
         omega
       _ < b^(I.card-1) * (b * D.card) := Nat.mul_lt_mul_of_pos_left
         (h.trans_lt (Nat.mul_lt_mul_of_pos_right hk (card_pos.mpr hne))) (by positivity)
       _ = _ := by rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]

lemma price_outside_drop (hL : Down L) (hD : ∀ e ∈ D, e.1 = I)
    (hF : ∀ e ∈ F, e.1 ⊂ I) (h : price b F ≤ price b D) :
    price b (outside L F) ≤ price b (outside L D) := by
  by_cases hi : L I
  · have hf : outside L F = ∅ := eq_empty_of_forall_notMem fun e he =>
      (mem_outside.mp he).2 (hL hi (hF e (outside_sub he)).1)
    rw [hf,price_empty]; exact Nat.zero_le _
  have hd : outside L D = D := Subset.antisymm outside_sub fun e he =>
    mem_outside.mpr ⟨he,by rwa [hD e he]⟩
  rw [hd]
  exact (price_mono b outside_sub).trans h
end

section
omit [Field K] [AddCommGroup V] [Module K V]

lemma price_union (b : ℕ) (E F : SystemEq ι K V) :
    price b (E ∪ F) ≤ price b E + price b F := by
  unfold price
  rw [← sum_union_inter]
  exact Nat.le_add_right ..

lemma price_sdiff (b : ℕ) (h : D ⊆ E) : price b (E \ D) + price b D = price b E := sum_sdiff h

lemma outside_union (L : Finset ι → Prop) (E F : SystemEq ι K V) :
    outside L (E ∪ F) = outside L E ∪ outside L F := filter_union _ _ _

lemma outside_sdiff (L : Finset ι → Prop) (E D : SystemEq ι K V) :
    outside L (E \ D) = outside L E \ outside L D := by ext; simp; tauto

lemma price_swap (hD : D ⊆ E) (h : price b F ≤ price b D) :
    price b ((E \ D) ∪ F) ≤ price b E := by
  rw [← price_sdiff b hD]
  exact (price_union ..).trans (Nat.add_le_add_left h _)

lemma price_swap_lt (hD : D ⊆ E) (h : price b F < price b D) :
    price b ((E \ D) ∪ F) < price b E := by
  rw [← price_sdiff b hD]
  exact (price_union ..).trans_lt (Nat.add_lt_add_left h _)

lemma price_swap_out (hD : D ⊆ E) (h : price b (outside L F) ≤ price b (outside L D)) :
    price b (outside L ((E \ D) ∪ F)) ≤ price b (outside L E) := by
  rw [outside_union,outside_sdiff]
  exact price_swap (outside_mono hD) h

end

lemma price_valid (hb : 0 < b) (he : Valid s E) : price b E ≤ b^s.card * E.card :=
  price_bound hb fun _ h => card_le_card (he _ h).2.1

lemma price_out_valid (hb : 0 < b) (L : Finset ι → Prop) (he : Valid s E) :
    price b (outside L E) ≤ b^s.card * E.card :=
  (price_mono _ outside_sub).trans (price_valid hb he)

end BGFixed.Tensor

end

/-! A failure of independence gives a descent in both weighted counts. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

lemma minimize {α : Type} {P : α → Prop} (h : ∃ a, P a) (w : α → ℕ) :
    ∃ a, P a ∧ ∀ b, P b → w a ≤ w b := by
  have hex : ∃ n, ∃ a, P a ∧ w a = n := by
    obtain ⟨a,ha⟩ := h
    exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hex
  exact ⟨a,ha,fun b hb => he.trans_le (Nat.find_min' hex ⟨b,hb,rfl⟩)⟩

def Ready (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (M b : ℕ) : Prop :=
  0 < b ∧ ∀ I, I ⊂ s → ∃ C, C*M < b ∧ Det I K V M C

variable {M b : ℕ} {L : Finset ι → Prop}

lemma cheaper (h : Ready s K V M b) (hp : Proper s E) (hs : ¬ Strong E M) (hd : Down L) :
    ∃ F, Proper s F ∧ Covers F E ∧ price b F < price b E ∧
      price b (outside L F) ≤ price b (outside L E) := by
  unfold Strong at hs
  push Not at hs
  obtain ⟨I,hI,hi⟩ := minimize hs card
  have hlow : Strong (low E I) M := by
    refine strong_inside fun J hj => ?_
    by_contra he
    exact (card_lt_card hj).not_ge (hi J he)
  obtain ⟨D,hD,hne,X,ha,hb,hc,Z,hZ,hkill⟩ := not_robust hI
  have he : D ⊆ E := hD.trans level_sub
  have hlev : ∀ e ∈ D, e.1 = I := fun _ he => (mem_level.mp (hD he)).2
  have htop : I ⊂ s := by
    obtain ⟨e,he'⟩ := hne
    rw [← hlev e he']
    exact proper_lt hp (he he')
  obtain ⟨C,hC,hdet⟩ := h.2 I htop
  obtain ⟨F,hF,hfc,hcap⟩ := hdet _ (low_proper hp.1 I) hlow Z _ hZ
  have hdrop : price b F < price b D :=
    price_drop h.1 hlev hne (fun _ he => proper_lt hF he)
      (hfc.trans_eq (mul_assoc ..).symm) hC
  refine ⟨(E \ D) ∪ F,proper_union (proper_sub hp sdiff_subset) (proper_up hF.1 htop),?_,
    price_swap_lt he hdrop,price_swap_out he (price_outside_drop hd hlev
      (fun _ hf => proper_lt hF hf) hdrop.le)⟩
  intro e hx
  by_cases hy : e ∈ D
  · obtain ⟨x,hx'⟩ := hkill e hy
    rw [hlev e hy,← sub_add_cancel e.2 (Z x)]
    refine (hx'.extend subset_union_left).add ((hcap x).extend
      (union_subset_union ?_ Subset.rfl))
    intro a ha
    obtain ⟨ha,hlt⟩ := mem_low.mp ha
    exact mem_sdiff.mpr ⟨ha,fun hd => ne_of_ssubset hlt (hlev _ hd)⟩
  exact belong_mem (mem_union_left _ (mem_sdiff.mpr ⟨hx,hy⟩))

def Preferred (A E : SystemEq ι K V) : Prop :=
  ∀ e ∈ A, Belongs ((A ∩ E) ∪ low E e.1) e.1 e.2

lemma Preferred.covers (h : Preferred A E) : Covers E A :=
  fun _ he => (h _ he).extend (union_subset inter_subset_right low_sub)

def Stable (s : Finset ι) (A : SystemEq ι K V) (b : ℕ) (L : Finset ι → Prop)
    (E : SystemEq ι K V) : Prop :=
  Proper s E ∧ Covers E A ∧ price b (outside L E) ≤ price b (outside L A)

lemma stable_self (hp : Proper s E) (b : ℕ) (L : Finset ι → Prop) :
    Stable s E b L E := ⟨hp,.refl _,le_rfl⟩

lemma Stable.lift (h : Stable s A b L E) (hF : Proper s F) (hcov : Covers F E)
    (hout : price b (outside L F) ≤ price b (outside L E)) :
    Stable s A b L F := ⟨hF,hcov.trans h.2.1,hout.trans h.2.2⟩

lemma Stable.strong (h : Stable s A b L E) (hR : Ready s K V M b) (hd : Down L)
    (hmin : ∀ F, Stable s A b L F → price b E ≤ price b F) : Strong E M := by
  by_contra hs
  obtain ⟨F,hF,hcov,hp,ho⟩ := cheaper hR h.1 hs hd
  exact hp.not_ge (hmin F (h.lift hF hcov ho))

end BGFixed.Tensor

end

/-! Exchanging generators at one support and retaining old rows first. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {b M : ℕ} {P : Coeff ι K V}

lemma leading_term (hP : Good E I P) (ha : a ∈ E) (hi : a.1 = I) :
    a.2 * P a = P a 0 • a.2 := by
  have hl : Slots K ∅ (P a) := by
    have hv := hP a ha
    rw [hi,sdiff_self] at hv
    exact hv
  conv => lhs; rw [slot_const hl]
  rw [mul_smul_comm,mul_one]

def swapIn (E : SystemEq ι K V) (a e : Eqn ι K V) : SystemEq ι K V := (E \ {a}) ∪ {e}

lemma swap_cover (hv : Valid s E) (ha : a ∈ core E e.1) (hi : a.1 = e.1)
    (hP : Good (core E e.1) e.1 P) (he : e.2 = comb (core E e.1) P) (hc : P a 0 ≠ 0) :
    Covers (swapIn E a e) E := by
  have hsub : (core E e.1).erase a ⊆ swapIn E a e := by
    intro z hz
    obtain ⟨hz,hx⟩ := mem_erase.mp hz
    exact mem_union_left _ (mem_sdiff.mpr ⟨core_sub hx,by simpa using hz⟩)
  have hr := comb_belong ((core_valid hv e.1).mono Subset.rfl (erase_subset a _))
    (hP.mono (erase_subset a _)) (.of_sub hsub)
  have hx := belong_mem (show e ∈ swapIn E a e from mem_union_right _ (mem_singleton_self _))
  rw [he,← comb_erase _ ha,leading_term hP ha hi] at hx
  have hz := (belong_sub hx hr).scale (P a 0)⁻¹
  rw [add_sub_cancel_right,inv_smul_smul₀ hc] at hz
  intro z h
  by_cases hza : z = a
  · rwa [hza,hi]
  exact belong_mem (mem_union_left _ (mem_sdiff.mpr ⟨h,by simpa using hza⟩))

lemma swap_or_old (hv : Valid s E) (hb : Belongs E e.1 e.2) :
    Belongs ((A ∩ E) ∪ low E e.1) e.1 e.2 ∨
    ∃ a ∈ E, a ∉ A ∧ a.1 = e.1 ∧ Covers (swapIn E a e) E := by
  obtain ⟨P,hP,he⟩ := expand (belong_core hb)
  by_cases hc : ∃ a ∈ core E e.1, a ∉ A ∧ a.1 = e.1 ∧ P a 0 ≠ 0
  · obtain ⟨a,ha,hne,hi,hc⟩ := hc
    exact .inr ⟨a,core_sub ha,hne,hi,swap_cover hv ha hi hP he hc⟩
  left
  rw [he]
  apply Belongs.sum
  intro a ha
  obtain ⟨ha',hi⟩ := mem_core.mp ha
  by_cases hm : a ∈ A
  · exact .prod (mem_union_left _ (mem_inter.mpr ⟨hm,ha'⟩)) hi (hP _ ha)
  by_cases hx : a.1 = e.1
  · have hz : P a 0 = 0 := by_contra fun hn => hc ⟨a,ha,hm,hx,hn⟩
    rw [leading_term hP ha hx,hz,zero_smul]
    exact .zero
  exact .prod (mem_union_right _ (mem_low.mpr
    ⟨ha',Finset.ssubset_iff_subset_ne.mpr ⟨hi,hx⟩⟩)) hi (hP _ ha)

omit [Field K] [AddCommGroup V] [Module K V] in
lemma swap_out (ha : a ∈ E) (hi : a.1 = e.1) (b : ℕ) (L : Finset ι → Prop) :
    price b (swapIn E a e) ≤ price b E ∧
      price b (outside L (swapIn E a e)) ≤ price b (outside L E) := by
  have hx : ({a} : SystemEq ι K V) ⊆ E := singleton_subset_iff.mpr ha
  refine ⟨price_swap hx (by simp [price,hi]),price_swap_out hx ?_⟩
  simp [price,outside,sum_filter,hi]

omit [Field K] [AddCommGroup V] [Module K V] in
lemma swap_lt (he : e ∈ A) (hne : e ∉ E) (ha : a ∉ A) :
    (A \ swapIn E a e).card < (A \ E).card := by
  apply card_lt_card
  refine ⟨?_,fun h => (mem_sdiff.mp (h (mem_sdiff.mpr ⟨he,hne⟩))).2
    (mem_union_right _ (mem_singleton_self _))⟩
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨hz,fun hx => hz' (mem_union_left _ (mem_sdiff.mpr
    ⟨hx,fun h => ha (mem_singleton.mp h ▸ hz)⟩))⟩

lemma prefer (h : Stable s B b L E) (hA : A ⊆ B) (hB : Proper s B)
    (hm : ∀ F, Stable s B b L F → price b F ≤ price b E →
      (A \ E).card ≤ (A \ F).card) : Preferred A E := by
  intro e he
  by_cases hx : e ∈ E
  · exact belong_mem (mem_union_left _ (mem_inter.mpr ⟨he,hx⟩))
  rcases swap_or_old (A := A) h.1.1 (h.2.1 _ (hA he)) with hb|⟨a,ha,hn,hi,hc⟩
  · exact hb
  have hp : Proper s (swapIn E a e) :=
    proper_union (proper_sub h.1 sdiff_subset)
      (proper_sub hB (singleton_subset_iff.mpr (hA he)))
  obtain ⟨hw,ho⟩ := swap_out ha hi b L
  exact False.elim ((swap_lt he hx hn).not_ge (hm _ (h.lift hp hc ho) hw))

lemma normalize (hR : Ready s K V M b) (hL : Down L) (hp : Proper s E) (hA : A ⊆ E) :
    ∃ F, Proper s F ∧ Strong F M ∧ Covers F E ∧ Preferred A F ∧
      price b F ≤ price b E ∧ price b (outside L F) ≤ price b (outside L E) := by
  obtain ⟨G,hG,hg⟩ := minimize ⟨_,stable_self hp b L⟩ (price b)
  let P (F : SystemEq ι K V) := Stable s E b L F ∧ price b F ≤ price b G
  obtain ⟨F,⟨hF,hf⟩,hm⟩ := minimize (P := P) ⟨G,hG,le_rfl⟩ (fun F => (A \ F).card)
  exact ⟨F,hF.1,hF.strong hR hL (fun F h => hf.trans (hg F h)),hF.2.1,
    prefer hF hA hp (fun F h hh => hm F ⟨h,hh.trans hf⟩),
    hf.trans (hg E (stable_self hp b L)),hF.2.2⟩

end BGFixed.Tensor

end

/-! Estimating the number of old generators lost in an enlargement. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

structure Retain (E A F : SystemEq ι K V) : Prop where
  old : A ⊆ E
  now : A ⊆ F
  lift : ∀ e ∈ E, Belongs (A ∪ low F e.1) e.1 e.2

lemma Retain.self (h : E ⊆ F) : Retain E E F :=
  ⟨Subset.rfl,h,fun _ he => belong_mem (mem_union_left _ he)⟩

lemma Preferred.ret (h : Preferred E F) : Retain E (E ∩ F) F :=
  ⟨inter_subset_left,inter_subset_right,h⟩

lemma Retain.covers (h : Retain E A F) : Covers F E :=
  fun _ he => (h.lift _ he).extend (union_subset h.now low_sub)

lemma Retain.trans (h : Retain E A F) (hf : Covers G F) (ha : Retain A B G) :
    Retain E B G := by
  refine ⟨ha.old.trans h.old,ha.now,fun e he => ?_⟩
  obtain ⟨g,f,hg,hh,heq⟩ := belong_split (h.lift _ he)
  rw [heq]
  refine Belongs.add ?_ (((hf.low _).apply hh).extend subset_union_right)
  suffices hc : Covers (B ∪ low G e.1) (core A e.1) from hc.apply (belong_core hg)
  intro a h'
  obtain ⟨ha',ht⟩ := mem_core.mp h'
  refine (ha.lift _ ha').extend (union_subset_union Subset.rfl ?_)
  intro z hz
  obtain ⟨hz,hlt⟩ := mem_low.mp hz
  exact mem_low.mpr ⟨hz,Finset.ssubset_of_ssubset_of_subset hlt ht⟩

section
variable {α W : Type} [Fintype α] [AddCommGroup W] [Module K W]

def synth (Z : α → W) : (α → K) →ₗ[K] W where
  toFun x := ∑ i, x i • Z i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

lemma synth_apply (Z : α → W) (x : α → K) : synth Z x = ∑ i, x i • Z i := rfl

lemma synth_single [DecidableEq α] (Z : α → W) (i : α) (c : K) :
    synth Z (Pi.single i c) = c • Z i := by
  rw [synth_apply,Fintype.sum_eq_single i]
  · simp
  intro j hj
  rw [Pi.single_eq_of_ne hj,zero_smul]
end

lemma level_sum (hv : Valid s E) :
    ∑ I ∈ s.powerset, (level E I).card = E.card := by
  rw [show (∑ I ∈ s.powerset, (level E I).card) = _ from
    sum_card_fiberwise_eq_card_filter E s.powerset Prod.fst]
  rw [filter_true_of_mem fun _ he => mem_powerset.mpr (hv _ he).2.1]

lemma lower_short (h : Retain E A F) (hv : Valid s F) (hf : Belongs (low F I) I f) :
    Short (low E I) I f (F \ A).card := by
  refine ⟨low (F \ A) I,low_proper (hv.mono Subset.rfl sdiff_subset) I,
    card_le_card low_sub,hf.extend ?_⟩
  intro a ha
  obtain ⟨ha,hi⟩ := mem_low.mp ha
  by_cases hx : a ∈ A
  · exact mem_union_left _ (mem_low.mpr ⟨h.old hx,hi⟩)
  exact mem_union_right _ (mem_low.mpr ⟨mem_sdiff.mpr ⟨ha,hx⟩,hi⟩)

variable [Fintype K]

lemma Retain.loss_at (h : Retain E A F) (hv : Valid s F) (hs : Strong E m)
    (I : Finset ι) : m * (level (E \ A) I).card ≤ (F \ A).card := by
  let D := level (E \ A) I
  have hD : D ⊆ level E I := level_mono sdiff_subset
  have hd (a : D) : ∃ f, Belongs (low F I) I f ∧ Belongs A I (a.val.2-f) := by
    obtain ⟨he,hi⟩ := mem_level.mp a.property
    have hx := h.lift _ (sdiff_subset he)
    rw [hi] at hx
    obtain ⟨g,f,hg,hf,heq⟩ := belong_split hx
    exact ⟨f,hf,by rwa [heq,add_sub_cancel_right]⟩
  choose Z hZ hz using hd
  refine (hs I).bound hD (synth Z) (fun x => lower_short h hv ?_) ?_
  · rw [synth_apply]
    exact .sum fun a _ => (hZ a).scale _
  intro e he
  let a : D := ⟨e,he⟩
  refine ⟨Pi.single a 1,?_⟩
  rw [synth_single,one_smul]
  refine (hz a).extend fun z hz => mem_sdiff.mpr ⟨h.old hz,fun h' => ?_⟩
  exact (mem_sdiff.mp (level_sub h')).2 hz

lemma Retain.loss (h : Retain E A F) (he : Valid s E) (hv : Valid s F) (hs : Strong E m) :
    m * (E \ A).card ≤ 2^s.card * (F \ A).card := by
  rw [← level_sum (he.mono Subset.rfl (sdiff_subset (t := A))),mul_sum]
  calc _ ≤ ∑ _ ∈ s.powerset, (F \ A).card :=
            sum_le_sum fun I _ => h.loss_at hv hs I
       _ = _ := by rw [sum_const,smul_eq_mul,card_powerset]

end BGFixed.Tensor

end

/-! Absorption of the cost of lost old variables. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {b M q : ℕ}

lemma count_extra (hb : 0 < b) (he : Valid s E) (ha : A ⊆ E) (hf : A ⊆ F)
    (hp : price b F ≤ price b E + r) :
    (F \ A).card ≤ b^s.card*(E \ A).card + r := by
  have h := price_valid hb (he.mono Subset.rfl (sdiff_subset (t := A)))
  have := price_sdiff b ha
  have := price_sdiff b hf
  have := card_price hb (F \ A)
  omega

lemma Retain.exception (h : Retain E A F) (hb : 0 < b) (he : Valid s E)
    (hp : price b (outside L F) ≤ price b (outside L E) + b^s.card*(r+(E \ A).card)) :
    (outside L (F \ A)).card ≤ b^s.card*(r+2*(E \ A).card) := by
  have hx := count_extra hb (he.mono Subset.rfl (outside_sub (L := L)))
    (outside_mono h.old) (outside_mono h.now) hp
  rw [← outside_sdiff,← outside_sdiff] at hx
  have hc := Nat.mul_le_mul_left (b^s.card)
    (card_le_card (show outside L (E \ A) ⊆ E \ A from outside_sub))
  rw [Nat.mul_add] at hx
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_right_comm]
  nlinarith only [hc,hx]

def need (s : Finset ι) (b q : ℕ) : ℕ := 2^s.card * b^s.card * (q+2)

lemma absorb {d z N : ℕ} (hd : 0 < d)
    (h₁ : d*N*(q+2)*z ≤ d*m) (h₂ : m ≤ N*z + N*(r+z)) (hN : 0 < N) :
    q*z ≤ r := by
  have h := Nat.le_of_mul_le_mul_left (show d*(N*((q+2)*z)) ≤ d*m by
    simpa only [mul_assoc] using h₁) hd
  apply Nat.le_of_mul_le_mul_left _ hN
  nlinarith only [h,h₂]

lemma Retain.waste [Fintype K] (h : Retain E A F) (hb : 0 < b) (he : Valid s E)
    (hf : Valid s F) (hs : Strong E (need s b q)) (hq : 1 ≤ q)
    (hp : price b F ≤ price b E + b^s.card*(r+(E \ A).card)) :
    q*(E \ A).card ≤ r ∧ (F \ A).card ≤ (3*b^s.card)*r := by
  have hw := count_extra hb he h.old h.now hp
  have hz := absorb (by positivity) (h.loss he hf hs) hw (by positivity)
  refine ⟨hz,?_⟩
  have hx : (E \ A).card ≤ r := (Nat.le_mul_of_pos_left _ hq).trans hz
  nlinarith only [hw,Nat.mul_le_mul_left (b^s.card) hx]

lemma Retain.further [Fintype K] (h : Retain E A F) (hb : 0 < b) (he : Valid s E)
    (hf : Valid s F) (hs : Strong E (need s b 1))
    (hp : price b F ≤ price b E + r) :
    (F \ A).card ≤ 2*r := by
  have hw := count_extra hb he h.old h.now hp
  have hl := h.loss he hf hs
  unfold need at hl
  rw [Nat.mul_assoc,Nat.mul_assoc] at hl
  have hh := Nat.le_of_mul_le_mul_left hl (by positivity)
  nlinarith only [hh,hw,Nat.zero_le (b^s.card*(E \ A).card)]

omit [DecidableEq ι] in
lemma down_all : Down (fun _ : Finset ι => True) := fun _ _ _ _ => trivial

lemma strong_extend [Fintype K] (hR : Ready s K V M b) (hp : Proper s E)
    (hs : Strong E (need s b q)) (hq : 1 ≤ q) (hf : Proper s F) :
    ∃ G A, Proper s G ∧ Strong G M ∧ Covers G (E ∪ F) ∧ Retain E A G ∧
      q*(E \ A).card ≤ F.card ∧ (G \ A).card ≤ (3*b^s.card)*F.card := by
  obtain ⟨G,hg,hsg,hc,hret,hw,_⟩ := normalize hR down_all (proper_union hp hf) subset_union_left
  have hx : price b G ≤ price b E + b^s.card*(F.card+(E \ (E ∩ G)).card) := by
    exact (hw.trans (price_union ..)).trans (Nat.add_le_add_left
      ((price_valid hR.1 hf.1).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) _)
  exact ⟨G,_,hg,hsg,hc,hret.ret,hret.ret.waste hR.1 hp.1 hg.1 hs hq hx⟩

end BGFixed.Tensor

end

/-! Simultaneously keeping the partners of all discarded old factors. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V} {L : Finset ι → Prop} {b M q : ℕ}

def mates (E : SystemEq ι K V) (s : Finset ι) (P : Coeff ι K V) : SystemEq ι K V :=
  E.image fun e => (s \ e.1,P e)

omit [Field K] [AddCommGroup V] [Module K V] in
lemma mate_mem (he : e ∈ E) : (s \ e.1,P e) ∈ mates E s P := mem_image.mpr ⟨e,he,rfl⟩

omit [Field K] [AddCommGroup V] [Module K V] in
lemma mates_size : (mates E s P).card ≤ E.card := card_image_le

omit [Field K] [AddCommGroup V] [Module K V] in
lemma pair_proper (hi : I.Nonempty) (h : I ⊂ s) : (s \ I).Nonempty ∧ s \ I ⊂ s :=
  ⟨sdiff_nonempty.mpr h.2,sdiff_ssubset h.1 hi⟩

lemma mates_proper (hp : Proper s E) (hP : Good E s P) : Proper s (mates E s P) := by
  constructor
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact ⟨(pair_proper (hp.1 _ he).1 (proper_lt hp he)).1,sdiff_subset,hP _ he⟩
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact ne_of_ssubset (sdiff_ssubset (hp.1 _ he).2.1 (hp.1 _ he).1)

structure Tracked (s : Finset ι) (E D : SystemEq ι K V) (P : Coeff ι K V) (L : Finset ι → Prop)
    (b : ℕ) (A F : SystemEq ι K V) : Prop where
  proper : Proper s F
  retain : Retain E A F
  covers : Covers F D
  both : ∀ e ∈ E \ A, Belongs F (s \ e.1) (P e)
  all : price b F ≤ price b D + b^s.card * (E \ A).card
  exc : price b (outside L F) ≤ price b (outside L D) + b^s.card * (E \ A).card

lemma tracked_init (hp : Proper s D) (h : E ⊆ D) :
    Tracked s E D P L b E D :=
  ⟨hp,.self h,.refl _,by simp,Nat.le_add_right ..,Nat.le_add_right ..⟩

omit [Field K] [AddCommGroup V] [Module K V] in
lemma price_increase (hA : A ⊆ E) (hB : B ⊆ A)
    (hz : price b F ≤ n + k*(E \ A).card) (hw : price b G ≤ k*(A \ B).card) :
    price b (F ∪ G) ≤ n + k*(E \ B).card := by
  have hc : (E \ B).card = (E \ A).card + (A \ B).card := by
    have := card_sdiff_add_card_eq_card hA
    have := card_sdiff_add_card_eq_card hB
    have := card_sdiff_add_card_eq_card (hB.trans hA)
    omega
  rw [hc,mul_add,← add_assoc]
  exact (price_union ..).trans (Nat.add_le_add hz hw)

lemma Tracked.advance (ht : Tracked s E D P L b A F) (hb : 0 < b)
    (hp : Proper s E) (hP : Good E s P) (hg : Proper s G) (hc : Covers G F)
    (hr : Retain A B G) (hw : price b G ≤ price b F)
    (ho : price b (outside L G) ≤ price b (outside L F)) :
    Tracked s E D P L b B (G ∪ mates (A \ B) s P) := by
  have hs : A \ B ⊆ E := sdiff_subset.trans ht.retain.old
  have hm := mates_proper (proper_sub hp hs) (hP.mono hs)
  have hh := (ht.retain.trans hc hr).trans (Covers.of_sub subset_union_left)
    (Retain.self (hr.now.trans subset_union_left) (F := G ∪ mates (A \ B) s P))
  have hx := (price_valid hb hm.1).trans (Nat.mul_le_mul_left _
    (mates_size (E := A \ B) (s := s) (P := P)))
  refine ⟨proper_union hg hm,hh,(hc.trans ht.covers).mono subset_union_left Subset.rfl,?_,
    price_increase ht.retain.old hr.old (hw.trans ht.all) hx,?_⟩
  · intro e he
    rw [← sdiff_union_sdiff_cancel ht.retain.old hr.old] at he
    rcases mem_union.mp he with h|h
    · exact (hc.apply (ht.both e h)).extend subset_union_left
    exact belong_mem (mem_union_right _ (mate_mem h))
  rw [outside_union]
  exact price_increase ht.retain.old hr.old (ho.trans ht.exc)
    ((price_mono _ outside_sub).trans hx)

lemma tracked_end (hR : Ready s K V M b) (hL : Down L) (hp : Proper s D) (he : E ⊆ D)
    (hP : Good E s P) : ∃ A F, Tracked s E D P L b A F ∧ Strong F M := by
  let X (A : SystemEq ι K V) := ∃ F, Tracked s E D P L b A F
  obtain ⟨A,⟨F,ht⟩,hmin⟩ := minimize (P := X) ⟨E,D,tracked_init hp he⟩ card
  obtain ⟨G,hg,hsg,hc,hr,hw,ho⟩ := normalize hR hL ht.proper ht.retain.now
  have hnext := ht.advance hR.1 (proper_sub hp he) hP hg hc hr.ret hw ho
  have heq : A ∩ G = A := eq_of_subset_of_card_le inter_subset_left (hmin _ ⟨_,hnext⟩)
  refine ⟨A,G,⟨hg,?_,hc.trans ht.covers,fun _ h => hc.apply (ht.both _ h),
    hw.trans ht.all,ho.trans ht.exc⟩,hsg⟩
  simpa only [heq] using ht.retain.trans hc hr.ret

end BGFixed.Tensor

end
