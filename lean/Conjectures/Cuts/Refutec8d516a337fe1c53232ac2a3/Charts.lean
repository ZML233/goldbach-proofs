import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Traces

/- SPDX-License-Identifier: Apache-2.0

Charts at short histories. An initial segment disappears by ordinal subtraction.
All tests within such a chart pull back to tests on the full tree or constants.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

namespace K

variable {x y z u v : K} {i j : O}

theorem cont_tests {X : Type*} [TopologicalSpace X] {f : X → K}
    (hr : ∀ v, Continuous fun x => read v (f x))
    (hc : ∀ v d, IsClopen (f ⁻¹' (Cap v d))) : Continuous f := by
  apply inducing.continuous_iff.mpr
  refine (continuous_pi hr).prodMk (continuous_pi ?_)
  rintro ⟨v,d⟩
  apply (continuous_bool_rng true).mpr
  convert hc v d using 1
  ext y
  simp

theorem below_split {a b c : O} (h : c < a+b) :
    c < a ∨ ∃ j < b, c = a+j := by
  rcases lt_or_ge c a with g | g
  · exact Or.inl g
  right
  have e := Ordinal.add_sub_cancel_of_le g
  exact ⟨_,(add_lt_add_iff_left a).mp (e.trans_lt h),e.symm⟩

def raw (u x : K) : Seq := fun i =>
  if i < u.len then u.w i else x.w (i-u.len)

theorem raw_add (u x : K) (i : O) : raw u x (u.len+i) = x.w i := by
  simp [raw,not_lt.mpr (le_self_add (a := u.len) (b := i)),Ordinal.add_sub_cancel]

theorem raw_ok (s : ¬Long u.len) (x : K) (i : O) (h : i < u.len + x.len) :
    Allowed i (raw u x i) := by
  rcases below_split h with g|⟨j,_,rfl⟩
  · rw [raw,ite_eq_left g]
    exact u.ok _
  rw [raw_add]
  intro hj
  by_cases e : j = 0
  · subst j
    exact (s (by simpa using hj)).elim
  exact x.ok j ((long_add _ e).mp hj)

theorem raw_valid (s : ¬Long u.len) (x : K) (i : O) (h : i < u.len + x.len) :
    ¬Stop (nums (raw u x)) i := by
  rcases below_split h with g|⟨j,hj,rfl⟩
  · apply mt _ (u.valid i g)
    exact (stop_congr (fun k hk _ => by simp [nums,raw,hk.trans g])).mp
  by_cases e : j = 0
  · subst j
    exact fun f => s (by simpa using f.is_long)
  exact mt (stop_shift e (a := u.len) (fun _ _ _ => by simp [nums,raw_add])).mp
    (x.valid j hj)

def graft (u : K) (s : ¬Long u.len) (x : K) : K :=
  pack (u.len+x.len) (raw u x) x.endLab (raw_ok s x)
    (fun h => x.lab_long (by
      by_cases e : x.len = 0
      · exact (s (by simpa [e] using h)).elim
      exact (long_add _ e).mp h))
    (raw_valid s x)

theorem graft_len (s : ¬Long u.len) (x : K) : (u.graft s x).len = u.len+x.len := rfl

theorem graft_end (s : ¬Long u.len) (x : K) : (u.graft s x).endLab = x.endLab := by
  simp [graft,pack,endLab]

theorem graft_prefix (s : ¬Long u.len) (x : K) : Through u (u.graft s x) := by
  refine ⟨le_self_add,fun i hi => ?_⟩
  have e : i < u.len+x.len := hi.trans_le le_self_add
  simp [graft,pack,raw,e,hi]

theorem graft_w (s : ¬Long u.len) (x : K) (i : O) :
    (u.graft s x).w (u.len+i) = x.w i := by
  rcases lt_trichotomy i x.len with h|h|h
  · have e := (add_lt_add_iff_left u.len).mpr h
    simp [graft,pack,e,raw_add]
  · subst i
    rw [← graft_len s, end_eq, graft_end, x.end_eq]
  rw [(u.graft s x).pad _ ((add_lt_add_iff_left _).mpr h),x.pad _ h]

theorem graft_inj (s : ¬Long u.len) : Injective (u.graft s) := by
  intro x y e
  have l := add_left_cancel (show u.len+x.len = u.len+y.len from congrArg len e)
  exact ext l (fun i _ => by rw [← graft_w s x, ← graft_w s y,e])

theorem graft_through (s : ¬Long u.len) :
    Through (u.graft s v) (u.graft s x) ↔ Through v x := by
  constructor
  · intro h
    refine ⟨(add_le_add_iff_left u.len).mp h.1,fun j hj => ?_⟩
    rw [← graft_w s x,← graft_w s v]
    exact h.2 _ ((add_lt_add_iff_left u.len).mpr hj)
  · intro h
    refine ⟨add_le_add_right h.1 _,fun j hj => ?_⟩
    rcases below_split (show j < u.len+v.len from hj) with he|⟨k,hk,rfl⟩
    · exact ((graft_prefix s x).2 _ he).trans ((graft_prefix s v).2 _ he).symm
    rw [graft_w,graft_w,h.2 _ hk]

theorem graft_read (s : ¬Long u.len) (v x : K) :
    read (u.graft s v) (u.graft s x) = read v x := by
  simp only [read,graft_through,graft_len,graft_w]

theorem graft_cap (s : ¬Long u.len) (v : K) (d : D) :
    (u.graft s) ⁻¹' Cap (u.graft s v) d = Cap v d := by
  ext x
  simp only [mem_preimage,mem_cap,graft_through,graft_len,graft_w,graft_end,add_lt_add_iff_left]

theorem graft_exact (s : ¬Long u.len) (v : K) (d : D) :
    (u.graft s) ⁻¹' Exact (u.graft s v) d = Exact v d := by
  ext x
  simp only [mem_preimage,Exact,mem_ofPred_eq,graft_through,graft_len,graft_w,graft_end,add_lt_add_iff_left]


theorem graft_surj (s : ¬Long u.len) (h : Through u v) : ∃ x, u.graft s x = v := by
  let a := v.len-u.len
  have ha : u.len+a = v.len := Ordinal.add_sub_cancel_of_le h.1
  let w : Seq := fun j => v.w (u.len+j)
  have hw (i : O) (_hi : i < a) : Allowed i (w i) :=
    fun e => v.ok _ ((long_add _ e.pos.ne').mpr e)
  have hp : Long a → v.endLab = 0 :=
    fun e => v.lab_long (by rw [← ha];exact (long_add u.len e.pos.ne').mpr e)
  have hg (i : O) (hi : i < a) : ¬Stop (nums w) i := by
    intro g
    exact v.valid _ (((add_lt_add_iff_left u.len).mpr hi).trans_eq ha)
      ((stop_shift (a := u.len) g.is_long.pos.ne' (fun _ _ _ => rfl)).mpr g)
  let x := pack a w v.endLab hw hp hg
  refine ⟨x,ext ha fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|hi
  · rw [end_eq,graft_end,show x.endLab = v.endLab from by simp [x,endLab,pack],show (u.graft s x).len = v.len from ha,v.end_eq]
  rcases below_split (show i < u.len+a from hi) with h' | ⟨j,hj,rfl⟩
  · exact ((graft_prefix s x).2 i h').trans (h.2 _ h').symm
  rw [graft_w]
  exact ite_eq_left hj

theorem graft_range (s : ¬Long u.len) : range (u.graft s) = Level u :=
  Set.Subset.antisymm (range_subset_iff.mpr (graft_prefix s))
    (fun _ => graft_surj s)

theorem graft_base (s : ¬Long u.len) (h : u.endLab = 0) : u.graft s base = u := by
  have e : (u.graft s base).len = u.len := add_zero _
  exact (graft_prefix s base).same e.symm ((graft_end _ _).trans ((root_lab 0).trans h.symm))

theorem graft_cont (s : ¬Long u.len) : Continuous (u.graft s) := by
  have track (x : K) (i : O) (hi : i < u.len) : graft u s x ∈ tracks u i :=
    ⟨hi.trans_le (graft_prefix s x).1, fun _ hj => (graft_prefix s x).2 _ (hj.trans_lt hi)⟩
  have off (v : K) (h : u.len ≤ v.len) (hn : ¬Through u v) (x : K) :
      ¬Through v (u.graft s x) :=
    fun g => hn ((graft_prefix s x).earlier g h)
  apply cont_tests
  · intro v
    rcases lt_or_ge v.len u.len with h|h
    · have e : (fun x => read v (u.graft s x)) = fun _ => read v u :=
        funext fun x => tracks_read (track _ _ h) h le_rfl
      rw [e]
      exact continuous_const
    by_cases hv : Through u v
    · obtain ⟨v,rfl⟩ := graft_surj s hv
      simp only [graft_read]
      exact read_cont v
    simp only [read_none (off v h hv _)]
    exact continuous_const
  · intro v d
    rcases lt_or_ge v.len u.len with h|h
    · by_cases hv : u ∈ Cap v d
      · have e : (u.graft s) ⁻¹' Cap v d = Set.univ :=
          eq_univ_of_forall (fun x => (tracks_cap (track x _ h) h le_rfl d).mpr hv)
        rw [e]
        exact isClopen_univ
      have e : (u.graft s) ⁻¹' Cap v d = ∅ :=
        eq_empty_of_forall_notMem fun x hx => hv ((tracks_cap (track x _ h) h le_rfl d).mp hx)
      rw [e]
      exact isClopen_empty
    by_cases hv : Through u v
    · obtain ⟨v,rfl⟩ := graft_surj s hv
      rw [graft_cap]
      exact clopen_cap _ _
    have e : (u.graft s) ⁻¹' Cap v d = ∅ :=
      eq_empty_of_forall_notMem fun x hx => off v h hv x hx.1
    rw [e]
    exact isClopen_empty


theorem graft_assoc (s : ¬Long u.len) (r : ¬Long v.len)
    (t : ¬Long (u.graft s v).len) (x : K) :
    u.graft s (v.graft r x) = (u.graft s v).graft t x := by
  have e := graft_prefix s v
  have h := (graft_through s).mpr (graft_prefix r x)
  refine ext (add_assoc _ _ _).symm fun i _ => ?_
  rcases lt_or_ge i (u.graft s v).len with g|g
  · exact (h.2 i g).trans ((graft_prefix t x).2 _ g).symm
  obtain ⟨j,rfl⟩ : ∃ j, i = (u.graft s v).len+j := ⟨_,(Ordinal.add_sub_cancel_of_le g).symm⟩
  rw [graft_w t,graft_len,add_assoc,graft_w,graft_w]

theorem graft_child (s : ¬Long u.len) {d : D} (h : Legal v d) (g : Legal (u.graft s v) d) :
    u.graft s (v.child d h) = (u.graft s v).child d g := by
  have a : u.graft s (v.child d h) ∈ Exact (u.graft s v) d := by
    rw [← mem_preimage,graft_exact]
    exact child_exact _
  refine ((child_through g).mpr a).same ?_ ?_
  · simp only [child_len,graft_len,add_assoc]
  · rw [graft_end,child_end,child_end]

end K

structure Chart (A : Type*) [TopologicalSpace A] {X : Type*} [TopologicalSpace X]
    (s : Set X) where
  val : A → X
  cont : Continuous val
  inj : Injective val
  onto : range val = s

namespace Chart
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}

instance : CoeFun (Chart A s) (fun _ => A → X) := ⟨val⟩

theorem mem (e : Chart A s) (x : A) : e x ∈ s :=
  show e x ∈ s from (Set.mem_of_mem_of_subset (mem_range_self x) e.onto.le)

theorem obtain_mem (e : Chart A s) {x : X} (h : x ∈ s) : ∃ y, e y = x := by
  rw [← e.onto] at h
  exact h

def whole (A : Type*) [TopologicalSpace A] : Chart A (Set.univ : Set A) :=
  ⟨id,continuous_id,injective_id,range_id⟩

def fromHomeo (f : A ≃ₜ s) : Chart A s where
  val := fun x => f x
  cont := continuous_subtype_val.comp f.continuous
  inj := Subtype.val_injective.comp f.injective
  onto := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (f a).property
    · intro h
      exact ⟨f.symm ⟨x,h⟩,congrArg Subtype.val (f.apply_symm_apply _)⟩

def back [Nonempty A] (e : Chart A s) := Function.invFun e.val

theorem back_apply [Nonempty A] (e : Chart A s) (a : A) : e.back (e a) = a :=
  Function.leftInverse_invFun e.inj a

theorem apply_back [Nonempty A] (e : Chart A s) {x : X} (h : x ∈ s) : e (e.back x) = x := by
  obtain ⟨a,rfl⟩ := e.obtain_mem h
  rw [back_apply]

theorem image_eq (e : Chart A s) {u : Set X} (h : u ⊆ s) : e '' (e ⁻¹' u) = u := by
  rw [image_preimage_eq_inter_range,e.onto,inter_eq_left.mpr h]

def comp (e : Chart A s) {u : Set A} (g : Chart B u) : Chart B (e '' u) where
  val := e ∘ g
  cont := e.cont.comp g.cont
  inj := e.inj.comp g.inj
  onto := by rw [range_comp,g.onto]

def change (e : Chart A s) {u : Set X} (h : s = u) : Chart A u :=
  ⟨e.val,e.cont,e.inj,e.onto.trans h⟩

def start (e : Chart A s) (g : B ≃ₜ A) : Chart B s :=
  ⟨e ∘ g,e.cont.comp g.continuous,e.inj.comp g.injective,
    by rw [range_comp,g.surjective.range_eq,image_univ,e.onto]⟩

section Compact
variable [CompactSpace A] [T2Space X]

theorem emb (e : Chart A s) : IsEmbedding e.val :=
  (e.cont.isClosedEmbedding e.inj).isEmbedding

omit [T2Space X] in
theorem compact (e : Chart A s) : IsCompact s := by
  rw [← e.onto]
  exact isCompact_range e.cont

def homeo (e : Chart A s) : A ≃ₜ s :=
  e.emb.toHomeomorph.trans (Homeomorph.setCongr e.onto)

theorem homeo_val (e : Chart A s) (a : A) : (e.homeo a).val = e a := rfl

theorem back_cont [Nonempty A] (e : Chart A s) : ContinuousOn e.back s := by
  exact e.emb.isInducing.continuousOn_iff.mpr
    (continuousOn_id.congr fun _ => e.apply_back)

theorem back_at [Nonempty A] (e : Chart A s) (h : IsOpen s) {x : X}
    (hx : x ∈ s) : ContinuousAt e.back x :=
  e.back_cont.continuousAt (h.mem_nhds hx)

theorem open_image (e : Chart A s) (h : IsOpen s) : IsOpenMap e.val :=
  h.isOpenMap_subtype_val.comp e.homeo.isOpenMap

theorem clopen_image (e : Chart A s) (h : IsOpen s) {u : Set A} (hu : IsClopen u) :
    IsClopen (e '' u) :=
  ⟨e.cont.isClosedMap _ hu.1,e.open_image h _ hu.2⟩

end Compact
end Chart

namespace K
variable {u : K} {d : D}

def levelChart (u : K) (s : ¬Long u.len) : Chart K (Level u) :=
  ⟨u.graft s,graft_cont s,graft_inj s,graft_range s⟩

def childChart (u : K) (d : D) (h : Legal u d) : Chart K (Exact u d) :=
  (levelChart (child u d h) (not_long_succ _)).change (Set.ext fun _ => child_through h)

theorem childChart_base (h : Legal u d) :
    childChart u d h base = u.child d h :=
  graft_base (not_long_succ u.len) (child_end h)

theorem legal_ord (u : K) (h : u.free) (n : ℕ) : Legal u (.inl n) :=
  ⟨h,fun _ => ⟨_,rfl⟩⟩

def wing (u : K) (h : u.free) (n : ℕ) : Chart K (u.Exact (.inl n)) :=
  u.childChart _ (u.legal_ord h n)

theorem wing_base {h : u.free} (n : ℕ) : u.wing h n base = u.child _ (u.legal_ord h n) :=
  childChart_base _


theorem wing_disjoint {x y u : K} {d e : D} (h : u ∈ Exact x d)
    (g : u ∈ Exact y e) (a : x.len = y.len) : x = y ∧ d = e := by
  have he := h.2.2
  rw [a,g.2.2] at he
  have hp := congrArg Prod.fst he
  exact ⟨((h.1.earlier g.1 a.le).same a hp).symm, (congrArg Prod.snd he).symm⟩

theorem exact_unique {x y : K} {d e : D} (h : y ∈ Exact x d)
    (g : y ∈ Exact x e) : d = e :=
  (wing_disjoint h g rfl).2

theorem exact_out {x : K} (d : D) : x ∉ Exact x d :=
  fun h => (lt_irrefl x.len) h.2.1

end K

section Pieces

variable {X Y Z I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {s : Set X} {t : Set Y} {u : Set Z}

structure IsoOn (s : Set X) (t : Set Y) where
  val : X → Y
  cont : ContinuousOn val s
  bij : BijOn val s t

namespace IsoOn

instance : CoeFun (IsoOn s t) (fun _ => X → Y) := ⟨val⟩

def refl (s : Set X) : IsoOn s s := ⟨id,continuousOn_id,bijOn_id _⟩

def trans (e : IsoOn s t) (f : IsoOn t u) : IsoOn s u :=
  ⟨f ∘ e,f.cont.comp e.cont e.bij.mapsTo,f.bij.comp e.bij⟩

def change (e : IsoOn s t) {a : Set X} {b : Set Y} (hs : s = a) (ht : t = b) :
    IsoOn a b :=
  ⟨e.val,hs ▸ e.cont,by subst a b;exact e.bij⟩

def toChart (e : IsoOn (Set.univ : Set X) t) : Chart X t :=
  ⟨e.val,continuousOn_univ.mp e.cont,injOn_univ.mp e.bij.injOn,
    by simpa only [image_univ] using e.bij.image_eq⟩

def toHomeo [CompactSpace X] [T2Space Y]
    (e : IsoOn (Set.univ : Set X) (Set.univ : Set Y)) : X ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective e.val (bijOn_univ.mp e.bij)) (continuousOn_univ.mp e.cont)

def ofHomeo [Nonempty Y] (h : s ≃ₜ t) : IsoOn s t := by
  let f : X → Y := fun x => if hx : x ∈ s then (h ⟨x,hx⟩).val else Classical.arbitrary Y
  have he (x : X) (hx : x ∈ s) : f x = (h ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨f,?_,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : s.domRestrict f = Subtype.val ∘ h := funext fun x => he _ x.property
    rw [eq]
    exact continuous_subtype_val.comp h.continuous
  · intro x hx
    rw [he _ hx]
    exact (h ⟨x,hx⟩).property
  · intro x hx y hy e
    rw [he _ hx,he _ hy] at e
    exact congrArg Subtype.val (h.injective (Subtype.ext e))
  · intro y hy
    let x := h.symm ⟨y,hy⟩
    exact ⟨x,x.property,(he _ x.property).trans (congrArg Subtype.val (h.apply_symm_apply _))⟩

def via [CompactSpace Z] [Nonempty Z] [T2Space X] (g : Chart Z s) (h : Chart Z t) :
    IsoOn s t where
  val := h ∘ g.back
  cont := h.cont.comp_continuousOn g.back_cont
  bij := by
    refine ⟨fun _ _ => h.mem _,fun x hx y hy e => ?_,fun z hz => ?_⟩
    · rw [← g.apply_back hx,← g.apply_back hy,h.inj e]
    · obtain ⟨z,rfl⟩ := h.obtain_mem hz
      exact ⟨g z,g.mem _,congrArg h.val (g.back_apply z)⟩

def restrict [CompactSpace Z] [T2Space X] [Nonempty Z]
    (g : Chart Z s) (h : Chart Z t) (a : Set Z) :
    IsoOn (g '' a) (h '' a) where
  val := h ∘ g.back
  cont := (via g h).cont.mono (image_subset_iff.mpr (fun _ _ => g.mem _))
  bij := by
    refine ⟨?_,(via g h).bij.injOn.mono (image_subset_iff.mpr (fun _ _ => g.mem _)),?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,congrArg h.val (g.back_apply x).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨g x,⟨x,hx,rfl⟩,congrArg h.val (g.back_apply x)⟩

end IsoOn

def outside (a : I → Set X) : Set X := {x | ∀ i, x ∉ a i}

def Shrinks (x : X) (a : I → Set X) : Prop :=
  ∀ U ∈ 𝓝 x, ∀ᶠ i in cofinite, a i ⊆ U

structure Islands (x : X) (a : I → Set X) : Prop where
  clopen : ∀ i, IsClopen (a i)
  sep : ∀ ⦃i j : I⦄ ⦃z : X⦄, z ∈ a i → z ∈ a j → i = j
  out : x ∈ outside a
  lim : Shrinks x a

namespace Islands

variable {x : X} {y : Y} {a : I → Set X} {b : I → Set Y}
  {p : Set X} {q : Set Y}

theorem skip (h : Islands x a) {z : X} (hz : z ∈ outside a) {P : I → Prop}
    (hp : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ w in 𝓝 z, ∀ i, w ∈ a i → P i := by
  have h₀ := eventually_cofinite.mp hp
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ i ∈ {i | ¬P i}, w ∉ a i :=
    h₀.eventually_all.mpr fun i _ => (h.clopen i).1.isOpen_compl.mem_nhds (hz i)
  exact h₁.mono fun _ hw i hi => by_contra fun g => hw i g hi

theorem remote [T2Space X] (h : Islands x a) {z : X} (hz : z ∈ outside a)
    (ne : z ≠ x) : outside a ∈ 𝓝 z := by
  obtain ⟨U,V,hU,hV,zU,xV,dis⟩ := t2_separation ne
  filter_upwards [hU.mem_nhds zU,h.skip hz (h.lim V (hV.mem_nhds xV))] with w hw hg
  exact fun i g => disjoint_left.mp dis hw (hg i g g)

theorem cont [T2Space X] (h : Islands x a) (g : Islands y b)
    {f : X → Y} (c : ContinuousOn f (p ∩ outside a)) (e : f x = y)
    (c' : ∀ i, ContinuousOn f (a i)) (m : ∀ i, MapsTo f (a i) (b i)) :
    ContinuousOn f p := by
  intro z hz
  by_cases he : z ∈ outside a
  · have ct := c z ⟨hz,he⟩
    by_cases ne : z = x
    · subst z
      intro U hU
      have hc := mem_nhdsWithin_iff_eventually.mp (ct hU)
      have hb := h.skip he (g.lim U (e ▸ hU))
      apply mem_nhdsWithin_iff_eventually.mpr
      filter_upwards [hc,hb] with w hw h' hw'
      by_cases ha : w ∈ outside a
      · exact hw ⟨hw',ha⟩
      have hne : ¬∀ i, w ∉ a i := ha
      push Not at hne
      obtain ⟨i,hi⟩ := hne
      exact h' i hi (m i hi)
    exact ct.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (h.remote he ne)))
  have hne : ¬∀ i, z ∉ a i := he
  push Not at hne
  obtain ⟨i,hi⟩ := hne
  exact ((c' i).continuousAt ((h.clopen i).2.mem_nhds hi)).continuousWithinAt


end Islands

def Split (p : Set X) (s : Set X) (a : I → Set X) : Prop :=
  s ⊆ p ∧ (∀ i, a i ⊆ p) ∧ (∀ x ∈ s, ∀ i, x ∉ a i) ∧
    (∀ x ∈ p, x ∈ s ∨ ∃ i, x ∈ a i) ∧
    (∀ ⦃i j : I⦄ ⦃x : X⦄, x ∈ a i → x ∈ a j → i = j)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem split_exists {a : I → Set X} {p : Set X} (h : Split p s a)
    (f : X → Y) (g : I → X → Y) : ∃ F : X → Y, EqOn F f s ∧ ∀ i, EqOn F (g i) (a i) := by
  let F := fun x => if e : ∃ i, x ∈ a i then g e.choose x else f x
  refine ⟨F,fun x hx => dite_eq_right ?_,fun i x hx => ?_⟩
  · rintro ⟨i,hi⟩
    exact h.2.2.1 _ hx _ hi
  · have e : ∃ i, x ∈ a i := ⟨_,hx⟩
    unfold F
    rw [dite_eq_left e,h.2.2.2.2 e.choose_spec hx]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem split_bij {a : I → Set X} {b : I → Set Y} {p : Set X} {q : Set Y}
    (h : Split p s a) (k : Split q t b) {f : X → Y}
    (h₀ : BijOn f s t) (h₁ : ∀ i, BijOn f (a i) (b i)) : BijOn f p q := by
  refine ⟨fun x hx => ?_,fun x hx y hy e => ?_,fun z hz => ?_⟩
  · rcases h.2.2.2.1 x hx with g|⟨i,hi⟩
    · exact k.1 (h₀.mapsTo g)
    exact k.2.1 i ((h₁ i).mapsTo hi)
  · rcases h.2.2.2.1 x hx with g|⟨i,hi⟩ <;> rcases h.2.2.2.1 y hy with u|⟨j,hj⟩
    · exact h₀.injOn g u e
    · exact (k.2.2.1 _ (h₀.mapsTo g) j (e.symm ▸ (h₁ j).mapsTo hj)).elim
    · exact (k.2.2.1 _ (h₀.mapsTo u) i (e ▸ (h₁ i).mapsTo hi)).elim
    have : i = j := k.2.2.2.2 (e ▸ (h₁ i).mapsTo hi : f y ∈ b i) ((h₁ j).mapsTo hj)
    subst j
    exact (h₁ i).injOn hi hj e
  · rcases k.2.2.2.1 z hz with g|⟨i,hi⟩
    · obtain ⟨x,hx,rfl⟩ := h₀.surjOn g
      exact ⟨x,h.1 hx,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (h₁ i).surjOn hi
    exact ⟨x,h.2.1 i hx,rfl⟩

namespace Islands

variable {x : X} {y : Y} {a : I → Set X} {b : I → Set Y}
  {p : Set X} {q : Set Y}

theorem split (h : Islands x a) (hp : ∀ i, a i ⊆ p) : Split p (p ∩ outside a) a := by
  refine ⟨inter_subset_left,hp,fun _ hu => hu.2,fun z hz => ?_,h.sep⟩
  by_cases e : ∃ i, z ∈ a i
  · exact Or.inr e
  exact Or.inl ⟨hz,fun i hi => e ⟨i,hi⟩⟩

theorem glue [T2Space X] (h : Islands x a) (g : Islands y b) (hx : x ∈ p)
    (ha : ∀ i, a i ⊆ p) (hb : ∀ i, b i ⊆ q)
    (f : IsoOn (p ∩ outside a) (q ∩ outside b)) (e : f x = y)
    (w : ∀ i, IsoOn (a i) (b i)) :
    ∃ F : IsoOn p q, EqOn F f (p ∩ outside a) ∧ ∀ i, EqOn F (w i) (a i) := by
  obtain ⟨l,hl,hw⟩ := split_exists (h.split ha) f.val (fun i => (w i).val)
  have k (i : I) : BijOn l (a i) (b i) := (w i).bij.congr (hw i).symm
  have cl := h.cont g (f.cont.congr hl) ((hl ⟨hx,h.out⟩).trans e)
    (fun i => (w i).cont.congr (hw i)) (fun i => (k i).mapsTo)
  exact ⟨⟨l,cl,split_bij (h.split ha) (g.split hb) (f.bij.congr hl.symm) k⟩,hl,hw⟩

theorem reindex {ι : Type*} (h : Islands x a) {e : ι → I} (he : Injective e) :
    Islands x (fun i => a (e i)) :=
  ⟨fun i => h.clopen (e i),fun _ _ _ hi hj => he (h.sep hi hj),fun _ => h.out _,
    fun U hU => he.tendsto_cofinite.eventually (h.lim U hU)⟩

theorem smaller (h : Islands x a) {c : I → Set X}
    (hc : ∀ i, IsClopen (c i)) (le : ∀ i, c i ⊆ a i) : Islands x c :=
  ⟨hc,fun i j _ hi hj => h.sep (le i hi) (le j hj),fun i hi => h.out i (le i hi),
    fun U hU => (h.lim U hU).mono fun i hi => (le i).trans hi⟩

omit [TopologicalSpace X] in
theorem rest_of_sup {ι : Type*} (a : I → Set X) {e : ι → I} (he : Surjective e) :
    outside (fun i => a (e i)) = outside a := by
  ext z
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := he i
    exact h j
  exact fun h i => h _

end Islands
end Pieces


theorem Islands.shift {X : Type*} [TopologicalSpace X] [T2Space X] {x : X} {a : ℕ → Set X}
    (h : Islands x a) (w : ∀ n, IsoOn (a n) (a (n+1))) :
    ∃ e : Chart X ((a 0)ᶜ), EqOn e id (outside a) ∧ ∀ i, EqOn e (w i) (a i) := by
  let b := fun n => a (n+1)
  have k : Islands x b := h.reindex Nat.succ_injective
  have hb (i : ℕ) : b i ⊆ (a 0)ᶜ := fun _ g f => Nat.succ_ne_zero i (h.sep g f)
  have hr : (a 0)ᶜ ∩ outside b = outside a := by
    ext z
    constructor
    · rintro ⟨h₁,h₂⟩ (_|n)
      · exact h₁
      exact h₂ n
    exact fun g => ⟨g 0,fun i => g _⟩
  let f : IsoOn (Set.univ ∩ outside a) ((a 0)ᶜ ∩ outside b) :=
    (IsoOn.refl (outside a)).change (univ_inter _).symm hr.symm
  obtain ⟨g,hg,hw⟩ := h.glue k (mem_univ _) (fun _ => subset_univ _) hb f rfl w
  exact ⟨g.toChart,fun z hz => hg ⟨mem_univ _,hz⟩,hw⟩

theorem Islands.cons {X : Type*} [TopologicalSpace X] {x : X} {a : ℕ → Set X}
    (h : Islands x a) {s : Set X} (hs : IsClopen s) (hx : x ∉ s)
    (hd : ∀ i, Disjoint s (a i)) : Islands x (Nat.casesOn · s a) where
  clopen := by rintro (_|i); exact hs;exact h.clopen _
  sep := by
    rintro (_|i) (_|j) z hz hz'
    · rfl
    · exact (disjoint_left.mp (hd j) hz hz').elim
    · exact (disjoint_left.mp (hd i) hz' hz).elim
    exact congrArg Nat.succ (h.sep hz hz')
  out := by rintro (_|i);exact hx;exact h.out _
  lim := by
    intro U hU
    rw [Nat.cofinite_eq_atTop]
    have hu := h.lim U hU
    rw [Nat.cofinite_eq_atTop] at hu
    obtain ⟨n,hn⟩ := eventually_atTop.mp hu
    refine eventually_atTop.mpr ⟨n+1,?_⟩
    rintro (_|m) hm
    · omega
    exact hn m (Nat.le_of_succ_le_succ hm)

theorem shrinks_of_select {I X : Type*} [TopologicalSpace X] {x : X} {a : I → Set X}
    (ha : ∀ i, (a i).Nonempty)
    (h : ∀ f : I → X, (∀ i, f i ∈ a i) → Tendsto f cofinite (𝓝 x)) : Shrinks x a := by
  intro U hU
  have hh (i : I) : ∃ z ∈ a i, z ∈ U → a i ⊆ U := by
    by_cases e : a i ⊆ U
    · exact (ha i).elim fun z hz => ⟨z,hz,fun _ => e⟩
    obtain ⟨z,hz,hn⟩ := not_subset.mp e
    exact ⟨z,hz,fun g => (hn g).elim⟩
  choose f hf hf' using hh
  have e : ∀ᶠ i in cofinite, f i ∈ U := h f hf hU
  exact e.mono hf'

namespace K

variable {x y z u v : K} {S : Set K}

def Wings (x : K) (n : ℕ) := Exact x (.inl n)

theorem ord_islands (hx : x.free) : Islands x x.Wings := by
  refine ⟨clopen_ord x,fun _ _ _ hi hj => Sum.inl.inj (exact_unique hi hj),
    fun i => exact_out _,shrinks_of_select (fun i => ⟨_,child_exact (x.legal_ord hx i)⟩) ?_⟩
  intro f hf
  apply tendsto_tip
  · intro i hi
    exact Eventually.of_forall fun n => cap_to_tracks (exact_cap (hf n)) hi
  · exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => by
      rw [read_at (hf n).1,(hf n).2.2])
  · intro v d hv
    cases d with
    | inl i =>
      rw [cap_ord]
      exact (eventually_cofinite_ne i).mono fun n hn hg =>
        hn (Sum.inl.inj (wing_disjoint (hf n) hg hv.symm).2)
    | inr j =>
      apply Eventually.of_forall
      intro n hn
      have e := hn.2.2.2
      rw [hv,(hf n).2.2] at e
      exact e

theorem shifted_ord (hx : x.free) (k : ℕ) :
    Islands x (fun n => x.Wings (k+n)) :=
  (ord_islands hx).reindex (add_right_injective k)

theorem ord_inside (hx : x.free) (hS : S ∈ 𝓝 x) :
    ∃ k : ℕ, ∀ n, x.Wings (k+n) ⊆ S := by
  have h := (ord_islands hx).lim S hS
  rw [Nat.cofinite_eq_atTop] at h
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  exact ⟨k,fun n => hk _ (Nat.le_add_right _ _)⟩

theorem absorb (hx : x.free) (h : IsClopen S) (hs : x ∈ S) :
    ∃ e : Chart K S, e x = x := by
  obtain ⟨k,hk⟩ := ord_inside hx (h.2.mem_nhds hs)
  let A (i : ℕ) := (wing x hx (k+i)) '' Sᶜ
  have ha (i : ℕ) : A i ⊆ x.Wings (k+i) := by
    rintro _ ⟨z,_,rfl⟩
    exact Chart.mem _ _
  have hA : Islands x A := (shifted_ord hx k).smaller
    (fun i => (wing x hx _).clopen_image (clopen_ord _ _).2 h.compl) ha
  let B : ℕ → Set K := (Nat.casesOn · Sᶜ A)
  have hB : Islands x B := hA.cons h.compl (notMem_compl_iff.mpr hs)
    (fun i => disjoint_left.mpr fun _ hz hz' => hz (hk i (ha i hz')))
  let C : ∀ i, Chart K (Nat.casesOn i Set.univ (fun j => x.Wings (k+j)))
    | 0 => Chart.whole _
    | i+1 => wing x hx (k+i)
  have hC (i : ℕ) : (C i) '' Sᶜ = B i := by
    cases i
    · exact image_id _
    · rfl
  let w (i : ℕ) := (IsoOn.restrict (C i) (C (i+1)) Sᶜ).change (hC i) (hC (i+1))
  obtain ⟨e,he,_⟩ := hB.shift w
  exact ⟨e.change (compl_compl S),he hB.out⟩


theorem tendsto_heads (h : Long x.len) :
    Tendsto (fun i : Iio x.len => x.headAt i.val (mem_Iio.mp i.property).le)
      atTop (𝓝 x) := by
  apply tendsto_tip
  · intro i hi
    have e : i+1 < x.len := h.lim.succ_lt hi
    filter_upwards [eventually_ge_atTop (⟨i+1,e⟩ : Iio x.len)] with j hj
    have he : i < j.val := Order.succ_le_iff.mp hj
    exact ⟨he,fun _ l => head_w x _ (l.trans_lt he)⟩
  · apply tendsto_nhds_of_eventually_eq
    exact Eventually.of_forall fun i => (read_long x h _).trans (x.lab_long h).symm
  · intro v d hv
    exact Eventually.of_forall fun j hj =>
      (mem_Iio.mp j.property).asymm (hv.symm.trans_lt hj.2.1)

theorem free_inside (hs : IsOpen S) (hn : S.Nonempty) : ∃ x ∈ S, x.free := by
  let T := len '' S
  have ht : T.Nonempty := hn.image len
  obtain ⟨x,hx,he⟩ := wellFounded_lt.min_mem T ht
  refine ⟨x,hx,fun g => ?_⟩
  have h := g.is_long
  let i : Iio x.len := ⟨0,h.pos⟩
  let : Nonempty (Iio x.len) := ⟨i⟩
  obtain ⟨j,hj⟩ := ((tendsto_heads h).eventually (hs.mem_nhds hx)).exists
  have h' : j.val ∈ T := ⟨x.headAt j.val (mem_Iio.mp j.property).le,hj,rfl⟩
  exact wellFounded_lt.not_lt_min _ h' ((mem_Iio.mp j.property).trans_eq he)

theorem chart_of_clopen (h : IsClopen S) (hn : S.Nonempty) :
    Nonempty (Chart K S) := by
  obtain ⟨x,hx,hf⟩ := free_inside h.2 hn
  exact ⟨(absorb hf h hx).choose⟩

theorem chart_at_base (h : IsClopen S) (hb : base ∈ S) :
    ∃ e : Chart K S, e base = base :=
  absorb (free_of_short not_long_zero) h hb


def first (x : K) : C := (x.w 0).1

theorem read_root (p : C) (x : K) : read (root p) x = first x :=
  read_at (root_through x _)

theorem first_cont : Continuous first := by
  have h : first = read base := (funext (read_root 0)).symm
  rw [h]
  exact read_cont _

theorem wing_first {n : ℕ} (h : x ∈ Wings base n) : x.first = 0 :=
  (show (x.w base.len).1 = _ from congrArg Prod.fst h.2.2).trans (root_lab 0)

theorem move_first : ∃ e : Chart K ((Wings base 0)ᶜ), ∀ x, first (e x) = first x := by
  have h : base.free := free_of_short not_long_zero
  let w (i : ℕ) := IsoOn.via (wing base h i) (wing base h (i+1))
  obtain ⟨e,he,hw⟩ := (ord_islands h).shift w
  refine ⟨e,fun x => ?_⟩
  by_cases g : ∀ i, x ∉ Wings base i
  · rw [he g]
    rfl
  push Not at g
  obtain ⟨i,hi⟩ := g
  rw [hw i hi,wing_first ((w i).bij.mapsTo hi),wing_first hi]

end K
end BranchSpace

