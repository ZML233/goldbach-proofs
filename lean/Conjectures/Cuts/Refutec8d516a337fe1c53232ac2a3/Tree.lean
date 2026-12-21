import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Bounds

/- SPDX-License-Identifier: Apache-2.0

A tree of histories. At labeled positions the point can stop, take a numbered
branch, or enter a ray of length omega one. At positions of uncountable
cofinality it can stop or take a numbered branch. At a forced stop only
the first option is available.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

abbrev C := ℕ → ZMod 3
abbrev J := Iio W
abbrev D := ℕ ⊕ J
abbrev Ltr := C × D
abbrev Seq := O → Ltr

def blank : D := .inl 0
def num : D → ℕ
  | .inl n => n
  | .inr _ => 0

def nums (f : Seq) : O → ℕ := fun i => num (f i).2

def Allowed (i : O) (u : Ltr) := Long i → u.1 = 0 ∧ ∃ n, u.2 = .inl n

structure K where
  len : O
  w : Seq
  ok : ∀ i, Allowed i (w i)
  last : (w len).2 = blank
  pad : ∀ i, len < i → w i = (0,blank)
  valid : ∀ i < len, ¬Stop (nums w) i

namespace K

variable {x y z u v : K} {i j : O}

theorem bound (x : K) : x.len < topO := stop_bound x.valid

theorem ext (hl : x.len = y.len) (hw : ∀ i ≤ x.len, x.w i = y.w i) : x = y := by
  have he : x.w = y.w := by
    ext1 i
    rcases le_or_gt i x.len with h|h
    · exact hw _ h
    · exact (x.pad _ h).trans (y.pad _ (hl ▸ h)).symm
  cases x; cases y
  congr

instance smallK : Small.{0} K := by
  let a : K → Iio topO × (Iio topO → Ltr) := fun x =>
    (⟨_,x.bound⟩, fun i => x.w i.val)
  refine small_of_injective (f := a) ?_
  intro x y h
  exact ext (congrArg (fun z => z.1.val) h)
    fun i hi => congrFun (congrArg Prod.snd h) ⟨i,hi.trans_lt x.bound⟩

def endLab (x : K) : C := (x.w x.len).1

theorem end_eq (x : K) : x.w x.len = (x.endLab,blank) :=
  Prod.ext rfl x.last

theorem lab_long (x : K) (h : Long x.len) : x.endLab = 0 := (x.ok _ h).1

def pack (a : O) (w : Seq) (p : C)
    (hw : ∀ i < a, Allowed i (w i)) (hp : Long a → p = 0)
    (ha : ∀ i < a, ¬Stop (nums w) i) : K where
  len := a
  w := fun i => if i < a then w i else if i = a then (p,blank) else (0,blank)
  ok := by
    intro i
    split_ifs with h e
    · exact hw i h
    · subst i
      exact fun h' => ⟨hp h',0,rfl⟩
    · exact fun _ => ⟨rfl,0,rfl⟩
  last := by simp
  pad := fun i hi => by simp [hi.not_gt,hi.ne']
  valid := by
    intro i hi
    apply mt _ (ha i hi)
    apply (stop_congr _).mp
    intro j hj _
    simp only [nums, ite_eq_left (hj.trans hi)]

def root (p : C) : K :=
  pack 0 (fun _ => (0,blank)) p (by simp)
    (fun h => (not_long_zero h).elim) (by simp)

def base := root 0
instance : Inhabited K := ⟨base⟩

def headAt (x : K) (i : O) (h : i ≤ x.len) : K :=
  pack i x.w (x.w i).1 (fun j _ => x.ok j) (fun hl => (x.ok i hl).1)
    (fun j hj => x.valid j (hj.trans_le h))

def Through (u x : K) : Prop :=
  u.len ≤ x.len ∧ ∀ i < u.len, x.w i = u.w i

def Level (u : K) : Set K := {x | Through u x}

theorem self (x : K) : Through x x := ⟨le_rfl,fun _ _ => rfl⟩

theorem Through.trans (h : Through u x) (g : Through x y) : Through u y :=
  ⟨h.1.trans g.1,fun i hi => (g.2 i (hi.trans_le h.1)).trans (h.2 i hi)⟩

theorem Through.earlier (h : Through u x) (g : Through v x) (l : u.len ≤ v.len) :
    Through u v :=
  ⟨l,fun i hi => (g.2 i (hi.trans_le l)).symm.trans (h.2 i hi)⟩

theorem Through.swap (h : Through u v) (hl : u.len = v.len) : Through v u :=
  ⟨hl.ge,fun i hi => (h.2 i (hl ▸ hi)).symm⟩

theorem Through.same (h : Through u x) (l : u.len = x.len)
    (he : x.endLab = u.endLab) : x = u := by
  refine ext l.symm fun i hi => ?_
  rcases hi.eq_or_lt with rfl|hi
  · rw [x.end_eq,← l,u.end_eq,he]
  exact h.2 _ (l ▸ hi)

theorem head_len (x : K) {i : O} (h : i ≤ x.len) : (x.headAt i h).len = i := rfl

theorem head_w (x : K) {i : O} (h : i ≤ x.len) (hj : j < i) :
    (x.headAt i h).w j = x.w j := ite_eq_left hj

theorem head_lab (x : K) {i : O} (h : i ≤ x.len) :
    (x.headAt i h).endLab = (x.w i).1 := by simp [headAt,pack,endLab]

theorem through_head (x : K) {i : O} (h : i ≤ x.len) : Through (x.headAt i h) x :=
  ⟨h,fun _ hj => (head_w _ _ hj).symm⟩

theorem root_through (x : K) (p : C) : Through (root p) x :=
  ⟨bot_le,fun _ hi => (not_lt_of_ge (show (0 : O) ≤ _ from bot_le) hi).elim⟩

theorem root_lab (p : C) : (root p).endLab = p := by simp [root,pack,endLab]

def Exact (u : K) (d : D) : Set K :=
  {x | Through u x ∧ u.len < x.len ∧ x.w u.len = (u.endLab,d)}

def Fits : D → D → Prop
  | .inl n, .inl m => n = m
  | .inr r, .inr s => r ≤ s
  | _, _ => False

theorem fits_self (d : D) : Fits d d := by cases d <;> simp [Fits]

theorem fits_trans {c d e : D} (h : Fits c d) (g : Fits d e) : Fits c e := by
  cases c <;> cases d <;> cases e <;> simp [Fits] at *
  · exact h.trans g
  · exact h.trans g

theorem fits_anti {c d : D} (h : Fits c d) (g : Fits d c) : c = d := by
  cases c <;> cases d <;> simp [Fits] at *
  · exact h
  · exact le_antisymm h g

def Cap (u : K) (d : D) : Set K :=
  {x | Through u x ∧ u.len < x.len ∧ (x.w u.len).1 = u.endLab ∧ Fits (x.w u.len).2 d}

theorem mem_cap {d : D} : x ∈ Cap u d ↔
    Through u x ∧ u.len < x.len ∧ (x.w u.len).1 = u.endLab ∧ Fits (x.w u.len).2 d := Iff.rfl

theorem exact_cap {d : D} (h : x ∈ Exact u d) : x ∈ Cap u d :=
  ⟨h.1,h.2.1,by rw [h.2.2]; exact ⟨rfl,fits_self _⟩⟩

theorem cap_ord (u : K) (n : ℕ) : Cap u (.inl n) = Exact u (.inl n) := by
  refine Set.Subset.antisymm ?_ (fun _ h => exact_cap h)
  rintro x ⟨h,hl,hp,hd⟩
  refine ⟨h,hl,Prod.ext hp ?_⟩
  change (x.w u.len).2 = Sum.inl n
  cases he : (x.w u.len).2 <;> simp [he,Fits] at hd
  simp [hd]

theorem exact_head (x : K) (h : i < x.len) :
    x ∈ Exact (x.headAt i h.le) (x.w i).2 :=
  ⟨through_head x _,h,Prod.ext (head_lab x _).symm rfl⟩

def read (u x : K) : C := if Through u x then (x.w u.len).1 else 0

theorem read_at (h : Through u x) : read u x = (x.w u.len).1 := ite_eq_left h
theorem read_none (h : ¬Through u x) : read u x = 0 := ite_eq_right h
theorem read_self (u : K) : read u u = u.endLab := read_at (self _)

def tests (x : K) : (K → C) × ((K × D) → Bool) :=
  (fun u => read u x, fun t => decide (x ∈ Cap t.1 t.2))

instance topology : TopologicalSpace K := TopologicalSpace.induced tests inferInstance

theorem inducing : IsInducing tests := ⟨rfl⟩

theorem read_cont (u : K) : Continuous (read u) :=
  (continuous_apply u).comp (continuous_fst.comp inducing.continuous)

theorem clopen_cap (u : K) (d : D) : IsClopen (Cap u d) := by
  have h := (continuous_apply (u,d)).comp (continuous_snd.comp inducing.continuous)
  convert (isClopen_discrete ({true} : Set Bool)).preimage h using 1
  ext x
  simp [tests]

theorem clopen_ord (u : K) (n : ℕ) : IsClopen (Exact u (.inl n)) := by
  rw [← cap_ord]
  exact clopen_cap _ _


def tracks (x : K) (i : O) : Set K :=
  {y | i < y.len ∧ ∀ j ≤ i, y.w j = x.w j}

theorem tracks_self (x : K) (h : i < x.len) : x ∈ x.tracks i := ⟨h,fun _ _ => rfl⟩

theorem tracks_earlier (h : y ∈ x.tracks i) (e : j ≤ i) : y ∈ x.tracks j :=
  ⟨e.trans_lt h.1,fun _ hk => h.2 _ (hk.trans e)⟩

theorem tracks_reach (h : y ∈ x.tracks i) (ix : i < x.len) (hu : u.len ≤ i) :
    Through u y ↔ Through u x :=
  ⟨fun g => ⟨hu.trans ix.le,fun _ hj => (h.2 _ (hj.le.trans hu)).symm.trans (g.2 _ hj)⟩,
    fun g => ⟨hu.trans h.1.le,fun _ hj => (h.2 _ (hj.le.trans hu)).trans (g.2 _ hj)⟩⟩

theorem tracks_read (h : y ∈ x.tracks i) (ix : i < x.len) (hu : u.len ≤ i) :
    read u y = read u x := by
  simp only [read, tracks_reach h ix hu, h.2 u.len hu]

theorem tracks_cap (h : y ∈ x.tracks i) (ix : i < x.len) (hu : u.len ≤ i) (d : D) :
    y ∈ Cap u d ↔ x ∈ Cap u d := by
  simp only [mem_cap, tracks_reach h ix hu,h.2 u.len hu,hu.trans_lt ix,hu.trans_lt h.1]

theorem tracks_exact (x : K) (h : i < x.len) :
    x.tracks i = Exact (x.headAt i h.le) (x.w i).2 := by
  ext y
  constructor
  · intro hy
    refine ⟨(tracks_reach hy h le_rfl).mpr (through_head _ _),hy.1,?_⟩
    rw [head_len,head_lab,hy.2 i le_rfl]
  · intro hy
    refine ⟨hy.2.1,fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|lt
    · simpa only [head_len, head_lab, Prod.mk.eta] using hy.2.2
    · exact (hy.1.2 j lt).trans (head_w _ _ lt)

theorem cap_to_tracks {d : D} (h : y ∈ Cap u d) (hi : i < u.len) :
    y ∈ u.tracks i := ⟨hi.trans h.2.1,fun _ h' => h.1.2 _ (h'.trans_lt hi)⟩

theorem exact_to_tracks {d : D} (h : y ∈ Exact u d) (g : x ∈ Exact u d) :
    y ∈ x.tracks u.len := by
  refine ⟨h.2.1,fun j hj => ?_⟩
  rcases hj.eq_or_lt with rfl|lt
  · exact h.2.2.trans g.2.2.symm
  exact (h.1.2 j lt).trans (g.1.2 j lt).symm

theorem through_cap {d : D} (h : Through x y) (g : x ∈ Cap u d) : y ∈ Cap u d :=
  ⟨g.1.trans h,g.2.1.trans_le h.1,by rw [h.2 _ g.2.1]; exact g.2.2⟩

theorem through_exact {d : D} (h : Through x y) (g : x ∈ Exact u d) : y ∈ Exact u d :=
  ⟨g.1.trans h,g.2.1.trans_le h.1,(h.2 _ g.2.1).trans g.2.2⟩

theorem cap_eq_exact {d : D} (h : x ∈ Cap u d) (gt : Fits d (x.w u.len).2) :
    x ∈ Exact u d :=
  ⟨h.1,h.2.1, Prod.ext h.2.2.1 (fits_anti h.2.2.2 gt)⟩

theorem recover {x y : K}
    (h : ∀ (u : K) d, x ∈ Cap u d ↔ y ∈ Cap u d) (hi : i < x.len) :
    y ∈ x.tracks i := by
  let u := x.headAt i hi.le
  have e : x ∈ Exact u (x.w i).2 := exact_head x hi
  have g := (h _ _).mp (exact_cap e)
  rw [tracks_exact _ hi]
  apply cap_eq_exact g
  have g' := (h u (y.w i).2).mpr ⟨g.1,g.2.1,g.2.2.1,fits_self _⟩
  exact g'.2.2.2

theorem tests_injective : Injective tests := by
  intro x y h
  have H (u : K) (d : D) : x ∈ Cap u d ↔ y ∈ Cap u d := by
    simpa only [tests,decide_eq_decide] using congrFun (congrArg Prod.snd h) (u,d)
  have he : x.len = y.len := le_antisymm
    (le_of_not_gt fun h => (lt_irrefl _) (recover H h).1)
    (le_of_not_gt fun h => (lt_irrefl _) (recover (fun u d => (H u d).symm) h).1)
  have hg : Through x y := ⟨he.le, fun _ h => (recover H h).2 _ le_rfl⟩
  refine (hg.same he ?_).symm
  have hl : read x x = read x y := congrFun (congrArg Prod.fst h) x
  rwa [read_self,read_at hg,he,eq_comm] at hl

theorem embedding : IsEmbedding tests := ⟨inducing,tests_injective⟩

instance hausdorff : T2Space K := embedding.t2Space

theorem tendsto_tests {A : Type*} {l : Filter A} {f : A → K}
    (hr : ∀ u, Tendsto (fun a => read u (f a)) l (𝓝 (read u x)))
    (hc : ∀ u d, ∀ᶠ a in l, (f a ∈ Cap u d ↔ x ∈ Cap u d)) :
    Tendsto f l (𝓝 x) := by
  apply inducing.tendsto_nhds_iff.mpr
  apply Tendsto.prodMk_nhds
  · exact tendsto_pi_nhds.mpr hr
  · apply tendsto_pi_nhds.mpr
    rintro ⟨u,d⟩
    exact tendsto_nhds_of_eventually_eq ((hc u d).mono fun a h => by
      simp only [h])

def free (u : K) : Prop := ¬Stop (nums u.w) u.len

def Legal (u : K) (d : D) := u.free ∧ (Long u.len → ∃ n, d = .inl n)

theorem through_free (h : Through u x) (g : u.len < x.len) : u.free := by
  apply mt _ (x.valid _ g)
  apply (stop_congr _).mp
  intro i hi _
  rw [nums, nums,h.2 i hi]

theorem legal_exact {d : D} (h : x ∈ Exact u d) : Legal u d := by
  refine ⟨through_free h.1 h.2.1,fun hl => ?_⟩
  simpa only [h.2.2] using (x.ok _ hl).2

theorem legal_cap {d : D} (h : x ∈ Cap u d) : Legal u d := by
  refine ⟨through_free h.1 h.2.1,fun hl => ?_⟩
  obtain ⟨k,hk⟩ := (x.ok _ hl).2
  have t := h.2.2.2
  rw [hk] at t
  cases d with
  | inl n => exact ⟨_,rfl⟩
  | inr j => contradiction

def now (u : K) (d : D) : Seq := Function.update u.w u.len (u.endLab,d)

def child (u : K) (d : D) (h : Legal u d) : K :=
  pack (u.len+1) (u.now d) 0 (by
    intro j hj
    rcases (show j ≤ u.len from Order.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
    · rw [now,Function.update_self]
      exact fun hl => ⟨u.lab_long hl,h.2 hl⟩
    · rw [now,Function.update_of_ne lt.ne]
      exact u.ok _)
    (fun _ => rfl) (by
      intro i hi
      have le : i ≤ u.len := Order.lt_succ_iff.mp hi
      apply mt (b := Stop (nums u.w) i)
      · apply (stop_congr _).mp
        intro j hj _
        simp only [nums,now,Function.update_of_ne (hj.trans_le le).ne]
      rcases le.eq_or_lt with rfl|lt
      · exact h.1
      · exact u.valid _ lt)

theorem child_len {d : D} (h : Legal u d) : (child u d h).len = u.len + 1 := rfl

theorem child_end {d : D} (h : Legal u d) : (child u d h).endLab = 0 := by
  simp [child,pack,endLab]

theorem child_exact {d : D} (h : Legal u d) : child u d h ∈ Exact u d := by
  refine ⟨⟨(Order.lt_succ u.len).le,fun j hj => ?_⟩,Order.lt_succ u.len,?_⟩
  · simp only [child,pack,ite_eq_left (hj.trans (show u.len < u.len + 1 from Order.lt_succ _)),
      now,Function.update_of_ne hj.ne]
  · simp [child,pack,now]

theorem child_through {d : D} (h : Legal u d) :
    Through (child u d h) x ↔ x ∈ Exact u d := by
  refine ⟨fun he => through_exact he (child_exact _),fun he => ?_⟩
  have hw := exact_to_tracks he (child_exact h)
  exact ⟨Order.succ_le_iff.mpr he.2.1, fun _ hj => hw.2 _ (Order.lt_succ_iff.mp hj)⟩


section Limits

variable {A : Type*} {l : Filter A} {f : A → K}

def Follows (l : Filter A) (f : A → K) (x : K) : Prop :=
  ∀ i < x.len, ∀ᶠ a in l, f a ∈ x.tracks i

theorem Follows.off (h : Follows l f x) (hu : u.len ≤ x.len)
    (hne : ¬Through u x) : ∀ᶠ a in l, ¬Through u (f a) := by
  obtain ⟨j,hj,hj'⟩ := by
    have hw : ¬∀ j < u.len, x.w j = u.w j := fun g => hne ⟨hu,g⟩
    push Not at hw
    exact hw
  filter_upwards [h j (hj.trans_le hu)] with a ha hb
  exact hj' ((ha.2 _ le_rfl).symm.trans (hb.2 j hj))

theorem Follows.avoid (_h : Follows l f x)
    (hd : ∀ (v : K) d, v.len = x.len → ∀ᶠ a in l, f a ∉ Exact v d)
    (hu : x.len < u.len) : ∀ᶠ a in l, ¬Through u (f a) := by
  filter_upwards [hd (u.headAt x.len hu.le) (u.w x.len).2 rfl] with a ha hb
  exact ha (through_exact hb (exact_head _ hu))

theorem tendsto_tip (h : Follows l f x)
    (hr : Tendsto (fun a => read x (f a)) l (𝓝 x.endLab))
    (hc : ∀ (v : K) d, v.len = x.len → ∀ᶠ a in l, f a ∉ Cap v d) :
    Tendsto f l (𝓝 x) := by
  have hd (u : K) (hu : x.len < u.len) : ∀ᶠ a in l, ¬Through u (f a) :=
    h.avoid (fun v d hv => (hc v d hv).mono fun _ g e => g (exact_cap e)) hu
  apply tendsto_tests
  · intro u
    rcases lt_trichotomy u.len x.len with hl | he | hl
    · exact tendsto_nhds_of_eventually_eq
        ((h u.len hl).mono fun _ g => tracks_read g hl le_rfl)
    · by_cases ht : Through u x
      · rw [read_at ht,he]
        refine hr.congr' (Eventually.of_forall fun a => ?_)
        have hh : Through u (f a) ↔ Through x (f a) :=
          ⟨(ht.swap he).trans,ht.trans⟩
        simp only [read,hh,he]
      · rw [read_none ht]
        exact tendsto_nhds_of_eventually_eq ((h.off he.le ht).mono fun _ g => read_none g)
    · rw [read_none (fun g => hl.not_ge g.1)]
      exact tendsto_nhds_of_eventually_eq ((hd u hl).mono fun _ g => read_none g)
  · intro u d
    rcases lt_trichotomy u.len x.len with hl | he | hl
    · exact (h _ hl).mono fun _ g => tracks_cap g hl le_rfl d
    · filter_upwards [hc u d he] with a ha
      exact iff_of_false ha (fun g => he.not_lt g.2.1)
    · filter_upwards [hd u hl] with a ha
      exact iff_of_false (fun g => ha g.1) (fun g => hl.not_ge g.1.1)

theorem tendsto_ray {r : J} (e : Legal u (.inr r))
    (h : ∀ᶠ a in l, f a ∈ Cap u (.inr r))
    (hlo : ∀ s < r, ∀ᶠ a in l, f a ∉ Cap u (.inr s))
    (hneq : ∀ᶠ a in l, f a ∉ Exact u (.inr r)) :
    Tendsto f l (𝓝 (child u (.inr r) e)) := by
  let z := child u (.inr r) e
  have hz : z ∈ Exact u (.inr r) := child_exact e
  have hf : Follows l f u := fun i hi => h.mono fun _ g => cap_to_tracks g hi
  have hg (v : K) (hv : v.len = u.len) (d : D) :
      ∀ᶠ a in l, f a ∈ Cap v d ↔ z ∈ Cap v d := by
    have iff' (y : K) (hy : y ∈ Cap u (.inr r)) :
        y ∈ Cap v d ↔ (Through v u ∧ v.endLab = u.endLab ∧ Fits (y.w u.len).2 d) := by
      have ht : Through v y ↔ Through v u :=
        ⟨fun g => g.earlier hy.1 hv.le,fun g => g.trans hy.1⟩
      rw [mem_cap,ht,hv,hy.2.2.1,eq_comm (a:=u.endLab)]
      simp only [hy.2.1,true_and]
    have hq : ∀ᶠ a in l, Fits ((f a).w u.len).2 d ↔ Fits (.inr r) d := by
      by_cases hrd : Fits (.inr r) d
      · exact h.mono fun _ ha => iff_of_true (fits_trans ha.2.2.2 hrd) hrd
      · cases d with
        | inl n =>
          filter_upwards [h] with a ha
          have h' := ha.2.2.2
          cases hd : ((f a).w u.len).2 <;> simp [hd,Fits] at h' ⊢
        | inr s =>
          filter_upwards [h,hlo s (lt_of_not_ge hrd)] with a ha hl
          exact iff_of_false (fun g => hl ⟨ha.1,ha.2.1,ha.2.2.1,g⟩) hrd
    filter_upwards [h,hq] with a ha hqa
    rw [iff' _ ha,iff' _ (exact_cap hz),hz.2.2]
    simp only [hqa]
  have hd (v : K) (d : D) (hv : v.len = u.len) : ∀ᶠ a in l, f a ∉ Exact v d := by
    filter_upwards [h, hneq, hg v hv d] with a ha he hgd hex
    have hz' := hgd.mp (exact_cap hex)
    have hx := hex.2.2
    rw [hv] at hx
    have hr : Fits (.inr r) d := by
      have hh := hz'.2.2.2
      rw [hv,hz.2.2] at hh
      exact hh
    exact he (cap_eq_exact ha (by rw [hx];exact hr))
  apply tendsto_tests
  · intro v
    rcases lt_trichotomy v.len u.len with hl|hl|hl
    · rw [ tracks_read (u := v) (cap_to_tracks (exact_cap hz) hl) hl le_rfl]
      exact tendsto_nhds_of_eventually_eq
        ((hf _ hl).mono fun _ g => tracks_read g hl le_rfl)
    · exact tendsto_nhds_of_eventually_eq (h.mono fun a ha => by
        have he (y : K) (hy : y ∈ Cap u (.inr r)) : read v y = read v u := by
          have ht : Through v y ↔ Through v u :=
            ⟨fun g => g.earlier hy.1 hl.le,fun g => g.trans hy.1⟩
          simp only [read,ht,hl,hy.2.2.1,endLab]
        exact (he _ ha).trans (he _ (exact_cap hz)).symm)
    · have hv : read v z = 0 := by
        by_cases ht : Through v z
        · have hl' : v.len = z.len := le_antisymm ht.1 (Order.succ_le_iff.mpr hl)
          rw [read_at ht,hl']
          exact child_end e
        exact read_none ht
      rw [hv]
      exact tendsto_nhds_of_eventually_eq
        ((hf.avoid hd hl).mono fun _ ha => read_none ha)
  · intro v d
    rcases lt_trichotomy v.len u.len with hl|hl|hl
    · exact (hf _ hl).mono fun _ g => (tracks_cap g hl le_rfl d).trans
        (tracks_cap (cap_to_tracks (exact_cap hz) hl) hl le_rfl d).symm
    · exact hg v hl d
    · filter_upwards [hf.avoid hd hl] with a ha
      exact iff_of_false (fun g => ha g.1)
        (fun g => (not_lt_of_ge (show z.len ≤ v.len from Order.succ_le_iff.mpr hl)) g.2.1)

end Limits


theorem free_of_short {u : K} (h : ¬Long u.len) : u.free := fun g => h g.is_long

def relabel (u : K) (p : C) (h : Long u.len → p = 0) : K :=
  pack u.len u.w p (fun i _ => u.ok i) h u.valid

theorem relabel_through (u : K) (p : C) (h : Long u.len → p = 0) :
    Through u (u.relabel p h) := ⟨le_rfl, fun _ hi => ite_eq_left hi⟩

theorem relabel_end (u : K) (p : C) (h : Long u.len → p = 0) :
    (u.relabel p h).endLab = p := by simp [relabel,pack,endLab]

theorem read_eq (h : Through u v) (e : u.len = v.len) :
    read u = read v := by
  ext1 x
  have ht : Through u x ↔ Through v x := ⟨(h.swap e).trans,h.trans⟩
  simp only [read,ht,e]

theorem read_long (u : K) (h : Long u.len) : ∀ x, u.read x = 0 := by
  intro x
  by_cases hx : Through u x
  · exact (read_at hx).trans (x.ok _ h).1
  exact read_none hx

def Adopts (F : Ultrafilter K) (i : O) :=
  ∃ x : K, i < x.len ∧ x.tracks i ∈ F

theorem Adopts.of_exact {F : Ultrafilter K} {d : D} (h : Exact u d ∈ F) :
    Adopts F u.len := by
  obtain ⟨x,hx⟩ := Ultrafilter.nonempty_of_mem h
  exact ⟨x,hx.2.1,mem_of_superset (show Exact u d ∈ (F : Filter K) from h)
    fun y hy => exact_to_tracks hy hx⟩

theorem uf_node (F : Ultrafilter K) :
    ∃ u : K, Follows (F : Filter K) id u ∧ ¬ Adopts F u.len := by
  have hn : {i : O | ¬Adopts F i}.Nonempty :=
    ⟨topO, fun ⟨x,hx,_⟩ => hx.not_ge x.bound.le⟩
  let a := wellFounded_lt.min _ hn
  have ha : ¬Adopts F a := wellFounded_lt.min_mem _ hn
  have hs (i : O) (hi : i < a) : Adopts F i :=
    by_contra fun h => wellFounded_lt.not_lt_min
      (s := {j | ¬Adopts F j}) (x := i) h hi
  let v : O → K := fun i => if hi : i < a then (hs i hi).choose else base
  have hv (i : O) (hi : i < a) : i < (v i).len ∧ (v i).tracks i ∈ F := by
    dsimp [v]
    rw [dite_eq_left hi]
    exact (hs i hi).choose_spec
  let w : Seq := fun i => (v i).w i
  have hw (i : O) (hi : i < a) : ∀ j ≤ i, (v i).w j = w j := by
    intro j hj
    have m : (v i).tracks i ∩ (v j).tracks j ∈ (F : Filter K) :=
      inter_mem (hv i hi).2 (hv j (hj.trans_lt hi)).2
    obtain ⟨y,hy,hz⟩ := Filter.nonempty_of_mem m
    exact (hy.2 _ hj).symm.trans (hz.2 _ le_rfl)
  have hg : ∀ i < a, ¬Stop (nums w) i := by
    intro i hi
    refine mt (stop_congr (g := nums (v i).w) ?_).mp ((v i).valid _ (hv i hi).1)
    exact fun j hj _ => congrArg (fun s : Ltr => num s.2) (hw i hi j hj.le).symm
  let u := pack a w 0 (fun i _ => (v i).ok i) (fun _ => rfl) hg
  refine ⟨u,fun i hi => ?_,ha⟩
  filter_upwards [(show (v i).tracks i ∈ (F : Filter K) from (hv i hi).2)] with y hy
  exact ⟨hy.1,fun j hj => (hy.2 _ hj).trans ((hw i hi j hj).trans
    (show u.w j = w j from ite_eq_left (hj.trans_lt hi)).symm)⟩

theorem uf_end {F : Ultrafilter K} (hu : Follows (F : Filter K) id u)
    (hn : ¬ Adopts F u.len) : ∃ x, (F : Filter K) ≤ 𝓝 x := by
  by_cases h : ∃ v : K, ∃ d : D, v.len = u.len ∧ Cap v d ∈ F
  · obtain ⟨v,d,e,hv⟩ := h
    have hd : ∃ s : J, Cap v (.inr s) ∈ F := by
      cases d with
      | inl n =>
        rw [cap_ord] at hv
        exact (hn (e ▸ Adopts.of_exact hv)).elim
      | inr j => exact ⟨_,hv⟩
    let S : Set J := {s | Cap v (.inr s) ∈ F}
    let r := wellFounded_lt.min S hd
    have hr : Cap v (.inr r) ∈ F := wellFounded_lt.min_mem S hd
    obtain ⟨y,hy⟩ := Ultrafilter.nonempty_of_mem hr
    refine ⟨v.child _ (legal_cap hy), ?_⟩
    rw [← Filter.map_id (f := (F : Filter K))]
    apply tendsto_ray (legal_cap hy) (f := id) (l := (F : Filter K)) hr
    · intro s hs
      exact Ultrafilter.compl_mem_iff_notMem.mpr
        (fun g => wellFounded_lt.not_lt_min (s := S) (x := s) g hs)
    · exact Ultrafilter.compl_mem_iff_notMem.mpr
        (fun g => hn (e ▸ Adopts.of_exact (d := .inr r) g))
  · let p := (Ultrafilter.map u.read F).lim
    have ht : Tendsto u.read (F : Filter K) (𝓝 p) := by
      rw [Tendsto,← Ultrafilter.coe_map]
      exact Ultrafilter.le_nhds_lim _
    have hp : Long u.len → p = 0 := by
      intro hu
      exact tendsto_nhds_unique ht
        (tendsto_nhds_of_eventually_eq (Eventually.of_forall (u.read_long hu)))
    let v := u.relabel p hp
    have hv : Through u v := relabel_through _ _ _
    refine ⟨v, ?_⟩
    rw [← Filter.map_id (f := (F : Filter K))]
    apply tendsto_tip (f := id) (l := (F : Filter K))
    · intro i hi
      filter_upwards [hu i hi] with a ha
      exact ⟨ha.1,fun j hj => (ha.2 j hj).trans (hv.2 _ (hj.trans_lt hi)).symm⟩
    · rw [← read_eq hv rfl,show v.endLab = p from relabel_end _ _ _]
      exact ht
    · intro w d hw
      exact Ultrafilter.compl_mem_iff_notMem.mpr (fun g => h ⟨w,d,hw,g⟩)

instance compact : CompactSpace K := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun F _ => ?_⟩
  obtain ⟨_,h,hn⟩ := uf_node F
  obtain ⟨x,hx⟩ := uf_end h hn
  exact ⟨x,mem_univ _,hx⟩

end K
end BranchSpace
