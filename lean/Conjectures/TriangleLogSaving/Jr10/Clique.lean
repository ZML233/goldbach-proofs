import Conjectures.TriangleLogSaving.Jr10.Rank

/- SPDX-License-Identifier: Apache-2.0
Adapted from the verified community proof Conjectures.TriangleLogSaving.Je07
(goldbach-proofs, 54ffe7b22, Clique.lean, SHA256
2a67f4eacbf878146715818635774e01059550b8393ae252584c5ac2e084081f),
itself based on Conjectures.TriangleLogSaving.Je01. This adaptation changes
the child partitions, recomputes the certificates, handles a degenerate
triple with a forced zero coordinate, and proves the parity separation. -/

namespace JuniorTen
open Finset
open Puncture (I fits independent equation V vol)

def touch (i j : ℕ) := ¬ Disjoint (R i) (R j)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma brothers : ∀ a : Fin 29, ∀ b c : Fin 6,
    rb (a.val+29*(b.val+1)) &&& rb (a.val+29*(c.val+1)) ≠ 0 → b = c := by decide +kernel

def joined (a b : ℕ) : Prop := a ≠ b ∧ rb a &&& rb b ≠ 0
instance (a b : ℕ) : Decidable (joined a b) := by unfold joined; infer_instance

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma noFour : ∀ a b : Fin 29, joined a b →
    ∀ c : Fin 29, joined a c → joined b c →
    ∀ d : Fin 29, joined a d → joined b d → ¬ joined c d := by decide +kernel

lemma touched {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j) :
    rb i &&& rb j ≠ 0 := by
  intro e
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  have ht : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hx,hy⟩
  simp [e] at ht

lemma sibling {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j)
    (hs : label i = label j) (bi : 29 ≤ i) (bj : 29 ≤ j) : i = j := by
  have ii : i < 175 := mem_range.mp hi
  have jj : j < 175 := mem_range.mp hj
  unfold label at hs
  have hh := brothers ⟨i % 29,by omega⟩ ⟨i/29-1,by omega⟩ ⟨j/29-1,by omega⟩
  dsimp only at hh
  rw [show i % 29+29*(i/29-1+1)=i by omega,show i % 29+29*(j/29-1+1)=j by omega] at hh
  have := congrArg Fin.val (hh (touched hi hj h))
  simp only at this
  omega


lemma meeting {i j : ℕ} (h : touch i j) : rb (label i) &&& rb (label j) ≠ 0 := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  exact touched (parent_in i) (parent_in j) (not_disjoint_iff.mpr ⟨x,par hx,par hy⟩)

structure Family (A : Finset ℕ) : Prop where
  rows : A ⊆ I
  hits : ∀ i ∈ A, ∀ j ∈ A, touch i j
  sep : Set.InjOn label (A : Set ℕ)

lemma Family.bound {A : Finset ℕ} (h : Family A) : A.card ≤ 3 := by
  by_contra! big
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp big
  have same {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hn : i ≠ j) : joined (label i) (label j) :=
    ⟨fun eq => hn (h.sep hi hj eq),meeting (h.hits _ hi _ hj)⟩
  let f (i : ℕ) : Fin 29 := ⟨label i,Nat.mod_lt i (by decide)⟩
  exact noFour (f a) (f b) (same ha hb ab)
    (f c) (same ha hc ac) (same hb hc bc)
    (f d) (same ha hd ad) (same hb hd bd) (same hc hd cd)

lemma Family.point {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ x ∈ D, ∀ i ∈ A, x ∈ R i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z|o|t
  · rw [card_eq_zero.mp z]
    exact ⟨0,by decide,by simp⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp o
    obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x,(mem.mp hx).1,by simpa [hi]⟩
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp t
  obtain ⟨x,hi,hj⟩ := not_disjoint_iff.mp (h.hits i (by simp [he]) j (by simp [he]))
  exact ⟨x,(mem.mp hi).1,by simp [he,hi,hj]⟩

lemma Family.extend {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ j ∉ A, Family (insert j A) := by
  obtain ⟨x,hx,ha⟩ := h.point hc
  have bad : ¬ parents x ⊆ A.image label := by
    intro hs
    have e : (parents x).card = 3 := three_labels ⟨_,mem_range.mp hx⟩
    exact (not_le.mpr hc) (e ▸ (card_le_card hs).trans card_image_le)
  obtain ⟨j,hj,hout⟩ := not_subset.mp bad
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  rw [← point_eq hx,traceCol] at hr
  have hm : x ∈ R (label r) := par (mem.mpr ⟨hx,(mem_filter.mp hr).2⟩)
  have he : label (label r) = label r := Nat.mod_mod ..
  have hh (i : ℕ) (hi : i ∈ insert (label r) A) : x ∈ R i := by
    rcases mem_insert.mp hi with rfl|h
    · exact hm
    · exact ha i h
  have hn (i) (hi : i ∈ A) (eq : label i = label r) : False :=
    hout (mem_image.mpr ⟨i,hi,eq⟩)
  refine ⟨label r,fun h => hn _ h he,insert_subset (parent_in r) h.rows,
    fun i hi j hj => not_disjoint_iff.mpr ⟨x,hh _ hi,hh _ hj⟩,?_⟩
  intro i hi j hj heq
  rcases mem_insert.mp hi with rfl|ha <;> rcases mem_insert.mp hj with rfl|hb
  · rfl
  · exact (hn _ hb (heq.symm.trans he)).elim
  · exact (hn _ ha (heq.trans he)).elim
  · exact h.sep ha hb heq

lemma Family.fill {A : Finset ℕ} (h : Family A) :
    ∃ W, A ⊆ W ∧ Family W ∧ W.card = 3 := by
  generalize he : 3-A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases h.bound.eq_or_lt with hh|hh
    · exact ⟨A,Subset.rfl,h,hh⟩
    obtain ⟨j,hj,hf⟩ := h.extend hh
    obtain ⟨W,ha,hw,h3⟩ := ih (3-(insert j A).card)
      (by rw [card_insert_of_notMem hj];omega) hf rfl
    exact ⟨W,(subset_insert ..).trans ha,hw,h3⟩


lemma Family.triangle {W : Finset ℕ} (h : Family W) (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, label i < label j ∧ label j < label k ∧ W = {i,j,k} := by
  let B := W.image label
  have hb : B.card = 3 := (card_image_of_injOn h.sep).trans hc
  let f := B.orderEmbOfFin hb
  obtain ⟨i,hi,ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j,hj,ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k,hk,ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : label i < label j := by rw [ei,ej];exact f.strictMono (by decide)
  have jk : label j < label k := by rw [ej,ek];exact f.strictMono (by decide)
  refine ⟨i,hi,j,hj,k,hk,ij,jk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,hi,hj,hk]
  · have h1 : i ≠ j := fun h => ij.ne (congrArg _ h)
    have h2 : i ≠ k := fun h => (ij.trans jk).ne (congrArg _ h)
    have h3 : j ≠ k := fun h => jk.ne (congrArg _ h)
    rw [hc,(card_eq_three.mpr ⟨i,j,k,h1,h2,h3,rfl⟩)]

def reps (A : Finset ℕ) := A.filter fun i =>
  29 ≤ i ∨ ¬ ∃ j ∈ A, 29 ≤ j ∧ label j = label i

lemma rep_fam {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j) :
    Family (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub,fun i hi j hj => pairs i (h hi) j (h hj),?_⟩
  intro i hi j hj eq
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  by_cases li : 29 ≤ i
  · exact sibling (sub ai) (sub aj) (pairs i ai j aj) eq li
      (bj.resolve_right fun hn => hn ⟨i,ai,li,eq⟩)
  by_cases lj : 29 ≤ j
  · exact (bi.resolve_left li ⟨j,aj,lj,eq.symm⟩).elim
  unfold label at eq
  omega

def paired (A : Finset ℕ) (i : ℕ) := decide (i ∈ A ∧ 29 ≤ i ∧ label i ∈ A)

lemma cover {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    ∃ i ∈ reps A, r ∈ bundle i (paired A i) := by
  by_cases h : r ∈ reps A
  · exact ⟨r,h,by unfold bundle;split <;> simp⟩
  have bad : ¬ (29 ≤ r ∨ ¬ ∃ j ∈ A, 29 ≤ j ∧ label j = label r) :=
    fun e => h (mem_filter.mpr ⟨hr,e⟩)
  push Not at bad
  obtain ⟨lt,j,hj,lj,eq⟩ := bad
  rw [show label r = r by exact Nat.mod_eq_of_lt lt] at eq
  have hp : paired A j = true := decide_eq_true ⟨hj,lj,eq.symm ▸ hr⟩
  exact ⟨j,mem_filter.mpr ⟨hj,.inl lj⟩,by simp [bundle,hp,← eq,label]⟩


noncomputable section
open scoped Classical
def live (m : ℕ → ℝ) := D.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) := D.filter fun x => d x ≠ 0
def Half (m : ℕ → ℝ) (B : Finset ℕ) := 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x
def active (e : ℕ) (d : ℕ → ℝ) := (I.erase e).filter fun i => score d i ≠ 0

structure Scene (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ active e d, Half m (R i)

lemma act_in (e d) : active e d ⊆ I := (filter_subset ..).trans (erase_subset ..)
lemma pos_in (m) : live m ⊆ D := filter_subset _ _
lemma supp_in (d) : diff d ⊆ D := filter_subset _ _

variable {e : ℕ} {m d : ℕ → ℝ}

lemma vanish (h : Scene e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : ℕ} (hz : z ∈ live m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f:=m) ab
  rw [eq,sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz,out⟩))

lemma full (h : Scene e m d) {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (u : Half m A) (v : Half m B) (hd : Disjoint A B) : live m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (pos_in _ hx)
  rw [sum_union hd]
  unfold Half at u v
  linarith

lemma bind (h : Scene e m d) {i j : ℕ}
    (hi : Half m (R i)) (hj : Half m (R j)) {x} (hx : x ∈ live m) :
    fits x (R i) (R j) := by
  refine ⟨fun hd => full h (inside i) (inside j) hi hj hd hx,?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hxj
  apply vanish h hs (inside j) _ hx (not_not.mp hxj)
  unfold Half at hi hj
  linarith

lemma tied (h : Scene e m d) {i : ℕ} (hi : Half m (R i)) (hp : Half m (R (label i))) :
    score d (label i) = score d i := by
  have sub : R i ⊆ R (label i) := fun _ hx => par hx
  have eq : (∑ x ∈ R i,d x) = ∑ x ∈ R (label i),d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨inside _ hx,hh⟩)
    exact hn (((bind h hi hp hl).2 sub).resolve_left (not_not.mpr hx))
  rw [score,score,eq]
end


lemma bsize (i u) : (bundle i u).card ≤ 2 := by
  cases u
  · simp [bundle]
  · exact (card_insert_le ..).trans (by simp)

lemma bsub {i} (hi : i ∈ I) (u) : bundle i u ⊆ I := by
  cases u <;> simp [bundle,insert_subset_iff,hi,show i % 29 ∈ I from parent_in i]

lemma bgroup {i u r} (hr : r ∈ bundle i u) : label r = label i := by
  unfold bundle at hr
  split at hr
  · rcases mem_insert.mp hr with rfl|h
    · rfl
    · rw [mem_singleton.mp h];exact Nat.mod_mod ..
  · rw [mem_singleton.mp hr]

lemma bdisj {i j} (h : label i < label j) (u v) :
    Disjoint (bundle i u) (bundle j v) :=
  disjoint_left.mpr fun _ ha hb => h.ne ((bgroup ha).symm.trans (bgroup hb))

def groupVec (q : ℕ → V) (i : ℕ) (u : Bool) : V :=
  if u then q i + q (i % 29) else q i

lemma bweight (q : ℕ → V) {i u} (hu : u = true → 29 ≤ i) (l) :
    ∑ r ∈ bundle i u, (q r l : ℝ) = (groupVec q i u l : ℝ) := by
  cases u
  · simp [bundle,groupVec]
  · have := hu rfl
    have ne : i ≠ i % 29 := by omega
    simp [bundle,groupVec,ne]

noncomputable section
variable {d m : ℕ → ℝ} {e : ℕ}

lemma bconst (h : Scene e m d) {i r} (hr : r ∈ bundle i (paired (active e d) i)) :
    score d r = score d i := by
  unfold bundle at hr
  split at hr
  · next hp =>
    rcases mem_insert.mp hr with rfl|hh
    · rfl
    obtain ⟨hi,_,hl⟩ := of_decide_eq_true hp
    rw [mem_singleton.mp hh]
    exact tied h (h.bal i hi) (h.bal _ hl)
  · rw [mem_singleton.mp hr]

lemma bsum (h : Scene e m d) (q : ℕ → V) (i l) :
    ∑ r ∈ bundle i (paired (active e d) i), ((q r l : ℝ)*score d r) =
    (groupVec q i (paired (active e d) i) l : ℝ)*score d i := by
  rw [← bweight q (fun hp => (of_decide_eq_true hp).2.1),sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hr]

lemma outside {U : Finset ℕ} (hU : U.card ≤ 6) (he : e ∈ I) :
    ∃ r ∈ I, r ∉ U ∧ ∀ j ∈ I, j ∉ U → j ≠ r → j ≠ e := by
  by_cases h : e ∈ U
  · have hs : ¬ I ⊆ U := by intro he;have := card_le_card he;rw [I,card_range] at this;omega
    obtain ⟨r,hr,hn⟩ := not_subset.mp hs
    exact ⟨r,hr,hn,fun _ _ hj _ he => hj (he.symm ▸ h)⟩
  exact ⟨e,he,h,fun _ _ _ hn => hn⟩

end


-- On the only singular packet configuration the measurements at 151
-- and its parent 6 are both balanced. Their difference has zero mass,
-- so in particular coordinate 24 is unavailable to the difference d.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma position24 : 24 ∈ R (label 151) ∧ 24 ∉ R 151 := by decide +kernel

lemma forced {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    (hp : paired (active e d) 151 = true) : d 24 = 0 := by
  obtain ⟨hc,_,ha⟩ := of_decide_eq_true hp
  obtain ⟨hin,hout⟩ := position24
  by_contra hn
  have live24 := h.incl (mem_filter.mpr ⟨inside _ hin,hn⟩)
  have sub : R 151 ⊆ R (label 151) := fun _ hx => par hx
  exact hout (((bind h (h.bal _ hc) (h.bal _ ha) live24).2 sub).resolve_left
    (not_not.mpr hin))

-- Replace the first of the four zero identities by the scaled inverse
-- formula for coordinate 24. The resulting four equations are independent.
def corrected (i : ℕ) (l : Fin 4) : ℤ := if l.val = 0 then adj 24 i else vec i l

lemma corrected_zero (d : ℕ → ℝ) (hd : d 24 = 0) (l : Fin 4) :
    ∑ i ∈ I, (corrected i l : ℝ) * score d i = 0 := by
  by_cases h : l.val = 0
  · simp only [corrected,h,↓reduceIte]
    rw [expansion d (show 24 ∈ I from mem_range.mpr (by decide)),sum_ite_eq,
      ite_eq_left (show 24 ∈ D from mem_range.mpr (by decide)),hd,mul_zero]
  · simpa only [corrected,h,↓reduceIte] using annihilate d l

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma corrected_rank :
    vol (groupVec corrected 151 true) (groupVec corrected 11 false)
      (groupVec corrected 161 true) (corrected 75) ≠ 0 := by decide +kernel

noncomputable section
-- Choose one child per active parent. Equal readings on a nested pair
-- can be grouped, following the packet strategy of J05.Recovery.
lemma recover_clique {e : ℕ} {d m : ℕ → ℝ} (he : e ∈ I) (h : Scene e m d)
    (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨W,hW,fam,h3⟩ := (rep_fam (act_in e d) pairs).fill
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := fam.triangle h3
  let b := paired (active e d)
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z
  have sub : U ⊆ I := union_subset (union_subset (bsub (fam.rows hi) _) (bsub (fam.rows hj) _))
    (bsub (fam.rows hk) _)
  have cov : active e d ⊆ U := by
    intro r hr
    obtain ⟨v,hv,ha⟩ := cover hr
    have hv' := hW hv
    rw [eq] at hv'
    simp only [mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ ha)
    · exact mem_union_left _ (mem_union_right _ ha)
    · exact mem_union_right _ ha
  have size : U.card ≤ 6 := by
    exact (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (bsize ..) (bsize ..))) (bsize ..))
  obtain ⟨r,hr,out,only⟩ := outside size he
  have off (a) (ha : a ∈ I) (hu : a ∉ U) (hne : a ≠ r) : score d a = 0 :=
    by_contra fun hz => hu (cov (mem_filter.mpr ⟨mem_erase.mpr ⟨only a ha hu hne,ha⟩,hz⟩))
  have hb (t) (ht : b t = true) : 29 ≤ t := (of_decide_eq_true ht).2.1
  have rk := nonsing (fam.rows hi) (fam.rows hj) (fam.rows hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk) (hb i) (hb j) (hb k) hr out
  obtain ⟨q,hq,det⟩ : ∃ q : ℕ → V,
      (∀ l, ∑ a ∈ I, (q a l : ℝ) * score d a = 0) ∧
      vol (groupVec q i (b i)) (groupVec q j (b j)) (groupVec q k (b k)) (q r) ≠ 0 := by
    rcases rk with reg | ⟨⟨ii,jj,kk,bi,bj,bk⟩,rr⟩
    · exact ⟨vec,annihilate d,reg⟩
    · have ph : b 151 = true := ii ▸ bi
      refine ⟨corrected,corrected_zero d (forced h ph),?_⟩
      rw [bi,bj,bk,ii,jj,kk,rr]
      exact corrected_rank
  have zero : equation (groupVec q i (b i)) (groupVec q j (b j)) (groupVec q k (b k)) (q r)
      (score d i) (score d j) (score d k) (score d r) := by
    intro l
    have ht : ∑ a ∈ insert r U, (q a l : ℝ)*score d a = 0 := by
      rw [sum_subset (insert_subset hr sub) (by
        intro a ha hn
        rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun e => hn (mem_insert.mpr (.inl e))),
          mul_zero])]
      exact hq l
    have xy : Disjoint X Y := bdisj ij _ _
    have yz : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr
      ⟨bdisj (ij.trans jk) _ _,bdisj jk _ _⟩
    rw [sum_insert out,sum_union yz,sum_union xy] at ht
    unfold X Y Z b at ht
    rw [bsum h,bsum h,bsum h] at ht
    rw [add_comm]
    exact ht
  obtain ⟨a1,a2,a3,a4⟩ := independent det zero
  apply from_zero
  intro a ha
  by_cases hq : a ∈ U
  · rcases mem_union.mp hq with hu|hu
    · rcases mem_union.mp hu with hf|hf
      · exact (bconst h hf).trans a1
      · exact (bconst h hf).trans a2
    · exact (bconst h hu).trans a3
  rcases eq_or_ne a r with rfl|ne
  · exact a4
  exact off a ha hq ne

end

end JuniorTen
