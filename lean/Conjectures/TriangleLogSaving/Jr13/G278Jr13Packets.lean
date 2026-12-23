import Conjectures.TriangleLogSaving.Jr13.G278Jr13Disjoint
import Conjectures.TriangleLogSaving.Jr13.G277Jr13Potential
import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketCase
import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketInterface

/- SPDX-License-Identifier: Apache-2.0
   Structural proofs adapted from JE09 Family and Packets, goldbach-proofs
   commit cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13
open Finset Filter
open Puncture (V normal bil nulls)
open TLS09 (Pos link atRow pull_row link_inj link_spare spare_iff link_lt
  shift rate countRow count_link)
open scoped Classical
noncomputable section

def amount (r : ℕ) (paired : Bool) : ℤ :=
  if paired then TLS09.countRow r + TLS09.countRow (par r) else TLS09.countRow r

def caseFor (v a b c r : ℕ) (u w z : Bool) : PacketCase :=
  ⟨bv a u,bv b w,bv c z,coefficient r,fixedPart v,amount a u,amount b w,
    amount c z,TLS09.countRow r,initialValue v,terminal⟩

def StableCases (K : ℕ) : Prop :=
  ∀ v : Fin 1120, ∀ a b c r : Fin 1133, ∀ u w z : Bool,
    (caseFor v a b c r u w z).stable K

theorem stable_cases_of_events
    (cases : ∀ g : PacketCase, ∀ᶠ K : ℕ in atTop, g.stable K) :
    ∃ N : ℕ, ∀ K ≥ N, StableCases K := by
  apply eventually_atTop.mp
  simp only [StableCases,eventually_all]
  intro v a b c r u w z
  exact cases (caseFor v a b c r u w z)

variable [TableGeometry]

section
variable {L : Layout}
structure Family (L : Layout) (A : Finset Pos) : Prop where
  rows : A ⊆ readers L
  hits : ∀ i ∈ A, ∀ j ∈ A, touch L i j
  sep : Set.InjOn tag (A : Set Pos)

lemma Family.bound {A : Finset Pos} (h : Family L A) : A.card ≤ 3 := by
  by_contra! h'
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp h'
  have ne {i j : Pos} (hi : i ∈ A) (hj : j ∈ A) (hn : i ≠ j) : tag i ≠ tag j :=
    fun he => hn (h.sep hi hj he)
  exact no_clique (h.rows ha) (h.rows hb) (h.rows hc) (h.rows hd)
    (h.hits _ ha _ hb) (h.hits _ ha _ hc) (h.hits _ ha _ hd) (h.hits _ hb _ hc)
    (h.hits _ hb _ hd) (h.hits _ hc _ hd)
    (ne ha hb ab) (ne ha hc ac) (ne ha hd ad) (ne hb hc bc) (ne hb hd bd) (ne hc hd cd)

lemma Family.point {A : Finset Pos} (h : Family L A) (hc : A.card < 3) :
    ∃ x ∈ pts L, ∀ i ∈ A, x ∈ region L i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z|o|t
  · rw [card_eq_zero.mp z]
    exact ⟨(0,0),main_pt L.pos (by decide),by simp⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp o
    obtain ⟨x,hx,_⟩ := touch_witness (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x,region_sub L i hx,by simpa [hi]⟩
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp t
  obtain ⟨x,hi,hj⟩ := touch_witness (h.hits i (by simp [he]) j (by simp [he]))
  exact ⟨x,region_sub L i hi,by simp [he,hi,hj]⟩

lemma Family.extend {A : Finset Pos} (h : Family L A) (hc : A.card < 3) :
    ∃ j ∉ A, Family L (insert j A) := by
  obtain ⟨x,hx,ha⟩ := h.point hc
  have bad : ¬ labels x ⊆ A.image tag := by
    intro hs
    have hh := (card_le_card hs).trans card_image_le
    rw [label_count hx] at hh
    omega
  obtain ⟨j,hj,hout⟩ := not_subset.mp bad
  have hm := label_col hj
  have he := label_eq hj
  have hh (i) (hi : i ∈ insert j A) : x ∈ region L i := by
    rcases mem_insert.mp hi with rfl|h'
    · exact region_mem.mpr ⟨hx,hm⟩
    · exact ha i h'
  have hn (i) (hi : i ∈ A) (eq : tag i = j) : False :=
    hout (mem_image.mpr ⟨i,hi,eq⟩)
  refine ⟨j,fun h => hn _ h he,insert_subset (col_in hx hm) h.rows,
    fun i hi k hk => touch_of_mem (hh _ hi) (hh _ hk),?_⟩
  intro i hi k hk heq
  rcases mem_insert.mp hi with rfl|ha <;> rcases mem_insert.mp hk with rfl|hb
  · rfl
  · exact (hn _ hb (heq.symm.trans he)).elim
  · exact (hn _ ha (heq.trans he)).elim
  · exact h.sep ha hb heq

lemma Family.fill {A : Finset Pos} (h : Family L A) :
    ∃ W, A ⊆ W ∧ Family L W ∧ W.card = 3 := by
  generalize he : 3-A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases h.bound.eq_or_lt with hh|hh
    · exact ⟨A,Subset.rfl,h,hh⟩
    obtain ⟨j,hj,hf⟩ := h.extend hh
    obtain ⟨W,ha,hw,h3⟩ := ih (3-(insert j A).card)
      (by rw [card_insert_of_notMem hj];omega) hf rfl
    exact ⟨W,(subset_insert ..).trans ha,hw,h3⟩


lemma order_three {W : Finset Pos} (f : Pos → ℕ) (hinj : Set.InjOn f (W : Set Pos))
    (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, f i < f j ∧ f j < f k ∧ W = {i,j,k} := by
  let B := W.image f
  have hb : B.card = 3 := (card_image_of_injOn hinj).trans hc
  let g := B.orderEmbOfFin hb
  obtain ⟨i,hi,ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j,hj,ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k,hk,ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : f i < f j := by rw [ei,ej];exact g.strictMono (by decide)
  have jk : f j < f k := by rw [ej,ek];exact g.strictMono (by decide)
  refine ⟨i,hi,j,hj,k,hk,ij,jk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,hi,hj,hk]
  · have h1 : i ≠ j := fun h => ij.ne (congrArg _ h)
    have h2 : i ≠ k := fun h => (ij.trans jk).ne (congrArg _ h)
    have h3 : j ≠ k := fun h => jk.ne (congrArg _ h)
    rw [hc,(card_eq_three.mpr ⟨i,j,k,h1,h2,h3,rfl⟩)]

lemma Family.same_block {W : Finset Pos} (h : Family L W) (hc : W.card = 3) :
    ∃ i < L.K, ∀ a ∈ W, a = link i (atRow i a) := by
  obtain ⟨a,b,ha,hb,hn⟩ := one_lt_card_iff.mp (show 1 < W.card by omega)
  have hne : tag a ≠ tag b := fun he => hn (h.sep ha hb he)
  obtain ⟨t,ht,h5⟩ : ∃ t ∈ W, 5 ≤ t.2 := by
    rcases private_side (h.hits _ ha _ hb) hne with h'|h'
    · exact ⟨a,ha,h'⟩
    · exact ⟨b,hb,h'⟩
  obtain ⟨z,hz,_⟩ := touch_witness (h.hits t ht t ht)
  have hi := private_at h5 hz
  refine ⟨t.1,hi.symm ▸ pt_block (region_sub _ _ hz),?_⟩
  intro v hv
  obtain ⟨r,_,he⟩ := touch_at (h.hits _ ht _ hv) h5 rfl
  rw [he,pull_row]

structure Triangle (L : Layout) (W : Finset Pos) (i r s t : ℕ) : Prop where
  pos : i < L.K
  r_in : r ∈ I
  s_in : s ∈ I
  t_in : t ∈ I
  rs : par r < par s
  st : par s < par t
  hit_rs : ¬ Disjoint (R r) (R s)
  hit_st : ¬ Disjoint (R s) (R t)
  hit_rt : ¬ Disjoint (R r) (R t)
  eq : W = {link i r,link i s,link i t}

lemma Family.triangle {W : Finset Pos} (h : Family L W) (hc : W.card = 3) :
    ∃ i r s t, Triangle L W i r s t := by
  obtain ⟨i,hi,he⟩ := h.same_block hc
  let f := fun a => par (atRow i a)
  have ht (a) (ha : a ∈ W) : tag a = link i (f a) :=
    (congrArg tag (he a ha)).trans (link_parent ..)
  have hinj : Set.InjOn f (W : Set Pos) := fun a ha b hb eq =>
    h.sep ha hb ((ht a ha).trans ((congrArg (link i) eq).trans (ht b hb).symm))
  have meet' (a) (ha : a ∈ W) (b) (hb : b ∈ W) (hlt : f a < f b) :
      ¬ Disjoint (R (atRow i a)) (R (atRow i b)) := by
    have hne : tag a ≠ tag b := fun eq => hlt.ne (congrArg f (h.sep ha hb eq))
    obtain ⟨⟨j,x⟩,hx,hy⟩ := touch_witness (h.hits a ha b hb)
    have eq : j = i := by
      rcases private_side (h.hits _ ha _ hb) hne with h5|h5
      · exact (private_at h5 hx).symm.trans ((spare_iff h5).mp (he a ha)).1
      · exact (private_at h5 hy).symm.trans ((spare_iff h5).mp (he b hb)).1
    subst j
    exact not_disjoint_iff.mpr ⟨x,projection hx,projection hy⟩
  obtain ⟨a,ha,b,hb,c,hc',hab,hbc,hw⟩ := order_three f hinj hc
  exact ⟨i,atRow i a,atRow i b,atRow i c,hi,at_valid (h.rows ha) i,at_valid (h.rows hb) i,
    at_valid (h.rows hc') i,hab,hbc,meet' a ha b hb hab,meet' b hb c hc' hbc,
    meet' a ha c hc' (hab.trans hbc),by rw [← he a ha,← he b hb,← he c hc',hw]⟩

def reps (A : Finset Pos) := A.filter fun i =>
  140 ≤ i.2 ∨ ¬ ∃ j ∈ A, 140 ≤ j.2 ∧ tag j = tag i

lemma rep_fam {A : Finset Pos} (sub : A ⊆ readers L)
    (pairs : ∀ i ∈ A, ∀ j ∈ A, touch L i j) : Family L (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub,fun i hi j hj => pairs i (h hi) j (h hj),?_⟩
  intro i hi j hj eq
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  by_cases li : 140 ≤ i.2
  · exact child_unique (pairs i ai j aj) li (bj.resolve_right fun hn => hn ⟨i,ai,li,eq⟩) eq
  by_cases lj : 140 ≤ j.2
  · exact (bi.resolve_left li ⟨j,aj,lj,eq.symm⟩).elim
  rwa [tag_fixed (sub ai) (by omega),tag_fixed (sub aj) (by omega)] at eq
end
section
variable {L : Layout} {e i j k r : Pos} {m d : Pos → ℝ}

def paired (A : Finset Pos) (a : Pos) :=
  decide (a ∈ A ∧ 140 ≤ a.2 ∧ tag a ∈ A)

def packet (A : Finset Pos) (a : Pos) :=
  if paired A a then ({a,tag a} : Finset Pos) else {a}

def packets (A : Finset Pos) (i j k : Pos) :=
  packet A i ∪ packet A j ∪ packet A k

lemma packet_mem (A : Finset Pos) (a : Pos) : a ∈ packet A a := by
  unfold packet
  split <;> simp

lemma packet_sub {A : Finset Pos} (hi : i ∈ readers L) : packet A i ⊆ readers L := by
  unfold packet
  split <;> simp [insert_subset_iff,hi,tag_valid hi]

lemma packet_group {A : Finset Pos} (hi : i ∈ readers L) (hr : r ∈ packet A i) :
    tag r = tag i := by
  unfold packet at hr
  split at hr
  · rcases mem_insert.mp hr with rfl|h
    · rfl
    · rw [mem_singleton.mp h,tag_fixed (tag_valid hi) (tag_small hi)]
  · rw [mem_singleton.mp hr]

lemma packet_disj {A : Finset Pos} (hi : i ∈ readers L) (hj : j ∈ readers L)
    (hn : tag i ≠ tag j) : Disjoint (packet A i) (packet A j) :=
  disjoint_left.mpr fun _ ha hb => hn ((packet_group hi ha).symm.trans (packet_group hj hb))

lemma packet_cover {A : Finset Pos} (hs : A ⊆ readers L) (hr : r ∈ A) :
    ∃ a ∈ reps A, r ∈ packet A a := by
  by_cases h : r ∈ reps A
  · exact ⟨r,h,packet_mem A r⟩
  have bad : ¬ (140 ≤ r.2 ∨ ¬ ∃ j ∈ A, 140 ≤ j.2 ∧ tag j = tag r) :=
    fun e => h (mem_filter.mpr ⟨hr,e⟩)
  push Not at bad
  obtain ⟨lt,j,hj,lj,eq⟩ := bad
  rw [tag_fixed (hs hr) lt] at eq
  have hp : paired A j = true := decide_eq_true ⟨hj,lj,by rwa [eq]⟩
  exact ⟨j,mem_filter.mpr ⟨hj,.inl lj⟩,by simp [packet,hp,eq]⟩

lemma packets_cover {A : Finset Pos} (hs : A ⊆ readers L) (h : reps A ⊆ {i,j,k}) :
    A ⊆ packets A i j k := by
  intro r hr
  obtain ⟨a,ha,hr'⟩ := packet_cover hs hr
  have hu := h ha
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_left _ hr')
  · exact mem_union_left _ (mem_union_right _ hr')
  · exact mem_union_right _ hr'

lemma packet_size (A : Finset Pos) (a : Pos) : (packet A a).card ≤ 2 := by
  unfold packet
  split
  · exact (card_insert_le ..).trans (by simp)
  · simp

lemma outside_packets (he : e ∈ readers L) (h :
    active L e d ⊆ packets (active L e d) i j k) :
    ∃ r ∈ readers L, r ∉ packets (active L e d) i j k ∧
      ∀ a ∈ readers L, a ∉ packets (active L e d) i j k → a ≠ r → score L d a = 0 := by
  let U := packets (active L e d) i j k
  have size : U.card ≤ 6 :=
    (card_union_le ..).trans (add_le_add ((card_union_le ..).trans
      (add_le_add (packet_size ..) (packet_size ..))) (packet_size ..))
  have many : ¬ readers L ⊆ U := by
    intro hi
    have ht := (card_le_card hi).trans size
    rw [card_readers,card_points] at ht
    have := L.pos
    omega
  have off (a) (ha : a ∈ readers L) (hn : a ∉ U) (hne : a ≠ e) : score L d a = 0 :=
    by_contra fun hz => hn (h (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,ha⟩,hz⟩))
  by_cases hp : e ∈ U
  · obtain ⟨r,hr,hn⟩ := not_subset.mp many
    exact ⟨r,hr,hn,fun a ha hu _ => off a ha hu (fun h' => hu (h'.symm ▸ hp))⟩
  exact ⟨e,he,hp,off⟩

lemma packet_constant (h : Scene L e m d) (hr : r ∈ packet (active L e d) i) :
    score L d r = score L d i := by
  unfold packet at hr
  split at hr
  · next hp =>
    rcases mem_insert.mp hr with rfl|hh
    · rfl
    obtain ⟨hi,_,hl⟩ := of_decide_eq_true hp
    rw [mem_singleton.mp hh]
    exact tied h (h.bal i hi) (h.bal _ hl)
  · rw [mem_singleton.mp hr]

lemma packet_weight (h : Scene L e m d) (a : Pos) (f : Pos → ℝ) :
    ∑ t ∈ packet (active L e d) a, f t * score L d t =
      (∑ t ∈ packet (active L e d) a, f t) * score L d a := by
  rw [sum_mul]
  exact sum_congr rfl fun _ ht => by rw [packet_constant h ht]

lemma packets_sum (h : Scene L e m d)
    (hi : i ∈ readers L) (hj : j ∈ readers L) (hk : k ∈ readers L)
    (ij : tag i ≠ tag j) (ik : tag i ≠ tag k) (jk : tag j ≠ tag k)
    (hr : r ∈ readers L) (hout : r ∉ packets (active L e d) i j k)
    (off : ∀ a ∈ readers L, a ∉ packets (active L e d) i j k → a ≠ r → score L d a = 0)
    (f : Pos → ℝ) :
    let U := packet (active L e d)
    (∑ a ∈ U i, f a) * score L d i + (∑ a ∈ U j, f a) * score L d j +
      (∑ a ∈ U k, f a) * score L d k + f r * score L d r =
      ∑ a ∈ readers L, f a * score L d a := by
  let U := packet (active L e d)
  have sub : U i ∪ U j ∪ U k ⊆ readers L :=
    union_subset (union_subset (packet_sub hi) (packet_sub hj)) (packet_sub hk)
  have eq : (∑ a ∈ insert r (U i ∪ U j ∪ U k), f a * score L d a) =
      ∑ a ∈ readers L, f a * score L d a := by
    apply sum_subset (insert_subset hr sub)
    intro a ha hn
    rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun h' => hn (mem_insert.mpr (.inl h'))),
      mul_zero]
  have h₁ : Disjoint (U i) (U j) := packet_disj hi hj ij
  have h₂ : Disjoint (U i ∪ U j) (U k) := disjoint_union_left.mpr
    ⟨packet_disj hi hk ik,packet_disj hj hk jk⟩
  change r ∉ U i ∪ U j ∪ U k at hout
  rw [sum_insert hout,sum_union h₂,sum_union h₁] at eq
  unfold U at eq
  rw [packet_weight h,packet_weight h,packet_weight h,add_comm] at eq
  exact eq

lemma paired_high {A : Finset Pos} {i r : ℕ} (h : paired A (link i r) = true) :
    140 ≤ r := by
  have hh := (of_decide_eq_true h).2.1
  by_contra! hn
  exact (link_lt hn i).not_ge hh

lemma packet_pot (A : Finset Pos) (i : ℕ) {a : ℕ} (ha : a ∈ I) (l : Fin 4) :
    (∑ r ∈ packet A (link i a), potential r l) =
      shift (bv a (paired A (link i a))) (rate ^ i) l := by
  unfold packet
  by_cases hu : paired A (link i a) = true
  · have hn : link i a ≠ tag (link i a) := by
      rw [link_parent]
      exact fun eq => (par_lt ha).not_ge ((link_inj i eq) ▸ paired_high hu)
    rw [ite_eq_left hu,sum_insert (by simpa using hn),sum_singleton,link_parent,link_potential,link_potential]
    by_cases h : l = 3 <;> simp [shift,bv,h,hu,add_mul]
  · simp [hu,bv,link_potential]

lemma packet_count (A : Finset Pos) (i : ℕ) {a : ℕ} (ha : a ∈ I) :
    (∑ r ∈ packet A (link i a), (countRow r.2 : ℝ)) =
      ↑(amount a (paired A (link i a))) := by
  unfold packet
  by_cases hu : paired A (link i a) = true
  · have hn : link i a ≠ tag (link i a) := by
      rw [link_parent]
      exact fun eq => (par_lt ha).not_ge ((link_inj i eq) ▸ paired_high hu)
    rw [ite_eq_left hu,sum_insert (by simpa using hn),sum_singleton,link_parent,count_link,count_link]
    simp [amount,hu]
  · simp [hu,amount,count_link]

lemma no_scores (h : Scene L e m d)
    (off : ∀ a ∈ readers L, a ∉ packets (active L e d) i j k → a ≠ r → score L d a = 0)
    (hz : score L d i = 0 ∧ score L d j = 0 ∧ score L d k = 0 ∧ score L d r = 0) :
    ∀ a ∈ readers L, score L d a = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := hz
  intro a ha
  by_cases hq : a ∈ packets (active L e d) i j k
  · rcases mem_union.mp hq with hu|hu
    · rcases mem_union.mp hu with hf|hf
      · exact (packet_constant h hf).trans h1
      · exact (packet_constant h hf).trans h2
    · exact (packet_constant h hu).trans h3
  rcases eq_or_ne a r with rfl|ne
  · exact h4
  · exact off _ ha hq ne
end

end
end JR13
