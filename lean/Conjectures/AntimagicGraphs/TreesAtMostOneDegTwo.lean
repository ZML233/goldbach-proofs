import Mathlib

/-!
# Antimagic trees with at most one vertex of degree two

Based on the zero-sum block method of Kaplan, Lev and Roditty (2009)
and the corrected theorem of Liang, Wong and Zhu (2014), DOI
10.1016/j.disc.2014.04.021.  We give a direct construction. In an odd
modulus, double the indices of the middle column modulo 2r+1 to make
2r disjoint zero-sum triples. In even order we set aside an edge with
the largest label; if two sums tie, complement every other label.
-/
namespace AMLTree
open Finset Classical
noncomputable section

def triple (m r i : ℕ) : Finset ℕ :=
  if i < r then {i+1, r+i+1, m-(r+2*i+2)}
  else {m-(2*r-i), r+i+1, m-(2*i+1-r)}

def pair (m r i : ℕ) : Finset ℕ := {3*r+i+1,m-(3*r+i+1)}

theorem triple_ok {m r i : ℕ} (hm : 6*r < m) (hi : i < 2*r) :
    (triple m r i).card = 3 ∧ m ∣ ∑ x ∈ triple m r i, x := by
  unfold triple
  split
  · constructor
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp only [mem_insert, mem_singleton] <;> omega
    · refine ⟨1,?_⟩
      rw [sum_insert, sum_insert, sum_singleton] <;> simp only [mem_insert, mem_singleton, Nat.mul_one] <;> omega
  · constructor
    · rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;> simp only [mem_insert, mem_singleton] <;> omega
    · refine ⟨2,?_⟩
      rw [sum_insert, sum_insert, sum_singleton] <;> (try simp only [mem_insert, mem_singleton]) <;> omega

theorem tri_range {m r i x : ℕ} (hm : 6*r < m) (hi : i < 2*r) (h : x ∈ triple m r i) :
    0 < x ∧ x < m ∧ (x ≤ 3*r ∨ m-3*r ≤ x) := by
  unfold triple at h
  split at h <;> simp at h <;> omega

theorem tri_disj {m r i j : ℕ} (hm : 6*r < m) (hi : i < 2*r) (hj : j < 2*r)
    (hn : i ≠ j) : Disjoint (triple m r i) (triple m r j) := by
  apply disjoint_left.mpr
  intro x a b
  unfold triple at a b
  split at a <;> split at b <;> simp at a b <;> omega

theorem pair_ok {m r i : ℕ} (hi : 2*(3*r+i+1) < m) :
    (pair m r i).card = 2 ∧ m ∣ ∑ x ∈ pair m r i, x := by
  unfold pair
  constructor
  · rw [card_insert_of_notMem,card_singleton]
    simp; omega
  · refine ⟨1,?_⟩
    rw [sum_insert, sum_singleton] <;> simp only [mem_singleton, Nat.mul_one] <;> omega

variable {V : Type} [Fintype V]

theorem bundle (m d n : ℕ) (k : V → ℕ) (hs : ∑ i, k i = n)
    (f : ℕ → Finset ℕ) (h : ∀ a < n, (f a).card = d ∧ m ∣ ∑ x ∈ f a, x)
    (hd : ∀ a < n, ∀ b < n, a ≠ b → Disjoint (f a) (f b)) :
    ∃ U : V → Finset ℕ,
      (∀ i, (U i).card = k i * d ∧ m ∣ ∑ x ∈ U i, x) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      ∀ i x, x ∈ U i → ∃ a < n, x ∈ f a := by
  let e := Fintype.equivFinOfCardEq (α := Σ i, Fin (k i)) (n := n)
    (by simp [Fintype.card_sigma,hs])
  let g := fun i (j : Fin (k i)) => f (e ⟨i,j⟩)
  have uniq {i l : V} {a : Fin (k i)} {b : Fin (k l)} {x : ℕ}
      (ha : x ∈ g i a) (hb : x ∈ g l b) : (Sigma.mk i a : Σ i, Fin (k i)) = ⟨l,b⟩ := by
    apply e.injective
    apply Fin.ext
    by_contra hn
    exact disjoint_left.mp (hd _ (e ⟨i,a⟩).isLt _ (e ⟨l,b⟩).isLt hn) ha hb
  refine ⟨fun i => univ.biUnion (g i), ?_, ?_, ?_⟩
  · intro i
    have hp : (↑(univ : Finset (Fin (k i))) : Set _).PairwiseDisjoint (g i) := by
      intro a _ b _ hab
      apply disjoint_left.mpr
      intro x ha hb
      exact hab (by simpa using uniq ha hb)
    dsimp only
    rw [card_biUnion hp, sum_biUnion hp]
    constructor
    · rw [sum_congr rfl (g := fun _ => d) (fun j _ => (h _ (e ⟨i,j⟩).isLt).1)]
      simp
    · exact dvd_sum fun j _ => (h _ (e ⟨i,j⟩).isLt).2
  · intro i l hil
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ha
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hb
    exact hil (congrArg Sigma.fst (uniq ha hb))
  · intro i x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact ⟨_,(e ⟨i,a⟩).isLt,ha⟩

theorem blocks (m : ℕ) (k : V → ℕ) (h : (∑ i, k i) + 1 = m)
    (hm : m % 2 = 1) (hk : ∀ i, k i ≠ 1) :
    ∃ U : V → Finset ℕ, (∀ i, (U i).card = k i ∧ m ∣ ∑ x ∈ U i, x) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      ∀ i x, x ∈ U i → 0 < x ∧ x < m := by
  let t := fun i => k i % 2
  let p := fun i => (k i - 3*t i)/2
  have hpart (i) : k i = t i * 3 + p i * 2 := by
    have := hk i
    dsimp [p,t]
    omega
  have ht : (∑ i, t i)*3 + (∑ i, p i)*2 + 1 = m := by
    rw [sum_mul,sum_mul,←sum_add_distrib,←sum_congr rfl (fun i _ => hpart i)]
    exact h
  let r := (∑ i, t i)/2
  have htr : ∑ i, t i = 2*r := by unfold r; omega
  have hm' : 6*r < m := by omega
  obtain ⟨X,xc,xd,xr⟩ := bundle m 3 (2*r) t htr (triple m r)
    (fun _ hi => triple_ok hm' hi) (fun _ hi _ hj hn => tri_disj hm' hi hj hn)
  have hip {i} (h : i < ∑ i, p i) : 2*(3*r+i+1) < m := by omega
  obtain ⟨Y,yc,yd,yr⟩ := bundle m 2 _ p rfl (pair m r) (fun _ hi => pair_ok (hip hi))
    (by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro x xa xb
      simp [pair] at xa xb
      omega)
  have hX (i x) (hx : x ∈ X i) : 0 < x ∧ x < m ∧ (x ≤ 3*r ∨ m-3*r ≤ x) := by
    obtain ⟨a,ha,hh⟩ := xr i x hx
    exact tri_range hm' ha hh
  have hY (i x) (hx : x ∈ Y i) : 3*r < x ∧ x < m-3*r := by
    obtain ⟨a,ha,hh⟩ := yr i x hx
    simp [pair] at hh
    omega
  have hd (i j) : Disjoint (X i) (Y j) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := hX i x hx
    have := hY j x hy
    omega
  refine ⟨fun i => X i ∪ Y i, ?_, ?_, ?_⟩
  · intro i
    rw [card_union_of_disjoint (hd i i),sum_union (hd i i),(xc i).1,(yc i).1]
    exact ⟨(hpart i).symm,dvd_add (xc i).2 (yc i).2⟩
  · intro i j hne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨xd i j hne,hd i j⟩,
      disjoint_union_right.mpr ⟨(hd j i).symm,yd i j hne⟩⟩
  · intro i x hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨(hX i x hx).1,(hX i x hx).2.1⟩
    · have := hY i x hx
      omega

variable [DecidableEq V]

def kids (p : V → V) (D : Finset V) (i : V) := D.filter fun a => p a = i

theorem grouped (p : V → V) (D : Finset V) (m : ℕ) (hc : D.card + 1 = m)
    (hm : m % 2 = 1) (hk : ∀ i, (kids p D i).card ≠ 1) :
    ∃ L : V → ℕ, (∀ i ∈ D, 0 < L i ∧ L i < m) ∧ Set.InjOn L D ∧
      ∀ i, m ∣ ∑ x ∈ kids p D i, L x := by
  have h : (∑ i, (kids p D i).card) + 1 = m := by
    rw [←hc]
    simpa [kids] using (sum_fiberwise D p (fun _ => (1 : ℕ)))
  obtain ⟨U,hU,hd,hr⟩ := blocks m _ h hm hk
  let e := fun i => Finset.equivOfCardEq (hU i).1.symm
  let L := fun x => if hx : x ∈ D then
    (e (p x) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩).val else 0
  have he (i) (x : kids p D i) : L x = (e i x).val := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨hx',hxi⟩ := mem_filter.mp hx
    subst i
    simp [L,hx']
  have mem (x) (hx : x ∈ D) : L x ∈ U (p x) := by
    simp only [L,dite_eq_left hx]
    exact Subtype.property _
  refine ⟨L,fun x hx => hr _ _ (mem x hx),?_,?_⟩
  · intro x hx y hy heq
    have hi : p x = p y := by
      by_contra hne
      exact disjoint_left.mp (hd _ _ hne) (mem x hx) (heq.symm ▸ mem y hy)
    let a : kids p D (p x) := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    let b : kids p D (p x) := ⟨y,mem_filter.mpr ⟨hy,hi.symm⟩⟩
    have hab : (e _ a).val = (e _ b).val := (he _ a).symm.trans (heq.trans (he _ b))
    exact congrArg Subtype.val ((e _).injective (Subtype.ext hab))
  · intro i
    have ht : ∑ x ∈ kids p D i, L x = ∑ y ∈ U i, y := by
      rw [← sum_attach,← sum_attach (U i)]
      exact Fintype.sum_equiv (e i) _ _ (he i)
    rw [ht]
    exact (hU i).2

open SimpleGraph
variable {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {p : V → V}

def nr (r : V) := (univ : Finset V).erase r
@[simp] theorem mem_nr (x : V) : x ∈ nr r ↔ x ≠ r := by simp [nr]

def line (p : V → V) (x : V) := s(x,p x)

structure Root (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : V → V) : Prop where
  adj : ∀ x, x ≠ r → G.Adj x (p x)
  near : ∀ x, G.Adj x r → p x = r
  inj : Function.Injective (line p)
  onto : (nr r).image (line p) = G.edgeFinset

theorem rooting (ht : G.IsTree) (r : V) : ∃ p, Root G r p := by
  have h (x : V) : ∃ y, (x = r → y = r) ∧
      (x ≠ r → G.Adj x y ∧ G.dist y r < G.dist x r) := by
    by_cases e : x = r
    · exact ⟨r,fun _ => rfl,fun hn => (hn e).elim⟩
    obtain ⟨q,hq⟩ := (ht.connected x r).exists_walk_length_eq_dist
    cases q with
    | nil => contradiction
    | @cons x y z hx w =>
      exact ⟨y,fun he => (e he).elim,fun _ => ⟨hx,by
        rw [← hq, Walk.length_cons]
        exact Nat.lt_succ_of_le (dist_le w)⟩⟩
  choose p hp0 hp using h
  have hi : Function.Injective (line p) := by
    intro x y he
    rcases Sym2.eq_iff.mp he with hh|⟨h₁,h₂⟩
    · exact hh.1
    by_cases a : x = r
    · rw [←h₂,a,hp0 r rfl]
    by_cases b : y = r
    · rw [h₁,b,hp0 r rfl]
    have f := (hp x a).2
    have g := (hp y b).2
    rw [h₂] at f
    rw [←h₁] at g
    omega
  refine ⟨p,fun x hx => (hp x hx).1,?_,hi,?_⟩
  · intro x hxr
    have d := (hp x hxr.ne).2
    rw [dist_eq_one_iff_adj.mpr hxr] at d
    exact ht.connected.dist_eq_zero_iff.mp (by omega)
  · apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (hp x (mem_nr x |>.mp hx)).1)
    · rw [card_image_of_injective _ hi, nr, card_erase_of_mem (mem_univ _), card_univ,
        ← ht.card_edgeFinset]
      omega

theorem Root.back (hp : Root G r p) (x y : V) (hxy : G.Adj x y) (hn : p x ≠ y) :
    p y = x := by
  have he : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr ((G.mem_edgeSet).mpr hxy)
  rw [← hp.onto] at he
  obtain ⟨a,_,ha⟩ := mem_image.mp he
  rcases Sym2.eq_iff.mp ha with ⟨rfl,b⟩|⟨rfl,b⟩
  · exact (hn b).elim
  · exact b

def score (p : V → V) (r : V) (L : V → ℕ) (v : V) :=
  (if v = r then 0 else L v) + ∑ x ∈ kids p (nr r) v, L x

theorem Root.eval (hp : Root G r p) (f : Sym2 V → ℕ) (L : V → ℕ)
    (hf : ∀ x, f (line p x) = L x) (v : V) :
    (∑ e ∈ G.incidenceFinset v, f e) = score p r L v := by
  have he : G.incidenceFinset v = ((nr r).filter (fun x => v ∈ line p x)).image (line p) := by
    ext e
    rw [mem_incidenceFinset]
    change (e ∈ G.edgeSet ∧ v ∈ e) ↔ _
    rw [← mem_edgeFinset,←hp.onto]
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨x,⟨hx,h⟩,rfl⟩
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,h⟩
  rw [he, sum_image hp.inj.injOn,sum_filter]
  calc
    _ = ∑ x ∈ nr r, ((if x = v then L x else 0) + if p x = v then L x else 0) := by
      apply sum_congr rfl
      intro x hx
      have hne := (hp.adj x ((mem_nr _).mp hx)).ne
      rw [hf]
      simp only [line, Sym2.mem_iff]
      split_ifs <;> grind
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',score,kids,sum_filter]
      by_cases h : v = r <;> simp [h]

theorem Root.count (hp : Root G r p) (v : V) :
    (if v = r then 0 else 1) + (kids p (nr r) v).card = G.degree v := by
  simpa [score] using (hp.eval (fun _ => 1) (fun _ => 1) (fun _ => rfl) v).symm

def Magic (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)

theorem Root.win (hp : Root G r p) (m : ℕ) (L : V → ℕ)
    (hb : ∀ x ∈ nr r, 0 < L x ∧ L x ≤ (nr r).card ∧ L x ≤ m)
    (hi : Set.InjOn L (nr r)) (hd : ∀ i, m ∣ ∑ x ∈ kids p (nr r) i, L x)
    (htie : ∀ x ∈ nr r, L x = m → score p r L x ≠ score p r L r) :
    Magic G := by
  let f := Function.extend (line p) L (fun _ => 0)
  have hf : ∀ x, f (line p x) = L x := hp.inj.extend_apply L _
  have hc : G.edgeFinset.card = (nr r).card := by
    rw [← hp.onto,card_image_of_injective _ hp.inj]
  have hm (x) : score p r L x % m = (if x = r then 0 else L x % m) := by
    rw [score,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd x),Nat.add_zero,Nat.mod_mod]
    split <;> simp
  have hl (x) (hx : x ∈ nr r) : score p r L x ≠ score p r L r := by
    by_cases h : L x = m
    · exact htie x hx h
    have h0 := hb x hx
    intro he
    have e := congrArg (· % m) he
    rw [hm,hm,ite_eq_right ((mem_nr _).mp hx),ite_eq_left rfl,Nat.mod_eq_of_lt (by omega : L x < m)] at e
    omega
  refine ⟨f,?_,?_⟩
  · have he : (nr r).image L = Icc 1 G.edgeFinset.card := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        rw [mem_Icc,hc]
        exact ⟨(hb _ hx).1,(hb _ hx).2.1⟩
      · rw [Nat.card_Icc,hc,card_image_of_injOn hi]
        omega
    have he' := congrArg (fun s : Finset ℕ => (s : Set ℕ)) he
    rw [coe_image,coe_Icc] at he'
    rw [←he',← coe_edgeFinset,←hp.onto,coe_image]
    refine Set.BijOn.mk ?_ ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,(hf x).symm⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ heq
      rw [hf,hf] at heq
      exact congrArg _ (hi hx hy heq)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,hf x⟩
  · intro x y h
    dsimp only at h
    rw [hp.eval _ _ hf,hp.eval _ _ hf] at h
    by_cases hx : x = r
    · subst x
      by_contra hn
      exact hl _ ((mem_nr _).mpr (Ne.symm hn)) h.symm
    by_cases hy : y = r
    · subst y
      exact (hl _ ((mem_nr _).mpr hx) h).elim
    have hx' := (mem_nr x).mpr hx
    have hy' := (mem_nr y).mpr hy
    apply hi hx' hy'
    have e := congrArg (· % m) h
    rw [hm,hm,ite_eq_right hx,ite_eq_right hy] at e
    have a := hb x hx'
    have b := hb y hy'
    rcases (a.2.2).eq_or_lt with eq|lt <;> rcases (b.2.2).eq_or_lt with eq'|lt'
    · exact eq.trans eq'.symm
    · rw [eq,Nat.mod_self,Nat.mod_eq_of_lt lt'] at e
      omega
    · rw [eq',Nat.mod_self,Nat.mod_eq_of_lt lt] at e
      omega
    · rwa [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt'] at e

theorem Root.dual (hp : Root G r p) {z : V} (hz : z ∈ nr r) (m : ℕ) (L J : V → ℕ)
    (he : ∀ x ∈ nr r, L x + J x = m + if x = z then m else 0) (v : V) :
    score p r L v + score p r J v =
      G.degree v * m + (if v = z then m else 0) + (if p z = v then m else 0) := by
  have h₁ : (if v = r then 0 else L v) + (if v = r then 0 else J v) =
      (if v = r then 0 else 1) * m + (if v = z then m else 0) := by
    by_cases hv : v = r
    · have hne := ((mem_nr z).mp hz).symm
      simp [hv,hne]
    · simpa [hv] using he v ((mem_nr _).mpr hv)
  have h₂ : (∑ x ∈ kids p (nr r) v, L x) + (∑ x ∈ kids p (nr r) v, J x) =
      (kids p (nr r) v).card * m + (if p z = v then m else 0) := by
    unfold kids
    rw [←sum_add_distrib,sum_congr (rfl : ((nr r).filter fun x => p x = v) = _) (g := fun x => m + if x = z then m else 0)
      (fun x hx => he x (mem_filter.mp hx).1),sum_add_distrib,sum_const,smul_eq_mul,
      sum_ite_eq' _ _ (fun _ => m)]
    simp only [mem_filter,hz,true_and]
  rw [score,score,add_add_add_comm,h₁,h₂,← hp.count v,add_mul]
  omega

theorem Root.odd_case (hp : Root G r p) (ho : ((nr r).card + 1) % 2 = 1)
    (hk : ∀ i, (kids p (nr r) i).card ≠ 1) : Magic G := by
  obtain ⟨L,lh,li,ld⟩ := grouped p (nr r) _ rfl ho hk
  refine hp.win _ L (fun x hx => ⟨(lh x hx).1,?_,(lh x hx).2.le⟩) li ld ?_
  · exact Nat.le_of_lt_succ (lh _ hx).2
  · intro x hx he
    exact ((lh x hx).2.ne he).elim

theorem Root.even_case (hp : Root G r p) (hm : (nr r).card % 2 = 1)
    (z : V) (hz : z ≠ r)
    (hk : ∀ i, (kids p (nr r) i).card = 1 ↔ p z = i)
    (hne : G.degree z + 1 ≠ G.degree r + (if p z = r then 1 else 0)) : Magic G := by
  let m := (nr r).card
  let D := (nr r).erase z
  have hz' : z ∈ nr r := (mem_nr _).mpr hz
  have hc : D.card + 1 = m := card_erase_add_one hz'
  have hm' : 0 < m := card_pos.mpr ⟨z,hz'⟩
  have hd (i) : (kids p D i).card ≠ 1 := by
    unfold D kids
    rw [filter_erase]
    by_cases hi : p z = i
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hz',hi⟩)]
      change (kids p (nr r) i).card - 1 ≠ 1
      rw [(hk i).mpr hi]
      decide
    · rw [erase_eq_of_notMem (by simp [hi])]
      exact mt (hk i).mp hi
  obtain ⟨L,lh,li,ld⟩ := grouped p D m hc hm hd
  let F := fun x => if x = z then m else L x
  let J := fun x => if x = z then m else m-L x
  have hj (x) (hx : x ∈ nr r) : F x + J x = m + if x = z then m else 0 := by
    by_cases h : x = z
    · simp [F,J,h]
    · have := lh x (mem_erase.mpr ⟨h,hx⟩)
      simp [F,J,h]
      omega
  have win (f : V → ℕ) (fz : f z = m) (fb : ∀ i ∈ D, 0 < f i ∧ f i < m)
      (fi : Set.InjOn f D) (fd : ∀ i, m ∣ ∑ x ∈ kids p D i, f x)
      (ft : score p r f z ≠ score p r f r) : Magic G := by
    have hg (x) (hx : x ∈ nr r) (he : x ≠ z) := fb x (mem_erase.mpr ⟨he,hx⟩)
    refine hp.win m f ?_ ?_ ?_ ?_
    · intro x hx
      change 0 < f x ∧ f x ≤ m ∧ f x ≤ m
      by_cases he : x = z
      · subst x
        rw [fz]
        exact ⟨hm',le_rfl,le_rfl⟩
      · exact ⟨(hg _ hx he).1,(hg _ hx he).2.le,(hg _ hx he).2.le⟩
    · intro x hx y hy e
      by_cases h : x = z
      · subst x
        by_contra h
        exact (hg _ hy (Ne.symm h)).2.ne (e.symm.trans fz)
      by_cases g : y = z
      · subst y
        exact ((hg _ hx h).2.ne (e.trans fz)).elim
      exact fi (mem_erase.mpr ⟨h,hx⟩) (mem_erase.mpr ⟨g,hy⟩) e
    · intro i
      have hh := fd i
      unfold D kids at hh
      rw [filter_erase] at hh
      by_cases hz0 : z ∈ kids p (nr r) i
      · rw [←sum_erase_add _ _ hz0]
        exact dvd_add hh (fz.symm ▸ dvd_refl _)
      · unfold kids at hz0 ⊢
        rwa [erase_eq_of_notMem hz0] at hh
    · intro x hx e
      by_cases h : x = z
      · exact h.symm ▸ ft
      exact ((hg _ hx h).2.ne e).elim
  have hf (i) : ∑ x ∈ kids p D i, F x = ∑ x ∈ kids p D i, L x :=
    sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp (mem_filter.mp hx).1).1
  by_cases ht : score p r F z = score p r F r
  · apply win J (by simp [J])
    · intro i hi
      have h := lh i hi
      rw [show J i = m - L i from ite_eq_right (mem_erase.mp hi).1]
      omega
    · intro x hx y hy e
      have a := lh x hx
      have b := lh y hy
      simp only [J,ite_eq_right (mem_erase.mp hx).1,ite_eq_right (mem_erase.mp hy).1] at e
      exact li hx hy (by omega)
    · intro i
      have ha : m ∣ (∑ x ∈ kids p D i, L x) + (∑ x ∈ kids p D i, J x) := by
        rw [←sum_add_distrib]
        apply dvd_sum
        intro x hx
        obtain ⟨hn,hx'⟩ := mem_erase.mp (mem_filter.mp hx).1
        simpa [F,hn] using (show m ∣ F x + J x by rw [hj x hx'];simp [hn])
      exact (Nat.dvd_add_iff_right (ld i)).mpr ha
    · intro he
      have a := hp.dual hz' m F J hj z
      have b := hp.dual hz' m F J hj r
      have hnz := (hp.adj z hz).ne.symm
      rw [ht,he,ite_eq_left rfl,ite_eq_right hnz,add_zero] at a
      rw [ite_eq_right hz.symm,add_zero] at b
      apply hne
      apply Nat.mul_right_cancel hm'
      rw [add_mul,add_mul,one_mul]
      by_cases hv : p z = r
      · rw [ite_eq_left hv,one_mul]
        rw [ite_eq_left hv] at b
        exact a.symm.trans b
      · rw [ite_eq_right hv,zero_mul]
        rw [ite_eq_right hv] at b
        exact a.symm.trans b
  · refine win F (by simp [F]) ?_ ?_ ?_ ht
    · intro x hx
      simpa [F,(mem_erase.mp hx).1] using lh x hx
    · intro x hx y hy e
      exact li hx hy (by simpa [F,(mem_erase.mp hx).1,(mem_erase.mp hy).1] using e)
    · intro i
      rw [hf]
      exact ld i

theorem bigNeighbor (ht : G.IsTree) (v : V) (hn : G.degree v + 1 < Fintype.card V) :
    ∃ a, G.Adj v a ∧ 2 ≤ G.degree a := by
  by_contra! h
  let s := insert v (G.neighborFinset v)
  have reach {x y : V} (q : G.Walk x y) (hy : y ∈ s) : x ∈ s := by
    induction q with
    | nil => exact hy
    | @cons x a y hxa q ih =>
      have ha := ih hy
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxa.symm)
      · have hav := (G.mem_neighborFinset v a).mp ha
        have hc : (G.neighborFinset a).card ≤ 1 := by
          rw [card_neighborFinset_eq_degree]
          exact Nat.le_of_lt_succ (h _ hav)
        have e := card_le_one.mp hc x ((G.mem_neighborFinset _ _).mpr hxa.symm)
          v ((G.mem_neighborFinset _ _).mpr hav.symm)
        exact mem_insert.mpr (Or.inl e)
  have hu : univ ⊆ s := fun x _ => (ht.connected x v).elim fun q => reach q (mem_insert_self _ _)
  have hc := card_le_card hu
  have hf := card_insert_le v (G.neighborFinset v)
  rw [card_neighborFinset_eq_degree] at hf
  rw [card_univ] at hc
  unfold s at hc
  omega

theorem pick_side (ht : G.IsTree) (hn : 4 ≤ Fintype.card V) (v : V) (hv : G.degree v = 2)
    (hu : ∀ i, G.degree i = 2 → i = v) :
    ∃ r z, G.Adj v r ∧ G.Adj v z ∧ z ≠ r ∧ 2 ≤ G.degree r ∧ G.degree z + 1 ≠ G.degree r := by
  obtain ⟨x,hx,hx2⟩ := bigNeighbor ht v (by omega)
  have hc : (G.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree,hv]
  obtain ⟨y,hy,hne⟩ : ∃ y, G.Adj v y ∧ y ≠ x := by
    have he : ((G.neighborFinset v).erase x).Nonempty := by
      rw [← card_pos,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hx),hc]
      decide
    obtain ⟨y,hy⟩ := he
    exact ⟨y,(G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2,(mem_erase.mp hy).1⟩
  have hx3 : G.degree x ≠ 2 := by
    exact fun hh => hx.ne (hu _ hh).symm
  by_cases h : G.degree y + 1 = G.degree x
  · exact ⟨y,x,hy,hx,hne.symm,by omega,by omega⟩
  · exact ⟨x,y,hx,hy,hne,hx2,h⟩

theorem result (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hu : (univ.filter fun v : V => G.degree v = 2).card ≤ 1) : Magic G := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have cn (v : V) : (nr v).card = Fintype.card V - 1 := by simp [nr]
  have uniq (v : V) (hv : G.degree v = 2) (i : V) (hi : G.degree i = 2) : i = v :=
    card_le_one.mp hu i (by simp [hi]) v (by simp [hv])
  obtain ⟨a,ha⟩ := ht.exists_vert_degree_one_of_nontrivial
  by_cases ho : Fintype.card V % 2 = 1
  · obtain ⟨r,hr⟩ : ∃ r, G.degree r ≠ 1 ∧ ∀ i, G.degree i = 2 → i = r := by
      by_cases h : ∃ v, G.degree v = 2
      · obtain ⟨v,hv⟩ := h
        exact ⟨v,by omega,uniq v hv⟩
      · obtain ⟨x,_,hx⟩ := bigNeighbor ht a (by omega)
        exact ⟨x,by omega,fun i hi => (h ⟨i,hi⟩).elim⟩
    obtain ⟨p,hp⟩ := rooting ht r
    apply hp.odd_case (by rw [cn];omega)
    intro i
    have h := hp.count i
    by_cases e : i = r
    · subst i
      simp at h
      exact h.symm ▸ hr.1
    · rw [ite_eq_right e] at h
      exact fun he => e (hr.2 i (by omega))
  have h4 : 4 ≤ Fintype.card V := by omega
  by_cases h : ∃ v, G.degree v = 2
  · obtain ⟨v,hv⟩ := h
    obtain ⟨r,z,hvr,hvz,hzr,hr,hne⟩ := pick_side ht h4 v hv (uniq v hv)
    obtain ⟨p,hp⟩ := rooting ht r
    have hpz : p z = v := hp.back _ _ hvz (by rw [hp.near _ hvr]; exact hzr.symm)
    apply hp.even_case (by rw [cn]; omega) z hzr
    · intro i
      have h := hp.count i
      rw [hpz]
      constructor
      · intro hi
        by_cases he : i = r
        · subst i
          simp at h
          omega
        · rw [ite_eq_right he] at h
          exact (uniq v hv i (by omega)).symm
      · rintro rfl
        rw [ite_eq_right hvr.ne] at h
        omega
    · simpa [hpz,hvr.ne] using hne
  · obtain ⟨z,haz,hz⟩ := bigNeighbor ht a (by omega)
    obtain ⟨p,hp⟩ := rooting ht a
    have hpz := hp.near z haz.symm
    apply hp.even_case (by rw [cn];omega) z haz.ne.symm
    · intro i
      have hc := hp.count i
      rw [hpz]
      by_cases e : i = a
      · subst i
        simp at hc
        simp [hc,ha]
      · rw [ite_eq_right e] at hc
        have h2 : G.degree i ≠ 2 := fun hi => h ⟨i,hi⟩
        exact iff_of_false (by omega) (Ne.symm e)
    · simp [hpz,ha]
      omega

end
end AMLTree


theorem Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTree → 3 ≤ Fintype.card V →
    (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ 1 →
    IsAntimagic G) := by
  intro IsAntimagic V _ _ G _ ht hn hu
  exact AMLTree.result ht hn hu
