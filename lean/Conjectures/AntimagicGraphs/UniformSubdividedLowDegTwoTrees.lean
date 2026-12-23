import Mathlib
import Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo

/- Uniform subdivision of trees. The edge at the parent lies in the top
   interval. For an odd number of base edges a nonzero cyclic translation
   of the other intervals moves the exceptional residue to a leaf.
   The balanced grouping lemmas below strengthen the block construction
   in AMLTree (TreesAtMostOneDegTwo) with two-sided bounds on each sum. -/
namespace USTree
open Finset Classical AMLTree
noncomputable section
variable {V : Type} [Fintype V]

def balanced (m c s : ℕ) : Prop :=
  m ∣ s ∧ c*m ≤ 2*s + m ∧ 2*s ≤ c*m + m

theorem exactBundle (m d n : ℕ) (k : V → ℕ) (hs : ∑ i, k i = n)
    (f : ℕ → Finset ℕ) (h : ∀ a < n, (f a).card = d ∧ (∑ x ∈ f a, x) = m)
    (hd : ∀ a < n, ∀ b < n, a ≠ b → Disjoint (f a) (f b)) :
    ∃ U : V → Finset ℕ,
      (∀ i, (U i).card = k i * d ∧ (∑ x ∈ U i, x) = k i * m) ∧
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
    · rw [sum_congr rfl (g := fun _ => m) (fun j _ => (h _ (e ⟨i,j⟩).isLt).2)]
      simp
  · intro i l hil
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ha
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hb
    exact hil (congrArg Sigma.fst (uniq ha hb))
  · intro i x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact ⟨_,(e ⟨i,a⟩).isLt,ha⟩

theorem tightBlocks (m : ℕ) (k : V → ℕ) (h : (∑ i, k i) + 1 = m)
    (hm : m % 2 = 1) (hk : ∀ i, k i ≠ 1) :
    ∃ U : V → Finset ℕ, (∀ i, (U i).card = k i ∧ balanced m (k i) (∑ x ∈ U i, x)) ∧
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
  obtain ⟨Y,yc,yd,yr⟩ := exactBundle m 2 _ p rfl (pair m r) (by
      intro a ha
      have hb := hip ha
      refine ⟨(pair_ok hb).1, ?_⟩
      unfold pair
      rw [sum_insert, sum_singleton] <;> try omega
      simp only [mem_singleton]; omega)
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
    refine ⟨(hpart i).symm, ?_⟩
    rw [(yc i).2,hpart i]
    have hdv := (xc i).2
    refine ⟨dvd_add hdv (dvd_mul_left _ _), ?_⟩
    have lo : (X i).card ≤ ∑ x ∈ X i, x := by
      simpa using (sum_le_sum (s := X i) (f := fun _ => 1) (g := fun x => x)
        (fun x hx => (hX i x hx).1))
    have hi : (∑ x ∈ X i, x) ≤ (X i).card * (m-1) := by
      simpa using (sum_le_sum (s := X i) (f := fun x => x) (g := fun _ => m-1)
        (fun x hx => Nat.le_sub_one_of_lt (hX i x hx).2.1))
    rw [(xc i).1] at lo hi
    rcases (show t i = 0 ∨ t i = 1 by unfold t; omega) with he|he
    · rw [he] at lo hi ⊢
      simp only [zero_mul,zero_add] at hi ⊢
      constructor <;> nlinarith
    · rw [he] at lo hi ⊢
      obtain ⟨a,ha⟩ := hdv
      rw [ha] at lo hi ⊢
      have ha1 : 1 ≤ a := by
        by_contra! e
        have : a = 0 := by omega
        simp [this] at lo
      have ha2 : a ≤ 2 := by
        by_contra! e
        have := Nat.mul_le_mul_left m (show 3 ≤ a by omega)
        omega
      rcases (show a = 1 ∨ a = 2 by omega) with e|e <;> rw [e] <;> constructor <;> nlinarith
  · intro i j hne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨xd i j hne,hd i j⟩,
      disjoint_union_right.mpr ⟨(hd j i).symm,yd i j hne⟩⟩
  · intro i x hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨(hX i x hx).1,(hX i x hx).2.1⟩
    · have := hY i x hx
      omega

variable [DecidableEq V]



theorem tightGroups (p : V → V) (D : Finset V) (m : ℕ) (hc : D.card + 1 = m)
    (hm : m % 2 = 1) (hk : ∀ i, (kids p D i).card ≠ 1) :
    ∃ L : V → ℕ, (∀ i ∈ D, 0 < L i ∧ L i < m) ∧ Set.InjOn L D ∧
      ∀ i, balanced m (kids p D i).card (∑ x ∈ kids p D i, L x) := by
  have h : (∑ i, (kids p D i).card) + 1 = m := by
    rw [←hc]
    simpa [kids] using (sum_fiberwise D p (fun _ => (1 : ℕ)))
  obtain ⟨U,hU,hd,hr⟩ := tightBlocks m _ h hm hk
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
variable {p : V → V} {r : V} {m k : ℕ}

def start (r : V) (L : V → ℕ) (v : V) := if v = r then 0 else L v

def wt (p : V → V) (r : V) (m k : ℕ) (L H : V → ℕ) (v : V) :=
  start r L v + (∑ x ∈ kids p (nr r) v, H x) +
    (kids p (nr r) v).card * ((k+1)*m)

structure Plan (p : V → V) (r : V) (m k : ℕ) (L H : V → ℕ) : Prop where
  low : ∀ x ∈ nr r, 0 < L x ∧ L x ≤ m
  high : ∀ x ∈ nr r, 0 < H x ∧ H x ≤ m
  li : Set.InjOn L (nr r)
  hi : Set.InjOn H (nr r)
  mix : Set.InjOn (fun x => L x + H x) (nr r)
  orig : Function.Injective (wt p r m k L H)
  apart : ∀ v, wt p r m k L H v ≤ m ∨
    ∀ x ∈ nr r, (2*k+1)*m + (L x + H x) < wt p r m k L H v

theorem remainder {s t a b M : ℕ} (hs : M ∣ s) (ht : M ∣ t)
    (ha : a < M) (hb : b < M) (he : a+s = b+t) : a = b := by
  have e := congrArg (· % M) he
  simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hs, Nat.mod_eq_zero_of_dvd ht,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using e

theorem monoSum {a b s t M : ℕ} (ha : balanced M a s) (hb : balanced M b t)
    (hlt : a < b) : s ≤ t := by
  have he := Nat.mul_le_mul_right M hlt
  rw [Nat.succ_mul] at he
  by_contra! hn
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) (Nat.dvd_sub ha.1 hb.1)
  have := ha.2.2
  have := hb.2.1
  omega


theorem moveMax {H : V → ℕ} (hn : (nr r).card = m) (hm : 2 ≤ m)
    (hr : 2 ≤ (kids p (nr r) r).card) (hc : ∀ i, (kids p (nr r) i).card ≠ 1)
    (hl : ∀ x ∈ nr r, 0 < H x ∧ H x ≤ m) (hi : Set.InjOn H (nr r)) :
    ∃ L : V → ℕ, (∀ x ∈ nr r, 0 < L x ∧ L x ≤ m) ∧ Set.InjOn L (nr r) ∧
    Set.InjOn (fun x => L x + H x) (nr r) ∧
    (∀ x ∈ nr r, L x = m → (kids p (nr r) x).card = 0) ∧
    (m % 2 = 1 → ∀ x ∈ nr r, L x + H x < 2*m) := by
  let a := if m % 2 = 1 then 0 else 1
  let b := if m % 2 = 1 then m else 1
  obtain ⟨z,hz,hzero,hb⟩ : ∃ z ∈ nr r, (kids p (nr r) z).card = 0 ∧ H z ≠ b := by
    by_contra! h
    let D := (nr r).filter fun x => H x = b
    have hd : D.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xx,xe⟩ := mem_filter.mp hx
      obtain ⟨yy,ye⟩ := mem_filter.mp hy
      exact hi xx yy (xe.trans ye.symm)
    have hh : (univ \ D).card * 2 ≤ ∑ i, (kids p (nr r) i).card := by
      calc
        _ = ∑ _i ∈ univ \ D, 2 := by simp
        _ ≤ ∑ i ∈ univ \ D, (kids p (nr r) i).card := by
          refine sum_le_sum ?_
          intro i hi'
          by_cases e : i = r
          · exact e.symm ▸ hr
          have hnr := (mem_nr (r:=r) i).mpr e
          have h0 : (kids p (nr r) i).card ≠ 0 := fun t =>
            (mem_sdiff.mp hi').2 (mem_filter.mpr ⟨hnr,h i hnr t⟩)
          have := hc i
          omega
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have hs : (∑ i, (kids p (nr r) i).card) = m := by
      simpa [kids,hn] using (sum_fiberwise (nr r) p (fun _ => (1 : ℕ)))
    have cc : (univ : Finset V).card = m+1 := by
      rw [← hn]; exact (card_erase_add_one (mem_univ r)).symm
    rw [card_sdiff_of_subset (subset_univ _),cc,hs] at hh
    omega
  let t := H z
  have ht := hl z hz
  have aa : (a = 0 ∧ m % 2 = 1 ∧ t < m ∨ a = 1 ∧ m % 2 = 0) ∧ a < t ∧ t ≤ m := by
    dsimp [t,a]; unfold b at hb
    split_ifs at * <;> omega
  let f := fun i : ℕ => if i ≤ a then i else if i ≤ t then i+(m-t) else i-t+a
  have hlow (x : V) (hx : x ∈ nr r) : 0 < f (H x) ∧ f (H x) ≤ m := by
    have := hl x hx
    unfold f
    split_ifs <;> omega
  refine ⟨fun x => f (H x),hlow,?_,?_,?_,?_⟩
  · intro x hx y hy e
    have := hl x hx
    have := hl y hy
    apply hi hx hy
    dsimp [f] at e
    split_ifs at e <;> omega
  · intro x hx y hy e
    have := hl x hx
    have := hl y hy
    apply hi hx hy
    dsimp [f] at e
    split_ifs at e <;> omega
  · intro x hx e
    have := hl x hx
    have ee : H x = t := by dsimp [f] at e; split_ifs at e <;> omega
    exact (hi hx hz ee).symm ▸ hzero
  · intro e x hx
    have := hl x hx
    dsimp [f]
    split_ifs <;> omega

theorem selfBound {L : V → ℕ} (hl : ∀ x ∈ nr r, 0 < L x ∧ L x ≤ m) (v : V) :
    start r L v ≤ m := by
  unfold start
  split
  · omega
  · exact (hl _ ((mem_nr _).mpr ‹_›)).2

theorem selfInj {L : V → ℕ} (hl : ∀ x ∈ nr r, 0 < L x ∧ L x ≤ m)
    (hi : Set.InjOn L (nr r)) : Function.Injective (start r L) := by
  intro u v e
  unfold start at e
  split_ifs at e with hu hv hv
  · exact hu.trans hv.symm
  · exact ((hl _ ((mem_nr _).mpr hv)).1.ne e).elim
  · exact ((hl _ ((mem_nr _).mpr hu)).1.ne e.symm).elim
  · exact hi ((mem_nr _).mpr hu) ((mem_nr _).mpr hv) e

theorem selfStrict {L : V → ℕ} (hm : 2 ≤ m)
    (hl : ∀ x ∈ nr r, 0 < L x ∧ L x ≤ m)
    (hz : ∀ x ∈ nr r, L x = m → (kids p (nr r) x).card = 0)
    (v : V) (hv : (kids p (nr r) v).card ≠ 0) : start r L v < m := by
  by_cases h : v = r
  · simp [start,h]; omega
  rw [start,ite_eq_right h]
  have e := (mem_nr (r:=r) v).mpr h
  exact lt_of_le_of_ne (hl v e).2 (fun he => hv (hz v e he))

theorem topIdentity (m k : ℕ) : (2*k+1)*m + m = 2*((k+1)*m) := by ring

theorem evenPlan (hm : (nr r).card = m) (he : m % 2 = 0) (hm2 : 2 ≤ m)
    (hr : 2 ≤ (kids p (nr r) r).card)
    (hc : ∀ i, (kids p (nr r) i).card ≠ 1) (k : ℕ) :
    ∃ L H, Plan p r m k L H := by
  obtain ⟨H,hh,hj,hb⟩ := tightGroups p (nr r) (m+1) (by omega) (by omega) hc
  have hH : ∀ x ∈ nr r, 0 < H x ∧ H x ≤ m :=
    fun x hx => ⟨(hh x hx).1,Nat.le_of_lt_succ (hh x hx).2⟩
  obtain ⟨L,hl,hi,hx,hz,_⟩ := moveMax hm hm2 hr hc hH hj
  have sl (v : V) : start r L v < m+1 := Nat.lt_succ_of_le (selfBound hl v)
  have si := selfInj hl hi
  have hlt (u v : V) (h : (kids p (nr r) u).card < (kids p (nr r) v).card) :
      wt p r m k L H u < wt p r m k L H v := by
    have le := monoSum (hb u) (hb v) h
    have b := Nat.mul_le_mul_right ((k+1)*m) h
    rw [Nat.succ_mul] at b
    have hkm : m ≤ (k+1)*m := by rw [Nat.succ_mul]; omega
    unfold wt
    by_cases h0 : (kids p (nr r) u).card = 0
    · have := hc v
      have := sl u
      have hh2 := Nat.mul_le_mul_right ((k+1)*m) (show 2 ≤ (kids p (nr r) v).card by omega)
      rw [h0,zero_mul]
      omega
    · have := selfStrict hm2 hl hz u h0
      omega
  refine ⟨L,H,hl,hH,hi,hj,hx,?_,?_⟩
  · intro u v h
    rcases lt_trichotomy (kids p (nr r) u).card (kids p (nr r) v).card with e|e|e
    · exact ((hlt u v e).ne h).elim
    · unfold wt at h
      rw [e] at h
      exact si (remainder (hb u).1 (hb v).1 (sl u) (sl v) (Nat.add_right_cancel h))
    · exact ((hlt v u e).ne h.symm).elim
  · intro v
    have hv1 := hc v
    by_cases h0 : (kids p (nr r) v).card = 0
    · left
      rw [wt,card_eq_zero.mp h0,sum_empty,card_empty,zero_mul,add_zero,add_zero]
      exact Nat.le_of_lt_succ (sl v)
    right
    have lo := (hb v).2.1
    have hx := Nat.mul_le_mul_right (m+1) (show 2 ≤ (kids p (nr r) v).card by omega)
    have hmul := Nat.mul_le_mul_right ((k+1)*m) (show 2 ≤ (kids p (nr r) v).card by omega)
    have hs := Nat.le_of_dvd (show 0 < ∑ x ∈ kids p (nr r) v, H x by omega) (hb v).1
    intro x h
    have := (hl x h).2
    have := (hh x h).2
    unfold wt
    have := topIdentity m k
    omega

theorem oddPlan (hm : (nr r).card = m) (he : m % 2 = 1) (hm2 : 2 ≤ m)
    (hr : 2 ≤ (kids p (nr r) r).card)
    (hc : ∀ i, (kids p (nr r) i).card ≠ 1) (k : ℕ) :
    ∃ L H, Plan p r m k L H := by
  obtain ⟨j,hj⟩ : ∃ i, 3 ≤ (kids p (nr r) i).card := by
    by_contra! h
    have hs : (∑ i, (kids p (nr r) i).card) = m := by
      simpa [kids,hm] using (sum_fiberwise (nr r) p (fun _ => (1 : ℕ)))
    have hd : 2 ∣ m := by
      rw [←hs]
      apply dvd_sum
      intro i _
      have := h i
      have := hc i
      omega
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (kids p (nr r) j).card by omega)
  obtain ⟨hz0,hzj⟩ := mem_filter.mp hz
  subst j
  let D := (nr r).erase z
  have hd (i) : (kids p D i).card ≠ 1 := by
    unfold D kids
    rw [filter_erase]
    by_cases hi : p z = i
    · subst i
      change ((kids p (nr r) (p z)).erase z).card ≠ 1
      rw [card_erase_of_mem hz]
      omega
    · rw [erase_eq_of_notMem (by simp [hi])]
      exact hc i
  obtain ⟨F,hf,fi,fd⟩ := grouped p D m ((card_erase_add_one hz0).trans hm) he hd
  let H := fun x => if x = z then m else F x
  have zH : H z = m := by simp [H]
  have small (x) (hx : x ∈ nr r) (e : x ≠ z) : 0 < H x ∧ H x < m := by
    simpa [H,e] using hf x (mem_erase.mpr ⟨e,hx⟩)
  have hh (x) (hx : x ∈ nr r) : 0 < H x ∧ H x ≤ m := by
    by_cases e : x = z
    · rw [e,zH]; omega
    exact ⟨(small x hx e).1,(small x hx e).2.le⟩
  have hj : Set.InjOn H (nr r) := by
    intro x hx y hy e
    by_cases a : x = z
    · subst x
      by_contra hne
      exact (small y hy (Ne.symm hne)).2.ne (e.symm.trans zH)
    by_cases b : y = z
    · subst y
      exact ((small x hx a).2.ne (e.trans zH)).elim
    exact fi (mem_erase.mpr ⟨a,hx⟩) (mem_erase.mpr ⟨b,hy⟩) (by simpa [H,a,b] using e)
  have hdv (i) : m ∣ ∑ x ∈ kids p (nr r) i, H x := by
    have eq : ∑ x ∈ kids p D i, H x = ∑ x ∈ kids p D i, F x :=
      sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp (mem_filter.mp hx).1).1
    have hh' : m ∣ ∑ x ∈ kids p D i, H x := eq.symm ▸ fd i
    unfold D kids at hh'
    rw [filter_erase] at hh'
    by_cases hz1 : z ∈ kids p (nr r) i
    · rw [←sum_erase_add _ _ hz1,zH]
      exact dvd_add hh' (dvd_refl _)
    · unfold kids at hz1 ⊢
      rwa [erase_eq_of_notMem hz1] at hh'
  obtain ⟨L,hl,hi,hx,hz',ht⟩ := moveMax hm hm2 hr hc hh hj
  have leaf (i) (e : (kids p (nr r) i).card = 0) : wt p r m k L H i = start r L i := by
    rw [wt,card_eq_zero.mp e,sum_empty,card_empty,zero_mul,add_zero,add_zero]
  have large (i) (e : (kids p (nr r) i).card ≠ 0) : 2*((k+1)*m) + m ≤ wt p r m k L H i := by
    have hv := hc i
    have hs : 0 < ∑ x ∈ kids p (nr r) i, H x :=
      sum_pos (fun x h => (hh x (mem_filter.mp h).1).1) (card_pos.mp (by omega))
    have := Nat.le_of_dvd hs (hdv i)
    have := Nat.mul_le_mul_right ((k+1)*m) (show 2 ≤ (kids p (nr r) i).card by omega)
    unfold wt
    omega
  refine ⟨L,H,hl,hh,hi,hj,hx,?_,?_⟩
  · intro u v h
    have hm' : 0 < (k+1)*m := Nat.mul_pos (by omega) (by omega)
    have hd' (i) : m ∣ (∑ x ∈ kids p (nr r) i, H x) + (kids p (nr r) i).card * ((k+1)*m) :=
      dvd_add (hdv i) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    apply selfInj hl hi
    by_cases hu : (kids p (nr r) u).card = 0
    · rw [leaf u hu] at h
      by_cases hv : (kids p (nr r) v).card = 0
      · rwa [leaf v hv] at h
      · have := large v hv
        have := selfBound hl u
        omega
    by_cases hv : (kids p (nr r) v).card = 0
    · rw [leaf v hv] at h
      have := large u hu
      have := selfBound hl v
      omega
    unfold wt at h
    rw [add_assoc,add_assoc (start r L v)] at h
    exact remainder (hd' u) (hd' v) (selfStrict hm2 hl hz' u hu) (selfStrict hm2 hl hz' v hv) h
  · intro i
    by_cases h0 : (kids p (nr r) i).card = 0
    · left; rw [leaf i h0]; exact selfBound hl i
    right
    intro x hx'
    have := ht he x hx'
    have := large i h0
    have := topIdentity m k
    omega

def tag (L H : V → ℕ) (m k : ℕ) (x : V) (j : ℕ) :=
  j*m + if j = k+1 then H x else L x

def inside (L H : V → ℕ) (m k : ℕ) (x : V) (i : ℕ) :=
  tag L H m k x i + tag L H m k x (i+1)

variable {L H : V → ℕ}

theorem tagBounds (h : Plan p r m k L H) {x : V} (hx : x ∈ nr r) (i : ℕ) :
    i*m < tag L H m k x i ∧ tag L H m k x i ≤ (i+1)*m := by
  have := h.high x hx
  have := h.low x hx
  rw [Nat.succ_mul]
  unfold tag
  split <;> omega

theorem tagInj (h : Plan p r m k L H) {x y : V} (hx : x ∈ nr r) (hy : y ∈ nr r)
    {i j : ℕ} (e : tag L H m k x i = tag L H m k y j) : x = y ∧ i = j := by
  have := tagBounds h hx i
  have := tagBounds h hy j
  have ij : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have := Nat.mul_le_mul_right m (show i+1 ≤ j from lt); omega
    · exact eq
    · have := Nat.mul_le_mul_right m (show j+1 ≤ i from gt); omega
  subst j
  unfold tag at e
  split_ifs at e
  · exact ⟨h.hi hx hy (Nat.add_left_cancel e), rfl⟩
  · exact ⟨h.li hx hy (Nat.add_left_cancel e), rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem insideForm (x : V) {i : ℕ} (hi : i ≤ k) :
    inside L H m k x i = (2*i+1)*m + (L x + if i = k then H x else L x) := by
  unfold inside tag
  simp only [ite_eq_right (show i ≠ k+1 by omega), Nat.add_right_cancel_iff]
  ring

theorem insideLT (h : Plan p r m k L H) {x y : V} (hx : x ∈ nr r) (hy : y ∈ nr r)
    {i j : ℕ} (lt : i < j) : inside L H m k x i < inside L H m k y j := by
  have := tagBounds h hx i
  have := tagBounds h hx (i+1)
  have := tagBounds h hy j
  have := tagBounds h hy (j+1)
  have := Nat.mul_le_mul_right m (show i+1 ≤ j from lt)
  have := Nat.mul_le_mul_right m (show i+1+1 ≤ j+1 by omega)
  unfold inside
  omega

theorem insideInj (h : Plan p r m k L H) {x y : V} (hx : x ∈ nr r) (hy : y ∈ nr r)
    {i j : ℕ} (hi : i ≤ k) (e : inside L H m k x i = inside L H m k y j) :
    x = y ∧ i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((insideLT h hx hy lt).ne e).elim
  · subst j
    rw [insideForm x hi,insideForm y hi] at e
    split_ifs at e
    · exact ⟨h.mix hx hy (Nat.add_left_cancel e), rfl⟩
    · exact ⟨h.li hx hy (by omega), rfl⟩
  · exact ((insideLT h hy hx gt).ne e.symm).elim

theorem separate (h : Plan p r m k L H) {x : V} (hx : x ∈ nr r) {i : ℕ}
    (hi : i ≤ k) (v : V) : wt p r m k L H v ≠ inside L H m k x i := by
  rcases h.apart v with le|gt
  · have := (tagBounds h hx (i+1)).1
    have := Nat.mul_le_mul_right m (show 1 ≤ i+1 by omega)
    unfold inside
    omega
  · have ht : inside L H m k x k < wt p r m k L H v := by
      rw [insideForm x le_rfl,ite_eq_left rfl]
      exact gt x hx
    rcases hi.eq_or_lt with rfl|hlt
    · exact ht.ne'
    · exact ((insideLT h hx hx hlt).trans ht).ne'

variable {R : V → V → Prop} [DecidableRel R]

abbrev Arc (R : V → V → Prop) := {q : V × V // R q.1 q.2}
abbrev VX (R : V → V → Prop) (k : ℕ) := V ⊕ (Arc R × Fin (k+1))

def sg (R : V → V → Prop) (k : ℕ) : SimpleGraph (VX R k) :=
  SimpleGraph.fromRel fun a b =>
    match a,b with
    | Sum.inl u, Sum.inr (q,i) => q.1.1 = u ∧ i.1 = 0 ∨ q.1.2 = u ∧ i.1 = k
    | Sum.inr (q,i), Sum.inr (t,j) => q = t ∧ i.1 + 1 = j.1
    | _,_ => False

def node (k : ℕ) (e : Arc R) (j : ℕ) : VX R k :=
  if j = 0 then Sum.inl e.1.1 else
  if h : j ≤ k+1 then Sum.inr (e,⟨j-1,by omega⟩) else Sum.inl e.1.2

def seg (k : ℕ) (e : Arc R) (j : ℕ) := s(node k e j,node k e (j+1))

section
omit [Fintype V] [DecidableEq V] [DecidableRel R]

theorem innerNode (e : Arc R) (i : Fin (k+1)) :
    node k e (i.val+1) = Sum.inr (e,i) := by simp [node, Nat.le_of_lt_succ i.isLt]

theorem innerMem (e q : Arc R) (i : Fin (k+1)) (j : ℕ) :
    Sum.inr (q,i) ∈ seg k e j ↔ q = e ∧ (j = i.val ∨ j = i.val+1) := by
  simp only [seg,Sym2.mem_iff,node]
  split_ifs <;> (try simp only [Sum.inr.injEq, Prod.mk.injEq,Fin.ext_iff]) <;> grind

theorem outerMem (e : Arc R) (v : V) (j : ℕ) (hj : j ≤ k+1) :
    Sum.inl v ∈ seg k e j ↔ (v = e.1.1 ∧ j = 0) ∨ (v = e.1.2 ∧ j = k+1) := by
  simp only [seg,Sym2.mem_iff,node]
  split_ifs <;> (try simp only [Sum.inl.injEq]) <;> grind

theorem segAdj (e : Arc R) (j : ℕ) (hj : j ≤ k+1) :
    (sg R k).Adj (node k e j) (node k e (j+1)) := by
  rw [sg,fromRel_adj]
  unfold node
  split_ifs <;> simp only [ne_eq,reduceCtorEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff] <;> grind

theorem segInj {e q : Arc R} {i j : ℕ} (hi : i ≤ k+1) (hj : j ≤ k+1)
    (hne : e.1.1 ≠ e.1.2) (eq : seg k e i = seg k q j) : e = q ∧ i = j := by
  have key (t : Fin (k+1)) : (i = t.val ∨ i = t.val+1) → e = q ∧ (j = t.val ∨ j = t.val+1) := by
    intro h
    exact (innerMem q e t j).mp (eq ▸ (innerMem e e t i).mpr ⟨rfl,h⟩)
  have he : e = q := (key ⟨i-1,by omega⟩ (by simp only; omega)).1
  subst q
  refine ⟨rfl,?_⟩
  have ninj {a b : ℕ} (h1 : a ≤ k+2) (h2 : b ≤ k+2)
      (hn : node k e a = node k e b) : a = b := by
    unfold node at hn
    split_ifs at hn <;> simp only [Sum.inl.injEq,Sum.inr.injEq,
      Prod.mk.injEq,Fin.ext_iff] at hn <;> grind
  rcases Sym2.eq_iff.mp eq with h|h
  · exact ninj (by omega) (by omega) h.1
  · have a := ninj (by omega) (by omega) h.1
    have b := ninj (by omega) (by omega) h.2
    omega

theorem coverLeft (e : Arc R) (i : Fin (k+1)) (v : V)
    (h : (sg R k).Adj (Sum.inl v) (Sum.inr (e,i))) :
    ∃ j ≤ k+1, s(Sum.inl v,Sum.inr (e,i)) = seg k e j := by
  simp [sg,fromRel_adj] at h
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · refine ⟨0,by omega,?_⟩
    subst i
    have he : node k e (0+1) = Sum.inr (e,(0 : Fin (k+1))) := innerNode e 0
    rw [seg,he]
    simp [node]
  · refine ⟨k+1,le_rfl,?_⟩
    unfold seg
    have he := innerNode e i
    rw [h] at he
    rw [he,Sym2.eq_iff]
    right
    simp [node]

theorem coverMid (e : Arc R) (i j : Fin (k+1)) (h : i.val+1 = j.val) :
    ∃ l ≤ k+1, s(Sum.inr (e,i),Sum.inr (e,j)) = seg k e l := by
  refine ⟨i.val+1,by omega,?_⟩
  rw [seg,innerNode]
  have he := innerNode e j
  rw [← h] at he
  rw [he]

theorem cover (u v : VX R k) (h : (sg R k).Adj u v) :
    ∃ e : Arc R, ∃ j ≤ k+1, s(u,v) = seg k e j := by
  rcases u with a|⟨e,i⟩ <;> rcases v with b|⟨q,j⟩
  · simp [sg,fromRel_adj] at h
  · exact ⟨q,coverLeft q j a h⟩
  · rw [Sym2.eq_swap]
    exact ⟨e,coverLeft e i b h.symm⟩
  · simp [sg,fromRel_adj] at h
    rcases h.2 with ⟨rfl,t⟩|⟨rfl,t⟩
    · exact ⟨e,coverMid e i j t⟩
    · rw [Sym2.eq_swap]
      exact ⟨q,coverMid q j i t⟩

def child (p : V → V) (e : Arc R) :=
  if p e.1.1 = e.1.2 then e.1.1 else e.1.2

def idx (p : V → V) (k : ℕ) (e : Arc R) (j : ℕ) :=
  if p e.1.1 = e.1.2 then j else k+1-j

def revPos (p : V → V) (k : ℕ) (e : Arc R) (i : Fin (k+1)) :=
  if p e.1.1 = e.1.2 then i.val else k-i.val

variable {G : SimpleGraph V}

structure Orient (G : SimpleGraph V) (R : V → V → Prop) : Prop where
  edge : ∀ u v, G.Adj u v ↔ R u v ∨ R v u
  uniq : ∀ u v, ¬ (R u v ∧ R v u)

theorem Orient.ne (o : Orient G R) (e : Arc R) : e.1.1 ≠ e.1.2 :=
  ((o.edge _ _).mpr (Or.inl e.2)).ne

end
omit [Fintype V] [DecidableRel R] in
theorem idxBound {e : Arc R} {i : ℕ} (hi : i ≤ k+1) : idx p k e i ≤ k+1 := by
  unfold idx
  split <;> omega

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel R] in
theorem childInfo (o : Orient G R) (hp : Root G r p) (e : Arc R) :
    child p e ∈ nr r ∧ line p (child p e) = s(e.1.1,e.1.2) := by
  have hh := (o.edge _ _).mpr (Or.inl e.2)
  have ha := o.ne e
  have hnr (a b : V) (h : G.Adj a b) (he : p a = b) : a ≠ r := by
    intro h0
    subst a
    have eq : line p r = line p b := by
      rw [line,line,he,hp.near b h.symm,Sym2.eq_swap]
    exact h.ne (hp.inj eq)
  rw [mem_nr,child]
  split
  next h => exact ⟨hnr _ _ hh h,by rw [line,h]⟩
  next h =>
    have hr := hp.back _ _ hh h
    exact ⟨hnr _ _ hh.symm hr,by rw [line,hr,Sym2.eq_swap]⟩

omit [DecidableRel R] in
theorem childInj (o : Orient G R) (hp : Root G r p) :
    Function.Injective (child (R:=R) p) := by
  intro e q h
  have eq := (childInfo o hp e).2.symm.trans ((congrArg (line p) h).trans (childInfo o hp q).2)
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact Subtype.ext (Prod.ext a b)
  · exact (o.uniq _ _ ⟨e.2,by rw [a,b]; exact q.2⟩).elim

theorem childImage (o : Orient G R) (hp : Root G r p) :
    (univ : Finset (Arc R)).image (child p) = nr r := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact (childInfo o hp e).1
  · intro hx
    rcases (o.edge _ _).mp (hp.adj x ((mem_nr _).mp hx)) with h|h
    · let e : Arc R := ⟨(x,p x),h⟩
      exact mem_image.mpr ⟨e,mem_univ _,hp.inj (childInfo o hp e).2⟩
    · let e : Arc R := ⟨(p x,x),h⟩
      exact mem_image.mpr ⟨e,mem_univ _,hp.inj ((childInfo o hp e).2.trans Sym2.eq_swap)⟩

def pairs (R : V → V → Prop) [DecidableRel R] (k : ℕ) :=
  (univ : Finset (Arc R)) ×ˢ range (k+2)

def edgeOf (k : ℕ) (a : Arc R × ℕ) := seg k a.1 a.2

variable [DecidableRel (sg R k).Adj]

theorem edgeImage : (pairs R k).image (edgeOf k) = (sg R k).edgeFinset := by
  ext a
  induction a using Sym2.inductionOn with
  | _ u v =>
    rw [mem_edgeFinset,mem_edgeSet,mem_image]
    constructor
    · rintro ⟨⟨e,j⟩,ha,he⟩
      have b := mem_range.mp (mem_product.mp ha).2
      have hh := segAdj e j (show j ≤ k+1 by exact Nat.le_of_lt_succ b)
      rw [←mem_edgeSet,←he]
      exact hh
    · intro h
      obtain ⟨e,j,hj,he⟩ := cover u v h
      exact ⟨(e,j),mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hj)⟩,he.symm⟩

omit [DecidableEq V] [DecidableRel G.Adj] [DecidableRel (sg R k).Adj] in
theorem edgeInj (o : Orient G R) : Set.InjOn (edgeOf (R:=R) k) (pairs R k) := by
  rintro ⟨e,i⟩ hi ⟨q,j⟩ hj he
  have ha := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hi).2)
  have hb := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hj).2)
  obtain ⟨rfl,rfl⟩ := segInj ha hb (o.ne e) he
  rfl

def valAt (p : V → V) (L H : V → ℕ) (m k : ℕ) (a : Arc R × ℕ) :=
  tag L H m k (child p a.1) (idx p k a.1 a.2)

def Valid (p : V → V) (L H : V → ℕ) (m k : ℕ) (f : Sym2 (VX R k) → ℕ) :=
  ∀ (e : Arc R) (i : ℕ), i ≤ k+1 → f (seg k e i) = valAt p L H m k (e,i)

theorem getLabels (o : Orient G R) (hp : Root G r p) (hm : (nr r).card = m)
    (h : Plan p r m k L H) :
    ∃ f : Sym2 (VX R k) → ℕ, Valid p L H m k f ∧
      Set.BijOn f (sg R k).edgeSet (Set.Icc 1 (sg R k).edgeFinset.card) := by
  let emb : ↥(pairs R k) → Sym2 (VX R k) := fun a => edgeOf k a.val
  let val : ↥(pairs R k) → ℕ := fun a => valAt p L H m k a.val
  have ei : Function.Injective emb :=
    fun a b eq => Subtype.ext (edgeInj o a.property b.property eq)
  let f := Function.extend emb val (fun _ => 0)
  have hf (a : Arc R × ℕ) (ha : a ∈ pairs R k) : f (edgeOf k a) = valAt p L H m k a :=
    ei.extend_apply val _ ⟨a,ha⟩
  have nc : (sg R k).edgeFinset.card = (k+2)*m := by
    rw [←edgeImage,card_image_of_injOn (edgeInj o)]
    have ca := congrArg Finset.card (childImage o hp)
    rw [card_image_of_injective _ (childInj o hp),hm] at ca
    rw [pairs,card_product,card_range,ca,mul_comm]
  have hinj : Set.InjOn f (sg R k).edgeFinset := by
    intro x hx y hy eq
    change x ∈ (sg R k).edgeFinset at hx
    change y ∈ (sg R k).edgeFinset at hy
    rw [←edgeImage] at hx hy
    obtain ⟨⟨e,i⟩,he,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨q,j⟩,hq,rfl⟩ := mem_image.mp hy
    rw [hf _ he,hf _ hq] at eq
    have hi : i ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp he).2)
    have hj : j ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hq).2)
    obtain ⟨a,b⟩ := tagInj h (childInfo o hp e).1 (childInfo o hp q).1 eq
    have eq' := childInj o hp a
    subst q
    change idx p k e i = idx p k e j at b
    have : i = j := by unfold idx at b; split_ifs at b <;> omega
    rw [this]
  have sur : (sg R k).edgeFinset.image f = Icc 1 (sg R k).edgeFinset.card := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      rw [← edgeImage] at ha
      obtain ⟨⟨e,i⟩,he,rfl⟩ := mem_image.mp ha
      have hi : i ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp he).2)
      rw [mem_Icc,nc,hf _ he]
      have bd := tagBounds h (childInfo o hp e).1 (idx p k e i)
      have bb := idxBound (p:=p) (e:=e) hi
      exact ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) bd.1),
        bd.2.trans (Nat.mul_le_mul_right m (Nat.succ_le_succ bb))⟩
    · rw [Nat.card_Icc,card_image_of_injOn hinj]
      omega
  refine ⟨f,fun e i hi => hf (e,i) (mem_product.mpr
    ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hi)⟩),?_⟩
  have hs := congrArg (fun s : Finset ℕ => (s : Set ℕ)) sur
  rw [coe_image,coe_Icc] at hs
  rw [←hs,←coe_edgeFinset]
  exact hinj.bijOn_image

variable {f : Sym2 (VX R k) → ℕ}

omit [DecidableRel G.Adj] in
theorem insideEq (o : Orient G R) (hf : Valid p L H m k f) (e : Arc R) (i : Fin (k+1)) :
    (∑ a ∈ (sg R k).incidenceFinset (Sum.inr (e,i)), f a) =
      inside L H m k (child p e) (revPos p k e i) := by
  have hi := Nat.le_of_lt_succ i.isLt
  have hc : (sg R k).incidenceFinset (Sum.inr (e,i)) = {seg k e i.val,seg k e (i.val+1)} := by
    ext a
    rw [mem_incidenceFinset]
    change (a ∈ (sg R k).edgeSet ∧ _ ) ↔ _
    rw [← mem_edgeFinset,←edgeImage,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      obtain ⟨⟨q,j⟩,_,rfl⟩ := mem_image.mp ha
      obtain ⟨rfl,hj⟩ := (innerMem q e i j).mp hb
      rcases hj with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨mem_image.mpr ⟨(e,i.val),mem_product.mpr
          ⟨mem_univ _,mem_range.mpr (by dsimp; omega)⟩,rfl⟩,
          (innerMem _ _ _ _).mpr ⟨rfl,Or.inl rfl⟩⟩
      · exact ⟨mem_image.mpr ⟨(e,i.val+1),mem_product.mpr
          ⟨mem_univ _,mem_range.mpr (by dsimp; omega)⟩,rfl⟩,
          (innerMem _ _ _ _).mpr ⟨rfl,Or.inr rfl⟩⟩
  have hn : seg k e i.val ∉ ({seg k e (i.val+1)} : Finset _) := by
    intro a
    have he := (segInj (by omega) (by omega) (o.ne e) (mem_singleton.mp a)).2
    omega
  rw [hc,sum_insert hn,sum_singleton,hf e i.val (by omega),hf e _ (by omega)]
  dsimp only [inside,valAt,revPos,idx]
  split
  · rfl
  · rw [show k+1-(i.val+1) = k-i.val by omega, show k+1-i.val = k-i.val+1 by omega]
    omega

def share (p : V → V) (L H : V → ℕ) (m k : ℕ) (v x : V) :=
  (if x = v then L x else 0) + (if p x = v then (k+1)*m + H x else 0)

omit [DecidableRel (sg R k).Adj] [DecidableRel R] in
theorem endpoints (o : Orient G R) (hp : Root G r p) (hf : Valid p L H m k f)
    (v : V) (e : Arc R) :
    (∑ i ∈ range (k+2), if Sum.inl v ∈ seg k e i then f (seg k e i) else 0) =
      share p L H m k v (child p e) := by
  have hh := (o.edge _ _).mpr (Or.inl e.2)
  have hsum :
      (∑ i ∈ range (k+2), if Sum.inl v ∈ seg k e i then f (seg k e i) else 0) =
      ∑ i ∈ range (k+2), ((if i = 0 then (if e.1.1 = v then f (seg k e 0) else 0) else 0) +
        if i = k+1 then (if e.1.2 = v then f (seg k e (k+1)) else 0) else 0) := by
    apply sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [outerMem e v i hi']
    split_ifs <;> grind
  rw [hsum,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega)),hf e 0 (by omega),hf e (k+1) le_rfl]
  by_cases h : p e.1.1 = e.1.2
  · simp [valAt,idx,child,share,h,tag]
  · have hr := hp.back _ _ hh h
    simp [valAt,idx,child,share,h,hr,tag,add_comm]

theorem outsideEq (o : Orient G R) (hp : Root G r p) (hf : Valid p L H m k f) (v : V) :
    (∑ a ∈ (sg R k).incidenceFinset (Sum.inl v), f a) = wt p r m k L H v := by
  have hc : (sg R k).incidenceFinset (Sum.inl v) =
      (sg R k).edgeFinset.filter (fun a => Sum.inl v ∈ a) := by
    ext a
    rw [mem_incidenceFinset,mem_filter,mem_edgeFinset]
    rfl
  rw [hc,sum_filter,←edgeImage,sum_image (edgeInj o),pairs,sum_product]
  calc
    _ = ∑ e : Arc R, share p L H m k v (child p e) := sum_congr rfl fun e _ => endpoints o hp hf v e
    _ = ∑ x ∈ nr r, share p L H m k v x := by
      rw [← childImage o hp,sum_image (childInj o hp).injOn]
    _ = _ := by
      unfold share wt start kids
      rw [sum_add_distrib,sum_ite_eq',← sum_filter,sum_add_distrib,sum_const,smul_eq_mul]
      by_cases h : v = r <;> simp [h] <;> omega

theorem conclusion (o : Orient G R) (hp : Root G r p) (hm : (nr r).card = m)
    (h : Plan p r m k L H) : Magic (sg R k) := by
  obtain ⟨f,hf,hb⟩ := getLabels o hp hm h
  have hi (e : Arc R) (i : Fin (k+1)) : revPos p k e i ≤ k := by
    unfold revPos
    split <;> omega
  refine ⟨f,hb,?_⟩
  intro a b e
  rcases a with v|⟨u,i⟩ <;> rcases b with w|⟨z,j⟩ <;> dsimp only at e
  · rw [outsideEq o hp hf,outsideEq o hp hf] at e
    exact congrArg Sum.inl (h.orig e)
  · rw [outsideEq o hp hf,insideEq o hf] at e
    exact (separate h (childInfo o hp z).1 (hi z j) v e).elim
  · rw [outsideEq o hp hf,insideEq o hf] at e
    exact (separate h (childInfo o hp u).1 (hi u i) w e.symm).elim
  · rw [insideEq o hf,insideEq o hf] at e
    obtain ⟨ha,hc⟩ := insideInj h (childInfo o hp u).1 (childInfo o hp z).1 (hi u i) e
    have hu := childInj o hp ha
    subst z
    have he : i = j := by
      apply Fin.ext
      unfold revPos at hc
      split_ifs at hc <;> omega
    rw [he]

theorem finish (o : Orient G R) (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hu : (univ.filter fun v : V => G.degree v = 2).card ≤ 1) : Magic (sg R k) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r,hr,hu'⟩ : ∃ r, 2 ≤ G.degree r ∧ ∀ i, G.degree i = 2 → i = r := by
    by_cases h : ∃ v, G.degree v = 2
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,hv.ge,fun i hi => card_le_one.mp hu i (by simp [hi]) v (by simp [hv])⟩
    · obtain ⟨a,ha⟩ := ht.exists_vert_degree_one_of_nontrivial
      obtain ⟨v,_,hv⟩ := bigNeighbor ht a (by omega)
      exact ⟨v,hv,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨p,hp⟩ := rooting ht r
  have hm : 2 ≤ (nr r).card := by simp [nr]; omega
  have hr' : 2 ≤ (kids p (nr r) r).card := by
    have h := hp.count r
    simp at h
    omega
  have hc (i) : (kids p (nr r) i).card ≠ 1 := by
    by_cases e : i = r
    · subst i; omega
    have h := hp.count i
    rw [ite_eq_right e] at h
    exact fun h1 => e (hu' i (by omega))
  obtain ⟨L,H,h⟩ : ∃ L H, Plan p r (nr r).card k L H := by
    by_cases e : (nr r).card % 2 = 0
    · exact evenPlan rfl e hm hr' hc k
    · exact oddPlan rfl (by omega) hm hr' hc k
  exact conclusion o hp rfl h

end
end USTree

theorem Conjectures.AntimagicGraphs.UniformSubdividedLowDegTwoTrees : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsOrientation : ∀ {V : Type} (G : SimpleGraph V) (R : V → V → Prop), Prop :=
    fun G R =>
      (∀ u v, G.Adj u v ↔ R u v ∨ R v u) ∧ (∀ u v, ¬ (R u v ∧ R v u))
  let subdivGraph : ∀ {V : Type} (R : V → V → Prop) (k : ℕ),
      SimpleGraph (V ⊕ ({ p : V × V // R p.1 p.2 } × Fin (k + 1))) :=
    fun {V} R k =>
      SimpleGraph.fromRel fun a b =>
        match a, b with
        | Sum.inl u, Sum.inr (p, i) => p.1.1 = u ∧ i.1 = 0 ∨ p.1.2 = u ∧ i.1 = k
        | Sum.inr (p, i), Sum.inr (q, j) => p = q ∧ i.1 + 1 = j.1
        | _, _ => False
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (R : V → V → Prop) [DecidableRel R] (k : ℕ)
      [DecidableRel (subdivGraph R k).Adj],
    IsOrientation G R →
    G.IsTree → 3 ≤ Fintype.card V →
    (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ 1 →
    IsAntimagic (subdivGraph R k)) := by
  intro IsAntimagic IsOrientation subdivGraph V _ _ G _ R _ k dec ho ht hn hu
  let _ : DecidableRel (USTree.sg R k).Adj := dec
  exact USTree.finish (k:=k) (G:=G) (R:=R) ⟨ho.1,ho.2⟩ ht hn hu
