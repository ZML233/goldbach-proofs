import Mathlib
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.AntimagicBase

/- Assign consecutive intervals, longest path first. The only adjustment ever
needed is to exchange the first two labels when the initial sum is odd and
the longest path has length at least three. We use the isomorphism lemma
from the verified AntimagicBase module. -/

namespace ThetaLabels
open Finset SimpleGraph AntimagicResearch
variable {k : ℕ} {a : Fin k → ℕ}

abbrev Node (a : Fin k → ℕ) := Bool ⊕ (Σ i : Fin k, Fin (a i - 1))
abbrev Slot (a : Fin k → ℕ) := Σ i : Fin k, Fin (a i)

def rel (a : Fin k → ℕ) (x y : Node a) : Prop :=
  match x, y with
  | Sum.inl false, Sum.inl true => ∃ i : Fin k, a i = 1
  | Sum.inl false, Sum.inr ⟨_, s⟩ => s.1 = 0
  | Sum.inl true, Sum.inr ⟨i, s⟩ => s.1 + 2 = a i
  | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, t⟩ => i = j ∧ s.1 + 1 = t.1
  | _, _ => False

abbrev graph (a : Fin k → ℕ) := SimpleGraph.fromRel (rel a)

def left (p : Slot a) : Node a :=
  if h : p.2.val = 0 then .inl false
  else .inr ⟨p.1,⟨p.2.val-1,by have := p.2.isLt; omega⟩⟩

def right (p : Slot a) : Node a :=
  if h : p.2.val+1 = a p.1 then .inl true
  else .inr ⟨p.1,⟨p.2.val,by have := p.2.isLt; omega⟩⟩

def edge (p : Slot a) := s(left p,right p)

lemma lr (p : Slot a) : (graph a).Adj (left p) (right p) := by
  have := p.2.isLt
  change left p ≠ right p ∧ (rel a (left p) (right p) ∨ rel a (right p) (left p))
  unfold left right
  split_ifs with h g g
  · exact ⟨by simp,.inl ⟨p.1,by omega⟩⟩
  · exact ⟨by simp,.inl h⟩
  · exact ⟨by simp,.inr (by simp only [rel]; omega)⟩
  · refine ⟨?_,.inl ⟨rfl,by dsimp; omega⟩⟩
    simp only [ne_eq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq,Fin.mk.injEq]
    omega

lemma keyL {p q : Slot a} (h : left p = left q) :
    (p.2.val = 0 ∧ q.2.val = 0) ∨ p = q := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  simp only [left] at h
  split_ifs at h with hb hc hc
  · exact .inl ⟨hb,hc⟩
  · obtain ⟨rfl,he⟩ := Sigma.mk.inj (Sum.inr.inj h)
    have hbc := congrArg Fin.val (eq_of_heq he)
    right
    congr 1
    exact Fin.ext (by dsimp at hbc; omega)

lemma keyR {p q : Slot a} (h : right p = right q) :
    (p.2.val+1 = a p.1 ∧ q.2.val+1 = a q.1) ∨ p = q := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  simp only [right] at h
  split_ifs at h with hb hc hc
  · exact .inl ⟨hb,hc⟩
  · obtain ⟨rfl,he⟩ := Sigma.mk.inj (Sum.inr.inj h)
    right
    congr 1
    have hb' := congrArg Fin.val (eq_of_heq he)
    exact Fin.ext hb'

lemma forward {p q : Slot a} (h : left p = right q) : q.2.val < p.2.val := by
  unfold left right at h
  split_ifs at h
  · simp at h
  have r := congrArg (fun v : Node a => Sum.elim (fun _ => 0) (fun z => z.2.val) v) h
  change p.2.val - 1 = q.2.val at r
  omega

lemma inj (hs : (univ.filter (fun i => a i = 1)).card ≤ 1) :
    Function.Injective (@edge k a) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with ⟨l,r⟩|⟨l,r⟩
  · rcases keyL l with ⟨b,c⟩|e
    · rcases keyR r with ⟨d,f⟩|e
      · have eq := card_le_one.mp hs p.1
          (mem_filter.mpr ⟨mem_univ p.1,by omega⟩) q.1 (mem_filter.mpr ⟨mem_univ q.1,by omega⟩)
        rcases p with ⟨i,x⟩
        rcases q with ⟨j,y⟩
        change i = j at eq
        subst j
        exact congrArg (Sigma.mk i) (Fin.ext (b.trans c.symm))
      · exact e
    · exact e
  · exact (lt_asymm (forward l) (forward r.symm)).elim

lemma covers {x y : Node a} (h : rel a x y) : ∃ p : Slot a, edge p = s(x,y) := by
  rcases x with (_|_)|⟨i,b⟩ <;> rcases y with (_|_)|⟨j,c⟩ <;> simp only [rel] at h
  · obtain ⟨i,hi⟩ := h
    exact ⟨⟨i,⟨0,by omega⟩⟩,by simp [edge,left,right,hi]⟩
  · refine ⟨⟨j,⟨0,by omega⟩⟩,?_⟩
    simp [edge,left,right,← h,show c.val+1 ≠ a j by omega]
  · refine ⟨⟨j,⟨c.val+1,by omega⟩⟩,?_⟩
    rw [Sym2.eq_swap]
    simp [edge,left,right,h]
  · obtain ⟨rfl,h⟩ := h
    refine ⟨⟨i,⟨c.val,by omega⟩⟩,?_⟩
    have eq : (⟨c.val-1,by omega⟩ : Fin (a i-1)) = b := Fin.ext (by dsimp; omega)
    simp [edge,left,right,show c.val ≠ 0 by omega,show c.val+1 ≠ a i by omega,eq]


lemma edge_image (a : Fin k → ℕ) [DecidableRel (graph a).Adj] :
    univ.image (@edge k a) = (graph a).edgeFinset := by
  ext e
  rw [mem_image,mem_edgeFinset]
  constructor
  · rintro ⟨p,_,rfl⟩
    exact lr p
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have hh : (graph a).Adj x y := h
      rcases hh.2 with h|h
      · obtain ⟨p,hp⟩ := covers h
        exact ⟨p,mem_univ _,hp⟩
      · obtain ⟨p,hp⟩ := covers h
        exact ⟨p,mem_univ _,hp.trans (Sym2.eq_swap ..)⟩

def first (ha : ∀ i, 1 ≤ a i) (i : Fin k) : Slot a := ⟨i,⟨0,ha i⟩⟩
def last (ha : ∀ i, 1 ≤ a i) (i : Fin k) : Slot a := ⟨i,⟨a i-1,by have := ha i; omega⟩⟩
def prev (i : Fin k) (u : Fin (a i-1)) : Slot a := ⟨i,⟨u.val,by omega⟩⟩
def nextE (i : Fin k) (u : Fin (a i-1)) : Slot a := ⟨i,⟨u.val+1,by omega⟩⟩

lemma hitL (ha : ∀ i, 1 ≤ a i) (p : Slot a) :
    Sum.inl false ∈ edge p ↔ p ∈ univ.image (first ha) := by
  rcases p with ⟨i,b⟩
  rw [edge,Sym2.mem_iff,mem_image]
  constructor
  · intro h
    have eq : b.val = 0 := by
      by_contra hn
      simp [left,right,hn] at h
      split at h <;> simp at h
    exact ⟨i,mem_univ _,congrArg (Sigma.mk i) (Fin.ext eq.symm)⟩
  · rintro ⟨j,_,hj⟩
    rw [← hj]
    simp [first,left]

lemma hitR (ha : ∀ i, 1 ≤ a i) (p : Slot a) :
    Sum.inl true ∈ edge p ↔ p ∈ univ.image (last ha) := by
  rcases p with ⟨i,b⟩
  rw [edge,Sym2.mem_iff,mem_image]
  constructor
  · intro h
    have eq : b.val+1 = a i := by
      by_contra hn
      simp [left,right,hn] at h
      split at h <;> simp at h
    exact ⟨i,mem_univ _,congrArg (Sigma.mk i) (Fin.ext (by dsimp; omega))⟩
  · rintro ⟨j,_,hj⟩
    rw [← hj]
    simp [last,right,Nat.sub_add_cancel (ha j)]

lemma hitI (i : Fin k) (u : Fin (a i-1)) (p : Slot a) :
    Sum.inr ⟨i,u⟩ ∈ edge p ↔ p ∈ ({prev i u,nextE i u} : Finset (Slot a)) := by
  rw [edge,Sym2.mem_iff,mem_insert,mem_singleton]
  constructor
  · rcases p with ⟨j,b⟩
    rintro (h|h)
    · right
      simp only [left] at h
      split at h
      · contradiction
      obtain ⟨rfl,hu⟩ := Sigma.mk.inj (Sum.inr.inj h)
      have h' := congrArg Fin.val (eq_of_heq hu)
      exact congrArg (Sigma.mk i) (Fin.ext (by dsimp at h' ⊢; omega))
    · left
      simp only [right] at h
      split at h
      · contradiction
      obtain ⟨rfl,hu⟩ := Sigma.mk.inj (Sum.inr.inj h)
      have eq := congrArg Fin.val (eq_of_heq hu).symm
      exact congrArg (Sigma.mk i) (Fin.ext eq)
  · rintro (rfl|rfl)
    · right
      simp [prev,right,show u.val+1 ≠ a i by omega]
    · left
      simp [nextE,left]


def off (a : Fin k → ℕ) (r : Equiv.Perm (Fin k)) (i : Fin k) :=
  ∑ j ∈ univ.filter (fun j => r j < r i), a j

lemma sep (a : Fin k → ℕ) (r : Equiv.Perm (Fin k)) {i j : Fin k}
    (h : r i < r j) : off a r i + a i ≤ off a r j := by
  rw [add_comm,off,off,← sum_insert (by simp : i ∉ univ.filter (fun b => r b < r i))]
  apply sum_le_sum_of_subset
  intro z hz
  rcases mem_insert.mp hz with rfl|h'
  · exact mem_filter.mpr ⟨mem_univ _,h⟩
  · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp h').2 h⟩

lemma limit (a : Fin k → ℕ) (r : Equiv.Perm (Fin k)) (i : Fin k) :
    off a r i + a i ≤ ∑ j, a j := by
  rw [add_comm,off,← sum_insert (by simp : i ∉ univ.filter (fun b => r b < r i))]
  exact sum_le_sum_of_subset (subset_univ _)

def idx (r : Equiv.Perm (Fin k)) (p : Slot a) := off a r p.1 + p.2.val + 1

lemma idx_inj (r : Equiv.Perm (Fin k)) : Function.Injective (@idx k a r) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  simp only [idx] at eq
  rcases lt_trichotomy (r i) (r j) with l|e|l
  · have := sep a r l
    omega
  · obtain rfl := r.injective e
    exact congrArg (Sigma.mk i) (Fin.ext (by omega))
  · have := sep a r l
    omega

def alter (b : Bool) (n : ℕ) :=
  if b then (if n = 1 then 2 else if n = 2 then 1 else n) else n

lemma alter_inj (b : Bool) : Function.Injective (alter b) := by
  intro i j h
  unfold alter at h
  split_ifs at h <;> omega

lemma adjacent_inj (b : Bool) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (h : alter b i + alter b (i+1) = alter b j + alter b (j+1)) : i = j := by
  unfold alter at h
  split_ifs at h <;> omega

lemma slot_bound (r : Equiv.Perm (Fin k)) (p : Slot a) :
    idx r p ∈ Set.Icc 1 (∑ j, a j) := by
  have := limit a r p.1
  have := p.2.isLt
  unfold idx
  exact ⟨by omega,by omega⟩

lemma off_next {r : Equiv.Perm (Fin k)} {i j : Fin k}
    (h : (r i).val + 1 = (r j).val) :
    off a r j = off a r i + a i := by
  have e : univ.filter (fun z => r z < r j) = insert i (univ.filter (fun z => r z < r i)) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    rw [show z = i ↔ r z = r i from r.injective.eq_iff.symm]
    omega
  rw [off,e,sum_insert (by simp),add_comm]
  rfl

lemma off_last {r : Equiv.Perm (Fin k)} {i : Fin k}
    (h : (r i).val + 1 = k) : off a r i + a i = ∑ j, a j := by
  have e : insert i (univ.filter (fun z => r z < r i)) = univ := by
    ext z
    simp only [mem_insert,mem_filter,mem_univ,true_and,iff_true]
    by_cases he : z = i
    · exact .inl he
    · have hh := r.injective.ne he
      right
      omega
  rw [add_comm,off,← sum_insert (by simp : i ∉ univ.filter (fun z => r z < r i)), e]


lemma endpoints (hk : 3 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hs : (univ.filter fun i => a i = 1).card ≤ 1)
    (r : Equiv.Perm (Fin k)) (w : Fin k) (hw : (r w).val = 0)
    (maximal : ∀ i, a i ≤ a w) :
    ∃ b : Bool,
      (∑ i, alter b (off a r i+1)) < (∑ i, alter b (off a r i+a i)) ∧
      ∀ i (u : Fin (a i-1)), let t := off a r i + u.val + 1
        (∑ j, alter b (off a r j+1)) ≠ alter b t + alter b (t+1) ∧
        alter b t + alter b (t+1) < (∑ j, alter b (off a r j+a j)) := by
  let m := ∑ j, a j
  let z := ∑ j, off a r j
  let s := z+k
  let l := z+m
  obtain ⟨c,ec⟩ := r.surjective ⟨1,by omega⟩
  obtain ⟨d,ed⟩ := r.surjective ⟨k-2,by omega⟩
  obtain ⟨e,ee⟩ := r.surjective ⟨k-1,by omega⟩
  have rc : (r c).val = 1 := congrArg Fin.val ec
  have rd : (r d).val = k-2 := congrArg Fin.val ed
  have re : (r e).val = k-1 := congrArg Fin.val ee
  have ow : off a r w = 0 := by
    have emp : univ.filter (fun i => r i < r w) = ∅ :=
      filter_false_of_mem fun x _ => by omega
    rw [off,emp,sum_empty]
  have oc : off a r c = a w := by
    rw [off_next (i := w) (by omega),ow,zero_add]
  have oe : off a r e + a e = m := off_last (by omega)
  have od : off a r e = off a r d + a d := off_next (by omega)
  have two : 2 ≤ a w := by
    by_contra! h
    have : (univ.filter (fun i => a i = 1)) = univ :=
      filter_true_of_mem (fun i _ => by have := maximal i; have := ha i; omega)
    rw [this,card_univ,Fintype.card_fin] at hs
    omega
  have ce : c ≠ e := fun h => by subst c; omega
  have wc : w ≠ c := fun h => by subst c; omega
  have we : w ≠ e := fun h => by subst e; omega
  have le : a e ≤ a w := maximal e
  have low : a w + off a r e ≤ z := by
    have hh := sum_le_sum_of_subset (f := off a r) (subset_univ ({c,e} : Finset (Fin k)))
    rwa [sum_pair ce,oc] at hh
  have high : 2*m ≤ l := by unfold l; omega
  have htotal : k+a w ≤ m+1 := by
    have q : (∑ _j ∈ univ.erase w, 1 : ℕ) ≤ ∑ j ∈ univ.erase w, a j :=
      sum_le_sum fun i _ => ha i
    have t := add_sum_erase univ a (mem_univ w)
    simp only [sum_const,card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] at q
    unfold m
    omega
  have othere (i : Fin k) (hi : i ≠ w) : a w ≤ off a r i := by
    have := r.injective.ne hi
    have h := sep a r (i:=w) (j:=i) (by omega)
    omega
  have base : (∑ i, (off a r i+1)) = s := by simp [s,z,sum_add_distrib]
  have top : (∑ i, (off a r i+a i)) = l := by simp [l,z,m,sum_add_distrib]
  by_cases flip : 3 ≤ a w ∧ s % 2 = 1
  · have beginEq : (∑ i, alter true (off a r i+1)) = s+1 := by
      rw [← base,← add_sum_erase _ _ (mem_univ w)]
      conv_rhs => rw [← add_sum_erase _ _ (mem_univ w)]
      have eq : (∑ i ∈ univ.erase w, alter true (off a r i+1)) =
          ∑ i ∈ univ.erase w, (off a r i+1) := by
        apply sum_congr rfl
        intro i hi
        have := othere i (mem_erase.mp hi).1
        unfold alter
        split_ifs <;> omega
      rw [eq,ow]
      simp [alter]
      omega
    have endEq : (∑ i, alter true (off a r i+a i)) = l := by
      rw [← top]
      apply sum_congr rfl
      intro i _
      have h : 3 ≤ off a r i+a i := by
        by_cases ht : i = w
        · subst i; omega
        have := othere i ht
        omega
      unfold alter
      split_ifs <;> omega
    refine ⟨true,?_⟩
    rw [beginEq,endEq]
    constructor
    · unfold s l; omega
    intro i u t
    have bound : t+1 ≤ m := by
      have := limit a r i
      unfold t m
      omega
    have pos : 0 < t := by unfold t; omega
    have ss : 6 ≤ s := by unfold s; omega
    unfold alter
    split_ifs <;> constructor <;> omega
  refine ⟨false,?_⟩
  simp only [alter,Bool.false_eq_true,ite_false,base,top]
  constructor
  · unfold s l; omega
  intro i u
  have lim : off a r i + a i ≤ m := limit a r i
  refine ⟨?_,by omega⟩
  intro bad
  have odd : s % 2 = 1 := by omega
  have aw : a w = 2 := by omega
  have ad := maximal d
  rcases hk.eq_or_lt with h3|h4
  · have same : d = c := r.injective (Fin.ext (by omega))
    subst d
    have eq : ({w,c,e} : Finset (Fin k)) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp [wc,we]),card_insert_of_notMem (by simp [ce]),
        card_singleton,Fintype.card_fin]
      omega
    have zz : z = off a r c + off a r e := by
      unfold z
      rw [← eq,sum_insert (by simp [wc,we]),sum_pair ce,ow,zero_add]
    have hi : i ∈ ({w,c,e} : Finset (Fin k)) := eq.symm ▸ mem_univ i
    simp only [mem_insert,mem_singleton] at hi
    have ac := ha c
    unfold s at bad
    rcases hi with rfl|rfl|rfl <;> omega
  · have cd : c ≠ d := fun h => by subst d; omega
    have de : d ≠ e := fun h => by subst d; omega
    have h := sum_le_sum_of_subset (f:=off a r) (subset_univ ({c,d,e} : Finset (Fin k)))
    rw [sum_insert (by simp [cd,ce]),sum_pair de] at h
    change _ ≤ z at h
    unfold s at bad
    omega


lemma label (hk : 3 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hs : (univ.filter fun i => a i = 1).card ≤ 1)
    [DecidableRel (graph a).Adj] : IsAntimagic (graph a) := by
  classical
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset (Fin k)) a
    ⟨⟨0,by omega⟩,mem_univ _⟩
  let r : Equiv.Perm (Fin k) := Equiv.swap w ⟨0,by omega⟩
  obtain ⟨b,lt,mid⟩ := endpoints hk ha hs r w (by simp [r]) (fun i => hw i (mem_univ i))
  let _ : Nonempty (Slot a) := ⟨first ha w⟩
  let f := fun e : Sym2 (Node a) => alter b (idx r (Function.invFun (@edge k a) e))
  have hf (p : Slot a) : f (edge p) = alter b (idx r p) := by
    simp only [f,Function.leftInverse_invFun (inj hs) p]
  have he := edge_image a
  have mem (e : Sym2 (Node a)) (h : e ∈ (graph a).edgeSet) : ∃ p, edge p = e := by
    rw [← mem_edgeFinset,← he,mem_image] at h
    exact ⟨h.choose,h.choose_spec.2⟩
  refine ⟨f,?_,?_⟩
  · have card : (graph a).edgeFinset.card = ∑ j, a j := by
      rw [← he,card_image_of_injective _ (inj hs),card_univ,Fintype.card_sigma]
      simp
    have size : k ≤ ∑ j, a j := by
      have h : (∑ _j : Fin k, 1 : ℕ) ≤ ∑ j, a j := sum_le_sum fun i _ => ha i
      simpa using h
    have maps : Set.MapsTo f (graph a).edgeSet (Set.Icc 1 (graph a).edgeFinset.card) := by
      intro e h
      obtain ⟨p,rfl⟩ := mem e h
      rw [hf,card,Set.mem_Icc]
      obtain ⟨lo,hi⟩ := slot_bound r p
      unfold alter
      split_ifs <;> constructor <;> omega
    have injf : Set.InjOn f (graph a).edgeSet := by
      intro e h d hd eq
      obtain ⟨p,rfl⟩ := mem e h
      obtain ⟨q,rfl⟩ := mem d hd
      rw [hf,hf] at eq
      exact congrArg edge (idx_inj r (alter_inj b eq))
    refine ⟨maps,injf,?_⟩
    have eq : (graph a).edgeFinset.image f = Icc 1 (graph a).edgeFinset.card := by
      apply eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨e,h,rfl⟩ := mem_image.mp ht
        exact mem_Icc.mpr (maps (mem_edgeFinset.mp h))
      · rw [card_image_of_injOn (by simpa using injf),Nat.card_Icc]
        omega
    intro t ht
    obtain ⟨e,h,rfl⟩ := mem_image.mp (eq.symm ▸ mem_Icc.mpr ht :
      t ∈ (graph a).edgeFinset.image f)
    exact ⟨e,mem_edgeFinset.mp h,rfl⟩

  let wt (v : Node a) := ∑ x ∈ (graph a).incidenceFinset v, f x
  have val (v : Node a) : wt v =
      ∑ p ∈ univ.filter (fun p : Slot a => v ∈ edge p), alter b (idx r p) := by
    have ie : (graph a).incidenceFinset v =
        (univ.filter (fun p : Slot a => v ∈ edge p)).image edge := by
      ext x
      rw [mem_incidenceFinset,incidenceSet,Set.mem_ofPred_eq,mem_image]
      constructor
      · rintro ⟨h,hv⟩
        obtain ⟨p,rfl⟩ := mem x h
        exact ⟨p,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨lr p,(mem_filter.mp hp).2⟩
    unfold wt
    rw [ie,sum_image (inj hs).injOn]
    exact sum_congr rfl fun p _ => hf p
  have L : wt (.inl false) = ∑ i, alter b (off a r i+1) := by
    rw [val]
    simp only [hitL ha,filter_mem_eq_inter,univ_inter]
    have h : Function.Injective (first ha) := fun _ _ e => congrArg Sigma.fst e
    rw [sum_image h.injOn]
    simp [first,idx]
  have R : wt (.inl true) = ∑ i, alter b (off a r i+a i) := by
    rw [val]
    simp only [hitR ha,filter_mem_eq_inter,univ_inter]
    have h : Function.Injective (last ha) := fun _ _ e => congrArg Sigma.fst e
    rw [sum_image h.injOn]
    apply sum_congr rfl
    intro i _
    simp only [last,idx,add_assoc,Nat.sub_add_cancel (ha i)]
  have I (i : Fin k) (u : Fin (a i-1)) :
      wt (.inr ⟨i,u⟩) = alter b (idx r (prev i u)) + alter b (idx r (prev i u)+1) := by
    have ne : prev i u ≠ nextE i u := by
      intro e
      have h := congrArg (fun p : Slot a => p.2.val) e
      simp [prev,nextE] at h
    rw [val]
    simp only [hitI,filter_mem_eq_inter,univ_inter]
    rw [sum_pair ne]
    simp only [idx,prev,nextE,add_assoc]
  have lv : wt (.inl false) < wt (.inl true) := by rwa [L,R]
  have mi (i : Fin k) (u : Fin (a i-1)) :
      wt (.inl false) ≠ wt (.inr ⟨i,u⟩) ∧ wt (.inr ⟨i,u⟩) < wt (.inl true) := by
    rw [L,I,R]
    exact mid i u
  change Function.Injective wt
  rintro ((_ | _) | ⟨i,u⟩) ((_ | _) | ⟨j,v⟩) h
  · rfl
  · exact (lv.ne h).elim
  · exact ((mi j v).1 h).elim
  · exact (lv.ne h.symm).elim
  · rfl
  · exact ((mi j v).2.ne h.symm).elim
  · exact ((mi i u).1 h.symm).elim
  · exact ((mi i u).2.ne h).elim
  · rw [I,I] at h
    have e := idx_inj r (adjacent_inj b (by unfold idx; omega) (by unfold idx; omega) h)
    obtain ⟨rfl,heq⟩ := Sigma.mk.inj e
    have hu := congrArg Fin.val (eq_of_heq heq)
    have hu' : u = v := Fin.ext hu
    rw [hu']

end ThetaLabels

theorem Conjectures.AntimagicGraphs.GeneralizedThetaGraphs : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let thetaGraph : ∀ (k : ℕ) (a : Fin k → ℕ),
      SimpleGraph (Bool ⊕ (Σ i : Fin k, Fin (a i - 1))) :=
    fun k a =>
      SimpleGraph.fromRel fun x y =>
        match x, y with
        | Sum.inl false, Sum.inl true => ∃ i : Fin k, a i = 1
        | Sum.inl false, Sum.inr ⟨_, s⟩ => s.1 = 0
        | Sum.inl true, Sum.inr ⟨i, s⟩ => s.1 + 2 = a i
        | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
        | _, _ => False
  let IsGeneralizedTheta : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (k : ℕ) (a : Fin k → ℕ),
        3 ≤ k ∧ (∀ i : Fin k, 1 ≤ a i) ∧
        (Finset.univ.filter (fun i : Fin k => a i = 1)).card ≤ 1 ∧
        Nonempty (G ≃g thetaGraph k a)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsGeneralizedTheta G → IsAntimagic G) := by
  classical
  intro IsAntimagic thetaGraph IsGeneralizedTheta V _ _ G _ h
  obtain ⟨k,a,hk,ha,hs,⟨iso⟩⟩ := h
  change G ≃g ThetaLabels.graph a at iso
  exact (AntimagicResearch.isAntimagic_iso G (ThetaLabels.graph a) iso).mpr
    (ThetaLabels.label hk ha hs)
