import Conjectures.AntimagicGraphs.RegularGraphsComplete
import Mathlib.Tactic.Tauto
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace UniformAG

open Finset SimpleGraph
-- Labels at opposite ends of a path come in consecutive pairs. Whole
-- layers of pairs are assigned in decreasing order from the ends inwards.
def side (m x i : ℤ) :=
  if 0 < x then x - m + 2*i - 1 else if x < 0 then -x - m + 2*i else i

def inner (m x i : ℤ) := side m (x+m) i + side m (x-m) i
def axis (k m t : ℕ) := ((k:ℤ)-2*t)*m

def Far (m x y : ℤ) := x = y ∨ x+2*m ≤ y ∨ y+2*m ≤ x
def Band (m x : ℤ) := x = 0 ∨ x = m ∨ x = -m ∨ x ≥ 2*m ∨ x ≤ -2*m

variable {k m t s i j : ℕ}
theorem band (k m t : ℕ) : Band m (axis k m t) := by
  let u := (k:ℤ) - 2*t
  have p : 0 ≤ (m:ℤ) := by omega
  change Band m (u*m)
  unfold Band
  by_cases a : u = 0
  · left; simp [a]
  by_cases b : u = 1
  · right; left; simp [b]
  by_cases c : u = -1
  · right; right; left; simp [c]
  rcases le_or_gt 2 u with hu|hu
  · exact .inr (.inr (.inr (.inl (mul_le_mul_of_nonneg_right hu p))))
  · exact .inr (.inr (.inr (.inr (mul_le_mul_of_nonneg_right (by omega) p))))

theorem far (k m t s : ℕ) : Far m (axis k m t) (axis k m s) := by
  unfold Far axis
  rcases lt_trichotomy t s with h|h|h
  · right; right
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right (by omega) (by omega)
  · subst s; exact .inl rfl
  · right; left
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem farNeg (k m t s : ℕ) : Far m (axis k m t) (-axis k m s) := by
  have v : -axis k m s = (2*(s:ℤ)-k)*m := by unfold axis; ring
  rw [v]
  unfold Far axis
  rcases lt_trichotomy k (t+s) with h|h|h
  · right; left; rw [← add_mul]
    apply mul_le_mul_of_nonneg_right (by omega) (by omega)
  · left; congr 1; omega
  · right; right; rw [← add_mul]
    apply mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem axisEq (hm : 0 < m) (eq : axis k m t = axis k m s) : t = s := by
  have z := mul_right_cancel₀ (show (m:ℤ) ≠ 0 by omega) eq
  omega

theorem axisBds (h : t ≤ k) : -((k:ℤ)*m) ≤ axis k m t ∧ axis k m t ≤ (k:ℤ)*m := by
  unfold axis; rw [← neg_mul]
  constructor <;> apply mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem sideInj {x y i j m : ℤ} (hi : 1 ≤ i) (hi' : i ≤ m) (hj : 1 ≤ j) (hj' : j ≤ m)
    (f : Far m x y) (g : Far m x (-y))
    (e : side m x i = side m y j) : x = y ∧ i = j := by
  unfold Far at f g
  unfold side at e
  split_ifs at e <;> omega

-- An inner vertex has even weight except at a centre. Two different
-- layers lie in disjoint intervals, or have incompatible residues.
theorem innerForm {x i m : ℤ} (a : Band m x) (hm : 0 < m) :
    inner m x i = if 2*m ≤ x then 2*x - 2*m + 4*i - 2 else
      if x ≤ -2*m then -2*x - 2*m + 4*i else
      if x = m then m + 3*i - 1 else if x = -m then m + 3*i else 4*i - 1 := by
  unfold inner side
  unfold Band at a
  split_ifs <;> omega

set_option maxHeartbeats 3000000 in
theorem innerInj {x y i j m : ℤ} (hi : 1 ≤ i) (hi' : i ≤ m) (hj : 1 ≤ j) (hj' : j ≤ m)
    (a : Band m x) (b : Band m y) (f : Far m x y) (g : Far m x (-y))
    (e : inner m x i = inner m y j) : x = y ∧ i = j := by
  rw [innerForm a (by omega),innerForm b (by omega)] at e
  unfold Band at a b
  unfold Far at f g
  split_ifs at e <;> omega

def price (k m i t : ℕ) : ℕ := (side m (axis (k+1) m t) i).toNat

theorem rangeSide (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ k+1) :
    1 ≤ side m (axis (k+1) m t) i ∧ side m (axis (k+1) m t) i ≤ ((k:ℤ)+2)*m := by
  have b := band (k+1) m t
  obtain ⟨lo,up⟩ := axisBds (m:=m) ht
  rw [show ((k:ℤ)+2)*m = (↑(k+1:ℕ):ℤ)*m + m by push_cast;ring]
  unfold Band at b
  unfold side
  split_ifs <;> omega

theorem castPrice (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ k+1) :
    (price k m i t : ℤ) = side m (axis (k+1) m t) i :=
  Int.toNat_of_nonneg (by have := rangeSide hi him ht;omega)

theorem priceRange (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ k+1) :
    1 ≤ price k m i t ∧ price k m i t ≤ m*(k+2) := by
  have r := rangeSide hi him ht
  rw [← castPrice hi him ht,mul_comm] at r
  exact_mod_cast r

theorem priceInj (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (ht : t ≤ k+1) (hs : s ≤ k+1) (eq : price k m i t = price k m j s) :
    i = j ∧ t = s := by
  have e := congrArg Nat.cast (α:=ℕ) (β:=ℤ) eq
  rw [castPrice hi him ht,castPrice hj hjm hs] at e
  have h := sideInj (by omega) (by omega) (by omega) (by omega)
    (far _ _ _ _) (farNeg _ _ _ _) e
  exact ⟨by omega, axisEq (by omega) h.1⟩

def weight (k m i t : ℕ) := price k m i t + price k m i (t+1)
theorem castWeight (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ k) :
    (weight k m i t : ℤ) = inner m (axis k m t) i := by
  rw [weight,Nat.cast_add,castPrice hi him (by omega),castPrice hi him (by omega)]
  unfold inner
  rw [show axis (k+1) m t = axis k m t + m by unfold axis;push_cast;ring,
    show axis (k+1) m (t+1) = axis k m t - m by unfold axis;push_cast;ring]

theorem weightBound (hk : 1 ≤ k) (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ k) :
    weight k m i t ≤ (2*k+2)*m := by
  have h := castWeight hi him ht
  rw [innerForm (band k m t) (by omega)] at h
  have ⟨a,b⟩ := axisBds (m:=m) ht
  have c : (m:ℤ) ≤ (k:ℤ)*m := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) (show (0:ℤ) ≤ m by omega)
  have d : (((2*k+2)*m:ℕ):ℤ) = 2*((k:ℤ)*m)+2*m := by push_cast;ring
  split_ifs at h <;> omega

theorem weightInj (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (ht : t ≤ k) (hs : s ≤ k) (eq : weight k m i t = weight k m j s) :
    i = j ∧ t = s := by
  have e := congrArg Nat.cast (α:=ℕ) (β:=ℤ) eq
  rw [castWeight hi him ht,castWeight hj hjm hs] at e
  have h := innerInj (by omega) (by omega) (by omega) (by omega) (band _ _ _) (band _ _ _)
    (far _ _ _ _) (farNeg _ _ _ _) e
  exact ⟨by omega, axisEq (by omega) h.1⟩

section Balance

variable {V P : Type} [DecidableEq V] [DecidableEq P]
def hit (x v : V) : ℤ := if x = v then 1 else 0
def swing (L B : P → V) (b : Bool) (p : P) (v : V) :=
  if b then hit (B p) v - hit (L p) v else hit (L p) v - hit (B p) v

def Trail (L B : P → V) (S : Finset P) :=
  ∃ (f : P → Bool) (u w : V), ∀ v, (∑ p ∈ S, swing L B (f p) p v) = hit w v - hit u v

variable {L B : P → V} {S T : Finset P} {f : P → Bool} {u w : V}

omit [DecidableEq P] in
theorem reverseTrail (eq : ∀ v, (∑ p ∈ S, swing L B (f p) p v) = hit w v - hit u v) :
    ∀ v, (∑ p ∈ S, swing L B (!(f p)) p v) = hit u v - hit w v := by
  intro v
  have h (p : P) : swing L B (!(f p)) p v = -swing L B (f p) p v := by
    cases hp : f p <;> simp [swing]
  simp only [h,Finset.sum_neg_distrib,eq,neg_sub]

theorem extendTrail (eq : ∀ v, (∑ p ∈ S, swing L B (f p) p v) = hit w v - hit u v)
    {p : P} (hp : p ∉ S) (adj : L p = w ∨ B p = w) : Trail L B (insert p S) := by
  have dir : ∃ (b : Bool) (y : V), ∀ v, swing L B b p v = hit y v - hit w v := by
    rcases adj with rfl|rfl
    · exact ⟨true,B p,fun _ => rfl⟩
    · exact ⟨false,L p,fun _ => rfl⟩
  obtain ⟨b,y,he⟩ := dir
  refine ⟨fun e => if e=p then b else f e,u,y,fun v => ?_⟩
  dsimp only
  rw [Finset.sum_insert hp,ite_eq_left rfl,he]
  have eh : (∑ e ∈ S, swing L B (if e=p then b else f e) e v) =
      ∑ e ∈ S, swing L B (f e) e v := by
    apply Finset.sum_congr rfl
    intro e h
    rw [ite_eq_right (show e ≠ p by rintro rfl; contradiction)]
  rw [eh,eq]
  omega

-- Remove a maximal directed trail in the sense of its endpoint imbalance.
-- Both endpoints are isolated in the residual edge set.
theorem balance (L B : P → V) (S : Finset P) :
    ∃ f : P → Bool, ∀ v, let a := ∑ p ∈ S, swing L B (f p) p v;
                         -1 ≤ a ∧ a ≤ 1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S = ∅
    · subst S; exact ⟨fun _ => true,by simp⟩
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    have hsing : Trail L B {p} := by
      exact ⟨fun _ => true,L p,B p,fun _ => by simp [swing]⟩
    let C := S.powerset.filter (Trail L B)
    have one : ({p} : Finset P) ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),hsing⟩
    obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image C Finset.card ⟨_,one⟩
    have card : 0 < T.card := by simpa using hmax _ one
    obtain ⟨sub,f,u,w,eq⟩ := mem_filter.mp ht
    have sub' := mem_powerset.mp sub
    have stop (e : P) (he : e ∈ S \ T) (endp : L e = w ∨ B e = w ∨ L e = u ∨ B e = u) :
        False := by
      obtain ⟨es,et⟩ := mem_sdiff.mp he
      have ht' : Trail L B (insert e T) := by
        rcases endp with h|h|h
        · exact extendTrail eq et (.inl h)
        · exact extendTrail eq et (.inr h)
        · exact extendTrail (reverseTrail eq) et h
      have hm := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset es sub'),ht'⟩)
      rw [card_insert_of_notMem et] at hm
      omega
    have small : S \ T ⊂ S := by
      refine ⟨sdiff_subset,fun bad => ?_⟩
      obtain ⟨e,he⟩ := card_pos.mp card
      exact (mem_sdiff.mp (bad (sub' he))).2 he
    obtain ⟨g,hg⟩ := ih _ small
    refine ⟨fun e => if e ∈ T then f e else g e,fun v => ?_⟩
    dsimp only
    have e1 := Finset.sum_sdiff sub'
      (f:=fun e => swing L B (if e ∈ T then f e else g e) e v)
    rw [← e1]
    have e2 : (∑ e ∈ T, swing L B (if e ∈ T then f e else g e) e v) = hit w v - hit u v := by
      rw [← eq v]; exact sum_congr rfl fun e he => by rw [ite_eq_left he]
    have e3 : (∑ e ∈ S \ T, swing L B (if e ∈ T then f e else g e) e v) =
        ∑ e ∈ S \ T, swing L B (g e) e v :=
      sum_congr rfl fun e he => by rw [ite_eq_right (mem_sdiff.mp he).2]
    rw [e2,e3]
    by_cases endp : v = w ∨ v = u
    · have hz : (∑ e ∈ S \ T, swing L B (g e) e v) = 0 := by
        apply sum_eq_zero
        intro e he
        have h := stop e he
        have l : L e ≠ v := by rcases endp with rfl|rfl <;> tauto
        have r : B e ≠ v := by rcases endp with rfl|rfl <;> tauto
        simp [swing,hit,l,r]
      rw [hz];unfold hit;split_ifs <;> omega
    · have hu : u ≠ v := by tauto
      have hw : w ≠ v := by tauto
      simp only [hit,hu,hw,↓reduceIte,sub_self,add_zero]
      exact hg v
end Balance

variable {V : Type} {R : V → V → Prop} {G : SimpleGraph V}
def Direct (G : SimpleGraph V) (R : V → V → Prop) :=
  (∀ u v, G.Adj u v ↔ R u v ∨ R v u) ∧ (∀ u v, ¬(R u v ∧ R v u))
abbrev Arc (R : V → V → Prop) := {p : V × V // R p.1 p.2}
def left (p : Arc R) := p.val.1
def right (p : Arc R) := p.val.2
def base (p : Arc R) := s(left p, right p)

theorem Direct.mem (h : Direct G R) (p : Arc R) : base p ∈ G.edgeSet :=
  (h.1 _ _).mpr (.inl p.property)

theorem Direct.ne (h : Direct G R) (p : Arc R) : left p ≠ right p :=
  (show G.Adj (left p) (right p) from h.mem p).ne

theorem Direct.baseInj (h : Direct G R) : Function.Injective (@base V R) := by
  intro p q he
  rcases Sym2.eq_iff.mp he with e|e
  · exact Subtype.ext (Prod.ext e.1 e.2)
  · have hp : R (left p) (right p) := p.property
    have hq : R (left q) (right q) := q.property
    rw [← e.1,← e.2] at hq
    exact (h.2 _ _ ⟨hp,hq⟩).elim

theorem Direct.covers (h : Direct G R) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ p : Arc R, base p = e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rcases (h.1 u v).mp he with a|a
    · exact ⟨⟨(u,v),a⟩,rfl⟩
    · exact ⟨⟨(v,u),a⟩,Sym2.eq_swap⟩

section Original
variable [Fintype V] [DecidableEq V] [DecidableRel R] [DecidableRel G.Adj]
def inc (R : V → V → Prop) [DecidableRel R] (v : V) : Finset (Arc R) :=
  univ.filter fun p => left p = v ∨ right p = v

theorem memInc {p : Arc R} {v : V} : p ∈ inc R v ↔ left p = v ∨ right p = v := by
  simp [inc]

theorem Direct.edges (h : Direct G R) : (univ.image (@base V R)) = G.edgeFinset := by
  ext e
  simp only [mem_image,mem_univ,true_and,mem_edgeFinset]
  exact ⟨by rintro ⟨p,rfl⟩;exact h.mem p,h.covers⟩

theorem Direct.size (h : Direct G R) : Fintype.card (Arc R) = G.edgeFinset.card := by
  rw [← h.edges,card_image_of_injective _ h.baseInj,card_univ]

theorem Direct.incidence (h : Direct G R) (v : V) :
    (inc R v).image base = G.incidenceFinset v := by
  ext e
  rw [mem_image,mem_incidenceFinset]
  constructor
  · rintro ⟨p,hp,rfl⟩
    have adj : G.Adj (left p) (right p) := h.mem p
    rw [base,mk'_mem_incidenceSet_iff]
    exact ⟨adj,by simpa only [memInc,eq_comm] using hp⟩
  · rintro ⟨he, hv⟩
    obtain ⟨p,rfl⟩ := h.covers he
    exact ⟨p,memInc.mpr (by simpa only [base, Sym2.mem_iff,eq_comm] using hv),rfl⟩

theorem Direct.deg (h : Direct G R) (v : V) : (inc R v).card = G.degree v := by
  rw [← card_incidenceFinset_eq_degree,← h.incidence,card_image_of_injective _ h.baseInj]

def AM (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v => ∑ e ∈ G.incidenceFinset v, f e)

theorem original (h : Direct G R) (ha : AM G) :
    ∃ I : Arc R → ℕ, Function.Injective I ∧ (∀ p, 1 ≤ I p ∧ I p ≤ G.edgeFinset.card) ∧
      Function.Injective (fun v => ∑ p ∈ inc R v, I p) := by
  obtain ⟨g,hg,inj⟩ := ha
  refine ⟨fun p => g (base p),fun p q he => h.baseInj (hg.injOn (h.mem p) (h.mem q) he),
    fun p => hg.mapsTo (h.mem p),?_⟩
  intro v w eq
  apply inj
  simp only [← h.incidence,sum_image h.baseInj.injOn]
  exact eq
end Original

abbrev Site (R : V → V → Prop) (k : ℕ) := V ⊕ (Arc R × Fin (k+1))
abbrev Slot (R : V → V → Prop) (k : ℕ) := Arc R × Fin (k+2)

def relation (R : V → V → Prop) (k : ℕ) (a b : Site R k) :=
  match a, b with
  | Sum.inl u, Sum.inr (p, i) => left p = u ∧ i.val = 0 ∨ right p = u ∧ i.val = k
  | Sum.inr (p, i), Sum.inr (q, j) => p = q ∧ i.val + 1 = j.val
  | _, _ => False
def subdiv (R : V → V → Prop) (k : ℕ) := SimpleGraph.fromRel (relation R k)

def link (k : ℕ) (p : Arc R) (t : ℕ) : Sym2 (Site R k) :=
  if t = 0 then s(Sum.inl (left p), Sum.inr (p,0)) else
  if h : t ≤ k then
    s(Sum.inr (p,⟨t-1,by omega⟩), Sum.inr (p,⟨t,by omega⟩))
  else s(Sum.inl (right p), Sum.inr (p,Fin.last k))

def slot (z : Slot R k) := link k z.1 z.2.val

theorem Direct.linkInj (h : Direct G R) (k : ℕ) : Function.Injective (slot (R:=R) (k:=k)) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ eq
  have hp := h.ne p
  have hq := h.ne q
  simp only [slot,link] at eq
  split_ifs at eq <;> simp only [Sym2.eq_iff, Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    Fin.ext_iff,Fin.val_zero,Fin.val_last,Sum.inl_ne_inr,Sum.inr_ne_inl,false_and,and_false,
    or_false] at eq <;> simp only [Prod.mk.injEq,Fin.ext_iff] <;> grind

theorem linkMem (p : Arc R) {t : ℕ} (_ht : t ≤ k+1) : link k p t ∈ (subdiv R k).edgeSet := by
  unfold link
  split_ifs <;> rw [mem_edgeSet,subdiv,fromRel_adj] <;>
    simp [relation,Fin.ext_iff]; omega

theorem relLink {x y : Site R k} (r : relation R k x y) :
    ∃ z : Slot R k, slot z = s(x,y) := by
  match x,y with
  | .inl v,.inl w => exact False.elim r
  | .inr _,.inl _ => cases r
  | .inl v,.inr (p,i) =>
    change left p = v ∧ i.val = 0 ∨ right p = v ∧ i.val = k at r
    rcases r with ⟨rfl,hi⟩|⟨rfl,hi⟩
    · refine ⟨(p,0),?_⟩
      rw [show i = 0 from Fin.ext hi];rfl
    · refine ⟨(p,Fin.last (k+1)),?_⟩
      rw [show i = Fin.last k from Fin.ext hi]
      simp [slot,link]
  | .inr (p,i),.inr (q,j) =>
    change p=q ∧ i.val+1=j.val at r
    obtain ⟨rfl,hij⟩ := r
    refine ⟨(p,⟨j.val,by omega⟩),?_⟩
    simp only [slot,link,ite_eq_right (show j.val ≠ 0 by omega), dite_eq_left (show j.val ≤ k by omega)]
    congr 3
    exact Fin.ext (by simp [← hij])

theorem slotCover {e : Sym2 (Site R k)} (he : e ∈ (subdiv R k).edgeSet) :
    ∃ z : Slot R k, slot z = e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_edgeSet,subdiv,fromRel_adj] at he
    rcases he.2 with r|r
    · exact relLink r
    · rw [Sym2.eq_swap]; exact relLink r

section Incidences
variable [Fintype V] [DecidableEq V] [DecidableRel R] [DecidableRel (subdiv R k).Adj]

theorem allSlots : (univ.image (slot (R:=R) (k:=k))) = (subdiv R k).edgeFinset := by
  ext e
  simp only [mem_image,mem_univ,true_and,mem_edgeFinset]
  exact ⟨by rintro ⟨⟨p,t⟩,rfl⟩;exact linkMem p (by omega),slotCover⟩

theorem Direct.slotSize [DecidableRel G.Adj] (h : Direct G R) :
    (subdiv R k).edgeFinset.card = G.edgeFinset.card * (k+2) := by
  rw [← allSlots,card_image_of_injective _ (h.linkInj k),card_univ,← h.size]
  simp [Slot]

def port (v : V) (p : Arc R) : Slot R k :=
  (p,if left p = v then 0 else Fin.last (k+1))

omit [Fintype V] [DecidableEq V] [DecidableRel R] [DecidableRel (subdiv R k).Adj] in
theorem touchesNew (p q : Arc R) (i : Fin (k+1)) (t : Fin (k+2)) :
    Sum.inr (p,i) ∈ link k q t.val ↔ q = p ∧ (t.val=i.val ∨ t.val=i.val+1) := by
  unfold link
  split_ifs <;> simp only [Sym2.mem_iff,Sum.inr_ne_inl,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff,
    Fin.val_zero,Fin.val_last,false_or] <;> grind

omit [Fintype V] [DecidableEq V] [DecidableRel R] [DecidableRel (subdiv R k).Adj] in
theorem touchesOld (v : V) (p : Arc R) (t : Fin (k+2)) :
    Sum.inl v ∈ link k p t.val ↔
      (left p = v ∧ t.val=0) ∨ (right p = v ∧ t.val=k+1) := by
  unfold link
  split_ifs <;> simp only [Sym2.mem_iff,Sum.inl_ne_inr,Sum.inl.injEq,or_false] <;> grind

theorem Direct.oldEdges (h : Direct G R) (v : V) :
    (subdiv R k).incidenceFinset (.inl v) =
      (inc R v).image (fun p => slot (port (k:=k) v p)) := by
  ext e
  rw [mem_incidenceFinset,mem_image]
  constructor
  · rintro ⟨he,hv⟩
    obtain ⟨⟨p,t⟩,rfl⟩ := slotCover he
    have a := (touchesOld v p t).mp hv
    refine ⟨p,memInc.mpr (by tauto),?_⟩
    congr 1
    simp only [port,Prod.mk.injEq,Fin.ext_iff]
    have ne := h.ne p
    split <;> simp only [Fin.val_zero,Fin.val_last] <;> grind
  · rintro ⟨p,hp,rfl⟩
    refine ⟨linkMem p (Nat.le_of_lt_succ (port (k:=k) v p).2.isLt),?_⟩
    apply (touchesOld v p (port (k:=k) v p).2).mpr
    rw [memInc] at hp
    simp only [port]
    split <;> simp only [Fin.val_zero,Fin.val_last] <;> tauto

def prior (p : Arc R) (i : Fin (k+1)) : Slot R k := (p, i.castSucc)
def after (p : Arc R) (i : Fin (k+1)) : Slot R k := (p, i.succ)

theorem newEdges (p : Arc R) (i : Fin (k+1)) :
    (subdiv R k).incidenceFinset (.inr (p,i)) = {slot (prior p i),slot (after p i)} := by
  ext e
  rw [mem_incidenceFinset,mem_insert,mem_singleton]
  constructor
  · rintro ⟨he,hv⟩
    obtain ⟨⟨q,t⟩,rfl⟩ := slotCover he
    obtain ⟨rfl,h|h⟩ := (touchesNew p q i t).mp hv
    · exact .inl (congrArg slot (Prod.ext rfl (Fin.ext h)))
    · exact .inr (congrArg slot (Prod.ext rfl (Fin.ext h)))
  · rintro (rfl|rfl)
    · exact ⟨linkMem p (t:=i.val) (by omega), (touchesNew p p i i.castSucc).mpr ⟨rfl,.inl rfl⟩⟩
    · exact ⟨linkMem p (t:=i.val+1) (by omega), (touchesNew p p i i.succ).mpr ⟨rfl,.inr rfl⟩⟩

theorem Direct.slotsAM [DecidableRel G.Adj] (h : Direct G R) (w : Slot R k → ℕ)
    (bound : ∀ z, 1 ≤ w z ∧ w z ≤ G.edgeFinset.card * (k+2))
    (inj : Function.Injective w) (f : Sym2 (Site R k) → ℕ)
    (val : ∀ z, f (slot z) = w z) :
    Set.BijOn f (subdiv R k).edgeSet (Set.Icc 1 (subdiv R k).edgeFinset.card) := by
  have sub : (subdiv R k).edgeFinset.image f ⊆ Icc 1 (subdiv R k).edgeFinset.card := by
    intro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    obtain ⟨z,rfl⟩ := slotCover (mem_edgeFinset.mp he)
    rw [val,mem_Icc,h.slotSize]
    exact bound z
  have uniq : Set.InjOn f (subdiv R k).edgeSet := by
    intro e he e' he' eq
    obtain ⟨z,rfl⟩ := slotCover he
    obtain ⟨z',rfl⟩ := slotCover he'
    rw [val,val] at eq
    rw [inj eq]
  have onto := eq_of_subset_of_card_le sub (by
    rw [Nat.card_Icc,card_image_of_injOn (by simpa using uniq)]
    omega)
  refine ⟨fun e he => mem_Icc.mp (sub (mem_image_of_mem _ (mem_edgeFinset.mpr he))),uniq,?_⟩
  intro l hl
  have hs : l ∈ (subdiv R k).edgeFinset.image f := by rw [onto]; exact mem_Icc.mpr hl
  obtain ⟨e,he,rfl⟩ := mem_image.mp hs
  exact ⟨e,mem_edgeFinset.mp he,rfl⟩

end Incidences

-- Orientation only interchanges the two ends. The weight of each internal
-- vertex therefore comes from one of the distinct positions in its path.
def turn (l : ℕ) (b : Bool) (t : ℕ) := if b then t else l-t

theorem turnLe (b : Bool) (h : t ≤ k) : turn k b t ≤ k := by
  unfold turn; split <;> omega

theorem turnInj (b : Bool) (ht : t ≤ k) (hs : s ≤ k)
    (eq : turn k b t = turn k b s) : t = s := by
  unfold turn at eq;split at eq <;> omega

def cost (m : ℕ) (I : Arc R → ℕ) (o : Arc R → Bool) (z : Slot R k) :=
  price k m (I z.1) (turn (k+1) (o z.1) z.2.val)

theorem costInj {I : Arc R → ℕ} (inj : Function.Injective I)
    (bd : ∀ p, 1 ≤ I p ∧ I p ≤ m) (o : Arc R → Bool) :
    Function.Injective (cost (k:=k) m I o) := by
  rintro ⟨p,t⟩ ⟨q,s⟩ eq
  obtain ⟨e,b⟩ := priceInj (bd p).1 (bd p).2 (bd q).1 (bd q).2
    (turnLe (o p) (show t.val ≤ k+1 by omega)) (turnLe (o q) (show s.val ≤ k+1 by omega)) eq
  have ep := inj e
  subst q
  exact Prod.ext rfl (Fin.ext (turnInj _ (by omega) (by omega) b))

theorem endPrices (k : ℕ) (lo : 1 ≤ i) (up : i ≤ m) :
    (price k m i 0 : ℤ) = (k:ℤ)*m + 2*i - 1 ∧
    (price k m i (k+1) : ℤ) = (k:ℤ)*m + 2*i := by
  rw [castPrice lo up (by omega),castPrice lo up (by omega)]
  have a : axis (k+1) m 0 = k*(m:ℤ)+m := by unfold axis;push_cast;ring
  have b : axis (k+1) m (k+1) = -(k*(m:ℤ)+m) := by unfold axis;push_cast;ring
  have hm : 0 < m := by omega
  have c : (0:ℤ) < k*(m:ℤ)+m := by positivity
  rw [a,b]; unfold side;split_ifs <;> omega

theorem Direct.endpoint [DecidableEq V] (h : Direct G R)
    {I : Arc R → ℕ} (bd : ∀ p, 1 ≤ I p ∧ I p ≤ m) (o : Arc R → Bool)
    (k : ℕ) (v : V) (p : Arc R) (hp : left p = v ∨ right p = v) :
    2*(cost m I o (port (k:=k) v p) : ℤ) =
      (2*(k:ℤ)*m - 1) + 4*I p + swing left right (o p) p v := by
  have ⟨a,b⟩ := endPrices k (bd p).1 (bd p).2
  have ne := h.ne p
  rcases hp with rfl|rfl <;> cases ho : o p <;>
    simp only [cost,port,turn,swing,hit,ho,ne,ne.symm,↓reduceIte,Bool.false_eq_true,
      Fin.val_zero,Fin.val_last,Nat.sub_self,Nat.sub_zero] <;> linarith

section Scores
variable [Fintype V] [DecidableEq V] [DecidableRel R]
variable {I : Arc R → ℕ} {o : Arc R → Bool}

def Balanced (o : Arc R → Bool) :=
  ∀ v, let a := ∑ p : Arc R, swing left right (o p) p v; -1 ≤ a ∧ a ≤ 1

def outer (k m : ℕ) (I : Arc R → ℕ) (o : Arc R → Bool) (v : V) :=
  ∑ p ∈ inc R v, cost m I o (port (k:=k) v p)

theorem Direct.outerEq (h : Direct G R)
    (bd : ∀ p, 1 ≤ I p ∧ I p ≤ m) (o : Arc R → Bool) (k : ℕ) (v : V) :
    2*(outer k m I o v : ℤ) =
    ((inc R v).card:ℤ)*(2*(k:ℤ)*m - 1) + 4*↑(∑ p ∈ inc R v, I p) +
      ∑ p : Arc R, swing left right (o p) p v := by
  have full : (∑ p ∈ inc R v, swing left right (o p) p v) =
      ∑ p : Arc R, swing left right (o p) p v := by
    apply sum_subset (subset_univ _)
    intro p _ no
    rw [memInc] at no
    have ⟨hx,hy⟩ := not_or.mp no
    simp [swing,hit,hx,hy]
  rw [← full,outer,Nat.cast_sum,Finset.mul_sum]
  trans ∑ p ∈ inc R v, ((2*(k:ℤ)*m - 1) + 4*I p + swing left right (o p) p v)
  · exact sum_congr rfl fun p hp => h.endpoint bd o k v p (memInc.mp hp)
  · simp only [Finset.sum_add_distrib, sum_const,nsmul_eq_mul, Nat.cast_sum, Finset.mul_sum]

theorem Direct.outerBounds (h : Direct G R)
    (bd : ∀ p, 1 ≤ I p ∧ I p ≤ m) (bal : Balanced o)
    (k : ℕ) (v : V) (pos : 0 < (inc R v).card) :
    (inc R v).card * (k*m) < outer k m I o v ∧
    outer k m I o v ≤ (inc R v).card * ((k+2)*m) := by
  have low : (inc R v).card ≤ ∑ p ∈ inc R v, I p := by
    simpa using sum_le_sum (s:=inc R v) (fun p _ => (bd p).1)
  have high : (∑ p ∈ inc R v, I p) ≤ (inc R v).card*m := by
    simpa using sum_le_sum (s:=inc R v) (fun p _ => (bd p).2)
  have q := h.outerEq bd o k v
  have ⟨a,b⟩ := bal v
  have a1 : ((inc R v).card:ℤ) ≤ ↑(∑ p ∈ inc R v, I p) := by exact_mod_cast low
  have b1 : (↑(∑ p ∈ inc R v, I p):ℤ) ≤ ((inc R v).card:ℤ)*m := by exact_mod_cast high
  have p : (0:ℤ) < (inc R v).card := by exact_mod_cast pos
  constructor
  · have z : ((inc R v).card:ℤ) * (k*m:ℤ) < outer k m I o v := by linarith only [a,a1,p,q]
    exact_mod_cast z
  · have z : (outer k m I o v:ℤ) ≤ ((inc R v).card:ℤ) * ((k+2:ℤ)*m) := by
      linarith only [b,b1,p,q]
    exact_mod_cast z

def Enough (k : ℕ) (R : V → V → Prop) [DecidableRel R] :=
  (∀ v : V, 0 < (inc R v).card ∧ 2*k+2 ≤ (inc R v).card*k) ∧
  (∀ v w : V, (inc R v).card < (inc R w).card → 2*(inc R v).card ≤ k)

theorem Direct.outerHigh (h : Direct G R)
    (bd : ∀ p, 1 ≤ I p ∧ I p ≤ m) (bal : Balanced o) (big : Enough k R) (v : V) :
    (2*k+2)*m < outer k m I o v := by
  have a := Nat.mul_le_mul_right m (big.1 v).2
  rw [Nat.mul_assoc (inc R v).card] at a
  exact a.trans_lt (h.outerBounds bd bal k v (big.1 v).1).1

theorem Direct.outerInj (h : Direct G R)
    (bd : ∀ p, 1 ≤ I p ∧ I p ≤ m) (bal : Balanced o) (big : Enough k R)
    (inj : Function.Injective (fun v => ∑ p ∈ inc R v, I p)) :
    Function.Injective (outer k m I o) := by
  have ord (v w : V) (lt : (inc R v).card < (inc R w).card) :
      outer k m I o v < outer k m I o w := by
    have hv := (h.outerBounds bd bal k v (big.1 v).1).2
    have hw := (h.outerBounds bd bal k w (big.1 w).1).1
    apply lt_of_le_of_lt (hv.trans _) hw
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      _ = (inc R v).card*k + 2*(inc R v).card := by ring
      _ ≤ (inc R v).card*k + k := Nat.add_le_add_left (big.2 v w lt) _
      _ = ((inc R v).card+1)*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ lt
  intro v w eq
  rcases lt_trichotomy (inc R v).card (inc R w).card with lt|same|gt
  · exact ((ord v w lt).ne eq).elim
  · have a := h.outerEq bd o k v
    have b := h.outerEq bd o k w
    rw [eq,same] at a
    have ⟨a1,a2⟩ := bal v
    have ⟨b1,b2⟩ := bal w
    apply inj
    dsimp only
    omega
  · exact ((ord w v gt).ne eq.symm).elim

variable [DecidableRel (subdiv R k).Adj]
variable {f : Sym2 (Site R k) → ℕ}

theorem Direct.oldSum (h : Direct G R) (val : ∀ z, f (slot z) = cost m I o z)
    (v : V) :
    (∑ e ∈ (subdiv R k).incidenceFinset (.inl v), f e) = outer k m I o v := by
  have pInj : Function.Injective (fun p : Arc R => slot (port (k:=k) v p)) := by
    intro p q e
    exact congrArg Prod.fst (h.linkInj k e)
  rw [h.oldEdges,sum_image pInj.injOn]
  exact sum_congr rfl fun p _ => val _

def inside (k m : ℕ) (I : Arc R → ℕ) (o : Arc R → Bool) (p : Arc R) (i : Fin (k+1)) :=
  weight k m (I p) (turn k (o p) i.val)

theorem Direct.newSum (h : Direct G R) (val : ∀ z, f (slot z) = cost m I o z)
    (p : Arc R) (i : Fin (k+1)) :
    (∑ e ∈ (subdiv R k).incidenceFinset (.inr (p,i)), f e) = inside k m I o p i := by
  have ne : slot (prior p i) ≠ slot (after p i) := by
    intro he
    have et : i.val = i.val + 1 := congrArg (fun x => x.2.val) (h.linkInj k he)
    omega
  rw [newEdges,sum_pair ne,val,val]
  cases ho : o p <;> simp only [cost,prior,after,Fin.val_castSucc,Fin.val_succ,inside,
    weight,turn,ho,Bool.false_eq_true,↓reduceIte]
  rw [show k+1-i.val = k-i.val+1 by omega, show k+1-(i.val+1) = k-i.val by omega,
    Nat.add_comm]

theorem Direct.liftAM [DecidableRel G.Adj] (h : Direct G R) (orig : AM G)
    (hk : 1 ≤ k) (big : Enough k R) : AM (subdiv R k) := by
  obtain ⟨I,inj,bd,vs⟩ := original h orig
  obtain ⟨o,bal⟩ := balance (@left V R) (@right V R) univ
  let m := G.edgeFinset.card
  let w : Slot R k → ℕ := cost m I o
  let g := Function.extend slot w (fun _ => 0)
  have val : ∀ z, g (slot z) = cost m I o z := fun z => (h.linkInj k).extend_apply w _ z
  have bound (z : Slot R k) : 1 ≤ w z ∧ w z ≤ G.edgeFinset.card*(k+2) :=
    priceRange (bd z.1).1 (bd z.1).2 (turnLe _ (by omega))
  have high := h.outerHigh bd (o:=o) bal big
  have low (p : Arc R) (i : Fin (k+1)) : inside k m I o p i ≤ (2*k+2)*m :=
    weightBound hk (bd p).1 (bd p).2 (turnLe _ (by omega))
  refine ⟨g,h.slotsAM w bound (costInj inj bd o) g val,?_⟩
  rintro (v|⟨p,i⟩) (u|⟨q,j⟩) eq <;>
    simp only [h.oldSum val,h.newSum val] at eq
  · exact congrArg Sum.inl (h.outerInj bd (o:=o) bal big vs eq)
  · exact ((low q j).not_gt (eq ▸ high v)).elim
  · exact ((low p i).not_gt (eq.symm ▸ high u)).elim
  · have ti := turnLe (o p) (show i.val ≤ k by omega)
    have tj := turnLe (o q) (show j.val ≤ k by omega)
    obtain ⟨a,b⟩ := weightInj (bd p).1 (bd p).2 (bd q).1 (bd q).2 ti tj eq
    have ep := inj a
    subst q
    have same : i = j := Fin.ext (turnInj _ (by omega) (by omega) b)
    rw [same]
end Scores

section Conclusions
variable [Fintype V] [DecidableEq V] [DecidableRel R] [DecidableRel G.Adj]
variable [dec : DecidableRel (subdiv R k).Adj]

theorem regCase (h : Direct G R) (orig : AM G) {d : ℕ}
    (alt : (3 ≤ d ∧ 2 ≤ k) ∨ (4 ≤ d ∧ 1 ≤ k)) (reg : G.IsRegularOfDegree d) :
    AM (subdiv R k) := by
  apply h.liftAM orig (by omega)
  constructor
  · intro v
    rw [h.deg,reg v]
    refine ⟨by omega,?_⟩
    rcases alt with ⟨a,b⟩|⟨a,b⟩
    · have := Nat.mul_le_mul_right k a;omega
    · have := Nat.mul_le_mul_right k a;omega
  · intro v w
    rw [h.deg,h.deg,reg v,reg w]
    omega

theorem highCase (h : Direct G R) (orig : AM G)
    (low : 3 ≤ G.minDegree) (hk : 2 ≤ k) (high : 2*G.maxDegree ≤ k+2) :
    AM (subdiv R k) := by
  apply h.liftAM orig (by omega)
  constructor
  · intro v
    rw [h.deg]
    have a := low.trans (G.minDegree_le_degree v)
    have := Nat.mul_le_mul_right k a
    omega
  · intro v w
    rw [h.deg,h.deg]
    have := G.degree_le_maxDegree w
    omega
end Conclusions
end UniformAG

theorem Conjectures.AntimagicGraphs.UniformSubdivisionsRegularAndHighMinDeg : (by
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
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : V → V → Prop) [DecidableRel R] (d k : ℕ)
        [DecidableRel (subdivGraph R k).Adj],
      IsOrientation G R →
      ((3 ≤ d ∧ 2 ≤ k) ∨ (4 ≤ d ∧ 1 ≤ k)) →
      G.IsRegularOfDegree d →
      IsAntimagic (subdivGraph R k)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : V → V → Prop) [DecidableRel R] (k : ℕ)
        [DecidableRel (subdivGraph R k).Adj],
      IsOrientation G R →
      IsAntimagic G → 3 ≤ G.minDegree → 2 ≤ k → 2 * G.maxDegree ≤ k + 2 →
      IsAntimagic (subdivGraph R k))) := by
  constructor
  · intro V fv eq G dg R dr d k dec h alt reg
    have orig := Conjectures.AntimagicGraphs.RegularGraphsComplete V G d (by omega) reg
    exact UniformAG.regCase (G:=G) (R:=R) (k:=k) (dec:=dec) h orig alt reg
  · intro V fv eq G dg R dr k dec h orig low hk high
    exact UniformAG.highCase (G:=G) (R:=R) (k:=k) (dec:=dec) h orig low hk high
