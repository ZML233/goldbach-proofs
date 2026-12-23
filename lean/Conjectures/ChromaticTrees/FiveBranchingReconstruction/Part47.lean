import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part46

/- GleamSolitary -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Jet Coin Probe Beacon Layers Patch

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i : ℕ}

lemma assign_keep {s t : Site} (w : s.w=t.w) (e : s.w=i → s=t) :
    assign i s.w s.L=assign i t.w t.L := by
  by_cases v : s.w=i
  · rw [e v]
  rw [← w,assign_ne v,assign_ne v]

namespace Lonely
variable (h : Panel G H .fork x y)
include h

lemma B (a : x.A.w=x.B.w → x.A=y.A)
    (c : x.C.w=x.B.w → x.C=y.C)
    (d : x.D.w=x.B.w → x.D=y.D)
    (e : x.E.w=x.B.w → x.E=y.E) : x.B=y.B := by
  have v := h.bags x.B.w
  simp only [byWeight,assign_keep h.w.a a,
    assign_keep h.w.c c,
    assign_keep h.w.d d,
    assign_keep h.w.e e,← h.w.b,assign_eq, add_left_inj,add_right_inj] at v
  exact Site.eq h.w.b v

lemma C (a : x.A.w=x.C.w → x.A=y.A)
    (b : x.B.w=x.C.w → x.B=y.B)
    (d : x.D.w=x.C.w → x.D=y.D)
    (e : x.E.w=x.C.w → x.E=y.E) : x.C=y.C := by
  have v := h.bags x.C.w
  simp only [byWeight,assign_keep h.w.a a,
    assign_keep h.w.b b,
    assign_keep h.w.d d,
    assign_keep h.w.e e,← h.w.c,assign_eq, add_left_inj,add_right_inj] at v
  exact Site.eq h.w.c v

lemma D (a : x.A.w=x.D.w → x.A=y.A)
    (b : x.B.w=x.D.w → x.B=y.B)
    (c : x.C.w=x.D.w → x.C=y.C)
    (e : x.E.w=x.D.w → x.E=y.E) : x.D=y.D := by
  have v := h.bags x.D.w
  simp only [byWeight,assign_keep h.w.a a,
    assign_keep h.w.b b,
    assign_keep h.w.c c,
    assign_keep h.w.e e,← h.w.d,assign_eq, add_left_inj,add_right_inj] at v
  exact Site.eq h.w.d v

lemma E (a : x.A.w=x.E.w → x.A=y.A)
    (b : x.B.w=x.E.w → x.B=y.B)
    (c : x.C.w=x.E.w → x.C=y.C)
    (d : x.D.w=x.E.w → x.D=y.D) : x.E=y.E := by
  have v := h.bags x.E.w
  simp only [byWeight,assign_keep h.w.a a,
    assign_keep h.w.b b,
    assign_keep h.w.c c,
    assign_keep h.w.d d,← h.w.e,assign_eq, add_left_inj,add_right_inj] at v
  exact Site.eq h.w.e v

end Lonely

lemma Signal.crossAB (v : Signal x z) (a : x.A≠z.A) (c : x.C=z.C)
    (d : x.D=z.D) (e : x.E=z.E) (f : x.A.w=x.B.w) :
    x.A=z.B ∧ x.B=z.A ∧ x.p=x.q := by
  have u := v.arms
  have w := v.read Gauge.valid
  simp only [Plan.arms,c,d,e,add_left_inj] at u
  simp only [total,← v.j.p,← v.j.q,← v.j.r,← v.j.s,c,d,e,add_left_inj] at w
  rcases Gauge.paired (singleton x.hp) (singleton x.hq) v.w.a v.w.b u f w with t|⟨r,s,j⟩
  · exact False.elim (a t.1)
  exact ⟨r,s,Gauge.only_road j⟩

lemma cutOuter {M : Type} [AddCancelCommMonoid M] {a b c d e u v : M}
    (j : a+b+c+d+e=u+b+c+d+v) : a+e=u+v := by
  apply add_right_cancel (show a+e+(b+c+d)=u+v+(b+c+d) from ?_)
  exact Eq.trans (by ac_rfl) (j.trans (by ac_rfl))

lemma Signal.crossAE (v : Signal x z) (a : x.A≠z.A) (b : x.B=z.B)
    (c : x.C=z.C) (d : x.D=z.D) (f : x.A.w=x.E.w) :
    x.A=z.E ∧ x.E=z.A ∧ x.p=x.s := by
  have u := v.arms
  have w := v.read Gauge.valid
  simp only [Plan.arms,b,c,d] at u
  simp only [total,← v.j.p,← v.j.q,← v.j.r,← v.j.s,b,c,d] at w
  rcases Gauge.paired (singleton x.hp) (singleton x.hs) v.w.a v.w.e (cutOuter u) f (cutOuter w) with t|⟨r,s,j⟩
  · exact False.elim (a t.1)
  exact ⟨r,s,Gauge.only_road j⟩

lemma shortTurn (h : Panel G H .fork x y) (a : x.A=y.B) (b : x.B=y.A)
    (p : x.p=x.q) : Nonempty (G ≃g H) := by
  have v : Panel G H .fork x.swap y :=
    ⟨h.t.swap,⟨congrArg Site.w b,congrArg Site.w a,h.w.c,h.w.d,h.w.e⟩,
      ⟨p.symm.trans h.j.p,p.trans h.j.q,h.j.r,h.j.s⟩⟩
  exact settled v b a

lemma longTurn (h : Panel G H .fork x y) (a : x.A=y.E) (b : x.B=y.B)
    (e : x.E=y.A) (p : x.p=x.s) : Nonempty (G ≃g H) := by
  refine Same.finish ?_ h
  simp only [Same,Tokens,a,b,e,← h.j.p,← h.j.q,← h.j.s,p,Multiset.cons_swap]

lemma Layer.common (q : Layer G H x y z i) (a : x.A≠z.A) (b : x.B≠z.B)
    (e : x.E≠z.E) (pq : x.p=x.q) (ps : x.p=x.s) : Nonempty (G ≃g H) := by
  obtain ⟨wa,_,_⟩ := q.a.actual a
  obtain ⟨wb,_,_⟩ := q.b.actual b
  obtain ⟨we,_,_⟩ := q.e.actual e
  have h := q.h
  have c := q.s.twins pq
  have d := q.s.matched c (fun _ => rfl) (fun _ => pq.symm) (fun _ => ps.symm)
  have u : Slope.Group x i x.p x.r := ⟨wa,wb,we,rfl,pq.symm,rfl,ps.symm⟩
  have v : Slope.Group y i x.p x.r :=
    ⟨h.w.a.symm.trans wa,h.w.b.symm.trans wb,h.w.e.symm.trans we,h.j.p.symm,
      h.j.q.symm.trans pq.symm,h.j.r.symm,h.j.s.symm.trans ps.symm⟩
  refine Same.finish (from_alignment u v ?_) h
  by_cases m : x.C=y.C
  · have n : x.D=y.D := by
      by_contra l
      have k := q.d.still d l
      exact l (Lonely.D h (fun _ => by omega) (fun _ => by omega) (fun _ => m) (fun _ => by omega))
    exact Slope.finished h u v m n
  have k := q.c.still c m
  have l : x.C.w=x.D.w := by
    by_contra o
    exact m (Lonely.C h (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega))
  exact Slope.advanced h ⟨u,k,(show i<x.D.w by omega)⟩
    ⟨v,by rw [← h.w.c]; exact k,by rw [← h.w.d]; omega⟩ l

end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamSector -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Jet Coin Probe Beacon Layers Patch

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i : ℕ}

structure Trade (G H : SimpleGraph (Fin n)) (x y : Plan) : Prop where
  h : Panel G H .fork x y
  a : x.A=y.E
  b : x.B≠y.B
  e : x.E=y.A
  ae : x.A≠x.E
  p : x.p=x.s
  q : x.q=1
  w : x.A.w=x.E.w
  v : x.A.w<x.B.w
  kind : (x.C.w=x.B.w ∧ x.D.w=x.B.w) ∨
    (x.C=y.C ∧ x.D.w=x.B.w) ∨ (x.D=y.D ∧ x.C.w=x.B.w)

structure CaseAB (G H : SimpleGraph (Fin n)) (x y : Plan) : Prop where
  h : Panel G H .fork x y
  a : x.A≠y.A
  e : x.E≠y.E
  p : x.p=x.r
  q : x.q=x.s
  rs : x.r≠x.s
  b : x.B.w=x.A.w
  d : x.D.w=x.A.w
  c : x.C.w=x.E.w
  v : x.A.w<x.E.w

structure CaseAE (G H : SimpleGraph (Fin n)) (x y z : Plan) (i : ℕ) : Prop where
  q : Layer G H x y z i
  a : x.A≠z.A
  b : x.B=z.B
  c : x.C=z.C
  d : x.D≠z.D
  e : x.E≠z.E
  p : x.p=x.r
  rs : x.r≠x.s
  v : i<x.B.w
  bc : x.B.w=x.C.w
  mb : x.B≠y.B
  mc : x.C≠y.C

structure Apart (x z : Plan) : Prop where
  s : Signal x z
  t : Balance x z
  a : x.A≠z.A
  b : x.B≠z.B
  e : x.E≠z.E
  pq : x.p<x.q
  ps : x.p≠x.s
  qs : x.q≠x.s

lemma Balance.swap (q : Balance x z) : Balance x.swap z.swap := by
  have m := q.low
  have n := q.high
  constructor
  · simp only [Plan.swap]
    linear_combination m
  simp only [Plan.swap]
  linear_combination n

lemma short_ticket (h : Panel G H .fork x y) (a : x.A=y.E) (e : x.E=y.A)
    (p : x.p=x.s) (b : x.B≠y.B) : x.q=1 := by
  have j := terminals pin_free (pin_ne (K:=ℚ)) h.t
  rw [ends,ends,← h.j.p,← h.j.q,← h.j.s,← a,← e,p] at j
  have k : ticket U x.B x.q=ticket U y.B x.q := by linear_combination j
  rcases eq_or_lt_of_le (show 1 ≤ x.q from x.hq) with f|f
  · exact f.symm
  have c : x.B.m=y.B.m := by rw [h.t.row.mid.1,h.t.col.mid.1,h.w.b]
  exact False.elim (b (Site.eq h.w.b (steps_injective x.B.good y.B.good c
    ((ticket_injective x.hq x.hq k).2 f))))

namespace Layer
variable (q : Layer G H x y z i)
include q

lemma trade (a : x.A≠z.A) (b : x.B=z.B) (c : x.C=z.C) (d : x.D=z.D)
    (e : x.E≠z.E) (m : x.B≠y.B) : Trade G H x y := by
  obtain ⟨wa,ya,na⟩ := q.a.actual a
  obtain ⟨we,ye,ne⟩ := q.e.actual e
  have u := q.b.still b m
  obtain ⟨r,s,p⟩ := q.s.crossAE a b c d (by omega)
  rw [ya] at s
  rw [ye] at r
  refine ⟨q.h,r,m,s,fun j => na (j.trans s),p,short_ticket q.h r s p m,by omega,by omega,?_⟩
  by_cases cb : x.C.w=x.B.w
  · by_cases db : x.D.w=x.B.w
    · exact Or.inl ⟨cb,db⟩
    apply Or.inr
    apply Or.inr
    refine ⟨?_,cb⟩
    by_contra nd
    have v := q.d.still d nd
    exact nd (Lonely.D q.h (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega))
  have db : x.D.w=x.B.w := by
    by_contra w
    exact m (Lonely.B q.h (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega))
  refine Or.inr (Or.inl ⟨?_,db⟩)
  by_contra nc
  have v := q.c.still c nc
  exact nc (Lonely.C q.h (fun _ => by omega) (fun _ => by omega)
    (fun _ => by omega) (fun _ => by omega))

lemma pairAB (a : x.A≠z.A) (b : x.B≠z.B) (e : x.E=z.E) :
    Nonempty (G ≃g H) ∨ CaseAB G H x y ∨ CaseAB G H x.swap y.swap := by
  obtain ⟨wa,ya,na⟩ := q.a.actual a
  obtain ⟨wb,yb,nb⟩ := q.b.actual b
  have c : x.C=z.C := by
    by_contra nc
    have wc := (q.c.moved nc).1
    by_cases d : x.D=z.D
    · exact (q.s.distal nc d).2.2.2 e
    have wd := (q.d.moved d).1
    have m : x.E=y.E := by
      by_contra v
      have w := q.e.still e v
      exact v (Lonely.E q.h (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega))
    have p := (q.balance ya yb (e.symm.trans m)).both_short q.s a e
    exact nc (q.s.twins p)
  by_cases d : x.D=z.D
  · obtain ⟨α,β,p⟩ := q.s.crossAB a c d e (by omega)
    exact Or.inl (shortTurn q.h (α.trans yb) (β.trans ya) p)
  have wd := (q.d.moved d).1
  have m : x.E≠y.E := by
    intro r
    have p := (q.balance ya yb (e.symm.trans r)).both_short q.s a e
    exact d (q.s.matched c (fun _ => rfl) (fun _ => p.symm) (fun f => False.elim (f e)))
  have u := q.e.still e m
  have v : x.C.w=x.E.w := by
    by_contra f
    exact m (Lonely.E q.h (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega))
  obtain ⟨rs,p,l⟩ := q.s.elbow c d
  apply Or.inr
  rcases p with ⟨_,p⟩|⟨_,p⟩
  · have j : x.q=x.s := by grind
    exact Or.inl ⟨q.h,na,m,p,j,rs,by omega,by omega,v,by omega⟩
  have j : x.p=x.s := by grind
  exact Or.inr ⟨q.h.swap,nb,m,p,j,rs,wa.trans wb.symm,wd.trans wb.symm,v,by change x.B.w<x.E.w; omega⟩

lemma pairAE (a : x.A≠z.A) (b : x.B=z.B) (e : x.E≠z.E) :
    Nonempty (G ≃g H) ∨ Trade G H x y ∨ CaseAE G H x y z i := by
  obtain ⟨wa,ya,na⟩ := q.a.actual a
  obtain ⟨we,ye,ne⟩ := q.e.actual e
  by_cases m : x.B=y.B
  · have p := (q.balance ya (b.symm.trans m) ye).across q.s a b
    have c := q.s.aligned p b
    have d := q.s.matched c (fun _ => rfl) (fun f => False.elim (f b)) (fun _ => p.symm)
    obtain ⟨α,β,_⟩ := q.s.crossAE a b c d (by omega)
    exact Or.inl (longTurn q.h (α.trans ye) m (β.trans ya) p)
  have u := q.b.still b m
  have c : x.C=z.C := by
    by_contra nc
    have wc := (q.c.moved nc).1
    by_cases d : x.D=z.D
    · exact (q.s.distal nc d).2.2.1 b
    have wd := (q.d.moved d).1
    exact m (Lonely.B q.h (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega))
  apply Or.inr
  by_cases d : x.D=z.D
  · exact Or.inl (q.trade a b c d e m)
  obtain ⟨rs,p,_⟩ := q.s.elbow c d
  have wd := (q.d.moved d).1
  have bc : x.B.w=x.C.w := by
    by_contra f
    exact m (Lonely.B q.h (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega))
  have mc : x.C≠y.C := fun f => m (Lonely.B q.h (fun _ => by omega)
    (fun _ => f) (fun _ => by omega) (fun _ => by omega))
  exact Or.inr ⟨q,a,b,c,d,e,by grind,rs,u,bc,m,mc⟩

lemma three (a : x.A≠z.A) (b : x.B≠z.B) (e : x.E≠z.E) :
    Nonempty (G ≃g H) ∨ Apart x z ∨ Apart x.swap z.swap := by
  have t := q.balance (q.a.moved a).2 (q.b.moved b).2 (q.e.moved e).2
  rcases t.three q.s a b e with ⟨pq,ps⟩|⟨pq,ps,qs⟩
  · exact Or.inl (q.common a b e pq ps)
  apply Or.inr
  rcases lt_or_gt_of_ne pq with l|l
  · exact Or.inl ⟨q.s,t,a,b,e,l,ps,qs⟩
  exact Or.inr ⟨q.s.swap,t.swap,b,a,e,l,qs,ps⟩

end Layer
end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamScar -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Jet Coin Probe

variable {s t : Site} {i j : ℕ}

structure Scar (s t : Site) where
  order : ℕ
  first : First s.L t.L order

namespace Scar

def ofNe (w : s.w=t.w) (h : s≠t) : Scar s t :=
  let e := first_of_ne (show s.L≠t.L from fun e => h (Site.eq w e))
  ⟨choose e,choose_spec e⟩

def tag (v : Scar s t) := Dial.inc s.L t.L v.order

lemma nz (v : Scar s t) : v.tag≠0 := v.first.coef

lemma pos (v : Scar s t) : 0<v.order := v.first.pos s.good t.good

lemma val (v : Scar s t) : Tip (delta s t) v.order v.tag :=
  Dial.base_delta s.good t.good v.first.prev

def trend (i : ℕ) (s t : Site) := mark i s.L - mark i t.L

lemma residue (v : Scar s t) (m : 0< i) :
    Tip (trend i s t) v.order v.tag := by
  have r : First t.L s.L v.order := ⟨Ne.symm v.first.diff,fun j h => (v.first.prev j h).symm⟩
  have z := r.change t.good s.good (Tip.raised (K:=ℚ) m) Tip.one
  rw [zero_sub,mul_neg_one,neg_sub] at z
  exact z

lemma annul {K : Type} [Field K] {p q : Tube K} {a b : K} {i j : ℤ}
    (r : Tip p i a) (l : Tip q j b) (m : a≠0) (n : b≠0) (h : p+q=0) :
    i=j ∧ a+b=0 := by
  have k := (Tip.empty j).minus l
  rw [zero_sub,zero_sub,← eq_neg_of_add_eq_zero_left h] at k
  have v := r.index k m (neg_ne_zero.mpr n)
  subst j
  exact ⟨rfl,by rw [r.unique k,neg_add_cancel]⟩

lemma tiny (a : i< j) (f : 0< i) :
    Tip (rho j i) ((j:ℤ)-i) (-1) := by
  rw [rho,ite_eq_right a.ne]
  have n := Tip.degree (K:=ℚ) i
  have m := Tip.degree (K:=ℚ) j
  have p := (m.down (show (i:ℤ)<j by omega)).minus n
  rw [zero_sub] at p
  simpa only [mul_one,div_neg,div_one] using (m.mul (Tip.small f)).div p (neg_ne_zero.mpr one_ne_zero)

lemma edge (a : i≠j) (m : 0< i) (n : 0< j) :
    ∃ u : ℚ, u≠0 ∧ Tip (rho i j) ((i-j:ℕ):ℤ) u := by
  rcases lt_or_gt_of_ne a with h|h
  · rw [Nat.sub_eq_zero_of_le h.le,Nat.cast_zero]
    exact ⟨1,one_ne_zero,rho_far_tip h m⟩
  rw [Nat.cast_sub h.le]
  exact ⟨-1,neg_ne_zero.mpr one_ne_zero,tiny h n⟩

lemma invprice (i : ℕ) : Tip (price i) (-(i:ℤ)) 1 := by
  simpa only [price,inv_one] using (Tip.degree (K:=ℚ) i).inv one_ne_zero

lemma diffprice (a : i≠j) :
    ∃ u : ℚ, u≠0 ∧ Tip (price i-price j) (-((max i j:ℕ):ℤ)) u := by
  rcases lt_or_gt_of_ne a with h|h
  · rw [max_eq_right h.le]
    have e := ((invprice i).down (show -(j:ℤ)< -(i:ℤ) by omega)).minus (invprice j)
    rw [zero_sub] at e
    exact ⟨-1,neg_ne_zero.mpr one_ne_zero,e⟩
  rw [max_eq_left h.le]
  have e := (invprice i).minus ((invprice j).down (show -(i:ℤ)< -(j:ℤ) by omega))
  rw [sub_zero] at e
  exact ⟨1,one_ne_zero,e⟩

end Scar

namespace Apart
open Scar

variable {x z : Plan} (h : Apart x z)
include h

lemma cp : x.p≠x.r := (h.s.apart h.pq.ne h.ps h.qs h.a h.b).2.1
lemma cq : x.q≠x.r := (h.s.apart h.pq.ne h.ps h.qs h.a h.b).2.2.1
lemma middle : x.C≠z.C := (h.s.apart h.pq.ne h.ps h.qs h.a h.b).1

lemma nearA :
    trend x.p x.A z.A+trend x.p x.C z.C*rho x.p x.q*rho x.p x.r=0 := by
  have pq := h.pq.ne
  have pr := h.cp
  have ps := h.ps
  have e := h.s.pole (k:=1) x.hp
    (by simp) (by simp [pq]) (by simp [pq,pr]) (by simp [ps,pr]) (by simp [ps])
  simp only [peak,Multiset.count_cons,Multiset.count_zero,pq,pr,ps,ite_true,ite_false,
    Nat.zero_add,zero_ne_one,add_zero,res,
    road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one] at e
  apply mul_left_cancel₀ (rho_ne x.hp x.hp)
  rw [mul_zero]
  unfold trend
  linear_combination e

lemma nearB :
    trend x.q x.B z.B+trend x.q x.C z.C*rho x.q x.p*rho x.q x.r=0 := by
  have qp := h.pq.ne.symm
  have qr := h.cq
  have qs := h.qs
  have e := h.s.pole (k:=1) x.hq
    (by simp [qp]) (by simp) (by simp [qp,qr]) (by simp [qs,qr]) (by simp [qs])
  simp only [peak,Multiset.count_cons,Multiset.count_zero,qp,qr,qs,ite_true,ite_false,
    zero_ne_one,add_zero,zero_add,res,
    road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one] at e
  apply mul_left_cancel₀ (rho_ne x.hq x.hq)
  rw [mul_zero]
  unfold trend
  linear_combination e

lemma nearE (sr : x.s≠x.r) :
    trend x.s x.E z.E+trend x.s x.D z.D*rho x.s x.r=0 := by
  have sp := Ne.symm h.ps
  have sq := Ne.symm h.qs
  have e := h.s.pole (k:=1) x.hs
    (by simp [sp]) (by simp [sq]) (by simp [sp,sq,sr]) (by simp [sr]) (by simp)
  simp only [peak,Multiset.count_cons,Multiset.count_zero,sp,sq,sr,ite_true,ite_false,
    Nat.add_zero,zero_ne_one,zero_add,res,
    road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one] at e
  apply mul_left_cancel₀ (rho_ne x.hs x.hs)
  rw [mul_zero]
  unfold trend
  linear_combination e

lemma nearC (rs : x.r≠x.s) :
    trend x.r x.C z.C*rho x.r x.p*rho x.r x.q + trend x.r x.D z.D*rho x.r x.s=0 := by
  have rp := Ne.symm h.cp
  have rq := Ne.symm h.cq
  have e := h.s.pole (k:=1) x.hr
    (by simp [rp]) (by simp [rq]) (by simp [rp,rq]) (by simp [rs]) (by simp [rs])
  simp only [peak,Multiset.count_cons,Multiset.count_zero,rp,rq,rs,ite_true,ite_false,
    zero_ne_one,add_zero,zero_add,res,
    road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one] at e
  apply mul_left_cancel₀ (rho_ne x.hr x.hr)
  rw [mul_zero]
  unfold trend
  linear_combination e

lemma ranks (u : Scar x.A z.A) (v : Scar x.B z.B) (w : Scar x.C z.C) :
    x.s<x.p ∧ x.q<x.r ∧ u.order<v.order := by
  obtain ⟨i,f,p⟩ := edge h.cp x.hp x.hr
  obtain ⟨j,l,q⟩ := edge h.cq x.hq x.hr
  have m := ((w.residue x.hp).mul (rho_far_tip h.pq x.hp)).times p
  rw [mul_one] at m
  have g := (annul (u.residue x.hp) m u.nz (mul_ne_zero w.nz f) h.nearA).1
  have n := ((w.residue x.hq).times (tiny h.pq x.hp)).times q
  have y := (annul (v.residue x.hq) n v.nz
    (mul_ne_zero (mul_ne_zero w.nz (neg_ne_zero.mpr one_ne_zero)) l) h.nearB).1
  obtain ⟨a,d,t⟩ := diffprice h.ps
  obtain ⟨b,c,r⟩ := diffprice h.qs
  have z₁ : (price x.p-price x.s)*delta x.A z.A + (price x.q-price x.s)*delta x.B z.B=0 := by
    linear_combination h.t.high - price x.s*h.t.low
  have z₂ := (annul (t.times u.val) (r.times v.val) (mul_ne_zero d u.nz)
    (mul_ne_zero c v.nz) z₁).1
  have ps := h.ps
  have qr := h.cq
  have pq := h.pq
  omega

theorem impossible : False := by
  let u := Scar.ofNe h.s.w.a h.a
  let v := Scar.ofNe h.s.w.b h.b
  let w := Scar.ofNe h.s.w.c h.middle
  let z₀ := Scar.ofNe h.s.w.e h.e
  obtain ⟨sp,qr,uv⟩ := h.ranks u v w
  have pr := h.pq.trans qr
  have sr := sp.trans pr
  have d : x.D≠z.D := fun d => sr.ne (h.s.distal h.middle d).1.symm
  let f := Scar.ofNe h.s.w.d d
  have p := ((w.residue x.hp).mul (rho_far_tip h.pq x.hp)).mul (rho_far_tip pr x.hp)
  rw [mul_one,mul_one] at p
  have k := (annul (u.residue x.hp) p u.nz w.nz h.nearA).2
  have m := (f.residue x.hs).mul (rho_far_tip sr x.hs)
  rw [mul_one] at m
  have n := (annul (z₀.residue x.hs) m z₀.nz f.nz (h.nearE sr.ne)).2
  have a := ((w.residue x.hr).times (tiny pr x.hp)).times (tiny qr x.hq)
  have b := (f.residue x.hr).times (tiny sr x.hs)
  rw [mul_neg_one,mul_neg_one,neg_neg] at a
  rw [mul_neg_one] at b
  have r := (annul a b w.nz (neg_ne_zero.mpr f.nz) (h.nearC sr.ne.symm)).2
  have t := (annul (u.val.plus_right v.val (by exact_mod_cast uv)) z₀.val
    u.nz z₀.nz h.t.low).2
  apply u.nz
  linarith

end Apart
end Fork

end LeafSplit.Atlas.Gleam
end
