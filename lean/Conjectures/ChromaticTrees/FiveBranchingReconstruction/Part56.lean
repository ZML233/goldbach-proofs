import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part14
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part15
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part12

/- GleamThin -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

def lightEnd (s : Site) (i : ℕ) := assign 1 s.w (current 0 s (i ::ₘ 0))
def lightBag (s : Site) (i : ℕ) := assign 1 s.w (s.L+(i ::ₘ 0))

structure Thin (x y : Plan) : Prop where
  a : x.A.w=1
  b : x.B.w=1
  c : x.C.w=2
  d : x.D.w=1
  u : y.A.w=1
  v : y.B.w=2
  w : y.C.w=1
  f : y.D.w=1
  ends : lightEnd x.A x.p + lightEnd x.E x.s = lightEnd y.A y.p + lightEnd y.E y.s
  bags : lightBag x.A x.p + lightBag x.E x.s = lightBag y.A y.p + lightBag y.E y.s

lemma one_slot {s : Site} (h : s.m=1) : s.L=s.size ::ₘ 0 := by
  obtain ⟨i,q⟩ := Multiset.card_eq_one.mp h
  simp only [Site.size,q,Multiset.sum_singleton]
  rfl

namespace Thin
variable (t : Contest G H .path .fork x y) (h : Thin x y)
include t h

lemma response_eq :
    current 0 x.B (x.p ::ₘ x.q ::ₘ 0) + current 0 x.D (x.r ::ₘ x.s ::ₘ 0) =
    current 0 y.C (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0) + current 0 y.D (y.r ::ₘ y.s ::ₘ 0) := by
  have z := (Probe.valid 0).first t
  have m := h.ends
  simp only [lightEnd,current,h.a,h.u,assign_eq] at m
  simp only [response,mass,watch,Coin.listen,Coin.all,Coin.weights,shades,seats,
    h.a,h.b,h.c,h.d,h.u,h.v,h.w,h.f,assign_eq,assign_ne (show (2:ℕ)≠1 by decide),
    ite_true,add_zero] at z
  unfold current
  linear_combination z - m

lemma heads :
    head x.B (x.p ::ₘ x.q ::ₘ 0) + head x.D (x.r ::ₘ x.s ::ₘ 0) =
    head y.D (y.r ::ₘ y.s ::ₘ 0) := by
  have z := (pair_tip x.B x.hp x.hq).plus (pair_tip x.D x.hr x.hs)
  rw [response_eq t h] at z
  exact z.unique ((three_tip y.C y.hp y.hq y.hr).plus_left (pair_tip y.D y.hr y.hs) (by decide))

lemma slots : x.B.L=x.B.size ::ₘ 0 ∧ x.D.L=x.D.size ::ₘ 0 ∧ y.D.L=y.D.size ::ₘ 0 :=
  ⟨one_slot (t.row.mid.1.trans h.b),one_slot (t.row.mid.2.2.trans h.d),one_slot (t.col.mid.2.2.trans h.f)⟩

lemma empty : y.C.L=0 := by
  have b : y.C.m+1 = y.C.w := t.col.mid.2.1
  rw [h.w] at b
  exact Multiset.card_eq_zero.mp (show y.C.m=0 by omega)

lemma incidence : (x.B.size=y.D.size ∧ x.D.size=y.r) ∨ (x.B.size=y.r ∧ x.D.size=y.D.size) := by
  apply Counts.twin
  apply Multiset.ext.mpr
  intro i
  have z := t.rows 1
  have a := h.bags
  obtain ⟨b,d,f⟩ := slots t h
  simp only [lightBag,h.a,h.u,assign_eq] at a
  simp only [rowBag,Plan.contacts,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,selectAt,Knot.all,h.a,h.b,h.c,h.d,h.u,h.v,h.w,h.f,
    assign_eq,assign_ne (show (2:ℕ)≠1 by decide),add_zero,b,d,f,empty t h] at z
  have u := congrArg (Multiset.count i) a
  have v := congrArg (Multiset.count i) z
  have w := congrArg (Multiset.count i) t.gaps
  simp only [Plan.gaps,Counts.quad,Multiset.count_add,Multiset.count_cons,
    Multiset.count_zero] at u v w ⊢
  omega

end Thin

end Special

end LeafSplit.Atlas.Gleam
end

/- GleamFront -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

lemma two_tip {p q : ℕ} (s : Site) (hp : 0< p) (hq : 0< q) :
    Tip (head s (p ::ₘ q ::ₘ 0)) (-((p+q:ℕ):ℤ)) 1 := by
  simpa using head_tip s (pair_good hp hq)

/-- Two positive principal terms cannot tie when the sum has coefficient one. -/
lemma single_max {A B F : Base} {i j k : ℤ} (a : Tip A i 1) (b : Tip B j 1)
    (c : Tip F k 1) (m : A+B=F) : i>j ∧ j=k ∨ i<j ∧ i=k := by
  rw [← m] at c
  rcases lt_trichotomy i j with l|l|l
  · exact Or.inr ⟨l,(a.plus_right b l).index c one_ne_zero one_ne_zero⟩
  · subst j
    have g := a.plus b
    have e := g.index c (by norm_num) one_ne_zero
    subst k
    have := g.unique c
    norm_num at this
  exact Or.inl ⟨l,(a.plus_left b l).index c one_ne_zero one_ne_zero⟩

lemma upper_gaps {p q r s i j k l : ℕ}
    (g : Counts.quad p q r s=Counts.quad i j k l)
    (m : p+q<r+s) (e : r+s=k+l) :
    (r=k ∧ s=l) ∨ (r=l ∧ s=k) := by
  by_cases a : r=k
  · exact Or.inl ⟨a,by omega⟩
  by_cases b : r=l
  · exact Or.inr ⟨b,by omega⟩
  have u : s≠k := by omega
  have v : s≠l := by omega
  have x := congrArg (Multiset.count r) g
  have y := congrArg (Multiset.count s) g
  simp only [Counts.quad,Multiset.count_cons,Multiset.count_zero,
    ite_true,a,b,u,v,ite_false] at x y
  have z := congrArg Multiset.sum g
  simp only [Counts.quad,Multiset.sum_cons,Multiset.sum_zero] at z
  split_ifs at x y <;> omega

lemma arm_gap {A B : Base} {i r s z : ℕ} (a : Tip A (-(i:ℤ)) 1)
    (b : Tip B (-((r+s:ℕ):ℤ)) 1) (u : 0< r) (v : 0< z)
    (m : (1-U^z)⁻¹*A+(1-U^r)⁻¹*B=(1-U^z)⁻¹*B) : z<r ∧ i>s := by
  have hr : Tip (1-U^r) 0 1 := Tip.small u
  have hz : Tip (1-U^z) 0 1 := Tip.small v
  have h := hr.atOne
  have f := hz.atOne
  have y : A*(1-U^r) + B*U^r = B*U^z := by
    field_simp at m
    linear_combination m
  have l := a.mul hr
  have d := b.times (Tip.degree r)
  have e := b.times (Tip.degree z)
  simp only [one_mul] at l d e
  have w := single_max l d e y
  rcases w with ⟨m1,m2⟩|⟨m1,m2⟩
  · have t : z=r := by omega
    rw [t] at y
    exact False.elim (l.atOne (add_right_cancel (y.trans (zero_add _).symm)))
  exact ⟨by omega,by omega⟩

structure Front (p q r s : ℕ) (b d : Site) (y : Plan) : Prop where
  half : p+q=y.p+y.q
  whole : r+s=y.r+y.s
  above : p+q>y.s
  below : p+q<r+s
  links : (r=y.r ∧ s=y.s) ∨ (r=y.s ∧ s=y.r)
  first : b.L=y.D.L
  next : d.L=y.r ::ₘ 0
  short : y.D.size<y.r
  long : 1<y.r

variable {p q r s : ℕ} {b d : Site}
lemma frontal (a : 0< p) (u : 0< q) (e : 0< r) (v : 0< s)
    (bh : b.L=b.size ::ₘ 0) (dh : d.L=d.size ::ₘ 0) (fh : y.D.L=y.D.size ::ₘ 0)
    (g : Counts.quad p q r s=y.gaps) (m : p+q<r+s) (w : r+s=y.r+y.s)
    (bag : (b.size=y.D.size ∧ d.size=y.r) ∨ (b.size=y.r ∧ d.size=y.D.size))
    (z : head b (p ::ₘ q ::ₘ 0) + head d (r ::ₘ s ::ₘ 0) =
      head y.D (y.r ::ₘ y.s ::ₘ 0)) : Front p q r s b d y := by
  have j := upper_gaps g m w
  have ls : r ::ₘ s ::ₘ (0:Block)=y.r ::ₘ y.s ::ₘ 0 := by
    rcases j with l|l
    · rw [l.1,l.2]
    rw [l.1,l.2,Multiset.cons_swap]
  rw [ls] at z
  have k := congrArg Multiset.sum g
  simp only [Plan.gaps,Counts.quad,Multiset.sum_cons,Multiset.sum_zero] at k
  have pos : 0<y.D.size := y.D.good _ (by rw [fh]; exact Multiset.mem_cons_self _ _)
  rcases bag with ⟨l,f⟩|⟨l,f⟩
  · rw [l] at bh
    rw [f] at dh
    have c := road_tip (pair_good a u)
    have t := road_tip (pair_good y.hr y.hs)
    simp only [head,bh,dh,fh,Spin.level,Multiset.map_cons,Multiset.map_zero,
      Multiset.prod_cons,Multiset.prod_zero,mul_one] at z
    simp only [Multiset.sum_cons,Multiset.sum_zero,Nat.add_zero,
      Multiset.card_cons,Multiset.card_zero] at c t
    norm_num only [pow_two,neg_mul_neg,one_mul] at c t
    obtain ⟨st,ab⟩ := arm_gap c t y.hr pos z
    exact ⟨by omega,w,ab,m,j,bh.trans fh.symm,dh,st,by omega⟩
  rw [f] at dh
  have eq : head d (y.r ::ₘ y.s ::ₘ 0) = head y.D (y.r ::ₘ y.s ::ₘ 0) := by
    rw [head,head,dh,fh]
  rw [eq] at z
  exact False.elim (head_ne b (pair_good a u) (add_right_cancel (z.trans (zero_add _).symm)))

lemma orient (t : Contest G H .path .fork x y) (h : Thin x y) :
    Front x.p x.q x.r x.s x.B x.D y ∨ Front x.s x.r x.q x.p x.D x.B y := by
  obtain ⟨b,d,f⟩ := h.slots t
  have z := h.heads t
  have w := single_max (two_tip x.B x.hp x.hq) (two_tip x.D x.hr x.hs)
    (two_tip y.D y.hr y.hs) z
  rcases w with w|w
  · exact Or.inl (frontal x.hp x.hq x.hr x.hs b d f t.gaps
      (by omega) (by omega) (h.incidence t) z)
  have g : Counts.quad x.s x.r x.q x.p = y.gaps := t.reverse.gaps
  rw [add_comm,Multiset.cons_swap x.r x.s,Multiset.cons_swap x.p x.q] at z
  have l := h.incidence t
  exact Or.inr (frontal x.hs x.hr x.hq x.hp d b f g
    (by omega) (by omega) (by tauto) z)

end Special

end LeafSplit.Atlas.Gleam
end

/- GleamSpecialHigh -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

lemma forbid_sum {A B C : Base} {i j : ℤ} (a : Tip A i 1)
    (b : Tip B j 1) (c : Tip C i 0) (z : A+B=C) : False := by
  rw [← z] at c
  rcases lt_trichotomy i j with l|l|l
  · exact one_ne_zero ((a.plus_right b l).unique c)
  · subst j
    have := (a.plus b).unique c
    norm_num at this
  exact one_ne_zero ((a.plus_left b l).unique (c.down l))

lemma high_bound (t : Contest G H .path .fork x y) (h : Thin x y) :
    y.q<x.p+x.q ∧ y.s<x.p+x.q := by
  have := y.hp
  rcases orient t h with f|f
  · have := f.half
    exact ⟨by omega,f.above⟩
  have := f.half
  have := f.below
  have := f.above
  omega

lemma high_contra (t : Contest G H .path .fork x y) (h : Thin x y)
    (p : x.p=y.p) (f : x.A=y.A) (g : x.E.w=y.E.w) (m : 1<x.E.w) : False := by
  obtain ⟨q,s⟩ := high_bound t h
  have a := h.a
  have b := h.b
  have c := h.c
  have d := h.d
  have u := h.u
  have v := h.v
  have w := h.f
  have k := congrArg (PowerSeries.coeff 2) (series (u:=U) t pin_free pin_ne)
  rw [path_band _ (by omega) (by omega) (by omega),fork_band _ (by omega) (by omega) (by omega),
    strike_at _ (s:=x.E) (by omega),strike_at _ (s:=y.B) (by omega),
    strike_at _ (s:=y.E) (by omega),follow_at _ (s:=x.A) (b:=x.B) (by omega),
    follow_at _ (s:=x.E) (b:=x.D) (by omega),follow_at _ (s:=y.E) (b:=y.D) (by omega),
    assign_ne (show x.E.w+x.D.w≠2 by omega),assign_ne (show y.E.w+y.D.w≠2 by omega), add_zero,add_zero,show x.A.w+x.B.w=2 by omega,v,assign_eq,assign_eq] at k
  have e : chase U x.A x.B x.p x.q + assign 2 x.E.w (lead U x.E x.s) =
      lead U y.B y.q + assign 2 y.E.w (lead U y.E y.s) := by
    rw [f,p] at k ⊢
    linear_combination k
  have i := chase_tip (K:=ℚ) x.A x.B x.p x.hq
  have j := (Tip.lead (K:=ℚ) y.B y.hq).down (show -((x.p+x.q:ℕ):ℤ) < -(y.q:ℤ) by omega)
  by_cases d : x.E.w=2
  · rw [d,← g,d,assign_eq,assign_eq] at e
    have r := j.plus ((Tip.lead (K:=ℚ) y.E y.hs).down (by omega))
    rw [add_zero] at r
    exact forbid_sum i (Tip.lead x.E x.hs) r e
  rw [← g,assign_ne d,assign_ne d,add_zero,add_zero] at e
  rw [e] at i
  exact one_ne_zero (i.unique j)

theorem high (t : Contest G H .path .fork x y)
    (a : x.A.w=1) (b : x.B.w=1) (c : x.C.w=2) (d : x.D.w=1)
    (u : y.A.w=1) (v : y.B.w=2) (w : y.C.w=1) (f : y.D.w=1)
    (g : x.E.w=y.E.w) (m : 1<x.E.w) : False := by
  have r := congrArg (PowerSeries.coeff 1) (series (u:=U) t pin_free pin_ne)
  rw [path_light _ a.ge m.le,fork_light _ u.ge (by omega) (by omega),
    assign_ne m.ne.symm,assign_ne (show y.B.w≠1 by omega),
    assign_ne (show y.E.w≠1 by omega),a,u,assign_eq,assign_eq,add_zero,add_zero,add_zero] at r
  obtain ⟨p,k⟩ := lead_injective x.hp y.hp (add_left_cancel r)
  have e := Site.eq (a.trans u.symm) k
  refine high_contra t ⟨a,b,c,d,u,v,w,f,?_,?_⟩ p e g m
  · rw [lightEnd,lightEnd,lightEnd,lightEnd,e,p,assign_ne m.ne.symm,
      assign_ne (show y.E.w≠1 by omega)]
  rw [lightBag,lightBag,lightBag,lightBag,e,p,assign_ne m.ne.symm,
    assign_ne (show y.E.w≠1 by omega)]

end Special

end LeafSplit.Atlas.Gleam
end

/- GleamFull -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

/-- Equality of the two selected ends, carrying their own gap. -/
def Matching (x y : Plan) : Prop :=
  (x.A=y.A ∧ x.p=y.p ∧ x.E=y.E ∧ x.s=y.s) ∨
    (x.A=y.E ∧ x.p=y.s ∧ x.E=y.A ∧ x.s=y.p)

lemma Matching.reverse (h : Matching x y) : Matching x.reverse y := by
  rcases h with ⟨a,p,e,s⟩|⟨a,p,e,s⟩
  · exact Or.inr ⟨e,s,a,p⟩
  exact Or.inl ⟨e,s,a,p⟩

lemma Matching.twice {T : Type} [AddCommSemigroup T] (h : Matching x y) (f : Site → ℕ → T) :
    f x.A x.p + f x.E x.s = f y.A y.p + f y.E y.s := by
  rcases h with ⟨a,p,e,s⟩|⟨a,p,e,s⟩ <;> rw [a,p,e,s]
  exact add_comm _ _

lemma Matching.rinds (h : Matching x y) : rind U x=rind U y := by
  rcases h with ⟨a,p,e,s⟩|⟨a,p,e,s⟩ <;> rw [rind,rind,a,p,e,s]
  exact mul_comm _ _

structure Full (x y : Plan) : Prop where
  thin : Thin x y
  e : x.E.w=1
  z : y.E.w=1
  q : y.q=1
  matchEnds : Matching x y

namespace Full
variable (t : Contest G H .path .fork x y) (h : Full x y)
include h

lemma reverse : Full x.reverse y :=
  ⟨⟨h.e,h.thin.d,h.thin.c,h.thin.b,h.thin.u,h.thin.v,h.thin.w,h.thin.f,
    h.matchEnds.reverse.twice lightEnd,h.matchEnds.reverse.twice lightBag⟩,
    h.thin.a,h.z,h.q,h.matchEnds.reverse⟩

include t
lemma aligned (f : Front x.p x.q x.r x.s x.B x.D y) : Joint x y := by
  have z := congrArg (Multiset.count 1) t.gaps
  have q := h.q
  have a := f.half
  have k := f.whole
  have b := f.below
  have r := f.long
  have u := f.links
  simp only [Plan.gaps,Counts.quad,Multiset.count_cons,Multiset.count_zero,q,ite_true] at z
  rcases h.matchEnds with ⟨_,p,_,s⟩|⟨_,p,_,s⟩
  · exact ⟨p,by omega,by omega,s⟩
  rw [p,s] at z
  have m : x.q=1 ∨ x.r=1 := by
    by_contra! e
    rw [if_neg (Ne.symm e.1),if_neg (Ne.symm e.2)] at z
    omega
  exact ⟨by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 1500000 in
omit t in
lemma fork_deep :
    PowerSeries.coeff 2 (Patch.drop U y .fork - rind U y) =
      lead U y.B y.q + chase U y.E y.D y.s y.r := by
  have pair : PowerSeries.X^(y.A.w+y.E.w) *
      ((disc U y.A.L)⁻¹*(disc U y.E.L)⁻¹*(dist U y.p-1)*(dist U y.s-1)) =
      strike U y.A y.p * strike U y.E y.s := by
    rw [pow_add,strike,strike]
    ring
  have a := h.thin.u
  have b := h.thin.v
  have c := h.thin.w
  have d := h.thin.f
  have e := h.z
  rw [fork_drop,pair,rind,one_add_mul,mul_add,mul_one]
  simp (disch := omega) only [map_add,map_sub,above,add_zero,follow_at U
    (show 2≤ y.E.w+y.D.w by omega),strike_at U (s:=y.B) b.ge]
  rw [b,e,d,assign_eq,assign_eq]
  abel

lemma second :
    chase U x.A x.B x.p x.q + chase U x.E x.D x.s x.r =
      lead U y.B y.q + chase U y.E y.D y.s y.r := by
  have v : deep U x = Patch.drop U y .fork - rind U y := by
    rw [deep,series t pin_free pin_ne,h.matchEnds.rinds]
  have z := congrArg (PowerSeries.coeff 2) v
  have m : x.A.w+x.B.w=2 := by rw [h.thin.a,h.thin.b]
  have k : x.E.w+x.D.w=2 := by rw [h.e,h.thin.d]
  rwa [deep_low _ _ m.ge k.ge,m,k,assign_eq,assign_eq,h.fork_deep] at z

end Full

end Special

end LeafSplit.Atlas.Gleam
end

/- GleamSight -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

/-- A third end missing in the first connected row must have unit gap. -/
lemma extra_unit {d : ℕ} (v : Site) (g : 0< d)
    (a : x.A.m=2) (e : x.E.m=2) (b : y.A.m=2) (k : y.E.m=2)
    (l : lead U x.A x.p + lead U x.E x.s = lead U y.A y.p + lead U y.E y.s)
    (r : ticket U x.A x.p + ticket U x.E x.s =
      ticket U y.A y.p + ticket U y.E y.s + ticket U v d) : d=1 := by
  by_contra m
  have d1 : 1< d := by omega
  have p := congrArg (· * (1-U)^2) l
  have q := congrArg (· * (1-U)) r
  rw [add_mul,add_mul,single_shift pin_free _ a,single_shift pin_free _ e,
    single_shift pin_free _ b,single_shift pin_free _ k] at p
  rw [add_mul,add_mul,add_mul,ticket_shift pin_free pin_ne _ x.hp,
    ticket_shift pin_free pin_ne _ x.hs,ticket_shift pin_free pin_ne _ y.hp,
    ticket_shift pin_free pin_ne _ y.hs] at q
  have o : ticket U v d * (1-U) = (1-U⁻¹)*
      ((invD U x.A + invD U x.E)-(invD U y.A + invD U y.E)) := by
    linear_combination p - q
  have i : Tip (ticket U v d) (-(d:ℤ)) 1 := by
    simpa [ticket] using Tip.fare (K:=ℚ) v.L v.good 0 d1
  have u : Tip (1-U) 0 1 := by simpa using Tip.small (K:=ℚ) (by decide : 0<1)
  have h : Tip (1-U⁻¹) (-1) (-1) := by simpa [prefixFactor] using factor_tip (by decide : 0<1)
  have inv (s : Site) : Tip (invD U s) 0 1 := (Tip.walk s.good).unit_inv
  have t := h.mul (((inv x.A).plus (inv x.E)).minus ((inv y.A).plus (inv y.E)))
  have z := i.mul u
  rw [o,one_mul] at z
  exact one_ne_zero (z.unique (t.down (by omega)))

structure Sight (x y : Plan) : Prop where
  a : x.A.w=1
  e : x.E.w=1
  u : y.A.w=1
  z : y.E.w=1
  a' : x.A.m=2
  e' : x.E.m=2
  u' : y.A.m=2
  z' : y.E.m=2
  first : ∀ f : ℕ → ℤ, f x.A.size+f x.E.size=f y.A.size+f y.E.size
  seen : Views x y

lemma inv_arm (s : Site) : invD U s = Dial.base s.L * (1-U)^s.m := by
  rw [Dial.base,level_steps,Site.m,invD]
  have a := (pin_free (K:=ℚ)).one
  have b := steps_ne (pin_free (K:=ℚ)) s.good
  field_simp

namespace Sight
variable (h : Sight x y)
include h

lemma turn : Sight y x := ⟨h.u,h.z,h.a,h.e,h.u',h.z',h.a',h.e',
  fun f => (h.first f).symm,h.seen.turn⟩

lemma reverse : Sight x.reverse y := ⟨h.e,h.a,h.u,h.z,h.e',h.a',h.u',h.z',
  fun f => (add_comm _ _).trans (h.first f),h.seen.rev⟩

lemma sizes (g : x.A.size ≠ y.A.size) : x.A.size = y.E.size ∧ x.E.size = y.A.size := by
  have q := h.first (fun i => if i = x.A.size then 1 else 0)
  have r := h.first (fun i => (i:ℤ))
  simp only [ite_true,g.symm,ite_false] at q
  split_ifs at q <;> omega

lemma shift (a : x.p ≤ x.s) (b : y.p ≤ y.s) (c : y.p<x.p) : ∃ Q, Shift x y Q :=
  crossed (h.a'.trans h.e'.symm) (h.a'.trans h.u'.symm) (h.a'.trans h.z'.symm)
    h.seen h.sizes a b c

lemma equal (a : x.p=y.p) (b : x.s=y.s) : Matching x y := by
  have c := h.a'.trans h.e'.symm
  have d := h.a'.trans h.u'.symm
  have e := h.a'.trans h.z'.symm
  have v := h.seen U pin_free pin_ne
  by_cases m : x.p=x.s
  · have u : Dial.base x.A.L + Dial.base x.E.L = Dial.base y.A.L + Dial.base y.E.L := by
      have l := v.low
      rw [inv_arm,inv_arm,inv_arm,inv_arm,h.a',h.e',h.u',h.z',← add_mul,← add_mul] at l
      exact mul_right_cancel₀ (pow_ne_zero _ (pin_free (K:=ℚ)).one) l
    have o : (x.A.L=y.A.L ∧ x.E.L=y.E.L) ∨ (x.A.L=y.E.L ∧ x.E.L=y.A.L) := by
      by_cases i : x.A.size=y.A.size
      · have j := h.first (fun i => (i:ℤ))
        by_cases k : x.A.size=x.E.size
        · exact Dial.tiny x.A.good x.E.good y.A.good y.E.good u h.a' h.e' h.u' h.z'
            k i (show x.A.size=y.E.size by omega)
        exact Or.inl (packet_sums c d e i (by omega) k (fun _ f z => (h.seen _ f z).low))
      obtain ⟨j,k⟩ := h.sizes i
      exact Or.inr (packet_sums c e d j k (by omega)
        (fun _ f z => (h.seen _ f z).low.trans (add_comm _ _)))
    rcases o with ⟨i,j⟩|⟨i,j⟩
    · exact Or.inl ⟨Site.eq (h.a.trans h.u.symm) i,a,Site.eq (h.e.trans h.z.symm) j,b⟩
    exact Or.inr ⟨Site.eq (h.a.trans h.z.symm) i,m.trans b,
      Site.eq (h.e.trans h.u.symm) j,m.symm.trans a⟩
  obtain ⟨p,q⟩ := v.separate a b m d (h.e'.trans h.z'.symm)
  exact Or.inl ⟨Site.eq (h.a.trans h.u.symm) p,a,Site.eq (h.e.trans h.z.symm) q,b⟩

end Sight

end Special

end LeafSplit.Atlas.Gleam
end

/- GleamDuoBase -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan} {a : Site} {i : ℕ}

/-- The path has a unique arm-count-two center. We allow either direction. -/
structure BasePair (x y : Plan) : Prop where
  a : x.A.w = 1
  c : x.C.w = 2
  e : x.E.w = 1
  u : y.A.w = 1
  w : y.C.w = 1
  d : y.D.w = 1 ∨ y.D.w = 2
  mode : (x.B.w = 1 ∧ x.D.w = y.D.w) ∨ (x.D.w = 1 ∧ x.B.w = y.D.w)

lemma BasePair.reverse (h : BasePair x y) : BasePair x.reverse y :=
  ⟨h.e,h.c,h.a,h.u,h.w,h.d,h.mode.symm⟩

def splitEnd (y : Plan) : Plan :=
  ⟨y.A,y.E,y.C,y.D,y.B,y.p,y.s,y.r,y.q,y.hp,y.hs,y.hr,y.hq⟩

def Pairs (y z : Plan) (a : Site) (i : ℕ) :=
  (y.B.w=2 ∧ y.E.w=1 ∧ z=y ∧ a=y.B ∧ i=y.q) ∨
  (y.B.w=1 ∧ y.E.w=2 ∧ y.D.w=2 ∧ z=splitEnd y ∧ a=y.E ∧ i=y.s)

namespace BasePair
variable (t : Contest G H .path .fork x y) (h : BasePair x y) (v : Pairs y z a i)
include t h v

lemma lead_pair {p : Base} (f : Spin.Free p) (r : p ≠ 0) :
    lead p x.A x.p + lead p x.E x.s = lead p z.A z.p + lead p z.E z.s := by
  have b := congrArg (PowerSeries.coeff 1) (series t f r)
  rw [path_light _ h.a.ge h.e.ge,fork_light _ h.u.ge y.B.pos y.E.pos] at b
  rcases v with ⟨j,l,rfl,_,_⟩|⟨j,l,_,rfl,_,_⟩ <;>
    simp only [h.a,h.e,h.u,j,l,assign_eq,assign_ne (by decide : (2:ℕ) ≠ 1), add_zero,add_assoc,add_right_inj] at b <;> exact b

omit h in
lemma ticket_pair {p : Base} (f : Spin.Free p) (r : p ≠ 0) :
    ticket p x.A x.p + ticket p x.E x.s = ticket p z.A z.p + ticket p z.E z.s + ticket p a i := by
  have b := terminals f r t
  rcases v with ⟨_,_,rfl,rfl,rfl⟩|⟨_,_,_,rfl,rfl,rfl⟩
  · rw [ends,ends,add_right_comm] at b
    exact b
  exact b

open Plot in
lemma arm_pair (f : ℕ → ℤ) :
    f x.A.size + f x.E.size = f z.A.size + f z.E.size := by
  have b := Plot.invariant (pay 1 f) t
  rw [row_eq _ h.a h.e,t.total] at b
  have h1 := h.u
  have h2 := h.w
  have h3 := h.d
  rcases v with ⟨j,l,rfl,_,_⟩|⟨j,l,_,rfl,_,_⟩ <;>
    simp (disch := omega) only [Plot.trace,Plan.limbs,Plan.total,Multiset.map_cons,
      Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,twig_row,twin_row,
      h1,j,l,assign_eq,assign_ne (by decide : (2:ℕ) ≠ 1),add_zero,zero_add] at b <;>
    exact b

theorem sight : Sight x z ∧ i=1 := by
  have d : 0 < i := by
    rcases v with ⟨_,_,_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩
    · exact y.hq
    exact y.hs
  have b : x.A.m = 2 := by rw [t.row.fst,h.a]
  have e : x.E.m = 2 := by rw [t.row.last,h.e]
  have s : z.A.w = 1 ∧ z.E.w = 1 ∧ z.A.m = 2 ∧ z.E.m = 2 := by
    have u : y.A.m = 2 := by rw [t.col.fst,h.u]
    rcases v with ⟨_,l,rfl,_,_⟩|⟨l,_,_,rfl,_,_⟩
    · exact ⟨h.u,l,u,by rw [t.col.last,l]⟩
    exact ⟨h.u,l,u,(t.col.mid.1.trans (by rw [l]))⟩
  obtain ⟨m,n,g,k⟩ := s
  have j := extra_unit a d b e g k (lead_pair t h v pin_free pin_ne)
    (ticket_pair t v pin_free pin_ne)
  refine ⟨⟨h.a,h.e,m,n,b,e,g,k,arm_pair t h v,?_⟩,j⟩
  intro p f r
  apply of_matching f r (b.trans e.symm) (b.trans g.symm) (b.trans k.symm) (lead_pair t h v f r)
  have l := ticket_pair t v f r
  rw [j,show ticket p a 1=0 from no_fare p 0 a.L,add_zero] at l
  exact l

end BasePair

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamBridgeMove -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan}

def Move (x z : Plan) := (∃ Q, Shift x z Q) ∨ (∃ Q, Shift z x Q)

lemma Move.turn (v : Move x z) : Move z x := v.symm

lemma Move.data (v : Move x z) :
    x.s = z.s ∧ x.p < x.s ∧ z.p < z.s ∧ x.p ≠ z.p ∧ x.A.L = z.E.L ∧ x.E.L = z.A.L := by
  rcases v with ⟨Q,g⟩|⟨Q,g⟩
  · have a := g.order
    have b := g.far
    have c := g.big
    exact ⟨b,c,by omega,by omega,g.cross,g.mirror⟩
  have a := g.order
  have b := g.far
  have c := g.big
  exact ⟨b.symm,by omega,c,by omega,g.mirror.symm,g.cross.symm⟩

lemma Shift_marker {Q : Block} (v : Shift x z Q) :
    x.A.size + x.p = z.A.size + z.p := by
  have w := v.far
  have f := v.big
  have r := v.order
  simp only [Site.size,v.old,v.fresh,Multiset.sum_cons]
  omega

lemma Move.starts (v : Move x z) :
    x.A.size + x.p = z.A.size + z.p ∧ x.E.size + x.s ≠ z.E.size + z.s := by
  have e : x.A.size + x.p = z.A.size + z.p := by
    rcases v with ⟨Q,g⟩|⟨Q,g⟩
    · exact Shift_marker g
    exact (Shift_marker g).symm
  obtain ⟨a,b,c,d,f,g⟩ := v.data
  refine ⟨e,?_⟩
  simp only [Site.size,f,g] at e ⊢
  omega

lemma Move.start_diff (v : Move x z) :
    x.E.size + x.s = x.A.size + x.p + (x.s-z.p) := by
  have e := v.starts.1
  obtain ⟨a,b,c,d,f,g⟩ := v.data
  simp only [Site.size,f,g] at e ⊢
  omega

lemma Sight.sorted (h : Sight x z) (a : x.p ≤ x.s) (b : z.p ≤ z.s) :
    Matching x z ∨ Move x z := by
  rcases lt_trichotomy x.p z.p with v|v|v
  · exact Or.inr (Or.inr (h.turn.shift b a v))
  · exact Or.inl (h.equal v ((h.seen U pin_free pin_ne).greatest a b).1)
  exact Or.inr (Or.inl (h.shift a b v))

lemma Sight.choose (h : Sight x z) (a : x.p ≤ x.s) :
    Matching x z ∨ Move x z ∨ Move x z.reverse := by
  rcases le_total z.p z.s with b|b
  · exact (h.sorted a b).imp_right Or.inl
  rcases h.turn.reverse.turn.sorted a b with m|m
  · rcases m with u|u
    · exact Or.inl (Or.inr u)
    exact Or.inl (Or.inl u)
  exact Or.inr (Or.inr m)

end Special
end LeafSplit.Atlas.Gleam
end
