import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part25
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part42
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part12

/- GleamCore -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Probe Coin Jet
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

lemma tail3 (t : Contest G H .fork .fork x y) (r : x.r=y.r) :
    x.p ::ₘ x.q ::ₘ x.s ::ₘ 0 = y.p ::ₘ y.q ::ₘ y.s ::ₘ 0 := by
  have a := t.gaps
  simp only [Plan.gaps,Counts.quad,← r] at a
  apply (Multiset.cons_inj_right x.r).mp
  simpa only [Multiset.cons_swap] using a

lemma tail2 (t : Contest G H .fork .fork x y) (q : x.q=y.q) (r : x.r=y.r) :
    x.p ::ₘ x.s ::ₘ 0 = y.p ::ₘ y.s ::ₘ 0 := by
  have a := tail3 t r
  rw [← q] at a
  apply (Multiset.cons_inj_right x.q).mp
  simpa only [Multiset.cons_swap] using a

namespace Three
variable (t : Contest G H .fork .fork x y) (w : Weights x y)
    (a : x.A.w=1) (b : x.B.w=1) (e : x.E.w=1)
    (c : 1<x.C.w) (d : 1<x.D.w) (r : x.r=y.r)

include t w a b e c d

lemma first_row (v : Base) :
    current v x.A (x.p ::ₘ 0)+current v x.B (x.q ::ₘ 0)+current v x.E (x.s ::ₘ 0) =
    current v y.A (y.p ::ₘ 0)+current v y.B (y.q ::ₘ 0)+current v y.E (y.s ::ₘ 0) := by
  have z := (valid v).first t
  simp only [response,mass,watch,Coin.listen,Coin.all,Coin.weights,shades,seats,← w.a,← w.b,← w.c,
    ← w.d,← w.e,a,b,e,assign_eq,assign_ne c.ne.symm,assign_ne d.ne.symm,ite_true,add_zero] at z
  exact z

include r

lemma sum : x.A.L+x.B.L+x.E.L=y.A.L+y.B.L+y.E.L := by
  have z := t.rows 1
  simp only [Plan.contacts,rowBag,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,selectAt,Knot.all,← w.a,← w.b,← w.c,← w.d,← w.e,a,b,e,
    assign_eq,assign_ne c.ne.symm,assign_ne d.ne.symm,add_zero,zero_add] at z
  apply Multiset.ext.mpr
  intro i
  have p := congrArg (Multiset.count i) z
  have q := congrArg (Multiset.count i) (tail3 t r)
  simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_zero] at p q ⊢
  omega

lemma attach (h : x.p≠x.s ∨ x.q≠x.s) : Matched x y :=
  fun _ _ F => trio_product x.hp x.hq x.hs h a b e (w.a.symm.trans a)
    (w.b.symm.trans b) (w.e.symm.trans e) (sum t w a b e c d r) (tail3 t r)
      (first_row t w a b e c d) F

theorem fixed (eq : x.C.w=x.D.w) : x.s=y.s := by
  by_cases h : x.p≠x.s ∨ x.q≠x.s
  · have j := (attach t w a b e c d r h).elbow t w eq
    omega
  have z := Counts.triple (tail3 t r)
  omega

end Three

namespace Two
variable (t : Contest G H .fork .fork x y) (w : Weights x y)
    (a : x.A.w=1) (b : 1<x.B.w) (e : x.E.w=1)
    (c : 1<x.C.w) (d : 1<x.D.w)

include t w a b e c d

lemma first_row (v : Base) :
    current v x.A (x.p ::ₘ 0)+current v x.E (x.s ::ₘ 0) =
    current v y.A (y.p ::ₘ 0)+current v y.E (y.s ::ₘ 0) := by
  have z := (valid v).first t
  simp only [response,mass,watch,Coin.listen,Coin.all,Coin.weights,shades,seats,← w.a,← w.b,← w.c,
    ← w.d,← w.e,a,e,assign_eq,assign_ne b.ne.symm,assign_ne c.ne.symm,
    assign_ne d.ne.symm,ite_true,add_zero] at z
  exact z

lemma attach (p : x.p=y.s) (s : x.s=y.p) (n : x.p≠x.s) : Coupled x y := by
  have h := first_row t w a b e c d
  rw [← p,← s] at h
  have z := pair_pole x.hp x.hs n (s:=x.A) (t:=x.E) (s':=y.E) (t':=y.A)
    (fun v => (h v).trans (add_comm _ _))
  have j := pair_pole x.hs x.hp n.symm (s:=x.E) (t:=x.A) (s':=y.A) (t':=y.E)
    (fun v => (add_comm _ _).trans (h v))
  have l := Site.eq (a.trans (w.e.symm.trans e).symm) z
  have k := Site.eq (e.trans (w.a.symm.trans a).symm) j
  intro K _ F
  rw [l,k,p,s,mul_comm]

theorem fixed (q : x.q=y.q) (r : x.r=y.r) (eq : x.C.w=x.D.w) : Joint x y := by
  rcases Counts.twin (tail2 t q r) with ⟨p,s⟩|⟨p,s⟩
  · exact ⟨p,q,r,s⟩
  by_cases n : x.p=x.s
  · exact ⟨by omega,q,r,by omega⟩
  have j := (attach t w a b e c d p s n).elbow t w eq q
  exact ⟨by omega,q,r,by omega⟩

end Two

namespace Unit
open Patch Beacon Layers Avenue
variable (t : Contest G H .fork .fork x y) (w : Weights x y)
    (a : x.A.w=1) (b : 1<x.B.w) (e : x.E.w=1)
    (c : x.C.w=1) (d : x.D.w=1)

include t w a b e

lemma see (q : x.q=y.q) (hb : x.B=y.B) : Avenue.View x y (pin ℚ) := by
  have h1 := x.A.pos
  have h2 := x.B.pos
  have h3 := x.D.pos
  have h4 := x.E.pos
  have z := Separate.scan t w (j:=1) (by omega) (by omega) (by omega) (by omega)
  dsimp only at z
  rw [strike_at _ a.ge,strike_at _ b.le,strike_at _ e.ge,
    strike_at _ (s:=y.A) (by rw [← w.a,a]), strike_at _ (s:=y.B) (by rw [← w.b]; omega),
    strike_at _ (s:=y.E) (by rw [← w.e,e]),← w.a,← w.b,← w.e,a,e,
    assign_ne b.ne.symm,assign_ne b.ne.symm,assign_eq,assign_eq,assign_eq,assign_eq,add_zero,add_zero] at z
  have u := terminals pin_free (pin_ne (K:=ℚ)) t
  rw [ends,ends,hb,q,add_right_comm,add_right_comm (ticket _ y.A _)] at u
  have f := t.row.fst
  have g := t.row.last
  have i := t.col.fst
  have j := t.col.last
  have k := w.a
  have l := w.e
  exact of_matching pin_free pin_ne (by omega) (by omega) (by omega) z (add_right_cancel u)

lemma attach (q : x.q=y.q) (hb : x.B=y.B)
    (p : x.p=y.s) (s : x.s=y.p) (n : x.p≠x.s) : Coupled x y := by
  have f := t.row.fst
  have g := t.row.last
  have i := t.col.fst
  have j := t.col.last
  have k := w.a
  have l := w.e
  have v := see t w a b e q hb
  have z := v.rev.separate s p n.symm
    (show x.E.m=y.A.m by omega) (show x.A.m=y.E.m by omega)
  have c := Site.eq (show x.A.w=y.E.w by omega) z.2
  have d := Site.eq (show x.E.w=y.A.w by omega) z.1
  intro K _ F
  rw [c,d,p,s,mul_comm]

include c d

lemma packetB (q : x.q=y.q) : x.B=y.B := by
  have z := t.rows x.B.w
  simp only [Plan.contacts,rowBag,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,selectAt,Knot.all,← w.a,← w.b,← w.c,← w.d,← w.e,a,e,c,d,q,
    assign_eq,assign_ne b.ne,add_zero,zero_add] at z
  exact Site.eq w.b (add_right_cancel z)

theorem fixed (q : x.q=y.q) (r : x.r=y.r) : Joint x y := by
  rcases Counts.twin (tail2 t q r) with ⟨p,s⟩|⟨p,s⟩
  · exact ⟨p,q,r,s⟩
  by_cases n : x.p=x.s
  · exact ⟨by omega,q,r,by omega⟩
  have hb := packetB t w a b e c d q
  have j := (attach t w a b e q hb p s n).elbow t w (c.trans d.symm) q
  exact ⟨by omega,q,r,by omega⟩

end Unit

theorem mixed (t : Contest G H .fork .fork x y) (w : Weights x y)
    (e : x.E.w=x.A.w) (b : x.B.w≠x.A.w) : Joint x y := by
  rcases lt_or_gt_of_ne b with j|j
  · exact Mixed.light t w e j
  have h := constraints t w
  rw [e] at h
  obtain ⟨u,q⟩ := Mixed.heavy h j
  rcases Mixed.solve t w e b u q with m|⟨a,c,p,r,_⟩
  · exact m
  have d := h.hd
  by_cases i : x.D.w=1
  · exact Unit.fixed t w a (by omega) (e.trans a) (by omega) i p r
  exact Two.fixed t w a (by omega) (e.trans a) (by omega) (by omega) p r c

theorem unequal (t : Contest G H .fork .fork x y) (w : Weights x y)
    (ab : x.A.w≠x.B.w) : Joint x y := by
  by_cases ae : x.A.w=x.E.w
  · exact mixed t w ae.symm ab.symm
  by_cases be : x.B.w=x.E.w
  · exact (mixed t.paired_swap w.swap be.symm ab).swap
  exact distinct t w ab ae be

end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamHeight -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Probe
open Jet Coin

variable {I J : Block} {i j k : ℕ} {s t : Site}

lemma regularPart (s : Site) (h : TwigTree.good I) (g : 0< i) (l : I.count i<k) :
    Tip (current (U^i) s I) (-(k:ℤ)) 0 :=
  (tipPole s h g).down (by omega)

lemma leaf_short (s : Site) (g : 0< i) (h : 0< j) (b : 1<k) :
    Tip (current (U^i) s (j ::ₘ 0)) (-(k:ℤ)) 0 := by
  refine regularPart s (singleton h) g ?_
  rw [Multiset.count_cons,Multiset.count_zero]
  split <;> omega

lemma rho_far (a : i< j) : rho i j = arm U (U^i) (j-i) := by
  have e : U^i≠0 := pow_ne_zero _ pin_ne
  have f : U^j=U^i*U^(j-i) := by rw [← pow_add,Nat.add_sub_of_le a.le]
  rw [rho,ite_eq_right a.ne.symm,arm,f]
  rw [show U^i-U^i*U^(j-i)=U^i*(1-U^(j-i)) by ring,mul_div_mul_left _ _ e]

lemma rho_far_tip (a : i< j) (g : 0< i) : Tip (rho i j) 0 1 := by
  rw [rho_far a,arm]
  have t := ((Tip.raised (K:=ℚ) g).difference (j-i) (by omega)).div
    (Tip.small (d:=j-i) (by omega)) one_ne_zero
  rw [sub_zero,div_one] at t
  exact t

lemma rho_near_tip (a : j< i) (g : 0< j) : Tip (rho i j) 0 0 := by
  have e : U^j≠0 := pow_ne_zero _ pin_ne
  have f : U^i=U^j*U^(i-j) := by rw [← pow_add,Nat.add_sub_of_le a.le]
  rw [rho,ite_eq_right a.ne,f,
    show U^j*U^(i-j)-U^j=U^j*(U^(i-j)-1) by ring,mul_assoc,mul_div_mul_left _ _ e]
  have b := Tip.raised (K:=ℚ) (d:=i-j) (by omega)
  have t := (b.mul (Tip.small g)).div (b.minus Tip.one) (by norm_num)
  rw [sub_zero,zero_mul,zero_div] at t
  exact t

lemma rho_val (g : 0< i) (h : 0< j) (a : i≠j) :
    Tip (rho i j) 0 (if i< j then 1 else 0) := by
  rcases lt_or_gt_of_ne a with p|p
  · rw [ite_eq_left p]
    exact rho_far_tip p g
  rw [ite_eq_right (by omega : ¬i< j)]
  exact rho_near_tip p h

lemma from_center (g : 0< i) (h : 0< j) (m : 0< k)
    (a : i≠j) (b : i≠k)
    (e : mark i s.L * rho i j * rho i k = mark i t.L) :
    i< j ∧ i< k ∧ t.L=(j-i) ::ₘ (k-i) ::ₘ s.L := by
  have z := ((mark_tip g s.good).mul (rho_val g h a)).mul (rho_val g m b)
  rw [e] at z
  have u := z.unique (mark_tip g t.good)
  have l : i< j ∧ i< k := by split_ifs at u <;> norm_num at u; omega
  refine ⟨l.1,l.2,mark_eq g t.good ?_ ?_⟩
  · intro n v
    simp only [Multiset.mem_cons] at v
    rcases v with v|v|v
    · omega
    · omega
    exact s.good _ v
  rw [mark_cons,mark_cons,← e,rho_far l.1,rho_far l.2]
  ac_rfl

end Probe
namespace Fork
open Jet Coin Probe

def exceptD : Mask := ⟨true,true,true,false,true⟩

lemma board_elbow {K : Type} [Field K] (x : Plan) (p : Paint K) :
    board p x .fork exceptD = 1+activity p x.D (x.r ::ₘ x.s ::ₘ 0) := by
  simp [board,mix,wing,exceptD,rest,hold,colors,seats]

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

namespace High
variable (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) (c : x.C.w=x.A.w) (e : x.E.w=x.A.w)
    (d : x.D.w=1) (a : 1<x.A.w)

include t w b c e d a

lemma low : x.D=y.D ∧ x.r ::ₘ x.s ::ₘ 0=y.r ::ₘ y.s ::ₘ 0 := by
  have z := Probe.recover (pair_good x.hr x.hs) (pair_good y.hr y.hs) (s:=x.D) (t:=y.D)
    (fun v => by
      have h := (Probe.valid v).first t
      simp only [response,mass,watch,Coin.listen,Coin.all,Coin.weights,shades,seats,← w.a,
        ← w.b,← w.c,← w.d,← w.e,b,c,e,d,assign_eq,assign_ne a.ne.symm,ite_true,add_zero,zero_add] at h
      exact h)
  exact ⟨Site.eq w.d z.1,z.2⟩

omit d a in
lemma read {K : Type} [Field K] {u v : K} (g : OpenAt u v) (j : x.D=y.D)
    (p : x.r ::ₘ x.s ::ₘ 0=y.r ::ₘ y.s ::ₘ 0) :
    intens u v x.A (x.p ::ₘ 0) + intens u v x.B (x.q ::ₘ 0) +
      intens u v x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) + intens u v x.E (x.s ::ₘ 0) =
    intens u v y.A (y.p ::ₘ 0) + intens u v y.B (y.q ::ₘ 0) +
      intens u v y.C (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0) + intens u v y.E (y.s ::ₘ 0) := by
  have i : Allowed exceptD x x.A.w :=
    ⟨fun _ => le_rfl,fun _ => b.ge,fun _ => c.ge,by simp [exceptD],fun _ => e.ge⟩
  have l : Allowed exceptD y x.A.w :=
    ⟨fun _ => w.a.le,fun _ => by rw [← w.b,b],fun _ => by rw [← w.c,c],by simp [exceptD],
      fun _ => by rw [← w.e,e]⟩
  have z := g.read t i l (by rw [board_elbow,board_elbow,j,p])
  simp only [response,mass,watch,Coin.listen,exceptD,Coin.weights,shades,seats,← w.a,
    ← w.b,← w.c,← w.e,b,c,e,assign_eq,Bool.false_eq_true,ite_false,ite_true,add_zero] at z
  exact z

lemma test (v : Base) :
    current v x.A (x.p ::ₘ 0) + current v x.B (x.q ::ₘ 0) +
      current v x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) + current v x.E (x.s ::ₘ 0) =
    current v y.A (y.p ::ₘ 0) + current v y.B (y.q ::ₘ 0) +
      current v y.C (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0) + current v y.E (y.s ::ₘ 0) :=
  have l := low t w b c e d a
  read t w b c e (Probe.valid v) l.1 l.2


variable (p : x.r=y.s) (s : x.s=y.r) (f : x.r≠x.s)
include p s f

omit w b c e d a f in
lemma shorts : x.p ::ₘ x.q ::ₘ 0=y.p ::ₘ y.q ::ₘ 0 := by
  have l := t.gaps
  simp only [Plan.gaps,Counts.quad,← p,← s] at l
  apply (Multiset.cons_inj_right x.s).mp
  apply (Multiset.cons_inj_right x.r).mp
  simpa only [Multiset.cons_swap] using l

lemma height : x.r≠x.p ∧ x.r≠x.q ∧ x.r≠y.p ∧ x.r≠y.q := by
  have q := Counts.twin (shorts t p s)
  by_contra! g
  let k := Multiset.count x.r (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)
  have h : 1<k ∧ Multiset.count x.r (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0)<k := by
    simp only [k,Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> omega
  have l := (((leaf_short x.A x.hr x.hp h.1).plus (leaf_short x.B x.hr x.hq h.1)).plus
    (tipPole x.C (three_good x.hp x.hq x.hr) x.hr)).plus (leaf_short x.E x.hr x.hs h.1)
  have m := (((leaf_short y.A x.hr y.hp h.1).plus (leaf_short y.B x.hr y.hq h.1)).plus
    (regularPart y.C (three_good y.hp y.hq y.hr) x.hr h.2)).plus (leaf_short y.E x.hr y.hs h.1)
  rw [test t w b c e d a] at l
  have z := l.unique m
  simp only [zero_add,add_zero] at z
  exact res_ne x.C (three_good x.hp x.hq x.hr) x.hr z

lemma transfer :
    mark x.r x.C.L * rho x.r x.p * rho x.r x.q = mark x.r y.E.L := by
  obtain ⟨g,h,k,l⟩ := height t w b c e d a p s f
  have i := tipPole x.C (three_good x.hp x.hq x.hr) x.hr
  simp only [Multiset.count_cons,Multiset.count_zero,ite_eq_right g,ite_eq_right h,ite_true,
    Nat.zero_add,Nat.add_zero,Nat.cast_one] at i
  have j := regularPart y.C (three_good y.hp y.hq y.hr) x.hr
    (show Multiset.count x.r (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0)<1 by
      simp [k,l,← s,f])
  rw [Nat.cast_one] at j
  have o := leaf_pole y.E y.hs
  rw [← p] at o
  have u := (((leaf_away x.A x.hr x.hp g).plus (leaf_away x.B x.hr x.hq h)).plus i).plus
    (leaf_away x.E x.hr x.hs f)
  have v := (((leaf_away y.A x.hr y.hp k).plus (leaf_away y.B x.hr y.hq l)).plus j).plus o
  rw [test t w b c e d a,← p] at u
  have z := u.unique v
  simp only [zero_add,add_zero,res,road,Multiset.map_cons,Multiset.map_zero,
    Multiset.prod_cons,Multiset.prod_zero,mul_one,← mul_assoc] at z
  exact mul_right_cancel₀ (rho_ne x.hr x.hr) z

lemma size : y.E.size + 2*x.r=x.p+x.q+x.C.size := by
  obtain ⟨g,h,_,_⟩ := height t w b c e d a p s f
  obtain ⟨k,l,m⟩ := from_center (s:=x.C) (t:=y.E) x.hr x.hp x.hq g h
    (transfer t w b c e d a p s f)
  simp only [Site.size,m,Multiset.sum_cons]
  omega

omit p s f in
theorem fixed (l : x.C.size=y.C.size) (m : x.E.size=y.E.size) :
    x.r=y.r ∧ x.s=y.s := by
  rcases Counts.twin (low t w b c e d a).2 with z|⟨p,s⟩
  · exact z
  by_cases f : x.r=x.s
  · omega
  have u := size t w b c e d a p s f
  have v := size t.turn ⟨w.a.symm,w.b.symm,w.c.symm,w.d.symm,w.e.symm⟩
    (w.b.symm.trans (b.trans w.a)) (w.c.symm.trans (c.trans w.a))
    (w.e.symm.trans (e.trans w.a)) (w.d.symm.trans d) (a.trans_eq w.a)
    s.symm p.symm (by omega)
  have z := Counts.twin (shorts t p s)
  omega


end High

/-- The unresolved trivalent fork has a single-arm elbow.
The stem of a symmetric pair consists of the elbow gap and long terminal gap. -/
theorem stem (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) :
    (x.r=y.r ∧ x.s=y.s) ∨
      (x.A.w=1 ∧ x.B.w=1 ∧ x.E.w=1 ∧ x.D.w=1 ∧
       x.C.size=y.C.size ∧ x.D.size=y.D.size ∧
       x.E.size+x.r+x.s=y.E.size+y.r+y.s ∧ (x.C.w=1 ∨ x.s=y.s)) := by
  by_cases e : x.E.w=x.A.w
  swap
  · have j := short t w b e
    exact Or.inl ⟨j.1,j.2.1⟩
  have h := constraints t w
  rw [b,e] at h
  have z := Equal.classify h
  have d₀ := h.hd
  have c₀ := h.hc
  by_cases g : x.A.w=1 ∧ x.D.w=1
  · right
    have j := Equal.other h (by omega)
    have k := Equal.inner h
    have u : (change x y).c=0 ∧ (x.C.w=1 ∨ (change x y).s=0) := by
      by_cases l : x.C.w=1
      · exact ⟨h.empty l,Or.inl l⟩
      have i := Equal.unit_long h g.2 g.1 (by omega)
      exact ⟨i.2.1,Or.inr i.1⟩
    simp only [centerSide,change] at j k u
    omega
  left
  rcases z with z|⟨d,c,a,_,v,_,p⟩|⟨j,k,_⟩|⟨j,m,n⟩
  · simp only [change] at z
    omega
  · simp only [change] at v p
    exact High.fixed t w b c e d a (by omega) (by omega)
  · omega
  have u := Equal.middle h (by omega)
  simp only [change] at u
  exact ⟨by omega,Three.fixed t w j (b.trans j) (e.trans j) (by omega) (by omega)
    (by omega) m⟩
end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamStub -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Probe Coin Jet

structure Stub (x : Plan) : Prop where
  a : x.A.w=1
  b : x.B.w=1
  d : x.D.w=1
  e : x.E.w=1

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

namespace Stub
open Plot Avenue
variable (hx : Stub x) (hy : Stub y)
include hx

lemma swap : Stub x.swap := ⟨hx.b,hx.a,hx.d,hx.e⟩
lemma move (w : Weights x y) : Stub y :=
  ⟨w.a.symm.trans hx.a,w.b.symm.trans hx.b,w.d.symm.trans hx.d,w.e.symm.trans hx.e⟩

lemma dpos (h : x.Fits .fork) : 0<x.D.size := by
  have := x.D.bound
  have := hx.d
  have := h.mid.2.2
  omega

lemma epos (h : x.Fits .fork) : 0<x.E.size := by
  have := x.E.bound
  have := hx.e
  have := h.last
  omega

lemma first_eq (f : ℕ → ℤ) (N : ℕ) :
    Plot.trace (Avenue.pay 1 f) N x.total (x.limbs .fork) =
    f x.A.size + (f x.B.size + f x.E.size) := by
  have := x.C.pos
  have := hx.a
  have := hx.b
  have := hx.d
  have := hx.e
  simp (disch := omega) only [Plot.trace,Plan.limbs,Plan.total,hx.a,hx.b,hx.d,hx.e,
    Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    twig_row,twin_row,assign_eq,add_zero]

lemma second_eq (f : ℕ → ℤ) (N : ℕ) :
    Plot.trace (Avenue.pay 2 f) N x.total (x.limbs .fork) =
    -(f (x.A.size+x.p) + f (x.B.size+x.q) + f (x.E.size+x.s)
      - f (x.E.size+x.s+x.D.size)) := by
  have := x.C.pos
  have z : x.E.L.sum+x.D.L.sum+x.s=x.E.size+x.s+x.D.size := by unfold Site.size; omega
  simp (disch := omega) only [Plot.trace,Plan.limbs,Plan.total,hx.a,hx.b,hx.d,hx.e,
    Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Plot.bar,Plot.axis,Avenue.pay,twig,joint,Prong.base,Multiset.sum_add,z,
    ite_eq_right (show (1:ℕ)≠2 by decide),
    ite_eq_right (show (1:ℕ)+1+1≠2 by decide),zero_sub,add_zero]
  unfold Site.size
  split_ifs <;> omega

include hy

lemma start (t : Contest G H .fork .fork x y) (f : ℕ → ℤ) :
    f x.A.size + (f x.B.size + f x.E.size) = f y.A.size + (f y.B.size + f y.E.size) := by
  have z := Plot.invariant (Avenue.pay 1 f) t
  rwa [hx.first_eq,t.total,hy.first_eq] at z

lemma stop (t : Contest G H .fork .fork x y) (f : ℕ → ℤ) :
    f (x.A.size+x.p) + f (x.B.size+x.q) + f (x.E.size+x.s)
      - f (x.E.size+x.s+x.D.size) =
    f (y.A.size+y.p) + f (y.B.size+y.q) + f (y.E.size+y.s)
      - f (y.E.size+y.s+y.D.size) := by
  have z := Plot.invariant (Avenue.pay 2 f) t
  rwa [hx.second_eq,t.total,hy.second_eq,neg_inj] at z

lemma read {K : Type} [Field K] {u v : K} (g : OpenAt u v) (t : Contest G H .fork .fork x y)
    (c : 1<x.C.w) (k : 1<y.C.w) :
    intens u v x.A (x.p ::ₘ 0) + intens u v x.B (x.q ::ₘ 0) +
      intens u v x.D (x.r ::ₘ x.s ::ₘ 0) + intens u v x.E (x.s ::ₘ 0) =
    intens u v y.A (y.p ::ₘ 0) + intens u v y.B (y.q ::ₘ 0) +
      intens u v y.D (y.r ::ₘ y.s ::ₘ 0) + intens u v y.E (y.s ::ₘ 0) := by
  have z := g.first t
  simp only [response,mass,watch,Coin.listen,Coin.all,Coin.weights,shades,seats,
    hx.a,hx.b,hx.d,hx.e,hy.a,hy.b,hy.d,hy.e,assign_eq,assign_ne c.ne.symm,
    assign_ne k.ne.symm,ite_true,add_zero] at z
  exact z

lemma current_eq (t : Contest G H .fork .fork x y)
    (c : 1<x.C.w) (k : 1<y.C.w) (a : Base) :
    current a x.A (x.p ::ₘ 0) + current a x.B (x.q ::ₘ 0) +
      current a x.D (x.r ::ₘ x.s ::ₘ 0) + current a x.E (x.s ::ₘ 0) =
    current a y.A (y.p ::ₘ 0) + current a y.B (y.q ::ₘ 0) +
      current a y.D (y.r ::ₘ y.s ::ₘ 0) + current a y.E (y.s ::ₘ 0) :=
  read hx hy (Probe.valid a) t c k

lemma no_double (t : Contest G H .fork .fork x y)
    (c : 1<x.C.w) (k : 1<y.C.w) (d : x.r≠y.r) : x.r≠x.s := by
  intro eq
  have a := tipPole x.D (pair_good x.hr x.hs) x.hr
  rw [← eq,Multiset.count_cons_self,Multiset.count_cons_self,Multiset.count_zero,
    Nat.zero_add,Nat.cast_add,Nat.cast_one] at a
  have b := regularPart y.D (pair_good y.hr y.hs) x.hr
    (show Multiset.count x.r (y.r ::ₘ y.s ::ₘ 0)<2 by
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs <;> omega)
  have m := (((leaf_short x.A x.hr x.hp (by decide : 1<2)).plus
    (leaf_short x.B x.hr x.hq (by decide : 1<2))).plus
    (show Tip (current (U^x.r) x.D (x.r ::ₘ x.s ::ₘ 0)) (-((2:ℕ):ℤ))
      (res x.r x.D (x.r ::ₘ x.s ::ₘ 0)) by rw [← eq]; exact a)).plus
    (leaf_short x.E x.hr x.hs (by decide : 1<2))
  have n := (((leaf_short y.A x.hr y.hp (by decide : 1<2)).plus
    (leaf_short y.B x.hr y.hq (by decide : 1<2))).plus b).plus
    (leaf_short y.E x.hr y.hs (by decide : 1<2))
  rw [current_eq hx hy t c k] at m
  have z := m.unique n
  simp only [zero_add,add_zero] at z
  exact res_ne x.D (pair_good x.hr x.hs) x.hr z

lemma identify (t : Contest G H .fork .fork x y)
    (c : 1<x.C.w) (k : 1<y.C.w) (g : x.s=y.s)
    (d : x.r≠y.r) (p : x.p=y.r) (q : x.q=y.q) (f : x.q≠y.r) (l : y.p=x.r) :
    x.A.size+y.r=y.D.size+y.s := by
  have u := no_double hy hx t.turn k c d.symm
  have z := leaf_pole x.A x.hp
  rw [p] at z
  have a := regularPart x.D (pair_good x.hr x.hs) y.hr
    (show Multiset.count y.r (x.r ::ₘ x.s ::ₘ 0)<1 by simp [d.symm,g,u])
  have b := tipPole y.D (pair_good y.hr y.hs) y.hr
  simp only [Multiset.count_cons_self,Multiset.count_cons,Multiset.count_zero,
    ite_eq_right u,Nat.zero_add,Nat.cast_one] at b
  rw [Nat.cast_one] at a
  have m := ((z.plus (leaf_away x.B y.hr x.hq f.symm)).plus a).plus
    (leaf_away x.E y.hr x.hs (by omega))
  have n := (((leaf_away y.A y.hr y.hp (by omega)).plus (leaf_away y.B y.hr y.hq
    (by omega))).plus b).plus (leaf_away y.E y.hr y.hs u)
  have o := current_eq hx hy t c k (U^y.r)
  rw [p] at o
  rw [o] at m
  have i := m.unique n
  simp only [zero_add,add_zero,res,road,Multiset.map_cons,Multiset.map_zero,
    Multiset.prod_cons,Multiset.prod_zero,mul_one] at i
  rw [mul_comm (rho y.r y.r),← mul_assoc] at i
  have e := mul_right_cancel₀ (rho_ne y.hr y.hr) i
  have h : y.r<y.s := by
    have r := (mark_tip y.hr y.D.good).mul (rho_val y.hr y.hs u)
    rw [← e] at r
    have v := r.unique (mark_tip y.hr x.A.good)
    split_ifs at v <;> norm_num at v
    assumption
  have v : x.A.L=(y.s-y.r) ::ₘ y.D.L := by
    refine mark_eq y.hr x.A.good ?_ ?_
    · intro i r
      rcases Multiset.mem_cons.mp r with l|l
      · omega
      exact y.D.good _ l
    rw [mark_cons,e,rho_far h,mul_comm]
  simp only [Site.size,v,Multiset.sum_cons]
  omega

end Stub
end Fork

end LeafSplit.Atlas.Gleam
end
