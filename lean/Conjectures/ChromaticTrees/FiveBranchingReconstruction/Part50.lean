import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part49

/- GleamSeat -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {g : ℕ} {I : Block}

def fuel (g w : ℕ) (I : Block) := -(U^g)*(U^g-1)^w * film g I

def top (g : ℕ) (s : Site) (I : Block) := fuel g s.w I * film g s.L

lemma fuel_ne (p : 0< g) (w : ℕ) (m : TwigTree.good I) : fuel g w I≠0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ pin_ne))
    (pow_ne_zero _ (scaled_ne p))) (film_ne p m)

lemma vertex (g : ℕ) (s : Site) (m : TwigTree.good I) :
    Tip (activity (shade g) s I) (-(s.w:ℤ)) (top g s I) := by
  have u := (Tip.empty 0).minus (Tip.along (U^g))
  rw [zero_sub,zero_sub] at u
  have z := ((u.twist (tempPow g s.w)).mul (dyeTip g s.good)).mul (Tip.along (film g I))
  rw [activity,path,top,fuel,mul_right_comm _ (film g I)]
  exact z

lemma link (g i : ℕ) : Tip (tie (shade g) i) 0 (lock g i) := by
  rw [knot]
  exact Tip.along _

lemma expand {a : Outer} {f : Base} {i : ℤ} (t : Tip a i f) (s : i<0) :
    Tip (1+a) i f := Tip.one.plus_left t s

lemma stretch {a b k : Outer} {f g h : Base} {i j : ℤ} (t : Tip a i f)
    (v : Tip b j g) (u : Tip k 0 h) (s : i<0) (l : j<0) :
    Tip (wing a b k) (j+i) (g*(h*f)) :=
  (expand t s).plus_left (v.times (expand (u.twist t) s)) (by omega)

lemma longWing {a b : Outer} {f g : Base} {i j : ℤ} (t : Tip a i f)
    (v : Tip b j g) (s : i<0) (l : i<j) : Tip (wing a b 0) i f := by
  rw [wing,zero_mul,add_zero,mul_one]
  exact (expand t s).plus_right v l

lemma blankWing (a k : Outer) : wing a 0 k=1+a := by rw [wing,zero_mul,add_zero]

def brief (x : Plan) :=
  top x.s x.C (x.r ::ₘ x.s ::ₘ x.r ::ₘ 0) *
    (lock x.s x.r * top x.s x.A (x.r ::ₘ 0)) * top x.s x.E (x.s ::ₘ 0)

lemma topAB (x : Plan) (p : x.p=x.r) (q : x.q=x.s) (a : x.B.w<x.C.w) (b : x.D.w<x.E.w) :
    Tip (score (shade x.s) x .fork)
      (-(x.C.w:ℤ) + -(x.A.w:ℤ) + -(x.E.w:ℤ)) (brief x) := by
  have A := vertex x.s x.A (singleton x.hr)
  have B := vertex x.s x.B (singleton x.hs)
  have C := vertex x.s x.C (three_good x.hr x.hs x.hr)
  have D := vertex x.s x.D (pair_good x.hr x.hs)
  have E := vertex x.s x.E (singleton x.hs)
  have L := link x.s x.r
  have m := x.A.pos
  have n := x.B.pos
  have o := x.E.pos
  have v := ((expand A (by omega)).times (expand B (by omega))).times
    (longWing E D (by omega) (by omega))
  have w := (C.times (expand (L.twist A) (by omega))).times
    (longWing E (L.twist D) (by omega) (by omega))
  simp only [score,mix,seats,links,p,q,closed,zero_mul,add_zero,mul_one]
  exact v.plus_left w (by omega)

def factorAB (x : Plan) :=
  fuel x.s x.C.w (x.r ::ₘ x.s ::ₘ x.r ::ₘ 0) *
    (lock x.s x.r * fuel x.s x.A.w (x.r ::ₘ 0)) * fuel x.s x.E.w (x.s ::ₘ 0)

lemma splitAB (x : Plan) :
    brief x=factorAB x * film x.s (x.C.L+x.E.L) * film x.s x.A.L := by
  simp only [brief,factorAB,top,film_add]
  ac_rfl

lemma factorAB_ne (x : Plan) (u : x.r≠x.s) : factorAB x≠0 :=
  mul_ne_zero (mul_ne_zero (fuel_ne x.hs _ (three_good x.hr x.hs x.hr))
    (mul_ne_zero (lock_ne x.hr (Ne.symm u)) (fuel_ne x.hs _ (singleton x.hr))))
    (fuel_ne x.hs _ (singleton x.hs))

lemma impossibleAB (h : Fork.CaseAB G H x y) : False := by
  have j := h.h.j
  have w := h.h.w
  have ab := h.b
  have ad := h.d
  have ec := h.c
  have v := h.v
  have e := topAB x h.p h.q (by omega) (by omega)
  rw [read h.h.t x.hs,j.s,w.c,w.a,w.e] at e
  have q := topAB y (j.p.symm.trans (h.p.trans j.r)) (j.q.symm.trans (h.q.trans j.s))
    (by rw [← w.b,← w.c]; omega) (by rw [← w.d,← w.e]; omega)
  have p := e.unique q
  have a := h.h.bags x.E.w
  simp only [byWeight,← w.a,← w.b,← w.c,← w.d,← w.e,ab,ad,ec,
    assign_eq,assign_ne v.ne,zero_add,add_zero] at a
  have k : factorAB y=factorAB x := by
    simp only [factorAB,j.s,j.r,w.a,w.c,w.e]
  rw [splitAB,splitAB,k,← j.s,← a] at p
  have u := mul_left_cancel₀ (mul_ne_zero (factorAB_ne x h.rs)
    (film_ne x.hs (Site.to_good (s:=x.C) (z:=x.E)))) p
  exact h.a (Site.eq w.a (film_unique x.hs x.A.good y.A.good u))

end Hot

end LeafSplit.Atlas.Gleam
end

/- GleamDuo -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe Beacon Layers Patch

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i v r q s : ℕ}

structure Rows (x : Plan) (i v r q s : ℕ) : Prop where
  a : x.A.w=i
  b : x.B.w=v
  c : x.C.w=v
  d : x.D.w=i
  e : x.E.w=i
  p : x.p=r
  q₀ : x.q=q
  r₀ : x.r=r
  s₀ : x.s=s
  m : i<v
  ds : r≠s

def sparse (x : Plan) := x.A.L+x.D.L+x.E.L
def dense (x : Plan) := x.B.L+x.C.L

structure Duo (G H : SimpleGraph (Fin n)) (x y : Plan) (i v r q s : ℕ) : Prop where
  h : Panel G H .fork x y
  u : Rows x i v r q s
  w : Rows y i v r q s
  few : sparse x=sparse y
  many : dense x=dense y
  b : x.B≠y.B
  c : x.C≠y.C
  d : x.D≠y.D
  e : x.E≠y.E

lemma Rows.opos (g : Rows x i v r q s) : 0< i := g.a ▸ x.A.pos
lemma Rows.rpos (g : Rows x i v r q s) : 0< r := g.r₀ ▸ x.hr
lemma Rows.spos (g : Rows x i v r q s) : 0< s := g.s₀ ▸ x.hs
lemma Rows.qpos (g : Rows x i v r q s) : 0< q := g.q₀ ▸ x.hq

lemma Rows.higher (g : Rows x i v r q s) : byWeight x v=dense x := by
  simp only [byWeight,g.a,g.b,g.c,g.d,g.e,dense,assign_eq,assign_ne g.m.ne,zero_add,add_zero]

lemma Rows.lower (g : Rows x i v r q s) : byWeight x i=sparse x := by
  simp only [byWeight,g.a,g.b,g.c,g.d,g.e,sparse,assign_eq,assign_ne g.m.ne.symm,add_zero]

lemma arrange (h : Fork.CaseAE G H x y z i) : Duo G H x y i x.B.w x.r x.q x.s := by
  have v := h.q.h
  have u : Rows x i x.B.w x.r x.q x.s :=
    ⟨(h.q.a.moved h.a).1,rfl,h.bc.symm,(h.q.d.moved h.d).1,(h.q.e.moved h.e).1,
      h.p,rfl,rfl,rfl,h.v,h.rs⟩
  have w : Rows y i x.B.w x.r x.q x.s :=
    ⟨v.w.a.symm.trans u.a,v.w.b.symm,v.w.c.symm.trans u.c,v.w.d.symm.trans u.d,v.w.e.symm.trans u.e,
      v.j.p.symm.trans h.p,v.j.q.symm,v.j.r.symm,v.j.s.symm,h.v,h.rs⟩
  exact ⟨v,u,w,u.lower.symm.trans ((v.bags i).trans w.lower),
    u.higher.symm.trans ((v.bags _).trans w.higher),h.mb,h.mc,
    (h.q.d.actual h.d).2.2,(h.q.e.actual h.e).2.2⟩

open Avenue Plot in
lemma view (g : Rows x 1 v r q s) (N : ℕ) :
    Plot.trace (Avenue.pay 1 (fun j => (j:ℤ))) N x.total (x.limbs .fork) =
      (x.A.size:ℤ)+x.E.size := by
  have := g.m
  have := g.a
  have := g.b
  have := g.d
  have := g.e
  simp (disch := omega) only [Plot.trace,Plan.limbs,Plan.total,g.a,g.b,g.c,g.d,g.e,
    Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    twig_row,twin_row,assign_eq,assign_ne g.m.ne.symm,add_zero,zero_add]

lemma one (h : Duo G H x y 1 v r q s) : False := by
  have z := Plot.invariant (Avenue.pay 1 (fun j => (j:ℤ))) h.h.t
  rw [view h.u,h.h.t.total,view h.w] at z
  have a := congrArg Multiset.sum h.few
  simp only [sparse,Multiset.sum_add] at a
  unfold Site.size at z
  have m : x.D.L.card=1 := h.h.t.row.mid.2.2.trans h.u.d
  have n : y.D.L.card=1 := h.h.t.col.mid.2.2.trans h.w.d
  obtain ⟨p,f⟩ := Multiset.card_eq_one.mp m
  obtain ⟨j,k⟩ := Multiset.card_eq_one.mp n
  simp only [f,k,Multiset.sum_singleton] at a
  apply h.d
  apply Site.eq h.h.w.d
  rw [f,k,show p=j by omega]

lemma high (h : Duo G H x y i v r q s) : 1< i := by
  have u := h.u.opos
  by_contra! j
  have z : i=1 := by omega
  rw [z] at h
  exact one h

end Hot

end LeafSplit.Atlas.Gleam
end

/- GleamWarm -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan} {i v r q s : ℕ}

def hand (x : Plan) (r q s : ℕ) :=
  (1+activity (shade r) x.A (r ::ₘ 0))*(1+activity (shade r) x.B (q ::ₘ 0))*
    wing (activity (shade r) x.E (s ::ₘ 0)) (activity (shade r) x.D (r ::ₘ s ::ₘ 0))
      (tie (shade r) s)
def stem (x : Plan) (r q s : ℕ) :=
  activity (shade r) x.C (r ::ₘ q ::ₘ r ::ₘ 0)*
    (1+tie (shade r) q * activity (shade r) x.B (q ::ₘ 0))*
    (1+activity (shade r) x.E (s ::ₘ 0))

def handFactor (i v r q s : ℕ) :=
  fuel r i (r ::ₘ 0) * fuel r v (q ::ₘ 0) *
    (fuel r i (r ::ₘ s ::ₘ 0) * (lock r s * fuel r i (s ::ₘ 0)))

def stemFactor (i v r q s : ℕ) :=
  fuel r v (r ::ₘ q ::ₘ r ::ₘ 0) * (lock r q * fuel r v (q ::ₘ 0)) * fuel r i (s ::ₘ 0)

def handSum (x : Plan) (i v r q s : ℕ) :=
  handFactor i v r q s * film r (sparse x) * film r x.B.L
def stemSum (x : Plan) (i v r q s : ℕ) :=
  stemFactor i v r q s * film r (dense x) * film r x.E.L

lemma Rows.form (g : Rows x i v r q s) : score (shade r) x .fork=hand x r q s+stem x r q s := by
  simp only [score,seats,links,mix,g.p,g.q₀,g.r₀,g.s₀,closed,zero_mul,add_zero,
    mul_one,blankWing,hand,stem]

lemma Rows.left (g : Rows x i v r q s) :
    Tip (hand x r q s) (-((3*i+v:ℕ):ℤ)) (handSum x i v r q s) := by
  have A := vertex r x.A (singleton g.rpos)
  have B := vertex r x.B (singleton g.qpos)
  have D := vertex r x.D (pair_good g.rpos g.spos)
  have E := vertex r x.E (singleton g.spos)
  have a := x.A.pos
  have b := x.B.pos
  have d := x.D.pos
  have e := x.E.pos
  have t := ((expand A (by omega)).times (expand B (by omega))).times
    (stretch E D (link r s) (by omega) (by omega))
  have w : -(x.A.w:ℤ) + -(x.B.w:ℤ) + (-(x.D.w:ℤ) + -(x.E.w:ℤ)) = -((3*i+v:ℕ):ℤ) := by
    rw [g.a,g.b,g.d,g.e]
    omega
  rw [w] at t
  convert t using 1 <;> try rfl
  simp only [handSum,handFactor,top,sparse,film_add,g.a,g.b,g.d,g.e]
  ac_rfl

lemma Rows.right (g : Rows x i v r q s) :
    Tip (stem x r q s) (-((2*v+i:ℕ):ℤ)) (stemSum x i v r q s) := by
  have B := vertex r x.B (singleton g.qpos)
  have C := vertex r x.C (three_good g.rpos g.qpos g.rpos)
  have E := vertex r x.E (singleton g.spos)
  have b := x.B.pos
  have e := x.E.pos
  have t := (C.times (expand ((link r q).twist B) (by omega))).times (expand E (by omega))
  have w : -(x.C.w:ℤ) + -(x.B.w:ℤ) + -(x.E.w:ℤ) = -((2*v+i:ℕ):ℤ) := by
    rw [g.c,g.b,g.e]
    omega
  rw [w] at t
  convert t using 1 <;> try rfl
  simp only [stemSum,stemFactor,top,dense,film_add,g.b,g.c,g.e]
  ac_rfl

lemma Rows.bottom (g : Rows x i v r r s) :
    Tip (score (shade r) x .fork) (-((3*i+v:ℕ):ℤ)) (handSum x i v r r s) := by
  have C := vertex r x.C (three_good g.rpos g.rpos g.rpos)
  have E := vertex r x.E (singleton g.spos)
  have e := x.E.pos
  have m := C.times (expand E (by omega))
  rw [g.form,stem,closed,zero_mul,add_zero,mul_one]
  apply g.left.plus_right m
  have p := g.opos
  rw [g.c,g.e]
  omega

lemma Rows.leading (g : Rows x i v r q s) (l : v<2*i) :
    Tip (score (shade r) x .fork) (-((3*i+v:ℕ):ℤ)) (handSum x i v r q s) := by
  rw [g.form]
  exact g.left.plus_right g.right (by omega)

lemma Rows.trailing (g : Rows x i v r q s) (l : 2*i<v) :
    Tip (score (shade r) x .fork) (-((2*v+i:ℕ):ℤ)) (stemSum x i v r q s) := by
  rw [g.form]
  exact g.left.plus_left g.right (by omega)

lemma Rows.coupled (g : Rows x i v r q s) (l : 2*i=v) :
    Tip (score (shade r) x .fork) (-((3*i+v:ℕ):ℤ))
      (handSum x i v r q s + stemSum x i v r q s) := by
  rw [g.form]
  have h := g.right
  rw [show 2*v+i=3*i+v by omega] at h
  exact g.left.plus h

lemma Rows.sparseGood (_g : Rows x i v r q s) : TwigTree.good (sparse x) := by
  intro j h
  simp only [sparse,Multiset.mem_add] at h
  rcases h with (a|d)|e
  · exact x.A.good j a
  · exact x.D.good j d
  exact x.E.good j e

lemma Rows.hand_ne (g : Rows x i v r q s) : handFactor i v r q s≠0 :=
  mul_ne_zero (mul_ne_zero (fuel_ne g.rpos _ (singleton g.rpos))
    (fuel_ne g.rpos _ (singleton g.qpos)))
    (mul_ne_zero (fuel_ne g.rpos _ (pair_good g.rpos g.spos))
      (mul_ne_zero (lock_ne g.spos g.ds) (fuel_ne g.rpos _ (singleton g.spos))))

lemma Rows.stem_ne (g : Rows x i v r q s) (p : r≠q) : stemFactor i v r q s≠0 :=
  mul_ne_zero (mul_ne_zero (fuel_ne g.rpos _ (three_good g.rpos g.qpos g.rpos))
    (mul_ne_zero (lock_ne g.qpos p) (fuel_ne g.rpos _ (singleton g.qpos))))
    (fuel_ne g.rpos _ (singleton g.spos))

lemma Duo.hand_ne (h : Duo G H x y i v r q s) :
    handSum x i v r q s ≠ handSum y i v r q s := by
  intro l
  rw [handSum,handSum,← h.few] at l
  have p := mul_left_cancel₀ (mul_ne_zero h.u.hand_ne (film_ne h.u.rpos h.u.sparseGood)) l
  exact h.b (Site.eq h.h.w.b (film_unique h.u.rpos x.B.good y.B.good p))

lemma Duo.stem_ne (h : Duo G H x y i v r q s) (p : r≠q) :
    stemSum x i v r q s ≠ stemSum y i v r q s := by
  intro l
  rw [stemSum,stemSum,← h.many] at l
  have k : TwigTree.good (dense x) := Site.to_good
  have m := mul_left_cancel₀ (mul_ne_zero (h.u.stem_ne p) (film_ne h.u.rpos k)) l
  exact h.e (Site.eq h.h.w.e (film_unique h.u.rpos x.E.good y.E.good m))

lemma Duo.resonance (h : Duo G H x y i v r q s) : r≠q ∧ 2*i=v := by
  have e := read h.h.t h.u.rpos
  by_cases p : r=q
  · subst q
    have t := h.u.bottom
    rw [e] at t
    exact False.elim (h.hand_ne (t.unique h.w.bottom))
  refine ⟨p,?_⟩
  rcases lt_trichotomy v (2*i) with m|m|m
  · have t := h.u.leading m
    rw [e] at t
    exact False.elim (h.hand_ne (t.unique (h.w.leading m)))
  · exact m.symm
  have t := h.u.trailing m
  rw [e] at t
  exact False.elim (h.stem_ne p (t.unique (h.w.trailing m)))

end Hot

end LeafSplit.Atlas.Gleam
end

/- GleamTie -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe Beacon Layers Patch Fork Fork.Scar

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i v r q s : ℕ}

lemma factor_eq (i r s : ℕ) :
    handFactor i (2*i) r s s = -(U^r)*stemFactor i (2*i) r s s := by
  simp only [handFactor,stemFactor,fuel,film_cons,film_empty,show 2*i=i*2 by omega,pow_mul]
  ring

lemma Duo.tied (h : Duo G H x y i v r s s) :
    U^r*film r (sparse x)*(film r x.B.L-film r y.B.L) =
      film r (dense x)*(film r x.E.L-film r y.E.L) := by
  have m := h.resonance.2
  have e := h.u.coupled m
  rw [read h.h.t h.u.rpos] at e
  have a := e.unique (h.w.coupled m)
  have f : handFactor i v r s s=-(U^r)*stemFactor i v r s s := by
    rw [← m]
    exact factor_eq i r s
  simp only [handSum,stemSum,← h.many,← h.few,f] at a
  apply mul_left_cancel₀ (h.u.stem_ne h.u.ds)
  linear_combination -a

lemma film_tip (p : 0< r) {I : Block} (m : TwigTree.good I) : Tip (film r I) 0 1 := by
  simpa only [film,neg_zero,inv_one] using (mark_tip p m).inv one_ne_zero

lemma film_delta {a b : Site} (p : 0< r) (v : Scar a b) :
    Tip (film r a.L-film r b.L) v.order (-v.tag) := by
  have m := film_ne p a.good
  have n := film_ne p b.good
  have e : film r a.L-film r b.L=(0-trend r a b)*film r a.L*film r b.L := by
    have u := (mark_tip p a.good).atOne
    have j := (mark_tip p b.good).atOne
    unfold film trend
    field_simp
    ring
  rw [e]
  simpa only [zero_sub,mul_one] using
    (((Tip.empty _).minus (v.residue p)).mul (film_tip p a.good)).mul (film_tip p b.good)

lemma Duo.lengths (h : Duo G H x y i v r s s) (b : Scar x.B y.B) (e : Scar x.E y.E) :
    r+b.order=e.order := by
  have l := h.u.rpos
  have p := ((Tip.degree (K:=ℚ) r).mul (film_tip l h.u.sparseGood)).times (film_delta l b)
  have k : TwigTree.good (dense x) := Site.to_good
  have t := (film_tip l k).twist (film_delta l e)
  rw [h.tied,one_mul,one_mul] at p
  rw [one_mul] at t
  have g := p.index t (neg_ne_zero.mpr b.nz) (neg_ne_zero.mpr e.nz)
  omega

lemma directedRow (h : Duo G H x y i v r s s)
    (l : (price r-1)*Fork.delta x.A y.A+(price s-1)*Fork.delta x.E y.E=0) :
    (1-U⁻¹)*(price r-price s)*Fork.delta x.E y.E*(1-U)^(i+1) +
      (price r-1)*(price s-U⁻¹)*Fork.delta x.B y.B*(1-U)^(v+1)=0 := by
  have z := h.h.t
  have a := terminals pin_free (pin_ne (K:=ℚ)) z
  rw [ends,ends,h.u.p,h.u.q₀,h.u.s₀,h.w.p,h.w.q₀,h.w.s₀] at a
  have k : (ticket U x.A r-ticket U y.A r)*(1-U) +
      (ticket U x.B s-ticket U y.B s)*(1-U) +
      (ticket U x.E s-ticket U y.E s)*(1-U)=0 := by linear_combination (1-U)*a
  have u := h.u
  have w := h.w
  rw [due (i:=i) u.rpos (fun _ => ⟨z.row.fst.trans (by rw [u.a]),z.col.fst.trans (by rw [w.a])⟩),
    due (i:=v) u.spos (fun _ => ⟨z.row.mid.1.trans (by rw [u.b]),z.col.mid.1.trans (by rw [w.b])⟩),
    due (i:=i) u.spos (fun _ => ⟨z.row.last.trans (by rw [u.e]),z.col.last.trans (by rw [w.e])⟩)] at k
  linear_combination (price r-1)*k - (price r-U⁻¹)*(1-U)^(i+1)*l

lemma conflict (h : Duo G H x y i v r s s)
    (l : (price r-1)*Fork.delta x.A y.A+(price s-1)*Fork.delta x.E y.E=0) : False := by
  let b := Scar.ofNe h.h.w.b h.b
  let e := Scar.ofNe h.h.w.e h.e
  have y₀ := h.lengths b e
  have m := h.u.rpos
  have n := h.u.spos
  have p := h.u.ds
  have d := directedRow h l
  have f : Tip (1-U⁻¹) (-1) (-1) := by
    simpa only [sub_zero,zero_sub,price,pow_one,Nat.cast_one] using
      (Tip.one.down (show (-1:ℤ)<0 by decide)).minus (invprice 1)
  obtain ⟨k,a,rw₁⟩ := diffprice p
  have w := Tip.small (K:=ℚ) (d:=1) (by decide)
  rw [pow_one] at w
  have A := (((f.times rw₁).times e.val).mul (w.pow (i+1)))
  rw [one_pow,mul_one] at A
  have z := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_ne_zero (α:=ℚ))) a) e.nz
  by_cases j : s=1
  · subst s
    rw [show price 1=U⁻¹ by rw [price,pow_one],sub_self,mul_zero,zero_mul,zero_mul,add_zero] at d
    rw [show price 1=U⁻¹ by rw [price,pow_one]] at A
    exact A.ne z d
  have t := (invprice r).minus (Tip.one.down (show -(r:ℤ)<0 by omega))
  rw [sub_zero] at t
  have u := (invprice s).minus ((invprice 1).down (show -(s:ℤ)< -((1:ℕ):ℤ) by omega))
  rw [show price 1=U⁻¹ by rw [price,pow_one],sub_zero] at u
  have B := (((t.times u).times b.val).mul (w.pow (v+1)))
  rw [one_mul,one_mul,one_pow,mul_one] at B
  have k := (annul A B z b.nz d).1
  omega

theorem avoid_end (h : CaseAE G H x y z i) : x.q≠x.s := by
  intro p
  have u := arrange h
  rw [p] at u
  apply conflict u
  have v := h.q.s.frontline
  have a := (h.q.a.moved h.a).2
  have e := (h.q.e.moved h.e).2
  rw [a,e,h.p,← h.b,show Fork.delta x.B x.B=0 by simp [Fork.delta],mul_zero,add_zero] at v
  exact v

end Hot

end LeafSplit.Atlas.Gleam
end
