import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part47

/- GleamSwing -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork.Trade
open Jet Coin Probe Beacon Layers

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K} {m : Mask} {i g : ℕ}

def drag (u c : K) (g : ℕ) := c⁻¹*(Slope.clash u c g-1)

lemma drag_eq (h : OpenAt u c) (p : 0< g) :
    drag u c g = -(c⁻¹-1)^2*u^g*((1-u^g)⁻¹)^2 := by
  have n := h.cz
  have m := h.free _ p
  unfold drag Slope.clash arm
  field_simp
  ring

lemma drag_ne (h : OpenAt u c) (p : 0< g) (z : u≠0) : drag u c g≠0 := by
  rw [drag_eq h p]
  have a : c⁻¹-1≠0 := sub_ne_zero.mpr (fun e => h.co (inv_eq_one.mp e))
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ a)) (pow_ne_zero _ z))
    (pow_ne_zero _ (inv_ne_zero (h.free g p)))

def impact (p : Paint K) (s t j : Site) (g : ℕ) (I : Block) :=
  (activity p s (g ::ₘ 0)-activity p t (g ::ₘ 0))*(tie p g-1)*activity p j I

def liftImpact (u c : K) (s t j : Site) (g : ℕ) (I : Block) :=
  drag u c g * (intens u c s (g ::ₘ 0)-intens u c t (g ::ₘ 0))*intens u c j I

variable {s t j : Site} {I : Block}

lemma impactTip (h : OpenAt u c) (p : 0< g) (r : TwigTree.good I) (v : s.w=t.w) (j : Site) :
    Tip (impact (onset u c) s t j g I) (s.w+j.w:ℕ)
      (c⁻¹*liftImpact u c s t j g I) := by
  have b := h.vertex t (singleton p)
  rw [← v] at b
  have e := ((h.vertex s (singleton p)).minus b).mul ((Slope.join h p).minus Tip.one)
  rw [Nat.cast_add]
  convert e.times (h.vertex j r) using 1 <;> try rfl
  unfold liftImpact drag
  ring

lemma probeTip (h : Panel G H .fork x y) (a : Allowed m x i) (f : OpenAt u c) :
    Tip (board (onset u c) x .fork m-board (onset u c) y .fork m) i
      (c⁻¹*(response u c x .fork m i-response u c y .fork m i)) := by
  have p := (f.probe .fork (h.issue a)).diff.minus (f.probe .fork a).diff
  rw [register h.t f.law (dot_free f.free),sub_sub_sub_cancel_left] at p
  convert p using 1
  ring

lemma liftedNe (p : 0< g) (r : TwigTree.good I) (v : s.w=t.w) (e : s≠t) (j : Site) :
    liftImpact Gauge.U Gauge.c s t j g I ≠ 0 := by
  have u : Gauge.stamp s (g ::ₘ 0) ≠ Gauge.stamp t (g ::ₘ 0) :=
    fun z => e (Site.eq v (Gauge.unique (singleton p) (singleton p) z).1)
  exact mul_ne_zero (mul_ne_zero (drag_ne Gauge.valid p pin_ne) (sub_ne_zero.mpr u))
    (Gauge.neutral j r).atOne

lemma time (h : Panel G H .fork x y) (a : Allowed m x i)
    (p : 0< g) (r : TwigTree.good I) (v : s.w=t.w) (e : s≠t)
    (f : ∀ (K : Type) [Field K] (b : Paint K), board b x .fork m-board b y .fork m=impact b s t j g I)
    (o : OpenAt u c) :
    response u c x .fork m i-response u c y .fork m i =
      assign i (s.w+j.w) (liftImpact u c s t j g I) := by
  have k : i≤ s.w+j.w := by
    by_contra! z
    have l := probeTip h a Gauge.valid
    rw [f] at l
    have w := impactTip Gauge.valid p r v j
    have q := w.unique (l.down (by omega))
    exact mul_ne_zero (inv_ne_zero Gauge.valid.cz) (liftedNe p r v e j) q
  have l := probeTip h a o
  rw [f] at l
  have w := impactTip o p r v j
  apply mul_left_cancel₀ (inv_ne_zero o.cz)
  rcases eq_or_lt_of_le k with z|z
  · rw [z,assign_eq]
    rw [z] at l
    exact l.unique w
  rw [assign_ne z.ne.symm,mul_zero]
  exact l.unique (w.down (by omega))

def centerMask : Mask := ⟨false,true,false,true,false⟩
def elbowMask : Mask := ⟨false,true,true,false,false⟩

variable (h : Trade G H x y)
include h

lemma centerBoard (b : Paint K) (f : x.C=y.C) :
    board b x .fork centerMask-board b y .fork centerMask =
      impact b x.A x.E x.C x.p (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) := by
  simp only [board,centerMask,colors,seats,links,rest,hold,Bool.false_eq_true,ite_false,
    ite_true,← h.h.j.p,← h.h.j.q,← h.h.j.r,← h.h.j.s,← h.a,← h.e,← f,← h.p,mix,wing,impact]
  ring

lemma elbowBoard (b : Paint K) (f : x.D=y.D) :
    board b x .fork elbowMask-board b y .fork elbowMask =
      impact b x.E x.A x.D x.p (x.r ::ₘ x.p ::ₘ 0) := by
  simp only [board,elbowMask,colors,seats,links,rest,hold,Bool.false_eq_true,ite_false,
    ite_true,← h.h.j.p,← h.h.j.q,← h.h.j.r,← h.h.j.s,← h.a,← h.e,← f,← h.p,mix,wing,impact]
  ring

lemma centerRead (f : x.C=y.C) (d : x.D.w=x.B.w) (o : OpenAt u c) :
    intens u c x.B (x.q ::ₘ 0) - intens u c y.B (x.q ::ₘ 0) +
      (intens u c x.D (x.r ::ₘ x.p ::ₘ 0) - intens u c y.D (x.r ::ₘ x.p ::ₘ 0)) =
      assign x.B.w (x.A.w+x.C.w)
        (liftImpact u c x.A x.E x.C x.p (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)) := by
  have a : Allowed centerMask x x.B.w := by
    exact ⟨by simp [centerMask],fun _ => le_rfl,by simp [centerMask],fun _ => d.ge,by simp [centerMask]⟩
  have k := time h.h a x.hp (three_good x.hp x.hq x.hr) h.w h.ae
    (j:=x.C) (fun _ _ p => h.centerBoard p f) o
  simp only [response,mass,watch,Coin.listen,centerMask,Coin.weights,shades,seats,
    ← h.h.w.b,← h.h.w.d,d,assign_eq,Bool.false_eq_true,ite_false,ite_true,
    zero_add,add_zero,← h.h.j.q,← h.h.j.r,← h.h.j.s,← h.p] at k
  rw [← add_sub_add_comm]
  exact k

lemma elbowRead (f : x.D=y.D) (l : x.C.w=x.B.w) (o : OpenAt u c) :
    intens u c x.B (x.q ::ₘ 0) - intens u c y.B (x.q ::ₘ 0) +
      (intens u c x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) - intens u c y.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)) =
      assign x.B.w (x.E.w+x.D.w)
        (liftImpact u c x.E x.A x.D x.p (x.r ::ₘ x.p ::ₘ 0)) := by
  have a : Allowed elbowMask x x.B.w := by
    exact ⟨by simp [elbowMask],fun _ => le_rfl,fun _ => l.ge,by simp [elbowMask],by simp [elbowMask]⟩
  have k := time h.h a x.hp (pair_good x.hr x.hp) h.w.symm (Ne.symm h.ae)
    (j:=x.D) (fun _ _ p => h.elbowBoard p f) o
  simp only [response,mass,watch,Coin.listen,elbowMask,Coin.weights,shades,seats,
    ← h.h.w.b,← h.h.w.c,l,assign_eq,Bool.false_eq_true,ite_false,ite_true,
    zero_add,add_zero,← h.h.j.p,← h.h.j.q,← h.h.j.r] at k
  rw [← add_sub_add_comm]
  exact k

end Fork.Trade

end LeafSplit.Atlas.Gleam
end

/- GleamSlim -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork.Trade
open Jet Coin Probe Beacon Layers

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {s t : Site} {g : ℕ} {I : Block}

def shock (g : ℕ) := -(U^g)*((1-U^g)⁻¹)^2

lemma shock_tip (p : 0< g) : Tip (shock g) g (-1) := by
  have m := (Tip.small (K:=ℚ) p).inv one_ne_zero
  rw [neg_zero,inv_one] at m
  have f := (Tip.empty (g:ℤ)).minus (Tip.degree (K:=ℚ) g)
  simpa only [shock,zero_sub,one_pow,mul_one] using f.mul (m.pow 2)

lemma shockAt (p : 0< g) : Tip (drag V (near 0) g) (-2) (shock g) := by
  have e : Tip (near 0) 1 1 := by simpa only [near,map_zero,zero_add] using pin_tip Base
  have m := (e.inv one_ne_zero).minus (Tip.one.down (show (-1:ℤ)<0 by decide))
  rw [inv_one,sub_zero] at m
  have d := (Tip.empty (-2)).minus (m.times m)
  have a := ((Tip.along U).pow g)
  have u := (Tip.one.minus a).inv (pin_free _ p)
  rw [neg_zero] at u
  rw [drag_eq (valid 0) p]
  simpa only [shock,sq,zero_sub,one_mul,neg_one_mul,neg_mul] using (d.mul a).mul (u.mul u)

lemma impactAt (s t j : Site) (p : 0< g) (u : TwigTree.good I) :
    Tip (liftImpact V (near 0) s t j g I) (-1+(I.card:ℤ))
      (shock g*(head s (g ::ₘ 0)-head t (g ::ₘ 0))*head j I) :=
  ((shockAt p).times ((leaf_tip s p).minus (leaf_tip t p))).times (tip0 j u)

lemma headScar (q : Scar s t) (p : 0< g) :
    Tip (head s (g ::ₘ 0)-head t (g ::ₘ 0)) ((q.order:ℤ)-g) (-q.tag) := by
  simp only [head,road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,mul_one,← sub_mul]
  simpa only [sub_eq_add_neg,mul_neg_one,delta,Dial.base,U,Dial.U] using q.val.times (factor_tip p)

variable (h : Trade G H x y)
include h

lemma residual (c : x.C.w=x.B.w) (d : x.D.w=x.B.w) : False := by
  have v : Coupled x y := by intro K k F; rw [← h.a,← h.e,← h.h.j.p,← h.h.j.s,h.p,mul_comm]
  have m := v.listenB (valid 0) h.h.t h.h.w (c.trans d.symm) x.B.w le_rfl d.ge
  simp only [← h.h.j.p,← h.h.j.q,← h.h.j.r,← h.h.j.s,d,assign_eq] at m
  have f (b c d : Site) := (leaf_tip b x.hq).plus_right
    ((three_tip c x.hp x.hq x.hr).plus_left (pair_tip d x.hr x.hs) (by decide)) (by decide)
  have k := f x.B x.C x.D
  unfold current at k
  rw [m] at k
  exact h.b (Site.eq h.h.w.b
    (head_eq (singleton x.hq) (k.unique (f y.B y.C y.D))))

lemma centerLow (f : x.C=y.C) (d : x.D.w=x.B.w) : False := by
  have v := h.centerRead f d (valid 0)
  have m := ((leaf_tip x.B x.hq).minus (leaf_tip y.B x.hq)).plus_right
    ((pair_tip x.D x.hr x.hp).minus (pair_tip y.D x.hr x.hp)) (by decide)
  unfold current at m
  rw [v] at m
  have z : head x.B (x.q ::ₘ 0)-head y.B (x.q ::ₘ 0)=0 := by
    by_cases k : x.A.w+x.C.w=x.B.w
    · rw [k,assign_eq] at m
      exact m.unique ((impactAt x.A x.E x.C x.hp
        (three_good x.hp x.hq x.hr)).down (by simp))
    rw [assign_ne k] at m
    exact m.unique (Tip.empty _)
  exact h.b (Site.eq h.h.w.b (head_eq (singleton x.hq) (sub_eq_zero.mp z)))

lemma elbowLow (f : x.D=y.D) (c : x.C.w=x.B.w) (b : Scar x.B y.B) (e : Scar x.E x.A) :
    x.E.w+x.D.w=x.B.w ∧ b.order<e.order := by
  have v := h.elbowRead f c (valid 0)
  have m := ((leaf_tip x.B x.hq).minus (leaf_tip y.B x.hq)).plus_right
    ((three_tip x.C x.hp x.hq x.hr).minus (three_tip y.C x.hp x.hq x.hr)) (by decide)
  unfold current at m
  rw [v] at m
  by_cases k : x.E.w+x.D.w=x.B.w
  · rw [k,assign_eq] at m
    have u := impactAt x.E x.A x.D x.hp (pair_good x.hr x.hp)
    have p := m.unique u
    have g := headScar b x.hq
    rw [p] at g
    have q := ((shock_tip x.hp).times (headScar e x.hp)).times
      (head_tip x.D (pair_good x.hr x.hp))
    have j := g.index q (neg_ne_zero.mpr b.nz) (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr e.nz)) (by simp))
    rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_zero,h.q] at j
    have := x.hp
    have := x.hr
    exact ⟨k,by omega⟩
  rw [assign_ne k] at m
  exact False.elim (h.b (Site.eq h.h.w.b (head_eq (singleton x.hq)
    (sub_eq_zero.mp (m.unique (Tip.empty _))))))

end Fork.Trade

end LeafSplit.Atlas.Gleam
end

/- GleamBandage -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork.Trade
open Jet Coin Gauge

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {s t : Site} {g : ℕ} {I J : Block}

local instance : CharZero Base := ⟨by
  intro a w r
  apply Nat.cast_injective (R:=ℚ)
  apply dot_injective
  rw [map_natCast,map_natCast]
  exact r⟩

lemma stampStart (m : TwigTree.good I) (v : Scar s t) :
    ∃ f : Base, f≠0 ∧ Tip (stamp s I-stamp t I) v.order f := by
  have e : First t.L s.L v.order := ⟨Ne.symm v.first.diff,fun _ h => (v.first.prev _ h).symm⟩
  have q := (first_arm t.good s.good e).mul (edge_tip m)
  rw [mul_one] at q
  rw [stamp_eq,stamp_eq,← sub_mul]
  exact ⟨_,mul_ne_zero e.coef (sub_ne_zero.mpr pin_one),q⟩

set_option maxHeartbeats 1150000 in
lemma stampLimit (s t : Site) (m : TwigTree.good I) (n : TwigTree.good J)
    (d : I.count g≠J.count g) :
    ∃ j : ℕ, j≤g ∧ ∃ f : Base, f≠0 ∧ Tip (stamp s I-stamp t J) j f := by
  obtain ⟨j,v⟩ := first_of_ne (show J≠I from fun e => d (by rw [e]))
  have l : j≤g := by
    by_contra! e
    exact d (v.prev g e).symm
  have c₀ : 1-Gauge.b⁻¹≠0 := (free_inv pin_free).one
  have q := (first_edge n m v).mul (arm_tip t.good)
  rw [mul_one] at q
  have k := mul_ne_zero (v.coef (K:=Base)) c₀
  rw [stamp_eq,stamp_eq]
  by_cases e : t.L=s.L
  · rw [← e,← mul_sub,mul_comm]
    exact ⟨j,l,_,k,q⟩
  obtain ⟨i,f⟩ := first_of_ne e
  have p := (first_arm t.good s.good f).mul (edge_tip m)
  rw [mul_one] at p
  have h := mul_ne_zero (f.coef (K:=Base)) (sub_ne_zero.mpr pin_one)
  rw [show Jet.ratio c 1 U s.L * Jet.ratio 1 c⁻¹ U I -
      Jet.ratio c 1 U t.L * Jet.ratio 1 c⁻¹ U J =
      (Jet.ratio c 1 U s.L - Jet.ratio c 1 U t.L)*Jet.ratio 1 c⁻¹ U I +
      (Jet.ratio 1 c⁻¹ U I - Jet.ratio 1 c⁻¹ U J)*Jet.ratio c 1 U t.L by ring]
  rcases lt_trichotomy i j with y|y|y
  · exact ⟨i,by omega,_,h,p.plus_right q (by omega)⟩
  · subst i
    refine ⟨j,l,_,?_,p.plus q⟩
    intro r
    apply v.diff
    apply Eq.symm
    apply separate (t.L.count j) (s.L.count j)
    linear_combination r
  exact ⟨j,l,_,k,p.plus_left q (by omega)⟩


lemma dragStart (z : 0< g) : ∃ f, Tip (drag U c g) g f := by
  have m := (Tip.small (K:=Base) z).inv one_ne_zero
  rw [neg_zero,inv_one] at m
  have u := invtip.minus Tip.one
  have p := (Tip.empty 0).minus (u.pow 2)
  rw [zero_sub,zero_sub] at p
  rw [drag_eq Gauge.valid z]
  exact ⟨_,(p.twist (Tip.degree g)).mul (m.pow 2)⟩

lemma rearrange {a b x y f : R} (e : a*b=x*y) (v : a-x+(b-y)=f) :
    (a-x)*(a-y)=f*a := by
  linear_combination a*v-e

variable (h : Trade G H x y)
include h

lemma equalBags (f : x.D=y.D) : x.B.L+x.C.L=y.B.L+y.C.L := by
  have e := h.h.t.arms
  simp only [Plan.arms,← h.a,← h.e,← f] at e
  apply add_right_cancel (show x.B.L+x.C.L+(x.D.L+x.A.L+x.E.L) =
      y.B.L+y.C.L+(x.D.L+x.A.L+x.E.L) from ?_)
  exact Eq.trans (by ac_rfl) (e.trans (by ac_rfl))

set_option maxHeartbeats 1500000 in
lemma elbowHigh (f : x.D=y.D) (l : x.C.w=x.B.w) : False := by
  let i := Scar.ofNe h.h.w.b h.b
  let j := Scar.ofNe h.w.symm (Ne.symm h.ae)
  obtain ⟨k,r⟩ := h.elbowLow f l i j
  have m := h.elbowRead f l Gauge.valid
  rw [k,assign_eq] at m
  have g := pair_prod (x.q ::ₘ 0) (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) (h.equalBags f)
  have p := rearrange g m
  have A := Probe.singleton x.hp
  have B := Probe.singleton x.hq
  have C := Probe.three_good x.hp x.hq x.hr
  have D := Probe.pair_good x.hr x.hp
  have n : Multiset.count x.p (x.q ::ₘ 0) ≠
      Multiset.count x.p (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) := by
    simp only [Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> omega
  obtain ⟨a,v,t⟩ := stampStart B i
  obtain ⟨b,w,z⟩ := stampStart A j
  obtain ⟨d,hp,c,o,q⟩ := stampLimit x.B y.C B C n
  obtain ⟨u,et⟩ := dragStart x.hp
  have yr := ((et.times z).mul (neutral x.D D)).mul (neutral x.B B)
  have xr := t.times q
  rw [p] at xr
  exact mul_ne_zero v o (xr.unique (yr.down (by omega)))

theorem impossible : False := by
  rcases h.kind with ⟨c,d⟩|⟨c,d⟩|⟨d,c⟩
  · exact h.residual c d
  · exact h.centerLow c d
  exact h.elbowHigh d c

end Fork.Trade

end LeafSplit.Atlas.Gleam
end
