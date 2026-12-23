import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part56
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part12
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part20

/- GleamRingMark -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan} {a : Site} {i : ℕ}

def Port (y z : Plan) :=
  (y.B.w=2 ∧ y.E.w=1 ∧ y.q=1 ∧ (z=y ∨ z=y.reverse)) ∨
  (y.B.w=1 ∧ y.E.w=2 ∧ y.D.w=2 ∧ y.s=1 ∧ (z=splitEnd y ∨ z=(splitEnd y).reverse))

lemma Pairs.port (v : Pairs y z a i) (g : i=1) : Port y z := by
  rcases v with ⟨k,l,rfl,_,rfl⟩|⟨k,l,r,rfl,_,rfl⟩
  · exact Or.inl ⟨k,l,g,Or.inl rfl⟩
  exact Or.inr ⟨k,l,r,g,Or.inl rfl⟩

lemma Port.flip (v : Port y z) : Port y z.reverse := by
  rcases v with ⟨k,l,g,rfl|rfl⟩|⟨k,l,r,g,rfl|rfl⟩
  · exact Or.inl ⟨k,l,g,Or.inr rfl⟩
  · exact Or.inl ⟨k,l,g,Or.inl rfl⟩
  · exact Or.inr ⟨k,l,r,g,Or.inr rfl⟩
  exact Or.inr ⟨k,l,r,g,Or.inl rfl⟩

open Plot in
lemma Port.negative (h : BasePair x y) (v : Port y z) (f : ℕ → ℤ) (g : ∀ j, 0 ≤ f j)
    (N : ℕ) :
    -f (z.A.size+z.p) - f (z.E.size+z.s) ≤ Plot.trace (pay 2 f) N y.total (y.limbs .fork) := by
  have a := h.u
  have d := h.d
  have w := h.w
  simp only [Plot.trace,Plan.limbs,Multiset.map_cons,Multiset.sum_cons,Multiset.map_zero,
    Multiset.sum_zero,add_zero]
  have p : 2+y.A.w < y.total := by
    have b := y.B.pos
    have l := y.E.pos
    unfold Plan.total
    omega
  rw [second_twig _ _ _ _ _ a p]
  rcases v with ⟨b,l,_,o⟩|⟨b,l,r,_,o⟩
  · rw [twig_row _ _ _ _ _ _ b.ge (by unfold Plan.total; omega),b,assign_eq,
      second_twig _ _ _ _ _ l (by unfold Plan.total; omega),
      second_joint _ _ _ _ _ _ _ l (by unfold Plan.total; omega)]
    have i := g y.B.size
    have j := g (y.E.size+y.s+y.D.size)
    rcases o with rfl|rfl <;> simp only [Plan.reverse,assign] <;> split_ifs <;> omega
  rw [second_twig _ _ _ _ _ b (by unfold Plan.total; omega),
    twig_row _ _ _ _ _ _ l.ge (by unfold Plan.total; omega),l,assign_eq,
    twin_row _ _ _ _ _ _ _ _ (by omega) (by unfold Plan.total; omega)]
  have i := g y.E.size
  rcases o with rfl|rfl <;> simp only [Plan.reverse,splitEnd] <;> omega

lemma marked (t : Contest G H .path .fork x y) (h : BasePair x y)
    (v : Port y z) (m : Move x z) : x.B.w=1 ∧ x.B.size=x.s-z.p := by
  obtain ⟨p,q⟩ := m.starts
  obtain ⟨a,b,c,d,_,_⟩ := m.data
  have b0 := m.start_diff
  have d0 := short_size t.row
  let f (i : ℕ) : ℤ := if i=x.E.size+x.s then 1 else 0
  have e := Plot.invariant (pay (1+1) f) t
  rw [second_trace f h.a h.e,t.total] at e
  have w := v.negative h f (by intro j; unfold f; split <;> norm_num) (x.body+x.span)
  rw [← e] at w
  simp only [f,hit,assign] at w
  split_ifs at w <;> omega

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamDuoHeavy -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan}

lemma center_empty (t : Contest G H .path .fork x y) (w : y.C.w=1) :
    y.C.L = 0 := by
  have c := t.col.mid.2.1
  apply Multiset.card_eq_zero.mp
  change y.C.m = 0
  omega

lemma Move.left_union (m : Move x z) : x.A.L+x.E.L = z.A.L+z.E.L := by
  obtain ⟨_,_,_,_,p,q⟩ := m.data
  rw [p,q,add_comm]

lemma absent_twins (t : Contest G H .path .fork x y) (h : BasePair x y)
    (m : Move x z) (b : x.B.w=1) (d : x.D.w=2) (w : y.D.w=2) (u : y.B.w=1) (e : y.E.w=2)
    (o : z=splitEnd y ∨ z=(splitEnd y).reverse) : False := by
  obtain ⟨g,p,q,f,_,_⟩ := m.data
  have v : x.A.L+x.E.L=y.A.L+y.B.L ∧ x.p ≠ y.p ∧ x.p ≠ y.q := by
    have c := m.left_union
    rcases o with rfl|rfl
    · exact ⟨c,f,fun r => p.ne (r.trans g.symm)⟩
    rw [c]
    exact ⟨add_comm _ _,fun r => p.ne (r.trans g.symm),f⟩
  obtain ⟨a,i,j⟩ := v
  have k := congrArg (Multiset.count x.p) a
  have l := congrArg (Multiset.count x.p) (t.rows 1)
  simp only [rowBag,Plan.contacts,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,selectAt,Knot.all,h.a,b,h.c,d,h.e,h.u,u,h.w,w,e,
    assign_eq,assign_ne (show (2:ℕ)≠1 by decide),add_zero,center_empty t h.w,
    Multiset.count_add,Multiset.count_cons,Multiset.count_zero,
    i,j,p.ne,ite_true,ite_false] at k l
  split_ifs at l <;> omega

lemma extra_gap (t : Contest G H .path .fork x y) (h : BasePair x y)
    (m : Move x z) (b : x.B.w=1) (d : x.D.w=2) (w : y.D.w=2) (u : y.B.w=2) (e : y.E.w=1)
    (yq : y.q=1) (o : z=y ∨ z=y.reverse) :
    x.q=z.p ∧ x.p=1 := by
  obtain ⟨g,p,q,f,_,_⟩ := m.data
  have v : x.A.L+x.E.L=y.A.L+y.E.L ∧ x.p ≠ y.p ∧ x.p ≠ y.s ∧
      y.p+y.s=z.p+x.s := by
    have c := m.left_union
    rcases o with rfl|rfl
    · exact ⟨c,f,fun r => p.ne (r.trans g.symm),by rw [g]⟩
    rw [c]
    refine ⟨add_comm _ _,fun r => p.ne (r.trans g.symm),f,?_⟩
    change x.s=y.p at g
    change y.p+y.s=y.s+x.s
    omega
  obtain ⟨a,i,j,s⟩ := v
  have k := congrArg (Multiset.count x.p) a
  have l := congrArg (Multiset.count x.p) (t.rows 1)
  have z := congrArg (Multiset.count x.p) t.gaps
  simp only [rowBag,Plan.contacts,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,selectAt,Knot.all,h.a,b,h.c,d,h.e,h.u,u,h.w,w,e,
    assign_eq,assign_ne (show (2:ℕ)≠1 by decide),add_zero,center_empty t h.w,
    Plan.gaps,Counts.quad,Multiset.count_add,Multiset.count_cons,Multiset.count_zero,
    i,j,p.ne,ite_true,ite_false] at k l z
  have u : x.p = x.r ∧ x.p=y.q ∧ x.p=y.r := by
    split_ifs at z l <;> omega
  have c := t.span
  unfold Plan.span at c
  omega

lemma two (t : Contest G H .path .fork x y) (h : BasePair x y)
    (m : Move x z) (v : Port y z) (b : x.B.w=1) (w : y.D.w=2) :
    y.B.w=2 ∧ x.q=z.p ∧ (x.p=1 ∨ z.p=1) := by
  have d : x.D.w=2 := by have := h.mode; omega
  rcases v with ⟨u,e,s,o⟩|⟨u,e,_,_,o⟩
  · obtain ⟨a,c⟩ := extra_gap t h m b d w u e s o
    exact ⟨u,a,Or.inl c⟩
  exact (absent_twins t h m b d w u e o).elim

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamFlow -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Jet Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

/-- The terms beyond the first interior cut have no low coefficients. -/
def Silent {K : Type} [Field K] (x : Plan) (A : PowerSeries K) :=
  ∀ {i : ℕ}, i < x.s → i < x.p+x.q → PowerSeries.coeff i A = 0

def Flow (x y : Plan) :=
  ∀ {K : Type} [Field K] {v : K}, Spin.Free v → v ≠ 0 →
    ∃ A B : PowerSeries K, Silent x A ∧ Silent y B ∧
      toll v 0 x.p x.A.L + toll v 0 x.s x.E.L + toll v x.p x.q (x.A.L+x.B.L) + A =
      toll v 0 y.p y.A.L + toll v 0 y.s y.E.L + toll v y.p y.q (y.A.L+y.B.L) + B

lemma Flow.turn (z : Flow x y) : Flow y x := by
  intro K _ v f h
  obtain ⟨A,B,a,b,r⟩ := z f h
  exact ⟨B,A,b,a,r.symm⟩

lemma out_short (t : Contest G H .path .fork x y) (q : y.q=1) :
    Flow x y := by
  intro K _ v f h
  let B :=
    toll v (y.q+y.r+y.s) y.p (y.B.L+y.C.L+y.D.L+y.E.L) +
    toll v (y.p+y.q+y.r) y.s (y.A.L+y.B.L+y.C.L+y.D.L) +
    toll v y.s y.r (y.E.L+y.D.L) + toll v (y.p+y.q) y.r (y.A.L+y.B.L+y.C.L)
  refine ⟨rest v x,B,fun a b => rest_low a b,?_,?_⟩
  · intro i u m
    simp (disch := omega) only [B,map_add,Beacon.low,add_zero]
  have r := Beacon.flux f h t
  rw [trunk,Beacon.expand] at r
  dsimp only at r
  unfold B
  simp only [q,no_toll] at r ⊢
  linear_combination r

lemma out_long (t : Contest G H .path .fork x y) (q : y.q=1) :
    Flow x y.reverse := by
  intro K _ v f h
  let B :=
    toll v (y.q+y.r+y.s) y.p (y.B.L+y.C.L+y.D.L+y.E.L) +
    toll v (y.p+y.q+y.r) y.s (y.A.L+y.B.L+y.C.L+y.D.L) +
    toll v (y.p+y.q) y.r (y.A.L+y.B.L+y.C.L)
  refine ⟨rest v x,B,fun a b => rest_low a b,?_,?_⟩
  · intro i u m
    change i < y.p at u
    change i < y.s+y.r at m
    simp (disch := omega) only [B,map_add,Beacon.low,add_zero]
  have r := Beacon.flux f h t
  rw [trunk,Beacon.expand] at r
  dsimp only at r
  unfold B
  simp only [Plan.reverse,q,no_toll] at r ⊢
  linear_combination r

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamSpecialDrift -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Jet Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {K : Type} [Field K] {v : K} {Q : Block}
namespace Flow
lemma moved (t : Flow x y) (u : Shift x y Q)
    (f : Spin.Free v) (z : v ≠ 0) :
    ∃ A B : PowerSeries K, Silent x A ∧ Silent y B ∧
    Avenue.offset v Q x.s (x.s-x.p) y.p (x.p-y.p) +
        toll v y.p (y.s-y.p) y.A.L +
        toll v x.p x.q (x.A.L+x.B.L) + A =
    Avenue.offset v Q x.s y.p (x.s-x.p) (x.p-y.p) +
        toll v x.p (x.s-x.p) x.A.L +
        toll v y.p y.q (y.A.L+y.B.L) + B := by
  have a := u.order
  have c := u.far
  have d := u.big
  obtain ⟨A,B,a1,b1,e⟩ := t f z
  unfold Silent at a1 b1
  refine ⟨A,B,a1,b1,?_⟩
  rw [← u.cross,u.mirror,← c] at e
  have p := terminal_diff (i:=x.s-x.p) (g:=x.s) f z (by omega) x.hp (by omega) Q
  have q := terminal_diff (i:=y.s-y.p) (g:=x.s) f z (by omega) y.hp (by omega) Q
  rw [← u.old] at p
  rw [← u.fresh] at q
  have r := hinge_swap (i:=x.s-x.p) (h:=y.p) (b:=x.p-y.p) (j:=y.s-y.p) (d:=x.p)
    v Q x.s (by omega) (by omega)
  linear_combination e - p + q - r


lemma settles (t : Flow x y) (u : Shift x y Q) :
    x.s = x.p+y.p := by
  have ax := x.hp
  have ay := y.hp
  have qx := x.hq
  have qy := y.hq
  have a := u.order
  have c := u.far
  have d := u.big
  obtain ⟨A,B,a1,b1,e⟩ := moved t u free2 (by norm_num)
  unfold Silent at a1 b1
  have p : 0 < x.p-y.p := by omega
  rcases lt_trichotomy (x.s-x.p) y.p with g|g|g
  · have v := congrArg (PowerSeries.coeff (x.s-x.p)) e
    rw [map_add,map_add,map_add,map_add,map_add,map_add,
      offset_at _ u.good _ _ ay p] at v
    simp (disch := omega) only [offset_low,Beacon.low,a1,b1,add_zero] at v
    exact (inv_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))
      (steps_ne free2 u.good)) v).elim
  · omega
  · have v := congrArg (PowerSeries.coeff y.p) e
    rw [map_add,map_add,map_add,map_add,map_add,map_add,
      offset_at _ u.good _ _ (show 0 < x.s-x.p by omega) p,Beacon.first y.A.good,
      Beacon.first (Site.to_good (s:=y.A) (z:=y.B))] at v
    simp (disch := omega) only [offset_low,Beacon.low,a1,b1,add_zero,zero_add] at v
    have low := fare_below u.good (show 0 < y.s-y.p by omega)
      (show y.p+(y.s-y.p) = x.s by omega)
    rw [← u.fresh] at low
    have z := fare_nonneg (Site.to_good (s:=y.A) (z:=y.B)) y.p y.q
    linarith


lemma reduced (t : Flow x y) (u : Shift x y Q)
    {v : K} (f : Spin.Free v) (z : v ≠ 0) :
    ∃ A B : PowerSeries K, Silent x A ∧ Silent y B ∧
    toll v y.p x.p y.A.L + toll v x.p x.q (x.A.L+x.B.L) + A =
    toll v x.p y.p x.A.L + toll v y.p y.q (y.A.L+y.B.L) + B := by
  have a := settles t u
  have b := u.far
  obtain ⟨A,B,a1,b1,e⟩ := moved t u f z
  unfold Silent at a1 b1
  refine ⟨A,B,a1,b1,?_⟩
  rw [show x.s-x.p = y.p by omega,show y.s-y.p = x.p by omega] at e
  linear_combination e

lemma slipped (t : Flow x y) (u : Shift x y Q) :
    y.q = x.p ∧ Short y.B.L := by
  have a := x.hq
  have b := y.hq
  have c := y.hp
  have d := u.big
  have e := u.order
  have f := u.far
  obtain ⟨A,B,a1,b1,r0⟩ := reduced t u pin_free (pin_ne (K:=ℚ))
  unfold Silent at a1 b1
  have r := congrArg (PowerSeries.coeff y.p) r0
  rw [map_add,map_add,map_add,map_add,Beacon.first y.A.good,
    Beacon.first (Site.to_good (s:=y.A) (z:=y.B))] at r
  simp (disch := omega) only [Beacon.low,a1,b1,zero_add,add_zero] at r
  have m := fade x.hp y.hq y.A.good y.B.good r
  exact ⟨m.1.symm,m.2 (by omega)⟩

lemma slipped_more (t : Flow x y) (u : Shift x y Q) :
    x.q = y.p ∧ (1 < y.p → Short x.B.L) := by
  obtain ⟨r,k⟩ := slipped t u
  have a := x.hq
  have c := y.hp
  have d := u.big
  have f := u.far
  obtain ⟨A,B,a1,b1,e⟩ := reduced t u pin_free (pin_ne (K:=ℚ))
  unfold Silent at a1 b1
  have g : toll (pin ℚ) y.p y.q (y.A.L+y.B.L) = toll (pin ℚ) y.p x.p y.A.L := by
    simp only [toll,r,steps_add,k.steps_eq,mul_one]
  rw [g] at e
  have v := congrArg (PowerSeries.coeff x.p) e
  rw [map_add,map_add,map_add,map_add,Beacon.first x.A.good,
    Beacon.first (Site.to_good (s:=x.A) (z:=x.B)),
    a1 d (by omega),b1 (by omega) (by omega)] at v
  have m := fade y.hp x.hq x.A.good x.B.good (d:=x.p) (by linear_combination -v)
  exact ⟨m.1.symm,m.2⟩

end Flow

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamDuoLight -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan}

lemma travel (m : Move x z) (f : Flow x z) :
    x.s=x.p+z.p ∧ x.q=z.p ∧ (1 < z.p → Short x.B.L) := by
  rcases m with ⟨L,g⟩|⟨L,g⟩
  · exact ⟨f.settles g,f.slipped_more g⟩
  have a := Flow.settles (Flow.turn f) g
  have b := g.far
  have h := Flow.slipped (Flow.turn f) g
  exact ⟨by omega,h.1,fun _ => h.2⟩

lemma one_side (t : Contest G H .path .fork x y) (h : BasePair x y)
    (m : Move x z) (v : Port y z) (b : x.B.w=1) (w : y.D.w=1) :
    y.B.w=2 ∧ x.q=z.p ∧ (x.p=1 ∨ z.p=1) := by
  rcases v with ⟨u,e,q,o⟩|⟨_,_,r,_,_⟩
  · have f : Flow x z := by
      rcases o with rfl|rfl
      · exact out_short t q
      exact out_long t q
    obtain ⟨g,p,j⟩ := travel m f
    have a := (marked t h (Or.inl ⟨u,e,q,o⟩) m).2
    refine ⟨u,p,?_⟩
    rcases eq_or_lt_of_le (show 1 ≤ z.p from z.hp) with l|l
    · exact Or.inr l.symm
    have e : x.B.size=1 := (j l).size.trans (t.row.mid.1.trans b)
    exact Or.inl (by omega)
  omega

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamTunnel -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

def shore (u : Base) (d : ℕ) (L : Block) (v : Site) (g : ℕ) :=
  toll u 0 g v.L + toll u (d-g) g (L-v.L)

def outside (u : Base) (x : Plan) :=
  shore u x.span x.arms x.A x.p + shore u x.span x.arms x.E x.s

def tunnel (u : Base) (x : Plan) :=
  toll u x.s x.r (x.E.L+x.D.L) + toll u (x.p+x.q) x.r (x.A.L+x.B.L+x.C.L)

lemma outside_eq (x : Plan) (u : Base) :
    outside u x =
      toll u 0 x.p x.A.L + toll u (x.q+x.r+x.s) x.p (x.B.L+x.C.L+x.D.L+x.E.L) +
      (toll u 0 x.s x.E.L + toll u (x.p+x.q+x.r) x.s (x.A.L+x.B.L+x.C.L+x.D.L)) := by
  have a : x.arms=(x.B.L+x.C.L+x.D.L+x.E.L)+x.A.L := by unfold Plan.arms; ac_rfl
  have p : x.arms-x.A.L=x.B.L+x.C.L+x.D.L+x.E.L := by
    rw [a,Multiset.add_sub_cancel_right]
  have q : x.arms-x.E.L=x.A.L+x.B.L+x.C.L+x.D.L := Multiset.add_sub_cancel_right
  rw [outside,shore,shore,p,q,show x.span-x.p=x.q+x.r+x.s by unfold Plan.span; omega,
    show x.span-x.s=x.p+x.q+x.r by unfold Plan.span; omega]

lemma channels (t : Contest G H .path .fork x y) {u : Base}
    (f : Spin.Free u) (z : u≠0) (q : y.q=1) :
    outside u x + inside u x = outside u y + tunnel u y := by
  have a := Beacon.flux f z t
  rw [Beacon.expand,Beacon.expand] at a
  dsimp only at a
  rw [q,no_toll,no_toll] at a
  rw [outside_eq,outside_eq,inside,tunnel,q]
  linear_combination a

lemma chasing (t : Contest G H .path .fork x y) (h : Full x y)
    (f : Front x.p x.q x.r x.s x.B x.D y) :
    chase U x.E x.D x.s x.r = chase U y.E y.D y.s y.r := by
  have j := h.aligned t f
  have e : outside U x=outside U y := by
    rw [outside,outside,t.span,t.arms]
    exact h.matchEnds.twice _
  have m := channels t (u:=U) pin_free pin_ne h.q
  rw [inside,j.q,h.q,no_toll,no_toll,zero_add,zero_add,e] at m
  have k := congrArg (PowerSeries.coeff y.s) (add_left_cancel m)
  have r : y.s<y.p+y.q := by rw [← f.half]; exact f.above
  rw [tunnel,j.s,j.r,j.p,← h.q,map_add,map_add,Beacon.low r,Beacon.low r,add_zero,add_zero,
    Beacon.first Site.to_good,Beacon.first Site.to_good] at k
  have card : (x.E.L+x.D.L).card=(y.E.L+y.D.L).card := by
    rw [Multiset.card_add,Multiset.card_add]
    change x.E.m+x.D.m=y.E.m+y.D.m
    rw [t.row.last,t.col.last,t.row.mid.2.2,t.col.mid.2.2,h.e,h.z,h.thin.d,h.thin.f]
  have l := (Ridge.of_fare y.hr y.hr Site.to_good Site.to_good card k).packet f.long
  have o : Spin.level U x.E.L * Spin.level U x.D.L = Spin.level U y.E.L * Spin.level U y.D.L := by
    simpa only [Spin.level,Multiset.map_add,Multiset.prod_add] using congrArg (Spin.level U) l
  rw [chase,chase,j.s,j.r,← mul_inv,← mul_inv,o]
  simp only [mul_inv]

lemma blocked (t : Contest G H .path .fork x y) (h : Full x y)
    (f : Front x.p x.q x.r x.s x.B x.D y) : False := by
  have m := h.second t
  rw [chasing t h f] at m
  have a := chase_tip (K:=ℚ) x.A x.B x.p x.hq
  rw [add_right_cancel m] at a
  have e := a.index (Tip.lead y.B y.hq) one_ne_zero one_ne_zero
  have := f.half
  have := y.hp
  omega

theorem no_full (t : Contest G H .path .fork x y) (h : Full x y) : False := by
  rcases orient t h.thin with f|f
  · exact blocked t h f
  exact blocked t.reverse h.reverse f

end Special

end LeafSplit.Atlas.Gleam
end

/- GleamMatchedEnds -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan} {a : Site} {i : ℕ}

lemma enough (t : Contest G H .path .fork x y) (h : BasePair x y) (s : Pairs y z a i)
    (e : Matching x z) (b : x.B.w = 1) (d : x.D.w = 2) (f : y.D.w = 2) : False := by
  have v := (Probe.valid 0).first t
  have r := e.twice (fun s j => current 0 s (j ::ₘ 0))
  have k : current 0 x.B (x.p ::ₘ x.q ::ₘ 0) =
      current 0 y.C (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0) := by
    rcases s with ⟨m,n,rfl,_,_⟩|⟨m,n,_,rfl,_,_⟩ <;>
      simp only [response,mass,watch,Coin.listen,Coin.all,Coin.weights,shades,seats,
        h.a,b,h.c,d,h.e,h.u,m,h.w,f,n,assign_eq,assign_ne (show (2:ℕ)≠1 by decide),
        ite_true,add_zero] at v <;>
      simp only [splitEnd,current] at r ⊢ <;>
      linear_combination v-r
  have a := pair_tip x.B x.hp x.hq
  rw [k] at a
  exact head_ne x.B (pair_good x.hp x.hq)
    (a.unique ((three_tip y.C y.hp y.hq y.hr).down (by decide)))

theorem matched (t : Contest G H .path .fork x y) (h : BasePair x y) (s : Pairs y z a i)
    (e : Matching x z) (g : i=1) : False := by
  rcases h.d with f|f
  · have b : x.B.w=1 := by have := h.mode; omega
    have d : x.D.w=1 := by have := h.mode; omega
    rcases s with ⟨m,n,rfl,_,rfl⟩|⟨_,_,p,_,_,_⟩
    · exact no_full t ⟨⟨h.a,b,h.c,d,h.u,m,h.w,f,e.twice lightEnd,e.twice lightBag⟩,
        h.e,n,g,e⟩
    omega
  rcases h.mode with ⟨b,d⟩|⟨d,b⟩
  · exact enough t h s e b (d.trans f) f
  exact enough t.reverse h.reverse s e.reverse d (b.trans f) f

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamUnitReading -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

/-- Number of selected vertices with the maximal number of incident unit gaps. -/
def Reads (m : ℕ) (z : Outer) (v : ℕ) : Prop :=
  ∃ l, Tip z (-(m:ℤ)) l ∧ Tip l (m:ℤ) (v:ℚ)

variable {m i j : ℕ} {u v : Outer} {L : Block}

lemma Reads.plus (h : Reads m u i) (k : Reads m v j) : Reads m (u+v) (i+j) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨_,e,f⟩ := k
  exact ⟨_,b.plus e,by rw [Nat.cast_add]; exact c.plus f⟩

lemma Reads.identify (h : Reads m u i) (k : Reads m v j) (e : u=v) : i=j := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨_,z,f⟩ := k
  rw [e] at b
  rw [b.unique z] at c
  exact_mod_cast c.unique f

lemma one_road (g : TwigTree.good L) :
    Tip (road (rho 1) L) ((L.count 1 : ℕ):ℤ) 1 := by
  induction L using Multiset.induction_on with
  | empty => simp only [Multiset.count_zero,road,Multiset.map_zero,Multiset.prod_zero,
      Nat.cast_zero]; exact .one
  | cons i L ih =>
    have z := ih (fun j h => g _ (Multiset.mem_cons_of_mem h))
    have y := g _ (Multiset.mem_cons_self i L)
    rw [road,Multiset.map_cons,Multiset.prod_cons,← road]
    by_cases e : i=1
    · subst i
      have b : Tip (rho 1 1) ((1:ℕ):ℤ) 1 := by
        rw [rho,ite_eq_left rfl]
        simpa only [one_mul] using (Tip.degree (K:=ℚ) 1).mul (Tip.small (by decide : 0<1))
      rw [Multiset.count_cons_self,Nat.cast_add,add_comm]
      simpa only [one_mul] using b.times z
    rw [Multiset.count_cons_of_ne (Ne.symm e)]
    simpa only [one_mul] using (Sun.rho_over (by decide : 0<1) (show 1 < i by omega)).twist z

lemma at_units (s : Site) (g : TwigTree.good L) (h : L.count 1 ≤ m) :
    Reads m (current (U^1) s L) (if L.count 1 = m then 1 else 0) := by
  rcases eq_or_lt_of_le h with rfl|e
  · refine ⟨_,tipPole s g (by decide),?_⟩
    rw [ite_eq_left rfl,Nat.cast_one]
    simpa only [res,one_mul] using (mark_tip (by decide : 0<1) s.good).twist (one_road g)
  rw [ite_eq_right e.ne]
  exact ⟨0,(tipPole s g (by decide : 0<1)).down (by omega),by rw [Nat.cast_zero]; exact Tip.empty _⟩

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamUnitScore -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

def tags (p : ℕ) : ℕ := if 1 = p then 1 else 0
def tick (m i : ℕ) : ℕ := if i=m then 1 else 0
def eyes (m : ℕ) (x : Plan) (k : ℕ) :=
  tick m (tags x.p) + tick m (tags x.s) + tick m k +
    (if x.D.w=1 then tick m (tags x.r + tags x.s) else 0)

def chooseTerms (a : Base) (x : Plan) (s : Site) (L : Block) :=
  current a x.A (x.p ::ₘ 0) + current a x.E (x.s ::ₘ 0) +
  current a s L + assign 1 x.D.w (current a x.D (x.r ::ₘ x.s ::ₘ 0))

lemma count_term {L : Block} {m k : ℕ} (s : Site)
    (g : TwigTree.good L) (v : L.count 1 = k) (r : k ≤ m) :
    Reads m (current (U^1) s L) (tick m k) := by
  subst k
  exact at_units s g r

lemma count_four (x : Plan) {L : Block} {m k : ℕ} (s : Site)
    (g : TwigTree.good L) (v : L.count 1 = k) (p : 0 < m)
    (r : k ≤ m) (d : tags x.r + tags x.s ≤ m) :
    Reads m (chooseTerms (U^1) x s L) (eyes m x k) := by
  have u (j : ℕ) : tags j ≤ m := by unfold tags; split <;> omega
  have a := count_term x.A (Probe.singleton x.hp)
    (by simp only [tags,Multiset.count_cons,Multiset.count_zero,Nat.zero_add,Nat.add_zero] : Multiset.count 1 (x.p ::ₘ 0) = tags x.p) (u _)
  have e := count_term x.E (Probe.singleton x.hs)
    (by simp only [tags,Multiset.count_cons,Multiset.count_zero,Nat.zero_add,Nat.add_zero] : Multiset.count 1 (x.s ::ₘ 0) = tags x.s) (u _)
  have y := (a.plus e).plus (count_term s g v r)
  unfold chooseTerms eyes
  by_cases t : x.D.w=1
  · rw [t,assign_eq,ite_eq_left rfl]
    exact y.plus (count_term x.D (pair_good x.hr x.hs)
      (by simp only [tags,Multiset.count_cons,Multiset.count_zero,Nat.zero_add,Nat.add_zero,add_comm]) d)
  rw [assign_ne t,ite_eq_right t,add_zero,add_zero]
  exact y

lemma compare_units (t : Contest G H .path .fork x y)
    (a : x.A.w=1) (b : x.B.w=1) (c : x.C.w=2) (e : x.E.w=1)
    (u : y.A.w=1) (v : y.B.w=2) (w : y.C.w=1) (z : y.E.w=1)
    (m : ℕ) (p : 0 < m)
    (p1 : tags x.p+tags x.q ≤ m) (p2 : tags x.r+tags x.s ≤ m)
    (p3 : tags y.p+tags y.q+tags y.r ≤ m) (p4 : tags y.r+tags y.s ≤ m) :
    eyes m x (tags x.p+tags x.q) = eyes m y (tags y.p+tags y.q+tags y.r) := by
  have r := count_four x x.B (pair_good x.hp x.hq)
    (by simp only [tags,Multiset.count_cons,Multiset.count_zero,Nat.zero_add,Nat.add_zero,add_comm]) p p1 p2
  have s := count_four y y.C (three_good y.hp y.hq y.hr)
    (by simp only [tags,Multiset.count_cons,Multiset.count_zero,Nat.zero_add,Nat.add_zero,add_comm,add_assoc,add_left_comm]) p p3 p4
  apply r.identify s
  have h := (Probe.valid (U^1)).first t
  simp only [response,mass,watch,Coin.listen,Coin.all,Coin.weights,shades,seats,
    a,b,c,e,u,v,w,z,assign_eq,assign_ne (show (2:ℕ)≠1 by decide),
    ite_true,add_zero,zero_add] at h
  unfold chooseTerms current
  linear_combination h

end Special
end LeafSplit.Atlas.Gleam
end
