import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part18
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16

/- Impact -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Coin


namespace Splash


def bondAt (u c : K) (j : ℕ) :=
  (1-c⁻¹*u^j)*(c⁻¹-u^j) / (c⁻¹*(1-u^j)^2)

def factor (u c : K) (j : ℕ) := (bondAt u c j - 1)*(-c⁻¹)

variable {u c : K} {j : ℕ}

lemma simplify_tie (a b d : K) (h : a ≠ 0) (g : b ≠ 0) (f : d ≠ 0) :
    b⁻¹ * (a-d) / (a * ((1-d)/b)^2) = b*(a-d) / (a*(1-d)^2) := by
  by_cases z : 1-d = 0
  · simp [z]
  field_simp

lemma edge_tip (g : OpenAt u c) (h : 0 < j) (z : u ≠ 0) :
    Tip (tie (onset u c) j) 0 (bondAt u c j) := by
  have e := (rel_tip g.cz).mul ((g.boundary h).pow 2)
  have ne : (arm u c⁻¹ j)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero (g.live _ h) (g.free _ h))
  have a := (g.edge h).div e (mul_ne_zero (inv_ne_zero g.cz) (pow_ne_zero _ ne))
  rw [sub_zero,inv_arm,simplify_tie _ _ _ (inv_ne_zero g.cz) (g.live j h)
    (pow_ne_zero j z)] at a
  exact a

lemma exchange (a b v p q r s : R) :
    mix .path ⟨a,b,v,0,0⟩ ⟨p,q,r,s⟩ - mix .path ⟨a,v,b,0,0⟩ ⟨p,q,r,s⟩ =
      (p-1)*a*(b-v) := by
  simp only [mix,wing]
  ring

lemma exchange_spaced (a b v p q r s : R) :
    mix .path ⟨a,b,0,v,0⟩ ⟨p,q,r,s⟩ - mix .path ⟨a,v,0,b,0⟩ ⟨p,q,r,s⟩ =
      (p-1)*a*(b-v) := by
  simp only [mix,wing]
  ring

lemma change {s t z : Site} {I J : Block} (g : OpenAt u c) (m : u ≠ 0) (h : 0 < j)
    (a : TwigTree.good I) (b : TwigTree.good J) (v : t.w = z.w) :
    Tip ((tie (onset u c) j-1)*activity (onset u c) s I*
      (activity (onset u c) t J-activity (onset u c) z J)) (↑(s.w+t.w:ℕ))
      (-c⁻¹ * (factor u c j * intens u c s I * (intens u c t J-intens u c z J))) := by
  have i := g.vertex z b
  rw [← v] at i
  have f := (((edge_tip g h m).minus Tip.one).twist (g.vertex s a)).times ((g.vertex t b).minus i)
  rw [Nat.cast_add]
  convert f using 1
  unfold factor
  ring

end Splash
end Coin


end Atlas
end LeafSplit
end

/- Rupture -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Coin


namespace Splash


variable {m : Mask} {u c : K}

lemma response_sub (h : Panel G H .path x y) (g : OpenAt u c) {j : ℕ}
    (e : Allowed m x j) :
    Tip (board (onset u c) x .path m - board (onset u c) y .path m) (j:ℤ)
      (-c⁻¹ * (response u c y .path m j-response u c x .path m j)) := by
  have w := ((g.probe .path (h.issue e)).diff).minus ((g.probe .path e).diff)
  rw [register h.t g.law (dot_free g.free),sub_sub_sub_cancel_left,← mul_sub] at w
  exact w

lemma interaction (h : Panel G H .path x y) (g : OpenAt u c) (z : u ≠ 0)
    (e : Allowed m x (x.A.w+x.B.w))
    (f : board (onset u c) x .path m - board (onset u c) y .path m =
      (tie (onset u c) x.p-1)*activity (onset u c) x.A (x.p ::ₘ 0)*
      (activity (onset u c) x.B (x.p ::ₘ x.q ::ₘ 0) -
       activity (onset u c) y.B (x.p ::ₘ x.q ::ₘ 0))) :
    factor u c x.p * intens u c x.A (x.p ::ₘ 0) *
        (intens u c x.B (x.p ::ₘ x.q ::ₘ 0)-intens u c y.B (x.p ::ₘ x.q ::ₘ 0)) =
    response u c y .path m (x.A.w+x.B.w)-response u c x .path m (x.A.w+x.B.w) := by
  have r := response_sub h g e
  rw [f] at r
  exact mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero g.cz)) ((change (s:=x.A)
    g z x.hp (Gauge.one_road x.hp) (Gauge.two_roads x.hp x.hq) h.w.b).unique r)

end Splash
end Coin


end Atlas
end LeafSplit
end

/- Ripple -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Coin


namespace Splash


variable (x : Plan)

def Above (i : ℕ) (T : Block) :=
  T.count i < (x.p ::ₘ (0:Block)).count i + (x.p ::ₘ x.q ::ₘ (0:Block)).count i

lemma peakBC (j : x.p ::ₘ x.q ::ₘ (0:Block) = x.q ::ₘ x.r ::ₘ 0) :
    ∃ i, 0 < i ∧ Above x i (x.r ::ₘ x.s ::ₘ 0) ∧ Above x i (x.s ::ₘ 0) := by
  have u := Gauge.dual_road j
  by_cases e : x.p = x.s ∧ x.p ≠ x.q
  · refine ⟨x.q,x.hq,?_,?_⟩
    all_goals simp only [Above,Multiset.count_cons,Multiset.count_zero,ite_true]
    all_goals split_ifs <;> omega
  refine ⟨x.p,x.hp,?_,?_⟩
  all_goals simp only [Above,Multiset.count_cons,Multiset.count_zero,ite_true]
  all_goals split_ifs <;> omega

lemma peakBD : Above x x.p (x.q ::ₘ x.r ::ₘ 0) ∧ Above x x.p (x.s ::ₘ 0) := by
  constructor
  all_goals simp only [Above,Multiset.count_cons,Multiset.count_zero,ite_true]
  all_goals split_ifs <;> omega

end Splash
end Coin


end Atlas
end LeafSplit
end

/- ImpactPath -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


open Coin.Splash


set_option maxHeartbeats 760000 in
lemma impactBC (a : x.A = y.A) (b : x.B = y.C) (c : x.C = y.B)
    (j : x.p ::ₘ x.q ::ₘ (0:Block) = x.q ::ₘ x.r ::ₘ 0)
    (d : x.A.w+x.B.w = x.D.w) (e : x.A.w+x.B.w = x.E.w)
    {u z : K} (g : OpenAt u z) (nz : u ≠ 0) :
    factor u z x.p * intens u z x.A (x.p ::ₘ 0) *
        (intens u z x.B (x.p ::ₘ x.q ::ₘ 0)-intens u z y.B (x.p ::ₘ x.q ::ₘ 0)) =
      (intens u z y.D (x.r ::ₘ x.s ::ₘ 0)+intens u z y.E (x.s ::ₘ 0)) -
      (intens u z x.D (x.r ::ₘ x.s ::ₘ 0)+intens u z x.E (x.s ::ₘ 0)) := by
  let m : Mask := ⟨false,false,false,true,true⟩
  have f : Allowed m x (x.A.w+x.B.w) := by
    constructor <;> simp [m] <;> omega
  have eq {L : Type} [Field L] (v : Paint L) :
      board v x .path m - board v y .path m =
      (tie v x.p-1)*activity v x.A (x.p ::ₘ 0)*
      (activity v x.B (x.p ::ₘ x.q ::ₘ 0) -
       activity v y.B (x.p ::ₘ x.q ::ₘ 0)) := by
    simp only [board,m,Coin.rest,hold,colors,seats,links,ite_true,Bool.false_eq_true,ite_false,
      ← h.j.p,← h.j.q,← h.j.r,← h.j.s,← j,← a,← b,← c]
    exact Splash.exchange _ _ _ _ _ _ _
  have t := interaction h g nz f (eq (onset u z))
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,
    Bool.false_eq_true,ite_true,ite_false,zero_add,add_zero,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.e,← h.w.d,← d,← e,assign_eq] at t
  exact t

set_option maxHeartbeats 760000 in
lemma impactBD (a : x.A = y.A) (b : x.B = y.D) (c : x.D = y.B)
    (j : x.p ::ₘ x.q ::ₘ (0:Block) = x.r ::ₘ x.s ::ₘ 0)
    (d : x.A.w+x.B.w = x.C.w) (e : x.A.w+x.B.w = x.E.w)
    {u z : K} (g : OpenAt u z) (nz : u ≠ 0) :
    factor u z x.p * intens u z x.A (x.p ::ₘ 0) *
        (intens u z x.B (x.p ::ₘ x.q ::ₘ 0)-intens u z y.B (x.p ::ₘ x.q ::ₘ 0)) =
      (intens u z y.C (x.q ::ₘ x.r ::ₘ 0)+intens u z y.E (x.s ::ₘ 0)) -
      (intens u z x.C (x.q ::ₘ x.r ::ₘ 0)+intens u z x.E (x.s ::ₘ 0)) := by
  let m : Mask := ⟨false,false,true,false,true⟩
  have f : Allowed m x (x.A.w+x.B.w) := by
    constructor <;> simp [m] <;> omega
  have eq {L : Type} [Field L] (v : Paint L) :
      board v x .path m - board v y .path m =
      (tie v x.p-1)*activity v x.A (x.p ::ₘ 0)*
      (activity v x.B (x.p ::ₘ x.q ::ₘ 0) -
       activity v y.B (x.p ::ₘ x.q ::ₘ 0)) := by
    simp only [board,m,Coin.rest,hold,colors,seats,links,ite_true,Bool.false_eq_true,ite_false,
      ← h.j.p,← h.j.q,← h.j.r,← h.j.s,← j,← a,← b,← c]
    exact Splash.exchange_spaced _ _ _ _ _ _ _
  have t := interaction h g nz f (eq (onset u z))
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,
    Bool.false_eq_true,ite_true,ite_false,zero_add,add_zero,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.e,← h.w.c,← d,← e,assign_eq] at t
  exact t

end Panel

end Atlas
end LeafSplit
end

/- Wedge -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma residual (a : x.A = y.A) (i : ℕ) :
    assign i x.B.w x.B.L+assign i x.C.w x.C.L+assign i x.D.w x.D.L+assign i x.E.w x.E.L =
    assign i x.B.w y.B.L+assign i x.C.w y.C.L+assign i x.D.w y.D.L+assign i x.E.w y.E.L := by
  have g := h.bags i
  simp only [byWeight,a,← h.w.b,← h.w.c,← h.w.d,← h.w.e,add_assoc] at g ⊢
  exact add_left_cancel g

lemma wide_split (a : x.A = y.A) (l : x.B.w < x.E.w) (b : x.B ≠ y.B) (e : x.E ≠ y.E) :
    (x.B.w = x.C.w ∧ x.E.w = x.D.w) ∨ (x.B.w = x.D.w ∧ x.E.w = x.C.w) := by
  have s : x.B.w = x.C.w ∨ x.B.w = x.D.w := by
    by_contra! z
    have g := h.residual a x.B.w
    rw [assign_eq,assign_eq,assign_ne z.1.symm,assign_ne z.1.symm,assign_ne z.2.symm,
      assign_ne z.2.symm,assign_ne l.ne.symm,assign_ne l.ne.symm] at g
    exact b (Site.eq h.w.b (by simpa using g))
  have t : x.E.w = x.C.w ∨ x.E.w = x.D.w := by
    by_contra! z
    have g := h.residual a x.E.w
    rw [assign_eq,assign_eq,assign_ne z.1.symm,assign_ne z.1.symm,assign_ne z.2.symm,
      assign_ne z.2.symm,assign_ne l.ne,assign_ne l.ne] at g
    exact e (Site.eq h.w.e (by simpa using g))
  omega

lemma first_wave (a : x.A = y.A) (c : x.B.w ≤ x.C.w) (d : x.B.w ≤ x.D.w)
    (l : x.B.w < x.E.w) {u z : K} (m : OpenAt u z) :
    intens u z x.B (x.p ::ₘ x.q ::ₘ 0) +
    assign x.B.w x.C.w (intens u z x.C (x.q ::ₘ x.r ::ₘ 0)) +
    assign x.B.w x.D.w (intens u z x.D (x.r ::ₘ x.s ::ₘ 0)) =
    intens u z y.B (x.p ::ₘ x.q ::ₘ 0) +
    assign x.B.w x.C.w (intens u z y.C (x.q ::ₘ x.r ::ₘ 0)) +
    assign x.B.w x.D.w (intens u z y.D (x.r ::ₘ x.s ::ₘ 0)) := by
  let w : Mask := ⟨false,true,true,true,true⟩
  have r : Known x y w := by simp [Known,w,a]
  have t := h.read m r (show Allowed w x x.B.w from
    ⟨by simp [w],fun _ => le_rfl,fun _ => c,fun _ => d,fun _ => l.le⟩)
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,w,
    Bool.false_eq_true,ite_true,ite_false,zero_add,add_zero,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.b,← h.w.c,← h.w.d,← h.w.e,assign_eq,assign_ne l.ne.symm] at t
  exact t

lemma chooseBC (a : x.A = y.A) (l : x.B.w < x.E.w)
    (b : x.B.w = x.C.w) (d : x.E.w = x.D.w) :
    Gauge.Pair x.B x.C y.B y.C (x.p ::ₘ x.q ::ₘ 0) (x.q ::ₘ x.r ::ₘ 0) := by
  have f := h.residual a x.B.w
  have g := h.first_wave a b.le (l.le.trans d.le) l Gauge.valid
  simp only [← b,← d,assign_eq,assign_ne l.ne.symm,add_zero] at f g
  exact Gauge.paired (Gauge.two_roads x.hp x.hq) (Gauge.two_roads x.hq x.hr)
    h.w.b h.w.c f b g

lemma chooseBD (a : x.A = y.A) (l : x.B.w < x.E.w)
    (b : x.B.w = x.D.w) (d : x.E.w = x.C.w) :
    Gauge.Pair x.B x.D y.B y.D (x.p ::ₘ x.q ::ₘ 0) (x.r ::ₘ x.s ::ₘ 0) := by
  have f := h.residual a x.B.w
  have g := h.first_wave a (l.le.trans d.le) b.le l Gauge.valid
  simp only [← b,← d,assign_eq,assign_ne l.ne.symm,add_zero] at f g
  exact Gauge.paired (Gauge.two_roads x.hp x.hq) (Gauge.two_roads x.hr x.hs)
    h.w.b h.w.d f b g

end Panel

end Atlas
end LeafSplit
end

/- Reef -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Coin


namespace Splash


open Gleam.Probe

variable {i j : ℕ}

lemma bond_ne {v z : K} (f : 1-v^j ≠ 0) (nz : v ≠ 0)
    (a : z ≠ 0) (b : z⁻¹-1 ≠ 0) : factor v z j ≠ 0 := by
  unfold factor
  apply mul_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero a))
  apply sub_ne_zero.mpr
  intro e
  rw [bondAt,div_eq_iff (mul_ne_zero (inv_ne_zero a) (pow_ne_zero 2 f))] at e
  apply mul_ne_zero (pow_ne_zero j nz) (pow_ne_zero 2 b)
  linear_combination -e

lemma factor_tip (g : 0 < i) (h : 0 < j) :
    Tip (factor V (near (U^i)) j) 0 (factor U (U^i) j) := by
  have z : U^i ≠ 0 := pow_ne_zero i pin_ne
  have a := (offset (U^i)).inv z
  rw [neg_zero] at a
  have v := (Tip.along U).pow j
  have top := (Tip.one.minus (a.mul v)).mul (a.minus v)
  have d := a.mul ((Tip.one.minus v).pow 2)
  have r := top.div d (mul_ne_zero (inv_ne_zero z) (pow_ne_zero _ (pin_free _ h)))
  rw [sub_zero] at r
  have e := (Tip.empty 0).minus a
  rw [zero_sub,zero_sub] at e
  exact (r.minus Tip.one).mul e

variable {I J P Q : Block} {s t l a b d e : Site}

lemma deeper (g : 0 < i) (hj : 0 < j) (h : TwigTree.good I) (k : TwigTree.good J)
    (m : TwigTree.good P) (n : TwigTree.good Q)
    (p : P.count i < I.count i + J.count i) (q : Q.count i < I.count i + J.count i)
    (r : factor V (near (U^i)) j * current (U^i) s I *
          (current (U^i) t J-current (U^i) l J) =
        (current (U^i) a P+current (U^i) b Q) - (current (U^i) d P+current (U^i) e Q)) :
    t.L = l.L := by
  have f := ((factor_tip g hj).twist (tipPole s h g)).times
    ((tipPole t k g).minus (tipPole l k g))
  rw [r] at f
  have u : -(I.count i:ℤ) + -(J.count i:ℤ) < -(P.count i:ℤ) := by omega
  have v : -(I.count i:ℤ) + -(J.count i:ℤ) < -(Q.count i:ℤ) := by omega
  have w := (((tipPole a m g).down u).plus ((tipPole b n g).down v)).minus
    (((tipPole d m g).down u).plus ((tipPole e n g).down v))
  have t0 := f.unique w
  rw [sub_self] at t0
  have z : factor U (U^i) j * res i s I ≠ 0 := mul_ne_zero
    (bond_ne (pin_free _ hj) pin_ne (pow_ne_zero _ pin_ne) (inc_nonzero g))
    (res_ne s h g)
  exact res_eq k g (sub_eq_zero.mp ((mul_eq_zero.mp t0).resolve_left z))

end Splash
end Coin


end Atlas
end LeafSplit
end

/- PathDone -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


open Coin.Splash


lemma next_lower (a : x.A = y.A) (d : x.A.w+x.B.w < x.E.w) : x.B = y.B := by
  have r := compare_next h.t h.w a h.j.p d.le le_rfl
  rw [assign_ne d.ne.symm,← h.w.e,assign_ne d.ne.symm,assign_eq,
    h.w.a,h.w.b,assign_eq,zero_add,zero_add,h.j.p,h.j.q] at r
  have z := chase_inj y.p y.hq r
  rw [a] at z
  exact Site.eq h.w.b (add_left_cancel z)

lemma blocked_pair (a : x.A = y.A) (b : x.B ≠ y.B) (e : x.E ≠ y.E) : False := by
  have z : x.A.w+x.B.w = x.E.w := by
    rcases lt_trichotomy (x.A.w+x.B.w) x.E.w with u|u|u
    · exact (b (h.next_lower a u)).elim
    · exact u
    exact (e (near_equal h.t h.w a h.j.p u).1).elim
  have l : x.B.w < x.E.w := by have := x.A.pos; omega
  apply b
  apply Site.eq h.w.b
  have m : Gleam.Probe.V ≠ 0 := by
    rw [← map_zero Jet.dot]
    exact dot_injective.ne pin_ne
  rcases h.wide_split a l b e with ⟨t,v⟩|⟨t,v⟩
  · rcases h.chooseBC a l t v with u|⟨j,k,r⟩
    · exact (b u.1).elim
    obtain ⟨i,g,p,q⟩ := peakBC x r
    exact deeper (s:=x.A) (t:=x.B) (l:=y.B) (a:=y.D) (b:=y.E) (d:=x.D) (e:=x.E)
      g x.hp (Gauge.one_road x.hp) (Gauge.two_roads x.hp x.hq)
      (Gauge.two_roads x.hr x.hs) (Gauge.one_road x.hs) p q
      (h.impactBC a j k r (z.trans v) z (Gleam.Probe.valid _) m)
  rcases h.chooseBD a l t v with u|⟨j,k,r⟩
  · exact (b u.1).elim
  exact deeper (s:=x.A) (t:=x.B) (l:=y.B) (a:=y.C) (b:=y.E) (d:=x.C) (e:=x.E)
    x.hp x.hp (Gauge.one_road x.hp) (Gauge.two_roads x.hp x.hq)
    (Gauge.two_roads x.hq x.hr) (Gauge.one_road x.hs) (peakBD x).1 (peakBD x).2
    (h.impactBD a j k r (z.trans v) z (Gleam.Probe.valid _) m)

lemma lighter (m : x.A.w < x.E.w) : Nonempty (G ≃g H) := by
  have a := (Avenue.unequal h.t h.w.a h.w.e m).2
  by_cases b : x.B = y.B
  · exact h.complete_left a b
  by_cases e : x.E = y.E
  · exact h.two_ends a e
  exact (h.blocked_pair a b e).elim

omit h in
theorem path : Fixed .path := by
  apply Avenue.fix_path
  intro n G H x y t w j
  have g : Panel G H .path x y := ⟨t,w,j⟩
  rcases lt_trichotomy x.A.w x.E.w with m|m|m
  · exact g.lighter m
  · exact g.even_ends m
  exact g.reverse.lighter m

end Panel

end Atlas
end LeafSplit
end
