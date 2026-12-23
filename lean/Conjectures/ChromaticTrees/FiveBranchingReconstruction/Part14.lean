import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part13

/- Sway -/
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


structure Sway (i : ℤ) (p q : Tube K) (x a : K) : Prop where
  front : Tip p 0 x
  back : Tip q 0 x
  diff : Tip (p-q) i a

namespace Sway
variable {p q r s : Tube K} {a b c d : K} {i : ℤ}

lemma fixed (e : Tip p 0 a) : Sway i p p a 0 :=
  ⟨e,e,by rw [sub_self]; exact Tip.empty i⟩

lemma one : Sway i (1 : Tube K) 1 1 0 := fixed Tip.one

lemma plus (h : Sway i p q a b) (g : Sway i r s c d) :
    Sway i (p+r) (q+s) (a+c) (b+d) :=
  ⟨h.front.plus g.front,h.back.plus g.back,
    by rw [add_sub_add_comm]; exact h.diff.plus g.diff⟩

lemma times (h : Sway i p q a b) (g : Sway i r s c d) :
    Sway i (p*r) (q*s) (a*c) (a*d+b*c) := by
  refine ⟨h.front.mul g.front,h.back.mul g.back,?_⟩
  rw [show p*r-q*s = p*(r-s)+(p-q)*s by ring]
  exact (h.front.twist g.diff).plus (h.diff.mul g.back)

lemma rooted (h : Sway i p q 0 a) (g : Sway i r s 1 b) :
    Sway i (p*r) (q*s) 0 a := by simpa only [zero_mul,zero_add,mul_one] using h.times g

lemma tie (h : Sway i p q 0 a) (g : Tip r 0 b) : Sway i (r*p) (r*q) 0 (b*a) :=
  by simpa only [mul_zero,zero_mul,add_zero] using (fixed g).times h

lemma raise (h : Sway i p q 0 a) : Sway i (1+p) (1+q) 1 a :=
  by simpa only [add_zero,zero_add] using one.plus h

lemma wing (h : Sway i p q 0 a) (g : Sway i r s 0 b) {t : Tube K} (e : Tip t 0 c) :
    Sway i (Coin.wing p r t) (Coin.wing q s t) 1 (a+b) :=
  by simpa only [add_zero,Coin.wing] using h.raise.plus (g.rooted (h.tie e).raise)

lemma compare (h : Sway i p q a b) (g : Sway i r s c d)
    (x : p = r) (y : q = s) : b = d := by
  subst p q
  exact h.diff.unique g.diff

end Sway

variable {a b : FiveAt (Tube K)} {d : FourAt (Tube K)} {z : FiveAt K} {i : ℤ}

structure Air (i : ℤ) (a b : FiveAt (Tube K)) (z : FiveAt K) : Prop where
  a0 : Sway i a.a b.a 0 z.a
  b0 : Sway i a.b b.b 0 z.b
  c0 : Sway i a.c b.c 0 z.c
  d0 : Sway i a.d b.d 0 z.d
  e0 : Sway i a.e b.e 0 z.e

structure Still (d : FourAt (Tube K)) : Prop where
  p0 : ∃ t, Tip d.p 0 t
  q0 : ∃ t, Tip d.q 0 t
  r0 : ∃ t, Tip d.r 0 t
  s0 : ∃ t, Tip d.s 0 t

def mass (z : FiveAt R) := z.a+z.b+z.c+z.d+z.e

lemma Air.mix (k : Lens.Topology) (h : Air i a b z) (m : Still d) :
    Sway i (Coin.mix k a d) (Coin.mix k b d) 1 (mass z) := by
  obtain ⟨p,P⟩ := m.p0
  obtain ⟨q,Q⟩ := m.q0
  obtain ⟨r,T⟩ := m.r0
  obtain ⟨s,S⟩ := m.s0
  obtain ⟨A,B,C,D,E⟩ := h
  cases k with
  | path =>
    have f := ((A.wing B P).times (E.wing D S)).plus
      ((C.rooted (A.wing (B.tie Q) P)).rooted (E.wing (D.tie T) S))
    simp only [one_mul,mul_one,add_zero] at f
    unfold mass
    rw [show z.a+z.b+z.c+z.d+z.e = z.e+z.d+(z.a+z.b)+z.c by abel]
    exact f
  | fork =>
    have f := ((A.raise.times B.raise).times (E.wing D S)).plus
      (((C.rooted (A.tie P).raise).rooted (B.tie Q).raise).rooted (E.wing (D.tie T) S))
    simp only [one_mul,mul_one,add_zero] at f
    unfold mass
    rw [show z.a+z.b+z.c+z.d+z.e = z.e+z.d+(z.b+z.a)+z.c by abel]
    exact f
  | star =>
    have f := (((A.raise.times B.raise).times D.raise).times E.raise).plus
      ((((C.rooted (A.tie P).raise).rooted (B.tie Q).raise).rooted (D.tie T).raise).rooted
        (E.tie S).raise)
    simp only [one_mul,mul_one,add_zero] at f
    unfold mass
    rw [show z.a+z.b+z.c+z.d+z.e = z.e+(z.d+(z.b+z.a))+z.c by abel]
    exact f

end Coin


end Atlas
end LeafSplit
end

/- FilterAt -/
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


abbrev Mask := FiveAt Bool

def hold (b : Bool) (v : R) := if b then 0 else v
def listen (j : ℕ) (b : Bool) (d : ℕ) (v : R) := if b then assign j d v else 0

def rest (m : Mask) (v : FiveAt R) : FiveAt R :=
  ⟨hold m.a v.a,hold m.b v.b,hold m.c v.c,hold m.d v.d,hold m.e v.e⟩

def watch (j : ℕ) (m : Mask) (w : FiveAt ℕ) (v : FiveAt R) : FiveAt R :=
  ⟨listen j m.a w.a v.a,listen j m.b w.b v.b,listen j m.c w.c v.c,
    listen j m.d w.d v.d,listen j m.e w.e v.e⟩

structure Allowed (m : Mask) (x : Plan) (j : ℕ) : Prop where
  a : m.a = true → j ≤ x.A.w
  b : m.b = true → j ≤ x.B.w
  c : m.c = true → j ≤ x.C.w
  d : m.d = true → j ≤ x.D.w
  e : m.e = true → j ≤ x.E.w

def magnify (v : R) (x : FiveAt R) : FiveAt R :=
  ⟨v*x.a,v*x.b,v*x.c,v*x.d,v*x.e⟩

lemma mass_mag (v : R) (x : FiveAt R) : mass (magnify v x) = v*mass x := by
  simp only [mass,magnify,mul_add]

def colors (p : Paint R) (x : Plan) (k : Lens.Topology) := seats k x (activity p)
def shades (u c : K) (x : Plan) (k : Lens.Topology) := seats k x (intens u c)
def board (p : Paint K) (x : Plan) (k : Lens.Topology) (m : Mask) :=
  mix k (rest m (colors p x k)) (links x (tie p))

def response (u c : K) (x : Plan) (k : Lens.Topology) (m : Mask) (j : ℕ) :=
  mass (watch j m (weights x) (shades u c x k))

variable {u c : K} {m z : Mask} {j : ℕ}

namespace OpenAt
variable (g : OpenAt u c)
include g

lemma sense (b : Bool) (s : Site) {I : Block} (i : TwigTree.good I) (h : b = true → j ≤ s.w) :
    Sway j (activity (onset u c) s I) (hold b (activity (onset u c) s I)) 0
      (-c⁻¹*listen j b s.w (intens u c s I)) := by
  have a := g.vertex s i
  have e := a.down (show (0:ℤ) < s.w by exact_mod_cast s.pos)
  cases b with
  | false => simpa only [hold,listen,Bool.false_eq_true,ite_false,mul_zero] using
      (Sway.fixed (i:=(j:ℤ)) e)
  | true =>
    simp only [hold,listen,ite_true]
    refine ⟨e,Tip.empty 0,?_⟩
    rw [sub_zero]
    rcases eq_or_lt_of_le (h rfl) with rfl|r
    · rw [assign_eq]
      exact a
    · rw [assign_ne r.ne.symm,mul_zero]
      exact a.down (by omega)

lemma still (x : Plan) : Still (links x (tie (onset u c))) :=
  ⟨g.joins x.hp,g.joins x.hq,g.joins x.hr,g.joins x.hs⟩

set_option maxHeartbeats 1100000 in
lemma wind (k : Lens.Topology) (h : Allowed m x j) :
    Air (j:ℤ) (colors (onset u c) x k) (rest m (colors (onset u c) x k))
      (magnify (-c⁻¹) (watch j m (weights x) (shades u c x k))) := by
  have p := x.hp
  have q := x.hq
  have r := x.hr
  have s := x.hs
  cases k <;> simp only [colors,rest,magnify,watch,weights,shades,seats]
  all_goals
    refine ⟨g.sense _ _ ?_ h.a,g.sense _ _ ?_ h.b,g.sense _ _ ?_ h.c,
      g.sense _ _ ?_ h.d,g.sense _ _ ?_ h.e⟩
    all_goals
      intro i e
      simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at e
      omega

lemma probe (k : Lens.Topology) (h : Allowed m x j) :
    Sway (j:ℤ) (score (onset u c) x k) (board (onset u c) x k m)
      1 (-c⁻¹ * response u c x k m j) := by
  have r := (g.wind k h).mix k (g.still x)
  rw [mass_mag] at r
  exact r

theorem read (t : Contest G H k l x y) (a : Allowed m x j) (b : Allowed z y j)
    (h : board (onset u c) x k m = board (onset u c) y l z) :
    response u c x k m j = response u c y l z j :=
  mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero g.cz))
    ((g.probe k a).compare (g.probe l b) (register t g.law (dot_free g.free)) h)

end OpenAt

def all : Mask := ⟨true,true,true,true,true⟩

lemma allowed_first (x : Plan) : Allowed all x 1 :=
  ⟨fun _ => x.A.pos,fun _ => x.B.pos,fun _ => x.C.pos,fun _ => x.D.pos,fun _ => x.E.pos⟩

lemma blank (p : Paint K) (x : Plan) (k : Lens.Topology) : board p x k all = 1 := by
  cases k <;> simp [board,mix,wing,rest,hold,all]

lemma OpenAt.first (g : OpenAt u c) (t : Contest G H k l x y) :
    response u c x k all 1 = response u c y l all 1 :=
  g.read t (allowed_first x) (allowed_first y) (by rw [blank,blank])

end Coin


end Atlas
end LeafSplit
end

/- Blue -/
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

namespace Avenue
open Patch

namespace Blue


def half : ℚ := 1/2

lemma above_zero : 0 < half := by norm_num [half]
lemma below_one : half < 1 := by norm_num [half]
lemma free : Spin.Free half := fun i h =>
  sub_ne_zero.mpr (pow_lt_one₀ above_zero.le below_one h.ne').ne.symm

lemma valid : Coin.OpenAt half (-1) := by
  refine ⟨free,by norm_num,by norm_num,by norm_num [half],?_⟩
  intro d _
  rw [inv_neg,inv_one,neg_one_mul,sub_neg_eq_add]
  have := above_zero
  positivity

def tint (i : ℕ) := Coin.arm half (-1) i

lemma tint_val (i : ℕ) : tint i = (1+half^i)/(1-half^i) := by
  rw [tint,Coin.arm,neg_one_mul,sub_neg_eq_add]

lemma one : tint 1 = 3 := by norm_num [tint_val,half]

lemma lower {i : ℕ} (j : 0 < i) : 1 < tint i := by
  have p := pow_lt_one₀ above_zero.le below_one j.ne'
  have q := pow_pos above_zero i
  rw [tint_val,lt_div_iff₀ (by linarith)]
  linarith

lemma bound {i : ℕ} (j : 0 < i) : tint i ≤ 3 := by
  have p := pow_lt_one₀ above_zero.le below_one j.ne'
  have q := pow_le_pow_of_le_one above_zero.le below_one.le (show 1 ≤ i from j)
  simp only [pow_one] at q
  rw [tint_val,div_le_iff₀ (by linarith)]
  linarith [show half = 1/2 from rfl]

lemma strict {i : ℕ} (j : 1 < i) : tint i < 3 := by
  have p := pow_lt_one₀ above_zero.le below_one (show i ≠ 0 by omega)
  have q := pow_right_strictAnti₀ above_zero below_one j
  simp only [pow_one] at q
  rw [tint_val,div_lt_iff₀ (by linarith)]
  linarith [show half = 1/2 from rfl]

lemma shift {i : ℕ} (j : 0 < i) :
    (3+tint i)*tint (i+1) = 3*tint i+1 := by
  have a := free _ j
  have b := free (i+1) (by omega)
  rw [tint_val,tint_val]
  field_simp
  rw [pow_succ]
  unfold half
  ring

lemma strong {i : ℕ} (j : 0 < i) :
    2*tint (i+1) < tint i+1 := by
  have a := lower j
  have b := shift j
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3+tint i by linarith)
  nlinarith [sq_pos_of_pos (show 0 < tint i-1 by linarith)]

lemma load_ge {Q : Block} (a : TwigTree.good Q) : 1 ≤ Coin.road tint Q := by
  induction Q using Multiset.induction_on with
  | empty => simp [Coin.road]
  | cons i Q ih =>
    have x := ih (fun j e => a j (Multiset.mem_cons_of_mem e))
    have y := lower (a i (by simp))
    rw [Coin.road,Multiset.map_cons,Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le y.le x

end Blue

end Avenue


end Atlas
end LeafSplit
end

/- Citrine -/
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

namespace Avenue
open Patch

namespace Blue


variable {d r g t m : ℚ}

/-- The consecutive gaps d and d+1 give coupled rational factors. -/
structure Clear (d r g : ℚ) : Prop where
  hd : 1 < d
  bd : d < 3
  hr : 1 < r
  br : r ≤ 3
  hg : 1 < g
  bg : 2*g < d+1
  step : (3+d)*g = 3*d+1

lemma Clear.inner (v : Clear d r g) (z : 1 < m)
    (e : d*(d⁻¹*3⁻¹) + m*(3⁻¹*r⁻¹) = 3*(3⁻¹*d⁻¹) + m*(d⁻¹*r⁻¹)) : False := by
  obtain ⟨a,b,c,_,_,_,_⟩ := v
  have s : 0 < d := by linarith
  have u : 0 < r := by linarith
  field_simp at e
  nlinarith [mul_pos (show 0 < 3-d by linarith) (show 0 < m+r by linarith)]

lemma Clear.outer (v : Clear d r g)
    (e : d*(d⁻¹*3⁻¹) + 3*(r⁻¹*g⁻¹) = 3*(3⁻¹*d⁻¹) + d*(r⁻¹*g⁻¹)) : False := by
  obtain ⟨a,b,c,e₁,f,i,_⟩ := v
  have s : 0 < d := by linarith
  have u : 0 < r := by linarith
  have w : 0 < g := by linarith
  have y : 0 < 3*d-r*g := by nlinarith
  field_simp at e
  nlinarith [mul_pos (show 0 < 3-d by linarith) y]

lemma Clear.every (v : Clear d r g) (a : 1 ≤ t) (z : m ≤ 3)
    (e : 3*t*d⁻¹ + d*(d⁻¹*3⁻¹) + m*(3⁻¹*r⁻¹) + 3*(r⁻¹*g⁻¹) + d*t*g⁻¹ =
      d*t*3⁻¹ + 3*(3⁻¹*d⁻¹) + m*(d⁻¹*r⁻¹) + d*(r⁻¹*g⁻¹) + 3*t*g⁻¹) :
    False := by
  obtain ⟨b,f,c,e₁,j,i,h⟩ := v
  have s : 0 < d := by linarith
  have u : 0 < r := by linarith
  have w : 0 < g := by linarith
  have y : 0 < (t-g)*r + 3*d-m*g := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) u.le,mul_nonneg (sub_nonneg.mpr z) w.le,
      mul_nonneg (sub_nonneg.mpr e₁) (sub_nonneg.mpr j.le)]
  field_simp at e
  have v : (3-d)*((t-g)*r + 3*d-m*g) = 0 := by
    linear_combination e - (3-d)*t*r*h
  exact mul_ne_zero (by linarith) y.ne' v

lemma clear {i k : ℕ} (p : 1 < i) (q : 0 < k) :
    Clear (tint i) (tint k) (tint (i+1)) :=
  ⟨lower (by omega),strict p,lower q,bound q,lower (by omega),strong (by omega),shift (by omega)⟩

end Blue

end Avenue


end Atlas
end LeafSplit
end

/- NoCusp -/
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

namespace Avenue
open Patch

namespace Cusp
variable {Q : Block} (h : Cusp x y Q) (t : Contest G H .path .path x y)
include h t


open Blue

lemma pulse :
    let I := fun (L M : Block) => Coin.road tint L * Coin.road (fun i => (tint i)⁻¹) M
    assign 1 x.A.w (3*Coin.road tint Q * (tint x.p)⁻¹) +
      tint x.p*((tint x.p)⁻¹*3⁻¹) +
      assign 1 x.C.w (I x.C.L (1 ::ₘ x.r ::ₘ 0)) +
      assign 1 x.D.w (I x.D.L (x.r ::ₘ (x.p+1) ::ₘ 0)) +
      assign 1 x.A.w (tint x.p*Coin.road tint Q*(tint (x.p+1))⁻¹) =
    assign 1 x.A.w (tint x.p*Coin.road tint Q*3⁻¹) +
      3*(3⁻¹*(tint x.p)⁻¹) +
      assign 1 x.C.w (I y.C.L (x.p ::ₘ x.r ::ₘ 0)) +
      assign 1 x.D.w (I y.D.L (x.r ::ₘ (x.p+1) ::ₘ 0)) +
      assign 1 x.A.w (3*Coin.road tint Q*(tint (x.p+1))⁻¹) := by
  have w := Blue.valid.first t
  have m : Coin.arm half (-1) = tint := rfl
  have a := h.shift.far
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.all,Coin.weights,
    Coin.shades,Coin.seats,ite_true,h.ya,h.ye,← h.ae,h.yp,h.bp,← h.w.c,← h.w.d,
    h.ax,h.ay,h.ex,h.ey,h.bx,h.by',h.p',h.q,h.q',← h.r,← a,h.g,Coin.intens,
    inv_neg,inv_one,m,assign_eq] at w
  simpa only [Coin.road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,mul_one,Blue.one] using w

theorem impossible : False := by
  have a := Blue.clear h.p x.hr
  have w := h.pulse t
  by_cases d : x.D.w = 1
  · obtain ⟨u,v⟩ := h.d_packets t d
    by_cases c : x.C.w = 1
    · have ax := (h.end_weights t d).mpr c
      obtain ⟨i,j⟩ := h.center t c
      have p : 0 < x.C.size := one_arm_pos _ (t.row.mid.2.1.trans c)
      apply a.every (Blue.load_ge h.shift.good) (Blue.bound p)
      simpa only [ax,d,c,i,j,u,v,assign_eq,Coin.road,Multiset.map_cons,Multiset.map_zero,
        Multiset.prod_cons,Multiset.prod_zero,mul_one,Blue.one] using w
    have ax := (not_congr (h.end_weights t d)).mpr c
    apply a.outer
    simpa only [d,u,v,assign_eq,assign_ne ax,assign_ne c,Coin.road,Multiset.map_cons,
      Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one,Blue.one, add_zero,zero_add] using w
  obtain ⟨ax,c⟩ := h.center_weight t d
  obtain ⟨i,j⟩ := h.center t c
  have p : 0 < x.C.size := one_arm_pos _ (t.row.mid.2.1.trans c)
  apply a.inner (Blue.lower p)
  simpa only [c,i,j,assign_eq,assign_ne ax,assign_ne d,Coin.road,Multiset.map_cons,
    Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one,Blue.one, add_zero,zero_add] using w

end Cusp

theorem no_shift {Q : Block} (t : Contest G H .path .path x y) (u : Shift x y Q)
    (a : x.A.w = x.E.w) (b : x.A.w = y.A.w) (c : x.A.w = y.E.w) (m : x.C.w = y.C.w) :
    False :=
  (force_cusp t u a b c m).impossible t

end Avenue


end Atlas
end LeafSplit
end

/- Route -/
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

namespace Avenue
open Patch


lemma monotone (t : Contest G H .path .path x y) (a : x.A.w = x.E.w)
    (b : x.A.w = y.A.w) (c : x.A.w = y.E.w) (m : x.C.w = y.C.w)
    (p : x.p ≤ x.s) (s : y.p ≤ y.s) : x.p ≤ y.p := by
  by_contra! z
  have A := t.row.fst
  have E := t.row.last
  have Y := t.col.fst
  have Z := t.col.last
  obtain ⟨_,h⟩ := crossed (by omega : x.A.m = x.E.m) (by omega) (by omega)
    (readings t a b c) (minimum_sizes t a b c) p s z
  exact no_shift t h a b c m

lemma span_second (t : Contest G H .path .path x y) (p : x.p = y.p) (s : x.s = y.s) :
    (x.q = y.q ∧ x.r = y.r) ∨ (x.q = y.r ∧ x.r = y.q) := by
  have a := t.gaps
  simp only [Plan.gaps,Counts.quad,p,s,Multiset.cons_inj_right] at a
  have b : x.q ∈ y.q ::ₘ y.r ::ₘ (0:Block) := by
    have f := congrArg (Multiset.count x.q) a
    rw [← Multiset.count_pos]
    simp only [Multiset.count_cons,Multiset.count_zero,ite_true] at f ⊢
    omega
  have q := t.span
  unfold Plan.span at q
  rcases Multiset.mem_cons.mp b with b|b
  · left; omega
  · have r := (Multiset.mem_cons.mp b).resolve_right (by simp)
    right; omega

def Parallel (x y : Plan) := Joint x y ∨ Joint x y.reverse

lemma Parallel.flip (h : Parallel x y) : Parallel x.reverse y := by
  rcases h with h|h
  · exact Or.inr h.reverse
  · exact Or.inl h.reverse

lemma Parallel.turn (h : Parallel x y) : Parallel y x := by
  rcases h with h|h
  · exact Or.inl h.turn
  · exact Or.inr h.turn.reverse

lemma flat (t : Contest G H .path .path x y) (p : x.p = y.p) (s : x.s = y.s)
    (f : x.p = x.s) : Parallel x y := by
  rcases span_second t p s with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨p,a,b,s⟩
  · exact Or.inr ⟨f.trans s,a,b,f.symm.trans p⟩

lemma equal_packets (t : Contest G H .path .path x y) (a : x.A.w = x.E.w)
    (b : x.A.w = y.A.w) (c : x.A.w = y.E.w) (p : x.p = y.p) (s : x.s = y.s)
    (d : x.p ≠ x.s) : x.A = y.A ∧ x.E = y.E := by
  have h := readings t a b c (pin ℚ) pin_free pin_ne
  have A := t.row.fst
  have E := t.row.last
  have Y := t.col.fst
  have Z := t.col.last
  obtain ⟨r,g⟩ := h.separate p s d (by omega) (by omega)
  exact ⟨Site.eq b r,Site.eq (a.symm.trans c) g⟩

lemma sorted_equal (t : Contest G H .path .path x y) (a : x.A.w = x.E.w)
    (b : x.A.w = y.A.w) (c : x.A.w = y.E.w) (m : x.C.w = y.C.w)
    (p : x.p ≤ x.s) (s : y.p ≤ y.s) : Parallel x y := by
  have f := monotone t a b c m p s
  have g := monotone t.turn (b.symm.trans c) b.symm (b.symm.trans a) m.symm s p
  have r := f.antisymm g
  have y := ((readings t a b c (pin ℚ) pin_free pin_ne).greatest p s).1
  by_cases j : x.p = x.s
  · exact flat t r y j
  obtain ⟨u,v⟩ := equal_packets t a b c r y j
  exact Or.inl (align t ⟨⟨r,fun _ => congrArg Site.L u⟩,⟨y,fun _ => congrArg Site.L v⟩⟩ j)

lemma untied (t : Contest G H .path .path x y)
    (a : x.A.w = y.A.w) (e : x.E.w = y.E.w) (h : x.A.w ≠ x.E.w) : Margins x y := by
  rcases lt_or_gt_of_ne h with p|p
  · exact (unequal t a e p).1
  exact (unequal t.paired_reverse e a p).1.reverse

theorem route (t : Contest G H .path .path x y)
    (b : x.A.w = y.A.w) (c : x.E.w = y.E.w) (m : x.C.w = y.C.w) : Parallel x y := by
  by_cases a : x.A.w = x.E.w
  · rcases le_total x.p x.s with p|p <;> rcases le_total y.p y.s with s|s
    · exact sorted_equal t a b (a.trans c) m p s
    · exact (sorted_equal t.turn.reverse ((a.trans c).symm.trans b)
        (a.trans c).symm c.symm m.symm s p).flip.turn
    · exact (sorted_equal t.reverse a.symm (a.symm.trans b) c m p s).flip
    · exact (sorted_equal t.paired_reverse a.symm c (a.symm.trans b) m p s).flip.turn.flip.turn
  have h := untied t b c a
  by_cases v : x.p = x.s
  · exact flat t h.a.gap h.e.gap v
  exact Or.inl (align t h v)

end Avenue


end Atlas
end LeafSplit
end

/- Inward -/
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

namespace Avenue
open Patch


variable {u : K} {i : ℕ}

def rind (u : K) (x : Plan) :=
  (1+strike u x.A x.p)*(1+strike u x.E x.s)

def deep (u : K) (x : Plan) := drop u x .path - rind u x

lemma deep_read (t : Contest G H .path .path x y) (f : Spin.Free u) (z : u ≠ 0)
    (a : rind u x = rind u y) : deep u x = deep u y := by
  rw [deep,deep,a,series t f z]

lemma rind_turn (u : K) (x : Plan) : rind u x.reverse = rind u x := mul_comm _ _

lemma rind_eq (u : K) (a : x.A = y.A) (b : x.E = y.E)
    (p : x.p = y.p) (s : x.s = y.s) : rind u x = rind u y := by
  rw [rind,rind,a,b,p,s]

set_option maxHeartbeats 1500000 in
lemma deep_low (x : Plan) (u : K) (a : i ≤ x.A.w+x.B.w) (b : i ≤ x.E.w+x.D.w) :
    coeff i (deep u x) =
      assign i (x.A.w+x.B.w) (chase u x.A x.B x.p x.q) +
      assign i (x.E.w+x.D.w) (chase u x.E x.D x.s x.r) := by
  have p := x.A.pos
  have m := x.C.pos
  have s := x.E.pos
  have y : X^(x.A.w+x.E.w) *
      ((disc u x.A.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.s-1)) =
      strike u x.A x.p * strike u x.E x.s := by
    rw [pow_add,strike,strike]
    ring
  rw [deep,path_drop,y,rind,one_add_mul,mul_add,mul_one]
  simp (disch := omega) only [map_add,map_sub,above,add_zero,follow_at u a,follow_at u b]
  abel

lemma deep_first (u : K) (b : x.A.w+x.B.w < x.E.w+x.D.w) :
    coeff (x.A.w+x.B.w) (deep u x) = chase u x.A x.B x.p x.q := by
  rw [deep_low x u le_rfl b.le,assign_eq,assign_ne b.ne.symm,add_zero]

lemma chase_tip (s t : Site) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Tip (chase (pin K) s t p q) (-((p+q:ℕ):ℤ)) 1 := by
  have r := Tip.lead (K:=K) t hq
  have a := (Tip.level (K:=K) s.good).unit_inv
  have g := (a.twist ((Tip.degree p).inv one_ne_zero)).times r
  rw [one_mul,inv_one,one_mul,← neg_add,← Nat.cast_add] at g
  unfold chase
  rw [mul_right_comm _ _ ((pin K^p)⁻¹),mul_assoc _ (Spin.level (pin K) t.L)⁻¹]
  exact g

lemma chase_rank {a b c d : Site} {p q r s : ℕ} (g : 0 < q) (h : 0 < s)
    (e : chase (pin ℚ) a b p q = chase (pin ℚ) c d r s) : p+q = r+s := by
  have x := chase_tip (K:=ℚ) a b p g
  rw [e] at x
  have y := x.index (chase_tip c d r h) one_ne_zero one_ne_zero
  omega

lemma pair_first (t : Contest G H .path .path x y) (w : Weights x y)
    (h : x.A.w+x.B.w < x.E.w+x.D.w) (a : rind (pin ℚ) x = rind (pin ℚ) y) :
    x.p+x.q = y.p+y.q := by
  have e := congrArg (coeff (x.A.w+x.B.w)) (deep_read t pin_free pin_ne a)
  have f := h
  rw [w.a,w.b,w.d,w.e] at f
  rw [deep_first _ h,w.a,w.b,deep_first _ f] at e
  exact chase_rank x.hq y.hq e

end Avenue


end Atlas
end LeafSplit
end

/- Decks -/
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

namespace Avenue
open Patch


open Plot

def strip (x : Plan) := x.A.size+x.B.size+x.p

def sectionRead (f : ℕ → ℕ → ℤ) (x : Plan) :=
  Plot.bar f (x.body+x.span) x.total (joint x.A x.B x.p x.q)
   + Plot.bar f (x.body+x.span) x.total (joint x.E x.D x.s x.r)

def Reads (x y : Plan) := ∀ f : ℕ → ℕ → ℤ, sectionRead f x = sectionRead f y

lemma Reads.turn (h : Reads x y) : Reads y x := fun f => (h f).symm

lemma middle_reads (t : Contest G H .path .path x y)
    (a : x.A = y.A) (e : x.E = y.E) (p : x.p = y.p) (s : x.s = y.s) : Reads x y := by
  intro f
  have w := Plot.invariant f t
  simp only [Plot.trace,Plan.limbs,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,add_zero,a,e,p,s] at w
  rw [sectionRead,sectionRead,← t.body,← t.span,← t.total,a,e,p,s]
  exact add_left_cancel (add_left_cancel w)

lemma across_reads (t : Contest G H .path .path x y)
    (a : x.A = y.E) (e : x.E = y.A) (p : x.p = y.s) (s : x.s = y.p) : Reads x y := by
  intro f
  have w := Plot.invariant f t
  simp only [Plot.trace,Plan.limbs,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,add_zero,a,e,p,s] at w
  rw [sectionRead,sectionRead,← t.body,← t.span,← t.total,a,e,p,s]
  linear_combination w

lemma strip_bud (x : Plan) : (joint x.A x.B x.p x.q).base = strip x :=
  by simp only [Prong.base,joint,strip,Site.size,Multiset.sum_add]

lemma strip_last (x : Plan) : (joint x.E x.D x.s x.r).base = strip x.reverse :=
  by simp only [Prong.base,joint,strip,Plan.reverse,Site.size,Multiset.sum_add]

lemma first_strip (f : ℕ → ℤ) (g : x.A.w+x.B.w < x.E.w+x.D.w) :
    sectionRead (pay (x.A.w+x.B.w) f) x = f (strip x) := by
  have p := x.C.pos
  rw [sectionRead,bar,bar,strip_bud,strip_last]
  simp only [axis,Plan.total,pay,joint]
  split_ifs <;> omega

lemma at_strip (z : Reads x y) (g : x.A.w+x.B.w < x.E.w+x.D.w)
    (h : y.A.w+y.B.w < y.E.w+y.D.w) (e : x.A.w+x.B.w = y.A.w+y.B.w) :
    strip x = strip y := by
  have a := z (pay (x.A.w+x.B.w) (fun j => (j:ℤ)))
  rw [first_strip _ g,e,first_strip _ h] at a
  exact_mod_cast a

lemma across_center (x : Plan) : x.body+x.span - (strip x.reverse + x.r) =
    strip x+x.q+x.C.size := by simp only [Plan.body,Plan.span,strip,Plan.reverse]; omega

lemma second_strip (f : ℕ → ℤ) (g : x.A.w+x.B.w < x.E.w+x.D.w) :
    sectionRead (pay (x.A.w+x.B.w+1) f) x =
    -f (strip x+x.q) + assign (x.A.w+x.B.w+1) (x.E.w+x.D.w) (f (strip x.reverse))
      + assign 1 x.C.w (f (strip x+x.q+x.C.size)) := by
  have p := x.C.pos
  rw [sectionRead,bar,bar,strip_bud,strip_last,axis,axis,axis,axis]
  simp only [joint,across_center]
  simp only [pay,Plan.total,assign]
  split_ifs <;> omega

lemma block_two (t : x.Fits .path) (z : Reads x y) (g : x.A.w+x.B.w < x.E.w+x.D.w)
    (h : y.A.w+y.B.w < y.E.w+y.D.w) (e : x.A.w+x.B.w = y.A.w+y.B.w)
    (d : x.q ≠ y.q) :
    x.A.w+x.B.w+1 = x.E.w+x.D.w ∧ strip x.reverse = strip x+x.q := by
  have a := at_strip z g h e
  have p := x.C.bound
  have q := t.mid.2.1
  have r := x.C.pos
  have c := z (pay (x.A.w+x.B.w+1) (fun j => if j = strip x+x.q then 1 else 0))
  rw [second_strip _ g,e,second_strip _ h] at c
  have notA : strip y+y.q ≠ strip x+x.q := by omega
  have notB : strip x+x.q+x.C.size ≠ strip x+x.q := by omega
  simp only [assign,ite_true,ite_eq_right notA,ite_eq_right notB,ite_self] at c
  split_ifs at c <;> omega

end Avenue


end Atlas
end LeafSplit
end

/- Balances -/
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

namespace Avenue
open Patch


open Gleam TrivSqZeroExt DualNumber

def early (p : ℤ) : Flux := ⟨0,-p,p,0,0,p,-p,p,-p⟩
def late (p : ℤ) : Flux := ⟨-p,0,p,-p,p,p,-p,p,-p⟩
def jump (m : ℕ) := ((m:ℤ)-1)*(m-2)

set_option maxHeartbeats 2900000 in
lemma late_four (a : ℕ) (ha : 0 < a) (i : ℕ) (hi : 0 < i) (p : ℤ) :
    Gleam.grade flash 4 .path (a+1) i (i+1) (i+1) (a+1) (late p) =
      (2*a+2)*p := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠4 by decide,
    show (2:ℕ)≠4 by decide,show (3:ℕ)≠4 by decide,show (5:ℕ)≠4 by decide,
    show (6:ℕ)≠4 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Gleam.Band.combine,face_base,face_high,face_plain]
  rcases eq_or_lt_of_le (show 1 ≤ i from hi) with q|q
  · subst i
    simp (disch := omega) only [Gleam.face,ite_true,flash,late,Nat.cast_add,Nat.cast_sub,
      Nat.cast_one,Nat.cast_ofNat,Int.cast_id]
    ring
  simp (disch := omega) only [Gleam.face_high,Gleam.face_plain,flash,late,Nat.cast_add,Nat.cast_sub,
    Nat.cast_one,Nat.cast_ofNat,Int.cast_id]
  ring

set_option maxHeartbeats 2900000 in
lemma early_four (a : ℕ) (ha : 0 < a) (i : ℕ) (hi : 1 < i) (p : ℤ) :
    Gleam.grade flash 4 .path (a+1) i i (i+1) (a+1) (early p) =
      (2*((i:ℤ)-a))*p := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠4 by decide,
    show (2:ℕ)≠4 by decide,show (3:ℕ)≠4 by decide,show (5:ℕ)≠4 by decide,
    show (6:ℕ)≠4 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Gleam.Band.combine,face_base,face_high,face_plain]
  simp (disch := omega) only [Gleam.face,ite_true,flash,late,early,Nat.cast_add,Nat.cast_sub,
    Nat.cast_one,Nat.cast_ofNat,Int.cast_id]
  ring

set_option maxHeartbeats 2900000 in
lemma early_unit (a : ℕ) (ha : 0 < a) (p : ℤ) :
    Gleam.grade flash 4 .path (a+1) 1 1 2 (a+1) (early p) =
      -(a:ℤ)*(a+1)*p := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠4 by decide,
    show (2:ℕ)≠4 by decide,show (3:ℕ)≠4 by decide,show (5:ℕ)≠4 by decide,
    show (6:ℕ)≠4 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Gleam.Band.combine,face_base,face_high,face_plain]
  simp (disch := omega) only [Gleam.face,ite_true,flash,late,early,Nat.cast_add,Nat.cast_sub,
    Nat.cast_one,Nat.cast_ofNat,Int.cast_id]
  ring

set_option maxHeartbeats 2900000 in
lemma early_diag (i : ℕ) (hi : 1 < i) (p : ℤ) :
    Gleam.grade jump 4 .path (i+1) i i (i+1) (i+1) (early p) =
      -8*(i:ℤ)^2*(i-1:ℤ)^2*(i+1)*p := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠4 by decide,
    show (2:ℕ)≠4 by decide,show (3:ℕ)≠4 by decide,show (5:ℕ)≠4 by decide,
    show (6:ℕ)≠4 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Gleam.Band.combine,face_base,face_high,face_plain]
  simp (disch := omega) only [Gleam.face,ite_true,jump,early,Nat.cast_add,Nat.cast_sub,
    Nat.cast_one,Nat.cast_ofNat,Int.cast_id]
  ring

end Avenue


end Atlas
end LeafSplit
end

/- Undo -/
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

namespace Avenue
open Patch


open Gleam

structure Recoil (x y : Plan) : Prop where
  w : Weights x y
  sides : Joint x y.reverse
  level : x.A.w = x.E.w
  lt : x.B.w < x.D.w
  diff : x.p ≠ x.s
  a : x.A = y.E
  e : x.E = y.A

namespace Recoil

variable (h : Recoil x y)

lemma turn (h : Recoil x y) : Recoil y x :=
  ⟨h.w.turn,h.sides.reverse.turn,h.w.a.symm.trans (h.level.trans h.w.e),
    by rw [← h.w.b,← h.w.d]; exact h.lt,by
      have p : x.p = y.s := h.sides.p
      have s : x.s = y.p := h.sides.s
      have r := h.diff
      omega,h.e.symm,h.a.symm⟩

include h

lemma unequal : x.A.w+x.B.w < x.E.w+x.D.w := by rw [h.level]; exact Nat.add_lt_add_left h.lt _

variable (t : Contest G H .path .path x y)
include t

lemma side_span : x.p+x.q = y.p+y.q := by
  apply pair_first t h.w h.unequal
  exact (rind_eq (x:=x) (y:=y.reverse) _ h.a h.e h.sides.p h.sides.s).trans (rind_turn _ _)

lemma sides_read : Reads x y := across_reads t h.a h.e h.sides.p h.sides.s

lemma near : strip x = strip y :=
  at_strip (h.sides_read t) h.unequal h.turn.unequal (by rw [h.w.a,h.w.b])

lemma far : x.D.w = x.B.w+1 ∧ strip x.reverse = strip x+x.q := by
  have p : x.p = y.s := h.sides.p
  have s : x.s = y.p := h.sides.s
  have e := h.side_span t
  have r := h.diff
  obtain ⟨m,n⟩ := block_two t.row (h.sides_read t) h.unequal h.turn.unequal
    (by rw [h.w.a,h.w.b]) (by omega)
  have d := h.level
  exact ⟨by omega,n⟩

lemma amounts :
    let k := (x.p:ℤ) - y.p
    let a := (x.A.size:ℤ) - y.A.size
    change x y = ⟨a,-k-a,k,a,-a,k,-k,k,-k⟩ := by
  have lx := h.near t
  have rx := (h.far t).2
  have ry := (h.turn.far t.turn).2
  have p := h.sides
  have z := h.side_span t
  have b := t.body
  simp only [strip,Plan.reverse] at lx rx ry
  obtain ⟨j,m,n,g⟩ := p
  simp only [Plan.reverse] at j m n g
  simp only [Plan.body] at b
  simp only [change,Flux.mk.injEq]
  have r : x.A.size = y.E.size := congrArg Site.size h.a
  have v : x.E.size = y.A.size := congrArg Site.size h.e
  refine ⟨trivial,?_,?_,?_,?_,trivial,?_,?_,?_⟩ <;> omega

lemma equations (f : ℕ → ℤ) :
    let k := (x.p:ℤ) - y.p
    let a := (x.A.size:ℤ) - y.A.size
    f x.C.w*k + f x.D.w*a = f x.B.w*(k+a) := by
  have g := t.moment_eq f
  simp only [Plan.contacts,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,moment,Knot.all,Multiset.sum_add,Multiset.sum_zero,
    Nat.cast_add,Nat.cast_zero,← h.w.a,← h.w.b,← h.w.c,← h.w.d,← h.w.e,← h.level] at g
  have l := h.amounts t
  simp only [change,Flux.mk.injEq,Site.size] at l ⊢
  obtain ⟨_,b,c,d,e,_,q,r,s⟩ := l
  linear_combination g - f x.B.w * b - f x.C.w * c - f x.D.w*d - f x.A.w*e
    - (f x.B.w + f x.C.w) * q - (f x.C.w + f x.D.w) * r
    - (f x.D.w + f x.A.w) * s

end Recoil

end Avenue


end Atlas
end LeafSplit
end

/- Untwist -/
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

namespace Avenue
open Patch


open Gleam
namespace Recoil

variable (h : Recoil x y) (t : Contest G H .path .path x y)
include h t

lemma choice :
    (x.C.w = x.B.w ∧ change x y = early ((x.p:ℤ)-y.p)) ∨
    (x.C.w = x.D.w ∧ change x y = late ((x.p:ℤ)-y.p)) := by
  have u := h.equations t (fun i => if i = x.B.w then 1 else 0)
  have v := h.equations t (fun i => if i = x.D.w then 1 else 0)
  have g := h.lt
  have f := h.diff
  have s : x.s = y.p := h.sides.s
  simp only [ite_true,ite_eq_right g.ne,ite_eq_right g.ne.symm,one_mul,zero_mul] at u v
  rw [h.amounts t]
  simp only [early,late,Flux.mk.injEq]
  simp only [and_true,true_and]
  split_ifs at u v <;> omega

lemma ruled : False := by
  have u := h.diff
  have s : x.s = y.p := h.sides.s
  have f : (x.p:ℤ)-y.p ≠ 0 := by omega
  have a := x.A.pos
  have i := x.B.pos
  have d := (h.far t).1
  have g := graded t h.w (f:=flash) (by simp [flash]) 4
  have e := graded t h.w (f:=jump) (by simp [jump]) 4
  rw [t.row.fst,t.row.last,← h.level,t.row.mid.1,t.row.mid.2.1,t.row.mid.2.2,d] at g e
  rcases h.choice t with ⟨c,b⟩|⟨c,b⟩
  · rw [c,b] at g e
    rcases eq_or_lt_of_le (show 1 ≤ x.B.w from i) with z|z
    · rw [← z,early_unit _ a] at g
      exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) f g
    rw [early_four _ a _ z] at g
    have j : x.A.w = x.B.w := by
      have q := (mul_eq_zero.mp g).resolve_right f
      omega
    rw [j,early_diag _ z] at e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))) (by omega)) f e
  · rw [c,d,b,late_four _ a _ i] at g
    exact mul_ne_zero (by omega) f g

end Recoil

lemma untwist (t : Contest G H .path .path x y) (w : Weights x y)
    (a : x.A.w = x.E.w) (j : Joint x y.reverse) (d : x.p ≠ x.s)
    (m : x.B.w < x.D.w) : False := by
  have v := t.turn.reverse.turn
  have b : x.A.w = y.reverse.A.w := a.trans w.e
  have c : x.A.w = y.reverse.E.w := w.a
  obtain ⟨l,r⟩ := equal_packets v a b c j.p j.s d
  exact Recoil.ruled ⟨w,j,a,m,d,l,r⟩ t

theorem orient_sides (t : Contest G H .path .path x y) (w : Weights x y)
    (j : Joint x y.reverse) (d : x.p ≠ x.s) : Weights x y.reverse := by
  have a : x.A.w = x.E.w := by
    by_contra g
    have h := untied t w.a w.e g
    have s : x.s = y.p := j.s
    exact d (h.a.gap.trans s.symm)
  have b : x.B.w = x.D.w := by
    rcases lt_trichotomy x.B.w x.D.w with m|m|m
    · exact (untwist t w a j d m).elim
    · exact m
    · exact (untwist t.paired_reverse w.reverse a.symm j.reverse d.symm m).elim
  exact ⟨a.trans w.e,b.trans w.d,w.c,b.symm.trans w.b,a.symm.trans w.a⟩

end Avenue


end Atlas
end LeafSplit
end

/- Dial -/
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

namespace Dial

abbrev FieldU := Tube ℚ
abbrev U := pin ℚ
variable {L M A₁ A₂ B₁ B₂ : Block} {j d : ℕ}


def base (L : Block) := (Spin.level U L)⁻¹

def inc (L M : Block) (d : ℕ) : ℚ := (L.count d:ℚ) - M.count d

lemma base_ne (m : TwigTree.good L) : base L ≠ 0 := (Tip.level m).unit_inv.atOne
lemma base_tip (m : TwigTree.good L) : Tip (base L) 0 1 := (Tip.level m).unit_inv

lemma base_add (L M : Block) : base (L+M) = base L * base M := by
  simp only [base,Spin.level,Multiset.map_add,Multiset.prod_add,mul_inv]

lemma base_empty : base 0 = 1 := by simp [base,Spin.level]

lemma base_cons (j : ℕ) (L : Block) :
    base (j ::ₘ L) = (1-U^j)⁻¹ * base L := by simp [base,Spin.level,mul_inv,mul_comm]

lemma base_single (j : ℕ) : base (j ::ₘ 0) = (1-U^j)⁻¹ := by rw [base_cons,base_empty,mul_one]

lemma base_unique (m : TwigTree.good L) (n : TwigTree.good M) (e : base L = base M) : L = M :=
  level_injective m n (inv_injective e)

lemma base_delta (m : TwigTree.good L) (n : TwigTree.good M)
    (h : ∀ i < d, L.count i = M.count i) :
    Tip (base L - base M) d (inc L M d) := by
  have p := Tip.one (K:=ℚ)
  have g : Tip (Spin.level U M - Spin.level U L) d (inc L M d) := by
    simpa only [Spin.level,Spin.cuts,inc,mul_one,one_mul,U] using p.delta m n h
  have a := (g.mul (base_tip m)).mul (base_tip n)
  simp only [mul_one] at a
  have e : (Spin.level U M - Spin.level U L) * base L * base M = base L - base M := by
    unfold base
    field_simp [Spin.level_ne pin_free m,Spin.level_ne pin_free n]
  rwa [e] at a

structure Meter where
  front : Block → FieldU
  rate : Block → FieldU
  at_one : ∀ (j : ℕ), 0 < j → Tip (rate (j ::ₘ 0)) j 1
  unit : rate 0 = 0
  times : ∀ {L M : Block}, TwigTree.good L → TwigTree.good M →
    rate (L+M) = rate L * base M + front L * rate M
  level : ∀ {L : Block}, TwigTree.good L → Tip (front L) 0 1
  first : ∀ {L M : Block} {d : ℕ}, TwigTree.good L → TwigTree.good M →
    (∀ i < d, L.count i = M.count i) → Tip (front L-front M) d (inc L M d)

namespace Meter
variable (s : Meter)

lemma single (h : 0 < j) (m : TwigTree.good L) :
    s.rate (j ::ₘ L) = s.rate (j ::ₘ 0)*base L + s.front (j ::ₘ 0)*s.rate L := by
  have a : TwigTree.good (j ::ₘ 0) := by simpa [TwigTree.good] using h
  have e : j ::ₘ L = (j ::ₘ (0:Block))+L := by simp
  rw [e,s.times a m]

lemma starts (m : TwigTree.good L) (r : ∀ j ∈ L, d ≤ j) :
    Tip (s.rate L) d (L.count d:ℚ) := by
  induction L using Multiset.induction_on with
  | empty => rw [s.unit,Multiset.count_zero,Nat.cast_zero]; exact Tip.empty _
  | cons j L ih =>
    have x := m j (by simp)
    have a : TwigTree.good (j ::ₘ 0) := by simpa [TwigTree.good] using x
    have b : TwigTree.good L := fun i e => m i (Multiset.mem_cons_of_mem e)
    have k := ih b (fun i e => r i (Multiset.mem_cons_of_mem e))
    have u := (s.at_one j x).mul (base_tip b)
    have v := (s.level a).twist k
    rw [s.single x b,Multiset.count_cons]
    rcases eq_or_lt_of_le (r j (by simp)) with rfl|g
    · simpa only [ite_true,Nat.cast_add,Nat.cast_one,one_mul,add_comm] using u.plus v
    · simpa only [ite_eq_right g.ne,Nat.cast_zero,Nat.add_zero,one_mul,zero_add] using
        (u.down (show (d:ℤ) < j by omega)).plus v

end Meter

end Dial


end Atlas
end LeafSplit
end
