import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part29
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part33

/- GleamSlope -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Slope
open Jet Coin

variable {K : Type} [Field K] {u c : K} {i : ℕ}

def weigh (u : K) (L : Block) :=
  (L.map fun j => u^j * (1-u^j)⁻¹).sum

def dye (u c : K) (L : Block) := road (arm u c) L

def scaled (u c : K) (L : Block) := weigh u L * dye u c L

def clash (u c : K) (i : ℕ) := arm u c i * arm u c⁻¹ i

lemma unit {p q : Tube K} {x a : K} (h : Sway 1 p q x a) (f : x≠0) :
    Sway 1 p⁻¹ q⁻¹ x⁻¹ (-a*x⁻¹*x⁻¹) := by
  have y := h.front.inv f
  have z := h.back.inv f
  rw [neg_zero] at y z
  refine ⟨y,z,?_⟩
  have eq : p⁻¹-q⁻¹ = (0-(p-q))*p⁻¹*q⁻¹ := by
    have hp := h.front.ne f
    have hq := h.back.ne f
    field_simp
    ring
  rw [eq]
  have t := (Tip.empty 1).minus h.diff
  rw [zero_sub] at t
  simpa only [zero_sub] using (t.mul y).mul z

lemma ray (g : OpenAt u c) (m : 0 < i) :
    Sway 1 ((onset u c).ray i) (dot (arm u c i)) (arm u c i)
      (-(1-c) * (u^i*(1-u^i)⁻¹*arm u c i)) := by
  have a := Tip.one.minus ((alpha_tip c).mul ((Tip.along u).pow i))
  rw [one_mul] at a
  have b : Sway 1 (1-alpha c * dot u^i) (dot (1-u^i)) (1-u^i) ((1-c)*u^i) := by
    refine ⟨a,Tip.along _,?_⟩
    have e : 1-alpha c * dot u^i-dot (1-u^i) = (pin K)^1*dot ((1-c)*u^i) := by
      simp only [alpha,map_sub,map_one,map_mul,map_pow,pow_one]
      ring
    rw [e]
    simpa using (Tip.degree (K:=K) 1).mul (Tip.along ((1-c)*u^i))
  have t := (unit b (g.free i m)).times (Sway.fixed (Tip.along (1-c*u^i)))
  simp only [arm,onset,Paint.bath,rel_c g.cz,div_eq_mul_inv,map_mul,map_sub,
    map_inv₀,map_one,map_pow] at t ⊢
  rw [mul_comm (1-c*u^i),mul_comm (1-dot c*dot u^i)]
  convert t using 1
  ring

lemma packet (g : OpenAt u c) {L : Block} (m : TwigTree.good L) :
    Sway 1 ((onset u c).dye L) (dot (dye u c L)) (dye u c L)
      (-(1-c) * scaled u c L) := by
  unfold scaled
  induction L using Multiset.induction_on with
  | empty =>
    simpa only [dye,road,weigh,Paint.dye,Multiset.map_zero,Multiset.prod_zero,
      Multiset.sum_zero,map_one,zero_mul,mul_zero] using (Sway.one (K:=K) (i:=1))
  | cons j L ih =>
    have x := ray g (m j (by simp))
    have y := ih (fun l h => m l (Multiset.mem_cons_of_mem h))
    simp only [Paint.dye,dye,road,weigh,Multiset.map_cons,Multiset.prod_cons,
      Multiset.sum_cons,map_mul] at y ⊢
    convert x.times y using 1
    ring

lemma join (g : OpenAt u c) (m : 0 < i) :
    Tip (tie (onset u c) i) 0 (clash u c i) := by
  have e := (rel_tip g.cz).mul ((g.boundary m).pow 2)
  have ne : (arm u c⁻¹ i)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero (g.live _ m) (g.free _ m))
  have t := (g.edge m).div e (mul_ne_zero (inv_ne_zero g.cz) (pow_ne_zero _ ne))
  rw [sub_zero] at t
  convert t using 1 <;> try rfl
  unfold clash arm
  have a := g.live _ m
  have b := g.free _ m
  have d := g.cz
  rw [show c⁻¹-u^i=c⁻¹*(1-c*u^i) by rw [mul_sub,mul_one,← mul_assoc,inv_mul_cancel₀ d,one_mul]]
  generalize 1-c*u^i = z
  generalize 1-c⁻¹*u^i = w at a ⊢
  generalize 1-u^i = v at b ⊢
  field_simp

lemma weight (L : Block) : weigh Probe.V L=Jet.dot (Dial.speed L) := by
  induction L using Multiset.induction_on with
  | empty => simp [weigh,Dial.speed]
  | cons j L ih =>
    simp only [weigh,Probe.V,Probe.U,Dial.speed,Dial.U,Multiset.map_cons,Multiset.sum_cons,
      map_add,map_mul,map_inv₀,map_sub,map_one,map_pow] at ih ⊢
    rw [ih]

lemma trial (L : Block) : scaled Probe.V (Probe.near 1) L=Dial.massTrial L := by
  rw [scaled,weight]
  rfl

end Slope

end LeafSplit.Atlas.Gleam
end

/- GleamRising -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Slope
open Jet Coin

def triple (t a b e h d : R) :=
  (a+b+t*a*b)*(1+d)+(1+t*a)*(1+t*b)*e*(1+h*d)

def spread (t a b c d e h l : R) :=
  triple t a b e h d + c * triple t (h*a) (h*b) e h (l*d)

def center (c d l : R) := 1+d+c*(1+l*d)

lemma decompose (t a b c d e h l : R) :
    mix .fork ⟨t*a,t*b,c,d,t*e⟩ ⟨h,h,l,h⟩ =
    center c d l + t*spread t a b c d e h l := by
  simp only [mix,wing,center,spread,triple]
  ring

variable {K : Type} [Field K] {u c : K} {i g r w : ℕ}

section Local

variable {T A B C D E H L : Tube K}
variable {a b d e h l x y z j : K}

lemma resting (p : Tip T 0 0) (i : Tip A 0 a) (k : Tip B 0 b)
    (m : Tip E 0 e) (q : Tip H 0 h) (o : Tip D 0 0) :
    Tip (triple T A B E H D) 0 (a+b+e) := by
  have r := ((i.plus k).plus ((p.mul i).mul k)).mul (Tip.one.plus o)
  have s := (((Tip.one.plus (p.mul i)).mul (Tip.one.plus (p.mul k))).mul m).mul
    (Tip.one.plus (q.mul o))
  simpa only [triple,zero_mul,mul_zero,add_zero,mul_one,one_mul] using r.plus s

lemma low (p : Sway 1 T 0 0 0)
    (i : Sway 1 A (dot a) a x) (k : Sway 1 B (dot b) b y) (m : Sway 1 E (dot e) e z)
    (q : Tip H 0 h) (o : Sway 1 D 0 0 d) :
    Sway 1 (triple T A B E H D) (dot (a+b+e)) (a+b+e)
      (x+y+z+(a+b+h*e)*d) := by
  have r := ((i.plus k).plus ((p.times i).times k)).times o.raise
  have s := (((Sway.one.plus (p.times i)).times (Sway.one.plus (p.times k))).times m).times
    (o.tie q).raise
  have v := r.plus s
  simp only [zero_mul,mul_zero,add_zero,mul_one,one_mul] at v
  rw [map_add,map_add]
  convert v using 1 <;> try rfl
  ring

lemma high (p : Sway 1 T 0 0 0)
    (i : Sway 1 A (dot a) a x) (k : Sway 1 B (dot b) b y) (m : Sway 1 E (dot e) e z)
    (q : Tip H 0 h) (o : Sway 1 D 0 0 d) (s : Sway 1 C 0 0 j) (v : Tip L 0 l) :
    Sway 1 (spread T A B C D E H L) (dot (a+b+e)) (a+b+e)
      (x+y+z+(a+b+h*e)*d+(h*a+h*b+e)*j) := by
  have w := resting p.front (q.mul i.front) (q.mul k.front) m.front q (o.tie v).front
  have z := (low p i k m q o).plus (s.tie w)
  simp only [mul_zero,add_zero] at z
  rw [spread,mul_comm C]
  exact z

end Local

def brush (p : Paint K) (g w : ℕ) := -p.r*p.t^w*p.boundary g

def glow (u c : K) (g : ℕ) := -c⁻¹ * (arm u c⁻¹ g)⁻¹

lemma brush_tip (v : OpenAt u c) (m : 0 < g) (w : ℕ) :
    Tip (brush (onset u c) g w) w (glow u c g) := by
  have p := (Tip.empty 0).minus (rel_tip v.cz)
  rw [zero_sub,zero_sub] at p
  simpa only [brush,onset,Paint.bath,glow,mul_one] using
    (p.twist (Tip.degree w)).mul (v.boundary m)

lemma glow_ne (v : OpenAt u c) (m : 0 < g) : glow u c g≠0 :=
  mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero v.cz))
    (inv_ne_zero (div_ne_zero (v.live _ m) (v.free _ m)))

def flash (u c : K) (s : Site) (I : Block) :=
  if s.w=1 then -c⁻¹*intens u c s I else 0

lemma shine (v : OpenAt u c) (s : Site) {I : Block} (m : TwigTree.good I) :
    Sway 1 (activity (onset u c) s I) 0 0 (flash u c s I) := by
  have f := v.vertex s m
  have n := s.pos
  refine ⟨f.down (by omega),Tip.empty 0,?_⟩
  rw [sub_zero,flash]
  split_ifs with h
  · simpa only [h,Nat.cast_one] using f
  exact f.down (by omega)

structure Group (x : Plan) (w g r : ℕ) : Prop where
  a : x.A.w=w
  b : x.B.w=w
  e : x.E.w=w
  p : x.p=g
  q : x.q=g
  u : x.r=r
  s : x.s=g

def cList (g r : ℕ) : Block := g ::ₘ g ::ₘ r ::ₘ 0
def dList (g r : ℕ) : Block := r ::ₘ g ::ₘ 0

def pieces (p : Paint K) (x : Plan) (w g r : ℕ) :=
  spread (brush p g w) (p.dye x.A.L) (p.dye x.B.L)
    (activity p x.C (cList g r)) (activity p x.D (dList g r))
    (p.dye x.E.L) (tie p g) (tie p r)

def middle (p : Paint K) (x : Plan) (g r : ℕ) :=
  center (activity p x.C (cList g r)) (activity p x.D (dList g r)) (tie p r)

def sum (F : Block → K) (x : Plan) := F x.A.L + F x.B.L + F x.E.L
def paint (u c : K) (x : Plan) := sum (dye u c) x

def surge (u c : K) (x : Plan) (g r : ℕ) :=
  let A := dye u c x.A.L
  let B := dye u c x.B.L
  let E := dye u c x.E.L
  let k := clash u c g
  (-(1-c))*sum (scaled u c) x +
    (A+B+k*E)*flash u c x.D (dList g r) +
    (k*A+k*B+E)*flash u c x.C (cList g r)

variable {x y : Plan}

lemma Group.gpos (h : Group x w g r) : 0 < g := h.p ▸ x.hp
lemma Group.rpos (h : Group x w g r) : 0 < r := h.u ▸ x.hr

lemma Group.form (h : Group x w g r) (p : Paint K) :
    score p x .fork = middle p x g r + brush p g w*pieces p x w g r := by
  have leaf (s : Site) (z : s.w=w) :
      activity p s (g ::ₘ 0)=brush p g w*p.dye s.L := by
    simp only [activity,road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
      Multiset.prod_zero,mul_one,z,brush]
    ac_rfl
  simp only [score,seats,links,h.p,h.q,h.u,h.s,leaf x.A h.a,leaf x.B h.b,leaf x.E h.e]
  exact decompose _ _ _ _ _ _ _ _

lemma Group.early (h : Group x w g r) (m : 1 < w) (v : OpenAt u c) :
    Sway 1 (pieces (onset u c) x w g r) (dot (paint u c x)) (paint u c x) (surge u c x g r) := by
  have b := brush_tip v h.gpos w
  have p : Sway 1 (brush (onset u c) g w) 0 0 0 :=
    ⟨b.down (by omega),Tip.empty 0,by rw [sub_zero]; exact b.down (by omega)⟩
  have t := high p (packet v x.A.good) (packet v x.B.good) (packet v x.E.good)
    (join v h.gpos) (shine v x.D (Probe.pair_good h.rpos h.gpos))
    (shine v x.C (Probe.three_good h.gpos h.gpos h.rpos)) (join v h.rpos)
  simp only [surge,sum,mul_add]
  exact t

end Slope

end LeafSplit.Atlas.Gleam
end
