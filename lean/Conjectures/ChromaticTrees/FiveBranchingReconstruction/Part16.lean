import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part15
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part14
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part11

/- Bipair -/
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

namespace Gauge


variable {I J : Block} {s t v w : Site}

lemma road_plus (f : ℕ → R) (l m : Block) : road f (l+m) = road f l * road f m :=
  by rw [road,road,road,Multiset.map_add,Multiset.prod_add]

lemma pair_prod (I J : Block) (e : s.L+t.L = v.L+w.L) :
    stamp s I * stamp t J = stamp v I * stamp w J := by
  simp only [stamp,intens]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (road _ v.L),← road_plus,e,road_plus]

lemma twins {a b f g : K} (m : a+b = f+g) (u : a*b = f*g) :
    (a = f ∧ b = g) ∨ (a = g ∧ b = f) := by
  have e : (a-f)*(a-g) = 0 := by linear_combination a*m - u
  rcases mul_eq_zero.mp e with h|h
  · have j := sub_eq_zero.mp h
    exact Or.inl ⟨j,by rw [j] at m; exact add_left_cancel m⟩
  have j := sub_eq_zero.mp h
  exact Or.inr ⟨j,by rw [j,add_comm] at m; exact add_right_cancel m⟩

def Pair (s t v w : Site) (I J : Block) :=
  (s = v ∧ t = w) ∨ (s = w ∧ t = v ∧ I = J)

lemma paired (m : TwigTree.good I) (n : TwigTree.good J)
    (a : s.w = v.w) (b : t.w = w.w) (e : s.L+t.L = v.L+w.L) (h : s.w = t.w)
    (g : stamp s I + stamp t J = stamp v I + stamp w J) :
    Pair s t v w I J := by
  rcases twins g (pair_prod I J e) with ⟨r,z⟩|⟨r,z⟩
  · exact Or.inl ⟨Site.eq a (unique m m r).1,Site.eq b (unique n n z).1⟩
  exact Or.inr ⟨Site.eq (h.trans b) (unique m n r).1,
    Site.eq (h.symm.trans a) (unique n m z).1,(unique m n r).2⟩

def CanRead (s t v w : Site) (I J : Block) :=
  ∀ j, j ≤ s.w → j ≤ t.w →
    assign j s.w (stamp s I) + assign j t.w (stamp t J) =
      assign j v.w (stamp v I) + assign j w.w (stamp w J)

theorem deal (m : TwigTree.good I) (n : TwigTree.good J)
    (a : s.w = v.w) (b : t.w = w.w) (e : s.L+t.L = v.L+w.L)
    (h : CanRead s t v w I J) : Pair s t v w I J := by
  rcases lt_trichotomy s.w t.w with g|g|g
  · have r := h _ le_rfl g.le
    rw [← a,← b,assign_eq,assign_eq,assign_ne g.ne.symm,assign_ne g.ne.symm,add_zero,add_zero] at r
    have u := (unique m m r).1
    rw [u] at e
    exact Or.inl ⟨Site.eq a u,Site.eq b (add_left_cancel e)⟩
  · have r := h _ le_rfl g.le
    simp only [← a,← b,g,assign_eq] at r
    exact paired m n a b e g r
  have r := h _ g.le le_rfl
  rw [← a,← b,assign_eq,assign_eq,assign_ne g.ne.symm,assign_ne g.ne.symm,zero_add,zero_add] at r
  have u := (unique n n r).1
  rw [u] at e
  exact Or.inl ⟨Site.eq a (add_right_cancel e),Site.eq b u⟩

theorem exact_one (m : TwigTree.good I) (a : s.w = v.w)
    (r : stamp s I = stamp v I) : s = v := Site.eq a (unique m m r).1

end Gauge
end Coin


end Atlas
end LeafSplit
end

/- Panel -/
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

structure Panel (G H : SimpleGraph (Fin n)) (k : Lens.Topology) (x y : Plan) : Prop where
  t : Contest G H k k x y
  w : Weights x y
  j : Joint x y

def byWeight (x : Plan) (i : ℕ) :=
  assign i x.A.w x.A.L + assign i x.B.w x.B.L + assign i x.C.w x.C.L +
  assign i x.D.w x.D.L + assign i x.E.w x.E.L

def Known (x y : Plan) (m : Mask) :=
  (m.a = false → x.A = y.A) ∧ (m.b = false → x.B = y.B) ∧
  (m.c = false → x.C = y.C) ∧ (m.d = false → x.D = y.D) ∧ (m.e = false → x.E = y.E)

namespace Panel

lemma turn (h : Panel G H k x y) : Panel H G k y x := ⟨h.t.turn,h.w.turn,h.j.turn⟩
lemma reverse (h : Panel G H .path x y) : Panel G H .path x.reverse y.reverse :=
  ⟨h.t.paired_reverse,h.w.reverse,h.j.reverse⟩
lemma swap (h : Panel G H .fork x y) : Panel G H .fork x.swap y.swap :=
  ⟨h.t.paired_swap,h.w.swap,h.j.swap⟩

lemma equal (h : Panel G H k x y) (a : x.A = y.A) (b : x.B = y.B)
    (c : x.C = y.C) (d : x.D = y.D) (e : x.E = y.E) : Nonempty (G ≃g H) :=
  h.t.equal h.j a b c d e

variable (h : Panel G H k x y) {m : Mask} {i : ℕ}
include h

set_option maxHeartbeats 1000000 in
lemma bags (i : ℕ) : byWeight x i = byWeight y i := by
  have regroup (a b c d e u v z w m : Block) :
      a+u + (b+v + (c+z + (d+w + (e+m)))) = (a+b+c+d+e)+(u+v+z+w+m) := by ac_rfl
  have r := h.t.rows i
  cases k <;>
    simp only [rowBag,Plan.contacts,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
      Multiset.sum_zero,selectAt,Knot.all,assigned_add,add_zero,h.j.p,h.j.q,h.j.r,h.j.s,
      h.w.a,h.w.b,h.w.c,h.w.d,h.w.e,byWeight] at r ⊢
  all_goals
    simp only [regroup] at r
    exact add_right_cancel r

lemma keep (p : Paint K) (o : Known x y m) : board p x k m = board p y k m := by
  have r (b : Bool) (u v : Site) (a : b = false → u = v) (I : Block) :
      hold b (activity p u I) = hold b (activity p v I) := by
    cases b
    · rw [a rfl]
    · rfl
  have w : rest m (colors p x k) = rest m (colors p y k) := by
    cases k <;> simp only [Coin.rest,colors,seats,h.j.p,h.j.q,h.j.r,h.j.s,
      r _ _ _ o.1,r _ _ _ o.2.1,r _ _ _ o.2.2.1,r _ _ _ o.2.2.2.1,r _ _ _ o.2.2.2.2]
  rw [board,board,w,links,links,h.j.p,h.j.q,h.j.r,h.j.s]

lemma issue (a : Allowed m x i) : Allowed m y i :=
  ⟨fun e => (a.a e).trans h.w.a.le,fun e => (a.b e).trans h.w.b.le,
   fun e => (a.c e).trans h.w.c.le,fun e => (a.d e).trans h.w.d.le,
   fun e => (a.e e).trans h.w.e.le⟩

lemma read {u c : K} (g : OpenAt u c) (o : Known x y m) (a : Allowed m x i) :
    response u c x k m i = response u c y k m i :=
  g.read h.t a (h.issue a) (h.keep _ o)

end Panel

end Atlas
end LeafSplit
end

/- GleamProbe -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Probe
open Jet Coin Beacon Layers

abbrev Base := Tube ℚ
abbrev Outer := Tube Base
abbrev U := pin ℚ
abbrev V := Jet.dot U

/-- The activation parameter varies independently of the edge variable. -/
def near (a : Base) := Jet.dot a + pin Base
def current (a : Base) (s : Site) (I : Block) := intens V (near a) s I

lemma pin_tip (K : Type) [Field K] : Tip (pin K) 1 1 := by
  simpa only [pow_one,Nat.cast_one] using (Tip.degree (K:=K) 1)

lemma offset (a : Base) : Tip (near a) 0 a :=
  (Tip.along a).plus_right (pin_tip Base) (by decide)

lemma near_ne (a b : Base) : near a ≠ Jet.dot b := by
  intro e
  have z := offset a
  rw [e] at z
  have k := z.unique (Tip.along b)
  rw [near,k] at e
  exact pin_ne (add_left_cancel (e.trans (add_zero _).symm))

theorem valid (a : Base) : OpenAt V (near a) := by
  have z : near a ≠ 0 := by rw [← map_zero Jet.dot]; exact near_ne _ _
  refine ⟨dot_free pin_free,z,?_,(near_ne a U).symm,?_⟩
  · rw [← map_one Jet.dot]
    exact near_ne _ _
  intro i _
  have g : near a ≠ V^i := by rw [show V^i=Jet.dot (U^i) from (map_pow _ _ _).symm]; exact near_ne _ _
  intro e
  have j := congrArg (near a * ·) (sub_eq_zero.mp e)
  rw [mul_one,← mul_assoc,mul_inv_cancel₀ z,one_mul] at j
  exact g j

variable {I J : Block} {i j : ℕ} {s t : Site}

lemma link (a : Base) (i : ℕ) :
    (arm V (near a)⁻¹ i)⁻¹ = near a*(1-V^i)/(near a - V^i) := by
  have z := (valid a).cz
  rw [inv_arm,← mul_div_mul_left _ _ z,mul_sub (near a) 1 ((near a)⁻¹*V^i),
    mul_one,← mul_assoc,mul_inv_cancel₀ z,one_mul]

lemma arm_tip (a : Base) (h : 0< i) : Tip (arm V (near a) i) 0 (arm U a i) := by
  have f := (Tip.along U).pow i
  have p := (Tip.one.minus ((offset a).mul f)).div (Tip.one.minus f) (pin_free i h)
  rw [sub_zero] at p
  exact p

lemma packet (s : Site) (a : Base) :
    Tip (road (arm V (near a)) s.L) 0 (Jet.ratio a 1 U s.L) := by
  have e := dyer (fun _ j => arm_tip a j) s.good
  suffices w : ∀ L : Block, road (arm U a) L = Jet.ratio a 1 U L by
    rwa [← w]
  intro L
  induction L using Multiset.induction_on with
  | empty => simp [road,Jet.ratio,Spin.cuts]
  | cons i L ih =>
    simp only [road,Jet.ratio,Spin.cuts,Multiset.map_cons,Multiset.prod_cons,one_mul] at ih ⊢
    rw [ih,arm,div_mul_div_comm]

def prefixFactor (i : ℕ) := 1-(U^i)⁻¹
def head (s : Site) (I : Block) := (Spin.level U s.L)⁻¹ * road prefixFactor I

lemma zero_point : near 0 = pin Base := by rw [near,map_zero,zero_add]

lemma edge0 (_h : 0< i) : Tip (arm V (near 0)⁻¹ i)⁻¹ 1 (prefixFactor i) := by
  have a := (Tip.along U).pow i
  have u : U^i ≠ 0 := pow_ne_zero _ pin_ne
  have e := ((pin_tip Base).mul (Tip.one.minus a)).div
    ((offset 0).minus a) (by rw [zero_sub]; exact neg_ne_zero.mpr u)
  rw [one_mul,zero_sub,sub_zero,← zero_point] at e
  rw [link,prefixFactor,show 1-(U^i)⁻¹ = (1-U^i)/(-U^i) by field_simp; ring]
  exact e

lemma edgeRow (h : TwigTree.good I) :
    Tip (road (fun i => (arm V (near 0)⁻¹ i)⁻¹) I) I.card (road prefixFactor I) := by
  induction I using Multiset.induction_on with
  | empty => simp only [road,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,
      Nat.cast_zero]; exact Tip.one
  | cons i I ih =>
    have a := ih (fun j e => h _ (Multiset.mem_cons_of_mem e))
    simp only [road,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      Nat.cast_add,Nat.cast_one]
    rw [add_comm]
    exact (edge0 (h i (by simp))).times a

theorem tip0 (s : Site) (h : TwigTree.good I) :
    Tip (current 0 s I) I.card (head s I) := by
  have a := (packet s 0).twist (edgeRow h)
  have e : Jet.ratio 0 1 U s.L = (Spin.level U s.L)⁻¹ := by
    simp [Jet.ratio,Spin.cuts,Spin.level]
  rw [e] at a
  exact a

lemma factor_tip (h : 0< i) : Tip (prefixFactor i) (-(i:ℤ)) (-1) := by
  have f := (Tip.degree (K:=ℚ) i).inv one_ne_zero
  have p := (Tip.one.down (show -(i:ℤ)<0 by omega)).minus f
  rw [inv_one,zero_sub] at p
  exact p

lemma road_tip (h : TwigTree.good I) :
    Tip (road prefixFactor I) (-(I.sum:ℤ)) ((-1:ℚ)^I.card) := by
  induction I using Multiset.induction_on with
  | empty =>
    simp only [road,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,
      Multiset.sum_zero,Nat.cast_zero,neg_zero,pow_zero]
    exact Tip.one
  | cons i I ih =>
    have a := ih (fun j e => h _ (Multiset.mem_cons_of_mem e))
    simp only [road,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Multiset.sum_cons,
      Nat.cast_add,pow_succ']
    rw [neg_add]
    exact (factor_tip (h i (by simp))).times a

theorem head_tip (s : Site) (h : TwigTree.good I) :
    Tip (head s I) (-(I.sum:ℤ)) ((-1:ℚ)^I.card) := by
  simpa only [head,one_mul] using (Tip.level s.good).unit_inv.twist (road_tip h)

theorem head_ne (s : Site) (h : TwigTree.good I) : head s I ≠ 0 :=
  (head_tip s h).ne (by simp)

theorem head_sum (h : TwigTree.good I) (g : TwigTree.good J)
    (p : head s I = head t J) : I.sum = J.sum := by
  have a := head_tip s h
  rw [p] at a
  have k := a.index (head_tip t g) (by simp) (by simp)
  omega

theorem head_eq (h : TwigTree.good I) (p : head s I = head t I) : s.L = t.L := by
  have e := (road_tip h).ne (by simp)
  exact level_injective s.good t.good (inv_injective (mul_right_cancel₀ e p))

theorem read_eq (h : TwigTree.good I) (p : current 0 s I = current 0 t I) : s.L=t.L := by
  have z := tip0 s h
  rw [p] at z
  exact head_eq h (z.unique (tip0 t h))

end Probe

end LeafSplit.Atlas.Gleam
end

/- GleamPole -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Probe
open Jet Coin Beacon Layers

variable {I J : Block} {i j k : ℕ} {s t : Site}

/-- The removable factors are separated from the principal parts. -/
def rho (i j : ℕ) := if j=i then U^i*(1-U^i) else U^i*(1-U^j)/(U^i-U^j)

def mark (i : ℕ) (L : Block) := Jet.ratio (U^i) 1 U L

def res (i : ℕ) (s : Site) (I : Block) := mark i s.L * road (rho i) I

lemma pow_ne (h : i≠j) : U^i≠U^j := by
  intro e
  have z := Tip.degree (K:=ℚ) i
  rw [e] at z
  have g := z.index (.degree j) one_ne_zero one_ne_zero
  omega

lemma rho_ne (g : 0< i) (h : 0< j) : rho i j ≠ 0 := by
  unfold rho
  split
  · exact mul_ne_zero (pow_ne_zero i pin_ne) (pin_free _ g)
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero i pin_ne) (pin_free _ h))
      (sub_ne_zero.mpr (pow_ne (by omega)))

lemma mark_tip (g : 0< i) (h : TwigTree.good I) : Tip (mark i I) 0 1 :=
  Tip.ratio (.raised g) .one h

lemma mark_add (i : ℕ) (I J : Block) : mark i (I+J) = mark i I * mark i J := by
  simp only [mark,Jet.ratio,Spin.cuts,Multiset.map_add,Multiset.prod_add,div_mul_div_comm]

lemma mark_cons (i j : ℕ) (I : Block) :
    mark i (j ::ₘ I) = arm U (U^i) j * mark i I := by
  simp only [mark,Jet.ratio,Spin.cuts,Multiset.map_cons,Multiset.prod_cons,arm,
    one_mul,div_mul_div_comm]

lemma mark_eq (g : 0< i) (h : TwigTree.good I) (k : TwigTree.good J)
    (e : mark i I=mark i J) : I=J :=
  ratio_injective k h (.raised g) .one zero_ne_one e

lemma road_ne (g : 0< i) (h : TwigTree.good I) : road (rho i) I ≠ 0 := by
  induction I using Multiset.induction_on with
  | empty => simp [road]
  | cons j I ih =>
    have a := ih (fun k e => h _ (Multiset.mem_cons_of_mem e))
    simp only [road,Multiset.map_cons,Multiset.prod_cons]
    exact mul_ne_zero (rho_ne g (h j (by simp))) a

theorem res_ne (s : Site) (h : TwigTree.good I) (g : 0< i) : res i s I ≠ 0 :=
  mul_ne_zero (mark_tip g s.good).atOne (road_ne g h)

theorem res_eq (h : TwigTree.good I) (g : 0< i)
    (e : res i s I=res i t I) : s.L=t.L :=
  mark_eq g s.good t.good (mul_right_cancel₀ (road_ne g h) e)

lemma edgePole (i j : ℕ) :
    Tip (arm V (near (U^i))⁻¹ j)⁻¹ (if j=i then -1 else 0) (rho i j) := by
  have top := (offset (U^i)).mul (Tip.one.minus ((Tip.along U).pow j))
  rw [link]
  by_cases same : j=i
  · subst j
    have b : near (U^i)-V^i=pin Base := by
      rw [near,show V^i=Jet.dot (U^i) from (map_pow _ _ _).symm,add_sub_cancel_left]
    rw [rho,ite_eq_left (rfl : i=i),ite_eq_left (rfl : i=i),b]
    have e := top.div (pin_tip Base) one_ne_zero
    rw [zero_sub,div_one] at e
    exact e
  rw [rho,ite_eq_right same,ite_eq_right same]
  have e := top.div ((offset (U^i)).minus ((Tip.along U).pow j))
    (sub_ne_zero.mpr (pow_ne (Ne.symm same)))
  rw [sub_zero] at e
  exact e

lemma rowPole (i : ℕ) (I : Block) :
    Tip (road (fun j => (arm V (near (U^i))⁻¹ j)⁻¹) I)
      (-(I.count i:ℤ)) (road (rho i) I) := by
  induction I using Multiset.induction_on with
  | empty =>
    simp only [road,Multiset.map_zero,Multiset.prod_zero,Multiset.count_zero,
      Nat.cast_zero,neg_zero]
    exact Tip.one
  | cons j I ih =>
    simp only [road,Multiset.map_cons,Multiset.prod_cons]
    rw [show -((Multiset.count i (j ::ₘ I):ℕ):ℤ) =
      (if j=i then -1 else 0) + -(I.count i:ℤ) by
        by_cases u : j=i
        · subst j; rw [Multiset.count_cons_self]; omega
        rw [Multiset.count_cons_of_ne (Ne.symm u)]
        simp [u]]
    exact (edgePole i j).times ih

theorem tipPole (s : Site) (_h : TwigTree.good I) (_g : 0< i) :
    Tip (current (U^i) s I) (-(I.count i:ℤ)) (res i s I) :=
  (packet s (U^i)).twist (rowPole i I)

theorem pole_compare (h : TwigTree.good I) (k : TwigTree.good J) (g : 0< i)
    (e : current (U^i) s I=current (U^i) t J) : I.count i=J.count i := by
  have p := tipPole s h g
  rw [e] at p
  have z := p.index (tipPole t k g) (res_ne s h g) (res_ne t k g)
  omega

theorem recover (h : TwigTree.good I) (k : TwigTree.good J)
    (e : ∀ a, current a s I=current a t J) : s.L=t.L ∧ I=J := by
  have eq : I=J := by
    ext i
    by_cases g : 0< i
    · exact pole_compare h k g (e _)
    rw [Multiset.count_eq_zero.mpr (show i ∉ I by intro z; exact g (h _ z)),
      Multiset.count_eq_zero.mpr (show i ∉ J by intro z; exact g (k _ z))]
  subst J
  exact ⟨read_eq h (e 0),rfl⟩


lemma singleton (h : 0< i) : TwigTree.good (i ::ₘ 0) :=
  fun k e => by rw [show k=i by simpa using e]; exact h

lemma pair_good (g : 0< i) (h : 0< j) : TwigTree.good (i ::ₘ j ::ₘ 0) := by
  intro k e
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at e
  omega

lemma three_good (g : 0< i) (h : 0< j) (m : 0< k) :
    TwigTree.good (i ::ₘ j ::ₘ k ::ₘ 0) := by
  intro l e
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at e
  omega

lemma leaf_tip (s : Site) (g : 0< i) :
    Tip (current 0 s (i ::ₘ 0)) 1 (head s (i ::ₘ 0)) := by
  simpa only [Multiset.card_cons,Multiset.card_zero,Nat.cast_one,Nat.zero_add] using
    tip0 s (singleton g)

lemma pair_tip (s : Site) (g : 0< i) (h : 0< j) :
    Tip (current 0 s (i ::ₘ j ::ₘ 0)) 2 (head s (i ::ₘ j ::ₘ 0)) := by
  exact tip0 s (pair_good g h)

lemma three_tip (s : Site) (g : 0< i) (h : 0< j) (m : 0< k) :
    Tip (current 0 s (i ::ₘ j ::ₘ k ::ₘ 0)) 3 (head s (i ::ₘ j ::ₘ k ::ₘ 0)) := by
  exact tip0 s (three_good g h m)

lemma leaf_pole (s : Site) (g : 0< i) :
    Tip (current (U^i) s (i ::ₘ 0)) (-1) (res i s (i ::ₘ 0)) := by
  have z := tipPole s (singleton g) g
  rw [Multiset.count_cons_self,Multiset.count_zero,Nat.zero_add,Nat.cast_one] at z
  exact z

lemma away (s : Site) (h : TwigTree.good I) (g : 0< i) (e : i ∉ I) :
    Tip (current (U^i) s I) 0 (res i s I) := by
  have z := tipPole s h g
  rw [Multiset.count_eq_zero.mpr e,Nat.cast_zero,neg_zero] at z
  exact z

lemma leaf_away (s : Site) (g : 0< i) (h : 0< j) (e : i≠j) :
    Tip (current (U^i) s (j ::ₘ 0)) (-1) 0 :=
  (away s (singleton h) g (by simp [e])).down (by decide)

end Probe

end LeafSplit.Atlas.Gleam
end

/- Triad -/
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

open Coin Gleam.Probe

def Triad (a b c v w z : Site) (I J L : Block) :=
  ∀ r : Gleam.Probe.Base, current r a I + current r b J + current r c L =
    current r v I + current r w J + current r z L

namespace Triad

variable {a b c v w z : Site} {I J L : Block} {i : ℕ}
variable (r : Triad a b c v w z I J L)
include r

lemma cycle : Triad b c a w z v J L I := by
  intro f
  rw [add_comm _ (current _ a _),add_comm _ (current _ v _),← add_assoc,← add_assoc]
  exact r f

lemma peak (h : TwigTree.good I) (g : TwigTree.good J) (m : TwigTree.good L)
    (f : 0 < i) (j : J.count i < I.count i) (l : L.count i < I.count i) :
    a.L = v.L := by
  have d (u p q : Site) :=
    ((tipPole u h f).plus_right (tipPole p g f)
      (show -(I.count i:ℤ) < -(J.count i:ℤ) by omega)).plus_right (tipPole q m f)
      (show -(I.count i:ℤ) < -(L.count i:ℤ) by omega)
  have x := d a b c
  rw [r _] at x
  exact res_eq h f (x.unique (d v w z))

lemma short (h : TwigTree.good I) (g : TwigTree.good J) (m : TwigTree.good L)
    (j : I.card < J.card) (l : I.card < L.card) : a.L = v.L := by
  have d (u p q : Site) :=
    ((tip0 u h).plus_right (tip0 p g) (show (I.card:ℤ) < J.card by omega)).plus_right
      (tip0 q m) (show (I.card:ℤ) < L.card by omega)
  have x := d a b c
  rw [r _] at x
  exact head_eq h (x.unique (d v w z))

omit r in
lemma uniform (s : Triad a b c v w z I I I) (h : TwigTree.good I) :
    Dial.base a.L + Dial.base b.L + Dial.base c.L =
    Dial.base v.L + Dial.base w.L + Dial.base z.L := by
  have d (u p q : Site) := ((tip0 u h).plus (tip0 p h)).plus (tip0 q h)
  have x := d a b c
  rw [s _] at x
  have e := x.unique (d v w z)
  simp only [Gleam.Probe.head,← add_mul] at e
  exact mul_right_cancel₀ ((road_tip h).ne (by simp)) e

end Triad

end Atlas
end LeafSplit
end

/- Neighbors -/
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


structure Clear (u z : K) : Prop where
  ok : OpenAt u z
  nz : u ≠ 0
  see : ∀ {I J : Block} {s t : Site}, TwigTree.good I → TwigTree.good J →
    intens u z s I = intens u z t J → s.L = t.L ∧ I = J
  nonzero : ∀ (s : Site) {I : Block}, TwigTree.good I → intens u z s I ≠ 0

lemma Gauge.clear : Clear Gauge.U Gauge.c :=
  ⟨Gauge.valid,pin_ne,Gauge.unique,fun s _ h => (Gauge.neutral s h).atOne⟩

namespace Clear

variable {I J : Block} {s t : Site} {i : ℕ}

lemma nontrivial {p : Paint K} {u r : K} (h : p.Law r u) (f : Spin.Free u)
    (z : u ≠ 0) (g : 0 < i) : tie p i - 1 ≠ 0 := by
  intro e
  have v := bond h f i g
  rw [sub_eq_zero.mp e,one_mul] at v
  have a := h.core i g
  have w := h.edge i g
  rw [v] at a
  have y : p.r * (1-u^i)^2 = (1-p.r*u^i)*(p.r-u^i) := by
    rw [← w,← a]
    ring
  apply mul_ne_zero (pow_ne_zero i z) (pow_ne_zero 2 (sub_ne_zero.mpr h.hi))
  linear_combination y


variable {u z : K} (g : Clear u z)
include g

lemma join_ne (m : 0 < i) : tie (onset u z) i - 1 ≠ 0 :=
  nontrivial g.ok.law (dot_free g.ok.free)
    (by rw [← map_zero dot]; exact dot_injective.ne g.nz) m

lemma same (h : Contest G H k l x y) : score (onset u z) x k = score (onset u z) y l :=
  register h g.ok.law (dot_free g.ok.free)

lemma front_ne (s : Site) (h : TwigTree.good I) : -z⁻¹*intens u z s I ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero g.ok.cz)) (g.nonzero s h)

lemma distinct {x y : Tube K} (h : TwigTree.good I) (f : TwigTree.good J)
    (a : Tip x 0 1) (b : Tip y 0 1)
    (e : activity (onset u z) s I * x = activity (onset u z) t J * y) :
    s = t ∧ I = J := by
  have l := (g.ok.vertex s h).mul a
  have r := (g.ok.vertex t f).mul b
  rw [e,mul_one] at l
  rw [mul_one] at r
  have j := l.index r (g.front_ne s h) (g.front_ne t f)
  have k : s.w = t.w := by omega
  rw [k] at l
  have m := g.see h f (mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero g.ok.cz)) (l.unique r))
  exact ⟨Site.eq k m.1,m.2⟩

lemma unequal (h : TwigTree.good I) (a : s ≠ t) :
    activity (onset u z) s I - activity (onset u z) t I ≠ 0 :=
  sub_ne_zero.mpr (fun e => a (g.distinct (s:=s) (t:=t) h h Tip.one Tip.one (by rw [e])).1)

lemma van (s : Site) (h : TwigTree.good I) : Tip (activity (onset u z) s I) 0 0 :=
  (g.ok.vertex s h).down (by exact_mod_cast s.pos)

lemma edge_van {p : Tube K} (e : Tip p 0 0) (m : 0 < i) :
    Tip (tie (onset u z) i * p) 0 0 := by
  obtain ⟨a,r⟩ := g.ok.joins m
  simpa only [mul_zero] using r.mul e

omit g

lemma raise {p : Tube K} (e : Tip p 0 0) : Tip (1+p) 0 1 :=
  by simpa only [add_zero] using (Tip.one.plus e)

lemma mix_unit {p q : Tube K} (a : Tip p 0 1) (b : Tip q 0 1) : Tip (p*q) 0 1 :=
  by simpa only [one_mul] using a.mul b

lemma fade {p q : Tube K} (a : Tip p 0 0) (b : Tip q 0 1) : Tip (p*q) 0 0 :=
  by simpa only [zero_mul] using a.mul b

lemma vertical {p q : Tube K} (a : Tip p 0 1) (b : Tip q 0 0) : Tip (p+q) 0 1 :=
  by simpa only [add_zero] using a.plus b

include g
lemma wing_tip {p q : Tube K} (a : Tip p 0 0) (b : Tip q 0 0) (m : 0 < i) :
    Tip (wing p q (tie (onset u z) i)) 0 1 := vertical (raise a) (fade b (raise (g.edge_van a m)))

end Clear
end Coin


end Atlas
end LeafSplit
end

/- PathPairs -/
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


lemma pathBC (h : Panel G H .path x y)
    (a : x.A = y.A) (d : x.D = y.D) (e : x.E = y.E) :
    Gauge.Pair x.B x.C y.B y.C (x.p ::ₘ x.q ::ₘ 0) (x.q ::ₘ x.r ::ₘ 0) := by
  have z : x.B.L+x.C.L = y.B.L+y.C.L := by
    have f := h.t.arms
    simp only [Plan.arms,a,d,e] at f
    apply add_right_cancel (show x.B.L+x.C.L+(y.A.L+y.D.L+y.E.L) =
        y.B.L+y.C.L+(y.A.L+y.D.L+y.E.L) from ?_)
    exact Eq.trans (by ac_rfl) (f.trans (by ac_rfl))
  apply Gauge.deal (by simp [TwigTree.good,x.hp,x.hq])
    (by simp [TwigTree.good,x.hq,x.hr]) h.w.b h.w.c z
  intro i u v
  have m : Known x y ⟨false,true,true,false,false⟩ := by simp [Known,a,d,e]
  have r := h.read Gauge.valid m
    (show Allowed ⟨false,true,true,false,false⟩ x i from ⟨by simp,fun _ => u,fun _ => v,by simp,by simp⟩)
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Bool.false_eq_true,ite_true,ite_false, add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s] at r
  exact r

lemma pathBD (h : Panel G H .path x y)
    (a : x.A = y.A) (c : x.C = y.C) (e : x.E = y.E) :
    Gauge.Pair x.B x.D y.B y.D (x.p ::ₘ x.q ::ₘ 0) (x.r ::ₘ x.s ::ₘ 0) := by
  have z : x.B.L+x.D.L = y.B.L+y.D.L := by
    have f := h.t.arms
    simp only [Plan.arms,a,c,e] at f
    apply add_right_cancel (show x.B.L+x.D.L+(y.A.L+y.C.L+y.E.L) =
        y.B.L+y.D.L+(y.A.L+y.C.L+y.E.L) from ?_)
    exact Eq.trans (by ac_rfl) (f.trans (by ac_rfl))
  apply Gauge.deal (by simp [TwigTree.good,x.hp,x.hq])
    (by simp [TwigTree.good,x.hr,x.hs]) h.w.b h.w.d z
  intro i u v
  have m : Known x y ⟨false,true,false,true,false⟩ := by simp [Known,a,c,e]
  have r := h.read Gauge.valid m
    (show Allowed ⟨false,true,false,true,false⟩ x i from ⟨by simp,fun _ => u,by simp,fun _ => v,by simp⟩)
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Bool.false_eq_true,ite_true,ite_false, add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s] at r
  exact r

lemma pathAE (h : Panel G H .path x y)
    (b : x.B = y.B) (c : x.C = y.C) (d : x.D = y.D) :
    Gauge.Pair x.A x.E y.A y.E (x.p ::ₘ 0) (x.s ::ₘ 0) := by
  have z : x.A.L+x.E.L = y.A.L+y.E.L := by
    have f := h.t.arms
    simp only [Plan.arms,b,c,d] at f
    apply add_right_cancel (show x.A.L+x.E.L+(y.B.L+y.C.L+y.D.L) =
        y.A.L+y.E.L+(y.B.L+y.C.L+y.D.L) from ?_)
    exact Eq.trans (by ac_rfl) (f.trans (by ac_rfl))
  apply Gauge.deal (by simp [TwigTree.good,x.hp])
    (by simp [TwigTree.good,x.hs]) h.w.a h.w.e z
  intro i u v
  have m : Known x y ⟨true,false,false,false,true⟩ := by simp [Known,b,c,d]
  have r := h.read Gauge.valid m
    (show Allowed ⟨true,false,false,false,true⟩ x i from ⟨fun _ => u,by simp,by simp,by simp,fun _ => v⟩)
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Bool.false_eq_true,ite_true,ite_false, add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s] at r
  exact r

lemma pathCE (h : Panel G H .path x y)
    (a : x.A = y.A) (b : x.B = y.B) (d : x.D = y.D) :
    Gauge.Pair x.C x.E y.C y.E (x.q ::ₘ x.r ::ₘ 0) (x.s ::ₘ 0) := by
  have z : x.C.L+x.E.L = y.C.L+y.E.L := by
    have f := h.t.arms
    simp only [Plan.arms,a,b,d] at f
    apply add_right_cancel (show x.C.L+x.E.L+(y.A.L+y.B.L+y.D.L) =
        y.C.L+y.E.L+(y.A.L+y.B.L+y.D.L) from ?_)
    exact Eq.trans (by ac_rfl) (f.trans (by ac_rfl))
  apply Gauge.deal (by simp [TwigTree.good,x.hq,x.hr])
    (by simp [TwigTree.good,x.hs]) h.w.c h.w.e z
  intro i u v
  have m : Known x y ⟨false,false,true,false,true⟩ := by simp [Known,a,b,d]
  have r := h.read Gauge.valid m
    (show Allowed ⟨false,false,true,false,true⟩ x i from ⟨by simp,by simp,fun _ => u,by simp,fun _ => v⟩)
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Bool.false_eq_true,ite_true,ite_false, add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s] at r
  exact r

lemma pathDE (h : Panel G H .path x y)
    (a : x.A = y.A) (b : x.B = y.B) (c : x.C = y.C) :
    Gauge.Pair x.D x.E y.D y.E (x.r ::ₘ x.s ::ₘ 0) (x.s ::ₘ 0) := by
  have z : x.D.L+x.E.L = y.D.L+y.E.L := by
    have f := h.t.arms
    simp only [Plan.arms,a,b,c] at f
    apply add_right_cancel (show x.D.L+x.E.L+(y.A.L+y.B.L+y.C.L) =
        y.D.L+y.E.L+(y.A.L+y.B.L+y.C.L) from ?_)
    exact Eq.trans (by ac_rfl) (f.trans (by ac_rfl))
  apply Gauge.deal (by simp [TwigTree.good,x.hr,x.hs])
    (by simp [TwigTree.good,x.hs]) h.w.d h.w.e z
  intro i u v
  have m : Known x y ⟨false,false,false,true,true⟩ := by simp [Known,a,b,c]
  have r := h.read Gauge.valid m
    (show Allowed ⟨false,false,false,true,true⟩ x i from ⟨by simp,by simp,by simp,fun _ => u,fun _ => v⟩)
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Bool.false_eq_true,ite_true,ite_false, add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s] at r
  exact r

lemma pathBE (h : Panel G H .path x y)
    (a : x.A = y.A) (c : x.C = y.C) (d : x.D = y.D) :
    Gauge.Pair x.B x.E y.B y.E (x.p ::ₘ x.q ::ₘ 0) (x.s ::ₘ 0) := by
  have z : x.B.L+x.E.L = y.B.L+y.E.L := by
    have f := h.t.arms
    simp only [Plan.arms,a,c,d] at f
    apply add_right_cancel (show x.B.L+x.E.L+(y.A.L+y.C.L+y.D.L) =
        y.B.L+y.E.L+(y.A.L+y.C.L+y.D.L) from ?_)
    exact Eq.trans (by ac_rfl) (f.trans (by ac_rfl))
  apply Gauge.deal (by simp [TwigTree.good,x.hp,x.hq])
    (by simp [TwigTree.good,x.hs]) h.w.b h.w.e z
  intro i u v
  have m : Known x y ⟨false,true,false,false,true⟩ := by simp [Known,a,c,d]
  have r := h.read Gauge.valid m
    (show Allowed ⟨false,true,false,false,true⟩ x i from ⟨by simp,fun _ => u,by simp,by simp,fun _ => v⟩)
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Bool.false_eq_true,ite_true,ite_false, add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s] at r
  exact r

end Panel

end Atlas
end LeafSplit
end

/- Interchange -/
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

namespace Gauge


lemma cross_bc (a b v d e p q s : R)
    (f : Coin.mix .path ⟨a,b,v,d,e⟩ ⟨p,q,p,s⟩ =
       Coin.mix .path ⟨a,v,b,d,e⟩ ⟨p,q,p,s⟩) :
    (b-v)*(p-1)*(a*(1+e)-d*(1+s*e)) = 0 := by
  simp only [Coin.mix,wing] at f
  linear_combination f

lemma cross_ae (a b v d e p q r : R)
    (f : Coin.mix .path ⟨a,b,v,d,e⟩ ⟨p,q,r,p⟩ =
       Coin.mix .path ⟨e,b,v,d,a⟩ ⟨p,q,r,p⟩) :
    (a-e)*(p-1)*(b*(1+q*v)-d*(1+r*v)) = 0 := by
  simp only [Coin.mix,wing] at f
  linear_combination f

lemma cross_bd (a b v d e p q : R)
    (f : Coin.mix .path ⟨a,b,v,d,e⟩ ⟨p,q,q,p⟩ =
       Coin.mix .path ⟨a,d,v,b,e⟩ ⟨p,q,q,p⟩) :
    (b-d)*(p-1)*(a-e)*(1+q*v) = 0 := by
  simp only [Coin.mix,wing] at f
  linear_combination f

lemma cross_fork (a b v d e p q r : R)
    (f : Coin.mix .fork ⟨a,b,v,d,e⟩ ⟨p,q,r,p⟩ =
       Coin.mix .fork ⟨e,b,v,d,a⟩ ⟨p,q,r,p⟩) :
    (a-e)*(p-1)*(v*(1+q*b)-d*(1+b)) = 0 := by
  simp only [Coin.mix,wing] at f
  linear_combination f

lemma one_road {p : ℕ} (m : 0 < p) : TwigTree.good (p ::ₘ 0) :=
  by simp [TwigTree.good,m]

lemma two_roads {p q : ℕ} (m : 0 < p) (n : 0 < q) : TwigTree.good (p ::ₘ q ::ₘ 0) :=
  by simp [TwigTree.good,m,n]

lemma three_roads {p q r : ℕ} (m : 0 < p) (n : 0 < q) (o : 0 < r) :
    TwigTree.good (p ::ₘ q ::ₘ r ::ₘ 0) := by simp [TwigTree.good,m,n,o]

lemma only_road {p q : ℕ} (e : p ::ₘ (0:Block) = q ::ₘ 0) : p = q :=
  by simpa using congrArg Multiset.sum e
lemma dual_road {p q r : ℕ} (e : p ::ₘ q ::ₘ (0:Block) = q ::ₘ r ::ₘ 0) : p = r := by
  have h := congrArg Multiset.sum e
  simp only [Multiset.sum_cons,Multiset.sum_zero] at h
  omega

lemma roads {p q r s : ℕ} (e : p ::ₘ q ::ₘ (0:Block) = r ::ₘ s ::ₘ 0) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have h := congrArg Multiset.sum e
  have m : p ∈ r ::ₘ s ::ₘ (0:Block) := by rw [← e]; simp
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at m
  simp only [Multiset.sum_cons,Multiset.sum_zero] at h
  omega

end Gauge
end Coin


end Atlas
end LeafSplit
end

/- PathCross -/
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

open Gauge Avenue Clear

variable {u z : K} (g : Clear u z) (h : Panel G H .path x y)
include g h

lemma checkBC (a : x.A = y.A) (d : x.D = y.D) (e : x.E = y.E) :
    x.B = y.B ∧ x.C = y.C := by
  rcases h.pathBC a d e with z|⟨b,c,j⟩
  · exact z
  by_cases u : x.B = x.C
  · exact ⟨u.trans c,u.symm.trans b⟩
  have r := dual_road j
  have f := g.same h.t
  simp only [score,seats,links,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← a,← d,← e,← b,← c,j] at f
  rw [← r] at f
  have v := cross_bc _ _ _ _ _ _ _ _ f
  have t := (mul_eq_zero.mp v).resolve_left
    (mul_ne_zero (g.unequal (two_roads x.hq x.hp) u) (g.join_ne x.hp))
  have m := g.van x.E (one_road x.hs)
  have g := g.distinct (s:=x.A) (t:=x.D) (one_road x.hp) (two_roads x.hp x.hs)
    (Clear.raise m) (Clear.raise (g.edge_van m x.hs)) (sub_eq_zero.mp t)
  have z := congrArg Multiset.card g.2
  simp at z

lemma checkAE (b : x.B = y.B) (c : x.C = y.C) (d : x.D = y.D) :
    Nonempty (G ≃g H) := by
  rcases h.pathAE b c d with ⟨a,e⟩|⟨a,e,j⟩
  · exact h.equal a b c d e
  by_cases u : x.A = x.E
  · exact h.equal (u.trans e) b c d (u.symm.trans a)
  have p := only_road j
  have f := g.same h.t
  simp only [score,seats,links,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← a,← d,← e,← b,← c,← p] at f
  have v := cross_ae _ _ _ _ _ _ _ _ f
  have t := (mul_eq_zero.mp v).resolve_left
    (mul_ne_zero (g.unequal (one_road x.hp) u) (g.join_ne x.hp))
  have m := g.van x.C (two_roads x.hq x.hr)
  obtain ⟨g,w⟩ := g.distinct (s:=x.B) (t:=x.D) (two_roads x.hp x.hq) (two_roads x.hr x.hp)
    (Clear.raise (g.edge_van m x.hq)) (Clear.raise (g.edge_van m x.hr)) (sub_eq_zero.mp t)
  have q : x.q = x.r := by
    have z := congrArg Multiset.sum w
    simp only [Multiset.sum_cons,Multiset.sum_zero] at z
    omega
  exact h.t.turn.reverse.turn.equal
    ⟨p.trans h.j.s,q.trans h.j.r,q.symm.trans h.j.q,p.symm.trans h.j.p⟩
    a (g.trans d) c (g.symm.trans b) e

end Panel

end Atlas
end LeafSplit
end

/- Dueling -/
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

open Gauge Avenue Clear

variable {u z : K} (g : Clear u z) (h : Panel G H .path x y)
include g h


omit g in
lemma fix_close (a : x.A = y.A) (e : x.E = y.E)
    (u : x.p < x.s) (v : 1 < x.q) : x.B = y.B := by
  have m : Margins x y :=
    ⟨⟨h.j.p,fun _ => congrArg Site.L a⟩,⟨h.j.s,fun _ => congrArg Site.L e⟩⟩
  have f := (adjacent h.t m u (by rw [h.t.row.fst,h.t.col.fst,h.t.row.mid.1,h.t.col.mid.1,
    h.w.a,h.w.b])).packet v
  rw [a] at f
  exact Site.eq h.w.b (add_left_cancel f)

lemma square (a : x.A = y.A) (c : x.C = y.C) (e : x.E = y.E)
    (b : x.B = y.D) (d : x.D = y.B) (q : x.q = x.r) (p : x.p = x.s)
    (u : x.B ≠ x.D) : x.A = x.E := by
  have j : x.r ::ₘ x.s ::ₘ (0:Block) = x.p ::ₘ x.q ::ₘ 0 := by
    rw [← p,← q,Multiset.cons_swap]
  have f := g.same h.t
  simp only [score,seats,links,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← a,← d,← e,← b,← c,j] at f
  rw [← p,← q] at f
  have v := cross_bd _ _ _ _ _ _ _ f
  have m := g.van x.C (two_roads x.hq x.hq)
  by_contra w
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (g.unequal (two_roads x.hp x.hq) u) (g.join_ne x.hp))
    (g.unequal (one_road x.hp) w)) (Clear.raise (g.edge_van m x.hq)).atOne v

lemma checkBD (a : x.A = y.A) (c : x.C = y.C) (e : x.E = y.E) :
    Nonempty (G ≃g H) := by
  rcases h.pathBD a c e with ⟨b,d⟩|⟨b,d,j⟩
  · exact h.equal a b c d e
  by_cases u : x.B = x.D
  · exact h.equal a (u.trans d) c (u.symm.trans b) e
  have m := roads j
  have p : x.p = x.s := by
    rcases lt_trichotomy x.p x.s with r|r|r
    · have z := h.fix_close a e r (by have := x.hp; omega)
      exact (u (z.trans d.symm)).elim
    · exact r
    · have t : 1 < x.r := by have := x.hs; omega
      have z : x.D = y.D := h.reverse.fix_close e a r t
      exact (u (b.trans z.symm)).elim
  have q : x.q = x.r := by omega
  have f := h.square g a c e b d q p u
  exact h.t.turn.reverse.turn.equal
    ⟨p.trans h.j.s,q.trans h.j.r,q.symm.trans h.j.q,p.symm.trans h.j.p⟩
    (f.trans e) b c d (f.symm.trans a)

end Panel

end Atlas
end LeafSplit
end

/- TrioPath -/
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

open Gauge Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma byAB (c : x.C = y.C) (d : x.D = y.D) (e : x.E = y.E) :
    x.A = y.A ∧ x.B = y.B := by
  rcases h.reverse.pathDE e d c with ⟨b,a⟩|⟨_,_,r⟩
  · exact ⟨a,b⟩
  have z := congrArg Multiset.card r
  simp at z

lemma byBE (a : x.A = y.A) (c : x.C = y.C) (d : x.D = y.D) :
    x.B = y.B ∧ x.E = y.E := by
  rcases h.pathBE a c d with v|⟨_,_,r⟩
  · exact v
  have z := congrArg Multiset.card r
  simp at z

lemma byCE (a : x.A = y.A) (b : x.B = y.B) (d : x.D = y.D) :
    x.C = y.C ∧ x.E = y.E := by
  rcases h.pathCE a b d with v|⟨_,_,r⟩
  · exact v
  have z := congrArg Multiset.card r
  simp at z

lemma byDE (a : x.A = y.A) (b : x.B = y.B) (c : x.C = y.C) :
    x.D = y.D ∧ x.E = y.E := by
  rcases h.pathDE a b c with v|⟨_,_,r⟩
  · exact v
  have z := congrArg Multiset.card r
  simp at z

lemma byBC (a : x.A = y.A) (d : x.D = y.D) (e : x.E = y.E) :
    x.B = y.B ∧ x.C = y.C := h.checkBC Gauge.clear a d e

lemma byCD (a : x.A = y.A) (b : x.B = y.B) (e : x.E = y.E) :
    x.C = y.C ∧ x.D = y.D := by
  have w := h.reverse.byBC e b a
  exact ⟨w.2,w.1⟩

lemma byEnds (a : x.A = y.A) (e : x.E = y.E)
    (w : x.B = y.B ∨ x.C = y.C ∨ x.D = y.D) : Nonempty (G ≃g H) := by
  rcases w with b|c|d
  · obtain ⟨c,d⟩ := h.byCD a b e
    exact h.equal a b c d e
  · exact h.checkBD Gauge.clear a c e
  obtain ⟨b,c⟩ := h.byBC a d e
  exact h.equal a b c d e

lemma byLeft (a : x.A = y.A) (b : x.B = y.B)
    (w : x.C = y.C ∨ x.D = y.D ∨ x.E = y.E) : Nonempty (G ≃g H) := by
  rcases w with c|d|e
  · obtain ⟨d,e⟩ := h.byDE a b c
    exact h.equal a b c d e
  · obtain ⟨c,e⟩ := h.byCE a b d
    exact h.equal a b c d e
  exact h.byEnds a e (.inl b)

lemma byMiddle (b : x.B = y.B) (d : x.D = y.D)
    (w : x.A = y.A ∨ x.C = y.C ∨ x.E = y.E) : Nonempty (G ≃g H) := by
  rcases w with a|c|e
  · exact h.byLeft a b (.inr (.inl d))
  · exact h.checkAE Gauge.clear b c d
  exact h.reverse.byLeft e d (.inr (.inl b))

end Panel

end Atlas
end LeafSplit
end
