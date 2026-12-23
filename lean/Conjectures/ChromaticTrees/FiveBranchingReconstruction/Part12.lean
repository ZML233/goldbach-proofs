import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part11
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part10

/- TwinEnds -/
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


variable {u : K}

def invD (u : K) (s : Site) := (steps u s.L)⁻¹
def shifted (u : K) (s : Site) (i : ℕ) := (u^i)⁻¹*invD u s

lemma single_shift (f : Spin.Free u) (s : Site) {i m : ℕ} (h : s.m = m) :
    lead u s i * (1-u)^m = shifted u s i - invD u s := by
  rw [← h,Site.m,lead,level_steps,shifted,invD]
  have z := f.one
  have p := steps_ne f s.good
  field_simp

lemma ticket_shift (f : Spin.Free u) (z : u ≠ 0) (s : Site) {i : ℕ} (g : 0 < i) :
    ticket u s i * (1-u) = shifted u s i - u⁻¹ * invD u s := by
  obtain _|j := i
  · omega
  have e := geo_identity u j
  rw [ticket,fare,zero_add,Nat.add_sub_cancel,shifted,invD,pow_succ]
  have p := steps_ne f s.good
  field_simp
  linear_combination e

structure View (x y : Plan) (u : K) : Prop where
  low : invD u x.A + invD u x.E = invD u y.A + invD u y.E
  high : shifted u x.A x.p + shifted u x.E x.s = shifted u y.A y.p + shifted u y.E y.s

lemma View.turn (h : View x y u) : View y x u := ⟨h.low.symm,h.high.symm⟩

lemma View.rev (h : View x y u) : View x.reverse y u :=
  ⟨(add_comm _ _).trans h.low,(add_comm _ _).trans h.high⟩

lemma of_matching (f : Spin.Free u) (z : u ≠ 0)
    (a : x.A.m = x.E.m) (b : x.A.m = y.A.m) (c : x.A.m = y.E.m)
    (l : lead u x.A x.p + lead u x.E x.s = lead u y.A y.p + lead u y.E y.s)
    (r : ticket u x.A x.p + ticket u x.E x.s = ticket u y.A y.p + ticket u y.E y.s) :
    View x y u := by
  have p := congrArg (· * (1-u)^x.A.m) l
  have q := congrArg (· * (1-u)) r
  rw [add_mul,add_mul,single_shift f _ rfl,single_shift f _ a.symm,
    single_shift f _ b.symm,single_shift f _ c.symm] at p
  rw [add_mul,add_mul,ticket_shift f z _ x.hp,ticket_shift f z _ x.hs,
    ticket_shift f z _ y.hp,ticket_shift f z _ y.hs] at q
  have i : 1-u⁻¹ ≠ 0 := (free_inv f).one
  have v : invD u x.A + invD u x.E = invD u y.A + invD u y.E := by
    apply mul_left_cancel₀ i
    linear_combination q-p
  exact ⟨v,by linear_combination p+v⟩

lemma equal_light (f : Spin.Free u) (z : u ≠ 0)
    (t : Contest G H .path .path x y) (a : x.A.w = x.E.w)
    (b : x.A.w = y.A.w) (c : x.A.w = y.E.w) : View x y u := by
  have r := congrArg (coeff x.A.w) (series t f z)
  rw [path_light _ le_rfl a.le,path_light _ b.le c.le,← a,← b,← c,
      assign_eq,assign_eq,assign_eq,assign_eq,add_assoc,add_assoc] at r
  have p := t.row.fst
  have q := t.row.last
  have d := t.col.fst
  have e := t.col.last
  exact of_matching f z (by omega) (by omega) (by omega) (add_left_cancel r) (terminals f z t)

end Avenue


end Atlas
end LeafSplit
end

/- Crest -/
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


variable {i j : ℕ}

lemma different {v : K} (f : Spin.Free v) (z : v ≠ 0) (h : i ≠ j) :
    v^i ≠ v^j := by
  have a {i j : ℕ} (g : i < j) (r : v^i = v^j) : False := by
    have e := f (j-i) (by omega)
    rw [show j = i+(j-i) by omega] at r
    rw [pow_add] at r
    exact e (sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero _ z) ((mul_one _).trans r)))
  intro e
  rcases lt_or_gt_of_ne h with g|g
  · exact a g e
  · exact a g e.symm

lemma shifted_tip (s : Site) (i : ℕ) :
    Tip (shifted (pin K) s i) (-(i:ℤ)) 1 := by
  simpa only [shifted,invD,inv_one,mul_one] using
    ((Tip.degree (K:=K) i).inv one_ne_zero).mul (Tip.walk s.good).unit_inv

def crest (x : Plan) : ℚ := if x.p = x.s then 2 else 1

lemma crest_ne (x : Plan) : crest x ≠ 0 := by unfold crest; split <;> norm_num

lemma ordered (g : x.p ≤ x.s) :
    Tip (shifted (pin ℚ) x.A x.p + shifted (pin ℚ) x.E x.s) (-(x.s:ℤ)) (crest x) := by
  have a := shifted_tip (K:=ℚ) x.A x.p
  have b := shifted_tip (K:=ℚ) x.E x.s
  rcases eq_or_lt_of_le g with g|g
  · rw [crest,ite_eq_left g]
    rw [g] at a ⊢
    convert a.plus b using 1
    norm_num
  · rw [crest,ite_eq_right g.ne]
    exact a.plus_left b (by omega)

lemma View.greatest (h : View x y (pin ℚ)) (a : x.p ≤ x.s) (b : y.p ≤ y.s) :
    x.s = y.s ∧ (x.p = x.s ↔ y.p = y.s) := by
  have c := ordered a
  have d := ordered b
  rw [h.high] at c
  have e := c.index d (crest_ne x) (crest_ne y)
  have r : x.s = y.s := by omega
  rw [r] at c
  have m := c.unique d
  refine ⟨r,?_⟩
  unfold crest at m
  split_ifs at m <;> first | norm_num at m | skip
  all_goals tauto

lemma View.separate (h : View x y (pin ℚ)) (p : x.p = y.p) (s : x.s = y.s) (g : x.p ≠ x.s)
    (a : x.A.m = y.A.m) (e : x.E.m = y.E.m) :
    x.A.L = y.A.L ∧ x.E.L = y.E.L := by
  have v := h.high
  unfold shifted at v
  rw [← p,← s] at v
  have ne := sub_ne_zero.mpr (inv_injective.ne (different (pin_free (K:=ℚ)) pin_ne g))
  have j : invD (pin ℚ) x.A = invD (pin ℚ) y.A := by
    apply mul_left_cancel₀ ne
    linear_combination v - (pin ℚ^x.s)⁻¹ * h.low
  have q := h.low
  rw [j] at q
  exact ⟨steps_injective x.A.good y.A.good a (inv_injective j),
    steps_injective x.E.good y.E.good e (inv_injective (add_left_cancel q))⟩

lemma View.eliminate {v : K} (h : View x y v) (f : v ≠ 0)
    (s : x.s = y.s) (a : x.p ≤ x.s) (b : y.p ≤ y.s) :
    invD v x.A * (1-v^(x.s-x.p)) = invD v y.A * (1-v^(y.s-y.p)) := by
  have q := h.high
  unfold shifted at q
  have m := congrArg (v^x.s * ·) q
  have r (i : ℕ) (g : i ≤ x.s) : v^x.s*(v^i)⁻¹ = v^(x.s-i) := by
    conv_lhs => rw [← Nat.sub_add_cancel g,pow_add]
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ f),mul_one]
  simp only [← s,mul_add,← mul_assoc,r x.p a,r x.s le_rfl,
    r y.p (by omega),tsub_self,pow_zero,one_mul] at m
  rw [← s]
  linear_combination h.low - m

end Avenue


end Atlas
end LeafSplit
end

/- Reciprocal -/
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


variable {u : K}

lemma geo_inv (z : u ≠ 0) (i : ℕ) :
    geo u⁻¹ i * u^i = geo u i * u := by
  induction i with
  | zero => simp [geo]
  | succ i ih =>
    rw [geo_shift,geo_step,pow_succ]
    have e := inv_mul_cancel₀ z
    linear_combination ih + (geo u⁻¹ i * u^i) * e

lemma steps_inv (z : u ≠ 0) (L : Block) :
    steps u⁻¹ L * u^L.sum = steps u L * u^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [steps]
  | cons i L ih =>
    rw [steps_cons,steps_cons,Multiset.card_cons,Multiset.sum_cons,pow_add,pow_succ,
      mul_mul_mul_comm,geo_inv z,ih]
    ring

lemma invD_flip (z : u ≠ 0) (f : Spin.Free u) (s : Site) {i : ℕ} (h : s.m = i) :
    u^i * invD u⁻¹ s = u^s.size * invD u s := by
  have w := steps_inv z s.L
  have p := steps_ne f s.good
  have q := steps_ne (free_inv f) s.good
  rw [← h,Site.m,Site.size,invD,invD]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff q p]
  linear_combination -w

lemma packet_sums {A B C D : Site} (a : A.m = B.m) (b : A.m = C.m) (c : A.m = D.m)
    (m : A.size = C.size) (n : B.size = D.size) (h : A.size ≠ B.size)
    (g : ∀ u : Tube ℚ, Spin.Free u → u ≠ 0 → invD u A+invD u B = invD u C+invD u D) :
    A.L = C.L ∧ B.L = D.L := by
  have f := g (pin ℚ) pin_free pin_ne
  have z := (inv_ne_zero (pin_ne (K:=ℚ)))
  have t := congrArg ((pin ℚ)^A.m*·) (g _ (free_inv (pin_free (K:=ℚ))) z)
  rw [mul_add,mul_add,invD_flip pin_ne pin_free _ rfl,
    invD_flip pin_ne pin_free _ a.symm,invD_flip pin_ne pin_free _ b.symm,
    invD_flip pin_ne pin_free _ c.symm,← m,← n] at t
  have r := sub_ne_zero.mpr (different (pin_free (K:=ℚ)) pin_ne h)
  have e : invD (pin ℚ) A = invD (pin ℚ) C := by
    apply mul_left_cancel₀ r
    linear_combination t - (pin ℚ)^B.size * f
  rw [e] at f
  exact ⟨steps_injective A.good C.good b (inv_injective e),
    steps_injective B.good D.good (a.symm.trans c) (inv_injective (add_left_cancel f))⟩

lemma View.replace (h : View x y (pin ℚ)) (s : x.s = y.s)
    (p : y.p < x.p) (r : x.p < x.s) (c : x.A.m = y.A.m) :
    ∃ Q : Block, x.A.L = (x.s-x.p) ::ₘ Q ∧ y.A.L = (y.s-y.p) ::ₘ Q := by
  have a : 0 < x.s-x.p := by omega
  have b : 0 < y.s-y.p := by omega
  have m := h.eliminate pin_ne s r.le (by omega)
  unfold invD at m
  rw [← geo_identity,← geo_identity (pin ℚ) (y.s-y.p),← mul_assoc,← mul_assoc] at m
  have t := mul_right_cancel₀ pin_free.one m
  have eq : steps (pin ℚ) ((y.s-y.p) ::ₘ x.A.L) = steps (pin ℚ) ((x.s-x.p) ::ₘ y.A.L) := by
    rw [steps_cons,steps_cons]
    field_simp [steps_ne (pin_free (K:=ℚ)) x.A.good,steps_ne (pin_free (K:=ℚ)) y.A.good] at t
    linear_combination -t
  have ax : TwigTree.good ((y.s-y.p) ::ₘ x.A.L) := by
    intro i e
    rcases Multiset.mem_cons.mp e with rfl|e
    · exact b
    · exact x.A.good i e
  have ay : TwigTree.good ((x.s-x.p) ::ₘ y.A.L) := by
    intro i e
    rcases Multiset.mem_cons.mp e with rfl|e
    · exact a
    · exact y.A.good i e
  unfold Site.m at c
  have w := steps_injective ax ay (by rw [Multiset.card_cons,Multiset.card_cons,c]) eq
  have e : x.s-x.p ∈ (y.s-y.p) ::ₘ x.A.L := by rw [w]; simp
  have r₁ := (Multiset.mem_cons.mp e).resolve_left (by omega)
  obtain ⟨Q,g⟩ := Multiset.exists_cons_of_mem r₁
  rw [g,Multiset.cons_swap] at w
  exact ⟨Q,g,((Multiset.cons_inj_right _).mp w).symm⟩

end Avenue


end Atlas
end LeafSplit
end

/- TerminalRow -/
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

def pay (i : ℕ) (f : ℕ → ℤ) (d j : ℕ) := if j = i then f d else 0

lemma twig_row (N W i : ℕ) (f : ℕ → ℤ) (s : Site) (p : ℕ)
    (a : i ≤ s.w) (b : i+s.w < W) :
    bar (pay i f) N W (twig s p) = assign i s.w (f s.size) := by
  simp only [bar,twig,axis,Prong.base,Nat.add_zero,pay,Site.size,
    assign]
  split_ifs <;> omega

lemma twin_row (N W i : ℕ) (f : ℕ → ℤ) (s t : Site) (p q : ℕ)
    (a : i < s.w+t.w) (b : i+s.w+t.w < W) :
    bar (pay i f) N W (joint s t p q) = 0 := by
  simp only [bar,joint,axis,pay]
  split_ifs <;> omega

theorem row_eq (f : ℕ → ℤ) {i : ℕ} (a : x.A.w = i) (b : x.E.w = i) (N : ℕ) :
    Plot.trace (pay i f) N x.total (x.limbs .path) = f x.A.size + f x.E.size := by
  have p := x.B.pos
  have q := x.C.pos
  have r := x.D.pos
  simp (disch := omega) only [Plot.trace,Plan.limbs,Plan.total,
    Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    twig_row,twin_row,a,b,assign_eq,add_zero]

lemma minimum_sizes (t : Contest G H .path .path x y)
    (a : x.A.w = x.E.w) (b : x.A.w = y.A.w) (c : x.A.w = y.E.w)
    (h : x.A.size ≠ y.A.size) :
    x.A.size = y.E.size ∧ x.E.size = y.A.size := by
  have g (f : ℕ → ℤ) : f x.A.size+f x.E.size = f y.A.size+f y.E.size := by
    have p := Plot.invariant (pay x.A.w f) t
    rw [row_eq _ rfl a.symm,t.total,row_eq _ b.symm c.symm] at p
    exact p
  have q := g (fun n => if n = x.A.size then 1 else 0)
  have r := g (fun n => (n:ℤ))
  simp only [ite_true,h.symm,ite_false] at q
  split_ifs at q <;> omega

def Views (x y : Plan) := ∀ u : Tube ℚ, Spin.Free u → u ≠ 0 → View x y u

lemma Views.turn (h : Views x y) : Views y x := fun u f z => (h u f z).turn
lemma Views.rev (h : Views x y) : Views x.reverse y := fun u f z => (h u f z).rev

lemma readings (t : Contest G H .path .path x y)
    (a : x.A.w = x.E.w) (b : x.A.w = y.A.w) (c : x.A.w = y.E.w) : Views x y :=
  fun _ f z => equal_light f z t a b c

structure Shift (x y : Plan) (Q : Block) : Prop where
  far : x.s = y.s
  big : x.p < x.s
  order : y.p < x.p
  old : x.A.L = (x.s-x.p) ::ₘ Q
  fresh : y.A.L = (y.s-y.p) ::ₘ Q
  cross : x.A.L = y.E.L
  mirror : x.E.L = y.A.L

theorem crossed (a : x.A.m = x.E.m) (b : x.A.m = y.A.m) (c : x.A.m = y.E.m)
    (g : Views x y) (m : x.A.size ≠ y.A.size → x.A.size = y.E.size ∧ x.E.size = y.A.size)
    (p : x.p ≤ x.s) (q : y.p ≤ y.s) (r : y.p < x.p) :
    ∃ Q, Shift x y Q := by
  have j := g (pin ℚ) pin_free pin_ne
  obtain ⟨s,i⟩ := j.greatest p q
  have l : x.p < x.s := by omega
  obtain ⟨Q,ax,ay⟩ := j.replace s r l b
  have d : x.A.size ≠ y.A.size := by
    rw [Site.size,Site.size,ax,ay,Multiset.sum_cons,Multiset.sum_cons]
    omega
  obtain ⟨m,n⟩ := m d
  have v := packet_sums a c b m n (by omega)
    (fun u f z => (g u f z).low.trans (add_comm _ _))
  exact ⟨Q,s,l,r,ax,ay,v.1,v.2⟩

end Avenue


end Atlas
end LeafSplit
end

/- Hinge -/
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


lemma geo_plus (v : R) (i j : ℕ) :
    geo v (i+j) = geo v i + v^i * geo v j := by
  induction j with
  | zero => simp [geo]
  | succ j h =>
    rw [← Nat.add_assoc,geo_step,h,geo_step,pow_add]
    ring

lemma kernel_plus {v : K} {i d : ℕ} (a : 0 < i) (b : 0 < d) :
    C v ^ i * kernel X (C v) (d-1) - kernel X (C v) (d+i-1) =
      -geo (C v) i * geo X d - X^d * kernel X (C v) (i-1) := by
  have q : (X : K⟦X⟧) ≠ C v := by
    intro e
    have g : v = 0 := by simpa using (congrArg constantCoeff e).symm
    rw [g,map_zero] at e
    exact X_ne_zero e
  have f := difference (X : K⟦X⟧) (C v) (d-1)
  have g := difference (X : K⟦X⟧) (C v) (i-1)
  have h := difference (X : K⟦X⟧) (C v) (d+i-1)
  rw [Nat.sub_add_cancel b] at f
  rw [Nat.sub_add_cancel a] at g
  rw [Nat.sub_add_cancel (show 1 ≤ d+i by omega),geo_plus,add_comm d i,geo_plus (C v)] at h
  rw [add_comm i d] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr q)
  linear_combination C v ^ i * f - h + X^d * g +
    geo (C v) i * (-geo_identity (X:K⟦X⟧) d) + geo (X:K⟦X⟧) d * geo_identity (C v) i

lemma geo_map (v : K) (i : ℕ) : C (geo v i) = geo (C v) i := by
  simp only [geo,map_sum,map_pow]

def hinge (v : K) (Q : Block) (g d i : ℕ) :=
  steps (X:K⟦X⟧) Q * C (v^g * steps v Q)⁻¹ * geo X i * geo X d

lemma terminal_diff {v : K} {i d g : ℕ} (f : Spin.Free v) (z : v ≠ 0)
    (a : 0 < i) (b : 0 < d) (e : d+i = g) (Q : Block) :
    toll v 0 d (i ::ₘ Q) - toll v 0 g (i ::ₘ Q) =
      -hinge v Q g d i - toll v d i (i ::ₘ Q) := by
  subst g
  have p := geo_ne f a
  have r : (v^d * steps v (i ::ₘ Q))⁻¹ =
      v^i * (v^(d+i) * steps v (i ::ₘ Q))⁻¹ := by
    rw [pow_add,mul_right_comm (v^d),mul_inv _ (v^i),mul_left_comm (v^i),
      mul_inv_cancel₀ (pow_ne_zero _ z),mul_one]
  have l : geo (C v) i * C (v^(d+i) * steps v (i ::ₘ Q))⁻¹ =
      C (v^(d+i)*steps v Q)⁻¹ := by
    rw [← geo_map,← map_mul,steps_cons,mul_left_comm,mul_inv,← mul_assoc,
      mul_inv_cancel₀ p,one_mul]
  simp only [toll,hinge,pow_zero,zero_add,one_mul,r,map_mul _ (v^i),map_pow]
  rw [← l,steps_cons]
  linear_combination geo X i * steps X Q * C (v^(d+i)*steps v (i ::ₘ Q))⁻¹ * kernel_plus
    (v:=v) a b

end Avenue


end Atlas
end LeafSplit
end

/- Surplus -/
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


variable {v : K} {Q : Block} {g h d i j b : ℕ}

lemma geo_at (v : K) {i : ℕ} (e : 0 < i) :
    constantCoeff (geo (X:K⟦X⟧) i) = (1:K) := by
  obtain _|i := i
  · omega
  rw [geo_shift,map_add,map_mul,constantCoeff_X,zero_mul,map_one,zero_add]

def offset (v : K) (Q : Block) (g i h b : ℕ) : K⟦X⟧ :=
  X^i * (steps X Q * C (v^g * steps v Q)⁻¹ * geo X b * geo X h)

lemma offset_low (v : K) (Q : Block) (g i h b m : ℕ) (t : m < i) :
    coeff m (offset v Q g i h b) = 0 := above t _

lemma offset_at (v : K) (s : TwigTree.good Q) (g i : ℕ) (u : 0 < h) (z : 0 < b) :
    coeff i (offset v Q g i h b) = (v^g * steps v Q)⁻¹ := by
  rw [offset,Patch.next le_rfl,assign_eq,map_mul,map_mul,map_mul,map_steps,
    constantCoeff_C,constantCoeff_X,zero_steps s,geo_at v z,geo_at v u,
    one_mul,mul_one,mul_one]

lemma hinge_swap (v : K) (Q : Block) (g : ℕ) (p : i+b=j) (q : h+b=d) :
    hinge v Q g h j - hinge v Q g d i =
    offset v Q g i h b - offset v Q g h i b := by
  subst j d
  simp only [hinge,offset,geo_plus]
  ring

def rest (v : K) (x : Plan) :=
  toll v (x.q+x.r+x.s) x.p (x.B.L+x.C.L+x.D.L+x.E.L) +
  toll v (x.p+x.q+x.r) x.s (x.A.L+x.B.L+x.C.L+x.D.L) +
  toll v (x.r+x.s) x.q (x.C.L+x.D.L+x.E.L) +
  toll v x.s x.r (x.E.L+x.D.L) +
  toll v (x.p+x.q) x.r (x.A.L+x.B.L+x.C.L)

lemma rest_low (s : i < x.s) (p : i < x.p+x.q) :
    coeff i (rest v x) = 0 := by
  have q := x.hq
  have r := x.hr
  simp (disch := omega) only [rest,map_add,Beacon.low,add_zero]

lemma trunk (x : Plan) (v : K) :
    channel v x .path =
      toll v 0 x.p x.A.L + toll v 0 x.s x.E.L +
      toll v x.p x.q (x.A.L+x.B.L) + rest v x := by
  rw [Beacon.expand]
  unfold rest
  dsimp only
  abel

lemma Shift.good (u : Shift x y Q) : TwigTree.good Q := by
  have h := x.A.good
  rw [u.old] at h
  exact fun _ j => h _ (Multiset.mem_cons_of_mem j)

theorem displacement (t : Contest G H .path .path x y) (u : Shift x y Q)
    (f : Spin.Free v) (z : v ≠ 0) :
    offset v Q x.s (x.s-x.p) y.p (x.p-y.p) +
        toll v y.p (y.s-y.p) y.A.L +
        toll v x.p x.q (x.A.L+x.B.L) + rest v x =
    offset v Q x.s y.p (x.s-x.p) (x.p-y.p) +
        toll v x.p (x.s-x.p) x.A.L +
        toll v y.p y.q (y.A.L+y.B.L) + rest v y := by
  have a := u.order
  have c := u.far
  have d := u.big
  have e := flux f z t
  rw [trunk,trunk,← u.cross,u.mirror,← c] at e
  have p := terminal_diff (i:=x.s-x.p) (g:=x.s) f z (by omega) x.hp (by omega) Q
  have q := terminal_diff (i:=y.s-y.p) (g:=x.s) f z (by omega) y.hp (by omega) Q
  rw [← u.old] at p
  rw [← u.fresh] at q
  have r := hinge_swap (i:=x.s-x.p) (h:=y.p) (b:=x.p-y.p) (j:=y.s-y.p) (d:=x.p)
    v Q x.s (by omega) (by omega)
  linear_combination e - p + q - r

end Avenue


end Atlas
end LeafSplit
end

/- Resonance -/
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


variable {Q : Block} {g h d i j b : ℕ}

lemma free2 : Spin.Free (2:ℚ) :=
  fun _ h => sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) h.ne').ne

lemma nonneg_geo (m : ℕ) : 0 ≤ geo (2:ℚ) m := by
  unfold geo
  positivity

lemma pos_geo (m : ℕ) (h : 0 < m) : 0 < geo (2:ℚ) m :=
  (nonneg_geo _).lt_of_ne (geo_ne free2 h).symm

lemma pos_prod (h : TwigTree.good Q) : 0 < steps (2:ℚ) Q := by
  induction Q using Multiset.induction_on with
  | empty => rw [steps_nil]; exact zero_lt_one
  | cons a Q ih =>
    rw [steps_cons]
    exact mul_pos (pos_geo a (h a (by simp))) (ih (fun i e => h i (Multiset.mem_cons_of_mem e)))

lemma fare_below (k : TwigTree.good Q) (a : 0 < j) (q : h+j=g) :
    fare (2:ℚ) h j (j ::ₘ Q) < ((2:ℚ)^g * steps 2 Q)⁻¹ := by
  have p := pos_prod k
  have r := pos_geo j a
  have ne : geo (2:ℚ) (j-1) < geo (2:ℚ) j := by
    obtain _ | j := j
    · omega
    rw [Nat.add_sub_cancel,geo_step]
    exact lt_add_of_pos_right _ (by positivity)
  rw [fare,q,steps_cons,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  convert ne using 1
  field_simp

lemma fare_nonneg (k : TwigTree.good Q) (h j : ℕ) : 0 ≤ fare (2:ℚ) h j Q := by
  have p := pos_prod k
  rw [fare]
  exact mul_nonneg (nonneg_geo _) (by positivity)

lemma resonance (t : Contest G H .path .path x y) (u : Shift x y Q) :
    x.s = x.p+y.p := by
  have ax := x.hp
  have ay := y.hp
  have qx := x.hq
  have qy := y.hq
  have a := u.order
  have c := u.far
  have d := u.big
  have e := displacement t u free2 (by norm_num)
  have p : 0 < x.p-y.p := by omega
  rcases lt_trichotomy (x.s-x.p) y.p with g|g|g
  · have v := congrArg (coeff (x.s-x.p)) e
    rw [map_add,map_add,map_add,map_add,map_add,map_add,
      offset_at _ u.good _ _ ay p] at v
    simp (disch := omega) only [offset_low,Beacon.low,rest_low,add_zero] at v
    exact (inv_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))
      (steps_ne free2 u.good)) v).elim
  · omega
  · have v := congrArg (coeff y.p) e
    rw [map_add,map_add,map_add,map_add,map_add,map_add,
      offset_at _ u.good _ _ (show 0 < x.s-x.p by omega) p,Beacon.first y.A.good,
      Beacon.first (Site.to_good (s:=y.A) (z:=y.B))] at v
    simp (disch := omega) only [offset_low,Beacon.low,rest_low,add_zero,zero_add] at v
    have low := fare_below u.good (show 0 < y.s-y.p by omega)
      (show y.p+(y.s-y.p) = x.s by omega)
    rw [← u.fresh] at low
    have z := fare_nonneg (Site.to_good (s:=y.A) (z:=y.B)) y.p y.q
    linarith

end Avenue


end Atlas
end LeafSplit
end

/- Slipped -/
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


variable {Q : Block}

def Short (L : Block) : Prop := L = Multiset.replicate L.card 1

lemma Short.steps_eq {L : Block} (g : Short L) (v : R) : steps v L = 1 := by
  rw [show L = _ from g,steps,Multiset.map_replicate,Multiset.prod_replicate]
  simp [geo]

lemma Short.size {L : Block} (g : Short L) : L.sum = L.card := by
  conv_lhs => rw [show L = _ from g]
  simp

lemma from_steps {L : Block} (h : TwigTree.good L) (w : steps (pin ℚ) L = 1) :
    Short L := by
  have m : TwigTree.good (Multiset.replicate L.card 1) := by
    intro a e
    obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp e
    omega
  refine steps_injective (K:=ℚ) h m (by simp) ?_
  rw [w,steps,Multiset.map_replicate,Multiset.prod_replicate]
  simp [geo]

lemma fade {i j d : ℕ} {L M : Block} (g : 0 < i) (h : 0 < j)
    (m : TwigTree.good L) (n : TwigTree.good M)
    (r : fare (pin ℚ) d i L = fare (pin ℚ) d j (L+M)) :
    i = j ∧ (1 < i → Short M) := by
  have q := (good_plus _ _).mpr ⟨m,n⟩
  rcases eq_or_lt_of_le (show 1 ≤ i from g) with g|g <;>
    rcases eq_or_lt_of_le (show 1 ≤ j from h) with h|h
  · exact ⟨by omega,by omega⟩
  · subst i
    rw [no_fare] at r
    exact (cost_ne pin_free pin_ne h _ q r.symm).elim
  · subst j
    rw [no_fare] at r
    exact (cost_ne pin_free pin_ne g _ m r).elim
  have z := Nat.add_left_cancel (fare_injective g h m q r)
  subst j
  refine ⟨rfl,fun _ => from_steps n ?_⟩
  rw [fare,fare,steps_add] at r
  have u := mul_left_cancel₀ (geo_ne (pin_free (K:=ℚ)) (show 0 < i-1 by omega)) r
  have p := mul_left_cancel₀ (pow_ne_zero (d+i) pin_ne) (inv_injective u)
  exact mul_left_cancel₀ (steps_ne (pin_free (K:=ℚ)) m) (p.symm.trans (mul_one _).symm)

lemma residual (t : Contest G H .path .path x y) (u : Shift x y Q)
    {v : K} (f : Spin.Free v) (z : v ≠ 0) :
    toll v y.p x.p y.A.L + toll v x.p x.q (x.A.L+x.B.L) + rest v x =
    toll v x.p y.p x.A.L + toll v y.p y.q (y.A.L+y.B.L) + rest v y := by
  have a := resonance t u
  have b := u.far
  have e := displacement t u f z
  rw [show x.s-x.p = y.p by omega,show y.s-y.p = x.p by omega] at e
  linear_combination e

lemma slipped (t : Contest G H .path .path x y) (u : Shift x y Q) :
    y.q = x.p ∧ Short y.B.L := by
  have a := x.hq
  have b := y.hq
  have c := y.hp
  have d := u.big
  have e := u.order
  have f := u.far
  have r := congrArg (coeff y.p) (residual t u pin_free (pin_ne (K:=ℚ)))
  rw [map_add,map_add,map_add,map_add,Beacon.first y.A.good,
    Beacon.first (Site.to_good (s:=y.A) (z:=y.B))] at r
  simp (disch := omega) only [Beacon.low,rest_low,zero_add,add_zero] at r
  have m := fade x.hp y.hq y.A.good y.B.good r
  exact ⟨m.1.symm,m.2 (by omega)⟩

lemma slipped_more (t : Contest G H .path .path x y) (u : Shift x y Q) :
    x.q = y.p ∧ (1 < y.p → Short x.B.L) := by
  obtain ⟨r,k⟩ := slipped t u
  have a := x.hq
  have c := y.hp
  have d := u.big
  have f := u.far
  have e := residual t u pin_free (pin_ne (K:=ℚ))
  have g : toll (pin ℚ) y.p y.q (y.A.L+y.B.L) = toll (pin ℚ) y.p x.p y.A.L := by
    simp only [toll,r,steps_add,k.steps_eq,mul_one]
  rw [g] at e
  have v := congrArg (coeff x.p) e
  rw [map_add,map_add,map_add,map_add,Beacon.first x.A.good,
    Beacon.first (Site.to_good (s:=x.A) (z:=x.B)),
    rest_low (x:=x) d (by omega),rest_low (x:=y) (by omega) (by omega)] at v
  have m := fade y.hp x.hq x.A.good x.B.good (d:=x.p) (by linear_combination -v)
  exact ⟨m.1.symm,m.2⟩

end Avenue


end Atlas
end LeafSplit
end

/- SecondRow -/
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

variable {i : ℕ} {Q : Block}

lemma second_twig (N W : ℕ) (f : ℕ → ℤ) (s : Site) (p : ℕ)
    (a : s.w = i) (b : i+1+s.w < W) :
    bar (pay (i+1) f) N W (twig s p) = -f (s.size+p) := by
  simp only [bar,twig,axis,Prong.base,Nat.add_zero,pay,Site.size]
  split_ifs <;> omega

lemma second_joint (N W : ℕ) (f : ℕ → ℤ) (s t : Site) (p q : ℕ)
    (a : s.w = i) (b : i+1+s.w+t.w < W) :
    bar (pay (i+1) f) N W (joint s t p q) = assign 1 t.w (f (s.size+p+t.size)) := by
  have d := t.pos
  simp only [bar,joint,axis,Prong.base,pay,Site.size,Multiset.sum_add, add_right_comm s.L.sum t.L.sum p,assign]
  split_ifs <;> omega

def hit (f : ℕ → ℤ) (x : Site) (g : ℕ) (y : Site) :=
  -f (x.size+g) + assign 1 y.w (f (x.size+g+y.size))

lemma second_trace (f : ℕ → ℤ) (a : x.A.w = i) (b : x.E.w = i) (N : ℕ) :
    Plot.trace (pay (i+1) f) N x.total (x.limbs .path) =
    hit f x.A x.p x.B + hit f x.E x.s x.D := by
  have p := x.B.pos
  have q := x.C.pos
  have r := x.D.pos
  simp only [Plot.trace,Plan.limbs,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,Plan.total,hit]
  rw [second_twig _ _ _ _ _ a (by omega),second_twig _ _ _ _ _ b (by omega),
      second_joint _ _ _ _ _ _ _ a (by omega),second_joint _ _ _ _ _ _ _ b (by omega)]
  abel

lemma short_size {x : Plan} (m : x.Fits .path) : 0 < x.D.size := by
  have r := x.D.bound
  have p := x.D.pos
  have i := m.mid.2.2
  omega

lemma markers (t : Contest G H .path .path x y) (u : Shift x y Q) :
    x.A.size+x.p = y.A.size+y.p ∧
    x.E.size+x.s = x.A.size+x.p+x.p ∧
    y.E.size+y.s = y.A.size+y.p+y.p := by
  have h := resonance t u
  have c := u.far
  simp only [Site.size,← u.cross,u.mirror,u.old,u.fresh,Multiset.sum_cons]
  omega

lemma ledger (t : Contest G H .path .path x y) (u : Shift x y Q)
    (a : x.A.w = i) (b : x.E.w = i) (m : y.A.w = i) (n : y.E.w = i) (f : ℕ → ℤ) :
    assign 1 x.B.w (f x.B.size) + assign 1 x.D.w (f (x.p+x.D.size)) + f y.p =
    assign 1 y.B.w (f y.B.size) + assign 1 y.D.w (f (y.p+y.D.size)) + f x.p := by
  let J := x.A.size+x.p
  let p (d : ℕ) := f (d-J)
  have g := Plot.invariant (pay (i+1) p) t
  rw [second_trace _ a b,t.total,second_trace _ m n] at g
  obtain ⟨y₁,x₂,y₂⟩ := markers t u
  have e (d : ℕ) : p (x.A.size+x.p+d) = f d := by simp [p,J]
  simp only [hit,x₂,y₂,← y₁,add_assoc (x.A.size+x.p),e] at g
  omega

lemma short_neighbors (t : Contest G H .path .path x y) (u : Shift x y Q)
    (a : x.A.w = i) (b : x.E.w = i) (m : y.A.w = i) (n : y.E.w = i) :
    x.B.w = 1 ∧ x.B.size = x.p ∧ y.B.w = 1 ∧ y.B.size = y.p := by
  have k := short_size t.row
  have p := short_size t.col
  have g := u.order
  have l := ledger t u a b m n (fun j => if j = y.p then 1 else 0)
  have e := ledger t u a b m n (fun j => if j = x.p then 1 else 0)
  have q (r : ℕ) : 0 ≤ assign 1 r (0:ℤ) := by simp [assign]
  have f : y.B.w = 1 ∧ y.B.size = y.p := by
    simp only [assign,ite_true] at l
    split_ifs at l <;> omega
  have h : x.B.w = 1 ∧ x.B.size = x.p := by
    simp only [assign,ite_true] at e
    split_ifs at e <;> omega
  exact ⟨h.1,h.2,f⟩

end Avenue


end Atlas
end LeafSplit
end

/- Cusp -/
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


variable {Q : Block}

lemma solo (s : Site) (a : s.m = 1) : s.L = s.size ::ₘ 0 := by
  obtain ⟨i,e⟩ := Multiset.card_eq_one.mp a
  rw [Site.size,e]
  simp

lemma one_arm_pos (s : Site) (a : s.m = 1) : 0 < s.size :=
  lt_of_lt_of_le (by omega) s.bound

structure Cusp (x y : Plan) (Q : Block) : Prop where
  shift : Shift x y Q
  w : Weights x y
  ae : x.A.w = x.E.w
  bp : x.B.w = 1
  p : 1 < x.p
  p' : y.p = 1
  q : x.q = 1
  q' : y.q = x.p
  r : x.r = y.r
  g : x.s = x.p+1
  bx : x.B.L = x.p ::ₘ 0
  by' : y.B.L = 1 ::ₘ 0

theorem force_cusp (t : Contest G H .path .path x y) (u : Shift x y Q)
    (a : x.A.w = x.E.w) (b : x.A.w = y.A.w) (c : x.A.w = y.E.w)
    (m : x.C.w = y.C.w) : Cusp x y Q := by
  obtain ⟨h,hx,f,hy⟩ := short_neighbors t u rfl a.symm b.symm c.symm
  obtain ⟨z,j⟩ := slipped t u
  have i := (slipped_more t u).1
  have l : x.B.m = 1 := t.row.mid.1.trans h
  have n : y.B.m = 1 := t.col.mid.1.trans f
  have e : y.B.size = y.B.m := j.size
  have p := u.order
  have g := resonance t u
  have q := u.far
  have k := t.span
  have v := t.total
  unfold Plan.span at k
  unfold Plan.total at v
  refine ⟨u,⟨b,by omega,m,by omega,by omega⟩,a,h,by omega,by omega,
    by omega,z,by omega,by omega,?_,?_⟩
  · rw [solo _ l,hx]
  · rw [solo _ n,e,n]

namespace Cusp

variable (h : Cusp x y Q)
include h

lemma ax : x.A.L = 1 ::ₘ Q := by rw [h.shift.old,h.g,Nat.add_sub_cancel_left]

lemma ay : y.A.L = x.p ::ₘ Q := by rw [h.shift.fresh,← h.shift.far,h.g,h.p',Nat.add_sub_cancel]

lemma ex : x.E.L = x.p ::ₘ Q := h.shift.mirror.trans h.ay
lemma ey : y.E.L = 1 ::ₘ Q := h.shift.cross.symm.trans h.ax
lemma yp : y.B.w = 1 := h.w.b.symm.trans h.bp
lemma ya : y.A.w = x.A.w := h.w.a.symm
lemma ye : y.E.w = x.A.w := h.w.e.symm.trans h.ae.symm

lemma sx : x.B.size = x.p := by simp [Site.size,h.bx]
lemma sy : y.B.size = 1 := by simp [Site.size,h.by']

lemma interior (t : Contest G H .path .path x y) :
    (x.p:ℤ) - 1 + ((x.C.size:ℤ) - y.C.size) + ((x.D.size:ℤ)-y.D.size) = 0 := by
  have a := t.body
  simp only [Plan.body,h.sx,h.sy,Site.size,h.ax,h.ay,h.ex,h.ey,h.bx,h.by',
    Multiset.sum_cons,Multiset.sum_zero] at a ⊢
  omega

lemma at_d (t : Contest G H .path .path x y) (d : x.D.w = 1) :
    x.p+x.D.size = 1+y.D.size := by
  have e := ledger t h.shift rfl h.ae.symm h.ya h.ye (fun j => (j:ℤ))
  rw [h.bp,d,h.yp,← h.w.d,d,assign_eq,assign_eq,assign_eq,assign_eq,h.sx,h.sy,h.p'] at e
  omega

end Cusp

end Avenue


end Atlas
end LeafSplit
end

/- GleamCoil -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

/-- A first-order perturbation over a ring with a square-zero parameter. -/
def veil (t : R) (k : ℕ) : R[X] := 1 + C ((k : R)*t)*X

lemma flat_mul (u : R) (h : u^2 = 0) (a b c d : R) :
    (a+u*b)*(c+u*d) = a*c + u*(b*c+a*d) := by
  linear_combination b*d*h

lemma square_C {t : R} (h : t^2 = 0) : (C t)^2 = 0 := by
  rw [← map_pow,h,map_zero]

lemma rising {t : R} (ht : t^2 = 0) (a b : R[X]) (k : ℕ) :
    Spray.V t * (a + C ((k:R)*t)*b) =
    a + C ((k:R)*t)*b + C t*(X*a) := by
  rw [Spray.V,map_mul]
  linear_combination (C (k:R)*X*b) * (square_C ht)

lemma coil_step {μ : ℕ → R} {t : R} (h0 : μ 0 = 1) (ht : t^2 = 0)
    (f : R[X]) (k : ℕ) :
    coil μ t (LeafSplit.center μ f) k =
      LeafSplit.center μ f +
        C ((k:R)*t) * LeafSplit.center μ (X * LeafSplit.center μ f) := by
  induction k with
  | zero => simp [coil]
  | succ k ih =>
    rw [coil,ih,rising ht,center_add,center_add,center_mul,center_mul,
      center_idem h0,center_idem h0]
    simp only [Nat.cast_succ,add_mul,one_mul,map_add]
    ring

lemma veil_mom (μ : ℕ → R) (t : R) (f : R[X]) (k : ℕ) :
    mom μ (veil t k * f) = mom μ f + ((k:R)*t) * mom μ (X*f) := by
  rw [veil,add_mul,one_mul,mul_assoc,map_add,mom_mul]

/-- A retained hub gap contributes once to its block. A cut gap contributes
its perturbation once on each side of the cut. -/
lemma coil_edge {μ : ℕ → R} {t : R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : t^2 = 0)
    (f : R[X]) (k : ℕ) :
    coil μ t (LeafSplit.center μ f) k =
    veil t k * (f-C (mom μ (veil t k * f))) := by
  rw [coil_step h0 ht,veil_mom]
  simp only [LeafSplit.center,mul_sub,map_sub,mul_comm X (C _),mom_mul,mom_X,h1,
    mul_zero,sub_zero,veil,map_add,map_mul]
  linear_combination (C (k:R)^2*X*C (mom μ (X*f))) * (square_C ht)

lemma coil_arm {μ : ℕ → R} {t : R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : t^2 = 0)
    (k : ℕ) :
    coil μ t X k = X + C ((k:R)*t)*(X^2-C (μ 2)) := by
  have h : LeafSplit.center μ X = X := by simp [LeafSplit.center,mom_X,h1]
  have a := coil_step h0 ht (X : R[X]) k
  rw [h,← sq] at a
  simpa only [LeafSplit.center,mom_pow] using a

/-- Mass, arm excess, and the sum of all marks touching the open block. -/
structure Piece where
  m : ℕ
  a : ℕ
  j : ℕ
  clear : m = 0 → a = 0

namespace Piece

def blank (k : ℕ) : Piece := ⟨0,0,k,fun _ => rfl⟩

def arm (k : ℕ) : Piece := ⟨1,k,k,by omega⟩

def fuse (u v : Piece) : Piece :=
  ⟨u.m+v.m,u.a+v.a,u.j+v.j,fun h => by
    rw [u.clear (by omega),v.clear (by omega),Nat.zero_add]⟩

def pack (L : Block) : Piece :=
  let s := (L.map (fun i => i-1)).sum
  ⟨L.card,s,1+s,fun h => by
    have := Multiset.card_eq_zero.mp h
    simp [this,s]⟩

lemma pack_cons (i : ℕ) (L : Block) : pack (i ::ₘ L) = (arm (i-1)).fuse (pack L) := by
  simp only [pack,arm,fuse,Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
  congr 1 <;> omega

def core (μ : ℕ → R) (t : R) (u : Piece) : R[X] :=
  X^u.m + C t * (C (u.j:R) * X^(u.m+1) - C ((u.a:R)*μ 2) * X^(u.m-1))

lemma down (μ : ℕ → R) (u : Piece) (n : ℕ) :
    C ((u.a:R)*μ 2) * X^(u.m-1) * X^n = C ((u.a:R)*μ 2)*X^(u.m+n-1) := by
  by_cases h : u.m = 0
  · simp [u.clear h]
  rw [mul_assoc,← pow_add,show u.m-1+n = u.m+n-1 by omega]

lemma up (_μ : ℕ → R) (u : Piece) (n : ℕ) :
    C (u.j:R) * X^(u.m+1) * X^n = C (u.j:R)*X^(u.m+n+1) := by
  rw [mul_assoc,← pow_add,show u.m+1+n = u.m+n+1 by omega]

lemma core_mul {t : R} (ht : t^2 = 0) (μ : ℕ → R) (u v : Piece) :
    core μ t u * core μ t v = core μ t (u.fuse v) := by
  unfold core
  rw [flat_mul _ (square_C ht),← pow_add,mul_comm (X^u.m) (_-_),
    sub_mul,sub_mul,down,down,up μ,up μ,Nat.add_comm v.m]
  simp only [fuse,Nat.cast_add,map_add,map_mul]
  ring

lemma blank_core (μ : ℕ → R) (t : R) (k : ℕ) :
    core μ t (blank k) = veil t k := by
  simp only [core,blank,veil,pow_zero,Nat.zero_add,pow_one,Nat.cast_zero,zero_mul,
    map_zero,map_mul,sub_zero]
  ring

lemma arm_core {t : R} {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : t^2 = 0)
    (k : ℕ) : core μ t (arm k) = coil μ t X k := by
  rw [coil_arm h0 h1 ht]
  simp only [core,arm,pow_one,Nat.sub_self,pow_zero,mul_one,map_mul]
  ring

lemma fan_core {t : R} {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : t^2 = 0)
    (L : Block) : core μ t (pack L) = probe μ t (.fan L) := by
  induction L using Multiset.induction_on with
  | empty => simp [probe,core,pack,Spray.V]
  | cons i L ih =>
    rw [pack_cons,← core_mul ht,arm_core h0 h1 ht,ih,probe,probe,
      Multiset.map_cons,Multiset.prod_cons]
    ac_rfl

def value (μ : ℕ → R) (t : R) (u : Piece) :=
  μ u.m + t * ((u.j:R)*μ (u.m+1) - (u.a:R)*μ 2*μ (u.m-1))

lemma close (μ : ℕ → R) (t : R) (u : Piece) : mom μ (core μ t u) = value μ t u := by
  rw [core,map_add,mom_mul,map_sub,mom_mul,mom_mul,mom_pow,mom_pow,mom_pow,value]

end Piece

/-- The list consists of remaining subtrees whose roots belong to the
current component. The two branches of each link are kept or separated. -/
def fold (μ : ℕ → R) (t : R) (u : Piece) (l : List Shape) : R :=
  mom μ (Piece.core μ t u * (l.map (probe μ t)).prod)

section
variable {μ : ℕ → R} {t : R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : t^2 = 0)

lemma fold_nil (u : Piece) : fold μ t u [] = Piece.value μ t u := by
  simp only [fold,List.map_nil,List.prod_nil,mul_one,Piece.close]

lemma fold_single (a : Shape) :
    fold μ t (Piece.blank 0) [a] = mom μ (probe μ t a) := by
  simp [fold,Piece.blank_core,veil]

include h0 h1 ht

lemma fold_fan (u : Piece) (L : Block) (l : List Shape) :
    fold μ t u (.fan L :: l) = fold μ t (u.fuse (Piece.pack L)) l := by
  rw [fold,List.map_cons,List.prod_cons,← Piece.fan_core h0 h1 ht,
    ← mul_assoc,Piece.core_mul ht,fold]

lemma fold_link (u : Piece) (a b : Shape) (k : ℕ) (l : List Shape) :
    fold μ t u (.link a b k :: l) =
    fold μ t (u.fuse (Piece.blank k)) (a :: b :: l) -
      fold μ t (u.fuse (Piece.blank k)) (a :: l) * fold μ t (Piece.blank k) [b] := by
  simp only [fold,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,probe,coil_edge h0 h1 ht,← Piece.core_mul ht,Piece.blank_core]
  let f := Piece.core μ t u * veil t k * (probe μ t a * (l.map (probe μ t)).prod)
  let g := mom μ (veil t k * probe μ t b)
  have j :
      Piece.core μ t u *
       (probe μ t a * (veil t k * (probe μ t b - C g)) * (l.map (probe μ t)).prod) =
      Piece.core μ t u * veil t k *
       (probe μ t a * (probe μ t b * (l.map (probe μ t)).prod)) - C g * f := by
    unfold f
    ring
  rw [j,map_sub,mom_mul,mul_comm g]

end

end LeafSplit.Atlas.Gleam
end
