import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part14
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part12

/- Drift -/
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


namespace Sway

variable {p q r s : Tube K} {a b c d : K} {i : ℤ}

lemma minus (h : Sway i p q a b) (g : Sway i r s c d) :
    Sway i (p-r) (q-s) (a-c) (b-d) := by
  refine ⟨h.front.minus g.front,h.back.minus g.back,?_⟩
  rw [sub_sub_sub_comm]
  exact h.diff.minus g.diff

lemma unit_pow (h : Sway i p q 1 b) (m : ℕ) :
    Sway i (p^m) (q^m) 1 ((m:K)*b) := by
  induction m with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul]; exact one
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm _ b]
    simpa only [one_mul,mul_one] using ih.times h

lemma unit_inv (h : Sway i p q 1 b) : Sway i p⁻¹ q⁻¹ 1 (-b) := by
  refine ⟨h.front.unit_inv,h.back.unit_inv,?_⟩
  have e := (((Tip.empty _).minus h.diff).mul h.front.unit_inv).mul h.back.unit_inv
  rw [zero_sub,zero_sub,mul_one,mul_one] at e
  convert e using 1
  field_simp [h.front.atOne,h.back.atOne]
  <;> ring

lemma quotient (h : Sway i p q 1 0) (g : Sway i r s 1 0) :
    Sway i (p/r) (q/s) 1 0 := by
  simpa only [div_eq_mul_inv,neg_zero,one_mul,mul_one,add_zero] using h.times g.unit_inv

lemma flip (h : Sway i p q 0 0) : Sway i (1-p) (1-q) 1 0 :=
  by simpa only [sub_zero] using one.minus h

lemma fixed_mul (h : Sway i p q 1 0) (g : Sway i r s 1 0) :
    Sway i (p*r) (q*s) 1 0 :=
  by simpa only [one_mul,mul_one,add_zero] using h.times g

lemma strict (h : Sway i p q 1 b) (g : Tip r 0 0) : Sway i (r*p) (r*q) 0 0 :=
  by simpa only [zero_mul,zero_add] using (fixed g).times h

end Sway
end Coin


end Atlas
end LeafSplit
end

/- Radial -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun


structure Ray where
  s : Site
  g : ℕ
  pos : 0 < g

abbrev Rays := Multiset Ray

def Ray.w (a : Ray) := a.s.w
def Ray.L (a : Ray) := a.s.L
def Ray.pin (a : Ray) := a.L + (a.g ::ₘ (0:Block))
def Ray.paint (a : Ray) (t : Shape) := t.link (.fan a.L) (a.g-1)

lemma Ray.eq {a b : Ray} (h : a.w = b.w) (l : a.L = b.L) (g : a.g = b.g) : a = b := by
  have e := Site.eq (x:=a.s) (y:=b.s) h l
  cases a; cases b
  simp only [Ray.mk.injEq]
  exact ⟨e,g⟩

def frame (x : Plan) : List Ray :=
  [⟨x.A,x.p,x.hp⟩,⟨x.B,x.q,x.hq⟩,⟨x.D,x.r,x.hr⟩,⟨x.E,x.s,x.hs⟩]

def rays (x : Plan) : Rays := frame x
def wheel (L : List Ray) (a : Shape) := L.foldl (fun t q => q.paint t) a

lemma rays_unfold (x : Plan) : rays x =
    (⟨x.A,x.p,x.hp⟩:Ray) ::ₘ ⟨x.B,x.q,x.hq⟩ ::ₘ ⟨x.D,x.r,x.hr⟩ ::ₘ ⟨x.E,x.s,x.hs⟩ ::ₘ 0 :=
  rfl

lemma gaps_eq (x : Plan) : (rays x).map Ray.g = x.gaps := by
  simp only [rays_unfold,Multiset.map_cons,Multiset.map_zero,Plan.gaps,Counts.quad]

lemma card_rays (x : Plan) : (rays x).card = 4 := by simp [rays_unfold]

lemma wheel_eq (x : Plan) : wheel (frame x) (.fan x.C.L) = (x.pack .star).tree := rfl

variable {A : Finset (Fin n)} {v : Fin n} {P Q : List Ray} {a b : Shape}

lemma transport (s : ∀ {B : Finset (Fin n)} {z : Fin n}, Draw G B z a → Draw G B z b)
    (f : Draw G A v (wheel P a)) : Draw G A v (wheel P b) := by
  induction P generalizing a b with
  | nil => exact s f
  | cons e P ih =>
    apply ih (a:=e.paint a) (b:=e.paint b) _ f
    intro B z h
    cases h with
    | link p q hb l => exact .link (s p) q hb l

lemma arrange (t : G.IsTree) (e : P.Perm Q)
    (h : Draw G A v (wheel P a)) : Draw G A v (wheel Q a) := by
  induction e generalizing a with
  | nil => exact h
  | cons q _ ih => exact ih (a:=q.paint a) h
  | swap q p l =>
    exact transport (P:=l) (a:=q.paint (p.paint a)) (b:=p.paint (q.paint a))
      (fun f => Draw.swap t f) h
  | trans _ _ i j => exact j (i h)

lemma matched (t : Contest G H .star .star x y) (c : x.C = y.C) (l : rays x = rays y) :
    Nonempty (G ≃g H) := by
  obtain ⟨v,d⟩ := t.seen.left.1
  obtain ⟨w,f⟩ := t.seen.right.1
  rw [← wheel_eq,c] at d
  have e : (frame x).Perm (frame y) := Multiset.coe_eq_coe.mp l
  have g := arrange t.seen.tree e d
  rw [wheel_eq] at g
  exact (matchDrawing t.seen.tree t.seen.tree' g f).iso

end Sun

end Atlas
end LeafSplit
end

/- Scatter -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}


def wreath (L : Rays) := (L.map Ray.L).sum
def grade (L : Rays) (w : ℕ) := L.filter (fun a => a.w = w)

lemma wreath_add (L M : Rays) : wreath (L+M) = wreath L+wreath M :=
  by rw [wreath,wreath,wreath,Multiset.map_add,Multiset.sum_add]

lemma wreath_arms (x : Plan) : wreath (rays x) + x.C.L = x.arms := by
  simp only [wreath,rays_unfold,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,Plan.arms,Ray.L]
  ac_rfl

lemma weights (x : Plan) (h : x.Fits .star) :
    (x.pack .star).tree.weights = x.C.w ::ₘ (rays x).map Ray.w := by
  rw [← Bough.degrees]
  change (x.A.m-1) ::ₘ (x.B.m-1) ::ₘ (x.C.m+2) ::ₘ (x.D.m-1) ::ₘ (x.E.m-1) ::ₘ
    (0:Block) = _
  rw [h.fst,h.mid.1,h.mid.2.1,h.mid.2.2,h.last]
  simp only [Nat.add_sub_cancel,rays_unfold,Multiset.map_cons,Multiset.map_zero,Ray.w,
    Multiset.cons_swap]

lemma all_arms (t : Contest G H .star .star x y) :
    wreath (rays x) + x.C.L = wreath (rays y) + y.C.L :=
  by rw [wreath_arms,wreath_arms,t.arms]

lemma keys (t : Contest G H .star .star x y) (c : x.C.w = y.C.w) :
    (rays x).map Ray.w = (rays y).map Ray.w := by
  have f := t.seen.read.1.1
  rw [weights x t.row,weights y t.col,c] at f
  rwa [Multiset.cons_inj_right] at f

structure Clean (G H : SimpleGraph (Fin n)) (x y : Plan) (L M T : Rays) : Prop where
  t : Contest G H .star .star x y
  c : x.C.w = y.C.w
  left : rays x = L+T
  right : rays y = M+T
  none : ∀ a ∈ L, a ∈ M → False

lemma cancel (t : Contest G H .star .star x y) (c : x.C.w = y.C.w) :
    ∃ L M T, Clean G H x y L M T := by
  refine ⟨rays x-rays y,rays y-rays x,rays x ∩ rays y,t,c,
    (Multiset.sub_add_inter _ _).symm,?_,?_⟩
  · rw [Multiset.inter_comm,Multiset.sub_add_inter]
  intro a h k
  rw [← Multiset.count_pos,Multiset.count_sub] at h k
  omega

namespace Clean
variable (d : Clean G H x y L M T)
include d

lemma turn : Clean H G y x M L T :=
  ⟨d.t.turn,d.c.symm,d.right,d.left,fun a b c => d.none a c b⟩

lemma sizes : L.card+T.card=4 ∧ M.card+T.card=4 := by
  rw [← Multiset.card_add,← Multiset.card_add,← d.left,← d.right,card_rays,card_rays]
  exact ⟨rfl,rfl⟩

lemma gaps : L.map Ray.g = M.map Ray.g := by
  have s : (rays x).map Ray.g = (rays y).map Ray.g := by rw [gaps_eq,gaps_eq,d.t.gaps]
  rw [d.left,d.right,Multiset.map_add,Multiset.map_add] at s
  exact add_right_cancel s

lemma values : L.map Ray.w = M.map Ray.w := by
  have s := keys d.t d.c
  rw [d.left,d.right,Multiset.map_add,Multiset.map_add] at s
  exact add_right_cancel s

lemma union : wreath L + x.C.L = wreath M + y.C.L := by
  have g := all_arms d.t
  rw [d.left,d.right,wreath_add,wreath_add,add_right_comm,add_right_comm (wreath M)] at g
  exact add_right_cancel g

lemma trivial_case (h : L = 0) : Nonempty (G ≃g H) := by
  have u := d.sizes
  have e : M = 0 := Multiset.card_eq_zero.mp (by rw [h,Multiset.card_zero] at u; omega)
  have v := d.union
  rw [h,e] at v
  exact matched d.t (Site.eq d.c (add_left_cancel v)) (by rw [d.left,d.right,h,e])

end Clean

end Sun

end Atlas
end LeafSplit
end

/- SunRows -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}


def chosen (i : ℕ) (a : Ray) := assign i a.w a.pin
def rowed (L : Rays) (i : ℕ) := (L.map (chosen i)).sum

lemma rowed_add (L M : Rays) (i : ℕ) :
    rowed (L+M) i = rowed L i+rowed M i := by
  rw [rowed,rowed,rowed,Multiset.map_add,Multiset.sum_add]

lemma rowed_grade (L : Rays) (i : ℕ) :
    rowed L i = wreath (grade L i) + (grade L i).map Ray.g := by
  induction L using Multiset.induction_on with
  | empty => simp [rowed,grade,wreath]
  | cons a L ih =>
    rw [rowed,Multiset.map_cons,Multiset.sum_cons,← rowed]
    rw [ih]
    by_cases e : a.w = i
    · simp only [chosen,e,assign_eq,grade,Multiset.filter_cons_of_pos,Ray.pin,
        wreath,Multiset.map_cons,Multiset.sum_cons]
      simp only [← Multiset.singleton_add,add_zero]
      ac_rfl
    simp [chosen,assign_ne e,grade,e]

lemma rowed_star (x : Plan) (i : ℕ) :
    rowBag i (x.contacts .star) =
      rowed (rays x) i + assign i x.C.w (x.C.L+x.gaps) := by
  simp only [rowBag,rowed,rays_unfold,chosen,Ray.pin,Ray.L,Ray.w,Plan.contacts,
    Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    selectAt,Knot.all,Plan.gaps,Counts.quad]
  ac_rfl

def Above (L : Rays) (w : ℕ) := ∀ a ∈ L, w ≤ a.w

def Small (L : Rays) (w : ℕ) := Above L w ∧ w ∈ L.map Ray.w

lemma lowest (h : L ≠ 0) : ∃ w, Small L w := by
  have r : ∃ i, i ∈ L.map Ray.w := by
    obtain ⟨a,e⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨_,Multiset.mem_map.mpr ⟨a,e,rfl⟩⟩
  exact ⟨Nat.find r,fun a e => Nat.find_min' r (Multiset.mem_map.mpr ⟨a,e,rfl⟩),Nat.find_spec r⟩

lemma grade_none (h : Above L w) {i : ℕ} (f : i < w) : grade L i = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro a e
  obtain ⟨s,t⟩ : a ∈ L ∧ a.w=i := Multiset.mem_filter.mp e
  exact f.not_ge (t ▸ h _ s)

lemma grade_live (h : Small L w) : grade L w ≠ 0 := by
  obtain ⟨a,e,u⟩ := Multiset.mem_map.mp h.2
  have v : a ∈ grade L w := Multiset.mem_filter.mpr ⟨e,u⟩
  exact fun z => Multiset.notMem_zero _ (z ▸ v)

namespace Clean
variable (d : Clean G H x y L M T)
include d

lemma rows (w : ℕ) :
    rowed L w + assign w x.C.w x.C.L = rowed M w + assign w y.C.w y.C.L := by
  have z := d.t.rows w
  rw [rowed_star,rowed_star,d.left,d.right,rowed_add,rowed_add,
    assigned_add,assigned_add,d.t.gaps,d.c] at z
  rw [← add_assoc,← add_assoc (rowed M w + rowed T w),add_right_cancel_iff, add_right_comm,add_right_comm (rowed M w),add_right_cancel_iff] at z
  rwa [d.c]

lemma low (h : Small L w) : Small M w := by
  refine ⟨?_,d.values ▸ h.2⟩
  intro a e
  have t : a.w ∈ L.map Ray.w := d.values.symm ▸ Multiset.mem_map.mpr ⟨a,e,rfl⟩
  obtain ⟨b,s,g⟩ := Multiset.mem_map.mp t
  exact (h.1 _ s).trans_eq g

lemma before (h : Small L w) (f : x.C.w < w) : x.C = y.C := by
  have r := d.rows x.C.w
  rw [rowed_grade,rowed_grade,grade_none h.1 f,grade_none (d.low h).1 f,
    ← d.c,assign_eq,assign_eq] at r
  exact Site.eq d.c (add_left_cancel r)

end Clean

end Sun

end Atlas
end LeafSplit
end

/- SunScore -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin


def flare (p : Paint K) (f : ℕ → K) (L : Rays) :=
  (L.map (fun a => 1+f a.g * activity p a.s (a.g ::ₘ 0))).prod

def output (p : Paint K) (s : Site) (L : Rays) :=
  flare p (fun _ => 1) L + activity p s (L.map Ray.g) * flare p (tie p) L

def raysum (u z : K) (L : Rays) := (L.map (fun a => intens u z a.s (a.g ::ₘ 0))).sum

lemma flare_add (p : Paint K) (f : ℕ → K) (L T : Rays) :
    flare p f (L+T) = flare p f L * flare p f T :=
  by rw [flare,flare,flare,Multiset.map_add,Multiset.prod_add]

lemma output_star (p : Paint K) (x : Plan) : score p x .star = output p x.C (rays x) := by
  simp only [score,mix,seats,links,output,flare,rays_unfold,Multiset.map_cons,
    Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one,one_mul,mul_assoc]

variable {u z : K} {f : ℕ → Tube K} {g : ℕ → K}

def signal (u z : K) (f : ℕ → K) (L : Rays) :=
  (L.map (fun a => f a.g * (-z⁻¹*intens u z a.s (a.g ::ₘ 0)))).sum

lemma signal_flat (u z : K) (L : Rays) :
    signal u z (fun _ => 1) L = -z⁻¹*raysum u z L := by
  induction L using Multiset.induction_on with
  | empty => simp [signal,raysum]
  | cons a L ih =>
    simp only [signal,raysum,Multiset.map_cons,Multiset.sum_cons,one_mul] at ih ⊢
    rw [ih,mul_add]

lemma from_low (b : OpenAt u z) (ht : ∀ i, 0 < i → Tip (f i) 0 (g i))
    (h : Above L w) :
    Sway w (flare (onset u z) f L) 1 1 (signal u z g (grade L w)) := by
  induction L using Multiset.induction_on with
  | empty =>
    simp only [flare,signal,grade,Multiset.filter_zero,Multiset.map_zero,Multiset.prod_zero,
      Multiset.sum_zero]
    exact Sway.one
  | cons a L ih =>
    have t := ih (fun i e => h _ (Multiset.mem_cons_of_mem e))
    have y := ht a.g a.pos
    have v := b.sense true a.s (I:=a.g ::ₘ 0) (by simp [TwigTree.good,a.pos])
      (j:=w) (fun _ => h a (by simp))
    simp only [Coin.hold,Coin.listen,ite_true] at v
    have e := ((v.tie y).raise).times t
    simp only [mul_zero,add_zero,one_mul,mul_one] at e
    rw [flare,Multiset.map_cons,Multiset.prod_cons,← flare]
    by_cases r : a.w = w
    · have q : a.s.w = w := r
      rw [q,assign_eq,add_comm (signal u z g (grade L w))] at e
      simpa [grade,r,signal] using e
    have q : a.s.w ≠ w := r
    rw [assign_ne q,mul_zero,mul_zero,add_zero] at e
    simpa [grade,r] using e

end Sun

end Atlas
end LeafSplit
end

/- Winter -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice


def shade (r d : K) := (1-d)/(1-r*d)
def freeze (u d : K) (i : ℕ) := Paint.bath (u^i) d⁻¹ (shade (u^i) d) u

lemma off (u d : K) (i : ℕ) : tie (freeze u d i) i = 0 := by
  simp [tie,freeze,Paint.bath]

lemma color (r d : K) (g : r ≠ 1) (f : d ≠ 0) (e : 1-r*d ≠ 0) :
    shade r d ≠ 1 ∧ r ≠ d⁻¹ ∧ shade r d*(r-d⁻¹) = 1-d⁻¹ := by
  unfold shade
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [div_eq_iff e,one_mul,sub_right_inj] at h
    exact g (mul_right_cancel₀ f (by rw [one_mul,← h]))
  · intro h
    exact e (by rw [h,inv_mul_cancel₀ f,sub_self])
  rw [div_mul_eq_mul_div,div_eq_iff e]
  field_simp
  ring

structure Frost (u d : Tube K) (p : K) : Prop where
  a : Tip u 0 p
  b : Tip d 0 0
  f : Spin.Free p
  nz : u ≠ 0
  dx : d ≠ 0

namespace Frost
variable {u d : Tube K} {p : K} (h : Frost u d p)
include h

lemma free : Spin.Free u := by
  intro j hj
  exact (Tip.one.minus (h.a.pow j)).ne (h.f _ hj)

lemma drop (i : ℕ) : Tip (1-u^i*d) 0 1 := by
  simpa only [mul_zero,sub_zero] using Tip.one.minus ((h.a.pow i).mul h.b)

lemma tone (i : ℕ) : Tip (shade (u^i) d) 0 1 := by
  simpa only [shade,sub_zero,div_one] using (Tip.one.minus h.b).div (h.drop i) one_ne_zero

lemma away (g : 0 < i) : u ≠ u^i * shade (u^i) d := by
  intro e
  obtain _|j := i
  · omega
  have t : 1 = u^j * shade (u^(j+1)) d := by
    apply mul_left_cancel₀ h.nz
    rw [mul_one,← mul_assoc,← pow_succ']
    exact e
  rcases Nat.eq_zero_or_pos j with rfl|m
  · rw [pow_zero,one_mul] at t
    exact (color _ _ (sub_ne_zero.mp (h.free _ g)).symm h.dx (h.drop _).atOne).1 t.symm
  have z := (h.a.pow j).mul (h.tone (j+1))
  rw [← t,mul_one] at z
  exact h.f _ m (sub_eq_zero.mpr (Tip.one.unique z))

lemma law (g : 0 < i) : (freeze u d i).Law (shade (u^i) d) u := by
  have e := (sub_ne_zero.mp (h.free _ g)).symm
  have c := color _ _ e h.dx (h.drop _).atOne
  apply lamp
  · exact ⟨pow_ne_zero _ h.nz,inv_ne_zero h.dx,c.2.1,e,c.2.2,(sub_ne_zero.mp h.free.one).symm,
      h.away g,Tip_equal h.a (h.tone _) (sub_ne_zero.mp h.f.one).symm⟩
  · intro j m
    have v := Tip.one.minus (((h.a.pow i).mul (h.tone i)).mul (h.a.pow j))
    rw [mul_one,← pow_add] at v
    exact v.ne (h.f _ (by omega))
  intro j m
  rw [← pow_add]
  exact h.free _ (by omega)

end Frost

end Ice

end Sun

end Atlas
end LeafSplit
end

/- RayMarks -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


def slot (i : ℕ) (L : Rays) := L.filter (fun a => a.g = i)
def pulse (i : ℕ) (L : Rays) := (L.map (fun a => mark i a.L)).sum

lemma mem_slot (h : a ∈ slot i L) : a ∈ L ∧ a.g = i := Multiset.mem_filter.mp h

lemma slot_count (L : Rays) (i : ℕ) : (slot i L).card = (L.map Ray.g).count i := by
  induction L using Multiset.induction_on with
  | empty => simp [slot]
  | cons a L ih =>
    by_cases f : a.g = i
    · simp [slot,f] at ih ⊢
      exact ih
    simp [slot,Multiset.count_cons,f,Ne.symm f] at ih ⊢
    exact ih

lemma slot_card (L : Rays) (i : ℕ) (m : Multiset ℕ) (e : L.map Ray.g = i ::ₘ m)
    (h : i ∉ m) : ∃ a, slot i L = a ::ₘ 0 := by
  have v : (slot i L).card = 1 := by
    rw [slot_count,e,Multiset.count_cons_self,Multiset.count_eq_zero.mpr h]
  exact Multiset.card_eq_one.mp v

lemma pulse_tip (L : Rays) (h : 0 < i) : Tip (pulse i L) 0 (L.card:ℚ) := by
  induction L using Multiset.induction_on with
  | empty => simpa [pulse] using Tip.empty (K:=ℚ) 0
  | cons a L ih =>
    simp only [pulse,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [add_comm (L.card:ℚ)]
    exact (mark_tip h a.s.good).plus ih

lemma summed (L : Rays) (h : 0 < i) :
    Tip (raysum V (near (U^i)) L) (-1) (pulse i (slot i L)*rho i i) := by
  induction L using Multiset.induction_on with
  | empty =>
    simpa [raysum,pulse,slot] using (Tip.empty (K:=Base) (-1))
  | cons a L ih =>
    simp only [raysum,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    by_cases e : a.g = i
    · have t := (leaf_pole a.s h).plus ih
      simpa [current,slot,pulse,res,road,Ray.L,e,add_mul] using t
    have t := (leaf_away a.s h a.pos (Ne.symm e)).plus ih
    simpa [current,slot,e] using t

lemma sum_congr (h : 0 < i)
    (r : raysum V (near (U^i)) L = raysum V (near (U^i)) M) :
    pulse i (slot i L) = pulse i (slot i M) := by
  have g := summed L h
  rw [r] at g
  exact mul_right_cancel₀ (rho_ne h h) (g.unique (summed M h))

lemma pulse_count (h : 0 < i) (p : pulse i L = pulse i M) : L.card = M.card := by
  have g := pulse_tip L h
  rw [p] at g
  exact_mod_cast g.unique (pulse_tip M h)

lemma gaps_good (L : Rays) : TwigTree.good (L.map Ray.g) := by
  intro i u
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp u
  exact a.pos

lemma gap_congr (e : ∀ i, 0 < i → pulse i (slot i L) = pulse i (slot i M)) :
    L.map Ray.g = M.map Ray.g := by
  apply Multiset.ext.mpr
  intro i
  by_cases g : 0 < i
  · rw [← slot_count,← slot_count]
    exact pulse_count g (e i g)
  rw [Multiset.count_eq_zero_of_notMem (fun v => g (gaps_good L i v)),
    Multiset.count_eq_zero_of_notMem (fun v => g (gaps_good M i v))]

end Sun

end Atlas
end LeafSplit
end

/- SunLight -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin


variable {u z : K} {f : ℕ → Tube K} {g : ℕ → K}

lemma high_glow (b : OpenAt u z) (ht : ∀ i, 0 < i → Tip (f i) 0 (g i)) (L : Rays) :
    Tip (flare (onset u z) f L) 0 1 :=
  (from_low b ht (L:=L) (w:=1) (fun a _ => a.s.pos)).front

lemma combine {a b c : Tube K} {p i j : K} {w : ℤ}
    (s : Sway w a c p i) (t : Sway w b c p j) :
    Sway w a b p (i-j) :=
  ⟨s.front,t.front,by simpa only [sub_sub_sub_cancel_right] using s.diff.minus t.diff⟩

lemma diff_flare (b : OpenAt u z) (ht : ∀ i, 0 < i → Tip (f i) 0 (g i))
    (a : Above L w) (d : Above M w) (T : Rays) :
    Sway w (flare (onset u z) f (L+T)) (flare (onset u z) f (M+T)) 1
      (signal u z g (grade L w) - signal u z g (grade M w)) := by
  rw [flare_add,flare_add]
  have t := combine (from_low b ht a) (from_low b ht d)
  simpa only [one_mul,zero_add,mul_one] using t.times (Sway.fixed (high_glow b ht T))

lemma every_road (x : Plan) : TwigTree.good x.gaps := by
  simp [TwigTree.good,Plan.gaps,Counts.quad,x.hp,x.hq,x.hr,x.hs]

namespace Clean
variable (d : Clean G H x y L M T)
include d

lemma center_lit (h : Small L w) (b : OpenAt u z) :
    Sway w (activity (onset u z) x.C x.gaps) (activity (onset u z) y.C x.gaps) 0
     (-z⁻¹*(assign w x.C.w (intens u z x.C x.gaps)-assign w y.C.w (intens u z y.C x.gaps))) := by
  rcases lt_or_ge x.C.w w with f|f
  · have u := d.before h f
    rw [u,sub_self,mul_zero]
    exact Sway.fixed ((b.vertex y.C (every_road x)).down (by exact_mod_cast y.C.pos))
  have a := b.sense true x.C (every_road x) (j:=w) (fun _ => f)
  have e := b.sense true y.C (every_road x) (j:=w) (fun _ => f.trans_eq d.c)
  simp only [Coin.hold,Coin.listen,ite_true] at a e
  rw [mul_sub]
  exact combine a e

theorem light (h : Small L w) (b : OpenAt u z) :
    raysum u z (grade L w) + assign w x.C.w (intens u z x.C x.gaps) =
    raysum u z (grade M w) + assign w y.C.w (intens u z y.C x.gaps) := by
  have s := d.low h
  have t := diff_flare (g:=fun _ => 1) (f:=fun _ => 1)
    b (fun _ _ => Tip.one) h.1 s.1 T
  have e : ∀ i : ℕ, ∃ c : K, 0 < i → Tip (tie (onset u z) i) 0 c := by
    intro i
    by_cases v : 0 < i
    · obtain ⟨c,f⟩ := b.joins v
      exact ⟨c,fun _ => f⟩
    exact ⟨0,fun g => (v g).elim⟩
  choose g p using e
  have a := diff_flare b p h.1 s.1 T
  have f := (t.plus ((d.center_lit h b).rooted a)).diff
  have v := register d.t b.law (dot_free b.free)
  rw [output_star,output_star,output,output,gaps_eq,gaps_eq,← d.t.gaps,d.left,d.right] at v
  rw [v,sub_self,signal_flat,signal_flat] at f
  have r := f.unique (Tip.empty _)
  apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero b.cz))
  linear_combination r

end Clean

end Sun

end Atlas
end LeafSplit
end

/- SunPulse -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


variable {I J : Block}

lemma good_rest (g : TwigTree.good (i ::ₘ I)) : TwigTree.good I :=
  fun k h => g k (Multiset.mem_cons_of_mem h)

lemma rho_over (g : 0 < i) (h : i < j) : Tip (rho i j) 0 1 := by
  rw [rho,ite_eq_right h.ne.symm]
  have u := Tip.degree (K:=ℚ) i
  have w := u.minus ((Tip.degree j).down (by omega))
  rw [sub_zero] at w
  simpa only [sub_self,mul_one,div_one] using (u.mul (Tip.small (g.trans h))).div w one_ne_zero

lemma rho_under (g : 0 < j) (h : j < i) : Tip (rho i j) 0 0 := by
  rw [rho,ite_eq_right h.ne]
  have u := Tip.degree (K:=ℚ) i
  have w := (u.down (show (j:ℤ) < i by omega)).minus (Tip.degree j)
  exact ((u.mul (Tip.small g)).div w (by norm_num)).down (by omega)

def earliest (i : ℕ) (I : Block) : ℚ := if ∀ b ∈ I, i < b then 1 else 0

lemma road_top (g : 0 < i) (h : TwigTree.good I) (e : i ∉ I) :
    Tip (road (rho i) I) 0 (earliest i I) := by
  induction I using Multiset.induction_on with
  | empty =>
    simpa [earliest,road] using (Tip.one (K:=ℚ))
  | cons j I ih =>
    have z := h j (by simp)
    have m := ih (good_rest h) (fun w => e (Multiset.mem_cons_of_mem w))
    have f : i ≠ j := fun w => e (by simp [w])
    rw [road,Multiset.map_cons,Multiset.prod_cons]
    rcases lt_or_gt_of_ne f with p|p
    · simpa [earliest,p,road] using (rho_over g p).mul m
    simpa [earliest,p.not_gt,road] using (rho_under z p).mul m

def fullRead (s : Site) (I : Block) (L : Rays) (i : ℕ) :=
  raysum V (near (U^i)) L + current (U^i) s I

lemma hidden (a b : Site) (g : 0 < i) (h : TwigTree.good I) (d : 1 < I.count i)
    (v : fullRead a I L i = fullRead b I M i) : a.L = b.L := by
  have p := (summed L g).plus_left (tipPole a h g) (by omega)
  rw [← fullRead,v] at p
  have q := (summed M g).plus_left (tipPole b h g) (by omega)
  exact res_eq h g (p.unique q)

lemma center_residue (a b : Site) (g : 0 < i) (h : TwigTree.good I) (e : i ∉ I)
    (v : fullRead a (i ::ₘ I) L i = fullRead b (i ::ₘ I) M i) :
    pulse i (slot i L)-pulse i (slot i M) =
      (mark i b.L - mark i a.L) * road (rho i) I := by
  have f : TwigTree.good (i ::ₘ I) := by simpa [TwigTree.good] using And.intro g h
  have p (s : Site) : Tip (current (U^i) s (i ::ₘ I)) (-1) (res i s (i ::ₘ I)) := by
    simpa [e] using tipPole s f g
  have q := (summed L g).plus (p a)
  rw [← fullRead,v] at q
  have r := q.unique ((summed M g).plus (p b))
  simp only [res,road,Multiset.map_cons,Multiset.prod_cons] at r
  apply mul_right_cancel₀ (rho_ne g g)
  unfold road
  linear_combination r

end Sun

end Atlas
end LeafSplit
end

/- Icicle -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice


def rail (p : K) (i j : ℕ) := (1-p^(i+j))⁻¹*(1-p^j)

lemma rail_ne {p : K} (f : Spin.Free p) (i : ℕ) (v : 0 < j) :
    rail p i j ≠ 0 := mul_ne_zero (inv_ne_zero (f _ (by omega))) (f _ v)

lemma dye_eq (u d : K) (i : ℕ) (L : Block) :
    (freeze u d i).dye L = Jet.ratio (shade (u^i) d) (u^i*shade (u^i) d) u L := by
  induction L using Multiset.induction_on with
  | empty => simp [Paint.dye,Jet.ratio,Spin.cuts]
  | cons j L ih =>
    simp only [Jet.ratio,Paint.dye,freeze,Paint.bath,Multiset.map_cons,Multiset.prod_cons,
      cuts_cons] at ih ⊢
    rw [ih,mul_comm (1-u^i*shade (u^i) d * u^j)⁻¹,← div_eq_mul_inv,div_mul_div_comm]

namespace Frost
variable {u d : Tube K} {p : K} (h : Frost u d p)
include h

lemma ray_at (i : ℕ) (g : 0 < j) :
    Tip ((freeze u d i).ray j) 0 (rail p i j) := by
  have a := Tip.one.minus (((h.a.pow i).mul (h.tone i)).mul (h.a.pow j))
  rw [mul_one,← pow_add] at a
  have b := Tip.one.minus ((h.tone i).mul (h.a.pow j))
  rw [one_mul] at b
  simpa only [neg_zero,rail,freeze,Paint.bath] using (a.inv (h.f _ (by omega))).mul b

lemma boundary_at (i : ℕ) (g : 0 < j) :
    Tip ((freeze u d i).boundary j) 0 (rail p i j) := by
  have a := Tip.one.minus ((h.a.pow i).mul (h.a.pow j))
  rw [← pow_add,← pow_add] at a
  have b := Tip.one.minus (h.a.pow j)
  have v := (a.inv (h.f _ (by omega))).mul b
  rw [pow_add u,neg_zero] at v
  exact v

lemma dye_at (i : ℕ) {L : Block} (v : TwigTree.good L) :
    Tip ((freeze u d i).dye L) 0 (road (rail p i) L) :=
  dyer (fun _ g => h.ray_at i g) v

lemma all_boundary (i : ℕ) {L : Block} (v : TwigTree.good L) :
    Tip (road (freeze u d i).boundary L) 0 (road (rail p i) L) :=
  dyer (fun _ g => h.boundary_at i g) v

end Frost

lemma rails (p : K) (i : ℕ) (L : Block) :
    road (rail p i) L = Jet.ratio 1 (p^i) p L := by
  induction L using Multiset.induction_on with
  | empty => simp [Jet.ratio,Spin.cuts,road]
  | cons j L ih =>
    simp only [Jet.ratio,road,Multiset.map_cons,Multiset.prod_cons,cuts_cons] at ih ⊢
    rw [rail,ih,one_mul,pow_add,mul_comm (1-p^i*p^j)⁻¹,← div_eq_mul_inv,div_mul_div_comm]

lemma road_ne {p : K} (f : Spin.Free p) (i : ℕ) {L : Block} (v : TwigTree.good L) :
    road (rail p i) L ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [road]
  | cons j L ih =>
    simp only [road,Multiset.map_cons,Multiset.prod_cons]
    exact mul_ne_zero (rail_ne f i (v j (by simp))) (ih (good_rest v))

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Solstice -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


open Patch Avenue

def uniform (w : ℕ) (L : Rays) := ∀ a ∈ L, a.w = w

def total (L : Rays) : Base := (L.map (fun a => Dial.base a.L)).sum
def launches (L : Rays) : Base := (L.map (fun a => lead U a.s a.g)).sum

lemma ray_total (x : Plan) : total (rays x) =
    Dial.base x.A.L + Dial.base x.B.L + Dial.base x.D.L + Dial.base x.E.L := by
  simp only [total,rays_unfold,Ray.L,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,add_assoc]

lemma ray_launches (x : Plan) : launches (rays x) =
    lead U x.A x.p + lead U x.B x.q + lead U x.D x.r + lead U x.E x.s := by
  simp only [launches,rays_unfold,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,add_assoc]

lemma leaf_cross (t : Site) (m : t.m = w+1) (g : 0 < i) :
    ticket U t i * (1-U) =
      (lead U t i + (1-U⁻¹)*Dial.base t.L) * (1-U)^(w+1) := by
  have r : Dial.base t.L * (1-U)^(w+1) = invD U t := by
    rw [← m,Dial.base,level_steps,Site.m,mul_inv,mul_assoc,inv_mul_cancel₀
      (pow_ne_zero _ pin_free.one),mul_one,invD]
  rw [ticket_shift pin_free pin_ne t g,add_mul,single_shift pin_free t m,mul_assoc,r]
  ring

lemma at_weight (h : uniform w (rays x)) :
    x.A.w=w ∧ x.B.w=w ∧ x.D.w=w ∧ x.E.w=w := by
  simp only [uniform,rays_unfold,Multiset.forall_mem_cons,Ray.w,Multiset.notMem_zero,
    false_implies,implies_true,and_true] at h
  exact h

lemma cross_all (h : uniform w (rays x)) (f : x.Fits .star) :
    ends U x .star * (1-U) =
      (launches (rays x)+(1-U⁻¹)*total (rays x)) * (1-U)^(w+1) := by
  obtain ⟨a,b,d,e⟩ := at_weight h
  rw [ends,ray_launches,ray_total,add_mul,add_mul,add_mul,
    leaf_cross x.A (by rw [f.fst,a]) x.hp,leaf_cross x.B (by rw [f.mid.1,b]) x.hq,
    leaf_cross x.D (by rw [f.mid.2.2,d]) x.hr,leaf_cross x.E (by rw [f.last,e]) x.hs]
  ring

lemma all_launch (h : uniform w (rays x)) :
    coeff w (drop U x .star) = coeff w (1 : Base⟦X⟧) + launches (rays x) := by
  obtain ⟨a,b,d,e⟩ := at_weight h
  rw [star_light U a.ge b.ge d.ge e.ge,a,b,d,e,assign_eq,assign_eq,assign_eq,assign_eq,
    ray_launches]
  abel

lemma uniform_total (t : Contest G H .star .star x y) (p : uniform w (rays x))
    (q : uniform w (rays y)) :
    total (rays x) = total (rays y) ∧ launches (rays x) = launches (rays y) := by
  have f := congrArg (coeff w) (series (u:=U) t pin_free pin_ne)
  rw [all_launch p,all_launch q,add_right_inj] at f
  have h := cross_all p t.row
  rw [terminals pin_free pin_ne t,cross_all q t.col,f] at h
  exact ⟨(mul_left_cancel₀ (free_inv pin_free).one
    (add_left_cancel (mul_right_cancel₀ (pow_ne_zero _ pin_free.one) h))).symm,f⟩

end Sun

end Atlas
end LeafSplit
end

/- Feud -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


def linked (i : ℕ) (L : Rays) := ∀ a ∈ L, a.g = i

lemma linked_slot (i : ℕ) (L : Rays) : linked i (slot i L) :=
  fun _ h => (mem_slot h).2

lemma linked_of_map (e : L.map Ray.g = M.map Ray.g) (h : linked i L) : linked i M := by
  intro a r
  have g : a.g ∈ L.map Ray.g := e.symm ▸ Multiset.mem_map.mpr ⟨a,r,rfl⟩
  obtain ⟨b,m,z⟩ := Multiset.mem_map.mp g
  exact z.symm.trans (h _ m)

structure Feud (w : ℕ) (L M : Rays) : Prop where
  l : uniform w L
  r : uniform w M
  clash : ∀ a ∈ L, a ∈ M → False
  size : L.card = M.card

namespace Feud
variable (v : Feud w L M)
include v

lemma distinct (h : a ∈ L) (k : b ∈ M) (e : a.g = b.g) : a.L ≠ b.L := by
  intro f
  have t := Ray.eq ((v.l a h).trans (v.r b k).symm) f e
  exact v.clash a h (t.symm ▸ k)

lemma no_single (g : 0 < i) (a : linked i L) (b : linked i M)
    (m : pulse i L = pulse i M) (u : L.card = 1) : False := by
  obtain ⟨x,r⟩ := Multiset.card_eq_one.mp u
  obtain ⟨y,s⟩ := Multiset.card_eq_one.mp (v.size.symm.trans u)
  have h : x ∈ L := by rw [r]; simp
  have k : y ∈ M := by rw [s]; simp
  apply v.distinct h k ((a x h).trans (b y k).symm)
  apply mark_eq g x.s.good y.s.good
  simpa [pulse,r,s,Ray.L] using m

lemma no_double (g : 0 < i) (a : linked i L) (b : linked i M)
    (m : pulse i L = pulse i M) (u : L.card = 2)
    (p : wreath L = wreath M ∨ total L = total M) : False := by
  obtain ⟨x,y,r⟩ := Multiset.card_eq_two.mp u
  obtain ⟨z,t,s⟩ := Multiset.card_eq_two.mp (v.size.symm.trans u)
  have h : x ∈ L := by rw [r]; simp
  have k : z ∈ M := by rw [s]; simp
  have l : t ∈ M := by rw [s]; simp
  have f := v.distinct h k ((a x h).trans (b z k).symm)
  have d := v.distinct h l ((a x h).trans (b t l).symm)
  have q : mark i x.L+mark i y.L = mark i z.L+mark i t.L := by simpa [pulse,r,s] using m
  rcases p with p|p
  · have e : x.L+y.L = z.L+t.L := by simpa [wreath,r,s] using p
    have j := congrArg (Gleam.Probe.mark i) e
    rw [mark_add,mark_add] at j
    rcases Gauge.twins q j with c|c
    · exact f (mark_eq g x.s.good z.s.good c.1)
    exact d (mark_eq g x.s.good t.s.good c.1)
  have e : Dial.base x.L+Dial.base y.L=Dial.base z.L+Dial.base t.L := by
    simpa [total,r,s] using p
  rcases Dial.two_values g x.s.good y.s.good z.s.good t.s.good e q with h|h
  · exact f h.1
  exact d h.1

end Feud

end Sun

end Atlas
end LeafSplit
end

/- Solitude -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice


def piece (p : Paint K) (a : Ray) := 1+activity p a.s (a.g ::ₘ 0)
def petals (p : Paint K) (L : Rays) := (L.map (piece p)).prod

lemma petals_eq (p : Paint K) (L : Rays) : flare p (fun _ => 1) L = petals p L :=
  by simp [flare,petals]; rfl

lemma petals_cons (p : Paint K) (a : Ray) (L : Rays) :
    petals p (a ::ₘ L) = piece p a * petals p L :=
  by rw [petals,petals,Multiset.map_cons,Multiset.prod_cons]

lemma petals_add (p : Paint K) (L M : Rays) :
    petals p (L+M) = petals p L * petals p M :=
  by rw [petals,petals,petals,Multiset.map_add,Multiset.prod_add]

lemma collapse {p : Paint K} (z : tie p i = 0) (l : linked i L) :
    flare p (tie p) L = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [flare]
  | cons a L ih =>
    have v := ih (fun b e => l b (Multiset.mem_cons_of_mem e))
    have h := l a (by simp)
    simp only [flare,Multiset.map_cons,Multiset.prod_cons,h,z,zero_mul,add_zero,one_mul] at v ⊢
    exact v

lemma score_eq {p : Paint K} (x : Plan) (v : rays x=L+T)
    (z : tie p i=0) (l : linked i L) :
    score p x .star = petals p (rays x)+activity p x.C x.gaps * flare p (tie p) T := by
  rw [output_star,output,petals_eq,gaps_eq,v,flare_add,collapse z l,one_mul]

lemma only_petals {p : Paint K} (t : Contest G H .star .star x y) (c : x.C = y.C)
    (v : rays x=L+T) (u : rays y=M+T) (z : tie p i=0) (l : linked i L) (m : linked i M)
    (e : score p x .star = score p y .star) :
    petals p L*petals p T = petals p M*petals p T := by
  rw [score_eq x v z l,score_eq y u z m,c,t.gaps,v,u,petals_add,petals_add] at e
  exact add_right_cancel e

lemma merge (p : Paint K) {s t r z : Site} (I J : Block)
    (v : s.w+t.w = r.w+z.w) (e : s.L+t.L = r.L+z.L) :
    activity p s I * activity p t J = activity p r I * activity p z J := by
  have d : p.dye s.L * p.dye t.L = p.dye r.L * p.dye z.L := by
    unfold Paint.dye
    rw [← Multiset.prod_add,← Multiset.prod_add,← Multiset.map_add,← Multiset.map_add,e]
  simp only [activity,mul_mul_mul_comm _ (road p.boundary I) _ (road p.boundary J),
    mul_mul_mul_comm _ (p.dye s.L) _ (p.dye t.L),
    mul_mul_mul_comm _ (p.dye r.L) _ (p.dye z.L),
    mul_mul_mul_comm (-p.r) _ (-p.r),← pow_add,d,v]

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Snow -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice

variable {z z' v : Base} {r : ℤ} {c : ℚ}


def dust (i : ℕ) (z : Base) := U^i*z⁻¹
def glass (i w : ℕ) (z : Base) := freeze (U^w) (dust i z) i

lemma zero_free : Spin.Free (0:ℚ) := by
  intro i g
  rw [zero_pow g.ne',sub_zero]
  exact one_ne_zero

lemma crystals (h : 0 < i) (k : 0 < w) (f : Tip z 0 1) :
    Frost (U^w) (dust i z) 0 := by
  refine ⟨Tip.raised k,?_,zero_free,pow_ne_zero _ pin_ne,
    mul_ne_zero (pow_ne_zero _ pin_ne) (inv_ne_zero f.atOne)⟩
  simpa only [dust,mul_one] using (Tip.raised (K:=ℚ) h).mul f.unit_inv

lemma dust_tip (g : 0 < i) (f : Tip z 0 1) : Tip (dust i z) (i:ℤ) 1 :=
  by simpa only [dust,mul_one] using (Tip.degree i).mul f.unit_inv

lemma dye_zero (h : 0 < i) (k : 0 < w) (f : Tip z 0 1) (s : Site) :
    Tip ((glass i w z).dye s.L) 0 1 := by
  have t := (crystals h k f).dye_at i s.good
  have p (L : Block) (e : TwigTree.good L) : road (rail (0:ℚ) i) L = 1 := by
    induction L using Multiset.induction_on with
    | empty => simp [road]
    | cons j L ih =>
      have q := ih (good_rest e)
      have m := e j (by simp)
      rw [road,Multiset.map_cons,Multiset.prod_cons,← road,q,rail,
        zero_pow (by omega : i+j ≠ 0),zero_pow m.ne']
      simp
  rwa [p s.L s.good] at t

lemma border_zero (h : 0 < i) (k : 0 < w) (f : Tip z 0 1) (q : 0 < j) :
    Tip ((glass i w z).boundary j) 0 1 := by
  have p := (crystals h k f).boundary_at i q
  simpa only [glass,rail,zero_pow (by omega : i+j ≠ 0),zero_pow q.ne',sub_zero,inv_one,one_mul]
    using p

lemma scaled (z : Base) (i w : ℕ) :
    (U^w)^i * ((dust i z)⁻¹)^w = z^w := by
  rw [dust,mul_inv,inv_inv,pow_right_comm,← mul_pow,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero i pin_ne),one_mul]

lemma face (a : Ray) (m : a.w=w) (i : ℕ) (z : Base) :
    piece (glass i w z) a = 1 - z^w * (glass i w z).dye a.L * (glass i w z).boundary a.g := by
  have k : a.s.w=w := m
  rw [piece,activity,k,road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,mul_one,neg_mul,neg_mul,neg_mul,← sub_eq_add_neg]
  change 1 - (U^w)^i * ((dust i z)⁻¹)^w * _ * _ = _
  rw [scaled]
  rfl

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Shiver -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice

variable {z z' v : Base} {r : ℤ} {c : ℚ}


def stretch (w : ℕ) (B : Block) := B.map (fun j => w*j)

lemma stretch_good {B : Block} (h : TwigTree.good B) (k : 0 < w) :
    TwigTree.good (stretch w B) := by
  intro j m
  obtain ⟨l,s,rfl⟩ := Multiset.mem_map.mp m
  exact Nat.mul_pos k (h _ s)

lemma stretch_one (k : 0 < w) : Function.Injective (stretch w) :=
  Multiset.map_injective (fun _ _ h => Nat.eq_of_mul_eq_mul_left k h)

lemma spread (p q u : K) (w : ℕ) (B : Block) :
    Jet.ratio p q (u^w) B = Jet.ratio p q u (stretch w B) := by
  simp only [Jet.ratio,Spin.cuts,stretch,Multiset.map_map,Function.comp_def,pow_mul]

lemma tint (g : 0 < i) (k : 0 < w) (e : a.L ≠ b.L) :
    ∃ d : ℕ, ∃ c : ℚ, c ≠ 0 ∧ ∀ z : Base, Tip z 0 1 →
      Tip ((glass i w z).dye a.L - (glass i w z).dye b.L) (d:ℤ) c := by
  obtain ⟨d,h⟩ := first_of_ne ((stretch_one k).ne (Ne.symm e))
  refine ⟨d,_,h.coef,?_⟩
  intro z f
  have l := crystals g k f
  have v := l.tone i
  have t := h.change (stretch_good b.s.good k) (stretch_good a.s.good k) v ((l.a.pow i).mul v)
  rw [zero_pow g.ne',zero_mul,sub_zero,mul_one] at t
  rw [glass,dye_eq,dye_eq,spread,spread]
  exact t

lemma shiver (g : 0 < i) (k : 0 < w) (p : a.w = w) (q : b.w = w)
    (s : a.g = b.g) (e : a.L ≠ b.L) :
    ∃ d : ℕ, ∃ c : ℚ, c ≠ 0 ∧ ∀ z : Base, Tip z 0 1 →
      Tip (piece (glass i w z) b - piece (glass i w z) a) (d:ℤ) c := by
  obtain ⟨d,c,y,m⟩ := tint g k e
  refine ⟨d,c,y,fun z f => ?_⟩
  rw [face b q,face a p,s,sub_sub_sub_cancel_left,← sub_mul,← mul_sub]
  simpa only [one_pow,one_mul,mul_one] using
    ((f.pow w).twist (m z f)).mul (border_zero g k f b.pos)

end Ice

end Sun

end Atlas
end LeafSplit
end
