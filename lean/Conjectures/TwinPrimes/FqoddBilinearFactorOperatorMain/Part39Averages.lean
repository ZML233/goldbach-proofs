import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part38Scene
-- SPDX-License-Identifier: Apache-2.0

-- Averages
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

variable {S : Finset T.Node}

def lost (b : a.Scene n Z) (x : T.Node) :=
  a.fault (b.frame x.1) x.2 (b.theta x.1)

def power (b : a.Scene n Z) (x : T.Node) :=
  a.survival (b.frame x.1) x.2 (b.theta x.1)

lemma lost_nonneg (b : a.Scene n Z) (x : T.Node) : 0 ≤ b.lost x := a.fault_nonneg ..
lemma power_nonneg (b : a.Scene n Z) (x : T.Node) : 0 ≤ b.power x := a.survival_nonneg ..

theorem averages (hs : ∀ x ∈ S, b.resident x) (φ : Frame K → Finset T.P → T.Labels → ℝ)
    (hr : ∀ G, a.outer G → a.Rated G (fun f => φ f G) R) :
    ∑ x ∈ S, φ (b.frame x.1) x.2 (b.theta x.1) ≤ b.population * (Z^2*R) := by
  rw [population,mul_assoc,mul_comm (∑ G ∈ a.lists, T.fuel G),mul_sum,mul_sum]
  refine group_bound Prod.snd (fun _ h => a.mem_lists.mpr (hs _ h).list) ?_
  intro G hg U hU ht
  rw [mul_assoc (Z^2)]
  have hl := (a.mem_lists).mp hg
  refine le_trans ?_ (list_charge (fun x hx => ⟨(hs x (hU hx)).pt,ht x hx⟩) hl (hr G hl))
  exact sum_le_sum fun x hx => by rw [ht x hx];exact le_rfl

theorem total_lost (hs : ∀ x ∈ S, b.resident x) :
    ∑ x ∈ S, b.lost x ≤ b.population * (a.J/Z^38) := by
  refine (averages hs a.fault (fun _ hg => rate_fault b.win b.ext hg)).trans_eq ?_
  have hz := b.ext.pos
  rw [show 40=38+2 from rfl,pow_add]
  field_simp

theorem total_power (hs : ∀ x ∈ S, b.resident x) :
    ∑ x ∈ S, b.power x ≤ b.population * (Z^2*a.strength Z) :=
  averages hs a.survival (fun G _ => rate_survival b.win b.ext b.steps G)

end
end ShiftFactor.Arena.Scene

-- Locating
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def together (b : a.Scene n Z) (P Q : Point K) :=
  ∃ t ∈ ball K a.s, area P Q=b.H*t

lemma together.rfl (b : a.Scene n Z) (P : Point K) : b.together P P :=
  ⟨0,zero_ball ..,by rw [area_self,mul_zero]⟩

lemma together.symm (h : b.together P Q) : b.together Q P := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨-t,ball_neg ht,by rw [area_flip,he,mul_neg]⟩

lemma together.dvd (h : b.together P Q) : b.H ∣ area P Q := by
  obtain ⟨t,_,ht⟩ := h
  exact ⟨t,ht⟩

def locate (b : a.Scene n Z) (P Q : Point K) : Point K :=
  if h : ∃ z, b.lift P z=Q then h.choose else 0

lemma point.lift_locate (hp : b.point P) (h : b.H ∣ area P Q) :
    b.lift P (b.locate P Q)=Q := by
  obtain ⟨t,he⟩ := h
  have he' : area P (Q-t • b.guide P)=0 := by
    rw [area_sub,area_mul,hp.guide_area,he,mul_comm,sub_self]
  obtain ⟨v,hv⟩ := area_zero hp.prim he'
  have hx : ∃ z, b.lift P z=Q := ⟨(v,t),(sub_eq_iff_eq_add.mp hv).symm⟩
  rw [locate,dite_eq_left hx]
  exact hx.choose_spec

lemma point.lift_area (hp : b.point P) (u : Point K) :
    area P (b.lift P u)=b.H*u.2 := by
  simpa only [lift_first,area_first] using hp.areas (first K) u

lemma point.locate_lift (hp : b.point P) (u : Point K) :
    b.locate P (b.lift P u)=u :=
  hp.injective (hp.lift_locate ⟨_,hp.lift_area u⟩)

lemma point.locate_self (hp : b.point P) : b.locate P P=first K := by
  simpa only [lift_first] using hp.locate_lift (first K)

lemma point.bridge (hp : b.point P) (h₁ : b.H ∣ area P Q) (h₂ : b.H ∣ area P L) :
    b.H ∣ area Q L := by
  have he := hp.areas (b.locate P Q) (b.locate P L)
  rw [hp.lift_locate h₁,hp.lift_locate h₂] at he
  exact ⟨_,he⟩

lemma point.primitive_back (hp : b.point P) (hq : indiv Q) (h : b.H ∣ area P Q) :
    indiv (b.locate P Q) := by
  obtain ⟨v,hv⟩ := hq.complement
  rw [←hp.lift_locate h,lift,combine,area_add_left,area_mul_left,area_mul_left] at hv
  exact ⟨area P v,area (b.guide P) v,by rw [mul_comm,mul_comm (area (b.guide P) v)];exact hv⟩

end
end ShiftFactor.Arena.Scene

-- Together
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

lemma together.deck (h : b.together P Q) (hp : b.point P) (hq : Q.1 ∈ monics K b.U) :
    b.locate P Q ∈ (b.frame P).deck a.s := by
  rw [Frame.mem_deck,hp.height,hp.form,hp.lift_locate h.dvd]
  refine ⟨?_,hq⟩
  have he := hp.lift_area (b.locate P Q)
  rw [hp.lift_locate h.dvd] at he
  obtain ⟨t,ht,he'⟩ := h
  exact (mul_left_cancel₀ b.nz (he'.symm.trans he)) ▸ ht

lemma point.from_deck (hp : b.point P) (hu : u ∈ (b.frame P).deck a.s) :
    b.together P (b.lift P u) ∧ (b.lift P u).1 ∈ monics K b.U := by
  rw [Frame.mem_deck,hp.form,hp.height] at hu
  exact ⟨⟨_,hu.1,hp.lift_area u⟩,hu.2⟩

lemma point.common (hp : b.point P) (hq : Q.1 ∈ monics K b.U) (hl : L.1 ∈ monics K b.U)
    (h : b.together P Q) (k : b.together P L) :
    b.together Q L := by
  refine ⟨_,(b.frame P).deck_area (h.deck hp hq) (k.deck hp hl),?_⟩
  rw [←hp.areas,hp.lift_locate h.dvd,hp.lift_locate k.dvd]

structure Pair (b : a.Scene n Z) (P Q : Point K) : Prop where
  left : b.point P
  right : b.point Q
  same : b.together P Q

lemma Pair.symm (h : b.Pair P Q) : b.Pair Q P := ⟨h.right,h.left,h.same.symm⟩

lemma Pair.deck (h : b.Pair P Q) : b.locate P Q ∈ (b.frame P).deck a.s :=
  h.same.deck h.left h.right.1

lemma Pair.lift (h : b.Pair P Q) : b.lift P (b.locate P Q)=Q :=
  h.left.lift_locate h.same.dvd

lemma Pair.prim (h : b.Pair P Q) : indiv (b.locate P Q) :=
  h.left.primitive_back h.right.prim h.same.dvd

lemma Pair.trans (h : b.Pair P Q) (k : b.Pair Q L) : b.Pair P L :=
  ⟨h.left,k.right,h.right.common h.left.1 k.right.1 h.same.symm k.same⟩

end
end ShiftFactor.Arena.Scene

-- Reorient
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def reorient (b : a.Scene n Z) (P Q : Point K) (u : Point K) :=
  b.locate Q (b.lift P u)

namespace Pair
variable (h : b.Pair P Q)
include h

lemma reorient_lift (v : Point K) : b.lift Q (b.reorient P Q v)=b.lift P v :=
  h.right.lift_locate (h.left.bridge h.same.dvd ⟨_,h.left.lift_area v⟩)

lemma reorient_inv (v : Point K) : b.reorient Q P (b.reorient P Q v)=v :=
  h.left.injective ((h.symm.reorient_lift _).trans (h.reorient_lift v))

lemma reorient_inj : Function.Injective (b.reorient P Q) :=
  Function.LeftInverse.injective h.reorient_inv

lemma reorient_deck (hv : v ∈ (b.frame P).deck a.s) :
    b.reorient P Q v ∈ (b.frame Q).deck a.s := by
  obtain ⟨h1,h2⟩ := h.left.from_deck hv
  exact (h.left.common h.right.1 h2 h.same h1).deck h.right h2

lemma reorient_area (u v : Point K) :
    area (b.reorient P Q u) (b.reorient P Q v)=area u v := by
  apply mul_left_cancel₀ b.nz
  rw [←h.right.areas,h.reorient_lift,h.reorient_lift,h.left.areas]

lemma reorient_form (u : Point K) :
    (b.frame Q).form (b.reorient P Q u)=(b.frame P).form u := by
  rw [h.right.form,h.reorient_lift,h.left.form]

lemma reorient_prim (hu : indiv u) : indiv (b.reorient P Q u) := by
  obtain ⟨v,hv⟩ := hu.complement
  exact area_unit ((h.reorient_area u v).trans hv)

lemma reorient_repels {M : K[X]} {j : ℕ} (hu : (b.frame P).repels u M j) :
    (b.frame Q).repels (b.reorient P Q u) M j := by
  intro v hv ht
  have he := h.symm.reorient_area (b.reorient P Q u) v
  rw [h.reorient_inv,hv] at he
  refine hu _ he ?_
  rw [h.symm.reorient_form,h.left.height,←h.right.height]
  exact ht

lemma reorient_gate (hu : indiv u) (G : Finset T.P) :
    Box.Agree G (T.label (b.reorient P Q u)) (b.theta Q) ↔
      Box.Agree G (T.label u) (b.theta P) := by
  rw [h.right.gate (h.reorient_prim hu),h.reorient_lift,h.left.gate hu]

end Pair

end
end ShiftFactor.Arena.Scene

-- Spin
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def spin (b : a.Scene n Z) (P Q : Point K) (x : T.Node) : T.Node :=
  (b.reorient P Q x.1,x.2)

def nodeAt (b : a.Scene n Z) (P : Point K) (x : T.Node) : T.Node :=
  (b.locate P x.1,x.2)

namespace Pair
variable (h : b.Pair P Q)
include h

lemma spin_inv (x : T.Node) : b.spin Q P (b.spin P Q x)=x :=
  Prod.ext (h.reorient_inv _) rfl

lemma spin_inj : Function.Injective (b.spin P Q) :=
  Function.LeftInverse.injective h.spin_inv

lemma spin_local (x : T.Node) (he : b.together P x.1) :
    b.spin P Q (b.nodeAt P x)=b.nodeAt Q x := by
  simp only [spin,nodeAt,reorient,h.left.lift_locate he.dvd]

lemma spin_root (G : Finset T.P) : b.spin P Q (b.locate P Q,G)=rooted G :=
  Prod.ext (by simp only [spin,reorient,h.lift,h.right.locate_self]) rfl

lemma spin_good (hx : a.outer x.2) :
    a.good (b.frame P) x ↔ a.good (b.frame Q) (b.spin P Q x) := by
  refine Compatible.good_eq ⟨rfl,fun M j _ _ => ⟨h.reorient_repels,fun he => ?_⟩⟩ b.win hx
  change (b.frame Q).repels (b.reorient P Q x.1) M j at he
  have hy := h.symm.reorient_repels he
  rwa [h.reorient_inv] at hy

lemma spin_node (hx : x ∈ a.nodes (b.frame P)) :
    b.spin P Q x ∈ a.nodes (b.frame Q) := by
  obtain ⟨h1,h2,h3,h4⟩ := (a.mem_nodes _).mp hx
  exact (a.mem_nodes _).mpr ⟨h.reorient_deck h1,h2,h.reorient_prim h3,(h.spin_good h2).mp h4⟩

lemma spin_entry (x y : T.Node) : a.entry (b.spin P Q x) (b.spin P Q y)=a.entry x y := by
  simp only [entry,adjacent,linked,kernel,phaseAt,spin,h.reorient_area]
  split <;> simp_all

lemma spin_flag (hx : indiv x.1) :
    flag (b.spin P Q x).2 (T.label (b.spin P Q x).1) (b.theta Q) =
      flag x.2 (T.label x.1) (b.theta P) := by
  simp only [flag,spin,h.reorient_gate hx]

end Pair

end
end ShiftFactor.Arena.Scene
