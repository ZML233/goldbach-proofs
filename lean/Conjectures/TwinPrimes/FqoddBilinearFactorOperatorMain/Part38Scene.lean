import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part37ResidueLabels
-- SPDX-License-Identifier: Apache-2.0

-- Scene
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

structure Scene (a : Arena T) (n : ℕ) (Z : ℝ) where
  win : a.Window
  ext : a.Extent n Z
  steps : T.u*a.steps ≤ n
  U : ℕ
  V : ℕ
  longer : U ≤ V
  scale : U+V=n+a.s
  H : K[X]
  nz : H ≠ 0
  degree : H.natDegree ≤ n
  free : ∀ p : T.P, ¬T.val p ∣ H
  tail : tau H * (Fintype.card K:ℝ)^(30*a.reach^2) ≤ (Fintype.card K:ℝ)^U

namespace Scene
variable {n : ℕ} {Z R : ℝ} (b : a.Scene n Z) {F : Frame K → T.Labels → ℝ}

def capacity : ℝ := (Fintype.card K:ℝ)^(b.U+b.V)

lemma cap_pos : 0 < b.capacity := by unfold capacity;positivity

lemma div_price : ∑ g ∈ divs b.H, (1/normP g + a.deep b.U) ≤ Z^2 := by
  have ht : tau b.H * a.deep b.U ≤ 1 := by
    rw [deep,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact b.tail
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (add_le_add (div_mass b.degree) ht).trans (by nlinarith only [b.ext.size,b.ext.big])

lemma rated_total (hg : a.outer G) (h : a.Rated G F R) :
    ∑ g ∈ divs b.H, pool F g (b.U-g.natDegree)/normP g ≤ Z^2*(R*T.fuel G) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b.div_price
    (mul_nonneg h.pos.le (T.fuel_pos _).le))
  rw [sum_mul]
  exact sum_le_sum fun _ hd => h.single hg ((mem_divs b.nz).mp hd).1 b.U

end Scene

end
end ShiftFactor.Arena

-- Guide
namespace ShiftFactor.Arena.Scene
open Polynomial Box
open Finset hiding normalize_gcd
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def point (b : a.Scene n Z) (P : Point K) :=
  P.1 ∈ monics K b.U ∧ P.2 ∈ monics K b.V ∧ indiv P

lemma point.left (h : b.point P) : P.1.Monic := (mem_monics.mp h.1).1
lemma point.degree (h : b.point P) : P.1.natDegree=b.U := (mem_monics.mp h.1).2
lemma point.prim (h : b.point P) : indiv P := h.2.2

lemma point.guide_exists (h : b.point P) :
    ∃ w, area P w=b.H ∧ w.1 ∈ ball K b.U := by
  obtain ⟨v,hv⟩ := h.prim.complement
  obtain ⟨A,hA⟩ := center_mod h.left h.degree (b.H*v.1)
  refine ⟨b.H • v+A • P,?_,hA⟩
  rw [area_add,area_mul,area_mul,hv,area_self,mul_zero,mul_one,add_zero]

def guide (b : a.Scene n Z) (P : Point K) :=
  if h : b.point P then h.guide_exists.choose else 0

def divisor (b : a.Scene n Z) (P : Point K) :=
  GCDMonoid.gcd P.1 (b.guide P).1

def tile (b : a.Scene n Z) (P : Point K) : Point K :=
  (P.1/b.divisor P,(b.guide P).1/b.divisor P)

def frame (b : a.Scene n Z) (P : Point K) :=
  chart (b.divisor P) (b.tile P).1 (b.tile P).2

def lift (b : a.Scene n Z) (P : Point K) := combine P (b.guide P)

lemma point.guide_spec (h : b.point P) :
    area P (b.guide P)=b.H ∧ (b.guide P).1 ∈ ball K b.U := by
  rw [guide,dite_eq_left h]
  exact h.guide_exists.choose_spec

lemma point.guide_area (h : b.point P) : area P (b.guide P)=b.H := h.guide_spec.1

lemma point.divisor_monic (h : b.point P) : (b.divisor P).Monic := by
  unfold divisor
  simpa only [normalize_gcd] using monic_normalize
    (gcd_ne_zero_of_left (b:=(b.guide P).1) h.left.ne_zero)

lemma point.divisor_mem (h : b.point P) : b.divisor P ∈ divs b.H := by
  refine (mem_divs b.nz).mpr ⟨h.divisor_monic,?_⟩
  rw [←h.guide_area,area,divisor]
  exact dvd_sub (dvd_mul_of_dvd_left (gcd_dvd_left ..) _)
    (dvd_mul_of_dvd_right (gcd_dvd_right ..) _)

lemma point.tile_prim (h : b.point P) : indiv (b.tile P) :=
  isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h.divisor_monic.ne_zero

end
end ShiftFactor.Arena.Scene

-- Coordinates
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

lemma point.tile_left (h : b.point P) :
    (b.tile P).1.Monic ∧ (b.divisor P).natDegree+(b.tile P).1.natDegree=b.U ∧
      b.divisor P*(b.tile P).1=P.1 := by
  rw [←h.degree]
  exact quotient_monic h.left h.divisor_monic (gcd_dvd_left ..)

lemma point.tile_right (h : b.point P) :
    b.divisor P*(b.tile P).2=(b.guide P).1 :=
  EuclideanDomain.mul_div_cancel' h.divisor_monic.ne_zero (gcd_dvd_right ..)

lemma point.tile_mem (h : b.point P) :
    b.tile P ∈ tiles K (b.U-(b.divisor P).natDegree) := by
  obtain ⟨hm,he,_⟩ := h.tile_left
  refine mem_product.mpr ⟨mem_monics.mpr ⟨hm,by omega⟩,
    unmul_ball h.divisor_monic.ne_zero (i:=b.U) ?_ (by omega)⟩
  rw [h.tile_right]
  exact h.guide_spec.2

lemma point.den (h : b.point P) : (b.frame P).den=P.1 :=
  (chart_den h.divisor_monic h.tile_left.1 _).trans h.tile_left.2.2

lemma point.num (h : b.point P) : (b.frame P).num=(b.guide P).1 :=
  (chart_num h.divisor_monic h.tile_left.1 _).trans h.tile_right

lemma point.height (h : b.point P) : (b.frame P).height=b.U :=
  (congrArg natDegree h.den).trans h.degree

lemma point.form (h : b.point P) (u : Point K) : (b.frame P).form u=(b.lift P u).1 := by
  rw [Frame.form,h.den,h.num,lift,combine,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,
    smul_eq_mul,smul_eq_mul,mul_comm P.1,mul_comm (b.guide P).1]

lemma lift_first (b : a.Scene n Z) (P : Point K) : b.lift P (first K)=P := combine_first ..

lemma point.injective (h : b.point P) : Function.Injective (b.lift P) :=
  combine_inj (by rw [h.guide_area];exact b.nz)

lemma point.areas (h : b.point P) (u v : Point K) :
    area (b.lift P u) (b.lift P v)=b.H*area u v := by
  rw [lift,area_combine,h.guide_area]

lemma point.residue (h : b.point P) :
    (b.tile P).1 ∣ (b.tile P).2*P.2+b.H/b.divisor P := by
  have hd := ((mem_divs b.nz).mp h.divisor_mem).2
  refine ⟨(b.guide P).2,?_⟩
  apply mul_left_cancel₀ h.divisor_monic.ne_zero
  rw [mul_add,←mul_assoc,h.tile_right,EuclideanDomain.mul_div_cancel' h.divisor_monic.ne_zero hd,
    ←mul_assoc,h.tile_left.2.2,←h.guide_area,area]
  ring

end
end ShiftFactor.Arena.Scene

-- CoordinatesFiber
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

lemma point.fiber (hp : b.point P) (hq : b.point Q)
    (hg : b.divisor P=b.divisor Q) (hu : b.tile P=b.tile Q) :
    P.2 ∈ classSet (b.tile Q).1 Q.2 b.V 0 := by
  refine mem_class.mpr ⟨hp.2.1,?_,degree_between hp.2.1 hq.2.1⟩
  have ht := hp.residue
  rw [hg,hu] at ht
  have he := dvd_sub ht hq.residue
  rw [add_sub_add_right_eq_sub,←mul_sub] at he
  exact hq.tile_prim.dvd_of_dvd_mul_left he

lemma point.common_first (hp : b.point P) (hq : b.point Q)
    (hg : b.divisor P=b.divisor Q) (hu : b.tile P=b.tile Q) : P.1=Q.1 := by
  rw [←hp.tile_left.2.2,hg,hu,hq.tile_left.2.2]

variable {S : Finset T.Node}

lemma fiber_card (hs : ∀ x ∈ S, b.point x.1 ∧ x.2=G)
    (hd : ∀ x ∈ S, b.divisor x.1=g) (ht : ∀ x ∈ S, b.tile x.1=u) :
    (S.card:ℝ) ≤ (Fintype.card K:ℝ)^(b.V-(b.U-g.natDegree)) := by
  rcases eq_empty_or_nonempty S with hz|⟨y,hy⟩
  · rw [hz,card_empty,Nat.cast_zero];positivity
  have hp := (hs y hy).1
  have he : (b.tile y.1).1.natDegree=b.U-g.natDegree := by
    have hu := hp.tile_left.2.1
    rw [hd y hy] at hu
    omega
  have hc : S.card ≤ (classSet (b.tile y.1).1 y.1.2 b.V 0).card := by
    refine card_le_card_of_injOn (fun x => x.1.2) ?_ ?_
    · exact fun x hx => (hs x hx).1.fiber hp ((hd x hx).trans (hd y hy).symm)
        ((ht x hx).trans (ht y hy).symm)
    intro x hx z hz hxz
    exact Prod.ext (Prod.ext ((hs x hx).1.common_first (hs z hz).1
      ((hd x hx).trans (hd z hz).symm) ((ht x hx).trans (ht z hz).symm)) hxz)
      ((hs x hx).2.trans (hs z hz).2.symm)
  rw [class_card hp.tile_left.1.ne_zero hp.2.1,he,Nat.sub_zero] at hc
  exact_mod_cast hc

end
end ShiftFactor.Arena.Scene

-- Reading
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def theta (b : a.Scene n Z) (P : Point K) := T.draw (b.tile P) (fun _ => none)
def readAt (b : a.Scene n Z) (F : Frame K → T.Labels → ℝ) (P : Point K) :=
  F (b.frame P) (b.theta P)

lemma point.nonzero (hp : b.point P) (p : T.P) : T.reducePair p (b.tile P) ≠ 0 := by
  intro he
  rcases Palette.reduced hp.tile_prim p with h|h
  · exact h (congrArg Prod.fst he)
  exact h (congrArg Prod.snd he)

lemma point.draw (hp : b.point P) (θ : T.Labels) (p : T.P) :
    T.draw (b.tile P) θ p=direction (-T.remAt p (b.tile P).2) (T.remAt p (b.tile P).1) :=
  ite_eq_right (hp.nonzero p)

lemma point.measured_eq (hp : b.point P) (F : Frame K → T.Labels → ℝ) :
    measured F (b.divisor P) (b.tile P)=b.readAt F P := by
  have he (θ : T.Labels) : T.draw (b.tile P) θ=b.theta P := by
    funext p
    rw [theta,hp.draw,hp.draw]
  simp only [measured,he,Fintype.expect_const,readAt,frame]

lemma point.gate_one (hp : b.point P) (hu : indiv u) (p : T.P) :
    T.label u p=b.theta P p ↔ T.val p ∣ (b.lift P u).1 := by
  have he : ¬T.val p ∣ b.divisor P := fun h => b.free p
    (h.trans ((mem_divs b.nz).mp hp.divisor_mem).2)
  have ht : -(T.remAt p (b.tile P).2) ≠ 0 ∨ T.remAt p (b.tile P).1 ≠ 0 :=
    (Palette.reduced hp.tile_prim p).symm.imp_left neg_ne_zero.mpr
  rw [Palette.label,theta,hp.draw,direction_eq (Palette.reduced hu p) ht,←hp.form,
    frame,chart_form hp.divisor_monic hp.tile_left.1, (T.prime p).2.prime.dvd_mul,
    or_iff_right he,←Palette.vanishes,map_add,map_mul,map_mul,mul_neg,sub_neg_eq_add,
    mul_comm (T.remAt p u.1),mul_comm (T.remAt p u.2)]

lemma point.gate (hp : b.point P) (hu : indiv u) (G : Finset T.P) :
    Box.Agree G (T.label u) (b.theta P) ↔ T.value G ∣ (b.lift P u).1 := by
  simp only [Box.Agree,hp.gate_one hu,Palette.value_dvd]

end
end ShiftFactor.Arena.Scene

-- Resident
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def resident (b : a.Scene n Z) (x : T.Node) :=
  b.point x.1 ∧ a.outer x.2 ∧ T.value x.2 ∣ x.1.1

def population (b : a.Scene n Z) :=
  b.capacity * ∑ G ∈ a.lists, T.fuel G

lemma pop_nonneg (b : a.Scene n Z) : 0 ≤ b.population :=
  mul_nonneg b.cap_pos.le (sum_nonneg fun _ _ => (T.fuel_pos _).le)

lemma resident.pt (h : b.resident x) : b.point x.1 := h.1
lemma resident.list (h : b.resident x) : a.outer x.2 := h.2.1
lemma resident.dvd (h : b.resident x) : T.value x.2 ∣ x.1.1 := h.2.2

variable {S : Finset T.Node}

lemma resident_count_fixed (hs : ∀ x ∈ S, b.resident x) (hg : ∀ x ∈ S, x.2=G) :
    (S.card:ℝ) ≤ b.capacity * T.fuel G := by
  have he : S.card ≤ (cofactors (T.value G) b.U 0 ×ˢ monics K b.V).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      have hr := hs x hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hr.pt.1,by rw [←hg x hx];exact hr.dvd⟩,hr.pt.2.1⟩
    exact fun _ hx _ hy he => Prod.ext he ((hg _ hx).trans (hg _ hy).symm)
  rw [card_product,monics_card] at he
  have hh := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_mul,Nat.cast_pow] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right (cofactor_card (T.monic G) (Nat.zero_le b.U))
    (by positivity)).trans_eq ?_)
  rw [capacity,pow_add,Palette.fuel,pow_zero,one_mul]
  ring

lemma resident_count (hs : ∀ x ∈ S, b.resident x) :
    (S.card:ℝ) ≤ b.population := by
  rw [population,mul_sum]
  have he : (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  rw [he]
  refine group_bound Prod.snd (fun _ h => a.mem_lists.mpr (hs _ h).list) ?_
  intro G _ U hU ht
  simpa using resident_count_fixed (fun _ h => hs _ (hU h)) ht

end
end ShiftFactor.Arena.Scene

-- FiberMean
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

variable {S : Finset T.Node}

lemma fiber_charge (hs : ∀ x ∈ S, b.point x.1 ∧ x.2=G)
    (hd : ∀ x ∈ S, b.divisor x.1=g) (ht : ∀ x ∈ S, b.tile x.1=u) (hr : a.Rated G F R) :
    ∑ x ∈ S, b.readAt F x.1 ≤ (Fintype.card K:ℝ)^(b.V-(b.U-g.natDegree))*measured F g u := by
  refine sum_card_bound ?_ (hr.light ..) (fiber_card hs hd ht)
  intro x hx
  rw [←(hs x hx).1.measured_eq,hd x hx,ht x hx]

lemma tile_weight (b : a.Scene n Z) (g : K[X]) (hu : g.natDegree ≤ b.U) :
    (Fintype.card K:ℝ)^(b.V-(b.U-g.natDegree))*(tiles K (b.U-g.natDegree)).card =
    b.capacity/normP g := by
  rw [tiles_card,Nat.cast_pow,←pow_add,eq_div_iff (by unfold normP;positivity),normP,
    ←pow_add,capacity]
  congr 1
  have := b.longer
  omega

lemma divisor_charge (hs : ∀ x ∈ S, b.point x.1 ∧ x.2=G)
    (hd : ∀ x ∈ S, b.divisor x.1=g) (hr : a.Rated G F R) :
    ∑ x ∈ S, b.readAt F x.1 ≤ b.capacity * (pool F g (b.U-g.natDegree)/normP g) := by
  rcases eq_empty_or_nonempty S with hz|⟨x,hx⟩
  · rw [hz,sum_empty]
    exact mul_nonneg b.cap_pos.le (div_nonneg (hr.pool_pos ..) (by unfold normP;positivity))
  have hu : g.natDegree ≤ b.U := by
    have hk := (hs x hx).1.tile_left.2.1
    rw [hd x hx] at hk
    omega
  rw [←mul_div_assoc,mul_div_right_comm,←b.tile_weight g hu,mul_assoc,pool,←nsmul_eq_mul,
    card_smul_expect,mul_sum]
  refine group_bound (fun x => b.tile x.1) (fun y hy => ?_) ?_
  · rw [←hd y hy];exact (hs y hy).1.tile_mem
  exact fun _ _ _ hU ht => fiber_charge (fun _ h => hs _ (hU h)) (fun _ h => hd _ (hU h)) ht hr

theorem list_charge (hs : ∀ x ∈ S, b.point x.1 ∧ x.2=G) (hg : a.outer G)
    (hr : a.Rated G F R) :
    ∑ x ∈ S, b.readAt F x.1 ≤ b.capacity * (Z^2*(R*T.fuel G)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.rated_total hg hr) b.cap_pos.le)
  rw [mul_sum]
  refine group_bound (fun x => b.divisor x.1) (fun _ hx => (hs _ hx).1.divisor_mem) ?_
  exact fun _ _ _ hU hd => divisor_charge (fun _ h => hs _ (hU h)) hd hr

end
end ShiftFactor.Arena.Scene
