import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part31Arena
-- SPDX-License-Identifier: Apache-2.0

-- Track
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {θ : T.Labels} {S : Finset T.Node}

def visit (x y : T.Node) (E : Finset T.P) (θ : T.Labels) (p : T.P) :=
  p ∈ y.2 \ x.2 ∧ T.label y.1 p=θ p ∧ Disjoint (T.headSet p (y.2 \ x.2)) E

def top (x : T.Node) (p : T.P) (y : T.Node) := T.headSet p (y.2 \ x.2)
def bottom (x : T.Node) (p : T.P) (y : T.Node) := T.tailSet p (y.2 \ x.2)
def side (x : T.Node) (p : T.P) (y : T.Node) := T.value (x.2 ∩ y.2)*T.value (bottom x p y)

lemma adjacent.route (ha : a.adjacent x y) : x.2 ∩ y.2 ∈ a.routes x.2 := ha.1

lemma adjacent.set (ha : a.adjacent x y) (hy : a.legal f y) : T.single (y.2 \ x.2) :=
  (ha.symm.left hy.out).1

lemma adjacent.top_mem (ha : a.adjacent x y) (hy : a.legal f y) (p : T.P) :
    top x p y ∈ T.options (T.above (T.color p)) := Palette.head_options (ha.set hy) p

lemma adjacent.bottom_mem (ha : a.adjacent x y) (hy : a.legal f y) (p : T.P) :
    bottom x p y ∈ T.options (T.below (T.color p)) := Palette.tail_options (ha.set hy) p

lemma adjacent.part (_ha : a.adjacent x y) : y.2 \ (x.2 ∩ y.2)=y.2 \ x.2 := by
  rw [inter_comm,diff_id]

lemma adjacent.pack (ha : a.adjacent x y) : T.value (x.2 ∩ y.2)*T.value (y.2 \ x.2)=T.value y.2 :=
  (congrArg (T.value (x.2 ∩ y.2)*·) (congrArg T.value ha.part).symm).trans
    (Palette.cut_value (route_sub ha.2.1))

lemma visit.weight (hv : visit x y E θ p) (ha : a.adjacent x y) (hy : a.legal f y) (hp : p ∈ E) :
    T.fuel ((y.2 \ x.2) \ E)=T.fuel (top x p y)*T.fuel (bottom x p y \ E) :=
  Palette.release_split (ha.set hy) hv.1 hp hv.2.2

lemma visit.pack (hv : visit x y E θ p) (ha : a.adjacent x y) (hy : a.legal f y) :
    T.value y.2=T.val p*(side x p y*T.value (top x p y)) := by
  rw [←ha.pack,Palette.factor (ha.set hy) hv.1]
  unfold side bottom top
  ring

lemma visit.cop (hv : visit x y E θ p) : ¬T.val p ∣ T.value x.2 :=
  fun h => (mem_sdiff.mp hv.1).2 (Palette.dvd_value.mp h)

lemma visit.area (hv : visit x y E θ p) (hv' : visit x z E θ p)
    (hy : indiv y.1) (hz : indiv z.1) : T.val p ∣ ShiftFactor.area y.1 z.1 :=
  (Palette.label_eq hy hz p).mp (hv.2.1.trans hv'.2.1.symm)

lemma visit.exists_of_seen (h : ¬Disjoint E (y.2 \ x.2))
    (he : seen (y.2 \ x.2) E (T.label y.1) θ ≠ 0) :
    ∃ p ∈ E, visit x y E θ p := by
  obtain ⟨p,hp,hq,hd⟩ := Palette.greatest_touch h
  have hl : Box.Agree ((y.2 \ x.2) ∩ E) (T.label y.1) θ := by
    by_contra hn
    exact he (by rw [seen,flag_off hn,mul_zero])
  exact ⟨p,hp,hq,hl p (mem_inter.mpr ⟨hq,hp⟩),hd⟩

lemma linked_of_share (ha : a.adjacent x y) (h : x.2 ∩ y.2=D) : a.linked D x y :=
  h ▸ (show a.linked (x.2 ∩ y.2) x y from ha)

lemma cluster_of_share (hs : ∀ y ∈ S, a.legal f y ∧ a.adjacent x y)
    (hd : ∀ y ∈ S, x.2 ∩ y.2=D) (he : ∀ y ∈ S, y.2 \ x.2=A) :
    a.cluster f x D A S := by
  intro y hy
  obtain ⟨h1,h2⟩ := hs y hy
  exact ⟨h1,linked_of_share h2 (hd _ hy),by rw [←hd _ hy,h2.part,he _ hy]⟩

end
end ShiftFactor.Arena

-- Coincide
namespace ShiftFactor.Arena
open Polynomial Finset Box FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {P : K[X]} {u v w : Point K} {θ : T.Labels}

omit [DecidableEq K] [Fintype K] in
lemma divide_point (hp : primeP P) (hn : ¬P ∣ area u v) (hu : P ∣ area u w)
    (hv : P ∣ area v w) : ∃ t : Point K, w=P • t := by
  rw [area_flip,dvd_neg] at hv
  have hd (m : Point K → K[X]) (ha : ∀ x y, m (x+y)=m x+m y)
      (hm : ∀ A x, m (A • x)=A*m x) : P ∣ m w := by
    have h := congrArg m (area_solve u v w)
    rw [ha,hm,hm,hm] at h
    have he : P ∣ area u v*m w := by
      rw [h];exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hu _)
    exact (hp.2.prime.dvd_or_dvd he).resolve_left hn
  obtain ⟨b,hb⟩ := hd Prod.fst (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨c,hc⟩ := hd Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨(b,c),Prod.ext hb hc⟩

lemma visit.ne_zero (hv : visit x y E θ p) (hh : hit x y) :
    ¬T.val p ∣ ShiftFactor.area x.1 y.1 := by
  intro h
  have hd := Palette.dvd_value.mpr (mem_sdiff.mp hv.1).1
  apply hv.cop
  rw [←sub_add_cancel (T.value x.2) (T.value y.2),←hh]
  exact dvd_add h hd

lemma visit.divide (hv : visit x y E θ p) (hv' : visit x z E θ p)
    (hy : indiv y.1) (hz : indiv z.1) (h1 : hit x y) (h2 : hit x z) :
    ∃ t : Point K, z.1-y.1=T.val p • t := by
  refine divide_point (T.prime _) (hv.ne_zero h1) ?_ ?_
  · rw [area_sub,h1,h2,show T.value x.2-T.value z.2-(T.value x.2-T.value y.2)=
      T.value y.2-T.value z.2 by ring]
    exact dvd_sub (Palette.dvd_value.mpr (mem_sdiff.mp hv.1).1)
      (Palette.dvd_value.mpr (mem_sdiff.mp hv'.1).1)
  rw [area_sub,area_self,sub_zero]
  exact hv.area hv' hy hz

lemma form_small (hy : a.legal f y) (hz : a.legal f z) (h : z.1-y.1=T.val p • w) :
    f.form w ∈ ball K (f.height-T.lo (T.color p)) := by
  have hh := (f.mem_slab.mp (f.diff hz.deck hy.deck)).2
  rw [h,f.form_mul] at hh
  exact unmul_ball (T.prime p).2.ne_zero hh (by have := (T.rank p).1;omega)

lemma scaled_det (hy : a.legal f y) (hz : a.legal f z) (h : z.1-y.1=T.val p • w)
    (h1 : hit x y) (h2 : hit x z) (hv : visit x y E θ p) (hv' : visit x z E θ p)
    (ha : a.adjacent x y) (ha' : a.adjacent x z)
    (ht : top x p y=top x p z) :
    area x.1 w=(side x p y-side x p z)*T.value (top x p y) := by
  apply mul_left_cancel₀ (T.prime p).2.ne_zero
  rw [←area_mul,←h,area_sub,h1,h2,hv.pack ha hy,hv'.pack ha' hz,ht];ring

lemma clash (hy : a.legal f y) (hz : a.legal f z)
    (h1 : hit x y) (h2 : hit x z) (hv : visit x y E θ p) (hv' : visit x z E θ p)
    (ha : a.adjacent x y) (ha' : a.adjacent x z)
    (ht : top x p y=top x p z) (hne : side x p y ≠ side x p z) :
    conflict f x (T.color p) (top x p y) := by
  obtain ⟨w,hw⟩ := hv.divide hv' hy.prim hz.prim h1 h2
  refine ⟨_,(mem_routes.mp ha.route).1,_,ha.bottom_mem hy p,
    _,(mem_routes.mp ha'.route).1,_,ha'.bottom_mem hz p,sub_ne_zero.mpr hne,?_⟩
  exact fun hr => hr w (scaled_det hy hz hw h1 h2 hv hv' ha ha' ht) (form_small hy hz hw)

end
end ShiftFactor.Arena

-- Peak
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {θ : T.Labels} {S : Finset T.Node}

lemma hit_same (hx : a.legal f x) (hy : a.legal f y) (hz : a.legal f z)
    (h1 : hit x y) (h2 : hit x z) (he : T.value y.2=T.value z.2) : y=z := by
  exact Prod.ext (f.area_unique hx.deck hx.prim hy.deck hz.deck (by rw [h1,h2,he]))
    (T.value_inj he)

lemma bottom_unique (hx : a.legal f x) (hy : a.legal f y) (hz : a.legal f z)
    (h1 : hit x y) (h2 : hit x z) (hv : visit x y E θ p) (hv' : visit x z E θ p)
    (ha : a.adjacent x y) (ha' : a.adjacent x z)
    (ht : top x p y=top x p z) (he : side x p y=side x p z) : y=z :=
  hit_same hx hy hz h1 h2 (by rw [hv.pack ha hy,hv'.pack ha' hz,ht,he])

def family (a : Arena T) (f : Frame K) (x : T.Node) (E : Finset T.P) (θ : T.Labels)
    (p : T.P) (y : T.Node) :=
  a.legal f y ∧ a.adjacent x y ∧ visit x y E θ p

def pointed (a : Arena T) (f : Frame K) (x : T.Node) (E : Finset T.P) (θ : T.Labels)
    (p : T.P) (A : Finset T.P) (y : T.Node) :=
  a.family f x E θ p y ∧ hit x y ∧ top x p y=A

lemma pointed.unique (hx : a.legal f x) (hy : a.pointed f x E θ p A y)
    (hz : a.pointed f x E θ p A z) (hc : ¬conflict f x (T.color p) A) : y=z := by
  obtain ⟨⟨hy,ha,hv⟩,h1,ht⟩ := hy
  obtain ⟨⟨hz,hb,hw⟩,h2,hu⟩ := hz
  subst A
  exact bottom_unique hx hy hz h1 h2 hv hw ha hb hu.symm
    (not_ne_iff.mp fun he => hc (clash hy hz h1 h2 hv hw ha hb hu.symm he))

lemma pointed.unique_sides (hx : a.legal f x) (hy : a.pointed f x E θ p A y)
    (hz : a.pointed f x E θ p A z) (hd : x.2 ∩ y.2=x.2 ∩ z.2)
    (hb : bottom x p y=bottom x p z) : y=z := by
  obtain ⟨⟨hy,ha,hv⟩,h1,ht⟩ := hy
  obtain ⟨⟨hz,ha',hv'⟩,h2,hu⟩ := hz
  exact bottom_unique hx hy hz h1 h2 hv hv' ha ha' (ht.trans hu.symm)
    (by rw [side,side,hd,hb])

lemma pointed.weight (hp : p ∈ E) (hy : a.pointed f x E θ p A y) :
    T.fuel ((y.2 \ x.2) \ E)=T.fuel A*T.fuel (bottom x p y \ E) := by
  obtain ⟨⟨hy,ha,hv⟩,_,ht⟩ := hy
  rw [hv.weight ha hy hp,ht]

lemma pointed.good_bound (hx : a.legal f x) (hp : p ∈ E)
    (hs : ∀ y ∈ S, a.pointed f x E θ p A y) (hc : ¬conflict f x (T.color p) A) :
    ∑ y ∈ S, T.fuel ((y.2 \ x.2) \ E) ≤ T.fuel A := by
  refine sum_subsingleton_bound (fun y hy => ?_) (T.fuel_pos _).le
    (fun _ hy _ hz => (hs _ hy).unique hx (hs _ hz) hc)
  rw [(hs y hy).weight hp]
  exact mul_le_of_le_one_right (T.fuel_pos _).le (T.fuel_le_one _)

end
end ShiftFactor.Arena

-- PeakedSum
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {θ : T.Labels} {S : Finset T.Node} {n : ℕ}

def changing (T : Palette K) (n : ℕ) := ((T.bound:ℝ)+n)^T.u
def plain (T : Palette K) := (T.bound:ℝ)^T.u

omit [DecidableEq K] in
lemma changing_nonneg (T : Palette K) (n : ℕ) : 0 ≤ changing T n := by
  unfold changing;positivity

omit [DecidableEq K] in
lemma plain_nonneg (T : Palette K) : 0 ≤ plain T := by unfold plain;positivity

lemma pointed.fixed_bound (hx : a.legal f x) (hp : p ∈ E) (he : E.card ≤ n)
    (hs : ∀ y ∈ S, a.pointed f x E θ p A y) (hd : ∀ y ∈ S, x.2 ∩ y.2=D) :
    ∑ y ∈ S, T.fuel ((y.2 \ x.2) \ E) ≤ T.fuel A*changing T n := by
  have h := Palette.released_sum (T.below_sub (T.color p)) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (T.fuel_pos A).le)
  rw [mul_sum]
  have hm (y) (hy : y ∈ S) := (hs y hy).1.2.1.bottom_mem (hs y hy).1.1 p
  refine group_bound (bottom x p) hm ?_
  intro B _ U hu hb
  refine sum_subsingleton_bound (fun y hy => ?_)
    (mul_nonneg (T.fuel_pos _).le (T.fuel_pos _).le) ?_
  · rw [(hs y (hu hy)).weight hp,hb _ hy]
  intro y hy z hz
  exact (hs y (hu hy)).unique_sides hx (hs z (hu hz))
    ((hd _ (hu hy)).trans (hd _ (hu hz)).symm) ((hb _ hy).trans (hb _ hz).symm)

lemma pointed.bad_bound (hx : a.legal f x) (hp : p ∈ E) (he : E.card ≤ n)
    (hs : ∀ y ∈ S, a.pointed f x E θ p A y) :
    ∑ y ∈ S, T.fuel ((y.2 \ x.2) \ E) ≤ a.J*(T.fuel A*changing T n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (route_count hx.out)
    (mul_nonneg (T.fuel_pos _).le (changing_nonneg T n)))
  refine group_const (fun y => x.2 ∩ y.2) (fun _ hy => (hs _ hy).1.2.1.route) ?_
  exact fun _ _ _ hu hd => pointed.fixed_bound hx hp he (fun _ hy => hs _ (hu hy)) hd

lemma pointed.all_bound (hx : a.legal f x) (hp : p ∈ E) (he : E.card ≤ n)
    (hs : ∀ y ∈ S, a.pointed f x E θ p A y) :
    ∑ y ∈ S, T.fuel ((y.2 \ x.2) \ E) ≤ T.fuel A+
      a.J*changing T n*(if conflict f x (T.color p) A then T.fuel A else 0) := by
  split
  · rw [mul_right_comm a.J, mul_assoc a.J]
    exact (pointed.bad_bound hx hp he hs).trans (le_add_of_nonneg_left (T.fuel_pos _).le)
  rw [mul_zero,add_zero]
  exact pointed.good_bound hx hp hs (by assumption)

lemma family.hit_bound (hx : a.legal f x) (hp : p ∈ E) (he : E.card ≤ n)
    (hs : ∀ y ∈ S, a.family f x E θ p y) :
    (∑ y ∈ S with hit x y, T.fuel ((y.2 \ x.2) \ E)) ≤
      plain T+a.J*changing T n*(1/a.gap) := by
  have hb := hx.2.2.2.2 (T.color p) (T.eligible p)
  rw [sum_filter] at hb
  refine le_trans ?_ (add_le_add (Palette.sum_rates (T.above_sub (T.color p)))
    (mul_le_mul_of_nonneg_left hb (mul_nonneg a.J_pos.le (changing_nonneg _ n))))
  rw [mul_sum,←sum_add_distrib]
  refine group_bound (top x p) ?_ ?_
  · intro y hy
    have hv := hs _ (mem_filter.mp hy).1
    exact hv.2.1.top_mem hv.1 p
  intro A _ U hu hu'
  exact pointed.all_bound hx hp he (fun y hy => ⟨hs _ (mem_filter.mp (hu hy)).1,
    (mem_filter.mp (hu hy)).2,hu' y hy⟩)

end
end ShiftFactor.Arena

-- Compared
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {S : Finset T.Node} {θ : T.Labels} {n : ℕ}

lemma family.small (hx : a.legal f x) (hs : ∀ y ∈ S, a.family f x E θ p y)
    (hd : ∀ y ∈ S, x.2 ∩ y.2=D) (he : ∀ y ∈ S, y.2 \ x.2=A) :
    S.card ≤ Fintype.card K^(a.y-a.h) := by
  rcases eq_empty_or_nonempty S with hz|⟨z,hz⟩
  · simp [hz]
  have h (y) (hy : y ∈ S) := hs y hy
  have hc := cluster_of_share (fun y hy => ⟨(h y hy).1,(h y hy).2.1⟩) hd he
  have hr := (hc z hz).2.1.1
  have hn : ¬T.val p ∣ T.value D := fun hv => (h _ hz).2.2.cop
    (Palette.dvd_value.mpr (route_sub hr (Palette.dvd_value.mp hv)))
  rw [←card_image_of_injOn hc.inj]
  apply Frame.line_bound hx.deck hx.prim (hx.balanced hr) a.half
    (T.nz D) (route_degree hr) (T.prime p) hn (a.hsmall.trans (T.min_deg p))
  · exact image_subset_iff.mpr fun y hy => (h y hy).1.deck
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact (hc y hy).2.1.2.2
  intro v hv w hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  exact (h y hy).2.2.area (h z hz).2.2 (h y hy).1.prim (h z hz).1.prim

lemma small_fraction (a : Arena T) {m : ℕ} (hm : m ≤ Fintype.card K^(a.y-a.h)) :
    (m:ℝ)* (a.peak/a.N) ≤ a.peak/a.gap := by
  have h1 : (m:ℝ)*a.gap ≤ a.N := by
    unfold N gap
    have ht := a.half
    have h2 := Nat.mul_le_mul_right (Fintype.card K^a.h) hm
    rw [←pow_add,Nat.sub_add_cancel (show a.h ≤ a.y by omega)] at h2
    exact_mod_cast h2
  rw [le_div_iff₀ a.gap_pos,div_eq_mul_inv]
  calc
    _ = a.peak*((m:ℝ)*a.gap)/a.N := by ring
    _ ≤ _ := div_le_of_le_mul₀ a.N_pos.le a.peak_nonneg
       (mul_le_mul_of_nonneg_left h1 a.peak_nonneg)

lemma family.compare_fixed (hx : a.legal f x) (he : E.card ≤ n)
    (hs : ∀ y ∈ S, a.family f x E θ p y) (hd : ∀ y ∈ S, x.2 ∩ y.2=D) :
    ∑ y ∈ S, (a.peak/a.N)*T.fuel ((y.2 \ x.2) \ E) ≤ a.peak/a.gap*changing T n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Palette.released_sum (T:=T) (Subset.refl T.I) he)
    (div_nonneg a.peak_nonneg a.gap_pos.le))
  rw [mul_sum]
  refine group_bound (fun y => y.2 \ x.2)
    (fun _ hy => Palette.mem_options.mpr ((hs _ hy).2.1.set (hs _ hy).1)) ?_
  intro A _ U hu ha
  have hc := family.small hx (fun _ hy => hs _ (hu hy)) (fun _ hy => hd _ (hu hy)) ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (a.small_fraction hc) (T.fuel_pos _).le)
  rw [mul_assoc,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ hy => by rw [ha _ hy]

lemma family.compare (hx : a.legal f x) (he : E.card ≤ n)
    (hs : ∀ y ∈ S, a.family f x E θ p y) :
    ∑ y ∈ S, (a.peak/a.N)*T.fuel ((y.2 \ x.2) \ E) ≤
    a.J*(a.peak/a.gap*changing T n) := by
  have hn := mul_nonneg (div_nonneg a.peak_nonneg a.gap_pos.le) (changing_nonneg T n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (route_count hx.out) hn)
  refine group_const (fun y => x.2 ∩ y.2) (fun _ hy => (hs _ hy).2.1.route) ?_
  exact fun _ _ _ hu hd => family.compare_fixed hx he (fun _ hy => hs _ (hu hy)) hd

end
end ShiftFactor.Arena

-- PlainRow
namespace ShiftFactor.Arena
open Polynomial Finset Box FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {S : Finset T.Node}

def basic (a : Arena T) (f : Frame K) (x : T.Node) :=
  x.1 ∈ f.deck a.s ∧ a.outer x.2 ∧ indiv x.1

lemma legal.basic (hx : a.legal f x) : a.basic f x := ⟨hx.deck,hx.out,hx.prim⟩

def cold (a : Arena T) := a.J*(plain T*(1+a.peak))

lemma cold_nonneg (a : Arena T) : 0≤a.cold :=
  mul_nonneg a.J_pos.le (mul_nonneg (plain_nonneg T) (add_nonneg zero_le_one a.peak_nonneg))

lemma adjacent.eq (ha : a.adjacent x y) (hd : x.2 ∩ y.2=D) :
    a.entry x y=a.kernel D x y := by rw [entry,ite_eq_left ha,hd]

lemma basic.cluster_sum (hx : a.basic f x) (hs : ∀ y ∈ S, a.basic f y ∧ a.adjacent x y)
    (hd : ∀ y ∈ S, x.2 ∩ y.2=D) (he : ∀ y ∈ S, y.2 \ x.2=A) :
    ∑ y ∈ S, |a.entry x y| ≤ 1+a.peak := by
  have hl (y) (hy : y ∈ S) := linked_of_share (hs y hy).2 (hd y hy)
  have hp (y) (hy : y ∈ S) : y.2 \ D=A := by
    rw [←hd y hy,(hs y hy).2.part,he y hy]
  have hi : Set.InjOn (fun y => area x.1 y.1) (S : Set T.Node) := by
    intro y hy z hz h
    exact Prod.ext (f.area_unique hx.1 hx.2.2 (hs _ hy).1.1 (hs _ hz).1.1 h)
      (route_equal (hl _ hy).2.1 (hl _ hz).2.1 ((hp _ hy).trans (hp _ hz).symm))
  have hC : (S.card:ℝ) ≤ a.N := by
    rcases eq_empty_or_nonempty S with hz|⟨z,hz⟩
    · rw [hz,card_empty,Nat.cast_zero];exact a.N_pos.le
    have h0 : S.card ≤ ((ball K a.s).filter (T.value D ∣ ·)).card := by
      exact card_le_card_of_injOn (fun y => area x.1 y.1)
        (fun y hy => mem_filter.mpr ⟨f.deck_area hx.1 (hs y hy).1.1,(hl y hy).2.2⟩) hi
    have h := h0.trans (divides_ball (T.nz D) _)
    rw [←route_degree (hl z hz).1,Nat.add_sub_cancel_left] at h
    unfold N
    exact_mod_cast h
  have h1 (y) (hy : y ∈ S) : |a.entry x y| ≤
      (if hit x y then 1 else 0)+a.peak/a.N := by
    rw [(hs y hy).2.eq (hd y hy)]
    exact (hl _ hy).bound
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib,←sum_filter]
  refine add_le_add (sum_subsingleton_bound (fun _ _ => le_rfl) zero_le_one ?_) ?_
  · intro y hy z hz
    obtain ⟨hy,h1⟩ := mem_filter.mp hy
    obtain ⟨hz,h2⟩ := mem_filter.mp hz
    have hh := route_equal (hl _ hy).2.1 (hl _ hz).2.1 ((hp _ hy).trans (hp _ hz).symm)
    exact hi hy hz (by dsimp only;rw [h1,h2,hh])
  exact (sum_card_bound (fun _ _ => le_rfl) (div_nonneg a.peak_nonneg a.N_pos.le) hC).trans_eq
    (mul_div_cancel₀ _ a.N_pos.ne')

lemma basic.shared_sum (hx : a.basic f x) (hs : ∀ y ∈ S, a.basic f y ∧ a.adjacent x y)
    (hd : ∀ y ∈ S, x.2 ∩ y.2=D) :
    ∑ y ∈ S, |a.entry x y| * T.fuel (y.2 \ x.2) ≤ plain T*(1+a.peak) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Palette.sum_rates (T:=T) (Subset.refl _))
    (add_nonneg zero_le_one a.peak_nonneg))
  rw [sum_mul]
  refine group_bound (fun y => y.2 \ x.2)
    (fun _ hy => Palette.mem_options.mpr ((hs _ hy).2.symm.left (hs _ hy).1.2.1).1) ?_
  intro A _ U hu he
  have h := basic.cluster_sum hx (fun _ hy => hs _ (hu hy)) (fun _ hy => hd _ (hu hy)) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (T.fuel_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun _ hy => by rw [he _ hy,mul_comm]

lemma basic.cold_bound (hx : a.basic f x) (hs : ∀ y ∈ S, a.basic f y) :
    ∑ y ∈ S, |a.entry x y| * T.fuel (y.2 \ x.2) ≤ a.cold := by
  let w (y : T.Node) := |a.entry x y| * T.fuel (y.2 \ x.2)
  have hm (y) (hy : y ∈ S.filter (fun z => w z ≠ 0)) : a.basic f y ∧ a.adjacent x y :=
    ⟨hs _ (mem_filter.mp hy).1,entry_adj fun he => (mem_filter.mp hy).2 (by simp [w,he])⟩
  rw [sum_positive_support S w]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (route_count hx.2.1)
    (mul_nonneg (plain_nonneg _) (add_nonneg zero_le_one a.peak_nonneg)))
  refine group_const (fun y => x.2 ∩ y.2) (fun _ hy => (hm _ hy).2.route) ?_
  exact fun _ _ _ hu hd => basic.shared_sum hx (fun _ hy => hm _ (hu hy)) hd

end
end ShiftFactor.Arena
