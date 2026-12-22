import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part40MatrixPower
-- SPDX-License-Identifier: Apache-2.0

-- GoodForm
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

variable {S : Finset T.Node} {v : T.Node → ℝ}

def share (b : a.Scene n Z) (R : ℝ) (x : T.Node) :=
  (1 + widthCost a/(R^2)^a.steps * b.power x)*R

lemma sum_share (b : a.Scene n Z) (R : ℝ) (S : Finset T.Node) :
    (∑ x ∈ S, b.share R x) =
      ((S.card:ℝ) + widthCost a/(R^2)^a.steps * ∑ x ∈ S, b.power x)*R := by
  simp only [share,←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum]

lemma one_block (hs : ∀ x ∈ S, b.Pair P x.1)
    (hr : ∀ x ∈ S, b.resident x) (ht : ∀ x ∈ S, b.sound x)
    (hv : ∀ x ∈ S, |v x| ≤ 1) (hp : 0 < R) :
    |Power.form S b.link v| ≤ ∑ x ∈ S, b.share R x := by
  have hm (x) (hx : x ∈ S) : b.nodeAt P x ∈ b.sites P :=
    (hs x hx).allowed (hr x hx) (ht x hx)
  have he : Power.form S b.link v=
      Power.form S (fun x y => a.entry (b.nodeAt P x) (b.nodeAt P y)) v := by
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [(hs x hx).link_eq (hs y hy)]
  rw [b.sum_share,he]
  refine (Power.restrict_bound hm (node_inj hs) a.entry_symm hv hp
    (block_card hs hr) (Nat.clog 2 a.reach)).trans_eq ?_
  rw [Arena.steps]
  have hh := sum_congr (rfl : S=S) fun x hx => Pair.column (x:=x) (hs x hx)
  rw [Arena.steps] at hh
  rw [hh]

def neighborsOf (b : a.Scene n Z) (S : Finset T.Node) (x : T.Node) :=
  S.filter fun y => b.together x.1 y.1

lemma mem_neighbors : y ∈ b.neighborsOf S x ↔ y ∈ S ∧ b.together x.1 y.1 := mem_filter

lemma groups_eq (hr : ∀ x ∈ S, b.resident x) (hx : x ∈ S) (hy : y ∈ S) :
    b.neighborsOf S x=b.neighborsOf S y ↔ b.together x.1 y.1 := by
  constructor
  · intro he
    exact (mem_neighbors.mp (he.symm ▸ mem_neighbors.mpr ⟨hy,together.rfl ..⟩ :
      y ∈ b.neighborsOf S x)).2
  intro he
  have hp : b.Pair x.1 y.1 := ⟨(hr _ hx).pt,(hr _ hy).pt,he⟩
  ext z
  rw [mem_neighbors,mem_neighbors]
  exact and_congr_right fun hz =>
    ⟨fun h => (hp.symm.trans ⟨hp.left,(hr _ hz).pt,h⟩).same,
      fun h => (hp.trans ⟨hp.right,(hr _ hz).pt,h⟩).same⟩

theorem good_form (hr : ∀ x ∈ S, b.resident x) (ht : ∀ x ∈ S, b.sound x)
    (hv : ∀ x ∈ S, |v x| ≤ 1) (hp : 0 < R) :
    |Power.form S b.link v| ≤ ∑ x ∈ S, b.share R x := by
  refine Power.groups S (b.neighborsOf S) _ _ _ (fun _ hx _ hy he =>
    link_off (fun h => he ((groups_eq hr hx hy).mpr h))) ?_
  intro x hx U hU he
  exact one_block (P:=x.1) (fun y hy => ⟨(hr _ hx).pt,(hr _ (hU hy)).pt,
      (groups_eq hr hx (hU hy)).mp (he y hy)⟩)
    (fun _ h => hr _ (hU h)) (fun _ h => ht _ (hU h)) (fun _ h => hv _ (hU h)) hp

end
end ShiftFactor.Arena.Scene

-- LostRow
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

variable {S : Finset T.Node}

lemma resident.first_flag (hx : b.resident x) :
    flag x.2 (T.label (first K)) (b.theta x.1)=1 := by
  refine flag_on ((hx.pt.gate (indiv_first K) x.2).mpr ?_)
  rw [lift_first]
  exact hx.dvd

lemma Pair.located_flag (h : b.Pair P y.1) (hy : b.resident y) :
    flag y.2 (T.label (b.locate P y.1)) (b.theta P)=1 :=
  flag_on ((h.left.gate h.prim _).mpr (by rw [h.lift];exact hy.dvd))

lemma absolute_link (hx : b.resident x) (hs : ∀ y ∈ S, b.resident y) :
    ∑ y ∈ S, |b.link x y| ≤ a.pressure (b.frame x.1) (rooted x.2) (b.theta x.1) := by
  have he : ∑ y ∈ S, |b.link x y| = ∑ y ∈ b.neighborsOf S x, |b.link x y| := by
    symm
    refine sum_subset (filter_subset _ _) fun y hy hn => ?_
    rw [link_off (fun h => hn (mem_neighbors.mpr ⟨hy,h⟩)),abs_zero]
  have hr (y) (hy : y ∈ b.neighborsOf S x) := hs y (mem_neighbors.mp hy).1
  have hp (y) (hy : y ∈ b.neighborsOf S x) : b.Pair x.1 y.1 :=
    ⟨hx.pt,(hr y hy).pt,(mem_neighbors.mp hy).2⟩
  rw [he,pressure]
  refine sum_le_sum_of_injOn (b.nodeAt x.1) (node_inj hp) ?_ ?_
    (fun _ _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (flag_nonneg ..) (flag_nonneg ..)))
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_base.mpr ⟨(hp y hy).deck,(hr y hy).list,(hp y hy).prim⟩
  intro y hy
  have ht := (hp y hy).located_flag (hr y hy)
  rw [link,weigh_true (hp y hy).same]
  simp only [gates,nodeAt,rooted,hx.first_flag,ht,mul_one,le_refl]

lemma lost_row (hx : b.resident x) (hn : ¬b.sound x) (hr : ∀ y ∈ S, b.resident y) :
    ∑ y ∈ S, |b.link x y| ≤ b.lost x := by
  unfold sound at hn
  rw [lost,fault,weigh_true hn,one_mul]
  exact absolute_link hx hr

end
end ShiftFactor.Arena.Scene

-- PowerPrune
namespace ShiftFactor.Power
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {I J : Type} {S : Finset I} {U : Finset J} {M : I → I → ℝ} {N : J → J → ℝ}
  {x y : I} {v w : I → ℝ} {t r : ℕ} {B L : ℝ}

lemma form_term (hv : ∀ x ∈ S, |v x| ≤ 1) (hx : x ∈ S) (hy : y ∈ S) (M : I → I → ℝ) :
    |v x*(M x y*v y)| ≤ |M x y| := by
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hv x hx)).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv y hy)

lemma truncate_bound (p : I → Prop) [DecidablePred p] (hv : ∀ x ∈ S, |v x| ≤ 1)
    (hm : ∀ x ∈ S, ∀ y ∈ S, M x y=M y x) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hc : ∀ x ∈ S, ¬p x → ∑ y ∈ S, |M x y| ≤ w x) :
    |form S M v| ≤ |form (S.filter p) M v| + 2*∑ x ∈ S, w x := by
  let f (x y : I) := v x*(M x y*v y)
  let L (x y : I) := if p x then 0 else |M x y|
  have he : form S M v-form (S.filter p) M v =
      ∑ x ∈ S, ∑ y ∈ S, (f x y-if p x ∧ p y then f x y else 0) := by
    simp only [form,sum_filter,ite_and,sum_sub_distrib]
    refine congrArg (fun b : ℝ => (∑ x ∈ S, ∑ y ∈ S, f x y) - b) ?_
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : p x <;> simp [hx,f]
  have ht (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      |f x y-if p x ∧ p y then f x y else 0| ≤ L x y+L y x := by
    have hb : |f x y| ≤ |M x y| := form_term hv hx hy M
    have hn := abs_nonneg (M x y)
    by_cases h1 : p x <;> by_cases h2 : p y <;>
      simp [h1,h2,L,←hm x hx y hy] <;> linarith
  have hl : ∑ x ∈ S, ∑ y ∈ S, L x y ≤ ∑ x ∈ S, w x := by
    refine sum_le_sum fun x hx => ?_
    by_cases h : p x
    · simpa only [L,ite_eq_left h,sum_const_zero] using hw x hx
    simpa only [L,ite_eq_right h] using hc x hx h
  have hd := abs_sub_abs_le_abs_sub (form S M v) (form (S.filter p) M v)
  rw [he] at hd
  rw [add_comm,←sub_le_iff_le_add]
  refine hd.trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum (fun x hx => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (ht x hx)))).trans ?_
  simp only [sum_add_distrib,two_mul]
  exact add_le_add hl ((sum_comm ..).le.trans hl)

end
end ShiftFactor.Power

-- Shares
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

variable {S : Finset T.Node} {v : T.Node → ℝ}

lemma power_budget (b : a.Scene n Z) (hq : (Fintype.card K:ℝ) ≤ Z) :
    widthCost a / ((a.J/Z^13)^2)^a.steps * (Z^2*a.strength Z) ≤ 1 := by
  have hp := b.ext.pos
  have hj := a.J_pos
  have hd : a.J/Z^13=Z^3*(a.J/Z^16) := by field_simp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,hd,mul_pow,mul_pow,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sq_nonneg _) _)
  rw [widthCost,←pow_mul,←pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _)
    (sq_nonneg _)).trans ?_
  rw [←pow_add]
  have := b.win.positive
  have := b.win.room
  have := a.steps_lower
  exact pow_le_pow_right₀ b.ext.one (by omega)

lemma weight_sum (hr : ∀ x ∈ S, b.resident x) (hq : (Fintype.card K:ℝ) ≤ Z) :
    widthCost a / ((a.J/Z^13)^2)^a.steps * (∑ x ∈ S, b.power x) ≤ b.population := by
  have hc : 0 ≤ widthCost a / ((a.J/Z^13)^2)^a.steps := by unfold widthCost;positivity
  refine (mul_le_mul_of_nonneg_left (total_power hr) hc).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right b.pop_nonneg (b.power_budget hq)

lemma good_bound (hr : ∀ x ∈ S, b.resident x) (ht : ∀ x ∈ S, b.sound x)
    (hv : ∀ x ∈ S, |v x| ≤ 1) (hq : (Fintype.card K:ℝ) ≤ Z) :
    |Power.form S b.link v| ≤ b.population*a.J/Z^12 := by
  have hp := b.ext.pos
  have hj := a.J_pos
  have he := div_pos hj (pow_pos hp 13)
  refine (good_form hr ht hv he).trans ?_
  rw [sum_share]
  refine (mul_le_mul_of_nonneg_right (add_le_add (resident_count hr) (weight_sum hr hq)) he.le).trans ?_
  rw [←mul_div_assoc,add_mul,add_div]
  exact combine_savings b.ext.big (mul_nonneg b.pop_nonneg hj.le) le_rfl le_rfl

theorem form_bound (hr : ∀ x ∈ S, b.resident x) (hv : ∀ x ∈ S, |v x| ≤ 1)
    (hq : (Fintype.card K:ℝ) ≤ Z) :
    |Power.form S b.link v| ≤ b.population*a.J/Z^11 := by
  have h := Power.truncate_bound b.sound hv
    (fun _ hx _ hy => link_symm (hr _ hx) (hr _ hy)) (fun _ _ => b.lost_nonneg _)
    (fun _ hx hn => lost_row (hr _ hx) hn hr)
  have hp := b.ext.pos
  have hc := mul_nonneg b.pop_nonneg a.J_pos.le
  refine h.trans (combine_savings b.ext.big hc
    (good_bound (fun _ hx => hr _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
      (fun _ hx => hv _ (mem_filter.mp hx).1) hq) ?_)
  rw [two_mul]
  have hl : ∑ x ∈ S, b.lost x ≤ b.population*a.J/Z^13 := by
    refine (total_lost hr).trans ?_
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_right₀ b.ext.one (by decide))
  exact combine_savings b.ext.big hc hl hl

end
end ShiftFactor.Arena.Scene

-- FullPressure
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

variable {S : Finset T.Node} {v : T.Node → ℝ}

lemma rate_pressure (b : a.Scene n Z) (hg : a.outer G) :
    a.Rated G (fun f => a.pressure f (rooted G)) (a.J*Z^63) := by
  have hm : 1 ≤ a.J := (one_le_pow₀ b.ext.one).trans b.ext.mult
  refine ⟨one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ b.ext.one),
    fun f θ => pressure_crude b.win f _ θ,fun _ _ => a.pressure_nonneg ..,?_⟩
  have ho : a.Observable (fun f => a.pressure f (rooted G)) := by
    refine ⟨fun f => sparse_pressure (x:=rooted G) b.win hg f,?_⟩
    intro f g h
    funext θ
    rw [pressure,pressure,b.win.stable_base h]
  intro g m hn he
  rw [ho.transfer b.win hn he]
  exact expect_le (tiles_nonempty ..) fun _ _ =>
    (pressure_mean (base_root _ hg)).trans (mul_le_mul_of_nonneg_right b.ext.cold (T.fuel_pos _).le)

theorem form_absolute (hr : ∀ x ∈ S, b.resident x) (hv : ∀ x ∈ S, |v x| ≤ 1) :
    ∑ x ∈ S, ∑ y ∈ S, |v x*(b.link x y*v y)| ≤ b.population*a.J*Z^65 := by
  have he := averages hr (fun f G => a.pressure f (rooted G)) (fun _ hg => b.rate_pressure hg)
  refine le_trans ?_ (he.trans_eq ?_)
  · exact sum_le_sum fun x hx => (sum_le_sum fun _ hy => Power.form_term hv hx hy b.link).trans
      (absolute_link (hr x hx) hr)
  rw [mul_left_comm (Z^2),←pow_add,←mul_assoc]

end
end ShiftFactor.Arena.Scene
