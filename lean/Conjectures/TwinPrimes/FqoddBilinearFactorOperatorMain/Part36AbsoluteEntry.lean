import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part35Reach
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part27Rank
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part20Wave
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part34Extent
-- SPDX-License-Identifier: Apache-2.0

-- AbsoluteEntry
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

lemma major_fraction (a : Arena T) : a.peak/a.N ≤ 1 := by
  rw [div_le_iff₀ a.N_pos,one_mul,peak,N]
  have hm : (majors K a.y a.l).card ≤ (dual (Digits K a.y)).card :=
    card_le_card fun _ _ => mem_dual _
  rw [dual_card] at hm
  have hc : Fintype.card (Digits K a.y)=Fintype.card K^a.y := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Digits K a.y ≃ (Fin a.y → K))]
    simp
  exact_mod_cast hm.trans_eq hc

lemma entry_le (a : Arena T) (x y : T.Node) : |a.entry x y| ≤ 2 := by
  by_cases he : a.entry x y=0
  · simp [he]
  have ha := entry_adj he
  rw [ha.eq rfl]
  refine (linked.bound ha).trans ?_
  have := a.major_fraction
  split <;> linarith

omit [DecidableEq K] in
lemma field_two (K : Type) [Field K] [Fintype K] : 2 ≤ (Fintype.card K:ℝ) := by
  exact_mod_cast Fintype.one_lt_card (α:=K)

omit [DecidableEq K] in
lemma field_one (K : Type) [Field K] [Fintype K] : 1 ≤ (Fintype.card K:ℝ) := by
  exact_mod_cast Fintype.card_pos (α:=K)

lemma lists_card (a : Arena T) : a.lists.card ≤ Fintype.card K^a.s := by
  rw [←monics_card]
  apply card_le_card_of_injOn T.value _ T.value_inj.injOn
  exact fun _ h => mem_monics.mpr ⟨T.monic _,(a.mem_lists.mp h).2⟩

lemma base_card (a : Arena T) (f : Frame K) :
    (a.base f).card ≤ Fintype.card K^(a.s+a.s) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,f.deck_card,pow_add]
  exact Nat.mul_le_mul_left _ a.lists_card

lemma nodes_card (a : Arena T) (f : Frame K) :
    (a.nodes f).card ≤ Fintype.card K^(a.s+a.s) := by
  rw [nodes_base]
  exact (card_filter_le ..).trans (a.base_card f)

end
end ShiftFactor.Arena

-- WalkCrude
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

lemma walk_crude (hw : a.Window) (f : Frame K) (x : T.Node) (t : ℕ)
    (y : T.Node) (θ : T.Labels) :
    |(a.board f).walk x t y θ| ≤ (Fintype.card K:ℝ)^(4*a.reach*t) := by
  have hc : ((a.nodes f).card:ℝ) ≤ (Fintype.card K:ℝ)^(a.s+a.s) := by
    exact_mod_cast a.nodes_card f
  induction t generalizing y θ with
  | zero =>
    rw [Board.walk,mul_zero,pow_zero]
    dsimp only
    split <;> simp
  | succ t ih =>
    rw [Board.walk,Board.move]
    split
    · let θ' := paste y.2 (T.label y.1) θ
      unfold Board.feed
      refine (sum_abs_bound (R:=(Fintype.card K:ℝ)*(Fintype.card K:ℝ)^(4*a.reach*t))
        (by positivity) hc ?_).trans ?_
      rotate_left
      · rw [←pow_succ',←pow_add]
        exact pow_le_pow_right₀ (field_one _) (by rw [Nat.mul_succ];have := hw.room;have := hw.positive;omega)
      intro z _
      rw [abs_mul,abs_mul,abs_of_nonneg (flag_nonneg ..)]
      exact mul_le_mul ((a.entry_le _ _).trans (field_two _))
        ((mul_le_of_le_one_left (abs_nonneg _) (flag_le_one ..)).trans (ih z θ'))
        (mul_nonneg (flag_nonneg ..) (abs_nonneg _)) (Nat.cast_nonneg _)
    rw [abs_zero]
    positivity

lemma column_crude (hw : a.Window) (f : Frame K) (x : T.Node) (θ : T.Labels) :
    (a.board f).column x a.steps θ ≤ (Fintype.card K:ℝ)^(18*a.reach^2) := by
  have hc : ((a.nodes f).card:ℝ) ≤ (Fintype.card K:ℝ)^(a.s+a.s) := by
    exact_mod_cast a.nodes_card f
  unfold Board.column
  refine (sum_card_bound ?_ (sq_nonneg ((Fintype.card K:ℝ)^(4*a.reach*a.steps))) hc).trans ?_
  rotate_left
  · rw [←pow_mul,←pow_add]
    apply pow_le_pow_right₀ (field_one K)
    have ht := Nat.mul_le_mul_left a.reach hw.steps_upper
    rw [mul_left_comm a.reach 2,←sq] at ht
    rw [mul_assoc 4]
    have := hw.room
    have := Nat.le_self_pow (by decide : 2≠0) a.reach
    omega
  intro y _
  refine (mul_le_of_le_one_left (sq_nonneg _) (flag_le_one ..)).trans ?_
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (walk_crude hw f x _ y θ) _

end
end ShiftFactor.Arena

-- LocalMoves
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
open scoped BigOperators

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

def slideSpace (K : Type) [Field K] [Fintype K] (m : ℕ) := ball K m ×ˢ ball K m

lemma space_zero (K : Type) [Field K] [Fintype K] (m : ℕ) : (0:Point K) ∈ slideSpace K m :=
  mem_product.mpr ⟨zero_ball ..,zero_ball ..⟩

lemma space_shift {m : ℕ} {v : Point K} (hv : v ∈ slideSpace K m) (f : Point K → ℝ) :
    𝔼 x ∈ slideSpace K m, f (x+v) = 𝔼 x ∈ slideSpace K m, f x := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  obtain ⟨h1,h2⟩ := mem_product.mp hv
  congr 1
  refine sum_bij (fun x _ => x+v) ?_ (fun _ _ _ _ he => add_right_cancel he) ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨h3,h4⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨ball_add h3 h1,ball_add h4 h2⟩
  intro x hx
  obtain ⟨h3,h4⟩ := mem_product.mp hx
  exact ⟨x-v,mem_product.mpr ⟨ball_sub h3 h1,ball_sub h4 h2⟩,sub_add_cancel ..⟩

def reducePair (T : Palette K) (p : T.P) (v : Point K) : T.FieldAt p × T.FieldAt p :=
  (T.remAt p v.1,T.remAt p v.2)

lemma reduce_add (T : Palette K) (p : T.P) (v w : Point K) :
    T.reducePair p (v+w)=T.reducePair p v+T.reducePair p w := by
  simp [reducePair,Prod.mk_add_mk]

lemma local_moves [DecidableEq K] (hp : p ∉ D) (hd : T.deg (insert p D) ≤ k) (u : T.FieldAt p × T.FieldAt p) :
    ∃ v ∈ slideSpace K k, T.reducePair p v=u ∧ ∀ q ∈ D, T.reducePair q v=0 := by
  have hc : IsCoprime (T.value D) (T.val p) :=
    IsCoprime.prod_left fun q hq => T.cop (fun he => hp (he ▸ hq))
  have he : (T.value D).natDegree + (T.val p).natDegree ≤ k := by
    change T.deg D + _ ≤ _
    rw [T.deg_eq,sum_insert hp] at hd
    rw [T.deg_eq]
    omega
  obtain ⟨x,hx,dx,rx⟩ := lift_one (T.prime p) hc u.1
  obtain ⟨y,hy,dy,ry⟩ := lift_one (T.prime p) hc u.2
  refine ⟨(x,y),mem_product.mpr ⟨mem_ball.mpr (degree_le_natDegree.trans_lt
    (by exact_mod_cast hx.trans_le he)),mem_ball.mpr (degree_le_natDegree.trans_lt
    (by exact_mod_cast hy.trans_le he))⟩,Prod.ext rx ry,?_⟩
  exact fun q hq => Prod.ext (vanishes.mpr (value_dvd.mp dx q hq))
    (vanishes.mpr (value_dvd.mp dy q hq))

end
end ShiftFactor.Palette

-- ConflictMass
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {R g : K[X]} {i : T.Color}

lemma conflict_chance (hw : a.Window) (hg : a.outer G)
    (h₁ : g.Monic) (h₂ : R.Monic) (hr : 4*a.reach ≤ R.natDegree)
    (ha : A ∈ T.options (T.above i)) :
    chanceOf (ball K R.natDegree) (fun c => conflict (chart g R c) (rooted G) i A) ≤
      a.J^2/a.gap^2 := by
  let P (v : ProbePair T × ProbePair T) (c : K[X]) :=
    let D := candidate v.1-candidate v.2
    D≠0 ∧ slideFails g R (D*T.value A) (T.lo i) c
  refine le_trans ?_ (probe_bound hw hg i)
  refine chance_cover P ?_ ?_
  · intro c _ h
    obtain ⟨D,hd,B,hb,D',hd',B',hb',h⟩ := h
    exact ⟨((D,B),(D',B')),mem_product.mpr
      ⟨mem_product.mpr ⟨hd,hb⟩,mem_product.mpr ⟨hd',hb'⟩⟩,h⟩
  rintro ⟨v,w⟩ hv
  obtain ⟨hv,hw'⟩ := mem_product.mp hv
  by_cases he : candidate v-candidate w=0
  · simp only [P,he,ne_eq,not_true_eq_false,false_and,chanceOf,weigh,ite_false,expect_const_zero]
    positivity
  simp only [P,ne_eq,he,not_false_eq_true,true_and]
  exact fixed_failure h₁ h₂ (mul_ne_zero he (T.nz _))
    ((conflict_degree hw hg hv hw' ha).trans hr)

lemma tame_chance (hw : a.Window) (hg : a.outer G)
    (h₁ : g.Monic) (h₂ : R.Monic) (hr : 4*a.reach ≤ R.natDegree) :
    chanceOf (ball K R.natDegree) (fun c => ¬a.tame (chart g R c) (rooted G)) ≤
      T.u*(a.gap*(plain T*(a.J^2/a.gap^2))) := by
  let P (i : T.Color) (c : K[X]) :=
    1/a.gap < ∑ A ∈ T.options (T.above i) with conflict (chart g R c) (rooted G) i A, T.fuel A
  refine chance_cover (T:=T.I) P ?_ ?_
  · intro c _ h
    unfold tame at h
    push Not at h
    exact h
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Palette.sum_rates (T.above_sub i))
      (by positivity : 0 ≤ a.J^2/a.gap^2)) a.gap_pos.le)
  refine chance_markov (fun A c => conflict (chart g R c) (rooted G) i A)
    a.gap_pos (fun _ _ => (T.fuel_pos _).le) (fun _ _ h => h) ?_
  exact fun _ ha => conflict_chance hw hg h₁ h₂ hr ha

lemma tight_chance (hw : a.Window) (hg : a.outer G)
    (h₁ : g.Monic) (h₂ : R.Monic) (hr : 4*a.reach ≤ R.natDegree) :
    chanceOf (ball K R.natDegree) (fun c => ¬a.tight (chart g R c) (rooted G)) ≤
      a.J/a.gap := by
  have hh : 0<a.gap := a.gap_pos
  have he : a.gap^2 ≤ (Fintype.card K:ℝ)^(a.y-a.h) := by
    rw [gap,←pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K)) (by have := hw.low_fits;omega)
  have hb : ((T.cuts G).card:ℝ)*(a.gap*(1/(Fintype.card K:ℝ)^(a.y-a.h))) ≤ a.J/a.gap := by
    rw [Palette.cuts_card hg.1,←mul_div_assoc,mul_one,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) hh,mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left he a.J_pos.le
  refine le_trans ?_ hb
  refine chance_cover (fun D c => ¬(chart g R c).openAt (first K) (T.value D) a.y a.h) ?_ ?_
  · intro c _ h
    unfold tight at h
    push Not at h
    exact h
  exact fun _ hd => tight_event hw hg hd h₁ h₂ (by omega)

end
end ShiftFactor.Arena

-- BadChance
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

lemma bad_chance {n : ℕ} {Z : ℝ} {R g : K[X]} (hw : a.Window) (hg : a.outer G)
    (h : a.Extent n Z) (h₁ : g.Monic) (h₂ : R.Monic) (hr : 4*a.reach ≤ R.natDegree) :
    chanceOf (ball K R.natDegree) (fun c => ¬a.good (chart g R c) (rooted G)) ≤ 1/Z^1000 := by
  have hp := h.pos
  have hh := a.gap_pos
  refine le_trans ?_ (combine_savings h.big zero_le_one
    (le_trans (tight_chance hw hg h₁ h₂ hr) ?_)
    (le_trans (tame_chance hw hg h₁ h₂ hr) ?_))
  · exact chance_or fun c _ he => not_and_or.mp he
  · rw [div_le_div_iff₀ hh (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right h.upper (by positivity)).trans ?_
    rw [←pow_add]
    exact (pow_le_pow_right₀ h.one (by decide)).trans h.gap_lower
  rw [show (T.u:ℝ)*(a.gap*(plain T*(a.J^2/a.gap^2))) =
    T.u*plain T*a.J^2/a.gap by field_simp,div_le_div_iff₀ hh (by positivity),one_mul]
  have hq := a.J_pos
  have hc := plain_nonneg T
  refine le_trans ?_ h.gap_lower
  calc
    _ ≤ Z*Z*(Z^201)^2*Z^(1000+1) := by gcongr;exact h.ule;exact h.plain;exact h.upper
    _ ≤ _ := by rw [←pow_mul,←sq,←pow_add,←pow_add];exact pow_le_pow_right₀ h.one (by decide)

end
end ShiftFactor.Arena

-- DirectionMean
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {F : Type} [Field F] [Fintype F]

def axis (v : F × F) (r : Option F) := if v=0 then r else direction (-v.2) v.1

def lineCond (w : Option F) (v : F × F) : Prop :=
  match w with
  | none => v.2=0
  | some b => v.1=b*(-v.2)

omit [Fintype F] in
lemma axis_hit {v : F × F} (hv : v ≠ 0) (w r : Option F) :
    w=axis v r ↔ lineCond w v := by
  rw [axis,ite_eq_right hv]
  cases w with
  | none =>
    by_cases h : v.2=0 <;> simp [lineCond,direction,h]
  | some b =>
    by_cases h : v.2=0
    · have hx : v.1≠0 := fun he => hv (Prod.ext he h)
      simp [lineCond,direction,h,hx]
    simp only [lineCond,direction,ite_eq_right (neg_ne_zero.mpr h),Option.some.injEq,
      eq_div_iff (neg_ne_zero.mpr h)]
    exact eq_comm

lemma weigh_eq_right {I : Type} [DecidableEq I] (i j : I) (c : ℝ) :
    weigh (i=j) c=if i=j then c else 0 := by
  by_cases h : i=j
  · exact (weigh_true h c).trans (ite_eq_left h).symm
  exact (weigh_false h c).trans (ite_eq_right h).symm

lemma line_sum (w : Option F) (c : ℝ) :
    ∑ v : F × F, weigh (lineCond w v) c=Fintype.card F*c := by
  rw [←univ_product_univ,sum_product]
  cases w with
  | none => simp [lineCond,weigh_eq_right]
  | some b =>
    rw [sum_comm]
    simp [lineCond,weigh_eq_right]

lemma axis_single (v : F × F) (w : Option F) (c : ℝ) :
    (𝔼 r, weigh (w=axis v r) c) = weigh (lineCond w v) c +
      weigh (v=0) (c/(Fintype.card (Option F):ℝ)-c) := by
  by_cases hv : v=0
  · have hh : lineCond w (0:F×F) := by cases w <;> simp [lineCond]
    rw [hv,weigh_true hh,weigh_true rfl,Fintype.expect_eq_sum_div_card]
    simp [axis,weigh]
  simp only [axis_hit hv,weigh_false hv,add_zero,Fintype.expect_const]

lemma axis_mean (w : Option F) (c : ℝ) :
    (𝔼 v : F × F, 𝔼 r, weigh (w=axis v r) c)=c/(Fintype.card (Option F):ℝ) := by
  simp only [axis_single]
  rw [Fintype.expect_eq_sum_div_card,sum_add_distrib,line_sum]
  simp only [weigh_eq_right]
  rw [sum_ite_eq',ite_eq_left (mem_univ _),Fintype.card_prod,Fintype.card_option,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  field_simp
  ring

end
end ShiftFactor

-- LocalRandom
namespace ShiftFactor.Palette
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

open scoped BigOperators
variable [DecidableEq K]

def draw (T : Palette K) (v : Point K) (x : T.Labels) : T.Labels :=
  fun p => axis (T.reducePair p v) (x p)

lemma flag_one_move (hp : p ∉ D) (z : Point K) (x a : T.Labels) (v : Point K)
    (hv : ∀ q ∈ D, T.reducePair q v=0) (r : T.Line p) :
    flag (insert p D) a (T.draw (z+v) (Function.update x p r)) =
      weigh (a p=axis (T.reducePair p z+T.reducePair p v) r) (flag D a (T.draw z x)) := by
  have he : Box.Agree (insert p D) a (T.draw (z+v) (Function.update x p r)) ↔
      a p=axis (T.reducePair p z+T.reducePair p v) r ∧ Box.Agree D a (T.draw z x) := by
    simp only [Box.Agree,forall_mem_insert,draw,reduce_add,Function.update_self]
    refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq => ?_
    rw [hv _ hq,add_zero,Function.update_of_ne (show q≠p from fun he => hp (he ▸ hq))]
  simp only [flag,he,weigh,ite_and]
  split <;> simp_all only

lemma averaged_move (hp : p ∉ D) (z : Point K) (x a : T.Labels)
    (W : T.FieldAt p × T.FieldAt p → Point K)
    (hc : ∀ v, T.reducePair p (W v)=v ∧ ∀ q ∈ D, T.reducePair q (W v)=0) :
    (𝔼 v, 𝔼 r, flag (insert p D) a (T.draw (z+W v) (Function.update x p r))) =
    chance T.Line p * flag D a (T.draw z x) := by
  let c := flag D a (T.draw z x)
  let f (v : T.FieldAt p × T.FieldAt p) := 𝔼 r, weigh (a p=axis v r) c
  have he : (𝔼 v, f (T.reducePair p z+v))=𝔼 v, f v :=
    Fintype.expect_equiv (Equiv.addLeft (T.reducePair p z)) _ _ (fun _ => rfl)
  refine Eq.trans ?_ (he.trans ((axis_mean (a p) c).trans ?_))
  · refine expect_congr rfl fun v _ => expect_congr rfl fun r _ => ?_
    rw [flag_one_move hp z x a (W v) (hc v).2,(hc v).1]
  exact (div_eq_inv_mul _ _).trans (by rw [chance,one_div])

end
end ShiftFactor.Palette
