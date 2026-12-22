import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part34Extent
-- SPDX-License-Identifier: Apache-2.0

-- Reach
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q n : ℕ} {r : Regime p q}

def Palette.reach {K : Type} [Field K] [Fintype K] (T : Palette K) (k : ℕ) :=
  T.u*(k+1)*T.high

def Arena.reach {K : Type} [Field K] [Fintype K] {T : Palette K} (a : Arena T) :=
  T.reach a.k

def Regime.reach (r : Regime p q) (n : ℕ) :=
  r.order n*(r.quota n+1)*p.degree (p.level n)

lemma Plan.degree_eq (p : Plan) (j : ℕ) : p.degree j=p.C*p.width j^(p.t+1) := by
  rw [Plan.degree,Plan.count,mul_comm p.t j,pow_mul,Plan.width,pow_succ,mul_assoc]

lemma Stage.degree_pos (_hs : Stage r n) : 1 ≤ p.degree (p.level n) := by
  have := p.width_pos (p.level n)
  rw [Plan.degree_eq]
  exact Nat.mul_pos p.cpos (Nat.one_le_pow _ _ this)

lemma Stage.reach_pos (hs : Stage r n) : 1 ≤ r.reach n :=
  Nat.mul_pos (Nat.mul_pos hs.one (Nat.succ_pos _)) hs.degree_pos

lemma Regime.quota_upper (hs : Stage r n) : r.quota n+1 ≤ q^(201*r.order n) := by
  have hq := r.qlarge
  have ht : 2 ≤ q^r.order n := hq.trans (le_self_pow₀ (by omega) (by have := hs.one;omega))
  have hn : 1 ≤ r.quota n := Nat.one_le_pow _ _ (by omega)
  refine le_trans (b:=r.quota n*2) (by omega) ?_
  exact (Nat.mul_le_mul_left _ ht).trans_eq (by unfold quota;rw [←pow_add];congr 1;omega)

lemma Stage.reach_bound (hs : Stage r n) (hc : p.C ≤ r.order n) :
    r.reach n^2*p.width (p.level n) ≤ n := by
  let u := r.order n
  let w := p.width (p.level n)
  have h1 : u*(r.quota n+1)*p.C ≤ q^(203*u) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (r.order_pow n) (Regime.quota_upper hs))
      (hc.trans (r.order_pow n))).trans ?_
    rw [←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by have := r.qlarge;omega)
    unfold u
    omega
  have h2 : (u*(r.quota n+1)*p.C)^2 ≤ w := by
    refine (Nat.pow_le_pow_left h1 2).trans ?_
    rw [←pow_mul]
    refine le_trans ?_ (r.large_width n)
    exact Nat.pow_le_pow_right (by have := r.qlarge;omega) (by unfold u;omega)
  refine le_trans ?_ (p.lower hs.pos)
  rw [Regime.reach,Plan.degree_eq,←mul_assoc,mul_pow]
  refine (Nat.mul_le_mul_right w (Nat.mul_le_mul_right _ h2)).trans_eq ?_
  change w*(w^(p.t+1))^2*w=w^(2*(p.t+2))
  rw [←pow_mul,←pow_succ',←pow_succ]
  congr 1
  omega

lemma Regime.reach_tiny (r : Regime p q) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m*r.reach n^2 ≤ n := by
  filter_upwards [r.ready,r.grows.eventually (eventually_ge_atTop p.C),
    p.widths.eventually (eventually_ge_atTop m)] with n hs hc hw
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ hw).trans (hs.reach_bound hc)

end
end ShiftFactor

-- Window
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

structure Window (a : Arena T) : Prop where
  count : 1≤T.u
  tall : 1≤a.h
  buffer : 8*a.h ≤ T.low
  upper : 1≤T.high
  width : T.low ≤ a.y
  room : a.s ≤ a.reach

def steps (a : Arena T) := 2^Nat.clog 2 a.reach
def num (a : Arena T) := T.u*(a.k+1)
def columnSize (a : Arena T) := a.num+(T.u*a.steps+T.u*a.steps)

omit [DecidableEq K] in
lemma outer.card (h : a.outer G) : G.card=a.num := h.1.size

omit [DecidableEq K] in
lemma outer.fits (h : a.outer G) : a.s ≤ a.reach := by
  rw [←h.2,reach,Palette.reach,Palette.u,←h.1.size]
  exact T.deg_le G

omit [DecidableEq K] in
lemma reach_eq (a : Arena T) : a.reach=a.num*T.high := rfl

omit [DecidableEq K] in
lemma steps_lower (a : Arena T) : a.reach ≤ a.steps := Nat.le_pow_clog (by decide) _

omit [DecidableEq K] in
lemma lo_le (T : Palette K) (i : T.Color) : T.lo i ≤ T.high := by
  have hs := T.supply i
  obtain ⟨P,hp⟩ := nonempty_of_ne_empty (show T.B i ≠ ∅ by
    intro he;rw [he,sum_empty] at hs;exact one_pos.not_ge hs)
  obtain ⟨_,h1,h2⟩ := T.good i P hp
  exact h1.trans (h2.trans (T.upper i))

namespace Window
variable (h : a.Window)
include h
omit [DecidableEq K]

lemma positive : 1≤a.reach :=
  (Nat.one_le_iff_ne_zero.mpr (show a.y ≠ 0 by have := a.half;omega)).trans
    ((Nat.le_add_left _ _).trans h.room)

lemma steps_upper : a.steps ≤ 2*a.reach := by
  have hp := h.positive
  rcases hp.eq_or_lt with he|he
  · rw [steps,←he];simp
  have hs := Nat.pow_pred_clog_lt_self 2 he
  unfold steps
  conv => lhs;rw [←Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1<2) he),pow_succ']
  exact Nat.mul_le_mul_left _ hs.le

lemma step_le : T.u*a.steps ≤ 2*a.reach^2 := by
  have hn : T.u ≤ a.num := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hr : a.num ≤ a.reach := Nat.le_mul_of_pos_right _ h.upper
  exact (Nat.mul_le_mul (hn.trans hr) h.steps_upper).trans_eq (by ring)

lemma high_le : T.high ≤ a.reach :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos h.count (Nat.succ_pos _))

lemma lo_fits (i : T.Color) : T.lo i ≤ a.reach := (lo_le T i).trans h.high_le

lemma y_fits : a.y ≤ a.reach := (Nat.le_add_left _ _).trans h.room

lemma sizes : 4*a.reach + a.columnSize*T.high ≤ 10*a.reach^2 := by
  have he : T.u*T.high ≤ a.reach :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have ht := Nat.mul_le_mul he h.steps_upper
  rw [mul_left_comm a.reach 2,←sq] at ht
  rw [columnSize,add_mul,add_mul,←reach_eq,mul_right_comm T.u]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) a.reach
  omega

omit h in
lemma pair_sizes : 4*a.reach + (a.num+a.num)*T.high ≤ 10*a.reach^2 := by
  rw [add_mul,←reach_eq]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) a.reach
  omega

lemma low_fits : 4*a.h ≤ a.y := a.low.trans h.width

end Window

end
end ShiftFactor.Arena

-- Bump
namespace ShiftFactor
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {I J : Type} {S : Finset I} {T : Finset J} {P Q : I → Prop} {R : ℝ}

def chanceOf (S : Finset I) (P : I → Prop) := 𝔼 x ∈ S, weigh (P x) 1

lemma weigh_true {p : Prop} (h : p) (a : ℝ) : weigh p a=a := ite_eq_left h

lemma weigh_false {p : Prop} (h : ¬p) (a : ℝ) : weigh p a=0 := ite_eq_right h

lemma weigh_nonneg (p : Prop) {a : ℝ} (h : 0≤a) : 0≤weigh p a := ite_nonneg h le_rfl

lemma weigh_le (p : Prop) {a : ℝ} (h : 0≤a) : weigh p a ≤ a := by
  unfold weigh
  split
  · exact le_rfl
  exact h

lemma chance_card (S : Finset I) (P : I → Prop) :
    chanceOf S P=((S.filter P).card:ℝ)/S.card := by
  rw [chanceOf,expect_eq_sum_div_card]
  unfold weigh
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma chance_cover (C : J → I → Prop)
    (hc : ∀ x ∈ S, P x → ∃ i ∈ T, C i x)
    (hb : ∀ i ∈ T, chanceOf S (C i) ≤ R) :
    chanceOf S P ≤ T.card*R := by
  have h (x) (hx : x ∈ S) :
      weigh (P x) 1 ≤ ∑ i ∈ T, weigh (C i x) 1 := by
    by_cases hp : P x
    · obtain ⟨i,hi,he⟩ := hc x hx hp
      refine le_trans ?_ (single_le_sum (f:=fun i => weigh (C i x) 1)
        (fun _ _ => weigh_nonneg _ zero_le_one) hi)
      rw [weigh_true hp,weigh_true he]
    rw [weigh_false hp]
    exact sum_nonneg (fun _ _ => weigh_nonneg _ zero_le_one)
  refine (expect_le_expect h).trans ?_
  rw [expect_sum_comm,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum hb

lemma chance_or {D : I → Prop} (hc : ∀ x ∈ S, D x → P x ∨ Q x) :
    chanceOf S D ≤ chanceOf S P + chanceOf S Q := by
  unfold chanceOf
  rw [←expect_add_distrib]
  refine expect_le_expect fun x hx => ?_
  by_cases hd : D x
  · rw [weigh_true hd]
    rcases hc _ hx hd with hp|hq
    · rw [weigh_true hp];exact le_add_of_nonneg_right (weigh_nonneg _ zero_le_one)
    rw [weigh_true hq];exact le_add_of_nonneg_left (weigh_nonneg _ zero_le_one)
  rw [weigh_false hd]
  exact add_nonneg (weigh_nonneg _ zero_le_one) (weigh_nonneg _ zero_le_one)

lemma chance_markov (C : J → I → Prop) {w : J → ℝ} {v : ℝ}
    (hv : 0<v) (hw : ∀ i ∈ T, 0 ≤ w i)
    (hc : ∀ x ∈ S, P x → 1/v < ∑ i ∈ T with C i x, w i)
    (hb : ∀ i ∈ T, chanceOf S (C i) ≤ R) :
    chanceOf S P ≤ v*((∑ i ∈ T, w i)*R) := by
  have h (x) (hx : x ∈ S) : weigh (P x) 1 ≤ v*∑ i ∈ T, w i*weigh (C i x) 1 := by
    by_cases hp : P x
    · have ht := (div_lt_iff₀' hv).mp (hc x hx hp)
      rw [weigh_true hp]
      simp only [weigh,mul_ite,mul_one,mul_zero,←sum_filter]
      exact ht.le
    rw [weigh_false hp]
    exact mul_nonneg hv.le (sum_nonneg fun i hi => mul_nonneg (hw i hi) (weigh_nonneg _ zero_le_one))
  refine (expect_le_expect h).trans ?_
  rw [←mul_expect,expect_sum_comm,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hv.le
  rw [←mul_expect]
  exact mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)

end
end ShiftFactor

-- Slide
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] {R C₁ C₂ M g t v : K[X]} {n j : ℕ}

def chart (g R c : K[X]) : Frame K :=
  if h : (g*R).Monic then ⟨g*R,g*c,h⟩ else ⟨1,0,monic_one⟩

lemma chart_den (hg : g.Monic) (hr : R.Monic) (c : K[X]) :
    (chart g R c).den=g*R := by rw [chart,dite_eq_left (hg.mul hr)]

lemma chart_num (hg : g.Monic) (hr : R.Monic) (c : K[X]) :
    (chart g R c).num=g*c := by rw [chart,dite_eq_left (hg.mul hr)]

lemma chart_height (hg : g.Monic) (hr : R.Monic) (c : K[X]) :
    (chart g R c).height=g.natDegree+R.natDegree := by
  rw [Frame.height,chart_den hg hr,natDegree_mul hg.ne_zero hr.ne_zero]

lemma chart_form (hg : g.Monic) (hr : R.Monic) (c : K[X]) (z : Point K) :
    (chart g R c).form z=g*(R*z.1+c*z.2) := by
  rw [Frame.form,chart_den hg hr,chart_num hg hr,mul_assoc,mul_assoc g c,mul_add]

variable [Fintype K]

lemma fails_at_first (hg : g.Monic) (hr : R.Monic)
    (h : ¬(chart g R C₁).repels (first K) M j) :
    ∃ A, R*A+C₁*M ∈ ball K (R.natDegree-j) := by
  unfold Frame.repels at h
  push Not at h
  obtain ⟨z,hz,he⟩ := h
  rw [area_first] at hz
  rw [chart_form hg hr,hz,chart_height hg hr] at he
  exact ⟨z.1,unmul_ball hg.ne_zero he (by omega)⟩

lemma slide_mem (hs : M.natDegree+j ≤ n) (hc : C₁ ∈ ball K n) (ht : t ∈ ball K j) :
    C₁+X^(n-j-M.natDegree)*t ∈ ball K n :=
  ball_add hc (mul_ball ht (by rw [natDegree_X_pow];omega))

lemma slide_unique (hg : g.Monic) (hr : R.Monic) (hm : M ≠ 0) (hs : M.natDegree+j ≤ R.natDegree)
    (hc : ¬(chart g R C₁).repels (first K) M j) (hd : ¬(chart g R C₂).repels (first K) M j)
    (ht : t ∈ ball K j) (hv : v ∈ ball K j)
    (he : C₁+X^(R.natDegree-j-M.natDegree)*t=C₂+X^(R.natDegree-j-M.natDegree)*v) :
    t=v := by
  by_contra hn
  let W := (X:K[X])^(R.natDegree-j-M.natDegree)
  have hw : W ≠ 0 := pow_ne_zero _ X_ne_zero
  have hw' : W.natDegree=R.natDegree-j-M.natDegree := natDegree_X_pow _
  have h₁ := ball_sub hv ht
  have h₂ := ball_nat h₁ (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨A,hA⟩ := fails_at_first hg hr hc
  obtain ⟨B,hB⟩ := fails_at_first hg hr hd
  have h₃ : R*(A-B)+W*(v-t)*M ∈ ball K (R.natDegree-j) := by
    have h : C₁-C₂=W*(v-t) := by unfold W;linear_combination he
    rw [←h,show R*(A-B)+(C₁-C₂)*M=(R*A+C₁*M)-(R*B+C₂*M) by ring]
    exact ball_sub hA hB
  have hn' := sub_ne_zero.mpr (Ne.symm hn)
  have hh : (W*(v-t)*M).natDegree=W.natDegree+(v-t).natDegree+M.natDegree := by
    rw [natDegree_mul (mul_ne_zero hw hn') hm,natDegree_mul hw hn']
  have h₄ := ball_sub (ball_mono h₃ (Nat.sub_le _ j))
    (nat_ball (show (W*(v-t)*M).natDegree<R.natDegree by omega))
  rw [add_sub_cancel_right] at h₄
  rw [ball_small h₄ (dvd_mul_right R _) le_rfl,zero_add] at h₃
  have := ball_nat h₃ (mul_ne_zero (mul_ne_zero hw hn') hm)
  omega

end
end ShiftFactor

-- SlideCount
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {R M g : K[X]} {j : ℕ}

def slideFails (g R M : K[X]) (j : ℕ) (c : K[X]) := ¬(chart g R c).repels (first K) M j

lemma fixed_failure (hg : g.Monic) (hr : R.Monic) (hm : M ≠ 0)
    (hs : M.natDegree+j ≤ R.natDegree) :
    chanceOf (ball K R.natDegree) (slideFails g R M j) ≤
      1/(Fintype.card K:ℝ)^j := by
  let S := (ball K R.natDegree).filter (slideFails g R M j)
  let lift (x : K[X] × K[X]) := x.1+X^(R.natDegree-j-M.natDegree)*x.2
  have h : (S ×ˢ ball K j).card ≤ (ball K R.natDegree).card := by
    apply card_le_card_of_injOn lift
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_product.mp hx
      exact slide_mem hs (mem_filter.mp h1).1 h2
    rintro ⟨C,t⟩ hx ⟨D,v⟩ hy he
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨h3,h4⟩ := mem_product.mp hy
    have ht : t=v := slide_unique hg hr hm hs (mem_filter.mp h1).2 (mem_filter.mp h3).2 h2 h4 he
    subst v
    exact Prod.ext (add_right_cancel he) rfl
  rw [card_product,ball_card,ball_card] at h
  rw [chance_card,ball_card,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

namespace Arena

variable [DecidableEq K] {T : Palette K} {a : Arena T} {G D : Finset T.P} {B : K[X]}

abbrev rooted (G : Finset T.P) : T.Node := (first K,G)

lemma route_degree_cap (hg : a.outer G) (hd : D ∈ T.cuts G) :
    T.deg D ≤ a.reach :=
  (Nat.le_add_right _ _).trans ((Palette.cut_deg (Palette.mem_cuts.mp hd).1).le.trans
    (hg.2.le.trans hg.fits))

lemma small_product (hw : a.Window) (hg : a.outer G) (hd : D ∈ T.cuts G)
    (hb : B ∈ ball K a.h) (hn : B ≠ 0) :
    (T.value D*B).natDegree+(a.y-a.h) ≤ 2*a.reach := by
  rw [natDegree_mul (T.nz D) hn]
  have he : (T.value D).natDegree ≤ a.reach := route_degree_cap hg hd
  have := hw.y_fits
  have := a.half
  have := ball_nat hb hn
  omega

lemma tight_event (hw : a.Window) (hg : a.outer G) (hd : D ∈ T.cuts G)
    (h₁ : g.Monic) (h₂ : R.Monic) (hr : 2*a.reach ≤ R.natDegree) :
    chanceOf (ball K R.natDegree)
      (fun c => ¬(chart g R c).openAt (first K) (T.value D) a.y a.h) ≤
      a.gap*(1/(Fintype.card K:ℝ)^(a.y-a.h)) := by
  let V := (ball K a.h).filter (· ≠ 0)
  have hv : (V.card:ℝ) ≤ a.gap := by
    unfold gap
    exact_mod_cast (card_filter_le _ _).trans_eq (ball_card K _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity))
  refine chance_cover (fun b c => ¬(chart g R c).repels (first K) (T.value D*b) (a.y-a.h)) ?_ ?_
  · intro c _ h
    unfold Frame.openAt at h
    push Not at h
    obtain ⟨b,hb,hn,h⟩ := h
    exact ⟨b,mem_filter.mpr ⟨hb,hn⟩,h⟩
  intro b hb
  obtain ⟨hb,hn⟩ := mem_filter.mp hb
  exact fixed_failure h₁ h₂ (mul_ne_zero (T.nz D) hn) ((small_product hw hg hd hb hn).trans hr)

end Arena

end
end ShiftFactor

-- ConflictSize
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {L : Finset T.Color} {i : T.Color} {Z : ℝ} {R g : K[X]}

omit [DecidableEq K] in
lemma degree_limit (a : Arena T) (hl : L ⊆ T.I) (ha : A ∈ T.options L) :
    T.deg A ≤ a.reach := by
  have he : A.card≤T.u := (Palette.mem_options.mp ha).size.le.trans
    (by rw [mul_one];exact card_le_card hl)
  exact (T.deg_le _).trans (Nat.mul_le_mul_right _
    (he.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))

omit [DecidableEq K] in
lemma options_count (T : Palette K) (i : T.Color) :
    (T.options (T.below i)).card ≤ Fintype.card K^((∑ j ∈ T.below i, T.hi j)+1) := by
  rw [←ball_card]
  apply card_le_card_of_injOn T.value _ T.value_inj.injOn
  exact fun _ h => nat_ball (Nat.lt_succ_of_le (Palette.mem_options.mp h).deg_upper)

omit [DecidableEq K] in
lemma below_count (hw : a.Window) (i : T.Color) :
    ((T.options (T.below i)).card:ℝ)^2 * a.gap^2 ≤ (Fintype.card K:ℝ)^(T.lo i) := by
  have h1 : 4*(∑ j ∈ T.below i, T.hi j) ≤ T.lo i := T.gap i
  have h2 := hw.buffer.trans (T.lower i)
  have h3 := hw.tall
  unfold gap
  norm_cast
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (options_count T i) 2)).trans ?_
  rw [←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

abbrev ProbePair (T : Palette K) := Finset T.P × Finset T.P

def probes (G : Finset T.P) (i : T.Color) :=
  (T.cuts G) ×ˢ T.options (T.below i)

def candidate (x : ProbePair T) := T.value x.1*T.value x.2

lemma probe_degree (hg : a.outer G) {x : ProbePair T} (hx : x ∈ probes G i) :
    (candidate x).natDegree ≤ 2*a.reach := by
  obtain ⟨h1,h2⟩ := mem_product.mp hx
  exact natDegree_mul_le.trans ((Nat.add_le_add (route_degree_cap hg h1)
    (degree_limit a (T.below_sub _) h2)).trans_eq (two_mul _).symm)

lemma conflict_degree (hw : a.Window) (hg : a.outer G) {x y : ProbePair T}
    (hx : x ∈ probes G i) (hy : y ∈ probes G i) (ha : A ∈ T.options (T.above i)) :
    ((candidate x-candidate y)*T.value A).natDegree+T.lo i ≤ 4*a.reach := by
  have h := (natDegree_sub_le _ _).trans (max_le (probe_degree hg hx) (probe_degree hg hy))
  have he := natDegree_mul_le (p:=candidate x-candidate y) (q:=T.value A)
  have h' : (T.value A).natDegree ≤ a.reach := degree_limit a (T.above_sub _) ha
  have := hw.lo_fits i
  omega

lemma probe_bound (hw : a.Window) (hg : a.outer G) (i : T.Color) :
    ((probes G i ×ˢ probes G i).card:ℝ)*(1/(Fintype.card K:ℝ)^(T.lo i)) ≤
      a.J^2/a.gap^2 := by
  rw [probes,card_product,card_product,Palette.cuts_card hg.1,Nat.cast_mul,Nat.cast_mul,
    ←sq,mul_pow,one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (pow_pos a.gap_pos _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (below_count hw i) (sq_nonneg _)

end
end ShiftFactor.Arena

-- Nearby
namespace ShiftFactor.Frame
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f g : Frame K}
  {u v z : Point K} {m s j i : ℕ} {M : K[X]}

structure Nearby (f g : Frame K) (m : ℕ) : Prop where
  same : f.height=g.height
  wide : 4*m ≤ f.height
  small : f.num ∈ ball K f.height
  small' : g.num ∈ ball K g.height
  den : g.den-f.den ∈ ball K (f.height-4*m)
  num : g.num-f.num ∈ ball K (f.height-4*m)

omit [DecidableEq K] in
lemma Nearby.symm (h : Nearby f g m) : Nearby g f m := by
  refine ⟨h.same.symm,h.wide.trans_eq h.same,h.small',h.small,?_,?_⟩
  · rw [←h.same,←neg_sub]
    exact ball_neg h.den
  rw [←h.same,←neg_sub]
  exact ball_neg h.num

omit [DecidableEq K] in
lemma short_coord (hn : f.num ∈ ball K f.height) (hz : f.form z ∈ ball K (f.height+1))
    (hy : z.2 ∈ ball K (i+1)) : z.1 ∈ ball K (i+1) := by
  refine unmul_ball f.den_ne (i:=f.height+(i+1)) ?_ le_rfl
  rw [show f.den*z.1=f.form z-f.num*z.2 from (add_sub_cancel_right _ _).symm]
  exact ball_sub (ball_mono hz (by omega)) (ball_mul hn hy (by omega))

omit [DecidableEq K] in
lemma Nearby.approx (h : Nearby f g m) (hz : f.form z ∈ ball K (f.height+1))
    (hy : z.2 ∈ ball K (i+1)) (hi : i+j ≤ 4*m) :
    g.form z - f.form z ∈ ball K (f.height-j) := by
  have := h.wide
  rw [show g.form z-f.form z=(g.den-f.den)*z.1+(g.num-f.num)*z.2 by unfold form;ring]
  exact ball_add (ball_mul h.den (short_coord h.small hz hy) (by omega))
    (ball_mul h.num hy (by omega))

lemma Nearby.move (h : Nearby f g m) (hs : s ≤ m) (hz : z ∈ f.deck s) : z ∈ g.deck s := by
  obtain ⟨hy,hz'⟩ := f.mem_deck.mp hz
  have he := h.approx (f.ceiling hz) (ball_mono hy (Nat.le_succ _)) (j:=0) (by omega)
  rw [Nat.sub_zero] at he
  exact g.mem_deck.mpr ⟨hy,by rw [←h.same];exact (ball_iff_monic hz').mpr he⟩

lemma Nearby.deck_eq (h : Nearby f g m) (hs : s ≤ m) : f.deck s=g.deck s := by
  ext z
  exact ⟨h.move hs,h.symm.move hs⟩

end
end ShiftFactor.Frame

-- Preserve
namespace ShiftFactor.Frame
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f g : Frame K}
  {u v z : Point K} {m s j i : ℕ} {M : K[X]}

lemma probe_small (hz : z ∈ f.deck s) (hd : area z v=M)
    (hv : f.form v ∈ ball K (f.height-j)) (hm : M.natDegree+j ≤ 4*m) (hs : s ≤ m)
    (hj : j ≤ m) : v.2 ∈ ball K (4*m-j+1) := by
  obtain ⟨h1,h2⟩ := f.mem_deck.mp hz
  obtain ⟨h3,h4⟩ := mem_monics.mp h2
  refine unmul_ball h3.ne_zero (i:=f.height+(4*m-j+1)) ?_ (by rw [h4])
  have he := f.det_eq z v
  rw [hd] at he
  rw [←sub_add_cancel (f.form z*v.2) (f.form v*z.2),←he]
  exact ball_add (mul_ball (nat_ball (show M.natDegree < 4*m-j+1 by omega)) le_rfl)
    (ball_mul hv h1 (by omega))

lemma Nearby.transport (h : Nearby f g m) (hz : z ∈ f.deck s) (hd : area z v=M)
    (hv : f.form v ∈ ball K (f.height-j)) (hm : M.natDegree+j ≤ 4*m) (hs : s ≤ m)
    (hj : j ≤ m) : g.form v ∈ ball K (g.height-j) := by
  have hb := probe_small hz hd hv hm hs hj
  have ha := h.approx (ball_mono hv (by omega)) hb (j:=j) (by omega)
  rw [←h.same,←sub_add_cancel (g.form v) (f.form v)]
  exact ball_add ha hv

lemma Nearby.repel (h : Nearby f g m) (hz : z ∈ f.deck s) (hs : s ≤ m)
    (hm : M.natDegree+j ≤ 4*m) (hj : j ≤ m) : f.repels z M j ↔ g.repels z M j :=
  ⟨fun hf v hd hv => hf v hd (h.symm.transport (h.move hs hz) hd hv hm hs hj),
    fun hg v hd hv => hg v hd (h.transport hz hd hv hm hs hj)⟩

end
end ShiftFactor.Frame

-- GoodChange
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {g : Frame K} {i : T.Color}

structure Compatible (a : Arena T) (f g : Frame K) (x y : T.Node) : Prop where
  lists : x.2=y.2
  tests : ∀ M : K[X], ∀ j ≤ a.reach, M.natDegree+j ≤ 4*a.reach →
    (f.repels x.1 M j ↔ g.repels y.1 M j)

omit [DecidableEq K] in
lemma Compatible.symm (h : a.Compatible f g x y) : a.Compatible g f y x :=
  ⟨h.lists.symm,fun _ _ hj hm => (h.tests _ _ hj hm).symm⟩

lemma Compatible.inherit (h : a.Compatible f g x y) (hw : a.Window) (hx : a.outer x.2)
    (ht : a.tight f x) : a.tight g y := by
  intro D hd b hb hn
  rw [←h.lists] at hd
  have hd' : (T.value D).natDegree ≤ a.reach := route_degree_cap hx hd
  have hb' := ball_nat hb hn
  have he := hw.y_fits
  have := a.half
  refine (h.tests _ _ (by omega) ?_).mp (ht D hd b hb hn)
  exact (Nat.add_le_add_right natDegree_mul_le _).trans (by omega)

lemma Compatible.conflicts (h : a.Compatible f g x y) (hw : a.Window) (hx : a.outer x.2)
    (ha : A ∈ T.options (T.above i)) (hc : conflict f x i A) : conflict g y i A := by
  obtain ⟨D,hd,B,hb,E,he,C,hc,hn,hf⟩ := hc
  refine ⟨D,by rwa [←h.lists],B,hb,E,by rwa [←h.lists],C,hc,hn,fun ht => hf ?_⟩
  exact (h.tests _ _ (hw.lo_fits i) (conflict_degree hw hx
    (x:=(D,B)) (y:=(E,C)) (mem_product.mpr ⟨hd,hb⟩) (mem_product.mpr ⟨he,hc⟩) ha)).mpr ht

lemma Compatible.good_eq (h : a.Compatible f g x y) (hw : a.Window) (hx : a.outer x.2) :
    a.good f x ↔ a.good g y := by
  have hy : a.outer y.2 := h.lists ▸ hx
  have ht : a.tight f x ↔ a.tight g y := ⟨h.inherit hw hx,h.symm.inherit hw hy⟩
  have he (i) :
      {A ∈ T.options (T.above i) | conflict f x i A} =
      {A ∈ T.options (T.above i) | conflict g y i A} := by
    ext A
    simp only [mem_filter]
    exact and_congr_right fun ha => ⟨h.conflicts hw hx ha,h.symm.conflicts hw hy ha⟩
  simp only [good,ht,tame,he]

end
end ShiftFactor.Arena

-- Stable
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

def base (a : Arena T) (f : Frame K) :=
  ((f.deck a.s) ×ˢ a.lists).filter fun x => indiv x.1

@[simp] lemma mem_base : x ∈ a.base f ↔ a.basic f x := by
  simp only [base,mem_filter,mem_product,mem_lists,basic,and_assoc]

lemma base_root (f : Frame K) (hg : a.outer G) : a.basic f (rooted G) :=
  ⟨f.first_mem _,hg,indiv_first K⟩

lemma nodes_base (a : Arena T) (f : Frame K) :
    a.nodes f=(a.base f).filter (a.good f) := by
  ext x
  simp only [mem_nodes,mem_filter,mem_base,basic,legal,and_assoc]

namespace Window
variable {g : Frame K} (hw : a.Window) (h : f.Nearby g a.reach)
include hw h

lemma stable_test (hx : a.basic f x) : a.good f x ↔ a.good g x :=
  Compatible.good_eq ⟨rfl,fun _ _ hj hm => h.repel hx.1 hw.room hm hj⟩ hw hx.2.1

lemma stable_base : a.base f=a.base g := by
  rw [base,base,h.deck_eq hw.room]

lemma stable_nodes : a.nodes f=a.nodes g := by
  rw [nodes_base,nodes_base,←hw.stable_base h]
  exact filter_congr fun _ hx => hw.stable_test h (mem_base.mp hx)

lemma stable_board : a.board f=a.board g := by rw [board,board,hw.stable_nodes h]

end Window

end
end ShiftFactor.Arena
