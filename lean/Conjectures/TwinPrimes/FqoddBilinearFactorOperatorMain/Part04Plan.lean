import Mathlib
-- SPDX-License-Identifier: Apache-2.0

-- Plan
namespace ShiftFactor
open Filter Topology
noncomputable section

structure Plan where
  C : ℕ
  t : ℕ
  ε : ℝ
  η : ℝ
  cpos : 1 ≤ C
  epos : 0 < ε
  esmall : ε ≤ 1
  hpos : 0 < η
  hsmall : 100*η ≤ ε
  loglarge : 100 ≤ ε*Real.log C
  room : 8 ≤ ε*t

namespace Plan
def base (p : Plan) := 8*p.C
def sizePow (p : Plan) := 2*(p.t+2)
def unit (p : Plan) := p.base^p.sizePow
def width (p : Plan) (j : ℕ) := p.base^j
def count (p : Plan) (j : ℕ) := p.t*j
def degree (p : Plan) (j : ℕ) := p.C*p.base^(p.count j)*p.width j
def level (p : Plan) (n : ℕ) := Nat.log p.unit n
def gain (p : Plan) := (1-p.η)*Real.log p.C

theorem exists_plan {ε : ℝ} (he : 0 < ε) : ∃ p : Plan, p.ε ≤ ε := by
  let u := min 1 ε
  have hu : 0 < u := lt_min zero_lt_one he
  obtain ⟨t,ht⟩ := exists_nat_gt (8/u)
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.exp (100/u))
  have hc : 0 < (C:ℝ) := (Real.exp_pos _).trans hC
  have hl : 100 ≤ u*Real.log C := by
    rw [mul_comm,←div_le_iff₀ hu]
    exact (Real.le_log_iff_exp_le hc).mpr hC.le
  have hr : 8 ≤ u*t := by rw [mul_comm,←div_le_iff₀ hu];exact ht.le
  exact ⟨⟨C,t,u,u/100,by exact_mod_cast hc,hu,min_le_left _ _,by positivity,
    by linarith,hl,hr⟩,min_le_right _ _⟩

variable (p : Plan) (j : ℕ)

lemma base_large : 1 < p.base := by unfold base;have := p.cpos;omega
lemma base_pos : 0 < p.base := lt_trans Nat.zero_lt_one p.base_large
lemma unit_large : 1 < p.unit :=
  one_lt_pow₀ p.base_large (show p.sizePow ≠ 0 by unfold sizePow;omega)

lemma width_pos : 1 ≤ p.width j := Nat.one_le_pow _ _ p.base_pos
lemma width_lower : j < p.width j := by
  exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left p.base_large j)

lemma lower {n : ℕ} (hn : 0 < n) :
    p.width (p.level n)^p.sizePow ≤ n := by
  unfold width
  rw [←pow_mul,mul_comm (p.level n) p.sizePow,pow_mul]
  exact Nat.pow_log_le_self _ hn.ne'

lemma upper (n : ℕ) : n < p.unit * p.width (p.level n)^p.sizePow := by
  unfold width
  rw [←pow_mul,mul_comm (p.level n) p.sizePow,pow_mul]
  rw [mul_comm,show p.base^p.sizePow = p.unit from rfl,←pow_succ]
  exact Nat.lt_pow_succ_log_self p.unit_large _

lemma block_le (n : ℕ) : (n:ℝ) ≤ (p.unit:ℝ)^(p.level n+1) := by
  exact_mod_cast (Nat.lt_pow_succ_log_self p.unit_large n).le

lemma levels : Tendsto p.level atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (p.unit^b)] with n hn
  exact Nat.le_log_of_pow_le p.unit_large hn

lemma widths : Tendsto (fun n => p.width (p.level n)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt p.base_large).comp p.levels

lemma hle : p.η ≤ 1 := by linarith [p.esmall,p.hsmall]

end Plan
end
end ShiftFactor

-- Growth
namespace ShiftFactor.Plan
open Filter Topology
noncomputable section

variable (p : Plan)

theorem powers_vs_exp {C q ε : ℝ} (hc : 0 < C) (hq : 1 < q) (he : 0 < ε) (d : ℕ) :
    ∀ᶠ w : ℕ in atTop, C*(w:ℝ)^d ≤ ε*q^(w/2) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d hq
  have hl := ht.comp (Nat.tendsto_div_const_atTop (n:=2) (by decide))
  have hu : 0 < C*3^d := by positivity
  filter_upwards [eventually_ge_atTop 2,hl.eventually (gt_mem_nhds
    (div_pos he hu))] with w hw hv
  have hw3 : (w:ℝ) ≤ 3*↑(w/2:ℕ) := by exact_mod_cast (show w ≤ 3*(w/2) by omega)
  have hq0 : 0 < q := by linarith
  change ((w/2:ℕ):ℝ)^d/q^(w/2) < ε/(C*3^d) at hv
  rw [div_lt_div_iff₀ (by positivity) hu] at hv
  calc
    _ ≤ C*(3*↑(w/2:ℕ):ℝ)^d := by gcongr
    _ = ((w/2:ℕ):ℝ)^d*(C*3^d) := by rw [mul_pow];ring
    _ ≤ _ := hv.le

lemma eventual_ample {q : ℝ} (hq : 1 < q) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) + (n:ℝ)^2 ≤ p.η*q^(p.width (p.level n)/2) := by
  have hu : 0 < p.unit := lt_trans Nat.zero_lt_one p.unit_large
  have hh := powers_vs_exp (by positivity : 0 < 2*(p.unit:ℝ)^2) hq p.hpos (p.sizePow*2)
  filter_upwards [eventually_ge_atTop 1,p.widths.eventually hh] with n hn hw
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (n:ℝ) ≤ p.unit * (p.width (p.level n):ℝ)^p.sizePow := by
    exact_mod_cast (p.upper n).le
  calc
    _ ≤ 2*(n:ℝ)^2 := by nlinarith
    _ ≤ 2*((p.unit:ℝ)*(p.width (p.level n):ℝ)^p.sizePow)^2 := by gcongr
    _ = 2*(p.unit:ℝ)^2 * (p.width (p.level n):ℝ)^(p.sizePow*2) := by
      rw [mul_pow,pow_mul,mul_assoc]
    _ ≤ _ := hw

lemma eventual_exp {q : ℝ} (hq : 1 < q) :
    ∀ᶠ n : ℕ in atTop, 8 ≤ p.η*q^(p.width (p.level n))/2 := by
  filter_upwards [eventually_ge_atTop 16,p.eventual_ample hq] with n hn h
  have hi : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
    (Nat.div_le_self (p.width (p.level n)) 2)) p.hpos.le
  linarith [sq_nonneg (n:ℝ)]

lemma smaller_degree (j : ℕ) :
    (2*(16*p.count j*p.C)+1)*p.degree j ≤
      ((32*p.t*p.C+1)*p.C)*p.width j^(p.t+2) := by
  have h : 2*(16*p.count j*p.C)+1 ≤ (32*p.t*p.C+1)*p.width j := by
    unfold count
    have hw := p.width_pos j
    have hj := p.width_lower j
    nlinarith only [hw,Nat.mul_le_mul_left (p.t*p.C) hj.le]
  have hl := Nat.mul_le_mul_right (p.degree j) h
  unfold degree count width at *
  rw [show p.base^(p.t*j) = (p.base^j)^p.t by rw [mul_comm p.t j,pow_mul]] at hl ⊢
  apply hl.trans_eq
  rw [pow_add]
  ring

lemma eventual_fits {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (2*(16*(p.count (p.level n):ℝ)*p.C)+1)*p.degree (p.level n) ≤ c*n := by
  let C : ℕ := (32*p.t*p.C+1)*p.C
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp p.widths
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (C/c))] with n hn h
  let W := p.width (p.level n)
  have h1 : (C:ℝ) ≤ c*W := by
    rw [mul_comm,←div_le_iff₀ hc]
    exact h
  have hc' : (C:ℝ) ≤ c*(W:ℝ)^(p.t+2) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    exact le_self_pow₀ (by exact_mod_cast p.width_pos (p.level n)) (by omega)
  calc
    _ ≤ (C:ℝ)*(W:ℝ)^(p.t+2) := by exact_mod_cast p.smaller_degree (p.level n)
    _ ≤ c*(W:ℝ)^(p.t+2)*(W:ℝ)^(p.t+2) := by gcongr
    _ = c*(W:ℝ)^p.sizePow := by rw [mul_assoc,←pow_add,←two_mul];rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast p.lower hn) hc.le

end
end ShiftFactor.Plan

-- Regime
namespace ShiftFactor
open Filter
noncomputable section

structure Regime (p : Plan) (q : ℕ) where
  T : ℕ
  B : ℕ
  Z : ℕ
  qlarge : 2 ≤ q
  tlarge : q^1000 ≤ p.base^T
  tfits : 1 ≤ p.η*p.t*T
  blarge : p.unit^(2*T) ≤ q^B
  bpos : 1 ≤ B
  zlarge : 1000*B ≤ Z
  zfits : (q:ℝ)^B ≤ (4/3:ℝ)^Z

namespace Regime

variable {p : Plan} {q : ℕ}

theorem exists_regime (p : Plan) (hq : 2 ≤ q) : Nonempty (Regime p q) := by
  have ht : (0:ℝ) < p.t := pos_of_mul_pos_right
    (by linarith [p.room] : (0:ℝ) < p.ε*p.t) p.epos.le
  have he := p.hpos
  obtain ⟨T,h1,h2⟩ := ((eventually_ge_atTop (q^1000)).and
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop (1/(p.η*p.t))))).exists
  have h3 : q^1000 ≤ p.base^T :=
    h1.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p.base_large _))
  have h4 : 1 ≤ p.η*p.t*T := by
    rw [mul_comm,←div_le_iff₀ (by positivity)]
    exact h2
  let B := p.unit^(2*T)
  have hb : 1 ≤ B := Nat.one_le_pow _ _ (by have := p.unit_large;omega)
  obtain ⟨Z,h5,h6⟩ := ((eventually_ge_atTop (1000*B)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4/3)).eventually
      (eventually_ge_atTop ((q:ℝ)^B)))).exists
  exact ⟨⟨T,B,Z,hq,h3,h4,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq B),hb,h5,h6⟩⟩

variable (r : Regime p q)

def order (n : ℕ) := p.level n / r.T
def barrier (u : ℕ) := u*r.Z
def loss (u : ℕ) := 4*r.B*u

lemma tpos : 0 < r.T := by
  by_contra! h
  have := r.tfits
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at this
  exact one_pos.not_ge this

lemma zpos : 0 < r.Z := lt_of_lt_of_le (by have := r.bpos;omega) r.zlarge

lemma grows : Tendsto r.order atTop atTop := (Nat.tendsto_div_const_atTop r.tpos.ne').comp p.levels

lemma enough (n : ℕ) : (r.order n:ℝ) ≤ p.η*p.count (p.level n) := by
  have h := Nat.div_mul_le_self (p.level n) r.T
  have h1 : (r.T:ℝ)*(r.order n) ≤ p.level n := by
    rw [mul_comm]
    exact_mod_cast h
  have hpos := p.hpos
  rw [Plan.count,Nat.cast_mul,←mul_assoc]
  refine (le_mul_of_one_le_left (by positivity) r.tfits).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma large_width (n : ℕ) : q^(1000*r.order n) ≤ p.width (p.level n) := by
  rw [pow_mul]
  refine (Nat.pow_le_pow_left r.tlarge _).trans ?_
  rw [←pow_mul,mul_comm]
  exact Nat.pow_le_pow_right p.base_pos (Nat.div_mul_le_self _ _)

lemma small_n {n : ℕ} (hn : 1 ≤ r.order n) : n+1 ≤ q^(r.B*r.order n) := by
  have ht := r.tpos
  have h : p.level n < (r.order n+1)*r.T :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have h1 : p.level n+1 ≤ 2*r.T*r.order n :=
    h.trans_le ((Nat.mul_le_mul_right r.T (by omega : r.order n+1 ≤ 2*r.order n)).trans_eq
      (by ring))
  refine (Nat.lt_pow_succ_log_self p.unit_large n).trans_le ?_
  rw [pow_mul]
  exact (Nat.pow_le_pow_right (by have := p.unit_large;omega) h1).trans
    (by rw [pow_mul];exact Nat.pow_le_pow_left r.blarge _)

lemma tilt_small {n : ℕ} (hn : 1 ≤ r.order n) :
    (n:ℝ)*(3/4:ℝ)^r.barrier (r.order n) ≤ 1 := by
  have h : (n:ℝ) ≤ (q:ℝ)^(r.B*r.order n) := by exact_mod_cast ((Nat.le_succ n).trans (r.small_n hn))
  rw [pow_mul] at h
  refine (mul_le_mul_of_nonneg_right (h.trans
    (pow_le_pow_left₀ (by positivity) r.zfits _)) (by positivity)).trans_eq ?_
  rw [←pow_mul,barrier,mul_comm r.Z,←mul_pow]
  norm_num

end Regime
end
end ShiftFactor

-- SmallOrders
namespace ShiftFactor.Regime
open Filter
noncomputable section

variable {p : Plan} {q : ℕ} (r : Regime p q)

lemma width_le (p : Plan) {n : ℕ} (h : 0 < n) : p.width (p.level n) ≤ n :=
  (Nat.le_self_pow (by unfold Plan.sizePow;omega) _).trans (p.lower h)

lemma powerset_le (p : Plan) {n : ℕ} (h : 0 < n) : 2 ^ (p.count (p.level n)) ≤ n := by
  refine (Nat.pow_le_pow_left p.base_large _).trans ?_
  rw [Plan.count,mul_comm,pow_mul]
  exact (Nat.pow_le_pow_right (p.width_pos _) (by unfold Plan.sizePow;omega : p.t ≤ p.sizePow)).trans
    (p.lower h)

lemma outgrows {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(r.order n:ℝ)^d ≤ δ*(p.width (p.level n):ℝ) := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast r.qlarge
  filter_upwards [r.grows.eventually (Plan.powers_vs_exp hc hq hd d)] with n hn
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  exact (pow_le_pow_right₀ hq.le (by omega : r.order n/2 ≤ 1000*r.order n)).trans
    (by exact_mod_cast r.large_width n)

lemma outgrows_nat (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*r.order n^d ≤ p.width (p.level n) := by
  filter_upwards [r.outgrows (by positivity : (0:ℝ)<↑(C+1:ℕ)) zero_lt_one d] with n hn
  rw [one_mul] at hn
  have hu : (C+1)*r.order n^d ≤ p.width (p.level n) := by exact_mod_cast hn
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hu

lemma order_cost {n : ℕ} (hn : 1 ≤ r.order n) (hs : r.order n^2+2 ≤ n) :
    (n:ℝ)^2*((↑(r.order n^2:ℕ):ℝ)+2) ≤ (q:ℝ)^r.loss (r.order n) := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast r.qlarge
  have h1 : (n:ℝ) ≤ (q:ℝ)^(r.B*r.order n) := by exact_mod_cast ((Nat.le_succ n).trans (r.small_n hn))
  have h2 : (↑(r.order n^2:ℕ):ℝ)+2 ≤ n := by exact_mod_cast hs
  calc
    _ ≤ (n:ℝ)^2*n := by gcongr
    _ = (n:ℝ)^3 := by ring
    _ ≤ ((q:ℝ)^(r.B*r.order n))^3 := by gcongr
    _ ≤ _ := by
      rw [←pow_mul,loss,mul_assoc 4 r.B]
      exact pow_le_pow_right₀ hq.le (by omega)

def apLoss (u : ℕ) := 100000*u^2

lemma enough_room {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (↑(apLoss (r.order n)):ℝ)+1+(r.order n:ℝ)^3+(r.order n:ℝ)^2 ≤ c*n/2 ∧
      r.order n^3 ≤ n ∧ r.order n^2+2 ≤ n := by
  filter_upwards [r.grows.eventually (eventually_ge_atTop 1),
    r.outgrows (by norm_num : (0:ℝ)<100003) (half_pos hc) 3,r.outgrows_nat 3 3,
    eventually_ge_atTop 1] with n hu hh hg hn
  have h := hg.trans (width_le p hn)
  have ht : 1 ≤ (r.order n:ℝ) := by exact_mod_cast hu
  have h2 := pow_le_pow_right₀ ht (show 2 ≤ 3 by decide)
  have h3 := one_le_pow₀ ht (n:=3)
  have h2' := Nat.pow_le_pow_right hu (show 2 ≤ 3 by decide)
  have h3' : 1 ≤ r.order n^3 := Nat.one_le_pow _ _ hu
  refine ⟨?_,by omega,by omega⟩
  have hw := hh.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast width_le p hn : (p.width (p.level n):ℝ) ≤ n) (half_pos hc).le)
  unfold apLoss
  push_cast
  linarith

end
end ShiftFactor.Regime
