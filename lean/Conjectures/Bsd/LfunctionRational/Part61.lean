import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part57
import Conjectures.Bsd.LfunctionRational.Part60
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.SimpleModule.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.EC.Addition -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

lemma add_sigma' {u v} (hu : pr u ≠ 0) (hv : pr v ≠ 0) :
    T.sigma (u+v) * T.sigma (u-v) =
      T.sigma u ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr u)) := by
  have hx := (T.coord_lat _).not.mpr hu
  have hy := (T.coord_lat _).not.mpr hv
  rw [x_coord,x_coord,←sub_div,←Kron.prod_neg hx hy,kron,kron,
    show -T.coord u+T.coord v= -(T.coord u-T.coord v) by abel,
    theta_neg,theta_neg,neg_mul,neg_div_neg_eq]
  simp only [sigma,map_add,map_sub,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord u + T.coord v)))) (Monomial.mul (Monomial.mul (Monomial.atom (T.q u u)) (Monomial.atom (T.q v u))) (Monomial.mul (Monomial.atom (T.q u v)) (Monomial.atom (T.q v v))))) (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord u - T.coord v)))) (Monomial.div (Monomial.div (Monomial.atom (T.q u u)) (Monomial.atom (T.q v u))) (Monomial.div (Monomial.atom (T.q u v)) (Monomial.atom (T.q v v)))))) (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord u)))) (Monomial.atom (T.q u u))) 2) (Monomial.nat_pow (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord v)))) (Monomial.atom (T.q v v))) 2)) (Monomial.div (Monomial.mul (Monomial.div (Monomial.atom (theta (↑T.tau) (T.coord u + T.coord v))) (Monomial.mul (Monomial.atom (theta (↑T.tau) (T.coord u))) (Monomial.atom (theta (↑T.tau) (T.coord v))))) (Monomial.div (Monomial.atom (theta (↑T.tau) (T.coord u - T.coord v))) (Monomial.mul (Monomial.atom (theta (↑T.tau) (T.coord u))) (Monomial.atom (theta (↑T.tau) (T.coord v)))))) (Monomial.nat_pow (Monomial.atom T.s) 2))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm, theta_ne hx,theta_ne hy,T.sne])

open Classical in

def X (u : Z) : ℂ := if pr u = 0 then 1 else T.sigma u ^ 2 * T.x (pr u)

lemma X_of_ne {u} (hu : pr u ≠ 0) : T.X u = T.sigma u ^ 2 * T.x (pr u) := ite_eq_right hu
lemma X_period {u} (hu : pr u = 0) : T.X u = 1 := ite_eq_left hu

@[simp] lemma X_zero : T.X 0 = 1 := T.X_period (map_zero _)
@[simp] lemma X_neg (u) : T.X (-u) = T.X u := by
  classical
  simp [X]

lemma X_cover (u) : T.sigma u ≠ 0 ∨ T.X u ≠ 0 := by
  by_cases h : pr u = 0
  · exact .inr (by rw [T.X_period h]; exact one_ne_zero)
  · simp [h]

private lemma add_period_right {l} (hl : pr l = 0) (u) :
    T.sigma (u+l) * T.sigma (u-l) = T.sigma u ^ 2 := by
  rw [add_comm,sub_eq_add_neg,add_comm u,T.sigma_period hl,T.sigma_period (by simp [hl]),
    mult,mult,eps_neg,phase.neg_left]
  conv => rhs; rw [← one_mul (_^2),← eps_sq hl]
  ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (eps l)) (Monomial.atom (phase l u))) (Monomial.atom (T.sigma u))) (Monomial.mul (Monomial.mul (Monomial.atom (eps l)) (Monomial.inv (Monomial.atom (phase l u)))) (Monomial.atom (T.sigma u)))) (Monomial.mul (Monomial.nat_pow (Monomial.atom (eps l)) 2) (Monomial.nat_pow (Monomial.atom (T.sigma u)) 2)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma add_sigma (u v) :
    T.sigma (u+v) * T.sigma (u-v) =
      T.sigma u ^ 2 * T.X v - T.X u * T.sigma v ^ 2 := by
  by_cases hv : pr v = 0
  · rw [T.add_period_right hv,T.X_period hv,(T.sigma_eq_zero _).mpr hv]; ring
  by_cases hu : pr u = 0
  · rw [add_comm,←neg_sub v u,sigma_neg,mul_neg,T.add_period_right hu,
      T.X_period hu,(T.sigma_eq_zero _).mpr hu]; ring
  rw [T.add_sigma' hu hv,T.X_of_ne hu,T.X_of_ne hv]
  ring

lemma psi_pair (u v) :
    T.psi v u * T.psi (-v) u = T.sigma (u+v) * T.sigma (u-v) := by
  rw [psi,psi,phase.neg_left,mul_mul_mul_comm,mul_inv_cancel₀ (phase.ne_zero _ _),
    mul_one,sub_eq_add_neg]

lemma sec_X : T.Sec 2 0 T.X := by
  obtain ⟨v,hv⟩ := (generic_ne 0).exists
  have a : T.Sec 2 0 (fun u ↦ T.sigma u ^ 2) := by simpa using T.sec_sigma.pow 2
  refine ((((a.mul_const (T.X v)).sub
    (((T.sec_psi v).mul (T.sec_psi (-v))).adjust rfl (add_neg_cancel _))).div_const
      (T.sigma v ^ 2)).congr fun u ↦ ?_)
  rw [T.psi_pair, T.add_sigma, sub_sub_cancel,
      mul_div_cancel_right₀ _ (by simp [hv])]


abbrev S (u : Z) := T.trace 1 0 T.sigma u

lemma add_local {u v} (t) (hu : pr (u+T.chart.symm t) ≠ 0) (hv : pr v ≠ 0) :
    T.S (u+v) t * T.S (u-v) t =
      T.S u t ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr (u+T.chart.symm t))) := by
  unfold S trace
  rw [add_right_comm, show u-v+T.chart.symm t = u+T.chart.symm t-v by abel,
    div_mul_div_comm, T.add_sigma' hu hv]
  simp only [changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.atom (T.sigma (u + T.chart.symm t))) 2) (Monomial.nat_pow (Monomial.atom (T.sigma v)) 2)) (Monomial.atom (T.x (pr v) - T.x (pr (u + T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.mul (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame v (T.chart.symm t))))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.div (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame v (T.chart.symm t))))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1))))) (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.div (Monomial.atom (T.sigma (u + T.chart.symm t))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) 2) (Monomial.nat_pow (Monomial.atom (T.sigma v)) 2)) (Monomial.atom (T.x (pr v) - T.x (pr (u + T.chart.symm t))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

open Filter Topology

lemma eventually_inc_ne {u} (hu : pr u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), pr (u+T.chart.symm t) ≠ 0 :=
  ((continuous_pr.tendsto u).comp (T.tendsto_inc u)).eventually_ne hu

lemma deriv_S (u) : HasDerivAt (T.S u) (T.diff 1 0 T.sigma u) 0 :=
  (T.sec_sigma.hol u).ana.differentiableAt.hasDerivAt

lemma sigma_double (u) : T.sigma (u+u) = -2 * T.y (pr u) * T.sigma u ^ 4 := by
  rcases eq_or_ne (pr u) 0 with h|h
  · simp [h]
  have a := (T.deriv_S (u+u)).mul T.deriv_trace_sigma_zero
  have b := (((T.deriv_S u).pow 2).mul_const (T.sigma u ^ 2)).mul
    ((T.deriv_x h).const_sub (T.x (pr u)))
  have e := a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [T.eventually_inc_ne h] with t ht
    simpa only [sub_self] using! T.add_local t ht h))
  simp [S] at e
  rw [e]; ring

lemma S_double (u t) : T.S (u+u) (t+t) =
    -2 * T.y (pr (u+T.chart.symm t)) * T.S u t ^ 4 := by
  unfold S trace
  rw [map_add,add_add_add_comm,sigma_double]
  simp only [changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (-2)) (Monomial.atom (T.y (pr (u + T.chart.symm t))))) (Monomial.nat_pow (Monomial.atom (T.sigma (u + T.chart.symm t))) 4)) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t)))) (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))) (Monomial.mul (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))))) 1) (Monomial.mul (Monomial.mul (Monomial.one 1) (Monomial.one 1)) (Monomial.mul (Monomial.one 1) (Monomial.one 1))))) (Monomial.mul (Monomial.mul (Monomial.atom (-2)) (Monomial.atom (T.y (pr (u + T.chart.symm t))))) (Monomial.nat_pow (Monomial.div (Monomial.atom (T.sigma (u + T.chart.symm t))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) 4)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma eps_double {u} (hu : pr u ≠ 0) (h : pr u + pr u = 0) :
    eps (u+u) = -(3*T.x (pr u)^2 + T.A) * T.sigma u ^ 4 := by
  have a := (T.deriv_trace_sigma_period (l := u+u) (by rwa [map_add])).comp_of_eq 0
    ((hasDerivAt_id' (0:ℂ)).add (hasDerivAt_id' 0)) (zero_add _).symm
  have b := ((T.deriv_y hu).const_mul (-2)).mul ((T.deriv_S u).pow 4)
  have e := a.unique (b.congr_of_eventuallyEq (.of_forall fun t ↦ T.S_double u t))
  simp [S,(T.y_eq_zero _).mpr h] at e
  linear_combination e / 2

open Classical in
def Y (u : Z) : ℂ := if pr u = 0 then -eps u else T.sigma u ^ 3 * T.y (pr u)

lemma Y_period {u} (hu : pr u = 0) : T.Y u = -eps u := ite_eq_left hu
lemma Y_of_ne {u} (hu : pr u ≠ 0) : T.Y u = T.sigma u ^ 3 * T.y (pr u) := ite_eq_right hu

@[simp] lemma Y_zero : T.Y 0 = -1 := by rw [T.Y_period (map_zero _),eps_zero]

@[simp] lemma Y_neg (u) : T.Y (-u) = T.Y u := by
  classical
  simp [Y, (by decide : Odd (3:ℕ)).neg_pow]

lemma sec_Y : T.Sec 3 0 T.Y := by
  have hp := T.sec_sigma.pull 2
  obtain ⟨v,hv,e⟩ := hp.divide_psi (a := 0) (by simp)
  simp only [psi_zero_left] at e
  norm_num at hv
  have ev : v 0 = 2 := by
    have a := (T.deriv_trace_sigma_zero).mul (hv.hol 0).ana.differentiableAt.hasDerivAt
    have b := T.deriv_trace_sigma_zero.comp_of_eq 0
      ((hasDerivAt_id' (0:ℂ)).add (hasDerivAt_id' 0)) (zero_add _).symm
    have he := T.trace_pull 1 0 T.sigma 2 0
    rw [funext e,smul_zero] at he
    norm_num at he
    have hmul := T.trace_mul 1 3 0 0 T.sigma v 0
    norm_num at hmul

    simp only [two_mul] at he
    have eq := a.unique (b.congr_of_eventuallyEq (.of_forall
      (fun t ↦ congrFun (hmul.symm.trans he) t)))
    norm_num at eq
    exact eq
  refine (hv.div_const (-2)).congr fun u ↦ ?_
  rcases eq_or_ne (pr u) 0 with h|h
  · have a := hv.per h 0
    rw [add_zero,ev,mult_zero_right] at a
    rw [a,T.Y_period h]
    change eps u ^ (3:ℕ) * _ / _ = _
    linear_combination -eps u * eps_sq h
  · apply mul_left_cancel₀ (show T.sigma u ≠ 0 by simpa)
    rw [←mul_div_assoc,←e,two_smul,sigma_double,T.Y_of_ne h]; ring

lemma homogeneous (u) :
    T.Y u ^ 2 = T.X u ^ 3 + T.A * T.X u * T.sigma u ^ 4 + T.B * T.sigma u ^ 6 := by
  rcases eq_or_ne (pr u) 0 with h|h
  · simp [T.Y_period h,T.X_period h,(T.sigma_eq_zero _).mpr h,eps_sq h]
  · rw [T.Y_of_ne h,T.X_of_ne h,mul_pow,T.y_sq h]; ring

end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.EC.Ratio -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Model

variable (E : Model)


def fiber (g : ℂ ≃+* ℂ) : AddSubgroup (Z × Z) where
        carrier := {x | E.auto g (pr x.1) = pr x.2}
  /- -/ add_mem' := by simp; intros; simp_all
        neg_mem' := by simp
        zero_mem' := by simp

abbrev Match (g : ℂ ≃+* ℂ) := ↥(E.fiber g)

variable {g : ℂ ≃+* ℂ}

def first : E.Match g →+ Z :=
  (AddMonoidHom.fst _ _).comp (E.fiber g).subtype

def second : E.Match g →+ Z :=
  (AddMonoidHom.snd _ _).comp (E.fiber g).subtype

def point : E.Match g →+ Pt := pr.comp E.first

lemma match_eq (x : E.Match g) : E.auto g (pr (E.first x)) = pr (E.second x) := x.property

lemma pr_first (x : E.Match g) : pr (E.first x) = E.point x := rfl
lemma pr_second (x : E.Match g) : pr (E.second x) = E.auto g (E.point x) := (E.match_eq x).symm


def ratio (x : E.Match g) : ℂ :=
  g (E.T.lead (E.first x)) / E.T.lead (E.second x)

@[simp] lemma ratio_ne (x : E.Match g) : E.ratio x ≠ 0 := by simp [ratio]
@[simp] lemma ratio_zero : E.ratio (0 : E.Match g) = 1 := by simp [ratio]

lemma eps_ratio {x : E.Match g} (h : E.point x = 0) :
    E.ratio x = g (eps (E.first x)) / eps (E.second x) := by
  rw [ratio,E.T.lead_of_period h,E.T.lead_of_period (by simp [pr_second,h])]

lemma ratio_sq {x : E.Match g} (h : E.point x = 0) : E.ratio x ^ 2 = 1 := by
  rw [E.eps_ratio h,div_pow,←map_pow,eps_sq h,eps_sq (by simp [pr_second,h]),map_one,div_one]

lemma lead_ratio (x : E.Match g) :
    g (E.T.lead (E.first x)) = E.ratio x * E.T.lead (E.second x) := by simp [ratio]

lemma sigma_ratio (x : E.Match g) :
    g (E.T.sigma (E.first x)) = E.ratio x * E.T.sigma (E.second x) := by
  by_cases h : E.point x = 0
  · rw [(E.T.sigma_eq_zero _).mpr h,
      (E.T.sigma_eq_zero _).mpr (by simp [pr_second,h]),map_zero,mul_zero]
  rw [←E.T.lead_of_ne h,←E.T.lead_of_ne (by simp [pr_second,h]),lead_ratio]

lemma X_ratio (x : E.Match g) :
    g (E.T.X (E.first x)) = E.ratio x ^ 2 * E.T.X (E.second x) := by
  by_cases h : E.point x = 0
  · rw [E.T.X_period h,E.T.X_period (by simp [pr_second,h]),E.ratio_sq h,map_one,mul_one]
  rw [E.T.X_of_ne h,E.T.X_of_ne (by simp [pr_second,h]),map_mul,map_pow,
    sigma_ratio,←match_eq,auto_x]
  ring

lemma Y_ratio (x : E.Match g) :
    g (E.T.Y (E.first x)) = E.ratio x ^ 3 * E.T.Y (E.second x) := by
  by_cases h : E.point x = 0
  · rw [E.T.Y_period h,E.T.Y_period (by simp [pr_second,h]),pow_succ,E.ratio_sq h,
      E.eps_ratio h,map_neg,mul_neg,one_mul,div_mul_cancel₀ _ (eps_ne _)]
  rw [E.T.Y_of_ne h,E.T.Y_of_ne (by simp [pr_second,h]),map_mul,map_pow,
    sigma_ratio,←match_eq,auto_y]
  ring

@[simp] lemma ratio_neg (x : E.Match g) : E.ratio (-x) = E.ratio x := by
  by_cases h : E.point x = 0
  · rw [E.eps_ratio (by simp [h]), E.eps_ratio h,map_neg,map_neg,eps_neg,eps_neg]
  apply mul_right_cancel₀ (show E.T.sigma (E.second (-x)) ≠ 0 by
    rw [Ne,Theta.sigma_eq_zero,pr_second]; simp [h])
  rw [←sigma_ratio,map_neg,Theta.sigma_neg,map_neg,sigma_ratio,map_neg,Theta.sigma_neg,mul_neg]

lemma ratio_period {l : E.Match g} (hl : E.point l = 0) (x : E.Match g) :
    E.ratio (x+l) = E.ratio x * E.ratio l *
      (g (phase (E.first l) (E.first x)) / phase (E.second l) (E.second x)) := by
  rw [add_comm,E.eps_ratio hl,ratio,map_add,map_add,E.T.lead_period hl,
    E.T.lead_period (by simp [pr_second,hl])]
  simp only [mult,map_mul,ratio]
  ring

lemma ratio_double (x : E.Match g) : E.ratio (x+x) = E.ratio x ^ 4 := by
  by_cases h : E.point (x+x) = 0
  · by_cases hx : E.point x = 0
    · rw [E.ratio_period hx,phase_self,phase_self,map_one,div_one,mul_one,←sq,
        show 4 = 2*2 from rfl,pow_mul,E.ratio_sq hx,one_pow]
    have h2 : pr (E.second x) ≠ 0 := by simp [pr_second,hx]
    rw [E.eps_ratio h,div_eq_iff (eps_ne _),map_add,map_add]
    have e : pr (E.first x) + pr (E.first x) = 0 := (E.point.map_add ..).symm.trans h
    rw [E.T.eps_double hx e,E.T.eps_double h2 (by rw [←match_eq,←map_add,e,map_zero])]
    simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,sigma_ratio,E.fits.A,map_intCast]
    rw [←match_eq,auto_x]
    ring
  · apply mul_right_cancel₀ (show E.T.sigma (E.second (x+x)) ≠ 0 by
      rw [Ne,Theta.sigma_eq_zero,pr_second]; simpa only [map_eq_zero_iff _ (E.auto g).injective])
    rw [←sigma_ratio,map_add,map_add,Theta.sigma_double,Theta.sigma_double,
      map_mul,map_mul,map_pow,map_neg,map_ofNat,sigma_ratio,←match_eq,auto_y]
    ring

lemma ratio_parallelogram (x y : E.Match g) :
    E.ratio (x+y) * E.ratio (x-y) = E.ratio x ^ 2 * E.ratio y ^ 2 := by
  have eqcase (u v : E.Match g) (he : E.point (u-v) = 0) :
      E.ratio (u+v) * E.ratio (u-v) = E.ratio u ^ 2 * E.ratio v ^ 2 := by
    generalize hv : u-v = l at he
    obtain rfl : u = v+l := by rw [←hv]; abel
    rw [add_right_comm,E.ratio_period he (v+v),E.ratio_period he v,ratio_double,
      map_add,map_add,phase.add_right,phase.add_right,map_mul]
    ring
  by_cases h : E.point (x-y) = 0
  · exact eqcase _ _ h
  by_cases h' : E.point (x+y) = 0
  · rw [mul_comm]
    simpa [←sub_eq_add_neg] using eqcase x (-y) (by rwa [sub_neg_eq_add])
  have ne {z : E.Match g} (h : E.point z ≠ 0) : E.T.sigma (E.second z) ≠ 0 := by
    rw [Ne,Theta.sigma_eq_zero,pr_second,map_eq_zero_iff _ (E.auto g).injective]; exact h
  apply mul_right_cancel₀ (mul_ne_zero (ne h') (ne h))
  rw [mul_mul_mul_comm,←sigma_ratio,←sigma_ratio,←map_mul,map_add,map_sub,map_add,map_sub,
    Theta.add_sigma,Theta.add_sigma,map_sub,map_mul,map_mul,map_pow,map_pow,
    sigma_ratio,sigma_ratio,X_ratio,X_ratio]
  ring

def cross (x y : E.Match g) : ℂ := E.ratio (x+y) / (E.ratio x * E.ratio y)

lemma cross_symm (x y : E.Match g) : E.cross x y = E.cross y x := by
  rw [cross,cross,add_comm,mul_comm]

@[simp] lemma cross_ne (x y : E.Match g) : E.cross x y ≠ 0 := by simp [cross]

@[simp] lemma cross_zero (x : E.Match g) : E.cross x 0 = 1 := by simp [cross]

private lemma cross_mid (x y z : E.Match g) :
    E.cross x (y+z) * E.cross x (y-z) = E.cross x y ^ 2 := by
  unfold cross
  rw [div_mul_div_comm,←add_assoc,←add_sub_assoc,E.ratio_parallelogram,
    mul_mul_mul_comm (E.ratio x) _ (E.ratio x) _,E.ratio_parallelogram y z]
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.nat_pow (Monomial.atom (E.ratio (x + y))) 2) (Monomial.nat_pow (Monomial.atom (E.ratio z)) 2)) (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio x))) (Monomial.mul (Monomial.nat_pow (Monomial.atom (E.ratio y)) 2) (Monomial.nat_pow (Monomial.atom (E.ratio z)) 2)))) (Monomial.nat_pow (Monomial.div (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y)))) 2))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

private lemma cross_twice (x y : E.Match g) : E.cross x (y+y) = E.cross x y ^ 2 := by
  rw [←E.cross_mid x y y,sub_self,cross_zero,mul_one]

private lemma cross_add_twice (x y z : E.Match g) :
    E.cross x (y+(z+z)) = E.cross x y * E.cross x (z+z) := by
  apply mul_right_cancel₀ (E.cross_ne x y)
  rw [←add_assoc]
  conv => lhs; rhs; rw [←add_sub_cancel_right y z]
  rw [cross_mid,←E.cross_mid _ _ (y-z),
    show y+z+(y-z) = y+y by abel, show y+z-(y-z) = z+z by abel,cross_twice]
  ring

lemma cross_period (x : E.Match g) {l} (hl : E.point l = 0) :
    E.cross x l = g (phase (E.first l) (E.first x)) / phase (E.second l) (E.second x) := by
  rw [cross,E.ratio_period hl]
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio l))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x))))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio l)))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

private lemma cross_add_period (x y : E.Match g) {l} (hl : E.point l = 0) :
    E.cross x (y+l) = E.cross x y * E.cross x l := by
  rw [E.cross_period x hl,cross,cross,←add_assoc,E.ratio_period hl,E.ratio_period hl y,
    map_add,map_add,phase.add_right,phase.add_right,map_mul]
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio (x + y))) (Monomial.atom (E.ratio l))) (Monomial.div (Monomial.mul (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (g (phase (E.first l) (E.first y))))) (Monomial.mul (Monomial.atom (phase (E.second l) (E.second x))) (Monomial.atom (phase (E.second l) (E.second y)))))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio y)) (Monomial.atom (E.ratio l))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first y)))) (Monomial.atom (phase (E.second l) (E.second y))))))) (Monomial.mul (Monomial.div (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y)))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

def transport (g : ℂ ≃+* ℂ) (x : Z) : E.Match g :=
  ⟨(x, (E.auto g (pr x)).up), (pr_up _).symm⟩

@[simp] lemma first_transport (x) : E.first (E.transport g x) = x := rfl

lemma cross_add (x y z : E.Match g) : E.cross x (y+z) = E.cross x y * E.cross x z := by
  let u := E.transport g (Z.frac 2 (E.first z))
  have hu : E.point (z-(u+u)) = 0 := by
    rw [←pr_first,map_sub,map_add]
    simp [u, ←two_nsmul]
  have e : z = (u+u)+(z-(u+u)) := by abel
  rw [e,←add_assoc,E.cross_add_period _ _ hu,E.cross_add_period _ _ hu,cross_add_twice,
    mul_assoc]


def polar (g : ℂ ≃+* ℂ) : Bichar (E.Match g) ℂ where
  toFun := E.cross
  nz := E.cross_ne
  right := E.cross_add
  left x y z := by rw [cross_symm,cross_add,E.cross_symm x,E.cross_symm y]

lemma ratio_add (x y : E.Match g) :
    E.ratio (x+y) = E.ratio x * E.ratio y * E.polar g x y := by
  change _ = _ * E.cross x y
  unfold cross; ((apply (Monomial.prove (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y))) (Monomial.div (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma polar_self (x : E.Match g) : E.polar g x x = E.ratio x ^ 2 := by
  change E.cross _ _ = _
  rw [cross,ratio_double]
  ((apply (Monomial.prove (Monomial.div (Monomial.nat_pow (Monomial.atom (E.ratio x)) 4) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio x)))) (Monomial.nat_pow (Monomial.atom (E.ratio x)) 2))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma ratio_nsmul (n : ℕ) (x : E.Match g) : E.ratio (n • x) = E.ratio x ^ (n^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,ratio_add,ih,Bichar.nsmul_left,polar_self]
    ring

lemma phase_natural {n : ℕ} (x y : E.Match g)
    (hx : E.point (n • x) = 0) (hy : E.point (n • y) = 0) :
    g (phase (E.first x) (E.first y) ^ (n*2)) = phase (E.second x) (E.second y) ^ (n*2) := by
  have h : E.cross y (n • x) = E.cross x (n • y) := by
    rw [cross_symm]
    change E.polar g _ _ = E.polar g _ _
    rw [Bichar.nsmul_left,Bichar.nsmul_right]
  rw [E.cross_period y hx,E.cross_period x hy] at h

  simp only [map_nsmul,phase.nsmul_left] at h
  rw [phase_swap (E.first y),phase_swap (E.second y),inv_pow,inv_pow,map_inv₀,inv_div_inv,
    div_eq_div_iff (by simp) (by simp)] at h
  rw [pow_mul,pow_mul,map_pow,sq,sq]
  exact h

lemma chi_natural {n : ℕ} {x y x' y' : Grid n}
    (hx : E.auto g x = (x' : Pt)) (hy : E.auto g y = (y' : Pt)) :
    g (Grid.chi n x y) = Grid.chi n x' y' := by
  let a : E.Match g := ⟨(y.up,y'.up), by
    change E.auto g (pr y.up) = pr y'.up; simpa⟩
  let b : E.Match g := ⟨(x.up,x'.up), by
    change E.auto g (pr x.up) = pr x'.up; simpa⟩
  rw [Grid.chi_def,Grid.chi_def]
  refine E.phase_natural (n := n) a b ?_ ?_
  · rw [map_nsmul]
    change n • pr y.up = 0
    rw [Grid.pr_up,Grid.val_killed]
  · rw [map_nsmul]
    change n • pr x.up = 0
    rw [Grid.pr_up,Grid.val_killed]

end Model
end OAI.NumberTheory.RankCircuits.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Tate -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}

namespace LoomWork
open OAI.NumberTheory.RankCircuits.EC (Grid)

variable {n : ℕ} [NeZero n]

private lemma pair_nat (a b : ℕ) :
    (Grid.ofPair ((a : ZMod n), b) : EC.Pt) =
      EC.pr (EC.Z.mk ((a:ℝ)/n) ((b:ℝ)/n)) := by
  simpa using! Grid.pair_intCast (n := n) a b

private lemma hz : (arch (zeta n)) ^ n = 1 := by
  rw [← map_pow,(primitive_zeta (NeZero.ne n)).pow_eq_one,map_one]

private lemma pair_chi (a b c d : ZMod n) :
    Grid.chi n (Grid.ofPair (c,d)) (Grid.ofPair (a,b)) =
      arch (zeta n) ^ (a*d-b*c).val := by
  have sur (x : ZMod n) : ∃ i : ℕ, (i : ZMod n) = x := ⟨_, ZMod.natCast_zmod_val _⟩
  obtain ⟨a,rfl⟩ := sur a
  obtain ⟨b,rfl⟩ := sur b
  obtain ⟨c,rfl⟩ := sur c
  obtain ⟨d,rfl⟩ := sur d
  have bb (i j : ℕ) :
      EC.bar (EC.Z.mk ((i:ℝ)/n) ((j:ℝ)/n)) = EC.Z.mk ((i:ℝ)/n) ((j:ℝ)/n) := by
    apply EC.bar_grid (NeZero.ne n)
    rw [← pair_nat]
    exact (Grid.ofPair ((i : ZMod n), j)).prop
  rw [Grid.chi_eq (pair_nat c d).symm (pair_nat a b).symm, EC.phase_def,
    bb,bb,EC.Z.area, EC.Z.u_mk,EC.Z.u_mk,EC.Z.v_mk,EC.Z.v_mk]
  rw [← Nat.cast_mul, ← Nat.cast_mul, sub_eq_add_neg ((a*d : ℕ) : ZMod n),
    root_add hz, root_neg hz, root_nat hz, root_nat hz, arch_zeta]
  simp only [EC.turn,AddChar.coe_mk,← Complex.exp_nat_mul]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  apply congrArg Complex.exp
  have : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp
  ring

variable (p : Nat.Primes)

def cell (k : ℕ) : Lane p →+ Grid (p.val^k) where
  toFun v := Grid.ofPair (mask p k v 0, mask p k v 1)
  map_zero' := by rw [map_zero]; exact map_zero (Grid.ofPair (n := p.val^k))
  map_add' v w := by rw [map_add, ← map_add Grid.ofPair]; rfl

lemma cell_chi (k : ℕ) (v w : Lane p) :
    Grid.chi _ (cell p k w) (cell p k v) =
      arch (zeta (p.val^k)) ^ (Auto.residue p k (v 0 * w 1 - v 1 * w 0)).val := by
  rw [map_sub,map_mul,map_mul]
  exact pair_chi _ _ _ _

lemma cell_surjective (k : ℕ) : Function.Surjective (cell p k) := by
  intro P
  obtain ⟨⟨a,b⟩, rfl⟩ := Grid.ofPair.surjective P
  obtain ⟨v,hv⟩ := mask_surjective p k ![a,b]
  refine ⟨v,?_⟩
  change Grid.ofPair (mask p k v 0, mask p k v 1) = _
  rw [hv]; rfl

lemma cell_compat (k : ℕ) (v : Lane p) :
    (cell p k v : EC.Pt) = p.val • (cell p (k+1) v : EC.Pt) := by
  let f (i : Fin 2) := (mask p (k+1) v i).val
  have e {j} (hj : j ≤ k+1) (i) : mask p j v i = f i := by
    let s := ZMod.castHom (pow_dvd_pow p.val hj) (ZMod (p.val^j))
    have h : mask p (k+1) v i = f i := (ZMod.natCast_zmod_val _).symm
    calc mask p j v i
        = s (mask p (k+1) v i) := (Auto.castHom_residue p hj (v i)).symm
      _ = _ := (congrArg s h).trans (map_natCast ..)
  have E {j} (hj : j ≤ k+1) :
      cell p j v = Grid.ofPair (f 0, f 1) := by
    rw [← e hj, ← e hj]; rfl
  rw [E (Nat.le_succ k),E le_rfl,pair_nat,pair_nat,← map_nsmul]
  apply congrArg EC.pr
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  apply EC.Z.ext <;> simp [pow_succ] <;> field_simp

def torus : Mesh p EC.Pt where
  node k := (EC.grid _).subtype.comp (cell p k)
  compat := cell_compat p
  kernel k v := by
    rw [← mask_eq_zero]
    change (Grid.ofPair (mask p k v 0, mask p k v 1) : EC.Pt) = (↑(0 : Grid (p.val^k))) ↔ _
    rw [Subtype.val_injective.eq_iff,map_eq_zero_iff _ Grid.ofPair.injective]
    constructor
    · intro h
      funext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro h; rw [h]; rfl
  full k P hp := by
    obtain ⟨v,hv⟩ := cell_surjective p k ⟨P,hp⟩
    exact ⟨v,congrArg Subtype.val hv⟩

variable (M : EC.Model)

lemma det (g : Gal(ℂ/ℚ)) (A : Mat ℤ_[p])
    (ha : ∀ k v, M.auto g.toRingEquiv ((torus p).node k v) = (torus p).node k (A *ᵥ v)) :
    A.det = (cycl p (resC g) : ℤ_[p]) := by
  refine (cycl_ext p _ _ fun k => ?_).symm
  change ∀ k v, M.auto g.toRingEquiv (cell p k v) = ↑(cell p k (A *ᵥ v)) at ha
  have e := M.chi_natural (ha k (Pi.single 1 1)) (ha k (Pi.single 0 1))
  rw [cell_chi,cell_chi,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at e
  rw [Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0),
      zero_mul, sub_zero, mul_one, map_one, root_one hz] at e
  rw [show A.det = A 0 0 * A 1 1 - A 1 0 * A 0 1 by rw [Matrix.det_fin_two]; ring]
  apply arch.injective
  rw [arch_resC,map_pow]
  exact e

lemma tate_berth [Geometry] [E.IsElliptic] (b : Berth M.T (spread E ℂ)) :
    ∃ V : GRep p, Realizes E V := by
  have hw (g : Gal(ℂ/ℚ)) (P) :
      b.equiv (M.auto g.toRingEquiv P) = Pt.act (g : ℂ →+* ℂ) (b.equiv P) := by
    apply Pt.ext <;> simp [b.x_equiv,b.y_equiv]
  obtain ⟨r,hr⟩ := Mesh.pull (Geometry.fibrous (spread E QB)) (Geometry.fibrous (spread E ℂ))
    (Pt.act arch) (Pt.act_injective arch) ((torus p).transport b.equiv)
  change ∀ k v, Pt.act arch (r.node k v) = b.equiv ((torus p).node k v) at hr
  obtain ⟨ρ,hc,ha⟩ := r.galois
  refine ⟨⟨ρ,hc,?_⟩,⟨r,ha⟩⟩
  intro g
  obtain ⟨g,rfl⟩ := surjective_resC g
  refine det p M g _ (fun k v => ?_)
  apply b.equiv.injective
  rw [hw, ← hr, ← hr, ← ha]
  apply Pt.ext <;> simp [arch_resC]

end LoomWork

open WeierstrassCurve in

theorem tate [Geometry] (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∃ V : GRep p, Realizes E V := by
  obtain ⟨W,⟨h1,h2,h3,hd⟩,c,hc⟩ := HW.exists_short E
  have hdisc : 4*W.a₄^3 + 27*W.a₆^2 ≠ 0 := by
    intro h
    apply hd
    rw [Δ,b₂,b₄,b₆,h1,h2,h3]
    linear_combination -16*h
  obtain ⟨T,hT⟩ := EC.exists_fits hdisc
  have b : Berth T (spread (c • E) ℂ) := by
    rw [hc]
    constructor <;> simp [spread,hT.A,hT.B,h1,h2,h3]
  obtain ⟨V,hV⟩ := LoomWork.tate_berth p hT.model b
  exact ⟨V,hV.change c⁻¹ (inv_smul_smul ..)⟩

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Based -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}

namespace Mesh
variable (m : Mesh p G)

private lemma change_basis (b : Leaf p →+ G) (hb : Function.Injective b) :
    ∃ B : Mat (ZMod p), IsUnit B ∧ ∀ x, m.residue (B *ᵥ x) = b x := by
  have hk (x : Leaf p) : p.val • x = 0 := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
    rfl
  choose y hy using fun x => m.residue_full (b x) (by rw [← map_nsmul,hk,map_zero])
  let f : Leaf p →+ Leaf p :=
    ⟨⟨y,m.residue_injective (by rw [hy,map_zero,map_zero])⟩,
      fun x z => m.residue_injective (by rw [hy,map_add,map_add,hy,hy])⟩
  let B := LinearMap.toMatrix' (f.toZModLinearMap p)
  have hB (x) : m.residue (B *ᵥ x) = b x := by
    rw [LinearMap.toMatrix'_mulVec]
    exact hy x
  refine ⟨B, Matrix.mulVec_injective_iff_isUnit.mp (fun x z hx => hb ?_), hB⟩
  rw [← hB, ← hB, hx]

open Matrix in
def turn (A : (Mat ℤ_[p])ˣ) : Mesh p G where
  node k := (m.node k).comp ((toLin' A.val).toAddMonoidHom)
  compat k v := m.compat k _
  kernel k v := by
    change m.node k (A.val *ᵥ v) = 0 ↔ _
    rw [m.kernel]
    constructor
    · rintro ⟨w,hw⟩
      use (A⁻¹).val *ᵥ w
      rw [← mulVec_smul, ← hw, mulVec_mulVec, Units.inv_mul, one_mulVec]
    · rintro ⟨w,rfl⟩
      exact ⟨_,mulVec_smul ..⟩
  full k P hp := by
    obtain ⟨v,rfl⟩ := m.full k P hp
    use (A⁻¹).val *ᵥ v
    change m.node k (A.val *ᵥ _) = m.node k v
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

lemma turn_basis (b : Leaf p →+ G) (hb : Function.Injective b) :
    ∃ A : (Mat ℤ_[p])ˣ, (m.turn A).residue = b := by
  obtain ⟨B,hu,hB⟩ := m.change_basis b hb
  have lift : ∃ A : Mat ℤ_[p], PadicInt.toZMod.mapMatrix A = B := by
    use Matrix.of (fun i j => (B i j).val)
    ext i j
    exact (map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val _)
  obtain ⟨A,rfl⟩ := lift
  have ua : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Auto.padic_isUnit,RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨A,rfl⟩ := ua
  refine ⟨A,DFunLike.ext _ _ fun x => ?_⟩
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [residue_flush,← hB]
  change m.node 1 (A.val *ᵥ v) = _
  rw [← m.residue_flush]
  exact congrArg m.residue (funext fun i => PadicInt.toZMod.map_mulVec _ _ i)

end Mesh

theorem based [Geometry] [E.IsElliptic]
    (b : Leaf p →+ Pt (spread E QB)) (hb : Function.Injective b) :
    ∃ (V : GRep p) (r : Realization E V), r.residue = b := by
  obtain ⟨V,⟨r⟩⟩ := tate E p
  obtain ⟨A,rfl⟩ := r.turn_basis b hb
  obtain ⟨ρ,hc,ha⟩ := (r.turn A).galois
  refine ⟨⟨ρ,hc,fun g => ?_⟩, ⟨_,ha⟩,rfl⟩
  have cr : V.rho g * A.val = A.val * ρ g := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine r.detect (fun k => ?_)
    rw [← r.action]
    exact ha g k _
  have ed := congrArg Matrix.det cr
  rw [Matrix.det_mul,Matrix.det_mul,V.det,mul_comm _ (A.val.det)] at ed
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero ed.symm

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.LedgeProof -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

namespace Buoy
variable (b : Buoy W V)
include b

lemma good [(shoal W).IsElliptic] : V.Ur q ∧ V.trFr q = echo (shoal W) := by
  have := (sea W).elliptic
  constructor
  · exact all_fixed_iff.mp (fun v => b.fixed (fun k => (sea W).exists_spec _))
  exact b.probe.good_trace b.toMesh (sea W).reduce
    (fun k v h => (sea W).reduce_inj (b.ink k) (b.kill ..) (smul_zero _) (by rw [h,map_zero]))
    (fun k v => by
      rw [fro,← b.action]
      exact ((sea W).spec_reduce _).unique (spec_frob ((sea W).spec_reduce _)))

lemma matches_here [(gulf W).IsElliptic] (ht : Tight W)
    (A : Classic.Atlas) (hs : Shape W (A.good q) (A.trace q)) : A.Here q V := by
  rcases hs with ⟨he,hg,ha⟩ | ⟨hh,hc,hg,ha⟩ | ⟨hf,hg,ha⟩
  · obtain ⟨hu,h⟩ := b.good
    exact ⟨iff_of_true hg hu,fun _ => by rw [ha,h], iff_of_true hu.hasInv (.inl hg),
      fun hn => (hn hg).elim⟩
  · obtain ⟨hu,hv,h⟩ := b.multiplicative hh hc
    have hn : A.trace q ≠ 0 := by rw [ha,pitch]; split <;> decide
    exact ⟨iff_of_false hg hu, fun e => (hg e).elim, iff_of_true hv (.inr hn),
      fun _ _ => by rw [ha,h]⟩
  · have hv := b.additive hf ht
    exact ⟨iff_of_false hg (fun hu => hv hu.hasInv), fun e => (hg e).elim,
      iff_of_false hv (not_or.mpr ⟨hg, fun h => h ha⟩), fun _ h => (h ha).elim⟩

end Buoy


theorem ledge : Ledge := by
  let := geometry
  refine ⟨tate,based,?_⟩
  intro E hE
  obtain ⟨A,hA,hpoly⟩ := Pier.exists_atlas E
  refine ⟨A,?_,hpoly⟩
  intro p hp V hv q hq
  obtain ⟨W,hh,ht,hs⟩ := hA q
  have := hh.gulf_elliptic
  obtain ⟨b⟩ := hv.buoy hh hp hq
  exact b.matches_here ht A hs

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Place -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]


abbrev V := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {K}

namespace V
variable (v : V K)

def e : ℕ := v.asIdeal.ramificationIdx ℤ
def f : ℕ := v.asIdeal.inertiaDeg ℤ

lemma e_pos : 0 < v.e := Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := Ideal.inertiaDeg_pos ..


def p : Nat.Primes :=
  ⟨(v.asIdeal.under ℤ).absNorm,
   (Int.prime_absNorm _).mpr (by
     have h : (v.asIdeal.under ℤ).IsMaximal := inferInstance
     exact (Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime)⟩

lemma under_eq : v.asIdeal.under ℤ = Ideal.span {(v.p.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

lemma p_eq_of_under_eq {p : Nat.Primes}
    (h : v.asIdeal.under ℤ = Ideal.span {(p.val : ℤ)}) : v.p = p := by
  apply Subtype.ext
  unfold V.p
  simp [h]

lemma mem_asIdeal_natCast (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.p.val ∣ n := by
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, ← v.under_eq]
  simp [Ideal.under]

def q : ℕ := v.asIdeal.absNorm

lemma q_eq : v.q = v.p.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma one_lt_q : 1 < v.q := v.q_eq.symm ▸ one_lt_pow₀ v.p.prop.one_lt v.f_pos.ne'
lemma q_pos : 0 < v.q := lt_trans zero_lt_one v.one_lt_q

end V

abbrev D (K : Type) [Field K] := V K →₀ ℤ

abbrev FI (K : Type) [Field K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ

namespace FI
open FractionalIdeal

def fac (I : FI K) : D K := Finsupp.ofSupportFinite (fun v ↦ count K v I.val) (finite_factors I.val)

lemma fac_apply (I : FI K) (v : V K) : I.fac v = count K v I.val := rfl

@[simp] lemma fac_one : fac (1 : FI K) = 0 := Finsupp.ext fun _ ↦ count_one ..
lemma fac_mul (I J : FI K) : (I * J : FI K).fac = I.fac + J.fac :=
  Finsupp.ext fun v ↦ count_mul K v I.ne_zero J.ne_zero

lemma fac_inj : Function.Injective (fac (K := K)) := by
  intro I J h
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  simp only [← fac_apply, h]

lemma fac_anti {I J : FI K} (h : I ≤ J) : J.fac ≤ I.fac :=
  fun v ↦ count_mono K v I.ne_zero h

end FI

namespace V

variable (v : V K)

def atom : D K := Finsupp.single v 1

omit [NumberField K] in
lemma atom_apply (w : V K) : v.atom w = if v = w then 1 else 0 := Finsupp.single_apply

omit [NumberField K] in
lemma atom_nn : 0 ≤ v.atom := Finsupp.single_nonneg.mpr zero_le_one

def atomFI : FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

lemma atomFI_fac : v.atomFI.fac = v.atom := by
  ext w
  rw [atom_apply]
  exact FractionalIdeal.count_maximal K w v

lemma atomFI_le : v.atomFI ≤ 1 := FractionalIdeal.coeIdeal_le_one

end V

namespace D
section
omit [NumberField K]

lemma atom_z (v : V K) (z : ℤ) : z • v.atom = Finsupp.single v z := by
  rw [V.atom, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma span_ind {motive : D K → Prop} (J : D K) (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (neg : ∀ I, motive I → motive (-I))
    (atom : ∀ v ∈ J.support, motive v.atom) : motive J := by
  conv => arg 1; rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z]
  induction J v using Int.induction_on with
  | zero => simpa using zero
  | succ _ ih => rw [add_smul, one_smul]; exact add _ _ ih (atom _ hv)
  | pred _ ih =>
    rw [sub_eq_add_neg, add_smul, neg_one_smul]
    exact add _ _ ih (neg _ (atom _ hv))

lemma induction {motive : D K → Prop} (J : D K) (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (neg : ∀ I, motive I → motive (-I))
    (atom : ∀ v : V K, motive v.atom) : motive J :=
  span_ind J zero add neg (fun v _ ↦ atom v)

lemma pos_ind {motive : D K → Prop} {J : D K} (h : 0 ≤ J)
    (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (atom : ∀ v ∈ J.support, motive v.atom) : motive J := by
  conv => arg 1; rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z, ← Int.toNat_of_nonneg (h v), natCast_zsmul]
  induction (J v).toNat with
  | zero => simpa using zero
  | succ _ ih => rw [succ_nsmul]; exact add _ _ ih (atom _ hv)
end
end D

lemma FI.fac_inv (I : FI K) : fac I⁻¹ = -I.fac := by
  rw [eq_neg_iff_add_eq_zero, ← fac_mul, inv_mul_cancel, fac_one]

lemma FI.surj : Function.Surjective (fac (K := K)) := by
  intro J
  induction J using D.induction with
  | zero => exact ⟨1, fac_one⟩
  | add _ _ hi hj =>
    obtain ⟨I,rfl⟩ := hi
    obtain ⟨J,rfl⟩ := hj
    exact ⟨_, fac_mul I J⟩
  | neg _ hi =>
    obtain ⟨I,rfl⟩ := hi
    exact ⟨_, fac_inv I⟩
  | atom v => exact ⟨_, v.atomFI_fac⟩

namespace D

def fi (J : D K) : FI K := (FI.surj J).choose

@[simp] lemma fac_fi (J : D K) : J.fi.fac = J := (FI.surj J).choose_spec
@[simp] lemma fi_fac (I : FI K) : I.fac.fi = I := FI.fac_inj (fac_fi _)

@[simp] lemma fi_zero : (0 : D K).fi = 1 := FI.fac_inj (by simp)
lemma fi_add (I J : D K) : fi (I + J) = fi I * fi J := FI.fac_inj (by simp [FI.fac_mul])
lemma fi_neg (I : D K) : fi (-I) = I.fi⁻¹ := FI.fac_inj (by simp [FI.fac_inv])
lemma fi_sub (I J : D K) : fi (I-J) = fi I / fi J := by
  rw [sub_eq_add_neg,fi_add,fi_neg,div_eq_mul_inv]

lemma fi_atom (v : V K) : v.atom.fi = v.atomFI := FI.fac_inj (by simp [v.atomFI_fac])

local instance : MulLeftMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul hx (h hy)⟩
local instance : MulRightMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul (h hx) hy⟩

lemma fi_int {I : D K} (h : 0 ≤ I) : I.fi ≤ 1 :=
  pos_ind (motive := fun J ↦ J.fi ≤ 1) h (by simp)
    (by intros; rw [fi_add]; exact mul_le_one' (by assumption) (by assumption))
    (fun v _ ↦ by rw [fi_atom]; exact v.atomFI_le)

@[simp] lemma fi_le {I J : D K} : I.fi ≤ J.fi ↔ J ≤ I := by
  refine ⟨fun h ↦ by simpa using FI.fac_anti h, fun h ↦ ?_⟩
  have := fi_int (sub_nonneg.mpr h)
  rwa [fi_sub, div_le_one'] at this


def lat (J : D K) : AddSubgroup K := (J.fi.val : Submodule (𝓞 K) K).toAddSubgroup

@[simp] lemma lat_le {I J : D K} : I.lat ≤ J.lat ↔ J ≤ I := fi_le
end D


def FI.principal : Kˣ →* FI K where
  toFun x := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one' := Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _ := Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm


def divisor (x : K) : D K := if h : x = 0 then 0 else (FI.principal (Units.mk0 x h)).fac

@[simp] lemma divisor_zero : divisor (0 : K) = 0 := dite_eq_left rfl

lemma fi_divisor (x : Kˣ) : (divisor (x : K)).fi = FI.principal x := by
  rw [divisor, dite_eq_right x.ne_zero, D.fi_fac]
  exact congrArg _ (Units.ext rfl)

@[simp] lemma divisor_one : divisor (1 : K) = 0 := by
  simpa using congrArg FI.fac (fi_divisor (1 : Kˣ))

lemma divisor_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x*y) = divisor x + divisor y := by
  simp [divisor,hx,hy,Units.mk0_mul,FI.fac_mul]

lemma lat_iff {I : D K} {x : K} (hx : x ≠ 0) :
    x ∈ I.lat ↔ I ≤ divisor x := by
  rw [← D.fi_le, divisor, dite_eq_right hx, D.fi_fac]
  exact FractionalIdeal.spanSingleton_le_iff_mem.symm

lemma lat_zero {x : K} : x ∈ (0 : D K).lat ↔ ∃ y : 𝓞 K, (y : K) = x := by
  unfold D.lat
  rw [D.fi_zero]
  exact FractionalIdeal.mem_one_iff (𝓞 K)⁰

lemma divisor_int (x : 𝓞 K) : 0 ≤ divisor (x : K) := by
  by_cases h : (x : K) = 0
  · simp [h]
  exact (lat_iff h).mp (lat_zero.mpr ⟨x,rfl⟩)

namespace V

variable (v : V K)

def ord (x : K) : ℤ := divisor x v

lemma ord_count {x : K} (hx : x ≠ 0) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton _ x) := by
  rw [ord, divisor, dite_eq_right hx]
  rfl

omit [NumberField K] in
lemma atom_le {I : D K} (h : 0 ≤ I) : v.atom ≤ I ↔ 1 ≤ I v := by
  refine ⟨fun h ↦ by simpa [atom_apply] using h v, fun h' w ↦ ?_⟩
  rw [atom_apply]
  split
  · subst w; exact h'
  · exact h w

lemma mem_iff {x : 𝓞 K} (hx : (x : K) ≠ 0) :
    x ∈ v.asIdeal ↔ 0 < v.ord x := by
  have : (x : K) ∈ v.atom.lat ↔ x ∈ v.asIdeal := by
    unfold D.lat
    rw [D.fi_atom]
    refine (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰ (I := v.asIdeal)).trans
      ⟨?_, fun h ↦ ⟨x,h,rfl⟩⟩
    rintro ⟨y, hy, e⟩
    rwa [← Subtype.ext e]
  rw [← this, lat_iff hx, ord, Int.lt_iff_add_one_le, zero_add]
  exact v.atom_le (divisor_int x)

lemma ord_p_pos : 0 < v.ord v.p.val := by
  have ne : (v.p.val : K) ≠ 0 := Nat.cast_ne_zero.mpr v.p.prop.ne_zero
  simpa using (v.mem_iff (x := v.p.val) (by simpa using ne)).mp
    ((mem_asIdeal_natCast _ _).mpr dvd_rfl)

end V

def above (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Finset (V K) :=
  (divisor (p.val : K)).support.filter (fun v ↦ v.p = p)

@[simp] lemma mem_above {p : Nat.Primes} {v : V K} : v ∈ above K p ↔ v.p = p := by
  simp only [above, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  rintro rfl
  exact v.ord_p_pos.ne'

def overP (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) : Finset (V K) :=
  S.biUnion (above K)

@[simp] lemma mem_over {S : Finset Nat.Primes} {v : V K} : v ∈ overP K S ↔ v.p ∈ S := by
  simp [overP]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North
open scoped Topology




def Emb (K : Type) [Field K] := K →+* QB

namespace Emb

variable {K L M : Type} [Field K] [Field L] [Field M]

instance : FunLike (Emb K) K QB := inferInstanceAs (FunLike (K →+* QB) K QB)
instance : RingHomClass (Emb K) K QB := inferInstanceAs (RingHomClass (K →+* QB) K QB)


def hom (a : Emb K) : K →+* QB := a

@[simp] lemma hom_apply (a : Emb K) (x : K) : a.hom x = a x := rfl
lemma injective (a : Emb K) : Function.Injective a := a.hom.injective

lemma ext {a b : Emb K} (h : ∀ x, a x = b x) : a = b := DFunLike.ext _ _ h

def comp (a : Emb L) (f : K →+* L) : Emb K := a.hom.comp f

@[simp] lemma comp_apply (a : Emb L) (f : K →+* L) (x : K) : a.comp f x = a (f x) := rfl

instance : MulAction GQ (Emb K) where
  smul g a := g.toAlgHom.toRingHom.comp a.hom
  one_smul _ := ext fun _ ↦ rfl
  mul_smul _ _ _ := ext fun _ ↦ rfl

@[simp] lemma smul_apply (g : GQ) (a : Emb K) (x : K) : (g • a) x = g (a x) := rfl

lemma smul_comp (g : GQ) (a : Emb L) (f : K →+* L) :
    (g • a).comp f = g • a.comp f := rfl

def alg [CharZero K] : Emb K ≃ (K →ₐ[ℚ] QB) := RingHom.equivRatAlgHom K QB
@[simp] lemma alg_apply [CharZero K] (a : Emb K) (x : K) : alg a x = a x := rfl

variable [NumberField K]

instance : Fintype (Emb K) := Fintype.ofEquiv _ alg.symm

lemma card (K : Type) [Field K] [NumberField K] :
    Fintype.card (Emb K) = Module.finrank ℚ K :=
  (Fintype.card_congr alg).trans (AlgHom.card ..)

instance : Nonempty (Emb K) := Fintype.card_pos_iff.mp (by rw [card]; exact Module.finrank_pos)

lemma trans (a b : Emb K) : ∃ g : GQ, g • a = b := by
  let := a.hom.toAlgebra
  exact ⟨AlgEquiv.ofBijective ((alg b).liftNormal QB) (AlgHom.normal_bijective ℚ QB QB _),
    ext ((alg b).liftNormal_commutes QB)⟩

lemma extend [NumberField L] (a : Emb K) (f : K →+* L) : ∃ b : Emb L, b.comp f = a := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Emb L))
  obtain ⟨g,h⟩ := trans (b.comp f) a
  exact ⟨g • b,h⟩

lemma generator (K : Type) [Field K] [NumberField K] :
    ∃ x : K, Function.Injective (fun a : Emb K ↦ a x) := by
  obtain ⟨x,h⟩ := Field.exists_primitive_element ℚ K
  exact ⟨x,fun {a b} e ↦ alg.injective
    ((Field.primitive_element_iff_algHom_eq_of_eval ℚ QB
      (fun _ ↦ IsAlgClosed.splits _) x (alg a)).mp h (alg b) e)⟩

lemma eventually_smul (a : Emb K) (g : GQ) : ∀ᶠ h in 𝓝 g, h • a = g • a := by
  obtain ⟨x,h⟩ := generator K
  exact (eventually_eval ℚ g (a x)).mono (fun _ e ↦ h e)

end Emb

structure IsPlaceMap {K : Type} [Field K] [NumberField K] (p : Nat.Primes)
    (v : Emb K → V K) : Prop where
  prime : ∀ a, (v a).p = p
  norm_pow : ∀ a : Emb K, ∀ x : K, x ≠ 0 →
    ‖via p (a x)‖ ^ (v a).e = (p.val : ℝ) ^ (-(v a).ord x)
  fiber : ∀ a b, v a = v b ↔ ∃ g : GLoc p, loc p g • a = b
  count : ∀ w : V K, w.p = p → Set.ncard {a | v a = w} = w.e * w.f
  inertia_count : ∀ a, Set.ncard {b | ∃ g ∈ inertia p, loc p g • a = b} = (v a).e

class NFBridge : Prop where
  places (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∃ v : Emb K → V K, IsPlaceMap p v
  approx {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (a : Emb K)
    (y : QL p) : (∀ g : GLoc p, loc p g • a = a → g y = y) →
    ∀ ε : ℝ, 0 < ε → ∃ x : K, ‖via p (a x) - y‖ < ε
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Approx -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



variable {K : Type} [Field K] [NumberField K]

variable {x y : K}

lemma divisor_inv (x : K) : divisor x⁻¹ = -divisor x := by
  by_cases h : x = 0
  · simp [h]
  rw [eq_neg_iff_add_eq_zero, ← divisor_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, divisor_one]

lemma divisor_div (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x/y) = divisor x - divisor y := by
  rw [div_eq_mul_inv, divisor_mul hx (inv_ne_zero hy), divisor_inv, sub_eq_add_neg]

lemma divisor_pow (x : K) (n : ℕ) : divisor (x^n) = n • divisor x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ,divisor_mul (pow_ne_zero _ h) h,ih,succ_nsmul]

lemma divisor_zpow (x : K) (n : ℤ) : divisor (x^n) = n • divisor x := by
  cases n with
  | ofNat n => simp [divisor_pow]
  | negSucc n => simp [divisor_pow,divisor_inv]

@[simp] lemma divisor_neg (x : K) : divisor (-x) = divisor x := by
  ext v
  have h := congrArg (fun I : D K ↦ I v)
    (congrArg divisor (neg_sq x))
  simp only [divisor_pow, Finsupp.smul_apply] at h
  simpa [nsmul_eq_mul] using h

namespace V

def Halo (v : V K) (n : ℤ) (x : K) : Prop :=
  x ≠ 0 → n ≤ divisor x v

def At (v : V K) (n : ℤ) (x : K) : Prop :=
  x ≠ 0 ∧ divisor x v = n

variable {v : V K} {m n : ℤ}

@[simp] lemma zero_halo (v : V K) (n : ℤ) : v.Halo n 0 := fun ne ↦ (ne rfl).elim
lemma self_halo (v : V K) (x : K) : v.Halo (divisor x v) x := fun _ ↦ le_rfl

lemma Halo.mono (hx : v.Halo n x) (h : m ≤ n) : v.Halo m x := fun ne ↦ h.trans (hx ne)
lemma At.halo (hx : v.At n x) : v.Halo n x := hx.2 ▸ v.self_halo x

lemma lat {I : D K} : x ∈ I.lat ↔ ∀ v : V K, v.Halo (I v) x := by
  by_cases h : x = 0
  · simp [h]
  rw [lat_iff h]
  exact ⟨fun h v _ ↦ h v, fun hx v ↦ hx v h⟩

lemma Halo.add (hx : v.Halo n x) (hy : v.Halo n y) : v.Halo n (x+y) := by
        by_cases h : x = 0
        · simpa [h]
        by_cases h' : y = 0
        · simpa [h']
        have : x+y ∈ D.lat (divisor x ⊓ divisor y) :=
    /- -/ add_mem ((lat_iff h).mpr inf_le_left) ((lat_iff h').mpr inf_le_right)
        exact (lat.mp this v).mono (le_min (hx h) (hy h'))

lemma Halo.neg (hx : v.Halo n x) : v.Halo n (-x) := by simpa [Halo]
lemma Halo.sub (hx : v.Halo n x) (hy : v.Halo n y) : v.Halo n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Halo.mul (hx : v.Halo m x) (hy : v.Halo n y) : v.Halo (m+n) (x*y) := by
  intro h
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp h
  rw [divisor_mul nx ny]
  exact add_le_add (hx nx) (hy ny)

lemma At.mul (hx : v.At m x) (hy : v.At n y) : v.At (m+n) (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1, by rw [divisor_mul hx.1 hy.1,Finsupp.add_apply,hx.2,hy.2]⟩

lemma At.inv (hx : v.At m x) : v.At (-m) x⁻¹ :=
  ⟨inv_ne_zero hx.1, by rw [divisor_inv,Finsupp.neg_apply,hx.2]⟩

lemma At.div (hx : v.At m x) (hy : v.At n y) : v.At (m-n) (x/y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

lemma Halo.div (hx : v.Halo m x) (hy : v.At n y) : v.Halo (m-n) (x/y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.halo

lemma one_at (v : V K) : v.At 0 1 := ⟨one_ne_zero, by simp⟩

lemma Halo.at_iff (hx : v.Halo m x) : v.At m x ↔ ¬ v.Halo (m+1) x := by
  simp only [Halo, At, not_forall, not_le, Int.lt_add_one_iff, exists_prop]
  exact ⟨fun h ↦ ⟨h.1,h.2.le⟩, fun h ↦ ⟨h.1,h.2.antisymm (hx h.1)⟩⟩

lemma At.close (hx : v.At m x) (hy : v.Halo n (y-x)) (h : m < n) : v.At m y := by
  have : v.Halo m y := by simpa using (hy.mono h.le).add hx.halo
  rw [this.at_iff]
  refine fun h' ↦ hx.halo.at_iff.mp hx ?_
  simpa using h'.sub (hy.mono h)

lemma exists_at (v : V K) (m : ℤ) : ∃ x, v.At m x := by
  let i (n : ℤ) : D K := Finsupp.single v n
  have : ¬ (i m).lat ≤ (i (m+1)).lat := by
    rw [D.lat_le]
    intro h
    simpa [i] using h v
  obtain ⟨x,hx,ne⟩ := Set.not_subset.mp this
  have h := lat.mp hx
  have : v.Halo m x := by simpa [i] using h v
  refine ⟨x,this.at_iff.mpr fun h' ↦ ne (lat.mpr fun w ↦ ?_)⟩
  by_cases he : v = w
  · subst w; simpa [i]
  · simpa [i,he] using h w

end V

namespace D

lemma mul_lat {I J : D K} (hx : x ∈ I.lat) (hy : y ∈ J.lat) :
    x*y ∈ lat (I+J) :=
  V.lat.mpr fun v ↦ (V.lat.mp hx v).mul (V.lat.mp hy v)

lemma exists_ne (I : D K) : ∃ x ∈ I.lat, x ≠ 0 := by
  by_contra! h
  exact I.fi.ne_zero (bot_unique fun _ hx ↦ by rw [h _ hx]; exact FractionalIdeal.zero_mem _)

open scoped nonZeroDivisors in
lemma split {I J : D K} (hx : x ∈ lat (I ⊓ J)) : ∃ y ∈ I.lat, ∃ z ∈ J.lat, y+z = x := by
  have hne : I.fi.val ⊔ J.fi.val ≠ 0 := fun h ↦ I.fi.ne_zero
    (bot_unique (le_sup_left.trans (le_of_eq h)))
  let U : FI K := Units.mk0 _ hne
  have le : U.fac ≤ I ⊓ J := le_inf
    (by rw [← fi_le,fi_fac]; exact (le_sup_left (α := FractionalIdeal (𝓞 K)⁰ K)))
    (by rw [← fi_le,fi_fac]; exact (le_sup_right (α := FractionalIdeal (𝓞 K)⁰ K)))
  have h := lat_le.mpr le hx
  rw [lat,fi_fac] at h
  exact (Submodule.mem_sup (p := (I.fi.val : Submodule (𝓞 K) K))
    (p' := (J.fi.val : Submodule (𝓞 K) K))).mp h

end D

private lemma singleApprox (I : D K) (v : V K) (x : K) :
    ∃ z, v.Halo (I v) (z-x) ∧ ∀ w : V K, w ≠ v → w.Halo (I w) z := by
  let A := I.update v (divisor x v)
  let B := (divisor x).update v (I v)
  have : x ∈ D.lat (A ⊓ B) := V.lat.mpr fun w ↦ (w.self_halo x).mono (by
    by_cases h : w = v <;> simp [A,B,h])
  obtain ⟨z,hz,y,hy,e⟩ := D.split this
  refine ⟨z, ?_, fun w h ↦ by simpa [A,h] using V.lat.mp hz w⟩
  rw [show z-x = -y by rw [← e]; abel]
  simpa [B] using (V.lat.mp hy v).neg

lemma approxD (I : D K) (t : Finset (V K)) (a : V K → K) :
    ∃ x : Kˣ, (∀ v ∈ t, v.Halo (I v) ((x : K)-a v)) ∧
      ∀ v : V K, v ∉ t → v.Halo (I v) x := by
  have aux : ∃ x : K, (∀ v ∈ t, v.Halo (I v) (x-a v)) ∧
      ∀ v : V K, v ∉ t → v.Halo (I v) x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert v t hv ih =>
      obtain ⟨x,hx,hx'⟩ := ih
      obtain ⟨y,hy,hy'⟩ := singleApprox I v (a v)
      refine ⟨x+y,fun w hw ↦ ?_,fun w hw ↦ ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl|h
        · rw [add_sub_assoc]
          exact (hx' w hv).add hy
        · rw [add_comm,add_sub_assoc]
          exact (hy' w (by rintro rfl; contradiction)).add (hx w h)
      · simp only [Finset.mem_insert,not_or] at hw
        exact (hx' w hw.2).add (hy' w hw.1)
  obtain ⟨x,hx,hx'⟩ := aux
  by_cases h : x = 0
  · subst x
    obtain ⟨y,hy,ne⟩ := I.exists_ne
    refine ⟨Units.mk0 y ne, fun v hv ↦ ?_, fun v _ ↦ V.lat.mp hy v⟩
    simpa [sub_eq_add_neg] using (V.lat.mp hy v).add (hx v hv)
  exact ⟨Units.mk0 x h,hx,hx'⟩

section
omit [NumberField K]

def D.fill (I : D K) (t : Finset (V K)) (m : V K → ℤ) : D K :=
  Finsupp.ofSupportFinite (fun v ↦ if v ∈ t then m v else I v)
    ((t ∪ I.support).finite_toSet.subset (by intro v; simp; split <;> simp_all))

lemma D.fill_apply (I : D K) (t : Finset (V K)) (m : V K → ℤ) (v : V K) :
    I.fill t m v = if v ∈ t then m v else I v := rfl
end


lemma approximate (I : D K) (t : Finset (V K)) (a : V K → K) (m : V K → ℤ) :
    ∃ x : Kˣ, (∀ v ∈ t, v.Halo (m v) ((x : K)-a v)) ∧
      ∀ v ∉ t, I v ≤ divisor (x : K) v := by
  obtain ⟨x,h,h'⟩ := approxD (I.fill t m) t a
  exact ⟨x,fun v hv ↦ by simpa [D.fill_apply,hv] using h v hv,
    fun v hv ↦ by simpa [D.fill_apply,hv] using h' v hv x.ne_zero⟩

lemma hit (I : D K) (t : Finset (V K)) :
    ∃ x : Kˣ, I ≤ divisor (x : K) ∧ ∀ v ∈ t, divisor (x : K) v = I v := by
  choose a ha using (fun v : V K ↦ v.exists_at (I v))
  obtain ⟨x,h,h'⟩ := approximate I t a (fun v ↦ I v + 1)
  have e := fun v hv ↦ ((ha v).close (h v hv) (by simp)).2
  refine ⟨x,fun v ↦ ?_,e⟩
  by_cases hv : v ∈ t
  · exact (e v hv).ge
  exact h' v hv
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Near -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical








section
variable {K : Type} [Field K]
variable {t u : Finset (V K)} {I J F G : D K}

def Away (t : Finset (V K)) (J : D K) : Prop := ∀ v ∈ t, J v = 0

namespace Away

lemma zero (t : Finset (V K)) : Away t 0 := fun _ _ ↦ rfl
lemma empty (I : D K) : Away ∅ I := by simp [Away]

lemma mono (h : Away t I) (s : u ⊆ t) : Away u I := fun v hv ↦ h v (s hv)
lemma notMem (h : Away t I) {v : V K} (hv : v ∈ I.support) : v ∉ t :=
  fun h' ↦ Finsupp.mem_support_iff.mp hv (h v h')

lemma add (h : Away t I) (h' : Away t J) : Away t (I+J) :=
  fun _ hv ↦ by simp [h _ hv,h' _ hv]
lemma neg (h : Away t I) : Away t (-I) := fun _ hv ↦ by simp [h _ hv]
lemma sub (h : Away t I) (h' : Away t J) : Away t (I-J) :=
  fun _ hv ↦ by simp [h _ hv,h' _ hv]

lemma union (h : Away t I) (h' : Away u I) : Away (t ∪ u) I :=
  fun v hv ↦ (Finset.mem_union.mp hv).elim (h v) (h' v)
lemma atom {v : V K} (h : v ∉ t) : Away t v.atom :=
  fun w hw ↦ by rw [V.atom_apply, ite_eq_right]; rintro rfl; contradiction

end Away

def awayGroup (t : Finset (V K)) : AddSubgroup (D K) where
        carrier := {I | Away t I}
        zero_mem' := Away.zero t
  /- -/ add_mem' := Away.add
        neg_mem' := Away.neg

def cut (t : Finset (V K)) : D K →+ D K where
  toFun I := I.fill t fun _ ↦ 0
  map_zero' := by ext; simp [D.fill_apply]
  map_add' _ _ := by ext; simp [D.fill_apply]; split <;> simp

lemma cut_apply (t : Finset (V K)) (I : D K) (v : V K) :
    cut t I v = if v ∈ t then 0 else I v := rfl

lemma away_cut (t : Finset (V K)) (I : D K) : Away t (cut t I) :=
  fun _ hv ↦ by simp [cut_apply,hv]

lemma Away.cut_eq (h : Away t I) : cut t I = I := by
  ext v; rw [cut_apply]; split
  · exact (h v ‹_›).symm
  rfl

def toAway (t : Finset (V K)) : D K →+ awayGroup t :=
  (cut t).codRestrict _ (away_cut t)

lemma toAway_val (t : Finset (V K)) (I : D K) : (toAway t I).val = cut t I := rfl

namespace D

def bad (F : D K) : Finset (V K) := F.support.filter fun v ↦ 0 < F v

@[simp] lemma mem_bad {v : V K} : v ∈ F.bad ↔ 0 < F v := by
  simp only [bad,Finset.mem_filter,Finsupp.mem_support_iff,and_iff_right_iff_imp]
  exact fun h ↦ h.ne'

lemma bad_mono (h : F ≤ G) : F.bad ⊆ G.bad :=
  fun v hv ↦ mem_bad.mpr ((mem_bad.mp hv).trans_le (h v))

@[simp] lemma bad_zero : (0 : D K).bad = ∅ := by simp [bad]

lemma zero_off (h : 0 ≤ F) {v : V K} (hv : v ∉ F.bad) : F v = 0 :=
  le_antisymm (not_lt.mp (mt mem_bad.mpr hv)) (h v)

lemma bad_add (h : 0 ≤ F) (h' : 0 ≤ G) : bad (F+G) = F.bad ∪ G.bad := by
  ext v
  simp
  have : 0 ≤ F v := h v
  have : 0 ≤ G v := h' v
  omega

end D


def deep (t : Finset (V K)) (n : ℕ) : D K := D.fill 0 t (fun _ ↦ n+1)

lemma deep_apply (t : Finset (V K)) (n : ℕ) (v : V K) :
    deep t n v = if v ∈ t then (n : ℤ)+1 else 0 := rfl

lemma deep_nn (t : Finset (V K)) (n : ℕ) : 0 ≤ deep t n :=
  fun v ↦ by simp only [Finsupp.coe_zero, Pi.zero_apply, deep_apply]; split <;> omega

@[simp] lemma deep_bad (t : Finset (V K)) (n : ℕ) : (deep t n).bad = t := by
  ext v; by_cases h : v ∈ t <;> simp [deep_apply,h]

lemma deep_mono {m n : ℕ} (h : t ⊆ u) (le : m ≤ n) : deep t m ≤ deep u n := by
  intro v; rw [deep_apply]
  split
  · simp [deep_apply,h ‹_›,le]
  exact deep_nn _ _ v

lemma le_deep (h : F.bad ⊆ t) : ∃ n, F ≤ deep t n := by
  refine ⟨t.sup (fun v ↦ (F v).toNat), fun v ↦ ?_⟩
  rw [deep_apply]
  split
  · have := Finset.le_sup (f := fun w ↦ (F w).toNat) (show v ∈ t by assumption)
    omega
  · exact not_lt.mp (fun hv ↦ ‹v ∉ t› (h (D.mem_bad.mpr hv)))

variable [NumberField K] {x y : K}

def Tight (t : Finset (V K)) (J : D K) (x : K) : Prop :=
  ∀ v ∈ t, v.At (J v) x

namespace Tight

lemma mono (h : Tight t J x) (s : u ⊆ t) : Tight u J x := fun v hv ↦ h v (s hv)

lemma mul (hx : Tight t I x) (hy : Tight t J y) : Tight t (I+J) (x*y) :=
  fun v hv ↦ (hx v hv).mul (hy v hv)

lemma away (h : Tight t J x) : Away t (divisor x - J) :=
  fun v hv ↦ sub_eq_zero.mpr (h v hv).2

lemma of_away (hx : x ≠ 0) (h : Away t (divisor x - J)) : Tight t J x :=
  fun v hv ↦ ⟨hx, sub_eq_zero.mp (h v hv)⟩

lemma close (hx : Tight F.bad J x)
    (h : ∀ v ∈ F.bad, v.Halo (J v + F v) (y-x)) : Tight F.bad J y :=
  fun v hv ↦ (hx v hv).close (h v hv) (lt_add_of_pos_right _ (D.mem_bad.mp hv))


lemma cancel (hx : Tight F.bad I x) (hy : y ∈ J.lat)
    (h : x * y ∈ D.lat (I+J+F)) : y ∈ D.lat (J+F) := by
  apply V.lat.mpr
  intro v
  rw [Finsupp.add_apply]
  by_cases hv : v ∈ F.bad
  · have := (V.lat.mp h v).div (hx v hv)
    rwa [Finsupp.add_apply,Finsupp.add_apply,
      mul_div_cancel_left₀ _ (hx v hv).1, add_assoc, add_sub_cancel_left] at this
  exact (V.lat.mp hy v).mono (add_le_of_nonpos_right (not_lt.mp (mt D.mem_bad.mpr hv)))

end Tight

def Near (F : D K) (x : K) : Prop :=
  ∀ v ∈ F.bad, v.Halo (F v) (x-1)

namespace Near

lemma one (F : D K) : Near F 1 := fun _ _ ↦ by simp
lemma empty (x : K) : Near 0 x := by simp [Near]

lemma mono (h : Near F x) (s : G ≤ F) : Near G x :=
  fun v hv ↦ (h v (D.bad_mono s hv)).mono (s v)

lemma tight (h : Near F x) : Tight F.bad 0 x :=
  fun v hv ↦ v.one_at.close (h v hv) (D.mem_bad.mp hv)

lemma away (h : Near F x) : Away F.bad (divisor x) :=
  fun v hv ↦ (h.tight v hv).2

lemma close (hx : Near F x) (h : ∀ v ∈ F.bad, v.Halo (F v) (y-x)) : Near F y :=
  fun v hv ↦ by simpa using (h v hv).add (hx v hv)

lemma mul (hx : Near F x) (hy : Near F y) : Near F (x*y) := by
  refine hx.close fun v hv ↦ ?_
  simpa [mul_sub] using (hx.tight v hv).halo.mul (hy v hv)

end Near

lemma Tight.near_div (hx : Tight F.bad J x)
    (h : ∀ v ∈ F.bad, v.Halo (J v + F v) (y-x)) : Near F (y/x) := by
  intro v hv
  have := (h v hv).div (hx v hv)
  rwa [sub_div, div_self (hx v hv).1, add_sub_cancel_left] at this

lemma Near.div (hx : Near F x) (hy : Near F y) : Near F (x/y) :=
  hy.tight.near_div (fun v hv ↦ by simpa using (hx v hv).sub (hy v hv))

lemma Near.inv (hx : Near F x) : Near F x⁻¹ := by
  simpa using (Near.one F).div hx

def tube (F : D K) : Subgroup Kˣ where
  carrier := {x | Near F x}
  one_mem' := Near.one _
  mul_mem' := Near.mul
  inv_mem' {x} hx := by
    change Near _ _
    simpa using (Near.inv (x := (x : K)) hx)

lemma Near.zpow (hx : Near F x) (n : ℤ) : Near F (x^n) := by
  by_cases h : x = 0
  · rintro v hv; exact ((hx.tight v hv).1 h).elim
  have h := (tube F).zpow_mem (show Units.mk0 x h ∈ tube F from hx) n
  simpa [tube] using h

lemma approximate_tight {a : V K → K}
    (h : ∀ v ∈ t, v.At (J v) (a v)) (m : V K → ℤ) :
    ∃ x : Kˣ, Tight t J x ∧ J ≤ divisor (x : K) ∧
      ∀ v ∈ t, v.Halo (m v) ((x : K)-a v) := by
  obtain ⟨x,hx,out⟩ := approximate J t a (fun v ↦ max (J v + 1) (m v))
  have tight : Tight t J x := fun v hv ↦ (h v hv).close (hx v hv) (by omega)
  refine ⟨x, tight, fun v ↦ ?_, fun v hv ↦ (hx v hv).mono (le_max_right ..)⟩
  by_cases hv : v ∈ t
  · exact (tight v hv).2.ge
  exact out v hv

lemma Away.move (h : Away F.bad J) (t : Finset (V K)) :
    ∃ x : Kˣ, Near F x ∧ Away t (J + divisor (x : K)) ∧ 0 ≤ J + divisor (x : K) := by
  choose a ha using fun v : V K ↦ v.exists_at (-J v)
  have hat : ∀ v ∈ F.bad ∪ t, v.At ((-J) v) (if v ∈ F.bad then 1 else a v) := by
    intro v _
    split
    · rw [Finsupp.neg_apply,h v ‹_›,neg_zero]
      exact v.one_at
    · exact ha v
  obtain ⟨x,tight,le,close⟩ := approximate_tight hat F
  refine ⟨x,fun v hv ↦ ?_,fun v hv ↦ ?_,neg_le_iff_add_nonneg'.mp le⟩
  · simpa only [ite_eq_left hv] using close v (Finset.mem_union_left _ hv)
  · rw [Finsupp.add_apply,(tight v (Finset.mem_union_right _ hv)).2]
    simp

end
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Soft -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North

variable {K L : Type} [Field K] [Field L]
variable {S : Finset Nat.Primes} {r t : ℝ}
variable {x y : K}


def Soft (S : Finset Nat.Primes) (r : ℝ) (x : K) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ a : Emb K, ‖via p (a x)‖ ≤ r

def Calm (S : Finset Nat.Primes) (x : K) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ a : Emb K, ‖via p (a x)‖ = 1

namespace Soft

lemma mono (h : Soft S r x) (le : r ≤ t) : Soft S t x :=
  fun _ p a ↦ (h p a).trans le

lemma restrict {T} (h : Soft S r x) (sub : T ⊆ S) : Soft T r x :=
  fun _ p ↦ h (sub p)

lemma map (h : Soft S r x) (f : K →+* L) : Soft S r (f x) :=
  fun _ p a ↦ h p (a.comp f)

lemma map_iff [NumberField K] [NumberField L] (f : K →+* L) :
    Soft S r (f x) ↔ Soft S r x :=
  ⟨fun h _ p a ↦ by obtain ⟨b,rfl⟩ := a.extend f; exact h p b, (·.map f)⟩

lemma zero (hr : 0 ≤ r) : Soft S r (0 : K) := fun _ _ _ ↦ by simp [hr]

lemma add (hx : Soft S r x) (hy : Soft S r y) : Soft S r (x+y) :=
  fun _ p a ↦ by
   rw [map_add,map_add]
   exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx p a) (hy p a))

lemma neg (hx : Soft S r x) : Soft S r (-x) :=
  fun _ p a ↦ by simpa using hx p a

lemma sub (hx : Soft S r x) (hy : Soft S r y) : Soft S r (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sum {ι} {s : Finset ι} {f : ι → K} (hr : 0 ≤ r) (h : ∀ i ∈ s, Soft S r (f i)) :
    Soft S r (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Soft S r) (fun _ _ ↦ add) (zero hr) h

lemma mul (hx : Soft S r x) (hy : Soft S t y) : Soft S (r*t) (x*y) :=
  fun _ p a ↦ by
    rw [map_mul,map_mul,norm_mul]
    exact mul_le_mul (hx p a) (hy p a) (norm_nonneg _) ((norm_nonneg _).trans (hx p a))

lemma mul' (hx : Soft S r x) (hy : Soft S 1 y) : Soft S r (x*y) :=
  (hx.mul hy).mono (mul_one _).le

lemma nat (n : ℕ) : Soft S 1 (n : K) :=
  fun _ _ _ ↦ by rw [map_natCast,map_natCast]; exact IsUltrametricDist.norm_natCast_le_one ..

lemma cast [CharZero K] {x : ℚ} (h : Soft S r x) : Soft S r (x : K) :=
  h.map (Rat.castHom K)

lemma calm (h : Soft S r (x-1)) (hr : r < 1) : Calm S x :=
  fun q p a ↦ by
    have lt : ‖via q (a (x-1))‖ < ‖via q (a 1)‖ := by
      simpa using (h p a).trans_lt hr
    simpa using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne).trans
      (max_eq_right lt.le)

lemma rat {x : ℚ} : Soft S r x ↔ ∀ p ∈ S, ‖(x : ℚ_[p.val])‖ ≤ r := by
  have eq (a : Emb ℚ) (p : Nat.Primes) : ‖via p (a x)‖ = ‖(x : ℚ_[p.val])‖ := by
    rw [← norm_algebraMap' (QL p) (x : ℚ_[p.val]), map_ratCast, ← map_ratCast (via p), ← map_ratCast a]
    simp
  exact ⟨fun h p hp ↦ by rw [← eq (Classical.ofNonempty)]; exact h hp _,
    fun h p hp a ↦ by rw [eq]; exact h p hp⟩

variable [NumberField K]

lemma trace (hx : Soft S r x) (hr : 0 ≤ r) : Soft S r (Algebra.trace ℚ K x) := by
  intro p hp a
  have lift : Soft S r ((algebraMap ℚ QB) (Algebra.trace ℚ K x)) := by
    rw [trace_eq_sum_embeddings]
    exact sum hr (fun i _ ↦ hx.map i.toRingHom)
  rw [show a = (algebraMap ℚ QB : Emb ℚ) from Subsingleton.elim (α := ℚ →+* QB) ..]
  exact lift hp (RingHom.id _)

lemma bound (S : Finset Nat.Primes) {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ c > 0, ∀ i, Soft S c (x i) := by
  obtain ⟨c,b⟩ := Set.finite_range (fun t : ι × S × Emb K ↦
    ‖via t.2.1 (t.2.2 (x t.1))‖) |>.bddAbove
  exact ⟨max c 1, by positivity, fun i p hp a ↦ (b ⟨(i,⟨p,hp⟩,a),rfl⟩).trans (le_max_left ..)⟩

lemma shrink (S : Finset Nat.Primes) {c} (hc : 0 < c) {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ d > 0, ∀ {y}, Soft S d y → ∀ i, Soft S c (y * x i) := by
  obtain ⟨b,hb,h⟩ := bound S x
  exact ⟨_,div_pos hc hb, fun hy i ↦ (hy.mul (h i)).mono (div_mul_cancel₀ _ hb.ne').le⟩

end Soft

lemma Calm.soft (hx : Calm S x) : Soft S 1 x := fun _ p a ↦ (hx p a).le

lemma Calm.inv (hx : Calm S x) : Calm S x⁻¹ :=
  fun _ p a ↦ by rw [map_inv₀,map_inv₀,norm_inv,hx p,inv_one]

lemma Calm.ne [Nonempty (Emb K)] (hx : Calm S x) (hS : S.Nonempty) : x ≠ 0 := by
  rintro rfl
  simpa using hx hS.choose_spec Classical.ofNonempty

lemma Soft.div (hx : Soft S r x) (hy : Calm S y) : Soft S r (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul' hy.inv.soft

lemma Soft.tiny_nat (S : Finset Nat.Primes) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ Soft S r (n : ℚ) := by
  have (p : Nat.Primes) : ∃ n : ℕ, 0 < n ∧ ‖(n : ℚ_[p.val])‖ ≤ r := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀
      (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt))
    exact ⟨p.val ^ k, pow_pos p.prop.pos _, by rw [Nat.cast_pow,norm_pow,Padic.norm_p]; exact hk.le⟩
  choose f pos small using this
  refine ⟨_,Finset.prod_pos (s := S) (fun i _ ↦ pos i), rat.mpr fun p hp ↦ ?_⟩
  rw [Rat.cast_natCast, ← Finset.mul_prod_erase _ f hp,Nat.cast_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (small p)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Neck -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

lemma ord_p (v : V K) : v.ord (v.p : ℕ) = v.e := by
  have he : (v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {((v.p : ℕ) : 𝓞 K)} := by
    rw [v.under_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  have hi : Ideal.span {((v.p : ℕ) : 𝓞 K)} ≠ ⊥ := by simp [v.p.2.ne_zero]
  rw [v.ord_count (Nat.cast_ne_zero.mpr v.p.2.ne_zero), V.e,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ) v.asIdeal
      (by rwa [he]), he,
    ← map_natCast (algebraMap (𝓞 K) K), ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v hi]
  have h := congrArg Ideal.absNorm (v.maxPowDividing_eq_pow_multiplicity hi)
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow, map_pow] at h
  exact congrArg _ ((pow_right_strictMono₀ v.one_lt_q).injective h)

abbrev here (a : Emb K) : K →+* QL p := (via p).comp a.hom

section
omit [NumberField K]

lemma bound_here (a : Emb K) (x : 𝓞 K) : ‖here p a x‖ ≤ 1 :=
  (integral_iff p _).mp (IsIntegral.tower_top
    ((isIntegral_algHom_iff (here p a).toIntAlgHom (here p a).injective).mpr x.2))

def spot (a : Emb K) : 𝓞 K →+* kL p :=
  (red p).comp (OL.restrict p ((here p a).comp (algebraMap _ K)) (bound_here p a))

lemma spot_eq (a : Emb K) (x : 𝓞 K) : spot p a x = small p (here p a x) := by
  unfold spot
  rw [RingHom.comp_apply, ← small_coe, OL.coe_restrict]; rfl

lemma here_smul (a : Emb K) (g : GLoc p) (x : K) :
    here p (loc p g • a) x = g (here p a x) := via_loc p g _

lemma spot_smul (a : Emb K) (g : GLoc p) (x : 𝓞 K) :
    spot p (loc p g • a) x = air p g (spot p a x) := by
  rw [spot_eq, spot_eq, here_smul, air_small]

end

omit [NumberField K] in
private lemma p_mem (a : Emb K) : ((p : ℕ) : 𝓞 K) ∈ RingHom.ker (spot p a) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

def label (a : Emb K) : V K :=
  ⟨RingHom.ker (spot p a), RingHom.ker_isPrime _, by
    intro h
    have := p_mem p a
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.mpr p.2.ne_zero this⟩

lemma label_ideal (a : Emb K) : (label p a).asIdeal = RingHom.ker (spot p a) := by rfl

lemma label_smul (a : Emb K) (g : GLoc p) : label p (loc p g • a) = label p a := by
  ext x
  rw [label_ideal, label_ideal, RingHom.mem_ker, RingHom.mem_ker, spot_smul, map_eq_zero]

lemma prime_label (a : Emb K) : (label p a).p = p :=
  Subtype.ext (((Nat.dvd_prime p.2).mp (((label p a).mem_asIdeal_natCast _).mp
    (p_mem p a))).resolve_left (label p a).p.2.ne_one)

lemma unit_integral (a : Emb K) {x : K} (hx : x ≠ 0)
    (hi : 0 ≤ divisor x) (h : divisor x (label p a) = 0) : ‖here p a x‖ = 1 := by
  obtain ⟨z,rfl⟩ := lat_zero.mp ((lat_iff hx).mpr hi)
  rw [← small_ne_zero, ← spot_eq, Ne, ← RingHom.mem_ker, ← label_ideal, V.mem_iff _ hx]
  exact not_lt.mpr h.le

lemma unit (a : Emb K) {x : K} (hx : x ≠ 0) (h : (label p a).ord x = 0) :
    ‖here p a x‖ = 1 := by
  change divisor x (label p a) = 0 at h
  obtain ⟨y,hy,e⟩ := hit (0 ⊔ -divisor x) {label p a}
  have e0 : divisor (y : K) (label p a) = 0 := by
    simp [e _ (Finset.mem_singleton_self _), h]

  have wy := unit_integral p a y.ne_zero (le_sup_left.trans hy) e0
  have wx : ‖here p a (x*y)‖ = 1 := by
    apply unit_integral p a (mul_ne_zero hx y.ne_zero) <;> rw [divisor_mul hx y.ne_zero]
    · exact neg_le_iff_add_nonneg'.mp (le_sup_right.trans hy)
    · simp [e0, h]
  rwa [map_mul, norm_mul, wy, mul_one] at wx

theorem norm_pow_p (a : Emb K) {x : K} (hx : x ≠ 0) :
    ‖here p a x‖ ^ (label p a).e =
      ‖((p : ℕ) : QL p)‖ ^ (label p a).ord x := by
  let v := label p a
  have he : divisor ((p : ℕ) : K) v = v.e := by
    have := ord_p (label p a)
    rw [prime_label] at this
    exact this
  have h₁ := pow_ne_zero v.e hx
  have h₂ := zpow_ne_zero (v.ord x) (show ((p : ℕ) : K) ≠ 0 from Nat.cast_ne_zero.mpr p.2.ne_zero)
  have u := unit p a (div_ne_zero h₁ h₂) (by
    change divisor _ v = 0
    rw [divisor_div h₁ h₂, divisor_pow, divisor_zpow]
    simp [he, V.ord, mul_comm])
  rw [map_div₀, map_pow, map_zpow₀, map_natCast, norm_div, norm_pow, norm_zpow] at u
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (norm_p_pos p).ne')).mp u
end OAI.NumberTheory.RankCircuits.XL.North.Neck
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.DNorm -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



variable {K : Type} [Field K] [NumberField K]

namespace D

open scoped nonZeroDivisors

def norm (I : D K) : ℚ := FractionalIdeal.absNorm I.fi.val

lemma norm_pos (I : D K) : 0 < I.norm :=
  lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h ↦ I.fi.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h))

lemma norm_ne (I : D K) : I.norm ≠ 0 := I.norm_pos.ne'

@[simp] lemma norm_zero : (0 : D K).norm = 1 := by simp [D.norm]

lemma norm_add (I J : D K) : D.norm (I+J) = I.norm * J.norm := by
  simp [D.norm,fi_add]

lemma norm_neg (I : D K) : D.norm (-I) = I.norm⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← norm_add,neg_add_cancel,norm_zero])

lemma norm_sub (I J : D K) : D.norm (I-J) = I.norm / J.norm := by
  rw [sub_eq_add_neg,norm_add,norm_neg,div_eq_mul_inv]

lemma norm_atom (v : V K) : v.atom.norm = v.q := by
  rw [D.norm,fi_atom]
  exact FractionalIdeal.coeIdeal_absNorm ..

lemma norm_divisor (x : Kˣ) :
    (divisor (x : K)).norm = |Algebra.norm ℚ (x : K)| := by
  rw [D.norm,fi_divisor]
  exact FractionalIdeal.absNorm_span_singleton ..

lemma rel_base {I : D K} (hI : 0 ≤ I) :
    (I.lat.relIndex (lat 0) : ℚ) = I.norm := by
  let f := (algebraMap (𝓞 K) K).toAddMonoidHom
  obtain ⟨P,h⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (show I.fi.val ≤ 1 from fi_int hI)
  have hc : I.lat.comap f = P.toAddSubgroup := by
    ext y
    change (y : K) ∈ I.fi.val ↔ y ∈ P
    rw [← h,FractionalIdeal.mem_coeIdeal]
    refine ⟨?_, fun h ↦ ⟨y,h,rfl⟩⟩
    rintro ⟨z,hz,e⟩
    rwa [← Subtype.ext e]
  have hm : (0 : D K).lat = AddSubgroup.map f ⊤ := by
    ext x; simp only [lat_zero, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]; rfl
  rw [hm, ← AddSubgroup.relIndex_comap,hc,AddSubgroup.relIndex_top_right,
    D.norm,← h,FractionalIdeal.coeIdeal_absNorm,Ideal.absNorm_apply,Submodule.cardQuot_apply,AddSubgroup.index_eq_card]
  congr 1

lemma scale (I : D K) (x : Kˣ) :
    I.lat.map (AddMonoidHom.mulLeft (x : K)) = lat (divisor (x : K) + I) := by
  ext y
  refine ⟨?_,fun h ↦ ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact mul_lat ((lat_iff x.ne_zero).mpr le_rfl) hz
  have := mul_lat ((lat_iff (inv_ne_zero x.ne_zero)).mpr le_rfl) h
  rw [divisor_inv, neg_add_cancel_left] at this
  exact ⟨_,this,mul_inv_cancel_left₀ x.ne_zero y⟩

lemma rel_add (J : D K) {I : D K} (h : 0 ≤ I) :
    ((lat (J+I)).relIndex J.lat : ℚ) = I.norm := by
  obtain ⟨x,hx,-⟩ := hit (-J) ∅
  rw [← AddSubgroup.relIndex_map_map_of_injective (f := AddMonoidHom.mulLeft (x : K))
    _ _ (mul_right_injective₀ x.ne_zero), scale, scale, ← add_assoc]
  set S := divisor (x : K) + J
  have hs : 0 ≤ S := neg_le_iff_add_nonneg.mp hx
  apply mul_right_cancel₀ S.norm_ne
  conv => rhs; rw [mul_comm, ← norm_add]
  rw [← rel_base hs,← Nat.cast_mul,
    AddSubgroup.relIndex_mul_relIndex _ _ _ (lat_le.mpr (le_add_of_nonneg_right h))
      (lat_le.mpr hs), rel_base (add_nonneg hs h)]


def size (I : D K) := I.lat.relIndex (lat 0)

lemma cast_size {I : D K} (h : 0 ≤ I) : (I.size : ℚ) = I.norm := rel_base h

lemma size_pos {I : D K} (h : 0 ≤ I) : 0 < I.size :=
  Nat.cast_pos (α := ℚ) |>.mp (by rw [cast_size h]; exact I.norm_pos)

@[simp] lemma size_zero : (0 : D K).size = 1 :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size le_rfl,norm_zero,Nat.cast_one])

lemma size_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    size (I+J) = I.size * J.size :=
  Nat.cast_injective (R := ℚ) (by
    rw [cast_size (add_nonneg hi hj),norm_add,Nat.cast_mul,cast_size hi,cast_size hj])

lemma size_atom (v : V K) : v.atom.size = v.q :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size v.atom_nn,norm_atom])

section
variable (J : D K) {F : D K}

def cellEq (h : 0 ≤ F) :
    Fin F.size ≃ (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) := by
  have hc : Nat.card (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) = F.size :=
    Nat.cast_injective (R := ℚ) ((rel_add J h).trans (cast_size h).symm)
  have := Nat.finite_of_card_ne_zero (hc.trans_ne (size_pos h).ne')
  exact (Finite.equivFinOfCardEq hc).symm

def rep (h : 0 ≤ F) (i : Fin F.size) : K := (J.cellEq h i).out.val

lemma rep_mem (h : 0 ≤ F) (i : Fin F.size) : J.rep h i ∈ J.lat :=
  (J.cellEq h i).out.prop

lemma rep_cover (h : 0 ≤ F) {x : K} (hx : x ∈ J.lat) :
    ∃ i, x - J.rep h i ∈ lat (J+F) := by
  let y : J.lat := ⟨x,hx⟩
  obtain ⟨i,e⟩ := (J.cellEq h).surjective (y : J.lat ⧸ _)
  have H := QuotientAddGroup.eq_iff_sub_mem.mp
    (e.symm.trans (Quotient.out_eq _).symm)
  exact ⟨i,H⟩

lemma rep_sep (h : 0 ≤ F) {i j : Fin F.size}
    (he : J.rep h i - J.rep h j ∈ lat (J+F)) : i = j := by
  apply (J.cellEq h).injective
  refine (Quotient.out_eq _).symm.trans (Eq.trans ?_ (Quotient.out_eq _))
  exact QuotientAddGroup.eq_iff_sub_mem.mpr he

lemma sum_rep {A α : Type*} [AddCommMonoid A] [Fintype α] (h : 0 ≤ F) (f : K → A)
    (periodic : ∀ x ∈ J.lat, ∀ y ∈ J.lat, x-y ∈ lat (J+F) → f x = f y)
    (r : α → K) (ca : Fintype.card α = F.size)
    (mem : ∀ i, r i ∈ J.lat) (sep : ∀ i j, r i - r j ∈ lat (J+F) → i = j) :
    ∑ i, f (J.rep h i) = ∑ j, f (r j) := by
  choose g hg using fun i ↦ J.rep_cover h (mem i)
  have inj : Function.Injective g := by
    intro i j e
    have := sub_mem (hg i) (hg j)
    rw [e, sub_sub_sub_cancel_right] at this
    exact sep i j this
  exact (Fintype.sum_equiv (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simpa⟩)) _ _
    (fun i ↦ periodic _ (mem i) _ (J.rep_mem ..) (hg i))).symm

def repEquiv (h : 0 ≤ F) :
    Fin F.size × lat (J+F) ≃ J.lat :=
  Equiv.ofBijective
    (fun p ↦ ⟨J.rep h p.1 + p.2.val, add_mem (J.rep_mem h _)
      (lat_le.mpr (le_add_of_nonneg_right h) p.2.prop)⟩)
    (by
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ e
        have e : J.rep h i + x.val = J.rep h j + y.val := congrArg Subtype.val e
        have : i = j := J.rep_sep h (by
          rw [show J.rep h i - J.rep h j = y.val-x.val by
            rw [sub_eq_sub_iff_add_eq_add,e,add_comm]]
          exact sub_mem y.prop x.prop)
        subst j
        have := Subtype.ext (add_left_cancel e)
        rw [this]
      · intro x
        obtain ⟨i,hi⟩ := J.rep_cover h x.prop
        exact ⟨(i,⟨_,hi⟩), Subtype.ext (add_sub_cancel ..)⟩)

lemma repEquiv_val (h : 0 ≤ F) (i : Fin F.size) (x : lat (J+F)) :
    (J.repEquiv h (i,x)).val = J.rep h i + x.val := rfl

end
end D
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Spot -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

private lemma tail_unit {I : D K} (h : ∀ v ∈ above K p, I v = 0) :
    ‖(I.norm : QL p)‖ = 1 := by
  refine D.span_ind (motive := fun J => ‖(J.norm : QL p)‖ = 1) I (by simp) ?_ ?_ ?_
  · intro J L hj hl
    rw [D.norm_add, Rat.cast_mul, norm_mul, hj, hl, mul_one]
  · intro J hj
    rw [D.norm_neg, Rat.cast_inv, norm_inv, hj, inv_one]
  · intro v hv
    have ne : ¬ (p : ℕ) ∣ (v.p : ℕ) := by
      intro d
      have : p = v.p := Subtype.ext (((Nat.dvd_prime v.p.2).mp d).resolve_left p.2.ne_one)
      exact (Finsupp.mem_support_iff.mp hv) (h v (mem_above.mpr this.symm))
    rw [D.norm_atom, Rat.cast_natCast, v.q_eq, Nat.cast_pow, norm_pow, norm_nat_unit p ne, one_pow]

private lemma norm_product (x : Kˣ) :
    ‖((divisor (x : K)).norm : QL p)‖ = ∏ a : Emb K, ‖here p a x‖ := by
  rw [D.norm_divisor]
  have abs' (q : ℚ) : ‖((|q| : ℚ) : QL p)‖ = ‖(q : QL p)‖ := by
    rcases abs_choice q with h|h <;> simp [h]

  rw [abs', ← map_ratCast (via p)]
  change ‖via p (algebraMap ℚ QB (Algebra.norm ℚ (x : K)))‖ = _
  rw [Algebra.norm_eq_prod_embeddings, map_prod, norm_prod]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _ => rfl)).symm

theorem count (v : V K) (hv : v.p = p) :
    Set.ncard {a : Emb K | label p a = v} = v.e * v.f := by
  obtain ⟨x,_,hx⟩ := hit v.atom (above K p)
  have t := tail_unit p (I := divisor (x : K) - v.atom)
    (fun w hw => sub_eq_zero.mpr (hx w hw))
  rw [D.norm_sub, D.norm_atom, Rat.cast_div, Rat.cast_natCast,
    v.q_eq, hv, Nat.cast_pow, norm_div, norm_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (norm_p_pos p).ne'), norm_product] at t
  have h (a : Emb K) : ‖here p a (x : K)‖ ^ v.e =
      if label p a = v then ‖((p : ℕ) : QL p)‖ else 1 := by
    have val : (label p a).ord x = _ := hx _ (mem_above.mpr (prime_label p a))
    split
    · rename_i eq
      subst v
      rw [norm_pow_p p a x.ne_zero, val, V.atom_apply, ite_eq_left rfl, zpow_one]
    · rename_i ne
      rw [unit p a x.ne_zero (by rw [val, V.atom_apply, ite_eq_right (Ne.symm ne)]), one_pow]
  have u := congrArg (· ^ v.e) t
  rw [← Finset.prod_pow] at u
  simp only [h, ← Finset.prod_filter, Finset.prod_const, ← pow_mul] at u
  have : {a : Emb K | label p a = v} = (↑(Finset.univ.filter fun a => label p a = v) : Set (Emb K)) := by
    ext; simp
  rw [this, Set.ncard_coe_finset, mul_comm]
  exact (pow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective u

lemma count_spot (a : Emb K) :
    (Set.range (spot p a)).ncard = (p : ℕ) ^ (label p a).f := by
  rw [← Nat.card_coe_set_eq]
  calc
    _ = Nat.card (𝓞 K ⧸ RingHom.ker (spot p a)) :=
      (Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv).symm
    _ = (label p a).q := by rw [V.q, label_ideal, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = _ := by rw [V.q_eq, prime_label]

open Polynomial

lemma spot_exponent (a : Emb K) {i j : ℕ} (hi : i < (label p a).f) (hj : j < (label p a).f)
    (h : ∀ z, spot p a z ^ (p : ℕ)^i = spot p a z ^ (p : ℕ)^j) :
    i = j := by
  by_contra ne
  have lt := pow_right_strictMono₀ p.2.one_lt
  let P : Polynomial (kL p) := X ^ (p : ℕ)^i - X ^ (p : ℕ)^j
  have pn : P ≠ 0 := fun he => ne (lt.injective (by
      have := congrArg natDegree (sub_eq_zero.mp he)
      simpa using this))
  have le : (Set.range (spot p a)).ncard ≤ P.natDegree := by
    have : Set.range (spot p a) ⊆ (P.roots.toFinset : Set (kL p)) := by
      rintro _ ⟨z,rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots pn]
      simp [IsRoot.def, P, h]
    refine (Set.ncard_le_ncard this).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)

  rw [count_spot] at le
  apply le.not_gt
  refine (natDegree_sub_le ..).trans_lt ?_
  rw [natDegree_X_pow, natDegree_X_pow]
  exact max_lt (lt hi) (lt hj)

private abbrev ringlet (a : Emb K) := {b | ∃ g ∈ inertia p, loc p g • a = b}

private lemma ringlet_card (a : Emb K) : (label p a).e ≤ (ringlet p a).ncard := by
  obtain ⟨x,hx,hv⟩ := V.exists_at (label p a) 1
  refine (orbit_lower (p := p) (x := here p a x) ?_).trans ?_
  · have : (label p a).ord x = 1 := hv
    rw [norm_pow_p p _ hx, this, zpow_one]
  · have sub : Set.range (fun g : inertia p => (g : GLoc p) (here p a x)) ⊆
        (fun b => here p b x) '' ringlet p a := by
      rintro _ ⟨g,rfl⟩
      exact ⟨_, ⟨g,g.2,rfl⟩, here_smul p a g x⟩
    exact (Set.ncard_le_ncard sub ((ringlet p a).toFinite.image _)).trans Set.ncard_image_le

private lemma wraps (a : Emb K) :
    (ringlet p a).ncard = (label p a).e ∧
    ∀ b, label p a = label p b → ∃ g, loc p g • a = b := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let d := (label p a).f
  let f (t : ringlet p a × Fin d) := loc p (φ ^ t.2.val) • t.1.val
  have act (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ (p : ℕ)^t.2.val := by
    rcases t with ⟨⟨_,g,hg,rfl⟩,i⟩
    change spot p (loc p (φ ^ i.val) • (loc p g • a)) x = _
    rw [spot_smul, spot_smul, (air_eq_one p).mpr hg, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
    rfl
  have inj : Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have : i.val = j.val := spot_exponent p a i.isLt j.isLt fun x =>
      (act (b,i) x).symm.trans (h.symm ▸ act (c,j) x)
    obtain rfl := Fin.ext this
    exact Prod.ext (Subtype.ext (smul_left_cancel _ h)) rfl
  have reached (t) : ∃ g, loc p g • a = f t := by
    obtain ⟨g,_,h⟩ := t.1.2
    exact ⟨φ ^ t.2.val * g, by rw [map_mul, mul_smul, h]⟩

  have c : (Set.range f).ncard = (ringlet p a).ncard * d := by
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin]
  have all : Set.range f = {b | label p b = label p a} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨t,rfl⟩
      obtain ⟨g,h⟩ := reached t
      exact Set.mem_ofPred.mpr (by rw [← h, label_smul])
    · rw [count p _ (prime_label p a), c]
      exact Nat.mul_le_mul_right _ (ringlet_card p a)
  constructor
  · rw [all, count p _ (prime_label p a)] at c
    exact Nat.eq_of_mul_eq_mul_right (label p a).f_pos c.symm
  intro b h
  obtain ⟨t,rfl⟩ := show b ∈ Set.range f by rw [all]; exact h.symm
  exact reached t

theorem places : IsPlaceMap p (label (K := K) p) where
  prime := prime_label p
  norm_pow a x hx := by
    change ‖here p a x‖ ^ _ = _
    rw [norm_pow_p p a hx, norm_p, inv_zpow, zpow_neg]
  fiber a b := ⟨(wraps p a).2 b, by rintro ⟨g,rfl⟩; rw [label_smul]⟩
  count := count p
  inertia_count a := (wraps p a).1

theorem bridge : NFBridge where
  places _ _ _ p := ⟨_, places p⟩
  approx {K} _ _ p a y h ε he := by
    let S := Set.range (here p a)
    have base (x : ℚ_[p]) : algebraMap ℚ_[p] (QL p) x ∈ closure S := by
      refine (Padic.denseRange_ratCast p).induction_on x
        (isClosed_closure.preimage (continuous_algebraMap ℚ_[p] (QL p))) ?_
      exact fun q => subset_closure ⟨q, by simp⟩
    let F : IntermediateField ℚ_[p] (QL p) :=
      (here p a).fieldRange.topologicalClosure.toIntermediateField base
    have hy : y ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      intro g hg
      refine h g (Emb.ext fun x => (via p).injective ?_)
      change here p (loc p g • a) x = here p a x
      rw [here_smul]
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _
        (subset_closure (s := S) ⟨x,rfl⟩)
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (show y ∈ closure S from hy) ε he
    rw [dist_comm, dist_eq_norm] at hx
    exact ⟨x,hx⟩
end OAI.NumberTheory.RankCircuits.XL.North.Neck
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Post -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K]

lemma bridge_ok : NFBridge := Neck.bridge

def post (p : Nat.Primes) (a : Emb K) : V K := Neck.label p a

lemma post_spec (p : Nat.Primes) : IsPlaceMap p (post (K := K) p) := Neck.places p

@[simp] lemma post_p (p : Nat.Primes) (a : Emb K) : (post p a).p = p :=
  (post_spec p).prime _

lemma post_loc (p : Nat.Primes) (g : GLoc p) (a : Emb K) :
    post p (loc p g • a) = post p a :=
  (((post_spec p).fiber ..).mpr ⟨g,rfl⟩).symm

variable {p : Nat.Primes} {S : Finset Nat.Primes}

lemma send {v : V K} (h : v.p = p) : ∃ a, post p a = v :=
  Set.nonempty_of_ncard_ne_zero (s := {a | post p a = v})
    (by rw [(post_spec p).count _ h]; exact mul_ne_zero v.e_pos.ne' v.f_pos.ne')

def V.digit (v : V K) : ℝ := (v.p.val : ℝ) ^ (-(v.e:ℝ)⁻¹)

lemma V.digit_pos (v : V K) : 0 < v.digit :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr v.p.prop.pos) _

lemma V.digit_lt (v : V K) : v.digit < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (Nat.one_lt_cast.mpr v.p.prop.one_lt)
    (neg_neg_of_pos (inv_pos_of_pos (Nat.cast_pos.mpr v.e_pos)))

lemma V.digit_e (v : V K) : v.digit ^ v.e = (v.p.val : ℝ)⁻¹ := by
  rw [V.digit, ← Real.rpow_mul_natCast (by positivity), neg_mul,
    inv_mul_cancel₀ (Nat.cast_pos.mpr v.e_pos : (0:ℝ) < _).ne', Real.rpow_neg_one]

lemma V.digit_anti (v : V K) : StrictAnti (fun z : ℤ ↦ v.digit ^ z) :=
  zpow_right_strictAnti₀ v.digit_pos v.digit_lt

lemma post_norm (p : Nat.Primes) (a : Emb K) {x} (hx : x ≠ 0) :
    ‖via p (a x)‖ = (post p a).digit ^ (post p a).ord x := by
  apply (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (post p a).digit_pos.le _)
    (post p a).e_pos.ne').mp
  rw [(post_spec p).norm_pow _ _ hx, ← zpow_natCast _ (post p a).e,
    ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, V.digit_e, post_p, inv_zpow, zpow_neg]

lemma post_halo (p : Nat.Primes) (a : Emb K) (n) (x) :
    (post p a).Halo n x ↔ ‖via p (a x)‖ ≤ (post p a).digit ^ n := by
  by_cases hx : x = 0
  · simpa [hx] using zpow_nonneg (post p a).digit_pos.le n
  · rw [post_norm _ _ hx]
    simpa [V.Halo,V.ord,hx] using ((post p a).digit_anti.le_iff_ge
      (a := (post p a).ord x) (b := n)).symm

lemma post_unit (p : Nat.Primes) (a : Emb K) {x} (hx : x ≠ 0) :
    divisor x (post p a) = 0 ↔ ‖via p (a x)‖ = 1 := by
  rw [post_norm _ _ hx, ← zpow_zero (post p a).digit]
  exact (post p a).digit_anti.injective.eq_iff.symm

lemma calm_away {x : K} (hx : x ≠ 0) :
    Calm S x ↔ Away (overP K S) (divisor x) := by
  constructor
  · intro h v hv
    obtain ⟨a,e⟩ := send (v := v) rfl
    rw [← e]
    exact (post_unit _ _ hx).mpr (h (mem_over.mp hv) a)
  · exact fun h p hp a ↦ (post_unit p a hx).mp (h _ (by simpa))

lemma V.digit_tendsto (v : V K) :
    Tendsto (fun n : ℕ ↦ v.digit ^ ((n : ℤ)+1)) atTop (nhds 0) := by
  simpa [zpow_add₀ v.digit_pos.ne'] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one v.digit_pos.le v.digit_lt).mul_const v.digit

lemma soft_of_near (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes)
    {r : ℝ} (hr : 0 < r) :
    ∃ n, ∀ x : K, Near (deep (overP K S) n) x → Soft S r (x-1) := by
  obtain ⟨n,hn⟩ := (eventually_all_finset (overP K S)).mpr (fun v _ ↦
    v.digit_tendsto.eventually (ge_mem_nhds hr)) |>.exists
  refine ⟨n,fun x h p hp a ↦ ?_⟩
  have hv : post p a ∈ overP K S := by simpa
  have := h (post p a) (by rwa [deep_bad])
  rw [post_halo,deep_apply,ite_eq_left hv] at this
  exact this.trans (hn _ hv)

lemma near_of_soft {F : D K} (h : F.bad ⊆ overP K S) :
    ∃ r > 0, ∀ x : K, Soft S r (x-1) → Near F x := by
  have low : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ v ∈ F.bad, r ≤ v.digit ^ F v :=
    (eventually_all_finset _).mpr fun v _ ↦ mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (zpow_pos v.digit_pos _))
  obtain ⟨r,b,p⟩ := (low.and self_mem_nhdsWithin).exists
  refine ⟨r,p,fun x hx v hv ↦ ?_⟩
  obtain ⟨a,e⟩ := send (v := v) rfl
  rw [← e,post_halo,e]
  exact (hx (mem_over.mp (h hv)) a).trans (b v hv)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Glassy -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter

def fr (p : Nat.Primes) : GQ := loc p (frob p)

def Glassy (K : Type) [Field K] (p : Nat.Primes) : Prop :=
  ∀ g ∈ inertia p, ∀ a : Emb K, loc p g • a = a

def ClearSky (K : Type) [Field K] (S : Finset Nat.Primes) : Prop :=
  ∀ p ∉ S, Glassy K p

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {p : Nat.Primes}

namespace Glassy

lemma below (h : Glassy L p) (i : K →+* L) : Glassy K p := by
  intro g hg a
  obtain ⟨a,rfl⟩ := a.extend i
  rw [← Emb.smul_comp, h g hg]

lemma e (h : Glassy K p) (v : V K) (hv : v.p = p) : v.e = 1 := by
  obtain ⟨a,rfl⟩ := send hv
  rw [← (post_spec p).inertia_count, show {b | ∃ g ∈ inertia p, loc p g • a = b} = {a} from
    Set.ext fun _ ↦ ⟨by rintro ⟨g,hg,rfl⟩; exact h g hg _, by
      rintro rfl; exact ⟨1, (inertia p).one_mem, by simp⟩⟩, Set.ncard_singleton]

lemma count (h : Glassy K p) (v : V K) (hv : v.p = p) :
    Set.ncard {a | post p a = v} = v.f := by
  rw [(post_spec p).count v hv,h.e v hv,one_mul]

lemma fiber (h : Glassy K p) (a b : Emb K) :
    post p a = post p b ↔ ∃ z : ℤ, fr p ^ z • a = b := by
  rw [(post_spec p).fiber]
  constructor
  · rintro ⟨g,rfl⟩
    let f := MulAction.toPermHom GQ (Emb K)
    let j := f.comp (loc p)
    let H := (Subgroup.zpowers (f (fr p))).comap j
    have top : H = ⊤ := by
      apply (froben_frob p).generates
      · apply isClosed_iff_frequently.mpr
        intro x hx
        obtain ⟨y,hy,e⟩ := (hx.and_eventually (eventually_all.mpr fun a : Emb K ↦
          (continuous_loc p).continuousAt.eventually (a.eventually_smul (loc p x)))).exists
        change j x ∈ Subgroup.zpowers (f (fr p))
        rw [show j x = j y from Equiv.ext fun a ↦ (e a).symm]
        exact hy
      · intro x hx
        change j x ∈ Subgroup.zpowers (f (fr p))
        rw [show j x = 1 from Equiv.ext (h x hx)]
        exact one_mem _
      · exact Subgroup.mem_zpowers _
    have mem : g ∈ H := by rw [top]; trivial
    obtain ⟨z,e⟩ : j g ∈ Subgroup.zpowers (f (fr p)) := mem
    beta_reduce at e
    rw [← map_zpow] at e
    exact ⟨z,congrArg (fun u ↦ u a) e⟩
  · rintro ⟨z,rfl⟩
    exact ⟨frob p ^ z, by rw [map_zpow]; rfl⟩

lemma period (h : Glassy K p) (a : Emb K) (n : ℕ) :
    fr p ^ n • a = a ↔ (post p a).f ∣ n := by
  have eq : MulAction.orbit (Subgroup.zpowers (fr p)) a = {b | post p b = post p a} :=
    Set.ext fun b ↦ by
      change b ∈ MulAction.orbit (Subgroup.zpowers (fr p)) a ↔ post p b = post p a
      rw [eq_comm, h.fiber]
      constructor
      · rintro ⟨⟨g,z,rfl⟩,rfl⟩; exact ⟨z,rfl⟩
      · rintro ⟨z,rfl⟩; exact ⟨⟨_,z,rfl⟩,rfl⟩
  rw [MulAction.pow_smul_eq_iff_minimalPeriod_dvd,MulAction.minimalPeriod_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, eq,h.count _ (post_p ..)]

lemma fixes (h : Glassy K p) (a : Emb K) :
    fr p ^ (post p a).f • a = a :=
  (h.period ..).mpr dvd_rfl

lemma fixed (h : Glassy K p) (a : Emb K) :
    fr p • a = a ↔ (post p a).f = 1 := by
  simpa using h.period a 1

end Glassy

open IntermediateField in
lemma eventual_unit (x : QB) (hx : x ≠ 0) :
    ∀ᶠ p in cofinite, ‖via p x‖ = 1 := by
  let E := ℚ⟮x⟯
  have : FiniteDimensional ℚ E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let := NumberField.of_module_finite ℚ E
  let y : E := ⟨x,mem_adjoin_simple_self ℚ x⟩
  have ne : y ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  have : ∀ᶠ p in cofinite, p ∉ (divisor y).support.image V.p :=
    (Finset.finite_toSet _).compl_mem_cofinite
  refine this.mono fun p hp ↦ (post_unit p E.val.toRingHom ne).mp ?_
  exact of_not_not (fun h ↦ hp (Finset.mem_image.mpr
    ⟨_,Finsupp.mem_support_iff.mpr h,post_p ..⟩))

lemma glassy (K : Type) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Glassy K p := by
  obtain ⟨x,h⟩ := Emb.generator K
  have ok (a : Emb K) : ∀ᶠ p in cofinite, ‖via p (a x)‖ ≤ 1 := by
    by_cases e : a x = 0
    · simp [e]
    · exact (eventual_unit _ e).mono fun _ ↦ le_of_eq
  have distinct (a b : Emb K) : ∀ᶠ p in cofinite, a ≠ b → ‖via p (a x-b x)‖ = 1 := by
    by_cases e : a = b
    · simp [e]
    · exact (eventual_unit _ (sub_ne_zero.mpr (h.ne e))).mono fun _ u _ ↦ u
  filter_upwards [eventually_all.mpr ok, eventually_all.mpr
    (fun a ↦ eventually_all.mpr (distinct a))] with p u v g hg a
  by_contra ne
  have := v _ _ ne
  rw [map_sub,Emb.smul_apply,via_loc] at this
  exact ((mem_inertia_iff p).mp hg _ (u a)).ne this

variable {S T : Finset Nat.Primes}

omit [NumberField K] in
lemma ClearSky.mono (h : ClearSky K S) (sub : S ⊆ T) : ClearSky K T :=
  fun p hp ↦ h p (mt (@sub _) hp)

lemma ClearSky.below (h : ClearSky L S) (i : K →+* L) : ClearSky K S :=
  fun p hp ↦ (h p hp).below i

lemma off_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ S : Finset α, ∀ a ∉ S, P a :=
  have f : Set.Finite {a | ¬P a} := h
  ⟨f.toFinset,fun _ ha ↦ of_not_not fun n ↦ ha (f.mem_toFinset.mpr n)⟩

lemma clears (K : Type) [Field K] [NumberField K] : ∃ S, ClearSky K S :=
  off_finset (glassy K)

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Ray -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



variable {K : Type} [Field K] [NumberField K]


def divAdd : Additive Kˣ →+ D K where
  toFun x := divisor x.toMul.val
  map_zero' := divisor_one
  map_add' x y := divisor_mul x.toMul.ne_zero y.toMul.ne_zero

lemma divAdd_apply (x : Kˣ) : divAdd (.ofMul x) = divisor (x : K) := rfl

namespace D

def principal (F : D K) : AddSubgroup (awayGroup F.bad) where
        carrier := {J | ∃ x : Kˣ, Near F x ∧ divisor (x : K) = J.val}
        zero_mem' := ⟨1,Near.one _,divisor_one⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨x,hx,e⟩ ⟨y,hy,e'⟩
          exact ⟨x*y,hx.mul hy,(divisor_mul x.ne_zero y.ne_zero).trans (congrArg₂ _ e e')⟩
        neg_mem' := by
          rintro _ ⟨x,hx,e⟩
          exact ⟨x⁻¹,by simpa using hx.inv,by simp [divisor_inv,e]⟩

abbrev Ray (F : D K) := awayGroup F.bad ⧸ F.principal

def ray (F : D K) : D K →+ F.Ray :=
  (QuotientAddGroup.mk' _).comp (toAway F.bad)

lemma ray_mk {F : D K} (J : awayGroup F.bad) : F.ray J.val = (J : F.Ray) :=
  congrArg _ (Subtype.ext (Away.cut_eq J.property) : toAway _ J.val = J)

lemma ray_zero {F I : D K} (h : Away F.bad I) :
    F.ray I = 0 ↔ ∃ x : Kˣ, Near F x ∧ divisor (x : K) = I := by
  rw [show I = (⟨I,h⟩ : awayGroup F.bad).val from rfl, ray_mk]
  exact QuotientAddGroup.eq_zero_iff ..

lemma ray_surj (F : D K) (c : F.Ray) :
    ∃ I, Away F.bad I ∧ F.ray I = c :=
  ⟨_, c.out.property, (ray_mk c.out).trans (Quotient.out_eq _)⟩

lemma class_representatives (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (D K), s.Finite ∧ ∀ J, ∃ I ∈ s, ∃ x : Kˣ, divisor (x : K) = J-I := by
  let Cl := FI K ⧸ (toPrincipalIdeal (𝓞 K) K).range
  have : Finite Cl := Finite.of_equiv _ (ClassGroup.equiv K).toEquiv
  refine ⟨Set.range (fun c : Cl ↦ FI.fac c.out), Set.finite_range _, fun J ↦ ?_⟩
  let c : Cl := J.fi
  obtain ⟨x,h⟩ := QuotientGroup.eq_iff_div_mem.mp
    ((Quotient.out_eq c).symm : (J.fi : Cl) = _)
  refine ⟨_, ⟨c,rfl⟩, x, ?_⟩
  rw [toPrincipalIdeal_eq_iff] at h
  have : FI.principal x = J.fi / c.out := Units.ext h
  simpa [← fi_divisor, div_eq_mul_inv, FI.fac_mul, FI.fac_inv, sub_eq_add_neg]
    using congrArg FI.fac this

lemma ray_effective (F : D K) (c : F.Ray) :
    ∃ I, Away F.bad I ∧ F.ray I = c ∧ 0 ≤ I := by
  obtain ⟨J,h,rfl⟩ := F.ray_surj c
  obtain ⟨x,hx,h',hle⟩ := h.move F.bad
  exact ⟨_,h',by rw [map_add,(ray_zero hx.away).mpr ⟨_,hx,rfl⟩,add_zero],hle⟩

lemma ray_finite {F : D K} (hf : 0 ≤ F) : Finite F.Ray := by
  obtain ⟨s,fin,h⟩ := class_representatives K
  have := fin.to_subtype
  let prop (c : F.Ray) (p : s × Fin F.size) :=
    ∃ x : Kˣ, Tight F.bad (-p.1.val) x ∧
      F.ray (divisor (x : K) + p.1.val) = c ∧
      (x : K) - rep (-p.1.val) hf p.2 ∈ lat (-p.1.val + F)
  have choice : ∀ c, ∃ p, prop c p := by
    intro c
    obtain ⟨J,hJ,e,le⟩ := F.ray_effective c
    obtain ⟨I,hI,x,hx⟩ := h J
    have eq : divisor (x : K) - -I = J := by rw [hx]; abel
    obtain ⟨i,hi⟩ := rep_cover (-I) hf
      ((lat_iff x.ne_zero).mpr (sub_nonneg.mp (eq.symm ▸ le)))
    subst J
    exact ⟨(⟨I,hI⟩,i),x,Tight.of_away x.ne_zero hJ,by simpa using e,hi⟩
  choose p hp using choice
  apply Finite.of_injective p
  intro c d eq
  have := hp c
  rw [eq] at this
  obtain ⟨x,_,ex,hx⟩ := this
  obtain ⟨y,ty,ey,hy⟩ := hp d
  have near : Near F ((x / y : Kˣ) : K) := by
    have := sub_mem hx hy
    rw [sub_sub_sub_cancel_right] at this
    rw [Units.val_div_eq_div_val]
    exact ty.near_div (fun v _ ↦ V.lat.mp this v)
  rw [← ey,← ex, ← sub_eq_zero, ← map_sub, add_sub_add_right_eq_sub,
    ← divisor_div x.ne_zero y.ne_zero, ← Units.val_div_eq_div_val]
  exact (ray_zero near.away).mpr ⟨_,near,rfl⟩

end D

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {q : D K →+ A} {t u : Finset (V K)} {F G I J : D K}

def Respects (F : D K) (q : D K →+ A) : Prop :=
  ∀ (x : Kˣ), Near F x → q (divisor (x : K)) = 0

def Smooth (t : Finset (V K)) (q : D K →+ A) : Prop :=
  ∃ n, Respects (deep t n) q

lemma Respects.mono (h : Respects F q) (le : F ≤ G) : Respects G q :=
  fun x hx ↦ h x (hx.mono le)

lemma Respects.smooth (h : Respects F q) (s : F.bad ⊆ t) : Smooth t q :=
  let ⟨_,le⟩ := le_deep s
  ⟨_,h.mono le⟩

lemma Respects.post (h : Respects F q) (f : A →+ B) : Respects F (f.comp q) :=
  fun x hx ↦ by rw [AddMonoidHom.comp_apply,h x hx,map_zero]

lemma Respects.eq (h : Respects F q) (hi : Away F.bad I) (hj : Away F.bad J)
    (e : F.ray I = F.ray J) : q I = q J := by
  obtain ⟨x,hx,h'⟩ := (D.ray_zero (hi.sub hj)).mp (by rw [map_sub,e,sub_self])
  rw [← sub_eq_zero, ← map_sub, ← h']
  exact h x hx

lemma D.ray_respects (F : D K) : Respects F F.ray :=
  fun _ hx ↦ (ray_zero hx.away).mpr ⟨_,hx,rfl⟩

lemma Smooth.post (h : Smooth t q) (f : A →+ B) : Smooth t (f.comp q) :=
  let ⟨_,hr⟩ := h
  ⟨_,hr.post f⟩

lemma Smooth.mono (h : Smooth t q) (s : t ⊆ u) : Smooth u q :=
  let ⟨_,hr⟩ := h
  hr.smooth (by simpa)

lemma Smooth.congr {q' : D K →+ A} (h : Smooth t q)
    (e : ∀ I, Away t I → q I = q' I) : Smooth t q' :=
  let ⟨n,hr⟩ := h
  ⟨n,fun x hx ↦ by rw [← e _ (by simpa using hx.away)]; exact hr x hx⟩

lemma Smooth.move (h : Smooth t q) (hi : Away t I) (u : Finset (V K)) :
    ∃ J, Away u J ∧ q J = q I := by
  obtain ⟨n,hr⟩ := h
  obtain ⟨x,hx,h',-⟩ := Away.move (F := deep t n) (J := I) (by simpa) u
  exact ⟨_,h', by rw [map_add, hr x hx, add_zero]⟩

lemma Smooth.finite_image (h : Smooth t q) : (q '' {I | Away t I}).Finite := by
  obtain ⟨n,hr⟩ := h
  let F := deep t n
  choose r a e using F.ray_surj
  have : Finite F.Ray := D.ray_finite (deep_nn _ _)
  refine (Set.finite_range (fun c ↦ q (r c))).subset ?_
  rintro _ ⟨I,(hi : Away _ _),rfl⟩
  exact ⟨F.ray I,hr.eq (a _) (by simpa) (e _)⟩

structure IsSmoothQuot (t : Finset (V K)) (q : D K →+ A) : Prop where
  smooth : Smooth t q
  onto : ∀ a, ∃ I, Away t I ∧ q I = a

lemma D.ray_quot (F : D K) : IsSmoothQuot F.bad F.ray :=
  ⟨F.ray_respects.smooth le_rfl,F.ray_surj⟩

lemma IsSmoothQuot.finite (h : IsSmoothQuot t q) : Finite A :=
  Set.finite_univ_iff.mp (h.smooth.finite_image.subset (fun a _ ↦ h.onto a))

lemma IsSmoothQuot.mono (h : IsSmoothQuot t q) (s : t ⊆ u) : IsSmoothQuot u q where
  smooth := h.smooth.mono s
  onto a := by
    obtain ⟨I,hi,rfl⟩ := h.onto a
    exact h.smooth.move hi u

def awayImage (t : Finset (V K)) (q : D K →+ A) : AddSubgroup A := (awayGroup t).map q

def toImage (t : Finset (V K)) (q : D K →+ A) : D K →+ awayImage t q :=
  (q.comp (cut t)).codRestrict _ (fun I ↦ ⟨_,away_cut t I,rfl⟩)

omit [NumberField K] in
lemma Away.toImage_val (h : Away t I) (q : D K →+ A) : (toImage t q I).val = q I :=
  congrArg q h.cut_eq

lemma Smooth.toImage_quot (h : Smooth t q) : IsSmoothQuot t (toImage t q) where
  smooth :=
    let ⟨n,hr⟩ := h
    ⟨n,fun x hx ↦ Subtype.ext ((Away.toImage_val (by simpa using hx.away) q).trans (hr x hx))⟩
  onto a :=
    let ⟨_,hi,e⟩ := a.prop
    ⟨_,hi,Subtype.ext ((Away.toImage_val hi q).trans e)⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.Logic.Equiv.ApplyEq -/
section
section

namespace Equiv


theorem apply_eq_iff_eq_symm {α β : Type*} (e : α ≃ β) {x : α} {y : β} :
    e x = y ↔ x = e.symm y :=
  e.eq_symm_apply.symm

end Equiv
end
end

