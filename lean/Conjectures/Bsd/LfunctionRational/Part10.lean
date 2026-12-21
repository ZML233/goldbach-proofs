import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part05
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Filter Topology

section Joint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {x : F} {f : ℂ → ℂ → ℂ} {q a : ℂ}


def Joint (f : ℂ → ℂ → ℂ) (q a : ℂ) : Prop :=
  AnalyticAt ℂ (fun p => f p.1 p.2) (q,a)

lemma Joint.comp {g h : F → ℂ} (hf : Joint f (g x) (h x))
    (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) :
    AnalyticAt ℂ (fun t => f (g t) (h t)) x :=
  AnalyticAt.comp (f := fun t => (g t, h t)) hf (hg.prod hh)

lemma Joint.slice (hf : Joint f q a) : AnalyticAt ℂ (f q) a :=
  hf.comp (g := fun _ => q) (h := id) analyticAt_const analyticAt_id

lemma Joint.deriv (hf : Joint f q a) : Joint (fun t => deriv (f t)) q a := by
  let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ _ (0,1)
  unfold Joint at *
  refine ((ev.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  rcases p with ⟨y,z⟩
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv.symm

lemma Joint.transp (hf : Joint f q a) : Joint (Function.swap f) a q :=
  Joint.comp (g := Prod.snd) (h := Prod.fst) (x := (a,q)) hf analyticAt_snd analyticAt_fst

lemma Joint.ana (hf : Joint f q a) : AnalyticAt ℂ (fun p => f p.1 p.2) (q,a) := hf

end Joint

namespace Poch

def P (q a : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q^n)

variable {q a : ℂ}

lemma P_joint (hq : ‖q‖ < 1) (a) : Joint P q a := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  obtain ⟨C,hC⟩ := exists_gt ‖a‖
  let K := {p : ℂ × ℂ | ‖p.1‖ < r} ∩ {p | ‖p.2‖ < C}
  have ho : IsOpen K :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have h : HasProdLocallyUniformlyOn (fun n : ℕ => fun p : ℂ × ℂ => 1 + -(p.2 * p.1^n))
      (fun p => P p.1 p.2) K := by
    refine ((summable_geometric_of_lt_one ((norm_nonneg q).trans hr.le)
      hr').mul_left C).hasProdLocallyUniformlyOn_nat_one_add ho
        (.of_forall fun n p hp => ?_) (by fun_prop)
    rcases hp with ⟨hp,hp'⟩
    change ‖p.1‖ < r at hp
    change ‖p.2‖ < C at hp'
    rw [norm_neg, norm_mul, norm_pow]
    have := (norm_nonneg a).trans hC.le
    gcongr
  exact Analytic.analyticOnNhd_of_limit h (.of_forall (fun s => by
    dsimp
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact DifferentiableOn.mul (by fun_prop) ih)) ho _ ⟨hr,hC⟩

lemma P_prod (hq : ‖q‖ < 1) (a) : HasProd (fun n : ℕ => 1 - a*q^n) (P q a) :=
  (multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)).hasProd

lemma P_rec (hq : ‖q‖ < 1) (a) : P q a = (1-a) * P q (a*q) := by
  have tail : HasProd (fun n : ℕ => 1 - a*q^(n+1)) (P q (a*q)) := by
    simpa only [pow_succ', mul_assoc] using P_prod hq (a*q)
  refine (P_prod hq a).unique ?_
  simpa using HasProd.zero_mul (f := fun n => 1-a*q^n) tail

lemma P_ne (hq : ‖q‖ < 1) (h : ∀ n : ℕ, a*q^n ≠ 1) : P q a ≠ 0 := by
  simp_rw [P, sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun n => by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (h n).symm)
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)

lemma unit_ne (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) : P q a ≠ 0 := by
  refine P_ne hq fun n => ne_of_apply_ne norm ?_
  rw [norm_mul, norm_pow, norm_one]
  exact ((mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha).ne

@[simp] lemma P_zero (q) : P q 0 = 1 := by simp [P]

lemma zero_P (a) : P 0 a = 1-a := by rw [P_rec (by simp)]; simp

def H (q a : ℂ) : ℂ := -a * deriv (P q) a / P q a
def R (q a : ℂ) : ℂ := a * deriv (H q) a
def S (q a : ℂ) : ℂ := a * deriv (R q) a

def r (a : ℂ) : ℂ := a / (1-a)^2
def s (a : ℂ) : ℂ := a*(1+a) / (1-a)^3

lemma H_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint H q a :=
  (analyticAt_snd.neg.mul (P_joint hq _).deriv.ana).div (P_joint hq _).ana ha

lemma R_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint R q a :=
  analyticAt_snd.mul (H_joint hq ha).deriv.ana

lemma S_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint S q a :=
  analyticAt_snd.mul (R_joint hq ha).deriv.ana

@[simp] lemma R_zero (q) : R q 0 = 0 := zero_mul _
@[simp] lemma S_zero (q) : S q 0 = 0 := zero_mul _

lemma ne_next (hq : ‖q‖ < 1) (ha : P q a ≠ 0) :
    1-a ≠ 0 ∧ P q (a*q) ≠ 0 := by
  rw [P_rec hq] at ha
  exact mul_ne_zero_iff.mp ha

private lemma step {f : ℂ → ℂ} (h : AnalyticAt ℂ f (a*q)) :
    HasDerivAt (fun x => f (x*q)) (deriv f (a*q)*q) a :=
  h.differentiableAt.hasDerivAt.comp (h := fun x => x*q) a
    (by simpa using (hasDerivAt_id' a).mul_const q)

lemma H_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : H q a = a / (1-a) + H q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).const_sub 1).mul (step (P_joint hq (a*q)).slice))
  rw [H, H, (d.congr_of_eventuallyEq (.of_forall (P_rec hq))).deriv, P_rec hq a]
  field_simp
  ring

lemma R_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : R q a = r a + R q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).div ((hasDerivAt_id' a).const_sub 1) hna).add
    (step (H_joint hq hn).slice))
  have e : H q =ᶠ[𝓝 a] fun t => t / (1-t) + H q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _ => H_rec hq)
  rw [R, R, r, (d.congr_of_eventuallyEq e).deriv]
  ring

lemma S_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : S q a = s a + S q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).div (((hasDerivAt_id' a).const_sub 1).pow 2)
    (pow_ne_zero _ hna)).add (step (R_joint hq hn).slice))
  have e : R q =ᶠ[𝓝 a] fun t => r t + R q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _ => R_rec hq)
  rw [S, S, s, (d.congr_of_eventuallyEq e).deriv]
  norm_num
  field_simp
  ring

lemma r_double (ha : 1-a ≠ 0) (hb : 1+a ≠ 0) : r a + r (-a) = 4 * r (a^2) := by
  unfold r
  rw [sub_neg_eq_add, show 1-a^2 = (1-a)*(1+a) by ring]
  field_simp
  ring

lemma R_zero_q (ha : 1-a ≠ 0) : R 0 a = r a := by
  rw [R_rec (by simp) (by rwa [zero_P]), mul_zero, R_zero, add_zero]

lemma S_zero_q (ha : 1-a ≠ 0) : S 0 a = s a := by
  rw [S_rec (by simp) (by rwa [zero_P]), mul_zero, S_zero, add_zero]

open EisensteinSeries
open scoped ArithmeticFunction.sigma

lemma r_tsum (ha : ‖a‖ < 1) : ∑' c : ℕ+, ((c:ℕ):ℂ) * a^(c:ℕ) = r a := by
  rw [r, ← tsum_coe_mul_geometric_of_norm_lt_one ha,
    tsum_pnat_eq_tsum_succ (f := fun c => ((c:ℕ):ℂ) * a^c),
    (hasSum_coe_mul_geometric_of_norm_lt_one ha).summable.tsum_eq_zero_add]
  simp


lemma R_diag (hq : ‖q‖ < 1) :
    R q q = ∑' n : ℕ+, ((σ 1 (n:ℕ):ℕ):ℂ) * q^(n:ℕ) := by
  let g (n : ℕ) := ∑' c : ℕ+, ((c:ℕ):ℂ)^1 * q^(n*(c:ℕ))
  let f (n : ℕ) := R q (q^(n+1))
  have hs : Summable (fun n => g (n+1)) :=
    summable_pnat_iff_summable_succ.mp (summable_prod_mul_pow 1 hq).prod
  have hg n : g (n+1) = f n - f (n+1) := by
    have hn : ‖q^(n+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    simp only [g, pow_one, pow_mul, f]
    rw [r_tsum hn, R_rec hq (unit_ne hq hn), ← pow_succ, add_sub_cancel_right]
  have hf : Tendsto f atTop (𝓝 0) := by
    rw [← R_zero q]
    exact (R_joint hq (by simp)).slice.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1))
  rw [← tsum_prod_pow_eq_tsum_sigma 1 hq]
  change R q q = ∑' n : ℕ+, g n
  rw [tsum_pnat_eq_tsum_succ]
  refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
  simp_rw [hg, Finset.sum_range_sub']
  rw [show R q q = f 0 - 0 by simp [f]]
  exact tendsto_const_nhds.sub hf

end Poch



open UpperHalfPlane Poch



def theta (t z : ℂ) :=
  ex (-(z/2)) * P (ex t) (ex z) * P (ex t) (ex (t-z)) / (-(tatePeriod) * P (ex t) (ex t)^2)

variable {τ : ℍ} {z : ℂ}

lemma P_diagne (τ : ℍ) : P (ex τ) (ex τ) ≠ 0 :=
  unit_ne (ex_lt τ) (ex_lt τ)

lemma theta_den (τ : ℍ) : -(tatePeriod) * P (ex τ) (ex τ)^2 ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr tatePeriod_ne_zero) (pow_ne_zero _ (P_diagne τ))

lemma anaP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : F} {g h : F → ℂ} (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) (hn : ‖g x‖ < 1) :
    AnalyticAt ℂ (fun t => P (g t) (h t)) x :=
  (P_joint hn _).comp hg hh

lemma joint_theta (τ : ℍ) (z) : Joint theta τ z := by
  unfold Joint theta
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.1) (τ, z) := (ex_ana _).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.2) (τ, z) := (ex_ana _).comp analyticAt_snd
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (-(p.2 / 2))) (τ, z) :=
    (ex_ana _).comp (analyticAt_snd.div analyticAt_const (by norm_num)).neg
  have h4 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1 - p.2)) (τ, z) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  exact ((h3.mul (anaP h1 h2 (ex_lt τ))).mul (anaP h1 h4 (ex_lt τ))).div
    (analyticAt_const.mul ((anaP h1 h1 (ex_lt τ)).pow 2)) (theta_den τ)

private lemma theta_odd_exp (τ : ℍ) (z : ℂ) : theta τ z =
    (ex (-(z/2)) - ex (z/2)) * (P (ex τ) (ex (τ+z)) * P (ex τ) (ex (τ-z))) /
      (-(tatePeriod) * P (ex τ) (ex τ)^2) := by
  rw [theta, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add,
    ← mul_assoc, mul_one_sub, ← ex_add, show -(z/2)+z = z/2 by ring, mul_assoc]

lemma theta_neg (τ : ℍ) (z) : theta τ (-z) = -theta τ z := by
  rw [theta_odd_exp τ (-z), theta_odd_exp τ z, neg_div, neg_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]
  ring

lemma theta_zero (τ : ℍ) : theta τ 0 = 0 := by rw [theta_odd_exp]; simp

lemma theta_one (τ : ℍ) (z) : theta τ (z+1) = -theta τ z := by
        rw [theta, theta, ← sub_sub, ex_sub _ 1, ex_one, div_one, ex_add, ex_one, mul_one,
    /- -/ add_div, neg_add, ex_add, ex_neg (1/2), ex_half]
        ring

lemma theta_tau (τ : ℍ) (z) :
    theta τ (z+τ) = -ex (-(τ/2) - z) * theta τ z := by
  rw [neg_mul, ← mul_neg, ← theta_neg]
  unfold theta
  rw [show (τ:ℂ)-(z+τ) = -z by ring, sub_neg_eq_add, add_comm (τ:ℂ) z,
    show -((z+τ)/2) = (-(τ/2) - z) + -(-z/2) by ring, ex_add]
  ring

lemma P_nonzero (h : z ∉ lat τ) : P (ex τ) (ex z) ≠ 0 := by
  refine P_ne (ex_lt τ) fun n e => h ?_
  rw [← ex_nat, ← ex_add, ex_eq_one] at e
  obtain ⟨m,e⟩ := e
  refine mem_lat.mpr ⟨-(n:ℤ), m, ?_⟩
  push_cast
  rw [← e]
  ring

lemma reflected_off (h : z ∉ lat τ) : (τ:ℂ)-z ∉ lat τ := by
  intro e
  exact h (by simpa using (lat τ).sub_mem (tau_mem τ) e)

lemma theta_ne (h : z ∉ lat τ) : theta τ z ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (ex_ne _) (P_nonzero h))
    (P_nonzero (reflected_off h))) (theta_den τ)

lemma theta_zero_iff (τ : ℍ) (z) : theta τ z = 0 ↔ z ∈ lat τ := by
  refine ⟨fun h => by_contradiction fun hz => theta_ne hz h, fun hz => ?_⟩
  let f := fun z => theta τ z = 0
  have h₁ : Function.Periodic f 1 := fun w => propext (by simp [f,theta_one])
  have hτ : Function.Periodic f τ := fun w => propext (by simp [f,theta_tau])
  obtain ⟨a,b,rfl⟩ := mem_lat.mp hz
  simpa [f] using Eq.mpr (((hτ.zsmul a).add_period (h₁.zsmul b)) 0) (theta_zero τ)


def thetaUnit (t z : ℂ) :=
  ex (-(z/2)) * dslope ex 0 z * P (ex t) (ex (t+z)) * P (ex t) (ex (t-z)) /
    ((tatePeriod) * P (ex t) (ex t)^2)

lemma theta_factor (τ : ℍ) (z) : theta τ z = z * thetaUnit τ z := by
  rw [theta, thetaUnit, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add, neg_mul, div_neg]
  have e := sub_smul_dslope ex 0 z
  rw [sub_zero, smul_eq_mul, ex_zero] at e
  rw [← neg_sub, ← e]
  ring

lemma thetaUnit_zero (τ : ℍ) : thetaUnit τ 0 = 1 := by
  have := P_diagne τ
  simp [thetaUnit, (ex_deriv 0).deriv]
  field_simp

lemma ana_dslope {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (dslope f z) z :=
  let ⟨_,hp⟩ := h; ⟨_,hp.dslope_fslope⟩

lemma joint_thetaUnit (τ : ℍ) : Joint thetaUnit τ 0 := by
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ => dslope ex 0 p.2) (τ, 0) :=
    (ana_dslope (ex_ana _)).comp (f := Prod.snd) (x := ((τ:ℂ),0)) analyticAt_snd
  unfold Joint thetaUnit
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.1) (τ, 0) := (ex_ana _).comp analyticAt_fst
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (-(p.2 / 2))) (τ, 0) :=
    (ex_ana _).comp (analyticAt_snd.div analyticAt_const (by norm_num)).neg
  have hadd : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1 + p.2)) (τ, 0) :=
    (ex_ana _).comp (analyticAt_fst.add analyticAt_snd)
  have hsub : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1 - p.2)) (τ, 0) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  exact (((h3.mul hd).mul (anaP h1 hadd (ex_lt τ))).mul (anaP h1 hsub (ex_lt τ))).div
    (analyticAt_const.mul ((anaP h1 h1 (ex_lt τ)).pow 2))
    (mul_ne_zero tatePeriod_ne_zero (pow_ne_zero _ (P_diagne τ)))

lemma deriv_theta_zero (τ : ℍ) : HasDerivAt (theta τ) 1 0 := by
  rw [show theta τ = _ from funext (theta_factor τ)]
  simpa [thetaUnit_zero] using!
    (hasDerivAt_id' (0 : ℂ)).mul (joint_thetaUnit τ).slice.differentiableAt.hasDerivAt


def L (t z : ℂ) := deriv (theta t) z / theta t z

lemma L_joint (h : z ∉ lat τ) : Joint L τ z :=
  (joint_theta τ z).deriv.ana.div (joint_theta τ z).ana (theta_ne h)

lemma deriv_theta (h : z ∉ lat τ) :
    HasDerivAt (theta τ) (L τ z * theta τ z) z := by
  rw [L, div_mul_cancel₀ _ (theta_ne h)]
  exact (joint_theta τ z).slice.differentiableAt.hasDerivAt

lemma off_add (h : z ∉ lat τ) {w} (hw : w ∈ lat τ) : z+w ∉ lat τ :=
  fun e => h (by simpa using (lat τ).sub_mem e hw)

lemma off_neg (h : z ∉ lat τ) : -z ∉ lat τ := by simpa

lemma L_one (h : z ∉ lat τ) : L τ (z+1) = L τ z := by
  have d₁ := (deriv_theta (off_add h (one_lat τ))).comp_add_const z 1
  have e := d₁.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_one τ)))
  rw [theta_one, mul_neg, neg_inj] at e
  exact mul_right_cancel₀ (theta_ne h) e

lemma L_tau (h : z ∉ lat τ) : L τ (z+τ) = L τ z - (tatePeriod) := by
  have d₁ := (deriv_theta (off_add h (tau_mem τ))).comp_add_const z τ
  have d₂ := ((ex_deriv _).comp z ((hasDerivAt_id' z).const_sub (-((τ:ℂ)/2)))).neg.mul
    (deriv_theta h)
  have e := d₁.unique (d₂.congr_of_eventuallyEq (.of_forall (theta_tau τ)))
  apply mul_right_cancel₀ (theta_ne (off_add h (tau_mem τ)))
  rw [e, theta_tau]
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

lemma L_neg (h : z ∉ lat τ) : L τ (-z) = - L τ z := by
  have d := (deriv_theta (off_neg h)).comp (h := Neg.neg) z (hasDerivAt_id' z).neg
  have e := d.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_neg τ)))
  apply mul_right_cancel₀ (theta_ne h)
  rwa [theta_neg, mul_neg_one, mul_neg, neg_neg, ← neg_mul] at e


def L0 (t z : ℂ) := deriv (thetaUnit t) z / thetaUnit t z

lemma L0_joint (τ : ℍ) : Joint L0 τ 0 :=
  (joint_thetaUnit τ).deriv.ana.div (joint_thetaUnit τ).ana (by simp [thetaUnit_zero])

lemma L_regular (h : z ∉ lat τ) : L τ z = 1/z + L0 τ z := by
  have hne := theta_ne h
  rw [theta_factor] at hne
  obtain ⟨hz,hu⟩ := mul_ne_zero_iff.mp hne
  have d : DifferentiableAt ℂ (thetaUnit τ) z := by
    refine ((joint_theta τ z).slice.differentiableAt.div differentiableAt_id hz).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact ((div_eq_iff ht).mpr (by rw [theta_factor, mul_comm])).symm
  have e := (deriv_theta h).unique (((hasDerivAt_id' z).mul d.hasDerivAt).congr_of_eventuallyEq
    (.of_forall (theta_factor τ)))
  rw [theta_factor] at e
  unfold L0
  field_simp
  linear_combination e

lemma L0_zero (τ : ℍ) : L0 τ 0 = 0 := by
  have he : (fun z => L0 τ (-z)) =ᶠ[𝓝[≠] 0] fun z => - L0 τ z := by
    filter_upwards [punct_off (stdPair τ) 0] with z hz
    have h := L_neg hz
    rw [L_regular (off_neg hz), L_regular hz, div_neg] at h
    linear_combination h
  have hc := (L0_joint τ).slice.continuousAt
  have hg : ContinuousAt (fun z => L0 τ (-z)) 0 :=
    ContinuousAt.comp (g := L0 τ) (f := Neg.neg) (by simpa) (by fun_prop)
  have e := (fill_apply hg).symm.trans (fill_of_eq hc.neg he)
  simpa [CharZero.eq_neg_self_iff] using e

lemma L0_ana (h : z ∉ lat τ) : AnalyticAt ℂ (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  refine ((L_joint h).slice.sub ((analyticAt_const (v := (1 : ℂ))).div analyticAt_id hz)).congr ?_
  filter_upwards [off_lat h] with x hx
  exact sub_eq_iff_eq_add'.mpr (L_regular hx)

lemma deriv_L_reg (h : z ∉ lat τ) :
    deriv (L τ) z = - (1/z^2) + deriv (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  have d := (((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id' z) hz).add
    (L0_ana h).differentiableAt.hasDerivAt)
  simpa [div_eq_mul_inv] using (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => L_regular)).deriv

open PeriodPair


def eta (t : ℂ) := - deriv (L0 t) 0

lemma deriv_L_defect (hz : z ∉ lat τ) :
    -deriv (L τ) z - ℘[stdPair τ] z = eta τ := by
  let f x := -deriv (L τ) x - ℘[stdPair τ] x
  have hd x (hx : x ∉ lat τ) := (L_joint hx).slice.differentiableAt.hasDerivAt
  have hp w c (hw : w ∈ lat τ)
      (he : ∀ x, x ∉ lat τ → L τ (x+w) = L τ x - c) :
      Per f w := by
    intro y
    filter_upwards [punct_off (stdPair τ) y] with x hx
    have e := ((hd _ (off_add hx hw)).comp_add_const x w).unique
      (((hd x hx).sub_const c).congr_of_eventuallyEq ((off_lat hx).mono he))
    simp [f,e, per_X hw x]
  have hτ := hp τ (tatePeriod) (tau_mem τ) fun _ => L_tau
  have h1 := hp 1 0 (one_lat τ) fun _ h => by rw [sub_zero, L_one h]
  have ha x (hx : x ∉ lat τ) : AnalyticAt ℂ f x :=
    (L_joint hx).slice.deriv.neg.sub (ana_X hx)
  let g x := -deriv (L0 τ) x - (stdPair τ).weierstrassPExcept 0 x
  have hg : AnalyticAt ℂ g 0 :=
    (L0_joint τ).slice.deriv.neg.sub ((stdPair τ).analyticAt_weierstrassPExcept _)
  have he : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with x hx
    dsimp only [f,g]
    rw [deriv_L_reg hx, expand_X]
    ring
  have e := elliptic_const (stdPair τ) hτ h1 (ext_lattice (L:=stdPair τ) hτ h1
    ⟨_,hg,he⟩ (fun x hx => .analytic (ha x hx))) z 0
  rw [fill_apply (ha z hz).continuousAt, fill_of_eq hg.continuousAt he] at e
  simpa only [f,g, eta, weierstrassPExcept_zero, sub_zero] using e

private lemma dP (h : z ∉ lat τ) : HasDerivAt (fun w => P (ex τ) (ex w))
    (-(tatePeriod) * H (ex τ) (ex z) * P (ex τ) (ex z)) z := by
  convert! ((P_joint (ex_lt τ) (ex z)).slice.differentiableAt.hasDerivAt.comp
    (h := ex) z (ex_deriv z)) using 1
  unfold H
  have := P_nonzero h
  field_simp

lemma L_formula (h : z ∉ lat τ) :
    L τ z = (tatePeriod) * (-1/2 - H (ex τ) (ex z) + H (ex τ) (ex (τ-z))) := by
  have d := ((((ex_deriv _).comp z ((hasDerivAt_id' z).div_const 2).neg).mul (dP h)).mul
    ((dP (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).div_const
      (-(tatePeriod) * P (ex τ) (ex τ)^2)
  apply mul_right_cancel₀ (theta_ne h)
  rw [(deriv_theta h).unique d]
  simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, theta]
  ring

private lemma dH (h : z ∉ lat τ) :
    HasDerivAt (fun w => H (ex τ) (ex w)) ((tatePeriod) * R (ex τ) (ex z)) z := by
  convert! (((H_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := ex) z (ex_deriv z)) using 1
  unfold R; ring

lemma X_formula (h : z ∉ lat τ) : ℘[stdPair τ] z =
    (tatePeriod)^2 * (R (ex τ) (ex z) + R (ex τ) (ex (τ-z))) - eta τ := by
  have d := (((dH h).const_sub (-1/2)).add
    ((dH (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul (tatePeriod)
  have d' := (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => L_formula)).deriv
  rw [← deriv_L_defect h, d']
  ring

private lemma dR (h : z ∉ lat τ) :
    HasDerivAt (fun w => R (ex τ) (ex w)) ((tatePeriod) * S (ex τ) (ex z)) z := by
  convert! (((R_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := ex) z (ex_deriv z)) using 1
  unfold S; ring

lemma Y_formula (h : z ∉ lat τ) : ℘'[stdPair τ] z =
    (tatePeriod)^3 * (S (ex τ) (ex z) - S (ex τ) (ex (τ-z))) := by
  have d := (((dR h).add ((dR (reflected_off h)).comp z
    ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul ((tatePeriod)^2)).sub_const (eta τ)
  rw [(deriv_X h).unique (d.congr_of_eventuallyEq ((off_lat h).mono fun _ => X_formula))]
  ring

lemma eta_diag (τ : ℍ) : eta τ = (tatePeriod)^2 * (-1/12 + 2 * R (ex τ) (ex τ)) := by
  
  let f z := (stdPair τ).weierstrassPExcept 0 z + eta τ -
    (tatePeriod)^2 * (R (ex τ) (ex (z+τ)) + R (ex τ) (ex (τ-z)))
  have hc : ContinuousAt f 0 := by
    have hR (g : ℂ → ℂ) (hg : ContinuousAt g 0) (he : g 0 = τ) :
        ContinuousAt (fun t => R (ex τ) (ex (g t))) 0 :=
      ContinuousAt.comp (g := R (ex τ)) (f := fun t => ex (g t))
        (by simpa [he] using (R_joint (ex_lt τ) (P_diagne τ)).slice.continuousAt)
        ((ex_ana _).continuousAt.comp hg)
    exact (((stdPair τ).analyticAt_weierstrassPExcept 0).continuousAt.add
      continuousAt_const).sub (continuousAt_const.mul
        ((hR _ (by fun_prop) (by simp)).add (hR _ (by fun_prop) (by simp))))
  have hf z (h : z ∉ lat τ) : f z = (tatePeriod)^2 * r (ex z) - 1/z^2 := by
    dsimp [f]
    have e := X_formula h
    rw [expand_X, R_rec (ex_lt τ) (P_nonzero h), ← ex_add] at e
    linear_combination e
  
  have hd : ContinuousAt (fun z => r (-ex z)) 0 := by
    have := (ex_ana 0).continuousAt
    unfold r
    fun_prop (disch := norm_num)
  have hd₂ := punct_inj (f := (2*·)) (x := 0) (by fun_prop)
    (mul_right_injective₀ (by norm_num))
  have hn : ∀ᶠ z in 𝓝[≠] 0, 1 + ex z ≠ 0 :=
    (((ex_ana 0).continuousAt.const_add 1).eventually_ne (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have e : (fun z => f z + (tatePeriod)^2*r (-ex z)) =ᶠ[𝓝[≠] 0] fun z => 4*f (2*z) := by
    filter_upwards [punct_off (stdPair τ) 0, hn,
      hd₂.eventually (punct_off (stdPair τ) _)] with z h hne h2
    rw [hf z h, hf _ h2, two_mul z, ex_add, ← sq, ← two_mul z, mul_pow]
    have ha := (ne_next (ex_lt τ) (P_nonzero h)).1
    linear_combination (tatePeriod)^2 * r_double ha hne
  have hj : ContinuousAt (fun z => f (2*z)) 0 := ContinuousAt.comp
    (g := f) (f := (2*·)) (by simpa) (by fun_prop)
  have v := (fill_apply (hc.add (hd.const_mul ((tatePeriod)^2)))).symm.trans
    (fill_of_eq (hj.const_mul 4) e)
  norm_num [f, r] at v
  linear_combination -v/3

open EisensteinSeries

lemma eta_E2 (τ : ℍ) : eta τ = -((tatePeriod)^2) * E2 τ / 12 := by
  rw [eta_diag, R_diag (ex_lt τ), E2_eq_tsum_cexp, ex, tatePeriod]
  ring

lemma eta_G2 (τ : ℍ) : eta τ = G2 τ := by
  rw [eta_diag, R_diag (ex_lt τ), G2_eq_tsum_cexp, riemannZeta_two, tate_sq, ex, tatePeriod]
  ring

lemma ana_eta (τ : ℍ) : AnalyticAt ℂ eta (τ:ℂ) :=
  ((L0_joint τ).deriv.transp.slice).neg



lemma nearby_tau (τ : ℍ) : ∀ᶠ t : ℂ in 𝓝 (τ:ℂ), ∃ τ' : ℍ, t = τ' :=
  (eventually_mem_set.mpr
    (isOpen_upperHalfPlaneSet.mem_nhds τ.2)).mono fun t ht => ⟨⟨t,ht⟩, rfl⟩

lemma nearby_off (h : z ∉ lat τ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((τ:ℂ), z), ∃ t : ℍ, p.1 = t ∧ p.2 ∉ lat t := by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_theta τ z).ana.continuousAt.eventually_ne (theta_ne h)]
    with ⟨t,x⟩ ht he
  change ∃ t' : ℍ, t = t' at ht
  obtain ⟨t,rfl⟩ := ht
  exact ⟨t, rfl, (theta_zero_iff _ _).not.mp he⟩

lemma nearby_lat (τ : ℍ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((τ:ℂ), 0), ∃ t : ℍ, p.1 = t ∧ (p.2 ∈ lat t → p.2 = 0) := by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_thetaUnit τ).ana.continuousAt.eventually_ne (show _ ≠ 0 by simp [thetaUnit_zero])]
    with ⟨t,x⟩ ht he
  change ∃ t' : ℍ, t = t' at ht
  obtain ⟨t,rfl⟩ := ht
  refine ⟨t, rfl, fun h => ?_⟩
  have := (theta_zero_iff _ _).mpr h
  rw [theta_factor] at this
  exact (mul_eq_zero.mp this).resolve_right he

lemma X_joint (h : z ∉ lat τ) :
    Joint (fun t => ℘[stdPair (ofComplex t)]) τ z := by
  refine ((L_joint h).deriv.ana.neg.sub ((ana_eta τ).comp
    (f := Prod.fst) (x := ((τ:ℂ),z)) analyticAt_fst)).congr ?_
  filter_upwards [nearby_off h] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  simp [← deriv_L_defect hx]

lemma Y_joint (h : z ∉ lat τ) :
    Joint (fun t => ℘'[stdPair (ofComplex t)]) τ z := by
  simpa using (X_joint h).deriv

lemma X0_joint (τ : ℍ) :
    Joint (fun t => (stdPair (ofComplex t)).weierstrassPExcept 0) τ 0 := by
  refine ((L0_joint τ).deriv.ana.neg.sub ((ana_eta τ).comp
    (f := Prod.fst) (x := ((τ:ℂ),(0:ℂ))) analyticAt_fst)).congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  by_cases h : x ∈ lat s
  · obtain rfl : x = 0 := hx h
    simp [eta]
  · have e := deriv_L_defect h
    rw [deriv_L_reg h, expand_X] at e
    simp
    linear_combination e

lemma Y0_joint (τ : ℍ) :
    Joint (fun t => (stdPair (ofComplex t)).derivWeierstrassPExcept 0) τ 0 := by
  refine (X0_joint τ).deriv.ana.congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  simp
  exact ((stdPair s).eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0)
    (fun h => h.2 (hx h.1))

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair UpperHalfPlane

variable {x y z : ℂ} {τ : ℍ} {w : ℂ}

lemma hasDeriv_L (hx : x ∉ lat τ) :
    HasDerivAt (L τ) (- ℘[stdPair τ] x - eta τ) x := by
  rw [show - ℘[stdPair τ] x - eta τ = deriv (L τ) x by rw [← deriv_L_defect hx]; ring]
  exact (L_joint hx).slice.differentiableAt.hasDerivAt

lemma ne_of_off (hx : x ∉ lat τ) : x ≠ 0 := fun e => hx (e ▸ (lat τ).zero_mem)


def kron (τ : ℍ) (x w : ℂ) := theta τ (x + w) / (theta τ x * theta τ w)

namespace Kron

lemma joint (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    Joint (kron τ) x w :=
  ((joint_theta τ _).slice.comp (analyticAt_fst.add analyticAt_snd)).div
    (((joint_theta τ _).slice.comp analyticAt_fst).mul
      ((joint_theta τ _).slice.comp analyticAt_snd)) (mul_ne_zero (theta_ne hx) (theta_ne hw))

lemma symm (τ : ℍ) (x w : ℂ) : kron τ x w = kron τ w x := by
  rw [kron, kron, add_comm x, mul_comm]

lemma one (τ : ℍ) (x w : ℂ) : kron τ (x+1) w = kron τ x w := by
  simp [kron, add_right_comm x 1 w, theta_one]

lemma tau (τ : ℍ) (x w : ℂ) : kron τ (x+τ) w = ex (-w) * kron τ x w := by
  rw [kron, add_right_comm x _ w, theta_tau, theta_tau, ← sub_sub,
    sub_eq_add_neg _ w, ex_add, ← neg_mul, mul_assoc, mul_assoc,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _)), mul_div_assoc]
  rfl

def hat (τ : ℍ) (w x : ℂ) :=
  theta τ (x+w) / (thetaUnit τ x * theta τ w)

def reg (τ : ℍ) (w : ℂ) := dslope (hat τ w) 0

lemma hat_zero (hw : w ∉ lat τ) : hat τ w 0 = 1 := by
  simp [hat, thetaUnit_zero, theta_ne hw]

lemma hat_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (hat τ w) 0 :=
  ((joint_theta τ _).slice.comp (analyticAt_id.add analyticAt_const)).div
    ((joint_thetaUnit τ).slice.mul analyticAt_const)
    (mul_ne_zero (by simp [thetaUnit_zero]) (theta_ne hw))

lemma hat_div (τ : ℍ) (x w : ℂ) : kron τ x w = hat τ w x / x := by
  rw [kron, theta_factor τ x, mul_assoc, hat, div_div, mul_comm x]

lemma reg_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (reg τ w) 0 := ana_dslope (hat_ana hw)

lemma reg_zero (hw : w ∉ lat τ) : reg τ w 0 = L τ w := by
  have e := L0_zero τ
  rw [L0, thetaUnit_zero, div_one] at e
  have d := (deriv_theta (τ := τ) (z := 0+w) (by simpa)).comp_add_const 0 w
  rw [reg, dslope_same]
  refine (d.div (((joint_thetaUnit τ).slice.differentiableAt.hasDerivAt).mul_const (theta τ w))
    (by simp [thetaUnit_zero, theta_ne hw])).deriv.trans ?_
  rw [e]
  simp [thetaUnit_zero]
  have := theta_ne hw
  field_simp

lemma regular (hx : x ≠ 0) (hw : w ∉ lat τ) : kron τ x w = 1/x + reg τ w x := by
  have e := sub_smul_dslope (hat τ w) 0 x
  rw [sub_zero, smul_eq_mul, hat_zero hw] at e
  rw [hat_div, reg]
  field_simp
  linear_combination -e

def d (τ : ℍ) (x w : ℂ) := deriv (kron τ x) w

lemma hasDeriv (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (kron τ x) (d τ x w) w :=
  (joint hx hw).slice.differentiableAt.hasDerivAt

lemma hasDeriv_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (fun z => kron τ z w) (d τ w x) x := by
  simp_rw [symm τ _ w]
  exact hasDeriv hw hx

lemma d_eq (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ x w = deriv (theta τ) (x+w) / (theta τ x * theta τ w) - L τ w * kron τ x w := by
  have he := ((joint_theta τ (x+w)).slice.differentiableAt.hasDerivAt.comp_const_add x w).div
    ((deriv_theta hw).const_mul (theta τ x)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
  rw [(hasDeriv hx hw).unique he, kron]
  have := theta_ne hx; have := theta_ne hw
  field_simp

lemma d_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ w x = d τ x w + (L τ w - L τ x) * kron τ x w := by
  rw [d_eq hx hw, d_eq hw hx, symm τ w x, add_comm w x, mul_comm (theta _ w)]
  ring

lemma d_log (hx : x ∉ lat τ) (hw : w ∉ lat τ) (hs : x+w ∉ lat τ) :
    d τ x w = (L τ (x+w) - L τ w) * kron τ x w := by
  rw [d_eq hx hw, (deriv_theta hs).deriv, kron]
  ring

lemma d_one (τ : ℍ) (x w : ℂ) : d τ (x+1) w = d τ x w := by
  unfold d; rw [show kron τ (x+1) = _ from funext (one τ x)]

lemma d_tau (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ (x+τ) w = ex (-w) * (d τ x w - tatePeriod * kron τ x w) := by
  have he := ((ex_deriv _).comp w (hasDerivAt_id' w).neg).mul (hasDeriv hx hw)
  rw [(hasDeriv (off_add hx (tau_mem τ)) hw).unique
    (he.congr_of_eventuallyEq (.of_forall (tau τ x)))]
  dsimp
  ring

lemma d_regular (hw : w ∉ lat τ) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = deriv (L τ) w ∧
      (fun t => d τ t w) =ᶠ[𝓝[≠] 0] f := by
  let g (t : ℂ) := dslope (L τ) w (t+w)
  have hg : AnalyticAt ℂ g 0 :=
    (show AnalyticAt ℂ (dslope (L τ) w) (0+w) by simpa using ana_dslope (L_joint hw).slice).comp (f := (· + w))
      (analyticAt_id.add analyticAt_const)
  refine ⟨_,hg.mul (hat_ana hw), by simp [g, hat_zero hw],?_⟩

  filter_upwards [punct_off (stdPair τ) 0,
    (punct_add 0 w).eventually (punct_off (stdPair τ) _)] with t ht hs
  rw [d_log ht hw hs, ← sub_smul_dslope, add_sub_cancel_right, smul_eq_mul, hat_div]
  dsimp only [Pi.mul_apply,g]
  have := ne_of_off ht
  field_simp

private lemma kron_shift (τ : ℍ) (x y w p a : ℂ)
    (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
    kron τ (x+p) w * kron τ (y-p) w = kron τ x w * kron τ y w := by
  rw [h, mul_comm a, mul_assoc, ← h, sub_add_cancel]


lemma prod_neg (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ (-x) w = ℘[stdPair τ] w - ℘[stdPair τ] x := by
  let f t := kron τ t w * kron τ (-t) w + ℘[stdPair τ] t
  have hp p a (hl : p ∈ lat τ) (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
      Per f p := .of_periodic fun t => by
    unfold f; rw [per_X hl t, neg_add, ← sub_eq_add_neg, kron_shift _ _ _ _ _ _ h]
  have h1 := hp 1 1 (one_lat τ) fun t => by rw [one,one_mul]
  have hτ := hp _ _ (tau_mem τ) fun t => tau τ t w
  have hf t (ht : t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul
      ((joint (off_neg ht) hw).transp.slice.comp analyticAt_id.neg)).add (ana_X ht)

  have h0 : ExtHol f 0 := by
    have hg : AnalyticAt ℂ (fun t => reg τ w (-t)) 0 :=
      (show AnalyticAt ℂ (reg τ w) (-0) by simpa using reg_ana hw).comp analyticAt_id.neg
    let r t := reg τ w (-t) - reg τ w t
    have ha : AnalyticAt ℂ (dslope r 0) 0 := ana_dslope (hg.sub (reg_ana hw))
    refine ⟨_, (ha.add ((reg_ana hw).mul hg)).add
      ((stdPair τ).analyticAt_weierstrassPExcept 0), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    have he : dslope r 0 t = (reg τ w (-t) - reg τ w t) / t := by
      rw [eq_div_iff ht,mul_comm,← smul_eq_mul]
      simpa [r] using sub_smul_dslope r 0 t
    dsimp only [Pi.add_apply,Pi.mul_apply,f]
    rw [he, regular ht hw, regular (neg_ne_zero.mpr ht) hw, expand_X]
    field_simp
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_lattice (L := stdPair τ) hτ h1 h0 (fun t ht => .analytic (hf t ht))) x w
  rw [fill_apply (hf _ hx).continuousAt, fill_apply (hf _ hw).continuousAt] at e
  have hzero : kron τ (-w) w = 0 := by simp [kron,theta_zero]
  simp only [f,hzero,mul_zero,zero_add] at e
  exact eq_sub_of_add_eq e

private lemma ext_symmetric {c : ℂ} {f : ℂ → ℂ} (hτ : Per f τ) (h1 : Per f 1)
    (h0 : ExtHol f 0) (hs : ∀ t, f (c-t) = f t)
    (hf : ∀ t, t ∉ lat τ → c-t ∉ lat τ → AnalyticAt ℂ f t) :
    ∀ t, ExtHol f t := by
  have h t (ht : t ∈ lat τ) : ExtHol f t :=
    (Per.lattice hτ h1 ht).neg.translate (by simpa)
  intro t
  by_cases ht : t ∈ lat τ
  · exact h t ht
  by_cases hct : c-t ∈ lat τ
  · exact ((h _ hct).comp (g := (c-·)) (by fun_prop)
      (punct_inj (by fun_prop) sub_right_injective)).congr (.of_forall hs)
  exact .analytic (hf _ ht hct)


set_option maxHeartbeats 800000 in
lemma insert (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ y w = (L τ x + L τ y) * kron τ (x+y) w - d τ (x+y) w := by
  obtain ⟨c,rfl⟩ : ∃ c, y = c-x := ⟨x+y, by abel⟩
  rw [add_sub_cancel] at hs ⊢
  let f t := kron τ t w * kron τ (c-t) w - (L τ t + L τ (c-t)) * kron τ c w
  have sym t : f (c-t) = f t := by unfold f; rw [sub_sub_cancel, mul_comm, add_comm]
  have hp (p a b : ℂ) (hK : ∀ t, kron τ (t+p) w = a * kron τ t w)
      (hL : ∀ t, t ∉ lat τ → L τ (t+p) = L τ t - b) :
      Per f p := by
    intro u
    have ht : Tendsto (fun t => c-t-p) (𝓝[≠] u) (𝓝[≠] (c-u-p)) :=
      (punct_sub _ _).comp (punct_inj (by fun_prop) sub_right_injective)
    filter_upwards [punct_off (stdPair τ) u, ht.eventually (punct_off (stdPair τ) _)]
      with t ht hct
    have e := hL _ hct
    rw [sub_add_cancel] at e
    unfold f
    rw [← sub_sub, kron_shift _ _ _ _ _ _ hK, hL _ ht, e]; ring
  have hτ := hp _ _ _ (fun t => tau τ t w) (fun _ => L_tau)
  have h1 := hp 1 1 0 (fun t => by rw [one,one_mul]) (fun t ht => by rw [L_one ht,sub_zero])
  let k t := kron τ (c-t) w
  have hk t (ht : c-t ∉ lat τ) : AnalyticAt ℂ k t :=
    (joint ht hw).transp.slice.comp (analyticAt_const.sub analyticAt_id)
  have hl t (ht : c-t ∉ lat τ) : AnalyticAt ℂ (fun t => L τ (c-t)) t :=
    (L_joint ht).slice.comp (analyticAt_const.sub analyticAt_id)
  have hf t (ht : t ∉ lat τ) (hct : c-t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul (hk t hct)).sub
      (((L_joint ht).slice.add (hl t hct)).mul analyticAt_const)
  have hc : c-0 ∉ lat τ := by simpa
  let g t := reg τ w t * k t + dslope k 0 t - (L0 τ t + L τ (c-t)) * kron τ c w
  have hg : AnalyticAt ℂ g 0 :=
    (((reg_ana hw).mul (hk _ hc)).add (ana_dslope (hk _ hc))).sub
      (((L0_joint τ).slice.add (hl _ hc)).mul analyticAt_const)
  have eq : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with t ht
    have hn := ne_of_off ht
    have e := sub_smul_dslope k 0 t
    rw [sub_zero, smul_eq_mul, show k 0 = kron τ c w by simp [k]] at e
    unfold f g
    rw [regular hn hw, L_regular ht]
    change (_ + _) * k t - _ = _
    field_simp
    linear_combination -e
  have dg : g 0 = -d τ c w := by
    have dk := ((hasDeriv_swap hc hw).comp (h := (c-·)) 0 ((hasDerivAt_id' (0 : ℂ)).const_sub c))
    have dk' : deriv k 0 = -d τ w c := by
      simpa using! dk.deriv
    unfold g
    rw [dslope_same, dk', d_swap hs hw, reg_zero hw, sub_zero, L0_zero,
      show k 0 = kron τ c w by simp [k]]
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_symmetric hτ h1 ⟨_,hg,eq⟩ sym hf) x 0
  rw [fill_apply (hf _ hx hy).continuousAt, fill_of_eq hg.continuousAt eq, dg] at e
  exact sub_eq_iff_eq_add'.mp e

end Kron



namespace Chord


def m (τ : ℍ) (x y : ℂ) := 2 * (L τ (x+y) - L τ x - L τ y)

lemma symm (τ : ℍ) (x y : ℂ) : m τ x y = m τ y x := by
  rw [m,m,add_comm x]; ring

open Kron

lemma slope (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] x - ℘'[stdPair τ] y =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] y) := by
  have hn := off_neg hy
  have dx := ((hasDeriv hy hx).mul (hasDeriv hn hx)).unique
    (((deriv_X hx).sub_const _).congr_of_eventuallyEq ((off_lat hx).mono fun _ => prod_neg hy))
  have dy := ((hasDeriv_swap hy hx).mul
    ((hasDeriv_swap hn hx).comp y (hasDerivAt_id' y).neg)).unique
    (((deriv_X hy).const_sub _).congr_of_eventuallyEq ((off_lat hy).mono fun _ ht => prod_neg ht hx))
  rw [← prod_neg hy hx,←dx,sub_eq_add_neg,←dy,d_swap hn hx,d_swap hy hx,
    d_log hy hx (add_comm x y ▸ hs),L_neg hy,add_comm y x,m]
  dsimp
  ring

lemma dm (hx : x ∉ lat τ) (hs : x+y ∉ lat τ) :
    HasDerivAt (fun t => m τ t y) (2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y))) x := by
  convert! ((((hasDeriv_L hs).comp_add_const x y).sub (hasDeriv_L hx)).sub_const (L τ y)).const_mul 2 using 1
  ring

lemma tangent (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    6 * ℘[stdPair τ] x ^ 2 - (stdPair τ).g₂ / 2 =
      2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) * (℘[stdPair τ] x - ℘[stdPair τ] y) +
        m τ x y * ℘'[stdPair τ] x := by
  refine ((deriv_Y hx).sub_const (℘'[stdPair τ] y)).unique
    (((dm hx hs).mul ((deriv_X hx).sub_const _)).congr_of_eventuallyEq ?_)
  filter_upwards [off_lat hx, (continuousAt_id.add continuousAt_const).eventually (off_lat hs)]
    with t ht hty
  exact slope ht hy hty

private lemma X_add_aux (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ)
    (h : ℘[stdPair τ] x ≠ ℘[stdPair τ] y) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  have d := tangent hy hx (add_comm x y ▸ hs)
  rw [add_comm y x, symm] at d
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination (tangent hx hy hs - d + m τ x y * slope hx hy hs) / 4

lemma X_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  refine (fill_apply (f := fun t => ℘[stdPair τ] (t+y)) (x := x)
    ((deriv_X hs).comp_add_const x y).continuousAt).symm.trans ?_
  refine fill_of_eq (g := fun t => m τ t y ^ 2 / 4 - ℘[stdPair τ] t - ℘[stdPair τ] y) ?_ ?_
  · exact ((((dm hx hs).continuousAt.pow 2).div_const 4).sub (ana_X hx).continuousAt).sub
      continuousAt_const
  filter_upwards [punct_off (stdPair τ) x,
    (punct_add x y).eventually (punct_off (stdPair τ) _),
    (punct_sub x y).eventually (punct_off (stdPair τ) _)] with t ht h₁ h₂
  exact X_add_aux ht hy h₁ fun e => (X_eq_iff ht hy).mp e |>.elim h₂ h₁

lemma Y_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] (x+y) =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) - ℘'[stdPair τ] x := by
  have e : x + -(x+y) = -y := by abel
  have hm : m τ x (-(x+y)) = m τ x y := by
    rw [m,m,e,L_neg hy,L_neg hs]
    ring
  rw [← hm, ← weierstrassP_neg _ (x+y), ← slope hx (off_neg hs) (by rw [e]; exact off_neg hy),
    derivWeierstrassP_neg]
  ring

end Chord

structure IsChord (p x y x' y' x'' y'' m : ℂ) : Prop where
  slope : y - y' = m * (x - x')
  tangent : x = x' → 6 * x ^ 2 - p / 2 = m * y
  X : x'' = m^2 / 4 - x - x'
  Y : y'' = m * (x - x'') - y

lemma IsChord.scale {p x y x' y' x'' y'' m a : ℂ}
    (h : IsChord p x y x' y' x'' y'' m) (ha : a ≠ 0) :
    IsChord (p/a^4) (x/a^2) (y/a^3) (x'/a^2) (y'/a^3) (x''/a^2) (y''/a^3) (m/a) where
  slope := by rw [← sub_div, h.slope, ← sub_div]; ring
  tangent he := by
    have := h.tangent ((div_left_inj₀ (pow_ne_zero 2 ha)).mp he)
    linear_combination (norm := ring) this / a^4
  X := by rw [h.X]; ring
  Y := by rw [h.Y]; ring

variable {S : PeriodPair}

lemma exists_chord (hx : x ∉ S.lattice) (hy : y ∉ S.lattice) (hs : x+y ∉ S.lattice) :
    ∃ m, IsChord S.g₂ (℘[S] x) (℘'[S] x) (℘[S] y) (℘'[S] y) (℘[S] (x+y)) (℘'[S] (x+y)) m := by
  obtain ⟨τ,a,h⟩ := exists_scale_std S
  obtain ⟨x,rfl⟩ : ∃ t, x = a*t := ⟨_,(mul_div_cancel₀ x h.ne).symm⟩
  obtain ⟨y,rfl⟩ : ∃ t, y = a*t := ⟨_,(mul_div_cancel₀ y h.ne).symm⟩
  rw [← mul_add] at hs ⊢
  rw [h.mem] at hx hy hs
  simp_rw [h.X,h.Y,h.g₂]
  refine ⟨_, IsChord.scale ⟨Chord.slope hx hy hs, fun e => ?_,
    Chord.X_add hx hy hs, Chord.Y_add hx hy hs⟩ h.ne⟩
  rw [Chord.tangent hx hy hs, e, sub_self, mul_zero, zero_add]

lemma punct_X (hy : y ∉ S.lattice) (x) :
    ∀ᶠ t in 𝓝[≠] x, ℘[S] t ≠ ℘[S] y := by
  filter_upwards [punct_off S x,
    (punct_add x y).eventually (punct_off S _),
    (punct_sub x y).eventually (punct_off S _)] with t ht h₁ h₂ e
  exact (X_eq_iff ht hy).mp e |>.elim h₂ h₁

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Cord -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve


open OAI.NumberTheory.Transcendence UpperHalfPlane Filter Topology
open ZMod (stdAddChar)


private def strip (τ : ℍ) (z : ℂ) :=
  -tatePeriod * ex (z/2) * theta τ z

private lemma strip_eq (τ : ℍ) (z : ℂ) :
    strip τ z = Poch.P (ex τ) (ex z) * Poch.P (ex τ) (ex (τ-z)) /
      Poch.P (ex τ) (ex τ)^2 := by
  rw [strip, theta, ex_neg]
  field_simp [tatePeriod_ne_zero, ex_ne]

private lemma strip_sub {τ : ℍ} {x y : ℂ} (hx : x ∉ lat τ) (hy : y ∉ lat τ) :
    weierX τ x - weierX τ y = ex x *
      (strip τ (x+y) * strip τ (y-x) / (strip τ x * strip τ y)^2) := by
  rw [weierX, weierX, ← sub_div, ← neg_sub, ← Kron.prod_neg hx hy, kron, kron,
    theta_neg, add_comm (-x), ← sub_eq_add_neg]
  unfold strip
  have e : ex x = ex (x/2)^2 := by rw [sq, ← ex_add, add_halves]
  rw [add_div, ex_add, sub_div, ex_sub, e]
  field_simp [tatePeriod_ne_zero, ex_ne, theta_ne hx, theta_ne hy]

variable {N : ℕ} {P Q : Col N}

lemma asRow_zero : asRow (0 : Col N) = 0 := row_ext (neg_zero) rfl

lemma asRow_add (P Q : Col N) : asRow (P+Q) = asRow P + asRow Q :=
  row_ext (neg_add _ _) rfl

lemma asRow_neg (P : Col N) : asRow (-P) = -asRow P := row_ext rfl rfl

lemma asRow_injective : Function.Injective (@asRow N) :=
  fun _ _ e => Prod.ext (congrFun e 1) (neg_injective (congrFun e 0))

lemma asRow_ne (hP : P ≠ 0) : asRow P ≠ 0 := asRow_zero ▸ asRow_injective.ne hP


structure Apart {N} (P Q : Col N) : Prop where
  left : P ≠ 0
  right : Q ≠ 0
  sum : P + Q ≠ 0
  diff : P - Q ≠ 0

lemma Apart.symm (h : Apart P Q) : Apart Q P where
  left := h.right
  right := h.left
  sum := add_comm P Q ▸ h.sum
  diff := neg_sub P Q ▸ neg_ne_zero.mpr h.diff

lemma Apart.neg_left (h : Apart P Q) : Apart (-P) Q where
  left := neg_ne_zero.mpr h.left
  right := h.right
  sum := by rw [add_comm, ← sub_eq_add_neg]; exact h.symm.diff
  diff := by rw [← neg_add']; exact neg_ne_zero.mpr h.sum


def spanZ (a : ZMod N) : ℕ := min a.val (-a).val

lemma spanZ_neg (a : ZMod N) : spanZ (-a) = spanZ a := by
  rw [spanZ, spanZ, neg_neg, min_comm]

variable [NeZero N]

lemma tx_neg (hP : P ≠ 0) : tx (-P) = tx P := by
  funext τ
  exact (torsionX_eq (asRow_ne (neg_ne_zero.mpr hP)) (asRow_ne hP) τ).mpr
    (Or.inr (by rw [asRow_neg, neg_add_cancel]))

lemma Apart.tx_ne (h : Apart P Q) (τ : ℍ) : (tx P - tx Q) τ ≠ 0 := by
  rw [Pi.sub_apply, sub_ne_zero, tx, tx, Ne,
    torsionX_eq (asRow_ne h.left) (asRow_ne h.right), ← asRow_add]
  exact not_or.mpr ⟨asRow_injective.ne (sub_ne_zero.mp h.diff), asRow_ne h.sum⟩

omit [NeZero N] in
lemma spanZ_zero : spanZ (0 : ZMod N) = 0 := by simp [spanZ]

omit [NeZero N] in
lemma spanZ_eq_zero (a : ZMod N) : spanZ a = 0 ↔ a = 0 := by
  rw [← nonpos_iff_eq_zero, spanZ, min_le_iff]; simp [ZMod.val_eq_zero]

lemma spanZ_half (a : ZMod N) : spanZ a + spanZ a ≤ N := by
  by_cases ha : a = 0
  · simp [ha, spanZ_zero]
  have : NeZero a := ⟨ha⟩
  rw [spanZ, ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt a
  omega

lemma dewdrop_ne (hP : P ≠ 0) : dewdrop P ≠ 0 := by
  rw [dewdrop]
  split
  next e =>
    rw [sub_ne_zero, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N))]
    exact ZMod.injective_stdAddChar.ne (fun h => hP (Prod.ext h.symm e))
  exact one_ne_zero

variable (v : AbsoluteValue ℂ ℝ)

lemma v_char (a : ZMod N) : v (stdAddChar a) = 1 := by
  apply (pow_left_strictMonoOn₀ (NeZero.ne N)).injOn (v.nonneg _) zero_le_one
  dsimp only
  rw [← map_pow, char_pow, map_one, one_pow]

lemma v_dewdrop_neg (P : Col N) : v (dewdrop (-P)) = v (dewdrop P) := by
  simp only [dewdrop, Prod.snd_neg, neg_eq_zero]
  split
  · rw [Prod.fst_neg, AddChar.map_neg_eq_inv]
    have hn : stdAddChar P.1 ≠ 0 := v.pos_iff.mp (by rw [v_char]; positivity)
    rw [show 1 - (stdAddChar P.1)⁻¹ = -(1 - stdAddChar P.1) / stdAddChar P.1 by
      field_simp; ring, map_div₀, v_char, v.map_neg, div_one]
  · rfl


def bead (P Q : Col N) : ℝ :=
  v (dewdrop (P+Q)) * v (dewdrop (P-Q)) /
    (v (dewdrop P) * v (dewdrop Q))^2

lemma bead_symm (P Q : Col N) : bead v Q P = bead v P Q := by
  rw [bead, bead, add_comm Q, ← neg_sub P Q, v_dewdrop_neg, mul_comm (v (dewdrop Q))]

lemma bead_neg (P Q : Col N) : bead v (-P) Q = bead v P Q := by
  rw [bead_symm v Q (-P), bead_symm v Q P, bead, bead, ← sub_eq_add_neg,
    sub_neg_eq_add, v_dewdrop_neg, mul_comm]

private structure Offset (P : Col N) (x : ℍ → ℂ) (i : ℕ) : Prop where
  index : (i : ZMod N) = -P.2
  phase (τ : ℍ) : ex (x τ) = stdAddChar P.1 * q N τ ^ i

private lemma offset_arg (P : Col N) :
    Offset P (arg (asRow P)) (-P.2).val :=
  ⟨ZMod.natCast_zmod_val _, ex_arg (asRow P)⟩

variable {x y : ℍ → ℂ} {i k : ℕ}

private lemma Offset.add (hx : Offset P x i) (hy : Offset Q y k) :
    Offset (P+Q) (x+y) (i+k) where
  index := by rw [Nat.cast_add, hx.index, hy.index, Prod.snd_add, neg_add]
  phase τ := by rw [Pi.add_apply, ex_add, hx.phase, hy.phase, Prod.fst_add,
    AddChar.map_add_eq_mul, pow_add]; ring

private lemma Offset.sub (hx : Offset P x i) (hy : Offset Q y k) (hik : k ≤ i) :
    Offset (P-Q) (x-y) (i-k) where
  index := by rw [Nat.cast_sub hik, hx.index, hy.index, Prod.snd_sub]; abel
  phase τ := by
    rw [Pi.sub_apply, ex_sub, hx.phase, hy.phase, Prod.fst_sub, sub_eq_add_neg P.1,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, pow_sub₀ _ (q_ne _ _)]
    · ring
    exact hik

private lemma offset_id : Offset (0 : Col N) (fun τ => τ) N where
  index := by simp
  phase τ := by
    rw [Prod.fst_zero, AddChar.map_zero_eq_one, one_mul, q_pow]
    simpa [q] using ex_q (↑(1:ℕ)) τ

private lemma Offset.poch (hx : Offset P x i) :
    Tendsto (fun τ : ℍ => Poch.P (ex τ) (ex (x τ))) atImInfty
      (𝓝 (if i = 0 then dewdrop P else 1)) := by
  have H {P : Col N} {x i} (hh : Offset P x i) :
      Tendsto (fun τ => ex (x τ)) atImInfty (𝓝 (stdAddChar P.1 * 0^i)) := by
    simp_rw [hh.phase]
    exact ((tendsto_q_zero N).pow _).const_mul _
  have h := H (offset_id (N := N))
  rw [zero_pow (NeZero.ne N), mul_zero] at h
  have l := ((Poch.P_joint (q := 0) (by simp) _).ana.continuousAt.tendsto.comp
    (h.prodMk_nhds (H hx)))
  dsimp only [Function.comp_def] at l
  rw [Poch.zero_P] at l
  split
  next hi =>
    have hz : P.2 = 0 := neg_eq_zero.mp (by rw [← hx.index, hi, Nat.cast_zero])
    rw [dewdrop, ite_eq_left hz]
    simpa [hi] using l
  next hi => simpa [hi] using l

private lemma Offset.strip_lim (hx : Offset P x i) (hi : i ≤ N) :
    ∃ a, v a = v (dewdrop P) ∧
      Tendsto (fun τ : ℍ => strip τ (x τ)) atImInfty (𝓝 a) := by
  have hd := (offset_id (N := N)).poch
  have hn := NeZero.ne N
  rw [ite_eq_right hn] at hd
  simp_rw [strip_eq]
  refine ⟨_, ?_, (hx.poch.mul (offset_id.sub hx hi).poch).div
    (hd.pow 2) (by simp)⟩
  rw [one_pow, div_one, zero_sub]
  rcases hi.eq_or_lt with rfl | h
  · rw [ite_eq_right hn, tsub_self, ite_eq_left rfl, one_mul, v_dewdrop_neg]
  rw [ite_eq_right (by omega : N-i ≠ 0), mul_one]
  split
  · rfl
  next hi =>
    have hp : P.2 ≠ 0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) h)
        ((ZMod.natCast_eq_zero_iff ..).mp (by rw [hx.index, e, neg_zero]))
    rw [dewdrop, ite_eq_right hp]

lemma Apart.bead_pos (h : Apart P Q) : 0 < bead v P Q :=
  div_pos (mul_pos (v.pos (dewdrop_ne h.sum)) (v.pos (dewdrop_ne h.diff)))
    (pow_pos (mul_pos (v.pos (dewdrop_ne h.left)) (v.pos (dewdrop_ne h.right))) 2)


def Cord (P Q : Col N) : Prop :=
  ∃ a, v a = bead v P Q ∧
    Tendsto (fun τ : ℍ => (tx P - tx Q) τ / q N τ ^ min (spanZ P.2) (spanZ Q.2))
      atImInfty (𝓝 a)

private lemma cord_base (h : Apart P Q)
    (hp : (-P.2).val = spanZ P.2) (hq : (-Q.2).val = spanZ Q.2)
    (hle : spanZ P.2 ≤ spanZ Q.2) : Cord v P Q := by
  have hx := offset_arg P
  have hy := offset_arg Q
  rw [hp] at hx
  rw [hq] at hy
  have := spanZ_half Q.2
  obtain ⟨a, ha, la⟩ := hx.strip_lim v (by omega)
  obtain ⟨b, hb, lb⟩ := hy.strip_lim v (by omega)
  obtain ⟨c, hc, lc⟩ := (hx.add hy).strip_lim v (by omega)
  obtain ⟨d, hd, ld⟩ := (hy.sub hx hle).strip_lim v (by omega)
  have ha₀ : a ≠ 0 := v.pos_iff.mp (ha.symm ▸ v.pos (dewdrop_ne h.left))
  have hb₀ : b ≠ 0 := v.pos_iff.mp (hb.symm ▸ v.pos (dewdrop_ne h.right))
  refine ⟨_, ?_, (((lc.mul ld).div ((la.mul lb).pow 2)
    (pow_ne_zero _ (mul_ne_zero ha₀ hb₀))).const_mul (stdAddChar P.1)).congr ?_⟩
  · rw [map_mul, v_char, one_mul, map_div₀, map_pow, map_mul, map_mul, ha, hb, hc, hd,
      ← neg_sub P Q, v_dewdrop_neg, bead]
  · intro τ
    change _ = (weierX τ (arg (asRow P) τ) - weierX τ (arg (asRow Q) τ)) / _
    rw [strip_sub (arg_not_mem (asRow_ne h.left) τ)
      (arg_not_mem (asRow_ne h.right) τ), hx.phase, min_eq_left hle,
      mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (q_ne _ _))]
    rfl

lemma Cord.symm {v : AbsoluteValue ℂ ℝ} (h : Cord v P Q) : Cord v Q P := by
  obtain ⟨a, ha, l⟩ := h
  refine ⟨-a, by rw [v.map_neg, bead_symm, ha], l.neg.congr (fun τ => ?_)⟩
  rw [← neg_div, ← Pi.neg_apply, neg_sub, min_comm]

private lemma cord_orient (P : Col N) :
    ∃ R : Col N, (-R.2).val = spanZ R.2 ∧
      (∀ {Q}, Apart P Q → Apart R Q ∧ (Cord v R Q → Cord v P Q)) := by
  rcases le_total (-P.2).val P.2.val with h | h
  · exact ⟨P, (min_eq_right h).symm, fun h => ⟨h, id⟩⟩
  refine ⟨-P, ?_, fun {Q} h => ⟨h.neg_left, ?_⟩⟩
  · rw [Prod.snd_neg, spanZ_neg, neg_neg, spanZ, min_eq_left h]
  · rw [Cord, bead_neg, tx_neg h.left, Prod.snd_neg, spanZ_neg]
    exact id

theorem Apart.cord (h : Apart P Q) : Cord v P Q := by
  obtain ⟨R,hR,f⟩ := cord_orient v P
  obtain ⟨S,hS,g⟩ := cord_orient v Q
  have e := g (f h).1.symm
  apply (f h).2
  apply Cord.symm
  apply e.2
  rcases le_total (spanZ S.2) (spanZ R.2) with l | l
  · exact cord_base v e.1 hS hR l
  · exact (cord_base v e.1.symm hR hS l).symm

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Wired -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane LaurentSeries

structure Wired (N : ℕ) (K : Subfield ℂ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  weak : Weak N k f
  fixed (σ : Gal(ℂ/ℚ)) (h : ∀ c ∈ K, σ c = c) :
    MCurve.auto σ.toRingEquiv (expansion N f) = expansion N f

variable {N : ℕ} {K : Subfield ℂ} {k l : ℤ} {f g : ℍ → ℂ}

namespace Wired

lemma coeff (hf : Wired N K k f) (i) : (expansion N f).coeff i ∈ K := by
  apply mem_of_fixed
  intro σ h
  change σ.toRingEquiv _ = _
  rw [← auto_coeff, hf.fixed σ h]

lemma of_coeff (hf : Weak N k f) (h : ∀ i, (expansion N f).coeff i ∈ K) :
    Wired N K k f := by
  refine ⟨hf, fun σ hs => ?_⟩
  ext i
  rw [auto_coeff]
  exact hs _ (h i)

lemma cast (hf : Wired N K k f) (e : k = l) : Wired N K l f := e ▸ hf

variable [NeZero N]

lemma fiber (hf : Wired N K 0 f) : shape f ∈ fiber N K :=
  mem_fiber.mpr ⟨shape_full hf.weak, ((Reads.of_shape hf.weak).based_iff K).mpr hf.coeff⟩

lemma level (hf : Wired N K k f) {M} [NeZero M] (d : N ∣ M) :
    Wired M K k f where
  weak := hf.weak.mono d
  fixed σ h := by
    obtain ⟨t,rfl⟩ := d
    let m : ℕ+ := ⟨t, Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (N*t)))⟩
    apply widen_inj (N*(m:ℕ))
    change widen (N*(m:ℕ)) (MCurve.auto σ.toRingEquiv (expansion (N*(m:ℕ)) f)) =
      widen _ (expansion (N*(m:ℕ)) f)
    rw [widen_auto, (hf.weak.has.expand m).eq, widen_expand, ← widen_auto, hf.fixed σ h]

lemma C {c : ℂ} (h : c ∈ K) : Wired N K 0 (fun _ => c) := by
  apply of_coeff (Weak.const _)
  intro i
  rw [(HasExpansion.C c).eq, HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · exact h
  · exact zero_mem _

lemma zero : Wired N K k 0 := by
  apply of_coeff Weak.zero
  intro i
  rw [HasExpansion.zero.eq, HahnSeries.coeff_zero]
  exact zero_mem _

lemma add (hf : Wired N K k f) (hg : Wired N K k g) :
    Wired N K k (f + g) where
  weak := hf.weak.add hg.weak
  fixed σ h := by
    rw [(hf.weak.has.add hg.weak.has).eq, map_add, hf.fixed σ h, hg.fixed σ h]

lemma sub (hf : Wired N K k f) (hg : Wired N K k g) :
    Wired N K k (f - g) where
  weak := hf.weak.sub hg.weak
  fixed σ h := by
    rw [(hf.weak.has.sub hg.weak.has).eq, map_sub, hf.fixed σ h, hg.fixed σ h]

lemma mul (hf : Wired N K k f) (hg : Wired N K l g) :
    Wired N K (k+l) (f * g) where
  weak := hf.weak.mul hg.weak
  fixed σ h := by
    rw [(hf.weak.has.mul hg.weak.has).eq, map_mul, hf.fixed σ h, hg.fixed σ h]

lemma div (hf : Wired N K k f) (hg : Wired N K l g) (hn : ∀ z, g z ≠ 0) :
    Wired N K (k-l) (f / g) where
  weak := hf.weak.div hg.weak hn
  fixed σ h := by
    rw [(hf.weak.has.div hg.weak.has).eq, map_div₀, hf.fixed σ h, hg.fixed σ h]

lemma pow (hf : Wired N K k f) (n : ℕ) : Wired N K (k*n) (f^n) where
  weak := hf.weak.pow _
  fixed σ h := by rw [(hf.weak.has.pow n).eq, map_pow, hf.fixed σ h]

lemma inv (hf : Wired N K k f) (hn : ∀ z, f z ≠ 0) : Wired N K (-k) f⁻¹ where
  weak := hf.weak.inv hn
  fixed σ h := by rw [hf.weak.has.inv.eq, map_inv₀, hf.fixed σ h]

end Wired

variable [Weighted] [NeZero N] {P Q R S : Col N}

lemma wired_torsion (hK : HasRoots K N) {k : ℕ} (hk : k = 2 ∨ k = 3)
    {v : Row N} (hv : v ≠ 0) : Wired N K k (torsion k v) where
  weak := weak_torsion hk hv
  fixed σ h := by
    have e : Matrix.vecMul v (MCurve.diag 1) = v :=
      row_ext (diag_zero _) (by rw [diag_one, Units.val_one, mul_one])
    rw [auto_torsion _ hk hv, cyc_fixed hK h, e]

lemma wired_tx (hK : HasRoots K N) (hP : P ≠ 0) : Wired N K 2 (tx P) :=
  wired_torsion hK (Or.inl rfl) (asRow_ne hP)

lemma weak_tx (hP : P ≠ 0) : Weak N 2 (tx P) := (wired_tx (HasRoots.top _) hP).weak

lemma Apart.wired (h : Apart P Q) (hK : HasRoots K N) :
    Wired N K 2 (tx P - tx Q) := (wired_tx hK h.left).sub (wired_tx hK h.right)

lemma wired_ratio (hK : HasRoots K N) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    Wired N K 0 ((tx P - tx Q) / (tx R - tx S)) :=
  ((wired_tx hK hP).sub (wired_tx hK hQ)).div (d.wired hK) d.tx_ne

lemma weak_ratio (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    Weak N 0 ((tx P - tx Q) / (tx R - tx S)) :=
  (wired_ratio (HasRoots.top _) hP hQ d).weak

lemma ratio_mem (hK : HasRoots K N) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    ratio P Q R S ∈ fiber N K :=
  (wired_ratio hK hP hQ d).fiber

lemma ratio_full (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    ratio P Q R S ∈ full N := shape_full (weak_ratio hP hQ d)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Gauss -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open HahnSeries
variable {v : AbsoluteValue ℂ ℝ}

lemma nonarch_sum {A : Type*} [Field A] {w : AbsoluteValue A ℝ}
    (h : IsNonarchimedean w) {ι : Type*} {s : Finset ι} {f : ι → A}
    {C : ℝ} (hn : 0 ≤ C) (hf : ∀ i ∈ s, w (f i) ≤ C) :
    w (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rwa [Finset.sum_empty, map_zero]
  obtain ⟨i,hi,he⟩ := h.finset_image_add_of_nonempty f hs
  exact he.trans (hf i hi)


structure Peak (v : AbsoluteValue ℂ ℝ) (s : Series) (a : ℝ) : Prop where
  upper (i : ℚ) : v (s.coeff i) ≤ a
  attain : ∃ i, v (s.coeff i) = a

namespace Peak

variable {s t : Series} {a b : ℝ}

lemma least (h : Peak v s a) (hb : ∀ i, v (s.coeff i) ≤ b) : a ≤ b := by
  obtain ⟨i,rfl⟩ := h.attain
  exact hb i

lemma unique (h : Peak v s a) (h' : Peak v s b) : a = b :=
  le_antisymm (h.least h'.upper) (h'.least h.upper)

lemma nonneg (h : Peak v s a) : 0 ≤ a := (v.nonneg _).trans (h.upper 0)

lemma pos (h : Peak v s a) (hn : s ≠ 0) : 0 < a :=
  (v.pos (coeff_order_eq_zero.not.mpr hn)).trans_le (h.upper _)

lemma const (c : ℂ) : Peak v (C c) (v c) where
  upper i := by
    rw [C_apply, coeff_single]
    split
    · exact le_rfl
    rw [map_zero]
    exact v.nonneg _
  attain := ⟨0, by rw [C_apply, coeff_single_same]⟩

lemma zero : Peak v 0 0 := by simpa using (const (v := v) 0)

lemma first (h : Peak v s a) (ha : 0 < a) :
    ∃ i ∈ s.support, v (s.coeff i) = a ∧ ∀ j < i, v (s.coeff j) < a := by
  let I := {i | v (s.coeff i) = a}
  have hs : I ⊆ s.support :=
    fun _ e => v.pos_iff.mp (ha.trans_eq (Eq.symm e))
  have hw := s.isWF_support.mono hs
  have hm := hw.min_mem h.attain
  exact ⟨_, hs hm, hm, fun j hj => lt_of_le_of_ne (h.upper j)
    (fun e => (not_le.mpr hj) (hw.min_le h.attain e))⟩

lemma mul (h : Peak v s a) (h' : Peak v t b) (hv : IsNonarchimedean v) :
    Peak v (s*t) (a*b) := by
  constructor
  · intro k
    rw [coeff_mul]
    refine nonarch_sum hv (mul_nonneg h.nonneg h'.nonneg) fun _ _ => ?_
    rw [map_mul]
    exact mul_le_mul (h.upper _) (h'.upper _) (v.nonneg _) h.nonneg
  by_cases hs : s = 0
  · subst s
    rw [h.unique zero, zero_mul, zero_mul]
    exact zero.attain
  by_cases ht : t = 0
  · subst t
    rw [h'.unique zero, mul_zero, mul_zero]
    exact zero.attain
  have ha := h.pos hs
  have hb := h'.pos ht
  obtain ⟨i,hi,ei,h₁⟩ := h.first ha
  obtain ⟨j,hj,ej,h₂⟩ := h'.first hb
  refine ⟨i+j, ?_⟩
  rw [coeff_mul, hv.apply_sum_eq_of_lt (fun x => s.coeff x.1 * t.coeff x.2) v.map_neg
    ((Finset.mem_antidiagonal (x := (i,j))).mpr ⟨hi,hj,rfl⟩), map_mul, ei, ej]
  rintro ⟨k,l⟩ hm hn
  have e : k+l = i+j := (Finset.mem_antidiagonal.mp hm).2.2
  dsimp
  rw [map_mul, map_mul, ei, ej]
  rcases lt_trichotomy k i with hk | rfl | hk
  · calc
      _ ≤ v (s.coeff k) * b := by gcongr; exact h'.upper _
      _ < _ := mul_lt_mul_of_pos_right (h₁ k hk) hb
  · exact (hn (Prod.ext rfl (add_left_cancel e))).elim
  · have hl : l < j := by
      by_contra! hh
      exact (add_lt_add_of_lt_of_le hk hh).ne e.symm
    calc
      _ ≤ a * v (t.coeff l) := by gcongr; exact h.upper _
      _ < _ := mul_lt_mul_of_pos_left (h₂ l hl) ha

end Peak

variable [Weighted] {x : X}

lemma Light.exists_peak (hx : Light x) (hv : IsNonarchimedean v) :
    ∃ a, Peak v (qxp x) a := by
  classical
  obtain ⟨s,hs,h⟩ := hx.coeff_fin
  obtain ⟨c,hc,hm⟩ := (insert ((qxp x).coeff 0) s).exists_max_image v
    (Finset.insert_nonempty ..)
  have hn : c ∈ Set.range (qxp x).coeff :=
    (Finset.mem_insert.mp hc).elim (fun e => ⟨_, e.symm⟩) (fun e => hs e)
  obtain ⟨i,rfl⟩ := hn
  refine ⟨_, fun j => ?_, i, rfl⟩
  have hj := h j
  generalize (qxp x).coeff j = d at *
  induction hj using Submodule.span_induction with
  | mem z hz => exact hm z (Finset.mem_insert_of_mem hz)
  | zero => rw [map_zero]; exact v.nonneg _
  | add _ _ _ _ ha hb => exact (hv _ _).trans (max_le ha hb)
  | smul n z _ ih =>
    rw [zsmul_eq_mul, map_mul]
    have hn : v (n : ℂ) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) v.map_one v.map_neg hv
    exact (mul_le_of_le_one_left (v.nonneg _) hn).trans ih

lemma gauss_shapes (hv : IsNonarchimedean v) : OnShapes v (gaussV v) := by
  let g (x) := Classical.epsilon fun a => Peak v (qxp x) a
  have spec (x) (hx : Light x) : Peak v (qxp x) (g x) :=
    Classical.epsilon_spec (hx.exists_peak hv)
  obtain ⟨w,nw,he⟩ := extend_abs g
    ((spec _ .zero).unique (by rw [map_zero]; exact .zero))
    ((spec _ .one).unique (by simpa using Peak.const (v := v) 1))
    (fun x hx hn => (spec x hx).pos ((map_ne_zero qxp).mpr hn))
    (fun x y hx hy => (spec _ (hx.mul hy)).unique (by
      rw [map_mul]; exact (spec x hx).mul (spec y hy) hv))
    (fun x y hx hy => (spec _ (hx.add hy)).least (fun i => by
      rw [map_add, coeff_add]
      exact (hv _ _).trans (max_le_max ((spec x hx).upper i) ((spec y hy).upper i))))
  apply gaussV_spec
  refine ⟨w,nw,fun f hf => ?_⟩
  rw [he _ hf.light]
  have hp := spec _ hf.light
  refine ⟨hp.attain, ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hp.upper i

lemma gauss_nonarch (hv : IsNonarchimedean v) : IsNonarchimedean (gaussV v) :=
  (gauss_shapes hv).1

lemma Light.peak (hx : Light x) (hv : IsNonarchimedean v) :
    Peak v (qxp x) (gaussV v x) := by
  obtain ⟨f,hf,rfl⟩ := hx
  have p := (gauss_shapes hv).2 f hf
  exact ⟨fun i => p.2 ⟨i,rfl⟩, p.1⟩

lemma gauss_const (hv : IsNonarchimedean v) (c) :
    gaussV v (constX c) = v c :=
  ((Light.const c).peak hv).unique (by rw [qxp_constX]; exact .const _)

lemma gauss_value (hv : IsNonarchimedean v) {K} (hx : x ∈ based K) :
    ∃ c ∈ K, gaussV v x = v c := by
  obtain ⟨a,ha,b,hb,ha',hb',_,rfl⟩ := based_light hx
  obtain ⟨i,hi⟩ := (ha'.peak hv).attain
  obtain ⟨j,hj⟩ := (hb'.peak hv).attain
  exact ⟨_, div_mem (mem_based.mp ha i) (mem_based.mp hb j),
    by rw [map_div₀, map_div₀, hi, hj]⟩

lemma light_unit_denom (hv : IsNonarchimedean v) (x : X) :
    ∃ b, Light b ∧ gaussV v b = 1 ∧ Light (x*b) := by
  obtain ⟨b,_,hb,bn,h⟩ := denominator_one x
  obtain ⟨i,hi⟩ := (hb.peak hv).attain
  let c := (qxp b).coeff i
  refine ⟨_, hb.mul (.const c⁻¹), ?_, ?_⟩
  · rw [map_mul, gauss_const hv, map_inv₀, hi]
    exact mul_inv_cancel₀ ((gaussV v).pos bn).ne'
  rw [← mul_assoc]
  exact h.mul (.const _)

lemma Light.gauss_le (hx : Light x) (hv : IsNonarchimedean v) (b : ℝ) :
    gaussV v x ≤ b ↔ ∀ i, v ((qxp x).coeff i) ≤ b :=
  ⟨fun h i => ((hx.peak hv).upper i).trans h, (hx.peak hv).least⟩

lemma Light.gauss_lt (hx : Light x) (hv : IsNonarchimedean v) (b : ℝ) :
    gaussV v x < b ↔ ∀ i, v ((qxp x).coeff i) < b := by
  obtain ⟨i,hi⟩ := (hx.peak hv).attain
  exact ⟨fun h j => ((hx.peak hv).upper j).trans_lt h,
    fun h => hi.symm.trans_lt (h i)⟩

lemma Reads.gauss_bound {N : ℕ} [NeZero N] {s} (h : Reads N x s) (hx : Light x)
    (hv : IsNonarchimedean v) (b : ℝ) :
    gaussV v x ≤ b ↔ ∀ i, v (s.coeff i) ≤ b := by
  rw [hx.gauss_le hv]
  constructor
  · intro h' i
    simpa only [h.coeff] using h' (expn N i)
  · intro h' i
    rw [h]
    by_cases hi : i ∈ Set.range (expn N)
    · obtain ⟨n,rfl⟩ := hi
      rw [widen_coeff]
      exact h' n
    rw [widen_out _ hi, map_zero]
    exact (v.nonneg _).trans (h' 0)


lemma gauss_match {u : AbsoluteValue ℂ ℝ}
    (hv : IsNonarchimedean v) (hu : IsNonarchimedean u)
    (f : X →+* X) (hl : ∀ x, Light x → Light (f x))
    (h : ∀ x b,
      (∀ i, v ((qxp (f x)).coeff i) ≤ b) ↔ (∀ i, u ((qxp x).coeff i) ≤ b))
    (x) : gaussV v (f x) = gaussV u x := by
  have e (y) (hy : Light y) : gaussV v (f y) = gaussV u y := by
    apply eq_of_forall_ge_iff
    intro b
    rw [(hl y hy).gauss_le hv, hy.gauss_le hu, h]
  obtain ⟨a,b,ha,hb,_,rfl⟩ := light_surj x
  rw [map_div₀, map_div₀, map_div₀, e a ha, e b hb]

lemma gauss_diag {u : AbsoluteValue ℂ ℝ}
    (hv : IsNonarchimedean v) (hu : IsNonarchimedean u)
    (σ : Gal(ℂ/ℚ)) (he : ∀ c, v (σ c) = u c)
    (x) : gaussV v (diagAct σ x) = gaussV u x :=
  gauss_match hv hu _ (fun _ hx => hx.diagonal σ)
    (fun _ _ => by simp only [diagAct_coeff, he]) x

omit [Weighted] in
lemma val_root (v : AbsoluteValue ℂ ℝ) {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    v ζ = 1 :=
  (pow_left_inj₀ (v.nonneg _) zero_le_one hn).mp (by rw [← map_pow, h, map_one, one_pow])

omit [Weighted] in
lemma val_exp (v : AbsoluteValue ℂ ℝ) (r : ℚ) :
    v (Complex.exp (2 * Real.pi * Complex.I * r)) = 1 := by
  have e := congrArg (fun y : ℚ => (y : ℂ)) (Rat.den_mul_eq_num r)
  push_cast at e
  apply val_root v r.den_pos.ne'
  rw [← Complex.exp_nat_mul, mul_left_comm (r.den : ℂ), e, mul_comm,
    Complex.exp_int_mul_two_pi_mul_I]

lemma gauss_line (hv : IsNonarchimedean v)
    {g a b} (h : Line g⁻¹ a b)
    (x) : gaussV v (ratAct g x) = gaussV v x := by
  refine gauss_match hv hv _ (fun _ hx => hx.rat g) ?_ x
  intro y c
  have e (r : ℚ) :
      v ((qxp (ratAct g y)).coeff (a*r)) = v ((qxp y).coeff r) := by
    rw [h.coeff, mul_assoc _ (b : ℂ), ← Rat.cast_mul, map_mul, val_exp, one_mul]
  constructor
  · intro h₁ r
    rw [← e]
    exact h₁ _
  · intro h₁ r
    rw [← mul_div_cancel₀ r h.pos.ne', e]
    exact h₁ _

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Dew -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open IsLocalRing NNReal
open Nat (Primes)

variable {q : Primes} {v : AbsoluteValue ℂ ℝ}

def nnVal (hv : Reduces v q) : Valuation ℂ ℝ≥0 where
  toFun x := ⟨_, v.nonneg x⟩
  map_zero' := Subtype.ext (map_zero v)
  map_one' := Subtype.ext (map_one v)
  map_mul' _ _ := Subtype.ext (map_mul v _ _)
  map_add_le_max' _ _ := hv.nonarch _ _

def ice (hv : Reduces v q) := (nnVal hv).valuationSubring

lemma mem_ice (hv : Reduces v q) (c) : c ∈ ice hv ↔ v c ≤ 1 := Iff.rfl

lemma ice_zero (hv : Reduces v q) (z : ice hv) :
    IsLocalRing.residue _ z = 0 ↔ v z < 1 :=
  (residue_eq_zero_iff z).trans ((nnVal hv).mem_maximalIdeal_iff _)

lemma ice_eq (hv : Reduces v q) (x y : ice hv) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ v ((x : ℂ) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, ice_zero]
  rfl

lemma ice_char (hv : Reduces v q) :
    CharP (ResidueField (ice hv)) q.val := by
  rw [CharP.charP_iff_prime_eq_zero q.prop,
    ← map_natCast (IsLocalRing.residue (ice hv)), ice_zero]
  change v (algebraMap (ice hv) ℂ (q.val : ice hv)) < 1
  rw [map_natCast]
  exact hv.small

lemma ice_qroot (hv : Reduces v q) {m : ℕ} {ζ : ℂ}
    (hζ : ζ ^ (q.val ^ m) = 1) : v (ζ - 1) < 1 := by
  have := ice_char hv
  let x : ice hv := ⟨ζ,(val_root v (pow_ne_zero _ q.prop.ne_zero) hζ).le⟩
  have hx : x ^ (q.val ^ m) = 1 := Subtype.ext hζ
  apply (ice_eq hv x 1).mp
  rw [map_one, ← sub_eq_zero]
  exact eq_zero_of_pow_eq_zero (n := q.val ^ m) (by
    rw [sub_pow_char_pow, one_pow, ← map_pow, hx, map_one, sub_self])

lemma ice_tame (hv : Reduces v q) {m : ℕ} (hm : ¬ q.val ∣ m)
    {ζ : ℂ} (hζ : ζ ^ m = 1) (hn : ζ ≠ 1) : v (1 - ζ) = 1 := by
  have := ice_char hv
  have hm' : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  let x : ice hv := ⟨ζ,(val_root v hm' hζ).le⟩
  have hx : x ^ m = 1 := Subtype.ext hζ
  have e := mul_neg_geom_sum x m
  rw [hx, sub_self, mul_eq_zero] at e
  have hs := e.resolve_left (sub_ne_zero.mpr
    (fun e => hn (congrArg Subtype.val e.symm)))
  apply le_antisymm ((mem_ice hv _).mp (sub_mem (one_mem _) x.prop))
  by_contra! h
  have he : IsLocalRing.residue _ x = 1 := ((ice_eq hv _ _).mpr h).symm.trans (map_one _)
  apply hm
  rw [← CharP.cast_eq_zero_iff (ResidueField (ice hv)) q.val]
  simpa [he] using congrArg (IsLocalRing.residue _) hs

lemma ice_tame_power (hv : Reduces v q) {b m : ℕ} (hb : ¬ q.val ∣ b)
    {ζ : ℂ} (hζ : (ζ ^ m)^b = 1) (hn : ζ ^ m ≠ 1) : v (1 - ζ) = 1 := by
  have hbm : m*b ≠ 0 := mul_ne_zero
    (fun h => hn (by rw [h, pow_zero])) (by rintro rfl; exact hb (dvd_zero _))
  let x : ice hv := ⟨ζ,(val_root v hbm (by rw [pow_mul]; exact hζ)).le⟩
  apply le_antisymm ((mem_ice hv _).mp (sub_mem (one_mem _) x.prop))
  by_contra! h
  have h' : v (1 - ζ^m) < 1 :=
    (ice_eq hv 1 (x^m)).mp (by
      rw [map_pow, ← (ice_eq hv 1 x).mpr h, map_one, one_pow])
  exact h'.ne (ice_tame hv hb hζ hn)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Frost -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open HahnSeries
open Nat (Primes)

section Power
variable {k : Type*} [Field k]


lemma pow_support_ray (s : HahnSeries ℚ k) (r : ℚ) (d : ℚ)
    (h : ∀ i ∈ s.support, d*i < d*r) (n : ℕ) (hn : n ≠ 0) :
    ∀ i ∈ (s^n).support, d*i < d*(n*r) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; simpa using h
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro i hi
    obtain ⟨a,ha,b,hb,rfl⟩ := support_mul_subset hi
    rw [mul_add, mul_add]
    exact add_lt_add (ih hz _ ha) (h _ hb)

lemma pow_coeff_ray (s : HahnSeries ℚ k) (r : ℚ) (d : ℚ)
    (h : ∀ i ∈ s.support, d*i < d*r) (n : ℕ) (hn : n ≠ 0) :
    (s^n).coeff (n*r) = 0 :=
  by_contra fun h' => lt_irrefl _ (pow_support_ray s r d h n hn _ h')

lemma froben_coeff (q : Primes) [CharP k q.val] (s : HahnSeries ℚ k) (r : ℚ) :
    (s ^ q.val).coeff (q.val * r) = (s.coeff r)^q.val := by
  have : CharP (HahnSeries ℚ k) q.val := by
    rw [CharP.charP_iff_prime_eq_zero q.prop,
      ← map_natCast (algebraMap k (HahnSeries ℚ k)), CharP.cast_eq_zero, map_zero]
  let t := truncLT r s
  let u := single r (s.coeff r)
  let w := s - (t+u)
  have ht (i) (hi : i ∈ t.support) : 1*i < 1*r := by
    rw [one_mul, one_mul]
    unfold t at hi
    rw [support_truncLT] at hi
    exact hi.2
  have hw (i) (hi : i ∈ w.support) : -1*i < -1*r := by
    rw [neg_one_mul, neg_one_mul, neg_lt_neg_iff]
    by_contra! he
    apply hi
    unfold w t u
    rw [coeff_sub, coeff_add]
    rcases he.lt_or_eq with hl|rfl
    · rw [coeff_truncLT_of_lt hl, coeff_single_of_ne hl.ne, add_zero, sub_self]
    rw [coeff_truncLT_of_le le_rfl, coeff_single_same, zero_add, sub_self]
  have e : s ^ q.val = t ^ q.val + u ^ q.val + w ^ q.val := by
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    exact (add_sub_cancel _ _).symm
  rw [e, coeff_add, coeff_add, pow_coeff_ray _ _ _ ht _ q.prop.ne_zero,
    pow_coeff_ray _ _ _ hw _ q.prop.ne_zero, add_zero, zero_add]
  rw [show u = single _ _ from rfl, single_pow, nsmul_eq_mul, coeff_single_same]

end Power

variable {v : AbsoluteValue ℂ ℝ} {q : Primes}

lemma froben_mod (hv : Reduces v q) (s : Series)
    (h : ∀ i, v (s.coeff i) ≤ 1) (r : ℚ) :
    v ((s.coeff r)^q.val - (s^q.val).coeff (q.val*r)) < 1 := by
  have := ice_char hv
  let f := algebraMap (ice hv) ℂ
  obtain ⟨t,rfl⟩ : ∃ t : HahnSeries ℚ (ice hv), mapH f t = s := by
    refine ⟨⟨fun i => ⟨_,h i⟩, ?_⟩, ?_⟩
    · exact s.isPWO_support'.mono fun _ hi he => hi (Subtype.ext he)
    · ext; rfl
  rw [← map_pow, coeff_mapH, coeff_mapH, ← map_pow]
  apply (ice_eq hv (t.coeff r ^ q.val) ((t^q.val).coeff (q.val*r))).mp
  rw [map_pow, ← coeff_mapH, ← coeff_mapH, map_pow, froben_coeff]



variable [Weighted] {x : X}



lemma residue_cancel (hv : IsNonarchimedean v)
    (f : X →+* X) (hf : ∀ y, gaussV v (f y) = gaussV v y) (n : ℕ)
    (hx : gaussV v x ≤ 1) {b} (hb : gaussV v b = 1)
    (hc : gaussV v (f b - b^n) < 1)
    (hd : gaussV v (f (x*b) - (x*b)^n) < 1) :
    gaussV v (f x - x^n) < 1 := by
  have hfb : gaussV v (f b) = 1 := (hf b).trans hb
  rw [← mul_one (gaussV v _), ← hfb, ← map_mul, hfb]
  have e : (f x - x^n) * f b =
      f (x*b) - (x*b)^n + -(x^n * (f b - b^n)) := by
    rw [map_mul, mul_pow]; ring
  rw [e]
  refine (gauss_nonarch hv _ _).trans_lt (max_lt hd ?_)
  rw [AbsoluteValue.map_neg, map_mul, map_pow]
  exact (mul_le_of_le_one_left ((gaussV v).nonneg _)
    (pow_le_one₀ ((gaussV v).nonneg _) hx)).trans_lt hc

lemma residue_on_light (hv : IsNonarchimedean v)
    (f : X →+* X) (hf : ∀ y, gaussV v (f y) = gaussV v y) (n : ℕ)
    (h : ∀ y, Light y → gaussV v y ≤ 1 → gaussV v (f y - y^n) < 1)
    (hx : gaussV v x ≤ 1) : gaussV v (f x - x^n) < 1 := by
  obtain ⟨b,hl,hb,hl'⟩ := light_unit_denom hv x
  exact residue_cancel hv f hf n hx hb (h _ hl hb.le)
    (h _ hl' (by rwa [map_mul, hb, mul_one]))

lemma residue_diag (hv : IsNonarchimedean v)
    (σ : Gal(ℂ/ℚ)) (he : ∀ c, v (σ c) = v c)
    (hs : ∀ c, v c ≤ 1 → v (σ c - c) < 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (diagAct σ x - x) < 1 := by
  conv_lhs => rhs; rhs; rw [← pow_one x]
  refine residue_on_light hv _ (gauss_diag hv hv σ he) 1 ?_ hx
  intro y hy hl
  rw [pow_one, ((hy.diagonal σ).sub hy).gauss_lt hv]
  intro r
  rw [map_sub, coeff_sub, diagAct_coeff]
  exact hs _ ((hy.gauss_le hv _).mp hl r)

lemma residue_frob (hv : Reduces v q)
    (σ : Gal(ℂ/ℚ)) (he : ∀ c, v (σ c) = v c)
    (hs : ∀ c, v c ≤ 1 → v (σ c - c^q.val) < 1)
    {g} (hg : Line g⁻¹ q.val 0)
    (hx : gaussV v x ≤ 1) :
    gaussV v (ratAct g (diagAct σ x) - x^q.val) < 1 := by
  have hd := gauss_diag hv.nonarch hv.nonarch σ he
  refine residue_on_light hv.nonarch ((ratAct g).comp (diagAct σ))
    (fun y => (gauss_line hv.nonarch hg _).trans (hd y)) _ ?_ hx
  intro y hy hl
  have l := ((hy.diagonal σ).rat g).sub (hy.pow q.val)
  rw [RingHom.comp_apply, l.gauss_lt hv.nonarch]
  intro i
  obtain ⟨r,rfl⟩ : ∃ r : ℚ, q.val * r = i := ⟨_, mul_div_cancel₀ i hg.pos.ne'⟩
  rw [map_sub, coeff_sub, hg.coeff_b0, diagAct_coeff, map_pow,
    ← sub_add_sub_cancel _ ((qxp y).coeff r ^ q.val)]
  have h := (hy.gauss_le hv.nonarch _).mp hl
  exact (hv.nonarch _ _).trans_lt
    (max_lt (hs _ (h r)) (froben_mod hv _ h r))





lemma residue_upper_light (hv : Reduces v q)
    {g b} (hg : Line g⁻¹ 1 b) (hl : Light x)
    {m : ℕ} (h : ratAct (g^(q.val ^ m)) x = x)
    (hx : gaussV v x ≤ 1) :
    gaussV v (ratAct g x - x) < 1 := by
  rw [((hl.rat g).sub hl).gauss_lt hv.nonarch]
  intro r
  let z := Complex.exp (2 * Real.pi * Complex.I * b * r)
  have step (y) : (qxp (ratAct g y)).coeff r = z * (qxp y).coeff r := by
    simpa only [one_mul] using hg.coeff y r
  have pow (n : ℕ) :
      (qxp (ratAct (g^n) x)).coeff r = z^n * (qxp x).coeff r := by
    induction n with
    | zero => rw [pow_zero, ratAct_one, pow_zero, one_mul]
    | succ n ih => rw [pow_succ',ratAct_mul,step,ih,pow_succ',mul_assoc]
  rw [map_sub, coeff_sub, step]
  by_cases hn : (qxp x).coeff r = 0
  · simp [hn]
  have hz : z^(q.val ^ m) = 1 :=
    mul_right_cancel₀ hn (by rw [← pow, h, one_mul])
  rw [← sub_one_mul, map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _)
    ((hl.gauss_le hv.nonarch _).mp hx r)).trans_lt (ice_qroot hv hz)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Wind -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open FieldChart Filter Topology
variable {q : Primes} {v : AbsoluteValue ℂ ℝ} {σ : Gal(ℂ/ℚ)}

section

variable [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted] {x : X}

lemma gauss_cycl (hv : IsNonarchimedean v)
    (hσ : ∀ c, v (σ c) = v c) (y : X) :
    gaussV v (Duo.diag cyclC σ • y) = gaussV v y := by
  rw [companion_diag, gauss_diag hv hv σ hσ]

lemma gauss_rat (hv : IsNonarchimedean v)
    {g : QG} (hg : g.m.c = 0) (y : X) :
    gaussV v (Duo.rat cyclC g • y) = gaussV v y := by
  rw [companion_rat]
  exact gauss_line hv (line_of_upper g⁻¹ (by simp [GL2.inv_c, hg])) _

lemma residue_inertia (hv : IsNonarchimedean v)
    (hσ : ∀ c, v (σ c) = v c)
    (h : ∀ c, v c ≤ 1 → v (σ c - c) < 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (Duo.diag cyclC σ • x - x) < 1 := by
  rw [companion_diag]
  exact residue_diag hv σ hσ h hx

omit [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted] in
lemma froben_split {a : CX}
    (ha : a.ga = hereG q (GL2.diagA (uniformizer q)⁻¹)) :
    a = Duo.rat cyclC (QG.primeA q)⁻¹ * Duo.diag cyclC a.base := by
  have h : cyclC a.base = primeHat q := by
    rw [← a.eqn, ha, map_inv, map_inv, map_inv, dpos_diagA_uniformizer, inv_inv]
  refine Duo.ext ?_ (by simp)
  rw [ha, Duo.mul_ga, Duo.rat_ga, Duo.diag_ga, h, map_inv irat, map_inv, map_inv]
  have e := twistA_prime (primeHat q) q
  rw [twistA_eq, mul_inv_eq_iff_eq_mul] at e
  rw [hereG_diagA_uniformizer, mul_inv_rev, inv_inv, mul_inv_eq_iff_eq_mul, mul_assoc,
    e, inv_mul_cancel_left]

lemma gauss_froben (hv : IsNonarchimedean v) {a : CX}
    (ha : a.ga = hereG q (GL2.diagA (uniformizer q)⁻¹))
    (he : ∀ c, v (a.base c) = v c) (y : X) :
    gaussV v (a • y) = gaussV v y := by
  rw [froben_split ha, mul_smul, gauss_rat hv (by simp [GL2.inv_c]), gauss_cycl hv he]

lemma residue_froben (hv : Reduces v q) {a : CX}
    (ha : a.ga = hereG q (GL2.diagA (uniformizer q)⁻¹))
    (he : ∀ c, v (a.base c) = v c)
    (h : ∀ c, v c ≤ 1 → v (a.base c - c^q.val) < 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (a • x - x^q.val) < 1 := by
  rw [froben_split ha, mul_smul, companion_rat, companion_diag]
  exact residue_frob hv a.base he h (by rw [inv_inv]; exact line_prime q) hx

end

namespace FieldChart

def ratBreeze : Set GA := Set.range fun t => irat (QG.upper t)

lemma integral_breeze (t : ZHat) : ig (KA.upper t) ∈ closure ratBreeze := by
  let k := KA.upper t
  apply mem_closure_iff_nhds.mpr
  intro s hs
  have ht : Tendsto (fun g => ig k * g) (𝓝 1) (𝓝 (ig k)) := by
    simpa using (continuous_id.tendsto (1 : GA)).const_mul (ig k)
  obtain ⟨N,hN,h⟩ := Level.full_basis_ga.mem_iff.mp (ht hs)
  have : NeZero N := ⟨hN⟩
  let n : ℤ := (ZHat.res N t).val
  let y := irat (QG.upper n)
  have hy : (ig k)⁻¹ * y ∈ (Level.full N).ga := by
    rw [show y = ig (sgK (SG.upper n)) by rw [← irat_sgQ, SG.sgQ_upper],
      ← map_inv, ← map_mul, Level.ig_mem_ga, Level.mem_full]
    simp [k,n]
  exact ⟨y,mul_inv_cancel_left (ig k) y ▸ h hy,n,rfl⟩

def localAir (q : Primes) (t : ℚ_[q]) := hereG q (GL2.upper t)

lemma breeze_step (t : ℚ_[q]) (h : localAir q (q.val*t) ∈ closure ratBreeze) :
    localAir q t ∈ closure ratBreeze := by
  let g := irat (QG.primeA q)
  have e : g * localAir q t = localAir q (q.val*t) * g := by
    apply semiconj_hereG
    simp only [g, evG_irat, qrat_primeA, fieldUnit_primeRat]
    exact GL2.diagA_mul_upper _ _
  have m : Set.MapsTo (fun a => g⁻¹*(a*g)) ratBreeze ratBreeze := by
    rintro _ ⟨s,rfl⟩
    refine ⟨s/q.val, ?_⟩
    change irat _ = g⁻¹ * (irat _ * g)
    rw [eq_inv_mul_iff_mul_eq]
    unfold g
    rw [← map_mul, ← map_mul]
    congr 1
    apply QG.ext
    simp [GL2.diagA_mul_upper, mul_div_cancel₀, q.property.ne_zero]
  rw [← inv_mul_cancel_left g (localAir q t), e]
  exact m.closure (by fun_prop) h

lemma q_contract (t : ℚ_[q]) :
    Tendsto (fun n : ℕ => (q.val : ℚ_[q]) ^ n * t) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Padic.norm_p_lt_one (p := q.val))).mul_const t

lemma breeze_int_local (y : ℤ_[q]) : localAir q y ∈ closure ratBreeze := by
  let t : ZHat := Pi.single q y
  have h : KA.single q (GL2.upper y) = KA.upper t := by
    funext l
    by_cases e : l = q
    · subst l; simp [t]
    · simp [t,e]
  rw [localAir, ← kin_upper, hereG_kin, ← ig_single, h]
  exact integral_breeze t

lemma breeze_local (t : ℚ_[q]) : localAir q t ∈ closure ratBreeze := by
  obtain ⟨n,hn⟩ := ((q_contract t).norm.eventually (ge_mem_nhds (show ‖(0 : ℚ_[q])‖ < 1 by simp))).exists
  have h : localAir q ((q.val : ℚ_[q]) ^ n * t) ∈ closure ratBreeze :=
    breeze_int_local ⟨_,hn⟩
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (breeze_step _ (by rwa [← mul_assoc, ← pow_succ']))

lemma air_tendsto (t : ℚ_[q]) :
    Tendsto (fun n => localAir q t ^ (q.val ^ n)) atTop (𝓝 1) := by
  have e (r : ℕ) : localAir q t ^ r = localAir q (r*t) := by
    induction r with
    | zero => simp [localAir]
    | succ r ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, localAir, localAir,
        localAir, GL2.upper_add, map_mul]
  simp_rw [e]
  simpa [localAir, Function.comp_def] using
    (((continuous_hereG q).comp GL2.continuous_upper).tendsto 0).comp (q_contract t)


lemma line_u (r : ℚ) : Line (QG.upper r)⁻¹ 1 (-r) := by
  have e : QG.upper (-r) = (QG.upper r)⁻¹ := QG.ext (GL2.upper_neg r)
  rw [← e]
  simpa using line_of_upper (QG.upper (-r)) (by simp)

end FieldChart

variable [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted]
variable {a : CX} {t : ℚ_[q]} {x : X}

lemma gauss_breeze (hv : IsNonarchimedean v)
    (ha : a.ga ∈ closure ratBreeze) (hb : a.base = 1) (x : X) :
    gaussV v (a • x) = gaussV v x := by
  have hk : dpos a.ga = 1 := by rw [a.eqn, hb, map_one]
  obtain ⟨_,h,r,rfl⟩ := mem_closure_iff_nhds.mp ha _ (beam_loc hk x)
  rw [companion_beam hb, ← h (dpos_irat _), beam_rat, gauss_line hv (line_u r)]

lemma gauss_upper (hv : IsNonarchimedean v)
    (ha : a.ga = hereG q (GL2.upper t)) (hb : a.base = 1) (x : X) :
    gaussV v (a • x) = gaussV v x :=
  gauss_breeze hv (ha ▸ breeze_local t) hb x

lemma residue_upper (hv : Reduces v q)
    (ha : a.ga = hereG q (GL2.upper t)) (hb : a.base = 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (a • x - x) < 1 := by
  conv_lhs => rhs; rhs; rw [← pow_one x]
  refine residue_on_light hv.nonarch (companion a) (gauss_upper hv.nonarch ha hb) 1 ?_ hx
  intro y hl hy
  obtain ⟨N,hN,hm⟩ := full_cover y
  have : NeZero N := ⟨hN.ne'⟩
  have hk : dpos a.ga = 1 := by rw [a.eqn, hb, map_one]
  have hbreeze : a.ga ∈ closure ratBreeze := ha ▸ breeze_local t
  have tend : Tendsto (fun n => a.ga ^ (q.val ^ n)) atTop (𝓝 1) := ha ▸ air_tendsto t
  obtain ⟨n,hn⟩ := (tend.eventually
    ((Level.good_full N).isOpen_ga.mem_nhds (one_mem _))).exists
  have p : ∀ᶠ g in 𝓝 a.ga, g ^ (q.val ^ n) ∈ (Level.full N).ga :=
    ((continuous_pow _).tendsto _).eventually ((Level.good_full N).isOpen_ga.mem_nhds hn)
  obtain ⟨_,⟨e,h⟩,r,rfl⟩ := mem_closure_iff_nhds.mp hbreeze _ ((beam_loc hk y).and p)
  rw [pow_one, companion_apply, companion_beam hb, ← e (dpos_irat _), beam_rat]
  rw [← map_pow] at h
  exact residue_upper_light hv (line_u r) hl (ratAct_fixed hm h) hy

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Proper -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

variable {x : X}


lemma constant [Weighted] (h : ∀ w, XPlace w → w x ≤ 1) :
    ∃ c, x = constX c := by
  let R := (integralClosure ℂ X).toSubring
  have : IsIntegrallyClosedIn R X :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℂ X) X)
  suffices hx : x ∈ R by
    obtain ⟨c,rfl⟩ := const_of_alg (show IsIntegral ℂ x from hx).isAlgebraic
    exact ⟨c,rfl⟩
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := R), Subring.mem_iInf]
  rintro ⟨v,hv⟩
  have hf : Flat ⊤ v.valuation :=
    fun c _ => (v.valuation_le_one_iff _).mpr (hv ((integralClosure ℂ X).algebraMap_mem c))
  obtain ⟨n,hn,hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  rw [← fiber_top] at hx
  obtain ⟨w,hw,h'⟩ := refine_XPlace (HasRoots.top n) hf
  exact v.mem_of_valuation_le_one x (h' x hx (h w hw))

lemma extend_valuation {L M : Type*} [Field L] [Field M] (v : ValuationSubring L)
    (f : L →+* M) :
    ∃ w : ValuationSubring M, ∀ x, f x ∈ w ↔ x ∈ v := by
  let g := f.comp (algebraMap v L)
  obtain ⟨w,h,hl⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨w, fun x => ⟨fun hx => ?_, fun hx => h ⟨x,hx⟩⟩⟩
  by_cases hn : x = 0
  · rw [hn]
    exact zero_mem _
  rcases v.mem_or_inv_mem x with h' | h'
  · exact h'
  let y : v := ⟨_,h'⟩
  have hu : IsUnit y := IsUnit.of_map (g.codRestrict w.toSubring h) y
    (IsUnit.of_mul_eq_one ⟨_,hx⟩ (Subtype.ext (show f x⁻¹ * f x = 1 from by
      rw [← map_mul, inv_mul_cancel₀ hn, map_one])))
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  have e : x⁻¹ * z.val = 1 := congrArg Subtype.val hz
  have ex : x = z.val := by
    calc
      x = x * (x⁻¹ * z.val) := by rw [e, mul_one]
      _ = z.val := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact ex.symm ▸ z.prop

end FieldChart

lemma Horiz.unit_ne {L : Subfield X} {n} {x} (h : Horiz L n x)
    (w) (hw : XPlace w) : ∃ z ∈ L, z ≠ 0 ∧ w (x / z^n) = 1 := by
  obtain ⟨z,hz,he⟩ := h.unit w hw
  by_cases hn : n = 0
  · exact ⟨1,one_mem _,one_ne_zero,by simpa only [hn,pow_zero] using he⟩
  exact ⟨z,hz,fun e => zero_ne_one (by rwa [e,zero_pow hn,div_zero,map_zero] at he), he⟩

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic FieldChart

lemma Horiz.val_ring [Weighted] {N : ℕ} [NeZero N] {K} (hK : HasRoots K N)
    (v : ValuationSubring (fiber N K))
    (h : ∀ c : ℂ, ∀ hc : c ∈ K,
      (⟨constX c, constX_mem_fiber.mpr hc⟩ : fiber N K) ∈ v)
    {n} (f : fiber N K) (hf : Horiz (fiber N K) n f) :
    ∃ z : fiber N K, z ≠ 0 ∧ (f / z^n) ∈ v ∧ (f / z^n)⁻¹ ∈ v := by
  obtain ⟨v', he⟩ := extend_valuation v (fiber N K).subtype
  have hv : Flat K v'.valuation :=
    fun c hc => (v'.valuation_le_one_iff _).mpr ((he _).mpr (h c hc))
  obtain ⟨w,hw,h'⟩ := refine_XPlace hK hv
  have transport (x : fiber N K) (hx : w x.val = 1) : x ∈ v :=
    (he x).mp (v'.mem_of_valuation_le_one _ (h' _ x.prop hx.le))
  obtain ⟨z,hz,hn,e⟩ := hf.unit_ne w hw
  refine ⟨⟨z,hz⟩, fun h0 => hn (congrArg Subtype.val h0), transport _ e, transport _ ?_⟩
  change w (f.val / z^n)⁻¹ = _
  rw [map_inv₀, e, inv_one]

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Wave -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open FieldChart OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable [Weighted] {x : X} {w : AbsoluteValue X ℝ}

namespace FieldChart

lemma Light.ride (hx : Light x) (a : CX) : Light (a • x) := by
  have := toward_ne (breath_dpos a)
  obtain ⟨g,hg⟩ := (beam_limit (breath_dpos a) (diagAct a.base x)).exists
  rw [companion_smul, ← hg]
  exact (hx.diagonal a.base).rat g

lemma Light.inside (hx : Light x) (hw : XPlace w) (hc : ¬ Cusp w) : w x ≤ 1 := by
  obtain ⟨N,hN,h⟩ := full_cover x
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨τ,γ,hγ⟩ := agree_spot N hw hc
  exact (hγ h).mpr ((hx.rat (sgQ γ)).spot_le τ)

lemma Light.inside_unit (hx : Light x) (hi : Light x⁻¹) (hn : x ≠ 0)
    (hw : XPlace w) (hc : ¬ Cusp w) : w x = 1 :=
  (hx.inside hw hc).antisymm ((inv_le_one₀ (w.pos hn)).mp (by
    rw [← map_inv₀]; exact hi.inside hw hc))

end FieldChart

lemma cusp_ride (hw : XPlace w) (a : CX) : Cusp (ride w a) ↔ Cusp w := by
  apply not_iff_not.mp
  constructor
  · intro h
    have hi := (jX_light.ride a⁻¹).inside (hw.ride a) h
    rw [ride_apply, smul_inv_smul] at hi
    exact not_lt.mpr hi
  · intro h
    exact not_lt.mpr ((jX_light.ride a).inside hw h)

lemma gauss_ride_integral {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (a : CX) :
    ∃ b : CX, b.ga ∈ Set.range ig ∧ b.base = a.base ∧
      ∀ y : X, gaussV v (a • y) = gaussV v (b • y) := by
  obtain ⟨g,hg,k,hk⟩ := factor_upper_ig a.ga
  refine ⟨(Duo.rat cyclC g)⁻¹ * a, ⟨k,?_⟩, by simp, fun y => ?_⟩
  · rw [Duo.mul_ga, Duo.inv_ga, Duo.rat_ga, ← hk, inv_mul_cancel_left]
  · rw [← gauss_rat hv hg ((_ * a) • y), mul_smul, smul_inv_smul]

lemma cusp_residue {K : Subfield ℂ} {N} [NeZero N]
    (hw : XPlace w) (hc : Cusp w) (hK : HasRoots K N)
    (hx : x ∈ fiber N K) (hle : w x ≤ 1) :
    ∃ c ∈ K, w (x - constX c) < 1 := by
  obtain ⟨γ,hγ⟩ := agree_cusp N hw hc
  refine ⟨_, mem_based.mp (sgAct_fiber hK hx γ).2 0,
    (hγ.lt (sub_mem hx.1 (constX_mem_full ..))).mpr ?_⟩
  rw [turn_apply, map_sub, sgAct, ratAct_const]
  exact far_sub_coeff ((hγ hx.1).mp hle)

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Bright -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open HahnSeries UpperHalfPlane Filter Topology LaurentSeries

structure Bright (x : X) : Prop where
  light : Light x
  ne : x ≠ 0
  back : Light x⁻¹

def wickLead : X →*₀ ℂ where
  toFun x := (qxp x).leadingCoeff
  map_zero' := by rw [map_zero, leadingCoeff_zero]
  map_one' := by rw [map_one, leadingCoeff_one]
  map_mul' x y := by rw [map_mul, leadingCoeff_mul]

lemma wickLead_eq (x : X) : wickLead x = (qxp x).coeff (qxp x).order := leadingCoeff_eq

lemma wickLead_mem {K x} (h : x ∈ based K) : wickLead x ∈ K := by
  rw [wickLead_eq]
  exact mem_based.mp h _

lemma wickLead_res {x} (h : far x = 1) : far (x - constX (wickLead x)) < 1 := by
  rw [wickLead_eq]
  have ho : (qxp x).orderTop = 0 := mag_strictAnti.injective (h.trans mag_zero.symm)
  have : (qxp x).order = 0 := WithTop.coe_eq_coe.mp
    ((order_eq_orderTop_of_ne_zero (by intro e; simp [e] at ho)).trans ho)
  rw [this]
  exact far_sub_coeff h.le

lemma Light.wick_le [Weighted] {x} (hx : Light x)
    {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) :
    v (wickLead x) ≤ gaussV v x := by
  rw [wickLead_eq]
  exact (hx.peak hv).upper _

namespace Bright

variable {x y : X} {v : AbsoluteValue ℂ ℝ}

lemma const {c} (hc : c ≠ 0) : Bright (constX c) where
  light := .const _
  ne := (map_ne_zero _).mpr hc
  back := by rw [← map_inv₀]; exact .const _

lemma one : Bright 1 := map_one constX ▸ const one_ne_zero

lemma mul (hx : Bright x) (hy : Bright y) : Bright (x*y) where
  light := hx.light.mul hy.light
  ne := mul_ne_zero hx.ne hy.ne
  back := by rw [mul_inv]; exact hx.back.mul hy.back

lemma inv (hx : Bright x) : Bright x⁻¹ :=
  ⟨hx.back, inv_ne_zero hx.ne, by rw [inv_inv]; exact hx.light⟩

lemma div (hx : Bright x) (hy : Bright y) : Bright (x/y) :=
  (div_eq_mul_inv x y).symm ▸ hx.mul hy.inv

lemma pow (hx : Bright x) (n : ℕ) : Bright (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx

lemma of_shape {f} (hf : Works f) (hn : ∀ τ, f τ ≠ 0) : Bright (shape f) where
  light := hf.light
  ne := hf.shape_ne (fun e => hn default (congrFun e _))
  back := hf.light.inv (hf.face_shape.symm ▸ hn)

lemma rotate (hx : Bright x) (γ : SG) : Bright (sgAct γ x) where
  light := hx.light.rat _
  ne := (map_ne_zero _).mpr hx.ne
  back := by rw [← map_inv₀]; exact hx.back.rat _

variable [Weighted]

lemma inside (hx : Bright x) {w} (hw : XPlace w) (hc : ¬ Cusp w) : w x = 1 :=
  hx.light.inside_unit hx.back hx.ne hw hc

lemma smul (hx : Bright x) (a : CX) : Bright (a • x) where
  light := hx.light.ride a
  ne := by rw [← companion_apply]; exact (map_ne_zero _).mpr hx.ne
  back := by
    rw [← companion_apply, ← map_inv₀, companion_apply]
    exact hx.back.ride a

lemma gauss (hx : Bright x) (hv : IsNonarchimedean v) :
    gaussV v x = v (wickLead x) := by
  apply le_antisymm _ (hx.light.wick_le hv)
  have h := hx.back.wick_le hv
  rw [map_inv₀, map_inv₀, map_inv₀,
    inv_le_inv₀ (v.pos ((map_ne_zero _).mpr hx.ne)) ((gaussV _).pos hx.ne)] at h
  exact h

end Bright

variable {N : ℕ} [NeZero N]

lemma Reads.head {x s} (hr : Reads N x s) {f} (hf : HasExpansion N f s)
    (i : ℤ) {a : ℂ} (ha : a ≠ 0)
    (h : Tendsto (fun τ => f τ / q N τ ^ i) atImInfty (𝓝 a)) :
    far x = notch N ^ (-i) ∧ wickLead x = a := by
  have hp : 0 < (s * single (-i) 1 - HahnSeries.C a).orderTop := by
    apply ((hf.mul (.single _)).sub (.C a)).zero_iff.mp
    change Tendsto (fun τ => f τ * q N τ ^ (-i) - a) atImInfty (𝓝 0)
    simpa only [zpow_neg, ← div_eq_mul_inv, sub_self] using h.sub_const a
  have hc (j : ℤ) (hj : j ≤ i) : s.coeff j = if j - i = 0 then a else 0 := by
    have e := coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_le_coe.mpr (sub_nonpos.mpr hj)).trans_lt hp)
    rw [coeff_sub, coeff_mul_single, sub_neg_eq_add, sub_add_cancel, mul_one,
      C_apply, coeff_single, sub_eq_zero] at e
    refine e.trans ?_
    congr 1
  have e : s.coeff i = a := by simpa using hc i le_rfl
  have hn : s ≠ 0 := by rintro rfl; exact ha e.symm
  have ho : s.order = i := by
    rw [← WithTop.coe_eq_coe, order_eq_orderTop_of_ne_zero hn]
    apply orderTop_eq_of_le
    · simpa [mem_support, e]
    intro j hj
    by_contra! hij
    exact hj ((hc j hij.le).trans (ite_eq_right (by omega)))
  constructor
  · rw [hr.far_eq (hr.ne.mp hn), ho]
  change (qxp x).leadingCoeff = _
  rw [hr, widen_lead, leadingCoeff_eq, ho, e]

variable [Weighted] {P Q R S T : Col N}

lemma bright_ratio (h : Apart P Q) (d : Apart R S) : Bright (ratio P Q R S) := by
  unfold ratio
  exact .of_shape (works (weak_ratio h.left h.right d)) (fun τ => by
    rw [Pi.div_apply]; exact div_ne_zero (h.tx_ne τ) (d.tx_ne τ))


def span2 (P Q : Col N) : ℕ := min (spanZ P.2) (spanZ Q.2)

lemma head_ratio (v : AbsoluteValue ℂ ℝ) (h : Apart P Q) (d : Apart R S) :
    far (ratio P Q R S) = notch N ^ span2 R S / notch N ^ span2 P Q ∧
      v (wickLead (ratio P Q R S)) = bead v P Q / bead v R S := by
  obtain ⟨a,ha,la⟩ := h.cord v
  obtain ⟨b,hb,lb⟩ := d.cord v
  have ha₀ : a ≠ 0 := v.pos_iff.mp (ha.symm ▸ h.bead_pos v)
  have hb₀ : b ≠ 0 := v.pos_iff.mp (hb.symm ▸ d.bead_pos v)
  have hw := weak_ratio h.left h.right d
  rw [← ha, ← hb, ← map_div₀]
  have hlim : Tendsto (fun τ => ((tx P - tx Q) / (tx R - tx S)) τ / q N τ ^ ((span2 P Q : ℤ) - span2 R S))
      atImInfty (𝓝 (a / b)) := by
    refine (la.div lb hb₀).congr fun τ => ?_
    rw [Pi.div_apply, zpow_sub₀ (q_ne _ _), zpow_natCast, zpow_natCast]
    exact div_div_div_comm _ _ _ _
  obtain ⟨h₁,h₂⟩ := (Reads.of_shape hw).head hw.has ((span2 P Q : ℤ) - span2 R S)
    (div_ne_zero ha₀ hb₀) hlim
  unfold ratio
  refine ⟨h₁.trans ?_, congrArg v h₂⟩
  rw [neg_sub, notch, zpow_sub₀ (Real.exp_ne_zero _), zpow_natCast, zpow_natCast]

lemma far_ratio (h : Apart P Q) (d : Apart R S) :
    far (ratio P Q R S) = notch N ^ span2 R S / notch N ^ span2 P Q :=
  (head_ratio AbsoluteValue.trivial h d).1

lemma gauss_ratio {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)
    (h : Apart P Q) (d : Apart R S) :
    gaussV v (ratio P Q R S) = bead v P Q / bead v R S :=
  ((bright_ratio h d).gauss hv).trans (head_ratio v h d).2

lemma sub_ratio (hP : P ≠ 0) (hQ : Q ≠ 0) (hT : T ≠ 0) (d : Apart R S) :
    ratio P T R S - ratio Q T R S = ratio P Q R S := by
  unfold ratio
  rw [← (works (weak_ratio hP hT d)).shape_sub (works (weak_ratio hQ hT d)),
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, sub_sub_sub_cancel_right]

omit [Weighted] [NeZero N] in
lemma ratio_self (P R S : Col N) : ratio P P R S = 0 := by
  rw [ratio, sub_self, div_eq_mul_inv, zero_mul, shape_zero]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Candles -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open UpperHalfPlane FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped LaurentSeries Manifold


def OverField {p : Primes} (K : Subfield ℂ) (w : V p) : Prop :=
  ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → Duo.diag cyclHat (resC σ) • w = w


structure GlowRoot (N : ℕ) [NeZero N] (n : ℕ) (x : X)
    (s : ℂ⸨X⸩) (F : ℍ → ℂ) : Prop where
  holo : MDiff F
  root : F ^ n = face x
  reads : Reads N x (s ^ n)
  sum (τ : ℍ) : s.HasSumAt (q N τ) (F τ)
  skew (γ : SG) (hγ : γ ∈ CongruenceSubgroup.Gamma N)
      (h : γ 0 1 = 0) (τ : ℍ) : F (γ • τ) = F τ

class Candles : Prop extends Globe, Passive where
  rep {p : Primes} {K : Subfield ℂ} {w : V p} {N k : ℕ}
     (hN : 3 ≤ N)
     (hw : At N w) (hk : (p.val ^ k : ℕ) • w = 0) (h : OverField K w) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (full N) (p.val ^ k) x ∧
      x ∈ based K ∧ Light x ∧ shine x = 1
  root {N} [NeZero N] (hN : 3 ≤ N) {n} (hn : n ≠ 0) {x}
     (hx : Horiz (full N) n x) (hl : Light x) :
    ∃ s F, GlowRoot N n x s F
  wick {K} (hK : HasRoots K 3) :
    ∃ x, Light x ∧ x ∈ fiber 3 K ∧ x ≠ 0 ∧ far x < 1

variable {p : Primes} {w : V p} {K : Subfield ℂ} {N : ℕ} [Candles]

lemma OverField.rep_prime (h : OverField K w)
    (hN : 3 ≤ N) (hw : At N w) (hk : p.val • w = 0) :
    ∃ x, Rep p.val w x ∧ Horiz (full N) p.val x ∧
      x ∈ based K ∧ Light x ∧ shine x = 1 := by
  simpa only [pow_one] using Candles.rep (k := 1) hN hw (by rwa [pow_one]) h

lemma OverField.rep_fiber (h : OverField K w)
    (hN : 3 ≤ N) (hK : HasRoots K N)
    (hw : At N w) {k : ℕ} (hk : (p.val ^ k : ℕ) • w = 0) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (fiber N K) (p.val ^ k) x := by
  obtain ⟨x,hx,hx',hk',-⟩ := Candles.rep hN hw hk h
  exact ⟨x,hx,hx'.to_fiber hN hK hk'⟩

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.FiberAPI -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)



structure Flake (v : AbsoluteValue ℂ ℝ) (x : X) : Prop where
  horiz (w) (hw : XPlace w) (hc : ¬ Cusp w) : w x = 1
  vert (a : CX) : gaussV v (a • x) = 1


def column {R : Type*} [CommRing R] (g : GL2 R) (T : R × R) : R × R :=
  (g.a * T.1 + g.b * T.2, g.c * T.1 + g.d * T.2)


structure Riser (v : AbsoluteValue ℂ ℝ) (N : ℕ) (K : Subfield ℂ)
    (t : X) (w : AbsoluteValue X ℝ) (f R : X) : Prop where
  mem : f ∈ fiber N K
  flake : Flake v f
  bounds (u) (hu : XPlace u) (h : u t < 1) : u f ≤ 1 ∧ u R ≤ 1
  good : ∃ c ∈ K, v c = 1 ∧ w (R - constX c) < 1


structure Sprue (v : AbsoluteValue ℂ ℝ) (b N : ℕ) [NeZero N]
    (K : Subfield ℂ) (t : X) (w : AbsoluteValue X ℝ) (k₀ : KA) : Prop where
  place : XPlace w
  above : w t < 1
  det : KA.det k₀ = 1
  test (a : CX) (h : a.base = 1) (k : KA) (ha : a.ga = ig k)
      (hk : k ∈ (Level.full b).ka) :
    ∃ f R, R = f ^ (N/b) / t ∧
      Riser v N K t w f R ∧
      (1 ≤ w (a • R) → ∃ x, KA.res N (k₀*k*k₀⁻¹) = GL2.upper x)

class FiberAPI : Prop extends Candles where
  edge_gauss {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      {t} (ht : Edge b t) (a : CX) :
    gaussV v (a • t) = 1 ∧ ∀ c, 1 ≤ gaussV v (a • t - constX c)
  cusp_packet {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      {N} [NeZero N] (d : b ∣ N) {K} (hK : HasRoots K N) {t} (ht : Edge b t) :
    ∃ w k₀, Sprue v b N K t w k₀

  tame {b} (hb : Pedestal b) {v q} (hv : Reduces v q)
      {N} (d : b ∣ N) (hq : ¬ q.val ∣ N) {K} (hK : HasRoots K N)
      {a : CX} (ha : a.ga ∈ (Level.full b).ga) (h : a.ga ∉ (Level.full N).ga) :
    ∃ f ∈ fiber N K, a • f ∈ fiber N K ∧ Flake v f ∧ Flake v (a • f - f)

  tooth_action {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b)
      (n : ℕ) (T) {a : CX} {k} (ha : a.ga = ig k) (hk : k ∈ (Level.full b).ka) :
    a • tooth b q n T = tooth b q n (column (k q) T)
  tooth_gauss {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      (n : ℕ) (S T) {a : CX} {k} (ha : a.ga = ig k) :
    gaussV v (a • (tooth b q n S - tooth b q n T)) =
      v (dew q n (column (k q) (S - T)))

namespace Flake

variable {v : AbsoluteValue ℂ ℝ} {x y : X}

lemma gauss (hx : Flake v x) : gaussV v x = 1 := by
  simpa only [one_smul] using hx.vert 1

lemma ne_zero (hx : Flake v x) : x ≠ 0 := by
  rintro rfl
  simpa using hx.gauss

lemma make [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted]
    (hv : IsNonarchimedean v)
    (h : ∀ w, XPlace w → ¬ Cusp w → w x = 1)
    (g : ∀ a : CX, a.ga ∈ Set.range ig → gaussV v (a • x) = 1) :
    Flake v x where
  horiz := h
  vert a := by
    obtain ⟨b,hb,_,e⟩ := gauss_ride_integral hv a
    exact (e x).trans (g b hb)

lemma smul [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted] (hx : Flake v x)
    (a : CX) : Flake v (a • x) where
  horiz w hw hc := hx.horiz _ (hw.ride a) ((cusp_ride hw a).not.mpr hc)
  vert b := by rw [← mul_smul, hx.vert]

lemma mul (hx : Flake v x) (hy : Flake v y) : Flake v (x * y) where
  horiz w hw hc := by rw [map_mul, hx.horiz w hw hc, hy.horiz w hw hc, mul_one]
  vert a := by rw [← companion_apply, map_mul, map_mul,
    companion_apply, companion_apply, hx.vert, hy.vert, mul_one]

lemma inv (hx : Flake v x) : Flake v x⁻¹ where
  horiz w hw hc := by rw [map_inv₀, hx.horiz w hw hc, inv_one]
  vert a := by rw [← companion_apply, map_inv₀, map_inv₀, companion_apply, hx.vert, inv_one]

lemma div (hx : Flake v x) (hy : Flake v y) : Flake v (x / y) :=
  (div_eq_mul_inv x y).symm ▸ hx.mul hy.inv

lemma pow (hx : Flake v x) (n : ℕ) : Flake v (x ^ n) where
  horiz w hw hc := by rw [map_pow, hx.horiz w hw hc, one_pow]
  vert a := by rw [← companion_apply, map_pow, map_pow, companion_apply, hx.vert, one_pow]

end Flake

lemma Edge.flake [FiberAPI] {b t} (ht : Edge b t) (hb : Pedestal b)
    {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) : Flake v t where
  horiz _ := ht.unit hb
  vert a := (FiberAPI.edge_gauss hb hv hq ht a).1

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Sail -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

section

variable {R : Type*} [CommRing R]

def spin (g : GL2 R) : (R × R) →+ (R × R) where
  toFun := column g
  map_zero' := by ext <;> simp [column]
  map_add' _ _ := by ext <;> simp [column] <;> ring

lemma spin_fst (g : GL2 R) (P) :
    (spin g P).1 = g.a * P.1 + g.b * P.2 := rfl

lemma spin_snd (g : GL2 R) (P) :
    (spin g P).2 = g.c * P.1 + g.d * P.2 := rfl

lemma spin_mul (g h : GL2 R) (P) : spin (g*h) P = spin g (spin h P) := by
  ext <;> simp [spin_fst, spin_snd] <;> ring

lemma spin_one (P : R × R) : spin 1 P = P := by
  ext <;> simp [spin_fst, spin_snd]

lemma spin_inv (g : GL2 R) (P) : spin g⁻¹ (spin g P) = P := by
  rw [← spin_mul, inv_mul_cancel, spin_one]

lemma spin_injective (g : GL2 R) : Function.Injective (spin g) :=
  Function.LeftInverse.injective (spin_inv g)

lemma spin_ne (g : GL2 R) {P} (h : P ≠ 0) : spin g P ≠ 0 :=
  by simpa only [map_zero] using (spin_injective g).ne h

end

variable {N : ℕ} {P Q R S : Col N}

lemma Apart.rotate (h : Apart P Q) (g) : Apart (spin g P) (spin g Q) where
  left := spin_ne g h.left
  right := spin_ne g h.right
  sum := by rw [← map_add]; exact spin_ne g h.sum
  diff := by rw [← map_sub]; exact spin_ne g h.diff


abbrev spoke (N : ℕ) [NeZero N] (σ : Gal(ℂ/ℚ)) :=
  GL2.diagA (cyc N σ.toRingEquiv)

lemma asRow_spoke [NeZero N] (σ) (P : Col N) :
    Matrix.vecMul (asRow P) (MCurve.diag (cyc N σ.toRingEquiv)) =
      asRow (spin (spoke N σ) P) := by
  apply row_ext
  · rw [diag_zero]
    simp [asRow, spin_snd, spoke]
  · rw [diag_one]
    simp [asRow, spin_fst, spoke, mul_comm]

open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm UpperHalfPlane

lemma asRow_sg (γ : SG) (P : Col N) :
    Matrix.vecMul (asRow P) (red N γ⁻¹).val =
      asRow (spin (sg _ γ) P) := by
  apply row_ext <;> simp [asRow, spin_fst, spin_snd,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring

variable [NeZero N]

lemma tx_slash (P : Col N) (γ : SG) :
    tx P ∣[(2 : ℤ)] γ⁻¹ = tx (spin (sg _ γ) P) :=
  (slash_torsion (Or.inl rfl) (asRow P) γ⁻¹).trans
    (congrArg (torsion 2) (asRow_sg γ P))

variable [Weighted]

lemma sg_ratio (γ : SG) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    sgAct γ (ratio P Q R S) =
      ratio (spin (sg _ γ) P) (spin (sg _ γ) Q) (spin (sg _ γ) R) (spin (sg _ γ) S) := by
  rw [ratio, sgAct_shape γ (works (weak_ratio hP hQ d)),
    show (0:ℤ) = 2-2 by decide, div_slash_SL2, ratio]
  simp only [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, tx_slash]

lemma auto_tx (σ : Gal(ℂ/ℚ)) (hP : P ≠ 0) :
    MCurve.auto σ.toRingEquiv (expansion N (tx P)) =
      expansion N (tx (spin (spoke N σ) P)) := by
  rw [tx, auto_torsion _ (Or.inl rfl) (asRow_ne hP), asRow_spoke]
  rfl

lemma read_ratio (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    Reads N (ratio P Q R S)
      ((expansion N (tx P) - expansion N (tx Q)) /
        (expansion N (tx R) - expansion N (tx S))) := by
  rw [← (((weak_tx hP).has.sub (weak_tx hQ).has).div
    ((weak_tx d.left).has.sub (weak_tx d.right).has)).eq]
  exact Reads.of_shape (weak_ratio hP hQ d)

lemma diag_ratio (σ) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    diagAct σ (ratio P Q R S) =
      ratio (spin (spoke N σ) P) (spin (spoke N σ) Q)
        (spin (spoke N σ) R) (spin (spoke N σ) S) := by
  apply ((read_ratio hP hQ d).diagonal σ).eq
  rw [map_div₀, map_sub, map_sub, auto_tx σ hP, auto_tx σ hQ, auto_tx σ d.left, auto_tx σ d.right]
  exact read_ratio (spin_ne _ hP) (spin_ne _ hQ) (d.rotate _)

lemma opposite_model (N : ℕ) [NeZero N] {a : CX} {k} (ha : a.ga = ig k) :
    ∃ γ, KA.res N k = spoke N a.base * sg _ γ ∧
      ∀ x ∈ full N, a • x = diagAct a.base (sgAct γ x) := by
  let d := KA.diagA (cyclC a.base)
  let b := Duo.diag cyclC a.base
  have e : (b⁻¹*a).base = 1 := by simp [b]
  have g : (b⁻¹*a).ga = ig (d⁻¹*k) := by simp [d, b, ha]
  have hd : KA.det (d⁻¹*k) = 1 := by
    rw [← dpos_ig, ← g, (b⁻¹*a).eqn, e, map_one]
  obtain ⟨γ,hγ⟩ := exists_sgK_res hd N
  refine ⟨γ, ?_, fun x hx => ?_⟩
  · rw [← res_sgK, hγ, map_mul, map_inv, KA.res_diagA, cyclC_res, spoke, mul_inv_cancel_left]
  · rw [← companion_diag, ← beam_sg hd hx hγ, ← g, ← companion_beam e, ← mul_smul,
      mul_inv_cancel_left]


abbrev sail (k : KA) : Col N →+ Col N := spin (KA.res N k)

lemma smul_ratio {a : CX} {k} (ha : a.ga = ig k)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    a • ratio P Q R S = ratio (sail k P) (sail k Q) (sail k R) (sail k S) := by
  obtain ⟨γ,h,e⟩ := opposite_model N ha
  rw [e _ (ratio_full hP hQ d), sg_ratio γ hP hQ d,
    diag_ratio _ (spin_ne _ hP) (spin_ne _ hQ) (d.rotate _)]
  simp only [sail, h, spin_mul]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

