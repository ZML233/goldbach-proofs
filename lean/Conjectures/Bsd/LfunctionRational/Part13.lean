import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.EC.Section -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

@[simp] lemma eps_ne (l) : eps l ≠ 0 := turn_ne _
@[simp] lemma mult_ne (l x) : mult l x ≠ 0 := mul_ne_zero (eps_ne _) (phase.ne_zero _ _)

@[simp] lemma eps_zero : eps 0 = 1 := by simp [eps, AddChar.map_zero_eq_one]
@[simp] lemma eps_neg (l) : eps (-l) = eps l := by simp [eps]
@[simp] lemma mult_zero_left (x) : mult 0 x = 1 := by simp [mult]
@[simp] lemma mult_zero_right (l) : mult l 0 = eps l := by simp [mult]

lemma eps_sq {l} (hl : pr l = 0) : eps l ^ 2 = 1 := by
  obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hl
  exact (turn_sq _).mpr ⟨i^2+i*j+j^2, by simp⟩

lemma eps_add {l k} (hl : pr l = 0) (hk : pr k = 0) :
    eps (l+k) = eps l * eps k * phase l k := by
  rw [eps, eps, eps, phase_def, bar_period hl, bar_period hk,
      ←AddChar.map_add_eq_mul, ←AddChar.map_add_eq_mul]

  obtain ⟨a,b,rfl⟩ := (pr_eq_zero_iff _).mp hl
  obtain ⟨c,d,rfl⟩ := (pr_eq_zero_iff _).mp hk
  let i := a*c+b*c+b*d
  have h := (turn_sq i).mpr ⟨i,rfl⟩
  conv => rhs; rw [← mul_one (turn _), ← h, sq (turn _), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1; simp [i, Z.area]; ring

lemma eps_zsmul (n : ℤ) (l) : eps (n • l) = eps l ^ (n^2) := by
  rw [eps, eps, ← AddChar.map_zsmul_eq_zpow]
  congr 1; simp; ring

lemma mult_add_left {l k} (hl : pr l = 0) (hk : pr k = 0) (x) :
    mult (l+k) x = mult l (k+x) * mult k x := by
  simp only [mult,eps_add hl hk,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  ring

lemma mult_add_right (l x y) : mult l (x+y) = mult l x * phase l y := by
  rw [mult,mult,phase.add_right,mul_assoc]

lemma mult_zsmul (n : ℤ) (l x) : mult (n • l) (n • x) = mult l x ^ (n^2) := by
  rw [mult, mult, eps_zsmul, phase.zsmul_left, phase.zsmul_right, mul_zpow, ←zpow_mul, sq]

variable {d e : ℤ} {z w : Z} {f g : Z → ℂ}

lemma Period.congr (hf : Period d f) {x y} (h : pr x = pr y) :
    f x = mult (x-y) y ^ d * f y := by
  simpa only [sub_add_cancel] using hf (l := x-y) (by simp [h]) y

lemma Period.zero_iff (hf : Period d f) {x y} (h : pr x = pr y) : f x = 0 ↔ f y = 0 := by
  rw [hf.congr h]
  exact mul_eq_zero_iff_left (zpow_ne_zero _ (mult_ne _ _))

lemma Period.add (hf : Period d f) (hg : Period d g) : Period d fun x ↦ f x + g x :=
  fun _ hl x ↦ by dsimp only; rw [hf hl, hg hl, mul_add]

lemma Period.mul (hf : Period d f) (hg : Period e g) : Period (d+e) fun x ↦ f x * g x :=
  fun _ hl x ↦ by dsimp only; rw [hf hl, hg hl, mul_mul_mul_comm, zpow_add₀ (mult_ne _ _)]

lemma Period.div (hf : Period d f) (hg : Period e g) : Period (d-e) fun x ↦ f x / g x :=
  fun _ hl x ↦ by dsimp only; rw [hf hl, hg hl, mul_div_mul_comm, zpow_sub₀ (mult_ne _ _)]

lemma Period.translate (hf : Period d f) (u : Z) :
    Period d fun x ↦ f (x+u) * phase (d • u) x :=
  fun {l} hl x ↦ by
    dsimp only
    rw [add_assoc, hf hl, mult_add_right, phase.add_right, phase.zsmul_left, phase_swap l u]
    ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.inv (Monomial.atom (phase u l)))) d) (Monomial.atom (f (x + u)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (phase u l)) d) (Monomial.atom (phase (d • u) x)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.mul (Monomial.atom (f (x + u))) (Monomial.atom (phase (d • u) x)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma Period.pull (hf : Period d f) (n : ℤ) : Period (n^2*d) fun x ↦ f (n • x) :=
  fun {l} hl x ↦ by dsimp only; rw [smul_add, hf (by simp [hl]), mult_zsmul, ←zpow_mul]

namespace Theta

variable (T : Theta)

@[simp] lemma changeAt_ne (d z x y) : T.changeAt d z x y ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (by simp)) (by simp)

@[simp] lemma trace_zero (d z f x) : T.trace d z f x 0 = f x := by simp [trace, changeAt]

lemma trace_const (c x) : T.trace 0 0 (fun _ ↦ c) x = fun _ ↦ c := by
  funext; simp [trace, changeAt]

lemma trace_add (d z f g x) :
    T.trace d z (fun y ↦ f y + g y) x = fun t ↦ T.trace d z f x t + T.trace d z g x t := by
  funext; exact add_div ..

lemma trace_mul (d e z w f g x) :
    T.trace (d+e) (z+w) (fun y ↦ f y * g y) x =
      fun t ↦ T.trace d z f x t * T.trace e w g x t := by
  funext; simp only [trace,changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.atom (g (x + T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) (d + e)) (Monomial.mul (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (T.frame w (T.chart.symm _ri0)))) (Monomial.mul (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))) (Monomial.mul (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.div (Monomial.atom (g (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) e) (Monomial.mul (Monomial.atom (T.frame w (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_div (d e z w f g x) :
    T.trace (d-e) (z-w) (fun y ↦ f y / g y) x =
      fun t ↦ T.trace d z f x t / T.trace e w g x t := by
  funext; simp only [trace,changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.atom (g (x + T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) (d - e)) (Monomial.mul (Monomial.div (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (T.frame w (T.chart.symm _ri0)))) (Monomial.div (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))) (Monomial.div (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.div (Monomial.atom (g (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) e) (Monomial.mul (Monomial.atom (T.frame w (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_translate (d z f u x) :
    T.trace d (z+d • u) (fun y ↦ f (y+u) * phase (d • u) y) x =
      fun t ↦ T.trace d z f (x+u) t * phase (d • u) x := by
  funext; simp only [trace,changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  rw [add_right_comm]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.atom (f (x + u + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.atom (phase u x)) d) (Monomial.int_pow (Monomial.atom (phase u (T.chart.symm _ri0))) d))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.int_pow (Monomial.atom (T.frame u (T.chart.symm _ri0))) d)) (Monomial.mul (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.int_pow (Monomial.atom (phase u (T.chart.symm _ri0))) d))))) (Monomial.mul (Monomial.div (Monomial.atom (f (x + u + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.mul (Monomial.atom (T.frame x (T.chart.symm _ri0))) (Monomial.atom (T.frame u (T.chart.symm _ri0))))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.int_pow (Monomial.atom (phase u x)) d)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_pull (d z f) (n : ℤ) (x) :
    T.trace (n^2*d) (n • z) (fun y ↦ f (n • y)) x =
      fun t ↦ T.trace d z f (n • x) (n • t) := by
  funext; simp only [trace,changeAt,map_zsmul,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right, smul_add]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.atom (f (n • x + n • T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) (n ^ 2 * d)) (Monomial.mul (Monomial.int_pow (Monomial.atom (T.frame z (T.chart.symm _ri0))) n) (Monomial.int_pow (Monomial.atom (phase z (T.chart.symm _ri0))) n)))) (Monomial.div (Monomial.atom (f (n • x + n • T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.int_pow (Monomial.int_pow (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) n) n) (Monomial.int_pow (Monomial.int_pow (Monomial.atom (T.frame x (T.chart.symm _ri0))) n) n)) d) (Monomial.mul (Monomial.int_pow (Monomial.atom (T.frame z (T.chart.symm _ri0))) n) (Monomial.int_pow (Monomial.atom (phase z (T.chart.symm _ri0))) n)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_period (hf : Period d f) {l} (hl : pr l = 0) (z x) :
    T.trace d z f (l+x) = fun t ↦ mult l x ^ d * T.trace d z f x t := by
  funext; simp only [trace, changeAt]
  rw [add_assoc, hf hl, mult_add_right, Bichar.add_left, T.frame_period hl]
  ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.atom (phase l (T.chart.symm _ri0)))) d) (Monomial.atom (f (x + T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.mul (Monomial.atom (phase l (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0))))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0))))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_phase_sq {l} (hl : pr l = 0) (x) :
    T.trace 0 l (fun y ↦ phase l y ^ 2) x = fun _ ↦ phase l x ^ 2 := by
  funext; simp only [trace, changeAt, zpow_zero, one_mul, frame_period _ hl, phase.add_right]
  ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.nat_pow (Monomial.mul (Monomial.atom (phase l x)) (Monomial.atom (phase l (T.chart.symm _ri0)))) 2) (Monomial.mul (Monomial.atom (phase l (T.chart.symm _ri0))) (Monomial.atom (phase l (T.chart.symm _ri0))))) (Monomial.nat_pow (Monomial.atom (phase l x)) 2))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma tendsto_inc (x) : Tendsto (fun t ↦ x + T.chart.symm t) (𝓝 0) (𝓝 x) := by
  simpa using tendsto_const_nhds (x := x) |>.add (T.chart.symm.continuous.tendsto 0)

lemma tends_inc_ne (x) :
    Tendsto (fun t ↦ x + T.chart.symm t) (𝓝[≠] 0) (𝓝[≠] x) :=
  (T.tendsto_inc x).inf <| tendsto_principal_principal.mpr fun t ht ↦ by
    simpa using ht

lemma tends_back (x) : Tendsto (fun y ↦ T.chart (y-x)) (𝓝 x) (𝓝 0) := by
  have a : Continuous (fun y ↦ T.chart (y-x)) := by fun_prop
  simpa using a.tendsto x

lemma sec_const (c) : T.Sec 0 0 fun _ ↦ c where
  per _ hl x := by simp
  hol x := by rw [Hol, trace_const]; exact analyticAt_const

lemma sec_zero (d z) : T.Sec d z fun _ ↦ 0 where
  per _ hl x := by simp
  hol x := by
    unfold Hol trace; simp only [zero_div]
    exact analyticAt_const

lemma sec_phase_sq {l} (hl : pr l = 0) : T.Sec 0 l fun y ↦ phase l y ^ 2 where
  per _ he x := by simp [phase.add_right,mul_pow,phase_sq_period hl he]
  hol x := by rw [Hol, trace_phase_sq _ hl]; exact analyticAt_const

variable {T} {x : Z}

lemma Hol.ana (hf : T.Hol d z f x) : AnalyticAt ℂ (T.trace d z f x) 0 := hf

lemma Hol.congr (hf : T.Hol d z f x) (e : f =ᶠ[𝓝 x] g) : T.Hol d z g x :=
  hf.ana.congr <| ((T.tendsto_inc x).eventually e).mono fun _ et ↦ by
    unfold trace; rw [et]

lemma Hol.add (hf : T.Hol d z f x) (hg : T.Hol d z g x) :
    T.Hol d z (fun y ↦ f y + g y) x := by
  rw [Hol, trace_add]; exact hf.ana.add hg.ana

lemma Hol.mul (hf : T.Hol d z f x) (hg : T.Hol e w g x) :
    T.Hol (d+e) (z+w) (fun y ↦ f y * g y) x := by
  rw [Hol, trace_mul]; exact hf.ana.mul hg.ana

lemma Hol.div (hf : T.Hol d z f x) (hg : T.Hol e w g x) (ne : g x ≠ 0) :
    T.Hol (d-e) (z-w) (fun y ↦ f y / g y) x := by
  rw [Hol, trace_div]; exact hf.ana.div hg.ana (by simpa)

lemma Hol.translate {u} (hf : T.Hol d z f (x+u)) :
    T.Hol d (z+d • u) (fun y ↦ f (y+u) * phase (d • u) y) x := by
  rw [Hol, trace_translate]; exact hf.ana.mul analyticAt_const

lemma Hol.pull {n : ℤ} (hf : T.Hol d z f (n • x)) :
    T.Hol (n^2*d) (n • z) (fun y ↦ f (n • y)) x := by
  rw [Hol, trace_pull]
  exact hf.ana.comp_of_eq (f := fun t ↦ n • t)
    (by simp only [zsmul_eq_mul]; fun_prop) (smul_zero _)

lemma Hol.period (hf : T.Hol d z f x) (hp : Period d f) {y} (h : pr y = pr x) :
    T.Hol d z f y := by
  rw [Hol, ←sub_add_cancel y x, trace_period _ hp (by simp [h])]
  exact analyticAt_const.mul hf.ana

lemma Hol.tendsto (hf : T.Hol d z f x) :
    Tendsto (T.trace d z f x) (𝓝 0) (𝓝 (f x)) := by
  simpa using hf.ana.continuousAt.tendsto

lemma Hol.eventually_ne (hf : T.Hol d z f x) (hx : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  filter_upwards [(T.tends_back x).eventually (hf.tendsto.eventually_ne hx)] with y hy
  rw [trace, T.chart.symm_apply_apply, add_sub_cancel] at hy
  exact left_ne_zero_of_mul (by rwa [← div_eq_mul_inv] : f y * _ ≠ 0)

lemma Hol.eq (hf : T.Hol d z f x) (hg : T.Hol d z g x) (h : f =ᶠ[𝓝[≠] x] g) : f x = g x := by
  have t : T.trace d z f x =ᶠ[𝓝[≠] 0] T.trace d z g x :=
    ((T.tends_inc_ne x).eventually h).mono fun _ ht ↦ by rw [trace, trace, ht]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) t

lemma Sec.adjust (hf : T.Sec d z f) (hd : d = e) (hz : z = w) : T.Sec e w f := hd ▸ hz ▸ hf

lemma Sec.congr (hf : T.Sec d z f) (h : ∀ x, f x = g x) : T.Sec d z g := funext h ▸ hf

lemma Sec.add (hf : T.Sec d z f) (hg : T.Sec d z g) : T.Sec d z fun x ↦ f x + g x :=
  ⟨hf.per.add hg.per, fun x ↦ (hf.hol x).add (hg.hol x)⟩

lemma Sec.mul (hf : T.Sec d z f) (hg : T.Sec e w g) : T.Sec (d+e) (z+w) fun x ↦ f x * g x :=
  ⟨hf.per.mul hg.per, fun x ↦ (hf.hol x).mul (hg.hol x)⟩

lemma Sec.div (hf : T.Sec d z f) (hg : T.Sec e w g) (ne : ∀ x, g x ≠ 0) :
    T.Sec (d-e) (z-w) fun x ↦ f x / g x :=
  ⟨hf.per.div hg.per, fun x ↦ (hf.hol x).div (hg.hol x) (ne x)⟩

lemma Sec.translate (hf : T.Sec d z f) (u) :
    T.Sec d (z+d • u) fun x ↦ f (x+u) * phase (d • u) x :=
  ⟨hf.per.translate u, fun x ↦ (hf.hol (x+u)).translate⟩

lemma Sec.pull (hf : T.Sec d z f) (n : ℤ) :
    T.Sec (n^2*d) (n • z) fun x ↦ f (n • x) :=
  ⟨hf.per.pull n, fun _ ↦ (hf.hol _).pull⟩

lemma Sec.pull_nat (hf : T.Sec d z f) (n : ℕ) :
    T.Sec ((n:ℤ)^2*d) (n • z) fun x ↦ f (n • x) := by simpa using hf.pull n

lemma Sec.flip (hf : T.Sec d z f) : T.Sec d (-z) fun x ↦ f (-x) := by simpa using hf.pull (-1)

lemma Sec.relabel (hf : T.Sec d z f) (h : pr w = pr z) :
    T.Sec d w fun x ↦ f x * phase (w-z) x ^ 2 :=
  (hf.mul (T.sec_phase_sq (by simp [h]))).adjust (add_zero _) (add_sub_cancel ..)

lemma Sec.const_mul (hf : T.Sec d z f) (c : ℂ) : T.Sec d z fun x ↦ c * f x :=
  ((T.sec_const c).mul hf).adjust (zero_add _) (zero_add _)

lemma Sec.mul_const (hf : T.Sec d z f) (c : ℂ) : T.Sec d z fun x ↦ f x * c :=
  (hf.mul (T.sec_const c)).adjust (add_zero _) (add_zero _)

lemma Sec.div_const (hf : T.Sec d z f) (c : ℂ) : T.Sec d z fun x ↦ f x / c := by
  simp only [div_eq_mul_inv]; exact hf.mul_const _

lemma Sec.neg (hf : T.Sec d z f) : T.Sec d z fun x ↦ - f x := by simpa using hf.const_mul (-1)

lemma Sec.sub (hf : T.Sec d z f) (hg : T.Sec d z g) : T.Sec d z fun x ↦ f x - g x := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma Sec.pow (hf : T.Sec d z f) (n : ℕ) : T.Sec (n*d) (n • z) fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using T.sec_const 1
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul, succ_nsmul, pow_succ] using ih.mul hf


def space (T : Theta) (d : ℤ) (z : Z) : Submodule ℂ (Z → ℂ) where
        carrier := {f | T.Sec d z f}
  /- -/ add_mem' := Sec.add
        zero_mem' := T.sec_zero d z
        smul_mem' _ _ hf := Sec.const_mul hf _

lemma mem_space : f ∈ T.space d z ↔ T.Sec d z f := .rfl

lemma space_sec (f : T.space d z) : T.Sec d z f.val := f.property

variable {ι : Type*}

lemma Sec.sum {s : Finset ι} {f : ι → Z → ℂ} (h : ∀ i ∈ s, T.Sec d z (f i)) :
    T.Sec d z fun x ↦ ∑ i ∈ s, f i x :=
  Sec.congr (mem_space.mp ((T.space d z).sum_mem h)) fun _ ↦ Finset.sum_apply ..

lemma Sec.prod {s : Finset ι} {f : ι → Z → ℂ} {d : ι → ℤ} {z : ι → Z}
    (h : ∀ i ∈ s, T.Sec (d i) (z i) (f i)) :
    T.Sec (∑ i ∈ s, d i) (∑ i ∈ s, z i) fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T.sec_const 1
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj ↦ h j (by simp [hj])))


lemma sec_of_pull {n : ℕ} (hn : n ≠ 0) (hp : Period d f)
    (hf : T.Sec ((n:ℤ)^2*d) (n • z) (fun x ↦ f (n • x))) : T.Sec d z f := by
  refine ⟨hp, fun x ↦ ?_⟩
  let : NeZero n := ⟨hn⟩
  have h := (hf.hol (Z.frac n x)).ana.comp_of_eq (f := fun t ↦ t / (n:ℂ)) (x := (0:ℂ))
    analyticAt_id.div_const (zero_div _)
  refine h.congr <| .of_forall fun t ↦ ?_
  have e := T.trace_pull d z f n (Z.frac n x)
  simp only [natCast_zsmul, Z.nsmul_frac] at e
  rw [Function.comp_apply,e]
  dsimp only
  rw [nsmul_eq_mul, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn)]

end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.EC.Sigma -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

@[simp] lemma sigma_neg (x) : T.sigma (-x) = -T.sigma x := by
  simp [sigma, theta_neg, Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]

@[simp] lemma sigma_eq_zero (x) : T.sigma x = 0 ↔ pr x = 0 := by
  simp [sigma, T.sne, theta_zero_iff, T.coord_lat]

@[simp] lemma sigma_zero : T.sigma 0 = 0 := by simp

@[simp] lemma psi_eq_zero (z x) : T.psi z x = 0 ↔ pr x + pr z = 0 := by simp [psi]

@[simp] lemma psi_zero_left (x) : T.psi 0 x = T.sigma x := by simp [psi]

@[simp] lemma psi_zero_right (z) : T.psi z 0 = T.sigma z := by simp [psi]

lemma q_quad_add (x y) :
    T.q (x+y) (x+y) = T.q x x * T.q y y * T.lin x y * T.frame x y := by
  simp only [frame_def,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y x))) (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y y)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y y))) (Monomial.atom (T.lin x y))) (Monomial.div (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y x))) (Monomial.atom (T.lin x y)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma lin_def (x y) :
    T.lin x y = Complex.exp (2 * Real.pi * Complex.I * Z.v x * T.coord y) := rfl

lemma q_quad_period {l} (hl : pr l = 0) :
    T.q l l = Complex.exp (Z.v l * T.coord l * (Real.pi * Complex.I)) := by
  change Complex.exp _ * T.gauge (pr l) (pr l) = _
  simp [bar_period hl,Z.area,mul_comm,hl]

lemma sigma_period {l} (hl : pr l = 0) (x) : T.sigma (l+x) = mult l x * T.sigma x := by
        let H : AddSubgroup Z := {
          carrier := {l | pr l = 0 ∧ ∀ x, T.sigma (l+x) = mult l x * T.sigma x}
          zero_mem' := ⟨by simp, by simp⟩
    /- -/ add_mem' := fun ha hb ↦ ⟨by simp [ha.1,hb.1], fun x ↦ by
            rw [add_assoc, ha.2, hb.2, mult_add_left ha.1 hb.1, mul_assoc]⟩
          neg_mem' := fun {a} ha ↦ ⟨by simp [ha.1], fun x ↦ by
            rw [show -a+x = -(a + -x) by abel, sigma_neg, ha.2]
            simp [mult,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]⟩
        }
        have h1 : Z.mk 1 0 ∈ H := by
          have hp : pr (Z.mk 1 0) = 0 := by simpa using period 1 0
          refine ⟨hp, fun y ↦ ?_⟩
          rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _)]
          simp [mult,eps,turn_one,coord_def,theta_one,lin_def,sigma]; ring
        have h2 : Z.mk 0 1 ∈ H := by
          have hp : pr (Z.mk 0 1) = 0 := by simpa using period 0 1
          refine ⟨hp, fun y ↦ ?_⟩
          rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _),
            show T.coord (Z.mk 0 1) = T.tau by simp [coord_def], theta_tau]
          simp [mult,eps,turn_one,lin_def,sigma]

          have he : ex (-((T.tau:ℂ)/2) - T.coord y) *
              Complex.exp ((T.tau:ℂ) * (Real.pi * Complex.I)) *
              Complex.exp (2 * Real.pi * Complex.I * T.coord y) = 1 := by
            rw [ex, ←Complex.exp_add, ←Complex.exp_add, ←Complex.exp_zero]
            congr 1; unfold OAI.NumberTheory.Transcendence.tatePeriod; ring
          conv => rhs; rw [← mul_one (_*_ : ℂ), ← he]
          ac_rfl
        have : l ∈ H := by
          obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hl
          rw [show Z.mk i j = i • Z.mk 1 0 + j • Z.mk 0 1 by apply Z.ext <;> simp]
          exact H.add_mem (H.zsmul_mem h1 _) (H.zsmul_mem h2 _)
        exact this.2 x

lemma trace_sigma (x) :
    T.trace 1 0 T.sigma x = fun t ↦
      T.s * theta T.tau (T.coord x + t/T.s) * T.q x x *
      Complex.exp (2 * Real.pi * Complex.I * Z.v x * (t/T.s)) := by
  funext t
  rw [trace,sigma,q_quad_add,lin_def,map_add,coord_chart_symm,changeAt]
  simp only [Bichar.zero_left,zpow_one]; ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord x + t / T.s)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t)))) (Monomial.atom (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Z.v x) * (t / T.s))))) (Monomial.atom (T.frame x (T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.frame x (T.chart.symm t)))) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord x + t / T.s)))) (Monomial.atom (T.q x x))) (Monomial.atom (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Z.v x) * (t / T.s))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma sec_sigma : T.Sec 1 0 T.sigma where
  per _ hl x := by rw [sigma_period _ hl, zpow_one]
  hol x := by
    rw [Hol, trace_sigma]
    have h1 : AnalyticAt ℂ (fun t => theta T.tau (T.coord x + t / T.s)) 0 :=
      (joint_theta _ _).slice.comp (analyticAt_const.add (analyticAt_id.div analyticAt_const T.sne))
    have h2 : AnalyticAt ℂ (fun t => Complex.exp (2 * Real.pi * Complex.I * Z.v x * (t / T.s))) 0 :=
      (analyticAt_const.mul (analyticAt_id.div analyticAt_const T.sne)).cexp'
    exact ((analyticAt_const.mul h1).mul analyticAt_const).mul h2

lemma sec_psi (z) : T.Sec 1 z (T.psi z) := by
  unfold psi; simpa using T.sec_sigma.translate z

lemma trace_psi (z x) :
    T.trace 1 z (T.psi z) x = fun t ↦ T.trace 1 0 T.sigma (x+z) t * phase z x := by
  unfold psi; simpa using T.trace_translate 1 0 T.sigma z x

lemma deriv_trace_sigma_zero : HasDerivAt (T.trace 1 0 T.sigma 0) 1 0 := by
  rw [trace_sigma]
  have h := (deriv_theta_zero T.tau).comp_of_eq 0
    ((hasDerivAt_id' 0).div_const T.s) (by simp)
  simpa [T.sne, Function.comp_def] using h.const_mul T.s

lemma deriv_trace_sigma_period {l} (hl : pr l = 0) :
    HasDerivAt (T.trace 1 0 T.sigma l) (eps l) 0 := by
  rw [← add_zero l, trace_period _ T.sec_sigma.per hl 0 0]
  simpa using T.deriv_trace_sigma_zero.const_mul (eps l)

lemma deriv_trace_psi_period {z x} (h : pr (x+z) = 0) :
    HasDerivAt (T.trace 1 z (T.psi z) x) (eps (x+z) * phase z x) 0 := by
  rw [trace_psi]
  exact (T.deriv_trace_sigma_period h).mul_const _

lemma psi_swap (z x) : T.psi z x = T.psi x z * phase z x ^ 2 := by
  rw [psi, psi, phase_swap x z, add_comm x z]
  ((apply (Monomial.prove (Monomial.mul (Monomial.atom (T.sigma (z + x))) (Monomial.atom (phase z x))) (Monomial.mul (Monomial.mul (Monomial.atom (T.sigma (z + x))) (Monomial.inv (Monomial.atom (phase z x)))) (Monomial.nat_pow (Monomial.atom (phase z x)) 2)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma psi_add (z x y) :
    T.psi z (x+y) * phase y x = T.psi (z+y) x * phase z y := by
  rw [psi,psi,show x+y+z=x+(z+y) by abel, phase.add_right, phase.add_left]; ac_rfl

lemma psi_period_left {l} (hl : pr l = 0) (z x) :
    T.psi (l+z) x = mult l z * T.psi z x * phase l x ^ 2 := by
  rw [psi_swap, (T.sec_psi _).per hl, zpow_one, phase.add_left, psi_swap T z]; ring

lemma psi_period {l} (hl : pr l = 0) (z x) :
    T.psi z (l+x) = mult l x * T.psi z x := by rw [(T.sec_psi _).per hl,zpow_one]

lemma lead_of_period {l} (hl : pr l = 0) : T.lead l = eps l := ite_eq_left hl

lemma lead_of_ne {x} (h : pr x ≠ 0) : T.lead x = T.sigma x := ite_eq_right h

@[simp] lemma lead_ne (x) : T.lead x ≠ 0 := by
  by_cases h : pr x = 0
  · rw [lead_of_period T h]; exact eps_ne _
  · simp [T.lead_of_ne h,h]

@[simp] lemma lead_zero : T.lead 0 = 1 := by rw [lead_of_period _ (map_zero _),eps_zero]

lemma lead_period {l} (hl : pr l = 0) (x) :
    T.lead (l+x) = mult l x * T.lead x := by
  by_cases h : pr x = 0
  · rw [lead_of_period T h, lead_of_period T (by simp [hl,h]), eps_add hl h, mult]
    ac_rfl
  · rw [T.lead_of_ne h, T.lead_of_ne (by simp [hl,h]), sigma_period T hl]

lemma period_lead : Period 1 T.lead := fun _ hl x ↦ by rw [lead_period T hl,zpow_one]

end Theta

open Filter Topology

lemma eventually_pr_ne (x : Z) (a : Pt) : ∀ᶠ y in 𝓝[≠] x, pr y ≠ a := by
  rcases ne_or_eq (pr x) a with ne|rfl
  · exact (continuous_pr.continuousAt.eventually_ne ne).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x (show (0:ℝ) < 1 by norm_num))] with y hy e h
  rw [Metric.mem_ball, dist_eq_norm] at e
  exact e.not_ge (one_le_norm (by simp [h]) (sub_ne_zero.mpr hy))

lemma Theta.eventually_psi_ne (T : Theta) (z x) : ∀ᶠ y in 𝓝[≠] x, T.psi z y ≠ 0 :=
  (eventually_pr_ne x (-pr z)).mono fun y hy h ↦
    hy (eq_neg_of_add_eq_zero_left ((T.psi_eq_zero z y).mp h))

end OAI.NumberTheory.RankCircuits.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.EC.Division -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

namespace Theta

variable {T : Theta} {d e : ℤ} {z w : Z} {f g : Z → ℂ}


def diff (T : Theta) (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) : ℂ :=
  deriv (T.trace d z f x) 0

lemma diff_period (hp : Period d f) (z) : Period d (T.diff d z f) := by
  intro l hl x
  rw [diff, T.trace_period hp hl, diff, deriv_const_mul_field]

lemma ana_dslope {f : ℂ → ℂ} {x} (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (dslope f x) x := by
  let s := {y | AnalyticAt ℂ f y}
  have hs : s ∈ 𝓝 x := h.eventually_analyticAt
  have a : DifferentiableOn ℂ f s :=
    fun y hy ↦ (show AnalyticAt ℂ f y from hy).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hs).mpr a).analyticAt hs

lemma Sec.divide (hf : T.Sec d z f) (hg : T.Sec e w g)
    (h : ∀ x, g x = 0 → f x = 0 ∧ T.diff e w g x ≠ 0) :
    ∃ v, T.Sec (d-e) (z-w) v ∧ ∀ x, f x = g x * v x := by
  classical
  let v := fun x ↦ if g x = 0 then T.diff d z f x / T.diff e w g x else f x / g x
  have eq (x) : f x = g x * v x := by
    by_cases hx : g x = 0
    · rw [hx,zero_mul]; exact (h x hx).1
    · simp [v,hx]; field_simp
  refine ⟨v, ⟨?_,?_⟩, eq⟩
  · intro l hl x
    unfold v
    simp only [show g (l+x) = 0 ↔ g x = 0 from hg.per.zero_iff (by simp [hl])]
    split
    · exact ((diff_period hf.per z).div (diff_period hg.per w)) hl x
    · exact (hf.per.div hg.per) hl x

  · intro x
    rcases ne_or_eq (g x) 0 with hx|hx
    · refine ((hf.hol x).div (hg.hol x) hx).congr ?_
      exact ((hg.hol x).eventually_ne hx).mono fun y hy ↦ (ite_eq_right hy).symm
    obtain ⟨hfx,hd⟩ := h x hx
    have hd' : dslope (T.trace e w g x) 0 0 ≠ 0 := by rwa [dslope_same]
    have ag := ana_dslope (hg.hol x).ana
    refine ((ana_dslope (hf.hol x).ana).div ag hd').congr ?_
    filter_upwards [ag.continuousAt.eventually_ne hd'] with t ht
    rw [Pi.div_apply]
    rcases ne_or_eq t 0 with ht'|rfl
    · rw [div_eq_iff ht, dslope_of_ne _ ht', dslope_of_ne _ ht',
          slope_def_field,slope_def_field,trace_zero,trace_zero,hfx,hx,sub_zero,sub_zero]
      have hh := congrFun (T.trace_mul e (d-e) w (z-w) g v x) t
      rw [add_sub_cancel,add_sub_cancel,←funext eq] at hh
      rw [hh]; ring
    · rw [dslope_same,dslope_same,trace_zero]; exact (ite_eq_left hx).symm

lemma Sec.divide_psi (hf : T.Sec d z f) {a} (ha : f (-a) = 0) :
    ∃ v, T.Sec (d-1) (z-a) v ∧ ∀ x, f x = T.psi a x * v x := by
  refine hf.divide (T.sec_psi a) ?_
  intro x hx
  rw [psi_eq_zero] at hx
  have e : pr x = pr (-a) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hx
  refine ⟨(hf.per.zero_iff e).mpr ha, ?_⟩
  rw [diff, (T.deriv_trace_psi_period (by rw [map_add,hx])).deriv]
  exact mul_ne_zero (eps_ne _) (phase.ne_zero _ _)

lemma sec_local {f} (h : ∀ x, ∃ e w g, T.Sec e w g ∧
    T.Sec (d+e) (z+w) (fun y ↦ f y * g y) ∧ g x ≠ 0) : T.Sec d z f where
  per l hl x := by
    obtain ⟨e,w,g,hg,hfg,hx⟩ := h x
    apply mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero e (mult_ne l x)) hx)
    rw [←hg.per hl]
    have a := hfg.per hl x
    rw [a,zpow_add₀ (mult_ne l x), hg.per hl]; ac_rfl
  hol x := by
    obtain ⟨e,w,g,hg,hfg,hx⟩ := h x
    have a := (hfg.hol x).div (hg.hol x) hx
    rw [add_sub_cancel_right,add_sub_cancel_right] at a
    exact a.congr (((hg.hol x).eventually_ne hx).mono fun _ hy ↦ mul_div_cancel_right₀ _ hy)


lemma sec_glue {ι : Type*} {e : ι → ℤ} {w : ι → Z} {g f : ι → Z → ℂ}
    (hg : ∀ i, T.Sec (e i) (w i) (g i))
    (hf : ∀ i, T.Sec (d+e i) (z+w i) (f i))
    (compat : ∀ i j x, f i x * g j x = f j x * g i x)
    (cover : ∀ x, ∃ i, g i x ≠ 0) :
    ∃ v, T.Sec d z v ∧ ∀ i x, f i x = v x * g i x := by
  choose k hk using cover
  let v := fun x ↦ f (k x) x / g (k x) x
  have eq (i x) : f i x = v x * g i x := by
    unfold v
    rw [div_mul_eq_mul_div, eq_div_iff (hk x)]
    exact compat i (k x) x
  exact ⟨v, sec_local fun x ↦ ⟨_,_,_,hg _,(hf _).congr (eq _),hk x⟩, eq⟩

end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Factor -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

namespace Theta

variable {T : Theta} {d : ℤ} {z : Z} {f : Z → ℂ}

lemma Hol.ana_plain {x} (h : T.Hol 0 0 f x) :
    AnalyticAt ℂ (f ∘ T.chart.symm) (T.chart x) := by
  have a := h.ana.comp_of_eq (f := fun t ↦ t - T.chart x)
    (analyticAt_id.sub analyticAt_const) (sub_self _)
  simpa [Function.comp_def,trace,changeAt] using a

lemma Sec.entire (hf : T.Sec 0 0 f) : Differentiable ℂ (f ∘ T.chart.symm) := by
  intro t
  obtain ⟨x,rfl⟩ := T.chart.surjective t
  exact (hf.hol x).ana_plain.differentiableAt

lemma Sec.constant (hf : T.Sec 0 0 f) (x y) : f x = f y := by
  have c : Continuous f := by
    simpa [Function.comp_def] using hf.entire.continuous.comp T.chart.continuous
  have b : Bornology.IsBounded (Set.range (f ∘ T.chart.symm)) := by
    refine ((isCompact_closedBall 0 (1/2)).image c).isBounded.subset ?_
    rintro _ ⟨t,rfl⟩
    let p := pr (T.chart.symm t)
    exact ⟨p.up, by simpa using p.norm_le, by simpa using hf.per.congr (pr_up p)⟩
  simpa using hf.entire.apply_eq_apply_of_bounded b (T.chart x) (T.chart y)

lemma Sec.zero_of_negative (hf : T.Sec d z f) (hd : d < 0) (x) : f x = 0 := by
  let n := (-d-1).toNat
  let g := fun y ↦ f y * T.psi (-z) y * T.psi 0 y ^ n
  have hg : T.Sec 0 0 g :=
    ((hf.mul (T.sec_psi _)).mul ((T.sec_psi _).pow n)).adjust (by omega) (by simp)
  refine (hf.hol x).eq ((T.sec_zero d z).hol x) ?_
  filter_upwards [T.eventually_psi_ne (-z) x, T.eventually_psi_ne 0 x] with y h1 h2
  have e : g y = 0 := by
    rw [hg.constant y z]
    have : T.psi (-z) z = 0 := by simp
    simp [g,this]
  exact (mul_eq_zero_iff_right h1).mp
    ((mul_eq_zero_iff_right (pow_ne_zero n h2)).mp e)

lemma Sec.exists_zero (hf : T.Sec d z f) (hd : 0 < d) : ∃ x, f x = 0 := by
  by_contra! h
  exact one_div_ne_zero (h 0)
    (((T.sec_const 1).div hf h).zero_of_negative (by omega) 0)

lemma Sec.zero_of_many (hf : T.Sec d z f) (s : Finset Pt)
    (hm : ∀ x, pr x ∈ s → f x = 0) (hd : d < s.card) (x) : f x = 0 := by
  classical
  induction s using Finset.induction_on generalizing d z f with
  | empty => exact hf.zero_of_negative (by simpa using hd) x
  | @insert p s hp ih =>
    obtain ⟨v,hv,eq⟩ := hf.divide_psi (a := -p.up) (hm _ (by simp))
    rw [Finset.card_insert_of_notMem hp] at hd
    rw [eq, ih hv _ (by omega), mul_zero]
    intro y hy
    have h := hm y (by simp [hy])
    rw [eq,mul_eq_zero,psi_eq_zero,map_neg,pr_up,←sub_eq_add_neg,sub_eq_zero] at h
    exact h.resolve_left (by rintro rfl; contradiction)

lemma Sec.odd (hf : T.Sec 1 0 f) (x) : f (-x) = -f x := by
  classical
  let i : Grid 2 ↪ Pt := Function.Embedding.subtype _
  let s := (Finset.univ.erase (0 : Grid 2)).map i
  have hs : (1:ℤ) < s.card := by norm_num [s, Grid.card, Finset.card_erase_of_mem]
  apply eq_neg_of_add_eq_zero_left
  refine ((hf.flip.adjust rfl (neg_zero)).add hf).zero_of_many s ?_ hs x
  intro y hy
  obtain ⟨p,hp,e⟩ := Finset.mem_map.mp hy
  change (p : Pt) = pr y at e
  have eq : pr (-y) = pr y := by
    have := p.val_killed
    rw [e,two_smul] at this
    rw [map_neg, neg_eq_iff_add_eq_zero]
    exact this
  have ne : T.sigma y ≠ 0 := by
    rw [Ne,sigma_eq_zero,←e]
    exact fun h ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext h)
  have m := T.sec_sigma.per.congr eq
  rw [sigma_neg,←neg_one_mul, mul_left_inj' ne] at m
  rw [hf.per.congr eq, ←m, neg_one_mul, neg_add_cancel]

lemma Sec.zero_of_one (hf : T.Sec 1 z f) : f (-z) = 0 := by
  have e := ((hf.translate (-z)).adjust rfl (by simp)).odd 0
  simp at e
  linear_combination (norm := ring) e / 2

lemma Sec.factor_one (hf : T.Sec 1 z f) :
    ∃ c : ℂ, ∀ x, f x = c * T.psi z x := by
  obtain ⟨v,hv,eq⟩ := hf.divide_psi hf.zero_of_one
  rw [sub_self,sub_self] at hv
  exact ⟨v 0, fun x ↦ by rw [eq,hv.constant x 0,mul_comm]⟩

lemma Sec.zero_of_nonperiod (hf : T.Sec 0 z f) (hz : pr z ≠ 0) (x) : f x = 0 := by
  have a := ((hf.mul (T.sec_psi (-x-z))).adjust
    (zero_add 1) (add_sub_cancel z (-x))).zero_of_one
  rw [neg_neg,mul_eq_zero,psi_eq_zero,map_sub,map_neg,
    ←add_sub_assoc,add_neg_cancel,zero_sub,neg_eq_zero] at a
  exact a.resolve_right hz

lemma Sec.phase_of_zero (hf : T.Sec 0 z f) (x) :
    f x = f 0 * phase z x ^ 2 := by
  by_cases hz : pr z = 0
  · have h := ((hf.div (T.sec_phase_sq hz) (by simp)).adjust
      (sub_self _) (sub_self _)).constant x 0
    simpa using (div_eq_iff (by simp)).mp h
  · rw [hf.zero_of_nonperiod hz x,hf.zero_of_nonperiod hz 0,zero_mul]

lemma Sec.factor_pos {n : ℕ} (hf : T.Sec n z f) (hn : 0 < n) :
    ∃ (a : Fin n → Z) (c : ℂ), ∑ i, a i = z ∧
      ∀ x, f x = c * ∏ i, T.psi (a i) x := by
  induction n,hn using Nat.le_induction generalizing z f with
  | base =>
    rw [Nat.cast_one] at hf
    obtain ⟨c,e⟩ := hf.factor_one
    exact ⟨fun _ ↦ z, c, by simp, fun x ↦ by simp [e]⟩
  | succ n hn ih =>
    obtain ⟨y,hy⟩ := hf.exists_zero (by omega)
    obtain ⟨v,hv,e⟩ := hf.divide_psi (a := -y) (by simpa)
    rw [Nat.cast_succ,add_sub_cancel_right] at hv
    obtain ⟨a,c,hz,ev⟩ := ih hv
    refine ⟨Fin.cons (-y) a, c, ?_, fun x ↦ ?_⟩
    · simp [Fin.sum_univ_succ,hz]
    · simp [Fin.prod_univ_succ,e,ev,mul_left_comm]


lemma Sec.factor (hf : T.Sec d z f) (ne : f ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → Z) (l : Z) (c : ℂ),
      d = n ∧ pr l = 0 ∧ l + ∑ i, a i = z ∧ c ≠ 0 ∧
      ∀ x, f x = c * phase l x ^ 2 * ∏ i, T.psi (a i) x := by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · exact (ne (funext (hf.zero_of_negative hd))).elim
  · have hz : pr z = 0 := by
      by_contra h; exact ne (funext (hf.zero_of_nonperiod h))
    refine ⟨0, Fin.elim0, z, f 0, rfl, hz, by simp, ?_, by simpa using hf.phase_of_zero⟩
    intro e; exact ne (funext fun x ↦ by rw [hf.phase_of_zero x,e]; simp)
  · lift d to ℕ using hd.le
    obtain ⟨a,c,hz,eq⟩ := hf.factor_pos (by omega)
    refine ⟨d,a,0,c,rfl,map_zero _,by rwa [zero_add],?_,by simpa⟩
    rintro rfl
    exact ne (funext fun x ↦ by rw [eq]; simp)

lemma Sec.ext_finset (hf : T.Sec d z f) {g} (hg : T.Sec d z g) (s : Finset Pt)
    (hd : d < s.card) (h : ∀ p ∈ s, ∃ y, pr y = p ∧ f y = g y) : f = g := by
  funext x
  refine sub_eq_zero.mp ((hf.sub hg).zero_of_many s ?_ hd x)
  intro y hy
  obtain ⟨a,e,h⟩ := h _ hy
  exact ((hf.sub hg).per.zero_iff e).mp (sub_eq_zero.mpr h)

end Theta


def generic : Filter Z := comap pr cofinite

lemma generic_ne (p : Pt) : ∀ᶠ x in generic, pr x ≠ p :=
  tendsto_comap.eventually (eventually_cofinite_ne p)

lemma punctured_le_generic (x) : 𝓝[≠] x ≤ generic := by
  rw [generic, ←tendsto_iff_comap]
  exact le_cofinite_iff_eventually_ne.mpr (eventually_pr_ne x)

instance : generic.NeBot := NeBot.mono inferInstance (punctured_le_generic 0)

lemma generic_psi_ne (T : Theta) (a) : ∀ᶠ x in generic, T.psi a x ≠ 0 :=
  (generic_ne (-pr a)).mono fun x hx e ↦ hx
    (eq_neg_of_add_eq_zero_left ((T.psi_eq_zero a x).mp e))

lemma Theta.Sec.generic_ne {T : Theta} {d z f} (hf : T.Sec d z f) (ne : f ≠ 0) :
    ∀ᶠ x in generic, f x ≠ 0 := by
  obtain ⟨n,a,l,c,_,_,_,hc,e⟩ := hf.factor ne
  filter_upwards [eventually_all.mpr (fun i ↦ generic_psi_ne T (a i))] with x hx
  rw [e]
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (phase.ne_zero _ _)))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)

lemma Theta.Sec.ext_generic {T : Theta} {d z f g} (hf : T.Sec d z f) (hg : T.Sec d z g)
    (h : f =ᶠ[generic] g) : f = g :=
  funext fun x ↦ (hf.hol x).eq (hg.hol x) (h.filter_mono (punctured_le_generic x))

end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Coord -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open PeriodPair OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

def pair := scalePair (stdPair T.tau) T.s T.sne

lemma scale : LatticeScale (stdPair T.tau) T.pair T.s := scalePair_scale ..

def A := -T.pair.g₂ / 4
def B := -T.pair.g₃ / 4

lemma chart_lat (u) : T.chart u ∈ T.pair.lattice ↔ pr u = 0 := by
  rw [chart_def,T.scale.mem,coord_lat]

lemma chart_off {u} (hu : pr u ≠ 0) : T.chart u ∉ T.pair.lattice :=
  (T.chart_lat u).not.mpr hu

private lemma coord_congr (u) : T.coord (pr u).up - T.coord u ∈ lat T.tau := by
  rw [←map_sub,T.coord_lat,map_sub,pr_up,sub_self]

lemma x_coord (u) : T.x (pr u) = ℘[stdPair T.tau] (T.coord u) / T.s ^ 2 := by
  rw [x,X_eq (T.coord_congr u)]

lemma y_coord (u) : T.y (pr u) = ℘'[stdPair T.tau] (T.coord u) / (2 * T.s ^ 3) := by
  rw [y,Y_eq (T.coord_congr u)]

lemma x_chart (u) : T.x (pr u) = ℘[T.pair] (T.chart u) := by
  rw [x_coord,chart_def,T.scale.X]

lemma y_chart (u) : T.y (pr u) = ℘'[T.pair] (T.chart u) / 2 := by
  rw [y_coord,chart_def,T.scale.Y]; ring

@[simp] lemma x_zero : T.x 0 = 0 := by simp [x]
@[simp] lemma y_zero : T.y 0 = 0 := by simp [y]

@[simp] lemma x_neg (P) : T.x (-P) = T.x P := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [← map_neg,x_chart,x_chart,map_neg,weierstrassP_neg]

@[simp] lemma y_neg (P) : T.y (-P) = -T.y P := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [← map_neg,y_chart,y_chart,map_neg,derivWeierstrassP_neg,neg_div]

lemma y_sq {P} (hP : P ≠ 0) : T.y P ^ 2 = T.x P ^ 3 + T.A * T.x P + T.B := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [y_chart,x_chart,div_pow,derivWeierstrassP_sq _ _ (T.chart_off hP),A,B]
  ring

lemma x_eq_iff {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) : T.x P = T.x Q ↔ P = Q ∨ P = -Q := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  obtain ⟨v,rfl⟩ := pr_surjective Q
  rw [x_chart,x_chart,X_eq_iff (T.chart_off hP) (T.chart_off hQ),
    ←map_sub,←map_add,chart_lat,chart_lat,map_sub,map_add,sub_eq_zero,eq_neg_iff_add_eq_zero]

lemma y_eq_zero (P) : T.y P = 0 ↔ P + P = 0 := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [y_chart,div_eq_zero_iff,Y_zero,two_mul,←map_add,chart_lat,map_add,
    or_iff_left two_ne_zero]

lemma xy_inj {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : T.x P = T.x Q) (hy : T.y P = T.y Q) : P = Q := by
  rcases (T.x_eq_iff hP hQ).mp hx with h|rfl
  · exact h
  rw [y_neg] at hy
  rw [neg_eq_iff_add_eq_zero, ←T.y_eq_zero]
  linear_combination -hy / 2

lemma xy_surj {x y} (h : y^2 = x^3 + T.A*x + T.B) :
    ∃ P, P ≠ 0 ∧ T.x P = x ∧ T.y P = y := by
  have e : (2*y)^2 = 4*x^3 - T.pair.g₂*x - T.pair.g₃ := by rw [mul_pow,h,A,B]; ring
  obtain ⟨z,hz,hx,hy⟩ := cubic_surj T.pair e
  obtain ⟨u,rfl⟩ := T.chart.surjective z
  exact ⟨pr u,(T.chart_lat u).not.mp hz,(T.x_chart u).trans hx,by rw [y_chart,hy]; ring⟩

lemma deriv_x {u} (hu : pr u ≠ 0) :
    HasDerivAt (fun t ↦ T.x (pr (u + T.chart.symm t))) (2*T.y (pr u)) 0 := by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  rw [mul_div_cancel₀ _ two_ne_zero]
  simpa [Function.comp_def] using! (deriv_X (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm

lemma deriv_y {u} (hu : pr u ≠ 0) :
    HasDerivAt (fun t ↦ T.y (pr (u + T.chart.symm t))) (3*T.x (pr u)^2+T.A) 0 := by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  convert! ((deriv_Y (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm).div_const 2 using 1
  unfold A; ring

@[simp] lemma zeta_zero : T.zeta 0 = 0 := by simp [zeta,L,theta_zero]

private lemma diff_sigma_aux {u} (hu : pr u ≠ 0) :
    T.diff 1 0 T.sigma u = T.sigma u *
      ((L T.tau (T.coord u) + 2 * Real.pi * Complex.I * Z.v u) / T.s) := by
  have h₁ := ((deriv_theta ((T.coord_lat _).not.mpr hu)).comp_of_eq 0
    (((hasDerivAt_id' 0).div_const T.s).const_add (T.coord u)) (by simp))
  have h₂ := ((((hasDerivAt_id' 0).div_const T.s).const_mul
    (2 * Real.pi * Complex.I * Z.v u)).cexp)
  have h := (((h₁.const_mul T.s).mul_const (T.q u u)).mul h₂).deriv
  simp only [Function.comp_def] at h
  rw [diff,trace_sigma,sigma]
  refine h.trans ?_
  simp; ring

lemma diff_sigma {u} (hu : pr u ≠ 0) :
    T.diff 1 0 T.sigma u = T.sigma u * T.zeta (pr u) := by
  let e := (pr_up (pr u)).symm
  rw [(diff_period (T := T) T.sec_sigma.per 0).congr e, T.diff_sigma_aux (by simpa),
    T.sec_sigma.per.congr e, ←mul_assoc,zeta]

lemma zeta_coord {u} (hu : pr u ≠ 0) :
    T.zeta (pr u) = (L T.tau (T.coord u) + 2 * Real.pi * Complex.I * Z.v u) / T.s :=
  mul_left_cancel₀ (show T.sigma u ≠ 0 by simpa)
    ((T.diff_sigma hu).symm.trans (T.diff_sigma_aux hu))

@[simp] lemma zeta_neg (P) : T.zeta (-P) = -T.zeta P := by
  rcases eq_or_ne P 0 with rfl | h
  · simp
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [←map_neg,T.zeta_coord (by simpa),T.zeta_coord h,map_neg,
    L_neg ((T.coord_lat _).not.mpr h),map_neg,Complex.ofReal_neg]
  ring


def slope (P Q : Pt) : ℂ := T.zeta (P+Q) - T.zeta P - T.zeta Q

structure ChordData (P Q : Pt) : Prop where
  slope_eq : T.y P - T.y Q = T.slope P Q * (T.x P - T.x Q)
  tangent : T.x P = T.x Q → 3*T.x P^2 + T.A = T.slope P Q * (2*T.y P)
  x_add : T.x (P+Q) = T.slope P Q ^ 2 - T.x P - T.x Q
  y_add : T.y (P+Q) = T.slope P Q * (T.x P - T.x (P+Q)) - T.y P

lemma chord {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P+Q ≠ 0) : T.ChordData P Q := by
  have c : IsChord T.pair.g₂ (T.x P) (2*T.y P) (T.x Q) (2*T.y Q)
      (T.x (P+Q)) (2*T.y (P+Q)) (2*T.slope P Q) := by
    obtain ⟨u,rfl⟩ := pr_surjective P
    obtain ⟨v,rfl⟩ := pr_surjective Q
    have m : 2*T.slope (pr u) (pr v) = Chord.m T.tau (T.coord u) (T.coord v) / T.s := by
      rw [slope,Chord.m,←map_add,T.zeta_coord (by rwa [map_add]),T.zeta_coord hP,T.zeta_coord hQ]
      simp only [map_add,Complex.ofReal_add]; ring

    have yc (a) : 2*T.y (pr a) = ℘'[stdPair T.tau] (T.coord a) / T.s^3 := by
      rw [y_coord]; ring
    rw [T.scale.g₂,m,←map_add]
    simp only [x_coord,yc,map_add T.coord]
    have hx := (T.coord_lat _).not.mpr hP
    have hy := (T.coord_lat _).not.mpr hQ
    have hs : T.coord u + T.coord v ∉ lat T.tau := by rwa [←map_add,T.coord_lat,map_add]
    refine IsChord.scale ⟨Chord.slope hx hy hs,fun e ↦ ?_, Chord.X_add hx hy hs,
      Chord.Y_add hx hy hs⟩ T.sne
    rw [Chord.tangent hx hy hs,e,sub_self,mul_zero,zero_add]
  constructor
  · linear_combination c.slope / 2
  · intro e; unfold A; linear_combination c.tangent e / 2
  · rw [c.X]; ring
  · linear_combination c.Y / 2

lemma slope_swap (P Q) : T.slope P Q = T.slope Q P := by
  rw [slope,slope,add_comm]; ring

@[simp] lemma slope_neg (P Q) : T.slope (-P) (-Q) = -T.slope P Q := by
  rw [slope,slope,←neg_add,zeta_neg,zeta_neg,zeta_neg]; ring

@[simp] lemma slope_zero (P) : T.slope P 0 = 0 := by simp [slope]
@[simp] lemma slope_zero_left (P) : T.slope 0 P = 0 := by simp [slope]
lemma slope_of_sum {P Q} (h : P+Q = 0) : T.slope P Q = 0 := by
  rw [eq_neg_of_add_eq_zero_left h]; simp [slope]

open Classical in
lemma slope_formula {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P+Q ≠ 0) :
    T.slope P Q = if T.x P = T.x Q then (3*T.x P^2 + T.A) / (2*T.y P)
      else (T.y P - T.y Q)/(T.x P - T.x Q) := by
  have c := T.chord hP hQ h
  split
  · rename_i e
    rcases (T.x_eq_iff hP hQ).mp e with rfl|rfl
    · exact (eq_div_iff (mul_ne_zero two_ne_zero ((T.y_eq_zero _).not.mpr h))).mpr
        (c.tangent e).symm
    · exact (h (neg_add_cancel Q)).elim
  · rename_i e
    exact (eq_div_iff (sub_ne_zero.mpr e)).mpr c.slope_eq.symm

end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Model -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

structure Fits (T : Theta) (a b : ℤ) : Prop where
  A : T.A = a
  B : T.B = b

namespace Fits

variable {T : Theta} {a b : ℤ} (h : Fits T a b)

include h

lemma g2 : T.pair.g₂ = -4 * (a:ℂ) := by rw [←h.A,Theta.A]; ring
lemma g3 : T.pair.g₃ = -4 * (b:ℂ) := by rw [←h.B,Theta.B]; ring

lemma smooth : Smooth a b ℂ := by
  rw [Smooth,discriminant_cast,show -16*(4*(a:ℂ)^3 + 27*(b:ℂ)^2) =
    disc T.pair.g₂ T.pair.g₃ by rw [h.g2,h.g3,disc]; ring]
  exact disc_ne _

lemma on {P} (hp : P ≠ 0) : On a b (T.x P) (T.y P) := by
  rw [On,T.y_sq hp,h.A,h.B]

lemma chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0) :
    Chord a (T.x P) (T.y P) (T.x Q) (T.y Q)
      (T.x (P+Q)) (T.y (P+Q)) (T.slope P Q) := by
  have c := T.chord hp hq hne
  refine ⟨?_,c.x_add,c.y_add⟩
  by_cases eq : T.x P = T.x Q

  · rcases (T.x_eq_iff hp hq).mp eq with rfl|rfl
    · exact Slope.self (by rw [←h.A,c.tangent eq])
    · exact (hne (neg_add_cancel Q)).elim
  · exact Slope.of_ne (h.on hp) (h.on hq) eq c.slope_eq.symm

def curve : Curve a b ℂ Pt where
  smooth := h.smooth
  x := T.x
  y := T.y
  x0 := T.x_zero
  y0 := T.y_zero
  on := h.on
  exists_pt hxy := T.xy_surj (by rw [h.A,h.B]; exact hxy)
  inj := T.xy_inj
  x_neg := T.x_neg
  y_neg := T.y_neg
  add hp hq ne := ⟨_,h.chord hp hq ne⟩

lemma bijective (g : ℂ ≃+* ℂ) : Function.Bijective (h.curve.map h.curve g.toRingHom) :=
  ⟨h.curve.map_injective .., fun P ↦
    (h.curve.mem_range _ _ P).mpr ⟨g.surjective _,g.surjective _⟩⟩

def model : Model where
  T := T
  a := a
  b := b
  g2 := (div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₂.symm.trans h.g2)
  g3 := (div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₃.symm.trans h.g3)
  disc := by exact_mod_cast h.smooth.disc
  auto g := AddEquiv.ofBijective _ (h.bijective g)
  auto_x g := h.curve.x_map h.curve g.toRingHom
  auto_y g := h.curve.y_map h.curve g.toRingHom

end Fits

instance : Inhabited (Bichar Pt ℂ) := ⟨{
  toFun _ _ := 1
  nz _ _ := one_ne_zero
  left _ _ _ := (one_mul _).symm
  right _ _ _ := (one_mul _).symm
}⟩

lemma exists_fits {a b} (h : 4*a^3 + 27*b^2 ≠ 0) : ∃ T, Fits T a b := by
  have d : disc (-4 * (a:ℂ)) (-4 * (b:ℂ)) ≠ 0 := by
    rw [show disc (-4 * (a:ℂ)) (-4 * (b:ℂ)) = (discriminant a b : ℂ) by
      rw [disc,discriminant_cast]; ring]
    exact smooth_char_zero h
  obtain ⟨τ,e⟩ := surj_j (invariant (-4 * (a:ℂ)) (-4 * (b:ℂ)))
  rw [j_pairJ] at e
  obtain ⟨s,sne,h2,h3⟩ := scale_of_invariant (disc_ne (stdPair τ)) d e
  let T : Theta := ⟨τ,s,sne,default⟩
  have e2 : T.pair.g₂ = -4 * (a:ℂ) := T.scale.g₂.trans h2.symm
  have e3 : T.pair.g₃ = -4 * (b:ℂ) := T.scale.g₃.trans h3.symm
  exact ⟨T,by rw [Theta.A,e2]; ring, by rw [Theta.B,e3]; ring⟩

namespace Model

variable (E : Model)

lemma fits : Fits E.T E.a E.b where
  A := by
    rw [Theta.A,E.T.scale.g₂,E.g2,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring
  B := by
    rw [Theta.B,E.T.scale.g₃,E.g3,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring

def curve : Curve E.a E.b ℂ Pt := E.fits.curve

@[simp] lemma curve_x : E.curve.x = E.T.x := rfl
@[simp] lemma curve_y : E.curve.y = E.T.y := rfl

lemma smooth : Smooth E.a E.b ℂ := E.curve.smooth

lemma on {P} (hp : P ≠ 0) : On E.a E.b (E.T.x P) (E.T.y P) := E.fits.on hp

lemma chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0) :
    Chord E.a (E.T.x P) (E.T.y P) (E.T.x Q) (E.T.y Q)
      (E.T.x (P+Q)) (E.T.y (P+Q)) (E.T.slope P Q) :=
  E.fits.chord hp hq hne

@[simp] lemma _s_auto_x (E : Model) (g : ℂ ≃+* ℂ) (P : Pt) : E.T.x (E.auto g P) = g (E.T.x P) := E.auto_x g P
@[simp] lemma _s_auto_y (E : Model) (g : ℂ ≃+* ℂ) (P : Pt) : E.T.y (E.auto g P) = g (E.T.y P) := E.auto_y g P

lemma auto_eq_map (g) (P) : E.auto g P = E.curve.map E.curve g.toRingHom P :=
  E.curve.ext (by simp) (by rw [Curve.x_map]; exact E.auto_x ..)
    (by rw [Curve.y_map]; exact E.auto_y ..)

@[simp] lemma auto_one (P) : E.auto 1 P = P :=
  E.curve.ext (by simp) (E.auto_x ..) (E.auto_y ..)

lemma auto_mul (g h) (P) : E.auto (g*h) P = E.auto g (E.auto h P) := by
  apply E.curve.ext <;> simp

lemma auto_inv (g) : E.auto g⁻¹ = (E.auto g).symm := by
  ext P : 1
  apply (E.auto g).injective
  rw [←auto_mul,mul_inv_cancel,auto_one, AddEquiv.apply_symm_apply]

lemma auto_congr {g h : ℂ ≃+* ℂ} {P}
    (hx : g (E.T.x P) = h (E.T.x P)) (hy : g (E.T.y P) = h (E.T.y P)) :
    E.auto g P = E.auto h P := by
  apply E.curve.ext <;> simp [hx,hy]

@[simp] lemma auto_slope (g) (P Q) :
    E.T.slope (E.auto g P) (E.auto g Q) = g (E.T.slope P Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  rcases eq_or_ne (P+Q) 0 with eq|ne
  · rw [E.T.slope_of_sum eq, E.T.slope_of_sum (by rw [←map_add,eq,map_zero]),map_zero]
  have c := (E.chord hp hq ne).map g.toRingHom
  apply (E.chord (by simpa) (by simpa) (by simpa [←map_add])).unique _
    E.smooth (E.on (by simpa))
  simp only [auto_x,auto_y]
  exact c.toSlope

lemma auto_zeta (g) {P} (hp : IsOfFinAddOrder P) :
    E.T.zeta (E.auto g P) = g (E.T.zeta P) := by
  let f : Pt →+ ℂ := {
    toFun Q := E.T.zeta (E.auto g Q) - g (E.T.zeta Q)
    map_zero' := by simp
    map_add' Q R := by
      have e := E.auto_slope g Q R
      simp only [Theta.slope,map_sub] at e
      rw [map_add]
      linear_combination e
  }
  have e : addOrderOf P • f P = 0 := by rw [←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hp.addOrderOf_pos.ne')

end Model
end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Uniform -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve


structure Berth (T : EC.Theta) (E : WeierstrassCurve ℂ) : Prop where
  a₁ : E.a₁ = 0
  a₂ : E.a₂ = 0
  a₃ : E.a₃ = 0
  a₄ : E.a₄ = T.A
  a₆ : E.a₆ = T.B

namespace Berth

variable {T : EC.Theta} {E : WeierstrassCurve ℂ} [E.IsElliptic]
variable (b : Berth T E)

open scoped Classical in
def seat (b : Berth T E) (P : EC.Pt) : Pt E :=
  if hp : P = 0 then 0 else
    Pt.mk E (T.x P) (T.y P) (by rw [T.y_sq hp, b.a₁, b.a₂, b.a₃, b.a₄, b.a₆]; ring)

@[simp] lemma seat_zero : b.seat 0 = 0 := by simp [seat]
@[simp] lemma seat_eq_zero (P) : b.seat P = 0 ↔ P = 0 := by
  by_cases h : P = 0 <;> simp [seat,h]

variable {P Q : EC.Pt}

lemma seat_ne (hp : P ≠ 0) : b.seat P ≠ 0 := (b.seat_eq_zero _).not.mpr hp

@[simp] lemma seat_x (P) : (b.seat P).x = T.x P := by
  by_cases h : P = 0 <;> simp [seat,h]
@[simp] lemma seat_y (P) : (b.seat P).y = T.y P := by
  by_cases h : P = 0 <;> simp [seat,h]

private lemma seat_chord (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    Pt.Chord (b.seat P) (b.seat Q) (T.slope P Q) := by
  have h := T.chord hp hq ha
  by_cases hx : T.x P = T.x Q
  · obtain rfl := ((T.x_eq_iff hp hq).mp hx).resolve_right
      (add_eq_zero_iff_eq_neg.not.mp ha)
    apply Pt.Chord.tangent (b.seat_ne hp)
    simpa [Pt.dx,Pt.dy,b.a₁,b.a₂,b.a₃,b.a₄] using (h.tangent hx).symm
  · apply Pt.Chord.secant (b.seat_ne hp) (b.seat_ne hq) (by simpa)
    simpa using h.slope_eq.symm

lemma seat_add (P Q) : b.seat (P+Q) = b.seat P + b.seat Q := by
  by_cases hp : P = 0
  · simp [hp]
  by_cases hq : Q = 0
  · simp [hq]
  by_cases ha : P + Q = 0
  · rw [ha, b.seat_zero]
    symm
    rw [Pt.add_eq_zero_iff (b.seat_ne hp) (b.seat_ne hq), add_eq_zero_iff_eq_neg.mp ha]
    simp [b.a₁,b.a₃]
  have h := T.chord hp hq ha
  have c := b.seat_chord hp hq ha
  have hx : (b.seat (P+Q)).x = (b.seat P + b.seat Q).x := by
    simpa [c.x_add,b.a₁,b.a₂] using h.x_add
  refine Pt.eq_of_xy (b.seat_ne ha) c.ne hx ?_
  rw [c.y_add, ← hx, b.a₁, b.a₃, b.seat_x,b.seat_x,b.seat_y,b.seat_y,h.y_add]
  ring

lemma surj : Function.Surjective b.seat := by
  intro P
  by_cases hp : P = 0
  · exact ⟨0, by rw [b.seat_zero,hp]⟩
  have h : P.y^2 = P.x^3 + T.A*P.x + T.B := by
    simpa [b.a₁,b.a₂,b.a₃,b.a₄,b.a₆] using Pt.eqn hp
  obtain ⟨U,hu,hx,hy⟩ := T.xy_surj h
  exact ⟨U,Pt.eq_of_xy (b.seat_ne hu) hp ((b.seat_x _).trans hx) ((b.seat_y _).trans hy)⟩

def equiv (b : Berth T E) : EC.Pt ≃+ Pt E :=
  let f : EC.Pt →+ Pt E := ⟨⟨b.seat,b.seat_zero⟩,b.seat_add⟩
  AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr (fun P => (b.seat_eq_zero P).mp),
    b.surj⟩

lemma x_equiv (P) : (b.equiv P).x = T.x P := b.seat_x P
lemma y_equiv (P) : (b.equiv P).y = T.y P := b.seat_y P

end Berth


open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in
private lemma berth_exists (E : WeierstrassCurve ℂ) [E.IsElliptic] [E.IsShortNF] :
    ∃ T, Berth T E := by
  have d : disc (-4*E.a₄) (-4*E.a₆) ≠ 0 := by
    have : disc (-4*E.a₄) (-4*E.a₆) = E.Δ := by rw [disc,E.Δ_of_isShortNF]; ring
    rw [this]
    exact E.isUnit_Δ.ne_zero
  obtain ⟨τ,e⟩ := surj_j (invariant (-4*E.a₄) (-4*E.a₆))
  rw [j_pairJ] at e
  obtain ⟨s,sne,h2,h3⟩ := scale_of_invariant (disc_ne (stdPair τ)) d e
  let T : EC.Theta := ⟨τ,s,sne,default⟩
  have e2 : T.pair.g₂ = -4*E.a₄ := T.scale.g₂.trans h2.symm
  have e3 : T.pair.g₃ = -4*E.a₆ := T.scale.g₃.trans h3.symm
  exact ⟨T,E.a₁_of_isShortNF,E.a₂_of_isShortNF,E.a₃_of_isShortNF,
    by rw [EC.Theta.A,e2]; ring,
    by rw [EC.Theta.B,e3]; ring⟩

lemma complex_uniform (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    Nonempty (EC.Pt ≃+ Pt E) := by
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  obtain ⟨_,b⟩ := berth_exists (c • E)
  exact ⟨b.equiv.trans (Pt.change c rfl).symm⟩

lemma complex_fibrous (E : WeierstrassCurve ℂ) [E.IsElliptic] : Fibrous (Pt E) := by
  obtain ⟨e⟩ := complex_uniform E
  intro n hn Q
  have : NeZero n := ⟨hn⟩
  let S := e.symm Q
  let Z := EC.pr (EC.Z.frac n S.up)
  have hz : n • Z = e.symm Q := by
    unfold Z S
    rw [← map_nsmul, EC.Z.nsmul_frac, EC.pr_up]
  let f : EC.Grid n ≃ Pull n Q :=
    { toFun := fun T => ⟨e (Z + T), by
        rw [← map_nsmul, smul_add, hz, T.val_killed, add_zero, e.apply_symm_apply]⟩
      invFun := fun P => ⟨e.symm P - Z, EC.mem_grid.mpr (by
        rw [smul_sub, hz, ← map_nsmul, P.prop, sub_self])⟩
      left_inv := fun T => Subtype.ext (show e.symm (e (Z+T)) - Z = T by simp)
      right_inv := fun P => Subtype.ext (show e (Z + (e.symm P - Z)) = P by simp) }
  rw [← Nat.card_congr f, Nat.card_eq_fintype_card, EC.Grid.card]

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Helm -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane ModularForm

variable [Weighted]

omit [Weighted] in
lemma roots_cyc (N : ℕ) [NeZero N] : HasRoots cycConst N :=
  fun _ => mem_cyc_of_pow_eq_one (NeZero.ne N)

lemma spot_cyc {τ : ℍ} (hτ : Transcendental ℚ (j τ)) (x : Xcyc) :
    spot τ x ≤ 1 := by
  by_contra! h
  obtain ⟨N,hN,hm⟩ := full_cover x
  have : NeZero N := ⟨hN.ne'⟩
  have hx : (x : X) ∈ fiber N cycConst := mem_fiber.mpr ⟨hm,x.prop⟩
  obtain ⟨z,hz,hp⟩ := flat_pin (roots_cyc N) ((spot_place τ).flat _) ⟨_,hx,h⟩
  change spot τ (pin z) < 1 at hp
  cases z with
  | none =>
      rw [pin,map_inv₀,inv_lt_one₀ ((spot τ).pos jX_ne)] at hp
      exact (jX_light.spot_le τ).not_gt hp
  | some c =>
      have e : c = j τ := res_unique (spot_place τ) hp (spot_pin τ)
      change IsAlgebraic cycConst c at hz
      rw [e] at hz
      let i := IsScalarTower.toAlgHom ℚ cycConst ℂ
      have : Algebra.IsAlgebraic ℚ cycConst :=
        ⟨fun a => (isAlgebraic_algHom_iff i i.injective).mp (alg_cyc a.prop)⟩
      exact hτ (hz.isIntegral.trans_isAlgebraic ℚ)

lemma sight : ∃ τ, Transcendental ℚ (j τ) ∧ ∃ ι : Xcyc →+* ℂ,
    ∀ x : Xcyc, Light (x : X) → ι x = face x τ := by
  obtain ⟨a,ha⟩ : ∃ a : ℂ, Transcendental ℚ a := by
    by_contra! h
    have := Complex.ofReal_injective.uncountable
    exact Set.not_countable_univ ((Algebraic.countable ℚ ℂ).mono (fun a _ => show IsAlgebraic ℚ a from not_not.mp (h a)))
  obtain ⟨τ,rfl⟩ := j_surj a
  choose r hr using fun x => spot_residue (spot_cyc ha x)
  have hv := spot_place τ
  have un {x c} (h : spot τ ((x : Xcyc) - constX c) < 1) : r x = c :=
    res_unique hv (hr x) h
  let ι : Xcyc →+* ℂ :=
    { toFun := r
      map_zero' := un (by simp)
      map_one' := un (by simp)
      map_add' := fun x y => un (by
        rw [Subfield.coe_add,map_add,add_sub_add_comm]
        exact lt_of_le_of_lt (hv.nonarch _ _) (max_lt (hr x) (hr y)))
      map_mul' := fun x y => un (by
        have sub (a b c d : X) : a*b-c*d = (a-c)*b + c*(b-d) := by ring
        rw [Subfield.coe_mul,map_mul,sub]
        apply lt_of_le_of_lt (hv.nonarch _ _)
        rw [map_mul,map_mul]
        exact max_lt (OAI.OrderedMultiplication.mul_lt_one_of_left_lt (spot τ |>.nonneg _) (hr x) (spot_cyc ha y))
          (OAI.OrderedMultiplication.mul_lt_one_of_right_lt (hv.trivial_le _) (spot τ |>.nonneg _) (hr y))) }
  refine ⟨τ,ha,ι,fun x hx => un ?_⟩
  rw [(hx.sub (.const _)).spot_lt,hx.face_sub (.const _),face_const,Pi.sub_apply,sub_self]

lemma weight_prop : ∃ u : ℍ → ℂ, Wired 3 cycConst 1 u ∧ ∀ z, u z ≠ 0 := by
  have d := apart_std (N := 3) le_rfl
  let v := asRow (east 3)
  have h : v + v ≠ 0 := by decide +revert
  refine ⟨_, (wired_torsion (roots_cyc 3) (Or.inr rfl) (asRow_ne d.left)).div
    (d.wired (roots_cyc 3)) d.tx_ne, fun z => ?_⟩
  rw [Pi.div_apply]
  exact div_ne_zero ((torsionY_zero z).not.mpr h) (d.tx_ne z)

open OAI.NumberTheory.Transcendence (tatePeriod tatePeriod_ne_zero)

structure WeightField (ι : Xcyc →+* ℂ) (τ : ℍ) (a : ℂ) : Prop where
  transcendental : Transcendental ℚ (j τ)
  ne : a ≠ 0
  sweep {N : ℕ} [NeZero N] (k : ℕ) {f} (hf : Wired N cycConst k f) :
    f τ / a ^ k ∈ ι.fieldRange

lemma weight_field : ∃ ι τ a, WeightField ι τ a := by
  obtain ⟨τ,ht,ι,hι⟩ := sight
  obtain ⟨u,hu,hn⟩ := weight_prop
  refine ⟨ι,τ,u τ,ht,hn τ,?_⟩
  intro N _ k f hf
  have h : Wired (3*N) cycConst 0 (f / u ^ k) :=
    ((hf.level (dvd_mul_left ..)).div ((hu.pow k).level (dvd_mul_right ..))
      (fun z => pow_ne_zero _ (hn z))).cast (by simp)
  have hw := works h.weak
  exact ⟨⟨_, (mem_fiber.mp h.fiber).2⟩, (hι _ hw.light).trans (congrFun hw.face_shape τ)⟩

structure Fleet (ι : Xcyc →+* ℂ) (T : EC.Theta) : Prop where
  transcendental : Transcendental ℚ (pairJ T.pair)
  a : T.A ∈ ι.fieldRange
  b : T.B ∈ ι.fieldRange
  coords {N : ℕ} [NeZero N] (P : Col N) :
    T.x (EC.Grid.pair P) ∈ ι.fieldRange ∧ T.y (EC.Grid.pair P) ∈ ι.fieldRange

open PeriodPair

lemma fleet : ∃ ι T, Fleet ι T := by
  obtain ⟨ι,τ,a,h⟩ := weight_field
  have := tatePeriod_ne_zero
  let T : EC.Theta := ⟨τ,tatePeriod*a,mul_ne_zero this h.ne,default⟩
  have eqτ : T.tau = τ := rfl
  have eqs : T.s = tatePeriod*a := rfl
  refine ⟨ι,T,?_,?_,?_,?_⟩
  · rw [T.scale.pairJ_eq,eqτ,← j_pairJ]
    exact h.transcendental
  · rw [EC.Theta.A,T.scale.g₂,std_g₂,eqτ,eqs,
      show -(_ / (tatePeriod*a)^4) / 4 = -(E₄ τ / a^4) / 48 by field_simp; ring]
    exact div_mem (neg_mem (h.sweep 4 (wired_E4 _))) (ofNat_mem _ _)
  · rw [EC.Theta.B,T.scale.g₃,std_g₃,eqτ,eqs,
      show -(_ / (tatePeriod*a)^6) / 4 = (E₆ τ / a^6) / 864 by field_simp; ring]
    exact div_mem (h.sweep 6 (wired_E6 _)) (ofNat_mem _ _)
  · intro N _ P
    by_cases hP : P = 0
    · simp [hP]
    let v : Row N := ![P.2,P.1]
    have hv : v ≠ 0 := fun e => hP (Prod.ext (congrFun e 1) (congrFun e 0))
    let z := EC.Z.mk ((P.1.val:ℝ)/N) ((P.2.val:ℝ)/N)
    have hp : (EC.Grid.pair P : EC.Pt) = EC.pr z := by
      simpa [z] using EC.Grid.pair_intCast (n := N) P.1.val P.2.val
    have hc : T.coord z = arg v τ := by
      rw [EC.Theta.coord_def,eqτ,arg]
      simp only [z,EC.Z.u_mk,EC.Z.v_mk,Complex.ofReal_div,Complex.ofReal_natCast]
      change _ = ((P.2.val:ℂ)*τ + (P.1.val:ℂ))/N
      ring
    rw [hp,T.x_coord,T.y_coord,hc,eqτ,eqs]
    constructor
    · have h2 := h.sweep 2 (wired_torsion (roots_cyc N) (Or.inl rfl) hv)
      rw [mul_pow,div_mul_eq_div_div]
      exact h2
    · have h3 := h.sweep 3 (wired_torsion (roots_cyc N) (Or.inr rfl) hv)
      rw [mul_pow,mul_comm 2,div_mul_eq_div_div,div_mul_eq_div_div]
      exact div_mem h3 (ofNat_mem _ _)

open Reef WeierstrassCurve

omit [Weighted] in
lemma Fleet.inject {ι T} (h : Fleet ι T) (E : WeierstrassCurve Xcyc) [E.IsElliptic]
    (b : Berth T (E.map ι)) (n : ℕ) [NeZero n] :
    ∃ P : Col n →+ Pt E, Function.Injective P := by
  have he : E.map ι = E.map ι := rfl
  let f := Pt.map ι he
  let g : Col n →+ Pt (E.map ι) := b.equiv.toAddMonoidHom.comp
    ((EC.grid n).subtype.comp EC.Grid.pair)
  have lift (p : Col n) : ∃ q, f q = g p :=
    Pt.exists_map ι he ((b.x_equiv _).symm ▸ (h.coords p).1)
      ((b.y_equiv _).symm ▸ (h.coords p).2)
  choose P hp using lift
  have inj : Function.Injective f := Pt.map_injective ..
  let Q : Col n →+ Pt E :=
    { toFun := P
      map_zero' := inj (by rw [hp,map_zero,map_zero])
      map_add' := fun a b => inj (by rw [map_add,hp,hp,hp,map_add]) }
  refine ⟨Q, fun x y e => ?_⟩
  have he' : g x = g y := (hp x).symm.trans ((congrArg f e).trans (hp y))
  exact EC.Grid.pair_bijective.1 (Subtype.ext (b.equiv.injective he'))

lemma generic_of_fleet : Generic where
  curve := by
    intro dec
    have e : dec = Classical.typeDecidableEq _ := Subsingleton.elim ..
    subst dec
    obtain ⟨ι,T,h⟩ := fleet
    obtain ⟨u,hu⟩ := h.a
    obtain ⟨v,hv⟩ := h.b
    let E : WeierstrassCurve Xcyc := ⟨0,0,0,u,v⟩
    have b : Berth T (E.map ι) := ⟨map_zero _,map_zero _,map_zero _,hu,hv⟩
    have hd : (E.map ι).Δ = disc T.pair.g₂ T.pair.g₃ := by
      simp only [Δ,b₂,b₄,b₆,b₈,b.a₁,b.a₂,b.a₃,b.a₄,b.a₆,EC.Theta.A,EC.Theta.B,disc]
      ring
    have : E.IsElliptic := by
      rw [isElliptic_iff,isUnit_iff_ne_zero,← map_ne_zero ι,← map_Δ,hd]
      exact disc_ne _
    refine ⟨E,this,⟨rfl,rfl,rfl⟩,?_,fun n hn => ?_⟩
    · 
      have hc : (E.map ι).c₄ = 12 * T.pair.g₂ := by
        rw [c₄,b₂,b₄,b.a₁,b.a₂,b.a₃,b.a₄,EC.Theta.A]; ring
      have he : ι E.j = pairJ T.pair := by
        rw [← map_j,WeierstrassCurve.j,hc,Units.val_inv_eq_inv_val,pairJ,invariant]
        change (E.map ι).Δ⁻¹ * _ = _
        rw [hd]; ring
      intro ha
      apply h.transcendental
      rw [← he]
      exact IsAlgebraic.algHom ι.toRatAlgHom ha
    · have : NeZero n := ⟨hn⟩
      exact h.inject E b n

end FieldChart

theorem generic [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted] : Generic :=
  FieldChart.generic_of_fleet

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Inflame -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold


variable [Weighted] [Germs]

theorem candles : Candles where
  toGlobe := globe
  toPassive := passive
  rep {p K w N k} hN hw hk h := by
    have : NeZero N := ⟨by omega⟩
    have := returnLaw
    obtain ⟨_,s⟩ := shield_for hN hw hk
    obtain ⟨x,B,b⟩ := s.bottom
    refine ⟨x,b.rep,b.horiz,based_of_fixed (fun σ hσ => ?_),b.light,b.clean⟩
    have d := b.diag σ
    rw [furl_eq,cxCV_diag,h σ hσ] at d
    exact d.unique hN b
  root _ _ hn _ hx hl := by
    obtain ⟨F,r⟩ := Rooted.make hn hx hl
    refine ⟨_,F,r.holo,r.root,r.lace.read hx.mem hl r.root,
      r.lace.expands.has.hasSum r.period r.holo,fun γ hγ hu τ => ?_⟩
    rw [← sgQ_smul]
    refine r.parabolic (sg_mem hγ) (z := ↑(0 : ℚ)) ?_ τ
    have e : (sgQ γ).m.b = 0 := by simp [hu]
    have h : (sgQ γ).m.d ≠ 0 := fun hd => ((sgQ γ).m.det.ne_zero)
      (by rw [GL2.val_det,e,hd,mul_zero,zero_mul,sub_self])
    rw [QG.smul_zero,Auto.ratio_ne_zero _ h,e,zero_div]
  wick hK := by
    have r := (bar_haupt (show Pedestal 3 from Or.inl rfl)).inv
    exact ⟨_,r.light,r.mem hK,r.ne,by simpa only [sgAct_one] using r.zero_lt⟩

theorem fiberAPI : FiberAPI where
  toCandles := candles
  edge_gauss hb _ _ hv hq _ ht := edge_safe hb hv hq ht
  cusp_packet hb _ _ hv hq _ _ d _ hK _ ht := by
    have := hb.nz; exact packet hb hv hq d hK ht
  tame hb _ _ hv _ d hq _ hK _ ha h := detect_tame hb hv d hq hK ha h
  tooth_action hb _ hq n T _ _ ha hk := by
    have := hb.nz; exact teeth_action hb hq n T ha hk
  tooth_gauss hb _ _ hv hq n S T _ _ ha := by
    have := hb.nz; exact teeth_action_gauss hb hq hv n S T ha

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.PathLoop -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open scoped OnePoint

variable {W : Type*} [AddCommGroup W]

namespace Paths


def loop (f : Paths W) (γ : QG) : W := f ∞ (γ • ∞)

variable {f : Paths W} {γ : QG}

lemma invariant (h : γ • f = f) (x y : P) :
    f (γ • x) (γ • y) = f x y :=
  (congrArg (fun t : Paths W => t (γ • x) (γ • y)) h.symm).trans (shift_smul ..)

lemma at_shift (h : γ • f = f) (x y : P) :
    f x (γ • y) = f x y + f.loop γ := by
  rw [← f.join x ∞ (γ • y), ← f.join ∞ (γ • ∞) (γ • y),
    invariant h, ← f.join x ∞ y, loop]
  abel

lemma loop_eq (h : γ • f = f) (x : P) :
    f.loop γ = f x (γ • x) := by rw [at_shift h, self, zero_add]

lemma loop_mul (h : γ • f = f) (δ : QG) :
    f.loop (γ * δ) = f.loop γ + f.loop δ := by
  rw [loop,mul_smul,at_shift h,add_comm]
  rfl

lemma loop_vanishes (h : γ • f = f) (x : P) (e : γ • x = x) : f.loop γ = 0 := by
  rw [loop_eq h x,e,self]

lemma loop_par {N : ℕ} (h : ∀ γ ∈ GammaQ N, γ • f = f) :
    Par N f.loop where
  mul γ m δ _ := loop_mul (h γ m) δ
  vanishes γ m := loop_vanishes (h γ m)

lemma loop_shift (h : ∀ᶠ x in congrFilter, x • f = f) (γ : QG) :
    GermEq (fun x => f.loop (γ⁻¹ * x * γ)) (γ • f).loop := by
  have t : Tendsto (fun x => γ⁻¹ * x * γ) congrFilter congrFilter := by
    simpa using tendsto_conj_congr γ⁻¹
  filter_upwards [t.eventually h] with x hx
  rw [loop_eq hx (γ⁻¹ • ∞), loop, shift_apply, mul_smul, smul_inv_smul, mul_smul]

end Paths

lemma Sect.germ_stab {X : Type*} [MulAction QG X] (s : Sect X) (g : GA) :
    ∀ᶠ γ in congrFilter, γ • s g = s g := by
  have t : Tendsto (fun γ => irat γ * g) congrFilter (𝓝 g) := by
    simpa using tendsto_irat.mul_const g
  filter_upwards [t.eventually (s.locally g)] with γ h
  rwa [← Sect.equiv]

lemma symbol_par {N : ℕ} {s : Symb W}
    (h : Fixed (Level.full N) s) (k : KA) :
    Par N (fun γ => s (ig k) ∞ (γ • ∞)) :=
  Paths.loop_par (h.at_k k)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Par -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma GL2.exists_lower_isUnit_c_zmod {M : ℕ} [NeZero M] (g : GL2 (ZMod M)) :
    ∃ w : ZMod M, IsUnit (GL2.lower w * g).c := by
  obtain ⟨k,rfl⟩ := KA.res_surjective M g
  choose x h using fun q => (k q).exists_lower_isUnit_c
  use ZHat.res M x
  rw [← KA.res_lower, ← map_mul, KA.res_c]
  exact IsUnit.map _ (Pi.isUnit_iff.mpr h)




lemma relative_factor {N M : ℕ} [NeZero M] (h : N ∣ M)
    (γ : SG) (hγ : sg (ZMod N) γ = 1) :
    ∃ w x y z : ℤ, (w : ZMod N) = y ∧ (x : ZMod N) = 0 ∧ (z : ZMod N) = 0 ∧
      GL2.lower (w : ZMod M) * sg (ZMod M) γ =
        GL2.upper (x : ZMod M) * GL2.lower (y : ZMod M) * GL2.upper (z : ZMod M) := by
  obtain ⟨w, hw⟩ := (sg (ZMod M) γ).exists_lower_isUnit_c_zmod
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective w
  obtain ⟨x,z,e⟩ := GL2.factor_of_c _ hw (by simp)
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective (GL2.lower (w : ZMod M) * sg (ZMod M) γ).c
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
  rw [← hy] at hw e
  have u : IsUnit (y : ZMod N) := by
    simpa using hw.map (ZMod.castHom h (ZMod N))
  have f := congrArg (GL2.map (ZMod.castHom h (ZMod N))) e
  simp only [map_mul, GL2.map_lower, GL2.map_upper, map_intCast, map_sg, hγ, mul_one] at f
  refine ⟨w,x,y,z,?_,u.mul_right_cancel ?_,u.mul_left_cancel ?_,e⟩
  · simpa using congrArg GL2.c f
  · simpa using congrArg GL2.a f.symm
  · simpa using congrArg GL2.d f.symm

open scoped OnePoint

lemma gamma_induction {N : ℕ} (hN : N ≠ 0) {R : QG → Prop}
    (germ : ∀ᶠ x in congrFilter, R x)
    (mul : ∀ x ∈ GammaQ N, R x → ∀ y ∈ GammaQ N, R y → R (x * y))
    (fix : ∀ x ∈ GammaQ N, ∀ a : P, x • a = a → R x) :
    ∀ x ∈ GammaQ N, R x := by
  
  let S (x : SG) := sgQ x ∈ GammaQ N ∧ R (sgQ x)
  have m {x y : SG} (hx : S x) (hy : S y) : S (x * y) := by
    unfold S
    rw [map_mul]
    exact ⟨(GammaQ N).mul_mem hx.1 hy.1, mul _ hx.1 hx.2 _ hy.1 hy.2⟩
  have : NeZero N := ⟨hN⟩
  have f {x : SG} (hx : sg (ZMod N) x = 1) (a : P) (e : sgQ x • a = a) : S x :=
    have l := (sgQ_mem_GammaQ ..).mpr hx
    ⟨l,fix _ l _ e⟩
  obtain ⟨L,hL,g⟩ := congrFilter_iff.mp germ
  let M := L*N
  have hM : M ≠ 0 := mul_ne_zero hL hN
  have : NeZero M := ⟨hM⟩
  intro γ hγ
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ hγ
  have finish {δ} (hδ : S δ) (e : sg (ZMod M) δ = sg (ZMod M) γ) : S γ := by
    have hm : sgQ (δ⁻¹ * γ) ∈ GammaQ M := by
      rw [sgQ_mem_GammaQ, map_mul, map_inv, e, inv_mul_cancel]
    have s : S (δ⁻¹ * γ) :=
      ⟨GammaQ_anti hM (dvd_mul_left ..) hm, g _ (GammaQ_anti hM (dvd_mul_right ..) hm)⟩
    simpa using m hδ s
  obtain ⟨w,x,y,z,hwy,hx,hz,e⟩ := relative_factor (M := M)
    (dvd_mul_left N L) γ ((sgQ_mem_GammaQ ..).mp hγ)
  have a : S ((SG.lower w)⁻¹ * SG.upper x * SG.lower w) := by
    apply f (by simp [hx]) ((sgQ (SG.lower w))⁻¹ • ∞)
    have hi : sgQ (SG.upper x) • (∞ : P) = ∞ := by simp
    rw [map_mul, map_mul, map_inv, mul_smul, smul_inv_smul, mul_smul, hi]
  have l (y : ℤ) : sgQ (SG.lower y) • ((0 : ℚ) : P) = ↑(0 : ℚ) := by
    simp [QG.smul_zero]
  have b : S ((SG.lower w)⁻¹ * SG.lower y) := by
    apply f (by simp [hwy]) ↑(0 : ℚ)
    rw [map_mul, map_inv, mul_smul, l, inv_smul_eq_iff, l]
  have c : S (SG.upper z) := f (by simp [hz]) ∞ (by simp)
  refine (finish (m (m a b) c) ?_).2
  simp only [map_mul,map_inv,SG.sg_lower,SG.sg_upper]
  rw [← inv_mul_eq_iff_eq_mul.mpr e.symm]
  simp [mul_assoc]

theorem par_ext {N : ℕ} (hN : N ≠ 0) {W : Type*} [AddCommGroup W]
    {f g : QG → W} (hf : Par N f) (hg : Par N g) (e : GermEq f g) :
    ∀ x ∈ GammaQ N, f x = g x := by
  apply gamma_induction hN e
  · intro x hx ex y hy ey
    rw [hf.mul x hx y hy, hg.mul x hx y hy, ex, ey]
  · intro x hx a h
    rw [hf.vanishes x hx a h, hg.vanishes x hx a h]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Discard -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology
variable (p : Primes) (t : Primes → ℤ_[p])
variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]


def cutOp (q : Primes) (n : ℕ) : Module.End ℤ_[p] X :=
  1 - deviation p t q ^ n

lemma cutOp_apply (q : Primes) (n : ℕ) (x : X) :
    cutOp p t q n x = x - (deviation p t q ^ n) x := rfl

lemma cutOp_hec (q : Primes) (n : ℕ) (l : Primes) (x : X) :
    cutOp p t q n (Hec l x) = Hec l (cutOp p t q n x) := by
  rw [cutOp_apply,cutOp_apply,Hec_sub]
  exact congrArg _ (map_deviation_pow t (HecL l ℤ_[p]) (Hec_comm l q) n x).symm


inductive Burns (S : Set Primes) : X → Prop
  | zero : Burns S 0
  | next (x : X) (q : Primes) (h : q ∈ S) (n : ℕ) (hn : 0 < n) :
      Burns S (cutOp p t q n x) → Burns S x


def Discard (x : X) : Prop :=
  ∀ S ∈ cofinite, Burns p t S x

variable {p t} {q : Primes} {S : Set Primes} {x y : X}

lemma Burns.mono (h : Burns p t S x) {T : Set Primes} (m : S ⊆ T) :
    Burns p t T x := by
  induction h with
  | zero => exact .zero
  | next x q h n hn _ i => exact .next x q (m h) n hn i

section
variable {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]

lemma Burns.map (h : Burns p t S x)
    (f : F) (m : ∀ q ∈ S, ∀ x, f (Hec q x) = Hec q (f x)) :
    Burns p t S (f x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | next x q h n hn _ i =>
    apply Burns.next _ q h n hn
    rwa [cutOp_apply,← map_deviation_pow t f (m q h), ← map_sub]

lemma Discard.map_tail (h : Discard p t x)
    (f : F) (m : ∀ᶠ q in cofinite, ∀ x, f (Hec q x) = Hec q (f x)) :
    Discard p t (f x) :=
  fun _ s =>
    ((h _ (inter_mem s m)).map f (fun _ w => w.2)).mono Set.inter_subset_left

lemma Discard.map (h : Discard p t x)
    (f : F) (m : ∀ (g : GA) x, f (g • x) = g • f x) :
    Discard p t (f x) :=
  h.map_tail f (Eventually.of_forall fun _ => map_Hec _ f m)

end

lemma Burns.add (h : Burns p t S x) (k : Burns p t S y) :
    Burns p t S (x+y) := by
  induction h generalizing y with
  | zero => simpa
  | next x q h n hn _ i =>
    apply Burns.next _ q h n hn
    rw [map_add]
    exact i (k.map _ fun l _ => cutOp_hec p t q n l)

lemma Discard.zero : Discard p t (0 : X) := fun _ _ => .zero

lemma Discard.add (h : Discard p t x) (k : Discard p t y) : Discard p t (x+y) :=
  fun S s => (h S s).add (k S s)

lemma Discard.smul (h : Discard p t x) (a : ℤ_[p]) : Discard p t (a • x) :=
  h.map (a • LinearMap.id) (fun g y => (smul_comm g a y).symm)

lemma Discard.neg (h : Discard p t x) : Discard p t (-x) := by simpa using h.smul (-1)

lemma Discard.sub (h : Discard p t x) (k : Discard p t y) : Discard p t (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

variable (t) in
lemma Sph.cut (h : Sph q x) (l : Primes) (n : ℕ) :
    Sph q (cutOp p t l n x) := by
  rw [cutOp_apply]
  apply h.sub
  induction n with
  | zero => simpa
  | succ n i =>
    rw [pow_succ',mul_apply_eq_comp,deviation_apply]
    rcases eq_or_ne q l with rfl|ne
    · exact (Sph.hec i).sub (i.smul _)
    · exact (i.Hec_away ne).sub (i.smul _)

lemma Burns.shift (h : Burns p t S x) (s : ∀ q ∈ S, Sph q x)
    (g : GA) (m : ∀ q ∈ S, evG q g ∈ integral q) :
    Burns p t S (g • x) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | next x q h n hn _ i =>
    apply Burns.next _ q h n hn
    rw [cutOp_apply, ← (s q h).shift_deviation_pow _ n g (m q h), ← smul_sub]
    exact i fun q h => (s q h).cut _ _ _

lemma Discard.shift [AdSmooth X] (h : Discard p t x) (g : GA) :
    Discard p t (g • x) :=
  fun _ s =>
    ((h _ (inter_mem s (inter_mem (eventually_sph x) g.eventually_integral))).shift
      (fun _ h => h.2.1) g (fun _ h => h.2.2)).mono Set.inter_subset_left

lemma nilAt.cut (h : nilAt p t q x) (l : Primes) (n : ℕ) :
    nilAt p t q (cutOp p t l n x) :=
  h.map _ (cutOp_hec p t l n q)

lemma nilAt.cut_zero (h : nilAt p t q x) {n : ℕ} (hn : 0 < n)
    (e : cutOp p t q n x = 0) : x = 0 := by
  let D : Module.End ℤ_[p] X := deviation p t q
  have z : (D ^ n) x = x := (sub_eq_zero.mp e).symm
  obtain ⟨k,hk⟩ := h
  have b (r : ℕ) : (D ^ (r*n)) x = x := by
    induction r with
    | zero => simp
    | succ r i => rw [Nat.succ_mul, pow_add, mul_apply_eq_comp,z,i]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_right k hn)
  change (D ^ k) x = 0 at hk
  rw [← b k,hm,pow_add,mul_apply_eq_comp,hk,map_zero]

lemma Burns.disjoint (h : Burns p t S x) (m : ∀ q ∈ S, nilAt p t q x) : x = 0 := by
  induction h with
  | zero => rfl
  | next x q h n hn _ i =>
    exact (m q h).cut_zero hn (i fun l ml => (m l ml).cut _ _)

lemma Discard.disjoint (h : Discard p t x) (m : Localized p t x) : x = 0 :=
  (h _ m).disjoint fun _ => id

variable {z : X}

lemma Localized.unique_of_discard
    (yL : Localized p t y) (yD : Discard p t (x-y))
    (zL : Localized p t z) (zD : Discard p t (x-z)) : y = z := by
  have h := zD.sub yD
  rw [sub_sub_sub_cancel_left] at h
  exact sub_eq_zero.mp (h.disjoint (yL.sub zL))

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Projection -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology
variable (p : Primes) (t : Primes → ℤ_[p])
variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]


private lemma collision {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ i n : ℕ, 0 < n ∧ i ≤ n ∧ f i = f (i+n) := by
  obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun a : ℕ => f (2^a))
  obtain ⟨a,b,h,e⟩ : ∃ a b : ℕ, a < b ∧ f (2^a) = f (2^b) := by
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨_,_,h,e⟩
    · exact ⟨_,_,h,e.symm⟩
  have l : 2^a * 2 ≤ (2 : ℕ)^b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  have : 0 < (2 : ℕ)^a := by positivity
  exact ⟨2^a,2^b-2^a, by omega, by omega, by rw [Nat.add_sub_cancel' (by omega),e]⟩

variable {p}

private lemma cut_exists {U : Submodule ℤ_[p] X} (finite : (U : Set X).Finite)
    {q : Primes} (h : ∀ x ∈ U, Hec q x ∈ U) {x : X} (m : x ∈ U) :
    ∃ n : ℕ, 0 < n ∧ cutOp p t q n x ∈ U ∧
      nilAt p t q (cutOp p t q n x) ∧ cutOp p t q n (x - cutOp p t q n x) = 0 := by
  let D : Module.End ℤ_[p] X := deviation p t q
  have dx (i : ℕ) : (D ^ i) x ∈ U := by
    induction i with
    | zero => simpa
    | succ _ j =>
      rw [pow_succ',mul_apply_eq_comp]
      exact U.sub_mem (h _ j) (U.smul_mem _ j)
  have : Finite U := finite
  obtain ⟨i,n,pos,l,e⟩ := collision (fun i => (⟨_,dx i⟩ : U))
  have e : (D ^ i) x = (D ^ (i+n)) x := congrArg Subtype.val e
  have k : (D ^ n) (cutOp p t q n x) = 0 := by
    have a : (D ^ i) (cutOp p t q n x) = 0 := by
      rw [cutOp_apply,map_sub, ← mul_apply_eq_comp, ← pow_add, sub_eq_zero]
      exact e
    have b : D ^ n = D ^ (n-i) * D ^ i := by rw [← pow_add,Nat.sub_add_cancel l]
    rw [b,mul_apply_eq_comp,a,map_zero]
  refine ⟨n,pos,U.sub_mem m (dx n),⟨n,k⟩,?_⟩
  rw [map_sub,sub_eq_zero]
  exact (show cutOp p t q n (cutOp p t q n x) = _ by rw [cutOp_apply,k,sub_zero]).symm

lemma exists_local_mem {U : Submodule ℤ_[p] X} (finite : (U : Set X).Finite)
    (h : ∀ᶠ q in cofinite, ∀ x ∈ U, Hec q x ∈ U) {x : X} (m : x ∈ U) :
    ∃ y ∈ U, Localized p t y ∧ Discard p t (x-y) := by
  let S := {y | y ∈ U ∧ Discard p t (x-y)}
  let f (y : X) := {q | nilAt p t q y}
  have fin : S.Finite := finite.subset (fun _ e => e.1)
  obtain ⟨y,⟨my,dy⟩,max⟩ := fin.exists_maximalFor f S ⟨x,m,by rw [sub_self]; exact .zero⟩
  refine ⟨y,my,?_,dy⟩
  by_contra hy
  have : Finite U := finite
  have often : ∃ᶠ q in cofinite, ¬ nilAt p t q y := not_eventually.mp hy
  have w : ∃ᶠ q in cofinite, ∃ z : U, q ∉ f y ∧ q ∈ f z ∧ f y ⊆ f z ∧
      ∃ n : ℕ, 0 < n ∧ cutOp p t q n (y-z) = 0 := by
    refine (often.and_eventually h).mono ?_
    rintro q ⟨a,b⟩
    obtain ⟨n,pos,M,c,k⟩ := cut_exists t finite b my
    exact ⟨⟨_,M⟩,a,c,(fun _ h => nilAt.cut h q n),n,pos,k⟩
  obtain ⟨z,w⟩ := frequently_exists.mp w
  have dz : Discard p t (y-z) := by
    intro T s
    obtain ⟨q,⟨_,_,_,n,pos,e⟩,mq⟩ := (w.and_eventually (eventually_mem_set.mpr s)).exists
    apply Burns.next _ q mq n pos
    rw [e]
    exact .zero
  have Mz : (z : X) ∈ S := ⟨z.property,by simpa using dy.add dz⟩
  obtain ⟨q,a,b,c,_⟩ := w.exists
  exact a (max Mz c b)

variable (p X) in

class TailFinite : Prop where
  window (x : X) : ∃ U : Submodule ℤ_[p] X, x ∈ U ∧ (U : Set X).Finite ∧
    ∀ᶠ q in cofinite, ∀ x ∈ U, Hec q x ∈ U

variable [TailFinite p X]

lemma exists_local (x : X) : ∃ y, Localized p t y ∧ Discard p t (x-y) := by
  obtain ⟨_,m,f,h⟩ := TailFinite.window (p := p) x
  obtain ⟨y,_,e⟩ := exists_local_mem t f h m
  exact ⟨y,e⟩

def chooseLocal (x : X) : X := (exists_local t x).choose

lemma chooseLocal_spec (x : X) :
    Localized p t (chooseLocal t x) ∧ Discard p t (x - chooseLocal t x) :=
  (exists_local t x).choose_spec

lemma chooseLocal_eq (x y : X) (h : Localized p t y) (d : Discard p t (x-y)) :
    chooseLocal t x = y :=
  (chooseLocal_spec t x).1.unique_of_discard (chooseLocal_spec t x).2 h d

variable (p) in

def proj : Module.End ℤ_[p] X where
  toFun := chooseLocal t
  map_add' x y :=
    chooseLocal_eq t _ _
      ((chooseLocal_spec t x).1.add (chooseLocal_spec t y).1)
      (by rw [add_sub_add_comm]; exact (chooseLocal_spec t x).2.add (chooseLocal_spec t y).2)
  map_smul' a x :=
    chooseLocal_eq t _ (a • _) ((chooseLocal_spec t x).1.smul a)
      (by rw [← smul_sub]; exact (chooseLocal_spec t x).2.smul a)

lemma proj_local (x : X) : Localized p t (proj p t x) := (chooseLocal_spec t x).1
lemma proj_discard (x : X) : Discard p t (x - proj p t x) := (chooseLocal_spec t x).2

lemma proj_shift [AdSmooth X] (g : GA) (x : X) :
    proj p t (g • x) = g • proj p t x :=
  chooseLocal_eq t _ _ ((proj_local t x).shift g)
    (by rw [← smul_sub]; exact (proj_discard t x).shift g)

lemma proj_mem {W : Submodule ℤ_[p] X}
    (h : ∀ᶠ q in cofinite, ∀ x ∈ W, Hec q x ∈ W) {x : X} (m : x ∈ W) :
    proj p t x ∈ W := by
  obtain ⟨V,v,f,k⟩ := TailFinite.window (p := p) x
  have e : ∀ᶠ q in cofinite, ∀ x ∈ V ⊓ W, Hec q x ∈ (V ⊓ W : Submodule ℤ_[p] X) :=
    (k.and h).mono (fun _ r _ y => ⟨r.1 _ y.1,r.2 _ y.2⟩)
  obtain ⟨y,my,l,d⟩ := exists_local_mem t (U := V ⊓ W) (f.subset (fun _ i => i.1)) e (show x ∈ _ from ⟨v,m⟩)
  have : proj p t x = y := chooseLocal_eq t _ _ l d
  exact this.symm ▸ my.2

variable {t}

lemma Localized.proj_eq {x : X} (h : Localized p t x) : proj p t x = x :=
  chooseLocal_eq t _ _ h (by rw [sub_self]; exact .zero)

lemma Discard.proj_zero {x : X} (h : Discard p t x) : proj p t x = 0 :=
  chooseLocal_eq t _ _ .zero (by simpa)

variable {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]

lemma map_proj_of_local (f : F) (m : ∀ (g : GA) x, f (g • x) = g • f x)
    (x : X) (h : Localized p t (f x)) :
    f (proj p t x) = f x :=
  ((proj_local t x).map f m).unique_of_discard (x := f x)
    (by rw [← map_sub]; exact (proj_discard t x).map f m) h
    (by rw [sub_self]; exact .zero)

variable (t)

lemma map_proj [TailFinite p Y] (f : F) (m : ∀ (g : GA) x, f (g • x) = g • f x)
    (x : X) :
    f (proj p t x) = proj p t (f x) :=
  (chooseLocal_eq t _ _ ((proj_local t x).map f m)
    (by rw [← map_sub]; exact (proj_discard t x).map f m)).symm

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.WidthAPI -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


class Width : Prop where
  torsion_symbol (p : Primes) (s : Symb (Divs p)) :
    ∃ n : ℕ, (p.val ^ n : ℕ) • s = 0
  finite_symbol (p : Primes) {L : Level} (h : L.Good) (n : ℕ) :
    {s : Symb (Divs p) | Fixed L s ∧ (p.val ^ n : ℕ) • s = 0}.Finite

lemma SymH.torsion [Width] {p : Primes} {t} (x : SymH p t) :
    ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0 := by
  obtain ⟨n,e⟩ := Width.torsion_symbol _ x.val
  exact ⟨n, SymH.val_injective (by rw [map_nsmul,e,map_zero])⟩

lemma SymH.finite [Width] (p : Primes) (t) {L : Level} (h : L.Good) (n : ℕ) :
    {x : SymH p t | Fixed L x ∧ (p.val ^ n : ℕ) • x = 0}.Finite := by
  refine ((Width.finite_symbol p h n).preimage
    (SymH.val_injective (t := t)).injOn).subset ?_
  rintro x ⟨u,e⟩
  exact ⟨(SymH.fixed_val ..).mpr u, by rw [← map_nsmul,e,map_zero]⟩



class Ihara : Prop where
  vanish {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
      (s : Symb (Divs p)) (l : Localized p t s)
      (h : ∀ g : Gq q, g.det = 1 → hereG q g • s = s) : s = 0
  inject {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
      {s u : Symb (Divs p)} (l : Localized p t s)
      (hs : Sph q s) (hu : Sph q u) (e : s + Wq q 1 • u = 0) : s = 0 ∧ u = 0

lemma SymH.ihara [Ihara] {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
    {x y : SymH p t} (hx : Sph q x) (hy : Sph q y)
    (e : x + Wq q 1 • y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨a,b⟩ := Ihara.inject d q x.localized_val
    ((x.sph_val q).mpr hx) ((y.sph_val q).mpr hy)
    (by rw [← SymH.val_shift, ← map_add, e, map_zero])
  exact ⟨SymH.val_injective (by simp [a]), SymH.val_injective (by simp [b])⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Edge -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



open scoped OnePoint


lemma edge_induction {C : P → Prop} (x : P)
    (base : C ∞)
    (step : ∀ γ, C (sgQ γ • ((0 : ℚ) : P)) → C (sgQ γ • (∞ : P))) : C x := by
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty x
  generalize h : (γ 1 0).natAbs = n
  induction n using Nat.strong_induction_on generalizing γ with
  | ind n ih =>
    by_cases c : γ 1 0 = 0
    · have : sgQ γ • (∞ : P) = ∞ := by simp [c]
      rwa [this]
    let i := -(γ 1 1 / γ 1 0)
    let a := γ * SG.upper i
    have ae : sgQ a • (∞ : P) = sgQ γ • (∞ : P) := by
      have : sgQ (SG.upper i) • (∞ : P) = ∞ := by rw [SG.sgQ_upper]; simp
      rw [show a = γ * SG.upper i from rfl,map_mul,mul_smul,this]
    rw [← ae]
    apply step
    have z : sgQ SG.turn • (∞ : P) = ((0 : ℚ) : P) := by
      rw [SG.sgQ_turn,QG.smul_infty]; simp
    rw [← z,← mul_smul,← map_mul]
    have e : (a * SG.turn) 1 0 = γ 1 1 % γ 1 0 := by
      change (GL2.ofSL ((γ * SG.upper i) * SG.turn)).c = _
      rw [map_mul,map_mul,SG.ofSL_turn,SG.ofSL_upper,Int.emod_def]
      simp [i,sub_eq_add_neg,add_comm]
    refine ih _ ?_ _ rfl
    rw [e,← h]
    have p := Int.emod_nonneg (γ 1 1) c
    have l := Int.emod_lt (γ 1 1) c
    omega

lemma Paths.ext_edge {W : Type*} [AddCommGroup W] {f g : Paths W}
    (h : ∀ γ,
      f (sgQ γ • ((0 : ℚ) : P)) (sgQ γ • (∞ : P)) =
      g (sgQ γ • ((0 : ℚ) : P)) (sgQ γ • (∞ : P))) :
    f = g := by
  have e (x : P) : f ∞ x = g ∞ x := by
    induction x using edge_induction with
    | base => simp
    | step γ i =>
      rw [← f.join ∞ (sgQ γ • ((0 : ℚ) : P)),i,h,g.join]
  exact Paths.ext fun x y => by rw [← f.diff ∞ x y,e,e,g.diff]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Width -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Symb

open scoped OnePoint

section

variable {W : Type*} [AddCommGroup W]

def edge (k : KA) : Symb W →+ W :=
  (Paths.eval ((0 : ℚ) : P) ∞).comp (Sect.eval (ig k))

lemma edge_apply (s : Symb W) (k : KA) :
    edge k s = s (ig k) ((0 : ℚ) : P) ∞ := rfl

lemma at_edge (s : Symb W) (k : KA) (γ : SG) :
    s (ig k) (sgQ γ • ((0 : ℚ) : P)) (sgQ γ • (∞ : P)) =
      edge ((sgK γ)⁻¹ * k) s := by
  symm
  rw [edge_apply, ← Symb.eqv s (sgQ γ), irat_sgQ, ← map_mul, mul_inv_cancel_left]

lemma ext_edge {s t : Symb W} (h : ∀ k, edge k s = edge k t) : s = t :=
  Sect.ext_ka fun k => Paths.ext_edge fun γ => by rw [at_edge,at_edge,h]

lemma finite_edge_tests {L : Level} (h : L.Good) :
    ∃ K : Finset KA, ∀ s t : Symb W, Fixed L s → Fixed L t →
      (∀ k ∈ K, edge k s = edge k t) → s = t := by
  obtain ⟨N,i,m⟩ := h.exists_full
  have : NeZero N := ⟨i⟩
  choose k e using KA.res_surjective N
  have f := Set.finite_range k
  refine ⟨f.toFinset, fun s t hs ht g => ext_edge fun j => ?_⟩
  rw [edge_apply,edge_apply,
    ← (hs.mono m).of_res (e (KA.res N j)), ← (ht.mono m).of_res (e (KA.res N j))]
  exact g _ (f.mem_toFinset.mpr ⟨_,rfl⟩)

lemma finite_of_edge {L : Level} (h : L.Good) {U : Set W} (u : U.Finite) :
    {s : Symb W | Fixed L s ∧ ∀ k, edge k s ∈ U}.Finite := by
  obtain ⟨K,m⟩ := finite_edge_tests (W := W) h
  have : Finite U := u
  apply Finite.of_injective (β := K → U) (fun s k => ⟨_,s.property.2 k⟩)
  intro s t e
  exact Subtype.ext (m _ _ s.property.1 t.property.1
    (fun k hk => congrArg Subtype.val (congrFun e ⟨k,hk⟩)))

end

lemma torsion (p : Primes) (s : Symb (Divs p)) :
    ∀ᶠ n : ℕ in atTop, (p.val ^ n : ℕ) • s = 0 := by
  obtain ⟨N,_,h⟩ := exists_fixed_full s
  obtain ⟨K,e⟩ := finite_edge_tests (W := Divs p) (Level.good_full N)
  have m (k : KA) : ∀ᶠ n : ℕ in atTop, (p.val ^ n : ℕ) • edge k s = 0 := by
    obtain ⟨i,t⟩ := Divs.torsion p (edge k s)
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [← Nat.sub_add_cancel hn, pow_add, mul_smul,t,smul_zero]
  filter_upwards [K.eventually_all.mpr (fun k _ => m k)] with n c
  exact e _ _ (h.smul _) Fixed.zero (fun k hk => by rw [map_nsmul,c k hk,map_zero])

lemma finite_torsion (p : Primes) {L : Level} (h : L.Good) (n : ℕ) :
    {s : Symb (Divs p) | Fixed L s ∧ (p.val ^ n : ℕ) • s = 0}.Finite :=
  (finite_of_edge h (Divs.finite_torsion p n)).subset fun s m =>
    ⟨m.1, fun k => show (_ : ℕ) • edge k s = 0 by rw [← map_nsmul,m.2,map_zero]⟩

end Symb

theorem width : Width where
  torsion_symbol p s := (Symb.torsion p s).exists
  finite_symbol := Symb.finite_torsion

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.SymbolProj -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


section

variable (X : Type*) [AddCommGroup X] [DistribMulAction GA X]


def fixedKilled (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X]
          (L : Level) (N : ℕ) : Submodule R X where
        carrier := {x | Fixed L x ∧ N • x = 0}
        zero_mem' := ⟨Fixed.zero,smul_zero _⟩
  /- -/ add_mem' := fun h k => ⟨h.1.add k.1,by rw [smul_add,h.2,k.2,add_zero]⟩
        smul_mem' a _ h := ⟨h.1.smul a,by rw [smul_comm N a,h.2,smul_zero]⟩

lemma fixedKilled_hec (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X]
    {L : Level} (h : L.Good) (N : ℕ) :
    ∀ᶠ q in cofinite, ∀ x ∈ fixedKilled X R L N, Hec q x ∈ fixedKilled X R L N := by
  filter_upwards [h.eventually_top] with q t
  rintro x ⟨f,k⟩
  exact ⟨f.hec (f.sph t),by rw [← Hec_smul,k,Hec_zero]⟩

end

instance (p : Primes) : TailFinite p (Symb (Divs p)) where
  window s := by
    obtain ⟨N,_,f⟩ := exists_fixed_full s
    obtain ⟨n,k⟩ := (Symb.torsion p s).exists
    exact ⟨fixedKilled _ _ (Level.full N) (p.val ^ n), ⟨f,k⟩,
      Symb.finite_torsion _ (Level.good_full N) n, fixedKilled_hec _ _ (Level.good_full N) _⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.FlagCenter -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma units_of_flag {q : Primes} {n : ℕ} (hn : n ≠ 0)
    {k : Kq q} (h : k ∈ flag q n) : IsUnit k.a ∧ IsUnit k.d := by
  have hc : (Kq.res q n k).c = 0 := h
  rw [← isUnit_residue q n hn k.a, ← isUnit_residue q n hn k.d]
  change IsUnit (Kq.res q n k).a ∧ IsUnit (Kq.res q n k).d
  have := (Kq.res q n k).unit
  rwa [hc, mul_zero, sub_zero, IsUnit.mul_iff] at this

lemma flagOne_sup_center (q : Primes) (n : ℕ) :
    flagOne q n ⊔ Subgroup.center _ = flag q n := by
  by_cases hn : n = 0
  · simp [hn]
  refine le_antisymm (sup_le (flagOne_le_flag ..) ?_) ?_
  · intro k hk
    obtain ⟨u,rfl⟩ := (GL2.mem_center k).mp hk
    exact scalar_mem_flag ..
  · intro k hk
    let d := (units_of_flag hn hk).2.unit
    have m : GL2.scalar d⁻¹ * k ∈ flagOne q n := by
      have e : (↑(d⁻¹) : ℤ_[q]) * k.d = 1 := Units.inv_mul d
      rw [mem_flagOne]
      simp only [GL2.mul_c, GL2.mul_d, GL2.scalar_c, GL2.scalar_d, zero_mul, zero_add, e]
      simp [(mem_flag ..).mp hk]
    rw [← (flagOne q n ⊔ Subgroup.center _).mul_mem_cancel_left
      (show GL2.scalar d⁻¹ ∈ _ from Subgroup.mem_sup_right (GL2.scalar_mem_center _))]
    exact Subgroup.mem_sup_left m

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.UpLevel -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (q : Primes)


def Lifts {ι : Type*} (f : ι → ℤ_[q]) : Prop :=
  Function.Bijective (fun i => PadicInt.toZMod (f i))

lemma lifts_fin : Lifts q (fun i : Fin q.val => (i.val : ℤ_[q])) := by
  unfold Lifts
  simp only [map_natCast]
  exact ⟨fin_injective q, fun y => ⟨⟨y.val,y.val_lt⟩,ZMod.natCast_zmod_val y⟩⟩

variable {q}

lemma Lifts.neg {ι : Type*} {f : ι → ℤ_[q]} (h : Lifts q f) :
    Lifts q (fun i => -f i) := by
  unfold Lifts
  simp only [map_neg]
  exact (Equiv.neg _).bijective.comp h

lemma Lifts.mul_unit {ι : Type*} {f : ι → ℤ_[q]} (h : Lifts q f)
    {a : ℤ_[q]} (m : IsUnit a) :
    Lifts q (fun i => f i * a) := by
  unfold Lifts
  simp only [map_mul]
  exact (m.map PadicInt.toZMod).unit.mulRight.bijective.comp h

def opposite (q : Primes) : Subgroup (Kq q) where
  carrier := {k | PadicInt.toZMod k.b = 0}
  one_mem' := map_zero _
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hx hy
    simp [hx,hy]
  inv_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x hx
    simp [GL2.inv_b,hx]

lemma mem_opposite (k : Kq q) : k ∈ opposite q ↔ PadicInt.toZMod k.b = 0 := Iff.rfl

variable {n : ℕ} {ι : Type*}

lemma Lifts.upper_reps {f : ι → ℤ_[q]} (h : Lifts q f) (hn : n ≠ 0) :
    Reps (flagOne q n) (flagOne q n ⊓ opposite q) (fun i => GL2.upper (f i)) where
  mem _ := upper_mem_flagOne ..
  cover k hk := by
    have d := (padic_isUnit _ _).mp (units_of_flag hn (flagOne_le_flag q n hk)).2
    obtain ⟨i,e⟩ := h.2 (PadicInt.toZMod k.b / PadicInt.toZMod k.d)
    dsimp only at e
    refine ⟨i,(flagOne q n).mul_mem ((flagOne q n).inv_mem (upper_mem_flagOne ..)) hk,?_⟩
    simp [mem_opposite,← GL2.upper_neg,e, d]
  unique i j m := h.1 (by
    have := (mem_opposite _).mp m.2
    simp [← GL2.upper_neg] at this
    dsimp
    linear_combination -this)

def A (q : Primes) : Gq q := GL2.diagA (uniformizer q)

lemma diag_move (k : Kq q) (h : k ∈ flagOne q n ⊓ opposite q) :
    ∃ k' ∈ flagOne q n, kin q k * A q = A q * kin q k' := by
  obtain ⟨b,e⟩ := (toZMod_eq_zero ..).mp ((mem_opposite _).mp h.2)
  let k' : Kq q := ⟨k.a,b,k.c * q.val,k.d,by
    convert k.unit using 1
    rw [e]; ring⟩
  obtain ⟨c,d⟩ := (mem_flagOne ..).mp h.1
  exact ⟨k',by simp [mem_flagOne,k',c,d],by apply GL2.ext <;> simp [A,k',e,mul_comm]⟩

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X}

lemma diag_stable (h : Stable q (flagOne q n) x) :
    Stable q (flagOne q n ⊓ opposite q) (hereG q (A q) • x) := by
  intro k hk
  obtain ⟨k',m,e⟩ := diag_move k hk
  rw [← mul_smul, ← hereG_kin, ← map_mul, e,map_mul,hereG_kin,mul_smul,h k' m]

lemma Up_trace (q : Primes) (x : X) :
    Up q x = ∑ i : Fin q.val, hereK q (GL2.upper (i.val : ℤ_[q])) • hereG q (A q) • x := by
  simp_rw [Up_eq,alpha,map_mul,mul_smul,← hereG_kin,kin_upper,PadicInt.coe_natCast]
  rfl

lemma Up_lifts_trace [Fintype ι] {f : ι → ℤ_[q]} (l : Lifts q f)
    (h : Stable q (flagOne q n) x) :
    Up q x = ∑ i, hereK q (GL2.upper (f i)) • hereG q (A q) • x := by
  have hn := n.succ_ne_zero
  have s := diag_stable (h.mono (flagOne_anti q (Nat.le_succ n)))
  rw [Up_trace]
  refine (((lifts_fin q).upper_reps hn).map (hereK q) (hereK_injective q)).trace_eq
    ((l.upper_reps hn).map (hereK q) (hereK_injective q)) ?_
  rintro _ ⟨k,m,rfl⟩
  exact s k m

lemma Up_lifts [Fintype ι] {f : ι → ℤ_[q]} (l : Lifts q f)
    (h : Stable q (flagOne q n) x) :
    Up q x = ∑ i, hereG q (GL2.upper (f i : ℚ_[q]) * A q) • x := by
  simp_rw [Up_lifts_trace l h,← hereG_kin,kin_upper,map_mul,mul_smul]

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X}
  {q : Primes} {n : ℕ}

lemma Stable.mira_Up (h : Stable q (flagOne q n) x) (hn : n ≠ 0) :
    Stable q (flagOne q n) (Up q x) := by
  rw [Hecke.Up_trace]
  exact ((Hecke.lifts_fin q).upper_reps hn).stable (Hecke.diag_stable h)

lemma Stable.flag_Up (h : Stable q (flag q n) x) (hn : n ≠ 0) :
    Stable q (flag q n) (Up q x) := by
  rw [← flagOne_sup_center] at *
  apply ((h.mono le_sup_left).mira_Up hn).sup
  intro z hz
  have c := hereK_mem_center q hz
  rw [Up, ← Batch.commute_shift _ _ (fun _ => (Subgroup.mem_center_iff.mp c _).symm),
    (h.mono le_sup_right) z hz]

lemma Fixed.gamma1_Up {N : ℕ} (h : Fixed (Level.gamma1 N) x)
    (hN : N ≠ 0) (d : q.val ∣ N) :
    Fixed (Level.gamma1 N) (Up q x) := by
  intro l
  rcases eq_or_ne l q with rfl|ne
  · exact (h l).mira_Up (l.property.factorization_pos_of_dvd hN d).ne'
  exact (h l).Up_away ne

lemma Fixed.gamma0_Up {N : ℕ} (h : Fixed (Level.gamma0 N) x)
    (hN : N ≠ 0) (d : q.val ∣ N) :
    Fixed (Level.gamma0 N) (Up q x) := by
  intro l
  rcases eq_or_ne l q with rfl|ne
  · exact (h l).flag_Up (l.property.factorization_pos_of_dvd hN d).ne'
  exact (h l).Up_away ne

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Step -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke


def stepA (q : Primes) (n : ℕ) : QG :=
  QG.upper n * QG.primeA q


def offQ (q : Primes) (n : ℕ) : ZHat :=
  fun l => if l = q then 0 else n


def stepAK (q : Primes) (n : ℕ) : KA :=
  KA.upper (offQ q n) * KA.diagA (primeHat q)

variable (q : Primes) (n : ℕ)

lemma qrat_stepA :
    qrat q (stepA q n) = GL2.upper (n : ℚ_[q]) * A q := by
  simp [stepA,qrat_primeA,A]

@[simp] lemma stepAK_self : stepAK q n q = 1 := by simp [stepAK,offQ]

lemma kin_stepAK {l : Primes} (h : l ≠ q) :
    kin l (stepAK q n l) = qrat l (stepA q n) := by
  simp [stepAK,stepA,offQ,h,qrat_primeA,kinUnit_primeHat h]

lemma stepAK_mem (N : ℕ) : stepAK q n ∈ (Level.gamma1 N).ka :=
  (Level.mem_ka ..).mpr fun _ =>
    (flagOne _ _).mul_mem (upper_mem_flagOne ..) (diagA_mem_flagOne ..)


def step (N : ℕ) : Option (Fin q.val) → QG
  | some i => stepA q (i.val * N)
  | none => QG.primeD q

def stepK (N : ℕ) : Option (Fin q.val) → KA
  | some i => stepAK q (i.val * N)
  | none => KA.diagD (primeHat q)

variable (N : ℕ) (i : Option (Fin q.val))

@[simp] lemma det_step : (step q N i).m.det = primeRat q := by
  cases i <;> simp [step,stepA]

@[simp] lemma step_c : (step q N i).m.c = 0 := by
  cases i <;> simp [step,stepA]

@[simp] lemma stepK_self : stepK q N i q = 1 := by
  cases i <;> simp [stepK]

lemma kin_stepK {l : Primes} (h : l ≠ q) :
    kin l (stepK q N i l) = qrat l (step q N i) := by
  cases i
  · simp [stepK,step,qrat_primeD,kinUnit_primeHat h]
  · exact kin_stepAK _ _ h

lemma hereG_step :
    hereG q (qrat q (step q N i)) =
      irat (step q N i) * ig ((stepK q N i)⁻¹) := by
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h,kin_stepK _ _ _ h]

lemma qrat_step_none :
    qrat q (step q N none) = beta q := by simp [step,qrat_primeD,beta]

lemma qrat_step_one :
    qrat q (step q 1 i) = transfer q i := by
  cases i
  · exact qrat_step_none ..
  · simp [step,qrat_stepA,A,transfer,alpha]

lemma hereG_alpha (i : Fin q.val) :
    hereG q (alpha q i) = irat (stepA q i.val) * ig ((stepAK q i.val)⁻¹) := by
  rw [show alpha q i = transfer q (some i) from rfl,← qrat_step_one,hereG_step]
  simp only [step,stepK,mul_one]

variable {q N}

lemma not_dvd (e : q.val ≡ 1 [MOD N]) : ¬ q.val ∣ N := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one] at e
  rw [← q.property.coprime_iff_not_dvd,← ZMod.isUnit_iff_coprime,e]
  exact isUnit_one

lemma stepK_res [NeZero N] (e : q.val ≡ 1 [MOD N]) :
    KA.res N (stepK q N i) = 1 := by
  have p : UnitHat.res N (primeHat q) = 1 := Units.ext (by
    rw [primeHat_res (not_dvd e),Units.val_one,← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact e)
  cases i with
  | none => simp [stepK,p]
  | some i =>
    have h : offQ q (i.val*N) = offQ q i.val * (N : ZHat) := by
      funext l
      by_cases h : l = q <;> simp [offQ,h]
    simp [stepK,stepAK,h,p]

lemma Hec_step {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X}
    (h : Sph q x) (n : ¬ q.val ∣ N) :
    Hec q x = ∑ i, hereG q (qrat q (step q N i)) • x := by
  rw [Hec_eq,Fintype.sum_option,qrat_step_none,add_comm]
  rw [Up_lifts ((lifts_fin q).mul_unit ((padic_isUnit_natCast q N).mpr n))
    (h.stable (flagOne q 1))]
  simp [step,qrat_stepA]

end Hecke

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.SectHecke -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open Hecke

namespace Sect

variable {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    {s : Sect X} {N : ℕ}

section

variable (q : Primes)

lemma Up_one (h : Fixed (Level.gamma1 N) s) :
    (Up q s) 1 = ∑ i : Fin q.val, stepA q i.val • s 1 := by
  rw [Up_eq,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hereG_alpha,mul_smul,h.eq_ig ((Level.gamma1 N).ka.inv_mem (stepAK_mem q _ _)),
    shift_apply,one_mul]
  simpa using s.equiv (stepA q i.val) 1

lemma beta_split :
    hereG q (beta q) =
      (irat (QG.primeA q))⁻¹ * Zq q * ig (KA.diagA (primeHat q)) := by
  rw [irat_primeA]
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|ne
  · simp [beta,Zq, ← GL2.diagA_mul_diagD]
  · simp [ne,Zq]

lemma Hec_one (h : Fixed (Level.gamma1 N) s) :
    (Hec q s) 1 = (Up q s) 1 + (QG.primeA q)⁻¹ • (Zq q • s) 1 := by
  rw [Hec_eq,add_apply,beta_split,mul_smul,h.eq_ig (Level.diagA_mem_gamma1 _ _),
    mul_smul,← map_inv,← (Zq q • s).equiv,shift_apply,one_mul,mul_one]

end

variable {q : Primes}

lemma Hec_ig (h : Sph q s) (n : ¬ q.val ∣ N) (k : KA) :
    Hec q s (ig k) = ∑ i, step q N i • s (ig ((stepK q N i)⁻¹ * k)) := by
  have z : evG q (ig k) ∈ integral q := ⟨_,rfl⟩
  rw [← one_mul (ig k), ← shift_apply,h.shift_hec _ z,Hec_step (h.shift _ z) n,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift_apply,shift_apply,one_mul,hereG_step,mul_assoc,equiv,map_mul ig]

lemma Hec_congr (h : Fixed (Level.full N) s)
    (e : q.val ≡ 1 [MOD N]) (k : KA) :
    Hec q s (ig k) = ∑ i, step q N i • s (ig k) := by
  have n := not_dvd e
  have : NeZero N := ⟨fun z => n (by rw [z]; simp)⟩
  rw [Hec_ig (h.sph (Level.full_of_not_dvd n)) n]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (step q N i • ·) (h.of_res (by rw [map_mul,map_inv,stepK_res _ e,inv_one,one_mul]))

lemma Hec_ig_one (h : Sph q s) (k : KA) :
    Hec q s (ig k) = ∑ i, step q 1 i • s (ig ((stepK q 1 i)⁻¹ * k)) :=
  Hec_ig h q.property.not_dvd_one k

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Boundary -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace CuspFunctions

variable {W : Type*} [AddCommGroup W]

local instance : DistribMulAction QG (P → W) where
  smul γ u x := u (γ⁻¹ • x)
  one_smul u := funext fun x => show u ((1 : QG)⁻¹ • x) = _ by simp
  mul_smul γ δ u := funext fun x =>
    show u ((γ * δ)⁻¹ • x) = u (δ⁻¹ • γ⁻¹ • x) by rw [mul_inv_rev,mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

lemma act (γ : QG) (u : P → W) (x : P) : (γ • u) x = u (γ⁻¹ • x) := rfl

def diff : Sect (P → W) →+ Symb W where
  toFun := Sect.map Paths.of (fun _ _ => rfl)
  map_zero' := Symb.ext (fun _ _ _ => sub_self 0)
  map_add' _ _ := Symb.ext fun _ _ _ => add_sub_add_comm ..

lemma diff_shift (g : GA) (u : Sect (P → W)) :
    diff (g • u) = g • diff u := rfl


lemma ext {u v : Sect (P → W)} (h : ∀ k, u (ig k) ∞ = v (ig k) ∞) : u = v := by
  refine Sect.ext_ka fun k => funext fun x => ?_
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty x
  have e := h (sgK γ⁻¹ * k)
  rwa [map_mul, ← irat_sgQ, Sect.equiv,Sect.equiv,act,act,map_inv,inv_inv] at e

lemma hec {u : Sect (P → W)} {N : ℕ} (f : Fixed (Level.full N) u)
    (q : Primes) (e : q.val ≡ 1 [MOD N]) :
    Hec q u = (q.val + 1) • u := by
  apply ext
  intro k
  rw [Sect.Hec_congr f e, Finset.sum_apply]
  have a (i) : (Hecke.step q N i)⁻¹ • (∞ : P) = ∞ := by rw [inv_smul_eq_iff]; symm; simp
  simp [act,a]

lemma boundary_hec {N : ℕ} [NeZero N] {s : Symb W}
    (f : Fixed (Level.full N) s)
    (z : ∀ i, ∀ γ ∈ GammaQ N, (s (ig (compRep N i))).loop γ = 0)
    (q : Primes) (e : q.val ≡ 1 [MOD N]) :
    Hec q s = (q.val + 1) • s := by
  let F i := s (ig (compRep N i)) ∞
  have fix (i) (γ) (m : γ ∈ GammaQ N) : γ • F i = F i := by
    have h := (GammaQ N).inv_mem m
    funext x
    rw [act]
    unfold F
    rw [Paths.at_shift (f.at_k _ _ h), z i _ h, add_zero]
  obtain ⟨u,fu,hu⟩ := exists_sect_comp N F fix
  have a : diff u = s := by
    refine (cover_comp N).ext (fu.map diff diff_shift) f (fun i => Paths.ext fun x y => ?_)
    change u _ y - u _ x = _
    rw [hu]
    exact Paths.diff ..
  rw [← a, ← map_Hec _ _ diff_shift, hec fu q e, map_nsmul]

end CuspFunctions

variable {p : Primes} {t : Primes → ℤ_[p]}

section

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
  [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]

lemma nilAt.zero_eigen {q : Primes} {x : X} (h : nilAt p t q x)
    (a : ℤ_[p]) (u : IsUnit (t q - a)) (e : Hec q x = a • x) :
    x = 0 := by
  have v : IsUnit (a - t q) := by simpa using u.neg
  obtain ⟨n,h⟩ := h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, deviation_apply, e, ← sub_smul, map_smul] at h
    apply ih
    exact v.smul_left_cancel.mp (by rw [h,smul_zero])

lemma Diagnostic.zero (d : Diagnostic p t)
    (x : X) (l : Localized p t x)
    (N : ℕ) (hN : N ≠ 0)
    (h : ∀ q : Primes, q.val ≡ 1 [MOD N] → Hec q x = (q.val + 1) • x) :
    x = 0 := by
  obtain ⟨q,⟨e,u⟩,k⟩ := ((d N hN).and_eventually l).exists
  apply k.zero_eigen _ u
  rw [h q e, ← Nat.cast_add_one, Nat.cast_smul_eq_nsmul]

end

theorem Symb.proj_zero_diag (d : Diagnostic p t) (s : Symb (Divs p))
    (h : ∀ u, ∀ᶠ γ in congrFilter, s (ig (KA.diagA u)) ∞ (γ • ∞) = 0) :
    proj p t s = 0 := by
  obtain ⟨N,hN,f⟩ := exists_fixed_full s
  have : NeZero N := ⟨hN⟩
  have z (i) : ∀ γ ∈ GammaQ N, (s (ig (compRep N i))).loop γ = 0 :=
    par_ext (g := fun _ => 0) hN (symbol_par f _)
      ⟨fun _ _ _ _ => (add_zero _).symm, fun _ _ _ _ => rfl⟩ (h _)
  apply d.zero _ (proj_local ..) N hN
  intro q e
  rw [← map_Hec _ _ (proj_shift t), CuspFunctions.boundary_hec f z q e, map_nsmul]

theorem Symb.proj_zero_loop (d : Diagnostic p t) (s : Symb (Divs p))
    (h : ∀ k, ∀ᶠ γ in congrFilter, s (ig k) ∞ (γ • ∞) = 0) :
    proj p t s = 0 :=
  Symb.proj_zero_diag d s (fun _ => h _)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

