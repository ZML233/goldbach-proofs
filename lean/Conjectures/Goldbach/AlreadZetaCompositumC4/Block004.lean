import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Cover
import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Conjectures.Goldbach.AlreadZetaCompositumC3
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Conjectures.Goldbach.AlreadZetaCompositumC1
import Conjectures.Goldbach.AlreadZetaCompositumC2
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Analysis.Calculus.Deriv.Add

section FileHeckeLog
/-!
Logarithmic derivatives on the Riesz strip. Based on the public
project-zeros Arithmetic source P/M70364.lean (lines 23–93).
Here all hypotheses on the function are local to a ball. The outer,
intermediate, and evaluation radii are 49/50, 47/50, and 9/10.
-/
noncomputable section
open Complex Metric NumberField
open OAI.NumberTheory.Transcendence.Arith
open CFT

namespace Goldbach.Cubic.HeckeGrowth

private theorem dist_step {w z c : ℂ} {a b : ℝ}
    (ha : ‖w-z‖ ≤ a) (hb : ‖z-c‖ ≤ b) : ‖w-c‖ ≤ a+b := by
  simpa only [sub_add_sub_cancel] using
    (norm_add_le (w-z) (z-c)).trans (add_le_add ha hb)

theorem disk_log {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (ball c (49/50)))
    (hne : ∀ w ∈ ball c (49/50), f w ≠ 0)
    (hm : 0 < M)
    (hb : ∀ w ∈ ball c (49/50), ‖f w‖ ≤ Real.exp M * ‖f c‖)
    {z : ℂ} (hz : ‖z-c‖ ≤ 9/10) : ‖logDeriv f z‖ ≤ 1175*M := by
  have hlog : DifferentiableOn ℂ (fun w => deriv f w / f w) (ball c (49/50)) :=
    (hd.deriv isOpen_ball).div hd hne
  obtain ⟨G, hzero, hG⟩ := hlog.isExactOn_ball.with_val_at c 0
  have hdG : DifferentiableOn ℂ G (ball c (49/50)) :=
    fun w hw => (hG w hw).differentiableAt.differentiableWithinAt
  have hconst (w) (hw : w ∈ ball c (49/50)) :
      f w * exp (-G w) = f c * exp (-G c) := by
    refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c (49/50)).isPreconnected
      (f := fun v => f v * exp (-G v)) ?_ ?_ hw (mem_ball_self (by norm_num))
    · exact hd.mul hdG.neg.cexp
    · intro v hv
      have hv' : DifferentiableAt ℂ f v := hd.differentiableAt (isOpen_ball.mem_nhds hv)
      have dh : HasDerivAt (fun t => f t * exp (-G t))
          (deriv f v * exp (-G v) + f v * (exp (-G v) * (-(deriv f v / f v)))) v :=
        hv'.hasDerivAt.mul (hG v hv).neg.cexp
      rw [dh.deriv, Pi.zero_apply]
      have he : f v * (deriv f v / f v) = deriv f v := mul_div_cancel₀ _ (hne v hv)
      linear_combination (-exp (-G v)) * he
  have hreal (w) (hw : w ∈ ball c (49/50)) : (G w).re ≤ M := by
    have h := hconst w hw
    rw [hzero,neg_zero,Complex.exp_zero,mul_one] at h
    have he : f w = f c * exp (G w) := by
      rw [← h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hpos := norm_pos_iff.mpr (hne c (mem_ball_self (by norm_num)))
    have b := hb w hw
    rw [he, norm_mul, Complex.norm_exp, mul_comm] at b
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right b hpos)
  have hmid (u : ℂ) (hu : ‖u-c‖ ≤ 47/50) : ‖G u‖ ≤ 47*M := by
    have ht : DifferentiableOn ℂ (fun w => G (c+w)) (ball 0 (49/50)) := by
      refine hdG.comp (by fun_prop) ?_
      intro v hv
      simpa [mem_ball_iff_norm] using hv
    have hmap : Set.MapsTo (fun w => G (c+w)) (ball 0 (49/50)) {w | w.re ≤ M} :=
      fun v hv => hreal _ (by simpa [mem_ball_iff_norm] using hv)
    have hmem : u-c ∈ ball (0:ℂ) (49/50) := mem_ball_zero_iff.mpr (by linarith)
    have h := Complex.borelCaratheodory_zero hm ht hmap (by norm_num) hmem
      (by simpa using hzero)
    simp only [add_sub_cancel] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hu hm.le]
  have hzG : DiffContOnCl ℂ G (ball z (1/25)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (by norm_num)]
    refine hdG.mono fun w hw => ?_
    rw [mem_ball_iff_norm]
    rw [mem_closedBall_iff_norm] at hw
    linarith only [dist_step hw hz]
  have hzin : z ∈ ball c (49/50) := mem_ball_iff_norm.mpr (by linarith)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C:=47*M)
    (by norm_num) hzG fun w hw => hmid w (by
      rw [mem_sphere_iff_norm] at hw
      linarith only [dist_step hw.le hz])
  rw [(hG z hzin).deriv] at h
  rw [logDeriv_apply]
  exact h.trans_eq (by ring)

def axis (t : ℝ) : ℂ := 3/2 + (t:ℂ)*I

def CenterLower (f : ℂ → ℂ) : Prop := ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, b ≤ ‖f (axis t)‖

/-- Definitionally the existential closure of Goldbach.Cubic.Mellin.Strip. -/
def HasStrip (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 3/5 ≤ s.re → s.re ≤ 2 →
    DifferentiableAt ℂ f s ∧ ‖f s‖ ≤ C*(1+s.im^2)

theorem HasStrip.neg {f : ℂ → ℂ} (h : HasStrip f) : HasStrip (fun s => -f s) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun s hs hu => ⟨(h s hs hu).1.neg, ?_⟩⟩
  rw [norm_neg]
  exact (h s hs hu).2

theorem log_strip {f : ℂ → ℂ} (hg : QuadraticExp f)
    (ha : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s)
    (hn : ∀ s : ℂ, 1/2 < s.re → f s ≠ 0)
    (hcenter : CenterLower f) : HasStrip (logDeriv f) := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨b,hb,hf⟩ := hcenter
  refine ⟨1175*(3*C+b⁻¹), by positivity, ?_⟩
  intro s hl hu
  have hs : 1/2 < s.re := by linarith
  have hsf := ha s (by linarith)
  refine ⟨hsf.deriv.differentiableAt.div hsf.differentiableAt (hn s hs), ?_⟩
  let c := axis s.im
  have hr : c.re = 3/2 := by norm_num [c,axis,Complex.div_ofNat_re,Complex.div_ofNat_im]
  have hi : c.im = s.im := by norm_num [c,axis,Complex.div_ofNat_re,Complex.div_ofNat_im]
  have hd (w : ℂ) (hw : w ∈ ball c (49/50)) : 1/2 < w.re ∧ w.re ≤ 4 := by
    have h := (abs_re_le_norm (w-c)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [sub_re, hr] at h
    constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
  have hdist : ‖s-c‖ ≤ 9/10 := by
    refine (norm_le_abs_re_add_abs_im (s-c)).trans ?_
    rw [sub_re,sub_im,hi,hr,sub_self,abs_zero,add_zero,abs_le]
    constructor <;> linarith
  let M := (3*C+b⁻¹)*(1+s.im^2)
  have hM : 0 < M := by unfold M; positivity
  have hdiff : DifferentiableOn ℂ f (ball c (49/50)) :=
    fun w hw => (ha w (by linarith only [(hd w hw).1])).differentiableAt.differentiableWithinAt
  have hdom (w : ℂ) (hw : w ∈ ball c (49/50)) :
      ‖f w‖ ≤ Real.exp M * ‖f c‖ := by
    have hy := (abs_im_le_norm (w-c)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [sub_im,hi] at hy
    have hsq : (w.im-s.im)^2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
      rw [sq_abs] at h
      linarith
    have hq : 1+w.im^2 ≤ 3*(1+s.im^2) := by
      nlinarith [sq_nonneg (w.im-2*s.im),sq_nonneg s.im]
    have hbase : 1 ≤ Real.exp b⁻¹ * ‖f c‖ := by
      have h₀ : b⁻¹ ≤ Real.exp b⁻¹ := by linarith [Real.add_one_le_exp b⁻¹]
      exact (inv_mul_cancel₀ hb.ne').symm.le.trans
        (mul_le_mul h₀ (hf s.im) hb.le (Real.exp_pos _).le)
    have he : C*(1+w.im^2)+b⁻¹ ≤ M := by
      unfold M
      linarith only [mul_le_mul_of_nonneg_left hq hC,
        mul_nonneg (inv_nonneg.mpr hb.le) (sq_nonneg s.im)]
    refine (hg w (by linarith only [(hd w hw).1]) (hd w hw).2).trans ?_
    calc
      _ ≤ Real.exp (C*(1+w.im^2)) * (Real.exp b⁻¹ * ‖f c‖) :=
        le_mul_of_one_le_right (Real.exp_pos _).le hbase
      _ ≤ _ := by
        rw [← mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _)
  rw [mul_assoc]
  exact disk_log hdiff (fun w hw => hn w (hd w hw).1) hM hdom hdist

theorem character_strip {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)
    {f : ℂ → ℂ} (ha : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s)
    (he : Matches ψ f) (hn : ∀ s : ℂ, 1/2 < s.re → f s ≠ 0)
    (hc : CenterLower f) : HasStrip (logDeriv f) :=
  log_strip (growth ψ ha he) ha hn hc

end Goldbach.Cubic.HeckeGrowth

open Filter
open scoped Classical Topology

namespace Goldbach.Cubic.HeckeGrowth
variable {K : Type*} [Field K] [NumberField K]

/-- On Re s = 3/2, multiply the estimates 1+Nv^(-3/2) ≤ exp(Nv^(-3/2)).
This uses the public isL_proof and the absolutely convergent majorant
FinPlace.summable_absNorm. It needs no logarithm of the Euler product. -/
theorem center_lower (ψ : Hecke K) {f : ℂ → ℂ} (he : Matches ψ f) :
    CenterLower f := by
  let a : FinPlace K → ℝ := fun v => (v.asIdeal.absNorm : ℝ) ^ (-(3/2:ℝ))
  have hs : Summable a := FinPlace.summable_absNorm K (by norm_num : (1:ℝ) < 3/2)
  let M := Real.exp (∑' v, a v)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨(1/2:ℝ) * M⁻¹, by positivity, ?_⟩
  intro t
  let z := axis t
  have hr : z.re = 3/2 := by norm_num [z,axis,Complex.div_ofNat_re]
  have hz : 1 < z.re := by linarith
  have hne := ψ.L_ne_proof ∅ z hz
  have hp : HasProd (fun v => (ψ.eulerDen v z)⁻¹) (ψ.L ∅ z) := by
    simpa using (ψ.isL_proof ∅).euler z hz
  have hlim : Tendsto (fun I : Finset (FinPlace K) => ∏ v ∈ I, ψ.eulerDen v z)
      atTop (𝓝 (ψ.L ∅ z)⁻¹) := by
    change Tendsto (fun I : Finset (FinPlace K) => ∏ v ∈ I, (ψ.eulerDen v z)⁻¹)
      atTop (𝓝 (ψ.L ∅ z)) at hp
    simpa only [Finset.prod_inv_distrib, inv_inv] using hp.inv₀ hne
  have hpoint (v : FinPlace K) : ‖ψ.eulerDen v z‖ ≤ Real.exp (a v) := by
    have hu := ψ.norm_euler_term_le v z
    rw [hr] at hu
    unfold Hecke.eulerDen
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    exact (add_le_add le_rfl hu).trans (by
      rw [add_comm]
      exact Real.add_one_le_exp (a v))
  have hbound : ‖(ψ.L ∅ z)⁻¹‖ ≤ M := by
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun I => ?_)
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun v _ => hpoint v)).trans ?_
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hs.sum_le_tsum I (fun v _ => by unfold a; positivity))
  have hL : M⁻¹ ≤ ‖ψ.L ∅ z‖ := by
    rw [norm_inv] at hbound
    have h := one_div_le_one_div_of_le (inv_pos.mpr (norm_pos_iff.mpr hne)) hbound
    simpa only [one_div,inv_inv] using h
  have hfac : 1/2 ≤ ‖pole ψ z‖ := by
    unfold pole
    split
    · have hu := re_le_norm (z-1)
      rw [sub_re,one_re,hr] at hu
      linarith
    · rw [norm_one]
      norm_num
  change _ ≤ ‖f z‖
  rw [he z hz,norm_mul]
  exact mul_le_mul hfac hL (by positivity) (norm_nonneg _)

/-- The arguments are the three characterwise conclusions supplied by
HeckeFamily.frobExpansion. No independent centre hypothesis is needed. -/
theorem strip (ψ : Hecke K) {f : ℂ → ℂ}
    (ha : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s)
    (he : ∀ s : ℂ, 1 < s.re → f s = (if ψ = 1 then s-1 else 1) * ψ.L ∅ s)
    (hn : ∀ s : ℂ, 1/2 < s.re → f s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 3/5 ≤ s.re → s.re ≤ 2 →
      DifferentiableAt ℂ (logDeriv f) s ∧ ‖logDeriv f s‖ ≤ C*(1+s.im^2) :=
  character_strip ψ ha he hn (center_lower ψ he)

end Goldbach.Cubic.HeckeGrowth

namespace Goldbach.Cubic.HeckeGrowth

/-- Arbitrary finite complex linear combinations, with the same abscissas
as the one-character bound. Use HasStrip.neg for the opposite convention. -/
theorem HasStrip.weighted {ι : Type*} [Fintype ι]
    (c : ι → ℂ) {f : ι → ℂ → ℂ} (h : ∀ i, HasStrip (f i)) :
    HasStrip (fun z => ∑ i, c i * f i z) := by
  unfold HasStrip at h
  choose C hc hb using h
  refine ⟨∑ i, ‖c i‖ * C i, Finset.sum_nonneg
    (fun i _ => mul_nonneg (norm_nonneg _) (hc i)), ?_⟩
  intro s hl hu
  constructor
  · apply DifferentiableAt.fun_sum
    intro i _
    exact (hb i s hl hu).1.const_mul (c i)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb i s hl hu).2 (norm_nonneg _)

/-- Bundle the three characterwise hypotheses and collect the weighted
negative logarithmic derivative required after removing the pole. -/
theorem family_strip {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    (χ : ι → Hecke K) (c : ι → ℂ) (Z : ι → ℂ → ℂ)
    (hZ : ∀ i, (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ (Z i) s) ∧
      (∀ s : ℂ, 1 < s.re → Z i s = (if χ i = 1 then s-1 else 1) * (χ i).L ∅ s) ∧
      (∀ s : ℂ, 1/2 < s.re → Z i s ≠ 0)) :
    HasStrip (fun s => -(∑ i, c i * logDeriv (Z i) s)) :=
  (HasStrip.weighted c (f := fun i => logDeriv (Z i))
    (fun i => strip (χ i) (hZ i).1 (hZ i).2.1 (hZ i).2.2)).neg

end Goldbach.Cubic.HeckeGrowth
end
end FileHeckeLog

section FileQuotientLattice
/-!
# 有限格上的整商与乘积关系

本次独立证明。只用非零的右半平面值做消去，不要求每个原函数预先延拓。
先从相邻极大元的四项式推出上升边，再把一般四项式的两端各提升一次。
-/

namespace Goldbach.Quotient

/-- B 在原半平面为 A 乘一个整函数。 -/
def EntireDivides (A B : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * A s = B s

variable {A B C : ℂ → ℂ}

/-- 同一函数之间可取常数一。 -/
theorem EntireDivides.refl (A : ℂ → ℂ) : EntireDivides A A :=
  ⟨fun _ => 1, differentiable_const _, fun _ _ => one_mul _⟩

/-- 沿塔合并两个整商。 -/
theorem EntireDivides.trans (h : EntireDivides A B) (k : EntireDivides B C) :
    EntireDivides A C := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨g * f, hg.mul hf, fun s hs => by rw [Pi.mul_apply, mul_assoc, ef s hs, eg s hs]⟩

/-- 同乘一个因子不改变已构造的整商。 -/
theorem EntireDivides.mulRight (h : EntireDivides A B) (D : ℂ → ℂ) :
    EntireDivides (A * D) (B * D) := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨f, hf, fun s hs => by rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, ef s hs]⟩

variable {L : Type*} [Lattice L] (F : L → ℂ → ℂ)

/-- 两个格元的四项乘积关系。 -/
def Square (a b : L) : Prop :=
  EntireDivides (F a * F b) (F (a ⊔ b) * F (a ⊓ b))

/-- 四项关系关于两个输入对称。 -/
private theorem flipSquare {a b : L} (h : Square F a b) : Square F b a := by
  unfold Square at *
  rwa [mul_comm (F b), sup_comm, inf_comm]

/-- 在 t 处，所有进入 t 的商和所有并为 t 的四项关系都成立。 -/
private def GoodAt (t : L) : Prop :=
  (∀ a, a ≤ t → EntireDivides (F a) (F t)) ∧
  (∀ a b, a ⊔ b = t → Square F a b)

/-- 把 a 提至 p 后，利用 p 内的较小四项式和上升边降回 a。 -/
private theorem lowerSquare (hne : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    {a b p : L} (hap : a ≤ p) (he : a ⊔ b = p ⊔ b)
    (ih : ∀ z, z ≤ p → GoodAt F z) (htop : Square F p b) : Square F a b := by
  have hl : a ⊔ (p ⊓ b) ≤ p := sup_le hap inf_le_left
  have hsmall := (ih _ hl).2 a (p ⊓ b) rfl
  unfold Square at hsmall
  rw [← inf_assoc, inf_eq_left.mpr hap] at hsmall
  have hstep := (ih p le_rfl).1 _ hl
  obtain ⟨f, hf, ef⟩ := hsmall.trans (hstep.mulRight (F (a ⊓ b)))
  obtain ⟨g, hg, eg⟩ := htop
  unfold Square
  rw [he]
  refine ⟨g * f, hg.mul hf, fun s hs => ?_⟩
  -- 中间的 F(p⊓b) 在此处非零，无需对它取整函数倒数。
  apply mul_right_cancel₀ (hne (p ⊓ b) s hs)
  have e₁ := ef s hs
  have e₂ := eg s hs
  simp only [Pi.mul_apply] at e₁ e₂ ⊢
  linear_combination g s * F b s * e₁ + F (a ⊓ b) s * e₂

variable [Finite L]

/-- 在有限格中把真下元延长至一个极大真下元。 -/
private theorem extendToCover {a t : L} (h : a < t) : ∃ p, a ≤ p ∧ p ⋖ t := by
  obtain ⟨p, ⟨hp, hpt⟩, hm⟩ :=
    (Set.toFinite {x | a ≤ x ∧ x < t}).exists_maximal ⟨a, le_rfl, h⟩
  exact ⟨p, hp, hpt, fun x hpx hxt => hpx.not_ge (hm ⟨hp.trans hpx.le, hxt⟩ hpx.le)⟩

omit [Finite L] in
/-- 两个不同的极大真下元必生成顶元。 -/
private theorem join_of_covers {p q t : L} (hp : p ⋖ t) (hq : q ⋖ t) (hn : p ≠ q) :
    p ⊔ q = t := by
  rcases hp.eq_or_eq (le_sup_left : p ≤ p ⊔ q) (sup_le hp.le hq.le) with h | h
  · have hqp := sup_eq_left.mp h
    exact ((hq.eq_or_eq hqp hp.le).elim hn hp.ne).elim
  · exact h

/-- 若有两个极大真下元，四项关系和下层的商即给出上层的商。
若只有一个极大真下元，则只需单独提供这一条边。 -/
private theorem incoming (hne : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hedge : ∀ p t, p < t → (∀ z, z < t → z ≤ p) → EntireDivides (F p) (F t))
    (hpair : ∀ p q t, p ⋖ t → q ⋖ t → p ≠ q → Square F p q)
    {t : L} (ih : ∀ z, z < t → GoodAt F z) (a : L) (ha : a ≤ t) :
    EntireDivides (F a) (F t) := by
  rcases ha.eq_or_lt with rfl | h
  · exact EntireDivides.refl _
  obtain ⟨p, hap, hp⟩ := extendToCover h
  refine ((ih _ hp.lt).1 a hap).trans ?_
  by_cases hall : ∀ z, z < t → z ≤ p
  · exact hedge p t hp.lt hall
  obtain ⟨z, hz⟩ := not_forall.mp hall
  obtain ⟨hzt, hzp⟩ := not_imp.mp hz
  obtain ⟨q, hzq, hq⟩ := extendToCover hzt
  have hn : p ≠ q := fun e => hzp (hzq.trans_eq e.symm)
  have htop := hpair p q t hp hq hn
  unfold Square at htop
  rw [join_of_covers hp hq hn] at htop
  obtain ⟨g, hg, eg⟩ := htop
  obtain ⟨f, hf, ef⟩ := (ih q hq.lt).1 (p ⊓ q) inf_le_right
  refine ⟨g * f, hg.mul hf, fun s hs => ?_⟩
  apply mul_right_cancel₀ (hne (p ⊓ q) s hs)
  have e := eg s hs
  simp only [Pi.mul_apply] at e ⊢
  linear_combination g s * F p s * ef s hs + e

/-- 只检查最大真下元的上升边和不同极大真下元的四项式，恢复全部关系。 -/
theorem local_to_global (hne : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hedge : ∀ p t, p < t → (∀ z, z < t → z ≤ p) → EntireDivides (F p) (F t))
    (hpair : ∀ p q t, p ⋖ t → q ⋖ t → p ≠ q → Square F p q) :
    (∀ a t, a ≤ t → EntireDivides (F a) (F t)) ∧ (∀ a b, Square F a b) := by
  have hall : ∀ y, GoodAt F y := by
    intro y
    by_contra hy
    obtain ⟨t, ht, hmin⟩ := (Set.toFinite {z | ¬ GoodAt F z}).exists_minimal ⟨y, hy⟩
    have ih (z) (hz : z < t) : GoodAt F z := by
      by_contra hn
      exact hz.not_ge (hmin hn hz.le)
    apply ht
    refine ⟨incoming F hne hedge hpair ih, ?_⟩
    intro a b hab
    have ha : a ≤ t := le_sup_left.trans_eq hab
    have hb : b ≤ t := le_sup_right.trans_eq hab
    rcases ha.eq_or_lt with h | ha
    · have hba : b ≤ a := hb.trans_eq h.symm
      unfold Square
      rw [sup_eq_left.mpr hba, inf_eq_right.mpr hba]
      exact EntireDivides.refl _
    rcases hb.eq_or_lt with h | hb
    · have hab' : a ≤ b := ha.le.trans_eq h.symm
      unfold Square
      rw [sup_eq_right.mpr hab', inf_eq_left.mpr hab', mul_comm (F a)]
      exact EntireDivides.refl _
    obtain ⟨p, hap, hp⟩ := extendToCover ha
    obtain ⟨q, hbq, hq⟩ := extendToCover hb
    have hpb : p ⊔ b = t :=
      le_antisymm (sup_le hp.le hb.le) (hab.symm.trans_le (sup_le_sup_right hap b))
    have hn : p ≠ q := by
      rintro rfl
      exact hp.ne ((sup_eq_left.mpr hbq).symm.trans hpb)
    -- 先将 q 降至 b，再把 p 降至 a。两次降阶只用严格更小的格区间。
    apply lowerSquare F hne hap (hab.trans hpb.symm) (fun z hz => ih z (hz.trans_lt hp.lt))
    apply flipSquare
    refine lowerSquare F hne hbq ?_ (fun z hz => ih z (hz.trans_lt hq.lt))
      (flipSquare F (hpair p q t hp hq hn))
    rw [sup_comm b, hpb, join_of_covers hq hp hn.symm]
  exact ⟨fun a t h => (hall t).1 a h, fun a b => (hall _).2 a b rfl⟩

end Goldbach.Quotient
end FileQuotientLattice

section FileOrderCancellation
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 整函数有符号乘积的可去奇点
首个引理改写自 Alpöge、匿名合作者与 Claude 的 project-zeros 的 P.M30959.w725925，
参照 Andrew V. Sutherland 可读版。第二个引理专用于四个正则化的 ζ。
原路径、改动、许可见 PATH.md、NOTICE、LICENSE。本文件只依赖 Mathlib。
-/

namespace Goldbach.Compositum.Continuation

open Complex

/-- 若每项在右半平面非零且每一点的带符号总阶非负，则整数次幂的乘积有整延拓。 -/
theorem entireSignedProduct {ι : Type} [Fintype ι] (F : ι → ℂ → ℂ) (n : ι → ℤ)
    (hF : ∀ i, Differentiable ℂ (F i)) (hne : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0)
    (horder : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, (∀ i, F i s ≠ 0) → f s = ∏ i, F i s ^ n i := by
  classical
  -- 每项在 2 处非零。由恒等定理，其在任意点的解析阶均有限。
  have hA : ∀ i, AnalyticOnNhd ℂ (F i) Set.univ := fun i z _ => (hF i).analyticAt z
  have hfin : ∀ i z, analyticOrderAt (F i) z ≠ ⊤ := by
    intro i z htop
    have h0 : Set.EqOn (F i) 0 Set.univ :=
      (hA i).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
        (analyticOrderAt_eq_top.mp htop)
    exact hne i 2 (by norm_num) (h0 (Set.mem_univ _))
  -- 整指数允许为负。先在亚纯函数中形成有限乘积，再逐点取正规形。
  have hmi : ∀ i z, MeromorphicAt (fun x => F i x ^ n i) z := fun i z =>
    ((hA i z trivial).meromorphicAt).zpow (n i)
  set g : ℂ → ℂ := fun x => ∏ i, F i x ^ n i with hg
  have hgm : MeromorphicOn g Set.univ := fun z _ => MeromorphicAt.fun_prod (fun i _ => hmi i z)
  refine ⟨toMeromorphicNFOn g Set.univ, ?_, ?_⟩
  · intro z
    have hNF := meromorphicNFOn_toMeromorphicNFOn g Set.univ (Set.mem_univ z)
    -- 正规化只改变孤立点的取值，在去心邻域上相等保证亚纯阶不变。
    have heq : meromorphicOrderAt (toMeromorphicNFOn g Set.univ) z = meromorphicOrderAt g z :=
      meromorphicOrderAt_congr (hgm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z))
    -- 将每个幂的亚纯阶写为整数指数与有限解析阶之积。
    have hterm : ∀ i, meromorphicOrderAt (fun x => F i x ^ n i) z =
        ((n i * (analyticOrderNatAt (F i) z : ℤ) : ℤ) : WithTop ℤ) := by
      intro i
      change meromorphicOrderAt (F i ^ n i) z = _
      rw [meromorphicOrderAt_zpow (hA i z trivial).meromorphicAt,
        (hA i z trivial).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hfin i z)]
      simp
    -- 把各项阶相加。总阶非负时，正规形在该点解析。
    have hnn : 0 ≤ meromorphicOrderAt g z := by
      rw [hg, meromorphicOrderAt_fun_prod (fun i _ => hmi i z)]
      simp_rw [hterm]
      rw [← WithTop.coe_sum]
      exact_mod_cast horder z
    rw [← heq] at hnn
    exact (hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp hnn).differentiableAt
  -- 各因子非零处原乘积本来就解析，正规化保持原值。
  · intro s hs
    have hprod : AnalyticAt ℂ (∏ i ∈ Finset.univ, F i ^ n i) s :=
      Finset.analyticAt_prod _ (fun i _ => (hA i s trivial).zpow (hs i))
    have han : AnalyticAt ℂ g s := by
      convert hprod using 1
      ext x
      simp [hg, Finset.prod_apply]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hgm (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr han.meromorphicNFAt]

/-- 依次取合成域、交域、第一域、第二域的正则化 ζ。
四项零阶不等式足以消去所有可能的极点，结论只在原收敛域指定乘积值。 -/
theorem entireFourFactorQuotient (A B C D : ℂ → ℂ)
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hc : Differentiable ℂ C) (hd : Differentiable ℂ D)
    (hne : ∀ s : ℂ, 1 < s.re → A s ≠ 0 ∧ B s ≠ 0 ∧ C s ≠ 0 ∧ D s ≠ 0)
    (horder : ∀ z : ℂ, analyticOrderNatAt C z + analyticOrderNatAt D z ≤
      analyticOrderNatAt A z + analyticOrderNatAt B z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (C s * D s) = A s * B s := by
  -- 本题只需四个平凡特征的诱导，符号由交、并的方向决定。
  let F : Fin 4 → ℂ → ℂ := ![A, B, C, D]
  let n : Fin 4 → ℤ := ![1, 1, -1, -1]
  have hF : ∀ i, Differentiable ℂ (F i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hnonzero : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := by
    intro i s hs
    obtain ⟨hA, hB, hC, hD⟩ := hne s hs
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  -- 把自然数的两项和比较改写成带符号的整数和。
  have hsum : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    have hz := horder z
    simp [F, n, Fin.sum_univ_succ] <;> omega
  obtain ⟨g, hg, heq⟩ := entireSignedProduct F n hF hnonzero hsum
  -- 只在各项非零的右半平面清分母，零点处的延拓由前一引理给出。
  refine ⟨g, hg, fun s hs => ?_⟩
  obtain ⟨_, _, hC, hD⟩ := hne s hs
  rw [heq s (fun i => hnonzero i s hs)]
  simp [F, n, Fin.prod_univ_succ] <;> field_simp <;> ring

end Goldbach.Compositum.Continuation
end FileOrderCancellation

section FileEulerBridge
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 由惯性不变量构造局部因子，并确定右半平面的乘积
改写自 Alpöge、匿名合作者与 Claude 的 project-zeros，参照 Andrew V. Sutherland 可读版。
原件 P.M30947.w499763 与 P.M13345.w621281。本版复用 C3 的素理想和 Frobenius 存在性，
把整延拓单独列为等价条件。版权、原名和修改记录见 NOTICE、LICENSE、PATH.md。
-/

namespace Goldbach.Compositum.Continuation

open IsDedekindDomain NumberField ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory
open scoped Pointwise

variable {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- 每个有限素位均有合法的行列式因子。分歧时在惯性不变子空间上取行列式。 -/
theorem existsEulerFactorAt (ρ : Representation ℂ Gal(L/K) V)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ P : ℂ → ℂ, IsEulerFactor ρ v P := by
  -- C3 中 idealGal 的一次幂已经给出上方素理想及 Frobenius 提升。
  obtain ⟨⟨Q, σ⟩, hQ, hcomap, hpow⟩ :=
    InfinitePlaceIsDedekindDomainTheory.haveIIsInvariant (L := L) v 1
  have hF : IsFrobeniusAt v σ Q := by
    intro x
    simpa only [pow_one] using hpow x
  -- Frobenius 保持 Q。由有限阶可知其逆也保持 Q。
  have hback : ∀ y : 𝓞 L, y ∈ Q → σ⁻¹ • y ∈ Q := by
    have hiter : ∀ n : ℕ, ∀ y : 𝓞 L, y ∈ Q → (σ ^ n) • y ∈ Q := by
      intro n y hy
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', mul_smul]
        exact qMembership_8 hQ hF ih
    have hinv : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      have heq : σ ^ (orderOf σ - 1) * σ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
      calc
        _ = σ ^ (orderOf σ - 1) * σ * σ⁻¹ := by group
        _ = σ⁻¹ := by rw [heq, one_mul]
    rw [← hinv]
    exact hiter _
  -- 对惯性元 g 共轭，先把同余作用在 σy，再用上面的逆向稳定性。
  have hconj : ∀ g ∈ Q.inertia Gal(L/K), σ⁻¹ * g * σ ∈ Q.inertia Gal(L/K) := by
    intro g hg
    rw [Ideal.mem_inertia] at hg ⊢
    intro y
    simpa [smul_sub, mul_smul] using hback _ (hg (σ • y))
  -- gσ = σ(σ⁻¹gσ)，所以 ρσ 将惯性不变量映入自身。
  have hmaps : ∀ x ∈ inertiaInvariants ρ Q, ρ σ x ∈ inertiaInvariants ρ Q := by
    intro x hx
    rw [inertiaInvariants, Representation.mem_invariants] at hx ⊢
    intro g
    have hfix : ρ (σ⁻¹ * g * σ) x = x := hx ⟨_, hconj g g.2⟩
    change ρ g (ρ σ x) = ρ σ x
    calc
      _ = ρ ((g : Gal(L/K)) * σ) x := by rw [map_mul]; rfl
      _ = ρ (σ * (σ⁻¹ * g * σ)) x := by rw [← mul_assoc σ, mul_inv_cancel_left]
      _ = ρ σ (ρ (σ⁻¹ * g * σ) x) := by rw [map_mul]; rfl
      _ = ρ σ x := by rw [hfix]
  -- 限制线性算子后直接交付行列式与定义要求的见证。
  let A : Module.End ℂ (inertiaInvariants ρ Q) := (ρ σ).restrict hmaps
  exact ⟨fun z => LinearMap.det (1 - z • A), Q, hQ, hcomap, σ, hF, A,
    fun _ => rfl, fun _ => rfl⟩

/-- C3 的对数级数先取指数。这里只在实部大于一处使用这个函数。 -/
noncomputable def eulerValue (ρ : Representation ℂ Gal(L/K) V) (s : ℂ) : ℂ :=
  Complex.exp (artinLSeries_6 (K := K) (L := L) (isCyclotomicExtensionGalEquivZMod ρ) s)

/-- 对任意候选函数，合法 Euler 因子族及其乘积极限等价于右半平面上的函数等式。
这同时给出存在性和与因子选择无关的唯一性，不要求候选函数预先全纯。 -/
theorem product_iff_agrees (ρ : Representation ℂ Gal(L/K) V) (g : ℂ → ℂ) :
    (∃ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (g s)) ↔
      ∀ s : ℂ, 1 < s.re → eulerValue ρ s = g s := by
  classical
  constructor
  · rintro ⟨P, hP, hprod⟩ s hs
    -- 同一族乘积的两个极限相等。
    exact (hasProdGtIdeal ρ P hP hs).unique (hprod s hs)
  · intro heq
    -- 逐位选因子，然后在 C3 已证的收敛域替换极限值。
    choose P hP using existsEulerFactorAt ρ
    refine ⟨P, hP, fun s hs => ?_⟩
    rw [← heq s hs]
    exact hasProdGtIdeal ρ P hP hs

end Goldbach.Compositum.Continuation
end FileEulerBridge

section FileCompositumReduction
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 合成域命题和指定表示整延拓的相互归约
以下两条定义逐字保留本工位官方 gap.statement。只证明等价，不声称已证任一端。
改写自 Alpöge、匿名合作者与 Claude 的 Statements/DedekindConjectureProvedE.lean，
参照 Andrew V. Sutherland 可读版和已合入 C1、C2、C3。修改与署名见 PATH.md、NOTICE、LICENSE。
-/

namespace Goldbach.Compositum.Continuation

/-- 官方母题，两个域均在有理数的代数闭包中。 -/
def compositumStatement : Prop := by
  classical
  exact
    ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
        [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
          ∀ s : ℂ, 1 < s.re →
            g s * (NumberField.dedekindZeta K s * NumberField.dedekindZeta M s) = NumberField.dedekindZeta ↥(K ⊔ M) s * NumberField.dedekindZeta ↥(K ⊓ M) s

/-- 官方 C4，保留指定特征标、不变量维数和全部局部条件。 -/
def continuationStatement : Prop := by
  classical
  exact
    ∀ {L V : Type} [Field L] [NumberField L] [IsGalois ℚ L]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (K M : IntermediateField ℚ L) (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V),
      let π : Subgroup (L ≃ₐ[ℚ] L) → (L ≃ₐ[ℚ] L) → ℂ := fun H σ =>
        (Nat.card H : ℂ)⁻¹ * Finset.sum (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ =>
          if τ⁻¹ * σ * τ ∈ H then (1 : ℂ) else 0)
      let euler : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → (ℂ → ℂ) → Prop := fun v P =>
        ∃ Q : Ideal (NumberField.RingOfIntegers L), Q.IsPrime ∧ Q.comap (algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers L)) = v.asIdeal ∧
          ∃ σ : L ≃ₐ[ℚ] L, (∀ x : NumberField.RingOfIntegers L, σ • x - x ^ Nat.card (NumberField.RingOfIntegers ℚ ⧸ v.asIdeal) ∈ Q) ∧
            let W := Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[ℚ] L)).subtype)
            ∃ A : Module.End ℂ W, (∀ x : W, (A x : V) = ρ σ x) ∧
              ∀ z : ℂ, P z = LinearMap.det (1 - z • A)
      (∀ σ,
        ρ.character σ = (π (K.fixingSubgroup ⊓ M.fixingSubgroup) σ +
          π (K.fixingSubgroup ⊔ M.fixingSubgroup) σ) -
          (π K.fixingSubgroup σ + π M.fixingSubgroup σ)) →
      Module.finrank ℂ ρ.invariants = 0 →
      ∃ (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ℂ → ℂ) (g : ℂ → ℂ),
        Differentiable ℂ g ∧
        (∀ v, euler v (P v)) ∧
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (g s))

open NumberField IntermediateField
open Conjectures.Goldbach
open ArtinLSeries.RestrictMapQTheory

/-- 在有限 Galois 环境中，任一子域的 ζ 在右半平面非零。 -/
theorem zeta_ne_zero_of_subfield {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L) {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  -- C3 已将 ζ 表成置换特征标的指数。
  rw [dedekindZetaEqExp_3 (M := L) K hs]
  exact Complex.exp_ne_zero _

set_option maxHeartbeats 2000000 in
/-- 比较两个原命题。正向只在右半平面消去非零因子，反向通过正规闭包下降。 -/
theorem compositum_iff_continuation : compositumStatement ↔ continuationStatement := by
  classical
  unfold compositumStatement continuationStatement
  constructor
  · intro hE L V _ _ _ _ _ _ K M ρ π euler hχ _hzero
    -- 把 L 嵌入固定的代数闭包，记录两域、合成域、交域的四个同构。
    let φ : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let eK := (K.equivMap φ).toRingEquiv
    let eM := (M.equivMap φ).toRingEquiv
    let eSup := (((K ⊔ M).equivMap φ).trans (equivOfEq (IntermediateField.map_sup K M φ))).toRingEquiv
    let eInf := (((K ⊓ M).equivMap φ).trans (equivOfEq (IntermediateField.map_inf K M φ))).toRingEquiv
    have := NumberField.of_ringEquiv _ _ eK
    have := NumberField.of_ringEquiv _ _ eM
    have := NumberField.of_ringEquiv _ _ eSup
    have := NumberField.of_ringEquiv _ _ eInf
    obtain ⟨g, hg, heq⟩ := hE (K.map φ) (M.map φ)
    -- 对指数本身先取无条件乘积，再由 C3 得右半平面恒等式。
    obtain ⟨P, hP, hprod⟩ := (product_iff_agrees ρ (eulerValue ρ)).2 (fun _ _ => rfl)
    have hidentity := AlreadZetaCompositumC3 K M ρ hχ P (eulerValue ρ) hP hprod
    refine ⟨P, g, hg, hP, fun s hs => ?_⟩
    have hmatch : eulerValue ρ s = g s := by
      apply mul_right_cancel₀ (mul_ne_zero (zeta_ne_zero_of_subfield K hs)
        (zeta_ne_zero_of_subfield M hs))
      rw [hidentity s hs, AlreadZetaCompositumC1 eK s, AlreadZetaCompositumC1 eM s,
        AlreadZetaCompositumC1 eSup s, AlreadZetaCompositumC1 eInf s]
      exact (heq s hs).symm
    rw [← hmatch]
    exact hprod s hs
  · intro hC4 K M _ _ _ _
    -- MIT 原件 w600904 的正规闭包步骤。一次选取即可同时容纳 K 与 M。
    let N : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
    have : FiniteDimensional ℚ ↥(K ⊔ M) := NumberField.to_finiteDimensional
    have : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
    have : NumberField N := ⟨⟩
    have : Normal ℚ N := normalClosure.normal ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
    have : IsGalois ℚ N := ⟨⟩
    have hN : K ⊔ M ≤ N := le_normalClosure _
    have hK : K ≤ N := le_sup_left.trans hN
    have hM : M ≤ N := le_sup_right.trans hN
    -- C2 提供表示及零不变量，C4 给出候选整函数，C3 核对乘积。
    obtain ⟨W, _, _, _, ρ, hχ, hzero⟩ := AlreadZetaCompositumC2
      (restrict hK).fixingSubgroup (restrict hM).fixingSubgroup
    obtain ⟨P, g, hg, hP, hprod⟩ := hC4 (restrict hK) (restrict hM) ρ hχ hzero
    have h := AlreadZetaCompositumC3 (restrict hK) (restrict hM) ρ hχ P g hP hprod
    refine ⟨g, hg, fun s hs => ?_⟩
    -- C1 逐项搬回，保持乘积方向和交、并次序。
    have hSup : lift (restrict hK ⊔ restrict hM) = K ⊔ M := by
      rw [lift_sup, lift_restrict, lift_restrict]
    have hInf : lift (restrict hK ⊓ restrict hM) = K ⊓ M := by
      rw [lift_inf, lift_restrict, lift_restrict]
    rw [AlreadZetaCompositumC1 (restrictAlgEquiv hK).toRingEquiv s,
      AlreadZetaCompositumC1 (restrictAlgEquiv hM).toRingEquiv s,
      ← AlreadZetaCompositumC1 ((liftAlgEquiv _).trans (equivOfEq hSup)).toRingEquiv s,
      ← AlreadZetaCompositumC1 ((liftAlgEquiv _).trans (equivOfEq hInf)).toRingEquiv s]
    exact h s hs

end Goldbach.Compositum.Continuation
end FileCompositumReduction

section FileZetaOrderBridge
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 四域零点重数比较与理想计数对数矩
本文件为本次独立归约。使用 C3 在收敛域的非零性和 OrderCancellation 中的四因子引理。
第一部分保留两个分析前提。第二部分独立地给出收敛域内的等价条件。
未声明母题或 C4 已证。来源和接口见 PATH.md。
-/

namespace Goldbach.Compositum.Continuation

open NumberField
open ArtinLSeries.GalIsDedekindDomainTheory

/-- Z 是在原收敛域与 (s−1)ζ 对应的整函数。 -/
def Regularizes (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  Differentiable ℂ Z ∧ ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s

/-- 右半平面上，C3 的平凡表示公式使每个正则化因子非零。 -/
theorem Regularizes.ne_zero {K : Type} [Field K] [NumberField K] {Z : ℂ → ℂ}
    (h : Regularizes K Z) {s : ℂ} (hs : 1 < s.re) : Z s ≠ 0 := by
  rw [h.2 s hs, ← expEqDedekindZeta (K := K) (L := K) hs]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
  rintro rfl
  simp at hs

/-- 固定两个域时，把四项带符号零阶比较化成母题的原乘积等式。
这里 A、B、C、D 分别对应并、交、K、M，所有解析前提均在参数中。 -/
theorem factorization_of_orders (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)]
    {A B C D : ℂ → ℂ} (ha : Regularizes ↥(K ⊔ M) A) (hb : Regularizes ↥(K ⊓ M) B)
    (hc : Regularizes K C) (hd : Regularizes M D)
    (horder : ∀ z : ℂ, analyticOrderNatAt C z + analyticOrderNatAt D z ≤
      analyticOrderNatAt A z + analyticOrderNatAt B z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  -- 四项所在的域不必相同，阶比较先在复函数层面完成。
  obtain ⟨g, hg, h⟩ := entireFourFactorQuotient A B C D ha.1 hb.1 hc.1 hd.1
    (fun _ hs => ⟨ha.ne_zero hs, hb.ne_zero hs, hc.ne_zero hs, hd.ne_zero hs⟩) horder
  refine ⟨g, hg, fun s hs => ?_⟩
  -- 两边各出现两次 s−1，在原收敛域中同时约去。
  have heq := h s hs
  rw [ha.2 s hs, hb.2 s hs, hc.2 s hs, hd.2 s hs] at heq
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  linear_combination heq


/-! ## 只用收敛域内理想计数的等价条件

在 s = 2 取带符号的对数矩。两组矩的二项卷积给出乘积的各阶导数。
分母的零次矩非零，故逐次比较系数可以唯一确定商的矩。
最后只需估计这一列数，不用预设四个正则化函数的存在。
-/

open Filter Topology

/-- 以各阶导数（未除阶乘）为系数时，乘积法则对应的二项卷积。 -/
noncomputable def binomialProduct (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * a i * b (n - i)

/-- 右因子常数项非零，故由乘积方程可按次数递推确定左因子。 -/
theorem binomialProduct_cancel {a b d : ℕ → ℂ} (hd : d 0 ≠ 0)
    (h : binomialProduct a d = binomialProduct b d) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have heq := congrFun h n
    unfold binomialProduct at heq
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      Nat.cast_one, one_mul, one_mul] at heq
    have hprev : (∑ i ∈ Finset.range n, (n.choose i : ℂ) * a i * d (n - i)) =
        ∑ i ∈ Finset.range n, (n.choose i : ℂ) * b i * d (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih i (Finset.mem_range.mp hi)]
    rw [hprev] at heq
    exact mul_right_cancel₀ hd (add_left_cancel heq)

/-- 从两列矩递推计算商的矩。第 n 步只用到先前的 n 项。 -/
noncomputable def divideMoments (N D : ℕ → ℂ) (n : ℕ) : ℂ :=
  (N n - ∑ i : Fin n, (n.choose i : ℂ) * divideMoments N D i * D (n - i)) / D 0

theorem divideMoments_step (N D : ℕ → ℂ) (n : ℕ) :
    divideMoments N D n =
      (N n - ∑ i ∈ Finset.range n, (n.choose i : ℂ) * divideMoments N D i * D (n - i)) /
        D 0 := by
  rw [divideMoments, ← Fin.sum_univ_eq_sum_range]

theorem divideMoments_spec (N D : ℕ → ℂ) (hd : D 0 ≠ 0) :
    binomialProduct (divideMoments N D) D = N := by
  funext n
  rw [binomialProduct, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self, divideMoments_step N D n,
    div_mul_cancel₀ _ hd, add_comm, sub_add_cancel]

/-- 商的导数序列须满足的绝对收敛条件。 -/
def EntireMomentBound (b : ℕ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → Summable fun n : ℕ => ‖(n.factorial : ℂ)⁻¹‖ * (r ^ n * ‖b n‖)

private noncomputable def atTwo (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 2

private lemma atTwo_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 2) (hg : AnalyticAt ℂ g 2) :
    atTwo (f * g) = binomialProduct (atTwo f) (atTwo g) := by
  funext n
  exact iteratedDeriv_mul (n := n) hf.contDiffAt hg.contDiffAt

private lemma two_mem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
  change (1 : ℝ) < (2 : ℂ).re
  norm_num

private lemma right_nhds : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds two_mem

/-- 整性等价于一个内点的泰勒级数对任意半径绝对收敛。
反向先在以 2 为中心 的小圆盘上比对，再用解析唯一性覆盖右半平面。 -/
private theorem extension_iff_bound {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {s : ℂ | 1 < s.re}) :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = f s) ↔
      EntireMomentBound (atTwo f) := by
  constructor
  · rintro ⟨g, hg, heq⟩ r hr
    have hlocal : g =ᶠ[𝓝 (2 : ℂ)] f := by
      filter_upwards [right_nhds] with z hz
      exact heq z hz
    have hj : atTwo g = atTwo f := funext fun n => hlocal.iteratedDeriv_eq n
    rw [← hj]
    have h := (Complex.hasSum_taylorSeries_of_entire hg 2 ((r : ℂ) + 2)).summable
    simpa only [atTwo, add_sub_cancel_right, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr] using summable_norm_iff.mpr h
  · intro hb
    let p (n : ℕ) (s : ℂ) := (n.factorial : ℂ)⁻¹ • (s - 2) ^ n • atTwo f n
    let g : ℂ → ℂ := fun s => ∑' n, p n s
    have hg : Differentiable ℂ g := by
      intro z
      obtain ⟨r, hr⟩ := exists_gt ‖z - 2‖
      have hp : ∀ n, DifferentiableOn ℂ (p n) (Metric.ball 2 r) := by
        intro n
        simp only [p, smul_eq_mul]
        fun_prop
      have hsum := Complex.differentiableOn_tsum_of_summable_norm
        (hb r ((norm_nonneg _).trans_lt hr)) hp Metric.isOpen_ball (by
          intro n w hw
          have hw' : ‖w - 2‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          simp only [p, smul_eq_mul, norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw'.le n)
              (norm_nonneg _)) (norm_nonneg _))
      exact hsum.differentiableAt (Metric.isOpen_ball.mem_nhds
        (show z ∈ Metric.ball (2 : ℂ) r by simpa [Metric.mem_ball, dist_eq_norm] using hr))
    have hlocal : g =ᶠ[𝓝 (2 : ℂ)] f := by
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp right_nhds
      filter_upwards [Metric.ball_mem_nhds (2 : ℂ) hδ] with z hz
      exact (Complex.hasSum_taylorSeries_on_ball (hf.differentiableOn.mono hsub) hz).tsum_eq
    have hga : AnalyticOnNhd ℂ g {s : ℂ | 1 < s.re} := fun z _ => hg.analyticAt z
    exact ⟨g, hg, fun _ hs => hga.eqOn_of_preconnected_of_eventuallyEq hf
      (convex_halfSpace_re_gt 1).isPreconnected two_mem hlocal hs⟩

/-- 在右半平面解析且分母无零时，商的延拓只取决于二项卷积方程解的增长。 -/
private theorem quotient_iff_bound {N D : ℂ → ℂ}
    (hN : AnalyticOnNhd ℂ N {s : ℂ | 1 < s.re})
    (hD : AnalyticOnNhd ℂ D {s : ℂ | 1 < s.re})
    (hne : ∀ s : ℂ, 1 < s.re → D s ≠ 0) :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * D s = N s) ↔
      EntireMomentBound (divideMoments (atTwo N) (atTwo D)) := by
  have hq : AnalyticOnNhd ℂ (N / D) {s : ℂ | 1 < s.re} :=
    fun z hz => (hN z hz).div (hD z hz) (hne z hz)
  have heq : (N / D) * D =ᶠ[𝓝 (2 : ℂ)] N := by
    filter_upwards [right_nhds] with z hz
    exact div_mul_cancel₀ (N z) (hne z hz)
  have hconv : binomialProduct (atTwo (N / D)) (atTwo D) = atTwo N := by
    rw [← atTwo_mul (hq _ two_mem) (hD _ two_mem)]
    exact funext fun n => heq.iteratedDeriv_eq n
  have h0 : atTwo D 0 ≠ 0 := by simpa [atTwo] using hne 2 two_mem
  have hcoeff := binomialProduct_cancel h0
    ((divideMoments_spec (atTwo N) (atTwo D) h0).trans hconv.symm)
  rw [hcoeff, ← extension_iff_bound hq]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, fun s hs => (eq_div_iff (hne s hs)).mpr (h s hs)⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, fun s hs => (eq_div_iff (hne s hs)).mp (h s hs)⟩

/-- 按绝对范数计数的理想系数。LSeries 约定忽略指标 0。 -/
noncomputable def idealCounts (K : Type) [Field K] [NumberField K] (m : ℕ) : ℂ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m}

/-- 第 n 个带符号对数矩，权为 (−log m)^n / m²。 -/
noncomputable def idealMoments (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * LSeries (LSeries.logMul^[n] (idealCounts K)) 2

private lemma in_abs_halfplane (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) : LSeries.abscissaOfAbsConv (idealCounts K) < s.re := by
  have h : LSeries.abscissaOfAbsConv (idealCounts K) ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy =>
      ZeroFreeHalfPlane.lSeriesSummableIdentity_2 K (s := (y : ℂ)) (by simpa using hy))
  exact lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr hs)

/-- 每一个矩所用的级数在 2 处都绝对收敛。 -/
theorem idealMoments_summable (K : Type) [Field K] [NumberField K] (n : ℕ) :
    LSeriesSummable (LSeries.logMul^[n] (idealCounts K)) 2 := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [LSeries.abscissaOfAbsConv_logPowMul]
  exact in_abs_halfplane K (s := 2) two_mem

private lemma zeta_analytic (K : Type) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (dedekindZeta K) {s : ℂ | 1 < s.re} :=
  fun z hz => LSeries_analyticOnNhd (idealCounts K) z (in_abs_halfplane K hz)

private lemma zeta_moments (K : Type) [Field K] [NumberField K] :
    atTwo (dedekindZeta K) = idealMoments K :=
  funext fun n => LSeries_iteratedDeriv n (in_abs_halfplane K (s := 2) two_mem)

/-- 只涉及四列绝对收敛的 Dirichlet 和及其二项卷积，不要求给出任何整函数。 -/
def MomentCondition (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] : Prop :=
  EntireMomentBound (divideMoments
    (binomialProduct (idealMoments ↥(K ⊔ M)) (idealMoments ↥(K ⊓ M)))
    (binomialProduct (idealMoments K) (idealMoments M)))

/-- 固定一对域时，所求整商存在当且仅当唯一的商矩序列满足全部半径的界。 -/
theorem factorization_iff_moments (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) ↔ MomentCondition K M := by
  have hne (F : Type) [Field F] [NumberField F] (s : ℂ) (hs : 1 < s.re) :
      dedekindZeta F s ≠ 0 := by
    rw [← expEqDedekindZeta (K := F) (L := F) hs]
    exact Complex.exp_ne_zero _
  have h := quotient_iff_bound
    (N := dedekindZeta ↥(K ⊔ M) * dedekindZeta ↥(K ⊓ M))
    (D := dedekindZeta K * dedekindZeta M)
    ((zeta_analytic ↥(K ⊔ M)).mul (zeta_analytic ↥(K ⊓ M)))
    ((zeta_analytic K).mul (zeta_analytic M))
    (fun s hs => mul_ne_zero (hne K s hs) (hne M s hs))
  rw [atTwo_mul (zeta_analytic K _ two_mem) (zeta_analytic M _ two_mem),
    atTwo_mul (zeta_analytic ↥(K ⊔ M) _ two_mem) (zeta_analytic ↥(K ⊓ M) _ two_mem),
    zeta_moments K, zeta_moments M, zeta_moments ↥(K ⊔ M), zeta_moments ↥(K ⊓ M)] at h
  exact h

/-- 母题原量词下的等价归约。未证明商矩的增长条件。 -/
theorem compositum_iff_moments : compositumStatement ↔
    ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
      [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)], MomentCondition K M := by
  unfold compositumStatement
  constructor
  · intro h K M _ _ _ _
    exact (factorization_iff_moments K M).mp (h K M)
  · intro h K M _ _ _ _
    exact (factorization_iff_moments K M).mpr (h K M)

end Goldbach.Compositum.Continuation
end FileZetaOrderBridge

section FileQuotientOrders
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 消去公共正则化因子与可去奇点的充要判别

复用 OrderCancellation 中由 Alpöge、匿名合作者与 Claude 的原件整理出的
四因子充分性。反向由整函数恒等定理和乘积零阶直接证明。
源文件及修改说明见 zeros/QPORT.md。
-/

namespace Goldbach.Quotient

open NumberField Filter Topology
open Goldbach.Compositum.Continuation

variable {A B C D : ℂ → ℂ}

/-- 两个整函数在 Re(s)>1 上相等，就在全平面上相等。 -/
theorem entire_ext (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h : ∀ s : ℂ, 1 < s.re → A s = B s) : A = B := by
  have hA : AnalyticOnNhd ℂ A Set.univ := fun z _ => ha.analyticAt z
  have hB : AnalyticOnNhd ℂ B Set.univ := fun z _ => hb.analyticAt z
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have htwo : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    change (1 : ℝ) < (2 : ℂ).re
    norm_num
  apply hA.eq_of_eventuallyEq hB (z₀ := 2)
  filter_upwards [hopen.mem_nhds htwo] with s hs
  exact h s hs

/-- 在 2 处非零的整函数处处具有有限解析阶。 -/
theorem finite_order (ha : Differentiable ℂ A) (h : A 2 ≠ 0) (z : ℂ) :
    analyticOrderAt A z ≠ ⊤ := by
  intro htop
  have hA : AnalyticOnNhd ℂ A Set.univ := fun w _ => ha.analyticAt w
  have hzero := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) (analyticOrderAt_eq_top.mp htop)
  exact h (hzero (Set.mem_univ _))

/-- 乘积恒等式使左边第一个因子的零阶不超过右侧总阶。 -/
theorem EntireDivides.order_le (h : EntireDivides A B)
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B) (h₂ : B 2 ≠ 0) (z : ℂ) :
    analyticOrderNatAt A z ≤ analyticOrderNatAt B z := by
  obtain ⟨g, hg, he⟩ := h
  have heq : g * A = B := entire_ext (hg.mul ha) hb he
  rw [← heq, Pi.mul_apply, mul_ne_zero_iff] at h₂
  rw [← heq, analyticOrderNatAt_mul (hg.analyticAt z) (ha.analyticAt z)
    (finite_order hg h₂.1 z) (finite_order ha h₂.2 z)]
  exact Nat.le_add_left _ _

/-- 两个整函数在右半平面都非零时，商的整延拓等价于逐点带重数的零点包含。 -/
theorem entireDivides_iff_orders (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hne : ∀ s : ℂ, 1 < s.re → A s ≠ 0 ∧ B s ≠ 0) :
    EntireDivides A B ↔ ∀ z : ℂ, analyticOrderNatAt A z ≤ analyticOrderNatAt B z := by
  constructor
  · exact fun h => h.order_le ha hb (hne 2 (by norm_num)).2
  · intro h
    -- 常数一的阶为零，故可沿用已经核过的亚纯正规形构造。
    obtain ⟨g, hg, he⟩ := entireFourFactorQuotient B (fun _ => 1) A (fun _ => 1)
      hb (differentiable_const _) ha (differentiable_const _)
      (fun s hs => ⟨(hne s hs).2, one_ne_zero, (hne s hs).1, one_ne_zero⟩)
      (fun z => by simpa only [analyticOrderNatAt_const, add_zero] using h z)
    exact ⟨g, hg, fun s hs => by simpa using he s hs⟩

/-- 两侧乘以同一函数，仅要求该函数在指定的右半平面上非零。 -/
theorem cancel_common (hc : ∀ s : ℂ, 1 < s.re → C s ≠ 0) :
    EntireDivides (C * A) (C * B) ↔ EntireDivides A B := by
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun s hs => mul_left_cancel₀ (hc s hs) ?_⟩
    rw [mul_left_comm]
    exact he s hs
  · intro h
    rw [mul_comm C A, mul_comm C B]
    exact h.mulRight C

/-- 对任意已知的两个正则化函数，ζ 商存在当且仅当上域的每个零阶足够大。 -/
theorem regularized_quotient_iff {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] (ha : Regularizes k A) (hb : Regularizes K B) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) ↔
      ∀ z : ℂ, analyticOrderNatAt A z ≤ analyticOrderNatAt B z := by
  rw [← entireDivides_iff_orders ha.1 hb.1 (fun _ hs => ⟨ha.ne_zero hs, hb.ne_zero hs⟩)]
  have hn : ∀ s : ℂ, 1 < s.re → s - 1 ≠ 0 := by
    intro s hs
    exact sub_ne_zero.mpr (by rintro rfl; simp at hs)
  rw [← cancel_common (C := fun s => s - 1) hn]
  unfold EntireDivides
  simp only [Pi.mul_apply]
  -- 可微性只要求于乘子 g，两侧的值只在原收敛域比较。
  constructor <;> rintro ⟨g, hg, he⟩ <;> refine ⟨g, hg, fun s hs => ?_⟩
  · rw [ha.2 s hs, hb.2 s hs]
    exact he s hs
  · have e := he s hs
    rwa [ha.2 s hs, hb.2 s hs] at e

/-- 四项零阶条件的必要性，与封存模块的充分性互补。 -/
theorem four_orders_of_divides (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hc : Differentiable ℂ C) (hd : Differentiable ℂ D)
    (hne : A 2 ≠ 0 ∧ B 2 ≠ 0 ∧ C 2 ≠ 0 ∧ D 2 ≠ 0)
    (h : EntireDivides (C * D) (A * B)) (z : ℂ) :
    analyticOrderNatAt C z + analyticOrderNatAt D z ≤
      analyticOrderNatAt A z + analyticOrderNatAt B z := by
  obtain ⟨a,b,c,d⟩ := hne
  have hle := h.order_le (hc.mul hd) (ha.mul hb) (mul_ne_zero a b) z
  rwa [analyticOrderNatAt_mul (hc.analyticAt z) (hd.analyticAt z)
        (finite_order hc c z) (finite_order hd d z),
    analyticOrderNatAt_mul (ha.analyticAt z) (hb.analyticAt z)
        (finite_order ha a z) (finite_order hb b z)] at hle

end Goldbach.Quotient
end FileQuotientOrders

section FileQWResidue
/-!
# 从右侧圆盘的对数导数系数提取临界点零阶

对应 Alpöge、匿名合作者与 Claude 的 P.M29129 中临界线上的阶数项。
沿用 gb2 的有限阶引理。以下独立用单圆盘泰勒展开替代群值零点分布。
在以 ρ+1 为心的闭单位圆盘中，ρ 是唯一可能的零点。扣去极部，
余项在更大开圆盘上解析，所以系数误差绝对可和。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology Metric

/-- 在原点按通常阶乘归一化的泰勒系数。 -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- 从收敛域的中心朝临界点移动一个复增量。 -/
def ray (ρ w : ℂ) : ℂ := ρ + 1 - w

/-- 沿上述坐标取对数导数的值，求导仍对原来的复变量进行。 -/
def traceAt (F : ℂ → ℂ) (ρ w : ℂ) : ℂ := logDeriv F (ray ρ w)

/-- 闭盘上除接触点外，所有点的实部严格更大。 -/
theorem ray_right {w : ℂ} (ρ : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) (hne : w ≠ 1) :
    ρ.re < (ray ρ w).re := by
  have hn : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
  have h : w.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm w).trans hn) ?_
    intro h1
    have hsq := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, h1] at hsq
    have him : w.im = 0 := by nlinarith [norm_nonneg w, sq_nonneg w.im]
    exact hne (Complex.ext (by simpa using h1) (by simpa using him))
  simp only [ray, Complex.sub_re, Complex.add_re, Complex.one_re]
  linarith

/-- 闭盘上每点都有解析邻域时，单位半径归一化的系数绝对可和。 -/
theorem summable_coeff {f : ℂ → ℂ}
    (ha : ∀ w ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ f w) :
    Summable (coeff f) := by
  obtain ⟨e, he, hs⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) (fun w hw => ha w hw)
  rw [thickening_closedBall he zero_le_one] at hs
  have hd : DifferentiableOn ℂ f (ball (0 : ℂ) (e + 1)) :=
    fun w hw => (show AnalyticAt ℂ f w from hs hw).differentiableAt.differentiableWithinAt
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (e + 1) := by simpa [mem_ball] using he
  unfold coeff
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (Complex.hasSum_taylorSeries_on_ball hd h1).summable

/-- 极部的每个归一化系数恰为一。 -/
theorem coeff_pole (n : ℕ) : coeff (fun w => 1 / (1 - w)) n = 1 := by
  have hv := iteratedDerivWithin_one_div (𝕜 := ℂ) n isOpen_univ (Set.mem_univ (1 : ℂ))
  rw [iteratedDerivWithin_univ] at hv
  change iteratedDeriv n (fun y : ℂ => 1 / y) 1 = _ at hv
  unfold coeff
  rw [iteratedDeriv_comp_const_sub n (fun y : ℂ => 1 / y) (1 : ℂ)]
  simp only [sub_zero, smul_eq_mul, hv, one_zpow, mul_one]
  rw [← mul_assoc, ← mul_pow]
  simp [Nat.factorial_ne_zero]

/-- 局部因式分解在临界点附近将对数导数分成简单极部和解析余项。 -/
theorem split_pole {F : ℂ → ℂ} {ρ : ℂ} (hF : Differentiable ℂ F) (hne : F 2 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 1 →
      traceAt F ρ w = (analyticOrderNatAt F ρ : ℂ) * (1 / (1 - w)) + g w := by
  let m := analyticOrderNatAt F ρ
  obtain ⟨u, hu, hu0, heq⟩ := (hF.analyticAt ρ).analyticOrderAt_ne_top.mp
    (finite_order hF hne ρ)
  have hfac : F =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ m * u z := by
    simpa only [m, smul_eq_mul] using heq
  have ha : AnalyticAt ℂ (ray ρ) 1 := analyticAt_const.sub analyticAt_id
  have h1 : ray ρ 1 = ρ := by simp [ray]
  have ht : Tendsto (ray ρ) (𝓝 1) (𝓝 ρ) := by
    simpa only [h1] using ha.continuousAt.tendsto
  refine ⟨fun w => logDeriv u (ray ρ w), ?_, ?_⟩
  · exact (hu.deriv.div hu hu0).comp_of_eq ha h1
  filter_upwards [ht.eventually (logDeriv_congr_nhds hfac),
    ht.eventually hu.eventually_analyticAt, ht.eventually (hu.continuousAt.eventually_ne hu0)]
    with w he hw hne' hw1
  have hd : ray ρ w - ρ = 1 - w := by unfold ray; ring
  have hn : ray ρ w - ρ ≠ 0 := hd ▸ sub_ne_zero.mpr (Ne.symm hw1)
  have hlin : HasDerivAt (fun z : ℂ => z - ρ) 1 (ray ρ w) :=
    (hasDerivAt_id' _).sub_const _
  unfold traceAt
  rw [he, logDeriv_fun_mul (f := fun z : ℂ => (z - ρ) ^ m) (g := u) (ray ρ w)
    (pow_ne_zero m hn) hne' (hlin.differentiableAt.pow m)
    hw.differentiableAt, logDeriv_fun_pow (f := fun z : ℂ => z - ρ) hlin.differentiableAt]
  simp only [logDeriv_apply, hlin.deriv, hd, m]

set_option maxHeartbeats 800000 in
/-- 主解析结论。若盘内没有其他零点，收敛域内的系数减真实零阶后绝对可和。 -/
theorem order_error_summable {F : ℂ → ℂ} {ρ : ℂ} (hF : Differentiable ℂ F)
    (hne : F 2 ≠ 0) (hfree : ∀ s : ℂ, ρ.re < s.re → F s ≠ 0) :
    Summable (fun n => coeff (traceAt F ρ) n - (analyticOrderNatAt F ρ : ℂ)) := by
  classical
  let m : ℂ := analyticOrderNatAt F ρ
  let p : ℂ → ℂ := fun w => m * (1 / (1 - w))
  obtain ⟨g, hg, he⟩ := split_pole (ρ := ρ) hF hne
  let r : ℂ → ℂ := fun w => if w = 1 then g w else traceAt F ρ w - p w
  have hp (w : ℂ) (hw : w ≠ 1) : AnalyticAt ℂ p w :=
    analyticAt_const.mul (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
      (sub_ne_zero.mpr (Ne.symm hw)))
  have hr : ∀ w ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ r w := by
    intro w hw
    by_cases hw1 : w = 1
    · subst w
      apply hg.congr
      filter_upwards [he] with t ht
      by_cases h : t = 1
      · simp [r, h]
      simp only [r, if_neg h, ht h, p, m, add_sub_cancel_left]
    have hfw := hF.analyticAt (ray ρ w)
    have htr : AnalyticAt ℂ (traceAt F ρ) w :=
      (hfw.deriv.div hfw (hfree _ (ray_right ρ hw hw1))).comp
        (show AnalyticAt ℂ (ray ρ) w from analyticAt_const.sub analyticAt_id)
    apply (htr.sub (hp w hw1)).congr
    filter_upwards [eventually_ne_nhds hw1] with t ht
    simp [r, ht]
  have heq : traceAt F ρ =ᶠ[𝓝 0] (r + p) := by
    filter_upwards [eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1)] with t ht
    simp [r, ht]
  refine (summable_coeff hr).congr ?_
  intro n
  have hp' : coeff p n = m := by
    change iteratedDeriv n (fun w : ℂ => m * (1 / (1 - w))) 0 / _ = _
    rw [iteratedDeriv_const_mul_field, mul_div_assoc, show
      iteratedDeriv n (fun w : ℂ => 1 / (1 - w)) 0 / (n.factorial : ℂ) = 1 from coeff_pole n,
      mul_one]
  have hr0 := hr 0 (mem_closedBall_self zero_le_one)
  change coeff r n = coeff (traceAt F ρ) n - m
  unfold coeff at hp' ⊢
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_add hr0.contDiffAt
    (hp 0 zero_ne_one).contDiffAt, add_div, hp', add_sub_cancel_right]

/-- 取差即可读出整数。只需每个固定临界点的右半平面无零性。 -/
theorem order_limit {F : ℂ → ℂ} {ρ : ℂ} (hF : Differentiable ℂ F)
    (hne : F 2 ≠ 0) (hfree : ∀ s : ℂ, ρ.re < s.re → F s ≠ 0) :
    Tendsto (coeff (traceAt F ρ)) atTop (𝓝 (analyticOrderNatAt F ρ : ℂ)) := by
  have h := (order_error_summable hF hne hfree).tendsto_atTop_zero
  simpa using h.add (tendsto_const_nhds (x := (analyticOrderNatAt F ρ : ℂ)))

end Goldbach.Quotient.Window
end
end FileQWResidue

section FileQWMoments
/-!
# 对数欧拉级数的指数矩

面向 P.M29129 的两项平凡诱导差。只用在实部 5/4 的绝对收敛，
在中心 3/2 附近同时给出各阶导数的可和控制。以下论证独立于群的大小。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology Metric

/-- 中心处的复系数和非负对数长度。质量条件只需多出四分之一的指数矩。 -/
structure Data (ι : Type*) where
  /-- 中心处已经带有负幂和相位的系数。 -/
  a : ι → ℂ
  /-- 一项的对数长度，最终取素理想范数幂的对数。 -/
  t : ι → ℝ
  /-- 非负性用于一致控制所有导数。 -/
  pos : ∀ i, 0 ≤ t i
  /-- 来自收敛域内稍偏左一条直线的绝对和。 -/
  mass : Summable fun i => ‖a i‖ * Real.exp (t i / 4)

variable {ι : Type*}

/-- 阶乘估计。将长度的幂吸收到一个较小指数内。 -/
theorem pow_le_exp_scale {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t ^ n ≤ 8 ^ n * (n.factorial : ℝ) * Real.exp (t / 8) := by
  have h := Real.pow_div_factorial_le_exp (x := t / 8) (by positivity) n
  have h' := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp h
  calc
    t ^ n = 8 ^ n * (t / 8) ^ n := by rw [← mul_pow]; ring_nf
    _ ≤ 8 ^ n * (Real.exp (t / 8) * n.factorial) := by gcongr
    _ = _ := by ring

namespace Data
variable (D : Data ι)

/-- 求第 n 阶导数后的一项。 -/
def term (n : ℕ) (i : ι) (w : ℂ) : ℂ :=
  D.a i * (D.t i : ℂ) ^ n * Complex.exp (w * (D.t i : ℂ))

/-- 各阶导数的候选级数。 -/
def series (n : ℕ) (w : ℂ) : ℂ := ∑' i, D.term n i w

/-- 对数级数先求一次导数，故分子是 n+1 次幂，分母仍是 n 的阶乘。 -/
def termMoment (n : ℕ) (i : ι) : ℂ :=
  D.a i * (D.t i : ℂ) ^ (n + 1) / (n.factorial : ℂ)

/-- 对数导数的全长度窗口。 -/
def moment (n : ℕ) : ℂ := ∑' i, D.termMoment n i

/-- 在小圆盘上逐项一致控制，不依赖圆盘内的点。 -/
theorem term_bound (n : ℕ) (i : ι) (w : ℂ) (hw : w ∈ ball (0 : ℂ) (1/8)) :
    ‖D.term n i w‖ ≤ 8 ^ n * (n.factorial : ℝ) * (‖D.a i‖ * Real.exp (D.t i / 4)) := by
  have ht := D.pos i
  have hw' : w.re ≤ 1 / 8 := (Complex.re_le_norm w).trans
    (show ‖w‖ < 1 / 8 by simpa [mem_ball] using hw).le
  have he : Real.exp (w.re * D.t i) ≤ Real.exp (D.t i / 8) :=
    Real.exp_le_exp.mpr (by nlinarith)
  simp only [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ ‖D.a i‖ * (8 ^ n * (n.factorial : ℝ) * Real.exp (D.t i / 8)) *
          Real.exp (D.t i / 8) := by gcongr; exact pow_le_exp_scale ht n
    _ = 8 ^ n * (n.factorial : ℝ) * (‖D.a i‖ *
          (Real.exp (D.t i / 8) * Real.exp (D.t i / 8))) := by ring
    _ = _ := by rw [← Real.exp_add, show D.t i / 8 + D.t i / 8 = D.t i / 4 by ring]

/-- 原点处每阶级数绝对收敛。 -/
theorem summable_zero (n : ℕ) : Summable (fun i => D.term n i 0) :=
  Summable.of_norm_bounded (D.mass.mul_left (8 ^ n * (n.factorial : ℝ)))
    (fun i => D.term_bound n i 0 (mem_ball_self (by norm_num)))

/-- 一项的导数直接把对数长度的幂次增加一。 -/
theorem deriv_term (n : ℕ) (i : ι) (w : ℂ) :
    HasDerivAt (D.term n i) (D.term (n+1) i w) w := by
  have h := (((hasDerivAt_id' w).mul_const (D.t i : ℂ)).cexp).const_mul
    (D.a i * (D.t i : ℂ) ^ n)
  unfold term
  rw [pow_succ]
  convert h using 1 <;> first | rfl | ring

/-- 由逐项导数的一致可和界在小圆盘上交换求和与求导。 -/
theorem deriv_series (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1/8)) :
    HasDerivAt (D.series n) (D.series (n+1) w) w := by
  exact hasDerivAt_tsum_of_isPreconnected
    (g := D.term n) (g' := D.term (n+1))
    (D.mass.mul_left (8 ^ (n+1) * ((n+1).factorial : ℝ))) isOpen_ball
    (convex_ball (0 : ℂ) (1/8)).isPreconnected (fun i y _ => D.deriv_term n i y)
    (D.term_bound (n+1)) (mem_ball_self (by norm_num)) (D.summable_zero n) hw

/-- 在原点邻域迭代求导，保留邻域等式以供下一次求导。 -/
theorem iterated_series (n : ℕ) :
    iteratedDeriv n (D.series 1) =ᶠ[𝓝 0] D.series (n+1) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [iteratedDeriv_succ]
    exact h.deriv.trans (by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/8)] with w hw
      exact (D.deriv_series (n+1) hw).deriv)

/-- 归一化矩绝对可和，可按对数长度截断。 -/
theorem summable_moment (n : ℕ) : Summable (D.termMoment n) := by
  unfold termMoment
  simpa [term] using (D.summable_zero (n+1)).div_const (n.factorial : ℂ)

/-- 原点泰勒系数等于显式的对数长度矩。 -/
theorem coeff_series (n : ℕ) : coeff (D.series 1) n = D.moment n := by
  unfold coeff
  rw [(D.iterated_series n).eq_of_nhds]
  simp [series, term, moment, termMoment, tsum_div_const]

end Data
end Goldbach.Quotient.Window
end
end FileQWMoments

section FileQWCutoff
/-!
# 双侧截尾

对每个阶数仅保留对数长度在两个显式端点间的项。
控制来自 5/4 线的总质量，与零点高度分离、素数分布估计无关。
-/

noncomputable section
namespace Goldbach.Quotient.Window

/-- k 阶的主窗口。应用于对数导数第 n 个系数时 k=n+1。 -/
def inside (k : ℕ) (t : ℝ) : Prop := k / (8 : ℝ) ≤ t ∧ t ≤ 64 * k

/-- 左尾由放大四倍后的指数级数控制。 -/
theorem low_tail {t : ℝ} {k : ℕ} (ht : 0 ≤ t) (hl : t ≤ k / (8 : ℝ)) :
    t ^ k / k.factorial ≤ (1 / 2 : ℝ) ^ k * Real.exp (t / 4) := by
  have h2 : Real.exp (1/2) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have he : Real.exp (4 * t) ≤ (2 : ℝ) ^ k := by
    calc
      _ ≤ Real.exp (k * (1/2 : ℝ)) := by apply Real.exp_le_exp.mpr; linarith
      _ = _ := Real.exp_nat_mul _ k
      _ ≤ _ := by gcongr
  calc
    _ = (1/4 : ℝ)^k * ((4*t)^k / k.factorial) := by
      rw [← mul_div_assoc, ← mul_pow, show (1/4 : ℝ)*(4*t) = t by ring]
    _ ≤ (1/4 : ℝ)^k * (2 : ℝ)^k := by
      exact mul_le_mul_of_nonneg_left
        ((Real.pow_div_factorial_le_exp (x := 4*t) (by positivity) k).trans he) (by positivity)
    _ = (1/2 : ℝ)^k := by rw [← mul_pow]; norm_num
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- 右尾由八分之一的指数余量吸收，另八分之一用于阶乘估计。 -/
theorem high_tail {t : ℝ} {k : ℕ} (ht : 0 ≤ t) (hh : 64 * (k : ℝ) ≤ t) :
    t ^ k / k.factorial ≤ (1 / 2 : ℝ) ^ k * Real.exp (t / 4) := by
  have h16 : (16 : ℝ) ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 4]
  have he : (16 : ℝ)^k ≤ Real.exp (t/8) := by
    calc
      _ ≤ (Real.exp 8)^k := by gcongr
      _ = _ := (Real.exp_nat_mul 8 k).symm
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ (8^k * (k.factorial : ℝ) * Real.exp (t/8)) / k.factorial := by
      gcongr; exact pow_le_exp_scale ht k
    _ = (1/2 : ℝ)^k * ((16 : ℝ)^k * Real.exp (t/8)) := by
      rw [← mul_assoc ((1/2 : ℝ)^k), ← mul_pow, show (1/2 : ℝ)*16 = 8 by norm_num]
      field_simp
    _ ≤ (1/2 : ℝ)^k * (Real.exp (t/8) * Real.exp (t/8)) := by gcongr
    _ = _ := by rw [← Real.exp_add, show t/8+t/8=t/4 by ring]

/-- 窗外单位项的统一估计，保留多出的导数阶。 -/
theorem outside_bound {t : ℝ} {n : ℕ} (ht : 0 ≤ t) (ho : ¬ inside (n+1) t) :
    t ^ (n+1) / n.factorial ≤
      ((n : ℝ) + 1) * (1/2 : ℝ) ^ (n+1) * Real.exp (t/4) := by
  have h : t ^ (n+1) / (n+1).factorial ≤ (1/2 : ℝ)^(n+1) * Real.exp (t/4) := by
    by_cases hl : ((n+1 : ℕ) : ℝ) / 8 ≤ t
    · exact high_tail ht (le_of_not_ge fun hh => ho ⟨hl, hh⟩)
    · exact low_tail ht (le_of_not_ge hl)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  calc
    _ = ((n : ℝ)+1)*(t^(n+1) / (((n : ℝ)+1)*n.factorial)) := by field_simp
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)

namespace Data
variable {ι : Type*} (D : Data ι)

open scoped Classical in
/-- 窗外余项。 -/
def tail (n : ℕ) (i : ι) : ℂ := if inside (n+1) (D.t i) then 0 else D.termMoment n i

/-- 剪去两侧尾项后的第 n 个窗口。 -/
def band (n : ℕ) : ℂ := D.moment n - ∑' i, D.tail n i

/-- 单个尾项相对绝对收敛质量的界。 -/
theorem norm_tail (n : ℕ) (i : ι) :
    ‖D.tail n i‖ ≤ (((n : ℝ)+1)*(1/2 : ℝ)^(n+1)) *
      (‖D.a i‖ * Real.exp (D.t i/4)) := by
  unfold tail
  split
  · rw [norm_zero]; positivity
  next h =>
    have ht := D.pos i
    simp only [termMoment, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht, Complex.norm_natCast]
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (outside_bound ht h) (norm_nonneg (D.a i))).trans_eq
      (by ring)

/-- 固定窗口阶数，所有余项绝对可和。 -/
theorem summable_tail (n : ℕ) : Summable (D.tail n) :=
  Summable.of_norm_bounded (D.mass.mul_left _) (D.norm_tail n)

/-- 对所有阶数的总截尾损失绝对可和。 -/
theorem band_error : Summable (fun n => D.moment n - D.band n) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)+1)*(1/2 : ℝ)^(n+1)) := by
    have h' := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1/2 : ℝ)) (by norm_num)
    simpa using (summable_nat_add_iff 1).mpr h'
  refine Summable.of_norm_bounded (h.mul_right (∑' i, ‖D.a i‖ * Real.exp (D.t i / 4))) ?_
  intro n
  simp only [band, sub_sub_cancel]
  refine (norm_tsum_le_tsum_norm (D.summable_tail n).norm).trans ?_
  rw [← tsum_mul_left]
  exact ((D.summable_tail n).norm.tsum_le_tsum (D.norm_tail n) (D.mass.mul_left _))

/-- 若传入覆盖窗口的有限集，窗口等于该集里满足两端点约束的有限和。 -/
theorem band_eq_sum (n : ℕ) (s : Finset ι)
    (h : ∀ i, inside (n+1) (D.t i) → i ∈ s) :
    D.band n = ∑ i ∈ s, (D.termMoment n i - D.tail n i) := by
  classical
  unfold band moment
  rw [← (D.summable_moment n).tsum_sub (D.summable_tail n)]
  exact tsum_eq_sum (fun i hi => by simp [tail, mt (h i) hi])

end Data
end Goldbach.Quotient.Window
end
end FileQWCutoff

section FileQuotientCharacter
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 用两个子群的四项差构造嵌套子群的商特征标

目标来自 Alpöge、匿名合作者与 Claude 的 P.M13345.w224306。
本文件改用直积群与已合入的 C2 公开定理，独立证明限制后的特征标及零不变量。
出处及修改说明见 zeros/QPORT.md。
-/

namespace Goldbach.Quotient
open scoped Classical
open Conjectures.Goldbach

variable {G : Type} [Group G] [Fintype G]

/-- 平凡特征从 H 诱导到 G 的显式公式，与 C2 的局部定义相同。 -/
noncomputable def permChar (H : Subgroup G) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0

/-- 置换特征标的和为群阶。每个固定的 x 都只将 H 的元素重排一次。 -/
theorem sum_permChar (H : Subgroup G) : ∑ g, permChar H g = (Nat.card G : ℂ) := by
  have hsum (x : G) :
      (∑ g : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) = (Nat.card H : ℂ) := by
    calc
      _ = ∑ g : G, if g ∈ H then (1 : ℂ) else 0 := by
        refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ (fun g => ?_)
        simp
      _ = _ := by
        rw [Finset.sum_boole, ← Fintype.card_subtype (fun g => g ∈ H),
          Nat.card_eq_fintype_card]
  -- 交换求和次序，约去 |H|。
  unfold permChar
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← Nat.card_eq_fintype_card, mul_comm (Nat.card G : ℂ), ← mul_assoc,
    inv_mul_cancel₀ hH, one_mul]

/-- 在直积群的第一因子上，每个 H 陪集出现 [C:T] 次。 -/
private theorem permChar_prod {C : Type} [Group C] [Fintype C]
    (H : Subgroup G) (T : Subgroup C) (g : G) :
    permChar (H.prod T) (g, 1) = (Nat.card T : ℂ)⁻¹ * (Nat.card C : ℂ) * permChar H g := by
  unfold permChar
  rw [Nat.card_congr (H.prodEquiv T).toEquiv, Nat.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  -- 第二个坐标的共轭恒为 1，故对 C 求和只乘群阶。
  have hm (x : G) (y : C) :
      (x, y)⁻¹ * (g, 1) * (x, y) ∈ H.prod T ↔ x⁻¹ * g * x ∈ H := by
    change (x⁻¹ * g * x ∈ H ∧ y⁻¹ * 1 * y ∈ T) ↔ _
    rw [mul_one, inv_mul_cancel, and_iff_left T.one_mem]
  simp only [hm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Nat.card_eq_fintype_card, mul_inv_rev]
  ring

/-- 嵌套 H≤J 时，π_H−π_J 是实际表示的特征标，且其不变量维数为零。 -/
theorem nestedCharacter {H J : Subgroup G} (h : H ≤ J) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = permChar H g - permChar J g) ∧
      Module.finrank ℂ ρ.invariants = 0 := by
  let C := Multiplicative (ZMod 2)
  have hC : Nat.card C = 2 := by
    simp only [C, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let A := H.prod (⊤ : Subgroup C)
  let B := J.prod (⊥ : Subgroup C)
  have hi : A ⊓ B = H.prod (⊥ : Subgroup C) := by
    exact le_antisymm (fun _ hx => ⟨hx.1.1, hx.2.2⟩)
      (fun _ hx => ⟨⟨hx.1, Subgroup.mem_top _⟩, ⟨h hx.1, hx.2⟩⟩)
  have hs : A ⊔ B = J.prod (⊤ : Subgroup C) := by
    refine le_antisymm (sup_le (Subgroup.prod_mono h le_rfl)
      (Subgroup.prod_mono le_rfl bot_le)) ?_
    -- J×1 和 1×C 这两个坐标子群分别包含在 B 和 A 中。
    rintro ⟨x,y⟩ hx
    have hxB : (x, (1 : C)) ∈ B := ⟨hx.1, Subgroup.one_mem _⟩
    have hyA : ((1 : G), y) ∈ A := ⟨H.one_mem, Subgroup.mem_top _⟩
    simpa using (A ⊔ B).mul_mem
      ((show B ≤ A ⊔ B from le_sup_right) hxB) ((show A ≤ A ⊔ B from le_sup_left) hyA)
  obtain ⟨W, _, _, _, σ, hσ, _⟩ := AlreadZetaCompositumC2 A B
  let ρ : Representation ℂ G W := σ.comp (MonoidHom.inl G C)
  have hχ (g : G) : ρ.character g = permChar H g - permChar J g := by
    change σ.character (g, 1) = _
    have e : σ.character (g, 1) =
        (permChar (A ⊓ B) (g, 1) + permChar (A ⊔ B) (g, 1)) -
          (permChar A (g, 1) + permChar B (g, 1)) := hσ (g, 1)
    rw [e, hi, hs]
    dsimp only [A, B]
    rw [permChar_prod, permChar_prod, permChar_prod, permChar_prod,
      Subgroup.card_bot, Subgroup.card_top, hC]
    ring
  refine ⟨W, inferInstance, inferInstance, inferInstance, ρ, hχ, ?_⟩
  -- 限制可能产生新的不变量，须重新对 G 取平均。
  let _ := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)
  have havg := ρ.card_inv_mul_sum_char_eq_finrank
  simp_rw [hχ, Finset.sum_sub_distrib, sum_permChar, sub_self, mul_zero] at havg
  exact_mod_cast havg.symm

end Goldbach.Quotient
end FileQuotientCharacter

section FileQuotientEuler
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 任意数域扩张的 ζ 商在收敛域内的 Artin 乘积

改写 Alpöge、匿名合作者与 Claude 的 P.M19830.w070653、P.M29580.w404332、
P.M13345.w778041。复用已合入的 C3 及 EulerBridge。
先取绝对正规闭包，再实现商特征标。所有有限素位均参与乘积。
本文件仅证明收敛域的结论。原始路径与许可见 zeros/QPORT.md。
-/

namespace Goldbach.Quotient

open NumberField IntermediateField IsDedekindDomain ArtinLSeries
open ArtinLSeries.RestrictMapQTheory ArtinLSeries.GalIsDedekindDomainTheory
open Goldbach.Compositum.Continuation

/-- 冻结题面的命题，未对 k 到 K 的相对扩张添加任何正规性要求。 -/
def quotientStatement : Prop := by
  classical
  exact
    ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
          ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta k s = NumberField.dedekindZeta K s

/-- 取 K 在有理数上的正规闭包。k 的结构由复合嵌入给出。 -/
theorem existsGaloisTower (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra k M) (_ : Algebra K M)
      (_ : IsScalarTower k K M), IsGalois ℚ M := by
  let A := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ K A
  have : IsAlgClosure ℚ A := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ A := IsAlgClosure.normal ℚ A
  let M := normalClosure ℚ K A
  have : FiniteDimensional ℚ M := inferInstance
  have : Normal ℚ M := inferInstance
  have hgal : IsGalois ℚ M := ⟨⟩
  have hn : NumberField M := ⟨⟩
  let ak : Algebra k M := ((algebraMap K M).comp (algebraMap k K)).toAlgebra
  have ht : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨M, inferInstance, hn, ak, inferInstance, ht, hgal⟩

/-- C3 的诱导平凡特征标就是有限群计数公式。 -/
private theorem induced_trivial {G : Type} [Group G] [Fintype G] (H : Subgroup G) :
    subtypeToMonoidHom H (fun _ => 1) = permChar H := by
  classical
  funext g
  simp [subtypeToMonoidHom, permChar]

/-- 在绝对收敛域中，任意数域的 ζ 均非零。只需 C3 中平凡表示的公式。 -/
theorem zeta_ne_zero (F : Type) [Field F] [NumberField F] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta F s ≠ 0 := by
  rw [← expEqDedekindZeta (K := F) (L := F) hs]
  exact Complex.exp_ne_zero _

section
variable {k K M W : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field M] [NumberField M] [Algebra k M] [Algebra K M] [IsGalois ℚ M]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- 对任意实现两个置换特征标之差的表示，指数乘以底域的 ζ 等于上域的 ζ。 -/
theorem quotientEulerIdentity (ρ : Representation ℂ Gal(M/ℚ) W)
    (hχ : ∀ g, ρ.character g = permChar (subgroupGal K M) g - permChar (subgroupGal k M) g)
    {s : ℂ} (hs : 1 < s.re) :
    eulerValue ρ s * dedekindZeta k s = dedekindZeta K s := by
  have : IsGalois k M := IsGalois.tower_top_of_isGalois ℚ k M
  have : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  -- 指数中的迹函数等于诱导平凡特征标之差。
  have hc : isCyclotomicExtensionGalEquivZMod ρ =
      fun g => permChar (subgroupGal K M) g - permChar (subgroupGal k M) g :=
    funext hχ
  unfold eulerValue
  rw [dedekindZetaEqExp_2 (K := k) (M := M) hs, dedekindZetaEqExp_2 (K := K) (M := M) hs,
    induced_trivial, induced_trivial, hc, subIdentity_204 _ _ hs, ← Complex.exp_add,
    sub_add_cancel]

/-- 在同一 Galois 环境中，任意合法因子族的乘积都收敛到同一个 ζ 商。 -/
theorem hasProdQuotient (ρ : Representation ℂ Gal(M/ℚ) W)
    (hχ : ∀ g, ρ.character g = permChar (subgroupGal K M) g - permChar (subgroupGal k M) g)
    (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor ρ v (P v))
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (dedekindZeta K s / dedekindZeta k s) := by
  rw [← (eq_div_iff (zeta_ne_zero k hs)).mpr (quotientEulerIdentity ρ hχ hs)]
  exact hasProdGtIdeal ρ P hP hs

end

/-- 冻结题面的所有扩张都可取到表示及一族合法局部因子，无须预先假设延拓。 -/
theorem existsQuotientEuler (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra k M) (_ : Algebra K M)
      (_ : IsScalarTower k K M) (_ : IsGalois ℚ M)
      (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ Gal(M/ℚ) W) (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ),
      (∀ g, ρ.character g = permChar (subgroupGal K M) g - permChar (subgroupGal k M) g) ∧
      Module.finrank ℂ ρ.invariants = 0 ∧
      (∀ v, IsEulerFactor ρ v (P v)) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (dedekindZeta K s / dedekindZeta k s) := by
  classical
  obtain ⟨M, _, _, _, _, _, _⟩ := existsGaloisTower k K
  -- 固定 K 中每个元素的自同构也固定经 K 嵌入的 k。
  have h : subgroupGal K M ≤ subgroupGal k M := by
    intro g hg
    change ∀ x : k, g (algebraMap k M x) = algebraMap k M x
    intro x
    rw [IsScalarTower.algebraMap_apply k K M]
    exact hg _
  obtain ⟨W, _, _, _, ρ, hχ, hzero⟩ := nestedCharacter h
  choose P hP using existsEulerFactorAt ρ
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, W, inferInstance, inferInstance, inferInstance, ρ, P, hχ, hzero, hP,
    fun _ hs => hasProdQuotient ρ hχ P hP hs⟩

end Goldbach.Quotient
end FileQuotientEuler

section FileQWPrime
/-!
# 平凡诱导差的有限素数幂窗

上游原始证明 Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
原项目 Alpöge、匿名合作者与 Claude。C3 的欧拉对数定义及收敛性
通过受信模块使用。在两项差上独立引入指数矩，并证明窗的支撑有限。
沿用原卷 P.M29129.w991658 的诱导和记号，不对分歧素数作未分歧假设。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open NumberField IsDedekindDomain ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory

/-- 按有理数上素理想和幂指数编号，第二指标从零起。 -/
abbrev PrimeIndex := HeightOneSpectrum (𝓞 ℚ) × ℕ

/-- 一项的长度是素理想范数的对数乘以实际幂指数。 -/
def length (i : PrimeIndex) : ℝ :=
  ((i.2 : ℝ) + 1) * Real.log (Ideal.absNorm i.1.asIdeal)

/-- 每个长度都非负。 -/
theorem length_nonneg (i : PrimeIndex) : 0 ≤ length i := by
  have h : (1 : ℝ) ≤ Ideal.absNorm i.1.asIdeal := by
    exact_mod_cast (show 1 ≤ Ideal.absNorm i.1.asIdeal from
      le_trans (by decide : 1 ≤ 2) (EulerProduct.idealBound_36 _))
  exact mul_nonneg (by positivity) (Real.log_nonneg h)

/-- 有界长度只能来自有限多个素理想幂。 -/
theorem finite_length (T : ℝ) : {i : PrimeIndex | length i ≤ T}.Finite := by
  let b := ⌊Real.exp T⌋₊
  have hv : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ b}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 ℚ) b).preimage
      HeightOneSpectrum.asIdeal_injective.injOn
  refine (hv.prod (Set.finite_Iic b)).subset ?_
  rintro ⟨v,j⟩ hj
  change ((j : ℝ)+1) * Real.log (Ideal.absNorm v.asIdeal) ≤ T at hj
  have h2 := EulerProduct.idealBound_36 v
  have hpow : Ideal.absNorm v.asIdeal ^ (j+1) ≤ b := by
    apply Nat.le_floor
    have hp : (0 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)
    rw [Nat.cast_pow, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    simpa using hj
  refine Set.mem_prod.mpr ⟨?_, ?_⟩
  · exact (Nat.le_self_pow (by omega : j+1 ≠ 0) _).trans hpow
  · have ht : j + 1 ≤ 2 ^ (j+1) := by
      exact Nat.lt_two_pow_self.le
    exact (Nat.le_succ j).trans (ht.trans ((Nat.pow_le_pow_left h2 _).trans hpow))

/-- 截尾后真正留下的有限下标集。 -/
def indices (n : ℕ) : Finset PrimeIndex :=
  ((finite_length (64 * ((n+1 : ℕ) : ℝ))).subset
    (show {i : PrimeIndex | inside (n+1) (length i)} ⊆ _ from fun _ hi => hi.2)).toFinset

/-- 窗口的精确端点，没有附加筛除。 -/
theorem mem_indices (i : PrimeIndex) (n : ℕ) :
    i ∈ indices n ↔ inside (n+1) (length i) := by
  simp only [indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

variable {M : Type} [Field M] [NumberField M]

/-- 将 C3 的一个局部对数项沿水平方向平移，分离出指数函数。 -/
theorem prime_shift (χ : Gal(M/ℚ) → ℂ) (ρ w : ℂ) (i : PrimeIndex) :
    idealAbsNorm_4 χ (ray ρ w) i =
      idealAbsNorm_4 χ (ρ+1) i * Complex.exp (w * (length i : ℂ)) := by
  have h2 := EulerProduct.idealBound_36 i.1
  have hN : (Ideal.absNorm i.1.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : Ideal.absNorm i.1.asIdeal ≠ 0)
  unfold idealAbsNorm_4 length ray
  rw [Complex.cpow_def_of_ne_zero hN, Complex.cpow_def_of_ne_zero hN,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.natCast_log, div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add]
  congr 3; ring

/-- 实部 5/4 上的 C3 收敛性正好支付各阶窗口所需的质量。 -/
def primeData (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) : Data PrimeIndex where
  a := idealAbsNorm_4 χ (ρ+1)
  t := length
  pos := length_nonneg
  mass := by
    have hr : 1 < (ray ρ (1/4)).re := by
      simp [ray, hρ]
      <;> norm_num
    refine (summableInProof χ hr).norm.congr ?_
    intro i
    have hw : ((1/4 : ℂ) * (length i : ℂ)).re = length i / 4 := by
      simp
      <;> ring
    rw [prime_shift, norm_mul, Complex.norm_exp, hw]

/-- 对数级数逐项改写后等于指数级数的零阶。 -/
theorem series_zero (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) (w : ℂ) :
    (primeData χ hρ).series 0 w = artinLSeries_6 χ (ray ρ w) := by
  unfold Data.series artinLSeries_6
  refine tsum_congr fun i => ?_
  rw [prime_shift]
  simp [Data.term, primeData]

/-- 用实际可见的有限和定义窗口，直接复用 C3 对分歧素位的平均。 -/
def primeWindow (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ indices n, idealAbsNorm_4 χ (ρ+1) i * (length i : ℂ)^(n+1) / (n.factorial : ℂ)

/-- 闭式有限和和双侧截尾的解析定义一致。 -/
theorem band_eq_primeWindow (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) (n : ℕ) :
    (primeData χ hρ).band n = primeWindow χ ρ n := by
  rw [Data.band_eq_sum _ n (indices n) (fun i hi => (mem_indices i n).mpr hi)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := (mem_indices i n).mp hi
  simp [Data.tail, Data.termMoment, primeData, h]

end Goldbach.Quotient.Window
end
end FileQWPrime

section FileQWHigh
/-!
# 消去第三次及以上的素数幂

C3 中的局部 Frobenius 平均界与数域理想收敛界来自
Alpöge、匿名合作者与 Claude 的工作及其 Apache-2.0 可读版。
Copyright 2026 Levent Alpöge。Copyright 2026 Andrew V. Sutherland。
本文件独立把高次幂的指数质量提高到 13/12，并给出几何衰减。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open NumberField IsDedekindDomain ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory
open ArtinLSeries.GalIsDedekindDomainTheory.NatCastLogHasDerivAtTsumOfIsTheory

/-- 当 j+1 至少为三时，剩余的负指数 5/12 足以支付素理想的 5/4 次幂和。 -/
theorem power_weight {x : ℝ} (hx : 2 ≤ x) {j : ℕ} (hj : 2 ≤ j) :
    Real.exp (-(5/12) * ((j : ℝ)+1) * Real.log x) ≤
      Real.exp (5/6 * Real.log 2) * (x ^ (-(5/4) : ℝ) *
        Real.exp (-(5/12) * Real.log 2) ^ j) := by
  have hx0 : 0 < x := by linarith
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  rw [Real.rpow_def_of_pos hx0, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hlog)]

/-- 不要求分歧处的理想指标与群元一一对应，只对局部平均取模长界。 -/
theorem norm_local {M : Type} [Field M] [NumberField M] (χ : Gal(M/ℚ) → ℂ)
    (s : ℂ) (i : PrimeIndex) :
    ‖idealAbsNorm_4 χ s i‖ ≤ (∑ g, ‖χ g‖) * Real.exp (-(length i * s.re)) := by
  have h2 := EulerProduct.idealBound_36 i.1
  have hN : (0 : ℝ) < Ideal.absNorm i.1.asIdeal := by
    exact_mod_cast (by omega : 0 < Ideal.absNorm i.1.asIdeal)
  have hden : 1 ≤ ‖((i.2 : ℂ) + 1)‖ := by
    rw [show ((i.2 : ℂ)+1) = ((i.2+1 : ℕ) : ℂ) by simp, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos i.2
  unfold idealAbsNorm_4
  rw [norm_div, norm_mul, idealIdentity_82, Real.rpow_def_of_pos hN,
    show Real.log (Ideal.absNorm i.1.asIdeal) * (-(((i.2 : ℝ)+1)*s.re)) =
      -(length i * s.re) by unfold length; ring]
  refine (div_le_self (by positivity) hden).trans ?_
  exact mul_le_mul_of_nonneg_right (normLeC_10 χ i.1 (i.2+1)) (by positivity)

/-- 高幂的加权绝对和。指数从 3/2 减去 13/12，还剩 5/12。 -/
def highWeight {M : Type} [Field M] [NumberField M]
    (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (i : PrimeIndex) : ℝ :=
  if 2 ≤ i.2 then ‖idealAbsNorm_4 χ (ρ+1) i‖ * Real.exp (13/12 * length i) else 0

/-- 素理想求和用绝对收敛，指数方向从第三幂起由几何级数控制。 -/
theorem high_mass {M : Type} [Field M] [NumberField M] (χ : Gal(M/ℚ) → ℂ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) : Summable (highWeight χ ρ) := by
  let r := Real.exp (-(5/12) * Real.log 2)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hv : Summable (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(5/4) : ℝ)) :=
    (ZeroFreeHalfPlane.summableGtIdeal ℚ (s := 5/4) (by norm_num)).comp_injective
      (i := fun v : HeightOneSpectrum (𝓞 ℚ) =>
        (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 ℚ) // I ≠ ⊥}))
      (fun _ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h))
  have hsum := hv.mul_of_nonneg (summable_geometric_of_lt_one hr hr1)
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun j => pow_nonneg hr j)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((hsum.mul_left (Real.exp (5/6 * Real.log 2))).mul_left (∑ g, ‖χ g‖))
  · unfold highWeight
    split <;> positivity
  · unfold highWeight
    split
    next hj =>
      have hx : (2 : ℝ) ≤ Ideal.absNorm i.1.asIdeal := by
        exact_mod_cast EulerProduct.idealBound_36 i.1
      refine (mul_le_mul_of_nonneg_right (norm_local χ (ρ+1) i)
        (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add, show -(length i * (ρ+1).re) + 13/12 * length i =
        -(5/12) * ((i.2 : ℝ)+1) * Real.log (Ideal.absNorm i.1.asIdeal) by
          simp only [Complex.add_re, Complex.one_re, hρ, length]; ring]
      exact mul_le_mul_of_nonneg_left (power_weight hx hj) (by positivity)
    next =>
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hr _)))

/-- 控制第 n 个窗口中被丢弃的高次幂。 -/
theorem high_scale {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t^(n+1) / n.factorial ≤
      ((n : ℝ)+1)*(12/13 : ℝ)^(n+1)*Real.exp (13/12*t) := by
  have h := Real.pow_div_factorial_le_exp (x := 13/12*t) (by positivity) (n+1)
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = ((n : ℝ)+1)*(12/13 : ℝ)^(n+1)*((13/12*t)^(n+1)/(n+1).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc,
        ← mul_div_assoc, ← mul_pow, show (12/13 : ℝ)*(13/12*t) = t by ring]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

variable {M : Type} [Field M] [NumberField M]

/-- 只留一次幂和平方，仍使用原分歧平均。 -/
def twoWindow (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ indices n, if i.2 < 2 then
    idealAbsNorm_4 χ (ρ+1) i * (length i : ℂ)^(n+1) / (n.factorial : ℂ) else 0

/-- 每阶误差都被同一个有限总质量乘几何衰减系数控制。 -/
theorem high_bound (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) (n : ℕ) :
    ‖primeWindow χ ρ n - twoWindow χ ρ n‖ ≤
      ((n : ℝ)+1)*(12/13 : ℝ)^(n+1) * ∑' i, highWeight χ ρ i := by
  have hp (i : PrimeIndex) : 0 ≤ highWeight χ ρ i := by
    unfold highWeight
    split <;> positivity
  unfold primeWindow twoWindow
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((high_mass χ hρ).sum_le_tsum (indices n) (fun i _ => hp i)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i.2 < 2
  · simp only [if_pos h, sub_self, norm_zero]
    exact
      (mul_nonneg (by positivity : 0 ≤ ((n : ℝ)+1)*(12/13 : ℝ)^(n+1)) (hp i))
  · have ht := length_nonneg i
    simp only [if_neg h, sub_zero, highWeight, if_pos (le_of_not_gt h), norm_div, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.norm_natCast]
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (high_scale ht n) (norm_nonneg _)).trans_eq (by ring)

/-- 所有高次幂在总误差中绝对可和，所以不影响有符号整数的提取。 -/
theorem high_error (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    Summable (fun n => primeWindow χ ρ n - twoWindow χ ρ n) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)+1)*(12/13 : ℝ)^(n+1)) := by
    have h' := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (12/13 : ℝ)) (by norm_num)
    simpa using (summable_nat_add_iff 1).mpr h'
  exact Summable.of_norm_bounded (h.mul_right _) (high_bound χ hρ)

end Goldbach.Quotient.Window
end
end FileQWHigh

section FileRegularizedZeta
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 从完备化剥离无穷位因子
改写 Alpöge、匿名合作者与 Claude 的 P.M33739 中五个辅助声明和 w012975 的前段。
沿用 Andrew V. Sutherland 可读版的对应关系。只保留 4452 能直接提供的输入。
映射、修改、许可见 PATH.md、NOTICE、LICENSE。
-/

namespace Goldbach.Compositum.Continuation

open NumberField NumberField.InfinitePlace Complex Filter Topology

variable (K : Type) [Field K] [NumberField K]

/-- 判别式的绝对值作复幂的底数时非零。 -/
theorem absDiscr_ne_zero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

/-- 完备化中判别式幂与所有无穷位因子的逆乘积。 -/
noncomputable def inverseCompletionFactor (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

/-- 逆 Gamma 因子是整函数，故其有限乘积也是整函数。 -/
theorem differentiable_inverseCompletionFactor : Differentiable ℂ (inverseCompletionFactor K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (absDiscr_ne_zero K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

/-- 数域至少有一个无穷位，故该乘积在原点为零。 -/
theorem inverseCompletionFactor_zero : inverseCompletionFactor K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold inverseCompletionFactor
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

/-- 复无穷位的 Gamma 因子在实部为正时非零。 -/
theorem complexGamma_ne_zero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

/-- 由完备化的整函数去掉无穷位和多余的 s。
只用完备化在右半平面的公式，不需要函数方程或临界线无零结论。 -/
theorem regularizeOfCompletion (ξ : ℂ → ℂ) (hEntire : Differentiable ℂ ξ)
    (hξ : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s := by
  -- 乘以逆因子后 H 在原点为零，用差商填补除以 s 的可去奇点。
  set H : ℂ → ℂ := fun s => ξ s * inverseCompletionFactor K s with hH
  have hDiff : Differentiable ℂ H := hEntire.mul (differentiable_inverseCompletionFactor K)
  have hZero : H 0 = 0 := by simp [hH, inverseCompletionFactor_zero]
  have hQuot : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, hZero, sub_zero, sub_zero]
  have hSlope : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hDiff.differentiableOn)
  -- 在右半平面 s 和各个 Gamma 因子都非零，可逐一约去。
  have hAgreement : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have hpos : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at hpos
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => absDiscr_ne_zero K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos hpos
    have hC := complexGamma_ne_zero hpos
    rw [hQuot s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold inverseCompletionFactor
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  exact ⟨dslope H 0, hSlope, hAgreement⟩

end Goldbach.Compositum.Continuation
end FileRegularizedZeta

section FileQuotientInfinity
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 沿数域扩张比较无穷位因子

独立推导。沿用 RegularizedZeta 从 Alpöge、匿名合作者与 Claude 的
P.M33739 整理出的逆完备化因子。把一个复位分成两个实 Gamma 因子，
可直接在整函数中做乘法，负整数处也成立。
-/

namespace Goldbach.Quotient

open NumberField NumberField.InfinitePlace Complex
open Goldbach.Compositum.Continuation

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]

/-- 沿任意数域扩张，无穷位总数和复位数均不减。
实位可能变成复位，所以不对实位数单独作单调性断言。 -/
theorem signature_mono [Algebra k K] :
    nrRealPlaces k + nrComplexPlaces k ≤ nrRealPlaces K + nrComplexPlaces K ∧
    nrComplexPlaces k ≤ nrComplexPlaces K := by
  classical
  constructor
  · simpa only [card_eq_nrRealPlaces_add_nrComplexPlaces] using
      InfinitePlace.card_mono k K
  · have := Module.Finite.of_restrictScalars_finite ℚ k K
    -- 选取每个无穷位的一个延拓。限制回去即为原位，故这是单射。
    have hs : Function.Surjective (fun w : InfinitePlace K => w.comap (algebraMap k K)) :=
      comap_surjective
    choose lift hl using hs
    have hc (v : {w : InfinitePlace k // IsComplex w}) : IsComplex (lift v.1) := by
      apply IsComplex.of_comap (algebraMap k K)
      have he : (lift v.1).comap (algebraMap k K) = v.1 := hl _
      rw [he]
      exact v.2
    let f : {w : InfinitePlace k // IsComplex w} → {w : InfinitePlace K // IsComplex w} :=
      fun v => ⟨lift v.1, hc v⟩
    refine Fintype.card_le_of_injective f ?_
    intro v w h
    have e : lift v.1 = lift w.1 := congrArg Subtype.val h
    exact Subtype.ext ((hl v.1).symm.trans ((congrArg
      (fun u : InfinitePlace K => u.comap (algebraMap k K)) e).trans (hl w.1)))

/-- 判别式幂在整个复平面上非零。 -/
noncomputable def discrPower (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2)

/-- 判别式绝对值非零，故任何复指数也给出非零值。 -/
theorem discrPower_ne_zero (s : ℂ) : discrPower K s ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (absDiscr_ne_zero K))

/-- 把 Γℂ 分解为 Γℝ(s)Γℝ(s+1)，合并相同的幂。 -/
theorem inverseCompletionFactor_split (s : ℂ) :
    inverseCompletionFactor K s = (discrPower K s)⁻¹ *
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K + nrComplexPlaces K) *
      (Gammaℝ (s + 1))⁻¹ ^ nrComplexPlaces K := by
  unfold inverseCompletionFactor discrPower
  rw [cpow_neg, ← Gammaℝ_mul_Gammaℝ_add_one, mul_inv_rev, mul_pow, pow_add]
  ring

/-- 两个逆完备化因子之间的整乘子。指数均为自然数。 -/
noncomputable def infinityQuotient (s : ℂ) : ℂ :=
  discrPower k s * (discrPower K s)⁻¹ *
    (Gammaℝ s)⁻¹ ^ ((nrRealPlaces K + nrComplexPlaces K) -
      (nrRealPlaces k + nrComplexPlaces k)) *
    (Gammaℝ (s + 1))⁻¹ ^ (nrComplexPlaces K - nrComplexPlaces k)

/-- 判别式幂、逆 Gamma 及其平移的有限乘积是整函数。 -/
theorem infinityQuotient_entire : Differentiable ℂ (infinityQuotient k K) := by
  have hd (F : Type) [Field F] [NumberField F] : Differentiable ℂ (discrPower F) :=
    fun _ => (differentiableAt_id.div_const 2).const_cpow (Or.inl (absDiscr_ne_zero F))
  have hshift : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))
  exact (((hd k).mul ((hd K).inv (discrPower_ne_zero K))).mul
    (differentiable_Gammaℝ_inv.pow _)).mul (hshift.pow _)

/-- 正实部内，乘子中两个实 Gamma 因子均非零。 -/
theorem infinityQuotient_ne_zero {s : ℂ} (hs : 0 < s.re) : infinityQuotient k K s ≠ 0 := by
  have hs' : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (discrPower_ne_zero k s) (inv_ne_zero (discrPower_ne_zero K s)))
    (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs')))

/-- 全平面上的因子分解。在平凡零点处不作除法，只约去非零的判别式幂。 -/
theorem infinityQuotient_mul [Algebra k K] (s : ℂ) :
    infinityQuotient k K s * inverseCompletionFactor k s = inverseCompletionFactor K s := by
  obtain ⟨ht, hc⟩ := signature_mono k K
  have hpow {a b : ℕ} (h : a ≤ b) (x : ℂ) : x ^ b = x ^ (b - a) * x ^ a := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [inverseCompletionFactor_split, inverseCompletionFactor_split]
  unfold infinityQuotient
  rw [hpow ht (Gammaℝ s)⁻¹, hpow hc (Gammaℝ (s + 1))⁻¹]
  have hd := discrPower_ne_zero k s
  field_simp

end Goldbach.Quotient
end FileQuotientInfinity

section FileQuotientCritical
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 从全平面可去性到半条临界带

完备化数据的类型取自 Alpöge、匿名合作者与 Claude 的 P.M44861.w961512。
这里独立利用反射和无穷位整乘子，不调用原件的零点正定性理论。
只在最后的临界线判别中使用底域正实部零点的位置假设。详见 zeros/QPORT.md。
-/

namespace Goldbach.Quotient
open NumberField NumberField.InfinitePlace Complex
open Goldbach.Compositum.Continuation

/-- 原件 4452 的三个结论，明确保留为输入。 -/
structure Completes (F : Type) [Field F] [NumberField F] (X : ℂ → ℂ) : Prop where
  /-- 完备函数为整函数。 -/
  entire : Differentiable ℂ X
  /-- 关于中心 1/2 反射。 -/
  reflect : ∀ s : ℂ, X (1 - s) = X s
  /-- 与 Dedekind ζ 的公式只需在 Re(s)>1 成立。 -/
  value : ∀ s : ℂ, 1 < s.re → X s = s * (s - 1) * ((|(discr F : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    Gammaℝ s ^ nrRealPlaces F * Gammaℂ s ^ nrComplexPlaces F * dedekindZeta F s

variable {F k K : Type} [Field F] [NumberField F] [Field k] [NumberField k]
  [Field K] [NumberField K] {X Y A B : ℂ → ℂ}

/-- 只在原收敛域内约去判别式幂和所有 Gamma 因子。 -/
theorem Completes.clear (h : Completes F X) {s : ℂ} (hs : 1 < s.re) :
    X s * inverseCompletionFactor F s = s * (s - 1) * dedekindZeta F s := by
  have hp : 0 < s.re := by linarith
  have hd := discrPower_ne_zero F s
  unfold discrPower at hd
  have hr := Gammaℝ_ne_zero_of_re_pos hp
  have hc := complexGamma_ne_zero hp
  rw [h.value s hs, inverseCompletionFactor, cpow_neg, inv_pow, inv_pow]
  field_simp

/-- 完备化也给出封存模块需要的正则化函数。 -/
theorem Completes.regularizes (h : Completes F X) : ∃ Z, Regularizes F Z :=
  regularizeOfCompletion F X h.entire h.value

/-- 完备函数在绝对收敛域非零。 -/
theorem Completes.nonzero (h : Completes F X) {s : ℂ} (hs : 1 < s.re) : X s ≠ 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  have hn := mul_ne_zero (mul_ne_zero hs0 hs1) (zeta_ne_zero F hs)
  rw [← h.clear hs] at hn
  exact (mul_ne_zero_iff.mp hn).1

/-- 全平面上 X I = s Z，由收敛域上的等式和恒等定理推出。 -/
theorem Completes.mul_inverseCompletion (h : Completes F X) (ha : Regularizes F A) :
    X * inverseCompletionFactor F = id * A := by
  apply entire_ext (h.entire.mul (differentiable_inverseCompletionFactor F))
    (differentiable_id.mul ha.1)
  intro s hs
  rw [Pi.mul_apply, Pi.mul_apply, id_eq, h.clear hs, ha.2 s hs, mul_assoc]

/-- 在正实部，s 和所有逆完备化因子都不贡献零阶。 -/
theorem Completes.positive_order (h : Completes F X) (ha : Regularizes F A)
    {z : ℂ} (hz : 0 < z.re) : analyticOrderNatAt X z = analyticOrderNatAt A z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hi : inverseCompletionFactor F z ≠ 0 := by
    rw [inverseCompletionFactor_split]
    have hz' : 0 < (z + 1).re := by rw [add_re, one_re]; linarith
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (discrPower_ne_zero F z))
      (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))))
      (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz')))
  have hI := (differentiable_inverseCompletionFactor F).analyticAt z
  have hd : AnalyticAt ℂ id z := analyticAt_id
  have e := congrArg (fun f : ℂ → ℂ => analyticOrderAt f z) (h.mul_inverseCompletion ha)
  rw [analyticOrderAt_mul (h.entire.analyticAt z) hI, analyticOrderAt_mul hd (ha.1.analyticAt z),
    hI.analyticOrderAt_eq_zero.mpr hi, hd.analyticOrderAt_eq_zero.mpr hz0, add_zero, zero_add] at e
  unfold analyticOrderNatAt
  rw [e]

/-- 反射导数为 −1，所以反射保持重数。 -/
theorem Completes.order_reflect (h : Completes F X) (z : ℂ) :
    analyticOrderNatAt X z = analyticOrderNatAt X (1 - z) := by
  have ha : AnalyticAt ℂ (fun s : ℂ => 1 - s) z := analyticAt_const.sub analyticAt_id
  have hd : deriv (fun s : ℂ => 1 - s) z ≠ 0 := by
    rw [deriv_const_sub_id]
    simp
  have e := analyticOrderAt_comp_of_deriv_ne_zero (f := X) ha hd
  rw [show X ∘ (fun s : ℂ => 1 - s) = X from funext h.reflect] at e
  unfold analyticOrderNatAt
  rw [e]

/-- 从两个完备函数的整商构造原 ζ 的整商，乘上无穷位整乘子即可。 -/
theorem quotient_of_completed [Algebra k K] (hx : Completes k X) (hy : Completes K Y)
    (h : EntireDivides X Y) : EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g * infinityQuotient k K, hg.mul (infinityQuotient_entire k K), fun s hs => ?_⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  apply mul_left_cancel₀ (mul_ne_zero hs0 hs1)
  rw [Pi.mul_apply, mul_left_comm, ← hx.clear hs, ← hy.clear hs]
  calc
    _ = (g s * X s) * (infinityQuotient k K s * inverseCompletionFactor k s) := by ring
    _ = _ := by rw [he s hs, infinityQuotient_mul]

/-- 不用任何零点位置猜想。闭带 1/2 ≤ Re(z) ≤ 1 的重数比较是充要条件。
负实部与平凡零点由反射及整乘子处理。 -/
theorem quotient_iff_half_strip [Algebra k K] (hx : Completes k X) (hy : Completes K Y) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) ↔
    ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 →
      analyticOrderNatAt X z ≤ analyticOrderNatAt Y z := by
  constructor
  · intro h z hleft _
    obtain ⟨A, ha⟩ := hx.regularizes
    obtain ⟨B, hb⟩ := hy.regularizes
    have hp : 0 < z.re := by linarith
    rw [hx.positive_order ha hp, hy.positive_order hb hp]
    exact (regularized_quotient_iff ha hb).mp h z
  · intro h
    have hright (z : ℂ) (hz : 1 / 2 ≤ z.re) :
        analyticOrderNatAt X z ≤ analyticOrderNatAt Y z := by
      rcases le_or_gt z.re 1 with hle | hgt
      · exact h z hz hle
      have h0 : analyticOrderNatAt X z = 0 := by
        by_contra hn
        exact hx.nonzero hgt (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
      exact h0.trans_le (Nat.zero_le _)
    apply quotient_of_completed hx hy
    apply (entireDivides_iff_orders hx.entire hy.entire
      (fun _ hs => ⟨hx.nonzero hs, hy.nonzero hs⟩)).mpr
    intro z
    rcases le_or_gt (1 / 2) z.re with hz | hz
    · exact hright z hz
    rw [hx.order_reflect z, hy.order_reflect z]
    exact hright _ (by rw [sub_re, one_re]; linarith)

/-- 若底域的正则化 ζ 在正实部内仅可能在临界线上为零，
则只需比较临界线上的两个正则化零阶。上域不需要同样的零点定位。 -/
theorem quotient_iff_critical [Algebra k K] (hx : Completes k X) (hy : Completes K Y)
    (ha : Regularizes k A) (hb : Regularizes K B)
    (hbase : ∀ z : ℂ, 0 < z.re → A z = 0 → z.re = 1 / 2) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) ↔
    ∀ z : ℂ, z.re = 1 / 2 → analyticOrderNatAt A z ≤ analyticOrderNatAt B z := by
  constructor
  · exact fun h z _ => (regularized_quotient_iff ha hb).mp h z
  · intro h
    apply (quotient_iff_half_strip hx hy).mpr
    intro z hz _
    have hp : 0 < z.re := by linarith
    rw [hx.positive_order ha hp, hy.positive_order hb hp]
    by_cases h0 : analyticOrderNatAt A z = 0
    · exact h0.trans_le (Nat.zero_le _)
    exact h z (hbase z hp (apply_eq_zero_of_analyticOrderNatAt_ne_zero h0))

end Goldbach.Quotient
end FileQuotientCritical
