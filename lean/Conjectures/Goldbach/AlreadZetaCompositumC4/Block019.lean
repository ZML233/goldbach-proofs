import Conjectures.Goldbach.AlreadZetaCompositumC4.Block018
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block012
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block015
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Mathlib.MeasureTheory.Function.SimpleFunc
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block017
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block013

section FileRieszInvoice
/-!
SPDX-License-Identifier: Apache-2.0

# 叶费用和存下的较大行

固定一个单片和叶数。各步可以使用不同的局部数表，且可在看到截断后
才选择。先在同一截断处压掉两种进位误差，再用等差步长的平方和。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Arch.Carry
open Filter Finset Far
open scoped Classical

/-- 每次先合并存下的行和未占用叶子的费用。 -/
def debit (Z b d U V W : ℝ) :=
  (d^2 * U + (b-d)^2 * V + d*(b-d)*W) + d*(Z-d)*U

def weightSum (Z : ℝ) (J : ℕ) (a : ℕ → ℝ) :=
  ∑ k ∈ range J, (Z*a (k+1) + a (k+1)*(a k-a (k+1)))

theorem weightSum_nonneg {a : ℕ → ℝ} {Z : ℝ} {J : ℕ}
    (hz : 0 ≤ Z) (ha : Descending J a) : 0 ≤ weightSum Z J a := by
  apply sum_nonneg
  intro k hk
  obtain ⟨hd,hb⟩ := ha k (mem_range.mp hk)
  exact add_nonneg (mul_nonneg hz hd) (mul_nonneg hd (sub_nonneg.mpr hb))

theorem debit_le {Z b d U V W B δ : ℝ} (hz : 0 ≤ Z) (hd : 0 ≤ d) (hb : d ≤ b)
    (hu : U ≤ δ) (hv : V ≤ B) (hw : W ≤ δ) :
    debit Z b d U V W ≤ (b-d)^2 * B + (Z*d + d*(b-d))*δ := by
  rw [debit,show d^2 * U + (b-d)^2 * V + d*(b-d)*W + d*(Z-d)*U =
    (b-d)^2*V + (Z*d*U + d*(b-d)*W) by ring,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    (add_le_add (mul_le_mul_of_nonneg_left hu (mul_nonneg hz hd))
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hd (sub_nonneg.mpr hb))))

theorem total_le {a U V W : ℕ → ℝ} {Z B δ : ℝ} {J : ℕ}
    (hz : 0 ≤ Z) (ha : Descending J a)
    (h : ∀ k < J, U k ≤ δ ∧ V k ≤ B ∧ W k ≤ δ) :
    (∑ k ∈ range J, debit Z (a k) (a (k+1)) (U k) (V k) (W k)) ≤
      squares J a * B + weightSum Z J a * δ := by
  rw [squares,weightSum,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hd,hb⟩ := ha k (mem_range.mp hk)
  obtain ⟨hu,hv,hw⟩ := h k (mem_range.mp hk)
  exact debit_le hz hd hb hu hv hw

theorem scale_error {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) :
    r * (ε / (r+1)) < ε := by
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < r+1)]
  linarith only [he]

namespace Input

variable {G τ : Type*} [Group G] [Fintype G] {M : ℕ} [Fact M.Prime]
variable (P : Input G M)
variable [Fintype τ] [Nonempty τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

def invoice (Z : ℝ) (J : ℕ) (a V : ℕ → ℝ)
    (s : ℕ → Goldbach.Carry.Cyc.Fiber.Table G) :=
  ∑ k ∈ Finset.range J, debit Z (a k) (a (k+1)) (P.selfCharge c hc (s k)) (V k)
    (P.cellCharge c hc (s k))

theorem invoice_upper (hu : P.Uniform) (hopp : ∀ i g, P.j (c i*g) = -P.j g)
    (hs : P.S.lo < P.S.hi) {ε Z : ℝ} (he : 0 < ε) (hz : 0 ≤ Z)
    {J : ℕ} {a : ℕ → ℝ} (ha : Descending J a) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : ℕ → Goldbach.Carry.Cyc.Fiber.Table G)
      (V : ℕ → ℝ) (B : ℝ), (∀ k < J, P.Fits (s k) X ∧ V k ≤ B) →
      (P.atCut X).invoice c hc Z J a V s < squares J a * B + ε := by
  have hr := weightSum_nonneg hz ha
  have hd : 0 < ε / (weightSum Z J a+1) := by positivity
  filter_upwards [P.small_charges c hc hu hopp hs hd] with X hx s V B hb
  refine lt_of_le_of_lt ?_ (show squares J a * B + weightSum Z J a *
      (ε / (weightSum Z J a+1)) < squares J a * B + ε by linarith only [scale_error hr he])
  unfold invoice
  refine total_le (U := fun k => (P.atCut X).selfCharge c hc (s k)) (V := V)
    (W := fun k => (P.atCut X).cellCharge c hc (s k)) hz ha ?_
  intro k hk
  obtain ⟨ht,hv⟩ := hb k hk
  obtain ⟨hu',hw'⟩ := hx _ ht
  exact ⟨(le_abs_self _).trans hu'.le,hv,(le_abs_self _).trans hw'.le⟩

theorem invoice_level (hu : P.Uniform) (hopp : ∀ i g, P.j (c i*g) = -P.j g)
    (hs : P.S.lo < P.S.hi) {ε Z w : ℝ} (he : 0 < ε)
    {J : ℕ} (hj : 0 < J) (hw : 0 ≤ w) (hwz : w ≤ Z) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : ℕ → Goldbach.Carry.Cyc.Fiber.Table G)
      (V : ℕ → ℝ) (B : ℝ), (∀ k < J, P.Fits (s k) X ∧ V k ≤ B) →
      (P.atCut X).invoice c hc Z J (level Z w J) V s < (Z-w)^2/J * B + ε := by
  simpa only [level_squares Z w hj] using P.invoice_upper c hc hu hopp hs he
    (hw.trans hwz) (level_descending hj hw hwz)

end Input
end Goldbach.Cubic.Period.Arch.Carry

end

/-!
SPDX-License-Identifier: Apache-2.0

# 同标签不重叠时的实变量平方质量

各标签之间允许重叠。半开端点确保每个固定标签在每个实频率上至多读出
一片，故积分没有任何边界修正，也不要求振幅同号。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open MeasureTheory Finset
open scoped Classical

variable {G ι : Type*} [Fintype ι] {v : ι → Band G}

theorem tag_sq (h : DisjointTags v) (g : G) (u : ℝ) :
    (profile v g u)^2 = ∑ i, (readBand (v i) g u)^2 := by
  rw [profile,sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_eq_single_of_mem i (mem_univ i),sq]
  intro j _ hji
  by_cases hi : covers (v i) g u
  · have hj : ¬covers (v j) g u := by
      intro hj
      rcases h i j hji.symm (hi.1.trans hj.1.symm) with ht | ht
      · exact (lt_irrefl u) (hi.2.2.trans_le (ht.trans hj.2.1))
      · exact (lt_irrefl u) (hj.2.2.trans_le (ht.trans hi.2.1))
    simp only [readBand,ite_eq_right hj,mul_zero]
  · simp only [readBand,ite_eq_right hi,zero_mul]

def bandSquare (s : Band G) :=
  (Set.Ico s.lo s.hi).indicator (fun u : ℝ => s.amp^2 * (u^2)⁻¹)

theorem bandSquare_int (s : Band G) : Integrable (bandSquare s) := by
  rw [bandSquare,integrable_indicator_iff measurableSet_Ico,
    integrableOn_congr_set_ae Ico_ae_eq_Ioc]
  have hi : IntervalIntegrable (fun t : ℝ => (t^2)⁻¹) volume s.lo s.hi := by
    simp only [← one_div]
    refine intervalIntegral.intervalIntegrable_one_div (f := fun u : ℝ => u^2)
      ?_ (continuousOn_id.pow 2)
    rw [Set.uIcc_of_le s.ordered]
    exact fun u hu => pow_ne_zero 2 (s.pos.trans_le hu.1).ne'
  exact (hi.const_mul _).1

theorem bandSquare_eval (s : Band G) :
    (∫ u, bandSquare s u) = s.amp^2 * (1 / s.lo - 1 / s.hi) := by
  rw [bandSquare,integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le s.ordered,intervalIntegral.integral_const_mul,
    inv_sq s.pos (s.pos.trans_le s.ordered),one_div,one_div]

variable [Fintype G]

theorem sum_read (s : Band G) (u : ℝ) :
    (∑ g, (readBand s g u)^2) / u^2 = bandSquare s u := by
  rw [sum_eq_single_of_mem s.tag (mem_univ _)]
  · by_cases hw : u ∈ Set.Ico s.lo s.hi
    · rw [readBand,ite_eq_left (show covers s s.tag u from ⟨rfl,hw⟩),
        bandSquare,Set.indicator_of_mem hw,div_eq_mul_inv]
    · have h : ¬covers s s.tag u := fun hh => hw hh.2
      rw [readBand,ite_eq_right h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,
        bandSquare,Set.indicator_of_notMem hw]
  intro g _ hg
  have h : ¬covers s g u := fun hh => hg hh.1.symm
  rw [readBand,ite_eq_right h,zero_pow (by decide : (2:ℕ) ≠ 0)]

def sqRate (v : ι → Band G) (u : ℝ) := (∑ g, (profile v g u)^2) / u^2

theorem sqRate_eq (h : DisjointTags v) :
    sqRate v = fun u => ∑ i, bandSquare (v i) u := by
  funext u
  simp only [sqRate,tag_sq h]
  rw [sum_comm,Finset.sum_div]
  exact sum_congr rfl fun i _ => sum_read (v i) u

theorem sqRate_int (h : DisjointTags v) : Integrable (sqRate v) := by
  rw [sqRate_eq h]
  exact integrable_finsetSum univ (f := fun i => bandSquare (v i))
    (fun i _ => bandSquare_int _)

theorem sqRate_eval (h : DisjointTags v) : (∫ u, sqRate v u) = sqMass v := by
  rw [sqRate_eq h,sqMass_eq h,integral_finsetSum univ (f := fun i => bandSquare (v i))
    (fun i _ => bandSquare_int _)]
  exact sum_congr rfl fun i _ => bandSquare_eval _

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 有限槽表的可积性

只要求槽号在使用的有限范围内分段取值。实数轴其余部分可以任选一槽。
所有取值和测试都在抽象有限状态上组合，数表本身不须单调。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open MeasureTheory Finset Expand
open scoped Classical

variable {α β γ G ι : Type*}

def Step (x : ℝ → α) : Prop := ∃ f : SimpleFunc ℝ α, ∀ u, f u = x u

theorem step_const (v : α) : Step (fun _ => v) :=
  ⟨SimpleFunc.const ℝ v,fun _ => rfl⟩

theorem Step.map {x : ℝ → α} (hx : Step x) (g : α → β) : Step (fun u => g (x u)) := by
  obtain ⟨f,h⟩ := hx
  exact ⟨f.map g,fun u => by rw [SimpleFunc.map_apply,h]⟩

theorem Step.both {x : ℝ → α} {y : ℝ → β} (hx : Step x) (hy : Step y) (g : α → β → γ) :
    Step (fun u => g (x u) (y u)) := by
  obtain ⟨f,h⟩ := hx
  obtain ⟨f',h'⟩ := hy
  refine ⟨(f.map g).seq f',fun u => ?_⟩
  rw [SimpleFunc.seq_apply,SimpleFunc.map_apply,h,h']

theorem Step.comp {x : ℝ → α} (hx : Step x) {r : ℝ → ℝ} (hr : Measurable r) :
    Step (fun u => x (r u)) := by
  obtain ⟨f,h⟩ := hx
  exact ⟨f.comp r hr,fun u => h (r u)⟩

theorem step_sum [AddCommMonoid α] (I : Finset ι) (x : ι → ℝ → α) (h : ∀ i, Step (x i)) :
    Step (fun u => ∑ i ∈ I, x i u) := by
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using step_const (0:α)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a).both ih (· + ·)

theorem step_band (S : Band G) :
    Step (fun u g => readBand S g u) := by
  let t := Set.Ico S.lo S.hi
  let e := fun g => if S.tag = g then S.amp else 0
  refine ⟨SimpleFunc.piecewise t measurableSet_Ico (SimpleFunc.const ℝ e)
    (SimpleFunc.const ℝ 0),fun u => ?_⟩
  funext g
  by_cases h : u ∈ t
  · rw [SimpleFunc.piecewise_apply,ite_eq_left h,SimpleFunc.const_apply]
    simp only [e,readBand,covers,show S.lo ≤ u from h.1,show u < S.hi from h.2,and_true]
  · rw [SimpleFunc.piecewise_apply,ite_eq_right h,SimpleFunc.const_apply]
    change (0:ℝ) = readBand S g u
    exact (ite_eq_right (show ¬covers S g u from fun he => h he.2)).symm

theorem step_vector [Fintype ι] (v : ι → Band G) : Step (vector v) := by
  have he : vector v = fun u => ∑ i, fun g => readBand (v i) g u := by
    funext u g
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact step_sum _ (fun i u g => readBand (v i) g u) (fun i => step_band (v i))

theorem Step.integrable {f : ℝ → ℝ} (hf : Step f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hz : ∀ u ∉ Set.Ico a b, f u = 0) : Integrable (fun u => f u / u^2) := by
  obtain ⟨g,hg⟩ := hf
  have hm : Measurable f := (funext hg : ⇑g = f) ▸ g.measurable
  obtain ⟨B,hB⟩ := (g.finite_range.image (fun x : ℝ => |x|)).bddAbove
  have hb (u : ℝ) : |f u| ≤ B := hB ⟨g u,⟨u,rfl⟩,congrArg abs (hg u)⟩
  have hi : IntervalIntegrable (fun u : ℝ => 1/u^2) volume a b := by
    refine intervalIntegral.intervalIntegrable_one_div (f := fun u : ℝ => u^2)
      ?_ (continuousOn_id.pow 2)
    rw [Set.uIcc_of_le hab]
    exact fun u hu => pow_ne_zero 2 (ha.trans_le hu.1).ne'
  have hj : IntervalIntegrable (fun u => f u/u^2) volume a b := by
    simpa only [mul_one_div] using Density.weighted_integrable hm hb hi
  have he : (fun u => f u / u^2) = (Set.Ico a b).indicator (fun u => f u / u^2) := by
    funext u
    by_cases h : u ∈ Set.Ico a b
    · rw [Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem h,hz _ h,zero_div]
  rw [he,integrable_indicator_iff measurableSet_Ico,integrableOn_congr_set_ae Ico_ae_eq_Ioc]
  exact hj.1

theorem null_high {Q : Kernel G} (h : Bi Q) (y : G → ℝ) : Q 0 y = 0 := by
  have e := h 0 0 0 0 0 0
  have d := h 1 1 0 0 y 0
  have h0 : combine 0 0 (0:G → ℝ) 0 = 0 := by funext g; simp [combine]
  have h1 : combine 1 1 (0:G → ℝ) 0 = 0 := by funext g; simp [combine]
  have h2 : combine 1 1 y 0 = y := by funext g; simp [combine]
  rw [h0] at e
  rw [h1,h2] at d
  linarith only [e,d]

def On (a b : ℝ) (x : ℝ → G → ℝ) := ∀ u ∉ Set.Ico a b, x u = 0

theorem vector_on [Fintype ι] (v : ι → Band G) {a b : ℝ}
    (h : ∀ i, a ≤ (v i).lo ∧ (v i).hi ≤ b) : On a b (vector v) := by
  intro u hu
  funext g
  change ∑ i, readBand (v i) g u = 0
  refine sum_eq_zero fun i _ => ?_
  rw [readBand]
  exact ite_eq_right fun he => hu ⟨(h i).1.trans he.2.1,he.2.2.trans_le (h i).2⟩

variable {a b : ℝ} {Q : ℝ → Kernel G} {r : ℝ → ℝ}

theorem rate_integrable (hb : ∀ u, Bi (Q u)) (hq : Step Q)
    (hr : Measurable r) (ha : 0 < a) (hab : a ≤ b)
    {x y : ℝ → G → ℝ} (hx : Step x) (hy : Step y) (hs : On a b x) :
    Integrable (Expand.rate Q r x y) := by
  have hi := (hq.both hx (fun q v => q v)).both (hy.comp hr) (fun f v => f v)
  apply hi.integrable ha hab
  intro u hu
  rw [hs u hu]
  exact null_high (hb u) _

theorem complete (hb : ∀ u, Bi (Q u)) (hq : Step Q)
    (hr : Measurable r) (ha : 0 < a) (hab : a ≤ b)
    {x y : ℝ → G → ℝ} (hx : Step x) (hy : Step y) (hs : On a b x) (ht : On a b y) :
    Complete Q r x y :=
  ⟨rate_integrable hb hq hr ha hab hx hx hs,rate_integrable hb hq hr ha hab hy hy ht,
    rate_integrable hb hq hr ha hab hx hy hs,rate_integrable hb hq hr ha hab hy hx ht⟩

structure Table.FiniteSteps (s : Table G) : Prop where
  dd : Step s.diag
  oo : ∀ n ∈ s.terms, Step (s.off n)

theorem Table.ready [Fintype ι] {κ : Type*} [Fintype κ] {s : Table G} (hs : s.Regular)
    (ht : s.FiniteSteps) (v : ι → Band G) (w : κ → Band G) (ha : 0 < a) (hab : a ≤ b)
    (hv : ∀ i, a ≤ (v i).lo ∧ (v i).hi ≤ b) (hw : ∀ i, a ≤ (w i).lo ∧ (w i).hi ≤ b) :
    s.Ready (vector v) (vector w) := by
  refine ⟨complete hs.db ht.dd measurable_id ha hab (step_vector _) (step_vector _)
    (vector_on _ hv) (vector_on _ hw),?_⟩
  exact fun n hn => complete (hs.ob n hn) (ht.oo n hn) (measurable_id.div_const _)
    ha hab (step_vector _) (step_vector _) (vector_on _ hv) (vector_on _ hw)

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 单片自项的局部估计

当频率比至少为二时，半开单片不可能同时命中两个频率。
命中等频端只要一支单位向量的价格，不必控制总槽数。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Expand MeasureTheory Finset
open scoped Classical

variable {G τ : Type*} {Q : Kernel G} {S : Band G}

theorem null_low (h : Bi Q) (x : G → ℝ) : Q x 0 = 0 := by
  have e := null_high h 0
  have d := h 1 1 x 0 0 0
  have h1 : combine 1 1 (0:G → ℝ) 0 = 0 := by funext g; simp [combine]
  have h2 : combine 1 1 x 0 = x := by funext g; simp [combine]
  rw [h1,h2] at d
  linarith only [e,d]

theorem single_zero {u : ℝ} (h : u ∉ Set.Ico S.lo S.hi) : vector (single S) u = 0 :=
  vector_on (single S) (a := S.lo) (b := S.hi) (fun _ => ⟨le_rfl,le_rfl⟩) u h

theorem single_active [Fintype G] (h : S.amp = 1) {u : ℝ} (hu : u ∈ Set.Ico S.lo S.hi) :
    (∑ g, (vector (single S) u g)^2) = 1 := by
  rw [sum_eq_single S.tag]
  · simp only [vector,profile_single,readBand,ite_eq_left
      (show covers S S.tag u from ⟨rfl,hu⟩),h,one_pow]
  · intro g _ he
    rw [vector,profile_single,readBand,ite_eq_right
      (show ¬covers S g u from fun h₁ => he h₁.1.symm)]
    norm_num
  · simp

theorem no_self {n : ℕ} (hn : 2 ≤ n) (hs : S.hi ≤ 2*S.lo)
    {q : ℝ → Kernel G} (h : ∀ u, Bi (q u)) :
    contact n q (vector (single S)) (vector (single S)) = 0 := by
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz : 0 < (n:ℝ) := by linarith only [hp]
  have he (u : ℝ) :
      q u (vector (single S) u) (vector (single S) (u/n)) / u^2 = 0 := by
    by_cases hu : u ∈ Set.Ico S.lo S.hi
    · have h' : u/n ∉ Set.Ico S.lo S.hi := by
        intro h'
        exact (hu.2.trans_le hs).not_ge
          ((mul_le_mul_of_nonneg_right hp S.pos.le).trans
            (by rw [mul_comm]; exact (le_div_iff₀ hz).mp h'.1))
      rw [single_zero h',null_low (h u),zero_div]
    rw [single_zero hu,null_high (h u),zero_div]
  simp only [contact,he,integral_zero]

namespace Table
variable [Fintype G] (s : Table G) {k : ℝ}

/-- Only on the unit sphere is a bound needed. -/
def Ceiling (k : ℝ) : Prop :=
  ∀ u x, (∑ g, (x g)^2) = 1 → s.diag u x x / 2 ≤ k

theorem diag_limit (hr : s.Regular) (hf : s.FiniteSteps) (h : s.Ceiling k)
    (hk : 0 ≤ k) (ha : S.amp = 1) :
    equal s.diag (vector (single S)) (vector (single S)) / 2 ≤ k / S.lo := by
  let f := vector (single S)
  have hr' := Table.ready hr hf (single S) (single S) S.pos S.ordered
    (fun _ => ⟨le_rfl,le_rfl⟩) (fun _ => ⟨le_rfl,le_rfl⟩)
  have hi : Integrable (fun u => s.diag u (f u) (f u) / u^2) := hr'.dd.xx
  have hb := S.pos.trans_le S.ordered
  have hj : IntervalIntegrable (fun t : ℝ => (t^2)⁻¹) volume S.lo S.hi := by
    simp only [← one_div]
    refine intervalIntegral.intervalIntegrable_one_div (f := fun u : ℝ => u^2)
      ?_ (continuousOn_id.pow 2)
    rw [Set.uIcc_of_le S.ordered]
    exact fun u hu => pow_ne_zero 2 (S.pos.trans_le hu.1).ne'
  let B := (Set.Ico S.lo S.hi).indicator (fun u : ℝ => k * (u^2)⁻¹)
  have hm : Integrable B := by
    unfold B
    rw [integrable_indicator_iff measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (hj.const_mul k).1
  rw [equal,← integral_div]
  refine (integral_mono (hi.div_const 2) hm ?_).trans ?_
  · intro u
    dsimp only [B,f]
    by_cases hu : u ∈ Set.Ico S.lo S.hi
    · rw [Set.indicator_of_mem hu,div_right_comm,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h u _ (single_active ha hu)) (sq_nonneg u)
    rw [Set.indicator_of_notMem hu,single_zero hu,null_high (hr.db u),zero_div,zero_div]
  · unfold B
    rw [integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le S.ordered,intervalIntegral.integral_const_mul,
      inv_sq S.pos hb,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr hb.le)) hk

variable [Group G] [Fintype τ] [Nonempty τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

theorem width_depth (hs : S.hi ≤ 2*S.lo) (hu : S.amp = 1) :
    Family.width (single S) / (Fintype.card G:ℝ) * Family.depth (single S) ≤ 1/S.lo := by
  have hb := S.pos.trans_le S.ordered
  have hp : 0 < S.hi/S.lo := div_pos hb S.pos
  have h₁ : Real.log (S.hi/S.lo) ≤ 1 := by
    have ht := (div_le_iff₀ S.pos).mpr hs
    linarith only [Real.log_le_sub_one_of_pos hp,ht]
  have h₂ : (1:ℝ) ≤ Fintype.card G := by
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have h₃ : 1/S.hi ≤ 1/S.lo := one_div_le_one_div_of_le S.pos S.ordered
  simp only [Family.width,Family.depth,Fintype.sum_unique,single,Band.width,Band.depth,hu,one_mul]
  have h₄ := (div_le_one (zero_lt_one.trans_le h₂)).mpr (h₁.trans h₂)
  exact (mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr h₃)).trans
    (by rw [one_mul]; exact sub_le_self _ (by positivity))

theorem single_limit (hr : s.Regular) (hf : s.FiniteSteps) (h : s.Ceiling k)
    (hn : ∀ n ∈ s.terms, 2 ≤ n) (hk : 0 ≤ k) {m : ℝ} (hs : Small m S) :
    s.upper c hc (single S) ≤ (2+k)/S.lo := by
  have h₀ : s.fee (vector (single S)) (vector (single S)) = 0 :=
    sum_eq_zero fun n h' => no_self (hn n h') hs.short (hr.ob n h')
  have h₁ := single_bound c hc hs 0
  simp only [contribution,zero_mul,zero_div,add_zero,max_self] at h₁
  have h₂ := s.diag_limit hr hf h hk hs.unit
  have h₃ := width_depth hs.short hs.unit
  rw [Table.upper,polar,fee_eq,h₀,sub_zero,sub_zero]
  have hp := S.pos
  simp only [div_eq_mul_inv,mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,inv_pos.mpr hp]

end Table
end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 有限处数表由实际槽号给出

每个纤维独立选槽，只要求选出的整组槽号是有限值可测函数。
加性、对称性与可积性在这里从真实的局部数据推出。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open Goldbach.Cubic.Period
open Goldbach.Arithmetic.Contact
open Goldbach.Cyclotomic Goldbach.Cyclotomic.AtPrism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open NumberField Module MeasureTheory Finset Expand
open scoped Classical Pointwise

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Local
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {p n : ℕ} [Fact p.Prime]
variable (s : Port E p)

omit [IsGalois ℚ E] in
theorem bi_avg (g : Above E p → Kernel Gal(E/ℚ)) (h : ∀ q, Bi (g q)) :
    Bi (fun x y => placeAvg E p fun q => g q x y) := by
  let f (q : Above E p) : Kernel Gal(E/ℚ) := fun x y => (localDegree E p q:ℝ)*g q x y
  have h₁ (q) : Bi (f q) := (h q).scale _
  exact (bi_sum univ f h₁).div (finrank ℚ E)

theorem Port.bi (u : ℝ) : Bi (s.variationAt u) := by
  apply bi_avg (fun q x y =>
    spread (shifted (matrix E p s.family (s.level u) 0 q)) x y / 2)
  exact fun _ => (bi_spread _).div 2

theorem Port.symm (u : ℝ) (x y : Gal(E/ℚ) → ℝ) :
    s.variationAt u x y = s.variationAt u y x := by
  unfold Port.variationAt
  simp_rw [fun q => spread_symm (shifted (matrix E p s.family (s.level u) 0 q)) x y]

theorem Port.step (h : Step s.level) : Step s.variationAt :=
  h.map (fun v x y => placeAvg E p (fun q =>
    spread (shifted (matrix E p s.family v 0 q)) x y / 2))

theorem Port.step_bill (h : Step s.level) : Step s.bill :=
  h.map (fun v => equalValue E p s.family v)

theorem Port.bill_zero (u : ℝ) : s.bill u 0 = 0 := by
  rw [Port.bill,← equalValue_eq,diagonalRead]
  simp [placeAvg,mixed]

theorem Link.bi (l : Link E n) (u : ℝ) : Bi (l.evaluate u) := by
  let K := matrix E l.prime.val l.port.family (l.port.level u) l.gap
  have h : l.evaluate u = crossRead E l.prime.val K :=
    funext fun x => funext fun y =>
      (crossValue_eq E l.prime.val l.port.family (l.port.level u) l.gap x y).symm
  rw [h]
  exact bi_avg (fun q => mixed (shifted (K q))) (fun _ => bi_mixed _)

theorem Link.step (l : Link E n) (h : Step l.port.level) : Step l.evaluate :=
  h.map (fun v => crossValue E l.prime.val l.port.family v l.gap)

end Local

section Extension
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (s : Slots E M)

structure Slots.Piecewise : Prop where
  main : Step s.ram.level
  rest : ∀ p, Step (s.port p).level
  side : ∀ n (hn : n ∈ s.terms), Step (s.link n hn).port.level

theorem Slots.regular : (s.toTable F E M).Regular := by
  constructor
  · intro u
    exact ((bi_spread _).div 2).add
      (bi_sum univ (fun p : s.other => (s.port p).variationAt u)
        (fun p => (s.port p).bi u))
  · intro u x y
    change s.diagonalAt F E M u x y = s.diagonalAt F E M u y x
    rw [Slots.diagonalAt,Slots.diagonalAt,spread_symm _ x y]
    exact congrArg _ (sum_congr rfl fun p _ => (s.port p).symm u x y)
  · intro n hn u
    change n ∈ s.terms at hn
    change Bi (if h : n ∈ s.terms then (s.link n h).evaluate u else fun _ _ => 0)
    rw [dite_eq_left hn]
    exact (s.link n hn).bi u

theorem Slots.table_step (h : s.Piecewise E M) : (s.toTable F E M).FiniteSteps := by
  constructor
  · have he : (s.toTable F E M).diag = fun u =>
        (fun x y => spread (capKernel F E M) x y / 2) +
        ∑ p : s.other, (s.port p).variationAt u := by
      funext u x y
      simp only [Slots.toTable,Slots.diagonalAt,Pi.add_apply,Finset.sum_apply]
    rw [he]
    exact (step_const _).both
      (step_sum univ (fun p : s.other => (s.port p).variationAt)
        (fun p => (s.port p).step (h.rest p))) (· + ·)
  · intro n hn
    change n ∈ s.terms at hn
    have he : (s.toTable F E M).off n = (s.link n hn).evaluate := by
      funext u
      change (if h : n ∈ s.terms then (s.link n h).evaluate u else fun _ _ => 0) = _
      rw [dite_eq_left hn]
    rw [he]
    exact (s.link n hn).step (h.side n hn)

theorem Slots.actual_step (h : s.Piecewise E M) : Step (s.actualAt E M) := by
  have he : s.actualAt E M = fun u => s.ram.bill u + ∑ p : s.other, (s.port p).bill u := by
    funext u x
    simp only [Slots.actualAt,Pi.add_apply,Finset.sum_apply]
  rw [he]
  exact (s.ram.step_bill h.main).both
    (step_sum univ (fun p : s.other => (s.port p).bill) fun p =>
      (s.port p).step_bill (h.rest p)) (· + ·)

theorem Slots.actual_zero (u : ℝ) : s.actualAt E M u 0 = 0 := by
  simp only [Slots.actualAt,Port.bill_zero,Finset.sum_const_zero,add_zero]

end Extension
end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 真实费用与放大后的二次型

进位和单片不作逐项比较。先对每个存储行或初始叶行用等频上界，
再把两种行合计为一笔费用。跨频值未发生任何改变。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Carry (Input debit)
open NumberField Module MeasureTheory Finset
open scoped Classical Pointwise

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable {M : ℕ} [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {a b : ℝ} {ι τ : Type*} [Fintype ι] [Fintype τ]
variable (s : Slots E M)

def Slots.realCost (x : ℝ → Gal(E/ℚ) → ℝ) := ∫ u, s.actualAt E M u (x u) / u^2

theorem Slots.real_int (hs : s.Piecewise E M) {x : ℝ → Gal(E/ℚ) → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hx : Step x) (hv : On a b x) :
    Integrable (fun u => s.actualAt E M u (x u) / u^2) := by
  have h := (s.actual_step E M hs).both hx (fun f y => f y)
  apply h.integrable ha hab
  intro u hu
  rw [hv u hu,s.actual_zero]

theorem Slots.cost_le (hd : ¬ (M:ℤ) ∣ discr F) (hs : s.Piecewise E M)
    {x : ℝ → Gal(E/ℚ) → ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : Step x) (hv : On a b x) :
    s.realCost x ≤ equal (s.toTable F E M).diag x x / 2 := by
  have ht := s.table_step F E M hs
  have hr := s.regular F E M
  have hi : Integrable (fun u => (s.toTable F E M).diag u (x u) (x u) / u^2) :=
    rate_integrable hr.db ht.dd measurable_id ha hab hx hx hv
  rw [Slots.realCost,equal,← integral_div]
  refine integral_mono (s.real_int hs ha hab hx hv) (hi.div_const 2) (fun u => ?_)
  change s.actualAt E M u (x u) / u^2 ≤ (s.toTable F E M).diag u (x u) (x u) / u^2 / 2
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (s.upper F E M hd u (x u)) (sq_nonneg _)

variable (F)
variable (c : τ → Gal(E/ℚ)) (hc : ∀ i, c i*c i = 1)

def Slots.actual (v : ι → Band Gal(E/ℚ)) :=
  archGamma c hc v + Family.width v / (Fintype.card Gal(E/ℚ):ℝ) * Family.depth v +
    s.realCost (vector v) - (s.toTable F E M).fee (vector v) (vector v)

theorem Slots.dominated (hd : ¬ (M:ℤ) ∣ discr F) (hs : s.Piecewise E M)
    (v : ι → Band Gal(E/ℚ)) (ha : 0 < a) (hab : a ≤ b)
    (hv : ∀ i, a ≤ (v i).lo ∧ (v i).hi ≤ b) :
    s.actual F c hc v ≤ (s.toTable F E M).upper c hc v := by
  have ht := s.cost_le hd hs ha hab (step_vector v) (vector_on v hv)
  rw [Slots.actual,Table.upper,Table.polar]
  simp only [Table.fee_eq]
  have ex : Family.depth v / (Fintype.card Gal(E/ℚ):ℝ) * Family.width v =
      Family.width v / (Fintype.card Gal(E/ℚ):ℝ) * Family.depth v := by ring
  rw [ex]
  linarith only [ht]

theorem Slots.packet (hd : ¬ (M:ℤ) ∣ discr F) (hs : s.Piecewise E M)
    (P : Input Gal(E/ℚ) M) {Z b₀ d : ℝ} (hd₀ : 0 ≤ d) (hdz : d ≤ Z) :
    s.actual F c hc (node P.S P.table.band b₀ d) +
        d*(Z-d) * s.actual F c hc P.bands ≤
      debit Z b₀ d (P.selfCharge c hc (s.toTable F E M))
        ((s.toTable F E M).upper c hc (single P.S)) (P.cellCharge c hc (s.toTable F E M)) := by
  have ha := P.S.pos
  have hb := P.S.ordered.trans P.setup.cut
  have hr := s.regular F E M
  have hi := Table.ready hr (s.table_step F E M hs) P.bands (single P.S) ha hb
    P.bounds (fun _ => ⟨le_rfl,P.setup.cut⟩)
  have hv (i : Unit ⊕ P.table.Index) :
      P.S.lo ≤ (node P.S P.table.band b₀ d i).lo ∧
      (node P.S P.table.band b₀ d i).hi ≤ P.X := by
    cases i with
    | inl k => exact ⟨le_rfl,P.setup.cut⟩
    | inr k => exact P.range k
  refine (add_le_add (s.dominated F c hc hd hs _ ha hb hv)
    (mul_le_mul_of_nonneg_left (s.dominated F c hc hd hs _ ha hb P.bounds)
      (mul_nonneg hd₀ (sub_nonneg.mpr hdz)))).trans_eq ?_
  rw [Table.stored _ c hc hr P.S P.table.band hi]
  rfl

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 实际高行与进位叶在全体有限处的共同上界

选定切口再选每次的槽表，以确定价格。不同的取小步骤不必共享
素位或槽号。单片上界只需独立于截断与具体槽号。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField Filter Finset
open Goldbach.Cyclotomic
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Carry (Input)
open scoped Classical Pointwise

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)

omit [IsGalois ℚ E] in
theorem reflection (φ : E →+* ℂ) :
    conjugation F E M φ * conjugation F E M φ = 1 := by
  simpa only [mul_one] using (conjugation_involutive F E M φ 1)

/-- A single real label before we enlarge the cutoff. -/
structure Slice (E : Type) [Field E] [NumberField E] (M : ℕ) where
  S : Band Gal(E/ℚ)
  large : 7 ≤ M
  unit : S.amp = 1
  short : S.hi ≤ 2*S.lo
  active : S.lo < S.hi

variable (s : Slice E M)
def Slice.turn := (tags F E M s.S.tag).2⁻¹

def Slice.beginning : Input Gal(E/ℚ) M where
  S := s.S
  j := mark F E M (s.turn F E M)
  X := s.S.hi
  setup := ⟨s.large,s.S.pos,s.S.ordered,s.short,le_rfl⟩
  unit := s.unit
  principal := Goldbach.Carry.Cyc.Fiber.principal F E M s.S.tag

def Slice.fit (X : ℝ) (T : Slots E M) : Prop :=
  T.Piecewise E M ∧ Raw.Covers ⌊X/s.S.lo⌋₊ T.terms

def Slice.singleCost (T : Slots E M) :=
  (T.toTable F E M).upper (conjugation F E M) (reflection F E M) (single s.S)

def Slice.saved (X Z : ℝ) (J : ℕ) (a : ℕ → ℝ) (T : ℕ → Slots E M) :=
  let P := (s.beginning F E M).atCut X
  ∑ k ∈ range J, ((T k).actual F (conjugation F E M) (reflection F E M)
    (node P.S P.table.band (a k) (a (k+1))) +
    a (k+1)*(Z-a (k+1))*(T k).actual F (conjugation F E M) (reflection F E M) P.bands)

include hd in
theorem Slice.upper {ε Z w : ℝ} (he : 0 < ε)
    {J : ℕ} (hj : 0 < J) (hw : 0 ≤ w) (hwz : w ≤ Z) :
    ∀ᶠ X : ℝ in atTop, ∀ (T : ℕ → Slots E M) (B : ℝ),
    (∀ k < J, s.fit E M X (T k) ∧ s.singleCost F E M (T k) ≤ B) →
      s.saved F E M X Z J (level Z w J) T < (Z-w)^2/J * B + ε := by
  let P := s.beginning F E M
  let c := conjugation F E M
  have hu : P.Uniform := uniform F E M hd (s.turn F E M)
  have ho : ∀ i g, P.j (c i*g) = -P.j g := opposite F E M (s.turn F E M)
  have hs : P.S.lo < P.S.hi := s.active
  filter_upwards [P.invoice_level c (reflection F E M) hu ho hs he hj hw hwz]
    with X hx T B h
  specialize hx (fun k => (T k).toTable F E M) (fun k => s.singleCost F E M (T k)) B
    (fun k hk => ⟨⟨(T k).aligned F E M hd (s.turn F E M),(h k hk).1.2⟩,(h k hk).2⟩)
  refine lt_of_le_of_lt ?_ hx
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  have h₁ := (level_descending hj hw hwz k hk').1
  have h₂ : level Z w J (k+1) ≤ Z := by
    rw [level]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (sub_nonneg.mpr hwz) (Nat.cast_nonneg _)))
  exact (T k).packet F c (reflection F E M) hd (h k hk').1.1 (P.atCut X) h₁ h₂

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 所有单片共用的价格上界

先固定圆分扩张，有限处上界只依赖两个实际域参数。
实切口、频率槽编号、列入的素数或素数幂数目都不影响上界。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField Filter Finset
open Goldbach.Cyclotomic Goldbach.Cyclotomic.AtPrism
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open scoped Classical Pointwise

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime]

def cellBound := max 0 (capConstant E M + badConstant E)

omit [Fact M.Prime] in
theorem cellBound_nonneg : 0 ≤ cellBound E M := le_max_left _ _

omit [IsGalois ℚ E] in
theorem Slots.gap (s : Slots E M) (n : ℕ) (h : n ∈ s.terms) : 2 ≤ n := by
  have he := (s.link n h).ratio
  rw [← he]
  exact (s.link n h).prime.property.two_le.trans
    (Nat.le_self_pow (s.link n h).pos.ne' _)

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F E]
  [IsCyclotomicExtension {M} F E]

theorem Slots.ceiling (s : Slots E M) : (s.toTable F E M).Ceiling (cellBound E M) := by
  intro u x hx
  have h₁ := cap_ceiling F E M x
  have h₂ := spread_sum_ceiling E s.other (fun p => (s.port p).family)
    (fun p => (s.port p).level u) x
  rw [hx,mul_one] at h₁ h₂
  change s.diagonalAt F E M u x x / 2 ≤ _
  rw [Slots.diagonalAt,add_div,quarters,Finset.sum_div]
  exact (add_le_add h₁ h₂).trans (le_max_right _ _)

variable (s : Slice E M)

theorem Slice.single_le (T : Slots E M) (hs : T.Piecewise E M) :
    s.singleCost F E M T ≤ (2+cellBound E M)/s.S.lo :=
  (T.toTable F E M).single_limit (conjugation F E M) (reflection F E M)
    (T.regular F E M) (T.table_step F E M hs) (T.ceiling E M F) (T.gap E M)
    (cellBound_nonneg E M) (s.beginning F E M).small

theorem Slice.estimate (hd : ¬ (M:ℤ) ∣ discr F)
    {ε Z w : ℝ} (he : 0 < ε) {J : ℕ} (hj : 0 < J) (hw : 0 ≤ w) (hwz : w ≤ Z) :
    ∀ᶠ X : ℝ in atTop, ∀ T : ℕ → Slots E M, (∀ k < J, s.fit E M X (T k)) →
      s.saved F E M X Z J (level Z w J) T <
        Z^2/J * (2+cellBound E M) * (1/s.S.lo) + ε := by
  filter_upwards [s.upper F E M hd he hj hw hwz] with X hx T ht
  have h := hx T ((2+cellBound E M)/s.S.lo)
    (fun k hk => ⟨ht k hk,s.single_le E M F _ (ht k hk).1⟩)
  have hk := cellBound_nonneg E M
  have hp := s.S.pos
  have hsq : (Z-w)^2 ≤ Z^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hwz) (sub_le_self _ hw) _
  refine h.trans_le ?_
  rw [mul_assoc (Z^2 / (J:ℝ)),mul_one_div]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hsq (Nat.cast_nonneg J)) (by positivity)) le_rfl

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 截断只选一次

任意有限组切口共用同一个 X。不同标签、步骤和 X 处的有限素位
可以独立变化。空切口在求和前删去，不需要作零宽度的严格进位。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open scoped Classical Pointwise

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] {m : ℕ}

theorem level_weight (m : ℕ) : (∑ i : Fin m, 1 / (2:ℝ)^i.val) ≤ 2 := by
  let f (k : ℕ) := 2 / (2:ℝ)^k
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / (2:ℝ)^i)]
  have he (i : ℕ) : 1/(2:ℝ)^i = f i - f (i+1) := by
    unfold f
    rw [pow_succ]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp_rw [he]
  rw [sum_range_sub']
  have hp : 0 ≤ f m := by unfold f; positivity
  exact (sub_le_self _ hp).trans_eq (by simp [f])

theorem active_length (U : Finset (ρ × Fin m)) (a : U → ℝ)
    (ha : ∀ i, (2:ℝ)^i.val.2.val ≤ a i) :
    (∑ i, 1/a i) ≤ 2 * (Fintype.card ρ:ℝ) := by
  let f (z : ρ × Fin m) := 1/(2:ℝ)^z.2.val
  calc
    _ ≤ ∑ i : U, f i.val := sum_le_sum fun i _ =>
      one_div_le_one_div_of_le (by positivity) (ha i)
    _ = ∑ i ∈ U, f i := sum_coe_sort U f
    _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun i _ _ => by unfold f; positivity)
    _ ≤ ∑ _ : ρ, (2:ℝ) := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun r _ => level_weight m
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)

include hd in
theorem paid_rows (s : ι → Slice E M)
    {w : ι → ℝ} {ε Z : ℝ} (he : 0 < ε) {J : ℕ} (hj : 0 < J)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ Z) :
    ∀ᶠ X : ℝ in atTop, ∀ T : ι → ℕ → Slots E M,
      (∀ i k, k < J → (s i).fit E M X (T i k)) →
      (∑ i, (s i).saved F E M X Z J (level Z (w i) J) (T i)) <
        Z^2/J * (2+cellBound E M) * (∑ i, 1/(s i).S.lo) + ε := by
  let e := ε / ((Fintype.card ι:ℝ)+1)
  have hpos : 0 < e := by unfold e; positivity
  have h := eventually_all.mpr fun i =>
    (s i).estimate E M F hd hpos hj (hw i).1 (hw i).2
  filter_upwards [h] with X hX T ht
  refine lt_of_le_of_lt (sum_le_sum fun i _ => (hX i (T i) (ht i)).le) ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have he' := Goldbach.Cubic.Period.Arch.Carry.scale_error
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) he
  exact add_lt_add_of_le_of_lt le_rfl he'

include hd in
theorem paid_lifts (U : Finset (ρ × Fin m)) (s : U → Slice E M)
    (ha : ∀ i, (2:ℝ)^i.val.2.val ≤ (s i).S.lo)
    {w : U → ℝ} {ε L H : ℝ} (he : 0 < ε) {J : ℕ} (hj : 0 < J)
    (hb : 2 * (2+cellBound E M) * H^2 ≤ J) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L*H) :
    ∀ᶠ X : ℝ in atTop, ∀ T : U → ℕ → Slots E M,
      (∀ i k, k < J → (s i).fit E M X (T i k)) →
      (∑ i, (s i).saved F E M X (L*H) J (level (L*H) (w i) J) (T i)) <
        (Fintype.card ρ:ℝ) * L^2 + ε := by
  have hp : 0 < (J:ℝ) := by exact_mod_cast hj
  have hf := cellBound_nonneg E M
  have hc : (L*H)^2 / (J:ℝ) * (2+cellBound E M) * (2*Fintype.card ρ) ≤
      (Fintype.card ρ:ℝ) * L^2 := by
    have ht := mul_le_mul_of_nonneg_right hb
      (show 0 ≤ (Fintype.card ρ:ℝ)*L^2 by positivity)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [ht]
  filter_upwards [paid_rows F E M hd s he hj hw] with X hX T ht
  refine (hX T ht).trans_le (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (active_length U (fun i => (s i).S.lo) ha)
    (by positivity)).trans hc

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 统一放大后还原原测试

所有振幅使用同一因子。归一化前先给任意两族一个自然数上限，
以便实频率测试可以用同一张有限素数幂表，空族也允许。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open scoped Classical

variable {G ι κ : Type} [Fintype ι] [Fintype κ]

theorem envelope (v : ι → Band G) (w : κ → Band G) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, (v i).hi ≤ (n:ℝ)*(w j).lo := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨a,ha⟩ := exists_nat_ge ((v i).hi / (w j).lo)
  filter_upwards [eventually_ge_atTop a] with n hn
  exact (div_le_iff₀ (w j).pos).mp (ha.trans (by exact_mod_cast hn))

omit [Fintype ι] in
theorem disjoint_scale (v : ι → Band G) (hv : DisjointTags v) (b : ℝ) :
    DisjointTags (times b v) := fun i j hij h => hv i j hij h

theorem sq_scale (v : ι → Band G) (b : ℝ) :
    sqMass (times b v) = b^2 * sqMass v := square_boost b v

theorem take_residual [Group G] [Fintype G] [DecidableEq G] (sh : G → ℕ → ℝ)
    (K : ℕ) (v : ι → Band G) (b : ℝ) :
    Family.residual sh K (times b v) = b^2 * Family.residual sh K v :=
  residual_boost sh K b v

/-- 同一放大值下的留行及储存费用可以直接相加。 -/
theorem end_price {u v R C J L δ D : ℝ} (hJ : 0 < J) (hL : 0 < L)
    (upper : u / J ≤ L^2 * (C - R)) (saved : v ≤ J*L^2 + δ)
    (lower : -(J*L^2*D) ≤ u + v) :
    R ≤ C + 1 + D + δ/(J*L^2) := by
  have h := (div_le_iff₀ hJ).mp upper
  rw [← sub_le_iff_le_add',le_div_iff₀ (show 0 < J*L^2 by positivity)]
  linarith only [h,saved,lower]

/-- 终端只需任意小余量。余量可在固定乘数和扩域以后选择。 -/
theorem end_price_close {R C D : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → R ≤ C + 1 + D + ε) : R ≤ C + 1 + D := by
  by_contra! hh
  have hk := h ((R - (C+1+D))/2) (by linarith)
  linarith

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 最终保留行的等频费用

底域轮廓沿圆分纤维恒定。先在每个频率按纤维数归一化，再积分。
控制常数于是仅依赖于底域，和放大倍数、切口及素位槽号均无关。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField MeasureTheory Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cyclotomic
open scoped Classical

variable {G ι : Type*} [Fintype ι]

theorem band_range (v : ι → Band G) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ i, a ≤ (v i).lo ∧ (v i).hi ≤ b := by
  have h (s : Finset ι) :
      ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ i ∈ s, a ≤ (v i).lo ∧ (v i).hi ≤ b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,one_pos,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a,b,ha,hab,h⟩ := ih
      refine ⟨min a (v i).lo,max b (v i).hi,lt_min ha (v i).pos,
        (min_le_left _ _).trans (hab.trans (le_max_left _ _)),?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨min_le_right _ _,le_max_right _ _⟩
      exact ⟨(min_le_left _ _).trans (h _ hj).1,(h _ hj).2.trans (le_max_left _ _)⟩
  obtain ⟨a,b,ha,hab,h⟩ := h univ
  exact ⟨a,b,ha,hab,fun i => h i (mem_univ _)⟩

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable {M : ℕ} [Fact M.Prime] [IsCyclotomicExtension {M} F E]

def raised (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois ℚ F] (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
    (v : ι → Band Gal(F/ℚ)) (u : ℝ) :=
  basePull F E M (vector v u)

variable (v : ι → Band Gal(F/ℚ)) (s : Slots E M)

theorem Slots.raised_int (hs : s.Piecewise E M) :
    Integrable (fun u => s.actualAt E M u (raised F E M v u) / u^2) := by
  obtain ⟨a,b,ha,hab,h⟩ := band_range v
  exact s.real_int hs ha hab ((step_vector v).map (basePull F E M)) (by
    intro u hu
    change basePull F E M (vector v u) = 0
    rw [vector_on v h u hu]
    rfl)

theorem Slots.ground_le (hd : ¬ (M:ℤ) ∣ discr F) (hs : s.Piecewise E M)
    (hv : DisjointTags v) :
    s.realCost (raised F E M v) / (M-1:ℝ) ≤ badConstant F * sqMass v := by
  rw [Slots.realCost,← integral_div,← sqRate_eval hv,← integral_const_mul]
  refine integral_mono ((s.raised_int v hs).div_const _)
    ((sqRate_int hv).const_mul _) (fun u => ?_)
  change s.actualAt E M u (raised F E M v u) / u^2 / (M-1:ℝ) ≤
    badConstant F * sqRate v u
  rw [div_right_comm,sqRate,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
  exact (div_le_div_of_nonneg_right (s.upper F E M hd u _) (Goldbach.Cyclotomic.width_pos M).le).trans
    (s.base_bound F E M hd u (vector v u))

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 最终保留行沿实际圆分扩张投回底域

给定有限非负带族，取圆分坐标的全部副本，不能只选一个代表。
先对等频项用底域的分离元，再对异频项保留非分歧素数幂。
归一化因子是单位群阶，所有实测值在同一张局部表上读取。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField MeasureTheory Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cyclotomic
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)

def copyIndex : Gal(F/ℚ) × (ZMod M)ˣ ≃ Gal(E/ℚ) :=
  (galEquiv F E M hd).toEquiv.symm

variable {ι τ : Type} [Fintype ι] (v : ι → Band Gal(F/ℚ))

omit [IsGalois ℚ E] in
theorem copied_profile :
    vector (copies (copyIndex F E M hd) v) = raised F E M v := by
  funext u g
  rw [vector,copies_profile]
  rfl

theorem copied_mean :
    let u := copies (copyIndex F E M hd) v
    Family.width u / (Fintype.card Gal(E/ℚ):ℝ) * Family.depth u / (M-1:ℝ) =
      Family.width v * Family.depth v / (Fintype.card Gal(F/ℚ):ℝ) := by
  have h := copies_main (copyIndex F E M hd) v v
  rw [units_cast M] at h
  dsimp only
  rw [div_mul_eq_mul_div,h,mul_div_cancel_left₀ _ (Goldbach.Cyclotomic.width_pos M).ne']

variable (s : Slots E M) (K : ℕ)

include hd in
theorem retained_fee (hv : ∀ i, 0 ≤ (v i).amp)
    (hc : Goldbach.Carry.Cyc.Raw.Covers (Return.bandCut v v) s.terms) :
    Family.cost (primeShare F) K v v 1 ≤
      (s.toTable F E M).fee (raised F E M v) (raised F E M v) / (M-1:ℝ) :=
  Return.slots_cost_cut F E M hd s v v K hv hv hc

variable [Fintype τ] [Nonempty τ] (c : τ → Gal(E/ℚ)) (hi : ∀ i, c i*c i = 1)

omit [Nonempty τ] in
/-- 底域剩余项以负号进入上界。 -/
theorem terminal (hs : s.Piecewise E M) (hv : ∀ i, 0 ≤ (v i).amp)
    (hx : DisjointTags v)
    (hc : Goldbach.Carry.Cyc.Raw.Covers (Return.bandCut v v) s.terms) :
    let u := copies (copyIndex F E M hd) v
    s.actual F c hi u / (M-1:ℝ) ≤
      archGamma c hi u / (M-1:ℝ) + badConstant F * sqMass v -
        Family.residual (primeShare F) K v := by
  have he := s.ground_le v hd hs hx
  have hf := retained_fee F E M hd v s K hv hc
  have hm := copied_mean F E M hd v
  dsimp only at hm ⊢
  rw [Slots.actual,copied_profile,sub_div,add_div,add_div,hm,Family.residual]
  linarith only [he,hf]

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 有限留行与全部储存行共用一个实切口

底域的测试固定后，上方域的选择、叶数和级数均可依赖测试。
各张表允许依赖于切口。给定任意小的余量，先令全部储存行同时达标，
再从无界的可用切口中选一个，绝不交换两个不一致的子列。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Quotient.Window (primeShare)
open Goldbach.Cyclotomic
open scoped Classical Pointwise

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)

/-- 底域的常数只需覆盖等频费用。 -/
def rateCost := 2 + max (2 * badConstant F) 0

theorem rateCost_pos : 0 < rateCost F := by
  unfold rateCost
  have h := le_max_right (2 * badConstant F) 0
  linarith

variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (K : ℕ)

def finalBand (L : ℝ) :=
  copies (copyIndex F E M hd) (times L (Dyadic.steps t r hr))

def cutsEnough (L : ℝ) (T : Slots E M) :=
  T.Piecewise E M ∧
    Goldbach.Carry.Cyc.Raw.Covers (Return.bandCut (times L (Dyadic.steps t r hr))
      (times L (Dyadic.steps t r hr))) T.terms

theorem final_gamma (L : ℝ) :
    let u := finalBand F E M hd t r hr L
    archGamma (conjugation F E M) (reflection F E M) u / (M-1:ℝ) +
      badConstant F * sqMass (times L (Dyadic.steps t r hr)) ≤ L^2 * (rateCost F * m) := by
  let e := copyIndex F E M hd
  let v := times L (Dyadic.steps t r hr)
  have hu := copies_sqMass_div e v
  have h := (Dyadic.copies_sharp (e := e) (t := t) (r := r) (hr := hr)
    (c := conjugation F E M) (hc := reflection F E M) L (2*badConstant F)).2.2
  change contribution (conjugation F E M) (reflection F E M) (2*badConstant F)
    (copies e v) / (Fintype.card (ZMod M)ˣ : ℝ) ≤ L^2 * (rateCost F * m) at h
  rw [contribution,add_div,div_right_comm (2 * badConstant F * _) 2,
    mul_div_assoc (2 * badConstant F),hu,units_cast M] at h
  change archGamma (conjugation F E M) (reflection F E M) (copies e v) / (M-1:ℝ) +
    badConstant F * sqMass v ≤ _
  linarith only [h]

/-- 末端目标中的主项、有限处与无穷处均使用实际积分。 -/
theorem final_upper {L : ℝ} (hL : 0 ≤ L) (T : Slots E M)
    (h : cutsEnough F E M t r hr L T) :
    T.actual F (conjugation F E M) (reflection F E M) (finalBand F E M hd t r hr L) /
        (M-1:ℝ) ≤ L^2 * (rateCost F * m - Family.residual (primeShare F) K
          (Dyadic.steps t r hr)) := by
  have hx := Dyadic.steps_disjoint t r hr
  have hp (i) : 0 ≤ (times L (Dyadic.steps t r hr) i).amp :=
    mul_nonneg hL (Dyadic.steps_nonneg t r hr i)
  have hh := terminal F E M hd (times L (Dyadic.steps t r hr)) T K
    (conjugation F E M) (reflection F E M) h.1 hp (disjoint_scale _ hx _) h.2
  rw [take_residual] at hh
  rw [mul_sub]
  exact hh.trans (sub_le_sub (final_gamma F E M hd t r hr L) le_rfl)

variable (U : Finset ((ZMod M)ˣ × Fin m)) (s : U → Slice E M)
variable {L H D : ℝ} {J : ℕ} (w : U → ℝ)

def bank (X Z : ℝ) (j : ℕ) (T : U → ℕ → Slots E M) :=
  ∑ i, (s i).saved F E M X Z j (level Z (w i) j) (T i)

/-- 下界只需在无界多个截断成立。 -/
def Repeated (L H : ℝ) (J : ℕ) (D : ℝ) : Prop :=
  ∃ᶠ X : ℝ in atTop, ∃ (T : U → ℕ → Slots E M) (A : Slots E M),
    (∀ i k, k < J → (s i).fit E M X (T i k)) ∧ cutsEnough F E M t r hr L A ∧
      -((M-1:ℝ)*L^2*D) ≤
        A.actual F (conjugation F E M) (reflection F E M) (finalBand F E M hd t r hr L) +
        bank F E M U s w X (L*H) J T

theorem settle (hL : 0 < L) (hj : 0 < J)
    (hb : 2 * (2+cellBound E M) * H^2 ≤ J)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L*H)
    (ha : ∀ i, (2:ℝ)^i.val.2.val ≤ (s i).S.lo)
    (h : Repeated F E M hd t r hr U s w L H J D) :
    Family.residual (primeShare F) K (Dyadic.steps t r hr) ≤ rateCost F*m + 1 + D := by
  apply end_price_close
  intro ε he
  have hz : 0 < (M-1:ℝ)*L^2 := mul_pos (Goldbach.Cyclotomic.width_pos M) (sq_pos_of_pos hL)
  have hp := paid_lifts F E M hd U s ha (mul_pos he hz) hj hb hw
  obtain ⟨X,⟨T,A,hs,hc,hl⟩,hX⟩ := (h.and_eventually hp).exists
  have hh := (hX T hs).le
  rw [units_cast M] at hh
  have hv := end_price (Goldbach.Cyclotomic.width_pos M) hL (final_upper F E M hd t r hr K hL.le A hc)
    hh hl
  rwa [mul_div_cancel_right₀ _ hz.ne'] at hv

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 切口改变时的无穷处修正

单片引理中的远端收益只在原标签与其复共轭标签的两根尾巴上出现。
先在同一切口按真实激活指标求和。再用圆分纤维数消去分母，
所得误差和切口、比较层数、各片的长度都无关。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber
open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Quotient.Window (primeShare)
open Goldbach.Cyclotomic
open scoped Classical Pointwise

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (s : Slice E M)

def Slice.extra (X Z w : ℝ) (J : ℕ) :=
  let P := (s.beginning F E M).atCut X
  remaining (conjugation F E M) (reflection F E M) 0 P.S P.table.band J (level Z w J)
    - w^2 * archGamma (conjugation F E M) (reflection F E M) (single P.S)

omit [IsGalois ℚ E] in
theorem Slice.distant (X : ℝ) :
    let P := (s.beginning F E M).atCut X
    Remote (conjugation F E M) (M:ℝ) P.S P.table.band := by
  let P := (s.beginning F E M).atCut X
  apply P.remote (conjugation F E M)
  intro i
  change mark F E M (s.turn F E M) (conjugation F E M i * s.S.tag) = -1
  rw [opposite,Slice.turn,principal]

theorem Slice.tail (X : ℝ) {Z w : ℝ} {J : ℕ} (hj : 0 < J) (hw : 0 ≤ w) (hwz : w ≤ Z) :
    0 ≤ s.extra F E M X Z w J ∧
      s.extra F E M X Z w J ≤ (5/4)*Z^2 / ((M:ℝ)-1) * (1/s.S.lo) := by
  have h := remaining_level (conjugation F E M) (reflection F E M)
    (s.distant F E M X) 0 hj hw hwz
  have h₀ (v : Unit → Band Gal(E/ℚ)) :
      contribution (conjugation F E M) (reflection F E M) 0 v =
        archGamma (conjugation F E M) (reflection F E M) v := by
    rw [contribution,zero_mul,zero_div,add_zero]
  dsimp only at h
  rw [h₀] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hx := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self (Z^2) (sq_nonneg w)) (by norm_num : (0:ℝ) ≤ 5/4))
    (mul_pos (Goldbach.Cyclotomic.width_pos M) s.S.pos).le
  exact hx.trans_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

variable {m : ℕ} (U : Finset ((ZMod M)ˣ × Fin m)) (v : U → Slice E M)
variable (w : U → ℝ)

def excessAt (X Z : ℝ) (J : ℕ) := ∑ i, (v i).extra F E M X Z (w i) J

theorem excess_bound (X : ℝ) {L H : ℝ} {J : ℕ} (hj : 0 < J)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L*H)
    (ha : ∀ i, (2:ℝ)^i.val.2.val ≤ (v i).S.lo)
    (hM : (5/2)*H^2 ≤ (M:ℝ)-1) :
    excessAt F E M U v w X (L*H) J ≤ (M-1:ℝ)*L^2 := by
  let B := (5/4)*(L*H)^2 / ((M:ℝ)-1)
  have hm := Goldbach.Cyclotomic.width_pos M
  have hp : 0 ≤ B := by unfold B; positivity
  have h := active_length U (fun i => (v i).S.lo) ha
  rw [units_cast M] at h
  calc
    _ ≤ ∑ i : U, B * (1/(v i).S.lo) :=
      sum_le_sum fun i _ => ((v i).tail F E M X hj (hw i).1 (hw i).2).2
    _ = B * ∑ i, 1/(v i).S.lo := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (2*((M:ℝ)-1)) := mul_le_mul_of_nonneg_left h hp
    _ = (5/2)*H^2 * L^2 := by unfold B; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (sq_nonneg L)

variable (hd : ¬ (M:ℤ) ∣ discr F) (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)

/-- 未估计远端修正的有限比较。 -/
def Before (L H : ℝ) (J : ℕ) : Prop :=
  ∃ᶠ X : ℝ in atTop, ∃ (T : U → ℕ → Slots E M) (A : Slots E M),
    (∀ i k, k < J → (v i).fit E M X (T i k)) ∧ cutsEnough F E M t r hr L A ∧
      -((M-1:ℝ)*L^2) ≤
        A.actual F (conjugation F E M) (reflection F E M) (finalBand F E M hd t r hr L) +
        bank F E M U v w X (L*H) J T + excessAt F E M U v w X (L*H) J

theorem before_repeat {L H : ℝ} {J : ℕ} (hj : 0 < J)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L*H)
    (ha : ∀ i, (2:ℝ)^i.val.2.val ≤ (v i).S.lo)
    (hM : (5/2)*H^2 ≤ (M:ℝ)-1)
    (h : Before F E M U v w hd t r hr L H J) :
    Repeated F E M hd t r hr U v w L H J 2 := by
  refine h.mono fun X hX => ?_
  obtain ⟨T,A,ht,hc,hp⟩ := hX
  refine ⟨T,A,ht,hc,?_⟩
  linarith only [hp,excess_bound F E M U v w X hj hw ha hM]

theorem charge_bound (K : ℕ) {L H : ℝ} {J : ℕ} (hL : 0 < L) (hj : 0 < J)
    (hb : 2 * (2+cellBound E M) * H^2 ≤ J)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L*H)
    (ha : ∀ i, (2:ℝ)^i.val.2.val ≤ (v i).S.lo)
    (hM : (5/2)*H^2 ≤ (M:ℝ)-1)
    (h : Before F E M U v w hd t r hr L H J) :
    Family.residual (primeShare F) K (Dyadic.steps t r hr) ≤ rateCost F*m + 3 := by
  have h₁ := before_repeat F E M U v w hd t r hr hj hw ha hM h
  have h₂ := settle F E M hd t r hr K U v w hL hj hb hw ha h₁
  linarith only [h₂]

end Goldbach.Carry.Cyc.Fiber

end
end FileRieszInvoice

section FileArchCopiesLeaves
/-!
The terminal family as a finite set of unit bands. The second coordinate
of a surviving index is its original dyadic level. The product equivalence
retains its fibre coordinate even when the same label occurs at many levels.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Dyadic
open Far (covers readBand profile times)
open Sparse (active piece coeff)

variable {G H ρ : Type*} {m : ℕ}

theorem height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

theorem height_mono : Monotone height := by
  intro i j hij
  unfold height
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def liveRows (m : ℕ) (r : ℕ → ℝ) : Finset (Fin m) :=
  univ.filter fun b => r b.val < edge (b.val+1)

variable (e : G × ρ ≃ H) (t : ℕ → G) (r : ℕ → ℝ) (hr : Cuts m r)

abbrev copiedSteps := copies e (steps t r hr)

theorem step_lo (i : Fin m) : (2:ℝ)^i.val ≤ (steps t r hr i).lo := by
  simpa only [edge_exp,steps] using Real.exp_le_exp.mpr (hr i.val i.isLt).1

theorem copied_pos (p : ρ × Fin m) : 0 < (copiedSteps e t r hr p).amp :=
  height_pos p.2.val

theorem copied_nonneg (p : ρ × Fin m) : 0 ≤ (copiedSteps e t r hr p).amp :=
  (copied_pos e t r hr p).le

theorem copied_height (p : ρ × Fin m) : (copiedSteps e t r hr p).amp ≤ height m :=
  height_mono p.2.isLt.le

variable [Fintype ρ]

abbrev leafSet := active (copiedSteps e t r hr)

theorem mem_leaf (p : ρ × Fin m) :
    p ∈ leafSet e t r hr ↔ r p.2.val < edge (p.2.val+1) := by
  rw [leafSet,Sparse.mem_active,Far.Active,and_iff_right (copied_pos e t r hr p)]
  exact Real.exp_lt_exp

theorem leafSet_product :
    leafSet e t r hr = (univ : Finset ρ) ×ˢ liveRows m r := by
  ext p
  rw [mem_leaf,mem_product]
  simp only [mem_univ,true_and,liveRows,mem_filter]

theorem leaf_card :
    (leafSet e t r hr).card = Fintype.card ρ * (liveRows m r).card := by
  rw [leafSet_product,card_product,card_univ]

theorem leaf_nonempty [Nonempty ρ] :
    (leafSet e t r hr).Nonempty ↔ ∃ b : Fin m, r b.val < edge (b.val+1) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.2,(mem_leaf e t r hr p).mp hp⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a⟩ := ‹Nonempty ρ›
    exact ⟨(a,b),(mem_leaf e t r hr (a,b)).mpr hb⟩

theorem leaf_bounds (i : leafSet e t r hr) :
    let b := piece (copiedSteps e t r hr) i
    b.tag = e (t i.val.2.val,i.val.1) ∧ b.amp = 1 ∧
    (2:ℝ)^i.val.2.val ≤ b.lo ∧ b.lo < b.hi ∧
    b.hi = (2:ℝ)^(i.val.2.val+1) ∧ b.hi ≤ 2*b.lo :=
  ⟨rfl,rfl,step_lo t r hr i.val.2,(Sparse.source_active _ i).2,
    edge_exp (i.val.2.val+1),steps_narrow t r hr i.val.2⟩

theorem leaf_small {M : ℝ} (hM : 7 ≤ M) (i : leafSet e t r hr) :
    Far.Small M (piece (copiedSteps e t r hr) i) :=
  ⟨hM,rfl,steps_narrow t r hr i.val.2⟩

theorem leaf_window (i : leafSet e t r hr) :
    let b := piece (copiedSteps e t r hr) i
    1 ≤ b.lo ∧ b.hi ≤ (2:ℝ)^m := by
  obtain ⟨_,_,hl,_,hh,_⟩ := leaf_bounds e t r hr i
  exact ⟨(one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hl,
    hh.le.trans (pow_le_pow_right₀ (by norm_num) i.val.2.isLt)⟩

theorem leaf_weight {L : ℝ} (hL : 0 ≤ L) (i : leafSet e t r hr) :
    0 ≤ coeff (copiedSteps e t r hr) L i ∧ coeff (copiedSteps e t r hr) L i ≤ L * height m :=
  Sparse.coeff_bounds _ hL (copied_height e t r hr) i

theorem leaf_sum (L : ℝ) (g : H) (x : ℝ) :
    (∑ i : leafSet e t r hr, coeff (copiedSteps e t r hr) L i *
      readBand (piece (copiedSteps e t r hr) i) g x) =
      profile (times L (copiedSteps e t r hr)) g x :=
  Sparse.sum_read _ (copied_nonneg e t r hr) L g x

theorem leaf_sum_base (L : ℝ) (g : H) (x : ℝ) :
    (∑ i : leafSet e t r hr, coeff (copiedSteps e t r hr) L i *
      readBand (piece (copiedSteps e t r hr) i) g x) =
      L * profile (steps t r hr) (e.symm g).1 x :=
  (leaf_sum e t r hr L g x).trans (copies_profile_times e _ L g x)

theorem leaf_support (L : ℝ) (g : H) (x : ℝ)
    (hx : profile (times L (copiedSteps e t r hr)) g x ≠ 0) :
    ∃ i : leafSet e t r hr, (piece (copiedSteps e t r hr) i).tag = g ∧
      (2:ℝ)^i.val.2.val ≤ x ∧ x < (2:ℝ)^(i.val.2.val+1) ∧ 1 ≤ x ∧ x < (2:ℝ)^m := by
  have h : ∃ i : leafSet e t r hr, covers (piece (copiedSteps e t r hr) i) g x := by
    by_contra hn
    exact hx ((leaf_sum e t r hr L g x).symm.trans
      (Sparse.read_none _ (coeff (copiedSteps e t r hr) L) hn))
  obtain ⟨i,hi⟩ := h
  obtain ⟨_,_,hl,_,hh,_⟩ := leaf_bounds e t r hr i
  obtain ⟨ha,hb⟩ := leaf_window e t r hr i
  exact ⟨i,hi.1,hl.trans hi.2.1,hi.2.2.trans_le hh.le,ha.trans hi.2.1,hi.2.2.trans_le hb⟩

variable [Group G]

omit [Fintype ρ] in
theorem copied_disjoint : DisjointTags (copiedSteps e t r hr) :=
  copies_disjoint e _ (steps_disjoint t r hr)

theorem leaf_disjoint : DisjointTags (piece (copiedSteps e t r hr)) :=
  Sparse.piece_disjoint _ (copied_disjoint e t r hr)

theorem leaf_thin : Far.Thin (piece (copiedSteps e t r hr)) :=
  Sparse.piece_thin _ (copied_disjoint e t r hr)

theorem leaf_profile_bounds {L : ℝ} (hL : 0 ≤ L) (g : H) (x : ℝ) :
    0 ≤ profile (times L (copiedSteps e t r hr)) g x ∧
    profile (times L (copiedSteps e t r hr)) g x ≤ L * height m :=
  Sparse.profile_bounds _ (copied_nonneg e t r hr) (copied_disjoint e t r hr)
    hL (height_pos m).le (copied_height e t r hr) g x

theorem profile_nonzero_iff {L : ℝ} (hL : L ≠ 0) :
    (∃ (g : H) (x : ℝ), profile (times L (copiedSteps e t r hr)) g x ≠ 0) ↔
      (leafSet e t r hr).Nonempty := by
  constructor
  · rintro ⟨g,x,hx⟩
    obtain ⟨i,_⟩ := leaf_support e t r hr L g x hx
    exact ⟨i.val,i.property⟩
  · rintro ⟨p,hp⟩
    let i : leafSet e t r hr := ⟨p,hp⟩
    let b := piece (copiedSteps e t r hr) i
    have hc : covers b b.tag b.lo := ⟨rfl,le_rfl,(Sparse.piece_active _ i).2⟩
    refine ⟨b.tag,b.lo,?_⟩
    rw [← leaf_sum e t r hr L]
    have he := Sparse.read_at _ (copied_disjoint e t r hr)
      (coeff (copiedSteps e t r hr) L) (i := i) hc
    exact he.trans_ne (mul_ne_zero hL (copied_pos e t r hr p).ne')

end Goldbach.Cubic.Period.Arch.Dyadic
end
end FileArchCopiesLeaves

section FileArchCopiesDyadic
/-!
Normalized archimedean costs for full fibres. The bound uses a lower bound
on the left endpoints and allows empty bands. A common real multiplier is
applied after the nonnegative estimate, using exact quadratic homogeneity.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch
open Far (profile times)

variable {G H ρ ι τ : Type*} {m : ℕ}

/-- A zero-length row contributes zero to every pairing, even if the
other row has the same label and straddles this endpoint. -/
theorem pair_of_empty_left (F : Form G) (u w : Band G) (he : u.lo = u.hi) :
    F.pair (cell u) (cell w) = 0 := by
  simp only [Form.pair,cell,rect,he,sub_self,zero_sub,neg_add_cancel,mul_zero]

theorem empty_family [Fintype ι] (v : ι → Band G) (he : ∀ i, (v i).lo = (v i).hi) :
    (∀ g x, profile v g x = 0) ∧ Family.width v = 0 ∧ Family.depth v = 0 ∧
      (∀ F : Form G, F.onBands v = 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro g x
    unfold profile
    refine sum_eq_zero fun i _ => ?_
    have hn : ¬ Far.covers (v i) g x := fun h =>
      h.2.2.not_ge ((he i).symm.le.trans h.2.1)
    rw [Far.readBand,ite_eq_right hn]
  · unfold Family.width
    refine sum_eq_zero fun i _ => ?_
    rw [Band.width,← he i,div_self (v i).pos.ne',Real.log_one,mul_zero]
  · unfold Family.depth
    refine sum_eq_zero fun i _ => ?_
    rw [Band.depth,he i,sub_self,mul_zero]
  · intro F
    unfold Form.onBands Form.total Form.cross
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
      pair_of_empty_left F (v i) (v j) (he i)

variable [Fintype ρ] [Nonempty ρ] (e : G × ρ ≃ H)
variable [Group H] [Fintype τ] [Nonempty τ] (c : τ → H) (hc : ∀ i, c i*c i = 1)

omit [Nonempty ρ] [Nonempty τ] in
/-- The budget may be positive even if all the true costs vanish. -/
theorem copies_empty [Fintype ι] (v : ι → Band G) (he : ∀ i, (v i).lo = (v i).hi) (L : ℝ) :
    let w := times L (copies e v)
    (∀ h x, profile w h x = 0) ∧ Family.width w = 0 ∧ Family.depth w = 0 ∧
      sqMass w = 0 ∧ archGamma c hc w = 0 := by
  obtain ⟨hp,hw,hd,hf⟩ := empty_family (times L (copies e v)) (fun p => he p.2)
  refine ⟨hp,hw,hd,hf (square H),?_⟩
  simp [archGamma,hf]

/-- A budget bound on the original rows suffices for all three costs.
No lower bound on the cardinality of the fibre beyond nonemptiness is used. -/
theorem copies_linear [Fintype ι] (v : ι → Band G) (ha : ∀ i, 0 ≤ (v i).amp)
    (hs : DisjointTags v) (hb : budget v ≤ 4 * (m:ℝ)) (D : ℝ) :
    archGamma c hc (copies e v) / (Fintype.card ρ:ℝ) ≤ 2 * m ∧
    0 ≤ sqMass (copies e v) / (Fintype.card ρ:ℝ) ∧
    sqMass (copies e v) / (Fintype.card ρ:ℝ) ≤ 4 * m ∧
    contribution c hc D (copies e v) / (Fintype.card ρ:ℝ) ≤ costConstant D * m := by
  rw [copies_sqMass_div]
  obtain ⟨h₀,h₁⟩ := sqMass_bounds hs
  refine ⟨(copies_archGamma e v c hc ha hs).trans ?_,h₀,h₁.trans hb,
    (copies_contribution e v c hc D ha hs).trans ?_⟩
  · linarith only [hb]
  · have h := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 1 + max D 0 by linarith [le_max_right D (0:ℝ)])
    unfold costConstant
    linarith only [h]

theorem copies_linear_times [Fintype ι] (v : ι → Band G) (ha : ∀ i, 0 ≤ (v i).amp)
    (hs : DisjointTags v) (hb : budget v ≤ 4 * (m:ℝ)) (L D : ℝ) :
    let w := times L (copies e v)
    archGamma c hc w / (Fintype.card ρ:ℝ) ≤ L^2 * (2 * m) ∧
    0 ≤ sqMass w / (Fintype.card ρ:ℝ) ∧
    sqMass w / (Fintype.card ρ:ℝ) ≤ L^2 * (4 * m) ∧
    contribution c hc D w / (Fintype.card ρ:ℝ) ≤ L^2 * (costConstant D * m) := by
  obtain ⟨hγ,h₀,h₁,hcst⟩ := copies_linear e c hc v ha hs hb D
  have hsq : sqMass (times L (copies e v)) = L^2 * sqMass (copies e v) :=
    Far.on_times (square H) (copies e v) L
  dsimp only
  rw [Far.arch_times,hsq,Far.contribution_times]
  simp only [mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hγ (sq_nonneg _),mul_nonneg (sq_nonneg _) h₀,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg _),mul_le_mul_of_nonneg_left hcst (sq_nonneg _)⟩

namespace Dyadic

theorem budget_of_rows (v : Fin m → Band G)
    (ha : ∀ i, 0 ≤ (v i).amp) (hh : ∀ i, (v i).amp ≤ height i.val)
    (hl : ∀ i, (2:ℝ)^i.val ≤ (v i).lo) : budget v ≤ 4 * m := by
  calc
    _ ≤ ∑ _i : Fin m, (4:ℝ) := by
      refine sum_le_sum fun i _ => (div_le_iff₀ (v i).pos).mpr ?_
      have h := height_sq i.val
      rw [edge_exp] at h
      exact (pow_le_pow_left₀ (ha i) (hh i) 2).trans (h.trans
        (mul_le_mul_of_nonneg_left (hl i) (by norm_num)))
    _ = _ := by simp [mul_comm]

variable [Group G] (t : ℕ → G) (r : ℕ → ℝ) (hr : Cuts m r)

theorem copies_archGamma :
    archGamma c hc (copies e (steps t r hr)) / (Fintype.card ρ:ℝ) ≤ 2 * m := by
  refine (Arch.copies_archGamma e _ c hc (steps_nonneg t r hr) (steps_disjoint t r hr)).trans ?_
  linarith only [steps_budget t r hr]

omit [Group H] in
theorem copies_sqMass :
    sqMass (copies e (steps t r hr)) / (Fintype.card ρ:ℝ) ≤ 4 * m := by
  rw [copies_sqMass_div]
  exact steps_square t r hr

theorem copies_contribution (D : ℝ) :
    contribution c hc D (copies e (steps t r hr)) / (Fintype.card ρ:ℝ) ≤
      costConstant D * m :=
  (copies_linear e c hc _ (steps_nonneg t r hr) (steps_disjoint t r hr)
    (steps_budget t r hr) D).2.2.2

/-- The full-fibre estimate, including the common amplitude multiplier L.
The cuts may be upper endpoints and the number of steps may be zero. -/
theorem copies_scaled (L D : ℝ) :
    let w := times L (copies e (steps t r hr))
    archGamma c hc w / (Fintype.card ρ:ℝ) ≤ L^2 * (2 * m) ∧
    0 ≤ sqMass w / (Fintype.card ρ:ℝ) ∧
    sqMass w / (Fintype.card ρ:ℝ) ≤ L^2 * (4 * m) ∧
    contribution c hc D w / (Fintype.card ρ:ℝ) ≤ L^2 * (costConstant D * m) :=
  copies_linear_times e c hc _ (steps_nonneg t r hr) (steps_disjoint t r hr)
    (steps_budget t r hr) L D

end Dyadic
end Goldbach.Cubic.Period.Arch
end
end FileArchCopiesDyadic

section FileArchCopiesEnergy
/-!
Uniform bounds for the retained unit bands. The three reciprocal sums use
weights 1, w and w squared. The first two are independent of the number of
levels after division by the fibre size. No division by a row length occurs.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Sparse
open Far (Active times)

variable {H ι : Type*} [Fintype ι] (s : ι → Band H)
    (ha : ∀ i, 0 ≤ (s i).amp) (L : ℝ)

include ha in
theorem onBands_realize (F : Form H) :
    F.onBands (realize s L) = F.onBands (times L s) := by
  let P (i j : ι) := F.pair (cell (times L s i)) (cell (times L s j))
  have hz (i : ι) (hn : ¬ Active (s i)) (j : ι) : P i j = 0 := by
    rcases inactive s ha i hn with h|h
    · simp [P,Form.pair,times,Far.weight,cell,h]
    · exact pair_of_empty_left F (times L s i) (times L s j) h
  have hr (i j : ι) (hn : ¬ Active (s j)) : P i j = 0 :=
    (F.pair_symm (cell (times L s i)) (cell (times L s j))).trans (hz j hn i)
  unfold Form.onBands Form.total Form.cross
  simp_rw [realize_eq]
  refine Eq.trans ?_ (sum_active s (fun i => ∑ j, P i j)
    (fun i hn => sum_eq_zero fun j _ => hz i hn j))
  exact sum_congr rfl fun i _ => sum_active s (P i.val) (hr i.val)

variable {τ : Type*} [Fintype τ] [Group H] (c : τ → H) (hc : ∀ j, c j*c j = 1)

include ha in
theorem arch_realize : archGamma c hc (realize s L) = archGamma c hc (times L s) := by
  simp only [archGamma,onBands_realize s ha L]

include ha in
theorem contribution_realize (D : ℝ) :
    contribution c hc D (realize s L) = contribution c hc D (times L s) := by
  rw [contribution,contribution,arch_realize s ha L c hc]
  unfold sqMass
  rw [onBands_realize s ha L]

end Goldbach.Cubic.Period.Arch.Sparse

namespace Goldbach.Cubic.Period.Arch.Dyadic
open Far (times profile readBand)
open Sparse (piece coeff realize)

variable {G H ρ : Type*} {m : ℕ}

/-- Pairs of consecutive levels contribute 3, 3/2, 3/4, and so on. -/
theorem height_series (m : ℕ) :
    (∑ n ∈ range m, height n / (2:ℝ)^n) ≤ 6 := by
  let f (n : ℕ) := height n / (2:ℝ)^n
  have h₀ : f 0 = 2 := by norm_num [f,height]
  have h₁ : f 1 = 1 := by norm_num [f,height]
  have step (n : ℕ) : f (n+1+1) = f n / 2 := by
    dsimp only [f,height]
    rw [show (n+1+1)/2+1 = n/2+1+1 by omega,
      pow_succ (2:ℝ) (n/2+1),pow_succ (2:ℝ) (n+1),pow_succ (2:ℝ) n]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have h : (∑ n ∈ range m, f n) ≤ ∑ n ∈ range (m+2), f n :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun n _ _ =>
      div_nonneg (height_pos n).le (by positivity)
  have he : (∑ n ∈ range (m+2), f n) = (∑ n ∈ range m, f n) / 2 + 1 + 2 := by
    rw [sum_range_succ',sum_range_succ']
    simp only [step,h₀,h₁,← Finset.sum_div]
  change (∑ n ∈ range m, f n) ≤ 6
  linarith only [h,he]

variable [Fintype ρ] (e : G × ρ ≃ H) (t : ℕ → G) (r : ℕ → ℝ) (hr : Cuts m r)

/-- Retaining only active indices can only decrease any nonnegative
sum that depends on the level. -/
theorem leaf_level_sum (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) {B : ℝ}
    (hb : (∑ i, f i) ≤ B) :
    (∑ i : leafSet e t r hr, f i.val.2) ≤ (Fintype.card ρ:ℝ) * B := by
  refine (Sparse.sum_active_le (copiedSteps e t r hr) (fun p => f p.2)
    (fun p => hf p.2)).trans ?_
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : ρ, B := sum_le_sum fun _ _ => hb
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem leaf_reciprocal :
    (∑ i : leafSet e t r hr, 1/(piece (copiedSteps e t r hr) i).lo) ≤
      (Fintype.card ρ:ℝ) * 2 :=
  leaf_level_sum e t r hr (fun b => 1 / (steps t r hr b).lo)
    (fun b => (one_div_pos.mpr (steps t r hr b).pos).le)
    (Far.reciprocal_sum (steps t r hr) (step_lo t r hr))

theorem leaf_weight_reciprocal {L : ℝ} (hL : 0 ≤ L) :
    (∑ i : leafSet e t r hr,
      coeff (copiedSteps e t r hr) L i / (piece (copiedSteps e t r hr) i).lo) ≤
      (Fintype.card ρ:ℝ) * (L*6) := by
  have h : (∑ i : Fin m, height i.val / (steps t r hr i).lo) ≤ 6 := by
    have hu := height_series m
    rw [← Fin.sum_univ_eq_sum_range] at hu
    exact (sum_le_sum (s := univ) (fun (i : Fin m) _ =>
      div_le_div_of_nonneg_left (height_pos i.val).le (by positivity) (step_lo t r hr i))).trans hu
  refine leaf_level_sum e t r hr (fun i => L * height i.val / (steps t r hr i).lo)
    (fun i => div_nonneg (mul_nonneg hL (height_pos i.val).le) (steps t r hr i).pos.le) ?_
  simp only [mul_div_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hL

theorem leaf_weight_row (L : ℝ) (i : leafSet e t r hr) :
    (coeff (copiedSteps e t r hr) L i)^2 / (piece (copiedSteps e t r hr) i).lo ≤
      L^2 * 4 := by
  rw [div_le_iff₀ (piece (copiedSteps e t r hr) i).pos]
  have hh := height_sq i.val.2.val
  rw [edge_exp] at hh
  have h := hh.trans (mul_le_mul_of_nonneg_left (step_lo t r hr i.val.2) (by norm_num))
  change (L * height i.val.2.val)^2 ≤ L^2 * 4 * (steps t r hr i.val.2).lo
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem leaf_weight_sum {L : ℝ} (hL : 0 ≤ L) :
    (∑ i : leafSet e t r hr, coeff (copiedSteps e t r hr) L i) ≤
      (Fintype.card ρ:ℝ) * (m * (L * height m)) := by
  refine leaf_level_sum e t r hr (fun i => L * height i.val)
    (fun i => mul_nonneg hL (height_pos i.val).le) ?_
  calc
    _ ≤ ∑ _ : Fin m, L * height m :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (height_mono i.isLt.le) hL
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

variable [Group G]

theorem leaf_unit_mass :
    sqMass (piece (copiedSteps e t r hr)) ≤ (Fintype.card ρ:ℝ) := by
  refine (sqMass_half_budget (piece (copiedSteps e t r hr)) (leaf_disjoint e t r hr)
    (fun i => steps_narrow t r hr i.val.2)).trans ?_
  have h : budget (piece (copiedSteps e t r hr)) ≤ (Fintype.card ρ:ℝ) * 2 := by
    simpa only [budget,Sparse.piece_amp,one_pow] using leaf_reciprocal e t r hr
  linarith only [h]

theorem leaf_weight_budget (L : ℝ) :
    (∑ i : leafSet e t r hr, (coeff (copiedSteps e t r hr) L i)^2 /
      (piece (copiedSteps e t r hr) i).lo) ≤
      (Fintype.card ρ:ℝ) * (L^2 * (4*m)) := by
  refine (Sparse.sum_budget (copiedSteps e t r hr) L).trans ?_
  rw [copiedSteps,copies_budget_times,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (steps_budget t r hr) (sq_nonneg _)) (by positivity)

theorem leaf_square_profile (L : ℝ) (g : H) (x : ℝ) :
    (∑ i : leafSet e t r hr, (coeff (copiedSteps e t r hr) L i)^2 *
      readBand (piece (copiedSteps e t r hr) i) g x) =
      (L * profile (steps t r hr) (e.symm g).1 x)^2 :=
  (Sparse.read_square (copiedSteps e t r hr) (copied_nonneg e t r hr) (copied_disjoint e t r hr) L g x).trans
    (congrArg (fun z : ℝ => z^2) (copies_profile_times e (steps t r hr) L g x))

theorem leaf_square_sum (L : ℝ) :
    (∑ i : leafSet e t r hr, (coeff (copiedSteps e t r hr) L i)^2 *
      (1/(piece (copiedSteps e t r hr) i).lo - 1/(piece (copiedSteps e t r hr) i).hi)) =
      sqMass (times L (copiedSteps e t r hr)) :=
  Sparse.sum_square (copiedSteps e t r hr) (copied_nonneg e t r hr) (copied_disjoint e t r hr) L

theorem leaf_square_bound (L : ℝ) :
    sqMass (times L (copiedSteps e t r hr)) ≤
      (Fintype.card ρ:ℝ) * (L^2 * (2*m)) := by
  rw [← Sparse.sqMass_realize (copiedSteps e t r hr) (copied_nonneg e t r hr) (copied_disjoint e t r hr) L]
  refine (sqMass_half_budget (realize (copiedSteps e t r hr) L)
    (Sparse.realize_disjoint (copiedSteps e t r hr) (copied_disjoint e t r hr) L)
    (fun i => steps_narrow t r hr i.val.2)).trans ?_
  have h : budget (realize (copiedSteps e t r hr) L) ≤
      (Fintype.card ρ:ℝ) * (L^2 * (4*m)) := by
    simpa only [budget,realize,Far.weight,Sparse.piece_amp,mul_one] using
      leaf_weight_budget e t r hr L
  linarith only [h]

omit [Group G] in
theorem leaf_single_mass (i : leafSet e t r hr) :
    sqMass (Far.single (piece (copiedSteps e t r hr) i)) =
      1/(piece (copiedSteps e t r hr) i).lo - 1/(piece (copiedSteps e t r hr) i).hi := by
  have hd : DisjointTags (Far.single (piece (copiedSteps e t r hr) i)) :=
    fun j k h => (h (Subsingleton.elim j k)).elim
  rw [sqMass_eq hd,Fintype.sum_unique]
  simp only [Far.single,Sparse.piece_amp,one_pow,one_mul]

theorem leaf_weighted_mass (L : ℝ) :
    (∑ i : leafSet e t r hr, (coeff (copiedSteps e t r hr) L i)^2 *
      sqMass (Far.single (piece (copiedSteps e t r hr) i))) =
      sqMass (times L (copiedSteps e t r hr)) := by
  simp_rw [leaf_single_mass e t r hr]
  exact leaf_square_sum e t r hr L

variable [Nonempty ρ]

/-- After division by the number of copies, all bounds are uniform in
the choice of the product equivalence and the number of fibres. -/
theorem leaf_estimates {L : ℝ} (hL : 0 ≤ L) :
    let s := copiedSteps e t r hr
    let n : ℝ := Fintype.card ρ
    (∑ i : leafSet e t r hr, 1 / (piece s i).lo) / n ≤ 2 ∧
    (∑ i : leafSet e t r hr, coeff s L i / (piece s i).lo) / n ≤ L * 6 ∧
    (∑ i : leafSet e t r hr, (coeff s L i)^2 / (piece s i).lo) / n ≤ L^2 * (4*m) ∧
    sqMass (piece s) / n ≤ 1 ∧ sqMass (times L s) / n ≤ L^2 * (2*m) := by
  have hp : 0 < (Fintype.card ρ:ℝ) := by exact_mod_cast Fintype.card_pos
  have normal {X B : ℝ} (h : X ≤ (Fintype.card ρ:ℝ) * B) : X / (Fintype.card ρ:ℝ) ≤ B :=
    (div_le_iff₀ hp).mpr (h.trans_eq (mul_comm _ _))
  refine ⟨normal (leaf_reciprocal e t r hr),normal (leaf_weight_reciprocal e t r hr hL),
    normal (leaf_weight_budget e t r hr L),?_,normal (leaf_square_bound e t r hr L)⟩
  exact (div_le_iff₀ hp).mpr (by simpa only [one_mul] using leaf_unit_mass e t r hr)

variable [Group H] {τ : Type*} [Fintype τ] [Nonempty τ] (c : τ → H) (hc : ∀ j, c j*c j = 1)

theorem leaf_cost_sharp (L D : ℝ) :
    let v := realize (copiedSteps e t r hr) L
    archGamma c hc v / (Fintype.card ρ:ℝ) ≤ L^2 * (2*m) ∧
    sqMass v / (Fintype.card ρ:ℝ) ≤ L^2 * (2*m) ∧
    contribution c hc D v / (Fintype.card ρ:ℝ) ≤ L^2 * ((2+max D 0)*m) := by
  have ha := copied_nonneg e t r hr
  dsimp only
  rw [Sparse.arch_realize (copiedSteps e t r hr) ha L c hc,
    Sparse.sqMass_realize (copiedSteps e t r hr) ha (copied_disjoint e t r hr) L,
    Sparse.contribution_realize (copiedSteps e t r hr) ha L c hc D]
  exact copies_sharp e t r hr c hc L D

end Goldbach.Cubic.Period.Arch.Dyadic
end
end FileArchCopiesEnergy

section FileArchCopiesLevels
/-!
Integer levels for the copied dyadic rows. Use the same power of two for
the number of comparisons J and the amplitude multiplier L. A row is
indexed by its original level b, independently of its fibre.
-/

noncomputable section
open Finset

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch
open Far (level level_step Descending factor)

variable {m J k : ℕ}

def heightN (n : ℕ) : ℕ := 2^(n/2+1)
def Z (J m : ℕ) := J * heightN m
def Zi (J : ℕ) (b : Fin m) := J * heightN b.val
def gap (b : Fin m) := heightN m - heightN b.val

/-- The value is constant past J. At k = J the second summand is zero. -/
def a (J : ℕ) (b : Fin m) (k : ℕ) := Zi J b + (J-k) * gap b

def multiplier (J : ℕ) (b : Fin m) (k : ℕ) :=
  a J b (k+1) * (Z J m - a J b (k+1))

theorem heightN_pos (n : ℕ) : 0 < heightN n := by
  unfold heightN
  positivity

theorem heightN_le (b : Fin m) : heightN b.val ≤ heightN m := by
  unfold heightN
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem two_le_Z (hj : 0 < J) (m : ℕ) : 2 ≤ Z J m := by
  have h : 2 ≤ heightN m := by
    unfold heightN
    exact (pow_one (2:ℕ)).symm.le.trans (pow_le_pow_right₀ (by decide) (by omega))
  exact h.trans (le_mul_of_one_le_left (Nat.zero_le _) hj)

/-- One choice works for all row counts, including the empty family. -/
theorem choose_J (B : ℝ) :
    ∃ J : ℕ, B < (J:ℝ) ∧ 0 < J ∧ (∃ n : ℕ, J = 2^n) ∧
      ∀ m : ℕ, 2 ≤ Z J m ∧ ∃ q : ℕ, 0 < q ∧ Z J m = 2^q := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hp : 0 < (2:ℕ)^n := by positivity
  refine ⟨2^n,hn.trans ?_,hp,⟨n,rfl⟩,fun m => ⟨two_le_Z hp m,?_⟩⟩
  · exact_mod_cast n.lt_two_pow_self
  · exact ⟨n+(m/2+1),by omega,(pow_add (2:ℕ) n (m/2+1)).symm⟩

theorem Zi_pos (hj : 0 < J) (b : Fin m) : 0 < Zi J b := Nat.mul_pos hj (heightN_pos _)

theorem Zi_le (J : ℕ) (b : Fin m) : Zi J b ≤ Z J m :=
  Nat.mul_le_mul_left J (heightN_le b)

theorem total_gap (J : ℕ) (b : Fin m) : Z J m - Zi J b = J * gap b := by
  unfold Z Zi gap
  rw [Nat.mul_sub_left_distrib]

theorem divides (J : ℕ) (b : Fin m) : J ∣ Z J m - Zi J b :=
  ⟨gap b,total_gap J b⟩

theorem start (J : ℕ) (b : Fin m) : a J b 0 = Z J m := by
  unfold a Zi Z gap
  rw [Nat.sub_zero,← Nat.mul_add,Nat.add_sub_of_le (heightN_le b)]

theorem last (J : ℕ) (b : Fin m) : a J b J = Zi J b := by simp [a]

theorem antitone (J : ℕ) (b : Fin m) : Antitone (a J b) := by
  intro k l h
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (gap b) (Nat.sub_le_sub_left h J)) _

theorem bounds (J : ℕ) (b : Fin m) (k : ℕ) : Zi J b ≤ a J b k ∧ a J b k ≤ Z J m :=
  ⟨Nat.le_add_right _ _, (antitone J b (Nat.zero_le k)).trans_eq (start J b)⟩

theorem pos (hj : 0 < J) (b : Fin m) (k : ℕ) : 0 < a J b k :=
  (Zi_pos hj b).trans_le (bounds J b k).1

theorem spent (b : Fin m) (hk : k ≤ J) : a J b k + k * gap b = Z J m := by
  rw [a,Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel hk]
  simpa only [a,Nat.sub_zero] using start J b

theorem step_add (b : Fin m) (hk : k < J) : a J b k = a J b (k+1) + gap b := by
  rw [a,a,show J-k = J-(k+1)+1 by omega,Nat.add_mul,one_mul,Nat.add_assoc]

theorem step (b : Fin m) (hk : k < J) : a J b k - a J b (k+1) = gap b := by
  have := step_add b hk
  omega

theorem equal_parts (b : Fin m) (hk : k < J) :
    J * (a J b k - a J b (k+1)) = Z J m - Zi J b := by
  rw [step b hk,total_gap]

theorem multiplier_eq (b : Fin m) (hk : k < J) :
    multiplier J b k = a J b (k+1) * ((k+1) * gap b) := by
  have h := spent b (show k+1 ≤ J from hk)
  unfold multiplier
  exact congrArg (fun z => a J b (k+1) * z) (show Z J m - a J b (k+1) = (k+1)*gap b by omega)

theorem cast_heightN (n : ℕ) : (heightN n : ℝ) = height n := by
  simp only [heightN,height,Nat.cast_pow,Nat.cast_ofNat]

theorem cast_Z (J m : ℕ) : (Z J m : ℝ) = (J:ℝ) * height m := by
  rw [Z,Nat.cast_mul,cast_heightN]

theorem cast_Zi (J : ℕ) (b : Fin m) : (Zi J b : ℝ) = (J:ℝ) * height b.val := by
  rw [Zi,Nat.cast_mul,cast_heightN]

theorem cast_gap (hj : 0 < J) (b : Fin m) :
    (gap b : ℝ) = ((J:ℝ)*height m - (J:ℝ)*height b.val)/J := by
  have hp : (J:ℝ) ≠ 0 := by positivity
  rw [gap,Nat.cast_sub (heightN_le b),cast_heightN,cast_heightN,eq_div_iff hp]
  ring

theorem cast_a (hj : 0 < J) (b : Fin m) (hk : k ≤ J) :
    (a J b k : ℝ) = level ((J:ℝ)*height m) ((J:ℝ)*height b.val) J k := by
  have hs := spent b hk
  have hd : k * gap b ≤ Z J m := by omega
  rw [show a J b k = Z J m - k * gap b by omega,Nat.cast_sub hd,
    cast_Z,Nat.cast_mul,cast_gap hj b,level]

theorem cast_multiplier (hj : 0 < J) (b : Fin m) (hk : k < J) :
    let z := (J:ℝ)*height m
    let v := level z ((J:ℝ)*height b.val) J (k+1)
    (multiplier J b k : ℝ) = v * (z-v) := by
  dsimp only
  rw [multiplier,Nat.cast_mul,Nat.cast_sub (bounds J b (k+1)).2,cast_Z,
    cast_a hj b (show k+1 ≤ J from hk)]

theorem descending (J : ℕ) (b : Fin m) : Descending J (fun k => (a J b k:ℝ)) := by
  intro k _
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (antitone J b (Nat.le_succ k))⟩

/-- The adjacent difference in the archimedean correction is a single
gap. It differs from the whole complement used in multiplier. -/
theorem cast_factor (hj : 0 < J) (b : Fin m) :
    ((∑ k ∈ range J, a J b (k+1) * gap b : ℕ) : ℝ) =
      factor J (level ((J:ℝ)*height m) ((J:ℝ)*height b.val) J) := by
  rw [Nat.cast_sum,factor]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.cast_mul,cast_a hj b (show k+1 ≤ J from mem_range.mp hk),level_step,cast_gap hj b]

variable {G H ρ : Type*} [Fintype ρ] (e : G × ρ ≃ H) (t : ℕ → G)
    (r : ℕ → ℝ) (hr : Cuts m r)

theorem leaf_Zi (J : ℕ) (i : leafSet e t r hr) :
    (Zi J i.val.2 : ℝ) = Sparse.coeff (copiedSteps e t r hr) J i :=
  cast_Zi J i.val.2

theorem leaf_level (hj : 0 < J) (i : leafSet e t r hr) (hk : k ≤ J) :
    (a J i.val.2 k : ℝ) =
      level ((J:ℝ)*height m) (Sparse.coeff (copiedSteps e t r hr) J i) J k :=
  cast_a hj i.val.2 hk

theorem leaf_multiplier (hj : 0 < J) (i : leafSet e t r hr) (hk : k < J) :
    let z := (J:ℝ)*height m
    let v := level z (Sparse.coeff (copiedSteps e t r hr) J i) J (k+1)
    (multiplier J i.val.2 k : ℝ) = v * (z-v) :=
  cast_multiplier hj i.val.2 hk

end Goldbach.Cubic.Period.Arch.Dyadic.Batch
end
end FileArchCopiesLevels

section FileRieszSweep
/-!
SPDX-License-Identifier: Apache-2.0

# 先退出补段，再消去平方项

输入包的低段由相同标记的若干份叠加，补段不限。对每次试验
同时读取带补段和无补段两个量。例外素点的读数允许随试验改变。
只在两种量之差趋零之后，才使用低段处的平方总量守恒。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open NumberField Filter
open scoped Classical Topology

/-- 输出、非空叶与输入的补段分别记录，重数允许推广为实数。 -/
structure Trial (G : Type) where
  num : ℕ
  out : Fin num → Packet G
  rows : ℕ
  leaf : Fin rows → Packet G
  n : Fin rows → ℕ
  far : ∀ i, Fin (n i) → Band G
  weight : Fin rows → ℝ
  Z : ℝ

namespace Trial

variable {G : Type}

def input (s : Trial G) (i : Fin s.rows) : Packet G :=
  ⟨(s.leaf i).size,s.n i,boost (s.weight i) (s.leaf i).low,s.far i⟩

def Conserved (s : Trial G) : Prop :=
  (∑ h, Arch.sqMass (s.out h).low) = ∑ i, s.weight i ^ 2 * Arch.sqMass (s.leaf i).low

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
variable (s : Trial Gal(M/ℚ)) (a : Reading M)

/-- 有补段时直接由校准比较定价的差。 -/
def completed (x : ℝ) :=
  (∑ h, a.J x ((s.out h).atScale x)) -
    (∑ i, a.J x ((s.input i).atScale x)) -
    s.Z * ∑ i, s.weight i * a.W x ((s.leaf i).atScale x)

/-- 同次试验中只读低段。 -/
def bare (x : ℝ) :=
  (∑ h, a.J x (s.out h).low) -
    (∑ i, a.J x (s.input i).low) -
    s.Z * ∑ i, s.weight i * a.W x (s.leaf i).low

theorem exit :
    Tendsto (fun x => s.completed a x - s.bare a x) atTop (𝓝 0) := by
  have h₁ := tendsto_finsetSum Finset.univ fun i _ =>
    a.J_exit (s.out i).low (s.out i).high
  have h₂ := tendsto_finsetSum Finset.univ fun i _ =>
    a.J_exit (s.input i).low (s.input i).high
  have h₃ := tendsto_finsetSum Finset.univ fun i _ =>
    (a.W_exit (s.leaf i).low (s.leaf i).high).const_mul (s.weight i)
  have h := (h₁.sub h₂).sub (h₃.const_mul s.Z)
  simp only [mul_zero,Finset.sum_const_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [completed,bare,Packet.atScale,mul_sub,Finset.sum_sub_distrib]
  ring

/-- 不含等频平方项的无穷处差。 -/
def charge :=
  (∑ h, a.gamma (s.out h).low) - ∑ i, s.weight i ^ 2 * a.gamma (s.leaf i).low

/-- 除所有输出外，每个标记只按两种叶子份数的乘积定价。 -/
def valuation (x : ℝ) :=
  (∑ h, a.W x (s.out h).low) +
    ∑ i, s.weight i * (s.Z - s.weight i) * a.W x (s.leaf i).low

theorem identity (hc : s.Conserved) (x : ℝ) :
    s.bare a x = s.charge a - s.valuation a x := by
  have ho : (∑ h, a.J x (s.out h).low) =
      (∑ h, a.gamma (s.out h).low) +
        a.main.disc * (∑ h, Arch.sqMass (s.out h).low) / 2 -
        ∑ h, a.W x (s.out h).low := by
    simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => eq_sub_of_add_eq (a.balance x (s.out h).low)
  have hi : (∑ i, a.J x (s.input i).low) + s.Z * (∑ i, s.weight i * a.W x (s.leaf i).low) =
      (∑ i, s.weight i ^ 2 * a.gamma (s.leaf i).low) +
        a.main.disc * (∑ i, s.weight i ^ 2 * Arch.sqMass (s.leaf i).low) / 2 +
        ∑ i, s.weight i * (s.Z - s.weight i) * a.W x (s.leaf i).low := by
    simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hx : a.J x (s.input i).low = s.weight i ^ 2 * a.J x (s.leaf i).low :=
      a.J_boost x (s.weight i) (s.leaf i).low
    rw [hx]
    linear_combination (s.weight i)^2 * a.balance x (s.leaf i).low
  unfold Conserved at hc
  rw [bare,← sub_add_eq_sub_sub,ho,hi,hc,charge,valuation]
  ring

theorem exit_powers (hc : s.Conserved) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun j : ℕ => s.completed a ((p:ℝ)^j) -
      (s.charge a - s.valuation a ((p:ℝ)^j))) atTop (𝓝 0) := by
  simp_rw [← s.identity a hc]
  exact (s.exit a).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1:ℝ) < p))

/-- 层权不必有极限。保留一列可选的读数和任意小的实误差。 -/
theorem comparison (hc : s.Conserved) {p : ℕ} (hp : p.Prime)
    {e : ℕ → ℝ} {E : ℝ} (he : Tendsto e atTop (𝓝 E))
    (h : ∃ᶠ j : ℕ in atTop, s.completed a ((p:ℝ)^j) ≤ e j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ j : ℕ in atTop, s.charge a ≤ s.valuation a ((p:ℝ)^j) + E + ε := by
  have l := he.sub (s.exit_powers a hc hp)
  rw [sub_zero] at l
  refine (h.and_eventually (l.eventually (gt_mem_nhds (lt_add_of_pos_right E hε)))).mono ?_
  intro j hj
  change s.completed a ((p:ℝ)^j) ≤ e j ∧
    e j - (s.completed a ((p:ℝ)^j) - (s.charge a - s.valuation a ((p:ℝ)^j))) < E + ε at hj
  linarith only [hj.1,hj.2]

/-- 对例外处给出统一的单侧上界即足够。 -/
theorem settle (hc : s.Conserved) {p : ℕ} (hp : p.Prime)
    {e : ℕ → ℝ} {E B : ℝ} (he : Tendsto e atTop (𝓝 E))
    (h : ∃ᶠ j : ℕ in atTop, s.completed a ((p:ℝ)^j) ≤ e j)
    (hb : ∀ᶠ j : ℕ in atTop, s.valuation a ((p:ℝ)^j) ≤ B) :
    s.charge a ≤ B + E := by
  by_contra! h'
  have hε : 0 < (s.charge a - (B+E))/2 := half_pos (sub_pos.mpr h')
  obtain ⟨_,h₁,h₂⟩ := ((s.comparison a hc hp he h hε).and_eventually hb).exists
  linarith only [h',h₁,h₂]

/-- 所有系数皆非负，故每个上界可以分别代入。 -/
theorem valuation_le (x : ℝ) (hw : ∀ i, s.weight i ∈ Set.Icc 0 s.Z)
    (P : Fin s.num → ℝ) (Q : Fin s.rows → ℝ)
    (hf : ∀ h, a.W x (s.out h).low ≤ P h) (hd : ∀ i, a.W x (s.leaf i).low ≤ Q i) :
    s.valuation a x ≤ (∑ h, P h) + ∑ i, s.weight i * (s.Z - s.weight i) * Q i :=
  (add_le_add (Finset.sum_le_sum fun h _ => hf h)
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i)
      (mul_nonneg (hw i).1 (sub_nonneg.mpr (hw i).2))))

end Trial
end Goldbach.Cubic.Period
end
end FileRieszSweep

section FileRieszPayoff
/-!
SPDX-License-Identifier: Apache-2.0

# 从有限非空单片比较到三项解析结论

精确使用原群与圆分群的笛卡尔积，标签不去重，只有空的半开区间被移除。
先在底域消去全空的测试。对非空测试，辅助素数可随测试增长，
截断门槛和最终常数只依赖底域。文末下界仍是单列的待证条件。
-/

noncomputable section

namespace Goldbach.Carry.Cyc.Fiber

open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Quotient.Window (primeShare)
open scoped Classical Pointwise

/-- 一个端点退化时，完整交长为零。 -/
theorem flat_contact (a x y : ℝ) : Goldbach.Cubic.Period.contact a a x y = 0 := by
  have hc : min a y ≤ max a x := (min_le_left _ _).trans (le_max_left _ _)
  rw [Goldbach.Cubic.Period.contact,ite_eq_right hc.not_gt]

/-- 等端点的族无需进行算术比较。 -/
theorem flat_value {G ι : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
    (sh : G → ℕ → ℝ) (K : ℕ) (v : ι → Band G) (h : ∀ i, (v i).lo = (v i).hi) :
    Family.residual sh K v = 0 := by
  have h₁ (i : ι) : (v i).depth = 0 := by
    rw [Band.depth,h i,sub_self,mul_zero]
  have h₂ (i j : ι) : Band.cost sh K (v i) (v j) 1 = 0 := by
    rw [Band.cost,table,h i]
    simp only [flat_contact,mul_zero,sum_const_zero]
  simp only [Family.residual,Family.cost,Family.depth,h₁,h₂,sum_const_zero,
    mul_zero,zero_div,sub_zero]

section

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)

abbrev indexes := Dyadic.leafSet (copyIndex F E M hd) t r hr

abbrev strips := Dyadic.copiedSteps (copyIndex F E M hd) t r hr

/-- 对每个存活标签取一次单位振幅，保留其实际端点。 -/
def pieceAt (hM : 7 ≤ M) (i : indexes F E M hd t r hr) : Slice E M where
  S := Sparse.piece (strips F E M hd t r hr) i
  large := hM
  unit := rfl
  short := (Dyadic.leaf_bounds (copyIndex F E M hd) t r hr i).2.2.2.2.2
  active := (Dyadic.leaf_bounds (copyIndex F E M hd) t r hr i).2.2.2.1

abbrev bill (L : ℝ) := Sparse.coeff (strips F E M hd t r hr) L

/-- 单片和在每个实点恢复底域副本，包括相同标签处的相邻端点。 -/
theorem recover (hM : 7 ≤ M) (L : ℝ) (g : Gal(E/ℚ)) (x : ℝ) :
    (∑ i : indexes F E M hd t r hr, bill F E M hd t r hr L i *
      Far.readBand (pieceAt F E M hd t r hr hM i).S g x) =
    L * Far.profile (Dyadic.steps t r hr) ((copyIndex F E M hd).symm g).1 x :=
  Dyadic.leaf_sum_base (copyIndex F E M hd) t r hr L g x

/-- 正权值只出现在记录中的原层号。 -/
theorem bill_formula (L : ℝ) (i : indexes F E M hd t r hr) :
    bill F E M hd t r hr L i = L * Dyadic.height i.val.2.val := rfl

/-- 只保留需要下界的那个有限比较。 -/
def Comparison (hM : 7 ≤ M) (L : ℝ) (J : ℕ) :=
  Before F E M (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
    (bill F E M hd t r hr L) hd t r hr L (Dyadic.height m) J

theorem recover_bound (K : ℕ) (hM : 7 ≤ M) {L : ℝ} {J : ℕ}
    (hL : 0 < L) (hj : 0 < J)
    (hb : 2 * (2 + cellBound E M) * Dyadic.height m ^ 2 ≤ J)
    (hw : (5/2) * Dyadic.height m ^ 2 ≤ (M:ℝ) - 1)
    (hc : Comparison F E M hd t r hr hM L J) :
    Family.residual (primeShare F) K (Dyadic.steps t r hr) ≤ rateCost F*m + 3 := by
  refine charge_bound F E M (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
    (bill F E M hd t r hr L) hd t r hr K hL hj hb ?_ ?_ hw hc
  · exact Dyadic.leaf_weight (copyIndex F E M hd) t r hr hL.le
  · intro i
    exact (Dyadic.leaf_bounds (copyIndex F E M hd) t r hr i).2.2.1

end

open Goldbach.Triangle Goldbach.Triangle.Phase
open Goldbach.Triangle.Phase.Contact
open Goldbach.Quotient
open Goldbach.Compositum.Continuation
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory

/-- 辅助圆分素数既避开判别式，又覆盖全部远端修正。 -/
theorem choose_size (F : Type) [Field F] [NumberField F] (m : ℕ) :
    ∃ M : ℕ, M.Prime ∧ 7 ≤ M ∧ ¬ (M : ℤ) ∣ discr F ∧
      (5/2) * Dyadic.height m ^ 2 ≤ (M:ℝ) - 1 := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((5/2) * Dyadic.height m ^ 2 + 1)
  obtain ⟨M,hp,hu,_,hd⟩ := Goldbach.Cyclotomic.large_prime F (max n 7)
  have h₁ : n < M := lt_of_le_of_lt (le_max_left _ _) hu
  have h₂ : 7 < M := lt_of_le_of_lt (le_max_right _ _) hu
  exact ⟨M,hp,h₂.le,hd,le_sub_iff_add_le.mpr (hn.trans (Nat.cast_le.mpr h₁.le))⟩

/-- 每个非空测试只需一个比较尺度与一条有限链。 -/
def ArithmeticLower : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E] [IsTotallyComplex F]
    (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
    (hd : ¬ (M:ℤ) ∣ discr F) (hM : 7 ≤ M)
    (m : ℕ) (_ : 1 ≤ m) (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r),
    (indexes F E M hd t r hr).Nonempty →
    ∃ (L : ℝ) (J : ℕ), 0 < L ∧ 0 < J ∧
      2 * (2 + cellBound E M) * Dyadic.height m ^ 2 ≤ J ∧
      Comparison F E M hd t r hr hM L J

/-- 选择辅助域之后完全消掉它的规模。 -/
theorem on_test (h : ArithmeticLower)
    (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F]
    (K m : ℕ) (hm : 1 ≤ m) (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r) :
    Family.residual (primeShare F) K (Dyadic.steps t r hr) ≤ rateCost F*m + 3 := by
  obtain ⟨M,hp,hM,hd,hw⟩ := choose_size F m
  letI : Fact M.Prime := ⟨hp⟩
  let E := CyclotomicField M F
  letI : IsGalois ℚ E := Goldbach.Cyclotomic.galois F E M
  by_cases hne : (indexes F E M hd t r hr).Nonempty
  · obtain ⟨L,J,hL,hJ,hb,hc⟩ := h F E M hd hM m hm t r hr hne
    exact recover_bound F E M hd t r hr K hM hL hJ hb hw hc
  · have hz : ∀ i : Fin m, (Dyadic.steps t r hr i).lo = (Dyadic.steps t r hr i).hi := by
      intro i
      have hv : ¬ r i.val < Dyadic.edge (i.val+1) :=
        fun e => hne ((Dyadic.leaf_nonempty (copyIndex F E M hd) t r hr).mpr ⟨i,e⟩)
      exact congrArg Real.exp (le_antisymm (hr i.val i.isLt).2 (le_of_not_gt hv))
    rw [flat_value _ _ _ hz]
    exact add_nonneg (mul_nonneg (rateCost_pos F).le (Nat.cast_nonneg _)) (by norm_num)

/-- 同一常数适用于一切二进测试，且不再依赖辅助域。 -/
theorem all_tests (h : ArithmeticLower) : ScalarUpper := by
  intro F _ _ _ _
  refine ⟨threshold F,rateCost F + 3,le_rfl,add_nonneg (rateCost_pos F).le (by norm_num),?_⟩
  intro m hm
  apply simple_bound_iff.mpr
  intro t r hr
  rw [← Grid.exact_residual (threshold F) t hr]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc := on_test h F (threshold F) m hm t r hr
  exact hc.trans (by linarith only [hm'])

/-- 此处明确保留尚需验证的算术下界。 -/
theorem finish_conditional (h : ArithmeticLower) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  joint_of_upper supply (all_tests h)

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 用未合并单片的无穷处总价收口

合并不相交的标签时，无穷处的交叉项可能严格为负。
因此不能把各单片无穷处费用之和替换成合并后的费用来作下界。
本文件将真正的行差保留到最后，只在求上界时逐片使用熵估计。
底域有限位费用仍然是合并后整条行的费用。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cyclotomic
open Goldbach.Quotient.Window (primeShare)
open scoped Classical Pointwise

section Single

variable {G ι τ : Type} [Group G] [Fintype τ] [Nonempty τ] [Fintype ι]
variable (c : τ → G) (hc : ∀ i, c i*c i = 1)

/-- 不涉及任何交叉项的单片定价。 -/
theorem singles_upper {Y : ℝ} (s : ι → Band G) (h : ∀ i, Small Y (s i)) (w : ι → ℝ) :
    (∑ i, (w i)^2 * archGamma c hc (single (s i))) ≤
      (∑ i, (w i)^2 / (s i).lo) / 2 := by
  rw [Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  have hs := single_bound c hc (h i) 0
  rw [contribution,zero_mul,zero_div,add_zero,max_self,add_zero] at hs
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg (w i))).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Single

section Actual

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (U : Finset ((ZMod M)ˣ × Fin m)) (v : U → Slice E M)
variable (w : U → ℝ)

def unmerged :=
  ∑ i, (w i)^2 * archGamma (conjugation F E M) (reflection F E M) (single (v i).S)

def due (X Z : ℝ) (J : ℕ) :=
  ∑ i, let P := ((v i).beginning F E M).atCut X
       remaining (conjugation F E M) (reflection F E M) 0 P.S P.table.band J (level Z (w i) J)

theorem due_eq (X Z : ℝ) (J : ℕ) :
    due F E M U v w X Z J =
      excessAt F E M U v w X Z J + unmerged F E M U v w := by
  unfold due excessAt unmerged
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Slice.extra
  dsimp only
  exact (sub_add_cancel _ _).symm

variable (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)

/-- 末行只收取有限处净差，全部无穷处另按每一步的输入减存储计入。 -/
def retained (L : ℝ) (A : Slots E M) :=
  A.actual F (conjugation F E M) (reflection F E M) (finalBand F E M hd t r hr L) -
    archGamma (conjugation F E M) (reflection F E M) (finalBand F E M hd t r hr L)

/-- 加权后的单片总价除以圆分纤维数，恰受二进层数的线性上界控制。 -/
theorem unmerged_upper (hM : 7 ≤ M) (L : ℝ) :
    unmerged F E M (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
      (bill F E M hd t r hr L) / ((M:ℝ)-1) ≤ L^2 * (2*m) := by
  let e := copyIndex F E M hd
  let f := Dyadic.copiedSteps e t r hr
  have su := singles_upper (conjugation F E M) (reflection F E M) (Sparse.piece f)
    (Dyadic.leaf_small e t r hr (show (7:ℝ) ≤ M by exact_mod_cast hM)) (Sparse.coeff f L)
  have sb := Dyadic.leaf_weight_budget e t r hr L
  rw [units_cast M] at sb
  rw [div_le_iff₀ (Goldbach.Cyclotomic.width_pos M)]
  refine su.trans ?_
  change (∑ i : Dyadic.leafSet e t r hr, (Sparse.coeff f L i)^2 /
    (Sparse.piece f i).lo) / 2 ≤ _
  exact (div_le_div_of_nonneg_right sb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- 用底域的判别式常数支付底域等频部分。 -/
theorem ground_budget (L : ℝ) :
    badConstant F * sqMass (times L (Dyadic.steps t r hr)) ≤
      L^2 * (max (2 * badConstant F) 0 * m) := by
  have h := Dyadic.steps_disjoint t r hr
  have h₀ := (sqMass_bounds h).1
  have h₁ : sqMass (Dyadic.steps t r hr) ≤ 2 * m := by
    have hh := sqMass_half_budget _ h (Dyadic.steps_narrow t r hr)
    linarith only [hh,Dyadic.steps_budget t r hr]
  have hw := mul_le_mul (le_max_left (2 * badConstant F) 0) h₁ h₀ (le_max_right _ _)
  rw [sq_scale]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg L)]

theorem adjusted_upper (K : ℕ) (hM : 7 ≤ M) {L : ℝ} (hL : 0 ≤ L) (A : Slots E M)
    (ha : cutsEnough F E M t r hr L A) :
    (retained F E M hd t r hr L A +
      unmerged F E M (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
        (bill F E M hd t r hr L)) / ((M:ℝ)-1) ≤
      L^2 * (rateCost F*m - Family.residual (primeShare F) K (Dyadic.steps t r hr)) := by
  have hx := Dyadic.steps_disjoint t r hr
  have hp (i) : 0 ≤ (times L (Dyadic.steps t r hr) i).amp :=
    mul_nonneg hL (Dyadic.steps_nonneg t r hr i)
  have h := terminal F E M hd (times L (Dyadic.steps t r hr)) A K
    (conjugation F E M) (reflection F E M) ha.1 hp (disjoint_scale _ hx _) ha.2
  dsimp only at h
  rw [take_residual] at h
  have hu := unmerged_upper F E M hd t r hr hM L
  have hb := ground_budget F t r hr L
  rw [retained,add_div,sub_div,rateCost]
  unfold finalBand
  linarith only [h,hu,hb]

/-- 从实际叶输入、存储行和留行得出的原始净差。 -/
def Floors (L H : ℝ) (J : ℕ) : Prop :=
  ∃ᶠ X : ℝ in atTop, ∃ (T : U → ℕ → Slots E M) (A : Slots E M),
    (∀ i k, k < J → (v i).fit E M X (T i k)) ∧ cutsEnough F E M t r hr L A ∧
      -((M-1:ℝ)*L^2) ≤
        retained F E M hd t r hr L A + bank F E M U v w X (L*H) J T +
        due F E M U v w X (L*H) J

def Selected (hM : 7 ≤ M) (L : ℝ) (J : ℕ) :=
  Floors F E M hd (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
    (bill F E M hd t r hr L) t r hr L (Dyadic.height m) J

theorem adjusted_bound (K : ℕ) (hM : 7 ≤ M) {L : ℝ} {J : ℕ}
    (hL : 0 < L) (hj : 0 < J)
    (hb : 2 * (2 + cellBound E M) * Dyadic.height m ^ 2 ≤ J)
    (hm : (5/2) * Dyadic.height m ^ 2 ≤ (M:ℝ) - 1)
    (h : Selected F E M hd t r hr hM L J) :
    Family.residual (primeShare F) K (Dyadic.steps t r hr) ≤ rateCost F*m + 3 := by
  let e := copyIndex F E M hd
  let I := indexes F E M hd t r hr
  let s := pieceAt F E M hd t r hr hM
  let b := bill F E M hd t r hr L
  let H := Dyadic.height m
  have hw : ∀ i, 0 ≤ b i ∧ b i ≤ L*H := Dyadic.leaf_weight e t r hr hL.le
  have ha : ∀ i : I, (2:ℝ)^i.val.2.val ≤ (s i).S.lo :=
    fun i => (Dyadic.leaf_bounds e t r hr i).2.2.1
  rw [show rateCost F*m + 3 = rateCost F*m + 1 + 2 by ring]
  apply end_price_close
  intro ε he
  have hm' := Goldbach.Cyclotomic.width_pos M
  have hz : 0 < (M-1:ℝ)*L^2 := mul_pos hm' (sq_pos_of_pos hL)
  have hp := paid_lifts F E M hd I s ha (mul_pos he hz) hj hb hw
  unfold Selected Floors at h
  obtain ⟨X,⟨T,A,hs,hc,hl⟩,hX⟩ := (h.and_eventually hp).exists
  have hh := (hX T hs).le
  rw [units_cast M] at hh
  have hu := adjusted_upper F E M hd t r hr K hM hL.le A hc
  have hu' : -((M-1:ℝ)*L^2*2) ≤
      retained F E M hd t r hr L A + unmerged F E M I s b +
        bank F E M I s b X (L*H) J T := by
    change -((M-1:ℝ)*L^2) ≤ retained F E M hd t r hr L A +
      bank F E M I s b X (L*H) J T + due F E M I s b X (L*H) J at hl
    rw [due_eq] at hl
    linarith only [hl,excess_bound F E M I s b X hj hw ha hm]
  have hc' := end_price hm' hL hu hh hu'
  rwa [mul_div_cancel_right₀ _ hz.ne'] at hc'

end Actual

open Goldbach.Triangle Goldbach.Triangle.Phase
open Goldbach.Triangle.Phase.Contact
open Goldbach.Quotient
open Goldbach.Compositum.Continuation
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory

/-- 每个非空测试只需一个比较尺度与一条有限链。 -/
def NetLower : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E] [IsTotallyComplex F]
    (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
    (hd : ¬ (M:ℤ) ∣ discr F) (hM : 7 ≤ M)
    (m : ℕ) (_ : 1 ≤ m) (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r),
    (indexes F E M hd t r hr).Nonempty →
    ∃ (L : ℝ) (J : ℕ), 0 < L ∧ 0 < J ∧
      2 * (2 + cellBound E M) * Dyadic.height m ^ 2 ≤ J ∧
      Selected F E M hd t r hr hM L J

/-- 选择辅助域之后完全消掉它的规模。 -/
theorem net_estimate (h : NetLower)
    (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F]
    (K m : ℕ) (hm : 1 ≤ m) (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r) :
    Family.residual (primeShare F) K (Dyadic.steps t r hr) ≤ rateCost F*m + 3 := by
  obtain ⟨M,hp,hM,hd,hw⟩ := choose_size F m
  letI : Fact M.Prime := ⟨hp⟩
  let E := CyclotomicField M F
  letI : IsGalois ℚ E := Goldbach.Cyclotomic.galois F E M
  by_cases hne : (indexes F E M hd t r hr).Nonempty
  · obtain ⟨L,J,hL,hJ,hb,hc⟩ := h F E M hd hM m hm t r hr hne
    exact adjusted_bound F E M hd t r hr K hM hL hJ hb hw hc
  · have hz : ∀ i : Fin m, (Dyadic.steps t r hr i).lo = (Dyadic.steps t r hr i).hi := by
      intro i
      have hv : ¬ r i.val < Dyadic.edge (i.val+1) :=
        fun e => hne ((Dyadic.leaf_nonempty (copyIndex F E M hd) t r hr).mpr ⟨i,e⟩)
      exact congrArg Real.exp (le_antisymm (hr i.val i.isLt).2 (le_of_not_gt hv))
    rw [flat_value _ _ _ hz]
    exact add_nonneg (mul_nonneg (rateCost_pos F).le (Nat.cast_nonneg _)) (by norm_num)

/-- 同一常数适用于一切二进测试，且不再依赖辅助域。 -/
theorem all_net_tests (h : NetLower) : ScalarUpper := by
  intro F _ _ _ _
  refine ⟨threshold F,rateCost F + 3,le_rfl,add_nonneg (rateCost_pos F).le (by norm_num),?_⟩
  intro m hm
  apply simple_bound_iff.mpr
  intro t r hr
  rw [← Grid.exact_residual (threshold F) t hr]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc := net_estimate h F (threshold F) m hm t r hr
  exact hc.trans (by linarith only [hm'])

/-- 此处明确保留尚需验证的算术下界。 -/
theorem joint_of_net_lower (h : NetLower) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  joint_of_upper supply (all_net_tests h)

end Goldbach.Carry.Cyc.Fiber

end

/-!
SPDX-License-Identifier: Apache-2.0

# 实际阶梯的行与守恒

低段的下标有单点、截断数字表和二进层三种形状。
在每一行保留它自身的有限下标，以免重排时丢失重数。
在片内逐步相消平方量，整行处只使用已证的加权平方恒等式。
无穷处的差额独立计算，不需要假设合带可加。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Carry (Input)
open Goldbach.Cyclotomic
open scoped Classical Pointwise

namespace Assembly

/-- 一行中允许有重合标签和重复项。 -/
structure Line (G : Type) where
  shape : Type
  finite : Fintype shape
  terms : shape → Band G

namespace Line

variable {G : Type}

def make {ι : Type} [Fintype ι] (v : ι → Band G) : Line G := ⟨ι,inferInstance,v⟩

def mass (u : Line G) :=
  letI := u.finite
  sqMass u.terms

variable [Group G] {τ : Type} [Fintype τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

def fee (u : Line G) :=
  letI := u.finite
  archGamma c hc u.terms

end Line

section One

variable {G : Type} [Group G] [Fintype G] {M : ℕ} [Fact M.Prime]
variable (P : Input G M)

def start : Line G := Line.make (single P.S)
def table : Line G := Line.make P.bands
def storeAt (a : ℕ → ℝ) (k : ℕ) : Line G :=
  Line.make (node P.S P.table.band (a k) (a (k+1)))

theorem equal_scale (r : ℝ) :
    node P.S P.table.band r r = times r P.bands := by
  funext i
  cases i <;> simp [Input.bands,node,times,weight]

theorem scaled_mass {ι : Type} [Fintype ι] (v : ι → Band G) (x : ℝ) :
    sqMass (times x v) = x^2 * sqMass v := by
  unfold sqMass
  rw [on_times]

/-- 即使某一步两种权重相同，左右也按相同重数入账。 -/
theorem step_mass (a : ℕ → ℝ) (k : ℕ) :
    (a k)^2 * (start P).mass + (a (k+1))^2 * (table P).mass =
      (a (k+1))^2 * (start P).mass + (storeAt P a k).mass := by
  have h := square_cancel P.small P.table.thin P.same (a k) (a (k+1))
  rw [equal_scale P,scaled_mass,scaled_mass,scaled_mass] at h
  exact h

theorem ladder_mass (a : ℕ → ℝ) (J : ℕ) :
    (a 0)^2 * (start P).mass + (∑ k ∈ range J, (a (k+1))^2 * (table P).mass) =
      (a J)^2 * (start P).mass + ∑ k ∈ range J, (storeAt P a k).mass := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih,step_mass P a k]

theorem paid_mass (Z w : ℝ) {J : ℕ} (hj : 0 < J) :
    Z^2 * (start P).mass +
        (∑ k ∈ range J, (level Z w J (k+1))^2 * (table P).mass) =
      w^2 * (start P).mass + ∑ k ∈ range J, (storeAt P (level Z w J) k).mass := by
  simpa only [level_start,level_end Z w hj] using ladder_mass P (level Z w J) J

variable {τ : Type} [Fintype τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

/-- 差额的输入端用各行单独的无穷处费用，存储端保留整行。 -/
theorem ladder_fee (Z w : ℝ) (J : ℕ) :
    Z^2 * (start P).fee c hc +
        (∑ k ∈ range J, (level Z w J (k+1))^2 * (table P).fee c hc) -
        (∑ k ∈ range J, (storeAt P (level Z w J) k).fee c hc) =
      remaining c hc 0 P.S P.table.band J (level Z w J) := by
  simp only [remaining,contribution,level_start,zero_mul,zero_div,add_zero,
    equal_scale P,arch_times]
  rfl

end One

/-- 行表保留初始单片、各级完整母带以及存下的较大行。 -/
structure Ledger (G I : Type) (J : ℕ) where
  origin : I → Line G
  full : I → Line G
  stash : I → ℕ → Line G
  finalRow : Line G
  Z : ℝ
  amount : I → ℕ → ℝ

namespace Ledger

variable {G I : Type} {J : ℕ} (d : Ledger G I J)
def leaf : I ⊕ (I × Fin J) → Line G :=
  Sum.elim d.origin (fun z => d.full z.1)

def factor : I ⊕ (I × Fin J) → ℝ :=
  Sum.elim (fun _ => d.Z) (fun z => d.amount z.1 (z.2.val+1))

def result : Unit ⊕ (I × Fin J) → Line G :=
  Sum.elim (fun _ => d.finalRow) (fun z => d.stash z.1 z.2.val)

variable [Fintype I]

def entry (u : Line G → ℝ) (i : I) :=
  d.Z^2 * u (d.origin i) +
    (∑ k ∈ range J, (d.amount i (k+1))^2 * u (d.full i)) -
    (∑ k ∈ range J, u (d.stash i k))

/-- 不依赖于定价规则的有限重排。 -/
theorem rearrange (u : Line G → ℝ) :
    (∑ h, u (d.result h)) - (∑ i, (d.factor i)^2 * u (d.leaf i)) =
      u d.finalRow - ∑ i, d.entry u i := by
  simp only [result,factor,leaf,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_unique,Fintype.sum_prod_type]
  have hs (i : I) : (∑ k : Fin J, u (d.stash i k.val)) =
      ∑ k ∈ range J, u (d.stash i k) :=
    Fin.sum_univ_eq_sum_range (fun k => u (d.stash i k)) J
  have hi (i : I) : (∑ k : Fin J, (d.amount i (k.val+1))^2 * u (d.full i)) =
      ∑ k ∈ range J, (d.amount i (k+1))^2 * u (d.full i) :=
    Fin.sum_univ_eq_sum_range (fun k => (d.amount i (k+1))^2 * u (d.full i)) J
  simp only [hs,hi,entry,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

def Conserved : Prop :=
  (∑ h, (d.result h).mass) = ∑ i, (d.factor i)^2 * (d.leaf i).mass

theorem conserved_iff :
    d.Conserved ↔ d.finalRow.mass = ∑ i, d.entry Line.mass i := by
  unfold Conserved
  rw [← sub_eq_zero,d.rearrange Line.mass,sub_eq_zero]

end Ledger

section Build

variable {G I : Type} [Group G] [Fintype G] {M : ℕ} [Fact M.Prime]
variable (s : I → Input G M) (y : Line G) (w : I → ℝ) (Z : ℝ) (J : ℕ)

def stack : Ledger G I J where
  origin i := start (s i)
  full i := table (s i)
  stash i := storeAt (s i) (level Z (w i) J)
  finalRow := y
  Z := Z
  amount i := level Z (w i) J

theorem stack_conserved [Fintype I] (hj : 0 < J)
    (h : (∑ i, (w i)^2 * (start (s i)).mass) = y.mass) :
    (stack s y w Z J).Conserved := by
  rw [Ledger.conserved_iff]
  refine h.symm.trans (sum_congr rfl fun i _ => ?_)
  symm
  apply sub_eq_iff_eq_add.mpr
  exact paid_mass (s i) Z (w i) hj

variable {τ : Type} [Fintype τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

theorem stack_charge [Fintype I] :
    let d := stack s y w Z J
    (∑ h, (d.result h).fee c hc) - (∑ i, (d.factor i)^2 * (d.leaf i).fee c hc) =
        y.fee c hc - ∑ i, remaining c hc 0 (s i).S (s i).table.band J (level Z (w i) J) := by
  intro d
  rw [d.rearrange (Line.fee c hc)]
  exact congrArg (fun z => y.fee c hc - z)
    (sum_congr rfl fun i _ => ladder_fee (s i) c hc Z (w i) J)

end Build

section Actual

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (hM : 7 ≤ M) (L X Z : ℝ) (J : ℕ)

/-- 每个存活标签只截断一次，全部阶梯沿用相同的数字表。 -/
def grid (i : indexes F E M hd t r hr) : Input Gal(E/ℚ) M :=
  ((pieceAt F E M hd t r hr hM i).beginning F E M).atCut X

def actual : Ledger Gal(E/ℚ) (indexes F E M hd t r hr) J :=
  stack (grid F E M hd t r hr hM X) (Line.make (finalBand F E M hd t r hr L))
    (bill F E M hd t r hr L) Z J

/-- 不假定系数非零。实际末行的平方量恰接上所有最后的最小行。 -/
theorem actual_conserved (hj : 0 < J) :
    (actual F E M hd t r hr hM L X Z J).Conserved := by
  unfold actual
  apply stack_conserved _ _ _ _ _ hj
  exact Dyadic.leaf_weighted_mass (copyIndex F E M hd) t r hr L

theorem actual_charge :
    let d := actual F E M hd t r hr hM L X Z J
    let c := conjugation F E M
    let hc := reflection F E M
    (∑ h, (d.result h).fee c hc) - (∑ i, (d.factor i)^2 * (d.leaf i).fee c hc) =
      archGamma c hc (finalBand F E M hd t r hr L) -
        due F E M (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
          (bill F E M hd t r hr L) X Z J := by
  exact stack_charge (grid F E M hd t r hr hM X) (Line.make (finalBand F E M hd t r hr L))
    (bill F E M hd t r hr L) Z J (conjugation F E M) (reflection F E M)

end Actual

end Assembly
end Goldbach.Carry.Cyc.Fiber
end
end FileRieszPayoff
