import Conjectures.Goldbach.AlreadZetaCompositumC4.Block016
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block017
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block013
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block014
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block015
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block006

section FileRieszCollect
/-!
SPDX-License-Identifier: Apache-2.0

# 对整批实槽读数的一致极化

槽数、非分歧类上的具体分配和底层试验参数均不用预先固定。
只要求给出的素幂覆盖截断内的接触，两个方向分别读到相应圆分值。
先选 X 再实例化表，极限中的主项对所有合格读数完全相同。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Arch.Carry.Input

open Filter Finset
open Far
open scoped Topology Classical

variable {G τ ι : Type*} [Group G] [Fintype G] {M : ℕ} [Fact M.Prime]
variable (P : Input G M)

def Uniform : Prop := ∀ f : (ZMod M)ˣ → ℝ,
  (∑ g, f (P.j g)) / (Fintype.card G : ℝ) = Goldbach.Carry.Cyc.avg f

def Fits (s : Goldbach.Carry.Cyc.Fiber.Table G) (X : ℝ) :=
  s.Aligned P.j ∧ Goldbach.Carry.Cyc.Raw.Covers ⌊X / P.S.lo⌋₊ s.terms

omit [Group G] in
theorem vector_eq : Goldbach.Carry.Cyc.Fiber.vector P.bands =
    Goldbach.Carry.Cyc.Fiber.digits P.j (rate M P.S.lo) (rate M P.S.hi) P.X := by
  funext u g
  exact P.full g u

omit [Group G] in
theorem bounds (i : Unit ⊕ P.table.Index) :
    P.S.lo ≤ (P.bands i).lo ∧ (P.bands i).hi ≤ P.X := by
  cases i with
  | inl e => exact ⟨le_rfl,P.setup.cut⟩
  | inr e => exact P.range e

omit [Group G] [Fintype G] in
theorem lower_cap {v : Band G} (hr : v.hi ≤ P.X) :
    ⌊(M:ℝ)*(rate M P.S.lo*v.hi)⌋₊ ≤ ⌊P.X/P.S.lo⌋₊ := by
  have hp := Goldbach.Carry.Cyc.mod_pos M
  have ha := P.S.pos
  apply Nat.floor_mono
  rw [show (M:ℝ)*(rate M P.S.lo*v.hi) = v.hi/P.S.lo by
    unfold rate
    field_simp]
  exact div_le_div_of_nonneg_right hr ha.le

omit [Group G] [Fintype G] [Fact M.Prime] in
theorem upper_cap {v : Band G} (hl : P.S.lo ≤ v.lo) :
    ⌊P.X/v.lo⌋₊ ≤ ⌊P.X/P.S.lo⌋₊ := by
  have hx := P.setup.top_pos.trans_le P.setup.cut
  exact Nat.floor_mono (div_le_div_of_nonneg_left hx.le P.S.pos hl)

theorem smaller {a b : ℕ} {T : Finset ℕ} (hab : a ≤ b)
    (hb : Goldbach.Carry.Cyc.Raw.Covers b T) : Goldbach.Carry.Cyc.Raw.Covers a T :=
  fun _ hn => hb _ (Finset.Icc_subset_Icc_right hab hn)

theorem test_exact [Fintype ι] {s : Goldbach.Carry.Cyc.Fiber.Table G}
    (hu : P.Uniform) (hs : P.Fits s P.X)
    (v : ι → Band G) (hv : ∀ i, P.S.lo ≤ (v i).lo ∧ (v i).hi ≤ P.X) :
    s.polar P.bands v = P.finiteTest v P.X := by
  obtain ⟨hB,hR⟩ := P.masses hu
  exact s.exact_sum hs.1 (rate_pos M P.setup.top_pos).le
    (rate_anti M P.S.pos P.S.ordered) P.bands v P.vector_eq hB hR
    (fun i => smaller (P.lower_cap (v := v i) (hv i).2) hs.2)
    (fun i => smaller (P.upper_cap (v := v i) (hv i).1) hs.2)

theorem exact_self {s : Goldbach.Carry.Cyc.Fiber.Table G}
    (hu : P.Uniform) (hs : P.Fits s P.X) :
    s.polar P.bands P.bands = P.finiteTest P.bands P.X :=
  P.test_exact hu hs P.bands P.bounds

theorem exact_cell {s : Goldbach.Carry.Cyc.Fiber.Table G}
    (hu : P.Uniform) (hs : P.Fits s P.X) :
    s.polar P.bands (single P.S) = P.finiteTest (single P.S) P.X :=
  P.test_exact hu hs (single P.S) (fun _ => ⟨le_rfl,P.setup.cut⟩)

theorem exact_cut (hu : P.Uniform) {X : ℝ} (hx : P.S.hi ≤ X)
    {s : Goldbach.Carry.Cyc.Fiber.Table G} (hs : P.Fits s X) :
    s.polar (P.atCut X).bands (P.atCut X).bands = P.finiteTest (P.atCut X).bands X ∧
    s.polar (P.atCut X).bands (single P.S) = P.finiteTest (single P.S) X := by
  have he : (P.atCut X).X = X := max_eq_right hx
  have h : (P.atCut X).Fits s (P.atCut X).X := by rw [he]; exact hs
  have h₁ := (P.atCut X).exact_self hu h
  have h₂ := (P.atCut X).exact_cell hu h
  rw [he] at h₁ h₂
  exact ⟨h₁,h₂⟩

variable [Fintype τ] [Nonempty τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

def selfCharge (s : Goldbach.Carry.Cyc.Fiber.Table G) :=
  archGamma c hc P.bands + s.polar P.bands P.bands / 2

def cellCharge (s : Goldbach.Carry.Cyc.Fiber.Table G) :=
  archGamma c hc (Sum.elim (single P.S) P.bands) - archGamma c hc (single P.S)
    - archGamma c hc P.bands + s.polar P.bands (single P.S)

/-- The full conclusion uses an ordinary limit, uniform in the table. -/
theorem small_charges (hu : P.Uniform) (hopp : ∀ i g, P.j (c i*g) = -P.j g)
    (hs : P.S.lo < P.S.hi) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ s, P.Fits s X →
      |(P.atCut X).selfCharge c hc s| < ε ∧ |(P.atCut X).cellCharge c hc s| < ε := by
  have h₁ := (P.diagonal_limit c hc hopp hs).div_const (2:ℝ)
  have h₂ := P.polarized_limit c hc hopp hs (single P.S)
  rw [zero_div] at h₁
  filter_upwards [eventually_ge_atTop P.S.hi,
    h₁.eventually (Metric.ball_mem_nhds _ he),h₂.eventually (Metric.ball_mem_nhds _ he)]
    with X hx ha hb s ht
  rw [Real.dist_eq,sub_zero] at ha hb
  obtain ⟨hL,hR⟩ := P.exact_cut hu hx ht
  constructor
  · rw [selfCharge,hL]
    rw [add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ha
    exact ha
  · unfold cellCharge
    change |archGamma c hc (Sum.elim (single P.S) (P.atCut X).bands) -
        archGamma c hc (single P.S) - archGamma c hc (P.atCut X).bands +
        s.polar (P.atCut X).bands (single P.S)| < ε
    rwa [hR]

end Goldbach.Cubic.Period.Arch.Carry.Input
end
end FileRieszCollect

section FileRieszPolar
/-!
SPDX-License-Identifier: Apache-2.0

# 有序读数的极化

有限处按有序方向积分，不能假定交换两个标签后这项不变。
将整张读数写成有序带对的和，极化时合并两个不同方向的项。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Reading
open NumberField
open Goldbach.Quotient.Window (primeShare)
open Arch Arch.Far
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

theorem turn (f : ι → κ → τ → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] (a : Reading M)

/-- 此处交换两带的次序不保证不变。 -/
def kernel (x : ℝ) (u v : Band Gal(M/ℚ)) :=
  ((∑ i, (arch (a.main.conj i) (a.main.invol i) gamma0).pair (cell u) (cell v)) /
      (2 * Fintype.card Gal(M/ℚ) : ℝ) +
    a.main.disc * (square Gal(M/ℚ)).pair (cell u) (cell v) / 2) -
  (Band.cost (primeShare M) a.main.cutoff u v 1 -
    u.width * v.depth / Fintype.card Gal(M/ℚ)) -
  ∑ k, (a.extra k).linear.pair x u v

def mix (x : ℝ) (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :=
  ∑ i, ∑ j, a.kernel x (u i) (v j)

theorem evaluation (x : ℝ) (u : ι → Band Gal(M/ℚ)) :
    a.W x u = a.mix x u u := by
  have hg : (∑ i, ∑ j, ∑ k,
      (arch (a.main.conj k) (a.main.invol k) gamma0).pair (cell (u i)) (cell (u j))) =
      ∑ k, (arch (a.main.conj k) (a.main.invol k) gamma0).onBands u :=
    turn _
  have hr : (∑ i, ∑ j, ∑ k, (a.extra k).linear.pair x (u i) (u j)) = a.rem x u :=
    turn _
  unfold mix kernel
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.mul_sum,hr,hg]
  simp only [Family.width,Family.depth,W,FormData.energy,FormData.finitePart,
    Family.residual,Family.cost,archGamma,contribution,sqMass,Form.onBands,Form.total,
    Form.cross,← Finset.sum_mul]
  <;> rfl

theorem kernel_times (x b d : ℝ) (u v : Band Gal(M/ℚ)) :
    a.kernel x (Far.weight b u) (Far.weight d v) = b*d*a.kernel x u v := by
  simp only [kernel,Far.weight,Form.pair,cell,Site.linear_pair,Band.unit,
    Band.cost,Band.width,Band.depth,← Finset.mul_sum]
  ring

theorem mix_times (x b d : ℝ) (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :
    a.mix x (times b u) (times d v) = b*d*a.mix x u v := by
  simp only [mix,times,kernel_times,Finset.mul_sum]

theorem split (x : ℝ) (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :
    a.W x (Sum.elim u v) = a.W x u + a.W x v + (a.mix x u v + a.mix x v u) := by
  simp only [evaluation,mix,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  ring

theorem node_split (x : ℝ) (S : Band Gal(M/ℚ)) (v : ι → Band Gal(M/ℚ)) (b d : ℝ) :
    a.W x (node S v b d) = b^2*a.W x (single S) + d^2*a.W x v +
      b*d*(a.mix x (single S) v + a.mix x v (single S)) := by
  rw [node,split,mix_times,mix_times]
  have h {σ : Type} [Fintype σ] (t : ℝ) (w : σ → Band Gal(M/ℚ)) :
      a.W x (times t w) = t^2*a.W x w := a.W_boost x t w
  rw [h,h]
  ring

/-- 两倍实极化。自配对时给出二倍能量。 -/
def polar (x : ℝ) (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :=
  a.mix x u v + a.mix x v u

theorem polar_self (x : ℝ) (u : ι → Band Gal(M/ℚ)) :
    a.polar x u u = 2*a.W x u := by rw [polar,evaluation,two_mul]

theorem polar_node (x : ℝ) (S : Band Gal(M/ℚ)) (v : ι → Band Gal(M/ℚ)) :
    a.polar x (node S v 1 1) (single S) =
      a.W x (node S v 1 1) + a.W x (single S) - a.W x v := by
  rw [node_split]
  simp only [polar,node,times_one,evaluation,mix,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,Finset.sum_add_distrib]
  ring

/-- 存下的较大行是 d 倍进位行加 (b−d) 倍单片。 -/
theorem stored (x : ℝ) (S : Band Gal(M/ℚ)) (v : ι → Band Gal(M/ℚ)) (b d : ℝ) :
    a.W x (node S v b d) =
      d^2 * a.W x (node S v 1 1) + (b-d)^2 * a.W x (single S) +
      d*(b-d) * a.polar x (node S v 1 1) (single S) := by
  rw [polar_node,node_split,node_split]
  ring

/-- 叶子的摊销与本次存下的行合并，进位行二次系数抵消。 -/
theorem stored_with_leaves (x : ℝ) (S : Band Gal(M/ℚ)) (v : ι → Band Gal(M/ℚ))
    (Z b d : ℝ) :
    a.W x (node S v b d) + d*(Z-d)*a.W x (node S v 1 1) =
      Z*d * a.W x (node S v 1 1) + (b-d)^2 * a.W x (single S) +
      d*(b-d)*a.polar x (node S v 1 1) (single S) := by
  rw [stored]
  ring

end Goldbach.Cubic.Period.Reading
end
end FileRieszPolar

section FileRieszAlgebra
/-!
SPDX-License-Identifier: Apache-2.0

# 加权接触的两侧线性

右平移及平均后仍保留两个方向。最后积分时显式要求四个被积项可积，
没有对不可积的函数调用加法公式。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Expand
open Goldbach.Arithmetic.Contact
open MeasureTheory Finset

variable {G α : Type*}

def combine (b d : ℝ) (x y : G → ℝ) := fun g => b*x g + d*y g

def Bi (Q : (G → ℝ) → (G → ℝ) → ℝ) : Prop :=
  ∀ (b d : ℝ) (x y z w : G → ℝ),
  Q (combine b d x y) (combine b d z w) =
    b^2 * Q x z + d^2 * Q y w + b*d * (Q x w + Q y z)

theorem bi_mixed [Fintype G] (K : G → G → ℝ) : Bi (mixed K) := by
  intro b d x y z w
  simp only [mixed,combine,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
  ring

theorem bi_spread [Fintype G] (K : G → G → ℝ) : Bi (spread K) := by
  intro b d x y z w
  simp only [spread,combine,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
  ring

theorem spread_symm [Fintype G] (K : G → G → ℝ) (x y : G → ℝ) :
    spread K x y = spread K y x := by
  refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
  ring

variable {Q R : (G → ℝ) → (G → ℝ) → ℝ}

theorem Bi.add (hq : Bi Q) (hr : Bi R) : Bi (fun x y => Q x y + R x y) := by
  intro b d x y z w
  simp only [hq b d,hr b d]
  ring

theorem Bi.scale (hq : Bi Q) (t : ℝ) : Bi (fun x y => t * Q x y) := by
  intro b d x y z w
  simp only [hq b d]
  ring

theorem Bi.div (hq : Bi Q) (t : ℝ) : Bi (fun x y => Q x y / t) := by
  intro b d x y z w
  simp only [hq b d]
  ring

theorem bi_sum (S : Finset α) (P : α → (G → ℝ) → (G → ℝ) → ℝ)
    (h : ∀ i, Bi (P i)) : Bi (fun x y => ∑ i ∈ S, P i x y) := by
  intro b d x y z w
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => h i b d x y z w

def line (b d : ℝ) (x y : ℝ → G → ℝ) := fun u => combine b d (x u) (y u)

variable (Q₀ : ℝ → (G → ℝ) → (G → ℝ) → ℝ) (r : ℝ → ℝ)

def rate (x y : ℝ → G → ℝ) (u : ℝ) := Q₀ u (x u) (y (r u)) / u^2

def total (x y : ℝ → G → ℝ) := ∫ u, rate Q₀ r x y u

structure Complete (x y : ℝ → G → ℝ) : Prop where
  xx : Integrable (rate Q₀ r x x)
  yy : Integrable (rate Q₀ r y y)
  xy : Integrable (rate Q₀ r x y)
  yx : Integrable (rate Q₀ r y x)

theorem rate_line (h : ∀ u, Bi (Q₀ u)) (b d : ℝ) (x y : ℝ → G → ℝ) :
    rate Q₀ r (line b d x y) (line b d x y) = fun u =>
      b^2 * rate Q₀ r x x u + d^2 * rate Q₀ r y y u +
        b*d * (rate Q₀ r x y u + rate Q₀ r y x u) := by
  funext u
  simp only [rate,line,h u b d]
  ring

theorem total_line (h : ∀ u, Bi (Q₀ u)) (b d : ℝ) {x y : ℝ → G → ℝ}
    (hi : Complete Q₀ r x y) :
    total Q₀ r (line b d x y) (line b d x y) =
      b^2 * total Q₀ r x x + d^2 * total Q₀ r y y +
        b*d * (total Q₀ r x y + total Q₀ r y x) := by
  have h₁ := hi.xx.const_mul (b^2)
  have h₂ := hi.yy.const_mul (d^2)
  have h₃ := (hi.xy.add hi.yx).const_mul (b*d)
  unfold total
  have hs := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at hs
  simp only [rate_line Q₀ r h]
  rw [hs,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hi.xy hi.yx]

theorem total_symm (h : ∀ u x y, Q₀ u x y = Q₀ u y x) (x y : ℝ → G → ℝ) :
    total Q₀ id x y = total Q₀ id y x := by
  unfold total
  congr 1
  funext u
  exact congrArg (fun t : ℝ => t / u^2) (h u (x u) (y u))

end Goldbach.Carry.Cyc.Expand
end
end FileRieszAlgebra

section FileRieszLines
/-!
SPDX-License-Identifier: Apache-2.0

# 存下行的精确展开

先把每一条带的值写成有界函数，再在可积条件下展开正频率比。
等频处只用实对称性，跨频不用对称性。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Expand Finset MeasureTheory
open scoped Classical

variable {G ι τ : Type*} [Fintype ι]

theorem vector_node (S : Band G) (v : ι → Band G) (b d : ℝ) :
    vector (node S v b d) =
      line d (b-d) (vector (node S v 1 1)) (vector (single S)) := by
  funext u g
  simp only [vector,line,combine,profile_node,profile_single]
  ring

theorem width_node (S : Band G) (v : ι → Band G) (b d : ℝ) :
    Family.width (node S v b d) =
      d * Family.width (node S v 1 1) + (b-d) * Family.width (single S) := by
  simp only [Family.width,node,times,weight,Band.width,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,mul_assoc,← Finset.mul_sum]
  ring

theorem depth_node (S : Band G) (v : ι → Band G) (b d : ℝ) :
    Family.depth (node S v b d) =
      d * Family.depth (node S v 1 1) + (b-d) * Family.depth (single S) := by
  simp only [Family.depth,node,times,weight,Band.depth,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,mul_assoc,← Finset.mul_sum]
  ring

def dilate (n : ℕ) (u : ℝ) := u/n

namespace Table
variable (s : Table G)

structure Regular (s : Table G) : Prop where
  db : ∀ u, Bi (s.diag u)
  ds : ∀ u x y, s.diag u x y = s.diag u y x
  ob : ∀ n ∈ s.terms, ∀ u, Bi (s.off n u)

structure Ready (s : Table G) (x y : ℝ → G → ℝ) : Prop where
  dd : Complete s.diag id x y
  oo : ∀ n ∈ s.terms, Complete (s.off n) (dilate n) x y

def fee (x y : ℝ → G → ℝ) := ∑ n ∈ s.terms, contact n (s.off n) x y

variable {x y : ℝ → G → ℝ}

theorem fee_eq (x y : ℝ → G → ℝ) :
    (∑ n ∈ s.terms, contact n (s.off n) x y) = s.fee x y := rfl

theorem fee_line (hr : s.Regular) (hi : s.Ready x y) (a b : ℝ) :
    s.fee (line a b x y) (line a b x y) =
      a^2*s.fee x x + b^2*s.fee y y + a*b*(s.fee x y + s.fee y x) := by
  simp only [fee,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  exact total_line _ _ (hr.ob n hn) a b (hi.oo n hn)

theorem equal_line (hr : s.Regular) (hi : s.Ready x y) (a b : ℝ) :
    equal s.diag (line a b x y) (line a b x y) =
      a^2 * equal s.diag x x + b^2 * equal s.diag y y + a*b*(2*equal s.diag x y) := by
  have ht := total_line _ _ hr.db a b hi.dd
  rw [total_symm _ hr.ds y x,← two_mul] at ht
  exact ht

variable [Fintype G]

theorem polar_node (hr : s.Regular) (S : Band G) (v : ι → Band G)
    (hi : s.Ready (vector (node S v 1 1)) (vector (single S))) (b d : ℝ) :
    s.polar (node S v b d) (node S v b d) =
      d^2*s.polar (node S v 1 1) (node S v 1 1) +
      (b-d)^2*s.polar (single S) (single S) +
      2*d*(b-d)*s.polar (node S v 1 1) (single S) := by
  unfold polar
  simp only [fee_eq]
  rw [vector_node S v b d,width_node S v b d,depth_node S v b d,
    s.fee_line hr hi,s.equal_line hr hi]
  ring

variable [Group G] [Fintype τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

theorem charge_node (S : Band G) (v : ι → Band G) :
    charge c hc S (node S v 1 1) =
      charge c hc S v - 2 * archGamma c hc (single S) := by
  simp only [charge,node,times_one,archGamma,Form.onBands,Form.total,Form.mixed,Form.cross,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,div_eq_mul_inv,mul_inv]
  ring

theorem gamma_node (S : Band G) (v : ι → Band G) (b d : ℝ) :
    archGamma c hc (node S v b d) =
      d^2 * archGamma c hc (node S v 1 1) + (b-d)^2 * archGamma c hc (single S) +
      d*(b-d)*(archGamma c hc (Sum.elim (single S) (node S v 1 1)) -
        archGamma c hc (single S) - archGamma c hc (node S v 1 1)) := by
  rw [show Sum.elim (single S) (node S v 1 1) = node S (node S v 1 1) 1 1 by
    simp only [node,times_one]]
  rw [arch_node c hc S (node S v 1 1),charge_node,arch_node,arch_node]
  ring

def upper (v : ι → Band G) := archGamma c hc v + s.polar v v / 2

theorem stored (hr : s.Regular) (S : Band G) (v : ι → Band G)
    (hi : s.Ready (vector (node S v 1 1)) (vector (single S))) (b d : ℝ) :
    s.upper c hc (node S v b d) =
      d^2 * s.upper c hc (node S v 1 1) + (b-d)^2 * s.upper c hc (single S) +
      d*(b-d)*(archGamma c hc (Sum.elim (single S) (node S v 1 1)) -
        archGamma c hc (single S) - archGamma c hc (node S v 1 1) +
        s.polar (node S v 1 1) (single S)) := by
  unfold Table.upper
  rw [gamma_node c hc S v b d,s.polar_node hr S v hi]
  ring

end Table
end Goldbach.Carry.Cyc.Fiber
end
end FileRieszLines

section FileCycPrismNorm
/-!
SPDX-License-Identifier: Apache-2.0

# 公开 FinPlace 的归一化与实际原矩阵

使用公开 B05 ArithPlace 和 Beal.Jets.Prism，以及 GBPrism、GBFrobenius、GBPlace
中的整元检验和判别式下界。这里将同一上方理想处的距离逐项与 CycMetric 对齐。
-/
noncomputable section

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact
open scoped Classical Pointwise

namespace Goldbach.Cyclotomic.AtPrism

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (L : Type) [Field L] [NumberField L]
variable (v : FinPlace L)

local instance over_res : v.asIdeal.LiesOver (Ideal.span {(v.resPrime.val : ℤ)}) :=
  ⟨v.under_int.symm⟩

/-- 取值群到实数的底数均为 p^(1/e)，包括零在内逐点相等。 -/
theorem abv_pAbs (a : 𝓞 L) :
    v.abv (algebraMap (𝓞 L) L a) = pAbs L v.resPrime.val v.asIdeal a := by
  rw [v.abv_eq_val, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  rfl

theorem norm_integer (a : 𝓞 L) :
    ‖Prism.atPlace v (algebraMap (𝓞 L) L a)‖ = pAbs L v.resPrime.val v.asIdeal a :=
  (Prism.norm_atPlace v _).trans (abv_pAbs L v a)

theorem norm_rational (z : ℤ) (hz : z ≠ 0) :
    ‖(z : ℂ_[v.resPrime])‖ =
      ((v.resPrime.val : ℝ)⁻¹) ^ z.natAbs.factorization v.resPrime.val := by
  have ha := z.associated_natAbs.map (Int.castRingHom (𝓞 L))
  change Associated (z : 𝓞 L) ((z.natAbs : ℤ) : 𝓞 L) at ha
  rw [Int.cast_natCast] at ha
  have hv := pAbs_le L v.resPrime.val v.asIdeal
  have he := le_antisymm (abs_le_of_dvd _ hv ha.dvd') (abs_le_of_dvd _ hv ha.dvd)
  rw [Prism.norm_atPlace_int, ← map_intCast (algebraMap (𝓞 L) L) z,
    abv_pAbs, he, pAbs_nat L v.resPrime.val v.asIdeal (Int.natAbs_ne_zero.mpr hz)]

/-- 每个 p 上的归一化判别式代价。 -/
def discrCost (p : ℕ) : ℝ := badCost (discr L).natAbs p / (finrank ℚ L : ℝ)

theorem discr_cost_eq :
    -Real.log ‖(discr L : ℂ_[v.resPrime])‖ / (finrank ℚ L : ℝ) =
      discrCost L v.resPrime.val := by
  rw [norm_rational L v _ (discr_ne_zero L), Real.log_pow, Real.log_inv, mul_neg, neg_neg]
  rfl

variable [IsGalois ℚ L]

/-- 以位置 v 为原点，每个 g 的分支为 atPlace v ∘ g。 -/
def branches : Gal(L/ℚ) ≃ (L →+* ℂ_[v.resPrime]) :=
  Prism.branchEquiv (Prism.atPlace v)

theorem gap_norm (g k : Gal(L/ℚ)) (d : ℕ) (x : 𝓞 L) :
    pAbs L v.resPrime.val v.asIdeal (g • x - (k • x) ^ (v.resPrime.val^d)) =
      ‖branches L v g x - (branches L v k x) ^ (v.resPrime.val^d)‖ := by
  rw [← norm_integer, map_sub (algebraMap (𝓞 L) L), map_pow (algebraMap (𝓞 L) L),
    map_sub, map_pow] <;> rfl

variable (P : Prism v.resPrime L) (s d : ℕ)

/-- 这是尚未取右平均的真实矩阵。 -/
def raw : Gal(L/ℚ) → Gal(L/ℚ) → ℝ := P.indexed (branches L v) s d

theorem raw_eq (g k : Gal(L/ℚ)) :
    raw L v P s d g k = -Real.log ‖P.ev (s+d, branches L v g) (P.eta (s, branches L v k))‖ :=
  rfl

theorem raw_tested : Tested v.asIdeal v.resPrime.val d (raw L v P s d) := by
  constructor
  · intro g k
    exact P.contactAt_nonneg s d (branches L v g) (branches L v k)
  · intro g k x hx
    exact P.contactAt_upper s d (branches L v g) (branches L v k) x hx (gap_norm L v g k d x).le

theorem raw_row (hd : 0 < d) (g : Gal(L/ℚ)) :
    ∑ k, raw L v P s d g k = Real.log v.resPrime.val :=
  P.indexed_row (branches L v) s d hd g

theorem raw_cross (hd : 0 < d) :
    Cross v.asIdeal v.resPrime.val d (shifted (raw L v P s d)) :=
  Cross.of_rows (raw_tested L v P s d) hd (raw_row L v P s d hd)

theorem raw_diag (g : Gal(L/ℚ)) : raw L v P s 0 g g = 0 :=
  P.contactAt_diagonal s (branches L v g)

theorem raw_symm (g k : Gal(L/ℚ)) : raw L v P s 0 g k = raw L v P s 0 k g :=
  P.contactAt_symm s (branches L v g) (branches L v k)

/-- 排序只用于调用判别式不等式，不进入矩阵或结论。 -/
theorem raw_discr : discrCost L v.resPrime.val ≤ density (raw L v P s 0) := by
  let e := Fintype.equivFin (L →+* ℂ_[v.resPrime])
  let _ : LinearOrder (L →+* ℂ_[v.resPrime]) := LinearOrder.lift' e e.injective
  have h := P.indexed_discr (branches L v) s
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, discr_cost_eq] at h
  exact h

end Goldbach.Cyclotomic.AtPrism
end
end FileCycPrismNorm

section FileCycPrismPlace
/-!
SPDX-License-Identifier: Apache-2.0

# 在一个有理素数上从公开 PPlace 到 CycBill

一个 PPlace 恰好对应一个上方素理想。不同素位允许独立的 Prism 和槽号。
-/
noncomputable section

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact
open scoped Classical Pointwise

namespace Goldbach.Cyclotomic.AtPrism

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (L : Type) [Field L] [NumberField L]
variable (p : ℕ) [Fact p.Prime]

/-- 以实际素位给出 CycBill 的上方理想。 -/
def idealAt (v : PPlace L p) : Above L p :=
  ⟨v.val.asIdeal, v.val.isPrime, ⟨by rw [v.val.under_int, v.property]⟩⟩

theorem place_residue (q : Above L p) : (FinPlace.resPrime (place L p q.val)).val = p := by
  apply (FinPlace.prime_mem_iff (place L p q.val) p Fact.out).mp
  change (p : 𝓞 L) ∈ q.val
  rw [← show algebraMap ℤ (𝓞 L) (p : ℤ) = (p : 𝓞 L) by simp,
    ← q.val.mem_of_liesOver (Ideal.span {(p : ℤ)})]
  exact Ideal.subset_span (Set.mem_singleton _)

def aboveEquiv : Above L p ≃ PPlace L p where
  toFun q := ⟨place L p q.val, place_residue L p q⟩
  invFun := idealAt L p
  left_inv _ := rfl
  right_inv _ := rfl

theorem above_ideal (q : Above L p) : (aboveEquiv L p q).val.asIdeal = q.val := rfl

theorem above_degree (q : Above L p) : (aboveEquiv L p q).val.deg = localDegree L p q := rfl

theorem place_abs (v : PPlace L p) (x : 𝓞 L) :
    v.val.abv (algebraMap (𝓞 L) L x) = pAbs L p (idealAt L p v).val x := by
  rcases v with ⟨v, rfl⟩
  exact abv_pAbs L v x

/-- 以公开 FinPlace.deg 作权重的平均。 -/
def finiteAvg (f : PPlace L p → ℝ) : ℝ :=
  (∑ v, (v.val.deg : ℝ) * f v) / (finrank ℚ L : ℝ)

theorem avg_eq (f : PPlace L p → ℝ) :
    placeAvg L p (fun q => f (aboveEquiv L p q)) = finiteAvg L p f := by
  unfold placeAvg finiteAvg
  exact congrArg (fun a : ℝ => a / finrank ℚ L)
    (Equiv.sum_comp (aboveEquiv L p) (fun v => (v.val.deg : ℝ) * f v))

abbrev Prisms := (v : PPlace L p) → Prism v.val.resPrime L

/-- 同一个给定的素数上有一份 Prism 时，无须额外的逐位存在假设。 -/
def constantFamily (r : Nat.Primes) (P : Prism r L) : Prisms L r.val :=
  fun v => (show r = v.val.resPrime from Subtype.ext v.property.symm) ▸ P

variable [IsGalois ℚ L]

theorem place_tested (v : PPlace L p) (P : Prism v.val.resPrime L) (s d : ℕ) :
    Tested (idealAt L p v).val p d (raw L v.val P s d) := by
  rcases v with ⟨v, rfl⟩
  exact raw_tested L v P s d

variable (R : Prisms L p) (s : PPlace L p → ℕ) (d : ℕ)

/-- 用 q 确定分支，不取平均，供 CycBill 的原核接口使用。 -/
def matrix (q : Above L p) : Gal(L/ℚ) → Gal(L/ℚ) → ℝ :=
  let v := aboveEquiv L p q
  raw L v.val (R v) (s v) d

theorem matrix_tested (q : Above L p) : Tested q.val p d (matrix L p R s d q) :=
  place_tested L p (aboveEquiv L p q) (R (aboveEquiv L p q)) (s (aboveEquiv L p q)) d

theorem matrix_row (hd : 0 < d) (q : Above L p) (g : Gal(L/ℚ)) :
    ∑ k, matrix L p R s d q g k = Real.log p := by
  let v := aboveEquiv L p q
  exact (raw_row L v.val (R v) (s v) d hd g).trans (congrArg (fun n : ℕ => Real.log n) v.property)

theorem matrix_cross (hd : 0 < d) (q : Above L p) :
    Cross q.val p d (shifted (matrix L p R s d q)) :=
  Cross.of_rows (matrix_tested L p R s d q) hd (matrix_row L p R s d hd q)

theorem matrix_diag (q : Above L p) (g : Gal(L/ℚ)) : matrix L p R s 0 q g g = 0 :=
  raw_diag L (aboveEquiv L p q).val (R (aboveEquiv L p q)) (s (aboveEquiv L p q)) g

theorem matrix_symm (q : Above L p) (g k : Gal(L/ℚ)) :
    matrix L p R s 0 q g k = matrix L p R s 0 q k g :=
  raw_symm L (aboveEquiv L p q).val (R (aboveEquiv L p q)) (s (aboveEquiv L p q)) g k

theorem matrix_discr (q : Above L p) :
    discrCost L p ≤ density (matrix L p R s 0 q) := by
  let v := aboveEquiv L p q
  exact (congrArg (discrCost L) v.property).symm.le.trans (raw_discr L v.val (R v) (s v))

/-- 实际等频值，含判别式项。 -/
def equalValue (x : Gal(L/ℚ) → ℝ) : ℝ :=
  finiteAvg L p fun v =>
    discrCost L p / 2 * (∑ g, (x g)^2) -
      mixed (shifted (raw L v.val (R v) (s v) 0)) x x / 2

/-- 实际跨频值，尚未乘外层符号和频率系数。 -/
def crossValue (x y : Gal(L/ℚ) → ℝ) : ℝ :=
  finiteAvg L p fun v => mixed (shifted (raw L v.val (R v) (s v) d)) x y

theorem equalValue_eq (x : Gal(L/ℚ) → ℝ) :
    diagonalRead L p (matrix L p R s 0) (fun _ => discrCost L p) x = equalValue L p R s x :=
  avg_eq L p (fun v =>
    discrCost L p / 2 * (∑ g, (x g)^2) -
      mixed (shifted (raw L v.val (R v) (s v) 0)) x x / 2)

theorem crossValue_eq (x y : Gal(L/ℚ) → ℝ) :
    crossRead L p (matrix L p R s d) x y = crossValue L p R s d x y :=
  avg_eq L p (fun v => mixed (shifted (raw L v.val (R v) (s v) d)) x y)

end Goldbach.Cyclotomic.AtPrism
end
end FileCycPrismPlace

section FileCycPrismBill
/-!
SPDX-License-Identifier: Apache-2.0

# 实际 Prism 数据的有限处降域

每个位置取公开定义的分支、局部次数以及真实槽矩阵。
上方 Galois 性由圆分扩张推出。保留和舍去的项均按 CycBill 的符号约定。
-/
noncomputable section

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact
open scoped Classical Pointwise

namespace Goldbach.Cyclotomic.AtPrism

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- 把全体判别式素数上的精确代价相加，零次项不作截断近似。 -/
theorem discrCost_sum (L : Type) [Field L] [NumberField L] :
    (∑ p ∈ (discr L).natAbs.primeFactors, discrCost L p) =
      Real.log (discr L).natAbs / (finrank ℚ L : ℝ) := by
  simp only [discrCost, ← Finset.sum_div, badCost_total (Int.natAbs_ne_zero.mpr (discr_ne_zero L))]

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M : ℤ) ∣ discr F)

section One
variable (p : ℕ) [Fact p.Prime] (R : Prisms E p) (s : PPlace E p → ℕ)

/-- 先按底域标签拉回，再按 PPlace 的公开次数作加权。 -/
def baseEqual (x : Gal(F/ℚ) → ℝ) : ℝ :=
  let _ : IsGalois ℚ E := galois F E M
  equalValue E p R s (basePull F E M x)

def baseCross (d : ℕ) (x y : Gal(F/ℚ) → ℝ) : ℝ :=
  let _ : IsGalois ℚ E := galois F E M
  crossValue E p R s d (basePull F E M x) (basePull F E M y)

include hd in
theorem single_diagonal (x : Gal(F/ℚ) → ℝ) :
    baseEqual F E M p R s x / (M - 1 : ℝ) ≤
      badCost (separator F) p * variation x := by
  have : IsGalois ℚ E := galois F E M
  have h := diagonal_bound F E M hd p (matrix E p R s 0) (fun _ => discrCost E p)
    (matrix_tested E p R s 0) (matrix_symm E p R s) (matrix_discr E p R s) x
  rw [equalValue_eq] at h
  exact h

include hd in
theorem single_cross (hu : ¬ (p : ℤ) ∣ discr F) (q : PPlace F p)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ q.val.asIdeal)
    {d : ℕ} (hpos : 0 < d) (x y : Gal(F/ℚ) → ℝ) :
    baseCross F E M p R s d x y / (M - 1 : ℝ) = Real.log p * classPair τ d x y := by
  have : IsGalois ℚ E := galois F E M
  have h := class_read F E M p hd hu (idealAt F p q) ht
    (K := fun v => shifted (matrix E p R s d v)) (matrix_cross E p R s d hpos) x y
  exact (congrArg (fun z : ℝ => z / (M - 1 : ℝ))
    (crossValue_eq E p R s d (basePull F E M x) (basePull F E M y))).symm.trans h

end One

section All

variable {I : Type} [Fintype I] (p : I → Nat.Primes) (d : I → ℕ)
  (hpos : ∀ i, 0 < d i)
  (s : ∀ i, PPlace E (p i).val → ℕ) (x y : I → Gal(F/ℚ) → ℝ) (w : I → ℝ)

include hd hpos in
/-- 不需输入 Tested、行列和、对称性、密度下界或额外的 Galois 假设。
    S 是保留的跨频项，T 是等频素数集。 -/
theorem prism_reading
    (R : ∀ i, Prisms E (p i).val)
    (S : Finset I) (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    (q : ∀ i, PPlace F (p i).val)
    (hw : ∀ i ∉ S, 0 ≤ w i) (hx : ∀ i ∉ S, ∀ b, 0 ≤ x i b) (hy : ∀ i ∉ S, ∀ b, 0 ≤ y i b)
    (T : Finset Nat.Primes) (A : ∀ r : T, Prisms E r.val.val)
    (t : ∀ r : T, PPlace E r.val.val → ℕ) (z : Gal(F/ℚ) → ℝ) :
    ((∑ r : T, baseEqual F E M r.val.val (A r) (t r) z) -
      (∑ i, w i * baseCross F E M (p i).val (R i) (s i) (d i) (x i) (y i))) /
        (M - 1 : ℝ) ≤
      badConstant F * (∑ b, (z b)^2) -
      ∑ i ∈ S, w i * (Real.log (p i).val *
        classPair (chosenFrob F (p i).val (idealAt F (p i).val (q i))) (d i) (x i) (y i)) := by
  have : IsGalois ℚ E := galois F E M
  have h := finite_reading F E M hd p d
    (fun i => matrix E (p i).val (R i) (s i) (d i))
    (fun i => matrix_tested E (p i).val (R i) (s i) (d i))
    hpos (fun i => matrix_row E (p i).val (R i) (s i) (d i) (hpos i))
    x y w S hu (fun i => idealAt F (p i).val (q i)) hw hx hy
    T (fun r => matrix E r.val.val (A r) (t r) 0) (fun r _ => discrCost E r.val.val)
    (fun r => matrix_tested E r.val.val (A r) (t r) 0)
    (fun r => matrix_symm E r.val.val (A r) (t r))
    (fun r => matrix_discr E r.val.val (A r) (t r)) z
  simp only [equalValue_eq, crossValue_eq] at h
  exact h

end All

end Goldbach.Cyclotomic.AtPrism
end
end FileCycPrismBill

section FileRieszSlots
/-!
SPDX-License-Identifier: Apache-2.0

# 直接从各素位和频率槽构造进位的表

表的输入是实际 Prism 及每个频率访问的非负整数槽号。
在奇素数 M 放大为根标签方差，在其他素数保持各自的平均差平方。
它对叶费用给出上界，投到底域后的差平方总费用与 M 无关。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open NumberField Module
open Goldbach.Arithmetic.Contact Goldbach.Cyclotomic
open Goldbach.Cyclotomic.AtPrism
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open scoped Classical Pointwise

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

structure Port (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime] where
  family : Prisms L p
  level : ℝ → PPlace L p → ℕ

structure Link (L : Type) [Field L] [NumberField L] (n : ℕ) where
  prime : Nat.Primes
  gap : ℕ
  pos : 0 < gap
  ratio : prime.val ^ gap = n
  port : Port L prime.val

structure Slots (L : Type) [Field L] [NumberField L] (M : ℕ) [Fact M.Prime] where
  ram : Port L M
  other : Finset Nat.Primes
  away : ∀ p : other, p.val.val ≠ M
  port : ∀ p : other, Port L p.val.val
  terms : Finset ℕ
  link : ∀ n ∈ terms, Link L n

theorem quarters (x : ℝ) : x / 2 / 2 = x / 4 := by ring

section Local
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {p : ℕ} [Fact p.Prime]
variable (s : Port E p)

def Port.bill (u : ℝ) (x : Gal(E/ℚ) → ℝ) :=
  equalValue E p s.family (s.level u) x

def Port.variationAt (u : ℝ) (x y : Gal(E/ℚ) → ℝ) :=
  placeAvg E p fun q => spread (shifted (matrix E p s.family (s.level u) 0 q)) x y / 2

theorem Port.upper (u : ℝ) (x : Gal(E/ℚ) → ℝ) :
    s.bill u x ≤ s.variationAt u x x / 2 := by
  rw [Port.bill,← equalValue_eq,diagonalRead,Port.variationAt,placeAvg_div]
  refine placeAvg_mono E p fun q => ?_
  rw [quarters]
  exact discr_upper _ _ (matrix_symm E p s.family (s.level u) q)
    (fun _ _ => le_rfl) (matrix_discr E p s.family (s.level u) q) x

variable {n : ℕ}

def Link.evaluate (l : Link E n) (u : ℝ) : Kernel Gal(E/ℚ) :=
  crossValue E l.prime.val l.port.family (l.port.level u) l.gap

theorem Link.positive (l : Link E n) : 0 < n :=
  l.ratio ▸ pow_pos l.prime.property.pos _

end Local

section Extension
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M : ℤ) ∣ discr F)
variable {p n : ℕ} [Fact p.Prime]

include hd in
theorem Link.read (l : Link E n) (t : (ZMod M)ˣ) (u : ℝ) :
    Reads (mark F E M t) n (l.evaluate u) := by
  have h := across F E M hd t l.prime.val
    (matrix E l.prime.val l.port.family (l.port.level u) l.gap)
    (matrix_cross E l.prime.val l.port.family (l.port.level u) l.gap l.pos)
  have e : crossRead E l.prime.val
      (matrix E l.prime.val l.port.family (l.port.level u) l.gap) = l.evaluate u :=
    funext fun x => funext fun y =>
      crossValue_eq E l.prime.val l.port.family (l.port.level u) l.gap x y
  rwa [e,l.ratio] at h

include hd in
theorem Port.ram_bound (s : Port E M) (u : ℝ) (x : Gal(E/ℚ) → ℝ) :
    s.bill u x ≤ spread (capKernel F E M) x x / 4 := by
  refine (s.upper u x).trans ?_
  rw [Port.variationAt,placeAvg_div,
    ← placeAvg_const E M (spread (capKernel F E M) x x / 4)]
  refine placeAvg_mono E M fun q => ?_
  rw [quarters]
  exact div_le_div_of_nonneg_right (cap_spread_le F E M hd q.val
    (matrix_tested E M s.family (s.level u) 0 q).average x) (by norm_num)

theorem Port.invisible (s : Port E p) (hne : p ≠ M) (t : (ZMod M)ˣ) (u : ℝ)
    (w : Gal(E/ℚ) → ℝ) (a : (ZMod M)ˣ → ℝ) :
    s.variationAt u (fun g => a (mark F E M t g)) w = 0 := by
  have h (q : Above E p) := away_zero F E M t p q.val hne
    (matrix_tested E p s.family (s.level u) 0 q).average w a
  unfold Port.variationAt
  simp_rw [h,zero_div]
  exact placeAvg_const E p _

include hd in
theorem Port.base_bound (s : Port E p) (u : ℝ) (x : Gal(F/ℚ) → ℝ) :
    s.variationAt u (basePull F E M x) (basePull F E M x) / 2 / (M - 1 : ℝ) ≤
      badCost (separator F) p * variation x := by
  obtain ⟨hn,hv⟩ := separator_spec F
  rw [Port.variationAt,placeAvg_div,placeAvg_div,
    ← placeAvg_const E p (badCost (separator F) p * variation x)]
  refine placeAvg_mono E p fun q => ?_
  rw [quarters]
  exact base_spread_bound F E M p q.val hd hn hv
    (matrix_tested E p s.family (s.level u) 0 q).average x

theorem cap_ground (x : Gal(F/ℚ) → ℝ) (w : Gal(E/ℚ) → ℝ) :
    spread (capKernel F E M) (basePull F E M x) w = 0 := by
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases he : (tags F E M g).1 = (tags F E M k).1
  · simp only [basePull,he,sub_self,zero_mul,mul_zero]
  · rw [capKernel,fiber,ite_eq_right he,zero_mul]

variable (S : Slots E M)

def Slots.diagonalAt (u : ℝ) : Kernel Gal(E/ℚ) := fun x y =>
  spread (capKernel F E M) x y / 2 + ∑ p : S.other, (S.port p).variationAt u x y

def Slots.actualAt (u : ℝ) (x : Gal(E/ℚ) → ℝ) :=
  S.ram.bill u x + ∑ p : S.other, (S.port p).bill u x

include hd in
theorem Slots.upper (u : ℝ) (x : Gal(E/ℚ) → ℝ) :
    S.actualAt E M u x ≤ S.diagonalAt F E M u x x / 2 := by
  rw [Slots.actualAt,Slots.diagonalAt,add_div,Finset.sum_div,quarters]
  exact add_le_add (Port.ram_bound F E M hd S.ram u x)
    (Finset.sum_le_sum fun p _ => (S.port p).upper u x)

include hd in
theorem Slots.base_bound (u : ℝ) (x : Gal(F/ℚ) → ℝ) :
    S.diagonalAt F E M u (basePull F E M x) (basePull F E M x) / 2 / (M - 1 : ℝ) ≤
      badConstant F * ∑ b, (x b)^2 := by
  rw [Slots.diagonalAt,cap_ground,zero_div,zero_add,Finset.sum_div,Finset.sum_div]
  refine (Finset.sum_le_sum (s := Finset.univ) fun (p : S.other) _ =>
    Port.base_bound F E M hd (S.port p) u x).trans ?_
  have hn := (separator_spec F).1
  rw [← Finset.sum_mul,badConstant,mul_assoc]
  exact mul_le_mul (prime_cost S.other hn) (variation_bound x) (variation_nonneg x)
    (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

def Slots.toTable : Table Gal(E/ℚ) where
  terms := S.terms
  diag := S.diagonalAt F E M
  off n u := if hn : n ∈ S.terms then (S.link n hn).evaluate u else fun _ _ => 0

include hd in
theorem Slots.aligned (t : (ZMod M)ˣ) :
    (S.toTable F E M).Aligned (mark F E M t) := by
  constructor
  · intro n hn
    exact (S.link n hn).positive
  · intro u w a
    change S.diagonalAt F E M u (fun g => a (mark F E M t g)) w = _
    rw [Slots.diagonalAt,Finset.sum_eq_zero (fun p _ =>
      Port.invisible F E M (S.port p) (S.away p) t u w a),add_zero]
    exact special_cap F E M hd t w a
  · intro n hn u
    change n ∈ S.terms at hn
    change Reads _ _ (if h : n ∈ S.terms then (S.link n h).evaluate u else fun _ _ => 0)
    rw [dif_pos hn]
    exact Link.read F E M hd (S.link n hn) t u

end Extension
end Goldbach.Carry.Cyc.Fiber
end
end FileRieszSlots

section FileCycPrismPhysical
/-!
SPDX-License-Identifier: Apache-2.0

# 全判别式项与物理矩阵

只在分歧有理素数处保留等频矩阵，先精确拆出全判别式项。
上方原核完全由公开的 Prism、素位和槽确定。
-/
noncomputable section

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact
open scoped Classical Pointwise

namespace Goldbach.Cyclotomic.AtPrism

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (L : Type) [Field L] [NumberField L]

def ramified : Finset Nat.Primes := (discr L).natAbs.primeFactors.subtype Nat.Prime

def logDiscr : ℝ := Real.log (discr L).natAbs / (finrank ℚ L : ℝ)

theorem mem_ramified (r : Nat.Primes) :
    r ∈ ramified L ↔ (r.val : ℤ) ∣ discr L := by
  change (⟨r.val, r.property⟩ : {n : ℕ // n.Prime}) ∈
    (discr L).natAbs.primeFactors.subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype, Nat.mem_primeFactors, Int.natCast_dvd]
  exact ⟨fun h => h.2.1, fun h => ⟨r.property, h, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩⟩

theorem sum_ramified :
    ∑ r : ramified L, discrCost L r.val.val = logDiscr L := by
  rw [Finset.sum_coe_sort (ramified L) (fun r => discrCost L r.val)]
  change (∑ r ∈ (discr L).natAbs.primeFactors.subtype Nat.Prime, discrCost L r.val) = _
  rw [Finset.sum_subtype_of_mem (s := (discr L).natAbs.primeFactors) (p := Nat.Prime)
    (discrCost L) (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  exact discrCost_sum L

section Single
variable (p : ℕ) [Fact p.Prime]

theorem avg_sub (f g : Above L p → ℝ) :
    placeAvg L p (fun q => f q - g q) = placeAvg L p f - placeAvg L p g := by
  simp only [placeAvg, mul_sub, Finset.sum_sub_distrib, sub_div]

variable [IsGalois ℚ L] (R : Prisms L p) (s : PPlace L p → ℕ)

theorem matrix_unramified (hu : ¬ (p : ℤ) ∣ discr L) (q : Above L p) (g k : Gal(L/ℚ)) :
    matrix L p R s 0 q g k = 0 := by
  by_contra hn
  have hc := (matrix_tested L p R s 0 q).support hn
  obtain ⟨τ, ht⟩ := exists_frob L p q.val
  have he := (contact_iff_eq L p q.val hu ht 0 g k).mp hc
  rw [pow_zero, one_mul] at he
  exact hn (by rw [he, matrix_diag])

theorem cross_zero (hu : ¬ (p : ℤ) ∣ discr L) (x y : Gal(L/ℚ) → ℝ) :
    crossValue L p R s 0 x y = 0 := by
  rw [← crossValue_eq, crossRead]
  simp only [placeAvg, mixed, shifted, matrix_unramified L p R s hu,
    Finset.sum_const_zero, zero_div, zero_mul, mul_zero]

theorem equal_split (x : Gal(L/ℚ) → ℝ) :
    equalValue L p R s x =
      discrCost L p / 2 * (∑ g, (x g)^2) - crossValue L p R s 0 x x / 2 := by
  rw [← equalValue_eq, ← crossValue_eq, diagonalRead, crossRead,
    placeAvg_div, avg_sub, placeAvg_const]

theorem equal_zero (hu : ¬ (p : ℤ) ∣ discr L) (x : Gal(L/ℚ) → ℝ) :
    equalValue L p R s x = 0 := by
  rw [equal_split, cross_zero L p R s hu, discrCost, badCost,
    Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hu)]
  simp

end Single

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M : ℤ) ∣ discr F)

include hd in
theorem sum_equal_split
    (A : ∀ r : ramified E, Prisms E r.val.val)
    (t : ∀ r : ramified E, PPlace E r.val.val → ℕ) (z : Gal(F/ℚ) → ℝ) :
    (∑ r : ramified E, baseEqual F E M r.val.val (A r) (t r) z) =
      logDiscr E / 2 * ((M - 1 : ℝ) * ∑ b, (z b)^2) -
        (∑ r : ramified E, baseCross F E M r.val.val (A r) (t r) 0 z z) / 2 := by
  have : IsGalois ℚ E := galois F E M
  have hsum : ∑ g, (basePull F E M z g)^2 = (M - 1 : ℝ) * ∑ b, (z b)^2 := by
    unfold basePull
    rw [sum_base F E M hd (fun b => (z b)^2), nsmul_eq_mul,
      Nat.cast_sub (Fact.out : M.Prime).one_le, Nat.cast_one]
  simp only [baseEqual, baseCross, equal_split, hsum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, sum_ramified]

section OneRow
variable {I : Type} [Fintype I] (p : I → Nat.Primes) (d : I → ℕ)
  (hpos : ∀ i, 0 < d i)
  (s : ∀ i, PPlace E (p i).val → ℕ) (x y : I → Gal(F/ℚ) → ℝ) (w : I → ℝ)

include hd hpos in
/-- 等频处取齐判别式素数，跨频只需保留在底域不分歧的指定项。
    这里 z 是一个等频行，w 已包括给定的跨频外权。 -/
theorem physical_reading
    (R : ∀ i, Prisms E (p i).val)
    (S : Finset I) (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    (q : ∀ i, PPlace F (p i).val)
    (hw : ∀ i ∉ S, 0 ≤ w i) (hx : ∀ i ∉ S, ∀ b, 0 ≤ x i b) (hy : ∀ i ∉ S, ∀ b, 0 ≤ y i b)
    (A : ∀ r : ramified E, Prisms E r.val.val)
    (t : ∀ r : ramified E, PPlace E r.val.val → ℕ) (z : Gal(F/ℚ) → ℝ) :
    logDiscr E / 2 * (∑ b, (z b)^2) -
      ((∑ r : ramified E, baseCross F E M r.val.val (A r) (t r) 0 z z) / 2 +
        ∑ i, w i * baseCross F E M (p i).val (R i) (s i) (d i) (x i) (y i)) /
        (M - 1 : ℝ) ≤
      badConstant F * (∑ b, (z b)^2) -
      ∑ i ∈ S, w i * (Real.log (p i).val *
        classPair (chosenFrob F (p i).val (idealAt F (p i).val (q i))) (d i) (x i) (y i)) := by
  have h := prism_reading F E M hd p d hpos s x y w R S hu q hw hx hy (ramified E) A t z
  have alg (a b c e : ℝ) : (a * ((M - 1 : ℝ) * b) - c - e) / (M - 1 : ℝ) =
      a * b - (c + e) / (M - 1 : ℝ) := by
    rw [sub_sub, sub_div, mul_left_comm a _ b, mul_div_cancel_left₀ _ (width_pos M).ne']
  rw [sum_equal_split F E M hd, alg] at h
  exact h

end OneRow

/-! ## 多行外权与底域素位读数 -/

section One
variable (p : ℕ) [Fact p.Prime] (R : Prisms E p) (s : PPlace E p → ℕ)

/-- 乘上 log p 的底域素位读数。 -/
def groundRead (d : ℕ) (x y : Gal(F/ℚ) → ℝ) : ℝ :=
  Real.log p * finiteAvg F p fun v => frobPair (chosenFrob F p (idealAt F p v)) d x y

theorem ground_class (hu : ¬ (p : ℤ) ∣ discr F) (q : PPlace F p)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ q.val.asIdeal)
    (d : ℕ) (x y : Gal(F/ℚ) → ℝ) :
    groundRead F p d x y = Real.log p * classPair τ d x y := by
  rw [groundRead, ← avg_eq]
  exact congrArg (fun a : ℝ => Real.log p * a) (avg_class F p hu (idealAt F p q) ht d x y)

include hd in
theorem descend (hu : ¬ (p : ℤ) ∣ discr F) {d : ℕ} (hpos : 0 < d) (x y : Gal(F/ℚ) → ℝ) :
    baseCross F E M p R s d x y / (M - 1 : ℝ) = groundRead F p d x y := by
  have : IsGalois ℚ E := galois F E M
  rw [groundRead, ← avg_eq, baseCross, ← crossValue_eq]
  exact weighted_read F E p M hd hu (K := fun v => shifted (matrix E p R s d v))
    (matrix_cross E p R s d hpos) x y

theorem positive_cost (d : ℕ) (x y : Gal(F/ℚ) → ℝ) (hx : ∀ b, 0 ≤ x b) (hy : ∀ b, 0 ≤ y b) :
    0 ≤ baseCross F E M p R s d x y := by
  have : IsGalois ℚ E := galois F E M
  unfold baseCross crossValue finiteAvg
  refine div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) ?_) (Nat.cast_nonneg _)
  unfold mixed
  refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun k _ => mul_nonneg ?_ ?_
  · exact shifted_nonneg (raw E v.val (R v) (s v) d)
      (fun a b => (R v).contactAt_nonneg (s v) d (branches E v.val a) (branches E v.val b)) g k
  · exact mul_nonneg (hx (tags F E M g).1) (hy (tags F E M k).1)
end One

section Equal
include hd in
theorem equal_cost (A : ∀ r : ramified E, Prisms E r.val.val)
    (t : ∀ r : ramified E, PPlace E r.val.val → ℕ) (z : Gal(F/ℚ) → ℝ) :
    logDiscr E / 2 * (∑ b, (z b)^2) -
      (∑ r : ramified E, baseCross F E M r.val.val (A r) (t r) 0 z z) / 2 / (M - 1 : ℝ) ≤
      badConstant F * (∑ b, (z b)^2) := by
  have : IsGalois ℚ E := galois F E M
  have h : (∑ r : ramified E, baseEqual F E M r.val.val (A r) (t r) z) / (M - 1 : ℝ) ≤
      badConstant F * (∑ b, (z b)^2) := by
    have h' := diagonal_bill F E M hd (ramified E)
      (fun r => matrix E r.val.val (A r) (t r) 0) (fun r _ => discrCost E r.val.val)
      (fun r => matrix_tested E r.val.val (A r) (t r) 0)
      (fun r => matrix_symm E r.val.val (A r) (t r))
      (fun r => matrix_discr E r.val.val (A r) (t r)) z
    simp only [equalValue_eq] at h'
    exact h'
  rw [sum_equal_split F E M hd, sub_div, mul_left_comm (logDiscr E / 2),
    mul_div_cancel_left₀ _ (width_pos M).ne'] at h
  exact h

variable {J : Type} [Fintype J] (c : J → ℝ) (z : J → Gal(F/ℚ) → ℝ)

def energy : ℝ := ∑ j, c j * ∑ b, (z j b)^2

include hd in
theorem weighted_equal (hc : ∀ j, 0 ≤ c j) (A : ∀ r : ramified E, Prisms E r.val.val)
    (t : J → ∀ r : ramified E, PPlace E r.val.val → ℕ) :
    logDiscr E / 2 * energy F c z -
      (∑ j, c j * ((∑ r : ramified E, baseCross F E M r.val.val (A r) (t j r) 0 (z j) (z j)) / 2)) /
        (M - 1 : ℝ) ≤ badConstant F * energy F c z := by
  unfold energy
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum (a := badConstant F), ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm (logDiscr E / 2), mul_left_comm (badConstant F), mul_div_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (equal_cost F E M hd A (t j) (z j)) (hc j)
end Equal

include hd in
theorem weighted_cross {I : Type} [Fintype I] (p : I → Nat.Primes) (d : I → ℕ) (hpos : ∀ i, 0 < d i)
    (s : ∀ i, PPlace E (p i).val → ℕ) (x y : I → Gal(F/ℚ) → ℝ) (w : I → ℝ)
    (R : ∀ i, Prisms E (p i).val)
    (S : Finset I) (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    (hw : ∀ i ∉ S, 0 ≤ w i) (hx : ∀ i ∉ S, ∀ b, 0 ≤ x i b) (hy : ∀ i ∉ S, ∀ b, 0 ≤ y i b) :
    (∑ i ∈ S, w i * groundRead F (p i).val (d i) (x i) (y i)) ≤
      (∑ i, w i * baseCross F E M (p i).val (R i) (s i) (d i) (x i) (y i)) / (M - 1 : ℝ) := by
  rw [Finset.sum_div]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_div_assoc, descend F E M hd (p i).val (R i) (s i) (hu i hi) (hpos i)]
  · intro i _ hi
    exact div_nonneg (mul_nonneg (hw i hi)
      (positive_cost F E M (p i).val (R i) (s i) (d i) (x i) (y i) (hx i hi) (hy i hi))) (width_pos M).le

end Goldbach.Cyclotomic.AtPrism
end
end FileCycPrismPhysical

section FileCycPrismReading
/-!
SPDX-License-Identifier: Apache-2.0

# 全体位置和各行共用一个右平移

左侧由各素位的原始分支配对组成。右侧只剩底域读数和底域常数。
-/
noncomputable section

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact
open scoped Classical Pointwise

namespace Goldbach.Cyclotomic.AtPrism

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Branches
variable (L : Type) [Field L] [NumberField L]

section Native
variable (v : FinPlace L) (P : Prism v.resPrime L) (s d : ℕ)

/-- 第一行是 s+d 的高槽，第二行是 s 的低槽。 -/
def branchSum (x y : (L →+* ℂ_[v.resPrime]) → ℝ) : ℝ :=
  ∑ σ, ∑ τ, P.contactAt s d σ τ * (x σ * y τ)

/-- 恢复高槽的尺度后与原 Prism.w 完全相同。 -/
theorem branchSum_w (x y : (L →+* ℂ_[v.resPrime]) → ℝ) :
    branchSum L v P s d x y / (v.resPrime.val : ℝ) ^ (s+d) =
      ∑ σ, ∑ τ, P.w (s+d, σ) (P.eta (s, τ)) * (x σ * y τ) := by
  simp only [branchSum, Finset.sum_div, P.contactAt_eq, div_mul_eq_mul_div]

theorem branchSum_half [LinearOrder (L →+* ℂ_[v.resPrime])]
    (x : (L →+* ℂ_[v.resPrime]) → ℝ) :
    branchSum L v P s 0 x x / 2 =
      ∑ σ, ∑ τ, if τ < σ then P.contactAt s 0 σ τ * (x σ * x τ) else 0 := by
  let B (σ τ : L →+* ℂ_[v.resPrime]) := P.contactAt s 0 σ τ * (x σ * x τ)
  let A (σ τ : L →+* ℂ_[v.resPrime]) := if τ < σ then B σ τ else 0
  have h (σ τ) : B σ τ = A σ τ + A τ σ := by
    rcases lt_trichotomy σ τ with h | h | h
    · simp only [A, h, not_lt.mpr h.le, ite_true, ite_false, zero_add]
      exact congrArg₂ (· * ·) (P.contactAt_symm s σ τ) (mul_comm _ _)
    · subst τ
      simp [B, A, P.contactAt_diagonal]
    · simp only [A, h, not_lt.mpr h.le, ite_true, ite_false, add_zero]
  change (∑ σ, ∑ τ, B σ τ) / 2 = ∑ σ, ∑ τ, A σ τ
  simp_rw [h]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun σ τ => A τ σ), ← two_mul, mul_div_cancel_left₀ _ (by norm_num)]

variable [IsGalois ℚ L]

theorem branchSum_raw (x y : Gal(L/ℚ) → ℝ) :
    branchSum L v P s d (fun σ => x ((branches L v).symm σ)) (fun τ => y ((branches L v).symm τ)) =
      mixed (raw L v P s d) x y := by
  unfold branchSum mixed
  rw [← Equiv.sum_comp (branches L v)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (branches L v)]
  simp only [Equiv.symm_apply_apply, raw, Prism.indexed]
end Native

variable [IsGalois ℚ L] (p : ℕ) (R : Prisms L p) (s : PPlace L p → ℕ) (d : ℕ)

/-- 一个全局右平移，所有素位同时使用，原始接触值不作平均。 -/
def translated (x y : Gal(L/ℚ) → ℝ) (r : Gal(L/ℚ)) : ℝ :=
  finiteAvg L p fun v => branchSum L v.val (R v) (s v) d
    (fun σ => x ((branches L v.val).symm σ * r⁻¹))
    (fun τ => y ((branches L v.val).symm τ * r⁻¹))

/-- 逐位写回原始 w。高槽尺度可能随位置变化，故乘数留在局部度数平均内。 -/
theorem translated_w [Fact p.Prime] (x y : Gal(L/ℚ) → ℝ) (r : Gal(L/ℚ)) :
    translated L p R s d x y r = finiteAvg L p fun v =>
      (p : ℝ)^(s v + d) * ∑ σ, ∑ τ, (R v).w (s v + d, σ) ((R v).eta (s v, τ)) *
        (x ((branches L v.val).symm σ * r⁻¹) * y ((branches L v.val).symm τ * r⁻¹)) := by
  unfold translated
  refine congrArg (finiteAvg L p) (funext fun v => ?_)
  have scale : (v.val.resPrime.val : ℝ) ^ (s v + d) = (p : ℝ) ^ (s v + d) :=
    congrArg (fun n : ℕ => (n : ℝ) ^ (s v + d)) v.property
  have hp : (p : ℝ) ^ (s v + d) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [← branchSum_w L v.val (R v) (s v) d
    (fun σ => x ((branches L v.val).symm σ * r⁻¹)) (fun τ => y ((branches L v.val).symm τ * r⁻¹)),
    scale, mul_div_cancel₀ _ hp]

theorem translated_eq (x y : Gal(L/ℚ) → ℝ) (r : Gal(L/ℚ)) :
    translated L p R s d x y r =
      finiteAvg L p fun v => mixed (raw L v.val (R v) (s v) d)
        (fun g => x (g * r⁻¹)) (fun k => y (k * r⁻¹)) := by
  unfold translated
  exact congrArg (finiteAvg L p) (funext fun v => branchSum_raw L v.val (R v) (s v) d
    (fun g => x (g * r⁻¹)) (fun k => y (k * r⁻¹)))

theorem translated_avg (x y : Gal(L/ℚ) → ℝ) :
    crossValue L p R s d x y =
      (∑ r, translated L p R s d x y r) / (Fintype.card Gal(L/ℚ) : ℝ) := by
  simp only [translated_eq, crossValue, finiteAvg, shift_mixed, Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  rw [div_right_comm, Finset.sum_comm]

end Branches

section Mean
variable (E : Type) [Field E] [NumberField E]

def rotationMean (f : Gal(E/ℚ) → ℝ) : ℝ := (∑ r, f r) / (Fintype.card Gal(E/ℚ) : ℝ)

theorem rotation_sum {I : Type} [Fintype I] (f : I → Gal(E/ℚ) → ℝ) :
    rotationMean E (fun r => ∑ i, f i r) = ∑ i, rotationMean E (f i) := by
  unfold rotationMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem rotation_mul (c : ℝ) (f : Gal(E/ℚ) → ℝ) :
    rotationMean E (fun r => c * f r) = c * rotationMean E f := by
  rw [rotationMean, rotationMean, ← Finset.mul_sum, mul_div_assoc]

theorem rotation_div (c : ℝ) (f : Gal(E/ℚ) → ℝ) :
    rotationMean E (fun r => f r / c) = rotationMean E f / c := by
  rw [rotationMean, rotationMean, ← Finset.sum_div, div_right_comm]

theorem rotation_add (f g : Gal(E/ℚ) → ℝ) :
    rotationMean E (fun r => f r + g r) = rotationMean E f + rotationMean E g := by
  simp only [rotationMean, Finset.sum_add_distrib, add_div]

theorem rotation_exists (f : Gal(E/ℚ) → ℝ) : ∃ r, rotationMean E f ≤ f r := by
  have hc : (Fintype.card Gal(E/ℚ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have he : (∑ _ : Gal(E/ℚ), rotationMean E f) = ∑ r, f r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rotationMean, mul_div_cancel₀ _ hc]
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he.le
  exact ⟨r, hr⟩

end Mean

section Available

variable (E : Type) [Field E] [NumberField E] {I : Type} [Fintype I] (p : I → Nat.Primes)

/-- 等频判别式素数与实际跨频所用素数的并集。 -/
def needed : Finset Nat.Primes := ramified E ∪ Finset.univ.image p

abbrev Available := ∀ r ∈ needed E p, Nonempty (Prism r E)

variable (h : Available E p)

def useEqual (k : ramified E) : Prisms E k.val.val :=
  constantFamily E k.val (Classical.choice (h k.val (Finset.mem_union_left _ k.property)))

def useCross (i : I) : Prisms E (p i).val :=
  constantFamily E (p i) (Classical.choice
    (h (p i) (Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))))

/-- 同一个素数再次出现时，成员资格的证明不改变所选的 Prism。 -/
theorem use_same (i : I) (hi : p i ∈ ramified E) :
    useEqual E p h ⟨p i, hi⟩ = useCross E p h i := rfl

end Available

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M : ℤ) ∣ discr F)

section Single
variable (p : ℕ) (R : Prisms E p) (s : PPlace E p → ℕ) (d : ℕ)
  (x y : Gal(F/ℚ) → ℝ)

def atShift (r : Gal(E/ℚ)) : ℝ :=
  let _ : IsGalois ℚ E := galois F E M
  translated E p R s d (basePull F E M x) (basePull F E M y) r

theorem mean_atShift :
    rotationMean E (atShift F E M p R s d x y) = baseCross F E M p R s d x y := by
  have : IsGalois ℚ E := galois F E M
  exact (translated_avg E p R s d (basePull F E M x) (basePull F E M y)).symm

end Single

variable {J I : Type} [Fintype J] [Fintype I]
  (c : J → ℝ) (z : J → Gal(F/ℚ) → ℝ) (A : ∀ r : ramified E, Prisms E r.val.val)
  (t : J → ∀ r : ramified E, PPlace E r.val.val → ℕ)
  (p : I → Nat.Primes) (d : I → ℕ) (s : ∀ i, PPlace E (p i).val → ℕ)
  (x y : I → Gal(F/ℚ) → ℝ) (w : I → ℝ) (R : ∀ i, Prisms E (p i).val)

/-- d=0 的无序对贡献，加上每个正差的高低槽配对。各行外权由调用方给出。 -/
def charge (r : Gal(E/ℚ)) : ℝ :=
  (∑ j, c j * ((∑ k : ramified E, atShift F E M k.val.val (A k) (t j k) 0 (z j) (z j) r) / 2)) +
    ∑ i, w i * atShift F E M (p i).val (R i) (s i) (d i) (x i) (y i) r

theorem mean_charge :
    rotationMean E (charge F E M c z A t p d s x y w R) =
      (∑ j, c j * ((∑ k : ramified E, baseCross F E M k.val.val (A k) (t j k) 0 (z j) (z j)) / 2)) +
        ∑ i, w i * baseCross F E M (p i).val (R i) (s i) (d i) (x i) (y i) := by
  unfold charge
  simp only [rotation_add, rotation_sum, rotation_mul, rotation_div, mean_atShift]

include hd in
/-- 先给平均不等式，再选一次同时适合全部位置与行的平移。
    正差保留项的行可以有符号。只有舍弃项需要非负性。 -/
theorem weighted_reading (hc : ∀ j, 0 ≤ c j) (hpos : ∀ i, 0 < d i)
    (S : Finset I) (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    (hw : ∀ i ∉ S, 0 ≤ w i) (hx : ∀ i ∉ S, ∀ b, 0 ≤ x i b) (hy : ∀ i ∉ S, ∀ b, 0 ≤ y i b) :
    let C := charge F E M c z A t p d s x y w R
    let value := fun a : ℝ => logDiscr E / 2 * energy F c z - a / (M - 1 : ℝ)
    let bound := badConstant F * energy F c z - ∑ i ∈ S, w i * groundRead F (p i).val (d i) (x i) (y i)
    value (rotationMean E C) ≤ bound ∧ ∃ r, value (C r) ≤ bound := by
  have h := sub_le_sub (weighted_equal F E M hd c z hc A t)
    (weighted_cross F E M hd p d hpos s x y w R S hu hw hx hy)
  rw [sub_sub, ← add_div, ← mean_charge F E M c z A t p d s x y w R] at h
  obtain ⟨r, hr⟩ := rotation_exists E (charge F E M c z A t p d s x y w R)
  exact ⟨h, r, (sub_le_sub_left (div_le_div_of_nonneg_right hr (width_pos M).le) _).trans h⟩

end Goldbach.Cyclotomic.AtPrism
end
end FileCycPrismReading

section FileCycPrismCeiling
/-!
SPDX-License-Identifier: Apache-2.0

# 单片的有限处费用

沿用 CycBounds 的整元分离、CycMetric 的局部归一化和 CycPrismPlace 的实际矩阵。
单域上界直接对 E 的全部自同构求和。仅最后的圆分核估计涉及辅助扩张。
-/
noncomputable section

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact
open scoped Classical Pointwise

namespace Goldbach.Cyclotomic.AtPrism

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Single
variable (E : Type) [Field E] [NumberField E]

/-- 对角线的差平方为零，只需控制异标签的矩阵元。 -/
theorem spread_of_entries (K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ) (B : ℝ)
    (h : ∀ g k, g ≠ k → K g k ≤ B) (x : Gal(E/ℚ) → ℝ) :
    spread K x x / 4 ≤ B * variation x := by
  unfold spread variation
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases he : g = k
  · simp [he]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h g k he) (mul_self_nonneg _)

section Prime
variable (p : ℕ) [Fact p.Prime]

theorem separated_entry (q : Above E p) {D : ℕ} (hD : D ≠ 0) (hs : Separates E D)
    {K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ} (h : Tested q.val p 0 K)
    (g k : Gal(E/ℚ)) (hg : g ≠ k) : K g k ≤ badCost D p := by
  obtain ⟨a, ha⟩ := hs g k hg
  have hu := abs_le_of_dvd _ (pAbs_le E p q.val) ha
  rw [Int.cast_natCast, pAbs_nat E p q.val hD] at hu
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb := pow_pos (inv_pos.mpr hp) (D.factorization p)
  have ht := h.test g k a (by simpa only [pow_zero, pow_one] using hb.trans_le hu)
  rw [pow_zero, pow_one] at ht
  refine ht.trans ((neg_le_neg (Real.log_le_log hb hu)).trans_eq ?_)
  rw [Real.log_pow, Real.log_inv, mul_neg, neg_neg, badCost]

variable [IsGalois ℚ E] (R : Prisms E p) (s : PPlace E p → ℕ)

/-- 两个二分之一分别来自差平方配对和等频无序对。 -/
theorem spread_ceiling (x : Gal(E/ℚ) → ℝ) :
    placeAvg E p (fun q => spread (shifted (matrix E p R s 0 q)) x x / 2) / 2 ≤
      badCost (separator E) p * variation x := by
  rw [placeAvg_div, ← placeAvg_const E p (badCost (separator E) p * variation x)]
  refine placeAvg_mono E p fun q => ?_
  rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num]
  obtain ⟨hn, hs⟩ := separator_spec E
  exact spread_of_entries E _ _ (separated_entry E p q hn hs
    (matrix_tested E p R s 0 q).average) x

/-- 包含正差的全部槽。这里非负性对零差也成立。 -/
theorem cross_nonneg (d : ℕ) (x y : Gal(E/ℚ) → ℝ) (hx : ∀ g, 0 ≤ x g) (hy : ∀ k, 0 ≤ y k) :
    0 ≤ crossValue E p R s d x y := by
  rw [← crossValue_eq]
  unfold crossRead placeAvg
  refine div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg ((matrix_tested E p R s d q).average.nonneg g k) (mul_nonneg (hx g) (hy k))

omit [Fact p.Prime] in
@[simp] theorem cross_zero_left (d : ℕ) (y : Gal(E/ℚ) → ℝ) :
    crossValue E p R s d 0 y = 0 := by
  simp [crossValue, finiteAvg, mixed]

omit [Fact p.Prime] in
@[simp] theorem cross_zero_right (d : ℕ) (x : Gal(E/ℚ) → ℝ) :
    crossValue E p R s d x 0 = 0 := by
  simp [crossValue, finiteAvg, mixed]

end Prime

theorem spread_sum_ceiling [IsGalois ℚ E] (T : Finset Nat.Primes)
    (R : ∀ r : T, Prisms E r.val.val) (s : ∀ r : T, PPlace E r.val.val → ℕ)
    (x : Gal(E/ℚ) → ℝ) :
    (∑ r : T, placeAvg E r.val.val
      (fun q => spread (shifted (matrix E r.val.val (R r) (s r) 0 q)) x x / 2) / 2) ≤
      badConstant E * ∑ g, (x g)^2 := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun (r : T) _ =>
    spread_ceiling E r.val.val (R r) (s r) x).trans ?_
  have hn := (separator_spec E).1
  rw [← Finset.sum_mul, badConstant, mul_assoc]
  exact mul_le_mul (prime_cost T hn) (variation_bound x) (variation_nonneg x)
    (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

/-- 删去、重复或重排行时，已有的每份 Prism 可原样继续使用。 -/
theorem available_reindex {I J : Type} [Fintype I] [Fintype J] (p : I → Nat.Primes)
    (h : Available E p) (f : J → I) :
    ∃ h' : Available E (p ∘ f),
      (∀ k : ramified E, useEqual E (p ∘ f) h' k = useEqual E p h k) ∧
      ∀ j, useCross E (p ∘ f) h' j = useCross E p h (f j) := by
  have h' : Available E (p ∘ f) := by
    intro r hr
    apply h
    rcases Finset.mem_union.mp hr with he | hc
    · exact Finset.mem_union_left _ he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ (f j)))
  exact ⟨h', fun _ => rfl, fun _ => rfl⟩

end Single

section Cap

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

def capConstant : ℝ := Real.log M / (M - 1 : ℝ) * ((finrank ℚ E : ℝ) / 2)

theorem capConstant_nonneg : 0 ≤ capConstant E M :=
  mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (Fact.out : M.Prime).one_le))
    (width_pos M).le) (div_nonneg (Nat.cast_nonneg _) (by norm_num))

/-- 不要求 M 在底域不分歧。 -/
theorem cap_ceiling (x : Gal(E/ℚ) → ℝ) :
    spread (capKernel F E M) x x / 4 ≤ capConstant E M * ∑ g, (x g)^2 := by
  have : IsGalois ℚ E := galois F E M
  have hn : 0 ≤ Real.log M / (M - 1 : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (Fact.out : M.Prime).one_le)) (width_pos M).le
  rw [capConstant, mul_assoc]
  refine (spread_of_entries E (capKernel F E M) (Real.log M / (M - 1 : ℝ)) ?_ x).trans
    (mul_le_mul_of_nonneg_left (variation_bound x) hn)
  intro g k _
  unfold capKernel fiber
  split
  · exact le_of_eq (by rw [units_cast])
  · exact hn

variable (hd : ¬ (M : ℤ) ∣ discr F)

include hd in
/-- 不分歧时，纤维减均值只会降低平方和。 -/
theorem cap_ceiling_sharp (x : Gal(E/ℚ) → ℝ) :
    spread (capKernel F E M) x x / 4 ≤ Real.log M / 2 * ∑ g, (x g)^2 := by
  let y (g : Gal(E/ℚ)) := x g - rowMean F E M hd x (tags F E M g).1
  have hp : spread (capKernel F E M) x x / 2 = Real.log M * ∑ g, x g * y g :=
    cap_polar F E M hd x x
  have hv : spread (capKernel F E M) x x / 4 = Real.log M / 2 * ∑ g, (y g)^2 :=
    cap_variance F E M hd x
  have hy : (∑ g, x g * y g) ≤ ((∑ g, (x g)^2) + ∑ g, (y g)^2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun g _ => by nlinarith only [sq_nonneg (x g - y g)]
  have hn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (Fact.out : M.Prime).one_le)
  linarith only [hp, hv, mul_le_mul_of_nonneg_left hy hn]

include hd in
theorem special_spread_ceiling (R : Prisms E M) (s : PPlace E M → ℕ) (x : Gal(E/ℚ) → ℝ) :
    let _ : IsGalois ℚ E := galois F E M
    placeAvg E M (fun q => spread (shifted (matrix E M R s 0 q)) x x / 2) / 2 ≤
      Real.log M / 2 * ∑ g, (x g)^2 := by
  have : IsGalois ℚ E := galois F E M
  dsimp only
  rw [placeAvg_div, ← placeAvg_const E M (Real.log M / 2 * ∑ g, (x g)^2)]
  refine placeAvg_mono E M fun q => ?_
  rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num]
  exact (div_le_div_of_nonneg_right
    (cap_spread_le F E M hd q.val (matrix_tested E M R s 0 q).average x)
    (by norm_num : (0 : ℝ) ≤ 4)).trans (cap_ceiling_sharp F E M hd x)

end Cap

end Goldbach.Cyclotomic.AtPrism
end
end FileCycPrismCeiling

section FileArchCopies
/-!
Full fibres of a family of labelled bands. The product equivalence is only
an equivalence of sets. For the square pairing two different fibres give
zero; no separation condition on the original family is required.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch
open Far (covers readBand profile times)

variable {G H ρ ι κ τ : Type*} (e : G × ρ ≃ H) (v : ι → Band G)

/-- Keep every coordinate except the label and use every point in the fibre. -/
def copies (p : ρ × ι) : Band H :=
  ⟨e ((v p.2).tag,p.1), (v p.2).amp, (v p.2).lo, (v p.2).hi,
    (v p.2).pos, (v p.2).ordered⟩

theorem copies_times (L : ℝ) :
    copies e (times L v) = times L (copies e v) := rfl

theorem copies_nonneg (ha : ∀ i, 0 ≤ (v i).amp) (p : ρ × ι) :
    0 ≤ (copies e v p).amp := ha p.2

theorem copies_disjoint (hs : DisjointTags v) : DisjointTags (copies e v) := by
  intro p q hpq ht
  have h : ((v p.2).tag,p.1) = ((v q.2).tag,q.1) := e.injective ht
  exact hs p.2 q.2 (fun he => hpq (Prod.ext (congrArg Prod.snd h) he)) (congrArg Prod.fst h)

theorem copies_disjoint_iff [Nonempty ρ] :
    DisjointTags (copies e v) ↔ DisjointTags v := by
  refine ⟨?_,copies_disjoint e v⟩
  intro hs i j hij ht
  obtain ⟨r⟩ := ‹Nonempty ρ›
  exact hs (r,i) (r,j) (fun h => hij (congrArg Prod.snd h))
    (congrArg (fun g => e (g,r)) ht)

theorem copies_read (h : H) (x : ℝ) (r : ρ) (i : ι) :
    readBand (copies e v (r,i)) h x =
      if r = (e.symm h).2 then readBand (v i) (e.symm h).1 x else 0 := by
  obtain ⟨⟨g,s⟩,rfl⟩ := e.surjective h
  rw [e.symm_apply_apply]
  change readBand (copies e v (r,i)) (e (g,s)) x =
    if r = s then readBand (v i) g x else 0
  have he : covers (copies e v (r,i)) (e (g,s)) x ↔ r = s ∧ covers (v i) g x := by
    simp only [covers,copies,e.apply_eq_iff_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ht,hr⟩,hx⟩
      exact ⟨hr,ht,hx⟩
    · rintro ⟨hr,ht,hx⟩
      exact ⟨⟨ht,hr⟩,hx⟩
  by_cases hr : r = s
  · rw [ite_eq_left hr]
    by_cases hm : covers (v i) g x
    · rw [readBand,ite_eq_left (he.mpr ⟨hr,hm⟩),readBand,ite_eq_left hm] <;> rfl
    · have hn : ¬ covers (copies e v (r,i)) (e (g,s)) x := fun h => hm (he.mp h).2
      rw [readBand,ite_eq_right hn,readBand,ite_eq_right hm]
  · have hn : ¬ covers (copies e v (r,i)) (e (g,s)) x := fun h => hr (he.mp h).1
    rw [ite_eq_right hr,readBand,ite_eq_right hn]

theorem copies_square_pair (w : κ → Band G) (r s : ρ) (i : ι) (j : κ) :
    (square H).pair (cell (copies e v (r,i))) (cell (copies e w (s,j))) =
      if s = r then (square G).pair (cell (v i)) (cell (w j)) else 0 := by
  rw [square_pair _ _ (cell_order _) (cell_order _),
    square_pair _ _ (cell_order _) (cell_order _)]
  simp only [cell,copies,e.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases hr : s = r
  · subst s
    simp
  · simp [hr,Ne.symm hr]

variable [Fintype ι] [Fintype ρ]

private theorem sum_slice (f : ρ × ι → ℝ) (a : ι → ℝ) (s : ρ)
    (h : ∀ r i, f (r,i) = if r = s then a i else 0) :
    ∑ p, f p = ∑ i, a i := by
  rw [Fintype.sum_prod_type,sum_eq_single s]
  · exact sum_congr rfl fun i _ => (h s i).trans (ite_eq_left rfl)
  · exact fun r _ hr => sum_eq_zero fun i _ => (h r i).trans (ite_eq_right hr)
  · exact fun hs => (hs (mem_univ s)).elim

private theorem repeat_second (R : Type*) [Fintype R] (a : ι → ℝ) :
    (∑ p : R × ι, a p.2) = (Fintype.card R:ℝ) * ∑ i, a i := by
  rw [Fintype.sum_prod_type]
  change (∑ _ : R, ∑ i, a i) = _
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem copies_profile (h : H) (x : ℝ) :
    profile (copies e v) h x = profile v (e.symm h).1 x :=
  sum_slice (fun p => readBand (copies e v p) h x)
    (fun i => readBand (v i) (e.symm h).1 x) (e.symm h).2 (copies_read e v h x)

theorem copies_profile_times (L : ℝ) (h : H) (x : ℝ) :
    profile (times L (copies e v)) h x = L * profile v (e.symm h).1 x := by
  rw [Far.profile_times,copies_profile]

theorem copies_width :
    Family.width (copies e v) = (Fintype.card ρ:ℝ) * Family.width v :=
  repeat_second ρ (fun i => (v i).width)

theorem copies_depth :
    Family.depth (copies e v) = (Fintype.card ρ:ℝ) * Family.depth v :=
  repeat_second ρ (fun i => (v i).depth)

theorem copies_budget :
    budget (copies e v) = (Fintype.card ρ:ℝ) * budget v :=
  repeat_second ρ (fun i => (v i).amp^2 / (v i).lo)

theorem copies_square_mixed [Fintype κ] (w : κ → Band G) :
    (square H).mixed (copies e v) (copies e w) =
      (Fintype.card ρ:ℝ) * (square G).mixed v w := by
  let row (i : ι) (j : κ) := (square G).pair (cell (v i)) (cell (w j))
  refine Eq.trans ?_ (repeat_second ρ (fun i => ∑ j, row i j))
  unfold Form.mixed Form.cross
  refine sum_congr rfl ?_
  rintro ⟨r,i⟩ _
  exact sum_slice (fun q => (square H).pair (cell (copies e v (r,i))) (cell (copies e w q)))
    (row i) r (fun s j => copies_square_pair e v w r s i j)

theorem copies_sqMass : sqMass (copies e v) = (Fintype.card ρ:ℝ) * sqMass v :=
  copies_square_mixed e v v

theorem copies_width_times (L : ℝ) :
    Family.width (times L (copies e v)) = L * ((Fintype.card ρ:ℝ) * Family.width v) := by
  rw [← copies_width e v]
  simp only [Family.width,times,Far.weight,Band.width,mul_assoc,Finset.mul_sum]

theorem copies_depth_times (L : ℝ) :
    Family.depth (times L (copies e v)) = L * ((Fintype.card ρ:ℝ) * Family.depth v) := by
  rw [← copies_depth e v]
  simp only [Family.depth,times,Far.weight,Band.depth,mul_assoc,Finset.mul_sum]

theorem copies_budget_times (L : ℝ) :
    budget (times L (copies e v)) = L^2 * ((Fintype.card ρ:ℝ) * budget v) := by
  rw [← copies_budget e v]
  simp only [budget,times,Far.weight,mul_pow,mul_div_assoc,Finset.mul_sum]

theorem copies_sqMass_times (L : ℝ) :
    sqMass (times L (copies e v)) = L^2 * ((Fintype.card ρ:ℝ) * sqMass v) := by
  rw [← copies_sqMass e v]
  exact Far.on_times (square H) (copies e v) L

variable [Nonempty ρ]

private theorem card_real_pos (R : Type*) [Fintype R] [Nonempty R] :
    0 < (Fintype.card R:ℝ) := by exact_mod_cast Fintype.card_pos

theorem copies_sqMass_div :
    sqMass (copies e v) / (Fintype.card ρ:ℝ) = sqMass v := by
  rw [copies_sqMass,mul_div_cancel_left₀ _ (card_real_pos ρ).ne']

variable [Group H] [Fintype τ] [Nonempty τ] (c : τ → H) (hc : ∀ i, c i*c i = 1)

/-- Only the upper bound is transferred. The involutions on H are arbitrary. -/
theorem copies_archGamma (ha : ∀ i, 0 ≤ (v i).amp) (hs : DisjointTags v) :
    archGamma c hc (copies e v) / (Fintype.card ρ:ℝ) ≤ budget v / 2 := by
  rw [div_le_iff₀ (card_real_pos ρ)]
  refine (archGamma_le c hc (copies_nonneg e v ha) (copies_disjoint e v hs)).trans_eq ?_
  rw [copies_budget]
  ring

theorem copies_contribution (D : ℝ) (ha : ∀ i, 0 ≤ (v i).amp) (hs : DisjointTags v) :
    contribution c hc D (copies e v) / (Fintype.card ρ:ℝ) ≤
      (1 + max D 0) * budget v / 2 := by
  rw [div_le_iff₀ (card_real_pos ρ)]
  refine (contribution_le c hc D (copies_nonneg e v ha) (copies_disjoint e v hs)).trans_eq ?_
  rw [copies_budget]
  ring

end Goldbach.Cubic.Period.Arch
end
end FileArchCopies

section FileArchCopiesRows
/-!
The residual main term, exact logarithmic rows, and the sharper square
estimate obtained from the factor two between the endpoints of a row.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch
open Far (profile times)

variable {G H ρ ι κ τ : Type*} {m : ℕ}
variable [Fintype ρ] [Nonempty ρ] (e : G × ρ ≃ H)

section Main
variable [Fintype G] [Fintype H] [Fintype ι] [Fintype κ] (v : ι → Band G) (w : κ → Band G)

/-- In the product of the two masses one fibre factor is absorbed by
the order of H. This identity does not divide by either mass. -/
theorem copies_main :
    Family.width (copies e v) * Family.depth (copies e w) / (Fintype.card H:ℝ) =
      (Fintype.card ρ:ℝ) * (Family.width v * Family.depth w / (Fintype.card G:ℝ)) := by
  have hp : 0 < (Fintype.card ρ:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [copies_width,copies_depth,← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,
    mul_comm (Fintype.card G:ℝ) (Fintype.card ρ:ℝ)]
  rw [show (Fintype.card ρ:ℝ) * Family.width v * ((Fintype.card ρ:ℝ) * Family.depth w) =
    (Fintype.card ρ:ℝ) * ((Fintype.card ρ:ℝ) * (Family.width v * Family.depth w)) by ring,
    mul_div_mul_left _ _ hp.ne',mul_div_assoc]

theorem copies_main_times (L K : ℝ) :
    Family.width (times L (copies e v)) * Family.depth (times K (copies e w)) /
      (Fintype.card H:ℝ) / (Fintype.card ρ:ℝ) =
      L * K * (Family.width v * Family.depth w / (Fintype.card G:ℝ)) := by
  have hp : 0 < (Fintype.card ρ:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [copies_width_times,copies_depth_times,← copies_width e v,← copies_depth e w]
  rw [show L * Family.width (copies e v) * (K * Family.depth (copies e w)) =
    L * K * (Family.width (copies e v) * Family.depth (copies e w)) by ring,
    mul_div_assoc (L*K) _ (Fintype.card H:ℝ),copies_main e v w,
    mul_div_assoc (L*K) _ (Fintype.card ρ:ℝ),mul_div_cancel_left₀ _ hp.ne']

end Main

/-- If hi ≤ 2 lo then at most half the reciprocal tail has been used. -/
theorem sqMass_half_budget [Fintype ι] (v : ι → Band G) (hs : DisjointTags v)
    (hn : ∀ i, (v i).hi ≤ 2 * (v i).lo) : sqMass v ≤ budget v / 2 := by
  rw [sqMass_eq hs,budget,Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  have h := one_div_le_one_div_of_le ((v i).pos.trans_le (v i).ordered) (hn i)
  rw [div_mul_eq_div_div_swap] at h
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left h (1 / (v i).lo))
    (sq_nonneg ((v i).amp))).trans_eq ?_
  ring

namespace Dyadic

variable (t : ℕ → G) (r : ℕ → ℝ) (hr : Cuts m r)

omit [Nonempty ρ] in
theorem copies_profile_exp (h : H) (y : ℝ) :
    profile (copies e (steps t r hr)) h (Real.exp y) =
      ∑ b ∈ range m, if (e.symm h).1 = t b then
        (Set.Ico (r b) (edge (b+1))).indicator (fun _ => height b) y else 0 := by
  rw [copies_profile,Far.profile,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have he : Far.covers (steps t r hr i) (e.symm h).1 (Real.exp y) ↔
      t i.val = (e.symm h).1 ∧ y ∈ Set.Ico (r i.val) (edge (i.val+1)) := by
    simp only [Far.covers,steps,Real.exp_le_exp,Real.exp_lt_exp,Set.mem_Ico]
  by_cases ht : (e.symm h).1 = t i.val
  · rw [ite_eq_left ht]
    by_cases hy : y ∈ Set.Ico (r i.val) (edge (i.val+1))
    · rw [Far.readBand,ite_eq_left (he.mpr ⟨ht.symm,hy⟩),Set.indicator_of_mem hy]
      rfl
    · have hn : ¬ Far.covers (steps t r hr i) (e.symm h).1 (Real.exp y) :=
        fun h' => hy (he.mp h').2
      rw [Far.readBand,ite_eq_right hn,Set.indicator_of_notMem hy]
  · have hn : ¬ Far.covers (steps t r hr i) (e.symm h).1 (Real.exp y) :=
      fun h' => ht (he.mp h').1.symm
    rw [Far.readBand,ite_eq_right hn,ite_eq_right ht]

variable [Group G]

theorem copies_square_rows :
    sqMass (copies e (steps t r hr)) / (Fintype.card ρ:ℝ) =
      ∑ b ∈ range m, height b ^ 2 *
        (Real.exp (-(r b)) - Real.exp (-edge (b+1))) := by
  rw [copies_sqMass_div,sqMass_eq (steps_disjoint t r hr),← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [steps,one_div,Real.exp_neg]

omit [Group G] in
theorem steps_narrow (i : Fin m) :
    (steps t r hr i).hi ≤ 2 * (steps t r hr i).lo := by
  have h := Real.exp_le_exp.mpr (hr i.val i.isLt).1
  rw [edge_exp] at h
  change Real.exp (edge (i.val+1)) ≤ 2 * Real.exp (r i.val)
  rw [edge_exp,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem copies_sqMass_sharp :
    sqMass (copies e (steps t r hr)) / (Fintype.card ρ:ℝ) ≤ 2 * m := by
  rw [copies_sqMass_div]
  refine (sqMass_half_budget _ (steps_disjoint t r hr) (steps_narrow t r hr)).trans ?_
  linarith only [steps_budget t r hr]

variable [Group H] [Fintype τ] [Nonempty τ] (c : τ → H) (hc : ∀ i, c i*c i = 1)

/-- The common factor multiplies all three quadratic costs by its square.
There is no sign restriction on L or D. -/
theorem copies_sharp (L D : ℝ) :
    let w := times L (copies e (steps t r hr))
    archGamma c hc w / (Fintype.card ρ:ℝ) ≤ L^2 * (2 * m) ∧
    sqMass w / (Fintype.card ρ:ℝ) ≤ L^2 * (2 * m) ∧
    contribution c hc D w / (Fintype.card ρ:ℝ) ≤ L^2 * ((2 + max D 0) * m) := by
  let u := copies e (steps t r hr)
  have hg : archGamma c hc u / (Fintype.card ρ:ℝ) ≤ 2 * m := by
    refine (Arch.copies_archGamma e _ c hc (steps_nonneg t r hr)
      (steps_disjoint t r hr)).trans ?_
    linarith only [steps_budget t r hr]
  have hs : sqMass u / (Fintype.card ρ:ℝ) ≤ 2 * m := copies_sqMass_sharp e t r hr
  have h₀ : 0 ≤ sqMass u / (Fintype.card ρ:ℝ) := by
    dsimp only [u]
    rw [copies_sqMass_div]
    exact (sqMass_bounds (steps_disjoint t r hr)).1
  have hb : contribution c hc D u / (Fintype.card ρ:ℝ) ≤ (2 + max D 0) * m := by
    have hd := mul_le_mul (le_max_left D 0) hs h₀ (le_max_right D 0)
    rw [contribution,add_div,div_right_comm (D * sqMass u) 2,mul_div_assoc D]
    linarith only [hg,hd]
  have he : sqMass (times L u) = L^2 * sqMass u := Far.on_times (square H) u L
  dsimp only
  rw [Far.arch_times,he,Far.contribution_times]
  simp only [mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hg (sq_nonneg _),mul_le_mul_of_nonneg_left hs (sq_nonneg _),
    mul_le_mul_of_nonneg_left hb (sq_nonneg _)⟩

end Dyadic
end Goldbach.Cubic.Period.Arch
end
end FileArchCopiesRows

section FileCPReturnBand
/-!
# 底域保留行的共轭平均与倒数交长

高带在 u 上读数，低带在 u/t 上读数。只伸缩低带的两个端点。
振幅可有任意符号，两族的标签可以重复。
-/
noncomputable section
namespace Goldbach.Cyclotomic.Return
open NumberField MeasureTheory Finset
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch.Far
open scoped Classical

variable {G ι κ : Type*}

def overlap (v w : Band G) (t : ℝ) :=
  (Set.Ico v.lo v.hi).indicator (hit (t*w.lo) (t*w.hi))

theorem overlap_int (v w : Band G) (t : ℝ) : Integrable (overlap v w t) := by
  rw [overlap,integrable_indicator_iff measurableSet_Ico,
    integrableOn_congr_set_ae Ico_ae_eq_Ioc]
  exact (hit_int v.pos v.ordered _ _).1

theorem overlap_eval (v w : Band G) (t : ℝ) :
    (∫ u : ℝ, overlap v w t u) = contact v.lo v.hi (t*w.lo) (t*w.hi) := by
  rw [overlap,integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le v.ordered]
  exact hit_eval v.pos v.ordered _ _

theorem band_product [Group G] [Fintype G] (g : G) (v w : Band G)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∑ b : G, readBand v (g*b) u * readBand w b (u/t) / u^2) =
      (if g = v.tag*w.tag⁻¹ then (1:ℝ) else 0) *
        (v.amp*w.amp) * overlap v w t u := by
  rw [sum_eq_single_of_mem w.tag (mem_univ _)]
  · have hs : covers w w.tag (u/t) ↔ u ∈ Set.Ico (t*w.lo) (t*w.hi) := by
      simp only [covers,Set.mem_Ico,true_and,le_div_iff₀ ht,div_lt_iff₀ ht,
        mul_comm w.lo t,mul_comm w.hi t]
    have hg : covers v (g*w.tag) u ↔
        g = v.tag*w.tag⁻¹ ∧ u ∈ Set.Ico v.lo v.hi := by
      rw [eq_mul_inv_iff_mul_eq]
      exact and_congr eq_comm Iff.rfl
    rw [readBand,readBand,overlap,hit]
    simp only [hg,hs]
    by_cases h₁ : g = v.tag*w.tag⁻¹ <;>
      by_cases h₂ : u ∈ Set.Ico v.lo v.hi <;>
      by_cases h₃ : u ∈ Set.Ico (t*w.lo) (t*w.hi) <;>
      simp only [h₁,h₂,h₃,Set.indicator,true_and,false_and,ite_true,ite_false,
        mul_zero,zero_mul,one_mul,div_eq_mul_inv]
  · intro b _ hb
    have hne : ¬covers w b (u/t) := fun h => hb h.1.symm
    have hz : readBand w b (u/t) = 0 := by rw [readBand,ite_eq_right hne]
    rw [hz,mul_zero,zero_div]

variable {F : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ]

def mass (τ : Gal(F/ℚ)) (d : ℕ) (g : Gal(F/ℚ)) : ℝ :=
  (∑ σ : Gal(F/ℚ), if (σ*τ*σ⁻¹)^d = g then (1:ℝ) else 0) /
    (Fintype.card Gal(F/ℚ) : ℝ)

def density (τ : Gal(F/ℚ)) (p d : ℕ) (v : ι → Band Gal(F/ℚ))
    (w : κ → Band Gal(F/ℚ)) (u : ℝ) :=
  Real.log p * classPair τ d (fun g => profile v g u)
    (fun g => profile w g (u / ((p^d : ℕ):ℝ))) / u^2

theorem frob_expansion (τ : Gal(F/ℚ)) (d : ℕ) (v : ι → Band Gal(F/ℚ))
    (w : κ → Band Gal(F/ℚ)) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    frobPair τ d (fun g => profile v g u) (fun g => profile w g (u/t)) / u^2 =
      ∑ i, ∑ j, (if τ^d = (v i).tag*(w j).tag⁻¹ then (1:ℝ) else 0) *
        ((v i).amp*(w j).amp) * overlap (v i) (w j) t u := by
  have he (b : Gal(F/ℚ)) : profile v (τ^d*b) u * profile w b (u/t) =
      ∑ i, ∑ j, readBand (v i) (τ^d*b) u * readBand (w j) b (u/t) := by
    rw [profile,profile,sum_mul]
    simp only [mul_sum]
  unfold frobPair
  simp only [he,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => band_product (τ^d) (v i) (w j) ht u

def coeff (τ : Gal(F/ℚ)) (p d : ℕ) (v w : Band Gal(F/ℚ)) :=
  v.amp * w.amp * (Real.log p * mass τ d (v.tag*w.tag⁻¹))

theorem density_eq (τ : Gal(F/ℚ)) {p : ℕ} (hp : p.Prime) (d : ℕ)
    (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) (u : ℝ) :
    density τ p d v w u =
      ∑ i, ∑ j, coeff τ p d (v i) (w j) * overlap (v i) (w j) ((p:ℝ)^d) u := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ht := pow_pos hp' d
  rw [density,Nat.cast_pow,classPair,mul_div_assoc,div_right_comm,sum_div]
  simp_rw [frob_expansion _ d v w ht u]
  rw [sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,← sum_mul,coeff,mass]
  ring

theorem density_int (τ : Gal(F/ℚ)) {p : ℕ} (hp : p.Prime) (d : ℕ)
    (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) :
    Integrable (density τ p d v w) := by
  rw [funext (density_eq τ hp d v w)]
  let f (i : ι) (j : κ) (u : ℝ) :=
    coeff τ p d (v i) (w j) * overlap (v i) (w j) ((p:ℝ)^d) u
  have hi (i j) : Integrable (f i j) :=
    (overlap_int (v i) (w j) ((p:ℝ)^d)).const_mul (coeff τ p d (v i) (w j))
  exact integrable_finsetSum univ (f := fun i u => ∑ j, f i j u)
    (fun i _ => integrable_finsetSum univ (f := f i) (fun j _ => hi i j))

theorem density_eval (τ : Gal(F/ℚ)) {p : ℕ} (hp : p.Prime) (d : ℕ)
    (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) :
    (∫ u : ℝ, density τ p d v w u) =
      ∑ i, ∑ j, coeff τ p d (v i) (w j) *
        contact (v i).lo (v i).hi ((p:ℝ)^d*(w j).lo) ((p:ℝ)^d*(w j).hi) := by
  let f (i : ι) (j : κ) (u : ℝ) :=
    coeff τ p d (v i) (w j) * overlap (v i) (w j) ((p:ℝ)^d) u
  have hi (i j) : Integrable (f i j) :=
    (overlap_int (v i) (w j) ((p:ℝ)^d)).const_mul (coeff τ p d (v i) (w j))
  rw [funext (density_eq τ hp d v w),
    integral_finsetSum univ (f := fun i u => ∑ j, f i j u)
      (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ (f := f i) (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  simp only [f,integral_const_mul,overlap_eval]

end Goldbach.Cyclotomic.Return
end
end FileCPReturnBand

section FileCPReturnCost
/-!
# 共轭幂的计数与最终保留行的有限重排

在非分歧处按实际素位计数。有限集合仅须覆盖可能有非零交长的保留幂。
-/
noncomputable section
namespace Goldbach.Cyclotomic.Return
open NumberField Module MeasureTheory Finset
open Goldbach.Arithmetic.Contact Goldbach.Cubic Goldbach.Cubic.Period
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

section Prime

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (p : ℕ) [Fact p.Prime]

theorem uniform_avg (q : Above F p) (f : Above F p → ℝ) :
    placeAvg F p f = (∑ v, f v) / (Fintype.card (Above F p) : ℝ) := by
  have he (g : Above F p → ℝ) : placeAvg F p g =
      (localDegree F p q : ℝ) / finrank ℚ F * ∑ v, g v := by
    have hs (v : Above F p) : localDegree F p v = localDegree F p q :=
      localDegree_eq F p v q
    unfold placeAvg
    have ht : (∑ v, (localDegree F p v : ℝ) * g v) =
        ∑ v, (localDegree F p q : ℝ) * g v :=
      sum_congr rfl fun v _ => by rw [hs v]
    rw [ht,← mul_sum]
    ring
  have h₁ := placeAvg_const F p 1
  rw [he,sum_const,card_univ,nsmul_eq_mul,mul_one] at h₁
  have hc : (Fintype.card (Above F p) : ℝ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h₁
    exact zero_ne_one h₁
  rw [he,(eq_div_iff hc).mpr h₁,one_div_mul_eq_div]

theorem share_count (hu : ¬ (p : ℤ) ∣ discr F) (g : Gal(F/ℚ)) :
    primeShare F g p =
      (∑ v : Above F p, if chosenFrob F p v = g then (1:ℝ) else 0) /
        (Fintype.card (Above F p) : ℝ) := by
  let e : {Q : Ideal (𝓞 F) // Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ∧
        IsArithFrobAt ℤ g Q} ≃ {v : Above F p // chosenFrob F p v = g} :=
    { toFun := fun Q => ⟨⟨Q.val,Q.property.1⟩,
        chosenFrob_eq F p hu ⟨Q.val,Q.property.1⟩ Q.property.2⟩
      invFun := fun v => ⟨v.val.val,v.val.property,by
        exact Eq.mp (congrArg (fun t : Gal(F/ℚ) => IsArithFrobAt ℤ t v.val.val)
          v.property) (chosenFrob_spec F p v.val)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [primeShare,ite_eq_left ⟨(Fact.out : p.Prime),hu⟩,Nat.card_congr e,
    Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show Nat.card (Above F p) = Fintype.card (Above F p) from Nat.card_eq_fintype_card]

theorem mass_eq (hu : ¬ (p : ℤ) ∣ discr F) (q : Above F p)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ q.val) (d : ℕ) (g : Gal(F/ℚ)) :
    mass τ d g = ∑ c ∈ univ.filter (fun c : Gal(F/ℚ) => c^d = g), primeShare F c p := by
  let f (v : Above F p) := if (chosenFrob F p v)^d = g then (1:ℝ) else 0
  calc
    _ = placeAvg F p f := by
      rw [orbit_placeAvg F p q]
      simp only [mass,f,frob_conjugate F p hu,chosenFrob_eq F p hu q ht]
    _ = _ := by
      rw [uniform_avg F p q]
      simp_rw [share_count F p hu]
      rw [← sum_div,sum_comm]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [sum_ite_eq]
      simp only [f,mem_filter,mem_univ,true_and]

end Prime

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def Eligible (F : Type) [Field F] [NumberField F] (K : ℕ) (e : ℕ × ℕ) : Prop :=
  (e.1.Prime ∧ K < e.1 ∧ 1 ≤ e.2) ∧ ¬ (e.1 : ℤ) ∣ discr F

def kept (F : Type) [Field F] [NumberField F] (K : ℕ) (T : Finset (ℕ × ℕ)) :=
  T.filter (Eligible F K)

def Enough (K : ℕ) (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))
    (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j e, Eligible F K e → normPower e < (v i).hi / (w j).lo → e ∈ T

def cell (K : ℕ) (v w : Band Gal(F/ℚ)) (e : ℕ × ℕ) :=
  v.amp * w.amp * (weight (primeShare F) K (v.tag*w.tag⁻¹) e *
    contact v.lo v.hi (normPower e*w.lo) (normPower e*w.hi))

variable {K : ℕ} {e : ℕ × ℕ} {T : Finset (ℕ × ℕ)}

theorem norm_mem_box (hp : e.1.Prime) (hd : 1 ≤ e.2) {x : ℝ} (hx : normPower e ≤ x) :
    e ∈ box x := by
  obtain ⟨_,h₁,h₂⟩ := limits hp hd
  have ht : e.1^e.2 ≤ ⌊x⌋₊ := Nat.le_floor (by
    unfold normPower at hx
    exact_mod_cast hx)
  exact mem_product.mpr ⟨mem_Iic.mpr (h₁.trans ht),mem_Icc.mpr ⟨hd,h₂.trans ht⟩⟩

theorem cell_support {v w : Band Gal(F/ℚ)} (h : cell K v w e ≠ 0) :
    Eligible F K e ∧ normPower e < v.hi / w.lo := by
  have hw : weight (primeShare F) K (v.tag*w.tag⁻¹) e ≠ 0 := by
    intro he
    exact h (by rw [cell,he,zero_mul,mul_zero])
  have hs := Goldbach.Cubic.support hw
  constructor
  · refine ⟨hs,?_⟩
    intro he
    simp [weight,primeShare,he] at hw
  · rw [lt_div_iff₀ w.pos]
    by_contra! hh
    have hn : ¬ max v.lo (normPower e*w.lo) < min v.hi (normPower e*w.hi) :=
      not_lt.mpr ((min_le_left _ _).trans (hh.trans (le_max_right _ _)))
    exact h (by rw [cell,contact,ite_eq_right hn,mul_zero,mul_zero])

theorem band_table (v w : Band Gal(F/ℚ))
    (hT : ∀ e, Eligible F K e → normPower e < v.hi / w.lo → e ∈ T) :
    Band.cost (primeShare F) K v w 1 = ∑ e ∈ kept F K T, cell K v w e := by
  have h₁ : (∑' e, cell K v w e) = ∑ e ∈ box (v.hi/w.lo), cell K v w e := by
    apply tsum_eq_sum
    intro e he
    by_contra hn
    obtain ⟨hg,hx⟩ := cell_support hn
    exact he (norm_mem_box hg.1.1 hg.1.2.2 hx.le)
  have h₂ : (∑' e, cell K v w e) = ∑ e ∈ kept F K T, cell K v w e := by
    apply tsum_eq_sum
    intro e he
    by_contra hn
    obtain ⟨hg,hx⟩ := cell_support hn
    exact he (mem_filter.mpr ⟨hT e hg hx,hg⟩)
  rw [← h₂,h₁]
  simp only [Band.cost,table,mul_one,div_one,mul_sum,cell]

theorem family_table (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))
    (hT : Enough K v w T) :
    Family.cost (primeShare F) K v w 1 =
      ∑ e ∈ kept F K T, ∑ i, ∑ j, cell K (v i) (w j) e := by
  rw [Family.cost,sum_comm (s := kept F K T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := kept F K T)]
  exact sum_congr rfl fun j _ => band_table (v i) (w j) (hT i j)

theorem density_at (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))
    (he : Eligible F K e) {τ : Gal(F/ℚ)} (q : Above F e.1)
    (ht : IsArithFrobAt ℤ τ q.val) :
    (∫ u : ℝ, density τ e.1 e.2 v w u) =
      ∑ i, ∑ j, cell K (v i) (w j) e := by
  let : Fact e.1.Prime := ⟨he.1.1⟩
  rw [density_eval τ he.1.1 e.2 v w]
  simp only [coeff,mass_eq F e.1 he.2 q ht,cell,weight,ite_eq_left he.1,normPower,mul_assoc]

/-- The finite set can contain extra exponents, small or ramified primes, and nonprimes. -/
def retained (K : ℕ) (T : Finset (ℕ × ℕ)) (τ : ℕ × ℕ → Gal(F/ℚ))
    (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) (u : ℝ) :=
  ∑ e ∈ kept F K T, density (τ e) e.1 e.2 v w u

omit [IsGalois ℚ F] in
theorem retained_int (K : ℕ) (T : Finset (ℕ × ℕ)) (τ : ℕ × ℕ → Gal(F/ℚ))
    (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) :
    Integrable (retained K T τ v w) :=
  integrable_finsetSum (kept F K T) (f := fun e => density (τ e) e.1 e.2 v w)
    (fun e he => density_int (τ e) (show Eligible F K e from (mem_filter.mp he).2).1.1 e.2 v w)

theorem sum_cost (τ : ℕ × ℕ → Gal(F/ℚ))
    (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) (hT : Enough K v w T)
    (hτ : ∀ e ∈ kept F K T, ∃ q : Above F e.1, IsArithFrobAt ℤ (τ e) q.val) :
    (∑ e ∈ kept F K T, ∫ u : ℝ, density (τ e) e.1 e.2 v w u) =
      Family.cost (primeShare F) K v w 1 := by
  rw [family_table v w hT]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨q,hq⟩ := hτ e he
  exact density_at v w (mem_filter.mp he).2 q hq

theorem retained_cost (τ : ℕ × ℕ → Gal(F/ℚ))
    (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) (hT : Enough K v w T)
    (hτ : ∀ e ∈ kept F K T, ∃ q : Above F e.1, IsArithFrobAt ℤ (τ e) q.val) :
    (∫ u : ℝ, retained K T τ v w u) = Family.cost (primeShare F) K v w 1 := by
  unfold retained
  rw [integral_finsetSum (kept F K T) (f := fun e => density (τ e) e.1 e.2 v w)
    (fun e he => density_int (τ e) (show Eligible F K e from (mem_filter.mp he).2).1.1 e.2 v w)]
  exact sum_cost τ v w hT hτ

def boxes (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) :=
  univ.biUnion fun i => univ.biUnion fun j => box ((v i).hi / (w j).lo)

omit [IsGalois ℚ F] in
theorem enough_of_boxes (K : ℕ) (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))
    (hT : boxes v w ⊆ T) : Enough K v w T := by
  intro i j e he hx
  exact hT (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
    norm_mem_box he.1.1 he.1.2.2 hx.le⟩⟩)

omit [IsGalois ℚ F] in
theorem enough_of_powers (K : ℕ) (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))
    {m : ℕ} (hm : ∀ i j, (v i).hi ≤ (m:ℝ)*(w j).lo)
    (hT : ∀ e : ℕ × ℕ, Eligible F K e → e.1^e.2 ≤ m → e ∈ T) :
    Enough K v w T := by
  intro i j e he hx
  have ht := hx.le.trans ((div_le_iff₀ (w j).pos).mpr (hm i j))
  apply hT e he
  unfold normPower at ht
  exact_mod_cast ht

/-- Canonical choice is only used to exhibit an unconditional finite formula.
The comparison theorem above accepts arbitrary representatives. -/
def representative (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (e : ℕ × ℕ) : Gal(F/ℚ) :=
  if h : e.1.Prime then by
    letI : Fact e.1.Prime := ⟨h⟩
    exact chosenFrob F e.1 (Classical.choice inferInstance)
  else 1

theorem representative_spec (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (e : ℕ × ℕ) (he : e ∈ kept F K T) :
    ∃ q : Above F e.1, IsArithFrobAt ℤ (representative F e) q.val := by
  have hp := (show Eligible F K e from (mem_filter.mp he).2).1.1
  let : Fact e.1.Prime := ⟨hp⟩
  rw [representative,dite_eq_left hp]
  exact ⟨_,chosenFrob_spec F e.1 _⟩

theorem return_cost (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))
    (hT : Enough K v w T) :
    Integrable (retained K T (representative F) v w) ∧
    (∫ u : ℝ, retained K T (representative F) v w u) =
      Family.cost (primeShare F) K v w 1 :=
  ⟨retained_int _ _ _ _ _,retained_cost _ _ _ hT (representative_spec F)⟩

theorem eventually_cost (K : ℕ) (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ)) :
    ∀ᶠ T : Finset (ℕ × ℕ) in Filter.atTop,
      (∫ u : ℝ, retained K T (representative F) v w u) =
        Family.cost (primeShare F) K v w 1 := by
  filter_upwards [Filter.eventually_ge_atTop (boxes v w)] with T hT
  exact (return_cost v w (enough_of_boxes K v w hT)).2

end Goldbach.Cyclotomic.Return
end

/-!
# 按 prism_reading 的有限行索引汇总

只读取底域的保留行。每行可任选其上方素位。若底数与指数这对数据
在保留集上无重且覆盖可能产生交长的幂，则逐项积分之和等于底域的有限表。
-/
noncomputable section
namespace Goldbach.Cyclotomic.Return
open NumberField Module MeasureTheory Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact Goldbach.Cyclotomic.AtPrism
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch.Far
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {I ι κ : Type*} [Fintype ι] [Fintype κ] {K : ℕ}
  (p : I → Nat.Primes) (d : I → ℕ) (S : Finset I) (q : ∀ i, PPlace F (p i).val)
  (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))

def rowKey (i : I) : ℕ × ℕ := ((p i).val,d i)

/-- The retained sum divided by the square of the real integration variable. -/
def rowBill (u : ℝ) : ℝ :=
  (∑ i ∈ S, Real.log (p i).val *
    classPair (chosenFrob F (p i).val (idealAt F (p i).val (q i))) (d i)
      (fun g => profile v g u)
      (fun g => profile w g (u / (((p i).val ^ d i : ℕ) : ℝ)))) / u^2

theorem rowBill_eq :
    rowBill p d S q v w = fun u =>
      ∑ i ∈ S, density (chosenFrob F (p i).val (idealAt F (p i).val (q i)))
        (p i).val (d i) v w u := by
  funext u
  simp only [rowBill,sum_div,density]

theorem rowBill_int : Integrable (rowBill p d S q v w) := by
  rw [rowBill_eq]
  exact integrable_finsetSum S
    (f := fun i => density (chosenFrob F (p i).val (idealAt F (p i).val (q i)))
      (p i).val (d i) v w)
    (fun i _ => density_int _ (p i).property _ _ _)

theorem rowBill_cost
    (hinj : Set.InjOn (rowKey p d) ↑S)
    (he : ∀ i ∈ S, Eligible F K (rowKey p d i))
    (hT : Enough K v w (S.image (rowKey p d))) :
    (∫ u : ℝ, rowBill p d S q v w u) = Family.cost (primeShare F) K v w 1 := by
  have hs : kept F K (S.image (rowKey p d)) = S.image (rowKey p d) := by
    unfold kept
    apply filter_true_of_mem
    intro e h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact he i hi
  rw [rowBill_eq,integral_finsetSum S
    (f := fun i => density (chosenFrob F (p i).val (idealAt F (p i).val (q i)))
      (p i).val (d i) v w)
    (fun i _ => density_int _ (p i).property _ _ _)]
  rw [family_table v w hT,hs,sum_image hinj]
  refine sum_congr rfl fun i hi => ?_
  exact density_at v w (he i hi) (idealAt F (p i).val (q i))
    (chosenFrob_spec F (p i).val (idealAt F (p i).val (q i)))

/-- A numerical cutoff suffices for the actual row sum. -/
theorem rowBill_of_powers
    (hinj : Set.InjOn (rowKey p d) ↑S)
    (hk : ∀ i ∈ S, K < (p i).val) (hd : ∀ i ∈ S, 0 < d i)
    (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    {m : ℕ} (hm : ∀ i j, (v i).hi ≤ (m:ℝ)*(w j).lo)
    (cover : ∀ r n : ℕ, r.Prime → K < r → 1 ≤ n → ¬ (r:ℤ) ∣ discr F →
      r^n ≤ m → ∃ i ∈ S, (p i).val = r ∧ d i = n) :
    Integrable (rowBill p d S q v w) ∧
      (∫ u : ℝ, rowBill p d S q v w u) = Family.cost (primeShare F) K v w 1 := by
  refine ⟨rowBill_int p d S q v w,rowBill_cost p d S q v w hinj ?_ ?_⟩
  · exact fun i hi => ⟨⟨(p i).property,hk i hi,hd i hi⟩,hu i hi⟩
  · apply enough_of_powers K v w hm
    intro e he hen
    obtain ⟨i,hi,hp,hdi⟩ := cover e.1 e.2 he.1.1 he.1.2.1 he.1.2.2 he.2 hen
    exact mem_image.mpr ⟨i,hi,Prod.ext hp hdi⟩

end Goldbach.Cyclotomic.Return
end
end FileCPReturnCost

section FileCPReturnLink
/-!
# 从实际异频槽投回底域

每个槽的行号就是素数幂本身。先在槽的原索引上保留底域非分歧且底数
大于 K 的行，逐行除以 M-1 后积分，得到底域的有限交长表。这个等式
允许有符号的两个带族。最后对非负带族把其余行加回。

层号可以任意依赖 u。只在投回后对已知可积的底域密度交换求和与积分。
-/
noncomputable section
namespace Goldbach.Cyclotomic.Return
open NumberField Module MeasureTheory Finset
open Goldbach.Carry.Cyc Goldbach.Arithmetic.Contact Goldbach.Cyclotomic.AtPrism
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch.Far
open Goldbach.Quotient.Window (primeShare)
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Index
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [Fact M.Prime]
  (s : Fiber.Slots E M)

def slotBase (i : s.terms) : Nat.Primes := (s.link i.val i.property).prime
def slotGap (i : s.terms) : ℕ := (s.link i.val i.property).gap

theorem slotGap_pos (i : s.terms) : 0 < slotGap s i :=
  (s.link i.val i.property).pos

theorem slot_power (i : s.terms) : (slotBase s i).val ^ slotGap s i = i.val :=
  (s.link i.val i.property).ratio

/-- 行键足以恢复原行号，即使槽内有超过截断的项也不会重复计数。 -/
theorem slot_injective : Function.Injective (rowKey (slotBase s) (slotGap s)) := by
  intro i j hij
  apply Subtype.ext
  have h := congrArg (fun e : ℕ × ℕ => e.1 ^ e.2) hij
  exact (slot_power s i).symm.trans (h.trans (slot_power s j))

variable (F : Type) [Field F] [NumberField F] (K : ℕ)

/-- 只筛掉小底数与底域分歧素数。M 本身不另作处理。 -/
def slotRows : Finset s.terms :=
  s.terms.attach.filter fun i =>
    K < (slotBase s i).val ∧ ¬ ((slotBase s i).val : ℤ) ∣ discr F

theorem slotRows_spec (i : s.terms) :
    i ∈ slotRows s F K ↔
      K < (slotBase s i).val ∧ ¬ ((slotBase s i).val : ℤ) ∣ discr F := by
  simp only [slotRows,mem_filter,mem_attach,true_and]

/-- 从实际幂值的覆盖得到素数与正指数这对数据的覆盖。 -/
theorem slot_cover {m : ℕ}
    (hc : ∀ n ∈ Icc 1 m, IsPrimePow n → n ∈ s.terms)
    (r d : ℕ) (hr : r.Prime) (hk : K < r) (hd : 1 ≤ d)
    (hu : ¬ (r : ℤ) ∣ discr F) (hmax : r^d ≤ m) :
    ∃ i ∈ slotRows s F K, (slotBase s i).val = r ∧ slotGap s i = d := by
  have hd₀ : d ≠ 0 := (show 0 < d from hd).ne'
  have hn : r^d ∈ s.terms := hc _ (mem_Icc.mpr ⟨pow_pos hr.pos d,hmax⟩)
    (hr.isPrimePow.pow hd₀)
  let i : s.terms := ⟨r^d,hn⟩
  have hi : (slotBase s i).val ^ slotGap s i = r^d := slot_power s i
  obtain ⟨hp,he⟩ := (slotBase s i).property.pow_inj' hr
    (slotGap_pos s i).ne' hd₀ hi
  refine ⟨i,(slotRows_spec s F K i).mpr ?_,hp,he⟩
  rw [hp]
  exact ⟨hk,hu⟩

/-- 任取底域的一条上方素位。投回等式对每个选择都成立。 -/
def slotPlace (i : s.terms) : PPlace F (slotBase s i).val :=
  aboveEquiv F (slotBase s i).val (Classical.choice inferInstance)

end Index

section Bands
variable {G ι κ : Type*} [Fintype ι] [Fintype κ]
  (v : ι → Band G) (w : κ → Band G)

theorem bands_nonneg (hv : ∀ i, 0 ≤ (v i).amp) (u : ℝ) (g : G) :
    0 ≤ profile v g u :=
  sum_nonneg fun i _ => read_nonneg (hv i) g u

/-- 取各带对端点比的上取整最大值，空族也适用。 -/
def bandCut : ℕ :=
  univ.sup fun i => univ.sup fun j => ⌈(v i).hi / (w j).lo⌉₊

theorem bandCut_spec (i : ι) (j : κ) :
    (v i).hi ≤ (bandCut v w : ℝ) * (w j).lo := by
  rw [← div_le_iff₀ (w j).pos]
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  unfold bandCut
  exact Finset.le_sup_of_le (mem_univ i) (Finset.le_sup (f := fun j => ⌈(v i).hi / (w j).lo⌉₊)
    (mem_univ j))

omit [Fintype ι] [Fintype κ] in
/-- 若有统一端点界，只需检验一次 H ≤ m L。 -/
theorem band_bound {m : ℕ} {H L : ℝ}
    (hh : ∀ i, (v i).hi ≤ H) (hl : ∀ j, L ≤ (w j).lo) (hm : H ≤ (m:ℝ)*L)
    (i : ι) (j : κ) : (v i).hi ≤ (m:ℝ)*(w j).lo :=
  (hh i).trans (hm.trans (mul_le_mul_of_nonneg_left (hl j) (Nat.cast_nonneg m)))

end Bands

section Projection
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
  (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
  (hd : ¬ (M : ℤ) ∣ discr F) (s : Fiber.Slots E M)
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (v : ι → Band Gal(F/ℚ)) (w : κ → Band Gal(F/ℚ))

def pullProfile (u : ℝ) : Gal(E/ℚ) → ℝ :=
  basePull F E M (fun g => profile v g u)

/-- 一行的归一化实积分，直接用 Slots 的实际 off。 -/
def slotContact (n : ℕ) : ℝ :=
  Fiber.contact n ((s.toTable F E M).off n)
    (pullProfile F E M v) (pullProfile F E M w) / (M - 1 : ℝ)

theorem slot_off (i : s.terms) :
    (s.toTable F E M).off i.val = (s.link i.val i.property).evaluate := by
  funext u
  simp only [Fiber.Slots.toTable,dif_pos i.property]

/-- 对全部实际行成立，包括分歧行。这里只用非负函数积分非负。 -/
theorem slot_nonneg (hv : ∀ i, 0 ≤ (v i).amp) (hw : ∀ j, 0 ≤ (w j).amp)
    (i : s.terms) : 0 ≤ slotContact F E M s v w i.val := by
  have hM : (1:ℝ) ≤ (M:ℝ) := by
    exact_mod_cast (show 1 ≤ M from (Fact.out : M.Prime).pos)
  rw [slotContact,slot_off F E M s i,Fiber.contact]
  refine div_nonneg (integral_nonneg ?_) (sub_nonneg.mpr hM)
  intro u
  let l := s.link i.val i.property
  exact div_nonneg (positive_cost F E M l.prime.val l.port.family (l.port.level u) l.gap
    (fun g => profile v g u) (fun g => profile w g (u / i.val))
    (bands_nonneg v hv u) (bands_nonneg w hw (u / i.val))) (sq_nonneg u)

include hd in
/-- 对固定行先将常数除法移入积分，再逐点使用 single_cross。
    层号在每个 u 单独取值。 -/
theorem slot_read (i : s.terms) (hu : ¬ ((slotBase s i).val : ℤ) ∣ discr F)
    (q : PPlace F (slotBase s i).val) :
    slotContact F E M s v w i.val =
      ∫ u : ℝ, density (chosenFrob F (slotBase s i).val (idealAt F (slotBase s i).val q))
        (slotBase s i).val (slotGap s i) v w u := by
  rw [slotContact,slot_off F E M s i,Fiber.contact,← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  let l := s.link i.val i.property
  have hn : (i.val : ℝ) = (((slotBase s i).val ^ slotGap s i : ℕ) : ℝ) :=
    congrArg (fun k : ℕ => (k:ℝ)) (slot_power s i).symm
  rw [div_right_comm,hn]
  exact congrArg (fun a : ℝ => a / u^2)
    (single_cross F E M hd (slotBase s i).val l.port.family (l.port.level u) hu q
      (chosenFrob_spec F (slotBase s i).val (idealAt F (slotBase s i).val q)) l.pos
      (fun g => profile v g u)
      (fun g => profile w g (u / (((slotBase s i).val ^ slotGap s i : ℕ) : ℝ))))

variable (K : ℕ) {m : ℕ}

include hd in
/-- 精确保留行公式。任意实振幅，两个有限族不必相同。 -/
theorem slots_retained
    (hm : ∀ i j, (v i).hi ≤ (m:ℝ)*(w j).lo)
    (hc : ∀ n ∈ Icc 1 m, IsPrimePow n → n ∈ s.terms) :
    Family.cost (primeShare F) K v w 1 =
      ∑ i ∈ slotRows s F K, slotContact F E M s v w i.val := by
  have hr := rowBill_of_powers (slotBase s) (slotGap s) (slotRows s F K) (slotPlace s F)
    v w (slot_injective s).injOn
    (fun i hi => ((slotRows_spec s F K i).mp hi).1)
    (fun i _ => slotGap_pos s i)
    (fun i hi => ((slotRows_spec s F K i).mp hi).2)
    hm (slot_cover s F K hc)
  rw [← hr.2,rowBill_eq]
  rw [integral_finsetSum (slotRows s F K)
    (f := fun i => density (chosenFrob F (slotBase s i).val
      (idealAt F (slotBase s i).val (slotPlace s F i)))
        (slotBase s i).val (slotGap s i) v w)
    (fun i _ => density_int _ (slotBase s i).property _ _ _)]
  exact sum_congr rfl fun i hi =>
    (slot_read F E M hd s v w i ((slotRows_spec s F K i).mp hi).2 (slotPlace s F i)).symm

include hd in
/-- 两族的异频下界。右侧对 s.toTable 的所有行求和，没有大小截断。 -/
theorem slots_cost_pair
    (hv : ∀ i, 0 ≤ (v i).amp) (hw : ∀ j, 0 ≤ (w j).amp)
    (hm : ∀ i j, (v i).hi ≤ (m:ℝ)*(w j).lo)
    (hc : ∀ n ∈ Icc 1 m, IsPrimePow n → n ∈ s.terms) :
    Family.cost (primeShare F) K v w 1 ≤
      (∑ n ∈ (s.toTable F E M).terms, Fiber.contact n ((s.toTable F E M).off n)
        (pullProfile F E M v) (pullProfile F E M w)) / (M - 1 : ℝ) := by
  rw [slots_retained F E M hd s v w K hm hc,sum_div]
  change _ ≤ ∑ n ∈ s.terms, slotContact F E M s v w n
  rw [← sum_attach s.terms (slotContact F E M s v w)]
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset _ _
  · exact fun i _ _ => slot_nonneg F E M s v w hv hw i

include hd in
/-- 单族形式。按底域标签拉回，直接对接真实表。 -/
theorem slots_cost
    (hv : ∀ i, 0 ≤ (v i).amp)
    (hm : ∀ i j, (v i).hi ≤ (m:ℝ)*(v j).lo)
    (hc : ∀ n ∈ Icc 1 m, IsPrimePow n → n ∈ s.terms) :
    Family.cost (primeShare F) K v v 1 ≤
      (∑ n ∈ (s.toTable F E M).terms, Fiber.contact n ((s.toTable F E M).off n)
        (fun u => basePull F E M (fun g => profile v g u))
        (fun u => basePull F E M (fun g => profile v g u))) / (M - 1 : ℝ) :=
  slots_cost_pair F E M hd s v v K hv hv hm hc

include hd in
/-- 自动从带端点选择截断。单族时在两处均传 v。 -/
theorem slots_cost_cut
    (hv : ∀ i, 0 ≤ (v i).amp) (hw : ∀ j, 0 ≤ (w j).amp)
    (hc : ∀ n ∈ Icc 1 (bandCut v w), IsPrimePow n → n ∈ s.terms) :
    Family.cost (primeShare F) K v w 1 ≤
      (∑ n ∈ (s.toTable F E M).terms, Fiber.contact n ((s.toTable F E M).off n)
        (pullProfile F E M v) (pullProfile F E M w)) / (M - 1 : ℝ) :=
  slots_cost_pair F E M hd s v w K hv hw (bandCut_spec v w) hc

end Projection
end Goldbach.Cyclotomic.Return
end
end FileCPReturnLink

section FileArchCopiesSparse
/-!
Keep exactly the positive, nonempty rows. Each surviving band has unit
amplitude and retains its old label and both endpoints. All scalar sums
below use the original index as a subtype, including the empty case.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Sparse
open Far (Active Thin Small covers readBand profile times)

variable {H ι : Type*} [Fintype ι] (s : ι → Band H)

def active : Finset ι := univ.filter fun i => 0 < (s i).amp ∧ (s i).lo < (s i).hi

theorem mem_active (i : ι) : i ∈ active s ↔ Active (s i) := by
  simp only [active,mem_filter,mem_univ,true_and,Active]

theorem source_active (i : active s) : Active (s i.val) :=
  (mem_active s i.val).mp i.property

def piece (i : active s) : Band H := {s i.val with amp := 1}

def coeff (L : ℝ) (i : active s) := L * (s i.val).amp

def realize (L : ℝ) (i : active s) : Band H :=
  Far.weight (coeff s L i) (piece s i)

theorem piece_amp (i : active s) : (piece s i).amp = 1 := rfl

theorem piece_active (i : active s) : Active (piece s i) :=
  ⟨zero_lt_one,(source_active s i).2⟩

theorem piece_small {M : ℝ} (hm : 7 ≤ M) (hh : ∀ i, (s i).hi ≤ 2*(s i).lo)
    (i : active s) : Small M (piece s i) := ⟨hm,rfl,hh i.val⟩

theorem realize_eq (L : ℝ) (i : active s) : realize s L i = times L s i.val := by
  simp only [realize,Far.weight,coeff,piece,times,mul_one]

theorem piece_disjoint (hs : DisjointTags s) : DisjointTags (piece s) :=
  fun i j hij => hs i.val j.val (fun h => hij (Subtype.ext h))

theorem piece_thin (hs : DisjointTags s) : Thin (piece s) :=
  Far.thin_of_disjoint (fun _ => ⟨zero_le_one,le_rfl⟩) (piece_disjoint s hs)

theorem realize_disjoint (hs : DisjointTags s) (L : ℝ) : DisjointTags (realize s L) :=
  fun i j hij => hs i.val j.val (fun h => hij (Subtype.ext h))

theorem coeff_bounds {L B : ℝ} (hL : 0 ≤ L) (hb : ∀ i, (s i).amp ≤ B) (i : active s) :
    0 ≤ coeff s L i ∧ coeff s L i ≤ L * B :=
  ⟨mul_nonneg hL (source_active s i).1.le,mul_le_mul_of_nonneg_left (hb i.val) hL⟩

theorem sum_active (f : ι → ℝ) (hz : ∀ i, ¬ Active (s i) → f i = 0) :
    (∑ i : active s, f i.val) = ∑ i, f i := by
  rw [Finset.sum_coe_sort]
  refine sum_subset (subset_univ _) ?_
  exact fun i _ hn => hz i (fun h => hn ((mem_active s i).mpr h))

theorem sum_active_le (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : active s, f i.val) ≤ ∑ i, f i := by
  rw [Finset.sum_coe_sort]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

theorem inactive (ha : ∀ i, 0 ≤ (s i).amp) (i : ι) (hn : ¬ Active (s i)) :
    (s i).amp = 0 ∨ (s i).lo = (s i).hi := by
  rcases (ha i).eq_or_lt with h|h
  · exact Or.inl h.symm
  · exact Or.inr ((s i).ordered.eq_or_lt.resolve_right fun hl => hn ⟨h,hl⟩)

theorem sum_read (ha : ∀ i, 0 ≤ (s i).amp) (L : ℝ) (g : H) (x : ℝ) :
    (∑ i : active s, coeff s L i * readBand (piece s i) g x) = profile (times L s) g x := by
  have hz (i : ι) (hn : ¬ Active (s i)) : readBand (times L s i) g x = 0 := by
    have h : readBand (s i) g x = 0 := by
      by_contra he
      exact hn (Far.read_support (ha i) he).1
    rw [times,Far.read_weight,h,mul_zero]
  refine Eq.trans ?_ (sum_active s (fun i => readBand (times L s i) g x) hz)
  refine sum_congr rfl fun i _ => ?_
  rw [← realize_eq s L i,realize,Far.read_weight]

theorem profile_realize (ha : ∀ i, 0 ≤ (s i).amp) (L : ℝ) (g : H) (x : ℝ) :
    profile (realize s L) g x = profile (times L s) g x := by
  rw [← sum_read s ha L g x]
  simp only [profile,realize,Far.read_weight]

theorem cover_unique (hs : DisjointTags s) {g : H} {x : ℝ} {i j : active s}
    (hi : covers (piece s i) g x) (hj : covers (piece s j) g x) : i = j := by
  by_contra hn
  rcases piece_disjoint s hs i j hn (hi.1.trans hj.1.symm) with h|h
  · exact hi.2.2.not_ge (h.trans hj.2.1)
  · exact hj.2.2.not_ge (h.trans hi.2.1)

theorem read_at (hs : DisjointTags s) (a : active s → ℝ) {g : H} {x : ℝ}
    {i : active s} (hi : covers (piece s i) g x) :
    (∑ j : active s, a j * readBand (piece s j) g x) = a i := by
  rw [sum_eq_single i]
  · rw [readBand,ite_eq_left hi,piece_amp,mul_one]
  · intro j _ hn
    have hj : ¬ covers (piece s j) g x := fun h => hn (cover_unique s hs h hi)
    rw [readBand,ite_eq_right hj,mul_zero]
  · simp

theorem read_none (a : active s → ℝ) {g : H} {x : ℝ}
    (hn : ¬ ∃ i : active s, covers (piece s i) g x) :
    (∑ j : active s, a j * readBand (piece s j) g x) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h : ¬ covers (piece s i) g x := fun hi => hn ⟨i,hi⟩
  rw [readBand,ite_eq_right h,mul_zero]

theorem profile_bounds (ha : ∀ i, 0 ≤ (s i).amp) (hs : DisjointTags s)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hb : ∀ i, (s i).amp ≤ B) (g : H) (x : ℝ) :
    0 ≤ profile (times L s) g x ∧ profile (times L s) g x ≤ L * B := by
  rw [← sum_read s ha L g x]
  by_cases h : ∃ i : active s, covers (piece s i) g x
  · obtain ⟨i,hi⟩ := h
    rw [read_at s hs (coeff s L) hi]
    exact coeff_bounds s hL hb i
  · rw [read_none s (coeff s L) h]
    exact ⟨le_rfl,mul_nonneg hL hB⟩

theorem read_square (ha : ∀ i, 0 ≤ (s i).amp) (hs : DisjointTags s)
    (L : ℝ) (g : H) (x : ℝ) :
    (∑ i : active s, (coeff s L i)^2 * readBand (piece s i) g x) =
      (profile (times L s) g x)^2 := by
  rw [← sum_read s ha L g x]
  by_cases h : ∃ i : active s, covers (piece s i) g x
  · obtain ⟨i,hi⟩ := h
    rw [read_at s hs (fun i => (coeff s L i)^2) hi,read_at s hs (coeff s L) hi]
  · rw [read_none s (fun i => (coeff s L i)^2) h,read_none s (coeff s L) h]
    norm_num

theorem sum_square (ha : ∀ i, 0 ≤ (s i).amp) (hs : DisjointTags s) (L : ℝ) :
    (∑ i : active s, (coeff s L i)^2 * (1/(piece s i).lo - 1/(piece s i).hi)) =
      sqMass (times L s) := by
  have hd : DisjointTags (times L s) := hs
  rw [sqMass_eq hd]
  refine sum_active s (fun i => (L * (s i).amp)^2 * (1/(s i).lo - 1/(s i).hi)) ?_
  intro i hn
  rcases inactive s ha i hn with h|h <;> simp [h]

theorem sqMass_realize (ha : ∀ i, 0 ≤ (s i).amp) (hs : DisjointTags s) (L : ℝ) :
    sqMass (realize s L) = sqMass (times L s) := by
  rw [sqMass_eq (realize_disjoint s hs L),← sum_square s ha hs L]
  simp only [realize,Far.weight,piece_amp,mul_one]

theorem sum_budget (L : ℝ) :
    (∑ i : active s, (coeff s L i)^2 / (piece s i).lo) ≤ budget (times L s) :=
  sum_active_le s (fun i => (L * (s i).amp)^2 / (s i).lo)
    (fun i => div_nonneg (sq_nonneg _) (s i).pos.le)

end Goldbach.Cubic.Period.Arch.Sparse
end
end FileArchCopiesSparse
