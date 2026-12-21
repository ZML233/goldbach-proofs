import Conjectures.Goldbach.AlreadZetaCompositumC4.Block032

section FileGBPass
/-
SPDX-License-Identifier: Apache-2.0
Adapted from the passage argument in OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
WindowProtocolPart01 SHA256 fe37d513db87d8e352ea9950d122eb8f007932465aef0f7eefc89ad3b4b8d9ab.
The loss now depends on the column and is paid on the original sample.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Topology Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
  (V : Finset (FinPlace K)) {κ : ℝ}

def Runs (κ : ℝ) (α : D → ℝ) (c : (K →+* ℂ) → ℝ) (B : ℝ) : Prop :=
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  ∀ ε > 0, ∀ᶠ T in atTop, ∀ q : ℝ, 0 ≤ q →
    ∃ (s : ℕ → (K →+* ℂ) → ℝ) (a : ℕ → ℝ),
      (∀ σ, Asymptotic.mk Z.U (fun j => s (Z.b j) σ) ≤ const Z.U (c σ + ε)) ∧
      (Asymptotic.mk Z.U (fun j => κ/Z.b j*a (Z.b j)) ≤ const Z.U (κ*B+ε)) ∧
      ∀ᶠ n in atTop, Nonempty (Exchange.Sample S (P.cumulative_trial T e n) V
        (P.zero_weight T n) (P.final_weight T α (κ/(1+q)) n) (κ/n) q (s n) (a n))

variable [Degree.PenaltyTheory] [Costs] [Algebra.IsAlgebraic ℚ F]
  {H : ColdPrice F}



set_option maxHeartbeats 1100000 in
theorem send (v₀ : FinPlace K) (hs : S.Valid) (hc : JointCore H S) (hk : 0 < κ)
    (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.static_price Z T - P.sample_price Z T z) (g v z) ε)
    {α : D → ℝ} {c : (K →+* ℂ) → ℝ} {B : ℝ}
    (ha : P.Runs Z V κ α c B) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, c σ) + κ*(B + P.fine_budget α) := by
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)) := by
    fun_prop
  have hr : Continuous (fun ε : ℝ =>
      (𝔼 σ, c σ) + ε + κ*((B+ε/κ) + P.fine_budget α)) := by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero,zero_div,add_zero] at hl' hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨T,hp,hv,hrun⟩ := ((P.pay Z v₀ hs).and
    ((V.eventually_all.mpr (fun v hv => hg v hv ε hε)).and (ha ε hε))).exists
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  have h : Exchange.Feasible Z (P.cumulative_trial T e) (P.zero_weight T) V
      (fun σ => c σ + ε) κ (B+ε/κ) (P.fine_budget α) := by
    intro q hq
    obtain ⟨s,a,hu,ha,hd⟩ := hrun q hq
    refine ⟨P.final_weight T α (κ/(1+q)),s,a,hu,?_,hp α _ (by positivity),hd⟩
    rw [mul_add,mul_div_cancel₀ _ hk.ne']
    exact ha
  have hb' := Exchange.joint Z (P.cumulative_trial T e) (P.zero_weight T) V hs hc hk
    (fun v z => g v z - ε) (fun v h => (hb v h).sub (.const ε))
    (fun v h z => (hv v h z).lower)
    (P.vanishing_dimension T e) h
  simpa only [Mean.sub,Mean.const,Finset.expect_add_distrib,Fintype.expect_const] using hb'

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith WindowPrice Cone Gauss Finset Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
  (v₀ : FinPlace K) {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K))

def raiseBy (δ : D → ℝ) :=
  P.cost (Z.coldLab v₀) δ - P.cost (Z.coldLab v₀) 0

def chargeAt (α : D → ℝ) (c : (K →+* ℂ) → ℝ) (B : ℝ) (κ : ℝ) (δ : D → ℝ) :=
  (𝔼 σ, c σ) - raiseBy P Z v₀ δ + κ*(B + P.fine_budget α) -
    ∑ v ∈ V, v.place.weight * P.dues κ v

variable {H : ColdPrice F} [Algebra.IsAlgebraic ℚ F]

set_option maxHeartbeats 1150000 in
theorem charge_le (hs : S.Valid) (hc : JointCore H S) {α : D → ℝ}
    {c : (K →+* ℂ) → ℝ} {B : ℝ} (ha : P.Runs Z V κ α c B) (δ : D → ℝ) :
    net Z v₀ hk V P δ ≤ chargeAt P Z v₀ V α c B κ δ := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : UnivBose := univBose
  let _ : Profiles := profiles
  let _ : Degree.PenaltyTheory := Degree.penaltyTheory
  have hf : SensorFormula := fun Q => sensorFormula Q
  have h := P.send Z V v₀ hs hc hk
    (fun v z => P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v)
    (fun v _ => by
      obtain ⟨M,hm⟩ := (hf P).2 v κ 0
      exact ((Mean.Bdd.const _).sub ⟨M,fun _ => hm _⟩).add (.const _))
    (fun v _ _ he => P.cumulative_difference Z hf hs v₀ v hk he) ha
  simp only [Mean.add,Mean.sub,Mean.const,mul_add,sum_add_distrib] at h
  unfold net chargeAt raiseBy
  linarith only [h]

theorem no_dues (hd : ∀ i, (P.win i).d = 1) (κ : ℝ) (v : FinPlace K) :
    P.dues κ v = 0 := by
  simp [Mux.dues,hd]

theorem pure_le (hs : S.Valid) (hc : JointCore H S) (hd : ∀ i, (P.win i).d = 1)
    {α : D → ℝ} {c : (K →+* ℂ) → ℝ} {B : ℝ} (ha : P.Runs Z V κ α c B)
    (δ : D → ℝ) :
    net Z v₀ hk V P δ ≤ (𝔼 σ, c σ) - raiseBy P Z v₀ δ + κ*(B + P.fine_budget α) := by
  simpa only [chargeAt,no_dues P hd,mul_zero,sum_const_zero,sub_zero] using
    charge_le P Z v₀ hk V hs hc ha δ

end Goldbach.Arithmetic.Cascade
end

noncomputable section
namespace Goldbach.Arithmetic.Glass
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith WindowPrice Cone
open scoped Classical BigOperators

structure Realization (K : Type) [Field K] [NumberField K] where
  H : ColdPrice (AlgebraicClosure K)
  S : Gauss.PriceSystem (algebraMap K (AlgebraicClosure K))
  valid : S.Valid
  core : Gauss.JointCore H S
  Z : Gauss.Zoom S
  sheet : Z.WindowProtocol
  v₀ : FinPlace K

theorem realize (K : Type) [Field K] [NumberField K] : Nonempty (Realization K) := by
  let _ : Cone.Costs := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨H,S,hc,hs⟩ := Gauss.joint_existence (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  obtain ⟨v⟩ : Nonempty (FinPlace K) := by
    obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) (some ⟨2,Nat.prime_two⟩)
    · cases h
    exact ⟨v⟩
  exact ⟨H,S,hs,hc,Z,sheet Z hs,v⟩

variable {K : Type} [Field K] [NumberField K] (D : Realization K)

def Realization.actual [Profiles] : PriceSystem K := system D.Z D.v₀ D.sheet

theorem Realization.net_le {X J I : Type} [Finite X] [Nonempty X]
    [Fintype J] [Fintype I] {A : Env X} {N : ℕ} (P : Mux K A J I N)
    {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K))
    {α : I → ℝ} {c : (K →+* ℂ) → ℝ} {B : ℝ} (ha : P.Runs D.Z V κ α c B) (δ : I → ℝ) :
    Cascade.net D.Z D.v₀ hk V P δ ≤ Cascade.chargeAt P D.Z D.v₀ V α c B κ δ := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  exact Cascade.charge_le P D.Z D.v₀ hk V D.valid D.core ha δ

end Goldbach.Arithmetic.Glass
end

/-!
# 实际列的分数差与罚权半径

首边用二次主项，其余边的主项由频带下端给出。扰动的常数、
跨列比较的预留量以及共同变形变量的负分数均在取 T 前固定。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Sensor Finset Filter
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

private theorem line_above {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ T : ℝ in atTop, c ≤ a*T+b := by
  filter_upwards [eventually_ge_atTop ((c-b)/a)] with T hT
  rw [← sub_le_iff_le_add,mul_comm]
  exact (div_le_iff₀ ha).mp hT

private theorem quadratic {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    ∀ᶠ T : ℝ in atTop, d ≤ a*T^2+b*T+c := by
  filter_upwards [line_above ha b 1,eventually_ge_atTop 0,eventually_ge_atTop (d-c)]
    with T ht hT hd
  linarith only [le_mul_of_one_le_left hT ht,hd]

def shifted (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (j : Fin (N+1)) :=
  P.levels 1 T 0 i j + κ*ρ i j

theorem shifted_zero (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) :
    P.shifted T κ ρ i 0 = (P.base i).lo*T^2 + rate (P.base i) 0*T + κ*ρ i 0 := by
  rw [shifted,levels_first,floorScore,height]
  simp only [Pi.zero_apply,add_zero,one_mul]
  ring

theorem shifted_next (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (j : Fin N) :
    P.shifted T κ ρ i j.succ = (bandAt (P.base i) (j.val+1)).lo*T + κ*ρ i j.succ := by
  rw [shifted,levels_succ]
  simp

theorem high [Finite D] (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (C : ℝ) :
    ∀ᶠ T in atTop, ∀ i j, C ≤ P.shifted T κ ρ i j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  cases j using Fin.cases with
  | zero =>
    simp_rw [shifted_zero]
    exact quadratic (P.base i).pos _ _ _
  | succ j =>
    simp_rw [shifted_next]
    exact line_above (bandAt _ _).pos _ _

theorem first_gap [Finite D] (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (C : ℝ) :
    ∀ᶠ T in atTop, ∀ i k, (P.base k).lo < (P.base i).lo →
      P.shifted T κ ρ k 0 + C ≤ P.shifted T κ ρ i 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  by_cases hl : (P.base k).lo < (P.base i).lo
  · filter_upwards [quadratic (sub_pos.mpr hl) (rate (P.base i) 0 - rate (P.base k) 0)
      (κ*ρ i 0 - κ*ρ k 0) C] with T ht
    intro _
    rw [shifted_zero,shifted_zero]
    linarith only [ht]
  exact Eventually.of_forall fun _ h => False.elim (hl h)

theorem later_gap [Finite D] (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (C : ℝ) :
    ∀ᶠ T in atTop, ∀ i k (j : Fin N),
      (bandAt (P.base k) (j.val+1)).lo < (bandAt (P.base i) (j.val+1)).lo →
      P.shifted T κ ρ k j.succ + C ≤ P.shifted T κ ρ i j.succ := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
  by_cases hl : (bandAt (P.base k) (j.val+1)).lo < (bandAt (P.base i) (j.val+1)).lo
  · filter_upwards [line_above (sub_pos.mpr hl) (κ*ρ i j.succ - κ*ρ k j.succ) C] with T ht
    intro _
    rw [shifted_next,shifted_next]
    linarith only [ht]
  exact Eventually.of_forall fun _ h => False.elim (hl h)

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)
  (V : Finset (FinPlace K)) {κ q : ℝ} (hk : 0 < κ) (hq : 0 ≤ q)
  (T : ℝ) (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (α : D → ℝ)
  {n : ℕ} (hn : 0 < n)

abbrev Nodes (n : ℕ) :=
  PowerPrice.Var (P.Assign n) (fun _ : D => Fin (N+1))

def row_weight (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (n : ℕ) : P.Nodes n → ℝ :=
  PowerPrice.extend (P.Assign n) (PowerPrice.wt (P.shifted T κ ρ) n) 0

def run_params : Params K (P.Nodes n) :=
  Exchange.parameters (div_pos hk (Nat.cast_pos.mpr hn)) hq
    (fun σ => P.row_weight T κ (ρ σ) n) V (P.zero_weight T n)
    (P.final_weight T α (κ/(1+q)) n)

theorem radius_eq (σ : K →+* ℂ) :
    (P.run_params V hk hq T ρ α hn).radius σ =
      PowerPrice.extend (P.Assign n) (ρ σ) (PowerPrice.fines P.weight α n (-n)) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hq' : 0 < 1 + q := by positivity
  funext j
  cases j with
  | inl a =>
    change ((P.levels 1 T 0 a.1 a.2 + κ * ρ σ a.1 a.2)/n -
      P.levels 1 T 0 a.1 a.2/n +
      q*(P.levels 1 T 0 a.1 a.2/n - P.levels 1 T 0 a.1 a.2/n))/(κ/n) = ρ σ a.1 a.2
    field_simp
    ring
  | inr a =>
    change (0-PowerPrice.fines P.weight α n (κ/(1+q)) a.1 a.2.val +
      q*(0-PowerPrice.fines P.weight α n (κ/(1+q)) a.1 a.2.val))/(κ/n) =
      PowerPrice.fines P.weight α n (-n) a.1 a.2.val
    unfold PowerPrice.fines PowerPrice.charges
    field_simp
    ring

theorem uniform_radius [Fintype D] (σ : K →+* ℂ) (c : ℝ) :
    (P.run_params V hk hq T ρ (fun i => PowerPrice.alpha c (P.weight i)) hn).radius σ =
      PowerPrice.extend (P.Assign n) (ρ σ)
        (fun _ k => -(n:ℝ)*PowerPrice.pen (Real.exp (-2*c)) n k) := by
  rw [radius_eq]
  congr 1
  funext i k
  exact PowerPrice.uniform_fine P.weight P.weight_pos c n (-n) i k

theorem shifted_high [Finite D] (C : ℝ) :
    ∀ᶠ T in atTop, ∀ σ i a, C ≤ P.shifted T κ (ρ σ) i a := by
  exact eventually_all.mpr fun σ => P.high κ (ρ σ) C

theorem edge_order [Finite D] (M : (K →+* ℂ) → ℝ) :
    ∀ᶠ T in atTop, ∀ σ i k, (P.base k).lo < (P.base i).lo →
      ∀ n : ℕ, 0 < n →
        P.row_weight T κ (ρ σ) n (.inl ⟨k,0⟩) + κ/n*M σ ≤
          P.row_weight T κ (ρ σ) n (.inl ⟨i,0⟩) := by
  refine eventually_all.mpr fun σ => ?_
  filter_upwards [P.first_gap κ (ρ σ) (κ*M σ)] with T ht
  intro i k h n hn
  change P.shifted T κ (ρ σ) k 0/n + κ/n*M σ ≤ P.shifted T κ (ρ σ) i 0/n
  rw [div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right (ht _ _ h) (Nat.cast_nonneg _)

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBPass

section FileGBSignal
/-
SPDX-License-Identifier: Apache-2.0
The scaling and reduction steps follow SensorPart02, OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676, SHA256
ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 只有模长上界的列系数

对 d 正的整项，先分出可约化且有确定极限分数 d 的因子，其余
系数在单位球内。允许原项取零，也允许多个项抵消。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith Profile Filter
open Real (exp log)
open scoped Classical BigOperators Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  (L : ScaledModel v κ) {d : ℝ}

def below (d : ℝ) (i : L.I) := d - min (d/2) (L.b i)⁻¹

theorem below_lt (hd : 0 < d) (i : L.I) : L.below d i < d :=
  sub_lt_self _ (lt_min (half_pos hd) (inv_pos.mpr (L.b_pos i)))

theorem below_pos (hd : 0 < d) (i : L.I) : 0 < L.below d i :=
  sub_pos.mpr ((min_le_left ..).trans_lt (half_lt_self hd))

theorem below_limit (hd : 0 < d) : Tendsto (L.below d) L.u (𝓝 d) := by
  have hu : Tendsto (fun i => (L.b i)⁻¹) L.u (𝓝 0) :=
    tendsto_inv_atTop_zero.comp L.tendsto_b
  change Tendsto (fun k => d - min (d/2) (L.b k)⁻¹) L.u (𝓝 d)
  simpa only [min_eq_right (half_pos hd).le,sub_zero] using
    (tendsto_const_nhds (x := d)).sub ((tendsto_const_nhds (x := d/2)).min hu)

def coreScale (d : ℝ) (i : L.I) := (L.lab i).lab.scl (L.below d i / L.b i)

theorem core_ne (d : ℝ) (i : L.I) : L.coreScale d i ≠ 0 :=
  (L.lab i).lab.scl_ne_zero _

theorem core_av (d : ℝ) (i : L.I) :
    (L.lab i).av (L.coreScale d i) = exp (-(L.below d i / L.b i)) :=
  (L.lab i).lab.av_scl _

theorem core_integral (hd : 0 < d) (i : L.I) :
    L.coreScale d i ∈ (L.lab i).O := by
  apply (L.lab i).mem_O_of_lt
  rw [core_av,Real.exp_lt_one_iff,neg_neg_iff_pos]
  exact div_pos (L.below_pos hd i) (L.b_pos i)

theorem core_val (hd : 0 < d) :
    L.Val (fun j => L.red j (L.coreScale d j.1)) d := by
  refine ⟨L.coreScale d,.of_forall (fun i => ⟨L.core_integral hd i,L.core_ne _ _⟩),
    .of_forall (fun _ => rfl),?_⟩
  refine (L.below_limit hd).congr fun i => ?_
  rw [core_av,Real.log_exp,neg_neg,mul_div_cancel₀ _ (L.b_pos i).ne']

variable {L} {c : L.I → L.B}

def Weak (L : ScaledModel v κ) (c : L.I → L.B) (d : ℝ) : Prop :=
  ∀ᶠ i in L.u, (L.lab i).av (c i) ≤ exp (-(d/L.b i))

namespace Weak
variable (h : L.Weak c d)
include h

theorem enters (hd : 0 < d) : ∀ᶠ i in L.u, c i ∈ (L.lab i).O := by
  filter_upwards [h] with i hi
  exact (L.lab i).mem_O_of_lt (hi.trans_lt
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hd (L.b_pos i)))))

theorem reduces (hd : 0 < d) :
    ∀ᶠ j : L.ι in L.U, c j.1 ∈ (L.lab j.1).S j.2 := by
  rw [L.eventually_iff]
  filter_upwards [h.enters hd] with i hi
  exact (L.lab i).eventually_mem_S hi

theorem ratio (hd : 0 < d) :
    ∀ᶠ i in L.u, c i / L.coreScale d i ∈ (L.lab i).O := by
  filter_upwards [h] with i hi
  apply (L.lab i).mem_O_of_lt
  rw [map_div₀,div_lt_one ((L.lab i).av.pos (L.core_ne _ _)),L.core_av]
  exact hi.trans_lt (Real.exp_lt_exp.mpr
    (neg_lt_neg (div_lt_div_of_pos_right (L.below_lt hd i) (L.b_pos i))))

theorem split (hd : 0 < d) :
    ∀ᶠ j in L.U, L.red j (c j.1 / L.coreScale d j.1) * L.red j (L.coreScale d j.1) =
      L.red j (c j.1) := by
  rw [L.eventually_iff]
  filter_upwards [h.ratio hd] with i hi
  filter_upwards [(L.lab i).eventually_mem_S hi,
    (L.lab i).eventually_mem_S (L.core_integral hd i)] with k hk hl
  exact ((L.lab i).red_mul hk hl).symm.trans
    (congrArg (L.red (i,k)) (div_mul_cancel₀ _ (L.core_ne _ i)))

variable [L.WindowLaws] {W : World L.series} {p : Cut} {f g : ℝ → ℝ} {y : W.Val L.R}

theorem scale (hd : 0 < d) (hf : Radial 0 f)
    (hy : W.Has (L.view p .id 0 (fun r => max 0 (f r - d/r))) y) :
    W.Has (L.view p .id 0 f) (fun j ω => L.red j (c j.1) * y j ω) := by
  have hm : W.Has (L.view p .id 0 f) (fun j ω => L.red j (L.coreScale d j.1) * y j ω) :=
    has_view_scale hf (L.core_val hd) hy
  refine (has_view_const_mul hf (fun j => L.red j (c j.1 / L.coreScale d j.1)) hm).congr ?_
  filter_upwards [h.split hd] with j hj
  funext ω
  rw [← mul_assoc,hj]

theorem shift (hd : 0 < d) (hf : Radial 0 f) (hg : Radial 0 g)
    (hle : ∀ r, 0 < r → f r - d/r ≤ g r) (hy : W.Has (L.view p .id 0 g) y) :
    W.Has (L.view p .id 0 f) (fun j ω => L.red j (c j.1) * y j ω) := by
  refine h.scale hd hf (hy.mono (view_mono ?_ hg ?_))
  · have he : (fun r => max 0 (f r - d/r)) = Sensor.listen 0 d f := by
      funext r
      rw [Sensor.listen,zero_add]
    rw [he]
    exact Sensor.radial_listen le_rfl hd.le hf
  exact fun r hr => max_le (hg.le hr) (hle r hr)

end Weak
end OAI.NumberTheory.Beal.ScaledModel
end

noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith Profile Filter Finset
open Real (exp log)
open scoped Classical BigOperators Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {c e : L.I → L.B} {d t : ℝ}

namespace Weak

theorem mono (h : L.Weak c d) (hd : t ≤ d) : L.Weak c t := by
  filter_upwards [h] with i hi
  exact hi.trans (Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right hd (L.b_pos i).le)))

theorem add (h : L.Weak c d) (he : L.Weak e d) : L.Weak (c+e) d := by
  filter_upwards [h,he] with i hi hi'
  exact ((L.lab i).ultra _ _).trans (max_le hi hi')

theorem mul (h : L.Weak c d) (he : L.Weak e t) : L.Weak (c*e) (d+t) := by
  filter_upwards [h,he] with i hi hi'
  rw [Pi.mul_apply,map_mul,add_div,neg_add,Real.exp_add]
  exact mul_le_mul hi hi' ((L.lab i).av.nonneg _) (Real.exp_pos _).le

theorem zero (L : ScaledModel v κ) (d : ℝ) : L.Weak 0 d := by
  refine Eventually.of_forall fun k => ?_
  rw [Pi.zero_apply,map_zero]
  exact (Real.exp_pos _).le

theorem sum {I : Type} {f : I → L.I → L.B} {s : Finset I}
    (hf : ∀ i ∈ s, L.Weak (f i) d) : L.Weak (∑ i ∈ s, f i) d := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero L d
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf _ (mem_insert_of_mem hj))

theorem two (h : L.Weak c d) (he : L.Weak e t) :
    L.Weak (c+e) (min d t) :=
  (h.mono (min_le_left ..)).add (he.mono (min_le_right ..))

end Weak

variable {I : Type} [Fintype I] {W : World L.series}

def channel (c : I → L.I → L.B) (y : I → W.Val L.R) : W.Val L.R :=
  ∑ i, (fun j ω => L.red j (c i j.1) * y i j ω : W.Val L.R)

theorem channel_eq (c : I → L.I → L.B) (y : I → W.Val L.R) (j : L.ι) (ω) :
    channel c y j ω = ∑ i, L.red j (c i j.1) * y i j ω := by
  rw [channel,Finset.sum_apply,Finset.sum_apply]

theorem channel_view [L.WindowLaws]
    {p : Cut} {f : ℝ → ℝ} (hf : Radial 0 f)
    (c : I → L.I → L.B) (y : I → W.Val L.R)
    {q : I → Cut} {g : I → ℝ → ℝ} (hg : ∀ i, Radial 0 (g i))
    (hy : ∀ i, W.Has (L.view (q i) .id 0 (g i)) (y i))
    (hh : ∀ i, c i ≠ 0 → q i = p ∧ ∃ d : ℝ, 0 < d ∧ L.Weak (c i) d ∧
      ∀ r, 0 < r → f r - d/r ≤ g i r) :
    W.Has (L.view p .id 0 f) (channel c y) := by
  refine World.has_sum fun i _ => ?_
  by_cases h : c i = 0
  · suffices he : (fun j ω => L.red j (c i j.1) * y i j ω : W.Val L.R) = 0 by
      rw [he]
      exact World.has_zero
    funext j ω
    rw [h,Pi.zero_apply]
    change (L.lab j.1).red j.2 0 * _ = 0
    rw [LocalModel.red_zero,zero_mul]
  obtain ⟨he,d,hd,hw,hs⟩ := hh i h
  rw [← he]
  exact hw.shift hd hf (hg i) hs (hy i)

end OAI.NumberTheory.Beal.ScaledModel
end

/-
SPDX-License-Identifier: Apache-2.0
The page and noise statements adapt SensorPart02, OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676, SHA256
ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 在原试验中直接购买目标整页

先购买原页而后加同一个底。每个页只购买一次，不拆分联合读数。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]

def direct : Read L.series R.pageEnv :=
  Read.pi fun s => (R.pageRead S.target s).raise (S.raiseBy T s)

def paid : Read L.series R.env := R.direct.prod R.noiseBase

theorem page_identity (hl : R.live = true) (s : J) :
    R.pageRead S.target s = P.read L S.δ s := by
  unfold pageRead bare sig
  simp only [hl,ite_true]
  rfl

theorem direct_cost [Costs] [Profiles] (hl : R.live = true) :
    R.direct.cost = const L.U (P.cost L S.δ) + R.pageBill := by
  rw [direct,Read.pi_cost]
  simp only [Read.cost_raise _ (R.raise_nonneg _),
    Read.cost_tap_drift (R.raise_nonneg _),onPage,mk_const]
  simp_rw [R.page_identity hl]
  rw [Finset.sum_add_distrib,P.cost_eq]
  rfl

theorem paid_cost [Costs] [Profiles] (hl : R.live = true) :
    R.paid.cost + R.excess = outer L.u (LocalModel.U L.B) R.backing +
      const L.U (P.cost L S.δ) := by
  rw [paid,Read.prod_cost,R.direct_cost hl,R.outer_backing]
  abel

open ProbeCalculus.World

variable {W : World L.series} {x : W.Val (fun _ => J → X)}

theorem sees_direct (h : W.Sees R.direct x) :
    W.Sees R.pageBase x ∧ ∀ i j,
      (W.shift (-up (S.raiseBy T (P.page i j)))).Has
        (L.view (P.win i).cut .id 0 (S.target i j)) (R.sIn W x i j) := by
  rw [direct,sees_pi] at h
  simp only [sees_raise (R.raise_nonneg _),pageRead,sees_sup,
    sees_finset_sup,Finset.mem_univ,forall_true_left] at h
  refine ⟨R.sees_pageBase.mpr fun s => (h s).1,?_⟩
  intro i j
  have hh := ((h (P.page i j)).2.2 i).2 j
  rw [ite_eq_left rfl,sees_read (R.sig_typed i)] at hh
  exact hh.2

theorem base_le : R.base ≤ R.paid := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hp,hn⟩ := sees_prod.mp hx
  exact sees_prod.mpr ⟨(R.sees_direct hp).1,hn⟩

variable [Profiles]

theorem direct_has (hx : W.Sees R.direct x) {i : D} {j : Fin N} {f : ℝ → ℝ}
    (hf : Radial 0 f)
    (hle : ∀ r, 0 < r → f r ≤ S.target i j r + (S.port T i).level j) :
    W.Has (L.view (P.win i).cut .id 0 f) (R.sIn W x i j) := by
  have hh := (R.sees_direct hx).2 i j
  have ht : Radial 0 (S.target i j) := (Band.window_lid ..).toRadial
  let t := (S.port T i).level j
  rw [at_slot,← World.has_shift (a := up t),World.shift_shift,neg_add_cancel,World.shift_zero,
    ScaledModel.view_shift ht] at hh
  exact hh.mono (ScaledModel.view_mono₂ hf (ht.shift _)
    (le_add_of_nonneg_right ((R.ok.port i).level j)) hle)

theorem tap_has (hx : W.Sees R.pageBase x) {i : D} {j : Fin N} {f : ℝ → ℝ}
    (hf : Radial 0 f) (hle : ∀ r, 0 < r → f r ≤ (S.port T i).level j) :
    W.Has (L.view (P.win i).cut .id 0 f) (R.sIn W x i j) :=
  (World.has_tap.mpr ⟨R.typed_sIn hx i j,R.at_sIn hx i j⟩).mono
    (ScaledModel.view_le_tap hf hle)

theorem noise_has {y : W.Val R.Random} (hy : W.Sees R.noiseBase y)
    {i : D} {j : Fin (N+1)} {f : ℝ → ℝ}
    (hI : (P.win i).cut.J = (P.win i).cut.I) (hf : Radial 0 f)
    (hle : ∀ r, 0 < r → f r ≤ P.level S.h T ⟨i,j,P.core i⟩) :
    W.Has (L.view (P.win i).cut .id 0 f) (R.nIn W y ⟨i,j,P.core i⟩) := by
  have ht : W.Typed (P.win i).cut.I (R.nIn W y ⟨i,j,P.core i⟩) := by
    rw [← hI]
    exact R.typed_nIn hy _
  refine World.Has.mono ?_ (ScaledModel.view_le_tap hf hle)
  exact World.has_tap.mpr ⟨ht,R.at_nIn hy _⟩

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end

/-
SPDX-License-Identifier: Apache-2.0
The estimate of a fixed denominator uses the scale identity in
PowerPricePart01, OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
-/

/-!
# 固定代数系数的零尺度上界

先定整组多项式，再取尺度样本。清分母只损失任意小的固定分数，
故可用一个单位吸收同一组的所有系数。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open Filter Topology Finset
open Real (exp log)
open scoped Classical BigOperators

variable {B : Type} [Field B]

def Grade (p : PriceAt B) (b d : ℝ) (x : B) : Prop :=
  p.av x ≤ exp (-(d/b))

namespace Grade

variable {p : PriceAt B} {b d t : ℝ} {x y : B}

theorem zero (p : PriceAt B) (b d : ℝ) : Grade p b d 0 := by
  rw [Grade,map_zero]
  exact (Real.exp_pos _).le

theorem unit (h : p.av x ≤ 1) (b : ℝ) : Grade p b 0 x := by
  simpa only [Grade,zero_div,neg_zero,Real.exp_zero] using h

theorem bounded (h : Grade p b d x) (hb : 0 < b) (hd : 0 ≤ d) : p.av x ≤ 1 :=
  (show p.av x ≤ exp (-(d/b)) from h).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hd hb.le)))

theorem strict (h : Grade p b d x) (hb : 0 < b) (hd : 0 < d) : p.av x < 1 :=
  (show p.av x ≤ exp (-(d/b)) from h).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hd hb)))

theorem mono (h : Grade p b d x) (hb : 0 < b) (hd : t ≤ d) : Grade p b t x :=
  (show p.av x ≤ exp (-(d/b)) from h).trans (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hd hb.le)))

theorem plus (h : Grade p b d x) (k : Grade p b d y) : Grade p b d (x+y) :=
  (p.ultra x y).trans (max_le h k)

theorem times (h : Grade p b d x) (k : Grade p b t y) : Grade p b (d+t) (x*y) := by
  rw [Grade,map_mul,add_div,neg_add,Real.exp_add]
  exact mul_le_mul h k (p.av.nonneg _) (Real.exp_pos _).le

theorem right (h : Grade p b d x) (hy : p.av y ≤ 1) : Grade p b d (x*y) := by
  rw [Grade,map_mul]
  exact (mul_le_of_le_one_right (p.av.nonneg _) hy).trans h

theorem sum {I : Type} {f : I → B} {s : Finset I} (h : ∀ a ∈ s, Grade p b d (f a)) :
    Grade p b d (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero ..
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).plus (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem unscaled {A : Type} [Field A] {e : A →+* B}
    (he : ∀ x, p.av (e x) ≤ 1) (hb : 0 < b) {I : Type}
    {w : I → B} (hw : ∀ i, p.av (w i) ≤ 1) (P : MvPolynomial I A) :
    Grade p b (-1) (MvPolynomial.eval₂Hom e w P) := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    rw [MvPolynomial.eval₂Hom_C]
    exact (unit (he x) b).mono hb (by norm_num)
  | add P Q hP hQ => rw [map_add]; exact hP.plus hQ
  | mul_X P i hP =>
    rw [map_mul,MvPolynomial.eval₂Hom_X']
    exact hP.right (hw i)

end Grade

section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  (L : ScaledModel v 0) {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem divide_unit {δ : ℝ} (hδ : 0 < δ) {d : ℤ} (hd : d ≠ 0) :
    ∀ᶠ k in L.u, 1 ≤ (L.lab k).av (d:L.B) * exp (δ / L.b k) := by
  have hp : 0 < v.abv (d : K) := v.abv.pos (Int.cast_ne_zero.mpr hd)
  have ht := L.tendsto_bt.mul_const (-log (v.abv (d:K)))
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hδ)] with k hk
  rw [← map_intCast L.emb,L.av_emb]
  have hv := Real.rpow_pos_of_pos hp (L.t k)
  rw [← Real.log_le_log_iff (by norm_num : (0:ℝ) < 1) (mul_pos hv (Real.exp_pos _)),
    Real.log_one,Real.log_mul hv.ne' (Real.exp_pos _).ne',Real.log_rpow hp,Real.log_exp]
  have hu : L.b k * L.t k * -log (v.abv (d:K)) ≤ δ := hk
  have hz := (le_div_iff₀ (L.b_pos k)).mpr
    (show -(L.t k * log (v.abv (d:K))) * L.b k ≤ δ from by linarith only [hu])
  linarith only [hz]

theorem constant_grade {δ : ℝ} (hδ : 0 < δ) (e : A →+* L.B) (x : A) :
    ∀ᶠ k in L.u, Grade (L.lab k).toPriceAt (L.b k) (-δ) (e x) := by
  obtain ⟨d,hd,hi⟩ := denominator x
  filter_upwards [divide_unit L hδ hd] with k hk
  have hy := abv_le_one_of_isIntegral (L.lab k).toPriceAt.ultra (hi.map e.toIntAlgHom)
  change (L.lab k).av (e ((d:A) * x)) ≤ 1 at hy
  rw [map_mul,map_intCast,map_mul] at hy
  rw [Grade,neg_div,neg_neg]
  exact le_of_mul_le_mul_left (hy.trans hk)
    ((L.lab k).av.pos (Int.cast_ne_zero.mpr hd))

theorem polynomial_grade {δ : ℝ} (hδ : 0 < δ) (e : A →+* L.B) {I : Type}
    (P : MvPolynomial I A) :
    ∀ᶠ k in L.u, ∀ w : I → L.B, (∀ i, (L.lab k).av (w i) ≤ 1) →
      Grade (L.lab k).toPriceAt (L.b k) (-δ) (MvPolynomial.eval₂Hom e w P) := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    filter_upwards [constant_grade L hδ e x] with k hk
    intro w _
    rw [MvPolynomial.eval₂Hom_C]
    exact hk
  | add P Q hP hQ =>
    filter_upwards [hP,hQ] with k hp hq
    intro w hw
    rw [map_add]
    exact (hp w hw).plus (hq w hw)
  | mul_X P i hP =>
    filter_upwards [hP] with k hp
    intro w hw
    rw [map_mul,MvPolynomial.eval₂Hom_X']
    exact (hp w hw).right (hw i)

theorem simultaneous {δ : ℝ} (hδ : 0 < δ) (e : A →+* L.B) {I J : Type} [Finite J]
    (P : J → MvPolynomial I A) :
    ∀ᶠ k in L.u, ∀ j, ∀ w : I → L.B, (∀ i, (L.lab k).av (w i) ≤ 1) →
      Grade (L.lab k).toPriceAt (L.b k) (-δ) (MvPolynomial.eval₂Hom e w (P j)) :=
  eventually_all.mpr fun j => polynomial_grade L hδ e (P j)

end
end OAI.NumberTheory.Beal.Gauss
end

/-
SPDX-License-Identifier: Apache-2.0
Residue identities and the reductions of the seed values adapt
SensorPart02, OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
SHA256 ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 有限样本逐项约化

所有本地修正共用一个精确分数。先除以该分数的标量，
余下的严格单位球元素和原标量都独立地进入局部环。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Filter Finset
open Real (exp)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  (L : ScaledModel v κ)

def Match (k : L.ι) (x : L.B) (y : L.R k) : Prop :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y

namespace Match
variable {L} {k : L.ι} {a b : L.B} {x y : L.R k}

theorem add (ha : L.Match k a x) (hb : L.Match k b y) :
    L.Match k (a+b) (x+y) :=
  ⟨add_mem ha.1 hb.1,((L.lab k.1).red_add ha.1 hb.1).trans (congrArg₂ _ ha.2 hb.2)⟩

theorem mul (ha : L.Match k a x) (hb : L.Match k b y) :
    L.Match k (a*b) (x*y) :=
  ⟨mul_mem ha.1 hb.1,((L.lab k.1).red_mul ha.1 hb.1).trans (congrArg₂ _ ha.2 hb.2)⟩

theorem all {I : Type} {s : Finset I} {f : I → L.B} {g : I → L.R k}
    (h : ∀ i, L.Match k (f i) (g i)) :
    L.Match k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨zero_mem _,(L.lab k.1).red_zero _⟩
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem of_mem (ha : a ∈ (L.lab k.1).S k.2) : L.Match k a (L.red k a) := ⟨ha,rfl⟩

end Match

def chip (d : ℝ) (k : L.I) := (L.lab k).lab.scl (d/L.b k)

theorem chip_ne (d : ℝ) (k : L.I) : L.chip d k ≠ 0 :=
  (L.lab k).lab.scl_ne_zero _

theorem chip_av (d : ℝ) (k : L.I) : (L.lab k).av (L.chip d k) = exp (-(d/L.b k)) :=
  (L.lab k).lab.av_scl _

theorem chip_weak (d : ℝ) : L.Weak (L.chip d) d :=
  Eventually.of_forall fun k => (L.chip_av d k).le

theorem chip_remainder {d : ℝ} {k : L.I} {a : L.B}
    (ha : Grade (L.lab k).toPriceAt (L.b k) (d+1) a) :
    a / L.chip d k ∈ (L.lab k).O := by
  apply (L.lab k).mem_O_of_lt
  rw [map_div₀,div_lt_one ((L.lab k).av.pos (L.chip_ne _ _)),chip_av]
  change (L.lab k).av a ≤ exp (-((d+1)/L.b k)) at ha
  exact ha.trans_lt (Real.exp_lt_exp.mpr
    (neg_lt_neg (div_lt_div_of_pos_right (lt_add_one d) (L.b_pos _))))

theorem split_chip {d : ℝ} (hd : 0 < d)
    {X : L.I → Type} [∀ i, Finite (X i)] (f : ∀ i, X i → L.B)
    (hf : ∀ᶠ i in L.u, ∀ x, Grade (L.lab i).toPriceAt (L.b i) (d+1) (f i x)) :
    ∀ᶠ k : L.ι in L.U, ∀ x, L.Match k (f k.1 x)
      (L.red k (L.chip d k.1) * L.red k (f k.1 x / L.chip d k.1)) := by
  rw [L.eventually_iff]
  filter_upwards [hf,(L.chip_weak d).enters hd] with i hi hc
  refine eventually_all.mpr fun x => ?_
  filter_upwards [(L.lab i).eventually_mem_S hc,
    (L.lab i).eventually_mem_S (L.chip_remainder (hi x))] with j h₁ h₂
  have he := (Match.of_mem (L := L) (k := (i,j)) h₁).mul (Match.of_mem (L := L) (k := (i,j)) h₂)
  rwa [mul_div_cancel₀ _ (L.chip_ne d i)] at he

theorem seed_mem {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (a : F →+* L.B) (b : L.I → ℝ) :
    ∀ᶠ k : L.ι in L.U, ∀ x : Seed (b k.1),
      L.Match k (a (Seed.value F x)) (L.red k (a (Seed.value F x))) := by
  rw [L.eventually_iff]
  refine Eventually.of_forall fun i => ?_
  dsimp only
  refine eventually_all.mpr fun x => ?_
  exact ((L.lab i).eventually_mem_S ((L.lab i).mem_O_of_isIntegral
    ((Seed.value_integral F x).map a.toIntAlgHom))).mono fun _ h => ⟨h,rfl⟩

end OAI.NumberTheory.Beal.ScaledModel
end
end FileGBSignal

section FileGBRidge
/-
SPDX-License-Identifier: Apache-2.0
The elementary quadratic estimate in eventually_head and the dominated
convergence argument in vanishing are adapted from
OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SensorPart02 SHA256 ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 按前缀比较原曲线与逐边费用

把已有深度和额外供应分开。每次从已有深度出发，抵扣本边已有的
读数。除最后一个有正增量的指标外，前缀只须承担负部的统一误差。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge
open WindowPrice.Mux Finset
open scoped Classical BigOperators

variable {N : ℕ} (c : Curve N) (P B : Fin (N+1) → ℝ) (r : ℝ)

def top (j : Fin (N+1)) := c.H - (c.Q + c.slope j)/r - P j

def edge := increments (top c P r)

def tax (j : Fin (N+1)) := max 0 (edge c P r j - (B j - P j))

def spend := ∑ j, tax c P B r j

theorem first : tax c P B r 0 = max 0 (c.H - (c.Q+c.slope 0)/r - B 0) := by
  rw [tax,edge,increments,Fin.cases_zero,top]
  congr 1
  ring

theorem next (j : Fin N) :
    tax c P B r j.succ =
      max 0 (P j.castSucc - (c.slope j.succ-c.slope j.castSucc)/r - B j.succ) := by
  rw [tax,edge,increments,Fin.cases_succ,top,top]
  congr 1
  ring

theorem balance (j : Fin (N+1)) :
    ∑ k ∈ Iic j, edge c P r k ≤ c.resid r + (c.level j - P j) := by
  rw [edge,prefix_total,top,Curve.resid]
  have hl := c.cap_le_line r j
  rw [Curve.line] at hl
  have hh := le_max_right (0:ℝ) (c.H-c.Q/r)
  rw [Curve.full,add_div]
  linarith only [hh,hl]

theorem paid (hp : ∀ i, P i ≤ B i) (i : Fin (N+1)) :
    tax c P B r i ≤ max 0 (edge c P r i) :=
  max_le_max le_rfl (sub_le_self _ (sub_nonneg.mpr (hp i)))

theorem quiet (hp : ∀ i, P i ≤ B i) {i : Fin (N+1)} (hi : edge c P r i ≤ 0) :
    tax c P B r i = 0 :=
  le_antisymm ((paid c P B r hp i).trans (max_le le_rfl hi)) (le_max_left ..)

theorem none (hp : ∀ i, P i ≤ B i) (ha : ∀ i, edge c P r i ≤ 0) :
    spend c P B r ≤ c.resid r := by
  rw [spend,sum_eq_zero (fun i _ => quiet c P B r hp (ha i))]
  exact sub_nonneg.mpr (c.cap_le_full r)

theorem upto (hp : ∀ i, P i ≤ B i) (j : Fin (N+1))
    (ht : ∀ i, j < i → edge c P r i ≤ 0) :
    spend c P B r = ∑ i ∈ Iic j, tax c P B r i :=
  (Finset.sum_subset (subset_univ _) (fun i _ hi =>
    quiet c P B r hp (ht i (lt_of_not_ge (fun h => hi (mem_Iic.mpr h)))))).symm

theorem exact_le (hp : ∀ i, P i ≤ B i) (j : Fin (N+1))
    (hl : ∀ i, i < j → 0 ≤ edge c P r i)
    (hs : c.level j ≤ B j) (hj : c.level j - P j ≤ edge c P r j)
    (ht : ∀ i, j < i → edge c P r i ≤ 0) :
    spend c P B r ≤ c.resid r := by
  have hj' : j ∈ Iic j := mem_Iic.mpr le_rfl
  rw [upto c P B r hp j ht,← sum_erase_add _ _ hj']
  have hsum : ∑ i ∈ (Iic j).erase j, tax c P B r i ≤
      ∑ i ∈ (Iic j).erase j, edge c P r i := by
    refine sum_le_sum fun i hi => ?_
    have h := hl i (lt_of_le_of_ne (mem_Iic.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1)
    exact (paid c P B r hp i).trans_eq (max_eq_right h)
  have hz : tax c P B r j ≤ edge c P r j - (c.level j - P j) :=
    max_le (sub_nonneg.mpr hj) (sub_le_sub_left (sub_le_sub_right hs _) _)
  have hb := balance c P r j
  rw [← sum_erase_add _ _ hj'] at hb
  linarith only [hsum,hz,hb]

theorem coarse {K : ℝ} (hK : 0 ≤ K) (hp : ∀ i, P i ≤ B i)
    (hs : ∀ i, c.level i - P i ≤ K)
    (hl : ∀ i j, i < j → 0 < edge c P r j → -K ≤ edge c P r i) :
    spend c P B r ≤ c.resid r + (N+2:ℝ)*K := by
  let s := univ.filter (fun j => 0 < edge c P r j)
  by_cases he : s.Nonempty
  · let j := s.max' he
    have hj : 0 < edge c P r j := (mem_filter.mp (s.max'_mem he)).2
    have ht (i) (hi : j < i) : edge c P r i ≤ 0 := by
      by_contra! hi'
      exact hi.not_ge (s.le_max' _ (mem_filter.mpr ⟨mem_univ _,hi'⟩))
    rw [upto c P B r hp j ht]
    have hi (i) (h : i ∈ Iic j) : tax c P B r i ≤ edge c P r i + K := by
      have h₁ : -K ≤ edge c P r i := by
        rcases (mem_Iic.mp h).eq_or_lt with rfl|h₁
        · exact (neg_nonpos.mpr hK).trans hj.le
        exact hl _ _ h₁ hj
      exact (paid c P B r hp i).trans (max_le (by linarith only [h₁]) (le_add_of_nonneg_right hK))
    have hu := (Finset.card_le_univ (Iic j))
    rw [Fintype.card_fin] at hu
    have hv : ((Iic j).card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hu
    have hw := sum_le_sum hi
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hw
    linarith only [hw,balance c P r j,hs j,mul_le_mul_of_nonneg_right hv hK]
  refine (none c P B r hp ?_).trans (le_add_of_nonneg_right (by positivity))
  exact fun i => le_of_not_gt fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

end OAI.NumberTheory.Beal.Sensor.Ridge
end

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge
open WindowPrice.Mux Filter Finset
open scoped Classical BigOperators

variable {N : ℕ} (z : Trajectory N) (γ P : Fin (N+1) → ℝ) (T r : ℝ)

def offset (j : Fin (N+1)) :=
  P j - (z.off - j.val) * (z.h*T) + γ j / r

theorem head_eq :
    edge (z.curve γ T) P r 0 =
      (1-z.B.lo/r)*(z.h*T^2) - (z.off+rate z.B 0/r)*(z.h*T) - offset z γ P T r 0 := by
  rw [edge,increments,Fin.cases_zero,top,offset]
  simp only [Trajectory.curve,Fin.val_zero,Nat.cast_zero]
  ring

theorem tail_eq (j : Fin N) :
    edge (z.curve γ T) P r j.succ =
      (1-(bandAt z.B j.succ.val).lo/r)*(z.h*T) +
        offset z γ P T r j.castSucc - offset z γ P T r j.succ := by
  rw [edge,increments,Fin.cases_succ,top,top,offset,offset]
  simp only [Trajectory.curve,Fin.val_succ,Fin.val_castSucc,lo_succ,rate_succ,
    Nat.cast_add,Nat.cast_one]
  ring

variable {z γ P T r} {K : ℝ}

structure Control (z : Trajectory N) (γ P : Fin (N+1) → ℝ) (T r K : ℝ) : Prop where
  bound : ∀ j, |offset z γ P T r j| ≤ K
  gap : ∀ j, (z.curve γ T).level j - P j ≤ K

namespace Control
variable (F : Control z γ P T r K)
include F

theorem tail (j : Fin N) :
    |edge (z.curve γ T) P r j.succ -
      (1-(bandAt z.B j.succ.val).lo/r)*(z.h*T)| ≤ 2*K := by
  rw [tail_eq,show ∀ a b c : ℝ, a+b-c-a = b-c from fun _ _ _ => by ring]
  exact (abs_sub _ _).trans ((add_le_add (F.bound j.castSucc) (F.bound j.succ)).trans_eq
    (two_mul _).symm)

theorem early (hT : 0 ≤ T) (hr : 0 < r) (i j : Fin N) (hij : i.succ ≤ j.succ)
    (hj : 0 < edge (z.curve γ T) P r j.succ) :
    -(4*K) ≤ edge (z.curve γ T) P r i.succ := by
  have h₁ := lo_mono z.B (show i.succ.val ≤ j.succ.val from hij)
  have h₂ := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_right h₁ hr.le) 1) (mul_nonneg z.pos.le hT)
  linarith only [h₂,(abs_le.mp (F.tail i)).1,(abs_le.mp (F.tail j)).2,hj]

theorem head {c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hr : c ≤ r)
    (hm : (z.off+rate z.B 0/c)*(z.h*T)+2*K ≤ (1-z.B.lo/c)*(z.h*T^2)) :
    K ≤ edge (z.curve γ T) P r 0 := by
  rw [head_eq]
  have h₁ := mul_le_mul_of_nonneg_right (add_le_add (le_refl z.off)
    (div_le_div_of_nonneg_left (rate_pos z.B 0).le hc hr)) (mul_nonneg z.pos.le hT)
  have h₂ := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_left z.B.pos.le hc hr) 1)
    (mul_nonneg z.pos.le (sq_nonneg T))
  linarith only [h₁,h₂,hm,(abs_le.mp (F.bound 0)).2]

theorem shut {c : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hc : r ≤ c)
    (hm : 2*K ≤ (z.B.hi/c-1)*(z.h*T)) (j : Fin N) :
    edge (z.curve γ T) P r j.succ ≤ 0 := by
  have hl : z.B.hi ≤ (bandAt z.B j.succ.val).lo := by
    have hu := lo_mono z.B (show 0+1 ≤ j.succ.val by simp)
    simpa only [lo_succ,bandAt_zero] using hu
  have hd := div_le_div₀ (bandAt z.B _).pos.le hl hr hc
  have hm' := mul_le_mul_of_nonneg_right hd (mul_nonneg z.pos.le hT)
  linarith only [hm,hm',(abs_le.mp (F.tail j)).2]

end Control

end OAI.NumberTheory.Beal.Sensor.Ridge
end

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge
open Filter
open scoped Classical BigOperators

variable {N : ℕ} (z : Trajectory N) {γ : Fin (N+1) → ℝ} {K r T c : ℝ}

theorem eventually_head (hc : z.B.lo < c) (K : ℝ) :
    ∀ᶠ T in atTop, (z.off+rate z.B 0/c)*(z.h*T)+2*K ≤ (1-z.B.lo/c)*(z.h*T^2) := by
  have hp : 0 < 1-z.B.lo/c := sub_pos.mpr ((div_lt_one (z.B.pos.trans hc)).mpr hc)
  filter_upwards [z.eventually_step one_pos (max (2*K) 0),
    (tendsto_id.const_mul_atTop hp).eventually
      (eventually_ge_atTop ((z.off+rate z.B 0/c)+1))] with T h h'
  change z.off + rate z.B 0/c + 1 ≤ (1-z.B.lo/c) * T at h'
  rw [one_mul,max_le_iff] at h
  linarith only [h.1,mul_le_mul_of_nonneg_right h' h.2]

theorem eventually_coarse (γ : Fin (N+1) → ℝ) (hK : 0 ≤ K) :
    ∀ᶠ T in atTop, ∀ (P B : Fin (N+1) → ℝ) (r : ℝ), 0 < r →
      Control z γ P T r K → (∀ i, P i ≤ B i) →
      spend (z.curve γ T) P B r ≤ (z.curve γ T).resid r + (N+2:ℝ)*(4*K) := by
  obtain ⟨c,hc,hc'⟩ := exists_between z.B.lt
  have hc₀ := z.B.pos.trans hc
  filter_upwards [eventually_ge_atTop 0,eventually_head z hc K,
    z.eventually_step (sub_pos.mpr ((one_lt_div hc₀).mpr hc')) (2*K)] with T hT hu hv
  intro P B r hr F hp
  refine coarse _ _ _ _ (by positivity) hp (fun i => (F.gap i).trans
    (le_mul_of_one_le_left hK (by norm_num))) ?_
  intro i j hij hj
  cases j using Fin.cases with
  | zero => exact False.elim ((Nat.not_lt_zero i.val) hij)
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      have hm : c < r := lt_of_not_ge (fun hx => hj.not_ge (F.shut hT hr hx hv j))
      exact (show -(4*K) ≤ K by linarith only [hK]).trans (F.head hT hc₀ hm.le hu)
    | succ i => exact F.early hT hr i j hij.le hj

end OAI.NumberTheory.Beal.Sensor.Ridge
end

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge
open Filter MeasureTheory Profile
open scoped Classical BigOperators

variable {N : ℕ} (z : Trajectory N) (γ : Fin (N+1) → ℝ) {K r : ℝ}

theorem eventually_above (j : Fin (N+1)) (hl : (bandAt z.B j.val).lo < r) (K : ℝ) :
    ∀ᶠ T in atTop, ∀ P, Control z γ P T r K → K ≤ edge (z.curve γ T) P r j := by
  have hr := (bandAt z.B j.val).pos.trans hl
  cases j using Fin.cases with
  | zero =>
    have hz : z.B.lo < r := by simpa using hl
    filter_upwards [eventually_ge_atTop 0,eventually_head z hz K] with T hT ht
    exact fun _ F => F.head hT hr le_rfl ht
  | succ j =>
    filter_upwards [z.eventually_step (sub_pos.mpr ((div_lt_one hr).mpr hl)) (3*K)] with T ht
    intro P F
    linarith only [ht,(abs_le.mp (F.tail j)).1]

theorem eventually_below (j : Fin (N+1)) (hr : 0 < r) (hl : r < (bandAt z.B j.val).lo)
    (K : ℝ) :
    ∀ᶠ T in atTop, ∀ P, Control z γ P T r K → 0 ≤ P 0 →
      edge (z.curve γ T) P r j ≤ 0 := by
  cases j using Fin.cases with
  | zero =>
    have hz : r < z.B.lo := by simpa using hl
    filter_upwards [z.eventually_curve γ] with T hc
    intro P _ h₀
    have hh := le_max_right (0:ℝ) ((z.curve γ T).H-(z.curve γ T).Q/r)
    rw [← Curve.full,z.full_zero γ T hr hz.le] at hh
    rw [edge,WindowPrice.Mux.increments,Fin.cases_zero,top,add_div]
    linarith only [hh,h₀,div_nonneg (hc.slope 0) hr.le]
  | succ j =>
    filter_upwards [z.eventually_step (sub_pos.mpr ((one_lt_div hr).mpr hl)) (2*K)] with T ht
    intro P F _
    linarith only [ht,(abs_le.mp (F.tail j)).2]

theorem ae_exact (hK : 0 ≤ K) :
    ∀ᵐ r ∂logHaar, ∀ᶠ T in atTop, ∀ (P B : Fin (N+1) → ℝ),
      Control z γ P T r K → 0 ≤ P 0 → (∀ i, P i ≤ B i) →
      (∀ j, Winner z.B j r → (z.curve γ T).level j ≤ B j) →
      spend (z.curve γ T) P B r ≤ (z.curve γ T).resid r := by
  have hn : ∀ᵐ r ∂logHaar, ∀ j : Fin (N+1), r ≠ (bandAt z.B j.val).lo :=
    ae_all_iff.mpr fun _ => by simp [ae_iff]
  filter_upwards [logHaar_ae_pos,ae_winner z.B N,hn] with r hr he hb
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr fun h =>
      eventually_above z γ j (r := r) h K),
    eventually_all.mpr (fun j => eventually_all.mpr fun h =>
      eventually_below z γ j hr h K)] with T hu hd
  intro P B F h₀ hp hs
  rcases he with he|⟨j,hj⟩
  · exact none _ _ _ _ hp fun i => hd i (he.trans_le (lo_base ..)) P F h₀
  have ha (i : Fin (N+1)) (hi : i ≤ j) : K ≤ edge (z.curve γ T) P r i := by
    have h : (bandAt z.B i.val).lo ≤ r :=
      (lo_mono z.B (show i.val ≤ j.val from hi)).trans (mem_region.mp hj.mem).1
    exact hu i (lt_of_le_of_ne h (hb i).symm) P F
  refine exact_le _ _ _ _ hp j (fun i hi => hK.trans (ha i hi.le))
    (hs _ hj) ((F.gap j).trans (ha j le_rfl)) ?_
  intro i hi
  have ht := (mem_region.mp hj.mem).2 (ne_of_lt (hi.trans_le (Fin.le_last _)))
  rw [← lo_succ] at ht
  exact hd i (ht.trans_le (lo_mono z.B (show j.val + 1 ≤ i.val from hi))) P F h₀

def far (z : Trajectory N) := 2*(bandAt z.B N).lo

theorem far_pos : 0 < far z := mul_pos two_pos (bandAt _ _).pos

theorem far_gt : z.B.lo < far z := by
  have h := lo_base z.B N
  unfold far
  linarith only [h,z.B.pos]

theorem eventually_far (hK : 0 ≤ K) :
    ∀ᶠ T in atTop, ∀ (P B : Fin (N+1) → ℝ) (r : ℝ), far z ≤ r →
      Control z γ P T r K → (∀ i, P i ≤ B i) →
      (z.curve γ T).level (Fin.last N) ≤ B (Fin.last N) →
      spend (z.curve γ T) P B r ≤ (z.curve γ T).resid r := by
  filter_upwards [eventually_ge_atTop 0,eventually_head z (far_gt z) K,
    z.eventually_step (by norm_num : (0:ℝ) < 1/2) (3*K)] with T hT ht hu
  intro P B r hr F hp hs
  have ha (i : Fin (N+1)) : K ≤ edge (z.curve γ T) P r i := by
    cases i using Fin.cases with
    | zero => exact F.head hT (far_pos z) hr ht
    | succ j =>
      have hn : (bandAt z.B j.succ.val).lo ≤ (bandAt z.B N).lo :=
        lo_mono z.B (show j.succ.val ≤ N from j.isLt)
      have he : (bandAt z.B j.succ.val).lo/r ≤ 1/2 := by
        apply (div_le_iff₀ ((far_pos z).trans_le hr)).mpr
        unfold far at hr
        linarith only [hr,hn]
      have hh := mul_le_mul_of_nonneg_right he (mul_nonneg z.pos.le hT)
      linarith only [hh,hu,(abs_le.mp (F.tail j)).1]
  exact exact_le _ _ _ _ hp (Fin.last N) (fun i _ => hK.trans (ha i)) hs
    ((F.gap _).trans (ha _)) (fun i hi => False.elim (hi.not_ge (Fin.le_last _)))

end OAI.NumberTheory.Beal.Sensor.Ridge
end

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge
open Filter MeasureTheory Profile Set Finset
open scoped Classical BigOperators Topology
variable {N : ℕ} {z : Trajectory N}

structure Ladder (z : Trajectory N) where
  l : ℝ
  pos : 0 < l
  low : l ≤ z.B.lo
  large : (N:ℝ) < z.off
  F : ℝ
  R : ℝ
  rank : Fin (N+1) → ℝ
  good : ∀ j, 0 ≤ rank j
  room : ∀ j, rank j / l ≤ F + z.top j

namespace Ladder

theorem build (high : (N:ℝ) < z.off)
    {l : ℝ} (hl : 0 < l) (hle : l ≤ z.B.lo) (R : ℝ)
    {a : Fin (N+1) → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∃ D : Ladder z, D.l = l ∧ D.R = R ∧ D.rank = a := by
  obtain ⟨k,hk⟩ := Finite.exists_max (fun j => a j / l - z.top j)
  exact ⟨⟨l,hl,hle,high,a k / l - z.top k,R,a,ha,
    fun j => sub_le_iff_le_add.mp (hk j)⟩,rfl,rfl,rfl⟩

variable (D : Ladder z) (γ : Fin (N+1) → ℝ) (T r : ℝ)

def depth (z : Trajectory N) (T : ℝ) (j : Fin (N+1)) := (z.off - j.val)*(z.h*T)

def base (j : Fin (N+1)) :=
  if D.l ≤ r then depth z T j - D.F + D.rank j / r else 0

def extra : Fin (N+1) → ℝ :=
  Fin.lastCases ((z.curve γ T).level (Fin.last N)) (fun j =>
    min ((z.curve γ T).level j.castSucc)
      (depth z T j.succ - D.F +
        ((z.curve γ T).slope j.succ - (z.curve γ T).slope j.castSucc - D.R)/r))

def give (j : Fin (N+1)) :=
  if r ∈ region z.B j then max (D.base T r j) (D.extra γ T r j) else D.base T r j

def bill := spend (z.curve γ T) (D.base T r) (D.give γ T r) r

def loss := max 0 (D.bill γ T r - (z.curve γ T).resid r)

theorem have_base (j : Fin (N+1)) : D.base T r j ≤ D.give γ T r j := by
  unfold give
  split
  · exact le_max_left ..
  exact le_rfl

theorem extra_le (j : Fin (N+1)) :
    D.extra γ T r j ≤ (z.curve γ T).level j := by
  cases j using Fin.lastCases with
  | last => simp [extra]
  | cast j => simpa only [extra,Fin.lastCases_castSucc] using
      (min_le_left ((z.curve γ T).level j.castSucc) (depth z T j.succ - D.F +
        ((z.curve γ T).slope j.succ - (z.curve γ T).slope j.castSucc - D.R)/r))

theorem have_extra {r : ℝ} {j : Fin (N+1)} (hj : r ∈ region z.B j) :
    D.extra γ T r j ≤ D.give γ T r j := by
  rw [give,if_pos hj]
  exact le_max_right ..

theorem below {r : ℝ} (hr : r < D.l) (j : Fin (N+1)) :
    D.base T r j = 0 ∧ D.give γ T r j = 0 := by
  have hm : r ∉ region z.B j := fun h => hr.not_ge (D.low.trans (region_subset _ _ h))
  simp only [give,hm,ite_false,base,hr.not_ge,true_and]

theorem main_base {r : ℝ} (hr : D.l ≤ r) (j : Fin (N+1)) :
    D.base T r j ≤ (z.curve γ T).level j := by
  have ht := (div_le_div_of_nonneg_left (D.good j) D.pos hr).trans (D.room j)
  rw [base,if_pos hr]
  change depth z T j - D.F + _ ≤ depth z T j + z.top j
  linarith only [ht]

theorem cap {r : ℝ} (hr : D.l ≤ r) (j : Fin (N+1)) :
    D.give γ T r j ≤ (z.curve γ T).level j := by
  unfold give
  split
  · exact max_le (D.main_base γ T hr j) (D.extra_le γ T r j)
  exact D.main_base γ T hr j

theorem control :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T r, D.l ≤ r → Control z γ (D.base T r) T r K := by
  let f := fun j => max (|D.rank j + γ j|/D.l + |D.F|) (|z.top j| + |D.F|)
  obtain ⟨k,hk⟩ := Finite.exists_max f
  refine ⟨f k,?_,fun T r hr => ⟨?_,?_⟩⟩
  · exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_max_right ..)
  · intro j
    have he : offset z γ (D.base T r) T r j = (D.rank j + γ j)/r - D.F := by
      rw [offset,base,if_pos hr,depth]
      ring
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add ?_ le_rfl).trans ((le_max_left ..).trans (hk j)))
    rw [abs_div,abs_of_pos (D.pos.trans_le hr)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) D.pos hr
  · intro j
    refine le_trans ?_ ((le_max_right ..).trans (hk j))
    rw [base,if_pos hr]
    change depth z T j + z.top j - (depth z T j - D.F + D.rank j/r) ≤ |z.top j| + |D.F|
    linarith only [le_abs_self (z.top j),le_abs_self D.F,div_nonneg (D.good j) (D.pos.le.trans hr)]

theorem ready : ∀ᶠ T in atTop, ∀ j, D.F ≤ depth z T j := by
  refine eventually_all.mpr fun j => ?_
  exact z.eventually_step (sub_pos.mpr ((Nat.cast_le.mpr (show j.val ≤ N from Fin.le_last j)).trans_lt D.large)) D.F

theorem value_nonneg (ht : ∀ j, D.F ≤ depth z T j) (j : Fin (N+1)) :
    0 ≤ D.base T r j := by
  rw [base]
  split
  · rename_i hr
    exact add_nonneg (sub_nonneg.mpr (ht j)) (div_nonneg (D.good j) (D.pos.le.trans hr))
  exact le_rfl

theorem measurable_base (j : Fin (N+1)) : Measurable (fun r => D.base T r j) :=
  Measurable.ite measurableSet_Ici (measurable_const.add (measurable_const.div measurable_id'))
    measurable_const

theorem measurable_give (j : Fin (N+1)) : Measurable (fun r => D.give γ T r j) := by
  have hm : Measurable (fun r => D.extra γ T r j) := by
    cases j using Fin.lastCases with
    | last => simp only [extra,Fin.lastCases_last]; exact measurable_const
    | cast j =>
      simp only [extra,Fin.lastCases_castSucc]
      exact measurable_const.min (measurable_const.add (measurable_const.div measurable_id'))
  exact Measurable.ite (measurableSet_region z.B j) ((D.measurable_base T j).max hm)
    (D.measurable_base T j)

theorem measurable_loss : Measurable (D.loss γ T) := by
  have hm : Measurable (D.bill γ T) := by
    unfold bill spend
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    cases j using Fin.cases with
    | zero =>
      simp_rw [first]
      exact measurable_const.max ((measurable_const.sub (measurable_const.div measurable_id')).sub
        (D.measurable_give γ T 0))
    | succ j =>
      simp_rw [next]
      exact measurable_const.max (((D.measurable_base T j.castSucc).sub
        (measurable_const.div measurable_id')).sub (D.measurable_give γ T j.succ))
  exact measurable_const.max (hm.sub (z.curve γ T).measurable_resid)

end Ladder
end OAI.NumberTheory.Beal.Sensor.Ridge
end

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
open Filter MeasureTheory Profile Set Finset
open scoped Classical BigOperators Topology
variable {N : ℕ} {z : Trajectory N} (D : Ladder z) (γ : Fin (N+1) → ℝ)

theorem radial :
    ∀ᶠ T in atTop, ∀ j,
      Radial 0 (fun r => D.base T r j) ∧ Radial 0 (fun r => D.give γ T r j) := by
  filter_upwards [D.ready,z.eventually_curve γ] with T he hc
  intro j
  have hg : Radial 0 (fun r => D.give γ T r j) := by
    refine ⟨D.measurable_give γ T j,
      fun r _ => (D.value_nonneg T r he j).trans (D.have_base γ T r j),
      ⟨(z.curve γ T).level j,?_⟩,?_⟩
    · intro r _
      rcases lt_or_ge r D.l with hr|hr
      · rw [(D.below γ T hr j).2]
        exact hc.level _
      exact D.cap γ T hr j
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds D.pos)] with r hr
      exact (D.below γ T hr j).2
  exact ⟨hg.of_le (D.measurable_base T j) (fun r _ => D.value_nonneg T r he j)
    (fun r _ => D.have_base γ T r j),hg⟩

theorem increment (z : Trajectory N) (γ : Fin (N+1) → ℝ) (T : ℝ) (j : Fin N) :
    (z.curve γ T).slope j.succ - (z.curve γ T).slope j.castSucc =
      (bandAt z.B j.val).hi*(z.h*T) + (γ j.succ - γ j.castSucc) := by
  simp only [Trajectory.curve,Fin.val_succ,Fin.val_castSucc,rate_succ]
  ring

theorem slope (z : Trajectory N) (γ : Fin (N+1) → ℝ) :
    ∀ᶠ T in atTop, ∀ j : Fin N, (z.curve γ T).slope j.castSucc ≤ (z.curve γ T).slope j.succ := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [z.eventually_step (bandAt z.B j.val).hi_pos
    (γ j.castSucc - γ j.succ)] with T ht
  linarith only [increment z γ T j,ht]

theorem initial :
    ∀ᶠ T in atTop, ∀ r, 0 < r → r < D.l → D.bill γ T r = 0 := by
  filter_upwards [z.eventually_curve γ,slope z γ] with T hc ht
  intro r hr hr'
  unfold bill spend
  refine sum_eq_zero fun j _ => ?_
  cases j using Fin.cases with
  | zero =>
    rw [first,(D.below γ T hr' 0).2,sub_zero,max_eq_left_iff,add_div]
    have hh := le_max_right (0:ℝ) ((z.curve γ T).H - (z.curve γ T).Q/r)
    rw [← Curve.full,z.full_zero γ T hr (hr'.le.trans D.low)] at hh
    linarith only [hh,div_nonneg (hc.slope 0) hr.le]
  | succ j =>
    rw [next,(D.below γ T hr' _).1,(D.below γ T hr' _).2,sub_zero,max_eq_left_iff]
    exact sub_nonpos.mpr (div_nonneg (sub_nonneg.mpr (ht j)) hr.le)

theorem tail {r : ℝ} (hr : far z ≤ r) (T : ℝ) :
    (z.curve γ T).level (Fin.last N) ≤ D.give γ T r (Fin.last N) := by
  have hm : r ∈ region z.B (Fin.last N) := by
    rw [mem_region,Fin.val_last]
    refine ⟨?_,fun hn => False.elim (hn rfl)⟩
    unfold far at hr
    linarith only [hr,(bandAt z.B N).pos]
  simpa only [extra,Fin.lastCases_last] using D.have_extra γ T hm

theorem supply {r : ℝ} (j : Fin (N+1)) (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, (z.curve γ T).level j ≤ D.give γ T r j := by
  cases j using Fin.lastCases with
  | last =>
    exact Eventually.of_forall fun T => by
      simpa only [extra,Fin.lastCases_last] using D.have_extra γ T hj.mem
  | cast j =>
    have hr := z.B.pos.trans hj.gt
    have hu : r < (bandAt z.B j.val).hi := (mem_region.mp hj.mem).2 (Fin.castSucc_ne_last j)
    filter_upwards [z.eventually_step (sub_pos.mpr ((one_lt_div hr).mpr hu))
      (z.top j.castSucc + D.F - (γ j.succ - γ j.castSucc - D.R)/r)] with T ht
    refine le_trans ?_ (D.have_extra γ T hj.mem)
    rw [extra,Fin.lastCases_castSucc,increment]
    refine le_min le_rfl ?_
    simp only [Trajectory.curve,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,depth]
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]

theorem ae_zero :
    ∀ᵐ r ∂logHaar, ∀ᶠ T in atTop, D.loss γ T r = 0 := by
  obtain ⟨K,hK,hf⟩ := D.control γ
  filter_upwards [logHaar_ae_pos,ae_exact z γ hK] with r hr he
  rcases lt_or_ge r D.l with hl|hl
  · filter_upwards [D.initial γ] with T hT
    rw [loss,hT r hr hl,max_eq_left_iff]
    exact sub_nonpos.mpr (sub_nonneg.mpr (Curve.cap_le_full ..))
  have hu : ∀ᶠ T in atTop, ∀ j, Winner z.B j r → (z.curve γ T).level j ≤ D.give γ T r j :=
    eventually_all.mpr fun j => eventually_all.mpr fun hj => D.supply γ j hj
  filter_upwards [he,D.ready,hu] with T ht hd hs
  exact max_eq_left (sub_nonpos.mpr
    (ht _ _ (hf T r hl) (D.value_nonneg T r hd 0) (D.have_base γ T r) hs))

theorem dominate :
    ∃ C : ℝ, ∀ᶠ T in atTop, ∀ r, 0 < r →
      D.loss γ T r ≤ rise 0 C (Icc D.l (far z)) r := by
  obtain ⟨K,hK,hf⟩ := D.control γ
  refine ⟨(N+2:ℝ)*(4*K),?_⟩
  filter_upwards [D.initial γ,eventually_far z γ hK,eventually_coarse z γ hK] with T h₀ h₁ h₂
  intro r hr
  by_cases hm : r ∈ Icc D.l (far z)
  · rw [rise_of_mem _ _ hm]
    refine max_le_max le_rfl (sub_le_iff_le_add'.mpr ?_)
    exact h₂ _ _ _ hr (hf T r hm.1) (D.have_base γ T r)
  rw [rise_of_notMem _ _ hm,loss,max_le_iff]
  refine ⟨le_rfl,sub_nonpos.mpr ?_⟩
  rcases lt_or_ge r D.l with hl|hl
  · rw [h₀ r hr hl]
    exact sub_nonneg.mpr (Curve.cap_le_full ..)
  have ht : far z ≤ r := le_of_not_gt (fun h => hm ⟨hl,h.le⟩)
  exact h₁ _ _ _ ht (hf T r hl) (D.have_base γ T r) (D.tail γ ht T)

theorem small :
    ∀ᶠ T in atTop, Window 0 (D.loss γ T) := by
  obtain ⟨C,hC⟩ := D.dominate γ
  filter_upwards [hC] with T ht
  exact ((isBand_Icc D.pos (far z)).window_rise 0 C).of_le (D.measurable_loss γ T)
    (fun _ _ => le_max_left ..) ht

theorem vanishing :
    Tendsto (fun T => ∫ r, D.loss γ T r ∂logHaar) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := D.dominate γ
  rw [← integral_zero ℝ ℝ (μ := logHaar)]
  refine tendsto_integral_filter_of_dominated_convergence
    (rise 0 C (Icc D.l (far z))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun T => (D.measurable_loss γ T).aestronglyMeasurable
  · filter_upwards [hC] with T ht
    filter_upwards [logHaar_ae_pos] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D.loss γ T r from le_max_left ..)]
    exact ht r hr
  · simpa only [sub_zero] using ((isBand_Icc D.pos (far z)).window_rise 0 C).logIntegrable
  · filter_upwards [D.ae_zero γ] with r hr
    exact tendsto_const_nhds.congr' (hr.mono fun _ h => h.symm)

end OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
end

/-
SPDX-License-Identifier: Apache-2.0
The view and integral steps use arguments from OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676, SensorPart01 and SensorPart02.
SensorPart01 SHA256 45e67994fe1eaad10597b5cafd97f1a4ead776285c17c43f6dcd9aef873b824b.
SensorPart02 SHA256 ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 一列的实际补读费用

每个输入层只补读一次。把逐层 Probe 的缺额相加，再在整个列上
与未平移的残差作差。两次极限的次序是固定 T 先取 b 的极限。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
open Filter MeasureTheory Profile Set Finset
open scoped Classical BigOperators Topology
variable {N : ℕ} {z : Trajectory N} (D : Ladder z) (γ : Fin (N+1) → ℝ)

def need (T : ℝ) : Fin (N+1) → ℝ → ℝ :=
  Fin.cases (fun r => max 0 ((z.curve γ T).H -
      ((z.curve γ T).Q + (z.curve γ T).slope 0)/r))
    (fun j => listen 0 ((z.curve γ T).slope j.succ - (z.curve γ T).slope j.castSucc)
      (fun r => D.base T r j.castSucc))

def ask (T : ℝ) (j : Fin (N+1)) (r : ℝ) :=
  max (D.give γ T r j) (D.need γ T j r)

theorem due (T : ℝ) (j : Fin (N+1)) (r : ℝ) (hb : 0 ≤ D.give γ T r j) :
    D.ask γ T j r - D.give γ T r j =
      tax (z.curve γ T) (D.base T r) (D.give γ T r) r j := by
  have hm (x b : ℝ) (h : 0 ≤ b) : max b (max 0 x) - b = max 0 (x-b) := by
    rw [← max_assoc,max_eq_left h,← max_sub_sub_right,sub_self]
  cases j using Fin.cases with
  | zero =>
    rw [first,ask,need,Fin.cases_zero]
    exact hm _ _ hb
  | succ j =>
    rw [next,ask,need,Fin.cases_succ,listen,zero_add]
    exact hm _ _ hb

theorem full (T : ℝ) (r : ℝ) :
    (z.curve γ T).H - ((z.curve γ T).Q + (z.curve γ T).slope 0)/r ≤
      D.ask γ T 0 r := by
  rw [ask,need,Fin.cases_zero]
  exact (le_max_right ..).trans (le_max_right ..)

theorem covers (T : ℝ) (j : Fin N) (r : ℝ) :
    D.base T r j.castSucc -
      ((z.curve γ T).slope j.succ - (z.curve γ T).slope j.castSucc)/r ≤
      D.ask γ T j.succ r := by
  rw [ask,need,Fin.cases_succ,listen,zero_add]
  exact (le_max_right ..).trans (le_max_right ..)

theorem rise_radial :
    ∀ᶠ T in atTop, ∀ j,
      Radial 0 (fun r => D.give γ T r j) ∧ Radial 0 (D.ask γ T j) := by
  filter_upwards [D.radial γ,slope z γ,z.eventually_curve γ] with T ht hs hc
  intro j
  refine ⟨(ht j).2,(ht j).2.sup ?_⟩
  cases j using Fin.cases with
  | zero =>
    rw [need,Fin.cases_zero]
    exact Radial.hinge _ _ (add_pos_of_pos_of_nonneg hc.Q (hc.slope _))
  | succ j =>
    rw [need,Fin.cases_succ]
    exact radial_listen le_rfl (sub_nonneg.mpr (hs j)) (ht _).1

theorem excess (T : ℝ) (r : ℝ) :
    D.bill γ T r ≤ (z.curve γ T).resid r + D.loss γ T r :=
  sub_le_iff_le_add'.mp (le_max_right ..)

end OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
end

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory Filter
open scoped Classical BigOperators Topology
variable {N : ℕ} {z : Trajectory N} (D : Ladder z) (γ : Fin (N+1) → ℝ)
  {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  (L : ScaledModel v κ)

def cost (T : ℝ) (p : Cut) :=
  ∑ j, (L.view p .id 0 (D.ask γ T j)).defect (L.view p .id 0 (fun r => D.give γ T r j))

variable [Bose]

theorem exact_toll {f : ℝ → ℝ} (I : Sector) (hf : Integrable f logHaar) :
    toll L I f = const L.U (I.mass * ∫ r, f r ∂logHaar) :=
  mk_eq_const.mpr ((Bose.tends_μ L.lab I L.tendsto_b hf).comp L.tendsto_fst)

theorem adjusted {T : ℝ} (I : Sector) (h₀ : (z.curve 0 T).Valid) (hc : (z.curve γ T).Valid) :
    toll L I (z.curve 0 T).resid - toll L I (z.curve γ T).resid =
      const L.U (I.mass * ∫ r, z.reduction γ T r ∂logHaar) := by
  rw [toll_sub L I h₀.radial_resid hc.radial_resid]
  exact exact_toll L I (z.integrable_reduction γ h₀ hc)

theorem correction {T : ℝ} (I : Sector) (hl : Window 0 (D.loss γ T)) :
    toll L I (D.loss γ T) = const L.U (I.mass * ∫ r, D.loss γ T r ∂logHaar) := by
  apply exact_toll
  simpa only [sub_zero] using hl.logIntegrable

variable [L.WindowLaws]

theorem view_sub (p : Cut) {f g : ℝ → ℝ} (hf : Radial 0 f)
    (hg : Radial 0 g) (he : ∀ r, 0 < r → g r ≤ f r) :
    (L.view p .id 0 f).defect (L.view p .id 0 g) = toll L p.J (fun r => f r - g r) := by
  rw [ScaledModel.view,ScaledModel.view,Probe.defect_focus _ _ _ p.le,
    Probe.defect_of_ge (L.win_mono hg hf he),len_win _ _ hf,len_win _ _ hg,toll_sub _ _ hf hg]


set_option maxHeartbeats 910000 in
theorem cost_bound {T : ℝ} (p : Cut) (hc : (z.curve γ T).Valid) (hl : Window 0 (D.loss γ T))
    (hr : ∀ j, Radial 0 (fun r => D.give γ T r j) ∧ Radial 0 (D.ask γ T j)) :
    D.cost γ L T p ≤ toll L p.J (z.curve γ T).resid + toll L p.J (D.loss γ T) := by
  have he j := view_sub L p (hr j).2 (hr j).1 (fun _ _ => le_max_left ..)
  unfold cost
  simp_rw [he]
  unfold toll
  rw [← mk_sum,← mk_add]
  refine mk_mono (u := L.U) (Eventually.of_forall fun k => ?_)
  have hi (j : Fin (N+1)) : Integrable (fun r => D.ask γ T j r - D.give γ T r j)
      ((L.lab k.1).μ p.J (L.b k.1)) :=
    (integral_ready (L.lab k.1) p.J (L.b k.1) (hr j).2).sub
      (integral_ready _ _ _ (hr j).1)
  have hi' := integral_ready (L.lab k.1) p.J (L.b k.1) hc.radial_resid
  have hi'' := integral_ready (L.lab k.1) p.J (L.b k.1) hl.toRadial
  dsimp only
  rw [← integral_finsetSum _ (fun j _ => hi j),← integral_add hi' hi'']
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ => hi j)) (hi'.add hi'') ?_
  filter_upwards [μ_ae_pos (L.lab k.1) p.J (L.b k.1)] with r h
  change (∑ j, (D.ask γ T j r - D.give γ T r j)) ≤ _
  refine le_trans (le_of_eq ?_) (D.excess γ T r)
  exact Finset.sum_congr rfl (fun j _ => D.due γ T j r ((hr j).1.le h))

def cutback (z : Trajectory N) (γ : Fin (N+1) → ℝ) (I : Sector) :=
  I.mass * ((∑ j, prob z.B j * γ j) / z.B.lo)

def spare (T : ℝ) (I : Sector) :=
  I.mass * (∫ r, z.reduction γ T r ∂logHaar) - I.mass * ∫ r, D.loss γ T r ∂logHaar

theorem tends_spare (I : Sector) :
    Tendsto (fun T => D.spare γ T I) atTop (𝓝 (cutback z γ I)) := by
  simpa only [spare,cutback,mul_zero,sub_zero] using
    ((z.tends_reduction γ).const_mul I.mass).sub ((D.vanishing γ).const_mul I.mass)

theorem raw_bound {T : ℝ} (p : Cut)
    (h₀ : (z.curve 0 T).Valid) (hc : (z.curve γ T).Valid) (hl : Window 0 (D.loss γ T))
    (hr : ∀ j, Radial 0 (fun r => D.give γ T r j) ∧ Radial 0 (D.ask γ T j)) :
    D.cost γ L T p ≤ toll L p.J (z.curve 0 T).resid - const L.U (D.spare γ T p.J) := by
  refine (D.cost_bound γ L p hc hl hr).trans_eq ?_
  rw [spare,map_sub,← adjusted γ L p.J h₀ hc,← D.correction γ L p.J hl]
  abel

theorem eventual_bound (p : Cut) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) [L.WindowLaws],
      D.cost γ L T p ≤ toll L p.J (z.curve 0 T).resid -
        const L.U (cutback z γ p.J - ε) := by
  filter_upwards [z.eventually_curve 0,z.eventually_curve γ,D.small γ,D.rise_radial γ,
    (D.tends_spare γ p.J).eventually (lt_mem_nhds (sub_lt_self _ he))] with T h₀ hc hl hr ht
  intro L _
  exact (D.raw_bound γ L p h₀ hc hl hr).trans
    (sub_le_sub_left (const_le.mpr ht.le) _)

end OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
end

/-!
# 公共页上的倒序补读

本层的一个输入可在下一层供应任意多个输出。归纳假设保留了
整套当前读数，故逐层转交时无需重复计入页或噪声的费用。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic Filter Finset
open scoped Classical BigOperators

section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  {A : ∀ i, Env (X i)} [Costs]

theorem transfer (start : Read L A) (n : ℕ) (buy haveAt : Fin (n+1) → Read L A)
    (fee : Fin (n+1) → Asymptotic u)
    (pay : ∀ j, (buy j).UB (haveAt j) (fee j))
    (tail : haveAt (Fin.last n) ≤ start)
    (step : ∀ j : Fin n, haveAt j.castSucc ≤ start ⊔ buy j.succ) :
    (start ⊔ buy 0).UB start (∑ j, fee j) := by
  induction n with
  | zero =>
    have he : haveAt 0 ≤ start := tail
    rw [Fin.sum_univ_one]
    exact ((pay 0).sup_left start).mono le_rfl (sup_le le_rfl he)
  | succ n ih =>
    have hn := ih (fun j => buy j.succ) (fun j => haveAt j.succ) (fun j => fee j.succ)
      (fun j => pay j.succ) tail (fun j => step j.succ)
    rw [Fin.sum_univ_succ]
    refine Read.UB.trans ?_ hn
    exact ((pay 0).sup_left start).mono le_rfl
      (sup_le le_sup_left (step (0 : Fin (n+1))))

end

section
variable {N : ℕ} {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {D : Type} [Fintype D] {z : D → Trajectory N}
  (G : ∀ i, Ladder (z i)) (γ : D → Fin (N+1) → ℝ) (T : ℝ)
  (p : D → Cut) (x : D → Fin (N+1) → ∀ k, X k → L.R k)

def layer (A : ∀ k, Env (X k)) (p : D → Cut)
    (x : D → Fin (N+1) → ∀ k, X k → L.R k)
    (f : D → Fin (N+1) → ℝ → ℝ) (j : Fin (N+1)) : Read L.series A :=
  univ.sup fun i => (L.view (p i) .id 0 (f i j)).read (x i j)

def intake (i : D) (j : Fin (N+1)) (r : ℝ) := (G i).give (γ i) T r j

def target (i : D) (j : Fin (N+1)) := (G i).ask (γ i) T j

variable [Costs]

set_option maxHeartbeats 790000 in
theorem joint_transfer (start : Read L.series A)
    (ht : ∀ i j, ∀ᶠ k in L.U, (A k).Typed (p i).I (x i j k))
    (hend : layer A p x (intake G γ T) (Fin.last N) ≤ start)
    (hstep : ∀ j : Fin N, layer A p x (intake G γ T) j.castSucc ≤
      start ⊔ layer A p x (target G γ T) j.succ) :
    (start ⊔ layer A p x (target G γ T) 0).UB start
      (∑ i, (G i).cost (γ i) L T (p i)) := by
  unfold Ladder.cost
  rw [sum_comm]
  refine transfer start N (layer A p x (target G γ T)) (layer A p x (intake G γ T)) _ ?_ hend hstep
  intro j
  exact Read.ub_finset_sup fun i _ => Probe.read_ub (ht i j) _ _

end
end OAI.NumberTheory.Beal.Sensor.Ridge
end

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic Filter Finset
open scoped Classical BigOperators Topology

variable {N : ℕ} {D : Type} [Fintype D] {z : D → Trajectory N}
  (G : ∀ i, Ladder (z i)) (γ : D → Fin (N+1) → ℝ) (p : D → Cut)

theorem together {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    [Bose] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) [L.WindowLaws],
      ∑ i, (G i).cost (γ i) L T (p i) ≤
        (∑ i, toll L (p i).J ((z i).curve 0 T).resid) -
        const L.U ((∑ i, Ladder.cutback (z i) (γ i) (p i).J) - ε) := by
  have ht := tendsto_finsetSum (Finset.univ : Finset D)
    (fun i _ => (G i).tends_spare (γ i) (p i).J)
  filter_upwards [eventually_all.mpr (fun i => (z i).eventually_curve 0),
    eventually_all.mpr (fun i => (z i).eventually_curve (γ i)),
    eventually_all.mpr (fun i => (G i).small (γ i)),
    eventually_all.mpr (fun i => (G i).rise_radial (γ i)),
    ht.eventually (lt_mem_nhds (sub_lt_self _ he))] with T h₀ hc hl hr hu
  intro L _
  have hs := sum_le_sum (s := univ)
    (fun i _ => (G i).raw_bound (γ i) L (p i) (h₀ i) (hc i) (hl i) (hr i))
  rw [sum_sub_distrib,← map_sum] at hs
  exact hs.trans (sub_le_sub_left (const_le.mpr hu.le) _)

theorem cross {A B : Trajectory N} (D : Ladder A) (E : Ladder B)
    (q : Fin (N+1) → ℝ) (j : Fin N) (T r : ℝ) (ha : D.l ≤ r) (hb : E.l ≤ r)
    (he : A.h = B.h) (ho : A.off = B.off) (hf : D.F = E.F) :
    E.base T r j.castSucc -
      (((A.curve q T).slope j.succ - (A.curve q T).slope j.castSucc +
        (E.rank j.castSucc - D.rank j.castSucc))/r) ≤ D.ask q T j.succ r := by
  refine le_trans (le_of_eq ?_) (D.covers q T j r)
  rw [Ladder.base,if_pos hb,Ladder.base,if_pos ha,Ladder.depth,Ladder.depth,he,ho,hf]
  ring

theorem bonus {A B : Trajectory N} (D : Ladder A) (E : Ladder B)
    (q q₂ : Fin (N+1) → ℝ) (j : Fin N) (T r : ℝ) (ha : D.l ≤ r) (hb : E.l ≤ r)
    (he : A.h = B.h) (ho : A.off = B.off) (hf : D.F = E.F) :
    D.extra q T r j.castSucc -
      (((A.curve q T).slope j.succ - (A.curve q T).slope j.castSucc - D.R)/r) ≤
      E.ask q₂ T j.succ r := by
  refine le_trans ?_ ((E.have_base q₂ T r j.succ).trans (le_max_left ..))
  rw [Ladder.extra,Fin.lastCases_castSucc,Ladder.base,if_pos hb]
  have hu := div_nonneg (E.good j.succ) (E.pos.le.trans hb)
  simp only [Ladder.depth,he,ho,hf]
  exact (sub_le_iff_le_add.mpr
    ((min_le_right ..).trans (add_le_add (le_add_of_nonneg_right hu) le_rfl)))

end OAI.NumberTheory.Beal.Sensor.Ridge
end

/-!
# 相邻层的统一列序与传递分数

按本边实际左端计数，平频并列。对角位置不扣松弛量，异频位置
至多扣一次。下一层与本层可以有不同的次序。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith Finset Filter
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)

def accum (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (j : Fin (N+1)) :=
  ∑ a ∈ Iic j, κ * ρ i a

theorem accum_zero (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) :
    accum κ ρ i 0 = κ * ρ i 0 := by
  have h₀ : Iic (0 : Fin (N+1)) = {0} := by
    ext a
    simp only [mem_Iic,mem_singleton,Fin.le_def,Fin.ext_iff]
    change a.val ≤ 0 ↔ a.val = 0
    omega
  rw [accum,h₀,sum_singleton]

theorem accum_step (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (j : Fin N) :
    accum κ ρ i j.succ - accum κ ρ i j.castSucc = κ * ρ i j.succ := by
  rw [accum,accum,ic,sum_insert,add_sub_cancel_right]
  rw [mem_Iic,Fin.le_def]
  change ¬ j.val+1 ≤ j.val
  omega

def freq (j : ℕ) (i : D) := (bandAt (P.base i) j).lo

variable [Fintype D]

def earlier (j : ℕ) (i : D) := univ.filter fun k => P.freq j k < P.freq j i

def position (R : ℝ) (i : D) (j : Fin (N+1)) :=
  R * (P.earlier (j.val+1) i).card

theorem position_le {R : ℝ} (hR : 0 ≤ R) (i : D) (j : Fin (N+1)) :
    P.position R i j ≤ R * Fintype.card D :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hR

theorem position_nonneg {R : ℝ} (hR : 0 ≤ R) (i : D) (j : Fin (N+1)) :
    0 ≤ P.position R i j := mul_nonneg hR (Nat.cast_nonneg _)

theorem position_less {R : ℝ} (hR : 0 ≤ R) (i k : D) (j : Fin (N+1))
    (h : P.freq (j.val+1) i < P.freq (j.val+1) k) :
    P.position R i j + R ≤ P.position R k j := by
  let n := j.val+1
  have hs : P.earlier n i ⊂ P.earlier n k := by
    refine ⟨fun s hs => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hs).2).trans h⟩,?_⟩
    intro ha
    exact lt_irrefl (P.freq n i) ((mem_filter.mp (ha (mem_filter.mpr ⟨mem_univ i,h⟩))).2)
  have ht : ((P.earlier n i).card:ℝ) + 1 ≤ (P.earlier n k).card := by
    exact_mod_cast Nat.succ_le_of_lt (card_lt_card hs)
  simpa only [position,mul_add,mul_one] using mul_le_mul_of_nonneg_left ht hR

variable (T κ R : ℝ) (ρ : D → Fin (N+1) → ℝ)

def rateAt (j : Fin N) (i : D) := P.shifted T κ ρ i j.succ

def allowance (j : Fin N) (i k : D) :=
  if i = k then P.rateAt T κ ρ j k
  else max (P.rateAt T κ ρ j i) (P.rateAt T κ ρ j k) - R

structure Separated (d : ℝ) : Prop where
  nonneg : 0 ≤ R
  high : ∀ i j, d + R ≤ P.shifted T κ ρ i j
  gap : ∀ i k (j : Fin N), P.freq (j.val+1) k < P.freq (j.val+1) i →
    P.rateAt T κ ρ j k + (R * Fintype.card D + R) ≤ P.rateAt T κ ρ j i

variable {T R}

theorem separated [NumberField K] (hR : 0 ≤ R) (d : ℝ) :
    ∀ᶠ T in atTop, P.Separated T κ R ρ d := by
  filter_upwards [P.high κ ρ (d+R),P.later_gap κ ρ (R * Fintype.card D + R)] with T ha hb
  exact ⟨hR,ha,hb⟩

variable {P κ ρ} {d : ℝ} (E : P.Separated T κ R ρ d)
include E

theorem Separated.low (j : Fin N) (i k : D) :
    d ≤ P.allowance T κ R ρ j i k := by
  have h : d+R ≤ P.rateAt T κ ρ j k := E.high k j.succ
  rw [allowance]
  split
  · exact (le_add_of_nonneg_right E.nonneg).trans h
  exact le_sub_iff_add_le.mpr (h.trans (le_max_right ..))

theorem Separated.fee (j : Fin N) (i k : D)
    (tie : P.freq (j.val+1) i = P.freq (j.val+1) k → i = k) :
    max (P.rateAt T κ ρ j k +
      (P.position R i j.castSucc - P.position R k j.castSucc))
      (P.rateAt T κ ρ j i - R) ≤ P.allowance T κ R ρ j i k := by
  unfold allowance
  split
  next he =>
    rw [he,sub_self,add_zero]
    exact max_le le_rfl (sub_le_self _ E.nonneg)
  next hn =>
    refine max_le ?_ (sub_le_sub (le_max_left ..) le_rfl)
    rcases lt_or_gt_of_ne (mt tie hn) with hl|hl
    · have hh := P.position_less E.nonneg i k j.castSucc hl
      refine le_trans ?_ (sub_le_sub (le_max_right ..) (le_refl R))
      linarith only [hh]
    have hg := E.gap i k j hl
    have ht := P.position_le E.nonneg i j.castSucc
    have hu := P.position_nonneg E.nonneg k j.castSucc
    refine le_trans ?_ (sub_le_sub (le_max_left ..) (le_refl R))
    linarith only [hg,ht,hu]

theorem Separated.compare (j : Fin N) {k a : D}
    (hk : k = a ∨ P.freq (j.val+1) k < P.freq (j.val+1) a) :
    P.rateAt T κ ρ j k ≤ P.rateAt T κ ρ j a := by
  rcases hk with rfl|hl
  · exact le_rfl
  exact (le_add_of_nonneg_right (add_nonneg
    (mul_nonneg E.nonneg (Nat.cast_nonneg _)) E.nonneg)).trans (E.gap a k j hl)

theorem Separated.linear (j : Fin N) (i k a : D)
    (hi : i = a ∨ P.freq (j.val+1) i < P.freq (j.val+1) a)
    (hk : k = a ∨ P.freq (j.val+1) k < P.freq (j.val+1) a)
    (he : i = k → P.freq (j.val+1) k < P.freq (j.val+1) a) :
    P.allowance T κ R ρ j i k ≤ P.rateAt T κ ρ j a - R := by
  rw [allowance]
  split
  next h =>
    have hb : 0 ≤ R * Fintype.card D := mul_nonneg E.nonneg (Nat.cast_nonneg _)
    linarith only [E.gap a k j (he h),hb]
  exact sub_le_sub (max_le (E.compare j hi) (E.compare j hk)) le_rfl

theorem Separated.pair (hd : 0 ≤ d) (j : Fin N) (i k a b : D)
    (hi : i = a ∨ P.freq (j.val+1) i < P.freq (j.val+1) a)
    (hk : k = b ∨ P.freq (j.val+1) k < P.freq (j.val+1) b) :
    P.allowance T κ R ρ j i k ≤ P.rateAt T κ ρ j a + P.rateAt T κ ρ j b - R := by
  have ha : d+R ≤ P.rateAt T κ ρ j a := E.high a j.succ
  have hb : d+R ≤ P.rateAt T κ ρ j b := E.high b j.succ
  rw [allowance]
  split
  · linarith only [ha,hd,E.compare j hk]
  exact sub_le_sub (max_le
    ((E.compare j hi).trans (le_add_of_nonneg_right ((add_nonneg hd E.nonneg).trans hb)))
    ((E.compare j hk).trans (le_add_of_nonneg_left ((add_nonneg hd E.nonneg).trans ha)))) le_rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)

theorem sum_increments (B : Band) (f : Fin (N+1) → ℝ) :
    ∑ j, prob B j * f j = ∑ j : Fin (N+1), ratio B ^ j.val * increments f j := by
  let s (j : Fin (N+1)) := ratio B ^ j.val * f j
  let t (j : Fin N) := ratio B ^ j.succ.val * f j.castSucc
  have he : ∑ j, prob B j * f j = (∑ j, s j) - ∑ j, t j := by
    conv => lhs; rw [Fin.sum_univ_castSucc]
    conv => rhs; lhs; rw [Fin.sum_univ_castSucc]
    rw [add_sub_right_comm,← sum_sub_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) ?_
    · simp only [prob,Fin.castSucc_ne_last,ite_false,Fin.val_castSucc,Fin.val_succ,s,t,pow_succ]
      ring
    simp only [prob,ite_true,mul_one,s]
  rw [he]
  conv => lhs; lhs; rw [Fin.sum_univ_succ]
  conv => rhs; rw [Fin.sum_univ_succ]
  rw [add_sub_assoc,← sum_sub_distrib]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
  · simp only [s,increments,Fin.cases_zero]
  simp only [s,t,increments,Fin.cases_succ,mul_sub]

theorem increments_accum (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (j : Fin (N+1)) :
    increments (accum κ ρ i) j = κ * ρ i j := by
  cases j using Fin.cases with
  | zero => rw [increments,Fin.cases_zero,accum_zero]
  | succ j => rw [increments,Fin.cases_succ,accum_step]

def rebate [Fintype D] (ρ : D → Fin (N+1) → ℝ) :=
  ∑ i, ∑ j : Fin (N+1), (P.win i).cut.I.mass / P.freq j.val i * ρ i j

theorem per_column (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) :
    (P.win i).cut.I.mass * ((∑ j, prob (P.base i) j * accum κ ρ i j)/(P.base i).lo) =
      κ * ∑ j : Fin (N+1), (P.win i).cut.I.mass / P.freq j.val i * ρ i j := by
  rw [sum_increments,Finset.sum_div,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [increments_accum,freq,bandAt_lo,div_div_eq_mul_div]
  ring

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBRidge

section FileGBSim
/-!
# 同一最高点的整多项式比较

所有幂腿都在共同顶。按局部整环作线性组合时系数可依赖整组指标，
所以任意整多项式即可比较，不要求它按列分离。幂次上界由单列的
有限函数代数消去。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Finset
open scoped Classical BigOperators

variable {A B ν μ X : Type} [Field A] [Field B] [Finite ν] [Finite μ]
  (T : Trial A ν X) (U : Trial A μ X) (a : Arena A B) (p : PriceAt B)
  (w : Extra ν → ℝ) (u : μ → ℝ) (G : T.MatrixCoeff)

def sliceSpace : Submodule p.lab.int (X → B) :=
  Submodule.span p.lab.int (Set.range (fun k : ∀ s, U.idx s =>
    fun x => a.eval u (U.gears.coeff x k)))

theorem slice_mono {f : U.S → X → B}
    (hf : ∀ s, f s ∈ (U.leg a p u s).space) :
    (fun x => ∏ s, f s x) ∈ U.sliceSpace a p u := by
  letI useIdx (s : U.S) : Fintype (U.idx s) := Fintype.ofFinite _
  have hh (s) : f s ∈ Submodule.span p.lab.int
      (Set.range (fun k x => a.eval u (U.coeff s k x))) := hf s
  choose c hc using fun s => (Submodule.mem_span_range_iff_exists_fun _).mp (hh s)
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun k => ∏ s, c s (k s),?_⟩
  funext x
  rw [Finset.sum_apply]
  have he (s) : f s x = ∑ i, (c s i : B) * a.eval u (U.coeff s i x) := by
    rw [← hc s,Finset.sum_apply]
    rfl
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (↑(∏ s, c s (k s)) : B) * a.eval u (∏ s, U.coeff s (k s) x) = _
  rw [map_prod,prod_mul_distrib]
  exact congrArg (· * _) (map_prod p.lab.int.subtype (fun s => c s (k s)) univ)

set_option maxHeartbeats 580000 in
theorem slice_eval {f : U.S → X → B}
    (hf : ∀ s (k : ℕ), f s ^ k ∈ (U.leg a p u s).space)
    (Q : MvPolynomial U.S p.lab.int) :
    (fun x => MvPolynomial.eval₂Hom p.lab.int.subtype (fun s => f s x) Q) ∈
      U.sliceSpace a p u := by
  induction Q using MvPolynomial.induction_on' with
  | add Q R hQ hR =>
    simp only [map_add]
    exact (U.sliceSpace a p u).add_mem hQ hR
  | monomial d c =>
    have hprod := U.slice_mono a p u (f := fun s => f s ^ d s) (fun s => hf s _)
    have he : (fun x => MvPolynomial.eval₂Hom p.lab.int.subtype (fun s => f s x)
        (MvPolynomial.monomial d c)) = c • (fun x => ∏ s, (f s ^ d s) x) := by
      funext x
      rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    exact he.symm ▸ (U.sliceSpace a p u).smul_mem c hprod

theorem compare_space {h : Plane} (hT : ∀ s, T.site s = h) (hU : ∀ s, U.site s = h)
    (hg : ∀ j, (fun x => a.eval w (G x j)) ∈ U.sliceSpace a p u) :
    T.Compare U a p w u G := by
  letI useIdx (s : U.S) : Fintype (U.idx s) := Fintype.ofFinite _
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hg j)
  letI useFam : Fintype (U.gears.mapCoeff (a.eval u)).idx :=
    inferInstanceAs (Fintype (∀ s, U.idx s))
  refine Fam.sim_iff.mpr ⟨(fun q => c q.2 q.1),Layout.At.pure (s := h) ?_,?_⟩
  · intro x y he
    have h₁ : x.1 = y.1 := funext fun s => he.1 s (hU s).symm
    have h₂ : x.2 = y.2 := funext fun s => he.2 s (hT s).symm
    exact congrArg (fun q => c q.2 q.1) (Prod.ext h₁ h₂)
  · intro x j
    change a.eval w (G x j) = ∑ k : ∀ s, U.idx s, a.eval u (U.gears.coeff x k) * (c j k : B)
    have he := congrFun (hc j) x
    rw [Finset.sum_apply] at he
    exact he.symm.trans (Finset.sum_congr rfl (fun k _ => mul_comm (c j k : B) _))

theorem compare_poly {h : Plane} (hT : ∀ s, T.site s = h) (hU : ∀ s, U.site s = h)
    {f : U.S → X → B} (hf : ∀ s (k : ℕ), f s ^ k ∈ (U.leg a p u s).space)
    (hg : ∀ j, ∃ Q : MvPolynomial U.S p.lab.int, ∀ x,
      a.eval w (G x j) = MvPolynomial.eval₂Hom p.lab.int.subtype (fun s => f s x) Q) :
    T.Compare U a p w u G := by
  refine T.compare_space U a p w u G hT hU fun j => ?_
  obtain ⟨Q,hQ⟩ := hg j
  simp_rw [hQ]
  exact U.slice_eval a p u hf Q

end OAI.NumberTheory.Beal.Gauss.Trial
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Finset
open scoped Classical BigOperators

variable {A B ν μ X : Type} [Field A] [Field B] [Finite ν] [Finite μ]
  [Finite X] [Nonempty X] (T : Trial A ν X)
  (g : T.S → X → MvPolynomial μ A) (hi : ∀ s x, g s x ∈ intPoly μ A)

def sensor : Trial A μ X where
  env := T.env
  tap := T.tap
  S := T.S
  idx _ := Fin (Nat.card X)
  site := T.site
  coeff s k x := g s x ^ k.val
  sep := T.sep
  unit _ := ⟨⟨0,Nat.card_pos⟩,fun _ => pow_zero _⟩
  integral s k x := (intPoly μ A).pow_mem (hi s x) _

variable (a : Arena A B) (p : PriceAt B) (u : μ → ℝ)

def sensor_value (s : T.S) (x : X) := a.eval u (g s x)

theorem sensor_leg (s : T.S) (hb : ∀ x, p.av (T.sensor_value g a u s x) ≤ 1) :
    ((T.sensor g hi).leg a p u s) = Leg.power p.lab (T.sensor_value g a u s) := by
  refine ((T.sensor g hi).gen_leg a p u s).unique ?_
  have he : (fun k x => a.eval u ((T.sensor g hi).coeff s k x)) =
      (fun k : Fin (Nat.card X) => T.sensor_value g a u s ^ k.val) := by
    funext k x
    exact map_pow (a.eval u) (g s x) k.val
  rw [he]
  exact Leg.gen_power_card (L := p.lab) (f := T.sensor_value g a u s) hb

theorem sensor_price (hb : ∀ s x, p.av (T.sensor_value g a u s x) ≤ 1) :
    (T.sensor g hi).price a p u =
      (Body.view p.lab T.tap +
        ∑ s, (Leg.power p.lab (T.sensor_value g a u s)).atSite (T.site s)).cost T.env := by
  unfold price body
  change (Body.view p.lab T.tap + ∑ s : T.S,
    ((T.sensor g hi).leg a p u s).atSite (T.site s)).cost T.env = _
  congr 2
  exact Finset.sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (T.sensor_leg g hi a p u s (hb s))

theorem sensor_compare {h : Plane} (ht : ∀ s, T.site s = h)
    (hb : ∀ s x, p.av (T.sensor_value g a u s x) ≤ 1)
    (w : Extra ν → ℝ) (G : T.MatrixCoeff)
    (hg : ∀ j, ∃ Q : MvPolynomial T.S p.lab.int, ∀ x, a.eval w (G x j) =
      MvPolynomial.eval₂Hom p.lab.int.subtype (fun s => T.sensor_value g a u s x) Q) :
    T.Compare (T.sensor g hi) a p w u G := by
  refine T.compare_poly (T.sensor g hi) a p w u G ht ht (f := T.sensor_value g a u) ?_ hg
  intro s k
  rw [T.sensor_leg g hi a p u s (hb s)]
  exact (Leg.gen_power (L := p.lab) (f := T.sensor_value g a u s) (hb s)).mem k

end OAI.NumberTheory.Beal.Gauss.Trial
end

/-!
# 扰动传感器的整模型

整系数乘子在真实冷价中是单位。在冷价的有限位模拟中只用不增性，
不要求它在某个预先指定的有限位上可逆。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {A K B ν μ X : Type} [Field K] [NumberField K] [Field A] [Field B]
  [Finite μ] [Finite ν] [Finite X] [Nonempty X]
  (T : Trial A ν X) (g : T.S → X → MvPolynomial μ A)

structure Clearing where
  d : A
  ne : d ≠ 0
  integ : IsIntegral ℤ d
  hit : ∀ s x, MvPolynomial.C d * g s x ∈ intPoly μ A

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem multiply (P : MvPolynomial μ A) :
    ∃ d : A, d ≠ 0 ∧ IsIntegral ℤ d ∧ MvPolynomial.C d * P ∈ intPoly μ A := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨d,hd,he⟩ := denominator x
    exact ⟨(d:A),Int.cast_ne_zero.mpr hd,isIntegral_intCast _,by rw [← map_mul];exact intPoly_C he⟩
  | add P Q hP hQ =>
    obtain ⟨a,ha,ia,hp⟩ := hP
    obtain ⟨b,hb,ib,hq⟩ := hQ
    refine ⟨a*b,mul_ne_zero ha hb,ia.mul ib,?_⟩
    rw [map_mul,mul_add,mul_assoc,mul_assoc,mul_left_comm (MvPolynomial.C a) (MvPolynomial.C b)]
    exact (intPoly μ A).add_mem ((intPoly μ A).mul_mem (intPoly_C ib) hp)
      ((intPoly μ A).mul_mem (intPoly_C ia) hq)
  | mul_X P i hP =>
    obtain ⟨a,ha,ia,hp⟩ := hP
    exact ⟨a,ha,ia,by rw [← mul_assoc];exact (intPoly μ A).mul_mem hp (intPoly_X i)⟩

theorem clear : Nonempty (T.Clearing g) := by
  let _ := Fintype.ofFinite X
  choose d hn hi hp using fun j : T.S × X => multiply (g j.1 j.2)
  refine ⟨∏ j, d j,Finset.prod_ne_zero_iff.mpr (fun j _ => hn j),
    IsIntegral.prod d (fun j _ => hi j),?_⟩
  intro s x
  rw [← Finset.prod_erase_mul _ d (mem_univ (s,x)),map_mul,mul_assoc]
  exact (intPoly μ A).mul_mem (intPoly_C (IsIntegral.prod d (fun j _ => hi j))) (hp (s,x))

end

namespace Clearing
variable {T g} (C : T.Clearing g)
variable (a : Arena A B) (p : PriceAt B) (u : μ → ℝ)

def form (s : T.S) (x : X) := MvPolynomial.C C.d * g s x

def trial := T.sensor C.form C.hit

theorem value (s : T.S) :
    T.sensor_value C.form a u s = a.emb C.d • T.sensor_value g a u s := by
  funext x
  simp [sensor_value,form]

theorem bound (s : T.S) (hb : ∀ x, p.av (T.sensor_value g a u s x) ≤ 1) :
    ∀ x, p.av (T.sensor_value C.form a u s x) ≤ 1 := by
  intro x
  rw [C.value,Pi.smul_apply,smul_eq_mul,map_mul]
  have he := abv_le_one_of_isIntegral p.ultra (C.integ.map a.emb.toIntAlgHom)
  exact (mul_le_of_le_one_left (p.av.nonneg _) he).trans (hb x)

theorem leg_le (s : T.S) (hb : ∀ x, p.av (T.sensor_value g a u s x) ≤ 1) :
    C.trial.leg a p u s ≤ Leg.power p.lab (T.sensor_value g a u s) := by
  change (T.sensor C.form C.hit).leg a p u s ≤ _
  rw [T.sensor_leg C.form C.hit a p u s (C.bound a p u s hb),C.value]
  have he : p.lab.av (a.emb C.d) ≤ p.lab.av 1 := by
    rw [map_one]
    exact abv_le_one_of_isIntegral p.ultra (C.integ.map a.emb.toIntAlgHom)
  simpa only [one_smul] using Leg.power_smul_le (L := p.lab) (f := T.sensor_value g a u s)
    he (fun x => by rw [one_mul]; exact hb x)

def raw_body : Body p.lab X :=
  Body.view p.lab T.tap + ∑ s, (Leg.power p.lab (T.sensor_value g a u s)).atSite (T.site s)

theorem price_le [Costs] (hb : ∀ s x, p.av (T.sensor_value g a u s x) ≤ 1) :
    C.trial.price a p u ≤ (raw_body (T := T) (g := g) a p u).cost T.env := by
  unfold price
  refine Costs.cost_mono T.env (C.trial.body_sep ..)
    ((Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _) ?_
  change Body.view p.lab T.tap + (∑ s : T.S, (C.trial.leg a p u s).atSite (T.site s)) ≤ _
  exact add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono (C.leg_le a p u s (hb s)) _)

variable {i : K →+* A} (S : PriceSystem i)

theorem cold_leg (s : T.S) (hb : ∀ x, S.cold.av (T.sensor_value g S.arena u s x) ≤ 1) :
    C.trial.leg S.arena S.cold u s = Leg.power S.cold.lab (T.sensor_value g S.arena u s) := by
  change (T.sensor C.form C.hit).leg S.arena S.cold u s = _
  rw [T.sensor_leg C.form C.hit S.arena S.cold u s (C.bound _ _ _ s hb),C.value]
  have he : S.cold.lab.av (S.arena.emb C.d) = S.cold.lab.av 1 := by
    change S.cold.av _ = S.cold.av 1
    rw [S.cold_emb,trivAV_eq_one C.ne,map_one]
  simpa only [one_smul] using Leg.power_smul_eq (L := S.cold.lab) he
    (T.sensor_value g S.arena u s)

theorem compare (w : Extra ν → ℝ) (G : T.MatrixCoeff) {h : Plane} (ht : ∀ s, T.site s = h)
    (hb : ∀ s x, S.cold.av (T.sensor_value g S.arena u s x) ≤ 1)
    (hg : ∀ j, ∃ Q : MvPolynomial T.S S.cold.lab.int, ∀ x,
      S.arena.eval w (G x j) = MvPolynomial.eval₂Hom S.cold.lab.int.subtype
        (fun s => T.sensor_value g S.arena u s x) Q) :
    T.Compare C.trial S.arena S.cold w u G := by
  refine T.compare_poly C.trial S.arena S.cold w u G ht ht
    (f := T.sensor_value g S.arena u) ?_ hg
  intro s k
  rw [C.cold_leg u S s (hb s)]
  exact (Leg.gen_power (L := S.cold.lab) (f := T.sensor_value g S.arena u s) (hb s)).mem k

end Clearing
end OAI.NumberTheory.Beal.Gauss.Trial
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial.Clearing
open Cone OAI.NumberTheory.Transcendence.Arith Filter Asymptotic
open scoped Classical BigOperators

variable {A K : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A} {S : PriceSystem i} (Z : Zoom S)
  {ν μ X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Finite (μ n)]
  [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  (T : ∀ n, Trial A (ν n) (X n)) (g : ∀ n, (T n).S → X n → MvPolynomial (μ n) A)
  (C : ∀ n, (T n).Clearing (g n)) (u : ∀ n, μ n → ℝ)

theorem zoom_le [Costs] (hs : S.Valid) (v : FinPlace K)
    (hb : ∀ᶠ j in Z.U, ∀ s x,
      (S.lab (Z.cold v j)).av ((T (Z.b j)).sensor_value (g (Z.b j)) S.arena (u (Z.b j)) s x) ≤ 1) :
    (Asymptotic.mk Z.U fun j => S.coldPrice (C (Z.b j)).trial (u (Z.b j))) ≤
      Asymptotic.mk Z.U fun j => (raw_body (T := T (Z.b j)) (g := g (Z.b j))
        S.arena (S.lab (Z.cold v j)) (u (Z.b j))).cost (T (Z.b j)).env := by
  have he : (Asymptotic.mk Z.U fun j => S.coldPrice (C (Z.b j)).trial (u (Z.b j))) =
      Asymptotic.mk Z.U fun j => (C (Z.b j)).trial.price S.arena (S.lab (Z.cold v j)) (u (Z.b j)) :=
    mk_eq.mpr (Z.loss_cold hs v (fun n => (C n).trial) u)
  rw [he]
  refine mk_mono (u := Z.U) ?_
  filter_upwards [hb] with j hj
  exact (C (Z.b j)).price_le _ _ _ hj

end OAI.NumberTheory.Beal.Gauss.Trial.Clearing
end

/-!
# 共同幂阵上的整变换

变换多项式只须在几何赋值下由指定信号整生成。矩阵的行列顺序
由源列首个变量的真实权重比较。带分母的有理常数可以直接使用。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis Finset
open scoped Classical BigOperators

variable {A B ν X J : Type} [Field A] [Field B] [Finite ν]
  (a : Arena A B) (p : PriceAt B) (u : ν → ℝ) (g : J → X → MvPolynomial ν A)

def envelope : Subring (X → MvPolynomial ν A) :=
  (RingHom.pi (f := fun _ : X => B) (fun x =>
    MvPolynomial.eval₂Hom p.lab.int.subtype (fun s => a.eval u (g s x)))).range.comap
      ((a.eval u).compLeft X)

theorem envelope_iff (y : X → MvPolynomial ν A) :
    y ∈ envelope a p u g ↔
      ∃ Q : MvPolynomial J p.lab.int, ∀ x, a.eval u (y x) =
        MvPolynomial.eval₂Hom p.lab.int.subtype (fun s => a.eval u (g s x)) Q := by
  constructor
  · rintro ⟨Q,hQ⟩
    exact ⟨Q,fun x => (congrFun hQ x).symm⟩
  · rintro ⟨Q,hQ⟩
    exact ⟨Q,funext fun x => (hQ x).symm⟩

theorem envelope_gen (j : J) : g j ∈ envelope a p u g := by
  rw [envelope_iff]
  exact ⟨MvPolynomial.X j,fun _ => by rw [MvPolynomial.eval₂Hom_X']⟩

theorem envelope_const (z : MvPolynomial ν A) (hz : p.av (a.eval u z) ≤ 1) :
    (fun _ => z) ∈ envelope a p u g := by
  rw [envelope_iff]
  refine ⟨MvPolynomial.C ⟨a.eval u z,hz⟩,fun x => ?_⟩
  rw [MvPolynomial.eval₂Hom_C]
  rfl

theorem envelope_shrink (z t : MvPolynomial ν A) (hz : a.eval u z ≠ 0)
    (ht : p.av (a.eval u t) ≤ p.av (a.eval u z)) (y : X → MvPolynomial ν A)
    (hy : (fun x => z*y x) ∈ envelope a p u g) :
    (fun x => t*y x) ∈ envelope a p u g := by
  have hb : a.eval u t / a.eval u z ∈ p.lab.int := by
    change p.av (_ / _) ≤ 1
    rw [map_div₀,div_le_one (p.av.pos hz)]
    exact ht
  obtain ⟨Q,hQ⟩ := (envelope_iff ..).mp hy
  refine (envelope_iff ..).mpr ⟨MvPolynomial.C ⟨_,hb⟩*Q,fun x => ?_⟩
  rw [map_mul,map_mul,MvPolynomial.eval₂Hom_C,← hQ x,map_mul]
  change _ = a.eval u t / a.eval u z * (a.eval u z * a.eval u (y x))
  rw [← mul_assoc,div_mul_cancel₀ _ hz]

theorem envelope_affine [Fintype J] (V : J → MvPolynomial ν A)
    (f : J → X → MvPolynomial ν A)
    (hg : ∀ j x, g j x = V j * f j x) (B : J → MvPolynomial ν A)
    (r : MvPolynomial ν A) (hv : ∀ j, a.eval u (V j) ≠ 0)
    (hb : ∀ j, p.av (a.eval u (B j)) ≤ p.av (a.eval u (V j)))
    (hr : p.av (a.eval u r) ≤ 1) :
    (fun x => r + ∑ j, B j*f j x) ∈ envelope a p u g := by
  have hh (j) : (fun x => V j*f j x) ∈ envelope a p u g := by
    rw [← funext (hg j)]
    exact envelope_gen a p u g j
  let z (j : J) (x : X) := B j*f j x
  have hu : ∑ j, z j ∈ envelope a p u g :=
    (envelope a p u g).sum_mem fun j _ =>
      envelope_shrink a p u g (V j) (B j) (hv j) (hb j) (f j) (hh j)
  have he : (fun x => r + ∑ j, B j*f j x) = (fun _ => r) + ∑ j, z j := by
    funext x
    rw [Pi.add_apply,Finset.sum_apply]
  rw [he]
  exact (envelope a p u g).add_mem (envelope_const a p u g r hr) hu

end OAI.NumberTheory.Beal.Gauss
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Deform
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis Finset
open Real (exp)
open scoped Classical BigOperators

variable {A K ν X J : Type} [Field A] [Field K] [NumberField K] [Finite ν]
  {i : K →+* A} (S : PriceSystem i)
  (w : ν → ℝ) (L : ℝ)

def edge (j : ν) : MvPolynomial (Extra ν) A := MvPolynomial.X (.inl j)
def knob (ν A : Type) [Field A] : MvPolynomial (Extra ν) A := 1 - MvPolynomial.X (.inr ())

theorem close_edge (j : ν) :
    close (edge j : MvPolynomial (Extra ν) A) = MvPolynomial.X j := by
  rw [close,edge,MvPolynomial.eval₂Hom_X']
  rfl

theorem close_knob : close (knob ν A) = 0 := by
  rw [close,knob,map_sub,map_one,MvPolynomial.eval₂Hom_X']
  exact sub_self 1

def size (y : MvPolynomial (Extra ν) A) :=
  S.cold.av (S.arena.eval (put w (-L)) y)

theorem size_mul (x y : MvPolynomial (Extra ν) A) :
    size S w L (x*y) = size S w L x * size S w L y := by
  rw [size,size,size,map_mul,map_mul]

theorem size_add (x y : MvPolynomial (Extra ν) A) :
    size S w L (x+y) ≤ max (size S w L x) (size S w L y) := by
  rw [size,map_add]
  exact S.cold.ultra ..

theorem size_C (x : A) : size S w L (MvPolynomial.C x) ≤ 1 := by
  rw [size,Arena.eval_C,S.cold_emb]
  by_cases hx : x = 0
  · rw [hx,map_zero]; exact zero_le_one
  exact (trivAV_eq_one hx).le

theorem size_edge (j : ν) : size S w L (edge j) = exp (-(w j)) := by
  rw [size,edge,Arena.eval_X,Arena.x,S.generic_cold]
  rfl

theorem edge_ne_zero (j : ν) : S.arena.eval (put w (-L)) (edge j) ≠ 0 :=
  by
    intro hz
    have he := size_edge S w L j
    rw [size,hz,map_zero] at he
    exact (Real.exp_pos _).ne he

theorem size_knob (hL : 0 ≤ L) : size S w L (knob ν A) ≤ exp L := by
  rw [size,knob,map_sub,map_one,sub_eq_add_neg]
  refine (S.cold.ultra ..).trans (max_le ?_ ?_)
  · rw [map_one]
    exact Real.one_le_exp hL
  rw [S.cold.av.map_neg,Arena.eval_X,Arena.x,S.generic_cold]
  change exp (- -L) ≤ exp L
  rw [neg_neg]

theorem perturb_small (hL : 0 ≤ L) {r : MvPolynomial (Extra ν) A}
    (hr : size S w L r ≤ exp (-L)) : size S w L (knob ν A*r) ≤ 1 := by
  rw [size_mul]
  exact (mul_le_mul (size_knob S w L hL) hr (S.cold.av.nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])

theorem tilt (hL : 0 ≤ L) (j k : ν) (c : A) (hc : c ≠ 0 → w k + L ≤ w j) :
    size S w L (knob ν A * edge j * MvPolynomial.C c) ≤ size S w L (edge k) := by
  by_cases he : c = 0
  · rw [he,map_zero,mul_zero,size]
    rw [map_zero,map_zero]
    exact S.cold.av.nonneg _
  rw [size_mul,size_mul,size_edge,size_edge]
  have hk := size_knob S w L hL
  have hh := size_C S w L c
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le) hh
    (S.cold.av.nonneg _) (by positivity)).trans ?_
  rw [mul_one,← Real.exp_add,Real.exp_le_exp]
  linarith only [hc he]

variable [Fintype J] (v : J → ν) (f : J → X → MvPolynomial (Extra ν) A)

def carriers (j : J) (x : X) := edge (v j) * f j x

def blend (j : J) (c : J → A) (r : MvPolynomial (Extra ν) A) (x : X) :=
  carriers v f j x + (knob ν A*r + ∑ k, (knob ν A*edge (v j)*MvPolynomial.C (c k))*f k x)

theorem blend_close (j : J) (c : J → A) (r : MvPolynomial (Extra ν) A) (x : X) :
    close (blend v f j c r x) = MvPolynomial.X (v j) * close (f j x) := by
  simp only [blend,carriers,map_add,map_mul,map_sum,close_edge,close_knob,
    zero_mul,sum_const_zero,add_zero]

theorem blend_mem (j : J) (c : J → A) (r : MvPolynomial (Extra ν) A)
    (hL : 0 ≤ L) (hr : size S w L r ≤ exp (-L))
    (hc : ∀ k, c k ≠ 0 → w (v k) + L ≤ w (v j)) :
    blend v f j c r ∈ envelope S.arena S.cold (put w (-L)) (carriers v f) :=
  (envelope ..).add_mem (envelope_gen _ _ _ _ j)
    (envelope_affine S.arena S.cold (put w (-L)) (carriers v f) (fun k => edge (v k))
      f (fun _ _ => rfl) (fun k => knob ν A*edge (v j)*MvPolynomial.C (c k)) (knob ν A*r)
      (fun k => edge_ne_zero S w L (v k)) (fun k => tilt S w L hL _ _ _ (hc k))
      (perturb_small S w L hL hr))

end OAI.NumberTheory.Beal.Gauss.Deform
end

/-!
# 由整生成构造同一试验的变形样本

所有列的整模型只作一次清分母。右端费用分别在几何冷态和固定
有限位的模拟中比较，后者只留下未缩放的传感器幂腿。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Exchange
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K A : Type} [Field A] [Field K] [NumberField K] [CharZero A] [Algebra.IsAlgebraic ℚ A]
  {i : K →+* A} {S : PriceSystem i}
section
variable {ν X J : Type} [Finite ν] [Fintype X] [Nonempty X] [Fintype J] [Nonempty J]
  (T : Trial A ν X) (g : (K →+* ℂ) → T.S → X → MvPolynomial (Extra ν) A)
  (w : ν → ℝ) (u : (K →+* ℂ) → Extra ν → ℝ)

def integralAt (σ : K →+* ℂ) := Classical.choice (T.clear (g σ))

def change (S : PriceSystem i) (σ : K →+* ℂ) :=
  S.coldPrice (integralAt T g σ).trial (u σ) - S.coldPrice T w

variable {T w} {V : Finset (FinPlace K)} {f : ν → ℝ} {t q : ℝ}
  (ht : 0 < t) (hq : 0 ≤ q) {a : (K →+* ℂ) → ν → ℝ}
  {M L B : (K →+* ℂ) → ℝ} {sign : J → ν → Bool}
  {G : (K →+* ℂ) → T.MatrixCoeff}

def lifted (t : ℝ) (a : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ)
    (σ : K →+* ℂ) := put (a σ) (-(t*M σ))

set_option maxHeartbeats 900000 in
theorem sample {h : Plane} (hh : ∀ s, T.site s = h)
    (hf : Reduced S T t w f) (hb : T.Bounds i (parameters ht hq a V w f) G M L B sign)
    (he : ∀ σ x j, Deform.close (G σ x j) = T.gears.coeff x j)
    (hc : ∀ σ s x, S.cold.av (S.arena.eval (lifted t a M σ) (g σ s x)) ≤ 1)
    (hg : ∀ σ j, (fun x => G σ x j) ∈ envelope S.arena S.cold (lifted t a M σ) (g σ)) :
    Nonempty (Sample S T V w f t q (change T g w (lifted t a M) S) (𝔼 σ, L σ)) := by
  refine ⟨{
    μ := Extra ν
    J := J
    ht := ht
    hq := hq
    w₁ := a
    U := fun σ => (integralAt T g σ).trial
    u := lifted t a M
    G := G
    M := M
    L := L
    B := B
    sign := sign
    reduced := hf
    bounds := hb
    specialize_one := he
    taps := fun _ => rfl
    env := fun _ => rfl
    sim := ?_
    height := le_rfl
    changeAt := fun _ => le_rfl }⟩
  intro σ
  exact (integralAt T g σ).compare (lifted t a M σ) S (lifted t a M σ) (G σ)
    hh (hc σ) (fun j => (envelope_iff ..).mp (hg σ j))

end

variable {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  (Z : Zoom S) (T : ∀ n, Trial A (ν n) (X n))
  (g : ∀ n, (K →+* ℂ) → (T n).S → X n → MvPolynomial (Extra (ν n)) A)
  (w : ∀ n, ν n → ℝ) (u : ∀ n, (K →+* ℂ) → Extra (ν n) → ℝ)

def raw (v : FinPlace K) (σ : K →+* ℂ) : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun j =>
    (Trial.Clearing.raw_body (T := T (Z.b j)) (g := g (Z.b j) σ) S.arena
      (S.lab (Z.cold v j)) (u (Z.b j) σ)).cost (T (Z.b j)).env

theorem change_le [Costs] (hs : S.Valid) (v : FinPlace K) (σ : K →+* ℂ)
    (hc : ∀ᶠ j in Z.U, ∀ s x, (S.lab (Z.cold v j)).av
      (S.arena.eval (u (Z.b j) σ) (g (Z.b j) σ s x)) ≤ 1) :
    Asymptotic.mk Z.U (fun j => change (T (Z.b j)) (g (Z.b j)) (w (Z.b j))
      (u (Z.b j)) S σ) ≤ raw Z T g u v σ - frozen Z T w := by
  unfold change frozen
  rw [mk_sub]
  exact sub_le_sub (Trial.Clearing.zoom_le Z T (fun n => g n σ)
    (fun n => integralAt (T n) (g n) σ) (fun n => u n σ) hs v hc) le_rfl

end OAI.NumberTheory.Beal.Gauss.Exchange
end
end FileGBSim
