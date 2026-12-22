import Mathlib
import Conjectures.Erdos.P436.C66Gram

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Ladder.Native
noncomputable section
open Filter
namespace Chowla.Ladder
open Direct Wave

def LocalDecay (A : Source) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ D : ℕ, ∀ᶠ d in arrays, ∀ x h : ℕ, d.x = (x:ℝ) →
    D ≤ h → h ≤ x → @mean _ (Chowla.Signal.profile d.sig) A.system x h ≤ b

theorem intrinsic_source (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ SmallApprox A.system ∧ LocalDecay A := by
  obtain ⟨A,κ,hκ,hi,hA,q,hq,hN⟩ := exists_source s hs δ hδ
  have hI : Minimax.InverseFamily NativeWord :=
    ⟨fun _ _ _ h => h.bound, exists_intrinsic_inverse⟩
  obtain ⟨ha,t,ht,h⟩ := Minimax.estimates_of_intrinsic_source hs hA hN hI
    (Minimax.all_comparisons s q hq)
  have hm := Terminal.terminal_estimate hGRH s q A hs hq hN
  refine ⟨A,κ,hκ,hi,hA,ha,fun b hb => ?_⟩
  let c := min t (1/2)
  have hc : 0 < c := lt_min ht (by norm_num)
  have hc' : c < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  exact local_of_marked (theta_of_grh hGRH) hA.waveNets (h c hc (min_le_left ..))
    hm hc hc' (fun _ h _ hz => A.system.rotate _ hz h) hb

end Chowla.Ladder
end

-- Chowla.Waves.Scalar
noncomputable section
open Filter Finset
namespace Chowla.Wave
open Law Ladder

def Transfer (u : Cut) : Prop :=
  ∀ A : Source, LocalDecay A → Local u A.system

theorem scalar (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (u : Cut) (ht : Transfer u) (s : Finset ℕ) (hs : s.Nonempty) :
    correlation u s = 0 := by
  refine shifted u (Prefix.ordinary_recovery u) ?_ s hs
  intro j hj δ hδ
  obtain _|k := j
  · omega
  obtain ⟨A,κ,hκ,hi,hA,ha,hh⟩ := intrinsic_source hGRH k (by omega) δ hδ
  exact ⟨κ,A,hκ,(eventually_gt_atTop 0).mono hi,
    marked_of_plain (plain_of_local (ht A hh)) (change (theta_of_grh hGRH) hA.gram ha)⟩

end Chowla.Wave
end

-- Chowla.Projection.Local
noncomputable section
open Finset Filter
namespace Chowla.Projection
open Levels Ladder Wave Law Tuning

def UniformLocal (X : ℕ → ℝ) (s : ℕ → Signal) (W : Waves) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ a b : ℝ, 0 < a → 0 < b →
    ∀ᶠ i in atTop, ∀ x : ℕ, a*X i ≤ x → (x:ℝ) ≤ b*X i → @Ladder.mean _ (Chowla.Signal.profile (s i)) W x h ≤ ε

variable {X : ℕ → ℝ} {s : ℕ → Signal} {z : ℕ → ℕ → ℂ}
    {a b ε : ℝ} {A : Source} {W : Waves}

theorem uniform_of_arrays (hs : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays)
    (h : LocalDecay A) : UniformLocal X s A.system := by
  intro ε he
  obtain ⟨D,hD⟩ := h ε he
  have ht : Tendsto X atTop atTop := base_large.comp hs
  filter_upwards [eventually_ge_atTop D] with h hh a b ha hb
  filter_upwards [hs.eventually (comparable hD ha hb),
    (ht.const_mul_atTop ha).eventually_ge_atTop (h:ℝ)] with i hi hx x hl hu
  exact hi _ hl hu x h rfl hh (by exact_mod_cast hx.trans hl)

lemma total_drift (hX : Tendsto X atTop atTop) (hs : Slow X z)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (h : ℕ) :
    ∀ᶠ i in atTop, ∀ x : ℕ, a*X i ≤ x → (x:ℝ) ≤ b*X i →
      (∑ u ∈ Ico x (2*x), drift (z i) u h) ≤ (x:ℝ)*h*ε := by
  filter_upwards [(range h).eventually_all.mpr
      (fun j _ => hs j (2*b) (by positivity) (ε*a) (by positivity)),
      hX.eventually_gt_atTop 0] with i hi hx x hl hu
  have hpos : 0 < x := by
    have : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) hl
    exact_mod_cast this
  simp only [drift,sum_Ico_eq_sum_range (fun n => ‖z i n - z i _‖),Nat.add_sub_cancel_left]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => ε*x) (fun j hj => ?_)).trans (by simp; exact le_of_eq (by ring))
  have h₁ := hi j hj (2*x) (by push_cast; linarith)
  refine (sum_le_sum_of_subset_of_nonneg (s := Ico x (2*x)) (t := Ioc 0 (2*x))
    (f := fun u => ‖z i (u+j) - z i u‖)
    (by intro n hn; simp only [mem_Ico] at hn; exact mem_Ioc.mpr ⟨hpos.trans_le hn.1,hn.2.le⟩)
    (fun _ _ _ => norm_nonneg _)).trans (h₁.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl he.le

theorem projected_local (hs : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays)
    (hz : ∀ i n, ‖z i n‖ = 1) (hsl : Slow X z) (hh : LocalDecay A) :
    UniformLocal X (fun i => realSignal (read (s i) (z i)) (read_unit (s i) (hz i))) A.system := by
  intro ε he
  have hd : 0 < ε/3 := by positivity
  have ht : Tendsto X atTop atTop := base_large.comp hs
  filter_upwards [uniform_of_arrays hs hh _ hd,uniform_of_arrays (mirror_tendsto hs) hh _ hd,
    eventually_gt_atTop 0] with h h₁ h₂ hp a b ha hb
  filter_upwards [h₁ a b ha hb,h₂ a b ha hb,total_drift ht hsl ha hb hd h,
    ht.eventually_gt_atTop 0] with i hi hi' hv ht' x hl hu
  have hx : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hxh : 0 < (x:ℝ)*h := by positivity
  have h₃ := (div_le_iff₀ hxh).mp (hi x hl hu)
  have h₄ := (div_le_iff₀ hxh).mp (hi' x hl hu)
  apply (div_le_iff₀ hxh).mpr
  refine (sum_le_sum (s := Ico x (2*x)) fun u _ => projected_peak (s i) (hz i) A.system u h).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [h₃,h₄,hv x hl hu]

end Chowla.Projection
end

-- Chowla.Projection.Cut
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Projection
open Levels Ladder Wave Law

theorem fibre_eventually (N k : ℕ → ℕ) {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ n in atTop, N (k n) = n → p (k n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop ((range M).sup N)] with n hn he
  apply hM
  by_contra! h
  have hh := le_sup (f := N) (mem_range.mpr h)
  omega

theorem tendsto_fibres {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {F : ℕ → ℝ}
    (h : ∀ k : ℕ → ℕ, ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 0) ∧
      ∀ n, N (k n) = n → G n = F (k n)) :
    Tendsto F atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let bad := fun n i => N i = n ∧ ¬dist (F i) 0 < ε
  have pick (n) : ∃ i, (∃ j, bad n j) → bad n i := by
    by_cases h : ∃ j, bad n j
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose k hk using pick
  obtain ⟨G,hG,he⟩ := h k
  filter_upwards [hN.eventually (Metric.tendsto_nhds.mp hG ε hε)] with i hi
  by_contra hh
  obtain ⟨hk',hv⟩ := hk (N i) ⟨i,rfl,hh⟩
  rw [he _ hk'] at hi
  exact hv hi

def chooseRow (N k : ℕ → ℕ) (y : Obs) : Obs :=
  fun n => if N (k n) = n then y (k n) else fun _ => 0

theorem choose_bound {y : Obs} (hy : UnitBound y) (N k : ℕ → ℕ) :
    UnitBound (chooseRow N k y) := by
  intro n m
  unfold chooseRow
  split
  · exact hy ..
  · simp

def Dilates (y : Obs) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop, ∀ n, y i (d*n) = L d * y i n

theorem choose_dilates {y : Obs} (hy : Dilates y) (N k : ℕ → ℕ) :
    Dilates (chooseRow N k y) := by
  intro d hd
  filter_upwards [fibre_eventually N k (hy d hd)] with n hn m
  unfold chooseRow
  split
  next he => exact hn he m
  next => simp

theorem mean_zero {y : ℕ → ℝ} (hy : ∀ n, |y n| ≤ 1) (he : y = fun _ => 0)
    (W : Waves) (x h : ℕ) :
    @Ladder.mean _ (Chowla.Signal.profile (realSignal y hy)) W x h ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply @sum_peak_le _ (Chowla.Signal.profile (realSignal y hy)) W h 0
  intro A _
  have he' (n : ℕ) : @plain _ (Chowla.Signal.profile (realSignal y hy)) n = 0 := by
    change @signalAt _ (Chowla.Signal.profile (realSignal y hy)) n = 0
    rw [real_at,he]
    simp
  simp only [corr,he',zero_mul,sum_const_zero,norm_zero,le_refl]

theorem choose_local {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {t : ℝ} (ht : 0 < t) (k : ℕ → ℕ) {y : Obs} (hy : UnitBound y)
    {W : Waves} (h : UniformLocal X (fun i => realSignal (y i) (hy i)) W) :
    let N := fun i => ⌊t * X i⌋₊
    let v := chooseRow N k y
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, Across fun n x =>
      @Ladder.mean _ (Chowla.Signal.profile (realSignal (v n) (choose_bound hy N k n))) W ⌈x⌉₊ h ≤ ε := by
  intro N v ε he
  filter_upwards [h ε he] with H hH a b ha hb
  filter_upwards [fibre_eventually N k (hH (a*t/2) ((b+1)*t) (by positivity) (by positivity)),
    fibre_eventually N k (hX.eventually_ge_atTop 0),eventually_ge_atTop 1] with n hn hx h1 x hl hu
  by_cases hne : N (k n) = n
  · have hg : v n = y (k n) := ite_eq_left hne
    have heq : realSignal (v n) (choose_bound hy N k n) = realSignal (y (k n)) (hy (k n)) :=
      by simp only [realSignal,hg]
    refine (congrArg (fun s : Signal => @Ladder.mean s.phase s.profile W ⌈x⌉₊ H) heq).trans_le ?_
    apply hn hne
    · have hx' : t * X (k n) < (n:ℝ)+1 := by
        have hlt := Nat.lt_floor_add_one (t * X (k n))
        change _ < (N (k n):ℝ) + 1 at hlt
        rwa [hne] at hlt
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h1
      exact le_trans (by nlinarith) (hl.trans (Nat.le_ceil x))
    · have hx' := Nat.floor_le (mul_nonneg ht.le (hx hne))
      change (N (k n):ℝ) ≤ _ at hx'
      rw [hne] at hx'
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h1
      have h₂ := Nat.ceil_lt_add_one (le_trans (by positivity) hl)
      nlinarith
  · exact (mean_zero _ (show v n = fun _ => 0 from ite_eq_right hne) W _ _).trans he.le

end Chowla.Projection
end

-- Chowla.Projection.Prefix
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Projection
open Levels Ladder Wave Law

def moment (y : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℝ) (N : ℕ) :=
  (∑ x ∈ Ioc 0 N, g x * ∏ j ∈ s, y (x+j)) / (N : ℝ)

variable {g : ℕ → ℝ} {P : ℕ} {s : Finset ℕ} {y : Obs} {X : ℕ → ℝ}

theorem integer_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hy : UnitBound y) (hd : Dilates y)
    (hc : ∀ A : Source, LocalDecay A →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, Across fun n x =>
        @Ladder.mean _ (Chowla.Signal.profile (realSignal (y n) (hy n))) A.system ⌈x⌉₊ h ≤ ε)
    (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun N => moment (y N) s g N) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u : Cut := ⟨U,hU,y,hy,hd⟩
  have ht : Transfer u := hc
  have h₁ := periodic_moment (g := fun _ n => g n) u (scalar hGRH u ht) s hs
    (fun _ => hg) hp (fun _ => hper)
  have h₂ := tendsto_I u 1 ((show Bdd (fun _ n => g n) from ⟨1,fun _ => hg⟩).mul
    (u.unit_y.prod_shifts s).bdd)
  rw [h₁] at h₂
  refine h₂.congr (fun N => ?_)
  rw [raw,one_mul,moment]
  congr 1
  refine sum_bij (fun n _ => n+1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_range] at hn
    exact mem_Ioc.mpr (by omega)
  · intro i _ j _ he
    omega
  · intro n hn
    rw [mem_Ioc] at hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro n _
    rfl

theorem real_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : UnitBound y) (hd : Dilates y)
    (hc : ∀ A : Source, LocalDecay A →
      UniformLocal X (fun i => realSignal (y i) (hy i)) A.system)
    {t : ℝ} (ht : 0 < t) (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun i => moment (y i) s g ⌊t * X i⌋₊) atTop (𝓝 0) := by
  let N := fun i => ⌊t * X i⌋₊
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (hX.const_mul_atTop ht)
  apply tendsto_fibres hN
  intro k
  let v := chooseRow N k y
  refine ⟨fun n => moment (v n) s g n, integer_moment hGRH (choose_bound hy N k)
    (choose_dilates hd N k) (fun A he => choose_local hX ht k hy (hc A he))
    hs hg hp hper,?_⟩
  intro n hn
  have hv : v n = y (k n) := ite_eq_left hn
  change moment (v n) s g n = moment (y (k n)) s g (N (k n))
  rw [hv,hn]

theorem projected_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    {f : ℕ → Signal} {z : ℕ → ℕ → ℂ}
    (hf : Tendsto (fun i => (⟨f i,X i⟩ : Spot)) atTop arrays)
    (hz : ∀ i n, ‖z i n‖ = 1) (hsl : Tuning.Slow X z)
    (hd : Dilates (fun i => read (f i) (z i)))
    {t : ℝ} (ht : 0 < t) (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun i => moment (read (f i) (z i)) s g ⌊t * X i⌋₊) atTop (𝓝 0) :=
  real_moment hGRH (base_large.comp hf) (fun i => read_unit _ (hz i)) hd
    (fun _ he => projected_local hf hz hsl he) ht hs hg hp hper

end Chowla.Projection
end
