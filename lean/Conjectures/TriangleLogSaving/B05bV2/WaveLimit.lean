import Conjectures.TriangleLogSaving.B05bV2.Spectrum

/-! Local uniform convergence after averaging the cutoff over a short part of the
following grid. Only the unweighted density needs this averaging. -/

noncomputable section
namespace TLSJoin
open Finset Real Filter Topology

def band (n : ℕ) := 3 * L n / 4
def waves (n : ℕ) (u : ℝ) := ∑ y ∈ positive n, wave (y*u)
def raw (n : ℕ) (u : ℝ) := ∑ i ∈ range n, waves i u
def boundary (n : ℕ) (u : ℝ) := edge (A n) (mesh (L n)) u
def increment (u : ℝ) (n : ℕ) := waves n u + (boundary (n+1) u - boundary n u)
def W (u : ℝ) := boundary 0 u + ∑' n, increment u n
def averaged (n : ℕ) (u : ℝ) :=
  raw n u + smoothEdge (A n) (mesh (L n)) (Q n) u
def cost (n : ℕ) : ℝ := 9000000 / (n+1:ℝ)^2
def remCost (n : ℕ) : ℝ := ∑' i : ℕ, cost (i+n)
def remAvg (n : ℕ) : ℝ := remCost n + 5832 / L n^2

theorem band_mono : StrictMono band := by
  intro a b h
  unfold band
  linarith [L_mono h]

theorem band_top : Tendsto band atTop atTop :=
  (L_top.const_mul_atTop (by norm_num : (0:ℝ)<3)).atTop_div_const (by norm_num)

theorem waves_eq {n : ℕ} (hn : initial ≤ n) (u : ℝ) :
    waves n u = kernel (A n) (mesh (L n)) (M n) u +
      ∑ k ∈ range (J n), wave (yb n k * u) :=
  sum_positive (fun y => wave (y*u)) hn

theorem raw_succ (n : ℕ) (u : ℝ) : raw (n+1) u = raw n u + waves n u :=
  sum_range_succ _ _

theorem sum_cost : Summable cost := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  unfold cost
  simpa [div_eq_mul_inv] using h.mul_left 9000000

theorem remCost_zero : Tendsto remCost atTop (𝓝 0) := tendsto_sum_nat_add _

theorem remAvg_zero : Tendsto remAvg atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := (5832:ℝ)) |>.div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp L_top)
  unfold remAvg
  simpa [Function.comp_def] using remCost_zero.add h

theorem arc_mesh {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ band n) :
    1-wave (mesh (L n)*u) ≠ 0 ∧ ‖pole (wave (mesh (L n)*u))‖ ≤ 6*L n/u :=
  arc_control (L_pos n) (by linarith) hu'
    ((div_le_div_of_nonneg_right (show (1:ℝ) ≤ 6 by norm_num) (L_pos n).le).trans
      (mesh_bounds (L_pos n)).1) le_rfl

theorem increment_bound {n : ℕ} {u : ℝ} (hn : initial ≤ n)
    (hu : 1 ≤ u) (hu' : u ≤ band n) :
    ‖increment u n‖ ≤ cost n := by
  have hb := bridge (D n) (L_pos n) (L_mono.monotone (Nat.le_succ n))
    (L_grow n).2 (J_ge n) hu hu'
  have he : grid (A n) (mesh (L n)) (M n) = D n := (good hn).yg_end
  have hd : ramp (D n) (mesh (L n)) (mesh (L (n+1))) (J n) (J n) = A (n+1) := yb_end n
  dsimp only at hb
  rw [hd] at hb
  rw [increment, waves_eq hn, kernel_edges _ _ (arc_mesh hu hu').1, he, boundary, boundary]
  refine le_trans (le_of_eq ?_) (hb.trans ?_)
  · unfold yb
    congr 1
    ring
  · have hJ : 0 < (J n:ℝ) := by exact_mod_cast J_pos n
    rw [cost,div_le_div_iff₀ hJ (by positivity)]
    linarith [J_lo n]

theorem inc_summable {u : ℝ} (hu : 1 ≤ u) : Summable (increment u) := by
  apply Summable.of_norm_bounded_eventually sum_cost
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop initial,band_top.eventually (eventually_ge_atTop u)]
    with n hn hu' using increment_bound hn hu hu'

theorem W_series {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    W u = raw n u + boundary n u + ∑' i, increment u (i+n) := by
  rw [W, ← (inc_summable hu).sum_add_tsum_nat_add n]
  simp only [increment,sum_add_distrib,sum_range_sub (fun i => boundary i u),raw]
  abel

theorem W_error {n : ℕ} {u : ℝ} (hn : initial ≤ n) (hu : 1 ≤ u)
    (hu' : u ≤ band n) :
    ‖W u - (raw n u + boundary n u)‖ ≤ remCost n := by
  rw [W_series hu n,add_sub_cancel_left]
  have hs := (summable_nat_add_iff n).mpr (inc_summable hu)
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine Summable.tsum_le_tsum ?_ hs.norm ((summable_nat_add_iff n).mpr sum_cost)
  intro i
  have hi : n ≤ i + n := by omega
  exact increment_bound (hn.trans hi) hu (hu'.trans (band_mono.monotone hi))

theorem boundary_norm {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ band n) :
    ‖boundary n u‖ ≤ 6*L n/u := by
  rw [boundary,edge,norm_mul,norm_wave,one_mul]
  exact (arc_mesh hu hu').2

theorem average_error {n : ℕ} {u : ℝ} (hn : initial ≤ n) (hu : 1 ≤ u)
    (hu' : u ≤ band n) :
    ‖W u - averaged n u‖ ≤ remAvg n := by
  have hl := L_pos n
  have hm := arc_mesh hu hu'
  have hB : 1 ≤ (6*L n)*‖1-wave (mesh (L n)*u)‖ := by
    have h := (hm.2.trans (div_le_self (by positivity) hu))
    rw [pole,norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hm.1)] at h
    exact h
  have hsm := smoothEdge_sub (A n) (Q_pos n) hB
  refine (norm_sub_le_norm_sub_add_norm_sub _ (raw n u + boundary n u) _).trans
    (add_le_add (W_error hn hu hu') ?_)
  rw [averaged,add_sub_add_left_eq_sub,norm_sub_rev]
  refine hsm.trans ?_
  have hq : 0 < (Q n:ℝ) := by exact_mod_cast Q_pos n
  rw [div_le_div_iff₀ hq (by positivity)]
  linarith [Q_lo n]

theorem averaged_continuous (n : ℕ) : Continuous (averaged n) := by
  have hr : Continuous (raw n) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun y _ =>
      continuous_wave.comp (continuous_const.mul continuous_id')
  exact hr.add ((continuous_finsetSum _ fun _ _ => kernel_continuous _ _ _).div_const _)

theorem averaged_uniform (b : ℝ) :
    TendstoUniformlyOn averaged W atTop (Set.Icc 1 b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop initial, band_top.eventually (eventually_ge_atTop b),
      remAvg_zero.eventually_lt_const hε] with n hn hb h u hu
  rw [dist_eq_norm]
  exact (average_error hn hu.1 (hu.2.trans hb)).trans_lt h

theorem averaged_tendsto {u : ℝ} (hu : 1 ≤ u) :
    Tendsto (fun n => averaged n u) atTop (𝓝 (W u)) :=
  (averaged_uniform u).tendsto_at ⟨hu,le_rfl⟩

theorem W_continuous (b : ℝ) : ContinuousOn W (Set.Icc 1 b) :=
  (averaged_uniform b).continuousOn
    (Eventually.of_forall (fun n => (averaged_continuous n).continuousOn)).frequently

end TLSJoin
