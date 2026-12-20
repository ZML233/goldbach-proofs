import Conjectures.TriangleLogSaving.B05bV2.Bridge

/-! Estimates on a straight section of the sequence of ordinates. -/

noncomputable section
namespace TLSJoin
open Real Finset

def grid (A d : ℝ) (k : ℕ) : ℝ := A + k*d

theorem grid_zero (A d : ℝ) : grid A d 0 = A := by simp [grid]

theorem grid_succ (A d : ℝ) (k : ℕ) :
    grid A d (k+1) = grid A d k + d := by
  unfold grid
  push_cast
  ring

theorem grid_strict (A : ℝ) {d : ℝ} (hd : 0 < d) : StrictMono (grid A d) :=
  strictMono_nat_of_lt_succ (fun k => by rw [grid_succ]; exact lt_add_of_pos_right _ hd)

theorem grid_lower (A : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) : A ≤ grid A d k :=
  le_add_of_nonneg_right (by positivity)

def kernel (A d : ℝ) (m : ℕ) (u : ℝ) : ℂ :=
  ∑ k ∈ range m, wave (grid A d k * u)

theorem kernel_continuous (A d : ℝ) (m : ℕ) : Continuous (kernel A d m) :=
  continuous_finsetSum _ fun _ _ => continuous_wave.comp (continuous_const.mul continuous_id')

theorem kernel_abs (A d : ℝ) (m : ℕ) (u : ℝ) : ‖kernel A d m u‖ ≤ m := by
  unfold kernel
  refine (norm_sum_le _ _).trans ?_
  simp

theorem kernel_mul (A d : ℝ) (m : ℕ) (u : ℝ) :
    kernel A d m u * (1-wave (d*u)) = wave (A*u) - wave (grid A d m*u) := by
  rw [kernel, Finset.sum_mul]
  convert Finset.sum_range_sub' (fun k => wave (grid A d k * u)) m using 1
  · refine sum_congr rfl fun k _ => ?_
    rw [grid_succ, add_mul, wave_add, mul_sub, mul_one]
  · rw [grid_zero]

theorem kernel_bound {d u B : ℝ} (A : ℝ) (m : ℕ)
    (hb : 1 ≤ B * ‖1 - wave (d*u)‖) : ‖kernel A d m u‖ ≤ 2*B := by
  have hn := (pole_control hb).1
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hn)
  rw [← norm_mul, kernel_mul, mul_assoc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_wave, norm_wave]
  linarith

theorem kernel_edges {d u : ℝ} (A : ℝ) (m : ℕ) (hn : 1 - wave (d*u) ≠ 0) :
    kernel A d m u = edge A d u - edge (grid A d m) d u := by
  rw [edge, edge, ← sub_mul, ← kernel_mul, mul_assoc, pole_id _ hn, mul_one]

def smoothEdge (A d : ℝ) (q : ℕ) (u : ℝ) : ℂ :=
  (∑ k ∈ range q, kernel A d k u) / (q:ℂ)

theorem smoothEdge_abs (A d : ℝ) (q : ℕ) (u : ℝ) : ‖smoothEdge A d q u‖ ≤ q := by
  by_cases hq : q = 0
  · simp [hq,smoothEdge]
  rw [smoothEdge, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (q:ℝ))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range q, (q:ℝ) := Finset.sum_le_sum fun k hk =>
      (kernel_abs _ _ _ _).trans (Nat.cast_le.mpr (mem_range.mp hk).le)
    _ = _ := by simp

theorem smoothEdge_sub {d u B : ℝ} (A : ℝ) {q : ℕ} (hq : 0 < q)
    (hb : 1 ≤ B * ‖1 - wave (d*u)‖) :
    ‖smoothEdge A d q u - edge A d u‖ ≤ 2*B^2/q := by
  have hn := (pole_control hb).1
  have he : smoothEdge A d q u - edge A d u =
      -(kernel A d q u * pole (wave (d*u))) / q := by
    rw [smoothEdge]
    simp_rw [kernel_edges A _ hn]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have he' : (∑ k ∈ range q, edge (grid A d k) d u) =
        kernel A d q u * pole (wave (d*u)) := by rw [kernel, Finset.sum_mul]; rfl
    rw [he', ← kernel_edges A q hn]
    have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    field_simp
    ring
  rw [he, norm_div, norm_neg, norm_mul, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sq, ← mul_assoc]
  exact mul_le_mul (kernel_bound A q hb) (pole_control hb).2 (norm_nonneg _)
    (by linarith [(norm_nonneg _).trans (pole_control hb).2])

theorem chord_range {L u a : ℝ} (hL : 0 < L) (ha : 0 < a) (hau : a ≤ u) (hu : u ≤ L-a) :
    1 ≤ (L/a) * ‖1-wave (mesh L*u)‖ := by
  have hd := mesh_pos hL
  have hc := chord (mul_pos hd ha).le
    (mul_le_mul_of_nonneg_left hau hd.le)
    (by rw [← mesh_mul hL, ← mul_sub]; gcongr)
  calc
    1 ≤ (L/a)*(mesh L*a/2) := by
      unfold mesh
      field_simp
      linarith [Real.pi_gt_three]
    _ ≤ _ := by gcongr

theorem chord_period {L u a : ℝ} (k : ℕ) (hL : 0 < L) (ha : 0 < a)
    (hau : k*L+a ≤ u) (hu : u ≤ (k+1:ℝ)*L-a) :
    1 ≤ (L/a) * ‖1-wave (mesh L*u)‖ := by
  have he : wave (mesh L*u) = wave (mesh L*(u-k*L)) := by
    conv => rhs; rw [← wave_period _ k, ← mesh_mul hL]
    congr 1
    ring
  rw [he]
  exact chord_range hL ha (by linarith) (by linarith)

theorem chord_half {L u : ℝ} (hL : 0 < L) (hu : 0 < |u|) (hu' : |u| ≤ L/2) :
    1 ≤ (L/|u|) * ‖1-wave (mesh L*u)‖ := by
  have he : ‖1-wave (mesh L*u)‖ = ‖1-wave (mesh L*|u|)‖ := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, mul_neg, wave_neg]
    simpa using (norm_star (1 - wave (mesh L*u))).symm
  rw [he]
  exact chord_range hL hu le_rfl (by linarith)

end TLSJoin
