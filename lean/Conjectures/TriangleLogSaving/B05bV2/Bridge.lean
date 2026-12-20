import Conjectures.TriangleLogSaving.B05bV2.Quadratic

/-! A gradual change of mesh between two grids. The offset of the two grids is one eighth
of a mesh, so the mean of the steps has a small explicit correction. -/

noncomputable section
namespace TLSJoin
open Real Finset

def mesh (L : ℝ) := 2 * π / L

def ramp (D d e : ℝ) (m k : ℕ) : ℝ :=
  D + k*d + k*(k+1/4 : ℝ)*((e-d)/m)/2

def step (d e : ℝ) (m k : ℕ) : ℝ :=
  d + (k + 5/8 : ℝ) * ((e-d)/m)

theorem ramp_zero (D d e : ℝ) (m : ℕ) : ramp D d e m 0 = D := by simp [ramp]

theorem ramp_step (D d e : ℝ) (m k : ℕ) :
    ramp D d e m (k+1) = ramp D d e m k + step d e m k := by
  unfold ramp step
  push_cast
  ring

theorem ramp_end (D d e : ℝ) {m : ℕ} (hm : 0 < m) :
    ramp D d e m m = D + m*(d+e)/2 + (e-d)/8 := by
  unfold ramp
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem mesh_pos {L : ℝ} (hL : 0 < L) : 0 < mesh L := by
  unfold mesh; positivity

theorem mesh_bounds {L : ℝ} (hL : 0 < L) : 6/L ≤ mesh L ∧ mesh L ≤ 8/L :=
  ⟨div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hL.le,
    div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hL.le⟩

theorem mesh_mono {L K : ℝ} (hL : 0 < L) (hk : L ≤ K) : mesh K ≤ mesh L :=
  div_le_div_of_nonneg_left (by positivity) hL hk

theorem mesh_mul {L : ℝ} (hL : 0 < L) : mesh L * L = 2*π :=
  div_mul_cancel₀ _ hL.ne'

theorem step_range {d e : ℝ} {m k : ℕ} (he : e ≤ d) (hk : k < m) :
    e ≤ step d e m k ∧ step d e m k ≤ d := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  have ht : (k:ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hw : 0 ≤ (k:ℝ) + 5/8 := by positivity
  unfold step
  have hv : (e-d)/(m:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
  have hu := mul_le_mul_of_nonpos_right (show (k:ℝ) + 5/8 ≤ m by linarith) hv
  rw [mul_div_cancel₀ _ hm.ne'] at hu
  constructor
  · linarith
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hw hv)

theorem step_end {d e : ℝ} {m : ℕ} (hm : 0 < m) :
    step d e m m = e + (5/8) * ((e-d)/m) := by
  unfold step
  rw [add_mul, mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  ring

def edge (D d u : ℝ) : ℂ := wave (D*u) * pole (wave (d*u))

theorem arc_control {L u d : ℝ} (hL : 0 < L) (hu : 0 < u) (hu' : u ≤ 3*L/4)
    (hd : 1/L ≤ d) (hd' : d ≤ mesh L) :
    1 - wave (d*u) ≠ 0 ∧ ‖pole (wave (d*u))‖ ≤ 6*L/u := by
  have hdp := lt_of_lt_of_le (by positivity : 0 < 1/L) hd
  have hdu : d*u ≤ 3*π/2 := by
    have h := mul_le_mul hd' hu' hu.le (mesh_pos hL).le
    linarith [mesh_mul hL]
  have h := chord_small (mul_pos hdp hu).le hdu
  apply pole_control
  calc
    1 = 6*L/u * (1/L * u/6) := by field_simp
    _ ≤ 6*L/u * ‖1-wave (d*u)‖ := by
      gcongr
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hu.le)
        (by norm_num : (0:ℝ) ≤ 6)).trans h

private theorem pole_adjust {x y B d : ℝ} (hB : 0 ≤ B)
    (hx : 1-wave x ≠ 0 ∧ ‖pole (wave x)‖ ≤ B)
    (hy : 1-wave y ≠ 0 ∧ ‖pole (wave y)‖ ≤ B) (hd : |x-y| ≤ d) :
    ‖pole (wave x) - pole (wave y)‖ ≤ d * B^2 := by
  have hd' : 0 ≤ d := (abs_nonneg _).trans hd
  rw [pole_sub _ _ hx.1 hy.1, norm_mul, norm_mul, sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul ((wave_dist_le x y).trans hd) hx.2 (norm_nonneg _) hd')
    hy.2 (norm_nonneg _) (by positivity)

private theorem off_bound {L K u : ℝ} {m : ℕ} (hL : 0 < L) (hK : L ≤ K)
    (hu : 0 < u) (hm : 0 < m) :
    |((mesh K-mesh L)/m)*u| ≤ 8*u/(L*m) := by
  rw [abs_mul, abs_div, abs_of_pos hu, abs_of_pos (by positivity : 0 < (m:ℝ)),
    abs_of_nonpos (sub_nonpos.mpr (mesh_mono hL hK))]
  have h : -(mesh K - mesh L) ≤ 8/L := by
    linarith [(mesh_bounds hL).2,mesh_pos (hL.trans_le hK)]
  calc
    _ ≤ 8 / L / m * u := by gcongr
    _ = _ := by ring

private theorem step_arc {L K : ℝ} {m k : ℕ} (hL : 0 < L)
    (hK : L ≤ K) (hK' : K ≤ 3*L) (hm : 8 ≤ m) (hk : k ≤ m) :
    1 / L ≤ step (mesh L) (mesh K) m k ∧ step (mesh L) (mesh K) m k ≤ mesh L := by
  have hK0 := hL.trans_le hK
  have hlo : 2/L ≤ mesh K := by
    refine le_trans ?_ (mesh_bounds hK0).1
    rw [div_le_div_iff₀ hL hK0]
    linarith
  have hhi := (mesh_bounds hL).2
  have hle := mesh_mono hL hK
  rw [show 2/L = 2*(1/L) by ring] at hlo
  rw [show 8/L = 8*(1/L) by ring] at hhi
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact ⟨(by linarith [(step_range hle hk).1, one_div_pos.mpr hL]), (step_range hle hk).2⟩
  rw [step_end (by omega : 0 < k)]
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hm
  have hn : 0 < (k:ℝ) := by linarith
  have hlo' : -(1/L) ≤ (mesh K-mesh L)/k := by
    rw [le_div_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left hk' (one_div_pos.mpr hL).le, one_div_pos.mpr hL]
  have hhi' : (mesh K-mesh L)/(k:ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
  constructor <;> linarith [one_div_pos.mpr hL]

private theorem quad_cost {L u m : ℝ} (hL : 0 < L) (hu : 1 ≤ u) (hu' : u ≤ 3*L/4)
    (hm : 0 < m) :
    let B := 6*L/u
    let d := 8*u/(L*m)
    4*d*B^3 + m*(5*d^2*B^4) + d*B^2 + d*B^2 ≤ 1000000*L^2/m := by
  have hu0 : 0 < u := by linarith
  intro B d
  have hB : 1 ≤ B := (le_div_iff₀ hu0).2 (by linarith)
  have hd : 0 ≤ d := by unfold d; positivity
  have hsm : d * B^2 ≤ d * B^3 := by gcongr; norm_num
  calc
    _ ≤ 6*d*B^3 + m*(5*d^2*B^4) := by linarith
    _ = 425088 * L^2 / m / u^2 := by unfold d B; field_simp; ring
    _ ≤ 425088 * L^2 / m := div_le_self (by positivity) (one_le_pow₀ hu)
    _ ≤ _ := by gcongr; norm_num

set_option maxHeartbeats 700000 in
theorem bridge (D : ℝ) {L K u : ℝ} {m : ℕ} (hL : 0 < L)
    (hK : L ≤ K) (hK' : K ≤ 3*L) (hm : 8 ≤ m) (hu : 1 ≤ u) (hu' : u ≤ 3*L/4) :
    let v := ramp D (mesh L) (mesh K) m
    ‖(∑ k ∈ range m, wave (v k * u)) + edge (v m) (mesh K) u - edge D (mesh L) u‖ ≤
      1000000 * L^2/m := by
  intro v
  let s := step (mesh L) (mesh K) m
  let V := fun k => wave (v k*u)
  let a := fun k => wave (s k*u)
  let r := wave (((mesh K-mesh L)/m)*u)
  let B := 6*L/u
  let d := 8*u/(L*m)
  have hm0 : 0 < m := by omega
  have hu0 : 0 < u := by linarith
  have hB : 1 ≤ B := (le_div_iff₀ hu0).2 (by linarith)
  have hd : 0 ≤ d := by unfold d; positivity
  have hr := off_bound hL hK hu0 hm0
  have hb (k : ℕ) (hk : k ≤ m) : 1-a k ≠ 0 ∧ ‖pole (a k)‖ ≤ B :=
    arc_control hL hu0 hu' (step_arc hL hK hK' hm hk).1 (step_arc hL hK hK' hm hk).2
  have h₁ := quadratic_bound V a r m B d hB hd ((norm_wave_sub_one_le _).trans hr)
    (fun i => norm_wave _) (fun i => norm_wave _)
    (fun i => by simp only [V, v, a, s, ramp_step, add_mul, wave_add])
    (fun i => by unfold a s r step; rw [← wave_add, Nat.cast_succ]; congr 1; ring) hb
  have hsl : 1/L ≤ mesh K := by
    refine le_trans ?_ (mesh_bounds (hL.trans_le hK)).1
    rw [div_le_div_iff₀ hL (hL.trans_le hK)]
    linarith
  have haux : |(5/8) * (((mesh K-mesh L)/(m:ℝ))*u)| ≤ d := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5/8)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans hr
  have hl : ‖V 0 * pole (a 0) - edge D (mesh L) u‖ ≤ d * B^2 := by
    have he : V 0 = wave (D*u) := by rw [show V 0 = wave (ramp D (mesh L) (mesh K) m 0 * u) from rfl, ramp_zero]
    rw [he, edge, ← mul_sub, norm_mul, norm_wave, one_mul]
    refine pole_adjust (by linarith) (hb 0 (Nat.zero_le m))
      (arc_control hL hu0 hu' (hsl.trans (mesh_mono hL hK)) le_rfl) ?_
    unfold s step
    rw [Nat.cast_zero, zero_add, add_mul, add_sub_cancel_left, mul_assoc]
    exact haux
  have hh : ‖edge (v m) (mesh K) u - V m * pole (a m)‖ ≤ d * B^2 := by
    change ‖wave (v m*u) * pole _ - wave (v m*u)*pole _‖ ≤ _
    rw [← mul_sub, norm_mul, norm_wave, one_mul, norm_sub_rev]
    refine pole_adjust (by linarith) (hb m le_rfl)
      (arc_control hL hu0 hu' hsl (mesh_mono hL hK)) ?_
    unfold s
    rw [step_end hm0, add_mul, add_sub_cancel_left, mul_assoc]
    exact haux
  change ‖(∑ k ∈ range m, V k) + _ - _‖ ≤ _
  rw [show (∑ k ∈ range m, V k) + edge (v m) (mesh K) u - edge D (mesh L) u =
      ((∑ k ∈ range m, V k) + V m * pole (a m) - V 0 * pole (a 0)) +
        (edge (v m) (mesh K) u - V m * pole (a m)) +
        (V 0 * pole (a 0) - edge D (mesh L) u) by ring]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ hh)) hl).trans (quad_cost hL hu hu' (by positivity)))

end TLSJoin
