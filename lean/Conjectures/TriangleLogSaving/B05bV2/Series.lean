import Conjectures.TriangleLogSaving.B05bV2.Packet
import Conjectures.TriangleLogSaving.B05bV2.Window

/-! Sharp truncations of the primitive and locally uniform bounds for continuation. -/

noncomputable section
namespace TLSJoin
open Finset Real Filter Topology

def part (s : ℂ) (u t : ℝ) (n : ℕ) : ℂ :=
  ∑ y ∈ block n, if |y| ≤ t then twist s u y else 0

def piece (s : ℂ) (u : ℝ) (n : ℕ) : ℂ := ∑ y ∈ block n, twist s u y

def series (s : ℂ) (u : ℝ) : ℂ := ∑' n, piece s u n

def major (n : ℕ) : ℝ := 200 * (L n^4 / exp (L n/5))

theorem major_pos (n : ℕ) : 0 < major n := by
  have := L_pos n
  unfold major
  positivity

theorem major_sum : Summable major := (summable_power_div_exp 4
  (by norm_num : (0:ℝ)<5)).mul_left _

theorem part_eq (s : ℂ) (u : ℝ) {n : ℕ} {t : ℝ} (ht : A (n+1) ≤ t) :
    part s u t n = piece s u n :=
  sum_congr rfl fun _ hy => ite_eq_left (((block_data hy).2.2.le).trans ht)

theorem grid_filter (n : ℕ) {ε : ℝ} (he : |ε| = 1) (t : ℝ) :
    ∃ k, (range (M n)).filter (fun i => |ε * yg n i| ≤ t) = range k := by
  let S := (range (M n)).filter (fun i => |ε * yg n i| ≤ t)
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨0,h.trans range_zero.symm⟩
  refine ⟨S.max' h + 1,?_⟩
  change S = _
  ext i
  rw [mem_range,Nat.lt_succ_iff]
  constructor
  · exact fun hi => S.le_max' i hi
  · intro hi
    have hm := mem_filter.mp (S.max'_mem h)
    refine mem_filter.mpr ⟨mem_range.mpr (hi.trans_lt (mem_range.mp hm.1)),?_⟩
    refine le_trans ?_ hm.2
    rw [abs_mul,abs_mul,he,abs_of_pos ((A_pos n).trans_le (yg_low n i)),
      abs_of_pos ((A_pos n).trans_le (yg_low n _)),one_mul,one_mul]
    exact (yg_mono n).monotone hi

private theorem positive_part {s : ℂ} {n : ℕ} (hn : initial ≤ n)
    (hs : 2*|s.im| ≤ A n) {u B ε : ℝ}
    (hb : 1 ≤ B*‖1-wave (mesh (L n)*u)‖) (he : |ε| = 1) (t : ℝ) :
    ‖∑ y ∈ positive n, (if |ε*y| ≤ t then twist s u (ε*y) else 0)‖ ≤
      8*B/A n + J n * (2/A n) := by
  rw [sum_positive _ hn]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨k,hk⟩ := grid_filter n he t
    rw [← sum_filter,hk]
    exact twist_grid he (A_pos n) (mesh_pos (L_pos n)) hs hb k
  · conv => rhs; rw [← card_range (J n)]
    apply norm_sum_const
    intro i hi
    have hw : A n ≤ |ε*yb n i| := by
      rw [abs_mul,he,one_mul]
      exact ((good hn).A_lt_D.le.trans (yb_low _ (mem_range.mp hi).le)).trans (le_abs_self _)
    split
    · exact (twist_small ((A_pos _).trans_le hw) (hs.trans hw)).trans
        (div_le_div_of_nonneg_left (by norm_num) (A_pos n) hw)
    · rw [norm_zero]
      exact div_nonneg (by norm_num) (A_pos n).le

theorem part_bound {s : ℂ} {n : ℕ} (hn : initial ≤ n)
    (hs : 2*|s.im| ≤ A n) {u B : ℝ}
    (hb : 1 ≤ B*‖1-wave (mesh (L n)*u)‖) (t : ℝ) :
    ‖part s u t n‖ ≤ 16*B/A n + 4*J n/A n := by
  have h₁ := positive_part hn hs hb (show |(1:ℝ)|=1 by norm_num) t
  have h₂ := positive_part hn hs hb (show |(-1:ℝ)|=1 by norm_num) t
  simp only [one_mul] at h₁
  simp only [neg_one_mul] at h₂
  rw [part, sum_signed]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem part_major {s : ℂ} {n : ℕ} (hn : initial ≤ n)
    (hs : 2*|s.im| ≤ A n) {u : ℝ}
    (hb : 1 ≤ 6*L n*‖1-wave (mesh (L n)*u)‖) (t : ℝ) :
    ‖part s u t n‖ ≤ major n := by
  refine (part_bound hn hs hb t).trans ?_
  have hl := L_pos n
  have hlp : L n ≤ L n^4 := by
    simpa using pow_le_pow_right₀ (by linarith [L_ge n] : 1 ≤ L n) (by decide : 1 ≤ 4)
  rw [← add_div,major,← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by linarith [J_poly n]) (exp_pos _) (good hn).A_lo

theorem piece_major {s : ℂ} {n : ℕ} (hn : initial ≤ n)
    (hs : 2*|s.im| ≤ A n) {u : ℝ}
    (hb : 1 ≤ 6*L n*‖1-wave (mesh (L n)*u)‖) :
    ‖piece s u n‖ ≤ major n := by
  rw [← part_eq s u (le_refl (A (n+1)))]
  exact part_major hn hs hb _

theorem major_chord {u : ℝ} {n : ℕ} (hu : 1 ≤ u) (hu' : u ≤ band n) :
    1 ≤ 6*L n * ‖1-wave (mesh (L n)*u)‖ := by
  have h := arc_mesh hu hu'
  have hp := h.2.trans (div_le_self (by linarith [L_pos n]) hu)
  rwa [pole,norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr h.1)] at hp

theorem A_top : Tendsto A atTop atTop := by
  have he : Tendsto (fun n => exp (L n/5)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (L_top.atTop_div_const (by norm_num : (0:ℝ)<5))
  exact tendsto_atTop_mono' atTop (good_event.mono fun _ h => h.A_lo) he

theorem part_event (s : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ n in atTop, ∀ t, ‖part s u t n‖ ≤ major n := by
  filter_upwards [eventually_ge_atTop initial,A_top.eventually (eventually_ge_atTop (2*|s.im|)),
    band_top.eventually (eventually_ge_atTop u)] with n hn hs hb
  exact part_major hn hs (major_chord hu hb)

theorem piece_summable (s : ℂ) {u : ℝ} (hu : 1 ≤ u) : Summable (piece s u) := by
  apply Summable.of_norm_bounded_eventually major_sum
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [part_event s hu] with n h
  rw [← part_eq s u (le_refl (A (n+1)))]
  exact h _

theorem prefix_series (s : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    Tendsto (fun n => ∑ y ∈ prefixSet n, twist s u y) atTop (𝓝 (series s u)) := by
  simp_rw [sum_prefix]
  exact (piece_summable s hu).hasSum.tendsto_sum_nat

theorem trunc_as_sum (s : ℂ) (u t : ℝ) :
    ∑ y ∈ trunc t, twist s u y = ∑' n, part s u t n := by
  rw [trunc,sum_filter,sum_prefix]
  symm
  apply tsum_eq_sum
  intro n hn
  apply Finset.sum_eq_zero
  intro y hy
  refine ite_eq_right fun h => hn (mem_range.mpr (Nat.cast_lt (α := ℝ) |>.mp ?_))
  exact (block_index hy).trans_le ((mul_le_mul_of_nonneg_left h (by norm_num)).trans
    (Nat.le_ceil _))

theorem trunc_series (s : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    Tendsto (fun t => ∑ y ∈ trunc t, twist s u y) atTop (𝓝 (series s u)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (part_event s hu)
  let b : ℕ → ℝ := fun n =>
    if N ≤ n then major n else ∑ y ∈ block n, ‖twist s u y‖
  have hs : Summable b := major_sum.congr_atTop (by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [show b n = _ from ite_eq_left hn])
  have hb (t : ℝ) (n : ℕ) : ‖part s u t n‖ ≤ b n := by
    unfold b
    split
    · exact hN _ ‹_› t
    · refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
      split
      · exact le_rfl
      · exact (norm_zero.trans_le (norm_nonneg _))
  simp_rw [trunc_as_sum]
  exact tendsto_tsum_of_dominated_convergence (f := part s u) (g := piece s u)
    hs (fun n => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (A (n+1))] with t ht
      exact (part_eq s u ht).symm)) (Eventually.of_forall hb)

end TLSJoin
