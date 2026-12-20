import Conjectures.TriangleLogSaving.B05bV2.Density
import Conjectures.TriangleLogSaving.B05bV2.Twist

/-! Evaluation of the finite averages against integrable test functions. -/

noncomputable section
namespace TLSJoin
open MeasureTheory Real Filter Topology Finset

def mode (y x : ℝ) : ℂ := (x:ℂ)^(rho y-1)

theorem cpow_wave {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (x:ℂ)^(rho y) = (√x:ℂ) * wave (y*log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, wave,
    show √x = exp (log x/2) by rw [exp_half,exp_log hx],
    Complex.ofReal_exp,← Complex.exp_add, rho]
  congr 1
  push_cast
  ring

theorem mode_eq {x : ℝ} (hx : 0 < x) (y : ℝ) :
    mode y x = wave (y*log x) / (√x:ℂ) := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hp := Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos hx).ne'
  have hs : (√x:ℂ)^2 = (x:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt hx.le]
  rw [mode,Complex.cpow_sub _ _ hn,Complex.cpow_one,cpow_wave hx]
  field_simp
  linear_combination wave (y*log x) * hs

def extra (n : ℕ) (φ : ℝ → ℂ) :=
  (∑ k ∈ range (Q n), ∑ j ∈ range k, (φ (yg n j) + φ (-yg n j))) / (Q n:ℂ)

def packet (n : ℕ) (φ : ℝ → ℂ) := (∑ y ∈ prefixSet n, φ y) + extra n φ

theorem mode_pair {x : ℝ} (hx : 0 < x) (y : ℝ) :
    mode y x + mode (-y) x = ((2*(wave (y*log x)).re/√x:ℝ):ℂ) := by
  rw [mode_eq hx,mode_eq hx,← add_div,neg_mul,wave_neg,Complex.star_def,
    Complex.add_conj,Complex.ofReal_div]

theorem mode_block {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ y ∈ block n, mode y x = ((2*(waves n (log x)).re/√x:ℝ):ℂ) := by
  rw [sum_signed,← sum_add_distrib,waves,Complex.re_sum,Finset.mul_sum,Finset.sum_div,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => mode_pair hx i

theorem mode_packet {x : ℝ} (hx : 0 < x) (n : ℕ) :
    packet n (fun y => mode y x) = (osc (averaged n) x:ℂ) := by
  have hg (k : ℕ) :
      ∑ j ∈ range k, (mode (yg n j) x + mode (-yg n j) x) =
      ((2*(kernel (A n) (mesh (L n)) k (log x)).re/√x:ℝ):ℂ) := by
    rw [kernel,Complex.re_sum,Finset.mul_sum,Finset.sum_div,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => mode_pair hx _
  rw [packet,sum_prefix,extra]
  simp_rw [mode_block hx,hg]
  rw [← Complex.ofReal_sum,← Complex.ofReal_sum,← Finset.sum_div,← Finset.mul_sum,
    ← Complex.re_sum,← Finset.sum_div,← Finset.mul_sum,← Complex.re_sum]
  rw [osc,averaged,raw,smoothEdge,Complex.add_re,Complex.div_natCast_re]
  push_cast
  ring

theorem packet_mul (n : ℕ) (φ : ℝ → ℂ) (c : ℂ) :
    packet n (fun y => φ y * c) = packet n φ * c := by
  unfold packet extra
  rw [add_mul,div_mul_eq_mul_div]
  simp only [Finset.sum_mul,add_mul]

theorem packet_integral {μ : Measure ℝ} (n : ℕ) (F : ℝ → ℝ → ℂ)
    (hf : ∀ y, Integrable (F y) μ) :
    Integrable (fun x => packet n (fun y => F y x)) μ ∧
    (∫ x, packet n (fun y => F y x) ∂μ) = packet n (fun y => ∫ x, F y x ∂μ) := by
  have hp := integrable_finsetSum (prefixSet n) (fun y _ => hf y)
  have pair (j : ℕ) : Integrable (fun x => F (yg n j) x + F (-yg n j) x) μ :=
    (hf _).add (hf _)
  have hq (k : ℕ) := integrable_finsetSum (range k)
    (fun j _ => pair j)
  have ht := (integrable_finsetSum (range (Q n)) (fun k _ => hq k)).div_const (Q n:ℂ)
  refine ⟨hp.add ht,?_⟩
  simp only [packet,extra]
  rw [integral_add hp ht,integral_finsetSum _ (fun y _ => hf y),integral_div,
    integral_finsetSum _ (fun k _ => hq k)]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun j _ => pair j)]
  exact Finset.sum_congr rfl fun j _ => integral_add (hf _) (hf _)

def decays (φ : ℝ → ℂ) : Prop :=
  ∃ b C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, b ≤ |y| → ‖φ y‖ ≤ C/|y|

theorem norm_sum_const {α : Type*} (s : Finset α) (φ : α → ℂ) {c : ℝ}
    (h : ∀ y ∈ s, ‖φ y‖ ≤ c) : ‖∑ y ∈ s, φ y‖ ≤ s.card * c := by
  simpa only [sum_const,nsmul_eq_mul] using norm_sum_le_of_le s (n := fun _ => c) h

theorem extra_bound {φ : ℝ → ℂ} {C b : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hf : ∀ y : ℝ, b ≤ |y| → ‖φ y‖ ≤ C/|y|) (hn : initial ≤ n)
    (hb : b ≤ exp (L n/5)) :
    ‖extra n φ‖ ≤ (2*C) * (L n^4 / exp (L n/5)) := by
  let a := exp (L n/5)
  have hp : 0 < a := exp_pos _
  have hq : 0 < (Q n:ℝ) := by exact_mod_cast Q_pos n
  have hj (j : ℕ) : ‖φ (yg n j) + φ (-yg n j)‖ ≤ 2*C/a := by
    have he := (good hn).A_lo.trans (yg_low n j)
    have ha : a ≤ |yg n j| := he.trans (le_abs_self _)
    have ha' : a ≤ |-yg n j| := by rw [abs_neg]; exact ha
    refine (norm_add_le _ _).trans ?_
    have ht (y : ℝ) (hy : a ≤ |y|) : ‖φ y‖ ≤ C/a :=
      (hf y (hb.trans hy)).trans (div_le_div_of_nonneg_left hC hp hy)
    rw [mul_div_assoc]
    linarith [ht _ ha,ht _ ha']
  have hk (k : ℕ) (h : k ∈ range (Q n)) :
      ‖∑ j ∈ range k, (φ (yg n j)+φ (-yg n j))‖ ≤ (Q n:ℝ)*(2*C/a) := by
    refine (norm_sum_const _ _ (fun j _ => hj j)).trans ?_
    rw [card_range]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp h).le) (by positivity)
  rw [extra,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_sum_const _ _ hk) hq.le).trans ?_
  rw [card_range,mul_div_cancel_left₀ _ hq.ne']
  calc
    _ ≤ L n^4 * (2*C/a) := mul_le_mul_of_nonneg_right (Q_hi n) (by positivity)
    _ = _ := by unfold a; ring

theorem extra_zero {φ : ℝ → ℂ} (h : decays φ) :
    Tendsto (fun n => extra n φ) atTop (𝓝 0) := by
  obtain ⟨b,C,hC,hf⟩ := h
  have he : Tendsto (fun n => exp (L n/5)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (L_top.atTop_div_const (by norm_num : (0:ℝ)<5))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hz := (power_div_exp 4 (by norm_num : (0:ℝ)<5)).const_mul (2*C)
  rw [mul_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop initial,he.eventually (eventually_ge_atTop b)]
    with n hn hb using extra_bound hC hf hn hb

theorem finite_limit {μ : Measure ℝ} (ω : ℝ → ℂ) (φ : ℝ → ℂ)
    (hx : ∀ᵐ x ∂μ, x₀ ≤ x)
    (hω : Integrable ω μ)
    (hi : ∀ y, Integrable (fun x => mode y x * ω x) μ)
    (he : ∀ y, (∫ x, mode y x * ω x ∂μ) = φ y)
    (hd : decays φ) :
    Tendsto (fun n => ∑ y ∈ prefixSet n, φ y) atTop
      (𝓝 (∫ x, (osc W x:ℂ)*ω x ∂μ)) := by
  let F := fun (n : ℕ) (x : ℝ) => packet n (fun y => mode y x * ω x)
  have hF (n : ℕ) := packet_integral (μ := μ) n (fun y x => mode y x * ω x) hi
  have hm (n : ℕ) (x : ℝ) (h : x₀ ≤ x) : F n x = (osc (averaged n) x:ℂ)*ω x := by
    unfold F
    rw [packet_mul,mode_packet (x₀_pos.trans_le h)]
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, (osc W x:ℂ)*ω x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (F := F) (fun x => ‖ω x‖)
      (fun n => (hF n).1.aestronglyMeasurable) hω.norm
    · intro n
      filter_upwards [hx] with x h
      rw [hm n x h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (osc_avg_abs n h)
    · filter_upwards [hx] with x h
      simp_rw [hm _ x h]
      exact ((Complex.continuous_ofReal.tendsto _).comp (osc_avg_tendsto h)).mul_const _
  have hsub := hlim.sub (extra_zero hd)
  rw [sub_zero] at hsub
  refine hsub.congr' (Eventually.of_forall fun n => ?_)
  unfold F
  rw [(hF n).2]
  simp only [he,packet,add_sub_cancel_right]

end TLSJoin
