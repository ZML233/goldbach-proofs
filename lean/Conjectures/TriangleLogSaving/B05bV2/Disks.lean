import Conjectures.TriangleLogSaving.B05bV2.Start

/-! Regularizing the logarithmic derivative on disks that exhaust the plane. -/

noncomputable section
namespace TLSJoin
open Finset Real Filter Topology Metric

def disk (n : ℕ) : Set ℂ := ball 2 (A n/2)
def ready (n : ℕ) := initial ≤ n ∧ cutoff ≤ band n

theorem ready_event : ∀ᶠ n in atTop, ready n :=
  (eventually_ge_atTop initial).and (band_top.eventually (eventually_ge_atTop _))

theorem disk_two (n : ℕ) : (2:ℂ) ∈ disk n :=
  mem_ball_self (by linarith [A_pos n])

theorem disk_open (n : ℕ) : IsOpen (disk n) := isOpen_ball

theorem disk_cover (s : ℂ) : ∃ n : ℕ, ready n ∧ s ∈ disk n := by
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [ready_event,A_top.eventually (eventually_gt_atTop (2*dist s 2))] with n hn ha
  exact ⟨hn,mem_ball.mpr (by linarith)⟩

theorem disk_bound {n : ℕ} {s : ℂ} (hs : s ∈ disk n) : 2*|s.im| < A n := by
  have hi := Complex.abs_im_le_norm (s-2)
  rw [Complex.sub_im,Complex.im_ofNat,sub_zero] at hi
  have hd := mem_ball.mp hs
  rw [dist_eq_norm] at hd
  linarith

theorem disk_prefix {n : ℕ} {y : ℝ} (hn : ready n) (hs : rho y ∈ disk n)
    (hy : present y) : y ∈ prefixSet n := by
  obtain ⟨i,hi⟩ := hy
  have he := disk_bound hs
  rw [rho_im] at he
  apply prefix_mem.mpr
  refine ⟨i,lt_of_not_ge fun h => ?_,hi⟩
  linarith [A_mono hn.1 h,(block_data hi).2.1,abs_nonneg y]

def tailSeries (n : ℕ) (s : ℂ) := ∑' i, piece s cutoff (i+n)

theorem tail_differentiable {n : ℕ} (hn : ready n) :
    DifferentiableOn ℂ (tailSeries n) (disk n) := by
  have hi (i : ℕ) : n ≤ i+n := by omega
  have hs {s : ℂ} (h : s ∈ disk n) (i : ℕ) :
      2*|s.im| < A (i+n) := (disk_bound h).trans_le (A_mono hn.1 (hi i))
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i z => piece z cutoff (i+n)) ((summable_nat_add_iff n).mpr major_sum)
    ?_ (disk_open n) ?_
  · intro i s h
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum
      (A := fun y z => twist z cutoff y) ?_)
    intro y hy
    have hne : s - rho y ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      subst s
      have hu := hs h i
      rw [rho_im] at hu
      linarith [(block_data hy).2.1,abs_nonneg y]
    exact (differentiableAt_const (wave (y*cutoff))).mul
      ((differentiableAt_id.sub_const (rho y)).inv hne)
  · intro i s h
    exact piece_major (hn.1.trans (hi i)) (hs h i).le
      (major_chord (by linarith [cutoff_ge]) (hn.2.trans (band_mono.monotone (hi i))))

def regular (n : ℕ) (s : ℂ) :=
  -dslope (fun z : ℂ => (2:ℂ)^(1-z)) 1 s +
  (∑ y ∈ prefixSet n, dslope (fun z : ℂ => (x₀:ℂ)^(rho y-z)) (rho y) s) +
  amplitude s * tailSeries n s

theorem subpow_diff {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    Differentiable ℂ (fun z : ℂ => b^(c-z)) :=
  ((differentiable_const c).fun_sub differentiable_id).const_cpow (.inl hb)

theorem regular_diff {n : ℕ} (hn : ready n) :
    DifferentiableOn ℂ (regular n) (disk n) := by
  have h₀ := Complex.ofReal_ne_zero.mpr x₀_pos.ne'
  have ha : Differentiable ℂ amplitude := subpow_diff h₀ _
  have h₁ : Differentiable ℂ (dslope (fun z : ℂ => (2:ℂ)^(1-z)) 1) :=
    fun s => (((subpow_diff (by norm_num : (2:ℂ) ≠ 0) 1).analyticAt s).dslope _).differentiableAt
  have h₂ (y : ℝ) :
      Differentiable ℂ (dslope (fun z : ℂ => (x₀:ℂ)^(rho y-z)) (rho y)) :=
    fun s => (((subpow_diff h₀ (rho y)).analyticAt s).dslope _).differentiableAt
  have h₃ := Differentiable.fun_sum (u := prefixSet n) (fun y _ => h₂ y)
  exact (h₁.neg.add h₃).differentiableOn.add
    (ha.differentiableOn.mul (tail_differentiable hn))

theorem split_series (n : ℕ) (s : ℂ) :
    amplitude s * series s cutoff =
      (∑ y ∈ prefixSet n, mellinMode s y) + amplitude s * tailSeries n s := by
  have hc : 1 ≤ cutoff := by linarith [cutoff_ge]
  rw [series,← (piece_summable s hc).sum_add_tsum_nat_add n,mul_add]
  simp_rw [mellinMode_eq,← Finset.mul_sum,sum_prefix]
  rfl

theorem regular_eq (n : ℕ) {s : ℂ} (hs : s ∈ halfPlane) :
    1/(s-1) - mellin s =
      regular n s + (∑ y ∈ prefixSet n, 1/(s-rho y)) := by
  have h (y : ℝ) :
      dslope (fun z : ℂ => (x₀:ℂ)^(rho y-z)) (rho y) s =
        mellinMode s y - 1/(s-rho y) := by
    rw [dslope_of_ne _ (half_ne_rho hs y),slope_def_field,sub_self,Complex.cpow_zero,
      sub_div,mellinMode]
  rw [mellin_eq hs,split_series n,regular,dslope_of_ne _ (half_ne_one hs),
    slope_def_field,sub_self,Complex.cpow_zero]
  simp_rw [h,Finset.sum_sub_distrib]
  ring

end TLSJoin
