import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Staircase
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Base

namespace Winding
open Real Finset Filter
open scoped Topology
noncomputable section

lemma transition_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |iteratedDeriv j smoothTransition x| ≤ C := by
  have ht : ContDiff ℝ j smoothTransition := smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ht.continuous_iteratedDeriv' j).continuousOn
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro x
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · exact (show |iteratedDeriv j smoothTransition x| ≤ C by
      simpa only [Real.norm_eq_abs] using hC x h).trans (le_max_right _ _)
  apply le_trans _ (le_max_left _ _)
  rw [Set.mem_Icc,not_and_or,not_le,not_le] at h
  rcases h with h|h
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds h] with y hy
      exact smoothTransition.zero_of_nonpos hy.le
    rw [he.iteratedDeriv_eq j,iteratedDeriv_const]
    simp
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds h] with y hy
      exact smoothTransition.one_of_one_le hy.le
    rw [he.iteratedDeriv_eq j,iteratedDeriv_const]
    split <;> norm_num

lemma step_diff (j : ℕ) (L ω : ℝ) (i : ℤ) (x : ℝ) :
    iteratedDeriv j (step L ω i) x =
      (L^3)^j * iteratedDeriv j smoothTransition (L^3 * (x - center ω i)) := by
  have ht : ContDiff ℝ j smoothTransition := smoothTransition.contDiff
  unfold step
  rw [iteratedDeriv_comp_sub_const j (fun v => smoothTransition (L^3*v)),
    iteratedDeriv_comp_const_mul ht]

lemma stairs_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (L ω : ℝ), 1000 ≤ ω → ω ≤ L →
    ∀ x, |iteratedDeriv j (stairs L ω) x| ≤ C * L^(3*j+1) := by
  obtain ⟨C,hC,h⟩ := transition_bound j
  refine ⟨2*π*3*C, by positivity, ?_⟩
  intro L ω hw hu x
  have lp : 0 < L := by linarith
  have hd : ∀ i ∈ turns ω, ContDiffAt ℝ j (step L ω i) x :=
    fun i _ => (step_smooth L ω i j).contDiffAt
  unfold stairs
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sum hd,abs_mul,
    abs_of_pos (by positivity : 0 < 2*π)]
  have hstep (i : ℤ) : |iteratedDeriv j (step L ω i) x| ≤ (L^3)^j*C := by
    rw [step_diff,abs_mul,abs_of_pos (by positivity : 0 < (L^3)^j)]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  calc
    _ ≤ 2*π * ∑ i ∈ turns ω, |iteratedDeriv j (step L ω i) x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 2*π * ∑ _i ∈ turns ω, (L^3)^j*C :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hstep i)) (by positivity)
    _ = 2*π * (((turns ω).card:ℝ) * ((L^3)^j*C)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*π * (3*L * ((L^3)^j*C)) := by
      have hc : ((turns ω).card:ℝ) ≤ 3*L := by linarith [turns_card hw]
      gcongr
    _ = 2*π*3*C * L^(3*j+1) := by rw [pow_succ L (3*j),pow_mul]; ring

lemma wave_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ Set.Icc π (4*π), |iteratedDeriv j baseWave x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := π) (b := 4*π)).exists_bound_of_continuousOn
    ((baseWave_smooth j).continuous_iteratedDeriv' j).continuousOn
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun x hx => le_trans ?_ (le_max_right _ _)⟩
  simpa only [Real.norm_eq_abs] using hC x hx

/- For the first two derivatives a small absolute bound relative to X
suffices to control the scan speed, including on the transitions. -/
def Slow (X L ω : ℝ) : Prop :=
  ∀ x, |deriv (stairs L ω) x| ≤ X/1000 ∧
    |iteratedDeriv 2 (stairs L ω) x| ≤ X/1000

lemma slow_threshold : ∃ H : ℝ, ∀ {X L ω r : ℝ}, Size X L ω r → H ≤ L → Slow X L ω := by
  obtain ⟨A,ha,hA⟩ := stairs_bound 1
  obtain ⟨B,hb,hB⟩ := stairs_bound 2
  refine ⟨max (1000*A) (1000*B), ?_⟩
  intro X L ω r s h x
  obtain ⟨hl,hu⟩ := max_le_iff.mp h
  have lp := s.lp
  have h₁ := hA L ω s.wl s.wu x
  rw [iteratedDeriv_one] at h₁
  refine ⟨h₁.trans ?_,(hB L ω s.wl s.wu x).trans ?_⟩
  · change A * L^4 ≤ X/1000
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^4),
      s.low (j := 5) (by decide)]
  · change B * L^7 ≤ X/1000
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ L^7),
      s.low (j := 8) (by decide)]

end
end Winding
