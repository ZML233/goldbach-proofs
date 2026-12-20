import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Turns

namespace Winding
open Real Finset Filter
open scoped Topology
noncomputable section

def center (ω : ℝ) (i : ℤ) := 2*π*exp (wall i / ω)
def step (L ω : ℝ) (i : ℤ) (x : ℝ) := smoothTransition (L^3 * (x - center ω i))
def stairs (L ω x : ℝ) := 2*π * ∑ i ∈ turns ω, step L ω i x

lemma step_smooth (L ω : ℝ) (i : ℤ) (n : ℕ) : ContDiff ℝ n (step L ω i) := by
  have ht : ContDiff ℝ n smoothTransition := smoothTransition.contDiff
  unfold step
  fun_prop

lemma stairs_smooth (L ω : ℝ) (n : ℕ) : ContDiff ℝ n (stairs L ω) := by
  unfold stairs
  exact contDiff_const.mul (ContDiff.sum fun i _ => step_smooth L ω i n)

variable {X L ω r t : ℝ}

lemma step_gap (s : Size X L ω r) (ht : 1/2 ≤ t) (i : ℤ)
    (hi : 1/L < ω*log t - wall i) :
    1 < L^3 * (2*π*t - center ω i) := by
  let z := exp (wall i / ω)
  have wp := s.wp
  have lp := s.lp
  have tp : 0 < t := by linarith
  have zp : 0 < z := exp_pos _
  have hz : log z = wall i / ω := Real.log_exp _
  have hp : 1/L < ω*(t/z-1) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos tp zp)
    rw [Real.log_div tp.ne' zp.ne',hz] at hlog
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlog wp.le)
    rw [mul_sub, mul_div_cancel₀ _ wp.ne']
    exact hi
  have hgap : 1/4 < L^2 * (t-z) := by
    rcases lt_or_ge z (1/4) with h|h
    · have hl : 1 ≤ L^2 := one_le_pow₀ s.l1
      exact lt_of_lt_of_le (by linarith : 1/4 < t-z)
        (le_mul_of_one_le_left (by linarith) hl)
    have hp' : z < L*ω*(t-z) := by
      rw [div_lt_iff₀ lp] at hp
      have h₁ := mul_lt_mul_of_pos_right hp zp
      rw [show ω*(t/z-1)*L*z = L*ω*(t-z) by field_simp,one_mul] at h₁
      exact h₁
    have htz : 0 ≤ t-z := nonneg_of_mul_nonneg_right (zp.trans hp').le (by positivity)
    apply lt_of_lt_of_le (h.trans_lt hp')
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.wu lp.le) htz
  calc
    1 < 2*π*(L^2*(t-z)) := by
      linarith [mul_lt_mul_of_pos_left hgap Real.pi_pos,Real.pi_gt_three]
    _ ≤ L*(2*π*(L^2*(t-z))) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith)) s.l1
    _ = L^3*(2*π*t-center ω i) := by unfold center z; ring

lemma step_flat (s : Size X L ω r) (ht : 1/2 ≤ t)
    (hc : Clear (1/L) (ω*log t)) (i : ℤ) :
    ∀ᶠ x in 𝓝 (2*π*t), step L ω i x = if i ≤ lab (ω*log t) then 1 else 0 := by
  have hp := s.lp
  have wp := s.wp
  have h := hc i
  by_cases hi : i ≤ lab (ω*log t)
  · rw [ite_eq_left hi]
    rw [abs_of_nonneg (sub_nonneg.mpr ((lab_le i).mp hi))] at h
    have hgap := step_gap s ht i h
    have hcont : ContinuousAt (fun x => L^3 * (x - center ω i)) (2*π*t) := by fun_prop
    filter_upwards [hcont.eventually (eventually_gt_nhds hgap)] with x hx
    exact smoothTransition.one_of_one_le hx.le
  rw [ite_eq_right hi]
  have hi' : ω*log t < wall i := lt_of_not_ge (fun h' => hi ((lab_le i).mpr h'))
  have hlog : t < exp (wall i / ω) := by
    rw [← Real.log_lt_iff_lt_exp (by linarith : 0 < t), lt_div_iff₀ wp, mul_comm]
    exact hi'
  have hpt : 2*π*t < center ω i := mul_lt_mul_of_pos_left hlog (by positivity)
  filter_upwards [eventually_lt_nhds hpt] with x hx
  exact smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr hx.le))

lemma count_steps {m : ℤ} (hm : m ∈ turns ω) :
    (∑ i ∈ turns ω, if i ≤ m then (1:ℝ) else 0) = (m:ℝ) + 1 + ⌈ω⌉ := by
  have ha := mem_Icc.mp hm
  have h : (turns ω).filter (fun i => i ≤ m) = Icc (-⌈ω⌉) m := by
    ext i
    simp only [turns,mem_filter,mem_Icc]
    omega
  rw [sum_boole,h]
  have he : ((Icc (-⌈ω⌉) m).card : ℤ) = m + 1 + ⌈ω⌉ := by
    rw [Int.card_Icc]
    omega
  exact_mod_cast he

lemma stairs_flat (s : Size X L ω r) (ht : t ∈ Set.Icc (1/2:ℝ) 2)
    (hc : Clear (1/L) (ω*log t)) :
    stairs L ω (2*π*t) = 2*π*((lab (ω*log t):ℝ) + 1 + ⌈ω⌉) ∧
    deriv (stairs L ω) (2*π*t) = 0 := by
  have h : ∀ᶠ x in 𝓝 (2*π*t), ∀ i ∈ turns ω,
      step L ω i x = if i ≤ lab (ω*log t) then 1 else 0 :=
    (eventually_all_finset _).mpr fun i _ => step_flat s ht.1 hc i
  have he : stairs L ω =ᶠ[𝓝 (2*π*t)] fun _ => 2*π*((lab (ω*log t):ℝ) + 1 + ⌈ω⌉) := by
    filter_upwards [h] with x hx
    unfold stairs
    rw [sum_congr rfl hx,count_steps (lab_mem s.wl (angle_bound s.wp ht))]
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_const _ _)⟩

end
end Winding
