import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17First

section
noncomputable section
open Finset MeasureTheory Filter V17 Metric
open scoped Classical ComplexConjugate
namespace SM4

private def meshProj (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f z + conj (f (conj z))) / 2

private lemma meshProj_real (f : ℂ → ℂ) (x : ℝ) :
    meshProj f x = ((f x).re : ℂ) := by
  rw [meshProj, Complex.conj_ofReal, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma meshProj_analytic {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2))) :
    AnalyticOnNhd ℂ (meshProj f) (closedBall 0 (1/2)) := by
  intro z hz
  have hc : conj z ∈ closedBall (0 : ℂ) (1/2) := by
    simpa only [mem_closedBall, dist_zero_right, Complex.norm_conj] using hz
  have ha : AnalyticAt ℂ (conj ∘ f ∘ conj) z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have he := Complex.analyticAt_iff_eventually_differentiableAt.mp (hf _ hc)
    filter_upwards [Complex.continuous_conj.continuousAt.eventually he] with w hw
    exact differentiableAt_conj_conj_iff.mpr hw
  exact ((hf z hz).add ha).div_const

private lemma meshProj_bound {f : ℂ → ℂ} {M : ℝ}
    (hb : ∀ z ∈ closedBall (0 : ℂ) (1/2), ‖f z - f 0‖ ≤ M)
    (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) :
    ‖meshProj f z‖ ≤ ‖meshProj f 0‖ + M := by
  have hz' := sphere_subset_closedBall hz
  have hc : conj z ∈ closedBall (0 : ℂ) (1/2) := by
    simpa only [mem_closedBall, dist_zero_right, Complex.norm_conj] using hz'
  have he : meshProj f z - meshProj f 0 =
      ((f z - f 0) + conj (f (conj z) - f 0)) / 2 := by
    simp only [meshProj, map_zero, map_sub]
    ring
  have hd : ‖meshProj f z - meshProj f 0‖ ≤ M := by
    rw [he, norm_div, Complex.norm_ofNat]
    have hu := norm_add_le (f z - f 0) (conj (f (conj z) - f 0))
    rw [Complex.norm_conj] at hu
    linarith [hb z hz', hb _ hc]
  linarith [norm_sub_norm_le (meshProj f z) (meshProj f 0)]

private lemma mesh_roots {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 (1/4)))
    {n : ℕ} (t : ℕ → ℝ) (ht : Monotone t)
    (ht0 : t 0 = 0) (htn : t n = 1/4) :
    ∃ s : Finset ℂ,
      (∑ i ∈ range n, if u (t i) * u (t (i+1)) < 0 then (1 : ℝ) else 0) = s.card ∧
      ∀ z ∈ s, ∃ x ∈ Set.Icc (0 : ℝ) (1/4), z = (x : ℂ) ∧ u x = 0 := by
  let E := (range n).filter (fun i => u (t i) * u (t (i+1)) < 0)
  have hsub (i : ℕ) (hi : i ∈ E) : Set.Icc (t i) (t (i+1)) ⊆ Set.Icc (0 : ℝ) (1/4) := by
    have hle : i + 1 ≤ n := mem_range.mp (mem_filter.mp hi).1
    exact Set.Icc_subset_Icc (ht0 ▸ ht (Nat.zero_le i)) ((ht hle).trans_eq htn)
  have hr : ∀ i ∈ E, ∃ x ∈ Set.Ioo (t i) (t (i+1)), u x = 0 := by
    intro i hi
    have hc := hu.mono (hsub i hi)
    have hle := ht (Nat.le_succ i)
    rcases mul_neg_iff.mp (mem_filter.mp hi).2 with h | h
    · exact intermediate_value_Ioo' hle hc (show 0 ∈ Set.Ioo _ _ from ⟨h.2, h.1⟩)
    · exact intermediate_value_Ioo hle hc (show 0 ∈ Set.Ioo _ _ from h)
  choose! x hx hx0 using hr
  have hlt (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) : x i < x j :=
    (hx i hi).2.trans_le (ht hij) |>.trans (hx j hj).1
  have hinj : Set.InjOn (fun i => (x i : ℂ)) (E : Set ℕ) := by
    intro i hi j hj he
    have he' : x i = x j := Complex.ofReal_injective he
    exact le_antisymm (le_of_not_gt fun h => (hlt j i hj hi h).ne he'.symm)
      (le_of_not_gt fun h => (hlt i j hi hj h).ne he')
  refine ⟨E.image (fun i => (x i : ℂ)), ?_, ?_⟩
  · rw [card_image_of_injOn hinj, ← sum_filter]
    simp [E]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact ⟨x i, hsub i hi (Set.Ioo_subset_Icc_self (hx i hi)), rfl, hx0 i hi⟩

private lemma mesh_card_le {g : ℂ → ℂ} {M : ℝ} {s : Finset ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 (1/2))) (h0 : 0 < ‖g 0‖)
    (hb : ∀ z ∈ sphere (0 : ℂ) (1/2), ‖g z‖ ≤ ‖g 0‖ + M)
    (hM : 0 ≤ M)
    (hs : ∀ z ∈ s, z ∈ closedBall (0 : ℂ) (1/4) ∧ g z = 0) :
    (s.card : ℝ) ≤ Real.log (1 + M / ‖g 0‖) / Real.log 2 := by
  have hJ := V17.jensen_sum_le (r := 1/4) (R := 1/2) (s := s)
    (by norm_num) (by norm_num) hg h0 hb (fun z hz => (hs z hz).1)
  have hr : (1/2 : ℝ) / (1/4) = 2 := by norm_num
  have hlog : Real.log (‖g 0‖ + M) - Real.log ‖g 0‖ = Real.log (1 + M / ‖g 0‖) := by
    rw [← Real.log_div (by positivity) h0.ne', add_div, div_self h0.ne']
  rw [hr, hlog] at hJ
  refine le_trans ?_ hJ
  have hc : (0 : ℂ) ∈ closedBall (0 : ℂ) (1/2) := mem_closedBall_self (by norm_num)
  have ho : analyticOrderAt g 0 ≠ ⊤ := by
    rw [(hg 0 hc).analyticOrderAt_eq_zero.mpr (norm_pos_iff.mp h0)]
    exact ENat.zero_ne_top
  calc
    (s.card : ℝ) = ∑ _z ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun z hz => ?_
      have hz' : z ∈ closedBall (0 : ℂ) (1/2) :=
        closedBall_subset_closedBall (by norm_num : (1/4 : ℝ) ≤ 1/2) (hs z hz).1
      have hfin := hg.analyticOrderAt_ne_top_of_isPreconnected
        (convex_closedBall _ _).isPreconnected hc hz' ho
      have hp := (hg z hz').analyticOrderAt_ne_zero.mpr (hs z hz).2
      rw [← Nat.cast_analyticOrderNatAt hfin] at hp
      have hpos : 1 ≤ analyticOrderNatAt g z :=
        Nat.one_le_iff_ne_zero.mpr (fun he => hp (by rw [he, Nat.cast_zero]))
      exact_mod_cast hpos

/-- Strict sign changes of the real part on the mesh of step 1/(4n). -/
theorem mesh_sign_le_real {f : ℂ → ℂ} {M : ℝ} {n : ℕ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2))) (h0 : (f 0).re ≠ 0)
    (hb : ∀ z ∈ closedBall (0 : ℂ) (1/2), ‖f z - f 0‖ ≤ M) (hn : 1 ≤ n) :
    (∑ i ∈ range n, if (f (i / (4 * n) : ℝ)).re * (f ((i + 1) / (4 * n) : ℝ)).re < 0
      then (1 : ℝ) else 0) ≤ Real.log (1 + M / |(f 0).re|) / Real.log 2 := by
  let u : ℝ → ℝ := fun x => (f x).re
  have hmem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/4)) :
      (x : ℂ) ∈ closedBall (0 : ℂ) (1/4) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hu : ContinuousOn u (Set.Icc 0 (1/4)) := by
    intro x hx
    have hz := closedBall_subset_closedBall (by norm_num : (1/4 : ℝ) ≤ 1/2) (hmem hx)
    exact (Complex.continuous_re.continuousAt.comp
      ((hf _ hz).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  let t : ℕ → ℝ := fun i => i / (4 * (n : ℝ))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have ht : Monotone t := fun _ _ hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  have htn : t n = 1/4 := by
    dsimp [t]
    field_simp
  obtain ⟨s, he, hs⟩ := mesh_roots (n := n) hu t ht (by simp [t]) htn
  have hp : ‖meshProj f 0‖ = |(f 0).re| := by
    have heq := meshProj_real f 0
    rw [Complex.ofReal_zero] at heq
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hp0 : 0 < ‖meshProj f 0‖ := hp.symm ▸ abs_pos.mpr h0
  have hM : 0 ≤ M := by simpa using hb 0 (mem_closedBall_self (by norm_num))
  have hzeros : ∀ z ∈ s, z ∈ closedBall (0 : ℂ) (1/4) ∧ meshProj f z = 0 := by
    intro z hz
    obtain ⟨x, hx, rfl, hx0⟩ := hs z hz
    refine ⟨hmem hx, ?_⟩
    rw [meshProj_real, show (f x).re = 0 from hx0, Complex.ofReal_zero]
  have hj := mesh_card_le (meshProj_analytic hf) hp0 (meshProj_bound hb) hM hzeros
  rw [hp, ← he] at hj
  simpa only [u, t, Nat.cast_add, Nat.cast_one] using hj

theorem mesh_sign_le {f : ℂ → ℂ} {M : ℝ} {n : ℕ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2))) (h0 : (f 0).re ≠ 0)
    (hb : ∀ z ∈ closedBall (0 : ℂ) (1/2), ‖f z - f 0‖ ≤ M) (hn : 1 ≤ n) :
    (∑ i ∈ range n, if (f (i / (4 * (n : ℂ)))).re * (f ((i + 1) / (4 * (n : ℂ)))).re < 0
      then (1 : ℝ) else 0) ≤ Real.log (1 + M / |(f 0).re|) / Real.log 2 := by
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one] using
    mesh_sign_le_real hf h0 hb hn

end SM4
end
end
