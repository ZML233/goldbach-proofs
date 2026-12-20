import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Restart

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {d ε t c : ℝ}
  {τ : ℝ≥0} {v : ℂ} {μ : Measure Ω}

/-- Travel a short distance with a uniform lower bound. -/
def stepChance (μ : Measure Ω) (c d τ : ℝ) :=
  ∀ v : ℂ, ‖v‖ ≤ 4*d → c ≤ μ.real {f | ‖X f τ-v‖ ≤ d ∧
    ∀ s ∈ Icc 0 τ, ‖X f s‖ ≤ 6*d}

lemma step_exists (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hd : 0 < d) :
    ∃ τ : ℝ≥0, ∃ c : ℝ, 0 < c ∧ stepChance (P.prod P) c d τ := by
  obtain ⟨c,hc,htube⟩ := prob_tube_hit_ball hB
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB (Complex.ofReal_ne_zero.mpr hd.ne')
  refine ⟨τ,c,hc,fun v hv => ?_⟩
  have hv' : ‖v/(d:ℂ)‖ ≤ 4 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,div_le_iff₀ hd]; exact hv
  have he := ENNReal.toReal_mono (measure_ne_top _ _) (htube _ hv')
  rw [ENNReal.toReal_ofReal hc.le] at he
  refine he.trans (image_probability hφ ?_)
  rintro f ⟨hf,hf'⟩
  have h1 := hx f 1 zero_le_one
  rw [mul_one] at h1
  constructor
  · have eq : X (φ f) τ - v = (d:ℂ) * (X f 1-v/(d:ℂ)) := by
      rw [h1,mul_sub,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
    rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    exact mul_le_of_le_one_right hd.le (hf.le.trans (by norm_num))
  intro s hs
  have h0 := div_nonneg hs.1 ht.le
  have he' := hx f _ h0
  rw [mul_div_cancel₀ _ ht.ne'] at he'
  rw [he',norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf' _ ⟨h0,(div_le_one ht).mpr hs.2⟩).le hd.le

def track (v : ℂ) (d t : ℝ) (n : ℕ) := {f : Ω | ‖X f t - (n:ℂ)*v‖ ≤ d ∧
  ∀ s ∈ Icc 0 t, ∃ i : ℕ, i ≤ n ∧ ‖X f s - (i:ℂ)*v‖ ≤ 7*d}

lemma steps (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hc : 0 < c) (hd : 0 < d) (h : stepChance (P.prod P) c d τ)
    (hv : ‖v‖ ≤ d) (n : ℕ) :
    c^n ≤ (P.prod P).real (track v d ((n:ℝ)*τ) n) := by
  induction n with
  | zero =>
    rw [pow_zero,← probReal_univ (μ := P.prod P)]
    apply outer_mono
    filter_upwards [ae_X_zero hB] with f hf _
    refine ⟨by simpa [hf] using hd.le,?_⟩
    intro s hs
    have hs' : s = 0 := le_antisymm (by simpa using hs.2) hs.1
    exact ⟨0,le_rfl,by simp [hs',hf,hd.le]⟩
  | succ n ih =>
    let u : ℝ≥0 := n * τ
    have hu : (u:ℝ) = (n:ℝ)*τ := by simp [u]
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right ih hc.le).trans
      (outer_single (paste_preserving hB u) _ _ hc.le ?_)
    refine Eventually.of_forall fun f hf => ?_
    rw [← hu] at hf
    let w := ((n+1:ℕ):ℂ)*v-X f u
    have hw : ‖w‖ ≤ 4*d := by
      have he : w = v - (X f u-(n:ℂ)*v) := by unfold w; push_cast; ring
      rw [he]
      exact (norm_sub_le _ _).trans (by linarith [hf.1])
    refine (h w hw).trans (outer_mono ?_)
    filter_upwards [ae_X_zero hB] with g hg hstep
    have heq : ((n+1:ℕ):ℝ) * τ = (u:ℝ) + τ := by rw [hu]; push_cast; ring
    rw [heq]
    constructor
    · erw [X_paste_after (t := u) τ.2 f g hg,show X f u + X g τ - ((n+1:ℕ):ℂ)*v =
        X g τ - w by unfold w; abel]
      exact hstep.1
    intro s hs
    rcases le_total s (u:ℝ) with hsu|hus
    · obtain ⟨i,hi,hz⟩ := hf.2 s ⟨hs.1,hsu⟩
      exact ⟨i,hi.trans (Nat.le_succ _),by rw [X_paste_before hsu]; exact hz⟩
    have he' := X_paste_after (t := u) (sub_nonneg.mpr hus) f g hg
    rw [add_sub_cancel] at he'
    refine ⟨n,Nat.le_succ _,?_⟩
    rw [he',add_sub_right_comm]
    have hs1 := hstep.2 (s-u) ⟨sub_nonneg.mpr hus,by linarith [hs.2]⟩
    exact (norm_add_le _ _).trans (by linarith [hf.1])

def travel (w : ℂ) (ε t : ℝ) := {f : Ω | ‖X f t-w‖ ≤ ε ∧
  ∀ s ∈ Icc 0 t, ∃ a ∈ Icc (0:ℝ) 1, ‖X f s - (a:ℂ)*w‖ ≤ ε}

lemma travel_pos (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (he : 0 < ε) :
    ∃ t : ℝ≥0, ∃ p : ℝ, 0 < p ∧ ∀ w : ℂ, ‖w‖ ≤ 2 →
      p ≤ (P.prod P).real (travel w ε t) := by
  let d := ε/7
  have hd : 0 < d := div_pos he (by norm_num)
  obtain ⟨τ,c,hc,h⟩ := step_exists hB hd
  obtain ⟨n,hn⟩ := exists_nat_gt (2/d)
  have hn0 : 0 < (n:ℝ) := (by positivity : 0 < 2/d).trans hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  refine ⟨n*τ,c^n,pow_pos hc n,fun w hw => ?_⟩
  have hv : ‖w/(n:ℂ)‖ ≤ d := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn0,mul_comm]
    exact hw.trans ((div_lt_iff₀ hd).mp hn).le
  refine (steps hB hc hd h hv n).trans (measureReal_mono ?_)
  rintro f ⟨hf,hs⟩
  rw [mul_div_cancel₀ _ hn'] at hf
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  refine ⟨hf.trans (by unfold d; linarith),?_⟩
  intro s hs'
  obtain ⟨i,hi,hh⟩ := hs s hs'
  refine ⟨i/(n:ℝ),⟨by positivity,(div_le_one hn0).mpr (by exact_mod_cast hi)⟩,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_mul_eq_mul_div]
  rw [← mul_div_assoc] at hh
  exact hh.trans_eq (by unfold d; ring)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
