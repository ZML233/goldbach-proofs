import Conjectures.BrownianBuriedPoints.FiniteContact.Forward
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community Excursions and Avoidance modules, Apache-2.0.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

lemma band_open : IsOpen band := isOpen_Ioo.preimage continuous_norm

lemma band_preconnected : IsPreconnected band := by
  let g : ℂ × ℝ → ℂ := fun p => (p.2:ℂ)*p.1
  have he : band = g '' (sphere (0:ℂ) 1 ×ˢ Ioo (1/2:ℝ) 2) := by
    ext z
    constructor
    · intro hz
      have hz' : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
      have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz'.ne'
      refine ⟨(z / (‖z‖:ℂ),‖z‖),⟨?_,hz⟩,mul_div_cancel₀ _ hn⟩
      rw [mem_sphere,dist_zero_right,norm_div,Complex.norm_real,
        Real.norm_of_nonneg hz'.le,div_self hz'.ne']
    rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    have htx : ‖x‖ = 1 := by simpa using hx
    have htt : t ∈ Ioo (1/2:ℝ) 2 := ht
    have ht0 : 0 < t := lt_trans (by norm_num) htt.1
    change ‖(t:ℂ)*x‖ ∈ Ioo (1/2:ℝ) 2
    rw [norm_mul,htx,mul_one,Complex.norm_real,Real.norm_of_nonneg ht0.le]
    exact htt
  have hr : 1 < Module.rank ℝ ℂ := Module.one_lt_rank_of_one_lt_finrank
    (by norm_num [Complex.finrank_real_complex])
  rw [he]
  exact ((isPreconnected_sphere hr 0 1).prod isPreconnected_Ioo).image g
    (by unfold g; fun_prop)

def Lower (μ : Measure Ω) (Q : Set ℂ → Prop) (A : Set ℂ) :=
  ∃ p : ℝ, 0 < p ∧ ∀ z ∈ A, p ≤ μ.real (trial Q 1 z)

variable {P : Measure F} [IsProbabilityMeasure P] {Q : Set ℂ → Prop} {y : ℂ} {d : ℝ}

lemma widen (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hm : Monotone Q) (hd : 0 < d) (hs : ball y (7*d) ⊆ band)
    (h : Lower (P.prod P) Q (ball y (d/2))) :
    Lower (P.prod P) Q (ball y d) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨c,hc,htube⟩ := prob_tube_hit_ball hB
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB (Complex.ofReal_ne_zero.mpr hd.ne')
  refine ⟨c*p,mul_pos hc hp,?_⟩
  intro z hz
  have hzy := mem_ball.mp hz
  let v := (y-z)/(d:ℂ)
  have hv : ‖v‖ ≤ 4 := by
    unfold v
    rw [norm_div, Complex.norm_real,Real.norm_of_nonneg hd.le,
      ← dist_eq_norm,dist_comm,div_le_iff₀ hd]
    linarith
  let A : Set Ω := {f | ‖X f 1 - v‖ < 1/4 ∧ ∀ s ∈ Icc (0:ℝ) 1, ‖X f s‖ < 6}
  have ha : c ≤ (P.prod P).real A := by
    have hle := ENNReal.toReal_mono (measure_ne_top _ _) (htube v hv)
    rwa [ENNReal.toReal_ofReal hc.le] at hle
  refine (mul_le_mul_of_nonneg_right ha hp.le).trans
    (prefix_lower hB hm τ hφ hp.le ?_)
  rintro f ⟨hf,hf'⟩
  refine ⟨?_,fun _ _ hq => hq,hp' _ ?_⟩
  · intro s hst
    have h0 := div_nonneg hst.1 ht.le
    have h1 : s / τ ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hst.2)
    have he := hx f _ h0
    rw [mul_div_cancel₀ _ ht.ne'] at he
    apply hs
    rw [mem_ball]
    refine lt_of_le_of_lt (dist_triangle _ z _) ?_
    rw [dist_eq_norm,add_sub_cancel_left,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    linarith [mul_lt_mul_of_pos_left (hf' _ ⟨h0,h1⟩) hd]
  rw [mem_ball,dist_eq_norm]
  have he := hx f 1 zero_le_one
  rw [mul_one] at he
  have he' : z + X (φ f) τ - y = (d:ℂ)*(X f 1 - v) := by
    rw [he,mul_sub,show (d:ℂ)*v = y-z from mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
    ring
  rw [he',norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
  linarith [mul_lt_mul_of_pos_left hf hd]

lemma extend_ball (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hm : Monotone Q) (hd : 0 < d) (hs : ball y (7*d) ⊆ band)
    (h : LocalChance (P.prod P) Q y) : Lower (P.prod P) Q (ball y d) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hp'
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he hd) (by norm_num : (1/2:ℝ) < 1)
  have hsmall : Lower (P.prod P) Q (ball y ((1/2:ℝ)^n*d)) :=
    ⟨p,hp,fun _ hz => hε (ball_subset_ball ((lt_div_iff₀ hd).mp hn).le hz)⟩
  clear hn
  induction n with
  | zero => simpa using hsmall
  | succ n ih =>
    apply ih
    have hle := mul_le_of_le_one_left hd.le (pow_le_one₀
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n))
    apply widen hB hm (by positivity) ((ball_subset_ball (by linarith)).trans hs)
    rwa [show (1/2:ℝ)^n*d/2 = (1/2:ℝ)^(n+1)*d by rw [pow_succ]; ring]

lemma propagate (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hm : Monotone Q) (hy : y ∈ band) (h : LocalChance (P.prod P) Q y) :
    Feasible (P.prod P) Q := by
  intro w hw
  suffices LocalChance (P.prod P) Q y → LocalChance (P.prod P) Q w from this h
  refine band_preconnected.induction₂'
    (fun x z => LocalChance (P.prod P) Q x → LocalChance (P.prod P) Q z) ?_
    (fun _ _ _ _ _ _ h1 h2 => h2 ∘ h1) hy hw
  intro x hx
  obtain ⟨r,hr,hxr⟩ := Metric.isOpen_iff.mp band_open x hx
  let d := r/8
  have hd : 0 < d := by unfold d; positivity
  have transport (a b : ℂ) (ha : ball a (7*d) ⊆ band) (hb : dist b a < d)
      (h' : LocalChance (P.prod P) Q a) : LocalChance (P.prod P) Q b := by
    obtain ⟨p,hp,hp'⟩ := extend_ball hB hm hd ha h'
    exact ⟨p,hp,mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hb)) (fun _ h'' => hp' _ h'')⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd)] with z hz
  have hz' := mem_ball.mp hz
  refine ⟨transport x z ((ball_subset_ball ?_).trans hxr) hz',
    transport z x ((ball_subset_ball' ?_).trans hxr) (by rwa [dist_comm])⟩
  all_goals unfold d at *; linarith

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
