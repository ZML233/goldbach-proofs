import Conjectures.BrownianBuriedPoints.FiniteContact.Perform

/-
SPDX-License-Identifier: Apache-2.0
The transport below adapts FiniteContact.Forward and FiniteContact.Move
to keep the connecting trace inside a specified open set.
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Metric

/-- A compact connected crossing, with its starting point specified. -/
def passage (U B : Set ℂ) (z : ℂ) (S : Set ℂ) :=
  ∃ C ⊆ S, IsCompact C ∧ IsPreconnected C ∧ C ⊆ U ∧ z ∈ C ∧ (C ∩ B).Nonempty

def transit (U B : Set ℂ) (R : Set ℂ → Prop) (z : ℂ) (S : Set ℂ) :=
  passage U B z S ∧ R S

variable {P : Measure F} [IsProbabilityMeasure P] {U B : Set ℂ} {R : Set ℂ → Prop}
  {z : ℂ} {τ : ℝ≥0} {μ : Measure Ω}

lemma transit_mono (hm : Monotone R) : Monotone (transit U B R z) := by
  rintro S T hs ⟨⟨C,hc,h⟩,hr⟩
  exact ⟨⟨C,hc.trans hs,h⟩,hm hs hr⟩

lemma extend_transit {f : Ω} (hf : X f 0 = 0)
    (hs : ∀ s ∈ Icc (0:ℝ) τ, z + X f s ∈ U)
    (S : Set ℂ) (hS : trace z f τ ⊆ S) (h : transit U B R (z + X f τ) S) :
    transit U B R z S := by
  obtain ⟨⟨C,hc,hk,hp,hu,hz,x,hx,hb⟩,hr⟩ := h
  have cont : Continuous (fun t => z + X f t) := continuous_const.add (continuous_X f)
  refine ⟨⟨trace z f τ ∪ C,union_subset hS hc,(isCompact_Icc.image cont).union hk,
    (isPreconnected_Icc.image _ cont.continuousOn).union' ⟨_,⟨τ,⟨τ.2,le_rfl⟩,rfl⟩,hz⟩ hp,
    union_subset (image_subset_iff.mpr (fun _ h' => hs _ h')) hu,
    .inl ⟨0,⟨le_rfl,τ.2⟩,by simp [hf]⟩,x,.inr hx,hb⟩,hr⟩

lemma prefix_transit (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : U ⊆ band) (hm : Monotone R) (τ : ℝ≥0) {φ : Ω → Ω}
    (hφ : MeasurePreserving φ (P.prod P) (P.prod P)) {A : Set Ω} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ f ∈ A, (∀ s ∈ Icc (0:ℝ) τ, z + X (φ f) s ∈ U) ∧
      p ≤ (P.prod P).real (trial (transit U B R (z + X (φ f) τ)) 1 (z + X (φ f) τ))) :
    (P.prod P).real A * p ≤ (P.prod P).real (trial (transit U B R z) 1 z) := by
  have he := image_probability hφ (mapsTo_image φ A)
  refine (mul_le_mul_of_nonneg_right he hp).trans
    (outer_single (paste_preserving hB τ) _ _ hp ?_)
  filter_upwards [ae_X_zero hB] with v hv
  rintro ⟨f,hf,rfl⟩
  obtain ⟨hs,hp'⟩ := h f hf
  refine hp'.trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB] with g hg
  exact forward_trial (transit_mono hm) hg (fun t ht => hu (hs t ht)) (extend_transit hv hs)

def along (μ : Measure Ω) (U B : Set ℂ) (R : Set ℂ → Prop) (z : ℂ) :=
  ∃ p : ℝ, 0 < p ∧ ∀ᶠ x in 𝓝 z, p ≤ μ.real (trial (transit U B R x) 1 x)

def uniformAlong (μ : Measure Ω) (U B : Set ℂ) (R : Set ℂ → Prop) (A : Set ℂ) :=
  ∃ p : ℝ, 0 < p ∧ ∀ z ∈ A, p ≤ μ.real (trial (transit U B R z) 1 z)

variable {y : ℂ} {d : ℝ}
lemma widen_along (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : U ⊆ band) (hm : Monotone R) (hd : 0 < d) (hs : ball y (7*d) ⊆ U)
    (h : uniformAlong (P.prod P) U B R (ball y (d/2))) :
    uniformAlong (P.prod P) U B R (ball y d) := by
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
    (prefix_transit hB hu hm τ hφ hp.le ?_)
  rintro f ⟨hf,hf'⟩
  refine ⟨?_,hp' _ ?_⟩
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

lemma extend_along (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : U ⊆ band) (hm : Monotone R) (hd : 0 < d) (hs : ball y (7*d) ⊆ U)
    (h : along (P.prod P) U B R y) : uniformAlong (P.prod P) U B R (ball y d) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hp'
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he hd) (by norm_num : (1/2:ℝ) < 1)
  have hsmall : uniformAlong (P.prod P) U B R (ball y ((1/2:ℝ)^n*d)) :=
    ⟨p,hp,fun _ hz => hε (ball_subset_ball ((lt_div_iff₀ hd).mp hn).le hz)⟩
  clear hn
  induction n with
  | zero => simpa using hsmall
  | succ n ih =>
    apply ih
    have hle := mul_le_of_le_one_left hd.le (pow_le_one₀
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n))
    apply widen_along hB hu hm (by positivity) ((ball_subset_ball (by linarith)).trans hs)
    rwa [show (1/2:ℝ)^n*d/2 = (1/2:ℝ)^(n+1)*d by rw [pow_succ]; ring]

lemma move_along (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : U ⊆ band) (hm : Monotone R) (ho : IsOpen U) (hc : IsPreconnected U) (hy : y ∈ U) (h : along (P.prod P) U B R y) :
    ∀ w ∈ U, along (P.prod P) U B R w := by
  intro w hw
  suffices along (P.prod P) U B R y → along (P.prod P) U B R w from this h
  refine hc.induction₂'
    (fun x z => along (P.prod P) U B R x → along (P.prod P) U B R z) ?_
    (fun _ _ _ _ _ _ h1 h2 => h2 ∘ h1) hy hw
  intro x hx
  obtain ⟨r,hr,hxr⟩ := Metric.isOpen_iff.mp ho x hx
  let d := r/8
  have hd : 0 < d := by unfold d; positivity
  have transport (a b : ℂ) (ha : ball a (7*d) ⊆ U) (hb : dist b a < d)
      (h' : along (P.prod P) U B R a) : along (P.prod P) U B R b := by
    obtain ⟨p,hp,hp'⟩ := extend_along hB hu hm hd ha h'
    exact ⟨p,hp,mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hb)) (fun _ h'' => hp' _ h'')⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd)] with z hz
  have hz' := mem_ball.mp hz
  refine ⟨transport x z ((ball_subset_ball ?_).trans hxr) hz',
    transport z x ((ball_subset_ball' ?_).trans hxr) (by rwa [dist_comm])⟩
  all_goals unfold d at *; linarith


end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
