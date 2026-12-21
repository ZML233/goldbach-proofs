import Conjectures.BrownianBuriedPoints.Reunion.Traces
-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube
noncomputable section

lemma arrange_law (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving arrange ((three μ).prod μ) (quad μ) :=
  (measurePreserving_prodAssoc (μ.prod μ) μ μ).comp
    ((measurePreserving_prodAssoc μ μ μ).symm.prod (MeasurePreserving.id μ))

lemma packet_meas (h a R : ℝ) (o : ℂ × ℂ) : MeasurableSet (packet h a R o) :=
  apart_meas h a R (a := fun z : Four => X z.1.1) (b := fun z => X z.1.2)
    (c := fun z t => o.1 + X z.2.1 t) (d := fun z t => o.2 + X z.2.2 t)
    (by unfold Function.uncurry X;fun_prop) (by unfold Function.uncurry X;fun_prop)
    (by unfold Function.uncurry X;fun_prop) (by unfold Function.uncurry X;fun_prop)

def stalled (h R : ℝ) := (delays h R ×ˢ (univ : Set Ω)) ∪ ((univ : Set Trio) ×ˢ still h R)

lemma stalled_meas (h R : ℝ) : MeasurableSet (stalled h R) := by
  have h1 := still_meas h R
  have h2 : MeasurableSet (delays h R) :=
    ((h1.prod .univ).union (MeasurableSet.univ.prod (h1.prod .univ))).union
      (MeasurableSet.univ.prod (.prod .univ h1))
  exact (h2.prod .univ).union (MeasurableSet.univ.prod h1)

lemma stalled_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (h R : ℝ) :
    ((three μ).prod μ).real (stalled h R) ≤ 4*μ.real (still h R) := by
  let S := still h R
  have h₁ : (three μ).real (delays h R) ≤ 3*μ.real S := by
    unfold three delays
    apply (measureReal_union_le _ _).trans
    refine le_trans (add_le_add_left (measureReal_union_le _ _) _) ?_
    simp only [measureReal_prod_prod,probReal_univ,mul_one,one_mul,S]
    linarith
  unfold stalled
  apply (measureReal_union_le _ _).trans
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,one_mul,mul_one]
  linarith

lemma slice_bound {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set (Trio × Ω)}
    (he : MeasurableSet E) {g : Trio → ℝ} (hi : Integrable g (three μ)) (hg : ∀ f, 0 ≤ g f)
    (hb : ∀ᵐ f ∂three μ, μ.real (Prod.mk f ⁻¹' E) ≤ g f) :
    ((three μ).prod μ).real E ≤ ∫ f, g f ∂three μ := by
  have hn : 0 ≤ᵐ[three μ] g := Eventually.of_forall hg
  apply ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hn)
  rw [Measure.prod_apply he,ofReal_integral_eq_lintegral_ofReal hi hn]
  refine lintegral_mono_ae ?_
  filter_upwards [hb] with f h
  exact (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm).trans
    (ENNReal.ofReal_le_ofReal h)

variable {P : Measure F} [IsProbabilityMeasure P]
lemma starts_ae (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂three (P.prod P), starts f :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_X_zero hB)).and
    (Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_fst.ae (ae_X_zero hB)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB))))

lemma packet_integral (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {h a S R B : ℝ} {o : ℂ × ℂ} (hh : 0 < h) (ha : 0 < a)
    (hs : 32*a ≤ S) (hr : 2*S < R) (ho : ‖o.1‖ ≤ a) (ho' : ‖o.2‖ ≤ a)
    (henv : Envelope (P.prod P) o.1 a S B) :
    (quad (P.prod P)).real (packet h a R o) ≤ 4*(P.prod P).real (still h R)+B := by
  let μ := P.prod P
  let T := arrange ⁻¹' packet h a R o
  let E := T \ stalled h R
  have hm := packet_meas h a R o
  have he : MeasurableSet E := (hm.preimage (arrange_law μ).measurable).inter (stalled_meas h R).compl
  rw [← (arrange_law μ).measureReal_preimage hm.nullMeasurableSet]
  have hu : T ⊆ stalled h R ∪ E :=
    fun _ hz => or_iff_not_imp_left.mpr fun hn => ⟨hz,hn⟩
  apply (measureReal_mono hu).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add (stalled_bound μ h R) ?_
  obtain ⟨g,hi,hg,hi',hfee⟩ := henv
  refine (slice_bound he hi hg ?_).trans hi'
  filter_upwards [starts_ae hB] with f hf
  by_cases hd : f ∈ delays h R
  · have hnil : Prod.mk f ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hz => hz.2 (Or.inl ⟨hd,mem_univ _⟩))
    rw [hnil,measureReal_empty]
    exact hg f
  have hj := tracks_block hh ha hs hr.le ho hf hd
  let K := tracks h o.1 f \ ball 0 a
  have hk : IsClosed K := (tracks_comp _ _ _).isClosed.sdiff isOpen_ball
  have hp : ∀ z ∈ closedBall (0:ℂ) a ∪ tracks h o.1 f, a < ‖z‖ → z ∈ K := by
    rintro z (hz|hz) hz'
    · exact False.elim (hz'.not_ge (by simpa using hz))
    exact ⟨hz,by simpa using hz'.le⟩
  apply le_trans _ (hfee f _ hj K hk hp o.2 (by linarith))
  rw [measureReal_def,measureReal_def]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr
  apply measure_mono_ae
  filter_upwards [ae_X_zero hB] with w hw
  intro hw'
  have h₁ : w ∉ still h R := fun h' => hw'.2 (Or.inr ⟨mem_univ _,h'⟩)
  exact fourth_race (by linarith : ‖o.2‖ < R) hr hw h₁ hw'.1


lemma scale_identity {β e s : ℝ} (hs : 0 < s) (x : ℝ) (hx : 0 < x) :
    (x*s/(s^β))^e = x^e*s^((1-β)*e) := by
  rw [mul_div_assoc,Real.mul_rpow hx.le (by positivity),Real.rpow_mul hs.le,
    Real.rpow_sub hs,Real.rpow_one]

lemma still_scale {h β γ : ℝ} (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hh : 0 < h) (hb : 0 < β) (hg : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      (P.prod P).real (still h (s^β)) ≤ C*s^γ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (γ/(β*2))
  have hn' : 0 < n := by exact_mod_cast (div_pos hg (by positivity)).trans hn
  obtain ⟨C,hC,h⟩ := still_bound hB hn' hh
  refine ⟨C,hC,fun s hs hs' => (h _ (Real.rpow_pos_of_pos hs β)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast hs.le]
  apply Real.rpow_le_rpow_of_exponent_ge hs hs'
  push_cast
  linarith [(div_lt_iff₀ (by positivity : 0 < β*2)).mp hn]

theorem packet_bound (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    PacketBound (P.prod P) := by
  intro h β γ hh hb hb1 hg hg'
  have hβ := sub_pos.mpr hb1
  let e := γ/(1-β)
  have he : 0 < e := div_pos hg hβ
  have he' : e < xi := (div_lt_iff₀ hβ).mpr (by linarith)
  have heq : (1-β)*e = γ := mul_div_cancel₀ _ hβ.ne'
  obtain ⟨C,hC,hc⟩ := envelope_bound hB he he'
  obtain ⟨D,hD,hd⟩ := still_scale hB.toIsPreBrownianReal hh hb hg
  let K := 4*D+C*16^e+512^e
  have hk : 0 < K := by unfold K; positivity
  refine ⟨ENNReal.ofReal K,ENNReal.ofReal_ne_top,?_⟩
  intro s hs hs' o ho
  have h1 : ‖o.1‖ ≤ 4*s := by simpa using ho.1
  have h2 : ‖o.2‖ ≤ 4*s := by simpa using ho.2
  have h3 := Real.rpow_pos_of_pos hs β
  have h4 := Real.rpow_pos_of_pos hs γ
  have hf : IsProbabilityMeasure (quad (P.prod P)) := by unfold quad;infer_instance
  rw [← ENNReal.ofReal_mul hk.le]
  refine (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  change (quad (P.prod P)).real _ ≤ _
  by_cases h5 : 32*(4*s) ≤ s^β/4
  · have h6 := hc (by positivity : 0 < 4*s) h5 h1
    have h7 := packet_integral hB.toIsPreBrownianReal hh (by positivity : 0 < 4*s) h5
      (by linarith : 2*(s^β/4) < s^β) h1 h2 h6
    rw [show 4*s/(s^β/4) = 16*s/s^β by ring,scale_identity hs _ (by norm_num),heq] at h7
    unfold K
    linarith only [h7,hd s hs hs',show 0 < 512^e*s^γ by positivity]
  apply measureReal_le_one.trans
  have h6 : 1 ≤ 512*s/(s^β) := (one_le_div h3).mpr (by linarith)
  have h7 := Real.rpow_le_rpow zero_le_one h6 he.le
  rw [Real.one_rpow,scale_identity hs _ (by norm_num),heq] at h7
  exact h7.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h4.le)

end
end Conjectures.BrownianBuriedPoints.ReunionAux
