import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Sensor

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

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {C B : Set Ω} {p : ℝ}

/-- A lower bound on eventual membership gives a lower bound at all sufficiently
large indices. No measurability of the successful subset C is needed. -/
lemma eventually_large {A : ℕ → Set Ω} (hc : p < μ.real C)
    (h : ∀ f ∈ C, ∀ᶠ n in atTop, f ∈ A n) :
    ∀ᶠ n in atTop, p < μ.real (A n) := by
  let U (n : ℕ) := {f | ∀ k ≥ n, f ∈ A k}
  have hm : Monotone U := fun _ _ hij _ hf k hk => hf k (hij.trans hk)
  have hs : C ⊆ ⋃ n, U n := fun f hf => mem_iUnion.mpr (eventually_atTop.1 (h f hf))
  have hl : Tendsto (fun n => μ.real (U n)) atTop (𝓝 (μ.real (⋃ n, U n))) :=
    ENNReal.tendsto_toReal (measure_ne_top μ _) |>.comp (tendsto_measure_iUnion_atTop hm)
  filter_upwards [hl.eventually (lt_mem_nhds (hc.trans_le (measureReal_mono hs)))] with n hn
  exact hn.trans_le (measureReal_mono (show U n ⊆ A n from fun _ hf => hf n le_rfl))

/-- Near the limiting stopping time, a uniformly positive chance of escaping a
measurable event implies zero mass for the original paths admitting these trials. -/
theorem null_of_trial {G : ℕ → Ω × Ω → Ω} {L : Ω × Ω → Ω}
    (hp : 0 < p) (hb : MeasurableSet B)
    (hm : ∀ n, MeasurePreserving (G n) (μ.prod μ) μ)
    (hl : ∀ f ∈ C, ∀ g, Tendsto (fun n => G n (f,g)) atTop (𝓝 (L (f,g))))
    (hin : ∀ f ∈ C, ∀ g, L (f,g) ∈ B)
    (hout : ∀ f ∈ C, ∀ᶠ n in atTop, p ≤ μ.real {g | G n (f,g) ∉ B}) :
    μ C = 0 := by
  by_contra he
  have hc : 0 < μ.real C := ENNReal.toReal_pos he (measure_ne_top _ _)
  have heps : 0 < μ.real C / 2 * (p/2) := by positivity
  obtain ⟨U,hu,ho,_,hsmall⟩ := hb.exists_isOpen_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr heps).ne'
  have hlt : μ.real (U \ B) < μ.real C / 2 * (p/2) := by
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hsmall
    rw [ENNReal.toReal_ofReal heps.le] at ht
    exact ht
  let A (n : ℕ) := {f | p/2 ≤ μ.real {g | G n (f,g) ∈ U \ B}}
  have hlarge : ∀ᶠ n in atTop, μ.real C / 2 < μ.real (A n) := by
    refine eventually_large (half_lt_self hc) ?_
    intro f hf
    let V (n : ℕ) := {g | G n (f,g) ∈ U}
    have hv : ∀ᶠ n in atTop, 1 - p/2 < μ.real (V n) := by
      refine eventually_large (C := univ) (by rw [probReal_univ]; linarith) ?_
      exact fun g _ => (hl f hf g).eventually (ho.mem_nhds (hu (hin f hf g)))
    filter_upwards [hv,hout f hf] with n hn hn'
    have hvm : MeasurableSet (V n) := ho.measurableSet.preimage
      ((hm n).measurable.comp (measurable_const.prodMk measurable_id))
    have hs : {g | G n (f,g) ∉ B} ⊆ (V n)ᶜ ∪ {g | G n (f,g) ∈ U \ B} :=
      fun g hg => (em (g ∈ V n)).elim (fun h => .inr ⟨h,hg⟩) .inl
    have hle := hn'.trans ((measureReal_mono hs).trans (measureReal_union_le _ _))
    rw [probReal_compl_eq_one_sub hvm] at hle
    change p/2 ≤ _
    linarith only [hle,hn]
  obtain ⟨n,hn⟩ := hlarge.exists
  exact hlt.not_ge ((mul_le_mul_of_nonneg_right hn.le (half_pos hp).le).trans
    (outer_single (hm n) _ (A n) (half_pos hp).le (Eventually.of_forall fun _ h => h)))

variable {P : Measure F} [IsProbabilityMeasure P] {σ : ℕ → Ω → ℝ} {τ : Ω → ℝ}

lemma stopped_trial (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hp : 0 < p) (hb : MeasurableSet B)
    (hs : ∀ n, Past (σ n) univ)
    (ht : ∀ f ∈ C, Tendsto (fun n => σ n f) atTop (𝓝 (τ f)))
    (hin : ∀ f ∈ C, ∀ g, spliceAt τ f g ∈ B)
    (hout : ∀ f ∈ C, ∀ᶠ n in atTop, p ≤ (P.prod P).real {g | spliceAt (σ n) f g ∉ B}) :
    (P.prod P) C = 0 := by
  let G (n : ℕ) (a : Ω × Ω) := spliceAt (σ n) a.1 a.2
  let L (a : Ω × Ω) := spliceAt τ a.1 a.2
  have hm (n : ℕ) : MeasurePreserving (G n) ((P.prod P).prod (P.prod P)) (P.prod P) :=
    Past.law hB.toIsPreBrownianReal (hs n)
  refine null_of_trial (C := C) (L := L) hp hb hm ?_ hin hout
  intro f hf g
  have htim : Tendsto (fun n => epoch (σ n) f) atTop (𝓝 (epoch τ f)) :=
    ((show Continuous Real.toNNReal by fun_prop).tendsto (τ f)).comp (ht f hf)
  have hh : Tendsto (fun n => (epoch (σ n) f,f,g)) atTop (𝓝 (epoch τ f,f,g)) :=
    htim.prodMk_nhds (tendsto_const_nhds (x := (f,g)))
  exact (paste_cont.tendsto (epoch τ f,f,g)).comp hh

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
