import Conjectures.BrownianBuriedPoints.FiniteContact.Goal

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community Excursions and Avoidance modules, Apache-2.0.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube
noncomputable section

lemma uniform_compact {μ : Measure Ω} {Q : Set ℂ → Prop}
    (hf : Feasible μ Q) {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ band) :
    ∃ p : ℝ, 0 < p ∧ ∀ z ∈ K, p ≤ μ.real (trial Q 1 z) := by
  refine hk.induction_on (p := fun A => ∃ p : ℝ, 0 < p ∧ ∀ z ∈ A, p ≤ μ.real (trial Q 1 z))
    ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro A B h ⟨p,hp,hp'⟩
    exact ⟨p,hp,fun z hz => hp' z (h hz)⟩
  · rintro A B ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
    exact ⟨min p q,lt_min hp hq,fun z hz => hz.elim
      (fun h => (min_le_left _ _).trans (hp' z h))
      (fun h => (min_le_right _ _).trans (hq' z h))⟩
  · intro x hx
    obtain ⟨p,hp,hp'⟩ := hf x (hs hx)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hp',p,hp,fun _ h => h⟩

lemma image_probability {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Ω → Ω}
    (hp : MeasurePreserving φ μ μ) {E D : Set Ω} (h : MapsTo φ E D) :
    μ.real E ≤ μ.real D :=
  ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono (show E ⊆ φ ⁻¹' D from h)).trans
    (hp.measure_preimage_le D))

lemma zoom {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {k : ℂ} (hk : k ≠ 0) :
    ∃ τ : ℝ≥0, 0 < (τ:ℝ) ∧ ∃ φ : Ω → Ω, MeasurePreserving φ (P.prod P) (P.prod P) ∧
      ∀ f t, 0 ≤ t → X (φ f) (τ*t) = k * X f t := by
  let τ : ℝ≥0 := ⟨‖k‖^2,sq_nonneg _⟩
  have hk0 := norm_pos_iff.mpr hk
  have ht : 0 < (τ:ℝ) := sq_pos_of_pos hk0
  have ht' : τ ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨τ,ht,_,(measurePreserving_scaleMap2 hB (inv_ne_zero ht')).comp
    (measurePreserving_rotMap2 hB k.arg),?_⟩
  intro f t h
  have hs : Real.sqrt ((τ⁻¹:ℝ≥0) : ℝ) = ‖k‖⁻¹ := by
    rw [NNReal.coe_inv,Real.sqrt_inv]
    exact congrArg Inv.inv (Real.sqrt_sq hk0.le)
  rw [Function.comp_apply,X_scaleMap2 _ _ (mul_nonneg ht.le h),hs,Complex.ofReal_inv,
    inv_inv,NNReal.coe_inv,inv_mul_cancel_left₀ ht.ne',X_rotMap2,← mul_assoc,
    Complex.norm_mul_exp_arg_mul_I]

lemma pull_finite (F : Finset ℂ) {g : ℂ → ℂ} (hi : Function.Injective g) :
    ∃ E : Finset ℂ, ∀ z, g z ∈ F → z ∈ E := by
  have h := F.finite_toSet.preimage hi.injOn
  exact ⟨h.toFinset,fun _ hz => h.mem_toFinset.mpr hz⟩

lemma scale_piece {μ : Measure Ω} {A : Tile μ} {s : ℝ} {C : Set ℂ}
    (h : A.piece s C) (r : ℝ) :
    A.piece (s*r) ((fun z => (r:ℂ)*z) '' C) := by
  obtain ⟨x,hx,D,hq,hc,hb,rfl⟩ := h
  refine ⟨x,hx,D,hq,hc,hb,?_⟩
  rw [image_image,Complex.ofReal_mul]
  congr 1
  funext z
  ring

lemma scale_mark {μ : Measure Ω} (L : Layout μ) {r : ℝ} (hr : 0 < r) {S U : Set ℂ}
    (h : present (L.route 1 2) S) (hs : MapsTo (fun z => (r:ℂ)*z) S U) :
    L.links.mark r U := by
  intro F
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨E,he⟩ := pull_finite F (g := fun z => (r:ℂ)*z) (mul_right_injective₀ hr')
  obtain ⟨C,hc,hpc,⟨D,hd,hd'⟩,G,hg,hg'⟩ := h E
  refine ⟨(fun z => (r:ℂ)*z) '' C,?_,hr,hpc.image _ (by fun_prop),
    ⟨_,image_mono hd,?_⟩,_,image_mono hg,scale_piece hg' r⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨hs (hc hz).1,fun h' => (hc hz).2 (he z h')⟩
  simpa only [one_mul] using scale_piece hd' r

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
