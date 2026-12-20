import Conjectures.BrownianBuriedPoints.FiniteArms.Qualitative

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {s t u R : ℝ}

def LocalCut (f : Ω) : Prop :=
  ∃ a t b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧
    ∀ x ∈ Icc a t, ∀ y ∈ Icc t b, X f x = X f y → x = t ∧ y = t

def subtrace (f : Ω) (s u : ℝ) := (fun x => X f x - X f s) '' Icc s u

def Ubiquitous (f : Ω) : Prop :=
  ∀ q : ℚ, 0 ≤ (q:ℝ) → ∀ i k : ℕ, ∀ u : ℝ, (q:ℝ) ≤ u →
    ρ i ≤ dist (X f u) (X f q) → cross (ρ i*ρ k) (ρ i/2) 2 (subtrace f q u)

lemma scale_back (hu : s ≤ u) (hR : 0 < R)
    (hru : R ≤ dist (X f u) (X f s)) {g : Ω} {τ : ℝ} (ht : 0 < τ)
    (he : ∀ x : ℝ, 0 ≤ x → X g (τ*x) = (R:ℂ)⁻¹ * (X f (s+x) - X f s))
    {k : ℕ} (ha : g ∈ arms (ρ k) 2) :
    cross (R*ρ k) (R/2) 2 (subtrace f s u) := by
  have hr := Complex.ofReal_ne_zero.mpr hR.ne'
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu
    (((continuous_X f).dist (continuous_const (y := X f s))).continuousOn)
      (show R ∈ Icc (dist (X f s) (X f s)) (dist (X f u) (X f s)) from
        ⟨by rw [dist_self]; exact hR.le,hru⟩)
  have hv0 := sub_nonneg.mpr hv.1
  have hh : τ*(v-s) ∈ times (rim 1) 0 g := by
    refine ⟨mul_nonneg ht.le hv0,?_⟩
    change ‖0 + X g (τ*(v-s))‖ = 1
    change dist (X f v) (X f s) = R at hv'
    rw [zero_add,he _ hv0,add_sub_cancel, norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hR.le,← dist_eq_norm,hv',inv_mul_cancel₀ hR.ne']
  rw [← goal_unit] at ha
  have hmap : MapsTo (fun z => (R:ℂ)*z) (run 0 1 g) (subtrace f s u) := by
    rintro _ ⟨x,hx,rfl⟩
    have hpos := div_nonneg hx.1 ht.le
    have hle := (div_le_iff₀ ht).mpr
      (show x ≤ (v-s)*τ by rw [mul_comm]; exact hx.2.trans (first_le hh))
    have e := he _ hpos
    rw [mul_div_cancel₀ _ ht.ne'] at e
    refine ⟨s+x/τ,⟨by linarith,by linarith [hv.2]⟩,?_⟩
    dsimp only
    rw [zero_add,e,mul_inv_cancel_left₀ hr]
  have h := cross.scale hr (show cross (ρ k) (1/2) 2 (run 0 1 g) from ha) hmap
  rw [Complex.norm_real,Real.norm_of_nonneg hR.le,← mul_div_assoc,mul_one] at h
  exact h

lemma ubiquitous_ae (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : ∀ k, 1 ≤ prob (P.prod P) (k+1)) : ∀ᵐ f ∂P.prod P, Ubiquitous f := by
  unfold Ubiquitous
  refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun hq => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun k => ?_
  have hk : ∀ᵐ g ∂P.prod P, g ∈ arms (ρ k) 2 := by
    rw [ae_iff]
    change (P.prod P) (arms (ρ k) 2)ᶜ = 0
    rw [← measureReal_eq_zero_iff,probReal_compl_eq_one_sub₀
      (measurable_arms _ (rho_lt k) 2),← prob_eq]
    exact sub_eq_zero.mpr (le_antisymm (h k) measureReal_le_one)
  have hi := rho_pos i
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB.toIsPreBrownianReal
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hi.ne'))
  let a : ℝ≥0 := ⟨q,hq⟩
  have hp := hφ.comp (measurePreserving_shiftMap2 hB.toIsPreBrownianReal a)
  filter_upwards [hp.quasiMeasurePreserving.ae hk] with f hf u hu hr
  apply scale_back hu hi hr ht _ hf
  intro x hpos
  rw [Function.comp_apply,hx _ x hpos,X_shiftMap2 a f hpos]
  rfl


lemma exists_rho {ε : ℝ} (h : 0 < ε) : ∃ k, ρ k < ε := by
  have ht : Tendsto ρ atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  exact (ht.eventually (gt_mem_nhds h)).exists

theorem no_local_cut (h : Ubiquitous f) : ¬ LocalCut f := by
  rintro ⟨a,t,b,ha,hat,htb,hcut⟩
  have hp : X f b ≠ X f t := fun e =>
    htb.ne (hcut t ⟨hat.le,le_rfl⟩ b ⟨htb.le,le_rfl⟩ e.symm).2.symm
  obtain ⟨i,hi⟩ := exists_rho (half_pos (dist_pos.mpr hp))
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp ((continuous_X f).continuousAt (x := t))
    (ρ i/4) (by have := rho_pos i; positivity)
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (max_lt hat (show t-δ < t by linarith))
  obtain ⟨haq,hδq⟩ := max_lt_iff.mp hq
  have near : ∀ x ∈ Icc (q:ℝ) t, dist (X f x) (X f t) < ρ i/4 := by
    intro x hx
    apply hcont
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have hq' := near q ⟨le_rfl,hqt.le⟩
  have hsep : X f q ∉ X f '' Icc t b := by
    rintro ⟨y,hy,he⟩
    exact hqt.ne (hcut q ⟨haq.le,hqt.le⟩ y hy he.symm).1
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp
    ((isCompact_Icc.image (continuous_X f)).isClosed.isOpen_compl) _ hsep
  obtain ⟨k,hk⟩ := exists_rho hε
  have hr : ρ i*ρ k < ε :=
    (mul_le_of_le_one_left (rho_pos _).le (rho_one _).le).trans_lt hk
  have hb : ρ i ≤ dist (X f b) (X f q) := by
    linarith [dist_triangle (X f b) (X f q) (X f t),rho_pos i]
  obtain ⟨γ,hγ,hd⟩ := h q (ha.trans haq.le) i k b (hqt.trans htb).le hb
  let g := fun x => X f x - X f q
  have hg : Continuous g := (continuous_X f).sub continuous_const
  have hit (j : Fin 2) : g t ∈ γ j '' I_unit := by
    have hc : IsPreconnected (γ j '' I_unit) := isPreconnected_Icc.image _ (hγ j).1
    have hs : γ j '' I_unit ⊆ g '' Icc (q:ℝ) t ∪ g '' Icc t b := by
      rw [← image_union,Icc_union_Icc_eq_Icc hqt.le htb.le]
      exact (hγ j).2.2.1.image_subset
    have hl : γ j 0 ∉ g '' Icc t b := by
      rintro ⟨y,hy,hye⟩
      refine he (show X f y ∈ Metric.ball (X f q) ε from ?_) ⟨y,hy,rfl⟩
      rw [Metric.mem_ball,dist_eq_norm]
      exact (congrArg norm hye).trans_lt ((onSphere.mp (hγ j).2.2.2.1).trans_lt hr)
    have hu : γ j 1 ∉ g '' Icc (q:ℝ) t := by
      rintro ⟨x,hx,hxe⟩
      have hx' : dist (X f x) (X f q) = ρ i/2 := by
        rw [dist_eq_norm]; exact (congrArg norm hxe).trans (onSphere.mp (hγ j).2.2.2.2)
      rw [dist_comm (X f q)] at hq'
      linarith [near x hx,dist_triangle (X f x) (X f t) (X f q)]
    have h₀ : γ j 0 ∈ γ j '' I_unit := ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
    have h₁ : γ j 1 ∈ γ j '' I_unit := ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
    obtain ⟨_,hz,⟨x,hx,rfl⟩,⟨y,hy,hy'⟩⟩ := isPreconnected_closed_iff.mp hc _ _
      (isCompact_Icc.image hg).isClosed (isCompact_Icc.image hg).isClosed hs
      ⟨_,h₀,(hs h₀).resolve_right hl⟩ ⟨_,h₁,(hs h₁).resolve_left hu⟩
    have ex := (hcut x ⟨haq.le.trans hx.1,hx.2⟩ y hy (sub_left_inj.mp hy'.symm)).1
    exact ex ▸ hz
  exact disjoint_left.mp (hd 0 1 (by decide)) (hit 0) (hit 1)

theorem of_local_cut (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : 0 < (P.prod P) {f | LocalCut f}) : ∃ c : ℕ → ℝ, ok (P.prod P) c := by
  apply (failure_iff hB).mpr
  by_contra! hn
  apply h.ne'
  have he := ae_iff.mp (show ∀ᵐ f ∂P.prod P, ¬ LocalCut f from by
    filter_upwards [ubiquitous_ae hB hn] with f hf
    exact no_local_cut hf)
  simpa only [not_not] using he


end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
