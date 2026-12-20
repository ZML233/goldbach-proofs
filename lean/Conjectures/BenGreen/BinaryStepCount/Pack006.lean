import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Measure.Restrict

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/PrefixHitting.lean
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting

theorem measureReal_three_accepts_pos {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (B D₀ D₁ D₂ : Set Ω)
    (hB : 0 < ν.real B)
    (h₀ : ν.real (B \ D₀) ≤ ν.real B / 4)
    (h₁ : ν.real (B \ D₁) ≤ ν.real B / 4)
    (h₂ : ν.real (B \ D₂) ≤ ν.real B / 4) :
    0 < ν.real (D₀ ∩ D₁ ∩ D₂) := by
  let A := D₀ ∩ D₁ ∩ D₂
  let C := (B \ D₀) ∪ (B \ D₁) ∪ (B \ D₂)
  have hsub : B ⊆ A ∪ C := by
    intro x hx
    by_cases h0 : x ∈ D₀
    · by_cases h1 : x ∈ D₁
      · by_cases h2 : x ∈ D₂
        · exact Or.inl ⟨⟨h0,h1⟩,h2⟩
        · exact Or.inr (Or.inr ⟨hx,h2⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨hx,h1⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hx,h0⟩))
  have hu := (measureReal_mono (μ := ν) hsub (measure_ne_top ν _)).trans (measureReal_union_le (μ := ν) A C)
  have hc := (measureReal_union_le (μ := ν) ((B \ D₀) ∪ (B \ D₁)) (B \ D₂)).trans
    (add_le_add_left (measureReal_union_le (μ := ν) (B \ D₀) (B \ D₁)) _)
  change 0 < ν.real A
  change ν.real C ≤ _ at hc
  linarith

 
theorem exists_positive_good_prefix {A : Type*} [m : MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (hℱ : (⨆ n, ℱ n) = m)
    (D : Set A) (hD : MeasurableSet D) (hpos : 0 < μ D) :
    ∃ n, 0 < μ {x | (μ[Dᶜ.indicator (fun _ => (1:ℝ)) | ℱ n]) x ≤ 1/4} := by
  let f := Dᶜ.indicator (fun _ : A => (1:ℝ))
  have hfi : Integrable f μ := (integrable_const _).indicator hD.compl
  have hfm : StronglyMeasurable[⨆ n, ℱ n] f := by
    rw [hℱ]
    exact stronglyMeasurable_const.indicator hD.compl
  have hlim := hfi.tendsto_ae_condExp hfm
  let G (n : ℕ) : Set A := {x | (μ[f | ℱ n]) x ≤ 1/4}
  have hev : ∀ᵐ x ∂μ, x ∈ D → x ∈ ⋃ n, G n := by
    filter_upwards [hlim] with x h
    intro hx
    have hfx : f x = 0 := Set.indicator_of_notMem (by simpa using hx) _
    rw [hfx] at h
    have ht : ∀ᶠ n in atTop, (μ[f | ℱ n]) x < 1/4 :=
      h.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n,hn⟩ := ht.exists
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have H := measure_mono_ae hev
  exact exists_measure_pos_of_not_measure_iUnion_null (hpos.trans_le H).ne'

 
theorem sameSetHit_of_prefix_conditionals
    {A Ω : Type*} [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Filtration ℕ mA) (J : Filtration ℕ mΩ) (hF : (⨆ n, F n) = mA)
    (X : Fin 3 → Ω → A)
    (hXm : ∀ j, Measurable (X j))
    (hPrefixM : ∀ n j, @Measurable Ω A (J n) (F n) (X j))
    (hPrefixHit : ∀ n B, MeasurableSet[F n] B → 0 < μ B →
      0 < ν (X 0 ⁻¹' B ∩ X 1 ⁻¹' B ∩ X 2 ⁻¹' B))
    (D : Set A) (hD : MeasurableSet D) (hDpos : 0 < μ D)
    (hCond : ∀ n j,
      (ν[(X j ⁻¹' Dᶜ).indicator (fun _ => (1:ℝ)) | J n]) =ᵐ[ν]
        fun x => (μ[Dᶜ.indicator (fun _ => (1:ℝ)) | F n]) (X j x)) :
    0 < ν (X 0 ⁻¹' D ∩ X 1 ⁻¹' D ∩ X 2 ⁻¹' D) := by
  obtain ⟨n,hn⟩ := exists_positive_good_prefix μ F hF D hD hDpos
  let f := Dᶜ.indicator (fun _ : A => (1:ℝ))
  let S : Set A := {x | (μ[f | F n]) x ≤ 1/4}
  have hS : MeasurableSet[F n] S := by
    have hm : @Measurable A ℝ (F n) _ (μ[f | F n]) := stronglyMeasurable_condExp.measurable
    exact hm measurableSet_Iic
  let B := X 0 ⁻¹' S ∩ X 1 ⁻¹' S ∩ X 2 ⁻¹' S
  have hB : MeasurableSet[J n] B :=
    ((hPrefixM n 0 hS).inter (hPrefixM n 1 hS)).inter (hPrefixM n 2 hS)
  have hBp : 0 < ν.real B := ENNReal.toReal_pos (hPrefixHit n S hS hn).ne' (measure_ne_top ν B)
  have hfail (j : Fin 3) : ν.real (B \ (X j ⁻¹' D)) ≤ ν.real B/4 := by
    let U := X j ⁻¹' Dᶜ
    have hU : MeasurableSet U := hXm j hD.compl
    let b := U.indicator (fun _ : Ω => (1:ℝ))
    have hbi : Integrable b ν := (integrable_const _).indicator hU
    have hSimp : ∫ x in B, b x ∂ν = ν.real (B \ (X j ⁻¹' D)) := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hU]
      congr 1
      ext x
      simp [U, and_comm]
    rw [← hSimp, ← setIntegral_condExp (J.le n) hbi hB]
    have hae : ∀ᵐ x ∂ν.restrict B, (ν[b | J n]) x ≤ (1/4 : ℝ) := by
      rw [ae_restrict_iff' (J.le n B hB)]
      filter_upwards [hCond n j] with x hx
      intro hxB
      rw [hx]
      have hxS : X j x ∈ S := by
        fin_cases j
        · exact hxB.1.1
        · exact hxB.1.2
        · exact hxB.2
      exact hxS
    have H := integral_mono_ae integrable_condExp.integrableOn (integrable_const _) hae
    rw [setIntegral_const, smul_eq_mul] at H
    exact H.trans_eq (by ring)
  have hp := measureReal_three_accepts_pos ν B (X 0 ⁻¹' D) (X 1 ⁻¹' D) (X 2 ⁻¹' D)
    hBp (hfail 0) (hfail 1) (hfail 2)
  exact ENNReal.toReal_pos_iff.mp hp |>.1

end PrefixHitting
end Green17
end

-- Green17/JointPrefixConditional.lean
section
open MeasureTheory ProbabilityTheory Set
namespace Green17.PrefixHitting

 
theorem condExp_jointHead_eq_integral_tail {Ω H T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → H) (Y : Ω → T) (hx : Measurable X) (hy : Measurable Y)
    (hind : IndepFun X Y μ)
    (g : H × T → ℝ) (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω => g (X ω,Y ω)) μ) :
    μ[(fun ω => g (X ω,Y ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => ∫ y, g (X ω,y) ∂μ.map Y := by
  let A := μ.map X
  let B := μ.map Y
  let Z : Ω → H × T := fun ω => (X ω,Y ω)
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hz : Measurable Z := hx.prodMk hy
  have he : μ.map Z = A.prod B := hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hi : Integrable g (A.prod B) := by
    rw [← he]
    exact (integrable_map_measure hg.aestronglyMeasurable hz.aemeasurable).2 hgi
  let q (x : H) := ∫ y, g (x,y) ∂B
  have hq : StronglyMeasurable q := hg.integral_prod_right'
  have hqi : Integrable (q ∘ X) μ := hi.integral_prod_left.comp_measurable hx
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hgi
     (fun _ _ _ => hqi.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := hs
    have htZ : Z ⁻¹' (t ×ˢ univ) = X ⁻¹' t := by ext ω; simp [Z]
    change (∫ ω in X ⁻¹' t, q (X ω) ∂μ) = ∫ ω in X ⁻¹' t, g (Z ω) ∂μ
    rw [← setIntegral_map ht hq.aestronglyMeasurable hx.aemeasurable]
    rw [← htZ, ← setIntegral_map (ht.prod MeasurableSet.univ) hg.aestronglyMeasurable hz.aemeasurable,
      he]
    simpa only [setIntegral_univ,q,A] using (setIntegral_prod (s := t) (t := univ) g hi.integrableOn).symm
  · change AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] (q ∘ X) μ
    have hXm : @Measurable Ω H (MeasurableSpace.comap X inferInstance) _ X := fun s hs => ⟨s,hs,rfl⟩
    exact (hq.measurable.comp hXm).stronglyMeasurable.aestronglyMeasurable

 
theorem condExp_jointHead_eq_marginal {Ω M H P T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace H] [MeasurableSpace P]
    [MeasurableSpace T] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure M) [IsProbabilityMeasure μ]
    (X : Ω → M) (hm : MeasurePreserving X ν μ)
    (H₀ : Ω → H) (hH₀ : Measurable H₀)
    (p : M → P) (hp : Measurable p) (t : M → T) (ht : Measurable t)
    (s : H → P) (hs : Measurable s) (hsel : p ∘ X = s ∘ H₀)
    (hI : IndepFun p t μ) (hJ : IndepFun H₀ (t ∘ X) ν)
    (g : P × T → ℝ) (hg : StronglyMeasurable g)
    (hi : Integrable (fun x => g (p x,t x)) μ) :
    ν[(fun x => g (p (X x),t (X x))) | MeasurableSpace.comap H₀ inferInstance] =ᵐ[ν]
      (μ[(fun x => g (p x,t x)) | MeasurableSpace.comap p inferInstance]) ∘ X := by
  let u (x : H × T) := g (s x.1,x.2)
  have hu : StronglyMeasurable u := (hg.measurable.comp
    ((hs.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hs' (x : Ω) : p (X x) = s (H₀ x) := congrFun hsel x
  have hfun : (fun x => u (H₀ x,(t ∘ X) x)) = (fun x => g (p x,t x)) ∘ X := by
    funext x
    simp only [Function.comp_apply,u,hs']
  have hi' : Integrable (fun x => u (H₀ x,(t ∘ X) x)) ν := by
    have hiMap : Integrable (fun x => g (p x,t x)) (ν.map X) := by rwa [hm.map_eq]
    rw [hfun]
    exact hiMap.comp_measurable hm.measurable
  have hL := condExp_jointHead_eq_integral_tail ν H₀ (t ∘ X) hH₀ (ht.comp hm.measurable)
    hJ u hu hi'
  rw [hfun] at hL
  have hR := condExp_jointHead_eq_integral_tail μ p t hp ht hI g hg hi
  have hR' := ae_of_ae_map hm.measurable.aemeasurable (by rwa [hm.map_eq])
  have hTail : ν.map (t ∘ X) = μ.map t := by
    rw [← Measure.map_map ht hm.measurable,hm.map_eq]
  filter_upwards [hL,hR'] with x hLx hRx
  refine hLx.trans (Eq.trans ?_ hRx.symm)
  simp only [u,← hs',hTail]

end Green17.PrefixHitting
end

-- Green17/CompactShiftHitting.lean
section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting

theorem exists_good_shift_neighborhood
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [ν.IsAddLeftInvariant] [ν.InnerRegular] [IsLocallyFiniteMeasure ν]
    (B : Set G) (hB : MeasurableSet B) (hpos : 0 < ν B) :
    ∃ V : Set G, IsOpen V ∧ 0 ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
        0 < ν (((a + ·) ⁻¹' B) ∩ ((b + ·) ⁻¹' B) ∩ ((c + ·) ⁻¹' B)) := by
  obtain ⟨K,hKB,hK,hKpos⟩ := hB.exists_lt_isCompact (r := 0) hpos
  have hKtop : ν K ≠ ∞ := hK.measure_lt_top.ne
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKreal : 0 < ν.real K := ENNReal.toReal_pos hKpos.ne' hKtop
  let r := ENNReal.ofReal (ν.real K/4)
  have hr : r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  obtain ⟨U,hKU,hU,hUval⟩ := hK.exists_isOpen_lt_add (μ := ν) hr
  have hUtop : ν U ≠ ∞ := (hUval.trans_le le_top).ne
  have hUr : ν.real U < ν.real K + ν.real K/4 := by
    have hu : (ν K+r) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hKtop,ENNReal.ofReal_ne_top⟩
    have h := (ENNReal.toReal_lt_toReal hUtop hu).2 hUval
    rw [ENNReal.toReal_add hKtop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hdiff : ν.real (U \ K) ≤ ν.real K/4 := by
    have h := measureReal_sdiff_add_inter (μ := ν) hKmeas hUtop (s := U)
    rw [inter_eq_right.mpr hKU] at h
    linarith
  have hopen : IsOpen ((fun p : G × G => p.1 + p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.add continuous_snd)
  have hU0 : ({0} : Set G) ×ˢ K ⊆ (fun p : G × G => p.1+p.2) ⁻¹' U := by
    rintro ⟨a,k⟩ ⟨ha,hk⟩
    change a = 0 at ha
    subst a
    simpa using hKU hk
  obtain ⟨V,W,hV,_,hV0,hKW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK hopen hU0
  refine ⟨V,hV,hV0 (by simp),?_⟩
  intro a ha b hb c hc
  let S (v : G) := (v + ·) ⁻¹' K
  have hLoss (v : G) (hv : v ∈ V) : ν.real (K \ S v) ≤ ν.real K/4 := by
    have hs : K \ S v ⊆ (v + ·) ⁻¹' (U \ K) := by
      intro x hx
      exact ⟨hVW (show (v,x) ∈ V ×ˢ W from ⟨hv,hKW hx.1⟩),hx.2⟩
    have htop : ν ((v + ·) ⁻¹' (U \ K)) ≠ ∞ := by
      rw [measure_preimage_add]
      exact measure_ne_top_of_subset sdiff_subset hUtop
    have hh := (measureReal_mono (μ := ν) hs htop)
    rw [show ν.real ((v + ·) ⁻¹' (U \ K)) = ν.real (U \ K) from
      congrArg ENNReal.toReal (measure_preimage_add ν v _)] at hh
    exact hh.trans hdiff
  let ν' := ν.restrict K
  let : IsFiniteMeasure ν' := ⟨by simpa [ν'] using hK.measure_lt_top (μ := ν)⟩
  have hp : 0 < ν'.real univ := by
    simpa [ν',Measure.real] using hKreal
  have hS (v : G) : MeasurableSet (S v) :=
    ((continuous_const.add continuous_id).measurable) hKmeas
  have hRest (v : G) (hv : v ∈ V) : ν'.real (univ \ S v) ≤ ν'.real univ/4 := by
    have he : (univ \ S v) ∩ K = K \ S v := by ext x; simp [and_comm]
    have hma : MeasurableSet (univ \ S v) := MeasurableSet.univ.diff (hS v)
    unfold ν'
    rw [measureReal_restrict_apply hma,he,measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact hLoss v hv
  have hpos' := measureReal_three_accepts_pos ν' univ (S a) (S b) (S c)
    hp (hRest a ha) (hRest b hb) (hRest c hc)
  have hh := ENNReal.toReal_pos_iff.mp hpos' |>.1
  exact hh.trans_le ((Measure.restrict_le_self (μ := ν) (s := K) (S a ∩ S b ∩ S c)) |>.trans (measure_mono (by
    intro z hz
    exact ⟨⟨hKB hz.1.1,hKB hz.1.2⟩,hKB hz.2⟩)))

 
theorem sameSetHit_common_add
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (μ γ : Measure G) [μ.IsAddLeftInvariant] [μ.InnerRegular] [IsLocallyFiniteMeasure μ]
    [IsProbabilityMeasure γ]
    (ξ : Measure (G × G × G)) [IsProbabilityMeasure ξ]
    (hac : μ ≪ γ)
    (hzero : ∀ V : Set G, IsOpen V → 0 ∈ V → 0 < ξ (V ×ˢ (V ×ˢ V)))
    (B : Set G) (hB : MeasurableSet B) (hpos : 0 < γ B)
    (hrev : γ ≪ μ) :
    0 < (γ.prod ξ) {q | q.2.1+q.1 ∈ B ∧ q.2.2.1+q.1 ∈ B ∧ q.2.2.2+q.1 ∈ B} := by
  have hmpos : 0 < μ B := by
    by_contra! h
    exact hpos.ne' (hrev (nonpos_iff_eq_zero.mp h))
  obtain ⟨V,hV,hV0,hVhit⟩ := exists_good_shift_neighborhood μ B hB hmpos
  let A : Set (G × (G × G × G)) :=
    {q | q.2.1+q.1 ∈ B ∧ q.2.2.1+q.1 ∈ B ∧ q.2.2.2+q.1 ∈ B}
  have hA : MeasurableSet A := by
    change MeasurableSet
      (((fun q : G × (G × G × G) => q.2.1+q.1) ⁻¹' B) ∩
        (((fun q : G × (G × G × G) => q.2.2.1+q.1) ⁻¹' B) ∩
        ((fun q : G × (G × G × G) => q.2.2.2+q.1) ⁻¹' B)))
    exact (hB.preimage (by fun_prop)).inter ((hB.preimage (by fun_prop)).inter (hB.preimage (by fun_prop)))
  rw [show {q : G × (G × G × G) | _} = A from rfl, Measure.prod_apply_symm hA]
  let J (s : G × G × G) := γ ((fun x : G => (x,s)) ⁻¹' A)
  have hJ : Measurable J := measurable_measure_prodMk_right hA
  rw [lintegral_pos_iff_support hJ]
  refine (hzero V hV hV0).trans_le (measure_mono ?_)
  intro s hs
  have H := hVhit s.1 hs.1 s.2.1 hs.2.1 s.2.2 hs.2.2
  have He : ((fun x : G => (x,s)) ⁻¹' A) =
      ((s.1+·) ⁻¹' B) ∩ ((s.2.1+·) ⁻¹' B) ∩ ((s.2.2+·) ⁻¹' B) := by
    ext x
    simp only [A,mem_preimage,mem_inter_iff,mem_ofPred_eq]
    tauto
  change J s ≠ 0
  intro he
  exact H.ne' (He ▸ hac he)

end PrefixHitting
end Green17
end

-- Green17/IndependentPrefixHitting.lean
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Green17.PrefixHitting

 
theorem sameSetHit_of_independent_prefixes
    {M Ω : Type*} [mM : MeasurableSpace M] [mΩ : MeasurableSpace Ω]
    (μ : Measure M) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Filtration ℕ mM) (J : Filtration ℕ mΩ) (hF : (⨆ n, F n) = mM)
    (X : Fin 3 → Ω → M) (hXm : ∀ j, MeasurePreserving (X j) ν μ)
    (P T H : ℕ → Type*) [∀ n, MeasurableSpace (P n)] [∀ n, MeasurableSpace (T n)]
    [∀ n, MeasurableSpace (H n)]
    (p : ∀ n, M → P n) (t : ∀ n, M → T n) (q : ∀ n, Ω → H n)
    (hp : ∀ n, Measurable (p n)) (ht : ∀ n, Measurable (t n)) (hq : ∀ n, Measurable (q n))
    (hFp : ∀ n, F n = MeasurableSpace.comap (p n) inferInstance)
    (hJq : ∀ n, J n = MeasurableSpace.comap (q n) inferInstance)
    (s : ∀ n, Fin 3 → H n → P n) (hs : ∀ n j, Measurable (s n j))
    (hsel : ∀ n j, (p n) ∘ X j = (s n j) ∘ q n)
    (r : ∀ n, P n × T n → M) (hr : ∀ n, Measurable (r n))
    (hrec : ∀ n, ∀ᵐ x ∂μ, r n (p n x,t n x) = x)
    (hmarg : ∀ n, IndepFun (p n) (t n) μ) (hjoint : ∀ n j, IndepFun (q n) ((t n) ∘ X j) ν)
    (hHit : ∀ n B, MeasurableSet[F n] B → 0 < μ B →
      0 < ν (X 0 ⁻¹' B ∩ X 1 ⁻¹' B ∩ X 2 ⁻¹' B))
    (D : Set M) (hD : MeasurableSet D) (hpos : 0 < μ D) :
    0 < ν (X 0 ⁻¹' D ∩ X 1 ⁻¹' D ∩ X 2 ⁻¹' D) := by
  refine sameSetHit_of_prefix_conditionals μ ν F J hF X (fun j => (hXm j).measurable)
    ?_ hHit D hD hpos ?_
  · intro n j
    rw [hFp,hJq]
    intro B hB
    obtain ⟨B,hB,rfl⟩ := hB
    refine ⟨(s n j) ⁻¹' B, hs n j hB, ?_⟩
    change (s n j ∘ q n) ⁻¹' B = (p n ∘ X j) ⁻¹' B
    rw [hsel]
  · intro n j
    rw [hFp,hJq]
    let f := Dᶜ.indicator (fun _ : M => (1:ℝ))
    let g := f ∘ r n
    have hf : Integrable f μ := (integrable_const _).indicator hD.compl
    have hg : StronglyMeasurable g :=
      ((measurable_const.indicator hD.compl).comp (hr n)).stronglyMeasurable
    have he : (fun x => g (p n x,t n x)) =ᵐ[μ] f := by
      filter_upwards [hrec n] with x hx
      exact congrArg f hx
    have he' := ae_of_ae_map (hXm j).measurable.aemeasurable (by rwa [(hXm j).map_eq] :
      ∀ᵐ x ∂ν.map (X j), g (p n x,t n x) = f x)
    have h := condExp_jointHead_eq_marginal ν μ (X j) (hXm j) (q n) (hq n)
      (p n) (hp n) (t n) (ht n) (s n j) (hs n j) (hsel n j) (hmarg n) (hjoint n j)
      g hg (hf.congr he.symm)
    have hL : (fun x => g (p n (X j x),t n (X j x))) =ᵐ[ν]
        (X j ⁻¹' Dᶜ).indicator (fun _ => (1:ℝ)) := by
      filter_upwards [he'] with x hx
      classical
      simpa [f, Set.indicator_apply] using hx
    have hR := ae_of_ae_map (hXm j).measurable.aemeasurable
      (show ∀ᵐ x ∂ν.map (X j), (μ[(fun x => g (p n x,t n x)) | MeasurableSpace.comap (p n) inferInstance]) x =
        (μ[f | MeasurableSpace.comap (p n) inferInstance]) x by
        rw [(hXm j).map_eq]
        exact condExp_congr_ae he)
    exact (condExp_congr_ae hL.symm).trans (h.trans hR)

end Green17.PrefixHitting
end

-- Green17/CompatibleHeadPaths.lean
section
open MeasureTheory Set Filter
namespace Green17.PrefixHitting

variable {P : ℕ → Type*} [∀ n, MeasurableSpace (P n)]
variable (r : ∀ n l, n ≤ l → P l → P n)

def compatibleHeadPaths : Set (∀ n, P n) :=
  {p | ∀ n l (h : n ≤ l), r n l h (p l) = p n}

def compatibleHead (n : ℕ) (p : compatibleHeadPaths r) : P n := p.val n

theorem measurable_compatibleHead (n : ℕ) : Measurable (compatibleHead r n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

theorem measurableSet_compatibleHeadPaths [∀ n, MeasurableEq (P n)]
    (hr : ∀ n l h, Measurable (r n l h)) : MeasurableSet (compatibleHeadPaths r) := by
  classical
  unfold compatibleHeadPaths
  have h (n l : ℕ) : MeasurableSet {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} := by
    by_cases hnl : n ≤ l
    · have he : {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} =
        {p : (∀ n, P n) | r n l hnl (p l) = p n} := by
        ext p
        exact ⟨fun h => h hnl,fun h _ => h⟩
      rw [he]
      exact measurableSet_eq_fun ((hr n l hnl).comp (measurable_pi_apply l)) (measurable_pi_apply n)
    · have he : {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} = univ := by
        ext p
        exact ⟨fun _ => mem_univ _,fun _ hp => (hnl hp).elim⟩
      rw [he]
      exact MeasurableSet.univ
  have he : {p : (∀ n, P n) | ∀ n l (h : n ≤ l), r n l h (p l) = p n} =
      ⋂ n, ⋂ l, {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iInter (h n))

 
def compatibleHeadFiltration (hr : ∀ n l h, Measurable (r n l h)) :
    Filtration ℕ (inferInstance : MeasurableSpace (compatibleHeadPaths r)) where
  seq n := MeasurableSpace.comap (compatibleHead r n) inferInstance
  mono' := by
    intro n l h B hB
    obtain ⟨B,hB,rfl⟩ := hB
    refine ⟨(r n l h) ⁻¹' B, hr n l h hB,?_⟩
    ext p
    change r n l h (p.val l) ∈ B ↔ p.val n ∈ B
    rw [p.property n l h]
  le' n := (measurable_compatibleHead r n).comap_le

theorem compatibleHeadFiltration_exhausts (hr : ∀ n l h, Measurable (r n l h)) :
    (⨆ n, compatibleHeadFiltration r hr n) = (inferInstance : MeasurableSpace (compatibleHeadPaths r)) := by
  change (⨆ n, MeasurableSpace.comap (compatibleHead r n) inferInstance) =
    MeasurableSpace.comap (Subtype.val : compatibleHeadPaths r → (∀ n, P n)) inferInstance
  rw [MeasurableSpace.comap_process_pi]
  rfl

 
theorem map_compatiblePath_comap [∀ n, MeasurableEq (P n)]
    (hr : ∀ n l h, Measurable (r n l h)) (μ : Measure (∀ n, P n))
    (hμ : ∀ᵐ x ∂μ, x ∈ compatibleHeadPaths r) :
    (μ.comap (Subtype.val : compatibleHeadPaths r → (∀ n, P n))).map Subtype.val = μ := by
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_compatibleHeadPaths r hr)).map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem hμ]

 
theorem compatibleHead_measure_ext (hr : ∀ n l h, Measurable (r n l h))
    (μ ν : Measure (compatibleHeadPaths r)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n, μ.map (compatibleHead r n) = ν.map (compatibleHead r n)) : μ = ν := by
  let F := compatibleHeadFiltration r hr
  let C : Set (Set (compatibleHeadPaths r)) := ⋃ n, {B | MeasurableSet[F n] B}
  have hgen : (inferInstance : MeasurableSpace (compatibleHeadPaths r)) = MeasurableSpace.generateFrom C := by
    rw [show MeasurableSpace.generateFrom C = ⨆ n, F n from
      MeasurableSpace.generateFrom_iUnion_measurableSet F]
    exact (compatibleHeadFiltration_exhausts r hr).symm
  have hC : IsPiSystem C := by
    intro B hB S hS _
    obtain ⟨n,hn⟩ := mem_iUnion.mp hB
    obtain ⟨l,hl⟩ := mem_iUnion.mp hS
    exact mem_iUnion.mpr ⟨max n l, (F.mono (Nat.le_max_left n l) _ hn).inter
      (F.mono (Nat.le_max_right n l) _ hl)⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) hgen hC ?_
    (fun _ => mem_iUnion.mpr ⟨0,(MeasurableSet.univ : MeasurableSet[F 0] univ)⟩)
    (fun _ => measure_ne_top μ _) ?_
  · ext x
    exact iff_true_intro (mem_iUnion.mpr ⟨0,mem_univ x⟩)
  · intro B hB
    obtain ⟨n,hn⟩ := mem_iUnion.mp hB
    obtain ⟨S,hS,rfl⟩ := hn
    rw [← Measure.map_apply (measurable_compatibleHead r n) hS,h n,
      Measure.map_apply (measurable_compatibleHead r n) hS]

 
theorem exists_compatibleHeadLift {Ω : Type*} [MeasurableSpace Ω]
    [∀ n, MeasurableEq (P n)] (hr : ∀ n l h, Measurable (r n l h))
    (ν : Measure Ω) (x : Ω → (∀ n, P n)) (hx : Measurable x)
    (x₀ : compatibleHeadPaths r) (ha : ∀ᵐ ω ∂ν, x ω ∈ compatibleHeadPaths r) :
    ∃ y : Ω → compatibleHeadPaths r, Measurable y ∧
      (Subtype.val ∘ y) =ᵐ[ν] x := by
  classical
  let B := x ⁻¹' compatibleHeadPaths r
  let z : Ω → (∀ n, P n) := B.piecewise x (fun _ => x₀.val)
  have hB : MeasurableSet B := hx (measurableSet_compatibleHeadPaths r hr)
  have hz : Measurable z := Measurable.piecewise hB hx measurable_const
  have hz' (ω : Ω) : z ω ∈ compatibleHeadPaths r := by
    by_cases hw : ω ∈ B
    · rw [show z ω = x ω from piecewise_eq_of_mem B _ _ hw]
      exact hw
    · rw [show z ω = x₀.val from piecewise_eq_of_notMem B _ _ hw]
      exact x₀.property
  refine ⟨fun ω => ⟨z ω,hz' ω⟩,hz.subtype_mk,?_⟩
  filter_upwards [ha] with ω hω
  change z ω = x ω
  exact piecewise_eq_of_mem B x (fun _ => x₀.val) hω

end Green17.PrefixHitting
end
