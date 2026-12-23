import Mathlib
open MeasureTheory Filter Set Topology
namespace ScoreLimits

lemma nm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (e : ℕ → Set Ω) (f : Set Ω) (he : ∀ n, NullMeasurableSet (e n) μ)
    (h : ∀ᵐ r ∂μ, ∀ᶠ n in atTop, r ∈ e n ↔ r ∈ f) :
    NullMeasurableSet f μ := by
  let g := ⋃ n : ℕ, ⋂ j : ℕ, e (n+j)
  have hg : NullMeasurableSet g μ :=
    NullMeasurableSet.iUnion fun _ => NullMeasurableSet.iInter fun _ => he _
  refine hg.congr ?_
  filter_upwards [h] with r hr
  obtain ⟨k,hk⟩ := eventually_atTop.1 hr
  simp only [g,mem_iUnion,mem_iInter]
  constructor
  · rintro ⟨n,a⟩
    exact (hk (n+k) (by omega)).mp (a k)
  · exact fun rf => ⟨k,fun j => (hk _ (by omega : k ≤ k+j)).mpr rf⟩

lemma lim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (e : ℕ → Set Ω) (f : Set Ω) (he : ∀ n, NullMeasurableSet (e n) μ)
    (h : ∀ᵐ r ∂μ, ∀ᶠ n in atTop, r ∈ e n ↔ r ∈ f) :
    Tendsto (fun n => (μ (e n)).toReal) atTop (𝓝 (μ f).toReal) := by
  let F (s : Set Ω) := s.indicator fun _ => (1:ℝ)
  have z (s : Set Ω) (hs : NullMeasurableSet s μ) :
      (μ s).toReal = ∫ r, F s r ∂μ := by
    unfold F
    rw [integral_indicator₀ hs,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [z f (nm e f he h)]
  simp_rw [fun n => z (e n) (he n)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun i => aestronglyMeasurable_const.indicator₀ (he i)) (integrable_const 1) ?_ ?_
  · intro n
    filter_upwards with r
    by_cases a : r ∈ e n <;> simp [F,a]
  filter_upwards [h] with r hr
  apply tendsto_const_nhds.congr'
  filter_upwards [hr] with n hn
  by_cases a : r ∈ f
  · simp [F,a,hn.mpr a]
  · simp [F,a,mt hn.mp a]

end ScoreLimits

open MeasureTheory Filter Set Topology
namespace ScoreLimits

set_option maxHeartbeats 1000000 in
lemma layer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z w : Ω → ℝ) (C : ℝ) (l : ℝ → ℝ) (hz : AEMeasurable z μ)
    (nz : ∀ᵐ r ∂μ, 0 ≤ z r) (_hw : Integrable w μ)
    (h : Integrable (fun r => z r * w r) μ)
    (hl : ∀ t, t ≤ 0 → l t = 0)
    (hp : ∀ t, 0 < t → l t = C * ∫ r, indicator {r | t ≤ z r} w r ∂μ) :
    (∫ t, l t) = C * ∫ r, z r * w r ∂μ := by
  let V : Measure ℝ := volume
  let F (r : Ω) (t : ℝ) := (Ioc 0 (z r)).indicator (fun _ => w r) t
  have hf : AEStronglyMeasurable (Function.uncurry F) (μ.prod V) := by
    have b : NullMeasurableSet ({p : Ω × ℝ | 0 < p.2} ∩ {p : Ω × ℝ | p.2 ≤ z p.1}) (μ.prod V) :=
      ((measurableSet_lt measurable_const measurable_snd).nullMeasurableSet).inter
        (nullMeasurableSet_le measurable_snd.aemeasurable
          (hz.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
    exact (_hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).indicator₀ b
  have fn (r : Ω) (hr : 0 ≤ z r) :
      (∫ t, ‖F r t‖) = ‖z r * w r‖ := by
    simp only [F,norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real,Real.volume_Ioc,
        sub_zero,ENNReal.toReal_ofReal hr,smul_eq_mul,norm_mul,Real.norm_of_nonneg hr]
  have hg : Integrable (Function.uncurry F) (μ.prod V) := by
    refine (integrable_prod_iff hf).mpr ⟨?_,h.norm.congr ?_⟩
    · filter_upwards with r
      change Integrable ((Ioc 0 (z r)).indicator (fun _ => w r)) volume
      apply (integrable_indicator_iff measurableSet_Ioc).mpr
      exact integrableOn_const (by rw [Real.volume_Ioc];finiteness)
    filter_upwards [nz] with r hr using (fn r hr).symm
  have e : l = fun t => C * ∫ r, F r t ∂μ := by
    funext t
    by_cases ht : 0 < t
    · rw [hp t ht]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp [F,indicator,ht]
    · simp [hl t (not_lt.mp ht),F,indicator,ht]
  rw [e,integral_const_mul,←integral_integral_swap (f:=F) hg]
  congr 1
  apply integral_congr_ae
  filter_upwards [nz] with r hr
  unfold F
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real,Real.volume_Ioc,
      sub_zero,ENNReal.toReal_ofReal hr,smul_eq_mul]
end ScoreLimits

open ScoreLimits MeasureTheory Filter Set Topology in
theorem Conjectures.Bsd.ClosureRadcomAgeScoreEventCalculus : (by
  classical
  exact
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      {X Obj : Type*} [LE X] [PartialOrder Obj] [OrderBot Obj] [OrderTop Obj] [TopologicalSpace Obj]
      (cut : X → ℝ → Obj) (lo : Obj) (len : Obj → ℝ) (total : ℝ)
      (x0 : X) (H : Set Ω → Obj → Prop) (z : Ω → ℝ),
      lo = ⊥ →
      (∀ᵐ r ∂μ, 0 ≤ z r) →
      (∃ b : ℝ, ∀ᵐ r ∂μ, z r ≤ b) →
      (∀ t : ℝ, 0 < t → ∃ x : Obj, H {r | t ≤ z r} x) →
      (H ∅ lo) →
      (∀ (e f : Set Ω) (u v : Obj), H e u → H f v → (∀ᵐ r ∂μ, r ∈ e ↔ r ∈ f) → u = v) →
      (∀ (e f : Set Ω) (u v : Obj), H e u → H f v → (∀ᵐ r ∂μ, r ∈ e → r ∈ f) → u ≤ v) →
      (∀ (e : ℕ → Set Ω) (x : ℕ → Obj) (f : Set Ω) (y : Obj),
        (∀ n, H (e n) (x n)) → H f y →
        (∀ᵐ r ∂μ, ∀ᶠ n in Filter.atTop, r ∈ e n ↔ r ∈ f) → Filter.Tendsto x Filter.atTop (nhds y)) →
      (∀ (v : ℝ → Obj), Antitone v →
        (∀ (s : ℕ → ℝ) (t : ℝ), Filter.Tendsto s Filter.atTop (nhdsWithin t (Set.Iic t)) →
          Filter.Tendsto (fun n => v (s n)) Filter.atTop (nhds (v t))) →
        ∀ l u : ℝ, (∀ t : ℝ, t ≤ l → v t = ⊤) → (∀ t : ℝ, u < t → v t = ⊥) →
          MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) * (len (v t) - if t ≤ 0 then total else 0)) MeasureTheory.volume) →
      (∀ (v : ℝ → Obj), Antitone v →
        (∀ (s : ℕ → ℝ) (t : ℝ), Filter.Tendsto s Filter.atTop (nhdsWithin t (Set.Iic t)) →
          Filter.Tendsto (fun n => v (s n)) Filter.atTop (nhds (v t))) →
        MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) * (len (v t) - if t ≤ 0 then total else 0)) MeasureTheory.volume →
        ∃ x : X, ∀ t : ℝ, cut x t = v t) →
      (∀ x y : X, x ≤ y ↔ ∀ t : ℝ, cut x t ≤ cut y t) →
      (∀ t : ℝ, cut x0 t = if t ≤ 0 then ⊤ else ⊥) →
      ∃ f : X, lo = ⊥ ∧ x0 ≤ f ∧ ∀ t : ℝ, 0 < t → H {r | t ≤ z r} (cut f t)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
      (z w : Ω → ℝ) (C : ℝ) (l : ℝ → ℝ),
      AEMeasurable z μ →
      (∀ᵐ r ∂μ, 0 ≤ z r) →
      MeasureTheory.Integrable w μ →
      MeasureTheory.Integrable (fun r : Ω => z r * w r) μ →
      (∀ t : ℝ, t ≤ 0 → l t = 0) →
      (∀ t : ℝ, 0 < t → l t = C * ∫ r : Ω, Set.indicator {r | t ≤ z r} w r ∂μ) →
      (∫ t : ℝ, l t) = C * ∫ r : Ω, z r * w r ∂μ) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
      (e : ℕ → Set Ω) (f : Set Ω),
      (∀ n, MeasureTheory.NullMeasurableSet (e n) μ) →
      (∀ᵐ r ∂μ, ∀ᶠ n in Filter.atTop, r ∈ e n ↔ r ∈ f) →
      Filter.Tendsto (fun n => (μ (e n)).toReal) Filter.atTop (nhds ((μ f).toReal))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      (e : ℕ → Set Ω) (f : Set Ω),
      (∀ n, MeasureTheory.NullMeasurableSet (e n) μ) →
      (∀ᵐ r ∂μ, ∀ᶠ n in Filter.atTop, r ∈ e n ↔ r ∈ f) →
      MeasureTheory.NullMeasurableSet f μ) ∧
    (∀ {Ω : Type*} (P : Set Ω → Prop) (z : Ω → ℝ),
      (∀ (S : Set (Set Ω)), S.Countable → (∀ s ∈ S, P s) → P (Set.sInter S)) →
      (∀ (S : Set (Set Ω)), S.Countable → (∀ s ∈ S, P s) → P (Set.sUnion S)) →
      (∀ t : ℝ, 0 < t → P {r | t < z r}) →
      (∀ t : ℝ, 0 < t → P {r | t ≤ z r}) →
      (∀ a : ℝ, 0 < a → P {r | a ≤ z r}) ∧ (∀ a : ℝ, 0 < a → P {r | a < z r}))) := by
  classical
  refine ⟨?_,layer,lim,nm,fun P z _ _ i j => ⟨j,i⟩⟩
  intro Ω inst μ X Obj l p bot top tp cut lo len total x0 H z hlo hz hb
    ex emp uq mo cont norm admitCut cmp base
  obtain ⟨b,hb⟩ := hb
  choose q hq using ex
  let v (t : ℝ) := if h : 0 < t then q t h else ⊤
  have yes (t) (h : 0 < t) : H {r | t ≤ z r} (v t) := by
    rw [show v t = q t h by simp [v,h]]
    exact hq t h
  have low (t) (h : t ≤ 0) : v t = ⊤ := by simp [v,not_lt.mpr h]
  have high (t) (h : max b 0 < t) : v t = ⊥ := by
    rw [← hlo]
    apply uq _ _ _ _ (yes t ((le_max_right _ _).trans_lt h)) emp
    filter_upwards [hb] with r hr
    simp [not_le.mpr (hr.trans_lt ((le_max_left _ _).trans_lt h))]
  have ant : Antitone v := by
    intro a c ac
    by_cases pa : 0 < a
    · exact mo _ _ _ _ (yes c (pa.trans_le ac)) (yes a pa)
        (Eventually.of_forall fun _ h => ac.trans h)
    rw [low a (not_lt.mp pa)]
    exact le_top
  have lc (s : ℕ → ℝ) (t : ℝ) (ht : Tendsto s atTop (𝓝[≤] t)) :
      Tendsto (fun n => v (s n)) atTop (𝓝 (v t)) := by
    have hn := ht.mono_right nhdsWithin_le_nhds
    have hs : ∀ᶠ n in atTop, s n ≤ t := ht.eventually self_mem_nhdsWithin
    by_cases pt : 0 < t
    · let u n := if 0 < s n then s n else t
      have eq : ∀ᶠ n in atTop, u n = s n := by
        filter_upwards [hn.eventually (lt_mem_nhds pt)] with n h
        exact if_pos h
      have pu n : 0 < u n := by unfold u;split <;> assumption
      have a : Tendsto (fun n => v (u n)) atTop (𝓝 (v t)) := by
        refine cont _ _ _ _ (fun n => yes _ (pu n)) (yes _ pt) ?_
        filter_upwards with r
        rcases le_or_gt t (z r) with k|k
        · filter_upwards [hs,eq] with n h e
          exact iff_of_true (e.symm ▸ h.trans k) k
        filter_upwards [hn.eventually (lt_mem_nhds k),eq] with n h e
        exact iff_of_false (not_le.mpr (e.symm ▸ h)) (not_le.mpr k)
      exact a.congr' (eq.mono fun _ h => congrArg v h)
    rw [low t (not_lt.mp pt)]
    exact tendsto_const_nhds.congr' (hs.mono fun n h => (low _ (h.trans (not_lt.mp pt))).symm)
  obtain ⟨x,hx⟩ := admitCut v ant lc (norm v ant lc 0 (max b 0) low high)
  refine ⟨x,hlo,(cmp _ _).mpr ?_,fun t ht => ?_⟩
  · intro t
    rw [base,hx]
    split
    next h => rw [low _ h]
    exact bot_le
  · rw [hx]
    exact yes _ ht
