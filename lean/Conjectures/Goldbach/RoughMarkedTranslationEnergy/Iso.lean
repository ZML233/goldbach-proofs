import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Defs

/- Adapted from carl-joseph-lee, RoughAllRankHingeIsometry.
   Approximate continuous data on the compact exponential image of the interval. -/
open MeasureTheory
noncomputable section
namespace QMark
open Finset Filter Real HingeSpace
open scoped Classical Topology

local instance fibersIso : MeasurableSpace HingeSpace.Ω := HingeSpace.fibers

private def GoodOn (u : ℝ) (f : ℝ → ℝ) (C : ℝ) (p : ℕ → Polynomial ℝ) : Prop :=
  (∀ n, ∀ z ∈ Set.Icc 0 u, ‖packet (p n) z‖ ≤ C) ∧
  (∀ z ∈ Set.Icc 0 u, Tendsto (fun n => packet (p n) z) atTop (𝓝 (f z)))

set_option maxHeartbeats 1300000 in
private lemma approxOn {u : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 u)) :
    ∃ (C : ℝ) (p : ℕ → Polynomial ℝ), GoodOn u f C p := by
  let c := exp (-u)
  have hc : 0 < c := exp_pos _
  have pos {t : ℝ} (ht : t ∈ Set.Icc c 1) : 0 < t := hc.trans_le ht.1
  have maps : Set.MapsTo (fun t => -Real.log t) (Set.Icc c 1) (Set.Icc 0 u) := by
    intro t ht
    have hl := Real.log_le_log hc ht.1
    dsimp [c] at hl
    rw [Real.log_exp] at hl
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (pos ht).le ht.2), by dsimp; linarith⟩
  let h (t : ℝ) := f (-Real.log t) / t
  have hcont : ContinuousOn h (Set.Icc c 1) :=
    (hf.comp ((Real.continuousOn_log.mono (fun _ ht => (pos ht).ne')).neg) maps).div
      continuousOn_id (fun _ ht => (pos ht).ne')
  let H : C(Set.Icc c 1, ℝ) := ⟨_, hcont.domRestrict⟩
  choose p hp using fun n : ℕ => exists_polynomial_near_continuousMap c 1 H
    (1 / ((n:ℝ) + 1)) (by positivity)
  have err (n : ℕ) (z : ℝ) (hz : z ∈ Set.Icc 0 u) :
      |packet (p n) z - f z| ≤ 1/((n:ℝ)+1) := by
    have ht : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz.1)
    have hb : c ≤ exp (-z) := exp_le_exp.mpr (neg_le_neg hz.2)
    have e := ((ContinuousMap.norm_coe_le_norm
      ((p n).toContinuousMapOn (Set.Icc c 1) - H) ⟨exp (-z), hb, ht⟩).trans (hp n).le)
    change ‖(p n).eval (exp (-z)) - h (exp (-z))‖ ≤ _ at e
    have he : exp (-z) * h (exp (-z)) = f z := by
      unfold h
      rw [Real.log_exp,neg_neg,← mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ (exp_pos _).ne']
    rw [packet, ← he, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    rw [norm_eq_abs] at e
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans e
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨1 + M, p, ?_, ?_⟩
  · intro n z hz
    refine (norm_le_norm_sub_add (packet (p n) z) (f z)).trans (add_le_add ?_ (hM z hz))
    rw [norm_eq_abs]
    exact (err n z hz).trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by simp) |>.trans (by norm_num : (1:ℝ)/1 ≤ 1))
  · intro z hz
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (err n z hz).trans_lt hn

private lemma up_total (u : ℝ) (k : ℕ) (y : Fin k → ℝ) :
    ∑ i, up k u y i = u := by
  rw [Fin.sum_univ_castSucc]
  simp [up]

private lemma B_limitOn {u C : ℝ} {f : ℝ → ℝ} {p : ℕ → Polynomial ℝ}
    (hp : GoodOn u f C p) (w : Ω) :
    Tendsto (fun n => B u (packet (p n)) w) atTop (𝓝 (B u f w)) := by
  obtain ⟨k,y⟩ := w
  by_cases h : ∀ i, 0 < up k u y i
  · have sub (J : Finset (Fin (k+1))) : Set.Icc 0 (∑ i ∈ J, up k u y i) ⊆ Set.Icc 0 u := by
      apply Set.Icc_subset_Icc le_rfl
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ J)
        (fun i _ _ => (h i).le)).trans_eq (up_total u k y)
    unfold B
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun J _ =>
      tendsto_const_nhds.mul (Tendsto.neg ?_))
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun n => (packet_cont _).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz using hp.1 n z (sub J hz)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz using hp.2 z (sub J hz)
  · simp only [B, show wt u ⟨k,y⟩ = 0 from no_mass u y h, zero_mul]
    exact tendsto_const_nhds

set_option maxHeartbeats 1300000 in
private lemma inner_limitOn {u C D : ℝ} {f g : ℝ → ℝ} (hu : 0 < u) (hg : GramAt u)
    {p q : ℕ → Polynomial ℝ} (hp : GoodOn u f C p) (hq : GoodOn u g D q)
    {ι : Type} [Preorder ι] [(atTop : Filter ι).IsCountablyGenerated]
    {a b : ι → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun i => inner ℝ (vec hg (p (a i))) (vec hg (q (b i)))) atTop
      (𝓝 (∫ z, f z * g z ∂ν u)) := by
  simp_rw [inner_vec hu]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C * D)
  · exact Eventually.of_forall fun i =>
      ((packet_cont _).mul (packet_cont _)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [norm_mul]
    exact mul_le_mul (hp.1 _ z hz) (hq.1 _ z hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hp.1 0 z hz))
  · unfold ν
    exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact ((hp.2 z hz).comp ha).mul ((hq.2 z hz).comp hb)

set_option maxHeartbeats 1300000 in
private lemma close_vecOn {u C : ℝ} {f : ℝ → ℝ} (hu : 0 < u) (hg : GramAt u)
    {p : ℕ → Polynomial ℝ} (hp : GoodOn u f C p) :
    ∃ v : V, Tendsto (fun n => vec hg (p n)) atTop (𝓝 v) ∧
      (⇑v) =ᵐ[μ] B u f := by
  have hc : CauchySeq (fun n => vec hg (p n)) := by
    have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have hr : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have hh := @inner_limitOn u C C f f hu hg p p hp hp (ℕ × ℕ) _ _
    have e := (((hh hf hf).sub ((hh hf hr).const_mul 2)).add (hh hr hr)).sqrt
    rw [show (∫ z, f z * f z ∂ν u) - 2 * (∫ z, f z * f z ∂ν u) + (∫ z, f z * f z ∂ν u) = 0 by ring,
      sqrt_zero] at e
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [dist_eq_norm]
    simpa only [real_inner_self_eq_norm_sq, ← norm_sub_sq_real,sqrt_sq (norm_nonneg _)] using e
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,hv,?_⟩
  obtain ⟨a,ha,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he : ∀ᵐ w ∂μ, ∀ n, vec hg (p n) w = B u (packet (p n)) w :=
    ae_all_iff.mpr fun n => (packet_mem hg (p n)).coeFn_toLp
  filter_upwards [ht,he] with w hw hew
  have hw' : Tendsto (fun i => B u (packet (p (a i))) w) atTop (𝓝 (v w)) :=
    hw.congr (fun i => hew (a i))
  exact tendsto_nhds_unique hw' ((B_limitOn hp w).comp ha.tendsto_atTop)


set_option maxHeartbeats 1300000 in
theorem isometry {u : ℝ} (hu : 0 < u) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 u)) (hg : ContinuousOn g (Set.Icc 0 u)) :
    (∀ k, Integrable (mass k u (fun x => U f k x * U g k x))) ∧
    HasSum (fun k => ∫ y, mass k u (fun x => U f k x * U g k x) y)
      (∫ t in Set.Icc 0 u, f t * g t) := by
  obtain ⟨C,p,hp⟩ := approxOn hf
  obtain ⟨D,q,hq⟩ := approxOn hg
  obtain ⟨v,hv,ev⟩ := close_vecOn hu (gram hu) hp
  obtain ⟨w,hw,ew⟩ := close_vecOn hu (gram hu) hq
  have e : inner ℝ v w = ∫ z, f z * g z ∂ν u :=
    tendsto_nhds_unique (hv.inner hw) (inner_limitOn hu (gram hu) hp hq
      (tendsto_id (α := ℕ)) tendsto_id)
  have eq : (∫ z, B u f z * B u g z ∂μ) = ∫ z, f z * g z ∂ν u := by
    rw [← e,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ev,ew] with z he he'
    rw [Real.inner_apply,he,he']
  have hl : Integrable (fun w => B u f w * B u g w) μ :=
    ((Lp.memLp v).ae_eq ev).integrable_mul ((Lp.memLp w).ae_eq ew)
  have hI (k : ℕ) (y : Fin k → ℝ) : B u f (inc k y) * B u g (inc k y) =
      mass k u (fun x => U f k x * U g k x) y :=
    wt_pair u k y (U f k) (U g k)
  have hs' := slices hl
  simpa only [hI,eq,ν] using hs'

end QMark
end
