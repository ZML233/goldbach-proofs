import Conjectures.PaperProblems.PlanarHotspotsExclusive.Domain

/- SPDX-License-Identifier: Apache-2.0
Representatives and squared norms in the Hilbert space of fields.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PlanarHotspotsExclusiveProof

variable {E : Type*} [NormedAddCommGroup E]
variable {m : Measure ℂ} {f g : ℂ → E}

def sq (m : Measure ℂ) (f : ℂ → E) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂m

lemma sq_nonneg' (m : Measure ℂ) (f : ℂ → E) : 0 ≤ sq m f :=
  integral_nonneg fun _ => sq_nonneg _

lemma int_sq (hf : MemLp f 2 m) : Integrable (fun x => ‖f x‖ ^ 2) m :=
  hf.integrable_norm_pow (by norm_num)

lemma sq_congr (h : f =ᵐ[m] g) : sq m f = sq m g := by
  apply integral_congr_ae
  filter_upwards [h] with x hx using by rw [hx]

lemma sq_mono (hf : MemLp f 2 m) (hg : MemLp g 2 m) (h : ∀ᵐ x ∂m, ‖f x‖ ≤ ‖g x‖) :
    sq m f ≤ sq m g := by
  apply integral_mono_ae (int_sq hf) (int_sq hg)
  filter_upwards [h] with x hx using by gcongr

lemma sq_pos (hf : MemLp f 2 m) (hn : ¬ f =ᵐ[m] 0) : 0 < sq m f := by
  refine (sq_nonneg' m f).lt_of_ne fun h => ?_
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (int_sq hf)).mp h.symm
  apply hn
  filter_upwards [he] with x hx
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)

open Classical in
def l2 (m : Measure ℂ) (f : ℂ → E) : Lp E 2 m :=
  if h : MemLp f 2 m then h.toLp f else 0

lemma l2_coe (h : MemLp f 2 m) : ⇑(l2 m f) =ᵐ[m] f := by
  rw [l2,dite_eq_left h]
  exact h.coeFn_toLp

lemma l2_eq_iff (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    l2 m f = l2 m g ↔ f =ᵐ[m] g := by
  constructor
  · intro e
    exact (l2_coe hf).symm.trans (e.symm ▸ l2_coe hg)
  · intro e
    exact Lp.ext ((l2_coe hf).trans (e.trans (l2_coe hg).symm))

lemma l2_add (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    l2 m (fun x => f x + g x) = l2 m f + l2 m g := by
  apply Lp.ext
  filter_upwards [l2_coe (hf.add hg),l2_coe hf,l2_coe hg,Lp.coeFn_add (l2 m f) (l2 m g)]
    with x hx hy hz ha using by exact hx.trans (by simp only [ha,Pi.add_apply,hy,hz])

lemma l2_sub (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    l2 m (fun x => f x - g x) = l2 m f - l2 m g := by
  apply Lp.ext
  filter_upwards [l2_coe (hf.sub hg),l2_coe hf,l2_coe hg,Lp.coeFn_sub (l2 m f) (l2 m g)]
    with x hx hy hz ha using by exact hx.trans (by simp only [ha,Pi.sub_apply,hy,hz])

lemma l2_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (hf : MemLp f 2 m) (a : 𝕜) :
    l2 m (fun x => a • f x) = a • l2 m f := by
  apply Lp.ext
  filter_upwards [l2_coe (hf.const_smul a),l2_coe hf,Lp.coeFn_smul a (l2 m f)]
    with x hx hy ha using by exact hx.trans (by simp only [ha,Pi.smul_apply,hy])

variable [InnerProductSpace ℝ E]

lemma l2_inner (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    inner ℝ (l2 m f) (l2 m g) = ∫ x, inner ℝ (f x) (g x) ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2_coe hf,l2_coe hg] with x hx hy using by rw [hx,hy]

lemma l2_norm (hf : MemLp f 2 m) : ‖l2 m f‖ ^ 2 = sq m f := by
  simp only [← real_inner_self_eq_norm_sq,l2_inner hf hf,sq]

lemma l2_real {u v : ℂ → ℝ} (hu : MemLp u 2 m) (hv : MemLp v 2 m) :
    inner ℝ (l2 m u) (l2 m v) = ∫ x, u x * v x ∂m := by
  rw [l2_inner hu hv]
  simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial,mul_comm]

lemma sq_real (m : Measure ℂ) (u : ℂ → ℝ) : sq m u = ∫ x, u x ^ 2 ∂m := by
  simp only [sq,Real.norm_eq_abs,sq_abs]

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Lower semicontinuity of energy and strong convergence at equality.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PlanarHotspotsExclusiveProof

variable {E : Type*} [NormedAddCommGroup E]
  {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {m : Measure ℂ} {F : ι → ℂ → E} {f : ℂ → E}

def esq (m : Measure ℂ) (f : ℂ → E) := ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂m

lemma esq_eq (hf : MemLp f 2 m) : esq m f = ENNReal.ofReal (sq m f) :=
  (ofReal_integral_eq_lintegral_ofReal (int_sq hf)
    (Eventually.of_forall fun _ => sq_nonneg _)).symm

lemma sq_fatou (hF : ∀ᶠ i in l, MemLp (F i) 2 m)
    (h : ∀ᵐ x ∂m, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    esq m f ≤ liminf (fun i => ENNReal.ofReal (sq m (F i))) l := by
  classical
  let G (i : ι) := if MemLp (F i) 2 m then F i else 0
  have hG (i : ι) : MemLp (G i) 2 m := by
    unfold G
    split
    · assumption
    · exact MemLp.zero
  have he : ∀ᶠ i in l, G i = F i := by
    filter_upwards [hF] with i hi using ite_eq_left hi
  refine le_trans ?_ ((lintegral_liminf_le'
    (f := fun i x => ENNReal.ofReal (‖G i x‖ ^ 2)) (μ := m) (u := l)
    (fun i => (int_sq (hG i)).aemeasurable.ennreal_ofReal)).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [h] with x hx
    have ht : Tendsto (fun i => G i x) l (𝓝 (f x)) :=
      hx.congr' (he.mono fun _ hi => congrFun hi.symm x)
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.norm.pow 2)).liminf_eq).ge
  · refine liminf_le_liminf ?_
    filter_upwards [hF,he] with i hi heq
    rw [heq]
    exact (esq_eq hi).le

lemma sq_fatou_bound {C : ι → ℝ} {b : ℝ} (hf : AEStronglyMeasurable f m)
    (hF : ∀ᶠ i in l, MemLp (F i) 2 m)
    (h : ∀ᵐ x ∂m, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hb : Tendsto C l (𝓝 b)) (he : ∀ᶠ i in l, sq m (F i) ≤ C i) :
    MemLp f 2 m ∧ sq m f ≤ b := by
  have hb' := ge_of_tendsto hb (he.mono (fun i hi => (sq_nonneg' m (F i)).trans hi))
  have hh : esq m f ≤ ENNReal.ofReal b := by
    refine (sq_fatou hF h).trans ?_
    have ht : Tendsto (fun i => ENNReal.ofReal (C i)) l (𝓝 (ENNReal.ofReal b)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb
    rw [← ht.liminf_eq]
    exact liminf_le_liminf (he.mono fun _ hi => ENNReal.ofReal_le_ofReal hi)
  have hfm : MemLp f 2 m := by
    apply (memLp_two_iff_integrable_sq_norm hf).mpr
    refine ⟨hf.norm.pow 2,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
    exact hh.trans_lt ENNReal.ofReal_lt_top
  rw [esq_eq hfm] at hh
  exact ⟨hfm,(ENNReal.ofReal_le_ofReal_iff hb').mp hh⟩

lemma sq_lower (hf : MemLp f 2 m) (hF : ∀ᶠ i in l, MemLp (F i) 2 m)
    (h : ∀ᵐ x ∂m, Tendsto (fun i => F i x) l (𝓝 (f x)))
    {a : ℝ} (ha : a < sq m f) : ∀ᶠ i in l, a < sq m (F i) := by
  by_cases hp : 0 < sq m f
  · have hb := sq_fatou hF h
    rw [esq_eq hf] at hb
    have hh := eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_ofReal_iff hp).mpr ha).trans_le hb)
    filter_upwards [hh] with i hi
    exact lt_of_not_ge (fun hs => hi.not_ge (ENNReal.ofReal_le_ofReal hs))
  · exact Eventually.of_forall fun i => (ha.trans_le (le_of_not_gt hp)).trans_le (sq_nonneg' m _)

variable [InnerProductSpace ℝ E]

lemma l2_tendsto {C : ι → ℝ} (hf : MemLp f 2 m) (hF : ∀ᶠ i in l, MemLp (F i) 2 m)
    (h : ∀ᵐ x ∂m, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hb : Tendsto C l (𝓝 (sq m f))) (he : ∀ᶠ i in l, sq m (F i) ≤ C i) :
    Tendsto (fun i => l2 m (F i)) l (𝓝 (l2 m f)) := by
  have hsum : sq m (f+f) = 4 * sq m f := by
    rw [← l2_norm (hf.add hf),← l2_norm hf]
    change ‖l2 m (fun x => f x + f x)‖ ^ 2 = _
    rw [l2_add hf hf,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero,tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _),?_⟩
  intro a ha
  have ha' := sq_pos_of_pos ha
  have h₁ := hb.eventually_lt_const (show sq m f < sq m f + a ^ 2 / 4 by linarith)
  have h₂ := sq_lower (F := fun i => F i + f) (hf.add hf)
    (hF.mono fun _ hi => hi.add hf) (h.mono fun _ hx => hx.add tendsto_const_nhds)
    (a := 4 * sq m f - a ^ 2 / 2) (by rw [hsum]; linarith)
  filter_upwards [h₁,h₂,he,hF] with i hi hj hk ht
  have hh := parallelogram_law_with_norm ℝ (l2 m (F i)) (l2 m f)
  rw [← l2_add ht hf,l2_norm (f := fun x => F i x + f x) (ht.add hf),l2_norm ht,l2_norm hf] at hh
  change 4 * sq m f - a ^ 2 / 2 < sq m (fun x => F i x + f x) at hj
  nlinarith only [hi,hj,hk,hh,ha,norm_nonneg (l2 m (F i)-l2 m f)]

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
The punctured domain and bounds at the center.
-/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace PlanarHotspotsExclusiveProof

variable {E : Type*} [NormedAddCommGroup E] {f g : ℂ → E} {p : ℂ}

def BoundedNear (p : ℂ) (f : ℂ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[≠] p, ‖f x‖ ≤ C

lemma near_of_cont (h : ContinuousAt f p) : BoundedNear p f :=
  ⟨‖f p‖ + 1,by positivity,
    (h.norm.continuousWithinAt.tendsto.eventually_lt_const
      (lt_add_one ‖f p‖)).mono fun _ hx => hx.le⟩

namespace BoundedNear

lemma add (hf : BoundedNear p f) (hg : BoundedNear p g) :
    BoundedNear p (fun x => f x + g x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨K,hK,hg⟩ := hg
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  filter_upwards [hf,hg] with x hx hy using (norm_add_le _ _).trans (add_le_add hx hy)

lemma sub (hf : BoundedNear p f) (hg : BoundedNear p g) :
    BoundedNear p (fun x => f x - g x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨K,hK,hg⟩ := hg
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  filter_upwards [hf,hg] with x hx hy using (norm_sub_le _ _).trans (add_le_add hx hy)

lemma mul {f g : ℂ → ℂ} (hf : BoundedNear p f) (hg : BoundedNear p g) :
    BoundedNear p (fun x => f x * g x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨K,hK,hg⟩ := hg
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  filter_upwards [hf,hg] with x hx hy
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) hC

lemma ball_bound (hf : BoundedNear p f) :
    ∃ B ρ : ℝ, 0 ≤ B ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x : ℂ, x ≠ p → ‖x-p‖ ≤ ρ → ‖f x‖ ≤ B := by
  obtain ⟨B,hB,hf⟩ := hf
  rw [eventually_nhdsWithin_iff] at hf
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hf
  exact ⟨B,min r 1,hB,lt_min hr one_pos,min_le_right _ _,fun x hx hh =>
    hs (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hh.trans (min_le_left _ _))) hx⟩

end BoundedNear

namespace Domain
variable (D : Domain)

def V := D.U \ {D.p}

lemma vo : IsOpen D.V := D.op.sdiff isClosed_singleton

lemma vu : D.V ⊆ D.U := sdiff_subset

lemma vne {x : ℂ} (hx : x ∈ D.V) : x ≠ D.p := hx.2

lemma vae : ∀ᵐ x ∂D.m, x ∈ D.V := D.ae.and D.ae_ne

lemma vm : volume.restrict D.V = D.m := by
  apply Measure.restrict_congr_set
  filter_upwards [Measure.ae_ne volume D.p] with x hx
  simp [V,hx]

lemma vmeas (hf : ContinuousOn f D.V) : AEStronglyMeasurable f D.m := by
  rw [← D.vm]
  exact hf.aestronglyMeasurable D.vo.measurableSet

lemma near (hf : ContinuousOn f D.U) : BoundedNear D.p f :=
  near_of_cont (hf.continuousAt (D.nhds D.mem))

lemma vbound (hf : ContinuousOn f D.V) {C : ℝ} (hc : ∀ x ∈ D.V, ‖f x‖ ≤ C) :
    MemLp f ⊤ D.m :=
  memLp_top_of_bound (D.vmeas hf) C (D.vae.mono hc)

lemma bound (hf : ContinuousOn f D.U) {C : ℝ} (hc : ∀ x ∈ D.U, ‖f x‖ ≤ C) :
    MemLp f ⊤ D.m :=
  memLp_top_of_bound (hf.aestronglyMeasurable D.ms) C (D.ae.mono hc)

end Domain
end PlanarHotspotsExclusiveProof
end
