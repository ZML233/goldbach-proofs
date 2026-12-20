import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Conjectures.BenGreen.BinaryStepCount.Pack003
import Conjectures.BenGreen.BinaryStepCount.Pack004
import Conjectures.BenGreen.BinaryStepCount.Pack005
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack038
import Conjectures.BenGreen.BinaryStepCount.Pack052
import Conjectures.BenGreen.BinaryStepCount.Pack054
import Conjectures.BenGreen.BinaryStepCount.Pack062
import Conjectures.BenGreen.BinaryStepCount.Pack063

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/ConditionalHeadL2.lean
section
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace Green17.PhaseHaar

 
theorem tendsto_condExpL2_exhausting {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (hF : (⨆ n, F n) = m) (g : Ω → ℝ) (hg : StronglyMeasurable g) (h2 : MemLp g 2 μ) :
    Tendsto (fun n => (condExpL2 ℝ ℝ (F.le n) (h2.toLp g) : Ω →₂[μ] ℝ))
      atTop (𝓝 (h2.toLp g)) := by
  let f := h2.toLp g
  let P (n : ℕ) : Ω →₂[μ] ℝ := condExpL2 ℝ ℝ (F.le n) f
  have hga : StronglyMeasurable[⨆ n, F n] g := by rw [hF]; exact hg
  have hge : ∀ᵐ x ∂μ, Tendsto (fun n => (μ[g | F n]) x) atTop (𝓝 (g x)) :=
    (h2.integrable one_le_two).tendsto_ae_condExp hga
  have hp : ∀ᵐ x ∂μ, ∀ n, P n x = (μ[g | F n]) x := by
    simp only [ae_all_iff]
    exact fun n => h2.condExpL2_ae_eq_condExp (F.le n)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => P n x) atTop (𝓝 (f x)) := by
    filter_upwards [hp,hge,h2.coeFn_toLp] with x hx hy hz
    change f x = g x at hz
    simpa only [hx,hz] using hy
  have hFatou : eLpNorm f 2 μ ≤ atTop.liminf (fun n => eLpNorm (P n) 2 μ) :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (Lp.memLp (P n)).aestronglyMeasurable)
      f (Lp.memLp f).aestronglyMeasurable ht
  have hNormE : Tendsto (fun n => eLpNorm (P n) 2 μ) atTop (𝓝 (eLpNorm f 2 μ)) :=
    tendsto_of_le_liminf_of_limsup_le hFatou
      (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => eLpNorm_condExpL2_le (F.le n) f))
  have hNorm : Tendsto (fun n => ‖P n‖) atTop (𝓝 ‖f‖) := by
    simpa only [Lp.norm_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (Lp.eLpNorm_ne_top f)).comp hNormE
  have he (n : ℕ) : ‖f - P n‖ ^ 2 = ‖f‖ ^ 2 - ‖P n‖ ^ 2 := by
    have hi : ⟪f - P n, P n⟫_ℝ = 0 := by
      rw [inner_sub_left,inner_condExpL2_eq_inner_fun (F.le n) f _
        (aestronglyMeasurable_condExpL2 (𝕜 := ℝ) (F.le n) f),sub_self]
    have he' := norm_add_sq_eq_norm_sq_add_norm_sq_real hi
    rw [sub_add_cancel] at he'
    nlinarith
  have hz : Tendsto (fun n => ‖f - P n‖ ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ‖f‖ ^ 2 - ‖P n‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2 - ‖f‖ ^ 2)) :=
      (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub (hNorm.pow 2)
    rw [sub_self] at h
    simpa only [he] using h
  have hz' : Tendsto (fun n => ‖f - P n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hz)
  rw [tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun n => dist (P n) f) atTop (𝓝 0)
  simpa only [dist_eq_norm, norm_sub_rev (P _) f] using hz'

end Green17.PhaseHaar
end

-- Green17/ProductReadConditional.lean
section
open MeasureTheory Filter
namespace Green17.PhaseHaar

variable {Ω X Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (α : Measure X) [IsProbabilityMeasure α]
variable (β : Measure Y) [IsProbabilityMeasure β]
variable (r : Ω → X × Y) (hr : MeasurePreserving r μ (α.prod β))

def headReadSpace : MeasurableSpace Ω :=
  MeasurableSpace.comap (Prod.fst ∘ r) inferInstance

include hr in
theorem headReadSpace_le : headReadSpace r ≤ mΩ := (measurable_fst.comp hr.measurable).comap_le

include hr in

 
theorem condExp_productRead (f : X × Y → ℝ) (hf : StronglyMeasurable f)
    (hFi : Integrable f (α.prod β)) :
    μ[f ∘ r | headReadSpace r] =ᵐ[μ] fun ω => ∫ y, f ((r ω).1,y) ∂β := by
  let g (x : X) := ∫ y, f (x,y) ∂β
  let H : Ω → X := Prod.fst ∘ r
  have hH : MeasurePreserving H μ α := (measurePreserving_fst (μ := α) (ν := β)).comp hr
  have hg : StronglyMeasurable g := hf.integral_prod_right'
  have hgi : Integrable g α := hFi.integral_prod_left
  have hG : Integrable (g ∘ H) μ :=
    (integrable_map_measure hg.aestronglyMeasurable hH.aemeasurable).mp (hH.map_eq.symm ▸ hgi)
  have hF : Integrable (f ∘ r) μ :=
    (integrable_map_measure hf.aestronglyMeasurable hr.aemeasurable).mp (hr.map_eq.symm ▸ hFi)
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (headReadSpace_le μ α β r hr) hF
    (fun _ _ _ => hG.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := hs
    have hm (v : Ω → ℝ) : (∫ x in H ⁻¹' t, v x ∂μ) =
        ∫ x, (H ⁻¹' t).indicator v x ∂μ :=
      (integral_indicator ((measurable_fst.comp hr.measurable) ht)).symm
    rw [hm,hm]
    have hleft : (H ⁻¹' t).indicator (g ∘ H) = (t.indicator g) ∘ H := by
      funext x
      by_cases hx : (r x).1 ∈ t <;> simp [Function.comp_apply,H,hx,Set.indicator_of_mem,Set.indicator_of_notMem]
    have hright : (H ⁻¹' t).indicator (f ∘ r) = ((Prod.fst ⁻¹' t).indicator f) ∘ r := by
      funext x
      by_cases hx : (r x).1 ∈ t <;> simp [Function.comp_apply,H,hx,Set.indicator_of_mem,Set.indicator_of_notMem]
    change (∫ x, (H ⁻¹' t).indicator (g ∘ H) x ∂μ) =
      (∫ x, (H ⁻¹' t).indicator (f ∘ r) x ∂μ)
    rw [hleft,hright]
    simp only [Function.comp_apply]
    rw [← integral_map hH.aemeasurable (hg.indicator ht).aestronglyMeasurable,
      ← integral_map hr.aemeasurable (hf.indicator (measurable_fst ht)).aestronglyMeasurable,
      hH.map_eq,hr.map_eq]
    rw [integral_prod _ (hFi.indicator (measurable_fst ht))]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ t
    · simp [g,hx]
    · simp [hx]
  · have hHm : Measurable[headReadSpace r, _] H := Measurable.of_comap_le le_rfl
    exact (hg.comp_measurable hHm).aestronglyMeasurable

end Green17.PhaseHaar
end

-- Green17/PhysicalHeadScoreIsometry.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

theorem roleHybridScore_gram (b : Bool) (k l : Fin 3) :
    (∫ x, roleHybridSiteMode b k x * roleHybridSiteMode b l x ∂roleHybridSiteMeasure b) =
      if k = l then 1 else 0 := by
  let w : Fin 2 → Fin 3 := Fin.cons k (fun _ => l)
  have H := roleHybridSiteMode_moment (by decide : 2 ≤ 4) b w
  simp only [Fin.prod_univ_two,w,Fin.cons_zero,Fin.cons_succ] at H
  exact H.trans (hybridMode_orthogonal b k l)

variable {n : ℕ} (b : Fin n → Bool)

noncomputable def physicalHeadScore (k : Fin n → Fin 3)
    (x : (i : Fin n) → RoleHybridSite (b i)) : ℝ :=
  ∏ i, roleHybridSiteMode (b i) (k i) (x i)

theorem physicalHeadScore_gram (k l : Fin n → Fin 3) :
    (∫ x, physicalHeadScore b k x * physicalHeadScore b l x
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) = if k=l then 1 else 0 := by
  classical
  unfold physicalHeadScore
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => roleHybridSiteMode (b i) (k i) x * roleHybridSiteMode (b i) (l i) x)]
  simp_rw [roleHybridScore_gram]
  by_cases he : k=l
  · simp [he]
  · have hi : ∃ i, k i ≠ l i := by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨i,hi⟩ := hi
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem physicalHeadScore_memLp (k : Fin n → Fin 3) :
    MemLp (physicalHeadScore b k) 2 (Measure.pi fun i => roleHybridSiteMeasure (b i)) := by
  have H (a : Bool) (j : Fin 3) : Measurable (roleHybridSiteMode a j) := by
    cases a
    · exact measurable_of_finite _
    · change Measurable (gaussianPairMode j)
      unfold gaussianPairMode
      split_ifs <;> fun_prop
  have he : Measurable (physicalHeadScore b k) := by
    exact Finset.measurable_prod _ fun i _ => (H (b i) (k i)).comp (measurable_pi_apply i)
  refine (memLp_two_iff_integrable_sq he.aestronglyMeasurable).2 (.of_integral_ne_zero ?_)
  simp_rw [pow_two,physicalHeadScore_gram b k k]
  simp

theorem physicalHeadScore_replacement {T : Type*} [MeasurableSpace T] (ν : Measure T) [SFinite ν]
    (b' : Fin n → Bool) (c : (Fin n → Fin 3) → T → ℝ) (hc : ∀ i, MemLp (c i) 2 ν) :
    (∫ q, (∑ i, physicalHeadScore b i q.1 * c i q.2)^2
      ∂((Measure.pi (fun i => roleHybridSiteMeasure (b i))).prod ν)) =
    ∫ q, (∑ i, physicalHeadScore b' i q.1 * c i q.2)^2
      ∂((Measure.pi (fun i => roleHybridSiteMeasure (b' i))).prod ν) :=
  finiteHead_integral_sq_replace _ ν _ _ _ c (physicalHeadScore_memLp b) (physicalHeadScore_memLp b')
    hc (physicalHeadScore_gram b) (physicalHeadScore_gram b')

end Green17.PhaseHaar
end

-- Green17/PrefixCondExpPolynomial.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

variable {Ω R B T K : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace B] [MeasurableSpace T] [Fintype K]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (γ : Measure R) [IsProbabilityMeasure γ] (α : Measure B) [IsProbabilityMeasure α]
variable (β : Measure T) [IsProbabilityMeasure β]
variable (read : Ω → (R × B) × T)
variable (hr : MeasurePreserving read μ ((γ.prod α).prod β))

include hr in

 
theorem condExp_read_prefix_polynomial
    (s : K → B → ℝ) (c : K → R × T → ℝ)
    (hs : ∀ k, Measurable (s k)) (hc : ∀ k, Measurable (c k))
    (hCi : ∀ k, Integrable (c k) (γ.prod β))
    (hFi : Integrable (fun z : (R × B) × T => ∑ k, s k z.1.2 * c k (z.1.1,z.2))
      ((γ.prod α).prod β)) :
    μ[(fun ω => ∑ k, s k (read ω).1.2 * c k ((read ω).1.1,(read ω).2)) |
      headReadSpace read] =ᵐ[μ] fun ω =>
      ∑ k, s k (read ω).1.2 * ∫ y, c k ((read ω).1.1,y) ∂β := by
  let f (z : (R × B) × T) := ∑ k, s k z.1.2 * c k (z.1.1,z.2)
  have hf : StronglyMeasurable f := (Finset.measurable_sum _ (fun k _ =>
      ((hs k).comp (measurable_snd.comp measurable_fst)).mul
       ((hc k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
  have H := condExp_productRead μ (γ.prod α) β read hr f hf hFi
  apply H.trans
  have hr₀ : MeasurePreserving (fun ω => (read ω).1.1) μ γ :=
    (measurePreserving_fst (μ := γ) (ν := α)).comp
      ((measurePreserving_fst (μ := γ.prod α) (ν := β)).comp hr)
  have hS : ∀ᵐ r ∂γ, ∀ k : K, Integrable (fun y => c k (r,y)) β :=
    ae_all_iff.2 (fun k => (hCi k).prod_right_ae)
  have hSc := (hr₀.quasiMeasurePreserving.ae hS)
  filter_upwards [hSc] with ω hω
  unfold f
  change (∫ y, ∑ k, s k (read ω).1.2 * c k ((read ω).1.1,y) ∂β) = _
  rw [integral_finsetSum _ (fun k _ => (hω k).const_mul _)]
  simp_rw [integral_const_mul]

end Green17.PhaseHaar
end

-- Green17/ProductL2Scores.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {H T I : Type*} [MeasurableSpace H] [MeasurableSpace T] [Fintype I]
variable (μ : Measure H) [SFinite μ] (ν : Measure T) [SFinite ν]

theorem memLp_separated_mul (f : H → ℝ) (g : T → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : H × T => f p.1 * g p.2) 2 (μ.prod ν) := by
  have hms : AEStronglyMeasurable (fun p : H × T => f p.1 * g p.2) (μ.prod ν) := by
    exact (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)
  apply (memLp_two_iff_integrable_sq hms).2
  simpa only [mul_pow] using
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mul_prod
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)

theorem memLp_separated_sum (f : I → H → ℝ) (g : I → T → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 ν) :
    MemLp (fun p : H × T => ∑ i, f i p.1 * g i p.2) 2 (μ.prod ν) := by
  have hh := memLp_finsetSum' (Finset.univ : Finset I) (fun i _ => memLp_separated_mul μ ν _ _ (hf i) (hg i))
  convert hh using 1
  funext p
  rw [Finset.sum_apply]

theorem integrate_tail_memLp [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : H × T → ℝ) (hf : Measurable f) (hF : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, f (x,y) ∂ν) 2 μ := by
  let avg (x : H) := ∫ y, f (x,y) ∂ν
  have havg : StronglyMeasurable avg := hf.stronglyMeasurable.integral_prod_right'
  let hc := condExp_productRead (μ.prod ν) μ ν id (MeasurePreserving.id _) f
    hf.stronglyMeasurable (hF.integrable one_le_two)
  let hle := headReadSpace_le (μ.prod ν) μ ν id (MeasurePreserving.id _)
  let g : (H × T) →₂[μ.prod ν] ℝ := condExpL2 ℝ ℝ hle (hF.toLp f)
  have he : (g : H × T → ℝ) =ᵐ[μ.prod ν] avg ∘ Prod.fst :=
    (hF.condExpL2_ae_eq_condExp hle).trans hc
  rw [← (measurePreserving_fst (μ := μ) (ν := ν)).map_eq]
  exact (memLp_map_measure_iff havg.aestronglyMeasurable measurable_fst.aemeasurable).2
    ((memLp_congr_ae he).mp (Lp.memLp g))

end Green17.PhaseHaar
end

-- Green17/PrefixModeExtension.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

variable {m n : ℕ}

def extendPrefixMode (h : m ≤ n) (w : Fin m → Fin 3) (a : Fin n) : Fin 3 :=
  physicalSplice (fun _ => n) (i := 0) w (fun _ => 0) a

theorem extendPrefixMode_head (h : m ≤ n) (w : Fin m → Fin 3) (a : Fin m) :
    extendPrefixMode h w (Fin.castLE h a) = w a := by
  change (if hs : (Fin.castLE h a).val < m then w ⟨_,hs⟩ else 0) = _
  have ha : (Fin.castLE h a).val < m := a.isLt
  rw [dite_eq_left ha]
  rfl

theorem extendPrefixMode_injective (h : m ≤ n) : Function.Injective (extendPrefixMode h) := by
  intro a b h'
  funext j
  simpa only [extendPrefixMode_head] using congrFun h' (Fin.castLE h j)

noncomputable def extendPrefixCoefficient {R : Type*} (h : m ≤ n)
    (c : (Fin m → Fin 3) → R → ℝ) (v : Fin n → Fin 3) : R → ℝ :=
  (Function.partialInv (extendPrefixMode h) v).elim 0 c

theorem extendPrefixCoefficient_at {R : Type*} (h : m ≤ n)
    (c : (Fin m → Fin 3) → R → ℝ) (w : Fin m → Fin 3) :
    extendPrefixCoefficient h c (extendPrefixMode h w) = c w := by
  unfold extendPrefixCoefficient
  rw [Function.partialInv_left (extendPrefixMode_injective h)]
  rfl

theorem extendPrefixCoefficient_zero {R : Type*} (h : m ≤ n)
    (c : (Fin m → Fin 3) → R → ℝ) (w : Fin n → Fin 3)
    (hw : w ∉ Set.range (extendPrefixMode h)) :
    extendPrefixCoefficient h c w = 0 := by
  have H : ¬ ∃ k, extendPrefixMode h k = w := hw
  simp [extendPrefixCoefficient,Function.partialInv,H]

theorem extendPrefixMode_score {B : Type*} (h : m ≤ n) (s : Fin 3 → B → ℝ)
    (hs : ∀ a, s 0 a = 1) (w : Fin m → Fin 3) (x : Fin n → B) :
    (∏ a, s (extendPrefixMode h w a) (x a)) = ∏ a, s (w a) (x (Fin.castLE h a)) := by
  have H := physicalSplice_prod (fun _ => n) (i := 0) h (fun a k => s k (x a)) w (fun _ => 0)
  simpa only [extendPrefixMode,hs,Finset.prod_const_one,mul_one] using H

 
theorem extendPrefixPolynomial_eq {B R : Type*} (h : m ≤ n) (s : Fin 3 → B → ℝ)
    (hs : ∀ a, s 0 a = 1) (c : (Fin m → Fin 3) → R → ℝ) (z : R) (x : ℕ → B) :
    (∑ w : Fin n → Fin 3, (∏ a, s (w a) (x a.val)) * extendPrefixCoefficient h c w z) =
      ∑ w : Fin m → Fin 3, (∏ a, s (w a) (x a.val)) * c w z := by
  classical
  let e : (Fin m → Fin 3) ↪ (Fin n → Fin 3) := ⟨extendPrefixMode h,extendPrefixMode_injective h⟩
  let F (w : Fin n → Fin 3) := (∏ a, s (w a) (x a.val)) * extendPrefixCoefficient h c w z
  have he : (∑ w, F w) = ∑ w ∈ (Finset.univ : Finset (Fin m → Fin 3)).map e, F w := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    have hn : w ∉ Set.range (extendPrefixMode h) := by
      rintro ⟨p,rfl⟩
      exact hw (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩)
    simp [F,extendPrefixCoefficient_zero h c w hn]
  rw [show _ = ∑ w, F w from rfl,he,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w _
  change (∏ a, s (extendPrefixMode h w a) (x a.val)) *
    extendPrefixCoefficient h c (extendPrefixMode h w) z = _
  rw [extendPrefixMode_score h s hs,extendPrefixCoefficient_at h c]
  rfl

end Green17.PhaseHaar
end

-- Green17/CommonPhysicalTailCoefficient.lean
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))

set_option maxHeartbeats 800000 in

 
theorem exists_commonPhysical_tailCoefficient
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hR : MeasurePreserving (coordinateRelabel complementResidualRename)
      (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
    (m : ℕ)
    (hA : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i))
    (Z : Fin 3 → (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hZ : Z 0 ∈ Set.range (wickRestrictLp (complementRoleCoordinates m 0) (ν : Measure (ℕ → ℝ))))
    (f : (ℕ → ℝ) → ℝ) (hf : Measurable f)
    (hF : ∀ j, (Z j : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] f ∘ wholeRoleRead j) :
    ∃ g : ((ℕ → ℝ) × RawLater (ℝ × ℝ) m) → ℝ, Measurable g ∧
      ∀ j, (Z j : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
        =ᵐ[(ξ : Measure (ℕ → ℝ))] g ∘ residualLaterPairRead m j := by
  let v := (Lp.compMeasurePreservingₗᵢ ℝ (coordinateRelabel complementResidualRename) hR) (Z 0)
  have hs := physicalResidual_coefficients_supported N hN U hU d A hGrow ξ hξ ν hR m 0 hA (Z 0) hZ
  obtain ⟨g₀,hg₀,hvg⟩ := wickRestrictLp_exists_measurable_factor _ _ v hs
  obtain ⟨read,hr,he⟩ := residualTailRead_factor m 0
  let g := g₀ ∘ read
  refine ⟨g,hg₀.comp hr,fun j => ?_⟩
  have hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ξ : Measure (ℕ → ℝ))]
      g ∘ residualLaterPairRead m 0 := by simpa only [he,Function.comp_assoc,g] using hvg
  have readZ (j : Fin 3) := hR.quasiMeasurePreserving.ae_eq_comp (hF j)
  have hw : ∀ j, (Z j : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
     =ᵐ[(ξ : Measure (ℕ → ℝ))] (f ∘ (coordinateRelabel (fun n =>
        Encodable.encode (complementResidualEmbed (wholeRoleKeyAt n))))) ∘ enlargedRoleRead j := by
    intro j
    have H := readZ j
    rwa [Function.comp_assoc,wholeRoleRead_of_enlarged,← Function.comp_assoc] at H
  have h₀ := ((Lp.coeFn_compMeasurePreserving (Z 0) hR).symm.trans hv)
  rw [residualLaterPairRead_of_enlarged,← Function.comp_assoc] at h₀
  have h := (hw 0).symm.trans h₀
  have hm j : Measurable (enlargedRoleRead j) := measurable_coordinateRelabel _
  have hI (j : Fin 3) : (ξ : Measure (ℕ → ℝ)).map (enlargedRoleRead 0) =
      (ξ : Measure (ℕ → ℝ)).map (enlargedRoleRead j) :=
    congrArg ProbabilityMeasure.toMeasure
      (ternaryMixedRole_sameMarginal ((fun i => Fin (N i))) U hU ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ hξ enlargedRoleKeyAt 0 j)
  have ha := role_factor_ae_of_sameLaw (ξ : Measure (ℕ → ℝ)) _ _ (hm 0) (hm j) (hI j) _ _
    (hf.comp (measurable_coordinateRelabel _)) ((hg₀.comp hr).comp (measurable_residualLaterFromWhole m)) h
  apply (hw j).trans
  rwa [residualLaterPairRead_of_enlarged,← Function.comp_assoc]

end Green17.PhaseHaar
end

-- Green17/InfinitePrefixScores.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

instance : IsProbabilityMeasure ternaryRoleMeasure := by
  rw [← ternaryPhase_role_marginal 0]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

instance (b : Bool) : IsProbabilityMeasure (roleHybridSiteMeasure b) := by
  cases b
  · exact inferInstanceAs (IsProbabilityMeasure ternaryRoleMeasure)
  · exact inferInstanceAs (IsProbabilityMeasure gaussianPairMeasure)

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

abbrev RoleRawSpace (R : Type*) (b : Bool) := R × (ℕ → RoleHybridSite b)

noncomputable def roleRawProd (b : Bool) : Measure (RoleRawSpace R b) :=
  γ.prod (Measure.infinitePi fun _ : ℕ => roleHybridSiteMeasure b)

instance (b : Bool) : IsProbabilityMeasure (roleRawProd γ b) := by
  unfold roleRawProd
  infer_instance

noncomputable def infinitePrefixScore (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (x : RoleRawSpace R b) : ℝ :=
  ∑ h, physicalHeadScore (fun _ : Fin n => b) h (rawPrefix n x.2) * a h x.1

theorem infinitePrefixScore_head_transport (b : Bool) (n : ℕ) :
    MeasurePreserving (fun x : RoleRawSpace R b => (rawPrefix n x.2,x.1))
      (roleRawProd γ b) ((Measure.pi fun _ : Fin n => roleHybridSiteMeasure b).prod γ) := by
  have hp : MeasurePreserving (rawPrefix (B := RoleHybridSite b) n)
      (Measure.infinitePi fun _ : ℕ => roleHybridSiteMeasure b)
      (Measure.pi fun _ : Fin n => roleHybridSiteMeasure b) :=
    ⟨measurable_rawPrefix n,infiniteRawPrefix_map _ n⟩
  exact (Measure.measurePreserving_swap (μ := γ) (ν := Measure.pi fun _ : Fin n => roleHybridSiteMeasure b)).comp
    ((MeasurePreserving.id γ).prod hp)

set_option maxHeartbeats 600000 in
theorem infinitePrefixScore_memLp (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    MemLp (infinitePrefixScore b n a) 2 (roleRawProd γ b) := by
  let σ : Measure (Fin n → RoleHybridSite b) := Measure.pi fun _ : Fin n => roleHybridSiteMeasure b
  let f (q : (Fin n → RoleHybridSite b) × R) : ℝ :=
    ∑ k, physicalHeadScore (fun _ : Fin n => b) k q.1 * a k q.2
  have H : MemLp f 2 (σ.prod γ) :=
    memLp_separated_sum σ γ (physicalHeadScore (fun _ : Fin n => b)) a
      (physicalHeadScore_memLp (fun _ : Fin n => b)) ha
  have hp := infinitePrefixScore_head_transport γ b n
  change MemLp (f ∘ (fun x : RoleRawSpace R b => (rawPrefix n x.2,x.1))) 2 (roleRawProd γ b)
  exact H.comp_measurePreserving hp

theorem infinitePrefixScore_padding (b : Bool) {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) :
    infinitePrefixScore b m a = infinitePrefixScore b n (extendPrefixCoefficient hm a) := by
  funext x
  exact (extendPrefixPolynomial_eq hm (roleHybridSiteMode b) (roleHybridSiteMode_zero b) a x.1 x.2).symm

theorem extendPrefixCoefficient_memLp {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) (w : Fin n → Fin 3) :
    MemLp (extendPrefixCoefficient hm a w) 2 γ := by
  by_cases hw : w ∈ Set.range (extendPrefixMode hm)
  · obtain ⟨p,rfl⟩ := hw
    rw [extendPrefixCoefficient_at]
    exact ha _
  · rw [extendPrefixCoefficient_zero hm a w hw]
    exact MemLp.zero

end Green17.PhaseHaar
end

-- Green17/InfinitePrefixIsometry.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

noncomputable def infinitePrefixLp (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    (RoleRawSpace R b) →₂[roleRawProd γ b] ℝ :=
  (infinitePrefixScore_memLp γ b n a ha).toLp _

theorem infinitePrefixLp_ae (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    (infinitePrefixLp γ b n a ha : RoleRawSpace R b → ℝ) =ᵐ[roleRawProd γ b]
      infinitePrefixScore b n a :=
  (infinitePrefixScore_memLp γ b n a ha).coeFn_toLp

theorem infinitePrefixLp_norm_sq (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    ‖infinitePrefixLp γ b n a ha‖^2 = ∑ h, ∫ r, (a h r)^2 ∂γ := by
  rw [lp2_norm_sq_eq_integral_sq]
  calc
    _ = ∫ x, (infinitePrefixScore b n a x)^2 ∂roleRawProd γ b :=
      integral_congr_ae ((infinitePrefixLp_ae γ b n a ha).fun_comp (fun x => x^2))
    _ = _ := by
      let p := infinitePrefixScore_head_transport γ b n
      let g (x : (Fin n → RoleHybridSite b) × R) :=
        (∑ h, physicalHeadScore (fun _ : Fin n => b) h x.1 * a h x.2)^2
      have hg : AEStronglyMeasurable g ((Measure.pi fun _ : Fin n => roleHybridSiteMeasure b).prod γ) :=
        ((memLp_separated_sum _ _ _ _ (physicalHeadScore_memLp (fun _ : Fin n => b)) ha).aestronglyMeasurable.pow 2)
      change (∫ x, g ((rawPrefix n x.2),x.1) ∂roleRawProd γ b) = _
      rw [← integral_map p.aemeasurable (p.map_eq.symm ▸ hg),p.map_eq]
      exact finiteHead_integral_sq _ γ _ a (physicalHeadScore_memLp _) ha (physicalHeadScore_gram _)

theorem infinitePrefixLp_padding (b : Bool) {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    infinitePrefixLp γ b m a ha =
      infinitePrefixLp γ b n (extendPrefixCoefficient hm a) (extendPrefixCoefficient_memLp γ hm a ha) := by
  apply Lp.ext
  apply (infinitePrefixLp_ae γ b m a ha).trans
  rw [infinitePrefixScore_padding b hm a]
  exact (infinitePrefixLp_ae γ b n _ _).symm

theorem infinitePrefixLp_sub (b : Bool) (n : ℕ)
    (a c : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) (hc : ∀ h, MemLp (c h) 2 γ) :
    infinitePrefixLp γ b n a ha - infinitePrefixLp γ b n c hc =
      infinitePrefixLp γ b n (fun h x => a h x - c h x) (fun h => (ha h).sub (hc h)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (infinitePrefixLp γ b n a ha) (infinitePrefixLp γ b n c hc),
    infinitePrefixLp_ae γ b n a ha, infinitePrefixLp_ae γ b n c hc, infinitePrefixLp_ae γ b n
      (fun h x => a h x - c h x) (fun h => (ha h).sub (hc h))] with x hx hxa hxc hxd
  rw [hx]
  change infinitePrefixLp γ b n a ha x - infinitePrefixLp γ b n c hc x = _
  rw [hxa,hxc,hxd]
  unfold infinitePrefixScore
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

 
theorem infinitePrefixLp_isometry_dist (b b' : Bool) {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) (c : (Fin n → Fin 3) → R → ℝ)
    (ha : ∀ h, MemLp (a h) 2 γ) (hc : ∀ h, MemLp (c h) 2 γ) :
    dist (infinitePrefixLp γ b m a ha) (infinitePrefixLp γ b n c hc) =
      dist (infinitePrefixLp γ b' m a ha) (infinitePrefixLp γ b' n c hc) := by
  rw [infinitePrefixLp_padding γ b hm a ha,infinitePrefixLp_padding γ b' hm a ha]
  simp only [dist_eq_norm,infinitePrefixLp_sub]
  have he (d : Bool) := infinitePrefixLp_norm_sq γ d n
    (fun h x => extendPrefixCoefficient hm a h x - c h x)
    (fun h => (extendPrefixCoefficient_memLp γ hm a ha h).sub (hc h))
  have heq := (he b).trans (he b').symm
  nlinarith [norm_nonneg (infinitePrefixLp γ b n
      (fun h x => extendPrefixCoefficient hm a h x - c h x)
      (fun h => (extendPrefixCoefficient_memLp γ hm a ha h).sub (hc h))),
    norm_nonneg (infinitePrefixLp γ b' n
      (fun h x => extendPrefixCoefficient hm a h x - c h x)
      (fun h => (extendPrefixCoefficient_memLp γ hm a ha h).sub (hc h)))]

end Green17.PhaseHaar
end

-- Green17/GlobalSharedGaussianCoherence.lean
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

set_option maxHeartbeats 1000000 in

 
theorem exists_globalGaussianPrefix_sharedCoherence
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (globalJointCoords (globalJointTestDecode r))
        (ν : Measure (ℕ → ℝ)))) ∧
      (∀ r p, globalJointTestDecode r = .inr p → (Z r : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => x (globalPhysicalRawNum p))) ∧
      (∀ m r j, (fun x => prefixCoherenceRelation m
        (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun a => Z (prefixCoherenceCode m r j a)) x))
          =ᵐ[(ν : Measure (ℕ → ℝ))] 0) ∧
      (∀ m r, ∃ f : (ℕ → ℝ) → ℝ, Measurable f ∧ ∀ j : Fin 3,
        ((Z (Encodable.encode (α := GlobalJointTest) (.inl (m,r,j)))) : (ℕ → ℝ) → ℝ)
          =ᵐ[(ν : Measure (ℕ → ℝ))] f ∘ wholeRoleRead j) ∧
      ∀ (s : Finset ℕ) (γ : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, γ r • prefixCoherencePhysical N hN c d r i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, γ r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  classical
  let c' (r : ℕ) := c (Nat.unpair r).1
  let d' (r : ℕ) := d (Nat.unpair r).1
  let R' (r : ℕ) := R (Nat.unpair r).1
  let X := physicalComplementSliceL2 N c' physicalPrefixCoeffHead d'
  obtain ⟨F,ν,Z,hν,hS,hRaw,⟨v,hv,hvLim⟩,hW⟩ := globalComplement_rawPhase_with_approximants N hN U X hU
    (physicalComplementSliceL2_graded N c' physicalPrefixCoeffHead d') (fun _ r => R' r)
    (fun m r i => physicalComplementSliceL2_bound N c' physicalPrefixCoeffHead d' R'
      (fun r => hR0 _) (fun r i => hR _ i) m r i) globalJointTestDecode
  refine ⟨F,ν,Z,hν,hS,hRaw,?_,?_,hW⟩
  rotate_left
  · intro m r
    let e (j : Fin 3) := Encodable.encode (α := GlobalJointTest) (.inl (m,r,j))
    obtain ⟨p,hp⟩ := exists_commonRole_coefficient N hN U hU F ν hν m r (fun j => v (e j))
      (fun j => Z (e j)) (fun j a => hv (e j) (m,r,j) (globalJointTestDecode_encode _) a)
      (fun j => hvLim (e j))
    have hf := (Lp.memLp p).aestronglyMeasurable.aemeasurable
    refine ⟨hf.mk p,hf.measurable_mk,fun j => ?_⟩
    let mp := wholeRoleRead_preserving N hN U hU F ν hν j
    change (Z (e j) : (ℕ → ℝ) → ℝ) =ᵐ[_] _
    rw [hp]
    exact (Lp.coeFn_compMeasurePreserving p mp).trans (mp.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk)
  intro m r j
  let νi (i : ℕ) : ProbabilityMeasure (FullAtomSpace N i → ℝ) := ⟨std _,by unfold std; infer_instance⟩
  let f (i z : ℕ) := prefixCoherencePhysical N hN c d z i
  let E (z : ℕ) := match globalJointTestDecode z with | .inl p => R' p.2.1 | .inr _ => 1
  have hE (i z : ℕ) : ‖f i z‖ ≤ E z := by
    unfold f prefixCoherencePhysical E
    cases globalJointTestDecode z with
    | inl p =>
      change ‖complementPhysicalRole N X p.1 p.2.1 p.2.2 i‖ ≤ R' p.2.1
      unfold complementPhysicalRole
      rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
      exact physicalComplementSliceL2_bound N c' physicalPrefixCoeffHead d' R'
        (fun r => hR0 _) (fun r i => hR _ i) _ _ _
    | inr p => exact globalPhysicalRawRoleL2_bound N hN p i
  apply countableVector_relation_ae (U : Filter ℕ) νi ν f Z (prefixCoherenceCode m r j) E hE
    (fun s γ => hW s γ 1) (prefixCoherenceRelation m) (continuous_prefixCoherenceRelation m)
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  exact prefixCoherencePhysical_ae N hN c d m r j i hi hd

end Green17.PhaseHaar
end

-- Green17/HybridRawScoreModel.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

abbrev GaussianRawTail (m : ℕ) := RawLater (ℝ × ℝ) m

noncomputable def hybridRawMeasure (b : Bool) (m : ℕ) :
    Measure ((Fin m → RoleHybridSite b) × (R × GaussianRawTail m)) :=
  (Measure.pi fun _ : Fin m => roleHybridSiteMeasure b).prod (γ.prod (rawLaterLaw gaussianPairMeasure m))

instance (b : Bool) (m : ℕ) : IsProbabilityMeasure (hybridRawMeasure γ b m) := by
  unfold hybridRawMeasure
  infer_instance

noncomputable def hybridRawRead (m : ℕ) (x : RoleRawSpace R true) :
    (Fin m → RoleHybridSite true) × (R × GaussianRawTail m) :=
  (rawPrefix m x.2,(x.1,rawTail m x.2))

theorem hybridRawRead_preserving (m : ℕ) :
    MeasurePreserving (hybridRawRead (R := R) m) (roleRawProd γ true) (hybridRawMeasure γ true m) := by
  let α := Measure.pi (fun _ : Fin m => gaussianPairMeasure)
  let β := rawLaterLaw gaussianPairMeasure m
  let h := rawResidSplit_preserving gaussianPairMeasure γ m
  let sw := (Measure.measurePreserving_swap (μ := γ) (ν := α)).prod (MeasurePreserving.id β)
  exact (measurePreserving_prodAssoc α γ β).comp (sw.comp h)

noncomputable def hybridRawPolynomial (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (x : (Fin m → RoleHybridSite b) × (R × GaussianRawTail m)) : ℝ :=
  ∑ k, physicalHeadScore (fun _ : Fin m => b) k x.1 * c k x.2

theorem hybridRawPolynomial_memLp (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    MemLp (hybridRawPolynomial b m c) 2 (hybridRawMeasure γ b m) :=
  memLp_separated_sum _ _ (physicalHeadScore (fun _ : Fin m => b)) c (physicalHeadScore_memLp _) hc

noncomputable def hybridRawLp (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    ((Fin m → RoleHybridSite b) × (R × GaussianRawTail m)) →₂[hybridRawMeasure γ b m] ℝ :=
  (hybridRawPolynomial_memLp γ b m c hc).toLp _

theorem hybridRawLp_norm_sq (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    ‖hybridRawLp γ b m c hc‖^2 = ∑ h, ∫ x, (c h x)^2 ∂(γ.prod (rawLaterLaw gaussianPairMeasure m)) := by
  rw [lp2_norm_sq_eq_integral_sq]
  calc
    _ = ∫ x, (hybridRawPolynomial b m c x)^2 ∂hybridRawMeasure γ b m :=
      integral_congr_ae (((hybridRawPolynomial_memLp γ b m c hc).coeFn_toLp).fun_comp fun x => x^2)
    _ = _ := finiteHead_integral_sq _ _ _ _ (physicalHeadScore_memLp _) hc (physicalHeadScore_gram _)

theorem hybridRawLp_norm_eq (b b' : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    ‖hybridRawLp γ b m c hc‖ = ‖hybridRawLp γ b' m c hc‖ := by
  have he := (hybridRawLp_norm_sq γ b m c hc).trans (hybridRawLp_norm_sq γ b' m c hc).symm
  nlinarith [norm_nonneg (hybridRawLp γ b m c hc),norm_nonneg (hybridRawLp γ b' m c hc)]

end Green17.PhaseHaar
end

-- Green17/AveragedGaussianPrefix.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable {R : Type*} [MeasurableSpace R]
variable (γ : Measure R) [IsProbabilityMeasure γ]

abbrev RawCoefficientFamily (m : ℕ) (R : Type*) :=
  (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ

noncomputable def averagedTailCoefficient {m : ℕ} (c : RawCoefficientFamily m R)
    (h : Fin m → Fin 3) (z : R) : ℝ :=
  ∫ y, c h (z,y) ∂rawLaterLaw gaussianPairMeasure m

theorem averagedTailCoefficient_memLp {m : ℕ} (c : RawCoefficientFamily m R)
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) (h : Fin m → Fin 3) :
    MemLp (averagedTailCoefficient c h) 2 γ :=
  integrate_tail_memLp γ (rawLaterLaw gaussianPairMeasure m) (c h) (hm h) (hc h)

theorem averagedGaussianPrefix_condExp (m : ℕ) (c : RawCoefficientFamily m R)
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : RoleRawSpace R true → ℝ) (hf : MemLp f 2 (roleRawProd γ true))
    (he : f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m c ∘ hybridRawRead m) :
    (condExpL2 ℝ ℝ ((rawResidHeadFiltration (R := R) (B := ℝ × ℝ)).le m) (hf.toLp f) :
        (RoleRawSpace R true) →₂[roleRawProd γ true] ℝ) =
      infinitePrefixLp γ true m (averagedTailCoefficient c) (averagedTailCoefficient_memLp γ c hm hc) := by
  let μ := roleRawProd γ true
  let α := Measure.pi (fun _ : Fin m => gaussianPairMeasure)
  let β := rawLaterLaw gaussianPairMeasure m
  let read := rawResidSplit (R := R) (B := ℝ × ℝ) m
  have hr : MeasurePreserving read μ ((γ.prod α).prod β) :=
    rawResidSplit_preserving gaussianPairMeasure γ m
  let s := physicalHeadScore (fun _ : Fin m => true)
  have hs (k) : Measurable (s k) := by
    unfold s physicalHeadScore
    exact Finset.measurable_prod _ fun i _ =>
      (measurable_roleHybridSiteMode true (k i)).comp (measurable_pi_apply i)
  let F (z : (R × (Fin m → ℝ × ℝ)) × GaussianRawTail m) :=
    ∑ k, s k z.1.2 * c k (z.1.1,z.2)
  let swap := (Measure.measurePreserving_swap (μ := γ) (ν := α)).prod (MeasurePreserving.id β)
  let mp := (measurePreserving_prodAssoc α γ β).comp swap
  have hFi : Integrable F ((γ.prod α).prod β) :=
    ((hybridRawPolynomial_memLp γ true m c hc).comp_measurePreserving mp).integrable one_le_two
  have H := condExp_read_prefix_polynomial μ γ α β read hr s c hs hm
    (fun k => (hc k).integrable one_le_two) hFi
  apply Lp.ext
  have hce := hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) ((rawResidHeadFiltration (R := R) (B := ℝ × ℝ)).le m)
  apply hce.trans
  have hfEq : f =ᵐ[μ] F ∘ read := he
  refine (condExp_congr_ae hfEq).trans ?_
  exact H.trans (infinitePrefixLp_ae γ true m (averagedTailCoefficient c)
    (averagedTailCoefficient_memLp γ c hm hc)).symm

 
theorem exists_infiniteTernaryPrefix_completion
    (c : ∀ m, RawCoefficientFamily m R) (hm : ∀ m h, Measurable (c m h))
    (hc : ∀ m h, MemLp (c m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : RoleRawSpace R true → ℝ) (hf : Measurable f)
    (hL : MemLp f 2 (roleRawProd γ true))
    (he : ∀ m, f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m (c m) ∘ hybridRawRead m) :
    ∃ Z : RoleRawSpace R false →₂[roleRawProd γ false] ℝ,
      Tendsto (fun m => infinitePrefixLp γ false m (averagedTailCoefficient (c m))
        (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m))) atTop (𝓝 Z) ∧
      Tendsto (fun m => infinitePrefixLp γ true m (averagedTailCoefficient (c m))
        (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m))) atTop (𝓝 (hL.toLp f)) := by
  let H := rawResidHeadFiltration (R := R) (B := ℝ × ℝ)
  have h := tendsto_condExpL2_exhausting (roleRawProd γ true) H rawResidHeadFiltration_exhausts
    f hf.stronglyMeasurable hL
  have hE (m : ℕ) := averagedGaussianPrefix_condExp γ m (c m) (hm m) (hc m) f hL (he m)
  simp_rw [H,hE] at h
  obtain ⟨Z,hZ⟩ := finiteHybrid_terminal_limit _ _ _ h (fun n m hnm =>
    infinitePrefixLp_isometry_dist γ false true hnm _ _ _ _)
  exact ⟨Z,hZ,h⟩

end Green17.PhaseHaar
end

-- Green17/ResidualLaterLaw.lean
section
open MeasureTheory Filter ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

theorem residueLaterProjection_preserving (γ : Measure (ℕ → ℝ)) [SFinite γ] (m : ℕ) :
    MeasurePreserving (Prod.map id (rawTail (B := ℝ × ℝ) m)) (roleRawProd γ true)
      (γ.prod (rawLaterLaw gaussianPairMeasure m)) := by
  let α : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianPairMeasure)
  change MeasurePreserving (Prod.map id (rawTail (B := ℝ × ℝ) m)) (γ.prod α) _
  letI : IsProbabilityMeasure α := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => gaussianPairMeasure))
  have hp : MeasurePreserving (rawTail (B := ℝ × ℝ) m) α (rawLaterLaw gaussianPairMeasure m) :=
    ⟨measurable_rawTail m,rfl⟩
  exact (MeasurePreserving.id γ).prod hp

theorem residualCoefficient_memLp_of_read
    (ξ ν : Measure (ℕ → ℝ)) (r : ℕ → ℕ)
    (hr : MeasurePreserving (coordinateRelabel r) ξ ν)
    (Z : (ℕ → ℝ) →₂[ν] ℝ)
    (γ : Measure (ℕ → ℝ)) [SFinite γ] (m : ℕ) (j : Fin 3)
    (hLaw : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true))
    (c : (ℕ → ℝ) × GaussianRawTail m → ℝ) (hc : Measurable c)
    (h : (Z : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel r =ᵐ[ξ] c ∘ residualLaterPairRead m j) :
    MemLp c 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)) := by
  have mp : MeasurePreserving (residualLaterPairRead m j) ξ (γ.prod (rawLaterLaw gaussianPairMeasure m)) :=
    (residueLaterProjection_preserving γ m).comp hLaw
  rw [← mp.map_eq]
  exact (memLp_map_measure_iff hc.aestronglyMeasurable mp.aemeasurable).2
    ((memLp_congr_ae h).mp ((Lp.memLp Z).comp_measurePreserving hr))

end Green17.PhaseHaar
end

-- Green17/ResidualFeatureCoherence.lean
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

def coherentCoeffCode {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) (j : Fin 3) : ℕ :=
  Encodable.encode (α := GlobalJointTest) (.inl (m,physicalPrefixCoeffIndex r h,j))

noncomputable def allGaussianResidualFeature
    (c : ∀ m, RawCoefficientFamily m (ℕ → ℝ)) (x : RoleRawSpace (ℕ → ℝ) true) : ℝ :=
  c 0 (fun _ => 0) (x.1,rawTail 0 x.2)

theorem rawRoleObservation_fromOld (x : ℕ → ℝ) (p : (ℕ × Fin 2) × Fin 3) :
    coordinateRelabel complementResidualRename x (globalPhysicalRawNum p) =
      if p.1.2 = 0 then (residualRolePairRead p.2 x p.1.1).1 else (residualRolePairRead p.2 x p.1.1).2 := by
  rcases p with ⟨⟨r,k⟩,j⟩
  unfold coordinateRelabel globalPhysicalRawNum
  rw [complementResidualRename_role]
  fin_cases k <;> rfl

variable (ξ ν : ProbabilityMeasure (ℕ → ℝ))
variable (γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]
variable (hR : MeasurePreserving (coordinateRelabel complementResidualRename)
  (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
variable (hLaw : ∀ j, MeasurePreserving (residualRoleProductRead j)
  (ξ : Measure (ℕ → ℝ)) (roleRawProd γ true))
variable (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))

include hR hLaw in
set_option maxHeartbeats 1000000 in

 
theorem residualFeature_coherent
    (r : ℕ) (c : ∀ m, RawCoefficientFamily m (ℕ → ℝ))
    (hC : ∀ m h, Measurable (c m h))
    (hCoeff : ∀ m h j,
      ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
        =ᵐ[(ξ : Measure (ℕ → ℝ))] c m h ∘ residualLaterPairRead m j)
    (hRaw : ∀ q p, globalJointTestDecode q = .inr p →
      (Z q : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] fun x => x (globalPhysicalRawNum p))
    (hCo : ∀ m j, (fun x => prefixCoherenceRelation m
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun a => Z (prefixCoherenceCode m r j a)) x))
        =ᵐ[(ν : Measure (ℕ → ℝ))] 0) :
    (∀ m h, MemLp (c m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) ∧
    Measurable (allGaussianResidualFeature c) ∧ MemLp (allGaussianResidualFeature c) 2 (roleRawProd γ true) ∧
    ∀ m, allGaussianResidualFeature c =ᵐ[roleRawProd γ true]
      hybridRawPolynomial true m (c m) ∘ hybridRawRead m := by
  have hcL (m) (h : Fin m → Fin 3) := residualCoefficient_memLp_of_read
    (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)) complementResidualRename hR
    (Z (coherentCoeffCode r h 0)) γ m 0 (hLaw 0) (c m h) (hC m h) (hCoeff m h 0)
  let f := allGaussianResidualFeature c
  have hf : Measurable f := (hC 0 (fun _ => 0)).comp
    (measurable_id.prodMap (measurable_rawTail 0))
  have hLp : MemLp f 2 (roleRawProd γ true) :=
    (hcL 0 (fun _ => 0)).comp_measurePreserving (residueLaterProjection_preserving γ 0)
  refine ⟨hcL,hf,hLp,fun m => ?_⟩
  let t := hybridRawPolynomial true m (c m) ∘ hybridRawRead m
  have ht : Measurable t := by
    let B := (Fin m → RoleHybridSite true) × ((ℕ → ℝ) × GaussianRawTail m)
    have Hb : Measurable (hybridRawPolynomial true m (c m) : B → ℝ) := by
      unfold hybridRawPolynomial physicalHeadScore
      exact Finset.measurable_sum _ (fun k _ => (Finset.measurable_prod _ fun i _ =>
        (measurable_roleHybridSiteMode true (k i)).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((hC m k).comp measurable_snd))
    exact Hb.comp (hybridRawRead_preserving γ m).measurable
  have hFP := hCoeff 0 (fun _ => 0) 0
  have hCP := ae_all_iff.2 (fun h => hCoeff m h 0)
  have hRP : ∀ᵐ x ∂(ξ : Measure (ℕ → ℝ)), ∀ (b : Fin m) (k : Fin 2),
      Z (prefixCoherenceCode m r 0 (.inr (.inr (b,k)))) (coordinateRelabel complementResidualRename x) =
        if k = 0 then (residualRolePairRead 0 x b.val).1 else (residualRolePairRead 0 x b.val).2 := by
    apply ae_all_iff.2
    intro b
    apply ae_all_iff.2
    intro k
    have H := hR.quasiMeasurePreserving.ae_eq_comp
      (hRaw (prefixCoherenceCode m r 0 (.inr (.inr (b,k)))) ((b.val,k),0) (globalJointTestDecode_encode _))
    filter_upwards [H] with x hx
    exact hx.trans (rawRoleObservation_fromOld x _)
  have hWeak := hR.quasiMeasurePreserving.ae_eq_comp (hCo m 0)
  have hAe : (f ∘ residualRoleProductRead 0) =ᵐ[(ξ : Measure (ℕ → ℝ))] t ∘ residualRoleProductRead 0 := by
    filter_upwards [hFP,hCP,hRP,hWeak] with x hFx hCx hRx hx
    change prefixCoherenceRelation m
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun a => Z (prefixCoherenceCode m r 0 a))
        (coordinateRelabel complementResidualRename x)) = 0 at hx
    unfold prefixCoherenceRelation lpVectorRead at hx
    have he := sub_eq_zero.mp hx
    change f (residualRoleProductRead 0 x) = t (residualRoleProductRead 0 x)
    change (Z (coherentCoeffCode r (fun _ : Fin 0 => 0) 0) (coordinateRelabel complementResidualRename x)) =
      (∑ h : Fin m → Fin 3, (∏ b, if h b = 0 then 1 else
        Z (prefixCoherenceCode m r 0 (.inr (.inr (b,siteModeComponent (h b)))))
          (coordinateRelabel complementResidualRename x)) *
        Z (coherentCoeffCode r h 0) (coordinateRelabel complementResidualRename x)) at he
    have hF' : Z (coherentCoeffCode r (fun _ : Fin 0 => 0) 0)
        (coordinateRelabel complementResidualRename x) = f (residualRoleProductRead 0 x) := hFx
    rw [hF'] at he
    rw [he]
    unfold t hybridRawPolynomial physicalHeadScore
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro h _
    have h' : Z (coherentCoeffCode r h 0) (coordinateRelabel complementResidualRename x) =
        c m h (residualLaterPairRead m 0 x) := hCx h
    rw [h']
    congr 1
    apply Finset.prod_congr rfl
    intro b _
    rw [hRx b (siteModeComponent (h b))]
    change (if h b = 0 then 1 else if siteModeComponent (h b) = 0 then
      (residualRolePairRead 0 x b.val).1 else (residualRolePairRead 0 x b.val).2) =
      gaussianPairMode (h b) (residualRolePairRead 0 x b.val)
    generalize h b = k
    fin_cases k <;> simp [gaussianPairMode,siteModeComponent]
  have H := (ae_map_iff (hLaw 0).aemeasurable (measurableSet_eq_fun hf ht)).2 hAe
  rwa [(hLaw 0).map_eq] at H

end Green17.PhaseHaar
end

-- Green17/JointHybridTerminalRead.lean
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

abbrev JointRawResidualSpace := (ℕ → ℝ) × (ℕ → ternaryPhaseSupport)
abbrev ResidualWord (b : Bool) := RoleRawSpace (ℕ → ℝ) b

def fullTernaryTerminalRead (j : Fin 3) (x : JointRawResidualSpace) : ResidualWord false :=
  (residualRoleRead j x.1,rawWordRole j x.2)

noncomputable def mixedTernaryTerminalRead (m : ℕ) (j : Fin 3) (x : JointRawResidualSpace) :
    (Fin m → Fin 3) × ((ℕ → ℝ) × GaussianRawTail m) :=
  (rawPrefix m (rawWordRole j x.2),residualLaterPairRead m j x.1)

variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]

theorem rawWordRole_preserving (j : Fin 3) :
    MeasurePreserving (rawWordRole j) rawJointWordLaw
      (Measure.infinitePi fun _ : ℕ => ternaryRoleMeasure) := by
  have h : rawSingleMarginal = ternaryRoleMeasure := ternaryPhase_role_marginal 0
  simpa only [rawMarginalWordLaw,h] using measurePreserving_rawWordRole j

theorem fullTernaryTerminalRead_preserving (j : Fin 3)
    (hLaw : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true)) :
    MeasurePreserving (fullTernaryTerminalRead j) (ξ.prod rawJointWordLaw) (roleRawProd γ false) :=
  ((measurePreserving_fst (μ := γ)
    (ν := Measure.infinitePi fun _ : ℕ => gaussianPairMeasure)).comp hLaw).prod (rawWordRole_preserving j)

theorem mixedTernaryTerminalRead_preserving (m : ℕ) (j : Fin 3)
    (hLaw : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true)) :
    MeasurePreserving (mixedTernaryTerminalRead m j) (ξ.prod rawJointWordLaw) (hybridRawMeasure γ false m) := by
  let α := Measure.pi (fun _ : Fin m => ternaryRoleMeasure)
  let β := γ.prod (rawLaterLaw gaussianPairMeasure m)
  have hP : MeasurePreserving (rawPrefix (B := Fin 3) m)
      (Measure.infinitePi fun _ : ℕ => ternaryRoleMeasure) α :=
    ⟨measurable_rawPrefix m,infiniteRawPrefix_map _ m⟩
  let t := (residueLaterProjection_preserving γ m).comp hLaw
  exact (Measure.measurePreserving_swap (μ := β) (ν := α)).comp
    (t.prod (hP.comp (rawWordRole_preserving j)))

end Green17.PhaseHaar
end

-- Green17/ChooseResidualTerminalData.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct Green17.PrefixHitting

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

set_option maxHeartbeats 1600000 in

 
theorem exists_residualTerminalData
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
      (C : ℕ → ∀ m, RawCoefficientFamily m (ℕ → ℝ)),
      let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
      let b m := fun a => physicalPadForm N U m (F m a)
      let D m := catalogueDegrees U (FullRoleSpace N) (b m)
      let A m := catalogueFamilies U (FullRoleSpace N) (b m)
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree D))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree D) (complementResidualFamily N D A)) ξ ∧
      MeasurePreserving (coordinateRelabel complementResidualRename) (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)) ∧
      (∀ j, MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ)) (roleRawProd γ true)) ∧
      (∀ r m h, Measurable (C r m h)) ∧
      (∀ r m h j,
        ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
          =ᵐ[(ξ : Measure (ℕ → ℝ))] C r m h ∘ residualLaterPairRead m j) ∧
      (∀ r m h, MemLp (C r m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) ∧
      (∀ r, Measurable (allGaussianResidualFeature (C r)) ∧
        MemLp (allGaussianResidualFeature (C r)) 2 (roleRawProd γ true) ∧
        ∀ m, allGaussianResidualFeature (C r) =ᵐ[roleRawProd γ true]
          hybridRawPolynomial true m (C r m) ∘ hybridRawRead m) ∧
      ∀ (s : Finset ℕ) (β : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, β r • prefixCoherencePhysical N hN c d r i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, β r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  classical
  obtain ⟨F,ν,Z,hν,hSupp,hRaw,hCo,hCommon,hW⟩ :=
    exists_globalGaussianPrefix_sharedCoherence N hN c d U hU hGrow hd R hR0 hR
  let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
  let D (m : ℕ) := catalogueDegrees U (FullRoleSpace N) (b m)
  let A (m : ℕ) := catalogueFamilies U (FullRoleSpace N) (b m)
  have hD (m k : ℕ) : 0 < D m k := catalogueDegrees_pos _ _ _ _
  have hA (m k : ℕ) : gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D m k) :=
    catalogueFamilies_primitive _ _ _ _
  obtain ⟨ξ,hξ,hI,hmap⟩ := exists_complementResidual_extension N hN U hU D A ν hν hD hA
  have mp : MeasurePreserving (coordinateRelabel complementResidualRename)
      (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)) :=
    ⟨measurable_coordinateRelabel _,congrArg ProbabilityMeasure.toMeasure hmap⟩
  let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
  letI : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_coordinateRelabel _).aemeasurable).mpr inferInstance
  have hLaw (j : Fin 3) : MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ))
      (roleRawProd γ true) := residualRoleProductRead_preserving N hN U hU D A ξ hξ hI hGrow hD j
  have hc (r m : ℕ) (h : Fin m → Fin 3) : ∃ f, Measurable f ∧ ∀ j,
      ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
        =ᵐ[(ξ : Measure (ℕ → ℝ))] f ∘ residualLaterPairRead m j := by
    let W (j : Fin 3) := Z (coherentCoeffCode r h j)
    have hSupp' : W 0 ∈ Set.range (wickRestrictLp (complementRoleCoordinates m 0) (ν : Measure (ℕ → ℝ))) := by
      have hs := hSupp (coherentCoeffCode r h 0)
      have he : globalJointTestDecode (coherentCoeffCode r h 0) =
          .inl (m,physicalPrefixCoeffIndex r h,0) := globalJointTestDecode_encode _
      rw [he] at hs
      exact hs
    obtain ⟨f,hf,hF⟩ := hCommon m (physicalPrefixCoeffIndex r h)
    exact exists_commonPhysical_tailCoefficient N hN U hU D A hGrow ξ hξ ν mp m
      (fun k => Eventually.of_forall (fun i => globalComplementForms_supported N U F m k i))
      W hSupp' f hf hF
  choose C hC hCp using hc
  have hG (r : ℕ) := residualFeature_coherent ξ ν γ mp hLaw Z r (C r) (hC r) (hCp r) hRaw
    (fun m j => hCo m r j)
  exact ⟨F,ν,ξ,Z,C,hξ,mp,hLaw,hC,hCp,fun r => (hG r).1,fun r => (hG r).2,hW⟩

end Green17.PhaseHaar
end
