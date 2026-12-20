import Conjectures.PaperProblems.PlanarHotspotsExclusive.Operators

/- SPDX-License-Identifier: Apache-2.0
One logarithmic cutoff removes the center and the boundary at the same time.
-/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

lemma transition_deriv_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖deriv Real.smoothTransition x‖ ≤ K := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=⊤)).continuous_deriv (by simp)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max K 1,lt_max_of_lt_right one_pos,?_⟩
  intro x
  rcases lt_or_ge x 0 with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq,deriv_const',norm_zero]
    exact le_max_of_le_right zero_le_one
  rcases lt_or_ge 1 x with h' | h'
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds h').mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq,deriv_const',norm_zero]
    exact le_max_of_le_right zero_le_one
  exact (hK x ⟨h,h'⟩).trans (le_max_left _ _)

namespace Chart
variable {D : Domain} (c : Chart D) {x : ℂ} {t : ℝ}

def tau (x : ℂ) := c.d x * ‖x - D.p‖^2
def level (t : ℝ) (x : ℂ) := 2 + Real.log (c.tau x) / t
def cut (t : ℝ) : ℂ → ℝ := D.V.indicator (fun x => Real.smoothTransition (c.level t x))
def cutC (t : ℝ) (x : ℂ) : ℂ := c.cut t x

lemma tau_pos (hx : x ∈ D.V) : 0 < c.tau x :=
  mul_pos (c.d_pos hx.1) (sq_pos_of_pos (norm_sub_pos_iff.mpr (D.vne hx)))

lemma tau_sm : ContDiffOn ℝ ∞ c.tau D.U :=
  c.d_smooth.mul ((contDiffOn_id.sub contDiffOn_const).norm_sq ℝ)

lemma level_sm (t : ℝ) : ContDiffOn ℝ ∞ (c.level t) D.V :=
  contDiffOn_const.add (((c.tau_sm.mono D.vu).log (fun _ hx => (c.tau_pos hx).ne')).div_const _)

lemma cut_eq (t : ℝ) (hx : x ∈ D.V) :
    c.cut t x = Real.smoothTransition (c.level t x) := indicator_of_mem hx _

lemma cut_bounds (t : ℝ) (hx : x ∈ D.V) : c.cut t x ∈ Icc (0:ℝ) 1 := by
  rw [c.cut_eq t hx]
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma cut_norm (t : ℝ) (hx : x ∈ D.V) : ‖c.cutC t x‖ ≤ 1 := by
  have h := c.cut_bounds t hx
  rw [cutC,Complex.norm_real,Real.norm_of_nonneg h.1]
  exact h.2

lemma cut_mem {x : ℂ} (h : c.cut t x ≠ 0) : x ∈ D.V := by
  by_contra hn
  exact h (indicator_of_notMem hn _)

lemma cut_tau (ht : 0 < t) (h : c.cut t x ≠ 0) :
    Real.exp (-(2*t)) ≤ c.tau x := by
  have hx := c.cut_mem h
  rw [c.cut_eq t hx] at h
  have hp : 0 < c.level t x := lt_of_not_ge fun hh =>
    h (Real.smoothTransition.zero_of_nonpos hh)
  rw [← Real.le_log_iff_exp_le (c.tau_pos hx),neg_mul_eq_neg_mul]
  unfold level at hp
  exact (le_div_iff₀ ht).mp (by linarith)

lemma cut_dist (ht : 0 < t) (h : c.cut t x ≠ 0) : Real.exp (-t) ≤ ‖x-D.p‖ := by
  have hh := c.cut_tau ht h
  have h₁ : c.tau x ≤ ‖x-D.p‖^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (c.d_le x)
  have h₂ : Real.exp (-t)^2 ≤ ‖x-D.p‖^2 := by
    rw [pow_two,← Real.exp_add,show -t + -t = -(2*t) by ring]
    exact hh.trans h₁
  nlinarith [Real.exp_pos (-t),norm_nonneg (x-D.p)]

lemma cut_dist_support (ht : 0 < t) (hx : x ∈ tsupport (c.cut t)) : Real.exp (-t) ≤ ‖x-D.p‖ :=
  closure_minimal (t := {y | Real.exp (-t) ≤ ‖y-D.p‖})
    (fun _ h => c.cut_dist ht h) (isClosed_le continuous_const (by fun_prop)) hx

lemma cut_compact (ht : 0 < t) : HasCompactSupport (c.cut t) ∧ tsupport (c.cut t) ⊆ D.V := by
  let K := diam D.U + 1
  have hk : 0 < K := add_pos_of_nonneg_of_pos diam_nonneg one_pos
  let ε := Real.exp (-(2*t)) / K^2
  have he : 0 < ε := div_pos (Real.exp_pos _) (sq_pos_of_pos hk)
  have hc := c.compact_core (show 1 - ε / 2 < 1 by linarith)
  have hs : tsupport (c.cut t) ⊆ {y ∈ D.U | ‖c.w y‖ ≤ 1 - ε / 2} := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    have hy' := (c.cut_mem hy).1
    have hr : ‖y - D.p‖ ≤ K := by
      rw [← dist_eq_norm]
      exact (dist_le_diam_of_mem D.bd hy' D.mem).trans (le_add_of_nonneg_right zero_le_one)
    refine c.core_subset hy' ((div_le_iff₀ (sq_pos_of_pos hk)).mpr ?_)
    exact (c.cut_tau ht hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hr 2) (c.d_pos hy').le)
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  intro y hy
  refine ⟨(hs hy).1,?_⟩
  intro h
  have hd := c.cut_dist_support ht hy
  rw [mem_singleton_iff] at h
  rw [h,sub_self,norm_zero] at hd
  exact (Real.exp_pos _).not_ge hd

lemma cut_test (ht : 0 < t) : Test D.V (c.cut t) := by
  obtain ⟨hc,hs⟩ := c.cut_compact ht
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc,hs⟩
  intro x
  by_cases hx : x ∈ D.V
  · have h := (Real.smoothTransition.contDiff (n:=⊤)).comp_contDiffOn (c.level_sm t)
    exact (h.contDiffAt (D.vo.mem_nhds hx)).congr_of_eventuallyEq
      (mem_of_superset (D.vo.mem_nhds hx) (fun _ hy => c.cut_eq t hy))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))

lemma cutC_test (ht : 0 < t) : Test D.V (c.cutC t) := (c.cut_test ht).ofReal

lemma cut_eventually (hx : x ∈ D.V) :
    ∀ᶠ t : ℝ in atTop, c.cutC t =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (-Real.log (c.tau x))] with t ht h
  have hl : 1 < c.level t x := by
    have hh : -1 < Real.log (c.tau x) / t := (lt_div_iff₀ ht).mpr (by linarith)
    unfold level
    linarith
  have hc := (c.level_sm t).continuousOn.continuousAt (D.vo.mem_nhds hx)
  filter_upwards [hc.eventually (lt_mem_nhds hl),D.vo.mem_nhds hx] with y hy hy'
  change 1 < c.level t y at hy
  rw [cutC,c.cut_eq t hy',Real.smoothTransition.one_of_one_le hy.le,Complex.ofReal_one]

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Derivative bounds for the logarithmic cutoff.
-/
noncomputable section
open MeasureTheory Complex Set Filter Metric
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

lemma dz_chain_real {f : ℂ → ℝ} {g : ℝ → ℝ} {x : ℂ} {a : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g a (f x)) :
    dz (fun y => (g (f y):ℂ)) x = (a:ℂ) * dz (fun y => (f y:ℂ)) x := by
  have hd : DifferentiableAt ℝ (fun y => g (f y)) x := hg.differentiableAt.comp x hf
  have he (v : ℂ) : fderiv ℝ (fun y => g (f y)) x v = fderiv ℝ f x v * a := by
    change fderiv ℝ (g ∘ f) x v = _
    rw [fderiv_comp x hg.differentiableAt hf,hg.hasFDerivAt.fderiv]
    rfl
  rw [dz,dz,df_ofReal hd,df_ofReal hd,he,he,df_ofReal hf,df_ofReal hf]
  push_cast
  ring

lemma dz_radius (p x : ℂ) :
    dz (fun y => ((‖y-p‖^2:ℝ):ℂ)) x = conj (x-p) := by
  have hd : HasDerivAt (fun y => y-p) 1 x := (hasDerivAt_id' x).sub_const p
  have hr := hd.differentiableAt.restrictScalars ℝ
  have he : (fun y => ((‖y-p‖^2:ℝ):ℂ)) = fun y => (y-p)*conj (y-p) :=
    funext fun _ => (mul_conj_sq _).symm
  rw [he,dz_mul hr (diff_conj hr),dz_holo hd,dz_conj hr,db_holo hd,map_zero,
    mul_zero,add_zero,one_mul]

namespace Chart
variable {D : Domain} (c : Chart D) {x : ℂ} {t C K : ℝ}

lemma norm_s (hx : x ∈ D.U) : ‖c.s x‖ ≤ ‖deriv c.w x‖ := by
  rw [s,norm_mul,norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (c.norm_lt hx).le

lemma dz_tau (hx : x ∈ D.U) : dz (fun y => (c.tau y:ℂ)) x =
    -c.s x * ((‖x-D.p‖ ^ 2:ℝ):ℂ) + c.e x * conj (x-D.p) := by
  have hd : DifferentiableAt ℝ (fun y => ‖y-D.p‖^2) x := (differentiableAt_id.sub_const _).norm_sq (𝕜 := ℝ)
  have he : (fun y => (c.tau y:ℂ)) =
      fun y => c.e y * ((‖y-D.p‖ ^ 2:ℝ):ℂ) := funext fun _ => ofReal_mul _ _
  rw [he,dz_mul (c.at_e hx) (diff_real hd),c.dz_e hx,dz_radius]

lemma cut_deriv (hx : x ∈ D.V) (t : ℝ) : dz (c.cutC t) x =
    ((deriv Real.smoothTransition (c.level t x) * ((c.tau x)⁻¹ / t) : ℝ):ℂ) *
      dz (fun y => (c.tau y:ℂ)) x := by
  let g := fun r : ℝ => 2 + Real.log r / t
  have hg : HasDerivAt g ((c.tau x)⁻¹ / t) (c.tau x) :=
    ((Real.hasDerivAt_log (c.tau_pos hx).ne').div_const t).const_add _
  have hs : DifferentiableAt ℝ Real.smoothTransition (g (c.tau x)) :=
    Real.smoothTransition.contDiffAt (n:=⊤) |>.differentiableAt (by simp)
  have he : c.cutC t =ᶠ[𝓝 x] fun y => (Real.smoothTransition (g (c.tau y)):ℂ) := by
    filter_upwards [D.vo.mem_nhds hx] with y hy
    rw [cutC,c.cut_eq t hy]
    rfl
  rw [dz_eq he]
  exact dz_chain_real (g := Real.smoothTransition ∘ g) (diff_at D.op c.tau_sm hx.1) (hs.hasDerivAt.comp (c.tau x) hg)

lemma norm_dz_cut (ht : 0 < t) (hx : x ∈ D.V)
    (hc : ‖deriv c.w x‖ ≤ C) (hk : ∀ r, ‖deriv Real.smoothTransition r‖ ≤ K) :
    ‖c.e x * dz (c.cutC t) x‖ ≤ K / t * (C + 1 / ‖x-D.p‖) := by
  have hd := c.d_pos hx.1
  have hv := c.tau_pos hx
  have hr := norm_sub_pos_iff.mpr (D.vne hx)
  have hK := hk (c.level t x)
  have hh : ‖dz (fun y => (c.tau y:ℂ)) x‖ ≤ C * ‖x-D.p‖ ^ 2 + ‖x-D.p‖ := by
    rw [c.dz_tau hx.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
      norm_mul,c.e_norm hx.1,norm_conj]
    exact add_le_add (mul_le_mul_of_nonneg_right ((c.norm_s hx.1).trans hc) (sq_nonneg _))
      (mul_le_of_le_one_left hr.le (c.d_le _))
  rw [c.cut_deriv hx,norm_mul,c.e_norm hx.1,norm_mul,Complex.norm_real,norm_mul,norm_div,
    norm_inv,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg hv.le]
  calc
    _ ≤ c.d x * (K * ((c.tau x)⁻¹ / t) * (C * ‖x-D.p‖ ^ 2 + ‖x-D.p‖)) := by
      have hk0 := (norm_nonneg _).trans hK
      gcongr
    _ = _ := by
      unfold tau
      field_simp

lemma db_cut (ht : 0 < t) (x : ℂ) : db (c.cutC t) x = conj (dz (c.cutC t) x) := by
  have h := (c.cut_test ht).sm.differentiable (by simp) x
  unfold cutC
  rw [db_real h,dz_real h,map_div₀,map_ofNat,starRingEnd_self_apply]

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
The L² cost of a radial cutoff on an annulus.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Real
namespace PlanarHotspotsExclusiveProof

def annulusInv (t : ℝ) (r : ℝ) :=
  (Icc (Real.exp (-t)) 1).indicator (fun s => 1 / s) r

lemma annulusInv_nonneg (t r : ℝ) : 0 ≤ annulusInv t r := by
  by_cases h : r ∈ Icc (Real.exp (-t)) 1
  · rw [annulusInv,indicator_of_mem h]
    exact div_nonneg zero_le_one ((Real.exp_pos _).le.trans h.1)
  · rw [annulusInv,indicator_of_notMem h]

lemma annulus_radial {t : ℝ} (ht : 0 < t) :
    (∫ r in Ioi (0:ℝ), r * (annulusInv t r)^2) = t := by
  let a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have hb : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have he : EqOn (fun r => r * (annulusInv t r)^2)
      ((Icc a 1).indicator (fun s => 1/s)) (Ioi 0) := by
    intro r hr
    change 0 < r at hr
    change r * annulusInv t r ^ 2 = annulusInv t r
    unfold annulusInv
    by_cases h : r ∈ Icc a 1
    · rw [indicator_of_mem h]
      field_simp
    · rw [indicator_of_notMem h]
      ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (show Icc a 1 ⊆ Ioi 0 from fun _ hr => ha.trans_le hr.1),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb,integral_one_div_of_pos ha one_pos,
    one_div,Real.log_inv,Real.log_exp,neg_neg]

lemma annulus_integral (p : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℂ, (annulusInv t ‖x-p‖)^2) = 2 * π * t := by
  rw [integral_sub_right_eq_self (fun x : ℂ => (annulusInv t ‖x‖)^2) p,
    integral_fun_norm_addHaar (volume : Measure ℂ) (fun r => annulusInv t r ^ 2),
    Complex.finrank_real_complex,area_disk]
  simp only [Nat.reduceSub,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,annulus_radial ht]
  ring

lemma annulus_int (p : ℂ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℂ => (annulusInv t ‖x-p‖)^2) volume := by
  by_contra hn
  have h := annulus_integral p ht
  rw [integral_undef hn] at h
  exact (show 0 < 2 * π * t by positivity).ne h

lemma Domain.annulus_le (D : Domain) {t : ℝ} (ht : 0 < t) :
    (∫ x in D.U, (annulusInv t ‖x-D.p‖)^2) ≤ 2 * π * t := by
  rw [← annulus_integral D.p ht]
  exact setIntegral_le_integral (annulus_int D.p ht) (Eventually.of_forall fun _ => sq_nonneg _)

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Strong L² control of terms from differentiating the cutoff.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology Real
namespace PlanarHotspotsExclusiveProof

lemma cost_limit (K A B : ℝ) :
    Tendsto (fun t : ℝ => (K/t)^2 * (A + B*t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => K/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h' : Tendsto (fun t : ℝ => K/t * (K/t*A + K*B)) atTop (𝓝 0) := by
    simpa using h.mul ((h.mul_const A).add_const (K*B))
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  field_simp

lemma zero_l2_of_sq {F : ℝ → ℂ → ℂ} {m : Measure ℂ}
    (hF : ∀ t : ℝ, 0 < t → MemLp (F t) 2 m)
    (h : Tendsto (fun t => sq m (F t)) atTop (𝓝 0)) :
    Tendsto (fun t => l2 m (F t)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := h.sqrt
  rw [Real.sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [← l2_norm (hF t ht),Real.sqrt_sq (norm_nonneg _)]

namespace Chart
variable {D : Domain} (c : Chart D) {X : ℂ → ℂ} {t C K B ρ : ℝ}

def errZ (t : ℝ) (X : ℂ → ℂ) (x : ℂ) := c.e x * dz (c.cutC t) x * X x
def errB (t : ℝ) (X : ℂ → ℂ) (x : ℂ) := c.e x * db (c.cutC t) x * X x

lemma errZ_lp (ht : 0 < t) (hX : MemLp X 2 D.m) : MemLp (c.errZ t X) 2 D.m := by
  have hh := D.lp (c.cutC_test ht).dz_test.sm.continuous.continuousOn (q:=⊤)
  exact (c.e_top.fun_mul hh (r:=⊤)).fun_mul hX

lemma errB_lp (ht : 0 < t) (hX : MemLp X 2 D.m) : MemLp (c.errB t X) 2 D.m := by
  have hh := D.lp (c.cutC_test ht).db_test.sm.continuous.continuousOn (q:=⊤)
  exact (c.e_top.fun_mul hh (r:=⊤)).fun_mul hX

lemma err_bound (ht : 0 < t) (hC : 0 < C) (hc : ∀ x ∈ D.U, ‖deriv c.w x‖ ≤ C)
    (hK : 0 < K) (hk : ∀ r, ‖deriv Real.smoothTransition r‖ ≤ K)
    (hB : 0 ≤ B) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hb : ∀ x : ℂ, x ≠ D.p → ‖x-D.p‖ ≤ ρ → ‖X x‖ ≤ B)
    {x : ℂ} (hx : x ∈ D.V) :
    ‖c.errZ t X x‖ ≤ K/t * ((C + 1/ρ) * ‖X x‖ + B * annulusInv t ‖x-D.p‖) := by
  have hn := annulusInv_nonneg t ‖x-D.p‖
  by_cases hs : x ∈ tsupport (c.cut t)
  · have ha : 0 < ‖x-D.p‖ := norm_sub_pos_iff.mpr (D.vne hx)
    rw [errZ,norm_mul]
    refine (mul_le_mul_of_nonneg_right (c.norm_dz_cut ht hx (hc x hx.1) hk) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (div_pos hK ht).le
    rcases le_total ‖x-D.p‖ ρ with h | h
    · have hi : ‖x-D.p‖ ∈ Icc (Real.exp (-t)) 1 := ⟨c.cut_dist_support ht hs,h.trans hr'⟩
      rw [annulusInv,indicator_of_mem hi,add_mul,add_mul,mul_comm B]
      have h' := mul_le_mul_of_nonneg_left (hb x (D.vne hx) h) (by positivity : 0 ≤ 1/‖x-D.p‖)
      linarith [show 0 ≤ 1/ρ * ‖X x‖ by positivity]
    · exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (one_div_le_one_div_of_le hr h))
        (norm_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg hB hn))
  · have he : c.cutC t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
      simp [cutC,hy]
    rw [errZ,dz_eq he,dz_const,mul_zero,zero_mul,norm_zero]
    positivity

lemma err_sq_bound (hX : MemLp X 2 D.m) (ht : 0 < t)
    (hC : 0 < C) (hc : ∀ x ∈ D.U, ‖deriv c.w x‖ ≤ C)
    (hK : 0 < K) (hk : ∀ r, ‖deriv Real.smoothTransition r‖ ≤ K)
    (hB : 0 ≤ B) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hb : ∀ x : ℂ, x ≠ D.p → ‖x-D.p‖ ≤ ρ → ‖X x‖ ≤ B) :
    sq D.m (c.errZ t X) ≤ (K/t)^2 *
      (2 * (C + 1/ρ)^2 * sq D.m X + (2 * B^2 * (2*π))*t) := by
  have hi := (int_sq hX).const_mul (2 * (C + 1/ρ)^2)
  have hj := ((annulus_int D.p ht).integrableOn (s:=D.U) :
    Integrable (fun x => (annulusInv t ‖x-D.p‖)^2) D.m).const_mul (2 * B^2)
  refine le_trans (integral_mono_ae (int_sq (c.errZ_lp ht hX))
    ((hi.fun_add hj).const_mul ((K/t)^2)) ?_) ?_
  swap
  · rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold sq
    rw [mul_assoc (2 * B^2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.annulus_le ht) (by positivity))
  · filter_upwards [D.vae] with x hx
    have h := c.err_bound ht hC hc hK hk hB hr hr' hb hx
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [sq_nonneg ((C+1/ρ)*‖X x‖ - B*annulusInv t ‖x-D.p‖)]

lemma err_sq_limit (hX : MemLp X 2 D.m) (hn : BoundedNear D.p X) :
    Tendsto (fun t => sq D.m (c.errZ t X)) atTop (𝓝 0) := by
  obtain ⟨B,ρ,hB,hr,hr',hb⟩ := hn.ball_bound
  obtain ⟨C,hC,hc⟩ := c.deriv_bound
  obtain ⟨K,hK,hk⟩ := transition_deriv_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cost_limit K (2 * (C + 1/ρ)^2 * sq D.m X) (2 * B^2 * (2*π)))
    (Eventually.of_forall fun t => sq_nonneg' D.m (c.errZ t X)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact c.err_sq_bound hX ht hC hc hK hk hB hr hr' hb

lemma errZ_limit (hX : MemLp X 2 D.m) (hn : BoundedNear D.p X) :
    Tendsto (fun t => l2 D.m (c.errZ t X)) atTop (𝓝 0) :=
  zero_l2_of_sq (fun _ ht => c.errZ_lp ht hX) (c.err_sq_limit hX hn)

lemma errB_limit (hX : MemLp X 2 D.m) (hn : BoundedNear D.p X) :
    Tendsto (fun t => l2 D.m (c.errB t X)) atTop (𝓝 0) := by
  apply zero_l2_of_sq (fun _ ht => c.errB_lp ht hX)
  refine (c.err_sq_limit hX hn).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [sq,errZ,errB,c.db_cut ht,norm_mul,norm_conj]

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Passage from compact tests to fields of finite weighted energy.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

lemma sq_tendsto {m : Measure ℂ} {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} (hf : MemLp f 2 m)
    (hF : ∀ᶠ t in atTop, MemLp (F t) 2 m)
    (ht : Tendsto (fun t => l2 m (F t)) atTop (𝓝 (l2 m f))) :
    Tendsto (fun t => sq m (F t)) atTop (𝓝 (sq m f)) := by
  rw [← l2_norm hf]
  exact (ht.norm.pow 2).congr' (hF.mono fun _ hi => l2_norm hi)

namespace Chart
variable {D : Domain} (c : Chart D) {P : ℂ → ℂ} {x : ℂ} {t : ℝ}

def trunc (t : ℝ) (P : ℂ → ℂ) (x : ℂ) := c.cutC t x * P x

lemma trunc_test (ht : 0 < t) (hp : ContDiffOn ℝ ∞ P D.V) : Test D.V (c.trunc t P) := by
  have he : c.trunc t P = fun x => P x * c.cutC t x := funext fun _ => mul_comm _ _
  rw [he]
  exact (c.cutC_test ht).mul D.vo hp

lemma trunc_lp (ht : 0 < t) (hp : MemLp P 2 D.m) : MemLp (c.trunc t P) 2 D.m :=
  (D.lp (c.cutC_test ht).sm.continuous.continuousOn (q:=⊤)).fun_mul hp

lemma trunc_eq (P : ℂ → ℂ) (hx : x ∈ D.V) :
    ∀ᶠ t : ℝ in atTop, c.trunc t P =ᶠ[𝓝 x] P := by
  filter_upwards [c.cut_eventually hx] with t ht
  filter_upwards [ht] with y hy using by rw [trunc,hy,one_mul]

lemma trunc_limit (hp : MemLp P 2 D.m) :
    Tendsto (fun t => l2 D.m (c.trunc t P)) atTop (𝓝 (l2 D.m P)) := by
  have hh : ∀ᶠ t : ℝ in atTop, MemLp (c.trunc t P) 2 D.m :=
    (eventually_gt_atTop 0).mono fun _ ht => c.trunc_lp ht hp
  refine l2_tendsto hp hh ?_ tendsto_const_nhds ?_
  · filter_upwards [D.vae] with x hx
    exact tendsto_const_nhds.congr' ((c.trunc_eq P hx).mono fun _ h => h.eq_of_nhds.symm)
  · filter_upwards [hh] with t hm
    apply sq_mono hm hp
    filter_upwards [D.vae] with x hx
    rw [trunc,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (c.cut_norm t hx)

lemma L_trunc (ht : 0 < t) (hp : ContDiffOn ℝ ∞ P D.V) (hx : x ∈ D.V) :
    c.L (c.trunc t P) x = c.trunc t (c.L P) x + c.errZ t P x := by
  unfold L trunc errZ
  rw [dz_mul ((c.cutC_test ht).sm.differentiable (by simp) x) (diff_at D.vo hp hx)]
  ring

lemma M_trunc (ht : 0 < t) (hp : ContDiffOn ℝ ∞ P D.V) (hx : x ∈ D.V) :
    c.M (c.trunc t P) x = c.trunc t (c.M P) x + c.errB t P x := by
  unfold M trunc errB
  rw [db_mul ((c.cutC_test ht).sm.differentiable (by simp) x) (diff_at D.vo hp hx)]
  ring

lemma L_limit (hp : ContDiffOn ℝ ∞ P D.V) (hm : MemLp P 2 D.m) (hn : BoundedNear D.p P)
    (hl : MemLp (c.L P) 2 D.m) :
    Tendsto (fun t => sq D.m (c.L (c.trunc t P))) atTop (𝓝 (sq D.m (c.L P))) := by
  have ht : ∀ᶠ t : ℝ in atTop, MemLp (c.L (c.trunc t P)) 2 D.m :=
    (eventually_gt_atTop 0).mono fun _ ht => (c.L_test ((c.trunc_test ht hp).subdomain D.vu)).lp
  apply sq_tendsto hl ht
  have hh := (c.trunc_limit hl).add (c.errZ_limit hm hn)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),ht] with t h h'
  rw [← l2_add (c.trunc_lp h hl) (c.errZ_lp h hm)]
  apply Lp.ext
  filter_upwards [l2_coe ((c.trunc_lp h hl).add (c.errZ_lp h hm)),l2_coe h',D.vae]
    with x h₁ h₂ hx
  exact h₁.trans ((c.L_trunc h hp hx).symm.trans h₂.symm)

lemma M_limit (hp : ContDiffOn ℝ ∞ P D.V) (hm : MemLp P 2 D.m) (hn : BoundedNear D.p P)
    (hb : MemLp (c.M P) 2 D.m) :
    Tendsto (fun t => sq D.m (c.M (c.trunc t P))) atTop (𝓝 (sq D.m (c.M P))) := by
  have ht : ∀ᶠ t : ℝ in atTop, MemLp (c.M (c.trunc t P)) 2 D.m :=
    (eventually_gt_atTop 0).mono fun _ ht => (c.M_test ((c.trunc_test ht hp).subdomain D.vu)).lp
  apply sq_tendsto hb ht
  have hh := (c.trunc_limit hb).add (c.errB_limit hm hn)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),ht] with t h h'
  rw [← l2_add (c.trunc_lp h hb) (c.errB_lp h hm)]
  apply Lp.ext
  filter_upwards [l2_coe ((c.trunc_lp h hb).add (c.errB_lp h hm)),l2_coe h',D.vae]
    with x h₁ h₂ hx
  exact h₁.trans ((c.M_trunc h hp hx).symm.trans h₂.symm)

lemma J_limit (hm : MemLp P 2 D.m) :
    Tendsto (fun t => sq D.m (c.J (c.trunc t P))) atTop (𝓝 (sq D.m (c.J P))) := by
  have he (t : ℝ) : c.J (c.trunc t P) = c.trunc t (c.J P) := by
    funext x
    unfold J trunc
    ring
  simp only [he]
  exact sq_tendsto (c.J_lp hm) ((eventually_gt_atTop 0).mono fun _ ht =>
    c.trunc_lp ht (c.J_lp hm)) (c.trunc_limit (c.J_lp hm))

lemma M_of_L (hp : ContDiffOn ℝ ∞ P D.V) (hm : MemLp P 2 D.m) (hn : BoundedNear D.p P)
    (hl : MemLp (c.L P) 2 D.m) : MemLp (c.M P) 2 D.m := by
  refine (sq_fatou_bound (F:=fun t => c.M (c.trunc t P))
    (D.vmeas (c.M_sm D.vo D.vu hp).continuousOn) ?_ ?_ (c.L_limit hp hm hn hl) ?_).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (c.M_test ((c.trunc_test ht hp).subdomain D.vu)).lp
  · filter_upwards [D.vae] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [c.trunc_eq P hx] with t ht using by rw [M,M,db_eq ht]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [c.identity ((c.trunc_test ht hp).subdomain D.vu)]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg' _ _))

theorem weighted (hp : ContDiffOn ℝ ∞ P D.V) (hm : MemLp P 2 D.m) (hn : BoundedNear D.p P)
    (hb : MemLp (c.M P) 2 D.m) :
    MemLp (c.L P) 2 D.m ∧ sq D.m (c.L P) ≤ sq D.m (c.M P) + 2 * sq D.m (c.J P) := by
  refine sq_fatou_bound (F:=fun t => c.L (c.trunc t P))
    (D.vmeas (c.L_sm D.vo D.vu hp).continuousOn) ?_ ?_
    ((c.M_limit hp hm hn hb).add ((c.J_limit hm).const_mul 2)) ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (c.L_test ((c.trunc_test ht hp).subdomain D.vu)).lp
  · filter_upwards [D.vae] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [c.trunc_eq P hx] with t ht using by rw [L,L,dz_eq ht,ht.eq_of_nhds]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (c.identity ((c.trunc_test ht hp).subdomain D.vu)).le

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Vanishing integral of a derivative with a disk weight and a removable puncture.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

lemma l2_complex {m : Measure ℂ} {f g : ℂ → ℂ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    inner ℂ (l2 m g) (l2 m f) = ∫ x, f x * conj (g x) ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2_coe hf,l2_coe hg] with x hx hy
  rw [hx,hy,RCLike.inner_apply]

lemma int_zero_of_l2 {m : Measure ℂ} [IsFiniteMeasure m] {F : ℝ → ℂ → ℂ}
    (hF : ∀ t : ℝ, 0 < t → MemLp (F t) 2 m)
    (ht : Tendsto (fun t => l2 m (F t)) atTop (𝓝 0)) :
    Tendsto (fun t => ∫ x, F t x ∂m) atTop (𝓝 0) := by
  have h : Tendsto (fun t => inner ℂ (l2 m (fun _ => (1:ℂ))) (l2 m (F t))) atTop
      (𝓝 (inner ℂ (l2 m (fun _ => (1:ℂ))) 0)) := tendsto_const_nhds.inner ht
  rw [inner_zero_right] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  rw [l2_complex (hF t h) (memLp_const _)]
  simp

namespace Chart

variable {D : Domain} (c : Chart D) {X Z : ℂ → ℂ} {t : ℝ}

lemma trunc_int (ht : 0 < t) (h : Integrable X D.m) : Integrable (c.trunc t X) D.m := by
  have ha := (c.cutC_test ht).sm.continuous.aestronglyMeasurable (μ:=D.m)
  refine h.mono (ha.mul h.aestronglyMeasurable) ?_
  filter_upwards [D.vae] with x hx
  rw [trunc,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (c.cut_norm t hx)

lemma trunc_int_limit (h : Integrable X D.m) :
    Tendsto (fun t => ∫ x in D.U, c.trunc t X x) atTop (𝓝 (∫ x in D.U, X x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖X x‖) ?_ ?_ h.norm ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (c.trunc_int ht h).aestronglyMeasurable
  · filter_upwards [] with t
    filter_upwards [D.vae] with x hx
    rw [trunc,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (c.cut_norm t hx)
  · filter_upwards [D.vae] with x hx
    exact tendsto_const_nhds.congr' ((c.trunc_eq X hx).mono fun _ hh => hh.eq_of_nhds.symm)

theorem stokes (hz : ContDiffOn ℝ ∞ Z D.V) (hd : Integrable (dz Z) D.m)
    (hm : MemLp X 2 D.m) (hn : BoundedNear D.p X)
    (he : ∀ x ∈ D.V, Z x = c.e x * X x) : (∫ x in D.U, dz Z x) = 0 := by
  let := D.fin
  have h₁ := c.trunc_int_limit hd
  have h₂ := int_zero_of_l2 (fun _ ht => c.errZ_lp ht hm) (c.errZ_limit hm hn)
  have h := h₁.add h₂
  rw [add_zero] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hi := (c.errZ_lp ht hm).integrable (by norm_num)
  rw [← integral_add (c.trunc_int ht hd) hi,
    ← ((c.trunc_test ht hz).subdomain D.vu).dz_zero D.op]
  apply integral_congr_ae
  filter_upwards [D.vae] with x hx
  unfold trunc errZ
  rw [dz_mul ((c.cutC_test ht).sm.differentiable (by simp) x) (diff_at D.vo hz hx),he _ hx]
  ring

end Chart
end PlanarHotspotsExclusiveProof
end
