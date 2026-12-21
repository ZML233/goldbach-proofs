import Conjectures.BrownianBuriedPoints.Reunion.Crossing
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Gaussian

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube
noncomputable section

lemma choose_levels {q e t : ℝ} (hq : 0 < q) (hq' : q < 1) (he : 0 < e) (ht : 0 < t) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ∃ M : ℕ, (64:ℝ)^M ≤ 64*x^(-t) ∧ (q^N)^M ≤ x^e := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < 64^(-e/t)) hq'
  have hn' : q^(n+1) ≤ (64:ℝ)^(-e/t) := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_pos hq n).le hq'.le).trans hn.le
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro x hx hx'
  have h1 : 1 ≤ x^(-t) := by
    rw [Real.rpow_neg hx.le]
    exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hx.le hx' ht.le)
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ) < 64)
  refine ⟨m+1,by rw [pow_succ'];gcongr,?_⟩
  apply (pow_le_pow_left₀ (pow_pos hq _).le hn' (m+1)).trans
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (-e/t),
    Real.rpow_natCast_mul (by norm_num)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hm'.le (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) ht.le)).trans ?_
  rw [← Real.rpow_mul hx.le,show -t*(-e/t) = e by field_simp]

lemma cost_levels {e t C x B q : ℝ} {M : ℕ} (ht : 0 < t) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : 0 < C) (hb : 0 ≤ B) (hm : (64:ℝ)^M ≤ 64*x^(-t)) (hq : q ≤ x^e) :
    B*64^M*(C*(4*x)^e)+q ≤ (B*64*C*4^e+1)*x^(e-t) := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb)
    (show 0 ≤ C*(4*x)^e by positivity)
  have h2 := hq.trans (Real.rpow_le_rpow_of_exponent_ge hx hx' (sub_le_self _ ht.le))
  rw [Real.mul_rpow (by norm_num) hx.le] at h1 ⊢
  rw [sub_eq_add_neg,Real.rpow_add hx] at h2 ⊢
  linarith only [h1,h2]

lemma logged {a S t e C B : ℝ} (ha : 0 < a) (hs : 32*a ≤ S) (ht : 0 < t)
    (hb : 0 ≤ B) (hc : B ≤ C*(a/S)^(e-t)) :
    logLoss a (2*S)*B ≤ (2^t/t/Real.log (3/2)*C)*(a/S)^(e-2*t) := by
  have hp : 0 < S := by linarith
  have h1 := Real.log_le_rpow_div (show 0 ≤ 2*S/a by positivity) ht
  have h2 := Real.log_pos (show (1:ℝ) < 3/2 by norm_num)
  have h3 : 2*S/a = 2*(a/S)⁻¹ := by field_simp
  rw [h3,Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)] at h1
  unfold logLoss
  rw [h3]
  apply (mul_le_mul (div_le_div_of_nonneg_right h1 h2.le) hc hb (by positivity)).trans
  rw [show e-2*t = -t+(e-t) by ring,Real.rpow_add (by positivity)]
  exact le_of_eq (by ring)

def Envelope (μ : Measure Ω) (o : ℂ) (a S cost : ℝ) :=
  ∃ g : Trio → ℝ, Integrable g (three μ) ∧ (∀ f, 0 ≤ g f) ∧
    (∫ f, g f ∂(three μ)) ≤ cost ∧
    ∀ f J, Block J a S o f → ∀ K, IsClosed K → (∀ z ∈ J, a < ‖z‖ → z ∈ K) →
      ∀ y : ℂ, ‖y‖ ≤ 2*a → μ.real (race K (2*S) y) ≤ g f

variable {P : Measure F} [IsProbabilityMeasure P]
lemma multi_envelope (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {o : ℂ} {a S u v : ℝ} (ha : 0 < a) (hs : 32*a ≤ S)
    (h : Multi (P.prod P) o a S (2*S) u) (hcost : logLoss a (2*S)*u ≤ v) :
    Envelope (P.prod P) o a S v := by
  obtain ⟨g,hi,hg,ha',he⟩ := h
  have h₁ : 0 < logLoss a (2*S) := div_pos
    (Real.log_pos ((one_lt_div ha).mpr (by linarith))) (Real.log_pos (by norm_num))
  refine ⟨fun f => logLoss a (2*S)*g f,hi.const_mul _,fun _ =>
    mul_nonneg h₁.le (hg _),?_,?_⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ha' h₁.le).trans hcost
  exact fun f J hj _ hk hs' _ hy =>
    allow_returns hB hk ha (by linarith : 4*a < 2*S) hs' (hg f) (he f J hj) hy

theorem envelope_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {e : ℝ} (he : 0 < e) (he' : e < xi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {o : ℂ} {a S : ℝ}, 0 < a → 32*a ≤ S → ‖o‖ ≤ a →
      Envelope (P.prod P) o a S (C*(a/S)^e) := by
  obtain ⟨b,hb,hb'⟩ := exists_between he'
  let t := (b-e)/2
  have ht : 0 < t := half_pos (sub_pos.mpr hb)
  have hb₀ := he.trans hb
  obtain ⟨C,hC,h⟩ := award_bound hB hb₀ hb'
  obtain ⟨q,hq,hq',hm⟩ := near_exists hB
  obtain ⟨N,hN,hM⟩ := choose_levels hq hq' hb₀ ht
  have h₀ : 0 < overhead N := by unfold overhead; positivity
  have h₁ := Real.log_pos (show (1:ℝ) < 3/2 by norm_num)
  refine ⟨2^t/t/Real.log (3/2)*(overhead N*64*C*4^b+1),by positivity,?_⟩
  intro o a S ha hs ho
  have hp : 0 < S := by linarith
  have hx := div_pos ha hp
  have hx' : a/S ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hf : Awards (P.prod P) o a S (C*(4*(a/S))^b) := by
    intro c h₁' _
    rw [← mul_div_assoc]
    have hc := hp.trans_le h₁'
    apply h (norm_pos_iff.mp hc) (div_pos ha hc) (by positivity)
    · rw [← mul_div_assoc,div_le_iff₀ hp];linarith
    rw [norm_div]
    exact div_le_div₀ (by positivity) (by linarith) hp h₁'
  obtain ⟨M,hu,hv⟩ := hM _ hx hx'
  refine multi_envelope hB ha hs (multi_scale hB ha hs hf (by positivity) hq hq' hm hN M) ?_
  have h₂ := logged ha hs ht (by positivity) (cost_levels ht hx hx' hC h₀.le hu hv)
  rwa [show b-2*t = e by unfold t;ring] at h₂

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube
noncomputable section

def still (h R : ℝ) : Set Ω :=
  {f | ∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, ‖X f u-X f v‖ ≤ 2*R}

lemma still_meas (h R : ℝ) : MeasurableSet (still h R) := by
  apply IsClosed.measurableSet
  unfold still
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_le (show Continuous (fun f => ‖X f u-X f v‖) by
      unfold X; fun_prop) continuous_const

lemma still_fail {y : ℂ} {f : Ω} {h R : ℝ} (hf : f ∉ still h R) :
    ∃ t ∈ Icc 0 h, R < ‖Z y f t‖ := by
  by_contra! h'
  apply hf
  intro u hu v hv
  rw [show X f u-X f v = Z y f u-Z y f v by unfold Z LandingAux.Y;abel]
  exact (norm_sub_le _ _).trans (by linarith [h' u hu,h' v hv])

lemma gauss_radius {d : ℝ≥0} (hd : 0 < d) {R : ℝ} (hr : 0 < R) :
    (gauss2D d).real (closedBall (0:ℂ) (2*R)) ≤ (2/(d:ℝ))*R^2 := by
  have hd' := ClockFoundation.gauss2D_shift_le_smul_volume hd.ne' 0
  rw [show (fun z : ℂ => 0+z) = id from funext zero_add,Measure.map_id] at hd'
  have hp : 0 < (d:ℝ) := hd
  apply (ENNReal.toReal_mono _ (hd' (closedBall (0:ℂ) (2*R)))).trans
  · simp only [smul_apply,smul_eq_mul,Complex.volume_closedBall,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ 2*R by positivity),ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (show 0 ≤ 1/(2 * Real.pi * (d:ℝ)) by positivity),
      ENNReal.coe_toReal,NNReal.coe_real_pi]
    have := Real.pi_pos
    exact le_of_eq (by field_simp)
  simp only [smul_apply,smul_eq_mul,Complex.volume_closedBall]
  finiteness

variable {P : Measure F} [IsProbabilityMeasure P]
lemma still_step (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {d : ℝ≥0} (hd : 0 < d) {T R : ℝ} (ht : 0 ≤ T) (hr : 0 < R) :
    (P.prod P).real (still (T+d) R) ≤ (2/(d:ℝ))*R^2 * (P.prod P).real (still T R) := by
  let μ := P.prod P
  let ν := μ.map (stopMap2 0)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (measurable_stopMap2 0).aemeasurable).mpr (by unfold μ;infer_instance)
  let cut := fun f => (stopMap2 0 f,X f d-X f 0,shiftMap2 d f)
  have h : MeasurePreserving cut μ (ν.prod ((gauss2D d).prod μ)) := by
    refine ⟨(measurable_stopMap2 0).prodMk (((measurable_X_eval _).sub
      (measurable_X_eval _)).prodMk (measurable_shiftMap2 d)),?_⟩
    simpa only [NNReal.coe_zero,tsub_zero,cut,μ,ν] using map_triple_2d_general hB (b := 0) (c := d) bot_le
  let D := (univ : Set Ω) ×ˢ closedBall (0:ℂ) (2*R) ×ˢ still T R
  have hm : MeasurableSet D := MeasurableSet.univ.prod (isClosed_closedBall.measurableSet.prod
    (still_meas T R))
  have hs : still (T+d) R ⊆ cut ⁻¹' D := by
    intro f hf
    refine ⟨mem_univ _,?_,?_⟩
    · change X f d-X f 0 ∈ closedBall (0:ℂ) (2*R)
      rw [mem_closedBall,dist_zero_right]
      exact hf _ ⟨d.coe_nonneg,by linarith⟩ 0 ⟨le_rfl,by positivity⟩
    change shiftMap2 d f ∈ still T R
    intro u hu v hv
    rw [X_shiftMap2 _ _ hu.1,X_shiftMap2 _ _ hv.1,sub_sub_sub_cancel_right]
    exact hf _ ⟨add_nonneg d.coe_nonneg hu.1,by linarith [hu.2]⟩
      _ ⟨add_nonneg d.coe_nonneg hv.1,by linarith [hv.2]⟩
  apply (measureReal_mono hs).trans
  rw [h.measureReal_preimage hm.nullMeasurableSet]
  unfold D
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,one_mul]
  exact mul_le_mul_of_nonneg_right (gauss_radius hd hr) measureReal_nonneg

lemma still_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ R > (0:ℝ), (P.prod P).real (still h R) ≤ C*(R^2)^n := by
  let d : ℝ≥0 := ⟨h/n,by positivity⟩
  have hd : 0 < (d:ℝ) := by change 0 < h/n; positivity
  refine ⟨(2/(d:ℝ))^n,by positivity,?_⟩
  intro R hR
  have h1 (k : ℕ) : (P.prod P).real (still (k*d) R) ≤ (2/(d:ℝ)*R^2)^k := by
    induction k with
    | zero => rw [pow_zero];exact measureReal_le_one
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,pow_succ']
      exact (still_step hB (NNReal.coe_pos.mp hd) (by positivity) hR).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))
  have h2 := h1 n
  have he : (n:ℝ)*d = h := mul_div_cancel₀ h (by positivity : (n:ℝ) ≠ 0)
  rwa [he,mul_pow] at h2

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux
noncomputable section

lemma first_radius {y : ℂ} {f : Ω} {h R : ℝ} (h0 : X f 0 = 0)
    (hy : ‖y‖ < R) (he : ∃ u ∈ Icc 0 h, R ≤ ‖Z y f u‖) :
    ∃ t : ℝ, 0 < t ∧ t ≤ h ∧ ‖Z y f t‖ = R ∧ ∀ u ∈ Ico 0 t, ‖Z y f u‖ < R := by
  obtain ⟨u,hu,hu'⟩ := he
  let K := (ball (0:ℂ) R)ᶜ
  have hk : Z y f u ∈ K := by simpa [K] using hu'
  obtain ⟨hp,hk',hmin⟩ := hitTime_spec isOpen_ball.isClosed_compl
    (show ∃ v : ℝ, 0 ≤ v ∧ Z y f v ∈ K from ⟨u,hu.1,hk⟩)
  let t := hitTime K y f
  have ht : t ≤ u := le_of_not_gt fun h' => hmin u ⟨hu.1,h'⟩ hk
  have hl : R ≤ ‖Z y f t‖ := by simpa [t,K] using hk'
  have h₀ : ‖Z y f 0‖ < R := by simpa [Z,LandingAux.Y,h0] using hy
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hp ((continuous_Y y f).norm.continuousOn)
    (show R ∈ Icc ‖Z y f 0‖ ‖Z y f t‖ from ⟨h₀.le,hl⟩)
  have hm (s) (hs : s ∈ Ico 0 t) : ‖Z y f s‖ < R := by simpa [K] using hmin s hs
  have heq : v = t := le_antisymm hv.2 (le_of_not_gt fun h => (hm v ⟨hv.1,h⟩).ne hv')
  have h₁ : ‖Z y f t‖ = R := heq ▸ hv'
  exact ⟨t,lt_of_le_of_ne hp (fun h => h₀.ne (h.symm ▸ h₁)),ht.trans hu.2,h₁,hm⟩

def tracks (h : ℝ) (o : ℂ) (f : Trio) :=
  Z 0 f.1 '' Icc 0 h ∪ Z 0 f.2.1 '' Icc 0 h ∪ Z o f.2.2 '' Icc 0 h

def starts (f : Trio) := X f.1 0 = 0 ∧ X f.2.1 0 = 0 ∧ X f.2.2 0 = 0

def delays (h R : ℝ) : Set Trio :=
  (still h R ×ˢ (univ : Set (Ω × Ω))) ∪
    (univ ×ˢ still h R ×ˢ (univ : Set Ω)) ∪ (univ ×ˢ univ ×ˢ still h R)

lemma tracks_comp (h : ℝ) (o : ℂ) (f : Trio) : IsCompact (tracks h o f) :=
  ((isCompact_Icc.image (continuous_Y _ _)).union
    (isCompact_Icc.image (continuous_Y _ _))).union (isCompact_Icc.image (continuous_Y _ _))

lemma tracks_block {h a S R : ℝ} {o : ℂ} {f : Trio} (hh : 0 < h) (ha : 0 < a)
    (hs : 32*a ≤ S) (hr : 2*S ≤ R) (ho : ‖o‖ ≤ a)
    (hf : starts f) (hd : f ∉ delays h R) :
    Block (closedBall (0:ℂ) a ∪ tracks h o f) a S o f := by
  have h₁ : f.1 ∉ still h R := fun h => hd (Or.inl (Or.inl ⟨h,mem_univ _⟩))
  have h₂ : f.2.1 ∉ still h R := fun h => hd (Or.inl (Or.inr ⟨mem_univ _,h,mem_univ _⟩))
  have h₃ : f.2.2 ∉ still h R := fun h => hd (Or.inr ⟨mem_univ _,mem_univ _,h⟩)
  let J := closedBall (0:ℂ) a ∪ tracks h o f
  refine ⟨(isCompact_closedBall _ _).union (tracks_comp _ _ _),?_,
    ball_subset_closedBall.trans subset_union_left,?_,?_⟩
  · have h0 := left_mem_Icc.mpr hh.le
    have hstart {g : Ω} {y : ℂ} (hz : X g 0 = 0) :
        y ∈ Z y g '' Icc 0 h := by
      exact ⟨0,h0,by simp [Z,LandingAux.Y,hz]⟩
    have hconn (y : ℂ) (g : Ω) : IsConnected (Z y g '' Icc 0 h) :=
      (isConnected_Icc hh.le).image _ (continuous_Y _ _).continuousOn
    have hA := hstart (y := 0) hf.1
    have hB := hstart (y := 0) hf.2.1
    have hC := hstart (y := o) hf.2.2
    rw [tracks,← union_assoc,← union_assoc]
    exact IsConnected.union ⟨o,Or.inl (Or.inl (by simpa using ho)),hC⟩
      (IsConnected.union ⟨0,Or.inr hA,hB⟩
        (IsConnected.union ⟨0,mem_closedBall_self ha.le,hA⟩
          (isConnected_closedBall ha.le) (hconn _ _)) (hconn _ _)) (hconn _ _)
  · obtain ⟨t,ht,ht'⟩ := still_fail (y := 0) h₁
    exact ⟨_,Or.inr (Or.inl (Or.inl (mem_image_of_mem _ ht))),hr.trans ht'.le⟩
  intro c hc hc'
  have hp : 0 < ‖c‖ := by linarith
  have aux {y : ℂ} {g : Ω} (hy : ‖y‖ ≤ a) (hg : X g 0 = 0) (he : g ∉ still h R)
      (hi : Z y g '' Icc 0 h ⊆ tracks h o f) : pass (disk ∩ liftSet J c) c y g := by
    obtain ⟨v,hv,hv'⟩ := still_fail (y := y) he
    obtain ⟨t,ht,ht',heq,hsm⟩ := first_radius hg (show ‖y‖ < ‖c‖ by linarith)
      ⟨v,hv,by linarith⟩
    refine ⟨t,ht,by rw [norm_div,heq,div_self hp.ne'],?_⟩
    intro s hs'
    refine ⟨in_disk.mpr ?_,mem_image_of_mem _ (Or.inr (hi (mem_image_of_mem _
      (show s ∈ Icc 0 h from ⟨hs'.1,hs'.2.le.trans ht'⟩))))⟩
    rw [norm_div,div_lt_one hp]; exact hsm s hs'
  have h0 : ‖(0:ℂ)‖ ≤ a := by simpa using ha.le
  exact ⟨aux h0 hf.1 h₁ (fun _ h => Or.inl (Or.inl h)),
    aux h0 hf.2.1 h₂ (fun _ h => Or.inl (Or.inr h)),aux ho hf.2.2 h₃ subset_union_right⟩

def arrange (p : Trio × Ω) : Four := ((p.1.1,p.1.2.1),(p.1.2.2,p.2))

lemma fourth_race {h a S R : ℝ} {o y : ℂ} {f : Trio} {g : Ω}
    (hy : ‖y‖ < R) (hr : 2*S < R)
    (hg : X g 0 = 0) (hd : g ∉ still h R) (hf : arrange (f,g) ∈ packet h a R (o,y)) :
    g ∈ race (tracks h o f \ ball 0 a) (2*S) y := by
  obtain ⟨v,hv,hv'⟩ := still_fail (y := y) hd
  obtain ⟨t,ht,ht',heq,hsm⟩ := first_radius hg hy ⟨v,hv,hv'.le⟩
  refine ⟨by simp [Z,LandingAux.Y,hg],t,ht.le,hr.trans_eq heq.symm,?_⟩
  intro s hs hs'
  have h1 : a ≤ ‖Z y g s‖ := by simpa using hs'.2
  have h2 : ‖Z y g s‖ ≤ R := hs.2.eq_or_lt.elim (fun e => e.symm ▸ heq.le)
    (fun h => (hsm _ ⟨hs.1,h⟩).le)
  have h3 : s ∈ Icc 0 h := ⟨hs.1,hs.2.trans ht'⟩
  have h4 {p : ℝ → ℂ} (hp : Z y g s ∈ p '' Icc 0 h) : meet h a R p (Z y g) := by
    obtain ⟨u,hu,he⟩ := hp
    exact ⟨u,hu,s,h3,he,he.symm ▸ h1,he.symm ▸ h2⟩
  change apart h a R (X f.1) (X f.2.1) (Z o f.2.2) (Z y g) at hf
  have hu (g : Ω) : Z 0 g = X g := funext fun _ => zero_add _
  rcases hs'.1 with (h|h)|h
  · exact hf.1 (hu f.1 ▸ h4 h)
  · exact hf.2.1 (hu f.2.1 ▸ h4 h)
  exact hf.2.2 (h4 h)

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
