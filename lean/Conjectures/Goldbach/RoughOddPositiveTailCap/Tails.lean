import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions

/-! # Control of the two unbounded integration regions -/

section OEPowerPart

noncomputable section
open MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology ENNReal
namespace OTail.OC.OE

lemma lin_pow_left {b s K : ℝ} (hb : 0<b) (hs : 0<s) (hK : 0≤K) :
    (∫⁻ x in Ioc 0 b, ENNReal.ofReal (K*x^(s-1))) = ENNReal.ofReal (K*b^s/s) := by
  have hint : IntegrableOn (fun x : ℝ => K*x^(s-1)) (Ioc 0 b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<s-1))).const_mul K
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_const_mul,← intervalIntegral.integral_of_le hb.le,
      integral_rpow (Or.inl (by linarith : -1<s-1)),sub_add_cancel,Real.zero_rpow hs.ne',sub_zero]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hK (Real.rpow_nonneg hx.1.le _)

lemma lin_pow_right {b s K : ℝ} (hb : 0<b) (hs : 0<s) (hK : 0≤K) :
    (∫⁻ x in Ioi b, ENNReal.ofReal (K*x^(-s-1))) = ENNReal.ofReal (K*b^(-s)/s) := by
  have hi : IntegrableOn (fun x : ℝ => K*x^(-s-1)) (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s-1 < -1) hb).const_mul K
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s-1 < -1) hb,
      sub_add_cancel,neg_div_neg_eq]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hK (Real.rpow_nonneg (hb.trans hx).le _)

lemma neg_reflect (b : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Iic (-b), f (-x)) = ∫⁻ x in Ici b, f x := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding f (Ici b)
  have he : (fun x : ℝ => -x) ⁻¹' Ici b = Iic (-b) := by ext; simp
  rw [he] at h
  exact h

lemma neg_reflect_open (b : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo (-b) 0, f (-x)) = ∫⁻ x in Ioo 0 b, f x := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding f (Ioo 0 b)
  have he : (fun x : ℝ => -x) ⁻¹' Ioo 0 b = Ioo (-b) 0 := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he] at h
  exact h

lemma lin_pow_neg_right {b s K : ℝ} (hb : 0<b) (hs : 0<s) (hK : 0≤K) :
    (∫⁻ x in Iic (-b), ENNReal.ofReal (K*(-x)^(-s-1))) = ENNReal.ofReal (K*b^(-s)/s) := by
  rw [neg_reflect b (fun x => ENNReal.ofReal (K*x^(-s-1)))]
  rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm : Ici b =ᵐ[volume] Ioi b)]
  exact lin_pow_right hb hs hK

lemma lin_pow_neg_left {b s K : ℝ} (hb : 0<b) (hs : 0<s) (hK : 0≤K) :
    (∫⁻ x in Ioo (-b) 0, ENNReal.ofReal (K*(-x)^(s-1))) = ENNReal.ofReal (K*b^s/s) := by
  rw [neg_reflect_open b (fun x => ENNReal.ofReal (K*x^(s-1)))]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo 0 b =ᵐ[volume] Ioc 0 b)]
  exact lin_pow_left hb hs hK

lemma ord_step_pos (c : ℕ) (ps : List ℕ) {B K : ℝ} (hK : 0≤K)
    (hs : 0<B+(c:ℝ)/16)
    (hprev : ∀ x : ℝ, 0<x → ord false ps x ≤ ENNReal.ofReal (K*x^B))
    (b : ℝ) (hb : 0<b) :
    ord false (c::ps) b ≤ ENNReal.ofReal (K*b^(B+(c:ℝ)/16)/(B+(c:ℝ)/16)) := by
  rw [ord]
  let g := fun x : ℝ => ENNReal.ofReal (K*x^(B+(c:ℝ)/16-1))
  calc
    _ ≤ ∫⁻ x in Iic b, (Ioi (0:ℝ)).indicator g x := by
      apply lintegral_mono
      intro x
      by_cases hx : 0<x
      · rw [Set.indicator_of_mem hx]
        have hF : F false c x ≤ x^((c:ℝ)/16-1) := by
          simp only [F,Bool.false_eq_true,ite_false,ite_eq_left hx]
          exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))
        calc
          _ ≤ ENNReal.ofReal (x^((c:ℝ)/16-1))*ENNReal.ofReal (K*x^B) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hF) (hprev x hx)
          _ = g x := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            unfold g
            congr 1
            rw [mul_left_comm,← Real.rpow_add hx]
            congr 2
            ring
      · rw [Set.indicator_of_notMem hx]
        simp [F,hx]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
      have he : Ioi (0:ℝ) ∩ Iic b = Ioc 0 b := rfl
      rw [he]
      exact lin_pow_left hb hs hK

lemma ord_step_neg (c : ℕ) (ps : List ℕ) {B K : ℝ} (hK : 0≤K)
    (hs : 0<B+(c:ℝ)/16)
    (hprev : ∀ x : ℝ, 0<x → ord true ps (-x) ≤ ENNReal.ofReal (K*x^(-B)))
    (b : ℝ) (hb : 0<b) :
    ord true (c::ps) (-b) ≤ ENNReal.ofReal (4*K*b^(-(B+(c:ℝ)/16))/(B+(c:ℝ)/16)) := by
  rw [ord]
  calc
    _ ≤ ∫⁻ x in Iic (-b), ENNReal.ofReal (4*K*(-x)^(-(B+(c:ℝ)/16)-1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      have hx0 : x<0 := lt_of_le_of_lt hx (neg_neg_of_pos hb)
      have hp : 0< -x := neg_pos.mpr hx0
      have hf : F true c x ≤ 4*(-x)^(-((c:ℝ)/16)-1) := by
        simp only [F,ite_true,ite_eq_left hx0]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sin_sq_le_one (-x)] :
          4*sin (-x)^2≤4) (by positivity)
      have ho := hprev (-x) hp
      rw [neg_neg] at ho
      calc
        _ ≤ ENNReal.ofReal (4*(-x)^(-((c:ℝ)/16)-1))*ENNReal.ofReal (K*(-x)^(-B)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hf) ho
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show 4*(-x)^(-((c:ℝ)/16)-1)*(K*(-x)^(-B)) =
            4*K*((-x)^(-((c:ℝ)/16)-1)*(-x)^(-B)) by ring,← Real.rpow_add hp]
          congr 2
          ring
    _ = _ := lin_pow_neg_right hb hs (by positivity)

end OTail.OC.OE
end

end OEPowerPart

section OECeilPart

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology ENNReal
namespace OTail.OC.OE

lemma scale_pos : 0 < (scale:ℝ) := by norm_num [scale]
lemma T_pos : 0 < (T:ℝ) := by norm_num [T]

lemma num_nn (v : ℕ) : 0≤num v := by unfold num; exact div_nonneg (Nat.cast_nonneg _) scale_pos.le
lemma num_scale : num scale = 1 := by unfold num; exact div_self scale_pos.ne'

lemma num_add (a b : ℕ) : num (a+b)=num a+num b := by
  unfold num
  push_cast
  ring

lemma ceil_num (a b : ℕ) (hb : 0<b) : ((a:ℝ)/b)/scale ≤ num (1+a/b) := by
  have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hr : (a:ℝ)/(b:ℝ) ≤ ((1+a/b:ℕ):ℝ) := by
    rw [div_le_iff₀ hb']
    exact_mod_cast (show a ≤ (1+a/b)*b by simpa [Nat.succ_eq_add_one,add_comm] using h.le)
  exact div_le_div_of_nonneg_right hr scale_pos.le

def ratio (t : ℕ) : ℝ := (t:ℝ)/(T:ℝ)

lemma ratio_pos {t : ℕ} (ht : 0<t) : 0<ratio t := div_pos (by exact_mod_cast ht) T_pos

lemma node_ratio (a : Node) : a.val=(ratio a.t)^16 := by
  unfold Node.val Node.x D ratio
  push_cast
  rw [div_pow]

lemma node_pos {a : Node} (ha : 0<a.t) : 0<a.val := by
  rw [node_ratio]
  exact pow_pos (ratio_pos ha) _

lemma node_rpow {a : Node} (ha : 0<a.t) (n : ℕ) :
    a.val^((n:ℝ)/16)=(ratio a.t)^n := by
  rw [node_ratio,← Real.rpow_natCast_mul (ratio_pos ha).le]
  norm_num only [Nat.cast_ofNat]
  rw [show (16:ℝ)*((n:ℝ)/16)=n by ring,Real.rpow_natCast]

lemma node_rpow_neg {a : Node} (ha : 0<a.t) (n : ℕ) :
    a.val^(-((n:ℝ)/16))=((ratio a.t)^n)⁻¹ := by
  rw [Real.rpow_neg (node_pos ha).le,node_rpow ha]

lemma ceil_pos {t n c v : ℕ} (ht : 0<t) (hc : 0<n+c) :
    num v*16*(ratio t)^c/((n+c:ℕ):ℝ) ≤ num (1+v*16*t^c/(T^c*(n+c))) := by
  have hb : 0<T^c*(n+c) := Nat.mul_pos (pow_pos (by norm_num [T]) _) hc
  apply le_trans _ (ceil_num (v*16*t^c) _ hb)
  unfold num ratio
  push_cast
  rw [div_pow]
  field_simp [scale_pos.ne',T_pos.ne',show (n:ℝ)+(c:ℝ)≠0 by exact_mod_cast hc.ne']
  ring_nf
  exact le_rfl

lemma ceil_neg {t n c v : ℕ} (ht : 0<t) (hc : 0<n+c) :
    num v*64/((ratio t)^c*((n+c:ℕ):ℝ)) ≤ num (1+v*64*T^c/(t^c*(n+c))) := by
  have hb : 0<t^c*(n+c) := Nat.mul_pos (pow_pos ht _) hc
  apply le_trans _ (ceil_num (v*64*T^c) _ hb)
  unfold num ratio
  push_cast
  rw [div_pow]
  field_simp [scale_pos.ne',T_pos.ne',show (t:ℝ)≠0 by exact_mod_cast ht.ne',
    show (n:ℝ)+(c:ℝ)≠0 by exact_mod_cast hc.ne']
  ring_nf
  exact le_rfl

end OTail.OC.OE
end

end OECeilPart

section OEStartPart

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology ENNReal
namespace OTail.OC.OE

def PEnv (t n v : ℕ) (ps : List ℕ) : Prop :=
  ∀ b : ℝ, 0<b → ord false ps b ≤ ENNReal.ofReal (num v/(ratio t)^n*b^((n:ℝ)/16))

def NEnv (t n v : ℕ) (ps : List ℕ) : Prop :=
  ∀ b : ℝ, 0<b → ord true ps (-b) ≤ ENNReal.ofReal (num v*(ratio t)^n*b^(-((n:ℝ)/16)))

lemma P_step {t n c v : ℕ} {ps : List ℕ} (ht : 0<t) (hn : 0<n+c) (he : PEnv t n v ps) :
    PEnv t (n+c) (1+v*16*t^c/(T^c*(n+c))) (c::ps) := by
  let r := ratio t
  have hr : 0<r := ratio_pos ht
  have hn' : 0<((n+c:ℕ):ℝ) := by exact_mod_cast hn
  have hs : 0<(n:ℝ)/16+(c:ℝ)/16 := by push_cast at hn'; linarith
  intro b hb
  have h := ord_step_pos c ps (K := num v/r^n) (B := (n:ℝ)/16)
    (div_nonneg (num_nn v) (by positivity)) hs he b hb
  have hb' : (n:ℝ)/16+(c:ℝ)/16=((n+c:ℕ):ℝ)/16 := by push_cast; ring
  rw [hb'] at h
  apply h.trans
  unfold r at *
  calc
    _ = ENNReal.ofReal ((num v*16*(ratio t)^c/((n+c:ℕ):ℝ))/((ratio t)^(n+c))*b^(((n+c:ℕ):ℝ)/16)) := by
      congr 1
      rw [pow_add]
      field_simp [hn'.ne',show ratio t ≠ 0 from (ratio_pos ht).ne']
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right (ceil_pos ht hn) (by positivity)

lemma N_step {t n c v : ℕ} {ps : List ℕ} (ht : 0<t) (hn : 0<n+c) (he : NEnv t n v ps) :
    NEnv t (n+c) (1+v*64*T^c/(t^c*(n+c))) (c::ps) := by
  let r := ratio t
  have hr : 0<r := ratio_pos ht
  have hn' : 0<((n+c:ℕ):ℝ) := by exact_mod_cast hn
  have hs : 0<(n:ℝ)/16+(c:ℝ)/16 := by push_cast at hn'; linarith
  intro b hb
  have h := ord_step_neg c ps (K := num v*r^n) (B := (n:ℝ)/16)
    (mul_nonneg (num_nn v) (by positivity)) hs he b hb
  have hb' : (n:ℝ)/16+(c:ℝ)/16=((n+c:ℕ):ℝ)/16 := by push_cast; ring
  rw [hb'] at h
  apply h.trans
  unfold r at *
  calc
    _ = ENNReal.ofReal ((num v*64/((ratio t)^c*((n+c:ℕ):ℝ)))*((ratio t)^(n+c))*b^(-(((n+c:ℕ):ℝ)/16))) := by
      congr 1
      rw [pow_add]
      field_simp [hn'.ne',show ratio t ≠ 0 from (ratio_pos ht).ne']
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (ceil_neg ht hn) (by positivity)

lemma P_here {a : Node} {n v : ℕ} {ps : List ℕ} (ha : 0<a.t) (he : PEnv a.t n v ps) :
    ord false ps (a.cut false) ≤ ENNReal.ofReal (num v) := by
  have h := he a.val (node_pos ha)
  rw [node_rpow ha n,div_mul_cancel₀ _ (pow_ne_zero _ (ratio_pos ha).ne')] at h
  simpa [Node.cut] using h

lemma N_here {a : Node} {n v : ℕ} {ps : List ℕ} (ha : 0<a.t) (he : NEnv a.t n v ps) :
    ord true ps (a.cut true) ≤ ENNReal.ofReal (num v) := by
  have h := he a.val (node_pos ha)
  rw [node_rpow_neg ha n,mul_inv_cancel_right₀ (pow_ne_zero _ (ratio_pos ha).ne')] at h
  simpa [Node.cut] using h

lemma P_go (a : Node) (ha : 0<a.t) (cs : List ℕ) (n v : ℕ) (ps : List ℕ)
    (hn : cs=[] ∨ 0<n+cs.headD 0) (he : PEnv a.t n v ps) :
    Bounds false (a.cut false) ps cs (initial false a.t cs n v) := by
  induction cs generalizing n v ps with
  | nil => simp [Bounds,initial]
  | cons c cs ih =>
    have hn' : 0<n+c := by simpa using hn
    let z := 1+v*16*a.t^c/(T^c*(n+c))
    have he' : PEnv a.t (n+c) z (c::ps) := P_step ha hn' he
    change ord false (c::ps) (a.cut false) ≤ ENNReal.ofReal (num z) ∧
      Bounds false (a.cut false) (c::ps) cs (initial false a.t cs (n+c) z)
    exact ⟨P_here ha he',ih (n+c) z (c::ps) (Or.inr (by omega)) he'⟩

lemma N_go (a : Node) (ha : 0<a.t) (cs : List ℕ) (n v : ℕ) (ps : List ℕ)
    (hn : cs=[] ∨ 0<n+cs.headD 0) (he : NEnv a.t n v ps) :
    Bounds true (a.cut true) ps cs (initial true a.t cs n v) := by
  induction cs generalizing n v ps with
  | nil => simp [Bounds,initial]
  | cons c cs ih =>
    have hn' : 0<n+c := by simpa using hn
    let z := 1+v*64*T^c/(a.t^c*(n+c))
    have he' : NEnv a.t (n+c) z (c::ps) := N_step ha hn' he
    change ord true (c::ps) (a.cut true) ≤ ENNReal.ofReal (num z) ∧
      Bounds true (a.cut true) (c::ps) cs (initial true a.t cs (n+c) z)
    exact ⟨N_here ha he',ih (n+c) z (c::ps) (Or.inr (by omega)) he'⟩

end OTail.OC.OE

namespace OTail.OC

theorem start_bound (q : Bool) (k : ℕ) (a : Node) (_hk : 8≤k) (ha : 0<a.t) :
    Bounds q (a.cut q) [] (powers q k) (initial q a.t (powers q k) 0 scale) := by
  cases q
  · apply OE.P_go a ha
    · right
      simp [powers,ranks]
    · intro b hb
      simp [ord,OE.num_scale]
  · apply OE.N_go a ha
    · right
      simp [powers,ranks,List.reverse_append]
    · intro b hb
      simp [ord,OE.num_scale]

end OTail.OC
end

end OEStartPart

section OETailMassPart

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology ENNReal
namespace OTail.OC.OE

lemma exp_tail_integrable : IntegrableOn (fun x : ℝ => x*exp (-x)) (Ioi 18) := by
  have h : IntegrableOn (fun x : ℝ => x*exp (-x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_rpow (p:=1) (s:=1) (by norm_num) (by norm_num))
  exact h.mono_set (Ioi_subset_Ioi (by norm_num))

lemma exp_tail_integral : (∫ x : ℝ in Ioi 18, x*exp (-x)) = 19*exp (-18) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -(1+t)*exp (-t)) (x*exp (-x)) x := by
    convert (((hasDerivAt_id x).const_add 1).neg.mul ((hasDerivAt_id x).neg.exp)) using 1
    · funext t
      simp [Pi.mul_apply,Pi.neg_apply]
    · simp [Pi.neg_apply]
      ring
  have ht1 : Tendsto (fun x : ℝ => x*exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have ht0 : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have ht : Tendsto (fun x : ℝ => -(1+x)*exp (-x)) atTop (𝓝 0) := by
    have he : (fun x : ℝ => -(1+x)*exp (-x)) = fun x => -(exp (-x)+x*exp (-x)) := by funext x; ring
    rw [he]
    simpa using (ht0.add ht1).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) exp_tail_integrable ht]
  ring

lemma exp_tail_numeric : 19*exp (-18)≤(19:ℝ)/65000000 := by
  have h : (65000000:ℝ)≤exp 18 := by
    rw [show (18:ℝ)=(18:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (65000000:ℝ)≤(2.718:ℝ)^18).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 18)
  rw [Real.exp_neg,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h) (by norm_num)

lemma tail_pos {a : Node} (ha : 18≤a.val) {c : ℕ} (hc : c≤21) :
    (∫⁻ x in Ioi (a.cut false), ENNReal.ofReal (F false c x)) ≤ ENNReal.ofReal ((19:ℝ)/65000000) := by
  change (∫⁻ x in Ioi a.val, ENNReal.ofReal (F false c x)) ≤ _
  calc
    _ ≤ ∫⁻ x in Ioi (18:ℝ), ENNReal.ofReal (F false c x) :=
      lintegral_mono_set (Ioi_subset_Ioi ha)
    _ ≤ ∫⁻ x : ℝ in Ioi 18, ENNReal.ofReal (x*exp (-x)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0<x := by linarith [show 18<x from hx]
      have hx1 : 1≤x := by linarith [show 18<x from hx]
      apply ENNReal.ofReal_le_ofReal
      simp only [F,Bool.false_eq_true,ite_false,ite_eq_left hx0]
      rw [mul_comm x]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have hcr : (c:ℝ)≤21 := by exact_mod_cast hc
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (c:ℝ)/16-1≤1 by linarith)
    _ = ENNReal.ofReal (19*exp (-18)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal exp_tail_integrable]
      · rw [exp_tail_integral]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact mul_nonneg (by linarith [show 18<x from hx]) (exp_pos _).le
    _ ≤ _ := ENNReal.ofReal_le_ofReal exp_tail_numeric

lemma tail_neg {a : Node} (ha : 0<a.t) {c : ℕ} (hc : c≤21) :
    (∫⁻ x in Ioi (a.cut true), ENNReal.ofReal (F true c x)) ≤
      ENNReal.ofReal (4*a.val^(2-(c:ℝ)/16)/(2-(c:ℝ)/16)) := by
  have hcr : (c:ℝ)≤21 := by exact_mod_cast hc
  have hs : 0<2-(c:ℝ)/16 := by linarith
  let f := fun x : ℝ => ENNReal.ofReal (4*(-x)^(2-(c:ℝ)/16-1))
  change (∫⁻ x in Ioi (-a.val), ENNReal.ofReal (F true c x)) ≤ _
  calc
    _ ≤ ∫⁻ x in Ioi (-a.val), (Iio (0:ℝ)).indicator f x := by
      apply lintegral_mono
      intro x
      by_cases hx : x<0
      · rw [Set.indicator_of_mem hx]
        have hp : 0< -x := neg_pos.mpr hx
        apply ENNReal.ofReal_le_ofReal
        simp only [F,ite_true,ite_eq_left hx]
        calc
          _ ≤ 4*(-x)^2*(-x)^(-((c:ℝ)/16)-1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sin_sq_le_sq) (by norm_num)) (by positivity)
          _ = _ := by
            rw [mul_assoc,show (-x)^2=(-x)^(2:ℝ) by norm_cast,← Real.rpow_add hp]
            congr 1
            ring
      · rw [Set.indicator_of_notMem hx]
        simp [F,hx]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
      have he : Iio (0:ℝ) ∩ Ioi (-a.val) = Ioo (-a.val) 0 := by ext; simp [and_comm]
      rw [he]
      exact lin_pow_neg_left (node_pos ha) hs (by norm_num)

lemma end_pos_ceil (v : ℕ) :
    num v*((19:ℝ)/65000000) ≤ num (1+v*19/65000000) := by
  apply le_trans _ (ceil_num (v*19) 65000000 (by decide))
  unfold num
  push_cast
  ring_nf
  exact le_rfl

lemma end_neg_ceil {a : Node} (ha : 0<a.t) {c : ℕ} (hc : c≤21) (v : ℕ) :
    num v*(4*a.val^(2-(c:ℝ)/16)/(2-(c:ℝ)/16)) ≤
      num (1+v*64*a.t^(32-c)/((32-c)*T^(32-c))) := by
  have hc' : 0<32-c := by omega
  have he : 2-(c:ℝ)/16=(((32-c:ℕ):ℝ)/16) := by
    rw [Nat.cast_sub (by omega : c≤32)]
    push_cast
    ring
  rw [he,node_rpow ha]
  apply le_trans _ (ceil_num (v*64*a.t^(32-c)) _ (Nat.mul_pos hc' (pow_pos (by norm_num [T]) _)))
  unfold num ratio
  push_cast
  rw [div_pow]
  have hcc : (((32-c:ℕ):ℝ))≠0 := Nat.cast_ne_zero.mpr hc'.ne'
  field_simp [hcc,scale_pos.ne',T_pos.ne']
  ring_nf
  exact le_rfl

end OTail.OC.OE
end

end OETailMassPart

section OEEndPart

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology ENNReal
namespace OTail.OC.OE

lemma global_step (q : Bool) (c : ℕ) (ps : List ℕ) (cut : ℝ) (x v z : ℕ) {M : ℝ}
    (hlocal : ord q (c::ps) cut ≤ ENNReal.ofReal (num x))
    (hglobal : ∀ b : ℝ, ord q ps b ≤ ENNReal.ofReal (num v))
    (hm : (∫⁻ t in Ioi cut, ENNReal.ofReal (F q c t)) ≤ ENNReal.ofReal M)
    (hc : 0≤M) (hceil : num v*M ≤ num z) :
    ∀ b : ℝ, ord q (c::ps) b ≤ ENNReal.ofReal (num (x+z)) := by
  intro b
  let f := fun t : ℝ => ENNReal.ofReal (F q c t)*ord q ps t
  have hloc : (∫⁻ t in Iic cut, f t) ≤ ENNReal.ofReal (num x) := hlocal
  have htail : (∫⁻ t in Ioi cut, f t) ≤ ENNReal.ofReal (num z) := by
    calc
      _ ≤ ∫⁻ t in Ioi cut, ENNReal.ofReal (F q c t)*ENNReal.ofReal (num v) :=
        lintegral_mono fun t => mul_le_mul' le_rfl (hglobal t)
      _ = (∫⁻ t in Ioi cut, ENNReal.ofReal (F q c t))*ENNReal.ofReal (num v) := by
        have hf : Measurable (fun t : ℝ => ENNReal.ofReal (F q c t)) :=
          ENNReal.measurable_ofReal.comp (Fmeas q c)
        exact lintegral_mul_const _ hf
      _ ≤ ENNReal.ofReal M*ENNReal.ofReal (num v) := mul_le_mul' hm le_rfl
      _ = ENNReal.ofReal (num v*M) := by rw [← ENNReal.ofReal_mul hc,mul_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hceil
  change (∫⁻ t in Iic b, f t) ≤ _
  calc
    _ ≤ ∫⁻ t, f t := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ:=volume) (f:=f) (s:=Iic b) (t:=Set.univ) (subset_univ _))
    _ = (∫⁻ t in Iic cut, f t)+(∫⁻ t in Ioi cut, f t) := by
      rw [← lintegral_add_compl (μ:=volume) (s:=Iic cut) f measurableSet_Iic,Set.compl_Iic]
    _ ≤ ENNReal.ofReal (num x)+ENNReal.ofReal (num z) := add_le_add hloc htail
    _ = _ := by rw [num_add,ENNReal.ofReal_add (num_nn x) (num_nn z)]

def extra (q : Bool) (a : Node) (c v : ℕ) : ℕ :=
  1+ if q then v*64*a.t^(32-c)/((32-c)*T^(32-c)) else v*19/65000000

lemma end_step (q : Bool) (a : Node) (c : ℕ) (ps : List ℕ) (x v : ℕ)
    (ha : 0<a.t) (hR : q=false → 18≤a.val) (hc : c≤21)
    (hlocal : ord q (c::ps) (a.cut q) ≤ ENNReal.ofReal (num x))
    (hglobal : ∀ b : ℝ, ord q ps b ≤ ENNReal.ofReal (num v)) :
    ∀ b : ℝ, ord q (c::ps) b ≤ ENNReal.ofReal (num (x+extra q a c v)) := by
  cases q
  · exact global_step false c ps (a.cut false) x v _ hlocal hglobal
      (tail_pos (hR rfl) hc) (by norm_num) (end_pos_ceil v)
  · exact global_step true c ps (a.cut true) x v _ hlocal hglobal
      (tail_neg ha hc) (by
        have hcr : (c:ℝ)≤21 := by exact_mod_cast hc
        have hs : 0<2-(c:ℝ)/16 := by linarith
        have hv := node_pos ha
        positivity) (end_neg_ceil ha hc v)

lemma end_go (q : Bool) (a : Node) (ha : 0<a.t) (hR : q=false → 18≤a.val)
    (cs xs ps : List ℕ) (v : ℕ) (hcs : ∀ c ∈ cs, c≤21)
    (hlocal : Bounds q (a.cut q) ps cs xs)
    (hglobal : ∀ b : ℝ, ord q ps b ≤ ENNReal.ofReal (num v)) :
    ∀ b : ℝ, ord q (cs.reverse++ps) b ≤ ENNReal.ofReal (num (lastVal q a.t cs xs v)) := by
  induction cs generalizing xs ps v with
  | nil =>
    intro b
    simpa [lastVal] using hglobal b
  | cons c cs ih =>
    cases xs with
    | nil => exact False.elim hlocal
    | cons x xs =>
      have hc := hcs c (by simp)
      have hloc : ord q (c::ps) (a.cut q) ≤ ENNReal.ofReal (num x) ∧
          Bounds q (a.cut q) (c::ps) cs xs := hlocal
      have hg := end_step q a c ps x v ha hR hc hloc.1 hglobal
      have hh := ih xs (c::ps) (x+extra q a c v)
        (fun d hd => hcs d (by simp [hd])) hloc.2 hg
      intro b
      simpa [List.reverse_cons,List.append_assoc,lastVal,extra,add_assoc] using hh b

lemma powers_le (q : Bool) (k c : ℕ) (hc : c ∈ powers q k) : c≤21 := by
  have hr : c∈ranks k := by cases q <;> simpa [powers] using hc
  simp [ranks,List.mem_append,List.mem_replicate] at hr
  omega

end OTail.OC.OE

namespace OTail.OC

theorem end_bound (q : Bool) (k : ℕ) (a : Node) (xs : List ℕ) (_hk : 8≤k) (ha : 0<a.t)
    (hR : q=false → 18≤a.val) (hx : Bounds q (a.cut q) [] (powers q k) xs) :
    Cert q k (num (lastVal q a.t (powers q k) xs scale)) := by
  refine ⟨OE.num_nn _,?_⟩
  intro b
  have h := OE.end_go q a ha hR (powers q k) xs [] scale
    (fun c hc => OE.powers_le q k c hc) hx (fun b => by simp [ord,OE.num_scale])
  simpa using h b

end OTail.OC
end

end OEEndPart
