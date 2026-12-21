import Mathlib
import Conjectures.TriangleLogSaving.By25.Recovery

namespace PairScale
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

/- Relative prime separation and its chordal counterpart. -/
def turn (X : ℕ) (p : Point) := loc X p.2 - loc X p.1
def rad (X : ℕ) (p : Point) := chord (scale X) (turn X p)
def lengthP (X : ℕ) (p : Point) := deltaP X p / lg X
def frame (u : ℝ) (X : ℕ) := edges (scope u X)
def inner (u : ℝ) (X : ℕ) (t : ℝ) := (frame u X).filter fun p => rad X p ≤ t

lemma frame_def {u : ℝ} {X : ℕ} {p : Point} :
    p ∈ frame u X ↔ p.1 ∈ scope u X ∧ p.2 ∈ scope u X ∧ p.1 < p.2 := by
  simp [frame,edges,and_assoc]

lemma frame_sub (u : ℝ) (X : ℕ) : frame u X ⊆ universeX X := by
  intro p hp
  obtain ⟨hp,hq,hl⟩ := frame_def.mp hp
  exact universe_def.mpr ⟨(scope_def.mp hp).1,(scope_def.mp hq).1,hl⟩

lemma scaled_def {X : ℕ} {t : ℝ} {p : Point} (hx : 1 < X) :
    p ∈ scaled X t ↔ p ∈ universeX X ∧ lengthP X p ≤ t := by
  rw [scaled,inside,mem_filter,lengthP,div_le_iff₀ (lg_pos hx)]

lemma turn_pos {X : ℕ} {p : Point} (hx : 1 < X) (hp : p ∈ universeX X) :
    0 < turn X p := by
  obtain ⟨h₁,h₂,h₃⟩ := prime_def hp
  rw [turn,sub_pos,← exp_lt_exp,loc_exp (by omega) h₁.pos,loc_exp (by omega) h₂.pos]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h₃) (by positivity)

lemma length_turn {X : ℕ} {p : Point} (hx : 1 < X) (hp : p ∈ universeX X) :
    lengthP X p = scale X*(exp (turn X p)-1) := by
  obtain ⟨h₁,h₂,h₃⟩ := prime_def hp
  have h : 0 < (p.1:ℝ) := by exact_mod_cast h₁.pos
  have hl := lg_pos hx
  rw [lengthP,deltaP,base,exp_neg,distP_eq hp,turn,exp_sub,
    loc_exp (by omega) h₁.pos,loc_exp (by omega) h₂.pos,scale]
  field_simp
  <;> ring

lemma turn_le {X : ℕ} {p : Point} (hx : 1 < X) (hp : p ∈ universeX X) :
    scale X * turn X p ≤ lengthP X p ∧
    lengthP X p ≤ scale X * turn X p * exp (turn X p) := by
  rw [length_turn hx hp,mul_assoc]
  have hh := (exp_secant 0 (turn X p)).2
  rw [exp_zero,sub_zero,mul_comm] at hh
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (turn X p)]) (scale_pos hx).le,
    mul_le_mul_of_nonneg_left hh (scale_pos hx).le⟩

lemma rad_le {X : ℕ} {p : Point} (hx : 1 < X) (hp : p ∈ universeX X) :
    rad X p ≤ lengthP X p := by
  have ht := turn_pos hx hp
  rw [rad,chord]
  refine le_trans ?_ (turn_le hx hp).1
  linarith [mul_le_mul_of_nonneg_left (sin_le (half_pos ht).le) (scale_pos hx).le]

set_option maxHeartbeats 1000000 in
lemma rad_lower {X : ℕ} {p : Point} {u : ℝ} (hx : 1 < X) (hp : p ∈ frame u X) :
    0 < rad X p ∧ scale X * turn X p ≤ 2*rad X p ∧ lengthP X p ≤ 8*rad X p := by
  have hu := frame_sub _ _ hp
  have ht := turn_pos hx hu
  have hb : turn X p ≤ 2*b := by
    obtain ⟨hp,hq,_⟩ := frame_def.mp hp
    unfold turn
    linarith [(scope_def.mp hp).2.1,(scope_def.mp hq).2.2]
  have hl : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  have hh := (mul_le_mul_of_nonneg_right hl (half_pos ht).le).trans
    (mul_le_sin (half_pos ht).le (by linarith [blt,pi_gt_three]))
  have hs := scale_pos hx
  have hm : scale X * turn X p ≤ 2*rad X p := by
    unfold rad chord
    linarith [mul_le_mul_of_nonneg_left hh hs.le]
  refine ⟨by linarith [mul_pos hs ht],hm,?_⟩
  have he : exp (turn X p) ≤ 4 := by
    refine (exp_le_exp.mpr hb).trans ?_
    rw [two_mul,exp_add,b,exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  exact (turn_le hx hu).2.trans ((mul_le_mul_of_nonneg_left he (mul_pos hs ht).le).trans
    (by linarith))

set_option maxHeartbeats 1000000 in
lemma inner_sub {t T : ℝ} (ht : 0 < t) (hT : t < T) (u : ℝ) :
    ∀ᶠ X in atTop, inner u X t ⊆ scaled X T := by
  have hc : ∀ᶠ x : ℝ in 𝓝 0, t*exp x < T*sinc (x/2) := by
    have h₁ : Continuous (fun x : ℝ => t * exp x) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => T * sinc (x/2)) :=
      continuous_const.mul (continuous_sinc.comp (continuous_id.div_const _))
    exact (h₁.tendsto 0).eventually_lt (h₂.tendsto 0) (by simpa using hT)
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp hc
  filter_upwards [eventually_gt_atTop 1,scale_top.eventually_gt_atTop (2*t/d)] with X hx hs
  intro p hp
  obtain ⟨hp,hr⟩ := mem_filter.mp hp
  obtain ⟨hD,hL,_⟩ := rad_lower hx hp
  have hu := frame_sub u X hp
  have hv := turn_pos hx hu
  have hl : turn X p < d := by
    apply lt_of_mul_lt_mul_left _ (scale_pos hx).le
    linarith [(div_lt_iff₀ hd).mp hs]
  have h := he (y:=turn X p) (by rw [Real.dist_eq,sub_zero,abs_of_pos hv]; exact hl)
  have e : scale X * turn X p * sinc (turn X p/2) = rad X p := by
    rw [sinc_of_ne_zero (half_pos hv).ne',rad,chord]
    field_simp
  have hz := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (exp_pos _).le) h
  rw [← e] at hz
  have hpos : 0 < sinc (turn X p/2) :=
    pos_of_mul_pos_right (hD.trans_eq e.symm) (mul_pos (scale_pos hx) hv).le
  refine (scaled_def hx).mpr ⟨hu,(turn_le hx hu).2.trans ?_⟩
  refine le_of_mul_le_mul_right ?_ hpos
  rw [mul_right_comm]
  exact hz.le

def productW (u : ℝ) (X : ℕ) (p : Point) := ampX u X p.1 * ampX u X p.2
def charge (u : ℝ) (X : ℕ) (p : Point) := productW u X p / scale X
def obsCDF (u : ℝ) (X : ℕ) (t : ℝ) := ∑ p ∈ inner u X t, charge u X p
def linCDF (u : ℝ) (X : ℕ) (t : ℝ) := ∑ p ∈ scaled X t, charge u X p

lemma amp_cut {u : ℝ} {X p : ℕ} (hp : p ∈ pool X) (hn : p ∉ scope u X) :
    ampX u X p = 0 := by
  rw [ampX,amp,gout,mul_zero]
  apply le_of_not_gt
  intro he
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  exact hn (scope_def.mpr ⟨hp,by linarith,by linarith⟩)

lemma product_cut {u : ℝ} {X : ℕ} {p : Point} (hp : p ∈ universeX X)
    (hn : p ∉ frame u X) : productW u X p = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := universe_def.mp hp
  unfold productW
  by_cases hi : p.1 ∈ scope u X
  · rw [amp_cut h₂ (fun h => hn (frame_def.mpr ⟨hi,h,h₃⟩)),mul_zero]
  · rw [amp_cut h₁ hi,zero_mul]

lemma charge_nn (u : ℝ) : ∀ᶠ X in atTop, ∀ p ∈ universeX X, 0 ≤ charge u X p := by
  filter_upwards [amp_nn u,scale_top.eventually_gt_atTop 0] with X ha hx p hp
  by_cases h : p ∈ frame u X
  · obtain ⟨h₁,h₂,_⟩ := frame_def.mp h
    exact div_nonneg (mul_nonneg (ha _ h₁) (ha _ h₂)) hx.le
  · rw [charge,product_cut hp h,zero_div]

lemma lin_lower (u : ℝ) (t : ℝ) : ∀ᶠ X in atTop, linCDF u X t ≤ obsCDF u X t := by
  filter_upwards [charge_nn u,eventually_gt_atTop 1] with X hw hx
  let S := scaled X t ∩ frame u X
  have he : (∑ p ∈ S, charge u X p) = linCDF u X t := by
    refine sum_subset inter_subset_left ?_
    intro p hp hn
    rw [charge,product_cut (mem_filter.mp hp).1 (fun hf => hn (mem_inter.mpr ⟨hp,hf⟩)),zero_div]
  rw [← he]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p h _ => hw _ (frame_sub _ _ (mem_filter.mp h).1))
  intro p hp
  obtain ⟨hp,hm⟩ := mem_inter.mp hp
  exact mem_filter.mpr ⟨hm,(rad_le hx (frame_sub _ _ hm)).trans ((scaled_def hx).mp hp).2⟩

lemma lin_upper (u : ℝ) {t T : ℝ} (ht : 0 < t) (hT : t < T) :
    ∀ᶠ X in atTop, obsCDF u X t ≤ linCDF u X T := by
  filter_upwards [charge_nn u,inner_sub ht hT u] with X hw hs
  exact sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => hw _ (mem_filter.mp hp).1)

lemma observed_id (u : ℝ) (X : ℕ) (f : ℝ → ℝ) :
    observed u X f = ∑ p ∈ frame u X, charge u X p * f (rad X p) := by
  rw [observed,off,sum_div]
  exact sum_congr rfl fun p _ => by
    rw [charge,productW,rad,turn,angle,angle,sub_sub_sub_cancel_right,div_mul_eq_mul_div]

lemma obs_nn (u : ℝ) : ∀ᶠ X in atTop, ∀ t, 0 ≤ obsCDF u X t := by
  filter_upwards [charge_nn u] with X hn t
  exact sum_nonneg fun _ hp => hn _ (frame_sub _ _ (mem_filter.mp hp).1)

set_option maxHeartbeats 1000000 in
lemma amp_bound (u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ p ∈ frame u X, productW u X p ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((amp_cts u).continuousOn (s:=Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (u-b) (u+b)))
  refine ⟨|C| * |C|,by positivity,?_⟩
  filter_upwards [lg_top.eventually_ge_atTop 1] with X hx p hp
  have ha (i) (hi : i ∈ scope u X) : |ampX u X i| ≤ |C| := by
    obtain ⟨_,h₁,h₂⟩ := scope_def.mp hi
    rw [← Real.norm_eq_abs]
    exact (hC ((lg X)⁻¹,loc X i) ⟨⟨inv_nonneg.mpr (zero_le_one.trans hx),
      inv_le_one_of_one_le₀ hx⟩,h₁.le,h₂⟩).trans (le_abs_self _)
  obtain ⟨h₁,h₂,_⟩ := frame_def.mp hp
  exact (le_abs_self (productW u X p)).trans (by
    rw [productW,abs_mul]
    exact mul_le_mul (ha _ h₁) (ha _ h₂) (abs_nonneg _) (abs_nonneg _))

set_option maxHeartbeats 1000000 in
lemma observed_linear (u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ t, 0 < t → obsCDF u X t ≤ C*t := by
  obtain ⟨C,hC,hm⟩ := amp_bound u
  have hc := bound_pos
  refine ⟨C*boundC*exp (u+b)*exp (u+b)*8,by positivity,?_⟩
  filter_upwards [box _ (exp_pos (u+b)),hm,eventually_gt_atTop 1] with X hb hn hx t ht
  have hp := scale_pos hx
  have hsub : inner u X t ⊆ frame u X := filter_subset _ _
  have hs := hb (inner u X t) (hsub.trans (frame_sub _ _))
    (exp (u+b)*(8*t)) (by positivity) (by
      intro p h
      obtain ⟨hf,hl⟩ := mem_filter.mp h
      have hp' := frame_sub _ _ hf
      obtain ⟨h₁,h₂,_⟩ := frame_def.mp hf
      constructor
      · have h' := exp_le_exp.mpr (scope_def.mp h₂).2.2
        rw [loc_exp (by omega) (scope_prime h₂).pos,div_le_iff₀ (by positivity)] at h'
        exact h'
      · exact scaled_le (by positivity) hx ((scaled_def hx).mpr
          ⟨hp',(rad_lower hx hf).2.2.trans (by linarith)⟩) (scope_def.mp h₁).2.2)
  have hle : obsCDF u X t ≤ C * pack X (inner u X t) := by
    unfold obsCDF
    refine (sum_le_card_nsmul _ _ (C/scale X) fun p h =>
      div_le_div_of_nonneg_right (hn p (hsub h)) hp.le).trans_eq ?_
    rw [nsmul_eq_mul,pack]; ring
  exact hle.trans ((mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring))

def flat (u x : ℝ) := amp u 0 x * amp u 0 x

lemma flat_id (u : ℝ) (X : ℕ) (p : Point) :
    exp u * (weight X p * G (base X p-u)) = flat u (base X p) / scale X := by
  have he (x : ℝ) : exp u * exp (-x) * exp (-x) * exp (x-u) =
      exp (-x/2) * exp (-x/2) := by
    simp only [← exp_add]; congr 1; ring
  simp only [weight,wt,G,flat,amp,zero_mul,add_zero,one_mul]
  linear_combination g (base X p-u)^2 / scale X * he (base X p)

set_option maxHeartbeats 1000000 in
lemma prod_uniform (u : ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ p ∈ scaled X t, p.1 ∈ scope u X →
      |productW u X p - flat u (base X p)| ≤ ε := by
  let F (q : ℝ × ℝ × ℝ) := amp u q.1 q.2.2 * amp u q.1 (q.2.2+q.2.1)
  have hc : Continuous F := by
    have := gcts
    unfold F amp
    fun_prop
  let K := Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (u-b) (u+b))
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) ε he
  have hv := (tendsto_const_nhds (x:=t)).div_atTop scale_top
  filter_upwards [eventually_gt_atTop 1,
    lg_top.inv_tendsto_atTop.eventually (gt_mem_nhds (lt_min hd one_pos)),
    hv.eventually (gt_mem_nhds (lt_min hd one_pos))]
    with X hx hl hs p hp hm
  obtain ⟨hp,ht'⟩ := (scaled_def hx).mp hp
  have hturn := turn_pos hx hp
  have hz := (le_div_iff₀ (scale_pos hx)).mpr (show turn X p * scale X ≤ t by
    rw [mul_comm]; exact (turn_le hx hp).1.trans ht')
  obtain ⟨hz,hr⟩ := lt_min_iff.mp (hz.trans_lt hs)
  obtain ⟨hl,hl'⟩ := lt_min_iff.mp hl
  have hlp := inv_pos.mpr (lg_pos hx)
  have hm' : base X p ∈ Set.Icc (u-b) (u+b) :=
    ⟨(scope_def.mp hm).2.1.le,(scope_def.mp hm).2.2⟩
  have ho : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hh := hd' ((lg X)⁻¹,turn X p,base X p) ⟨⟨hlp.le,hl'.le⟩,⟨hturn.le,hr.le⟩,hm'⟩
    (0,0,base X p) ⟨ho,ho,hm'⟩ (by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hlp,abs_of_pos hturn,
        sub_self,abs_zero,max_lt_iff]
      exact ⟨hl,hz,hd⟩)
  rw [Real.dist_eq] at hh
  dsimp only [F,turn,base] at hh
  rw [add_sub_cancel,add_zero] at hh
  exact hh.le

set_option maxHeartbeats 1000000 in
lemma lin_diff (u : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X => dist (linCDF u X t) (exp u * smooth X t G u)) atTop (𝓝 0) := by
  let C := boundC*(2*exp (u+b))*(exp (u+b)*t)
  have hc : 0 < C := by have := bound_pos; unfold C; positivity
  rw [Metric.tendsto_nhds]
  intro ε he
  let d := ε / 2 / C
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [prod_uniform u ht hd,scaled_bound ht (u+b),eventually_gt_atTop 1]
    with X hp hs hx
  let S := (scaled X t).filter fun p => p.1 ∈ scope u X
  have hS : S ⊆ scaled X t := filter_subset _ _
  have hb : pack X S ≤ C := hs S hS fun p h => (scope_def.mp (mem_filter.mp h).2).2.2
  have hr := scale_pos hx
  let f (p : Point) := productW u X p / scale X - flat u (base X p) / scale X
  have hf : ∑ p ∈ S, f p = ∑ p ∈ scaled X t, f p := by
    refine sum_subset hS ?_
    intro p h hn
    have hn' : p.1 ∉ scope u X := fun h' => hn (mem_filter.mpr ⟨h,h'⟩)
    have hu := (universe_def.mp (mem_filter.mp h).1).1
    have he' : b ≤ |base X p-u| := by
      apply le_of_not_gt
      intro hi
      obtain ⟨hv,hv'⟩ := abs_lt.mp hi
      unfold base at hv hv'
      exact hn' (scope_def.mpr ⟨hu,by linarith,by linarith⟩)
    simp only [f,productW,amp_cut hu hn',flat,amp,gout he',mul_zero,zero_mul,zero_div,sub_zero]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq,linCDF,smooth,mul_sum]
  simp only [flat_id,charge,← sum_sub_distrib]
  rw [← hf]
  refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_card_nsmul _ _ (d/scale X) ?_).trans_lt ?_)
  · intro p h
    unfold f
    rw [← sub_div,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hp p (hS h) (mem_filter.mp h).2) hr.le
  · rw [nsmul_eq_mul,show (S.card:ℝ)*(d/scale X) = d * pack X S by unfold pack; ring]
    refine (mul_le_mul_of_nonneg_left hb hd.le).trans_lt ?_
    unfold d; rw [div_mul_cancel₀ _ hc.ne']; linarith

def ObsLimit (u : ℝ) := ∀ t : ℝ, 0 < t →
  Tendsto (fun X => obsCDF u X t) atTop (𝓝 ((exp u*mass)*t))
def LinLimit (u : ℝ) := ∀ t : ℝ, 0 < t →
  Tendsto (fun X => linCDF u X t) atTop (𝓝 ((exp u*mass)*t))

lemma data_lin : LocalData ↔ ∀ u, LinLimit u := by
  constructor
  · intro h u t ht
    rw [mul_assoc]
    exact ((h t ht u).const_mul _).congr_dist (by simpa only [dist_comm] using lin_diff u ht)
  · intro h t ht u
    have hh := ((h u t ht).congr_dist (lin_diff u ht)).div_const (exp u)
    rw [mul_assoc,mul_div_cancel_left₀ _ (exp_pos u).ne'] at hh
    exact hh.congr fun X => mul_div_cancel_left₀ _ (exp_pos u).ne'

set_option maxHeartbeats 1000000 in
lemma lin_obs (u : ℝ) : LinLimit u ↔ ObsLimit u := by
  let M := exp u * mass
  have hc (t : ℝ) : ContinuousAt (fun x => M*x) t := by fun_prop
  constructor
  · intro h t ht
    rw [tendsto_order]
    constructor
    · intro y hy
      filter_upwards [lin_lower u t,(h t ht).eventually (lt_mem_nhds hy)] with X ha hb
      exact hb.trans_le ha
    · intro y hy
      obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x in 𝓝[>] t, t < x from self_mem_nhdsWithin).and
        (((hc t).eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds)).exists
      filter_upwards [lin_upper u ht hx,(h x (ht.trans hx)).eventually (gt_mem_nhds hx')]
        with X ha hb
      exact ha.trans_lt hb
  · intro h t ht
    rw [tendsto_order]
    constructor
    · intro y hy
      obtain ⟨x,hx,hp,hx'⟩ := ((show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin).and
        (((show ∀ᶠ x in 𝓝 t, 0 < x from lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds).and
          (((hc t).eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds))).exists
      filter_upwards [lin_upper u hp hx,(h x hp).eventually (lt_mem_nhds hx')] with X ha hb
      exact hb.trans_le ha
    · intro y hy
      filter_upwards [lin_lower u t,(h t ht).eventually (gt_mem_nhds hy)] with X ha hb
      exact ha.trans_lt hb

lemma dyadic_criterion : Dyadic ↔ ∀ u, ObsLimit u :=
  dyadic_local.trans ((show LocalGap ↔ LocalData from ⟨local_data,data_local⟩).trans
    (data_lin.trans (forall_congr' fun u => lin_obs u)))

end
end PairScale
