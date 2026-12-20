import Conjectures.Erdos.P114.M0958
import Conjectures.Erdos.P114.M0579
import Conjectures.Erdos.P114.M1427
section
noncomputable section
open Set
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band)
open QuinticQuarter (height)
theorem poly_lower {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) (hh : 0 ≤ h) :
    (poly Y X S K R).value (512*h) ≤
      512^6*(27*65536^7)*quinticCartesianTest y x s k r h := by
  let J := (Y.mul K).sub (X.mul S)
  let j := y*k-x*s
  have hj : J.Contains (65536^2*j) := by
    have e : (65536:ℝ)^2*j = (65536*y)*(65536*k)-(65536*x)*(65536*s) := by
      dsimp only [j]; ring
    rw [e]
    exact IntSpan.sub_mem (IntSpan.mul_mem hy hk) (IntSpan.mul_mem hx hs)
  let A : ℤ := 27*65536^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let B : ℤ := 54*65536^4*((R.mul Y).mul S).lo
  let C : ℤ := 27*65536^5*S.square.lo-36*65536^3*J.square.hi
  let D : ℤ := 108*65536^5*(R.mul X).lo
  let E : ℤ := 108*65536^6*K.lo
  have ha : (A:ℝ) ≤ 27*65536^7*((r*y)^2+4/27*y*j^3) := by
    dsimp only [A]
    push_cast
    linarith only [(IntSpan.square_mem (IntSpan.mul_mem hr hy)).1,
      (IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hb : (B:ℝ) ≤ 27*65536^7*(2*r*y*s) := by
    dsimp only [B]; push_cast
    linarith only [(IntSpan.mul_mem (IntSpan.mul_mem hr hy) hs).1]
  have hc : (C:ℝ) ≤ 27*65536^7*(s^2-4/3*j^2) := by
    dsimp only [C]; push_cast
    linarith only [(IntSpan.square_mem hs).1,(IntSpan.square_mem hj).2]
  have hd : (D:ℝ) ≤ 27*65536^7*(4*r*x) := by
    dsimp only [D]; push_cast
    linarith only [(IntSpan.mul_mem hr hx).1]
  have he : (E:ℝ) ≤ 27*65536^7*(4*k) := by
    dsimp only [E]; push_cast
    linarith only [hk.1]
  change (HeightSextic.mk (A*512^6) (B*512^5) (C*512^4) (D*512^3)
    (E*512^2) (-108*65536^7)).value _ ≤ _
  dsimp only [HeightSextic.value,quinticCartesianTest]
  change _ ≤ 512^6*(27*65536^7)*((r*y)^2+4/27*y*j^3 + h^2*(s^2-4/3*j^2) +
    4*k*h^4 - 4*h^6 + r*(2*h*y*s+4*h^3*x))
  push_cast
  linarith only [ha, mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right hd (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right he (pow_nonneg hh 4)]
theorem band_positive {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) {w : Band} (hw : w.lo < w.hi)
    (hc : (poly Y X S K R).positive w = true)
    (hh : h ∈ Icc (height w.lo) (height w.hi)) :
    0 < quinticCartesianTest y x s k r h := by
  have hl : (w.lo:ℝ)/512 ≤ h := hh.1
  have hu : h ≤ (w.hi:ℝ)/512 := hh.2
  have ht : 512*h ∈ Icc (w.lo:ℝ) w.hi :=
    ⟨by linarith only [hl],by linarith only [hu]⟩
  have hpos := (HeightSextic.positive_sound hw hc ht).trans_le
    (poly_lower hy hx hs hk hr (le_trans (by positivity) hl))
  exact pos_of_mul_pos_right hpos (by norm_num)
end EHP.Certificates.QuinticHalf
end
end
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band bandUnits)
open QuinticQuarter (height)
private def channel (y x s k r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ), if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0
private theorem width_channels (y x s k r : ℝ) :
    quinticCartesianWidth y x s k r = channel y x s k r + channel y x s k (-r) := by
  have hn (h : ℝ) : quinticCartesianTest y x s k r (-h) =
      quinticCartesianTest y x s k (-r) h := by unfold quinticCartesianTest; ring
  have hcont : Continuous (fun h => quinticCartesianTest y x s k r h) := by
    unfold quinticCartesianTest; fun_prop
  unfold quinticCartesianWidth channel
  simp only [hn]
  apply lintegral_add_left
  exact Measurable.ite (measurableSet_lt measurable_const hcont.measurable) measurable_const measurable_const
private theorem height_mono : Monotone height := by
  intro i j h; unfold height; gcongr
private theorem height_mass_add (a b : ℕ) :
    ENNReal.ofReal (height (a+b)) = ENNReal.ofReal (height a) + ENNReal.ofReal (height b) := by
  rw [show height (a+b)=height a+height b by simp only [height,Nat.cast_add,add_div],
    ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity)]
private theorem bands_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    (ws : List Band) (prev : ℕ) (hc : bandCheck (poly Y X S K R) prev ws = true) :
    ENNReal.ofReal (height (bandUnits ws)) ≤ ∫⁻ h in Ioi (height prev),
      if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0 := by
  induction ws generalizing prev with
  | nil => simp [bandUnits,height]
  | cons w tail ih =>
    have ok : (prev ≤ w.lo ∧ w.lo < w.hi) ∧ (poly Y X S K R).positive w = true ∧
        bandCheck (poly Y X S K R) w.hi tail = true := by
      simpa only [bandCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    obtain ⟨⟨hp,hw⟩,hpos,hnext⟩ := ok
    let G := fun h : ℝ => if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0
    have here : ENNReal.ofReal (height w.hi - height w.lo) ≤ ∫⁻ h in Ioc (height w.lo) (height w.hi), G h := by
      rw [←Real.volume_Ioc]
      calc
        _ = ∫⁻ h in Ioc (height w.lo) (height w.hi), (1:ℝ≥0∞) := by simp
        _ ≤ _ := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro h hh
          simp only [G,ite_eq_left (band_positive hy hx hs hk hr hw hpos (Ioc_subset_Icc_self hh)),le_refl]
    change ENNReal.ofReal (height ((w.hi-w.lo)+bandUnits tail)) ≤ ∫⁻ h in Ioi (height prev), G h
    rw [height_mass_add,show height (w.hi-w.lo) = height w.hi-height w.lo by
      simp only [height,Nat.cast_sub hw.le,sub_div]]
    have H := add_le_add here (ih w.hi hnext)
    change _ ≤ (∫⁻ h in Ioc (height w.lo) (height w.hi), G h) + (∫⁻ h in Ioi (height w.hi), G h) at H
    rw [←lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      Ioc_union_Ioi_eq_Ioi (height_mono hw.le)] at H
    exact H.trans (lintegral_mono_set (fun h hh => (height_mono hp).trans_lt hh))
private theorem channel_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    {ws : List Band} (hc : bandCheck (poly Y X S K R) 0 ws = true) :
    ENNReal.ofReal (height (bandUnits ws)) ≤ channel y x s k r := by
  simpa only [channel,show height 0 = 0 by norm_num [height]] using bands_lower hy hx hs hk hr ws 0 hc
theorem four_channel_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (v : Witness) (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    (h₁ : bandCheck (poly Y X S K R) 0 v.firstPos = true)
    (h₂ : bandCheck (poly Y X S K R.neg) 0 v.firstNeg = true)
    (h₃ : bandCheck (poly X Y S K.neg R) 0 v.secondPos = true)
    (h₄ : bandCheck (poly X Y S K.neg R.neg) 0 v.secondNeg = true) :
    ENNReal.ofReal (height v.units) ≤ quinticCartesianWidth y x s k r +
      quinticCartesianWidth x y s (-k) r := by
  have hnr : R.neg.Contains (65536*(-r)) := by simpa only [mul_neg] using IntSpan.neg_mem hr
  have hnk : K.neg.Contains (65536*(-k)) := by simpa only [mul_neg] using IntSpan.neg_mem hk
  have H := add_le_add
    (add_le_add (channel_lower hy hx hs hk hr h₁) (channel_lower hy hx hs hk hnr h₂))
    (add_le_add (channel_lower hx hy hs hnk hr h₃) (channel_lower hx hy hs hnk hnr h₄))
  simpa only [Witness.units,height_mass_add,width_channels] using H
theorem leaf_lower {i q : ℕ} {b : Box} {v : Witness} (hc : leafCheck i q b v = true)
    {y x s k r : ℝ}
    (hy : (arcSpan b.yl b.yu).Contains (65536*y))
    (hx : (arcSpan (64-b.yu) (64-b.yl)).Contains (65536*x))
    (hs : (coordSpan b.sl b.su).Contains (65536*s))
    (hk : (coordSpan b.kl b.ku).Contains (65536*k))
    (hr : (QuinticQuarter.cell i).Contains (65536*r)) :
    ENNReal.ofReal (height q) ≤ quinticCartesianWidth y x s k r + quinticCartesianWidth x y s (-k) r := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  obtain ⟨_,_,hq,h₁,h₂,h₃,h₄⟩ := hc
  exact (ENNReal.ofReal_le_ofReal (height_mono hq)).trans
    (four_channel_lower v hy hx hs hk hr h₁ h₂ h₃ h₄)
end EHP.Certificates.QuinticHalf
end
end
