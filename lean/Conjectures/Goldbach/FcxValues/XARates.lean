import Conjectures.Goldbach.FcxValues.XAProfile

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XARates.
-/

/-
SPDX-License-Identifier: Apache-2.0
Ramified and unramified charts for the hexagonal shape.
Adapted for the interval [2,5) and [5,8) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Covers, FourthRoots.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}

private theorem wronskian (hw : s.Root w)
    (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|)
    (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := s.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'
      linarith
    · rw [abs_of_nonpos h] at hg'
      linarith

private theorem row_depth (hw : s.Root w) (hz : VExact p z t) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w z 0) b ∧ VBound p (s.row w z 1) b ∧
      (VExact p (s.row w z 0) b ∨ VExact p (s.row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hn : w + s.vel w * z ≠ 0 ∨ 1-z ≠ 0 := by
    by_contra! h
    have he := hw.val_det.ne
    apply he
    unfold det
    linear_combination h.1 + s.vel w*h.2
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + s.vel w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + s.vel w * z) b) := by
    rcases le_total ‖w + s.vel w * z‖ ‖1-z‖ with h | h
    · have hx : 1-z ≠ 0 := hn.elim
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h)) id
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · have hy : w + s.vel w * z ≠ 0 := hn.elim id
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h))
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hy
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

theorem net_offXA {m d r : ℝ} {k : CoverXA} (hw : hex.Root w)
    (hz : JExact (z^3) m (m-D))
    (hok : p = 3 → m = 0 → VExact p (z^3-1) 0)
    (hd : d ≤ -hex.vd p) (hd' : d ≤ hex.vd p - hex.wild p - D + |m|/3)
    (hr : ∀ s, OfferXA s 0 d k p r) :
    NetXA k w z r := by
  have h₁ := hz.of_pow (hex.val_n p)
  rw [sub_sub] at h₁
  have h₂ : d ≤ hex.vd p - (D + hex.wild p) + |m/3| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [hd']
  change JExact z (m/3) (m/3 - (D+hex.wild p)) at h₁
  obtain ⟨b,blo,bhi,hx,hy,he⟩ := row_depth hw h₁.val
  have hb : b = min 0 (m/3) := by
    by_cases hp : p = 3
    · have hval : VExact p (1-z) (min 0 (m/3)) := by
        by_cases hm : m = 0
        · specialize hok hp hm
          rw [hm,zero_div] at h₁ ⊢
          rw [min_self]
          exact val_cube_unit h₁.val hok
        · exact val_ne_one h₁.val (by positivity)
      exact le_antisymm (hval.bound_iff.mp hx) blo
    · have hv : hex.vd p = 0 := by simp [vd,wild,n,hp]
      linarith
  subst b
  have hd₀ := hd.trans (neg_nonpos.mpr (hex.vd_nonneg p))
  have hi := wronskian hw h₁ hd h₂
  rcases he with he|he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (hex.row w z) = hex.row w z 0 := by simp [F,bare,Flag.pivot,Flag.β]
    have hc : F.cross (hex.row w z) = hex.row w z 1 := by simp [F,bare,Flag.cross,Flag.α]
    have hv : VExact p (F.pivot (hex.row w z)) (min 0 (m/3)) := by rwa [hp]
    refine ⟨F,0,d,r,le_rfl,hd₀,hv.ne,?_,hr _,?_⟩
    · rw [Flag.slope,hc,hp]
      exact JBound.of_wronskian he hy hd₀ hi
    · simp [corr_eq h₁.val hv (by rwa [hc])]
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (hex.row w z) = hex.row w z 1 := by simp [F,bare,Flag.pivot,Flag.β]
    have hc : F.cross (hex.row w z) = -(hex.row w z 0) := by simp [F,bare,Flag.cross,Flag.α]
    have hv : VExact p (F.pivot (hex.row w z)) (min 0 (m/3)) := by rwa [hp]
    refine ⟨F,0,d,r,le_rfl,hd₀,hv.ne,?_,hr _,?_⟩
    · rw [Flag.slope,hc,hp,neg_div]
      exact (JBound.of_wronskian he hx hd₀ (fun j => by simpa using (hi j).neg)).neg
    · simp [corr_eq h₁.val hv (by rw [hc]; exact hx.neg)]

end OrderTriple
end
noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w z x M : PadicAlgCl p} {b : Bool}
variable {s : Shape} {F : Flag} {t a d D g : ℝ} {k : CoverXA}

private lemma denom {r δ : ℝ} {P : PadicAlgCl p}
    (h : Content M r δ) (he : JBound (P-M) t (t-1))
    (ht : r < t) (ht' : δ ≤ t) :
    JExact (M*P) (2*r) (2*r-1) := by
  rw [show M*P = M^2 + M*(P-M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

lemma net_targetXA (hw : hex.Root w) (h : hex.TargetRow w x b F M)
    (hz : JBound (z-x) t (t-1)) (ht : hex.vf p b < t) (ht' : hex.vd p ≤ t)
    (hval : JBound (z-x) a (a-D)) (hD : 1 ≤ D)
    {c : ℝ} (hc : c = a+hex.vd p - 2*hex.vf p b) (hc' : 0 ≤ c)
    (ho : OfferXA (fee b) c (c-D) k p g) :
    NetXA k w z (g + hex.vf p b) := by
  have he := h.pivot_err hw hz
  have hd := denom h.content he ht ht'
  have hp := h.content.jet.val.add_of_lt he.val ht
  have hu := (exact_target h.pow).val.add_of_lt hz.val ((hex.vf_nonneg p b).trans_lt ht)
  rw [add_sub_cancel] at hp hu
  have hs : JBound (F.slope (hex.row w z)) c (c-D) := by
    rw [Flag.slope,← mul_div_mul_left _ _ h.content.jet.val.ne,h.cross_eq,mul_comm (hex.det w),hc]
    have h₁ : JBound (hex.det w) (hex.vd p) (hex.vd p-D) :=
      hw.jet_det.bound.mono le_rfl (by linarith)
    exact (hval.mul_loss h₁).div_loss (hd.mono (by linarith))
  have hcross := (hs.val.mono hc').mul hp.bound
  rw [Flag.slope,div_mul_cancel₀ _ hp.ne,zero_add] at hcross
  refine ⟨F,c,c-D,g,hc',by linarith,hp.ne,hs,?_,?_⟩
  · rw [h.penalty]
    exact ho
  rw [corr_eq hu hp hcross,mul_div_cancel_right₀ _ (log_prime_pos p).ne']
  simp

theorem net_activeXA {m c : ℝ} (hw : hex.Root w)
    (hz : JBound (z^3 - ε b) m (m-1)) (ht : hex.vf p b < m - hex.wild p)
    (ht' : hex.vd p ≤ m - hex.wild p)
    (hc : c = hex.depth p b m)
    (ho : OfferXA (fee b) c (c-1) k p g) :
    NetXA k w z (g + hex.vf p b) := by
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b := b) hz
    (sub_pos.mp ((hex.vf_nonneg p b).trans_lt ht))
  refine net_targetXA hw h hx ht ht' hx le_rfl hc ?_ ho
  unfold depth at hc
  linarith only [hc,hex.vf_le p b,ht]

theorem net_active_twoXA {m : ℝ} (hp : p ≠ 3) (hw : hex.Root w)
    (hz : JBound (z^3 - ε b) m (m-2)) (hm : 1 < m)
    (ho : OfferXA (fee b) m (m-2) k p g) : NetXA k w z g := by
  have hwild : hex.wild p = 0 := by simp [wild,n,hp]
  have hv : hex.vd p = 0 := by simp [vd,hwild]
  have hf : hex.vf p b = 0 := by simp [vf,hv]
  have hz' : JBound (z^3 - ε b) (m-1) (m-1-1) := hz.mono (by linarith) (by linarith)
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b := b) hz' (by linarith)
  have hv' : VBound p (z-x) m := by
    apply refine_cube hp (exact_target h.pow).val hx.val (by linarith)
    rw [show x^3 = ε b from h.pow]
    exact hz.val
  have hx' : JBound (z-x) m (m-2) := (hx.tighten hv').mono le_rfl (by linarith)
  have h₀ := net_targetXA hw h hx (by linarith) (by linarith) hx' (by norm_num)
    (c := m) (by linarith) (by linarith) ho
  simpa only [hf,add_zero] using h₀

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Integral formulas and linear increments for the two frequency bands.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OrderTriple OrderTriple.Column Real MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets
open scoped Classical Matrix

def incomeXA (s w c d : ℝ) :=
  cut 2 5 w d + cut 2 5 w (2*c-d) + cut 5 8 w c -
    ((log 5-log 2) + (log 8 - log 5)/2 + s)*w

theorem incomeXA_eq (s w c d : ℝ) (hd : d ≤ c) :
    incomeXA s w c d = amount 2 5 (two w c d) + amount 5 8 (one w c) - s*w := by
  have hv : amount 2 5 (two w c d) = cut 2 5 w d + cut 2 5 w (2*c-d) - (log 5-log 2)*w := by
    have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log 2) (log 5) :=
      Continuous.intervalIntegrable (by fun_prop) ..
    rw [amount,cut,cut,← intervalIntegral.integral_add (hi _) (hi _),
      show (log 5-log 2) * w = ∫ _t in log 2..log 5, w by rw [intervalIntegral.integral_const,smul_eq_mul],
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [two, sub_mul]
    have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
    grind
  have hu : amount 5 8 (one w c) = cut 5 8 w c - (log 8 - log 5)*(w/2) := by
    have hi : Continuous fun t => min w (c * exp (-t)) := by fun_prop
    rw [amount,cut, show (log 8 - log 5)*(w/2) = ∫ _t in log 5..log 8, w/2 by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [one]
    grind
  rw [hv,hu,incomeXA]
  ring


lemma incomeXA_add (s w c d w' c' d' : ℝ) :
    incomeXA s w c d + incomeXA s w' c' d' ≤ incomeXA s (w+w') (c+c') (d+d') := by
  unfold incomeXA
  rw [show 2*(c+c')-(d+d')=(2*c-d)+(2*c'-d') by ring]
  have h (x y : ℝ) := cut_add (a:=2) (b:=5) (by norm_num) (by norm_num) w x w' y
  linarith only [h d d',h (2*c-d) (2*c'-d'),cut_add (a:=5) (b:=8)
    (by norm_num) (by norm_num) w c w' c']

lemma incomeXA_scale (s w c d x : ℝ) (hx : 0 ≤ x) :
    incomeXA s (x*w) (x*c) (x*d) = x*incomeXA s w c d := by
  unfold incomeXA
  rw [show 2*(x*c)-x*d=x*(2*c-d) by ring,cut_smul _ _ _ _ hx,cut_smul _ _ _ _ hx,
    cut_smul _ _ _ _ hx]
  ring

lemma offer_of_base {s w c d g w' c' g' : ℝ} (hd : d ≤ c) (hw : 0 ≤ w)
    (hw' : 0 ≤ w') (hb : g*(27/40) ≤ incomeXA s w c d)
    (hi : g'*(27/40) ≤ incomeXA s w' c' c') (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
    OfferXA s (c+x*c') (d+x*c') .first p (g+x*g') := by
  refine .iso (w:=w+x*w') (by positivity) ?_
  rw [Energy.R_valXA,gainXA,← incomeXA_eq _ _ _ _ (by linarith)]
  apply le_trans _ (incomeXA_add s w c d _ _ _)
  rw [incomeXA_scale _ _ _ _ _ hx]
  linarith only [hb,mul_le_mul_of_nonneg_left hi hx]

lemma log8 : log 8 = 3*log 2 := by
  rw [show (8:ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat]

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Certified logarithm bounds for the short and long directions.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private lemma log125d34 : 1301953211/1000000000 ≤ log ((125:ℝ)/34) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 125 34 1301953211 1301953214 (by decide) (by decide +kernel)).1

lemma value_incS :
    0.16107*(27/40) ≤ incomeXA (fee true) (17/125) (1/2) (1/2) := by
  rw [incomeXA,cut_eval (z:=125/34),cut_eval (z:=125/34),cut_eval (z:=5)] <;> norm_num [log8]
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,log125d34]

private lemma log250d51 : 1589635284/1000000000 ≤ log ((250:ℝ)/51) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 250 51 1589635284 1589635287 (by decide) (by decide +kernel)).1

lemma value_incL :
    0.02152*(27/40) ≤ incomeXA (fee false) (17/500) (1/6) (1/6) := by
  rw [incomeXA,cut_eval (z:=250/51),cut_eval (z:=250/51),cut_eval (z:=5)] <;> norm_num [log8]
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,log250d51]

private lemma log500d163 : 1120857896/1000000000 ≤ log ((500:ℝ)/163) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 500 163 1120857896 1120857899 (by decide) (by decide +kernel)).1

private lemma log6500d1467 : 1488582676/1000000000 ≤ log ((6500:ℝ)/1467) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 6500 1467 1488582676 1488582679 (by decide) (by decide +kernel)).1

lemma value_standardS :
    1.69836*(27/40) ≤ incomeXA (fee true) (1467/1000) (11/2) (9/2) := by
  rw [incomeXA,cut_eval (z:=500/163),cut_eval (z:=6500/1467),cut_eval (z:=5)] <;> norm_num [log8]
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,log500d163,log6500d1467]

private lemma log500d153 : 1184170176/1000000000 ≤ log ((500:ℝ)/153) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 500 153 1184170176 1184170179 (by decide) (by decide +kernel)).1

private lemma log1100d153 : 1972627536/1000000000 ≤ log ((1100:ℝ)/153) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 1100 153 1972627536 1972627539 (by decide) (by decide +kernel)).1

lemma value_standardL :
    0.16836*(27/40) ≤ incomeXA (fee false) (51/200) (11/6) (5/6) := by
  rw [incomeXA,cut_eval (z:=500/153),cut_eval (z:=5),cut_eval (z:=1100/153)] <;> norm_num [log8]
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,log500d153,log1100d153]

private lemma log500d207 : 881889304/1000000000 ≤ log ((500:ℝ)/207) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 500 207 881889304 881889307 (by decide) (by decide +kernel)).1

private lemma log3500d621 : 1729187164/1000000000 ≤ log ((3500:ℝ)/621) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 3500 621 1729187164 1729187167 (by decide) (by decide +kernel)).1

lemma value_twoS :
    0.74884*(27/40) ≤ incomeXA (fee true) (621/1000) (7/2) (3/2) := by
  rw [incomeXA,cut_eval (z:=500/207),cut_eval (z:=5),cut_eval (z:=3500/621)] <;> norm_num [log8]
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,log500d207,log3500d621]

lemma value_twoL :
    (-0.07408)*(27/40) ≤ incomeXA (fee false) (0) (11/6) ((-1/6)) := by
  rw [incomeXA,cut_eval (z:=2),cut_eval (z:=5),cut_eval (z:=8)] <;> norm_num [log8]

private lemma log3000d1051 : 1048870195/1000000000 ≤ log ((3000:ℝ)/1051) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 3000 1051 1048870195 1048870198 (by decide) (by decide +kernel)).1

private lemma log5000d1051 : 1559695819/1000000000 ≤ log ((5000:ℝ)/1051) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 5000 1051 1559695819 1559695822 (by decide) (by decide +kernel)).1

lemma value_threeS :
    1.18667*(27/40) ≤ incomeXA (fee true) (1051/1000) (4) (3) := by
  rw [incomeXA,cut_eval (z:=3000/1051),cut_eval (z:=5000/1051),cut_eval (z:=5)] <;> norm_num [log8]
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,log3000d1051,log5000d1051]

private lemma log1000d339 : 1081755170/1000000000 ≤ log ((1000:ℝ)/339) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 1000 339 1081755170 1081755173 (by decide) (by decide +kernel)).1

lemma value_threeL :
    0.06903*(27/40) ≤ incomeXA (fee false) (113/1000) (7/3) (1/3) := by
  rw [incomeXA,cut_eval (z:=1000/339),cut_eval (z:=5),cut_eval (z:=8)] <;> norm_num [log8]
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,log1000d339]

def short (n : ℝ) := 1.69836+(n-11)*0.16107
def long (n : ℝ) := 0.16836+(n-11)*0.02152

variable {n : ℝ} (hn : 11 ≤ n) (p : ℕ)
include hn

lemma rate_standardS :
    OfferXA (fee true) (n/2) (n/2-1) .first p (short n) := by
  have h := offer_of_base (by norm_num) (by norm_num) (by norm_num)
    value_standardS value_incS (n-11) (by linarith) p
  unfold short
  convert h using 1 <;> ring

lemma rate_standardL :
    OfferXA (fee false) (n/6) (n/6-1) .first p (long n) := by
  have h := offer_of_base (by norm_num) (by norm_num) (by norm_num)
    value_standardL value_incL (n-11) (by linarith) p
  unfold long
  convert h using 1 <;> ring

lemma rate_twoS :
    OfferXA (fee true) (n/2-2) (n/2-2-2) .first p (short n-0.94952) := by
  have h := offer_of_base (by norm_num) (by norm_num) (by norm_num)
    value_twoS value_incS (n-11) (by linarith) p
  unfold short
  convert h using 1 <;> ring

lemma rate_twoL :
    OfferXA (fee false) (n/6) (n/6-2) .first p (long n-0.24244) := by
  have h := offer_of_base (by norm_num) (by norm_num) (by norm_num)
    value_twoL value_incL (n-11) (by linarith) p
  unfold long
  convert h using 1 <;> ring

lemma rate_threeS :
    OfferXA (fee true) (n/2-3/2) (n/2-3/2-1) .first p (short n-0.51169) := by
  have h := offer_of_base (by norm_num) (by norm_num) (by norm_num)
    value_threeS value_incS (n-11) (by linarith) p
  unfold short
  convert h using 1 <;> ring

lemma rate_threeL :
    OfferXA (fee false) (n/6+1/2) (n/6+1/2-2) .first p (long n-0.09933) := by
  have h := offer_of_base (by norm_num) (by norm_num) (by norm_num)
    value_threeL value_incL (n-11) (by linarith) p
  unfold long
  convert h using 1 <;> ring

end OrderTriple.Fourfold
end
