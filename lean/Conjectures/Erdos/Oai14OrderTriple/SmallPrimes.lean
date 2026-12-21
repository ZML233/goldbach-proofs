import Conjectures.Erdos.Oai14OrderTriple.Integrals

/-
SPDX-License-Identifier: Apache-2.0
Two slots of orders 2 and 1, following Section 4.4.
-/

noncomputable section
namespace OrderTriple
open Real MeasureTheory

/-- Here p is the reciprocal of the frequency ratio. -/
def joint (p x c d : ℝ) :=
  min (x/2+c*p) (min (x/2+d+p) (min (3*x/2+2*p) (d-x/2+(c+1)*p)))

/-- The transport bound for the higher pivot. -/
def upper (p x c δ : ℝ) :=
  min (c*p+min p (max (x-δ) 0)) (x+p+min p (max (δ-x) 0)) - x/2

lemma lower_plus_upper (p x c δ : ℝ) (hp : 0 ≤ p) :
    min x δ + upper p x c δ = joint p x c δ := by
  have hx : min x δ + max (x-δ) 0 = x := by
    rcases le_total x δ with h|h
    · rw [min_eq_left h,max_eq_right (by linarith),add_zero]
    · rw [min_eq_right h,max_eq_left (by linarith)]; ring
  have hd : min x δ + max (δ-x) 0 = δ := by
    rcases le_total x δ with h|h
    · rw [min_eq_left h,max_eq_left (by linarith)]; ring
    · rw [min_eq_right h,max_eq_right (by linarith),add_zero]
  unfold joint upper
  rw [← add_sub_assoc]
  simp only [add_min, ← min_sub_sub_right]
  rw [show min x δ + (c*p + max (x-δ) 0) - x/2 = x/2+c*p by linarith only [hx],
      show min x δ + (x+p + max (δ-x) 0) - x/2 = x/2+δ+p by linarith only [hd],
      min_add x δ, min_add x δ, ← min_sub_sub_right, ← min_sub_sub_right,
      show x + (x+p+p) - x/2 = 3*x/2+2*p by ring,
      show δ + (c*p+p) - x/2 = δ-x/2+(c+1)*p by ring]
  rw [min_assoc (x+(c*p+p)-x/2), min_comm (δ-x/2+(c+1)*p), ← min_assoc (x+(c*p+p)-x/2),
      min_eq_right (show x/2+c*p ≤ x+(c*p+p)-x/2 by linarith),
      min_assoc (3*x/2+2*p), min_eq_right (show x/2+δ+p ≤ δ+(x+p+p)-x/2 by linarith)]
  simp only [min_assoc,min_left_comm,min_comm]

lemma joint_mono (p x c : ℝ) {d δ : ℝ} (hd : d ≤ δ) :
    joint p x c d ≤ joint p x c δ := by
  unfold joint
  gcongr

lemma joint_inc (p x c d y h : ℝ) (hy : y ≤ h) :
    joint p x c d + min (y/2+h*p) (3*y/2) ≤ joint p (x+y) (c+h) (d+h) := by
  unfold joint
  rw [show (c+h)*p = c*p+h*p by ring,show (c+h+1)*p = (c+1)*p+h*p by ring]
  have h₁ := min_le_left (y/2+h*p) (3*y/2)
  have h₂ := min_le_right (y/2+h*p) (3*y/2)
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · exact (add_le_add (min_le_left ..) h₁).trans (by linarith)
  · exact (add_le_add ((min_le_right ..).trans (min_le_left ..)) h₂).trans (by linarith)
  · exact (add_le_add ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))) h₂).trans (by linarith)
  · exact (add_le_add ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..))) h₁).trans (by linarith)

/-- Joint pivot density in the logarithmic variable t. -/
def jointF (p w c d t : ℝ) :=
  min (w/2+c*p*exp (-t)) (min (w/2+(d+p)*exp (-t))
    (min (3*w/2+2*p*exp (-t)) ((d+(c+1)*p)*exp (-t)-w/2)))

lemma jointF_eq (p w c d t : ℝ) :
    jointF p w c d t = joint p (w*exp t) c d * exp (-t) := by
  unfold joint jointF
  simp only [min_mul_of_nonneg _ _ (exp_pos (-t)).le,add_mul,sub_mul]
  rw [exp_neg]
  field_simp
  ring_nf

def pa (p c d : ℝ) := min (c*p) (d+p)
def pb (p c d : ℝ) := d+(c+1)*p

lemma jointF_cut (p w c d t : ℝ) (hp : 0 ≤ p) :
    jointF p w c d t =
      min w ((pa p c d - 2*p)*exp (-t)) +
      min w ((pb p c d - pa p c d)*exp (-t)) +
      2*p*exp (-t)-w/2 := by
  have h : (pa p c d - 2*p)*exp (-t) ≤ (pb p c d - pa p c d)*exp (-t) := by
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold pa pb
    linarith only [hp,min_le_left (c*p) (d+p),min_le_right (c*p) (d+p)]
  have ha : pa p c d * exp (-t) = min (c*p*exp (-t)) ((d+p)*exp (-t)) :=
    min_mul_of_nonneg _ _ (exp_pos _).le
  unfold jointF
  rw [← min_assoc, min_add_add_left, ← ha]
  unfold pb at *
  rw [sub_mul,sub_mul] at h ⊢
  generalize pa p c d * exp (-t) = A, 2*p*exp (-t) = B, (d+(c+1)*p)*exp (-t) = C at h ⊢
  rcases le_total w (A-B) with h₁ | h₁
  · rw [min_eq_left h₁,min_eq_left (h₁.trans h),
      min_eq_left (show 3*w/2+B ≤ C-w/2 by linarith),
      min_eq_right (by linarith)]
    ring
  rcases le_total w (C-A) with h₂ | h₂
  · rw [min_eq_right h₁,min_eq_left h₂, min_eq_left (le_min (by linarith) (by linarith))]
    ring
  rw [min_eq_right h₁,min_eq_right h₂,
      min_eq_right (show C-w/2 ≤ 3*w/2+B by linarith),min_eq_right (by linarith)]
  ring

def pairInt (b p w c d : ℝ) := ∫ t in log 1..log b, jointF p w c d t

lemma pairInt_eq {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (w c d : ℝ) :
    pairInt b p w c d =
      cut 1 b w (pa p c d - 2*p) + cut 1 b w (pb p c d - pa p c d) +
      2*p*(1-b⁻¹) - log b*(w/2) := by
  have hi (k : ℝ) : IntervalIntegrable (fun t => min w (k*exp (-t))) volume (log 1) (log b) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  have hj : IntervalIntegrable (fun t => 2*p*exp (-t)) volume (log 1) (log b) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  unfold pairInt
  simp_rw [jointF_cut p w c d _ hp]
  rw [intervalIntegral.integral_sub (((hi _).add (hi _)).add hj) intervalIntegrable_const,
    intervalIntegral.integral_add ((hi _).add (hi _)) hj,
    intervalIntegral.integral_add (hi _) (hi _), intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,
    integral_exp,exp_neg,exp_log (by norm_num : (0:ℝ) < 1), exp_neg,exp_log hb,
    inv_one, log_one,sub_zero]
  simp only [cut,log_one]

lemma pairInt_inc {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) (p w c d u : ℝ)
    (hu : 0 ≤ u) (hu' : 2*u ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    pairInt b p w c d + (log b*(h*u/2) + cut 1 b (h*u) (h*p)) ≤
      pairInt b p (w+h*u) (c+h) (d+h) := by
  have hi (k x y : ℝ) :
      IntervalIntegrable (jointF p k x y) volume (log 1) (log b) :=
    Continuous.intervalIntegrable (by unfold jointF; fun_prop) ..
  have hj : IntervalIntegrable (fun t => min (h*u) (h*p*exp (-t))) volume (log 1) (log b) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  have hc : IntervalIntegrable (fun _ => h*u/2) volume (log 1) (log b) :=
    intervalIntegrable_const
  rw [pairInt,pairInt,cut,
    show log b*(h*u/2) = ∫ _t in log 1..log b, h*u/2 by simp; ring,
    ← intervalIntegral.integral_add hc hj,
    ← intervalIntegral.integral_add (hi ..) (hc.add hj)]
  refine intervalIntegral.integral_mono_on (log_le_log zero_lt_one hb)
    ((hi ..).add (hc.add hj)) (hi ..) ?_
  intro t ht
  have h₁ : exp t ≤ 2 := ((exp_le_exp.mpr ht.2).trans_eq (exp_log (by linarith))).trans hb'
  have h₂ : h*u*exp t ≤ h := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hh (by nlinarith)
  have h₃ := mul_le_mul_of_nonneg_right (joint_inc p (w*exp t) c d _ _ h₂) (exp_pos (-t)).le
  rw [add_mul, min_mul_of_nonneg _ _ (exp_pos _).le, ← add_mul w,
    ← jointF_eq, ← jointF_eq] at h₃
  have he : (h*u*exp t/2+h*p)*exp (-t) = h*u/2+h*p*exp (-t) := by
    rw [exp_neg]; field_simp
  have he' : 3*(h*u*exp t)/2*exp (-t) = h*u/2+h*u := by rw [exp_neg]; field_simp; ring
  rw [he,he',min_add_add_left, min_comm (h*p*exp (-t))] at h₃
  exact h₃

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Pairing the low slot with the next, with the other slots read separately.
-/

noncomputable section
namespace OrderTriple
open Real MeasureTheory

lemma cut_split (a b c w d : ℝ) :
    cut a b w d + cut b c w d = cut a c w d := by
  have hi : Continuous fun t => min w (d*exp (-t)) := by fun_prop
  exact intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable ..) (hi.intervalIntegrable ..)

lemma cut_shift {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (w d : ℝ) :
    cut a b w (d/m) = cut (a*m) (b*m) w d := by
  unfold cut
  rw [log_mul ha.ne' hm.ne',log_mul hb.ne' hm.ne',
    ← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [neg_add,exp_add,exp_neg (log m),exp_log hm]
  congr 1
  ring

lemma cut_low (b u : ℝ) (hb : 1 ≤ b) (hb' : b ≤ 2) (hu : 0 ≤ u) (hu' : 2*u ≤ 1) :
    cut 1 b u 1 = log b*u := by
  rw [cut_eval (z := b) zero_lt_one hb le_rfl hu
    (.inl (by nlinarith)) (.inr rfl),log_one]
  ring

def atTwo (s w c d : ℝ) :=
  (pairInt 2 (1/2) w c d + cut 4 5 w c - (log 5-log 4)*(w/2)-s*w)/(13/10)

def atThree (s w c d : ℝ) :=
  (pairInt (5/3) (1/3) w c d + cut (5/3) 2 w d +
    cut 2 3 w c - (log 3-log 2)*(w/2) - s*w)/(13/10)

lemma atTwo_inc (s w c d : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hu' : 2*u ≤ 1) (hh : 0 ≤ h) :
    atTwo s w c d + h*gainD s u 1 1 ≤ atTwo s (w+h*u) (c+h) (d+h) := by
  have hp := pairInt_inc (b := 2) (by norm_num) le_rfl (1/2) w c d u hu hu' hh
  rw [cut_smul _ _ _ _ hh] at hp
  have hx : cut 1 2 u (1/2) = cut 2 4 u 1 := by
    convert cut_shift (a := 1) (b := 2) (m := 2) (by norm_num) (by norm_num) (by norm_num) u 1 using 1
    norm_num
  have hc := cut_add (a := 4) (b := 5) (by norm_num) (by norm_num) w c (h*u) (h*1)
  rw [cut_smul _ _ _ _ hh,mul_one] at hc
  rw [hx] at hp
  rw [gainD_cuts hu hu',cut_low 2 _ (by norm_num) le_rfl hu hu',
    ← cut_split 2 4 5,atTwo,atTwo,log4]
  linarith only [hp,hc]

lemma atThree_inc (s w c d : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hu' : 2*u ≤ 1) (hh : 0 ≤ h) :
    atThree s w c d + h*gainD s u 1 1 ≤ atThree s (w+h*u) (c+h) (d+h) := by
  have hp := pairInt_inc (b := 5/3) (by norm_num) (by norm_num) (1/3) w c d u hu hu' hh
  have hx : cut 1 (5/3) u (1/3) = cut 3 5 u 1 := by
    convert cut_shift (a := 1) (b := 5/3) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) u 1 using 1
    norm_num
  have hc := cut_add (a := 2) (b := 3) (by norm_num) (by norm_num) w c (h*u) (h*1)
  have hd := cut_add (a := 5/3) (b := 2) (by norm_num) (by norm_num) w d (h*u) (h*1)
  rw [cut_smul _ _ _ _ hh,hx] at hp
  rw [cut_smul _ _ _ _ hh,mul_one] at hc hd
  rw [gainD_cuts hu hu',← cut_split 1 (5/3) 2,
    cut_low (5/3) _ (by norm_num) (by norm_num) hu hu',← cut_split 2 3 5,
    atThree,atThree,log_div (by norm_num) (by norm_num)]
  rw [log_div (by norm_num) (by norm_num)] at hp
  linarith only [hp,hc,hd]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Paired tests at zero weight and the supplementary slot at two.
-/

noncomputable section
namespace OrderTriple
open Real

lemma cut_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    cut a b 0 d = min 0 d * (a⁻¹-b⁻¹) := by
  have he (t : ℝ) : min 0 (d*exp (-t)) = min 0 d * exp (-t) := by
    rw [min_mul_of_nonneg _ _ (exp_pos _).le,zero_mul]
  unfold cut
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg,
    integral_exp,exp_neg,exp_log ha,exp_neg,exp_log hb]

lemma jointF_zero {b : ℝ} (hb : 0 < b) (p c d : ℝ) :
    pairInt b p 0 c d = joint p 0 c d * (1-b⁻¹) := by
  have he (t : ℝ) : jointF p 0 c d t = joint p 0 c d * exp (-t) := by
    rw [jointF_eq,zero_mul]
  unfold pairInt
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,
    integral_exp,log_one,neg_zero,exp_zero,exp_neg,exp_log hb]

lemma atTwo_zero (s c d : ℝ) (hc : 0 ≤ c) :
    atTwo s 0 c d = (5/13) * joint (1/2) 0 c d := by
  rw [atTwo,jointF_zero (by norm_num),cut_zero (by norm_num) (by norm_num),
    min_eq_left hc]
  ring

lemma atThree_zero (s c d : ℝ) (hc : 0 ≤ c) :
    atThree s 0 c d = (4/13)*joint (1/3) 0 c d + (1/13)*min 0 d := by
  rw [atThree,jointF_zero (by norm_num),cut_zero (by norm_num) (by norm_num),
    cut_zero (by norm_num) (by norm_num),min_eq_left hc]
  ring

def pairX (p ℓ : ℝ) := min 0 ((2-(p+1)*ℓ)/p)
def offX2 (ℓ : ℝ) := (1/2 * pairX 2 ℓ)/(3/2)
def offX3 (ℓ : ℝ) := (1/4 * pairX 3 ℓ - (5/12)*ℓ)/(3/2)

lemma zeroX2 (ℓ : ℝ) : offX2 ℓ = min 0 (1/3-ℓ/2) := by
  unfold offX2 pairX
  simp only [min_def]
  split_ifs <;> linarith

lemma zeroX3 (ℓ : ℝ) : offX3 ℓ = -5*ℓ/18 + min 0 ((1-2*ℓ)/9) := by
  unfold offX3 pairX
  simp only [min_def]
  split_ifs <;> linarith

theorem zeroX2_unmeasured {m : ℕ} (hm : 3 ≤ m) :
    -7/24 ≤ offX2 (max 1 (2-(m:ℝ)/4)) := by
  have hh : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [zeroX2]
  apply le_min (by norm_num)
  rw [max_def]
  split <;> linarith

theorem zeroX2_measured : offX2 1 + 1/3 = 1/6 := by norm_num [zeroX2]

theorem zeroX3_half : offX3 (1/2) = -5/36 := by norm_num [zeroX3]

theorem zeroD3_half (s : ℝ) : atThree s 0 0 (-1/2) = -7/78 := by
  rw [atThree_zero _ _ _ le_rfl]
  norm_num [joint]

/-- The fourth-frequency gain in the unmeasured branch. -/
theorem zeroD2_half (s : ℝ) {δ : ℝ} (hd : -2/3 ≤ δ) :
    4/13 ≤ atTwo s 0 0 δ + upper (1/4) 0 0 δ * (2/13) + 1/3 := by
  have h₁ : min 0 (δ+1/2) ≤ joint (1/2) 0 0 δ := by
    unfold joint
    have h₂ := min_le_left 0 (δ+1/2)
    have h₃ := min_le_right 0 (δ+1/2)
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;> linarith only [h₂,h₃]
  rw [atTwo_zero _ _ _ le_rfl]
  unfold upper
  have h₂ := le_max_right (0-δ) 0
  have h₃ := le_max_right (δ-0) 0
  rcases le_total 0 (δ+1/2) with h|h
  · rw [min_eq_left h] at h₁
    have h₄ := le_min (by norm_num : (0:ℝ) ≤ 1/4) h₂
    have h₅ := le_min (by norm_num : (0:ℝ) ≤ 1/4) h₃
    rw [min_def (0*(1/4)+_)]
    split <;> linarith
  rw [min_eq_right h] at h₁
  have h₄ := le_min (by norm_num : (0:ℝ) ≤ 1/4) h₃
  rw [min_eq_left (show 1/4 ≤ max (0-δ) 0 from le_max_of_le_left (by linarith)),
      min_eq_left (by linarith)]
  linarith

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The two-adic calculation for the dihedral cover, Section 6.1.
-/

noncomputable section
namespace OrderTriple
open Real

/-- The paired test may also retain information at the slot of frequency 4u. -/
def Fourth (w c d Δ : ℝ) : Prop :=
  ∀ x δ : ℝ, w ≤ x → x ≤ 5*w/4 → d ≤ δ →
    joint (1/2) x c d + min (x/2) (c/4-x/2) + Δ ≤
      joint (1/2) x c δ + upper (1/4) x c δ

lemma fourth_long : Fourth 0 (5/2) (1/2) (1/2) := by
  intro x δ hx hx' hd
  have he : x = 0 := by linarith
  subst x
  have hj := joint_mono (1/2) 0 (5/2) hd
  have hu : 1/2 ≤ upper (1/4) 0 (5/2) δ := by
    unfold upper
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_
    · have ht := le_min (by norm_num : (0:ℝ) ≤ 1/4) (le_max_right (0-δ) 0)
      linarith
    · have ht : (1:ℝ)/4 ≤ min (1/4) (max (δ-0) 0) := le_min (le_refl (1/4:ℝ)) (le_max_of_le_left (show 1/4 ≤ δ-0 by linarith))
      linarith
  linarith only [hj,hu,min_le_left ((0:ℝ)/2) ((5/2)/4-0/2)]

lemma fourth_short : Fourth (3/4) (5/2) (1/2) (1/4) := by
  intro x δ hx hx' hd
  have hm₁ := min_le_left (1/4) (δ-1/2)
  have hm₂ := min_le_right (1/4) (δ-1/2)
  have hm₃ := min_le_left (1/4) (max (x-δ) 0)
  have h₁ : 1+x/2+min (1/4) (δ-1/2) ≤ joint (1/2) x (5/2) δ := by
    unfold joint
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;> linarith
  have h₂ : 5/8-x/2+min (1/4) (max (x-δ) 0) ≤ upper (1/4) x (5/2) δ := by
    unfold upper
    have h₃ := le_min (by norm_num : (0:ℝ) ≤ 1/4) (le_max_right (δ-x) 0)
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_ <;> linarith
  have h₃ : 1/4 ≤ min (1/4) (δ-1/2)+min (1/4) (max (x-δ) 0) := by
    rw [min_add,add_min,add_min]
    have ht := le_max_left (x-δ) 0
    have hz := le_max_right (x-δ) 0
    exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  have h₄ : joint (1/2) x (5/2) (1/2) ≤ 1+x/2 := by
    apply min_le_of_right_le
    apply min_le_of_left_le
    linarith
  linarith only [h₁,h₂,h₃,h₄,min_le_right (x/2) ((5/2)/4-x/2)]

theorem two_D3_short :
    3*rateD true + 0.2383 < atTwo (fee true) (3/4) (5/2) (1/2) + 2/13*(1/4) := by
  rw [atTwo,pairInt_eq (by norm_num) (by norm_num),
    cut_eval (z := 1),cut_eval (z := 5/3),cut_eval (z := 4)] <;>
    norm_num [pa,pb,rateD]
  rw [log_div (by norm_num) (by norm_num),log4]
  linarith only [fee_short,log_two_gt_d9,log_three_lt_d9,log_five_gt_d9]

theorem two_D3_long :
    3*rateD false + 0.3081 < atTwo (fee false) 0 (5/2) (1/2) + 2/13*(1/2) := by
  rw [atTwo_zero _ _ _ (by norm_num)]
  norm_num [joint,rateD]

theorem two_D4_short :
    4*rateD true + 0.3065 < atTwo (fee true) (7/8) 3 1 := by
  have h := (enclose 12 7 538996500 538996502 (by decide) (by decide +kernel)).1
  rw [atTwo,pairInt_eq (by norm_num) (by norm_num),
    cut_eval (z := 1),cut_eval (z := 12/7),cut_eval (z := 4)] <;>
    norm_num [pa,pb,rateD]
  norm_num at h
  linarith only [h,fee_short,log4,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9]

theorem two_D4_long :
    4*rateD false + 0.3097 < atTwo (fee false) (1/2) 3 1 := by
  rw [atTwo,pairInt_eq (by norm_num) (by norm_num),
    cut_eval (z := 1),cut_eval (z := 2),cut_eval (z := 5)] <;>
    norm_num [pa,pb,rateD]
  linarith only [fee_long,log4,log_two_lt_d9,log_two_gt_d9,log_five_gt_d9]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Choices of local tests. All amounts are in units of log p.
-/

noncomputable section
namespace OrderTriple

inductive Cover
  | D | X
  deriving DecidableEq

/-- A test of a given flag height, with contact and first-order bounds c,d.
The final argument is a lower bound for the net gain after the flag fee. -/
inductive Offer (s c d : ℝ) : Cover → ℕ → ℝ → Prop
  | isoD {p : ℕ} {w g : ℝ} (hw : 0 ≤ w) (h : g ≤ gainD s w c d) : Offer s c d .D p g
  | isoX {p : ℕ} {w g : ℝ} (hw : 0 ≤ w) (h : g ≤ gainX s w c d) : Offer s c d .X p g
  | two {w g : ℝ} (hw : 0 ≤ w) (hc : 2*w ≤ c)
      (h : g ≤ atTwo s w c d) : Offer s c d .D 2 g
  | three {w g : ℝ} (hw : 0 ≤ w) (hc : 2*w ≤ c)
      (h : g ≤ atThree s w c d) : Offer s c d .D 3 g
  | fourth {w g Δ : ℝ} (hw : 0 ≤ w) (hc : 2*w ≤ c)
      (hf : Fourth w c d Δ) (h : g ≤ atTwo s w c d + 2/13*Δ) : Offer s c d .D 2 g
  | fourthZero {g : ℝ} (hc : 0 ≤ c)
      (h : ∀ δ ≥ d, g ≤ atTwo s 0 c δ + 2/13*upper (1/4) 0 c δ) : Offer s c d .D 2 g
  | twoX {g ℓ : ℝ} (hd : d = -ℓ) (hl : 0 ≤ ℓ) (h : g ≤ offX2 ℓ) : Offer s c d .X 2 g
  | threeX {g ℓ : ℝ} (hd : d = -ℓ) (hl : 0 ≤ ℓ) (h : g ≤ offX3 ℓ) : Offer s c d .X 3 g

namespace Offer
variable {s c d g g' : ℝ} {p : ℕ} {i : Cover}

lemma mono (h : Offer s c d i p g) (hg : g' ≤ g) : Offer s c d i p g' := by
  cases h with
  | isoD hw h => exact .isoD hw (hg.trans h)
  | isoX hw h => exact .isoX hw (hg.trans h)
  | two hw hc h => exact .two hw hc (hg.trans h)
  | three hw hc h => exact .three hw hc (hg.trans h)
  | fourth hw hc hf h => exact .fourth hw hc hf (hg.trans h)
  | fourthZero hc h => exact .fourthZero hc (fun δ hδ => hg.trans (h δ hδ))
  | twoX hd hl h => exact .twoX hd hl (hg.trans h)
  | threeX hd hl h => exact .threeX hd hl (hg.trans h)

lemma trivial (i : Cover) (s : ℝ) (p : ℕ) : Offer s 0 0 i p 0 := by
  cases i
  · exact .isoD (w := 0) le_rfl (by simpa using (zeroD s (ℓ := 0) le_rfl).ge)
  · exact .isoX (w := 0) le_rfl (by simpa using (zeroX s (ℓ := 0) le_rfl).ge)

lemma half_D3 (s : ℝ) : Offer s 0 (-1/2) .D 3 (-7/78) :=
  .three (w := 0) le_rfl (by norm_num) (zeroD3_half s).ge

lemma half_X3 (s : ℝ) : Offer s 0 (-1/2) .X 3 (-5/36) :=
  .threeX (by norm_num : (-1:ℝ)/2 = -(1/2)) (by norm_num) zeroX3_half.ge

lemma off_D2 (s : ℝ) : Offer s 0 (-2/3) .D 2 (4/13-1/3) :=
  .fourthZero le_rfl (by
    intro δ hδ
    linarith only [zeroD2_half s hδ])

lemma off_X2 (s : ℝ) : Offer s 0 (-1) .X 2 (1/6-1/3) :=
  .twoX rfl (by norm_num) (by linarith only [zeroX2_measured])

lemma unmeasured_X2 (s : ℝ) {m : ℕ} (hm : 3 ≤ m) :
    Offer s 0 (-(max 1 (2-(m:ℝ)/4))) .X 2 (-7/24) :=
  .twoX rfl (le_max_of_le_left zero_le_one) (zeroX2_unmeasured hm)

lemma unmeasured_X (s : ℝ) (p : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    Offer s 0 (-(max 0 (1-(m:ℝ)/4))) .X p (-(if m = 3 then 3 else 0)/24) :=
  .isoX le_rfl (off_gainX s hm).ge

lemma measured_D (p : ℕ) (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    Offer (fee j) (m/2) (m/2-1) .D p
      (m*rateD j - (if m = 3 then 3 else 0)*lossD j) :=
  .isoD (weightD_le j hm).1 (order_gainD j hm).le

end Offer
end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Dihedral local savings on both measured branches, at every order.
-/

noncomputable section
namespace OrderTriple

def twoSave (j : Bool) := if j then (0.2383 : ℝ) else 0.3081

def extra (j : Bool) := if j then (1/2 : ℝ) else 0

def contact3 (j : Bool) (b : ℝ) := b - 1/2 - 2*extra j

def der3 (j : Bool) (b : ℝ) := max (contact3 j b - 1) (-1/2)

lemma contact3_nonneg {b : ℝ} (j : Bool) (hb : 3/2 ≤ b) : 0 ≤ contact3 j b := by
  cases j <;> norm_num [contact3,extra] <;> linarith

lemma der3_eq {b : ℝ} (j : Bool) (hb : 2 ≤ b) : der3 j b = contact3 j b - 1 := by
  apply max_eq_left
  cases j <;> norm_num [contact3,extra] <;> linarith

theorem Offer.measured_D2 (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    Offer (fee j) (1+(m:ℝ)/2) (1+(m:ℝ)/2-2) .D 2 (m*rateD j + twoSave j) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    rw [Nat.cast_ofNat,show (1:ℝ)+3/2 = 5/2 by norm_num,show (5:ℝ)/2-2=1/2 by norm_num]
    cases j
    · exact .fourth (by norm_num) (by norm_num) fourth_long two_D3_long.le
    · exact .fourth (by norm_num) (by norm_num) fourth_short two_D3_short.le
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    linarith
  rw [show 1+(m:ℝ)/2-2=1+((m:ℝ)-4)/2 by ring,
    show 1+(m:ℝ)/2=3+((m:ℝ)-4)/2 by ring]
  cases j
  · have hh := atTwo_inc (fee false) (1/2) 3 1 (u := 0.34) (by norm_num) (by norm_num) hx
    refine .two (by positivity) (by linarith) (le_trans ?_ hh)
    change (m:ℝ) * rateD false + 0.3081 ≤ _
    have hf : rateD false = 0.05112 := rfl
    have ht := two_D4_long
    rw [hf] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1long.le hx]
  · have hh := atTwo_inc (fee true) (7/8) 3 1 (u := 0.50) (by norm_num) (by norm_num) hx
    refine .two (by positivity) (by linarith) (le_trans ?_ hh)
    change (m:ℝ) * rateD true + 0.2383 ≤ _
    have hf : rateD true = 0.12199 := rfl
    have ht := two_D4_short
    rw [hf] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1short.le hx]

lemma three_D4 (j : Bool) :
    4 * rateD j - 7/78 - extra j ≤ atThree (fee j) 0 (contact3 j 2) (contact3 j 2-1) := by
  rw [atThree_zero _ _ _ (contact3_nonneg j (by norm_num))]
  cases j <;> norm_num [rateD,extra,contact3,joint]

lemma three_D3 (j : Bool) :
    3 * rateD j - 7/78 - extra j ≤ atThree (fee j) 0 (contact3 j (3/2)) (der3 j (3/2)) := by
  rw [atThree_zero _ _ _ (contact3_nonneg j le_rfl)]
  cases j <;> norm_num [der3,rateD,extra,contact3,joint]

theorem Offer.measured_D3 (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    Offer (fee j) (contact3 j (m/2)) (der3 j (m/2)) .D 3 (m*rateD j - 7/78 - extra j) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    rw [Nat.cast_ofNat]
    exact .three (w := 0) le_rfl (by rw [mul_zero]; exact contact3_nonneg j le_rfl) (three_D3 j)
  have h₀ : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by linarith
  have hc := contact3_nonneg j (show (3:ℝ)/2 ≤ 2 by norm_num)
  rw [der3_eq j (by linarith),
      show contact3 j ((m:ℝ)/2) - 1 = contact3 j 2-1+((m:ℝ)-4)/2 by unfold contact3; ring,
      show contact3 j ((m:ℝ)/2) = contact3 j 2+((m:ℝ)-4)/2 by unfold contact3; ring]
  have ht := three_D4 j
  cases j
  · have hh := atThree_inc (fee false) 0 (contact3 false 2) (contact3 false 2 - 1)
      (u := 0.34) (by norm_num) (by norm_num) hx
    refine .three (by positivity) (by linarith) (le_trans ?_ hh)
    rw [show rateD false = 0.05112 by rfl] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1long.le hx]
  · have hh := atThree_inc (fee true) 0 (contact3 true 2) (contact3 true 2 - 1)
      (u := 0.50) (by norm_num) (by norm_num) hx
    refine .three (by positivity) (by linarith) (le_trans ?_ hh)
    rw [show rateD true = 0.12199 by rfl] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1short.le hx]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Order gains on the four branches of X.
-/

noncomputable section
namespace OrderTriple
open Real

def tx (j : Bool) := if j then (0.30977 : ℝ) else 0.15530
def wx1 (j : Bool) := if j then (0.48 : ℝ) else 0.37
def bx3 (j : Bool) := if j then (0.226 : ℝ) else 0.2855
def wx3 (j : Bool) := if j then (1/2 : ℝ) else 3/4

lemma tx_bound (j : Bool) : tx j ≤ gainX (fee j) (wx1 j) 1 1 := by
  cases j
  · change 0.15530 ≤ gainX (fee false) 0.37 1 1
    linarith only [rowX1long]
  · change 0.30977 ≤ gainX (fee true) 0.48 1 1
    linarith only [rowX1short]

lemma bx3_bound (j : Bool) :
    bx3 j ≤ gainX (fee j) (wx3 j) (contact3 j 3) (contact3 j 3 - 1) := by
  cases j
  · change 0.2855 ≤ gainX (fee false) (3/4) (3-1/2-2*0) (3-1/2-2*0-1)
    rw [gainX_cuts,cut_eval (z := 2),cut_eval (z := 4)] <;> norm_num
    linarith only [fee_long,log_two_gt_d9,log4]
  · change 0.226 ≤ gainX (fee true) (1/2) (3-1/2-2*(1/2)) (3-1/2-2*(1/2)-1)
    rw [gainX_cuts,cut_eval (z := 1),cut_eval (z := 4)] <;> norm_num
    linarith only [fee_short]

lemma gx_start (s : ℝ) : gainX s 0 1 0 = 0 := by
  rw [gainX_cuts (by norm_num),cut_zero (by norm_num) (by norm_num),
    cut_zero (by norm_num) (by norm_num)]
  norm_num

theorem Offer.measured_X2 (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    Offer (fee j) (m-2) (m-3) .X 2 ((m-3)*tx j) := by
  have hx : 0 ≤ (m:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hu : 0 ≤ wx1 j := by cases j <;> norm_num [wx1]
  have h := gainX_inc (s := fee j) (w := 0) (c := 1) (d := 0) (u := wx1 j) (by norm_num) hx
  rw [gx_start,zero_add,zero_add,zero_add,show 1+((m:ℝ)-3)=m-2 by ring] at h
  exact .isoX (mul_nonneg hx hu) ((mul_le_mul_of_nonneg_left (tx_bound j) hx).trans h)

theorem Offer.measured_X3 (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    Offer (fee j) (contact3 j m) (der3 j m) .X 3 (bx3 j+(m-3)*tx j) := by
  have hx : 0 ≤ (m:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hu : 0 ≤ wx1 j := by cases j <;> norm_num [wx1]
  have hw : 0 ≤ wx3 j := by cases j <;> norm_num [wx3]
  have h := gainX_inc (s := fee j) (w := wx3 j) (c := contact3 j 3) (d := contact3 j 3-1)
    (u := wx1 j) (by linarith) hx
  rw [show contact3 j 3-1+((m:ℝ)-3) = contact3 j m-1 by unfold contact3; ring,
    show contact3 j 3+((m:ℝ)-3) = contact3 j m by unfold contact3; ring] at h
  rw [der3_eq j (by linarith)]
  exact .isoX (by positivity) ((add_le_add (bx3_bound j)
    (mul_le_mul_of_nonneg_left (tx_bound j) hx)).trans h)

def rawX (j : Bool) (m : ℕ) := gainX (fee j) (wX j m) m (m-1)

theorem Offer.measured_X (j : Bool) (p : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    Offer (fee j) m (m-1) .X p (rawX j m) :=
  .isoX (weightX_le j hm).1 le_rfl

def xAway (p : ℕ) : ℝ := if p = 2 then 1/6 else if p = 3 then -5/36 else 0

def xNear (j : Bool) (p m : ℕ) : ℝ :=
  if p = 2 then 1/6 + (m-3)*tx j else
  if p = 3 then extra j + (bx3 j + (m-3)*tx j) else rawX j m

theorem xNear_two {m : ℕ} (hm : 3 ≤ m) :
    m*0.10729 - (3*0.10729-1/6) ≤
      (xNear true 2 m + xNear false 2 m + 2*xAway 2)/4 := by
  have hx : (3:ℝ) ≤ m := by exact_mod_cast hm
  norm_num [xNear,xAway,tx]
  linarith only [hx]

theorem xNear_three {m : ℕ} (hm : 3 ≤ m) :
    m*0.10729 - 5/36 ≤ (xNear true 3 m + xNear false 3 m + 2*xAway 3)/4 := by
  have hx : (3:ℝ) ≤ m := by exact_mod_cast hm
  norm_num [xNear,xAway,tx,bx3,extra]
  linarith only [hx]

theorem xNear_large {m p : ℕ} (hm : 3 ≤ m) (hp : 5 ≤ p) :
    m*0.10729 - (if m = 3 then 3 else 0)*0.00720 ≤
      (xNear true p m + xNear false p m + 2*xAway p)/4 := by
  simp only [xNear,xAway,ite_eq_right (show p ≠ 2 by omega),
    ite_eq_right (show p ≠ 3 by omega),mul_zero,add_zero]
  exact (order_gainX hm).le

end OrderTriple
end
