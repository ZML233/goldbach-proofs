import Conjectures.Erdos.P114.M0519
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP
def quinticQuarterTest (r y x h : ℝ) : ℝ :=
  let A := 2*h*r*y
  let B := 4*h^4
  (r*y)^2 - y/432 - max (A+B/2) (A/2+B)/4 - h^2/12 + 4*r*x*h^3 - 4*h^6
def quinticQuarterHeight (r y x : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ), if 0 < quinticQuarterTest r y x h then (1:ℝ≥0∞) else 0
def quinticOppositeHeights (r y x : ℝ) : ℝ≥0∞ :=
  quinticQuarterHeight r y x + quinticQuarterHeight r y (-x)
private theorem projection_lower (X Y s k : ℝ) (hs : s^2+k^2=1) :
    -max (|X| + |Y| / 2) (|X| / 2+|Y|) ≤ X*s+Y*k := by
  have hab : (X*s+Y*k)^2 ≤ X^2+Y^2 := by
    have he : (X*s+Y*k)^2+(X*k-Y*s)^2 = (X^2+Y^2)*(s^2+k^2) := by ring
    rw [hs,mul_one] at he
    linarith only [he,sq_nonneg (X*k-Y*s)]
  have bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b≤a) :
      a^2+b^2 ≤ (a+b/2)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hle) hb,sq_nonneg b]
  rcases le_total |Y| |X| with h|h
  · have H := bound |X| |Y| (abs_nonneg X) (abs_nonneg Y) h
    rw [sq_abs,sq_abs] at H
    have hm := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤|X| + |Y| / 2)).mp
      ((sq_abs (X*s+Y*k)).le.trans (hab.trans H))
    exact (neg_le_neg (le_max_left _ _)).trans (abs_le.mp hm).1
  · have H := bound |Y| |X| (abs_nonneg Y) (abs_nonneg X) h
    rw [sq_abs,sq_abs,add_comm (Y^2),add_comm |Y|] at H
    have hm := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤|X| / 2+|Y|)).mp
      ((sq_abs (X*s+Y*k)).le.trans (hab.trans H))
    exact (neg_le_neg (le_max_right _ _)).trans (abs_le.mp hm).1
private theorem quarter_signed_lower (α β f θ h : ℝ) (hf : f∈Icc (0:ℝ) (1/4)) :
    let c := Real.sin (2*θ+α+β)
    let y := Real.sin (5*θ+α)
    let k := Real.cos (5*θ+α)
    let A := 2*|h| * |c| * |y|
    let B := 4*h^4
    (|c| * |y|)^2-|y| / 432-max (A+B/2) (A/2+B)/4-h^2/12+4*h^3*c*k-4*h^6 ≤
      cubicPhaseTest 5 α β f 1 θ h := by
  dsimp only
  let c := Real.sin (2*θ+α+β)
  let y := Real.sin (5*θ+α)
  let j := Real.sin (3*θ+α)
  let s := Real.sin (2*θ)
  let k := Real.cos (2*θ)
  let X := 2*h*y*c
  let Y := 4*h^4
  let M := max (|X| + |Y| / 2) (|X| / 2+|Y|)
  have hM : 0≤M := (by positivity : 0≤|X| + |Y| / 2).trans (le_max_left _ _)
  have him := projection_lower X Y s k (Real.sin_sq_add_cos_sq (2*θ))
  have hlin : -M/4 ≤ f*(X*s+Y*k) := by
    nlinarith only [mul_le_mul_of_nonneg_left him hf.1, mul_le_mul_of_nonneg_right hf.2 hM]
  have hj : |j|≤1 := Real.abs_sin_le_one _
  have hj₃ : |j^3|≤1 := by simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 3
  have hf₃ := pow_le_pow_left₀ hf.1 hf.2 3
  have hterm : |f^3*y*j^3| ≤ (1/4)^3*|y| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hf.1 3)]
    calc
      _ ≤ (f^3 * |y|) * 1 := mul_le_mul_of_nonneg_left hj₃ (mul_nonneg (pow_nonneg hf.1 _) (abs_nonneg y))
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_right hf₃ (abs_nonneg y)
  have hj₂ : j^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 2
  have hfj : f^2*j^2 ≤ (1/4)^2 := by
    calc
      _ ≤ f^2*1 := mul_le_mul_of_nonneg_left hj₂ (sq_nonneg f)
      _ ≤ _ := by simpa only [mul_one] using pow_le_pow_left₀ hf.1 hf.2 2
  have hquad := mul_le_mul_of_nonneg_left hfj (sq_nonneg h)
  have hrepr : cubicPhaseTest 5 α β f 1 θ h = (|c| * |y|)^2+
      4/27*(f^3*y*j^3)+f*(X*s+Y*k)+h^2*f^2*s^2-4/3*h^2*f^2*j^2+
      4*h^3*c*Real.cos (5*θ+α)-4*h^6 := by
    rw [mul_pow,sq_abs,sq_abs]
    norm_num [cubicPhaseTest,X,Y,c,y,j,s,k]; ring
  have hX : |X| = 2 * |h| * |c| * |y| := by
    norm_num [X, abs_mul]; ring
  have hY : |Y|=4*h^4 := abs_of_nonneg (by dsimp [Y]; positivity)
  change -max (|X| + |Y| / 2) (|X| / 2+|Y|)/4 ≤ _ at hlin
  rw [hX,hY] at hlin
  rw [hrepr]
  nlinarith only [hlin,(abs_le.mp hterm).1,hquad,
    mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg f)) (sq_nonneg s)]
private theorem indicator_mono {a b : ℝ} (h : a≤b) :
    (if 0<a then (1:ℝ≥0∞) else 0) ≤ (if 0<b then 1 else 0) := by
  by_cases ha : 0 < a
  · simp only [ite_eq_left ha, ite_eq_left (ha.trans_le h), le_refl]
  · simp only [ite_eq_right ha, zero_le]
theorem quintic_quarter_opposite_lower (α β f θ : ℝ) (hf : f∈Icc (0:ℝ) (1/4)) :
    quinticOppositeHeights |Real.sin (2*θ+α+β)| |Real.sin (5*θ+α)| |Real.cos (5*θ+α)| ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
  let c := Real.sin (2*θ+α+β)
  let y := Real.sin (5*θ+α)
  let k := Real.cos (5*θ+α)
  let F := fun h : ℝ => if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0
  change quinticOppositeHeights |c| |y| |k| ≤ ∫⁻ h : ℝ, F h
  rw [←lintegral_Ioi_add_comp_neg F]
  have hh (t : ℝ) (ht : 0<t) :
      quinticQuarterTest |c| |y| (if 0≤c*k then |k| else -|k|) t ≤ cubicPhaseTest 5 α β f 1 θ t ∧
      quinticQuarterTest |c| |y| (if 0≤c*k then -|k| else |k|) t ≤ cubicPhaseTest 5 α β f 1 θ (-t) := by
    let G (v : ℝ) :=
      let A := 2 * |v| * |c| * |y|
      let B := 4 * v^4
      (|c| * |y|)^2 - |y| / 432 - max (A+B/2) (A/2+B)/4 - v^2/12 + 4*v^3*c*k - 4*v^6
    have p : G t ≤ cubicPhaseTest 5 α β f 1 θ t := quarter_signed_lower α β f θ t hf
    have m : G (-t) ≤ cubicPhaseTest 5 α β f 1 θ (-t) := quarter_signed_lower α β f θ (-t) hf
    dsimp only [G] at p m
    rw [abs_of_pos ht] at p
    rw [abs_neg,abs_of_pos ht,neg_sq,show (-t)^4=t^4 by ring,
      show (-t)^6=t^6 by ring,show (-t)^3= -t^3 by ring] at m
    have H := abs_mul c k
    unfold quinticQuarterTest
    by_cases hc : 0≤c*k
    · simp only [ite_eq_left hc]
      rw [abs_of_nonneg hc] at H
      constructor
      · nlinarith only [p,congrArg (fun z : ℝ => 4*t^3*z) H]
      · nlinarith only [m,congrArg (fun z : ℝ => 4*t^3*z) H]
    · simp only [ite_eq_right hc]
      rw [abs_of_neg (lt_of_not_ge hc)] at H
      constructor
      · nlinarith only [p,congrArg (fun z : ℝ => 4*t^3*z) H]
      · nlinarith only [m,congrArg (fun z : ℝ => 4*t^3*z) H]
  unfold quinticOppositeHeights quinticQuarterHeight
  by_cases hc : 0≤c*k
  · apply add_le_add <;> apply setLIntegral_mono' measurableSet_Ioi <;> intro t ht
    · exact indicator_mono (by simpa only [ite_eq_left hc] using (hh t ht).1)
    · exact indicator_mono (by simpa only [ite_eq_left hc] using (hh t ht).2)
  · rw [add_comm]
    apply add_le_add <;> apply setLIntegral_mono' measurableSet_Ioi <;> intro t ht
    · exact indicator_mono (by simpa only [ite_eq_right hc] using (hh t ht).1)
    · exact indicator_mono (by simpa only [ite_eq_right hc] using (hh t ht).2)
theorem quintic_quarter_four_heights (α β f : ℝ) (hf : f ∈ Icc (0 : ℝ) (1/4)) :
    (∫⁻ θ in Icc (0 : ℝ) (Real.pi/2),
      let r := |Real.sin (2*θ+α+β)|
      let y := |Real.sin (5*θ+α)|
      let x := |Real.cos (5*θ+α)|
      quinticOppositeHeights r y x + quinticOppositeHeights r x y) ≤
      quinticPhaseArea α β f 1 := by
  let F := fun θ : ℝ => ∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1 : ℝ≥0∞) else 0
  have hm : Measurable F := by
    have hc : Continuous (fun v : ℝ × ℝ => cubicPhaseTest 5 α β f 1 v.1 v.2) := by
      unfold cubicPhaseTest
      fun_prop
    exact (Measurable.ite (isOpen_lt continuous_const hc).measurableSet
      (measurable_const (a := (1 : ℝ≥0∞))) (measurable_const (a := (0 : ℝ≥0∞)))).lintegral_prod_right
  calc
    _ ≤ ∫⁻ θ in Icc (0 : ℝ) (Real.pi/2), F θ + F (θ+Real.pi/2) := by
      apply lintegral_mono
      intro θ
      apply add_le_add (quintic_quarter_opposite_lower α β f θ hf)
      have hh := quintic_quarter_opposite_lower α β f (θ+Real.pi/2) hf
      rwa [show 2*(θ+Real.pi/2)+α+β=(2*θ+α+β)+Real.pi by ring, Real.sin_add_pi,abs_neg,
        show 5*(θ+Real.pi/2)+α=(5*θ+α+Real.pi/2)+2*Real.pi by ring,
        Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_add_pi_div_two,
        Real.cos_add_pi_div_two,abs_neg] at hh
    _ = _ := by
      rw [lintegral_add_left hm, ←lintegral_Icc_double _ (Real.pi/2) (by positivity),
        show 2*(Real.pi/2)=Real.pi by ring]
      rfl
end EHP
