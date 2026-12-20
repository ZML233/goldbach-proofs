import Mathlib

section SN15Abel
/- On the logarithmic axis, replace the weight on each unit prime interval by
   its right endpoint value. The resulting error telescopes, independently
   of the oscillation frequency. -/
namespace TriangleSN15.Prime
open MeasureTheory Finset
noncomputable section

theorem complex_abel {f : ℕ → ℂ} {w : ℕ → ℝ} {M : ℝ} {n : ℕ}
    (hf : ∀ k ≤ n, ‖∑ j ∈ range k, f j‖ ≤ M)
    (hw : 0 ≤ w) (ha : Antitone w) :
    ‖∑ j ∈ range n, f j * (w j : ℂ)‖ ≤ 2 * M * w 0 := by
  have hr (k : ℕ) (hk : k ≤ n) : |∑ j ∈ range k, (f j).re| ≤ M := by
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (hf k hk)
  have hi (k : ℕ) (hk : k ≤ n) : |∑ j ∈ range k, (f j).im| ≤ M := by
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (hf k hk)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.re_sum, Complex.im_sum]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]
  refine (add_le_add (abs_sum_mul_le_mul_of_abs_sum_range_le hr hw (ha.antitoneOn _))
    (abs_sum_mul_le_mul_of_abs_sum_range_le hi hw (ha.antitoneOn _))).trans ?_
  exact le_of_eq (by ring)

def wt (x : ℝ) : ℝ := Real.exp (-x / 2)
def mesh (a k : ℕ) := Real.log ((a:ℝ) + k)

theorem wt_anti : Antitone wt := by
  intro x y h
  exact Real.exp_le_exp.mpr (by linarith : -y/2 ≤ -x/2)

theorem mesh_mono {a : ℕ} (ha : 0 < a) : Monotone (mesh a) := by
  intro i j hij
  apply Real.log_le_log (by positivity : 0 < (a:ℝ) + i)
  gcongr

theorem cell_error {a : ℕ} (ha : 0 < a) (k : ℕ) {f : ℝ → ℂ}
    (hc : Continuous f) (hn : ∀ t, ‖f t‖ ≤ Real.exp t) :
    ‖(∫ t in mesh a k..mesh a (k+1), f t) * (wt (mesh a (k+1)) : ℂ) -
      (∫ t in mesh a k..mesh a (k+1), f t * (wt t : ℂ))‖ ≤
        wt (mesh a k) - wt (mesh a (k+1)) := by
  have hwt : Continuous wt := by unfold wt; fun_prop
  have hlo := mesh_mono ha (Nat.le_succ k)
  have he : (∫ t in mesh a k..mesh a (k+1), Real.exp t) = 1 := by
    rw [integral_exp]
    unfold mesh
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)]
    push_cast
    ring
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub
      ((show Continuous (fun x => f x * (wt (mesh a (k+1)) : ℂ)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t => f t * (wt t : ℂ)) by fun_prop).intervalIntegrable _ _)]
  let D := wt (mesh a k) - wt (mesh a (k+1))
  calc
    _ ≤ ∫ t in mesh a k..mesh a (k+1), Real.exp t * D := by
      apply intervalIntegral.norm_integral_le_of_norm_le hlo _
        ((Real.continuous_exp.mul continuous_const).intervalIntegrable _ _)
      filter_upwards with t ht
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (wt_anti ht.2))]
      apply mul_le_mul (hn t) _ (by linarith [wt_anti ht.2]) (Real.exp_pos t).le
      change -(wt (mesh a (k+1)) - wt t) ≤ wt (mesh a k) - wt (mesh a (k+1))
      linarith [wt_anti ht.1.le]
    _ = _ := by rw [intervalIntegral.integral_mul_const, he, one_mul]

theorem weighted_error {a : ℕ} (ha : 0 < a) (n : ℕ) (p : ℕ → ℂ) (M : ℝ)
    {f : ℝ → ℂ} (hc : Continuous f) (hn : ∀ t, ‖f t‖ ≤ Real.exp t)
    (hp : ∀ k ≤ n, ‖(∑ j ∈ range k, p j) -
      (∫ t in mesh a 0..mesh a k, f t)‖ ≤ M) :
    ‖(∑ j ∈ range n, p j * (wt (mesh a (j+1)) : ℂ)) -
      (∫ t in mesh a 0..mesh a n, f t * (wt t : ℂ))‖ ≤
        (2 * M + 1) * wt (mesh a 0) := by
  let w := fun j => wt (mesh a j)
  let u := fun j => ∫ t in mesh a j..mesh a (j+1), f t
  let v := fun j => ∫ t in mesh a j..mesh a (j+1), f t * (wt t : ℂ)
  have hw (j) : 0 ≤ w j := (Real.exp_pos _).le
  have hwa : Antitone w := wt_anti.comp_monotone (mesh_mono ha)
  have hu (k) : ∑ j ∈ range k, u j = ∫ t in mesh a 0..mesh a k, f t :=
    intervalIntegral.sum_integral_adjacent_intervals (a := mesh a)
      (fun _ _ => hc.intervalIntegrable _ _)
  have hv : ∑ j ∈ range n, v j = ∫ t in mesh a 0..mesh a n, f t * (wt t : ℂ) :=
    intervalIntegral.sum_integral_adjacent_intervals (a := mesh a)
      (fun _ _ => (show Continuous (fun t => f t * (wt t : ℂ)) by
        unfold wt; fun_prop).intervalIntegrable _ _)
  have hmain : ‖∑ j ∈ range n, (p j - u j) * (w (j+1) : ℂ)‖ ≤ 2*M*w 1 := by
    apply complex_abel (w := fun j => w (j+1))
    · intro k hk
      rw [sum_sub_distrib, hu]
      exact hp k hk
    · exact fun j => hw _
    · exact fun _ _ hij => hwa (Nat.succ_le_succ hij)
  have htail : ‖∑ j ∈ range n, (u j * (w (j+1) : ℂ) - v j)‖ ≤ w 0 := by
    apply (norm_sum_le _ _).trans
    refine le_trans (b := ∑ j ∈ range n, (w j - w (j+1))) ?_ ?_
    · exact sum_le_sum fun j _ => cell_error ha j hc hn
    · simp_rw [← neg_sub (w (_+1)) (w _)]
      rw [sum_neg_distrib, sum_range_sub]
      linarith [hw n]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hp 0 (Nat.zero_le _))
  rw [← hv]
  simp_rw [sub_mul, sum_sub_distrib] at hmain
  rw [sum_sub_distrib] at htail
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range n, u j * (w (j+1) : ℂ)) _).trans ?_
  refine (add_le_add hmain htail).trans ?_
  change 2*M*w 1 + w 0 ≤ (2*M+1)*w 0
  nlinarith [hwa (show 0 ≤ (1:ℕ) by decide)]

end
end TriangleSN15.Prime
end SN15Abel


section SN15Dyadic
/- Finite dyadic maximal inequality for complex interval masses.
   F can have jumps. Only its oscillation on the finest cells is needed. -/
namespace TriangleSN15.Dyadic
open Finset
noncomputable section

def step (h : ℝ) (r : ℕ) : ℝ := h / 2^r
def pt (z h : ℝ) (r p : ℕ) : ℝ := z + p * step h r
def cell (F : ℝ → ℂ) (h : ℝ) (r p : ℕ) (z : ℝ) : ℝ :=
  ‖F (pt z h r (p+1)) - F (pt z h r p)‖^2
def layer (F : ℝ → ℂ) (h : ℝ) (r : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ range (2^r), cell F h r p z
def total (F : ℝ → ℂ) (h : ℝ) (R : ℕ) (z : ℝ) : ℝ :=
  ∑ r ∈ range (R+1), layer F h r z
def boundSq (F : ℝ → ℂ) (h δ : ℝ) (R : ℕ) (z : ℝ) : ℝ :=
  8 * (((R:ℝ)+1) * total F h R z + δ^2)

theorem layer_nonneg (F : ℝ → ℂ) (z h : ℝ) (r : ℕ) : 0 ≤ layer F h r z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem boundSq_nonneg (F : ℝ → ℂ) (z h δ : ℝ) (R : ℕ) :
    0 ≤ boundSq F h δ R z := by
  have ht : 0 ≤ total F h R z := sum_nonneg fun r _ => layer_nonneg F z h r
  unfold boundSq
  positivity

theorem cell_le (F : ℝ → ℂ) (z h : ℝ) {r p : ℕ} (hp : p < 2^r) :
    ‖F (pt z h r (p+1)) - F (pt z h r p)‖ ≤ Real.sqrt (layer F h r z) := by
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f := fun q => cell F h r q z) (fun _ _ => sq_nonneg _)
    (mem_range.mpr hp)

theorem even_pt (z h : ℝ) (r p : ℕ) : pt z h (r+1) (2*p) = pt z h r p := by
  unfold pt step
  push_cast
  rw [pow_succ]
  ring

/-- The interval from the origin to a grid point needs at most one cell per level. -/
theorem grid_prefix (F : ℝ → ℂ) (z h : ℝ) (R : ℕ) (p : ℕ) (hp : p ≤ 2^R) :
    ‖F (pt z h R p) - F z‖ ≤ ∑ r ∈ range (R+1), Real.sqrt (layer F h r z) := by
  induction R generalizing p with
  | zero =>
    rw [sum_range_one]
    have hp' : p ≤ 1 := by simpa using hp
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · simp [pt, Real.sqrt_nonneg]
    · simpa only [pt, Nat.cast_zero, zero_mul, add_zero] using
        cell_le F z h (r := 0) (p := 0) (by simp)
  | succ r ih =>
    rw [sum_range_succ]
    rw [pow_succ] at hp
    let q := p / 2
    have hq : q ≤ 2^r := by unfold q; omega
    have hprev := ih q hq
    rcases show p = 2*q ∨ p = 2*q+1 by unfold q; omega with he | ho
    · rw [he, even_pt]
      exact hprev.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · have hd := cell_le F z h (r := r+1) (p := 2*q) (by rw [pow_succ]; omega)
      rw [ho]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (F (pt z h (r+1) (2*q))) _).trans ?_
      rw [add_comm (∑ i ∈ range (r+1), _)]
      apply add_le_add hd
      rwa [even_pt]

theorem grid_approx {z h x : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc z (z+h)) (R : ℕ) :
    ∃ p ≤ 2^R, |x - pt z h R p| ≤ step h R := by
  have hd : 0 < step h R := by unfold step; positivity
  let a := (x-z) / step h R
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hu : a ≤ ((2^R:ℕ):ℝ) := by
    apply (div_le_iff₀ hd).mpr
    push_cast
    unfold step
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith [hx.2]
  refine ⟨⌊a⌋₊, ?_, ?_⟩
  · exact_mod_cast (Nat.floor_le ha).trans hu
  · have hl := (le_div_iff₀ hd).mp (Nat.floor_le ha)
    have ht := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one a)
    unfold pt
    rw [abs_le]
    constructor <;> linarith

/-- The endpoint values may be either one-sided version of a cumulative sum.
    This covers closed intervals even when the measure has atoms. -/
theorem interval_sq (F : ℝ → ℂ) {z h δ : ℝ} (R : ℕ) (hh : 0 < h)
    (a b : ℝ) (ha : a ∈ Set.Icc z (z+h)) (hb : b ∈ Set.Icc z (z+h))
    (A B : ℂ)
    (hA : ∀ x : ℝ, |a-x| ≤ step h R → ‖A - F x‖ ≤ δ)
    (hB : ∀ x : ℝ, |b-x| ≤ step h R → ‖B - F x‖ ≤ δ) :
    ‖B-A‖^2 ≤ boundSq F h δ R z := by
  let S := ∑ r ∈ range (R+1), Real.sqrt (layer F h r z)
  have endpoint (x : ℝ) (hx : x ∈ Set.Icc z (z+h)) (X : ℂ)
      (hX : ∀ y : ℝ, |x-y| ≤ step h R → ‖X - F y‖ ≤ δ) :
      ‖X - F z‖ ≤ δ + S := by
    obtain ⟨p,hp,hd⟩ := grid_approx hh hx R
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (pt z h R p)) _).trans
      (add_le_add (hX _ hd) (grid_prefix F z h R p hp))
  have hAB : ‖B-A‖ ≤ (δ+S) + (δ+S) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F z) _).trans ?_
    rw [norm_sub_rev (F z) A]
    exact add_le_add (endpoint b hb B hB) (endpoint a ha A hA)
  have hS : S^2 ≤ ((R:ℝ)+1) * total F h R z := by
    have hc := sq_sum_le_card_mul_sum_sq (s := range (R+1))
      (f := fun r => Real.sqrt (layer F h r z))
    simpa only [S, total, Real.sq_sqrt (layer_nonneg F z h _), card_range,
      Nat.cast_add, Nat.cast_one] using hc
  unfold boundSq
  nlinarith [pow_le_pow_left₀ (norm_nonneg (B-A)) hAB 2, sq_nonneg (δ-S)]

end
end TriangleSN15.Dyadic
end SN15Dyadic


section SN15Average
/- Passage from fixed-length global mean squares to a common local maximum.
   No supremum of a family of measurable functions is integrated. -/
namespace TriangleSN15.Dyadic
open Finset MeasureTheory
noncomputable section

def incSq (F : ℝ → ℂ) (d z : ℝ) : ℝ := ‖F (z+d) - F z‖^2

theorem translate_cell (F : ℝ → ℂ) (h : ℝ) (r p : ℕ) :
    cell F h r p = fun z => incSq F (step h r) (z + p * step h r) := by
  funext z
  unfold cell pt incSq
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]

theorem layer_mean {F : ℝ → ℂ} {h B : ℝ} {r : ℕ}
    (hi : Integrable (incSq F (step h r)))
    (hb : (∫ z, incSq F (step h r) z) ≤ B * step h r) :
    Integrable (layer F h r) ∧ (∫ z, layer F h r z) ≤ B * h := by
  have hc (p : ℕ) (_ : p ∈ range (2^r)) : Integrable (cell F h r p) := by
    rw [translate_cell]
    exact hi.comp_add_right _
  refine ⟨integrable_finsetSum _ hc, ?_⟩
  unfold layer
  rw [integral_finsetSum _ hc]
  calc
    _ ≤ ∑ _p ∈ range (2^r), B * step h r := by
      apply sum_le_sum
      intro p _
      rw [translate_cell, integral_add_right_eq_self]
      exact hb
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      unfold step
      push_cast
      field_simp

theorem total_mean {F : ℝ → ℂ} {h B : ℝ} {R : ℕ}
    (hf : ∀ r ≤ R, Integrable (incSq F (step h r)) ∧
      (∫ z, incSq F (step h r) z) ≤ B * step h r) :
    Integrable (total F h R) ∧ (∫ z, total F h R z) ≤ ((R:ℝ)+1) * (B*h) := by
  have hr (r : ℕ) (hmem : r ∈ range (R+1)) :=
    (layer_mean (hf r (Nat.le_of_lt_succ (mem_range.mp hmem))).1
      (hf r (Nat.le_of_lt_succ (mem_range.mp hmem))).2)
  have hi := fun r hm => (hr r hm).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold total
  rw [integral_finsetSum _ hi]
  simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using sum_le_sum (fun r hm => (hr r hm).2)

/-- One centre works for every frequency. The loss is quadratic in the
    number of scales. The last term accounts for the finest-cell error. -/
theorem choose_center (K : Finset ℤ) (F : ℤ → ℝ → ℂ) (Z : Set ℝ)
    (hZ : volume Z ≠ 0) (hfin : volume Z ≠ ⊤) (h B δ : ℝ) (R : ℕ)
    (hf : ∀ k ∈ K, ∀ r ≤ R, Integrable (incSq (F k) (step h r)) ∧
      (∫ z, incSq (F k) (step h r) z) ≤ B * step h r) :
    ∃ z ∈ Z, (∑ k ∈ K, boundSq (F k) h δ R z) ≤
      8 * K.card * (((R:ℝ)+1)^2 * B * h * (volume.real Z)⁻¹ + δ^2) := by
  have ht := fun k hk => total_mean (hf k hk)
  let G := fun z => ∑ k ∈ K, total (F k) h R z
  have hi : Integrable G := integrable_finsetSum _ (fun k hk => (ht k hk).1)
  have hn : ∀ z, 0 ≤ G z := fun z =>
    sum_nonneg fun k _ => sum_nonneg fun r _ => layer_nonneg (F k) z h r
  have hs : (∫ z, G z) ≤ (K.card:ℝ) * (((R:ℝ)+1) * (B*h)) := by
    unfold G
    rw [integral_finsetSum K (fun k hk => (ht k hk).1)]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun k hk => (ht k hk).2)
  obtain ⟨z,hz,havg⟩ := exists_le_setAverage hZ hfin hi.integrableOn
  rw [setAverage_eq, smul_eq_mul] at havg
  have hgz := havg.trans (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hi (Filter.Eventually.of_forall hn)).trans hs)
    (by positivity))
  refine ⟨z,hz,?_⟩
  unfold boundSq
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  unfold G at hgz
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hgz (by positivity : (0:ℝ) ≤ R + 1))
      (le_refl ((K.card:ℝ) * δ^2))) (by norm_num : (0:ℝ) ≤ 8))
  exact le_of_eq (by ring)

end
end TriangleSN15.Dyadic
end SN15Average


section SN15Box
/- The box with a closed left endpoint counts exactly (z,z+d].
   The exponential integral argument follows the kernel calculation in Am53. -/
namespace TriangleSN15.Dyadic
open MeasureTheory FourierTransform Real Set
open scoped Convolution
noncomputable section

def box (d : ℝ) : ℝ → ℂ := (Ico (-d) 0).indicator fun _ => 1

theorem box_integrable (d : ℝ) : Integrable (box d) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))

theorem box_le (d x : ℝ) : ‖box d x‖ ≤ 1 := by
  by_cases hx : x ∈ Ico (-d) 0 <;> simp [box,hx]

def wave (ξ x : ℝ) := Complex.exp (↑(-2 * π * x * ξ) * Complex.I)

theorem wave_unit (ξ x : ℝ) : ‖wave ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_int (ξ : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x => wave ξ x * f x) := by
  have hw : Continuous (wave ξ) := by unfold wave; fun_prop
  refine hf.norm.mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, wave_unit, one_mul]

theorem fourier_wave (f : ℝ → ℂ) (ξ : ℝ) : 𝓕 f ξ = ∫ x, wave ξ x * f x :=
  Real.fourier_real_eq_integral_exp_smul f ξ

theorem box_integral {d : ℝ} (hd : 0 < d) (ξ : ℝ) :
    𝓕 (box d) ξ = ∫ x in (-d)..0, wave ξ x := by
  rw [fourier_wave, intervalIntegral.integral_of_le (by linarith : -d ≤ 0),
    ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico,
    ← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ico (-d) 0 <;> simp [box,hx]

theorem box_decay {d : ℝ} (hd : 0 < d) (ξ : ℝ) :
    ‖𝓕 (box d) ξ‖ * (1 + ‖d*ξ‖) ≤ 2*d := by
  have hl : ‖𝓕 (box d) ξ‖ ≤ d := by
    rw [fourier_wave]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, wave_unit, one_mul, box, norm_indicator_eq_indicator_norm,
      norm_one, integral_indicator measurableSet_Ico, setIntegral_const,
      Measure.real, Real.volume_Ico, zero_sub, neg_neg, ENNReal.toReal_ofReal hd.le,
      smul_eq_mul, mul_one, le_refl]
  have hh : ‖𝓕 (box d) ξ‖ * |ξ| ≤ 1 := by
    by_cases hξ : ξ = 0
    · simp [hξ]
    let c : ℂ := ((-2*π*ξ:ℝ):ℂ)*Complex.I
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast (by positivity : (-2:ℝ)*π*ξ ≠ 0))
      Complex.I_ne_zero
    have he : wave ξ = fun x : ℝ => Complex.exp (c * x) := by
      funext x
      unfold c wave
      congr 1
      push_cast
      ring
    have hn (x : ℝ) : ‖Complex.exp (c*x)‖ = 1 := by
      simpa only [he] using wave_unit ξ x
    have hc' : ‖c‖ = 2*π*|ξ| := by
      simp [c, abs_of_pos Real.pi_pos]
    rw [box_integral hd, he, integral_exp_mul_complex hc, norm_div, hc']
    have hpos : 0 < |ξ| := abs_pos.mpr hξ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*π*|ξ|)]
    have htri := norm_sub_le (Complex.exp (c*((0:ℝ):ℂ))) (Complex.exp (c*((-d:ℝ):ℂ)))
    rw [hn,hn] at htri
    nlinarith [Real.pi_gt_three]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd]
  nlinarith [mul_le_mul_of_nonneg_left hh hd.le]

theorem fourier_atom {d : ℝ} (v : ℝ) (w : ℂ) (ξ : ℝ) :
    𝓕 (fun x => w * box d (x-v)) ξ = w * wave ξ v * 𝓕 (box d) ξ := by
  rw [fourier_wave, fourier_wave, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun x => wave ξ x * (w * box d (x-v))) v]
  apply integral_congr_ae
  filter_upwards with x
  have hadd : wave ξ (x+v) = wave ξ x * wave ξ v := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hadd,add_sub_cancel_right]
  ring

end
end TriangleSN15.Dyadic
end SN15Box


section SN15Center
namespace TriangleSN15
open Finset MeasureTheory
noncomputable section

/-- The phase at the centre is independent of the zero being rounded. -/
theorem snapped_phase (y c L : ℝ) (hL : 0 < L) :
    let δ := 2 * Real.pi / L
    let s := δ * ((⌊y / δ - c + 1/2⌋ : ℤ) + c)
    Complex.exp (Complex.I * ((s * L : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * c : ℝ) : ℂ)) := by
  let k : ℤ := ⌊y / (2 * Real.pi / L) - c + 1/2⌋
  have h : 2 * Real.pi / L * ((k : ℝ) + c) * L =
      k * (2 * Real.pi) + 2 * Real.pi * c := by
    field_simp
  change Complex.exp (Complex.I * ((2 * Real.pi / L * ((k : ℝ) + c) * L : ℝ) : ℂ)) = _
  rw [h]
  push_cast
  rw [mul_add, Complex.exp_add, show Complex.I * (k * (2 * (Real.pi:ℂ))) =
      k * (2 * (Real.pi:ℂ) * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem snapped_distance (y c δ : ℝ) (hδ : 0 < δ) :
    |δ * ((⌊y/δ-c+1/2⌋ : ℤ) + c) - y| ≤ δ/2 := by
  have hlo := Int.floor_le (y/δ - c + 1/2)
  have hhi := Int.lt_floor_add_one (y/δ - c + 1/2)
  have hm := mul_le_mul_of_nonneg_left hlo hδ.le
  have hp := mul_lt_mul_of_pos_left hhi hδ
  have he : δ * (y / δ) = y := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

/-- Choose one centre before choosing the partition into zero windows. -/
theorem common_center {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Finset ℤ) (P : ℤ → Ω → ℝ) (B : ℝ)
    (hint : ∀ k ∈ K, Integrable (fun z => P k z ^ 2) μ)
    (hmean : ∀ k ∈ K, (∫ z, P k z ^ 2 ∂μ) ≤ B) :
    ∃ z, (∑ k ∈ K, P k z ^ 2) ≤ (K.card:ℝ) * B := by
  have htot := integrable_finsetSum K (f := fun k z => P k z ^ 2) hint
  obtain ⟨z,hz⟩ := exists_le_integral htot
  refine ⟨z,hz.trans ?_⟩
  rw [integral_finsetSum K (f := fun k z => P k z ^ 2) hint]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmean

/-- A row counts frequencies in one window. A column counts multiplicities in
    one unit bin. Neither the weights nor the window count enter the choice of z. -/
theorem bin_bound (W : ℕ) (K : Finset ℤ) (w : ℕ → ℤ → ℝ) (P : ℤ → ℝ)
    (A B : ℝ) (hA : 0 ≤ A)
    (hw : ∀ j ∈ range W, ∀ k ∈ K, 0 ≤ w j k)
    (hrow : ∀ j ∈ range W, ∑ k ∈ K, w j k ≤ A)
    (hcol : ∀ k ∈ K, ∑ j ∈ range W, w j k ≤ B) :
    (∑ j ∈ range W, (∑ k ∈ K, w j k * P k)^2) ≤
      A * (B * ∑ k ∈ K, P k ^ 2) := by
  calc
    _ ≤ ∑ j ∈ range W, A * (∑ k ∈ K, w j k * P k ^ 2) := by
      refine sum_le_sum fun j hj => ?_
      have hn : ∀ k ∈ K, 0 ≤ w j k * P k ^ 2 :=
        fun k hk => mul_nonneg (hw j hj k hk) (sq_nonneg _)
      apply le_trans _ (mul_le_mul_of_nonneg_right (hrow j hj) (sum_nonneg hn))
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul K (hw j hj) hn
      intro k _
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ hA
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol k hk) (sq_nonneg _)

end
end TriangleSN15
end SN15Center


section SN15Fourier
/- SPDX-License-Identifier: Apache-2.0
The compatibility and Parseval lemmas below are adapted from the Goldbach
community module Conjectures.TriangleLogSaving.Am53 (CosKernel, lines 7-47).
The remaining lemmas use squared norms and the logarithmic bound for SN15. -/
open MeasureTheory FourierTransform Real
open scoped ComplexInnerProductSpace SchwartzMap ContDiff ComplexConjugate
noncomputable section
namespace TriangleSN15.Dyadic
private lemma compat {f : ℝ → ℂ} (hi : Integrable f) (h : MemLp f 2) :
    (𝓕 (h.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] (𝓕 f : ℝ → ℂ) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h.toLp f))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hcg
  have hcp : HasCompactSupport (Complex.ofRealCLM ∘ g) := hcg.comp_left rfl
  have hsm : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let u := hcp.toSchwartzMap hsm
  have hf : (∫ x, 𝓕 (u : ℝ → ℂ) x * f x) = ∫ x, u x * 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) continuous_fourierChar continuous_inner
      (u.integrable (μ := volume)) hi
  calc
    _ = (Lp.toTemperedDistribution (𝓕 (h.toLp f))) u := by simp [u]
    _ = ∫ x, 𝓕 (u : ℝ → ℂ) x * f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
      rfl
    _ = _ := by rw [hf]; simp [u]

private lemma parseval {f g : ℝ → ℂ} (fi : Integrable f) (gi : Integrable g)
    (fm : MemLp f 2) (gm : MemLp g 2) :
    Integrable (fun x => 𝓕 f x * conj (𝓕 g x)) ∧
    (∫ x, 𝓕 f x * conj (𝓕 g x)) = ∫ x, f x * conj (g x) := by
  have h : (fun x => ⟪(𝓕 (gm.toLp g)) x, (𝓕 (fm.toLp f)) x⟫) =ᵐ[volume]
      (fun x => 𝓕 f x * conj (𝓕 g x)) := by
    filter_upwards [compat fi fm, compat gi gm] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr h, ?_⟩
  rw [← integral_congr_ae h, ← L2.inner_def, Lp.inner_fourier_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fm.coeFn_toLp, gm.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply]

theorem fourier_sq {f : ℝ → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧
     (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨hii,he⟩ := parseval hi hi hm hm
  have hr (z : ℂ) : RCLike.re (z * conj z) = ‖z‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  have hi' := L2.integrable_inner (𝕜 := ℂ) (hm.toLp f) (hm.toLp f)
  have hf : Integrable (fun x => f x * conj (f x)) := by
    refine hi'.congr ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply]
  constructor
  · exact hii.re.congr (Filter.Eventually.of_forall fun x => hr _)
  · have h1 := integral_re hii
    have h2 := integral_re hf
    rw [he] at h1
    simpa only [hr] using h1.trans h2.symm

def decay (w : ℝ) := (1 + ‖w‖) ^ (-(3/2:ℝ))
def decayMass := ∫ w : ℝ, decay w

theorem decay_integrable : Integrable decay := by
  exact integrable_one_add_norm (E := ℝ) (r := 3/2) (by norm_num)

theorem log_growth {D T u : ℝ} (hD : 1 ≤ D) (hT : 1 ≤ T) (hu : 1 ≤ u)
    (hut : u ≤ D*T) :
    Real.log u ≤ (Real.log D + 8) * T^(1/8:ℝ) := by
  have hd : 0 < D := by linarith
  have ht : 0 < T := by linarith
  have h1 := Real.log_le_log (by linarith : 0 < u) hut
  rw [Real.log_mul hd.ne' ht.ne'] at h1
  have h2 := Real.log_le_rpow_div ht.le (by norm_num : (0:ℝ) < 1/8)
  have h3 := Real.one_le_rpow hT (by norm_num : (0:ℝ) ≤ 1/8)
  nlinarith [mul_le_mul_of_nonneg_left h3 (Real.log_nonneg hD)]

theorem scaled_bound {d D A p ξ : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hscale : 1 ≤ D*d) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hb : p * (1 + ‖d*ξ‖) ≤ A*d*(Real.log (D + |ξ|))^2) :
    p^2 ≤ (A^2*(Real.log D + 8)^4*d^2) * decay (d*ξ) := by
  let T := 1 + ‖d*ξ‖
  have hT : 1 ≤ T := le_add_of_nonneg_right (norm_nonneg _)
  have hT0 : 0 < T := by linarith
  have hu : 1 ≤ D + |ξ| := le_trans hD (le_add_of_nonneg_right (abs_nonneg _))
  have hat : D + |ξ| ≤ D * T := by
    unfold T
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd]
    nlinarith [mul_le_mul_of_nonneg_right hscale (abs_nonneg ξ)]
  have hlog := pow_le_pow_left₀ (Real.log_nonneg hu) (log_growth hD hT hu hat) 2
  have hpp : p * T ≤ A*d*((Real.log D + 8)*T^(1/8:ℝ))^2 :=
    hb.trans (mul_le_mul_of_nonneg_left hlog (mul_nonneg hA hd.le))
  have hex : (T^(1/8:ℝ))^4 = T^(-(3/2:ℝ))*T^2 := by
    rw [← Real.rpow_mul_natCast hT0.le, ← Real.rpow_natCast T 2, ← Real.rpow_add hT0]
    norm_num
  apply le_of_mul_le_mul_right _ (pow_pos hT0 2)
  calc
    _ = (p*T)^2 := by ring
    _ ≤ (A*d*((Real.log D+8)*T^(1/8:ℝ))^2)^2 :=
      pow_le_pow_left₀ (mul_nonneg hp hT0.le) hpp 2
    _ = A^2 * (Real.log D+8)^4 * d^2 * (T^(1/8:ℝ))^4 := by ring
    _ = _ := by rw [hex]; unfold decay T; ring

theorem fixed_length {f : ℝ → ℂ} {d D A : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hscale : 1 ≤ D*d) (hA : 0 ≤ A)
    (hi : Integrable f) (hm : MemLp f 2)
    (hb : ∀ ξ : ℝ, ‖𝓕 f ξ‖ * (1 + ‖d*ξ‖) ≤ A*d*(Real.log (D + |ξ|))^2) :
    (∫ x, ‖f x‖^2) ≤ (A^2*(Real.log D + 8)^4 * decayMass)*d := by
  obtain ⟨hfi,he⟩ := fourier_sq hi hm
  rw [← he]
  refine (integral_mono hfi
    ((decay_integrable.comp_mul_left' hd.ne').const_mul
      (A^2*(Real.log D+8)^4*d^2))
    (fun ξ => scaled_bound hd hD hscale hA (norm_nonneg _) (hb ξ))).trans ?_
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hd),
    smul_eq_mul]
  unfold decayMass
  apply le_of_eq
  field_simp

end TriangleSN15.Dyadic
end
end SN15Fourier


section SN15Convolution
namespace TriangleSN15.Dyadic
open MeasureTheory FourierTransform Set Finset
open scoped Convolution
noncomputable section

variable {ι : Type*} (I : Finset ι) (v : ι → ℝ) (w : ι → ℂ) (g : ℝ → ℂ)

def flag (t z : ℝ) : ℂ := if t ≤ z then 1 else 0

def cumulative (z : ℝ) : ℂ :=
  (∑ i ∈ I, w i * flag (v i) z) - ∫ t, g t * flag t z

def discrepancy (ξ : ℝ) : ℂ :=
  (∑ i ∈ I, w i * wave ξ (v i)) - 𝓕 g ξ

def increment (d z : ℝ) : ℂ :=
  cumulative I v w g (z+d) - cumulative I v w g z

theorem flag_diff (z t : ℝ) {d : ℝ} (hd : 0 < d) :
    flag t (z+d) - flag t z = box d (z-t) := by
  by_cases ha : t ≤ z
  · have he : z-t ∉ Ico (-d) 0 := fun h => (not_lt_of_ge (sub_nonneg.mpr ha)) h.2
    simp [flag,box,ha,he,show t ≤ z+d by linarith]
  by_cases hb : t ≤ z+d
  · have he : z-t ∈ Ico (-d) 0 := ⟨by linarith, by linarith⟩
    simp [flag,box,ha,hb,he]
  · have he : z-t ∉ Ico (-d) 0 := fun h => hb (by linarith [h.1])
    simp [flag,box,ha,hb,he]

theorem flag_int {g : ℝ → ℂ} (hg : Integrable g) (z : ℝ) :
    Integrable (fun t => g t * flag t z) := by
  convert hg.indicator (measurableSet_Iic (a := z)) using 1
  funext t
  by_cases ht : t ≤ z <;> simp [flag, indicator, ht]

theorem increment_eq (hg : Integrable g) {d : ℝ} (hd : 0 < d) :
    increment I v w g d = fun z =>
      (∑ i ∈ I, w i * box d (z - v i)) -
        (g ⋆[ContinuousLinearMap.mul ℂ ℂ] box d) z := by
  funext z
  unfold increment cumulative
  rw [sub_sub_sub_comm, ← sum_sub_distrib, ← integral_sub (flag_int hg _) (flag_int hg _),
      convolution_mul]
  simp_rw [← mul_sub, flag_diff _ _ hd]

theorem increment_integrable (hg : Integrable g) {d : ℝ} (hd : 0 < d) :
    Integrable (increment I v w g d) := by
  rw [increment_eq I v w g hg hd]
  have hc : Integrable (g ⋆[ContinuousLinearMap.mul ℂ ℂ] box d) :=
    hg.integrable_convolution _ (box_integrable d)
  refine Integrable.sub (integrable_finsetSum I ?_) hc
  exact fun i _ => ((box_integrable d).comp_sub_right (v i)).const_mul (w i)

theorem cumulative_bound (hg : Integrable g) (z : ℝ) :
    ‖cumulative I v w g z‖ ≤ (∑ i ∈ I, ‖w i‖) + ∫ t, ‖g t‖ := by
  unfold cumulative
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    refine sum_le_sum fun i _ => ?_
    unfold flag
    split <;> simp
  · apply norm_integral_le_of_norm_le hg.norm
    filter_upwards with t
    unfold flag
    split <;> simp

theorem increment_memLp (hg : Integrable g) {d : ℝ} (hd : 0 < d) :
    MemLp (increment I v w g d) 2 := by
  have hi := increment_integrable I v w g hg hd
  let M := (∑ i ∈ I, ‖w i‖) + ∫ t, ‖g t‖
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  refine (hi.norm.mul_const (M+M)).mono' (hi.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add (cumulative_bound I v w g hg _)
    (cumulative_bound I v w g hg _))

theorem increment_fourier (hg : Integrable g) {d : ℝ} (hd : 0 < d) (ξ : ℝ) :
    𝓕 (increment I v w g d) ξ = discrepancy I v w g ξ * 𝓕 (box d) ξ := by
  let f := fun i z => w i * box d (z-v i)
  let G := g ⋆[ContinuousLinearMap.mul ℂ ℂ] box d
  have hf (i : ι) (_ : i ∈ I) : Integrable (f i) :=
    ((box_integrable d).comp_sub_right (v i)).const_mul (w i)
  have hG : Integrable G := hg.integrable_convolution _ (box_integrable d)
  have he : increment I v w g d = fun z => (∑ i ∈ I, f i z) - G z :=
    increment_eq I v w g hg hd
  rw [he, fourier_wave]
  simp_rw [mul_sub, Finset.mul_sum]
  have hh := fun i hi => wave_int ξ (hf i hi)
  rw [integral_sub (integrable_finsetSum I hh) (wave_int ξ hG),
      integral_finsetSum I hh, ← fourier_wave G]
  unfold discrepancy G
  rw [Real.fourier_mul_convolution_eq hg (box_integrable d), sub_mul, Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  exact (fourier_wave (f i) ξ).symm.trans (fourier_atom (v i) (w i) ξ)

theorem discrepancy_mean (hg : Integrable g) {d D A : ℝ} (hd : 0 < d)
    (hD : 1 ≤ D) (hscale : 1 ≤ D*d) (hA : 0 ≤ A)
    (hb : ∀ ξ : ℝ, ‖discrepancy I v w g ξ‖ ≤ A * (Real.log (D+|ξ|))^2) :
    Integrable (incSq (cumulative I v w g) d) ∧
      (∫ z, incSq (cumulative I v w g) d z) ≤
        ((2*A)^2*(Real.log D + 8)^4 * decayMass)*d := by
  have hi := increment_integrable I v w g hg hd
  have hm := increment_memLp I v w g hg hd
  refine ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hm,
    fixed_length (f := increment I v w g d) hd hD hscale
      (by positivity : 0 ≤ 2*A) hi hm ?_⟩
  intro ξ
  rw [increment_fourier I v w g hg hd, norm_mul, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (box_decay hd ξ) (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (hb ξ) (by positivity : (0:ℝ) ≤ 2*d))
  exact le_of_eq (by ring)

end
end TriangleSN15.Dyadic
end SN15Convolution


section SN15Prime
/- Specialization to the actual von Mangoldt weights, on a < n ≤ a + nTerms.
   The modulus-one specialization below follows the Goldbach community
   solution Conjectures.TriangleLogSaving.SN12, lines 356-380 (Apache 2.0). -/
namespace TriangleSN15.Prime
open Finset MeasureTheory FourierTransform
open ArithmeticFunction (vonMangoldt)
open TriangleSN15.Dyadic
noncomputable section

def phase (t u : ℝ) := Complex.exp (((t*u:ℝ):ℂ) * Complex.I)
def mainTerm (t : ℝ) (n : ℕ) :=
  (n:ℂ)^(1+(t:ℂ)*Complex.I) / (1+(t:ℂ)*Complex.I)
def lam (t : ℝ) (m : ℕ) := (vonMangoldt m : ℂ) * phase t (Real.log m)
def raw (t u : ℝ) := (Real.exp u : ℂ) * phase t u
def residual (t : ℝ) (m : ℕ) :=
  (∑ j ∈ range (m+1), lam t j) - mainTerm t m

def TwistBound (K : ℝ) : Prop :=
  ∀ (m : ℕ) (t : ℝ), 1 ≤ m → ‖residual t m‖ ≤
    K * Real.sqrt ((m : ℝ) + 1) * Real.log (4 * (2 * |t| + ((m:ℝ)+2)^3 + 4)) ^ 2

theorem raw_cont (t : ℝ) : Continuous (raw t) := by
  unfold raw phase
  fun_prop

theorem raw_norm (t u : ℝ) : ‖raw t u‖ ≤ Real.exp u := by
  unfold raw phase
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem raw_integral (t : ℝ) {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (∫ u in mesh a 0..mesh a k, raw t u) = mainTerm t (a+k) - mainTerm t a := by
  let c : ℂ := 1 + (t:ℂ)*Complex.I
  have hc : c ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [c] at h
  have hr : raw t = fun u : ℝ => Complex.exp (c * u) := by
    funext u
    unfold raw phase c
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hn (n : ℕ) (h : 0 < n) :
      Complex.exp (c * ((Real.log n : ℝ) : ℂ)) / c = mainTerm t n := by
    unfold mainTerm
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h.ne'),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), mul_comm c]
  rw [hr, integral_exp_mul_complex hc, sub_div]
  have hmesh : mesh a k = Real.log ((a+k:ℕ):ℝ) := by simp [mesh]
  rw [hmesh, show mesh a 0 = Real.log a by simp [mesh], hn _ (by omega), hn _ ha]

theorem partial_residual (t : ℝ) {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (∑ j ∈ range k, lam t (a+1+j)) - (∫ u in mesh a 0..mesh a k, raw t u) =
    residual t (a+k) - residual t a := by
  have he := Finset.sum_range_add (lam t) (a+1) k
  rw [show a+1+k = a+k+1 by omega] at he
  rw [raw_integral t ha k]
  unfold residual
  rw [he]
  abel

def pts (a j : ℕ) := mesh a (j+1)
def atoms (a : ℕ) (k : ℤ) (j : ℕ) :=
  lam k (a+1+j) * (wt (pts a j) : ℂ)
def density (a n : ℕ) (k : ℤ) : ℝ → ℂ :=
  (Set.Ioc (mesh a 0) (mesh a n)).indicator (fun u => raw k u * (wt u : ℂ))

theorem density_integrable (a n : ℕ) (k : ℤ) : Integrable (density a n k) := by
  have h : Continuous (fun u => raw k u * (wt u : ℂ)) := by
    have := raw_cont (k:ℝ)
    unfold wt
    fun_prop
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (h.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self)

def freq (k : ℤ) (ξ : ℝ) := (k:ℝ) - 2 * Real.pi * ξ

theorem phase_mul (k : ℤ) (ξ u : ℝ) :
    phase k u * wave ξ u = phase (freq k ξ) u := by
  unfold phase wave freq
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem density_fourier {a : ℕ} (ha : 0 < a) (n : ℕ) (k : ℤ) (ξ : ℝ) :
    𝓕 (density a n k) ξ =
    ∫ u in mesh a 0..mesh a n, raw (freq k ξ) u * (wt u : ℂ) := by
  rw [fourier_wave, intervalIntegral.integral_of_le (mesh_mono ha (Nat.zero_le n)),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Set.Ioc (mesh a 0) (mesh a n)
  · simp only [density, Set.indicator_of_mem hu, raw, ← phase_mul k ξ u]
    ring
  · simp [density,hu]

theorem prime_discrepancy {a : ℕ} (ha : 0 < a) (n : ℕ) (k : ℤ) (ξ M : ℝ)
    (hM : ∀ j ≤ n, ‖residual (freq k ξ) (a+j)‖ ≤ M) :
    ‖discrepancy (range n) (pts a) (atoms a k) (density a n k) ξ‖ ≤
      (2*(M+M)+1) * wt (mesh a 0) := by
  let t := freq k ξ
  have he (j : ℕ) : atoms a k j * wave ξ (pts a j) =
      lam t (a+1+j) * (wt (mesh a (j+1)) : ℂ) := by
    have hh : Real.log ((a+1+j:ℕ):ℝ) = pts a j := by
      rw [show a+1+j = a+(j+1) by omega]
      simp [pts,mesh]
    unfold atoms lam t
    rw [hh, ← phase_mul]
    unfold pts
    ring
  unfold discrepancy
  rw [density_fourier ha]
  simp_rw [he]
  refine weighted_error ha n (fun j => lam t (a+1+j)) (M+M)
    (raw_cont t) (raw_norm t) ?_
  intro j hj
  rw [partial_residual t ha]
  exact (norm_sub_le _ _).trans (add_le_add (hM j hj) (by simpa [t] using hM 0 (Nat.zero_le _)))

end
end TriangleSN15.Prime
end SN15Prime


section SN15Selection
namespace TriangleSN15.Dyadic
open MeasureTheory Finset
noncomputable section

/-- A global Fourier discrepancy bound suffices to choose a common centre,
    including simultaneous control after any grouping into windows. -/
theorem select_bins {ι : Type*} (I : Finset ι) (v : ι → ℝ)
    (w : ℤ → ι → ℂ) (g : ℤ → ℝ → ℂ) (K : Finset ℤ) (Z : Set ℝ)
    (hZ : volume Z ≠ 0) (hfin : volume Z ≠ ⊤)
    (R : ℕ) (δ : ℝ) {A D h : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hh : 0 < h) (hs : 1 ≤ D * step h R)
    (hg : ∀ k ∈ K, Integrable (g k))
    (hb : ∀ k ∈ K, ∀ ξ : ℝ,
      ‖discrepancy I v (w k) (g k) ξ‖ ≤ A * (Real.log (D+|ξ|))^2) :
    let F := fun k => cumulative I v (w k) (g k)
    let B := (2*A)^2*(Real.log D + 8)^4 * decayMass
    let H := 8 * K.card * (((R:ℝ)+1)^2 * B * h * (volume.real Z)⁻¹ + δ^2)
    ∃ z ∈ Z, ∃ P : ℤ → ℝ, (∀ k, 0 ≤ P k) ∧ (∑ k ∈ K, P k ^ 2) ≤ H ∧
      (∀ k ∈ K, ∀ a ∈ Set.Icc z (z+h), ∀ b ∈ Set.Icc z (z+h), ∀ l u : ℂ,
        (∀ x : ℝ, |a-x| ≤ step h R → ‖l - F k x‖ ≤ δ) →
        (∀ x : ℝ, |b-x| ≤ step h R → ‖u - F k x‖ ≤ δ) →
        ‖u - l‖ ≤ P k) ∧
      (∀ (W : ℕ) (m : ℕ → ℤ → ℝ) (rows cols : ℝ), 0 ≤ rows → 0 ≤ cols →
        (∀ j ∈ range W, ∀ k ∈ K, 0 ≤ m j k) →
        (∀ j ∈ range W, ∑ k ∈ K, m j k ≤ rows) →
        (∀ k ∈ K, ∑ j ∈ range W, m j k ≤ cols) →
        (∑ j ∈ range W, (∑ k ∈ K, m j k * P k)^2) ≤ rows * (cols * H)) := by
  intro F B H
  have hmean : ∀ k ∈ K, ∀ r ≤ R, Integrable (incSq (F k) (step h r)) ∧
      (∫ z, incSq (F k) (step h r) z) ≤ B * step h r := by
    intro k hk r hr
    have hmono : step h R ≤ step h r := by
      unfold step
      gcongr
      norm_num
    have hd : 0 < step h r := by unfold step; positivity
    exact discrepancy_mean I v (w k) (g k) (hg k hk) hd hD
      (hs.trans (mul_le_mul_of_nonneg_left hmono (by linarith))) hA (hb k hk)
  obtain ⟨z,hz,ht⟩ := choose_center K F Z hZ hfin h B δ R hmean
  let P := fun k => Real.sqrt (boundSq (F k) h δ R z)
  have hP : (∑ k ∈ K, P k ^ 2) ≤ H := by
    apply le_trans _ ht
    exact sum_le_sum fun k _ => (Real.sq_sqrt (boundSq_nonneg (F k) z h δ R)).le
  refine ⟨z,hz,P,fun _ => Real.sqrt_nonneg _,hP,?_,?_⟩
  · intro k _ a ha b hb' l u hl hu
    exact Real.le_sqrt_of_sq_le (interval_sq (F k) R hh a b ha hb' l u hl hu)
  · intro W m rows cols hr hc hm hr' hc'
    exact (bin_bound W K m P rows cols hr hm hr' hc').trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hc) hr)

end
end TriangleSN15.Dyadic
end SN15Selection


section SN15Twist
/- Using the exact FrontierTwistedMangoldtInteger proposition as a parameter
   lets this file be verified without the local GRH .olean cache.
   The specialization to modulus one follows TriangleLogSaving.SN12. -/
namespace TriangleSN15.Prime
open MeasureTheory Finset
open TriangleSN15.Dyadic
noncomputable section

def Frontier : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ (N : ℕ) (t : ℝ), 1 ≤ N →
    ‖(∑ n ∈ Finset.range (N + 1), χ (n : ZMod q) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) -
      (if χ = 1 then (N : ℂ) ^ (1 - t * Complex.I) / (1 - t * Complex.I) else 0)‖ ≤
      K * Real.sqrt ((N : ℝ) + 1) *
        Real.log (4 * q * (2 * |t| + ((N : ℝ) + 2) ^ 3 + 4)) ^ 2

theorem twist_of_frontier (H : Frontier) : ∃ K : ℝ, 0 < K ∧ TwistBound K := by
  obtain ⟨K,hK,h⟩ := H
  refine ⟨K,hK,?_⟩
  intro N t hn
  have hq := h 1 1 DirichletCharacter.isPrimitive_one_level_one N (-t) hn
  have hu (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right _))
  simpa only [hu, one_mul, neg_neg, ↓reduceIte, Complex.ofReal_neg, neg_mul,
    sub_neg_eq_add, Nat.cast_one, mul_one, abs_neg, residual, lam, phase, mainTerm] using hq

theorem initial_weight {a : ℕ} (ha : 0 < a) :
    wt (mesh a 0) = (Real.sqrt a)⁻¹ := by
  simp only [wt,mesh,Nat.cast_zero,add_zero,neg_div,Real.exp_neg]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  congr 2
  ring

theorem twist_log {a n m : ℕ} (hm : m ≤ a+n) (k : ℤ) (ξ D : ℝ)
    (hD : 64 ≤ D)
    (hsize : 4*(2*|(k:ℝ)| + ((a:ℝ)+n+2)^3 + 4) ≤ D) :
    (Real.log (4 * (2 * |freq k ξ| + ((m:ℝ)+2)^3 + 4)))^2 ≤
      (2 * Real.log (D+|ξ|))^2 := by
  have hξ := abs_nonneg ξ
  have hp : |freq k ξ| ≤ |(k:ℝ)| + 8*|ξ| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith [Real.pi_lt_four]
  have hm' : (m:ℝ) ≤ (a:ℝ) + n := by exact_mod_cast hm
  have hc : ((m:ℝ)+2)^3 ≤ ((a:ℝ)+n+2)^3 := by gcongr
  have hl : 1 ≤ 4*(2*|freq k ξ| + ((m:ℝ)+2)^3 + 4) := by
    linarith [abs_nonneg (freq k ξ), show 0 ≤ ((m:ℝ)+2)^3 by positivity]
  have hu : 4*(2*|freq k ξ| + ((m:ℝ)+2)^3 + 4) ≤ (D+|ξ|)^2 := by
    nlinarith [show 0 ≤ (D+|ξ|)*(D+|ξ|-64) by
      exact mul_nonneg (by linarith) (by linarith)]
  have hlog := Real.log_le_log (by linarith : 0 < 4*(2*|freq k ξ| + ((m:ℝ)+2)^3 + 4)) hu
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  exact pow_le_pow_left₀ (Real.log_nonneg hl) hlog 2

theorem discrepancy_of_twist {K : ℝ} (hK : 0 < K) (ht : TwistBound K)
    {a n : ℕ} (ha : 0 < a) (hn : a+n ≤ 16*a)
    (k : ℤ) (ξ D : ℝ) (hD : 64 ≤ D)
    (hsize : 4*(2*|(k:ℝ)| + ((a:ℝ)+n+2)^3 + 4) ≤ D) :
    ‖discrepancy (range n) (pts a) (atoms a k) (density a n k) ξ‖ ≤
      (80*K+1)*(Real.log (D+|ξ|))^2 := by
  let L := Real.log (D+|ξ|)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hpos : 0 < Real.sqrt a := by positivity
  have hM (j : ℕ) (hj : j ≤ n) :
      ‖residual (freq k ξ) (a+j)‖ ≤ K*(5*Real.sqrt a)*(2*L)^2 := by
    refine (ht _ _ (by omega)).trans ?_
    have hs : Real.sqrt ((↑(a+j:ℕ):ℝ)+1) ≤ 5*Real.sqrt a := by
      rw [Real.sqrt_le_iff]
      have he : (↑(a+j:ℕ):ℝ) ≤ 16*(a:ℝ) := by
        exact_mod_cast (show a+j ≤ 16*a by omega)
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ (a:ℝ) by positivity)]⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs hK.le)
      (twist_log (by omega : a+j ≤ a+n) k ξ D hD hsize)
      (sq_nonneg _) (by positivity)
  have hlog : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by linarith [abs_nonneg ξ] : 0 < D+|ξ|)).mpr
    linarith [Real.exp_one_lt_d9,abs_nonneg ξ]
  apply (prime_discrepancy ha n k ξ _ hM).trans
  rw [initial_weight ha, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have hroot : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt ha'
  change 2*(K*(5*Real.sqrt a)*(2*L)^2 + K*(5*Real.sqrt a)*(2*L)^2)+1 ≤
    (80*K+1)*L^2*Real.sqrt a
  nlinarith [one_le_mul_of_one_le_of_one_le (show 1 ≤ L^2 by nlinarith) hroot]

end
end TriangleSN15.Prime
end SN15Twist


section SN15Endpoint
namespace TriangleSN15.Prime
open MeasureTheory Finset
open TriangleSN15.Dyadic
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
noncomputable section

def F (a n : ℕ) (k : ℤ) :=
  cumulative (range n) (pts a) (atoms a k) (density a n k)

def tailBound (a n : ℕ) :=
  (Real.log ((a:ℝ)+n) + 1) * wt (mesh a 0)

theorem local_mass (a n : ℕ) (k : ℤ) {x y : ℝ} (hxy : x ≤ y) :
    F a n k y - F a n k x =
      (∑ j ∈ range n, if pts a j ∈ Set.Ioc x y then atoms a k j else 0)
        - ∫ u in Set.Ioc x y, density a n k u := by
  have hflag (v : ℝ) (w : ℂ) : w * flag v y - w * flag v x =
      if v ∈ Set.Ioc x y then w else 0 := by
    by_cases h : v ≤ x
    · simp [flag,h,h.trans hxy,not_lt.mpr h]
    · simp [flag,h,lt_of_not_ge h]
  unfold F cumulative
  rw [sub_sub_sub_comm, ← sum_sub_distrib, ← integral_sub
    (flag_int (density_integrable a n k) _) (flag_int (density_integrable a n k) _)]
  simp_rw [hflag]
  rw [← integral_indicator measurableSet_Ioc]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Set.Ioc x y
  · rw [ite_eq_left hu, Set.indicator_of_mem hu]
  · rw [ite_eq_right hu, Set.indicator_of_notMem hu]

theorem pts_gap {a n i j : ℕ} (ha : 0 < a) (hij : i < j) (hj : j < n) :
    1/((a:ℝ)+n) ≤ pts a j - pts a i := by
  let u : ℝ := (a:ℝ) + ((i+1:ℕ):ℝ)
  let v : ℝ := (a:ℝ) + ((j+1:ℕ):ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have huv : u + 1 ≤ v := by
    unfold u v
    push_cast
    linarith [show (i:ℝ)+1 ≤ j by exact_mod_cast hij]
  have hvn : v ≤ (a:ℝ) + n := by
    unfold v
    exact add_le_add le_rfl (by exact_mod_cast hj)
  change _ ≤ Real.log v - Real.log u
  rw [← Real.log_div hv.ne' hu.ne']
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos hv hu))
  apply le_trans (one_div_le_one_div_of_le hv hvn)
  rw [inv_div]
  field_simp
  linarith

theorem atom_le {a n j : ℕ} (ha : 0 < a) (hj : j < n) (k : ℤ) :
    ‖atoms a k j‖ ≤ Real.log ((a:ℝ)+n) * wt (mesh a 0) := by
  have hv : 0 ≤ vonMangoldt (a+1+j) := vonMangoldt_nonneg
  have hm : ((a+1+j:ℕ):ℝ) ≤ (a:ℝ)+n := by
    exact_mod_cast (show a+1+j ≤ a+n by omega)
  unfold atoms lam phase
  rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (show 0 < wt (pts a j) from Real.exp_pos _)]
  apply mul_le_mul (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hm))
    (wt_anti (mesh_mono ha (Nat.zero_le (j+1)))) (Real.exp_pos _).le
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ a+n by omega))

theorem density_le {a : ℕ} (ha : 0 < a) (n : ℕ) (k : ℤ) (u : ℝ) :
    ‖density a n k u‖ ≤ ((a:ℝ)+n) * wt (mesh a 0) := by
  by_cases hu : u ∈ Set.Ioc (mesh a 0) (mesh a n)
  · rw [density, Set.indicator_of_mem hu, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (show 0 < wt u from Real.exp_pos _)]
    have he := Real.exp_le_exp.mpr hu.2
    rw [mesh, Real.exp_log (by positivity)] at he
    exact mul_le_mul ((raw_norm _ _).trans he) (wt_anti hu.1.le) (Real.exp_pos _).le
      (by positivity)
  · rw [density,Set.indicator_of_notMem hu, norm_zero]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le

theorem short_interval {a n : ℕ} (ha : 0 < a) (k : ℤ) {x y : ℝ}
    (hxy : x ≤ y) (hs : y-x ≤ 1/((a:ℝ)+n)) :
    ‖F a n k y - F a n k x‖ ≤ tailBound a n := by
  rw [local_mass a n k hxy]
  have hsum :
      ‖∑ j ∈ range n, if pts a j ∈ Set.Ioc x y then atoms a k j else 0‖ ≤
        Real.log ((a:ℝ)+n) * wt (mesh a 0) := by
    by_cases hex : ∃ j ∈ range n, pts a j ∈ Set.Ioc x y
    · obtain ⟨j,hj,hv⟩ := hex
      rw [sum_eq_single_of_mem j hj, ite_eq_left hv]
      · exact atom_le ha (mem_range.mp hj) k
      · intro i hi hij
        apply ite_eq_right
        intro hu
        rcases lt_or_gt_of_ne hij with h | h
        · linarith [pts_gap ha h (mem_range.mp hj),hu.1,hv.2]
        · linarith [pts_gap ha h (mem_range.mp hi),hu.2,hv.1]
    · rw [sum_eq_zero (fun i hi => ite_eq_right (fun h => hex ⟨i,hi,h⟩)),norm_zero]
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a+n by omega)))
        (Real.exp_pos _).le
  have hd : ‖∫ u in Set.Ioc x y, density a n k u‖ ≤ wt (mesh a 0) := by
    apply (norm_setIntegral_le_of_norm_le_const (by simp)
      (fun u _ => density_le ha n k u)).trans
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
    have hp : 0 < (a:ℝ)+n := by positivity
    have he := (le_div_iff₀ hp).mp hs
    nlinarith [mul_le_mul_of_nonneg_right he
      (show 0 ≤ wt (mesh a 0) from (Real.exp_pos _).le)]
  exact (norm_sub_le _ _).trans ((add_le_add hsum hd).trans (le_of_eq (by
    unfold tailBound
    ring)))

theorem endpoint {a n : ℕ} (ha : 0 < a) (k : ℤ) {x y : ℝ}
    (hs : |y-x| ≤ 1/((a:ℝ)+n)) :
    ‖F a n k y - F a n k x‖ ≤ tailBound a n := by
  rcases le_total x y with h|h
  · exact short_interval ha k h ((le_abs_self _).trans hs)
  · rw [norm_sub_rev]
    rw [abs_sub_comm] at hs
    exact short_interval ha k h ((le_abs_self _).trans hs)

end
end TriangleSN15.Prime
end SN15Endpoint


section SN15Local
namespace TriangleSN15.Prime
open MeasureTheory Finset
open TriangleSN15.Dyadic
noncomputable section

def localError (a n : ℕ) (k : ℤ) (x y : ℝ) : ℂ :=
  (∑ j ∈ range n, if pts a j ∈ Set.Ioc x y then atoms a k j else 0)
    - ∫ u in Set.Ioc x y, density a n k u

def centreCost (K D h : ℝ) (a n R : ℕ) (S : Finset ℤ) (Z : Set ℝ) : ℝ :=
  let B := (2*(80*K+1))^2*(Real.log D + 8)^4 * decayMass
  8 * S.card * (((R:ℝ)+1)^2 * B * h * (volume.real Z)⁻¹ + (tailBound a n)^2)

/-- A common logarithmic centre for the actual prime powers.
    A partition and its bin-count matrix may be chosen after z. -/
def LocalEstimate (K : ℝ) : Prop :=
  ∀ (a n R : ℕ) (S : Finset ℤ) (Z : Set ℝ) (D h : ℝ),
    0 < a → a+n ≤ 16*a → volume Z ≠ 0 → volume Z ≠ ⊤ → 0 < h → 64 ≤ D →
    (∀ k ∈ S, 4*(2*|(k:ℝ)| + ((a:ℝ)+n+2)^3 + 4) ≤ D) →
    1 ≤ D * step h R → step h R ≤ 1/((a:ℝ)+n) →
    ∃ z ∈ Z, ∃ P : ℤ → ℝ, (∀ k, 0 ≤ P k) ∧
      (∑ k ∈ S, P k ^ 2) ≤ centreCost K D h a n R S Z ∧
      (∀ k ∈ S, ∀ x ∈ Set.Icc z (z+h), ∀ y ∈ Set.Icc z (z+h), x ≤ y →
        ‖localError a n k x y‖ ≤ P k) ∧
      (∀ (W : ℕ) (m : ℕ → ℤ → ℝ) (rows cols : ℝ), 0 ≤ rows → 0 ≤ cols →
        (∀ j ∈ range W, ∀ k ∈ S, 0 ≤ m j k) →
        (∀ j ∈ range W, ∑ k ∈ S, m j k ≤ rows) →
        (∀ k ∈ S, ∑ j ∈ range W, m j k ≤ cols) →
        (∑ j ∈ range W, (∑ k ∈ S, m j k * P k)^2) ≤
          rows * (cols * centreCost K D h a n R S Z))

theorem local_of_twist {K : ℝ} (hK : 0 < K) (ht : TwistBound K) : LocalEstimate K := by
  intro a n R S Z D h ha hn hz hf hh hD hsize hs hshort
  obtain ⟨z,hz',P,hP,hcost,henv,hbins⟩ :=
    select_bins (range n) (pts a) (atoms a) (density a n) S Z hz hf R (tailBound a n)
      (show 0 ≤ 80*K+1 by positivity) (show 1 ≤ D by linarith) hh hs
      (fun k _ => density_integrable a n k)
      (fun k hk ξ => discrepancy_of_twist hK ht ha hn k ξ D hD (hsize k hk))
  refine ⟨z,hz',P,hP,hcost,?_,hbins⟩
  intro k hk x hx y hy hxy
  change ‖(∑ j ∈ range n, if pts a j ∈ Set.Ioc x y then atoms a k j else 0)
    - ∫ u in Set.Ioc x y, density a n k u‖ ≤ _
  rw [← local_mass a n k hxy]
  exact henv k hk x hx y hy (F a n k x) (F a n k y)
    (fun u hu => endpoint ha k (hu.trans hshort))
    (fun u hu => endpoint ha k (hu.trans hshort))

theorem local_of_frontier (H : Frontier) : ∃ K : ℝ, 0 < K ∧ LocalEstimate K := by
  obtain ⟨K,hK,ht⟩ := twist_of_frontier H
  exact ⟨K,hK,local_of_twist hK ht⟩

end
end TriangleSN15.Prime
end SN15Local


section SN15Transfer
namespace TriangleSN15.Prime
open MeasureTheory Finset
noncomputable section

def atomOn (a t : ℝ) (w : ℂ) (x : ℝ) := if t ∈ Set.Ioc a x then w else 0

private theorem atom_indicator {a t : ℝ} (ha : a < t) (w : ℂ) (m' : ℝ → ℂ) :
    (fun x => m' x * atomOn a t w x) =
      (Set.Ici t).indicator (fun x => m' x * w) := by
  funext x
  by_cases ht : t ≤ x <;> simp [atomOn, ha, ht, Set.indicator]

private theorem atom_int {a b : ℝ} (hab : a ≤ b) (t : ℝ) (w : ℂ)
    {m' : ℝ → ℂ} (hc : Continuous m') :
    IntervalIntegrable (fun x => m' x * atomOn a t w x) volume a b := by
  by_cases hat : a < t
  · rw [atom_indicator hat, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hi : Continuous (fun x => m' x * w) := by fun_prop
    exact (hi.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ici
  · simp [atomOn,hat]

private theorem one_atom {a b : ℝ} (hab : a ≤ b) (t : ℝ) (w : ℂ)
    {m m' : ℝ → ℂ} (hm : ∀ x, HasDerivAt m (m' x) x) (hc : Continuous m') :
    atomOn a t (m t * w) b =
      m b * atomOn a t w b - ∫ u in a..b, m' u * atomOn a t w u := by
  by_cases hat : a < t
  · rw [atom_indicator hat, intervalIntegral.integral_of_le hab,
      setIntegral_indicator measurableSet_Ici]
    by_cases htb : t ≤ b
    · have he : Set.Ioc a b ∩ Set.Ici t = Set.Icc t b := by
        ext x
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hat.trans_le h.1,h.2⟩,h.1⟩⟩
      rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le htb,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hm x)
          (hc.intervalIntegrable _ _)]
      simp only [atomOn, Set.mem_Ioc,hat,htb,and_self,↓reduceIte]
      ring
    · have he : Set.Ioc a b ∩ Set.Ici t = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        exact htb (le_trans hx.2 hx.1.2)
      simp [he,atomOn,htb]
  · simp [atomOn,hat]

variable {ι : Type*} (I : Finset ι) (u : ι → ℝ) (w : ι → ℂ)

def err (g : ℝ → ℂ) (a b : ℝ) :=
  (∑ i ∈ I, atomOn a (u i) (w i) b) - ∫ x in a..b, g x

theorem err_parts {a b : ℝ} (hab : a ≤ b) {g m m' : ℝ → ℂ}
    (hg : Continuous g) (hm : ∀ x, HasDerivAt m (m' x) x) (hc : Continuous m') :
    err I u (fun i => m (u i) * w i) (fun x => m x * g x) a b =
      m b * err I u w g a b - ∫ x in a..b, m' x * err I u w g a x := by
  let G := fun x => ∫ t in a..x, g t
  have hG (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr (fun x => (hG x).continuousAt)
  have hp : (∫ x in a..b, m x * g x) = m b * G b - ∫ x in a..b, m' x * G x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hm x) (fun x _ => hG x) (hc.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    simp [G]
  let f := fun i x => m' x * atomOn a (u i) (w i) x
  have hf (i : ι) (_ : i ∈ I) : IntervalIntegrable (f i) volume a b :=
    atom_int hab (u i) (w i) hc
  have hs : IntervalIntegrable (fun x => ∑ i ∈ I, f i x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact integrable_finsetSum I fun i hi => (hf i hi).1
  have hmg : IntervalIntegrable (fun x => m' x * G x) volume a b :=
    (show Continuous (fun x => m' x * G x) by fun_prop).intervalIntegrable _ _
  have hstep (x : ℝ) : m' x * err I u w g a x = (∑ i ∈ I, f i x) - m' x * G x := by
    unfold err f G
    rw [mul_sub, mul_sum]
  simp_rw [hstep]
  rw [intervalIntegral.integral_sub hs hmg, intervalIntegral.integral_finsetSum hf]
  unfold err
  rw [hp]
  simp_rw [one_atom hab _ _ hm hc, sum_sub_distrib, ← mul_sum]
  unfold G f
  ring

theorem err_bound {a b P J : ℝ} (hab : a ≤ b) {g m m' : ℝ → ℂ}
    (hg : Continuous g) (hm : ∀ x, HasDerivAt m (m' x) x) (hc : Continuous m')
    (hunit : ‖m b‖ = 1) (hder : ∀ x, ‖m' x‖ ≤ J) (hJ : 0 ≤ J)
    (hb : ∀ x ∈ Set.Icc a b, ‖err I u w g a x‖ ≤ P) :
    ‖err I u (fun i => m (u i) * w i) (fun x => m x * g x) a b‖ ≤
      (1 + J * (b-a)) * P := by
  rw [err_parts I u w hab hg hm hc]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, hunit, one_mul]
  have h : ‖∫ x in a..b, m' x * err I u w g a x‖ ≤ J * P * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    rw [norm_mul]
    exact mul_le_mul (hder x) (hb x ⟨hx.1.le,hx.2⟩) (norm_nonneg _) hJ
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact (add_le_add (hb b ⟨hab,le_rfl⟩) h).trans (le_of_eq (by ring))

end
end TriangleSN15.Prime
end SN15Transfer


section SN15Real
namespace TriangleSN15.Prime
open Finset MeasureTheory
noncomputable section

def phD (t x : ℝ) := phase t x * ((t : ℂ) * Complex.I)

theorem phase_deriv (t x : ℝ) : HasDerivAt (phase t) (phD t x) x := by
  have hv : HasDerivAt (fun y : ℝ => t*y) t x := by
    simpa using (hasDerivAt_id' x).const_mul t
  exact (hv.ofReal_comp.mul_const Complex.I).cexp

theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_shift (s t x : ℝ) : phase (s-t) x * phase t x = phase s x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def realAtoms (a : ℕ) (t : ℝ) (j : ℕ) :=
  lam t (a+1+j) * (wt (pts a j) : ℂ)

def realDensity (t u : ℝ) := raw t u * (wt u : ℂ)

def realError (a n : ℕ) (t x y : ℝ) :=
  err (range n) (pts a) (realAtoms a t) (realDensity t) x y

theorem real_shift (a n : ℕ) (s t x y : ℝ) :
    realError a n s x y =
      err (range n) (pts a) (fun i => phase (s-t) (pts a i) * realAtoms a t i)
        (fun v => phase (s-t) v * realDensity t v) x y := by
  have hw : realAtoms a s = fun i => phase (s-t) (pts a i) * realAtoms a t i := by
    funext j
    have hh : Real.log ((a+1+j:ℕ):ℝ) = pts a j := by
      rw [show a+1+j = a+(j+1) by omega]
      simp [pts,mesh]
    unfold realAtoms lam
    rw [hh, ← phase_shift s t]
    ring
  have hg : realDensity s = fun v => phase (s-t) v * realDensity t v := by
    funext v
    unfold realDensity raw
    rw [← phase_shift s t]
    ring
  unfold realError
  rw [hw,hg]

theorem at_integer (a n : ℕ) (k : ℤ) {x y : ℝ}
    (hx : mesh a 0 ≤ x) (hy : y ≤ mesh a n) (hxy : x ≤ y) :
    realError a n k x y = localError a n k x y := by
  unfold realError err localError
  rw [intervalIntegral.integral_of_le hxy]
  have he : (∫ u in Set.Ioc x y, realDensity k u) = ∫ u in Set.Ioc x y, density a n k u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hmem : u ∈ Set.Ioc (mesh a 0) (mesh a n) := ⟨hx.trans_lt hu.1,hu.2.trans hy⟩
    rw [density,Set.indicator_of_mem hmem]
    rfl
  rw [he]
  rfl

set_option maxHeartbeats 600000 in
theorem nearby_frequency (a n : ℕ) (k : ℤ) {s x y P : ℝ}
    (hx : mesh a 0 ≤ x) (hy : y ≤ mesh a n) (hxy : x ≤ y)
    (hs : |s-k| ≤ 2)
    (hp : ∀ b ∈ Set.Icc x y, ‖localError a n k x b‖ ≤ P) :
    ‖realError a n s x y‖ ≤ (1+2*(y-x))*P := by
  have hc : Continuous (realDensity k) := by
    have := raw_cont (k:ℝ)
    unfold realDensity wt
    fun_prop
  have hphase : Continuous (phase (s-k)) :=
    continuous_iff_continuousAt.mpr (fun u => (phase_deriv _ u).continuousAt)
  have hd : Continuous (phD (s-k)) := hphase.mul continuous_const
  rw [real_shift a n s k x y]
  refine err_bound (range n) (pts a) (realAtoms a k) (P := P) (J := 2)
    hxy hc (phase_deriv (s-k)) hd (phase_norm _ _) ?_ ?_ ?_
  · intro u
    rw [phD, norm_mul, phase_norm, one_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hs
  · norm_num
  · intro u hu
    change ‖realError a n k x u‖ ≤ P
    rw [at_integer a n k hx (hu.2.trans hy) hu.1]
    exact hp u hu

end
end TriangleSN15.Prime
end SN15Real


section SN15Closed
namespace TriangleSN15.Prime
open MeasureTheory Finset
open TriangleSN15.Dyadic
noncomputable section

def closedError (a n : ℕ) (s x y : ℝ) :=
  (∑ j ∈ range n, if pts a j ∈ Set.Icc x y then realAtoms a s j else 0) -
    ∫ t in x..y, realDensity s t

theorem left_atom {a : ℕ} (ha : 0 < a) (n : ℕ) (s x : ℝ) :
    ‖∑ j ∈ range n, if pts a j = x then realAtoms a s j else 0‖ ≤ tailBound a n := by
  have hw : 0 ≤ wt (mesh a 0) := (Real.exp_pos _).le
  unfold tailBound
  by_cases he : ∃ j ∈ range n, pts a j = x
  · obtain ⟨j,hj,he⟩ := he
    rw [sum_eq_single_of_mem j hj, ite_eq_left he]
    · have e : ‖realAtoms a s j‖ = ‖atoms a 0 j‖ := by
        unfold realAtoms atoms lam
        simp only [norm_mul, phase_norm]
      rw [e]
      exact (atom_le ha (mem_range.mp hj) 0).trans
        (mul_le_mul_of_nonneg_right (by linarith) hw)
    · intro i hi hij
      apply ite_eq_right
      intro he'
      have hp : 0 < 1/((a:ℝ)+n) := by positivity
      rcases lt_or_gt_of_ne hij with h|h
      · linarith [pts_gap ha h (mem_range.mp hj)]
      · linarith [pts_gap ha h (mem_range.mp hi)]
  · rw [sum_eq_zero (fun i hi => ite_eq_right (fun h => he ⟨i,hi,h⟩)),norm_zero]
    have hl := Real.log_nonneg (show (1:ℝ) ≤ (a:ℝ)+n by
      exact_mod_cast (show 1 ≤ a+n by omega))
    exact mul_nonneg (by linarith) hw

theorem close_left {a : ℕ} (ha : 0 < a) (n : ℕ) (s : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    ‖closedError a n s x y‖ ≤ ‖realError a n s x y‖ + tailBound a n := by
  have e (j) : (if pts a j ∈ Set.Icc x y then realAtoms a s j else 0) =
      atomOn x (pts a j) (realAtoms a s j) y +
      (if pts a j = x then realAtoms a s j else 0) := by
    rcases lt_trichotomy (pts a j) x with h|h|h
    · simp [atomOn, h.ne, not_le.mpr h,not_lt.mpr h.le]
    · simp [atomOn,h,hxy]
    · simp [atomOn,h,h.le,h.ne']
  unfold closedError
  simp_rw [e, sum_add_distrib]
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (left_atom ha n s x))

def RealEstimate (K : ℝ) : Prop :=
  ∀ (a n R : ℕ) (S : Finset ℤ) (Z : Set ℝ) (D h : ℝ),
    0 < a → a+n ≤ 16*a → volume Z ≠ 0 → volume Z ≠ ⊤ → 0 < h → 64 ≤ D →
    (∀ k ∈ S, 4*(2*|(k:ℝ)| + ((a:ℝ)+n+2)^3 + 4) ≤ D) →
    1 ≤ D * step h R → step h R ≤ 1/((a:ℝ)+n) →
    (∀ z ∈ Z, mesh a 0 ≤ z ∧ z+h ≤ mesh a n) →
    let H := 2 * (1+2*h)^2 * centreCost K D h a n R S Z +
      2 * S.card * (tailBound a n)^2
    ∃ z ∈ Z, ∃ P : ℤ → ℝ, (∑ k ∈ S, P k^2) ≤ H ∧
      (∀ k ∈ S, ∀ s : ℝ, |s-k| ≤ 2 → ∀ x y, z ≤ x → x ≤ y → y ≤ z+h →
        ‖closedError a n s x y‖ ≤ P k) ∧
      (∀ (W : ℕ) (m : ℕ → ℤ → ℝ) (rows cols : ℝ), 0 ≤ rows → 0 ≤ cols →
        (∀ j ∈ range W, ∀ k ∈ S, 0 ≤ m j k) →
        (∀ j ∈ range W, ∑ k ∈ S, m j k ≤ rows) →
        (∀ k ∈ S, ∑ j ∈ range W, m j k ≤ cols) →
        (∑ j ∈ range W, (∑ k ∈ S, m j k * P k)^2) ≤ rows * (cols * H))

theorem real_of_local {K : ℝ} (hl : LocalEstimate K) : RealEstimate K := by
  intro a n R S Z D h ha hn hz hf hh hD hsize hs hshort hZ H
  obtain ⟨z,hz',P,hP,ht,hb,_⟩ := hl a n R S Z D h ha hn hz hf hh hD hsize hs hshort
  let Q := fun k => (1+2*h)*P k + tailBound a n
  have hq : (∑ k ∈ S, Q k ^ 2) ≤ H := by
    calc
      _ ≤ ∑ k ∈ S, (2*(1+2*h)^2 * P k^2 + 2*(tailBound a n)^2) := by
        apply sum_le_sum
        intro k _
        unfold Q
        nlinarith [sq_nonneg ((1+2*h)*P k - tailBound a n)]
      _ ≤ H := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        unfold H
        rw [show (S.card:ℝ)*(2*tailBound a n ^ 2) = 2*S.card*tailBound a n ^ 2 by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl
  refine ⟨z,hz',Q,hq,?_,?_⟩
  · intro k hk s hsk x y hx hxy hy
    have hx' : x ∈ Set.Icc z (z+h) := ⟨hx,hxy.trans hy⟩
    have hlocal : ∀ b ∈ Set.Icc x y, ‖localError a n k x b‖ ≤ P k :=
      fun b hbi => hb k hk x hx' b ⟨hx.trans hbi.1,hbi.2.trans hy⟩ hbi.1
    have he := nearby_frequency a n k ((hZ z hz').1.trans hx)
      (hy.trans (hZ z hz').2) hxy hsk hlocal
    exact (close_left ha n s hxy).trans
      (add_le_add (he.trans (mul_le_mul_of_nonneg_right (by linarith) (hP k))) le_rfl)
  · intro W m rows cols hr hc hm hr' hc'
    exact (bin_bound W S m Q rows cols hr hm hr' hc').trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hc) hr)

theorem real_of_frontier (H : Frontier) : ∃ K : ℝ, 0 < K ∧ RealEstimate K := by
  obtain ⟨K,hK,hl⟩ := local_of_frontier H
  exact ⟨K,hK,real_of_local hl⟩

end
end TriangleSN15.Prime
end SN15Closed


section SN15Count
/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach community Conjectures.TriangleLogSaving.SN12,
lines 209–284. The former private discrepancy and derivative lemmas are
exposed in this namespace, with the count theorem as an explicit input. -/
namespace TriangleSN15.Moment
open Finset
noncomputable section

def znM (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
def znMain (T : ℝ) :=
  T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))+7/8
def znD (y : ℝ) := Real.log (y/(2*Real.pi))/(2*Real.pi)
def ZeroCount : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - znMain T| ≤
        0.2 * Real.log T + 5
def znJ (Γ : Finset ℝ) (a b : ℝ) := Γ.filter (fun y => a < y ∧ y ≤ b)
def znCnt (Γ : Finset ℝ) (a b : ℝ) := ∑ y ∈ znJ Γ a b, (znM y:ℝ)


set_option maxHeartbeats 900000 in
lemma znDisc (Z : ZeroCount) (rh : RiemannHypothesis) {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (Γ : Finset ℝ) (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    |znCnt Γ a b - (znMain b - znMain a)| ≤ 0.2*Real.log a+0.2*Real.log b+10 := by
  obtain ⟨S,hS,h1⟩ := Z a ha
  obtain ⟨T,hT,h2⟩ := Z b (ha.trans hab)
  let L (y : ℝ) := (1/2:ℂ)+(y:ℂ)*Complex.I
  have hi (y : ℝ) : (L y).im = y := by simp [L]
  have hr (y : ℝ) : (L y).re = 1/2 := by norm_num [L]
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h,h',hx,hy,he⟩ := (hS z).mp hz
    exact (hT z).mpr ⟨h,h',hx,hy.trans hab,he⟩
  have himg : (znJ Γ a b).image L ⊆ T \ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hg,hy1,hy2⟩ := mem_filter.mp hy
    have he : riemannZeta (L y) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero ((hΓ y hy1 hy2).mp hg).ne'
    apply Finset.mem_sdiff.mpr
    rw [hT,hS,hr,hi]
    exact ⟨⟨by norm_num,by norm_num,by linarith,hy2,he⟩,fun h => hy1.not_ge h.2.2.2.1⟩
  let f (z : ℂ) := analyticOrderNatAt riemannZeta z
  have he : (∑ z ∈ (znJ Γ a b).image L, f z) = ∑ z ∈ T \ S, f z := by
    apply sum_subset himg
    intro z hz hn
    by_contra h0
    obtain ⟨hzt,hzs⟩ := mem_sdiff.mp hz
    obtain ⟨hu,hv,hw,hx,hz0⟩ := (hT z).mp hzt
    have hl : a < z.im := lt_of_not_ge fun h =>
      hzs ((hS z).mpr ⟨hu,hv,hw,h,hz0⟩)
    have htr : ¬ ∃ n : ℕ, z = -2*(n+1) := by
      rintro ⟨n,rfl⟩
      simp at hw
    have hn1 : z ≠ 1 := by intro h;subst z;simp at hw
    have hline : L z.im = z := Complex.ext ((hr _).trans (rh z hz0 htr hn1).symm) (hi _)
    have hm : 0 < znM z.im := by
      change 0 < f (L z.im)
      rw [hline];exact Nat.pos_of_ne_zero h0
    exact hn (mem_image.mpr ⟨z.im,mem_filter.mpr ⟨(hΓ _ hl hx).mpr hm,hl,hx⟩,hline⟩)
  rw [sum_image (show Set.InjOn L (znJ Γ a b) from fun x _ y _ h =>
    (hi x).symm.trans ((congrArg Complex.im h).trans (hi y)))] at he
  have hh := sum_sdiff (f:=f) hsub
  rw [← he] at hh
  have heq : (∑ z ∈ T, (f z:ℝ)) = znCnt Γ a b + ∑ z ∈ S, (f z:ℝ) := by
    unfold znCnt znM
    have ht := congrArg (fun n : ℕ => (n:ℝ)) hh.symm
    push_cast at ht
    exact ht
  push_cast at h1 h2
  unfold f at heq
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma znDer {x : ℝ} (hx : 0 < x) : HasDerivAt znMain (znD x) x := by
  have h1 := (hasDerivAt_id' x).div_const (2*Real.pi)
  have h2 := ((hasDerivAt_id' x).div_const (2*Real.pi*Real.exp 1)).log (by positivity)
  have h := (h1.mul h2).add_const (7/8:ℝ)
  convert h using 1
  · rfl
  unfold znD
  rw [← div_div x (2*Real.pi) (Real.exp 1),Real.log_div (by positivity) (Real.exp_ne_zero _),
    Real.log_exp]
  field_simp;ring

/-- On a single window the main term may be replaced by its tangent at a.
    The quadratic error in the window width is allowed in the moment estimate. -/
theorem tangent {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |znMain x - znMain a - (x-a)*znD a| ≤ (b-a)^2 / a := by
  have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  rcases hax.eq_or_lt with h|h
  · subst x
    simpa using (show 0 ≤ (b-a)^2/a by positivity)
  have hc : ContinuousOn znMain (Set.Icc a x) :=
    fun u hu => (znDer (ha.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hsl⟩ := exists_hasDerivAt_eq_slope znMain znD h hc
    (fun y hy => znDer (ha.trans hy.1))
  have hu0 := ha.trans hu.1
  have hlog : Real.log u - Real.log a ≤ (u-a)/a := by
    rw [← Real.log_div hu0.ne' ha.ne', sub_div, div_self ha.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hd : |znD u - znD a| ≤ (b-a)/a := by
    unfold znD
    rw [Real.log_div hu0.ne' (by positivity),Real.log_div ha.ne' (by positivity),
      ← sub_div, show Real.log u - Real.log (2*Real.pi) - (Real.log a - Real.log (2*Real.pi)) = Real.log u - Real.log a by ring, abs_of_nonneg
        (div_nonneg (sub_nonneg.mpr (Real.log_le_log ha hu.1.le)) (by positivity))]
    exact (div_le_self (sub_nonneg.mpr (Real.log_le_log ha hu.1.le)) hpi).trans
      (hlog.trans (div_le_div_of_nonneg_right
        (by linarith [hu.2] : u-a ≤ b-a) ha.le))
  have he : znMain x - znMain a = (x-a)*znD u := by
    rw [hsl, mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  rw [he, ← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr h)]
  exact (mul_le_mul (by linarith : x-a ≤ b-a) hd
    (abs_nonneg _) (by linarith : 0 ≤ b-a)).trans_eq (by ring)

end
end TriangleSN15.Moment
end SN15Count


section SN15Sum
/- Finite summation for the off-diagonal bound in SN15.md. -/
namespace TriangleSN15
open Finset
noncomputable section

def gapWeight (j i : ℕ) : ℝ :=
  1 / ((j:ℝ) + 1 - ((i+1:ℕ):ℝ)) - 1 / ((j:ℝ) + 1 - i)

theorem gapWeight_sum (j : ℕ) : (∑ i ∈ range j, gapWeight j i) ≤ 1 := by
  unfold gapWeight
  rw [sum_range_sub (fun i : ℕ => 1 / ((j:ℝ) + 1 - i))]
  rw [show (j:ℝ) + 1 - j = 1 by ring, Nat.cast_zero, sub_zero, div_one]
  exact sub_le_self _ (by positivity)

theorem gapWeight_lower {i j : ℕ} (h : i < j) :
    1 / ((j:ℝ) - i)^2 ≤ 2 * gapWeight j i := by
  have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  have h₁ : 0 < (j:ℝ) - i := by linarith
  have h₂ : 0 < (j:ℝ) + 1 - i := by linarith
  unfold gapWeight
  rw [Nat.cast_add, Nat.cast_one, show (j:ℝ)+1-((i:ℝ)+1) = j-(i:ℝ) by ring]
  field_simp
  nlinarith

def budget (W : ℕ) (b : ℝ) (e x : ℕ → ℝ) (near : ℕ → ℕ → Bool) : ℝ :=
  2 * W * (∑ i ∈ range W, e i) + (W:ℝ)^2 * b + (∑ i ∈ range W, x i)^2 +
  (∑ j ∈ range W, ((range j).filter (fun i => near j i = true)).card * x j) +
  ∑ j ∈ range W, x j

/- x j represents 1/T_j. The nonnegative e i controls the prime-weight
   discrepancy and b controls the compensation. near j i marks a close pair. -/
def WindowBound (W : ℕ) (C : ℕ → ℕ → ℂ) (r : ℝ) : Prop :=
  ∃ (U b : ℝ) (e x : ℕ → ℝ) (near : ℕ → ℕ → Bool),
    0 ≤ U ∧ 0 ≤ b ∧ (∀ i, 0 ≤ e i) ∧ (∀ i, 0 ≤ x i) ∧
    (∀ j < W, ∀ i < j,
     ‖C i j‖ ^ 2 ≤ U * ((e i + e j + b + x i * x j) +
        (if near j i then x j else 0) + x j * gapWeight j i)) ∧
    U * budget W b e x near ≤ r

theorem energy_le {W : ℕ} {C : ℕ → ℕ → ℂ} {r : ℝ} (h : WindowBound W C r) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖C i j‖ ^ 2) ≤ r := by
  obtain ⟨U,b,e,x,near,hU,hb,he,hx,hpoint,hbudget⟩ := h
  let f := fun i j => e i + e j + b + x i * x j
  have hrect :
      (∑ j ∈ range W, ∑ i ∈ range W, f i j) =
      2 * W * (∑ i ∈ range W, e i) + (W:ℝ)^2 * b + (∑ i ∈ range W, x i)^2 := by
    simp only [f, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← sum_mul, ← mul_sum]
    ring
  have hrow (j : ℕ) (hj : j ∈ range W) :
      (∑ i ∈ range j, ‖C i j‖ ^ 2) ≤
      U * ((∑ i ∈ range W, f i j) +
        ((range j).filter (fun i => near j i = true)).card * x j + x j) := by
    calc
      _ ≤ ∑ i ∈ range j, U * (f i j + (if near j i then x j else 0) +
          x j * gapWeight j i) :=
        sum_le_sum (fun i hi => hpoint j (mem_range.mp hj) i (mem_range.mp hi))
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum,
            ← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ hU
        have hp : (∑ i ∈ range j, f i j) ≤ ∑ i ∈ range W, f i j := by
          apply sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le)
          intro i _ _
          exact add_nonneg (add_nonneg (add_nonneg (he i) (he j)) hb)
            (mul_nonneg (hx i) (hx j))
        have hw := mul_le_mul_of_nonneg_left (gapWeight_sum j) (hx j)
        rw [mul_one] at hw
        exact add_le_add (add_le_add hp le_rfl) hw
  apply le_trans _ hbudget
  apply le_trans (sum_le_sum hrow)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, hrect]
  exact le_rfl

end
end TriangleSN15
end SN15Sum


section SN15Refutation
/- L-triangle-log-saving-s-n15, frozen statement 04a1492100ca954652444f3675bf55222b8ea242778f18aa486b603daef30341
   This file proves a reduction. AnalyticInput is an explicit hypothesis. -/
namespace TriangleSN15
open Filter Finset
noncomputable section

def Recorded : Prop :=
  RiemannHypothesis →
  ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
  let X := (N:ℝ)/2
  let L := Real.log X
  let η := (N:ℝ)^(-1/10:ℝ)
  let A := (N:ℝ)^(1/4:ℝ)
  let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
  ∀ (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ), 0 < W → t 0 = A →
  let B := t W
  (∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) →
  (∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) → B ∈ Γ →
  let M := ∑ y ∈ Γ, mult y
  M ≤ cap → (∀ y : ℝ, B < y → 0 < mult y →
    (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y) →
  let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  let δ := 2*Real.pi/L
  let s : ℝ → ℝ → ℝ := fun y c => δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
  let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
    ∑ y ∈ J i, let m := (mult y:ℝ)
               let v := Real.log n
               let u := s y c
               let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
               ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
  let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n =>
    (d r i c n + (if k = 0 then 1 else -1)*d r i (c+1/2) n)/2
  let H : (ℝ → ℂ) → ℂ := fun f => ∫ c in Set.Icc (0:ℝ) 1, f c*e (-4*Real.pi*c)
  let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
  let D : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun f g =>
   ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((Λ n*Λ m:ℝ):ℂ)*f n*g m else 0
  let C : ℕ → ℕ → ℂ := fun i j => 2*H (fun c => D (P 1 1 i c) (P 1 1 j c))
  a*(N:ℝ)^2*Real.log N^6 ≤
    ∑ j ∈ Finset.range W, ∑ i ∈ Finset.range j, ‖C i j‖^2

def admissible (N W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) : Prop :=
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
  let X := (N:ℝ)/2
  let η := (N:ℝ)^(-1/10:ℝ)
  let A := (N:ℝ)^(1/4:ℝ)
  let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
  0 < W ∧ t 0 = A ∧
  let B := t W
  (∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) ∧
  (∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) ∧ B ∈ Γ ∧
  let M := ∑ y ∈ Γ, mult y
  M ≤ cap ∧ (∀ y : ℝ, B < y → 0 < mult y →
    (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y)

def triangleForm (N : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) (i j : ℕ) (c : ℝ) : ℂ :=
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
  let X := (N:ℝ)/2
  let L := Real.log X
  let η := (N:ℝ)^(-1/10:ℝ)
  let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
  let δ := 2*Real.pi/L
  let s : ℝ → ℝ → ℝ := fun y c => δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
  let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
    ∑ y ∈ J i, let m := (mult y:ℝ)
               let v := Real.log n
               let u := s y c
               let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
               ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
  let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n =>
    (d r i c n + (if k = 0 then 1 else -1)*d r i (c+1/2) n)/2
  let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
  let D : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun f g =>
   ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((Λ n*Λ m:ℝ):ℂ)*f n*g m else 0
  D (P 1 1 i c) (P 1 1 j c)

def harmonic (f : ℝ → ℂ) : ℂ :=
  2 * ∫ c in Set.Icc (0:ℝ) 1, f c * Complex.exp (Complex.I * ((-4*Real.pi*c : ℝ) : ℂ))

def coeff (N : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) (i j : ℕ) : ℂ :=
  harmonic (triangleForm N t Γ i j)

def scale (N : ℕ) : ℝ := (N:ℝ)^2 * Real.log N^6
def rate (N : ℕ) : ℝ := (Real.log N)^(12:ℝ) / (N:ℝ)^(1/10:ℝ)

theorem rate_tends_zero : Tendsto rate atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (12:ℝ) (show (0:ℝ) < 1/10 by norm_num)).tendsto_div_nhds_zero
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact h'

def AnalyticInput : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ cut : ℕ, ∃ N : ℕ, cut ≤ N ∧
    ∃ W t Γ, admissible N W t Γ ∧
      WindowBound W (coeff N t Γ) ((K * rate N) * scale N)

theorem refute_of_estimates (rh : RiemannHypothesis) (hin : AnalyticInput) :
    ¬ Recorded := by
  intro lower
  obtain ⟨a,ha,N₀,h₀,hl⟩ := lower rh
  obtain ⟨K,_,hk⟩ := hin
  have hlim : Tendsto (fun n => K * rate n) atTop (nhds 0) := by
    simpa using rate_tends_zero.const_mul K
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds ha))
  obtain ⟨N,hN,W,t,Γ,had,hup⟩ := hk (max N₀ M)
  obtain ⟨hw,ht,hrec,hfull,hB,hcap,hnext⟩ := had
  have hlo : a * scale N ≤ ∑ j ∈ range W, ∑ i ∈ range j, ‖coeff N t Γ i j‖^2 := by
    rw [scale, ← mul_assoc]
    exact hl N (by omega) W t Γ hw ht hrec hfull hB hcap hnext
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpos : 0 < scale N := by
    unfold scale
    have := Real.log_pos hn
    positivity
  exact (mul_lt_mul_of_pos_right (hM N (by omega)) hpos).not_ge
    (hlo.trans (energy_le hup))

end
end TriangleSN15
end SN15Refutation


section SN15Harmonic
namespace TriangleSN15
open MeasureTheory
noncomputable section

/-- Passing a uniform squared bound through the second harmonic costs a factor of four. -/
theorem harmonic_sq_le {f : ℝ → ℂ} {B : ℝ}
    (hf : ∀ c ∈ Set.Icc (0:ℝ) 1, ‖f c‖^2 ≤ B) :
    ‖harmonic f‖^2 ≤ 4 * B := by
  have hB := (sq_nonneg _).trans (hf 0 ⟨le_rfl, zero_le_one⟩)
  let g := fun c : ℝ => f c * Complex.exp (Complex.I * ((-4*Real.pi*c : ℝ) : ℂ))
  have hg (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1) : ‖g c‖ ≤ Real.sqrt B := by
    have h := Real.sqrt_le_sqrt (hf c hc)
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    simpa [g, norm_mul, Complex.norm_exp] using h
  have hi : ‖∫ c in Set.Icc (0:ℝ) 1, g c‖ ≤ Real.sqrt B := by
    simpa [Real.volume_real_Icc] using
      (norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hg)
  change ‖(2:ℂ) * ∫ c in Set.Icc (0:ℝ) 1, g c‖^2 ≤ _
  rw [norm_mul, Complex.norm_ofNat, mul_pow]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [Real.sq_sqrt hB] at hs
  linarith

/-- Only the estimates for the unintegrated triangular sum and their total cost remain
    to be supplied for a given window partition. The coefficient here is the frozen one. -/
theorem window_of_uniform {N W : ℕ} {t : ℕ → ℝ} {Γ : Finset ℝ}
    {U b r : ℝ} {e x : ℕ → ℝ} {near : ℕ → ℕ → Bool}
    (hU : 0 ≤ U) (hb : 0 ≤ b) (he : ∀ i, 0 ≤ e i) (hx : ∀ i, 0 ≤ x i)
    (hpoint : ∀ j < W, ∀ i < j, ∀ c ∈ Set.Icc (0:ℝ) 1,
      ‖triangleForm N t Γ i j c‖^2 ≤ U * ((e i + e j + b + x i * x j) +
        (if near j i then x j else 0) + x j * gapWeight j i))
    (hbudget : 4 * U * budget W b e x near ≤ r) :
    WindowBound W (coeff N t Γ) r := by
  refine ⟨4*U,b,e,x,near,by positivity,hb,he,hx,?_,hbudget⟩
  intro j hj i hi
  rw [mul_assoc 4 U]
  exact harmonic_sq_le (hpoint j hj i hi)

end
end TriangleSN15
end SN15Harmonic


section SN15Kernel
namespace TriangleSN15.Moment
open MeasureTheory Real TriangleSN15.Prime
noncomputable section

/-- An integrable majorant for the constant-density part, including frequency zero. -/
def kernel (d v : ℝ) := 1 / (d + |v|)

theorem kernel_cont {d : ℝ} (hd : 0 < d) : Continuous (kernel d) := by
  unfold kernel
  exact continuous_const.div (continuous_const.add continuous_id.abs) (fun v => by
    change d + |v| ≠ 0
    positivity)

theorem kernel_integral {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (∫ v in Set.Ioc (-r) r, kernel d v) = 2 * log ((d+r)/d) := by
  have h0 : (∫ v in (0:ℝ)..r, kernel d v) = log ((d+r)/d) := by
    calc
      _ = ∫ v in (0:ℝ)..r, 1/(d+v) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hr.le] at hv
        simp [kernel, abs_of_nonneg hv.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun y : ℝ => 1/y) d, add_zero,
          integral_one_div_of_pos hd (by positivity)]
  have h1 : (∫ v in (-r)..0, kernel d v) = log ((d+r)/d) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) (kernel d)
    rw [neg_zero, show (fun v => kernel d (-v)) = kernel d by
      funext v; simp [kernel]] at h
    exact h.symm.trans h0
  rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((kernel_cont hd).intervalIntegrable (-r) 0) ((kernel_cont hd).intervalIntegrable 0 r),
    h1, h0, two_mul]

theorem phase_decay (a b v : ℝ) :
    ‖∫ x in a..b, phase v x‖ * |v| ≤ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  let c : ℂ := (v:ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero
  have he : phase v = fun x : ℝ => Complex.exp (c * x) := by
    funext x
    unfold phase c
    rw [Complex.ofReal_mul, mul_right_comm]
  have hn (x : ℝ) : ‖Complex.exp (c * x)‖ = 1 := by
    simpa only [he] using phase_norm v x
  have ht := norm_sub_le (Complex.exp (c * b)) (Complex.exp (c * a))
  rw [hn,hn] at ht
  rw [he, integral_exp_mul_complex hc, norm_div, show ‖c‖ = |v| by simp [c],
    div_mul_cancel₀ _ (abs_pos.mpr hv).ne']
  exact ht.trans (by norm_num)

theorem phase_kernel {a b : ℝ} (hab : a < b) (v : ℝ) :
    ‖∫ x in a..b, phase v x‖ ≤ 3 * kernel (1/(b-a)) v := by
  have hl : ‖∫ x in a..b, phase v x‖ ≤ 1 * |b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => (phase_norm v x).le)
  rw [one_mul, abs_of_pos (sub_pos.mpr hab)] at hl
  have hd : 0 < b-a := sub_pos.mpr hab
  have h := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1/(b-a))
  rw [mul_one_div (b-a),div_self hd.ne'] at h
  rw [kernel, mul_one_div, le_div_iff₀ (by positivity : 0 < 1/(b-a)+|v|), mul_add]
  linarith [phase_decay a b v]

end
end TriangleSN15.Moment
end SN15Kernel


section SN15Residual
namespace TriangleSN15.Moment
open MeasureTheory FourierTransform Real TriangleSN15.Prime TriangleSN15.Dyadic
noncomputable section

def transform (a b : ℝ) (R : ℝ → ℂ) (v : ℝ) :=
  ∫ x in a..b, phase v x * R x

theorem transform_eq {a b : ℝ} (hab : a ≤ b) (R : ℝ → ℂ) (v : ℝ) :
    transform a b R v = 𝓕 ((Set.Ioc a b).indicator R) ((-2*π)⁻¹ * v) := by
  rw [transform, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc,
    fourier_wave]
  have h (x : ℝ) : wave ((-2*π)⁻¹*v) x = phase v x := by
    unfold wave phase
    rw [show -2*π*x*((-2*π)⁻¹*v) = v*x by field_simp]
  apply integral_congr_ae
  filter_upwards with x
  rw [h]
  by_cases hx : x ∈ Set.Ioc a b <;> simp [hx]

/-- The factor 2π converts the Fourier normalization to angular frequency. -/
theorem transform_energy {a b P : ℝ} {R : ℝ → ℂ}
    (hab : a ≤ b) (hm : Measurable R) (hp : ∀ x ∈ Set.Icc a b, ‖R x‖ ≤ P) :
    Integrable (fun v => ‖transform a b R v‖^2) ∧
    (∫ v, ‖transform a b R v‖^2) ≤ 2*π * (P^2*(b-a)) := by
  let f := (Set.Ioc a b).indicator R
  have hf : MemLp f 2 := by
    apply (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
    apply MemLp.of_bound hm.aestronglyMeasurable P
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hp x ⟨hx.1.le,hx.2⟩
  have hi : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    apply Integrable.mono' (integrableOn_const (C := P) measure_Ioc_lt_top.ne)
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hp x ⟨hx.1.le,hx.2⟩
  have hsq : (∫ x, ‖f x‖^2) ≤ P^2 * (b-a) := by
    have h1 : Integrable (fun x => ‖f x‖^2) :=
      (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hf
    have h2 : Integrable ((Set.Ioc a b).indicator fun _ => P^2) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
    refine (integral_mono h1 h2 ?_).trans ?_
    · intro x
      by_cases hx : x ∈ Set.Ioc a b
      · simp only [f, Set.indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hp x ⟨hx.1.le,hx.2⟩) 2
      · simp [f,hx]
    · rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le hab,
        smul_eq_mul, mul_comm]
  obtain ⟨hfi,he⟩ := fourier_sq hi hf
  simp_rw [transform_eq hab R]
  constructor
  · exact hfi.comp_mul_left' (by positivity : (-2*π)⁻¹ ≠ 0)
  · rw [Measure.integral_comp_mul_left (fun x => ‖𝓕 f x‖^2), inv_inv, abs_mul,
      abs_of_pos pi_pos, smul_eq_mul, he, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem short_product {r v : ℝ} (hr : 0 < r) (hv : |v| ≤ r) (z : ℂ) :
    |v| * ‖z‖ ≤ 1/r + r^3 * ‖z‖^2 := by
  apply (mul_le_mul_of_nonneg_right hv (norm_nonneg z)).trans
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add, mul_one_div, div_self hr.ne']
  nlinarith [sq_nonneg (r^2*‖z‖ - 1), sq_nonneg (r^2*‖z‖)]

end
end TriangleSN15.Moment
end SN15Residual


section SN15Moment
namespace TriangleSN15.Moment
open MeasureTheory Finset Real TriangleSN15.Prime
noncomputable section

variable {ι : Type*} (J : Finset ι) (s : ι → ℝ) (w : ι → ℂ)

def series (v : ℝ) := ∑ i ∈ J, phase v (s i) * w i

def remainder (a C : ℝ) := err J s w (fun _ => (C:ℂ)) a

theorem remainder_measurable (a C : ℝ) : Measurable (remainder J s w a C) := by
  have h (i : ι) : Measurable (atomOn a (s i) (w i)) := by
    unfold atomOn
    simp only [Set.mem_Ioc]
    by_cases ha : a < s i
    · simp only [ha, true_and]
      exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    · simp [ha]
  unfold remainder err
  refine Measurable.sub (Finset.measurable_sum _ fun i _ => h i) ?_
  simp_rw [intervalIntegral.integral_const]
  fun_prop

set_option maxHeartbeats 600000 in
theorem expand {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ i ∈ J, s i ∈ Set.Ioc a b) (C v : ℝ) :
    series J s w v = (∫ x in a..b, phase v x) * (C:ℂ) +
      (phase v b * remainder J s w a C b -
       ((v:ℂ)*Complex.I) * transform a b (remainder J s w a C) v) := by
  have hphase : Continuous (phase v) :=
    continuous_iff_continuousAt.mpr (fun u => (phase_deriv _ u).continuousAt)
  have hc : Continuous (phD v) := hphase.mul continuous_const
  have h := err_parts J s w hab (continuous_const (y := (C:ℂ))) (phase_deriv v) hc
  have ht : (∫ x in a..b, phD v x * remainder J s w a C x) =
      ((v:ℂ)*Complex.I) * transform a b (remainder J s w a C) v := by
    rw [transform, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    unfold phD
    ring
  have he : err J s (fun i => phase v (s i) * w i) (fun x => phase v x * (C:ℂ)) a b =
      series J s w v - (∫ x in a..b, phase v x) * (C:ℂ) := by
    unfold err series
    rw [intervalIntegral.integral_mul_const]
    congr 1
    exact sum_congr rfl fun i hi => ite_eq_left (hs i hi)
  rw [he] at h
  rw [← ht]
  unfold remainder
  rw [← h]
  ring

def momentBound (D C P r : ℝ) :=
  6 * |C| * log (1+r*D) + 2*r*P + 2 + r^3 * (2*π * (P^2*D))

set_option maxHeartbeats 800000 in
theorem first_moment {a b C P r : ℝ} (hab : a < b) (hr : 0 < r)
    (hs : ∀ i ∈ J, s i ∈ Set.Ioc a b)
    (hp : ∀ x ∈ Set.Icc a b, ‖remainder J s w a C x‖ ≤ P) :
    (∫ v in Set.Ioc (-r) r, ‖series J s w v‖) ≤ momentBound (b-a) C P r := by
  let R := remainder J s w a C
  let d := 1/(b-a)
  have hd : 0 < d := one_div_pos.mpr (sub_pos.mpr hab)
  let T := Set.Ioc (-r) r
  let F := fun v => ‖transform a b R v‖^2
  obtain ⟨hit,het⟩ := transform_energy hab.le (remainder_measurable J s w a C) hp
  have hf : Integrable F := hit
  have hi : IntegrableOn (fun v => ‖series J s w v‖) T :=
    (show Continuous (fun v => ‖series J s w v‖) by
      unfold series phase; fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hk : IntegrableOn (fun v => 3 * |C| * kernel d v) T :=
    ((kernel_cont hd).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
  have hj : IntegrableOn (fun _ => P+1/r) T := integrableOn_const measure_Ioc_lt_top.ne
  have hg : IntegrableOn (fun v => r^3 * F v) T := (hf.const_mul _).integrableOn
  have hm := setIntegral_mono_on hi ((hk.add hj).add hg) measurableSet_Ioc
  have hpt : ∀ v ∈ T, ‖series J s w v‖ ≤
      (3 * |C| * kernel d v + (P+1/r)) + r^3 * F v := by
    intro v hv
    rw [expand J s w hab.le hs C]
    apply (norm_add_le _ _).trans
    apply (add_le_add le_rfl (norm_sub_le _ _)).trans
    simp only [norm_mul, phase_norm, one_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    have hv' : |v| ≤ r := abs_le.mpr ⟨hv.1.le,hv.2⟩
    have h1 := mul_le_mul_of_nonneg_right (phase_kernel hab v) (abs_nonneg C)
    have h2 := short_product hr hv' (transform a b R v)
    have h3 := hp b ⟨hab.le,le_rfl⟩
    unfold F R d
    unfold R at h2
    linarith only [h1,h2,h3]
  refine (hm hpt).trans ?_
  have hkj : IntegrableOn (fun v => 3 * |C| * kernel d v + (P+1/r)) T := hk.add hj
  change (∫ v in T, 3 * |C| * kernel d v + (P+1/r) + r^3 * F v) ≤ _
  rw [integral_add hkj hg, integral_add hk hj, integral_const_mul, integral_const_mul]
  unfold T
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : -r ≤ r), smul_eq_mul,
    kernel_integral hr hd]
  have hsum : (∫ v in Set.Ioc (-r) r, F v) ≤ 2*π * (P^2*(b-a)) :=
    (setIntegral_le_integral hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans het
  have hab0 := sub_pos.mpr hab
  rw [show (d+r)/d = 1+r*(b-a) by unfold d; field_simp]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ r^3))).trans ?_
  unfold momentBound
  apply le_of_eq
  field_simp
  ring

end
end TriangleSN15.Moment
end SN15Moment


section SN15Sampling
namespace TriangleSN15.Moment
open MeasureTheory Finset Real
noncomputable section

def cell (n : ℕ) := Set.Ioc (n:ℝ) (n+1)

theorem cells_disjoint {m n : ℕ} (hm : m < n) : Disjoint (cell m) (cell n) := by
  have he : (m:ℝ)+1 ≤ n := by exact_mod_cast hm
  exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (hx.2.trans he)) hy.1

/-- Compare samples to integrals on the disjoint right-hand unit cells.
    The interval on the right must contain the last cell too. -/
theorem sample_sum {p q E : ℝ} {g : ℝ → ℝ} {I : Finset ℕ}
    (hg : IntegrableOn g (Set.Ioc p q)) (hg0 : ∀ x, 0 ≤ g x)
    (hi : ∀ n ∈ I, p ≤ (n:ℝ) ∧ (n:ℝ)+1 ≤ q)
    (he : ∀ n ∈ I, ∀ x ∈ cell n, g n ≤ g x + E) :
    (∑ n ∈ I, g n) ≤ (∫ x in Set.Ioc p q, g x) + I.card * E := by
  have sub (n) (hn : n ∈ I) : cell n ⊆ Set.Ioc p q :=
    Set.Ioc_subset_Ioc (hi n hn).1 (hi n hn).2
  have hcell (n) (hn : n ∈ I) : IntegrableOn g (cell n) := hg.mono_set (sub n hn)
  have heach (n) (hn : n ∈ I) : g n ≤ (∫ x in cell n, g x) + E := by
    have hE : IntegrableOn (fun _ => E) (cell n) := integrableOn_const measure_Ioc_lt_top.ne
    have hvol : volume.real (cell n) = 1 := by
      rw [cell, volume_real_Ioc_of_le (by linarith)]
      ring
    have h := setIntegral_mono_on (integrableOn_const (C := g n) measure_Ioc_lt_top.ne)
      ((hcell n hn).add hE) measurableSet_Ioc (he n hn)
    change (∫ _ in cell n, g n) ≤ ∫ x in cell n, g x + E at h
    rwa [integral_add (hcell n hn) hE, setIntegral_const, setIntegral_const, hvol,
      one_smul,one_smul] at h
  have hd : Set.Pairwise (↑I : Set ℕ) (fun m n => Disjoint (cell m) (cell n)) := by
    intro m _ n _ h
    exact (lt_or_gt_of_ne h).elim cells_disjoint (fun e => (cells_disjoint e).symm)
  refine (sum_le_sum heach).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul,
    ← integral_biUnion_finset I (s := cell) (fun _ _ => measurableSet_Ioc) hd hcell]
  refine add_le_add (setIntegral_mono_set hg (Filter.Eventually.of_forall hg0) ?_) le_rfl
  filter_upwards with x hx
  obtain ⟨n,hn,hx⟩ := Set.mem_iUnion₂.mp hx
  exact sub n hn hx

/-- The variable change v = log x - L only costs the upper endpoint q. -/
theorem log_transfer {p q L r : ℝ} {f : ℝ → ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hl : -r ≤ log p - L) (hu : log q - L ≤ r)
    (hf : Continuous f) (hn : ∀ v, 0 ≤ f v) :
    (∫ x in Set.Ioc p q, f (log x-L)) ≤ q * ∫ v in Set.Ioc (-r) r, f v := by
  have hpos (x) (hx : x ∈ Set.Icc p q) := hp.trans_le hx.1
  have hlog : ContinuousOn (fun x => log x - L) (Set.Icc p q) :=
    (continuousOn_id.log (fun x hx => (hpos x hx).ne')).sub continuousOn_const
  have hi := hf.comp_continuousOn hlog
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc p q) :=
    continuousOn_id.inv₀ fun x hx => (hpos x hx).ne'
  have hfi : IntegrableOn (fun x => f (log x-L) * x⁻¹) (Set.Ioc p q) :=
    (hi.mul hinv).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : log p - L ≤ log q - L := by linarith [log_le_log hp hpq]
  have hcv : (∫ x in Set.Ioc p q, f (log x-L) * x⁻¹) =
      ∫ v in Set.Ioc (log p-L) (log q-L), f v := by
    rw [← intervalIntegral.integral_of_le hpq, ← intervalIntegral.integral_of_le hmono]
    refine intervalIntegral.integral_comp_mul_deriv (f := fun x => log x - L)
      (f' := fun x => x⁻¹) ?_ ?_ hf
    · rw [Set.uIcc_of_le hpq]
      exact fun x hx => (hasDerivAt_log (hpos x hx).ne').sub_const L
    · rw [Set.uIcc_of_le hpq]; exact hinv
  have ht : (∫ v in Set.Ioc (log p-L) (log q-L), f v) ≤ ∫ v in Set.Ioc (-r) r, f v :=
    setIntegral_mono_set (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall fun _ h => Set.Ioc_subset_Ioc hl hu h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (hp.trans_le hpq).le)
  rw [← hcv, ← integral_const_mul]
  apply setIntegral_mono_on (hi.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hfi.const_mul q) measurableSet_Ioc
  intro x hx
  have hx0 := hp.trans hx.1
  change f (log x-L) ≤ q * (f (log x-L) * x⁻¹)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hx.2 (hn (log x-L))]

end
end TriangleSN15.Moment
end SN15Sampling


section SN15Moved
namespace TriangleSN15.Moment
open Finset Real
noncomputable section

def complete (Γ : Finset ℝ) (a b : ℝ) :=
  ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)

def moved (Γ : Finset ℝ) (a b : ℝ) (s : ℝ → ℝ) (x : ℝ) :=
  (znJ Γ a b).filter (fun y => s y ≤ x)

def mass (J : Finset ℝ) := ∑ y ∈ J, (znM y:ℝ)

theorem mass_mono {I J : Finset ℝ} (h : I ⊆ J) : mass I ≤ mass J :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.cast_nonneg _

theorem bracket {Γ : Finset ℝ} {a b : ℝ} {s : ℝ → ℝ}
    (hs : ∀ y ∈ znJ Γ a b, |s y-y| ≤ 1) (x : ℝ) (hxb : x ≤ b+1) :
    znCnt Γ a (max a (x-1)) ≤ mass (moved Γ a b s x) ∧
      mass (moved Γ a b s x) ≤ znCnt Γ a (min b (x+1)) := by
  constructor
  · apply mass_mono
    intro y hy
    obtain ⟨hy',hay,hu⟩ := mem_filter.mp hy
    have hxy := (le_max_iff.mp hu).resolve_left (not_le.mpr hay)
    have hyb : y ≤ b := by linarith
    have hj : y ∈ znJ Γ a b := mem_filter.mpr ⟨hy',hay,hyb⟩
    exact mem_filter.mpr ⟨hj, by linarith [(abs_le.mp (hs y hj)).2]⟩
  · apply mass_mono
    intro y hy
    obtain ⟨hj,hx⟩ := mem_filter.mp hy
    obtain ⟨hy',hay,hyb⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hy',hay,le_min hyb (by linarith [(abs_le.mp (hs y hj)).1])⟩

def countCost (a b : ℝ) :=
  0.2 * log a + 0.2 * log b + 10 + (b-a)^2/a + 2 * |znD a|

theorem near_count (Z : ZeroCount) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {a b x u : ℝ} (ha : 3 ≤ a) (hΓ : complete Γ a b)
    (hu : u ∈ Set.Icc a b) (hux : |u-(x+1)| ≤ 2) :
    |znCnt Γ a u - (x-(a-1))*znD a| ≤ countCost a b := by
  have h0 : 0 < a := by linarith
  have h := znDisc Z rh ha hu.1 Γ (fun y hy hyu => hΓ y hy (hyu.trans hu.2))
  have h1 := tangent h0 hu.1 hu.2
  have h2 : |(u-(x+1))*znD a| ≤ 2 * |znD a| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hux (abs_nonneg _)
  have hlog := log_le_log (h0.trans_le hu.1) hu.2
  unfold countCost
  rw [abs_le] at h h1 h2 ⊢
  constructor <;> linarith

theorem moved_count (Z : ZeroCount) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {a b : ℝ} {s : ℝ → ℝ}
    (ha : 3 ≤ a) (hab : a ≤ b) (hΓ : complete Γ a b)
    (hs : ∀ y ∈ znJ Γ a b, |s y-y| ≤ 1)
    (x : ℝ) (hx : x ∈ Set.Icc (a-1) (b+1)) :
    |mass (moved Γ a b s x) - (x-(a-1))*znD a| ≤ countCost a b := by
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨h1,h2⟩ := bracket hs x hx2
  have hl : max a (x-1) ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (by linarith)⟩
  have hu : min b (x+1) ∈ Set.Icc a b := ⟨le_min hab (by linarith), min_le_left _ _⟩
  have h3 := near_count Z rh (x := x) ha hΓ hl (by
    rw [abs_le]; constructor
    · linarith [le_max_right a (x-1)]
    · have := max_le (by linarith : a ≤ x+1) (by linarith : x-1 ≤ x+1)
      linarith)
  have h4 := near_count Z rh (x := x) ha hΓ hu (by
    rw [abs_le]; constructor
    · have := le_min (by linarith : x-1 ≤ b) (by linarith : x-1 ≤ x+1)
      linarith
    · linarith [min_le_right b (x+1)])
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

end
end TriangleSN15.Moment
end SN15Moved


section SN15ZeroMoment
namespace TriangleSN15.Moment
open MeasureTheory Finset Real TriangleSN15.Prime
noncomputable section

def multiplicity (y : ℝ) : ℂ := ((znM y : ℝ) : ℂ)

theorem shifted_support {Γ : Finset ℝ} {a b : ℝ} {s : ℝ → ℝ}
    (hs : ∀ y ∈ znJ Γ a b, |s y-y| ≤ 1) :
    ∀ y ∈ znJ Γ a b, s y ∈ Set.Ioc (a-1) (b+1) := by
  intro y hy
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hy
  obtain ⟨hl,hu⟩ := abs_le.mp (hs y hy)
  constructor <;> linarith

theorem count_eq {Γ : Finset ℝ} {a b : ℝ} {s : ℝ → ℝ}
    (hs : ∀ y ∈ znJ Γ a b, |s y-y| ≤ 1) (x : ℝ) :
    remainder (znJ Γ a b) s multiplicity (a-1) (znD a) x =
      ((mass (moved Γ a b s x) - (x-(a-1))*znD a : ℝ) : ℂ) := by
  unfold remainder err mass moved
  rw [intervalIntegral.integral_const, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.real_smul, sum_filter, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  simp [multiplicity, atomOn, (shifted_support hs y hy).1, apply_ite Complex.ofReal]

/-- All multiplicities are the analytic orders of the actual zeta zeros.
    The perturbations may depend arbitrarily on the ordinate. -/
theorem zero_moment (Z : ZeroCount) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {a b r : ℝ} {s : ℝ → ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (hr : 0 < r) (hΓ : complete Γ a b)
    (hs : ∀ y ∈ znJ Γ a b, |s y-y| ≤ 1) :
    (∫ v in Set.Ioc (-r) r, ‖series (znJ Γ a b) s multiplicity v‖) ≤
      momentBound (b-a+2) (znD a) (countCost a b) r := by
  rw [show b-a+2 = (b+1)-(a-1) by ring]
  refine first_moment _ _ _ (by linarith) hr (shifted_support hs) ?_
  intro x hx
  rw [count_eq hs, Complex.norm_real, Real.norm_eq_abs]
  exact moved_count Z rh ha hab hΓ hs x hx

def snap (δ c y : ℝ) := δ * ((⌊y/δ-c+1/2⌋ : ℤ) + c)

/-- The snapped frequencies in the frozen task, uniformly in the shift. -/
theorem snapped_moment (Z : ZeroCount) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {a b r δ : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (hr : 0 < r) (hΓ : complete Γ a b) (hd : 0 < δ) (hd' : δ ≤ 2) (c : ℝ) :
    (∫ v in Set.Ioc (-r) r, ‖series (znJ Γ a b) (snap δ c) multiplicity v‖) ≤
      momentBound (b-a+2) (znD a) (countCost a b) r := by
  exact zero_moment Z rh ha hab hr hΓ (fun y _ =>
    (snapped_distance y c δ hd).trans (by linarith))

end
end TriangleSN15.Moment
end SN15ZeroMoment


section SN15Shape
namespace TriangleSN15.Moment
open MeasureTheory Finset Real TriangleSN15.Prime
open scoped ComplexConjugate
noncomputable section

def shape (J : Finset ℝ) (s : ℝ → ℝ) (L x : ℝ) :=
  ‖series J s multiplicity (log x - L)‖

def mainWave (J : Finset ℝ) (s : ℝ → ℝ) (x : ℝ) :=
  series J s multiplicity (log x) / (Real.sqrt x : ℂ)

def slopeCost (J : Finset ℝ) (s : ℝ → ℝ) :=
  ∑ y ∈ J, |s y| * ‖multiplicity y‖

theorem reverse_norm (J : Finset ℝ) (s : ℝ → ℝ) (x : ℝ) :
    ‖mainWave J (fun y => -s y) x‖ = ‖mainWave J s x‖ := by
  have hphase (v t : ℝ) : conj (phase v t) = phase v (-t) := by
    rw [phase, phase, ← Complex.exp_conj]
    congr 1
    simp
  have he : conj (mainWave J s x) = mainWave J (fun y => -s y) x := by
    simp [mainWave,series,map_sum,hphase,multiplicity]
  rw [← he, Complex.norm_conj]

theorem slope_bound {J : Finset ℝ} {s : ℝ → ℝ} {B : ℝ}
    (hs : ∀ y ∈ J, |s y| ≤ B) : slopeCost J s ≤ B * mass J := by
  unfold slopeCost mass
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  simpa [multiplicity] using mul_le_mul_of_nonneg_right (hs y hy) (norm_nonneg (multiplicity y))

theorem wave_norm (J : Finset ℝ) {L : ℝ} (hL : 0 < L) (c x : ℝ) :
    let s := snap (2 * π / L) c
    ‖mainWave J s x‖ = shape J s L x / Real.sqrt x := by
  let s := snap (2 * π / L) c
  have h (y : ℝ) : phase L (s y) = phase (2*π) c := by
    have h0 := snapped_phase y c L hL
    change Complex.exp (Complex.I * (((s y)*L : ℝ):ℂ)) = _ at h0
    unfold phase
    rw [mul_comm L, mul_comm _ Complex.I, h0, mul_comm Complex.I]
  have he : series J s multiplicity (log x) =
      phase (2*π) c * series J s multiplicity (log x-L) := by
    unfold series
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← phase_shift (log x) L, h, mul_comm (phase (log x - L) (s y)), mul_assoc]
  change ‖series J s multiplicity (log x) / (Real.sqrt x : ℂ)‖ = _
  rw [he, norm_div, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rfl

theorem phase_diff (z v u : ℝ) :
    ‖phase v z - phase u z‖ ≤ |v-u| * |z| := by
  have he : phase v z - phase u z = (phase (v-u) z - 1) * phase u z := by
    rw [sub_mul, phase_shift, one_mul]
  rw [he,norm_mul,phase_norm,mul_one,phase,mul_comm _ Complex.I,← abs_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem series_diff (J : Finset ℝ) (s : ℝ → ℝ) (v u : ℝ) :
    ‖series J s multiplicity v - series J s multiplicity u‖ ≤ |v-u| * slopeCost J s := by
  unfold series slopeCost
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_diff _ _ _) (norm_nonneg _)

theorem shape_step {p x y : ℝ} (J : Finset ℝ) (s : ℝ → ℝ) (L : ℝ)
    (hp : 0 < p) (hpx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ x+1) :
    shape J s L x ≤ shape J s L y + slopeCost J s / p := by
  have hx := hp.trans_le hpx
  have hy0 := hx.trans_le hxy
  have hlog : |(log x-L)-(log y-L)| ≤ 1/p := by
    rw [show log x-L-(log y-L) = -(log y-log x) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (log_le_log hx hxy)), ← log_div hy0.ne' hx.ne']
    refine (log_le_sub_one_of_pos (div_pos hy0 hx)).trans ?_
    apply le_trans _ (one_div_le_one_div_of_le hp hpx)
    field_simp
    linarith
  have hpos : 0 ≤ slopeCost J s := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  unfold shape
  apply sub_le_iff_le_add'.mp
  refine (norm_sub_norm_le _ _).trans ((series_diff J s _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_right hlog hpos).trans_eq (by ring)

theorem series_cont (J : Finset ℝ) (s : ℝ → ℝ) :
    Continuous (fun v => ‖series J s multiplicity v‖) := by
  unfold series phase
  fun_prop

theorem shape_cont {p q : ℝ} (J : Finset ℝ) (s : ℝ → ℝ) (L : ℝ) (hp : 0 < p) :
    ContinuousOn (shape J s L) (Set.Icc p q) := by
  have hpos (x) (hx : x ∈ Set.Icc p q) := hp.trans_le hx.1
  have hlog : ContinuousOn (fun x => log x - L) (Set.Icc p q) :=
    (continuousOn_id.log (fun x hx => (hpos x hx).ne')).sub continuousOn_const
  exact (series_cont J s).comp_continuousOn hlog

end
end TriangleSN15.Moment
end SN15Shape


section SN15Weights
namespace TriangleSN15.Moment
open Finset MeasureTheory Real ArithmeticFunction
noncomputable section

/- The continuous and von Mangoldt weighted first moments follow from the
    same logarithmic first moment. The last unit cell may protrude past u. -/
set_option maxHeartbeats 800000 in
theorem weighted_transfer {J : Finset ℝ} {I : Finset ℕ} {p q u L r H B : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hu : u ≤ q) (hL : 0 < L)
    (hl : -r ≤ log p - L) (hh : log q - L ≤ r)
    (hi : ∀ n ∈ I, p ≤ (n:ℝ) ∧ (n:ℝ)+1 ≤ q) (c : ℝ)
    (hs : ∀ y ∈ J, |snap (2*π/L) c y| ≤ B)
    (hm : (∫ v in Set.Ioc (-r) r, ‖series J (snap (2*π/L) c) multiplicity v‖) ≤ H) :
    let f := mainWave J (snap (2*π/L) c)
    (∫ x in Set.Ioc p u, ‖f x‖) ≤ q * H / √p ∧
    (∑ n ∈ I, vonMangoldt n * ‖f n‖) ≤
      log q * (q * H + I.card * (B * mass J / p)) / √p := by
  let s := snap (2*π/L) c
  let g := shape J s L
  have hgi : IntegrableOn g (Set.Ioc p q) :=
    (shape_cont J s L hp).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgn (x) : 0 ≤ g x := norm_nonneg _
  have hg : (∫ x in Set.Ioc p q, g x) ≤ q * H :=
    (log_transfer hp hpq hl hh (series_cont J s) (fun _ => norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hm (hp.trans_le hpq).le)
  have he (x : ℝ) : ‖mainWave J s x‖ = g x / √x := wave_norm J hL c x
  have hpt (x : ℝ) (hx : p ≤ x) : ‖mainWave J s x‖ ≤ g x / √p := by
    rw [he]
    exact div_le_div_of_nonneg_left (hgn x) (sqrt_pos_of_pos hp) (sqrt_le_sqrt hx)
  constructor
  · have hfi : IntegrableOn (fun x => ‖mainWave J s x‖) (Set.Ioc p u) := by
      simp_rw [he]
      have hc : ContinuousOn (fun x => g x / √x) (Set.Icc p u) :=
        (shape_cont J s L hp).div continuous_sqrt.continuousOn
          (fun x hx => (sqrt_pos_of_pos (hp.trans_le hx.1)).ne')
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hgu : IntegrableOn g (Set.Ioc p u) := hgi.mono_set (Set.Ioc_subset_Ioc le_rfl hu)
    refine (setIntegral_mono_on hfi (hgu.div_const (√p)) measurableSet_Ioc
      (fun x hx => hpt x hx.1.le)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right ((setIntegral_mono_set hgi (Filter.Eventually.of_forall hgn)
      (Filter.Eventually.of_forall fun _ hx => Set.Ioc_subset_Ioc le_rfl hu hx)).trans hg)
      (sqrt_nonneg p)
  · have hsample : (∑ n ∈ I, g n) ≤ q * H + I.card * (B * mass J / p) := by
      refine (sample_sum (E := B * mass J / p) hgi hgn hi ?_).trans
        (add_le_add hg le_rfl)
      intro n hn x hx
      exact (shape_step J s L hp (hi n hn).1 hx.1.le hx.2).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (slope_bound hs) hp.le))
    calc
      _ ≤ ∑ n ∈ I, log q * (g n / √p) := by
        apply sum_le_sum
        intro n hn
        have hnq : (n:ℝ) ≤ q := by linarith [(hi n hn).2]
        have hv : vonMangoldt n ≤ log q :=
          vonMangoldt_le_log.trans (log_le_log (hp.trans_le (hi n hn).1) hnq)
        exact mul_le_mul hv (hpt n (hi n hn).1) (norm_nonneg (mainWave J s n)) (log_nonneg hq)
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsample (log_nonneg hq))
          (sqrt_nonneg _)

end
end TriangleSN15.Moment
end SN15Weights


section SN15WindowMoment
namespace TriangleSN15.Moment
open Finset MeasureTheory Real ArithmeticFunction
noncomputable section

def band (N : ℕ) (X η : ℝ) :=
  (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))

theorem log_band {X η : ℝ} (hX : 0 < X) (he : 0 < η) (he' : η ≤ 1/2)
    (hxe : 1 ≤ X*η) :
    -(2*η) ≤ log (X*(1-η)) - log X ∧
    log (X*(1+η)+1) - log X ≤ 2*η := by
  have hp : 0 < X*(1-η) := mul_pos hX (by linarith)
  have hq : 0 < X*(1+η)+1 := by positivity
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hX hp)
    rw [log_div hX.ne' hp.ne'] at h
    have hl : X/(X*(1-η)) ≤ 1+2*η := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left he' (mul_pos hX he).le]
    linarith
  · rw [← log_div hq.ne' hX.ne']
    refine (log_le_sub_one_of_pos (div_pos hq hX)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hX]
    nlinarith

/-- Explicit version of (10) for the exact closed band of integers.
    Use q = upper endpoint + 1 to integrate the last sample's full cell. -/
theorem window_moment (Z : ZeroCount) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {a b X η : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (hΓ : complete Γ a b) (hX : 0 < X) (hL : π ≤ log X)
    (he : 0 < η) (he' : η ≤ 1/2) (hxe : 1 ≤ X*η) (N : ℕ) (c : ℝ) :
    let p := X*(1-η)
    let u := X*(1+η)
    let q := u+1
    let J := znJ Γ a b
    let I := band N X η
    let f := mainWave J (snap (2*π/log X) c)
    let H := momentBound (b-a+2) (znD a) (countCost a b) (2*η)
    (∫ x in Set.Ioc p u, ‖f x‖) ≤ q * H / √p ∧
    (∑ n ∈ I, vonMangoldt n * ‖f n‖) ≤
      log q * (q * H + I.card * ((b+1) * mass J / p)) / √p := by
  have hl := pi_pos.trans_le hL
  have hd : 0 < 2*π/log X := by positivity
  have hd' : 2*π/log X ≤ 2 := (div_le_iff₀ hl).mpr (by linarith)
  have hp := mul_pos hX (by linarith : 0 < 1-η)
  have hpq : X*(1-η) ≤ X*(1+η)+1 := by nlinarith
  have hq : 1 ≤ X*(1+η)+1 := le_add_of_nonneg_left (by positivity)
  obtain ⟨hlow,hhigh⟩ := log_band hX he he' hxe
  have hI (n) (hn : n ∈ band N X η) : X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ)+1 ≤ X*(1+η)+1 := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
    exact ⟨h1,by linarith⟩
  have hs (y) (hy : y ∈ znJ Γ a b) : |snap (2*π/log X) c y| ≤ b+1 := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hy
    have h : |snap (2*π/log X) c y-y| ≤ (2*π/log X)/2 := snapped_distance y c _ hd
    rw [abs_le] at h ⊢
    constructor <;> linarith
  exact weighted_transfer hp hpq hq (by linarith : X*(1+η) ≤ X*(1+η)+1) hl
    hlow hhigh hI c hs (snapped_moment Z rh ha hab (by positivity) hΓ hd hd' c)

end
end TriangleSN15.Moment
end SN15WindowMoment

