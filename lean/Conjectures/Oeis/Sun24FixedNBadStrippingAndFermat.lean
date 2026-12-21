import Mathlib

noncomputable section

namespace SunFixed
open Finset
open scoped ComplexConjugate

def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * (↑(2 * Real.pi * x : ℝ) : ℂ))

@[simp] lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  rw [wave, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

lemma wave_int (m : ℤ) : wave m = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

lemma wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  have e : wave (-y) = conj (wave y) := by
    unfold wave
    rw [← Complex.exp_conj]
    simp [map_ofNat]
  rw [sub_eq_add_neg, wave_add, e]

lemma wave_dist (x : ℝ) : ‖wave x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [wave, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2), show 2*Real.pi*x/2 = Real.pi*x by ring]

lemma wave_low {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) : x ≤ ‖1 - wave x‖ := by
  rw [norm_sub_rev, wave_dist]
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (show 0 ≤ Real.pi*x by positivity)
    (show Real.pi*x ≤ Real.pi/2 by nlinarith)
  rw [show 2/Real.pi*(Real.pi*x) = 2*x by field_simp] at h
  linarith [le_abs_self (Real.sin (Real.pi*x))]

lemma wave_high (x y : ℝ) : ‖wave x - wave y‖ ≤ 8 * |x-y| := by
  calc
    _ = ‖wave (x-y) - 1‖ := by
      have e : wave x - wave y = (wave (x-y)-1)*wave y := by
        rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
      rw [e, norm_mul, norm_wave, mul_one]
    _ ≤ 8 * |x-y| := by
      rw [wave_dist]
      have h := Real.abs_sin_le_abs (x := Real.pi*(x-y))
      rw [abs_mul, abs_of_pos Real.pi_pos] at h
      nlinarith [Real.pi_le_four, abs_nonneg (x-y)]

def shift (f : ℕ → ℝ) (a i : ℕ) := f (a+i) - f i

def waveSum (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range n, wave (f i)

lemma firstDifference (n : ℕ) (f : ℕ → ℝ) {b D : ℝ} (hb : 0 < b)
    (bounds : ∀ i ≤ n, b ≤ shift f 1 i ∧ shift f 1 i ≤ D*b ∧ shift f 1 i ≤ 1/2)
    (mon : ∀ i < n, shift f 1 i ≤ shift f 1 (i+1)) :
    ‖waveSum n f‖ ≤ (2+8*D)/b := by
  let z := fun i => wave (f i)
  let d := shift f 1
  let a := fun i => 1 - wave (d i)
  let w := fun i => (a i)⁻¹
  have hz (i) : ‖z i‖ = 1 := norm_wave _
  have ha (i) (hi : i ≤ n) : b ≤ ‖a i‖ :=
    (bounds i hi).1.trans (wave_low (hb.le.trans (bounds i hi).1) (bounds i hi).2.2)
  have hne (i) (hi : i ≤ n) : a i ≠ 0 := norm_pos_iff.mp (hb.trans_le (ha i hi))
  have hw (i) (hi : i ≤ n) : ‖w i * z i‖ ≤ 1/b := by
    rw [norm_mul, hz, mul_one, one_div]
    unfold w
    rw [norm_inv]
    exact inv_anti₀ hb (ha i hi)
  have hv (i) (hi : i < n) :
      ‖(w (i+1) - w i) * z (i+1)‖ ≤ 8/b^2*(d (i+1) - d i) := by
    have e : w (i+1)-w i = (a i-a (i+1))/(a i*a (i+1)) := by
      unfold w
      field_simp [hne i hi.le, hne (i+1) hi]
    rw [norm_mul, hz, mul_one, e, norm_div, norm_mul,
      show 8/b^2*(d (i+1) - d i) = 8*(d (i+1)-d i)/(b*b) by ring]
    apply div_le_div₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr (mon i hi))) ?_
      (by positivity) (mul_le_mul (ha i hi.le) (ha (i+1) hi) hb.le (norm_nonneg _))
    rw [show a i - a (i+1) = wave (d (i+1)) - wave (d i) by unfold a; ring]
    simpa only [abs_of_nonneg (sub_nonneg.mpr (mon i hi)), d] using wave_high (d (i+1)) (d i)
  have e : waveSum n f = (w 0 * z 0 - w n * z n) +
      ∑ i ∈ range n, (w (i+1)-w i)*z (i+1) := by
    rw [← sum_range_sub' (fun i => w i * z i) n, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h : a i * z i = z i - z (i+1) := by
      unfold a z d shift
      rw [sub_mul, one_mul, ← wave_add, sub_add_cancel, Nat.add_comm 1 i]
    have p : w i * (z i - z (i+1)) = z i := by
      rw [← h, show w i = (a i)⁻¹ from rfl, ← mul_assoc, inv_mul_cancel₀
        (hne i (mem_range.mp hi).le), one_mul]
    change z i = _
    linear_combination -p
  rw [e]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hw 0 (Nat.zero_le _)) (hw n le_rfl)))
    (norm_sum_le_of_le _ (fun i hi => hv i (mem_range.mp hi)))) ?_)
  rw [← mul_sum, sum_range_sub]
  have h : d n - d 0 ≤ D*b := by
    have u : d n ≤ D*b := (bounds n le_rfl).2.1
    have v : b ≤ d 0 := (bounds 0 (Nat.zero_le _)).1
    linarith
  calc
    _ ≤ 1/b + 1/b + 8/b^2 * (D*b) := by gcongr
    _ = _ := by field_simp; ring

end SunFixed

namespace SunFixed
open Finset
open scoped ComplexConjugate

lemma waveSum_le (n : ℕ) (f : ℕ → ℝ) : ‖waveSum n f‖ ≤ n := by
  unfold waveSum
  simpa using norm_sum_le (range n) (fun i => wave (f i))

lemma sum_sq_le (s : ℕ) (z : ℕ → ℂ) :
    ‖∑ i ∈ range s, z i‖^2 ≤ s * ∑ i ∈ range s, ‖z i‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simpa using sum_mul_sq_le_sq_mul_sq (range s) (fun _ => (1:ℝ)) (fun i => ‖z i‖)

lemma gram (n R : ℕ) (t : ℕ → ℕ → ℝ) (A : ℕ → ℝ)
    (ha : ∀ h > 0, 0 ≤ A h)
    (hav : ∀ j h : ℕ, 0 < h → j+h < R →
      ‖waveSum n (fun i => t (j+h) i - t j i)‖ ≤ A h) :
    ∑ i ∈ range n, ‖∑ j ∈ range R, wave (t j i)‖ ^ 2 ≤
      (R:ℝ) * ((n:ℝ) + 2 * ∑ l ∈ range R, A (l+1)) := by
  suffices H : ∀ r ≤ R, ∑ i ∈ range n, ‖∑ j ∈ range r, wave (t j i)‖ ^ 2 ≤
      (r:ℝ) * ((n:ℝ) + 2 * ∑ l ∈ range R, A (l+1)) from H R le_rfl
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    have diag (i : ℕ) : ‖∑ j ∈ range (r+1), wave (t j i)‖ ^ 2 =
        ‖∑ j ∈ range r, wave (t j i)‖ ^ 2 + 1 +
        2 * ∑ j ∈ range r, (wave (t r i - t j i)).re := by
      rw [sum_range_succ, add_comm _ (wave (t r i)), Complex.sq_norm, Complex.normSq_add,
        Complex.normSq_eq_norm_sq, norm_wave, one_pow, Complex.normSq_eq_norm_sq, add_comm (1:ℝ), map_sum, mul_sum, Complex.re_sum]
      simp_rw [wave_sub]
    have off : (∑ i ∈ range n, ∑ j ∈ range r, (wave (t r i - t j i)).re) ≤
        ∑ l ∈ range R, A (l+1) := by
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ range r, A (r - 1 - j + 1) := by
          apply sum_le_sum
          intro j hj
          have hj' := mem_range.mp hj
          have b := hav j (r-1-j+1) (by omega) (by omega)
          rw [show j+(r-1-j+1)=r by omega] at b
          rw [← Complex.re_sum]
          exact (Complex.re_le_norm _).trans b
        _ = ∑ l ∈ range r, A (l+1) := sum_range_reflect (fun l => A (l+1)) r
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun l _ _ => ha _ (Nat.succ_pos l))
    simp_rw [diag]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_succ]
    linarith [ih (by omega)]

lemma waveSum_shift (n : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    ‖waveSum n f - waveSum n (fun i => f (a+i))‖ ≤ 2*a := by
  have e : waveSum n f - waveSum n (fun i => f (a+i)) =
      waveSum a f - waveSum a (fun i => f (n+i)) := by
    unfold waveSum
    have h := sum_range_add (fun i => wave (f i)) n a
    rw [Nat.add_comm, sum_range_add] at h
    linear_combination -h
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (waveSum_le _ _) (waveSum_le _ _))

lemma vanDerCorput (n R : ℕ) (hr : 0 < R) (f : ℕ → ℝ) (A : ℕ → ℝ)
    (ha : ∀ h > 0, 0 ≤ A h)
    (hav : ∀ j h : ℕ, 0 < h → j+h < R →
      ‖waveSum n (fun i => shift f h (j+i))‖ ≤ A h) :
    (R:ℝ) * ‖waveSum n f‖^2 ≤
      2 * n * ((n:ℝ) + 2 * ∑ l ∈ range R, A (l+1)) + 8 * (R:ℝ)^3 := by
  let t := fun j i => f (j+i)
  let z := fun i => ∑ j ∈ range R, wave (t j i)
  have hsum : ‖∑ i ∈ range n, z i‖^2 ≤
      n * (R * ((n:ℝ) + 2 * ∑ l ∈ range R, A (l+1))) := by
    apply (sum_sq_le n z).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply gram n R t A ha
    intro j h hh hR
    simpa only [t, shift, Nat.add_comm j h, Nat.add_assoc] using hav j h hh hR
  have hdiff : ‖(R:ℂ) * waveSum n f - ∑ i ∈ range n, z i‖ ≤ 2 * (R:ℝ)^2 := by
    have e : (R:ℂ) * waveSum n f - ∑ i ∈ range n, z i =
        ∑ j ∈ range R, (waveSum n f - waveSum n (t j)) := by
      unfold z
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
      rfl
    rw [e]
    calc
      _ ≤ ∑ _j ∈ range R, 2*(R:ℝ) := by
        apply norm_sum_le_of_le
        intro j hj
        exact (waveSum_shift n f j).trans (by gcongr; exact (mem_range.mp hj).le)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have b := norm_le_norm_add_norm_sub (∑ i ∈ range n, z i) ((R:ℂ) * waveSum n f)
  rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at b
  have q : (R:ℝ) * ‖waveSum n f‖ ≤ ‖∑ i ∈ range n, z i‖ + 2 * (R:ℝ)^2 := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (R:ℝ) by positivity)
  have h1 := pow_le_pow_left₀ (by positivity) q 2
  nlinarith only [h1, hsum, sq_nonneg (‖∑ i ∈ range n, z i‖ - 2 * (R:ℝ)^2)]

end SunFixed

namespace SunFixed
open Finset

lemma harmonic_block (a X : ℕ) (ha : 0 < a) (hx : 0 < X) :
    (∑ j ∈ range (a*X), 1 / ((j:ℝ)+1)) ≤ (∑ j ∈ range a, 1 / ((j:ℝ)+1)) + X := by
  have he : a+(a*X-a)=a*X := Nat.add_sub_of_le (Nat.le_mul_of_pos_right a hx)
  have h := sum_range_add (fun j => 1 / ((j:ℝ)+1)) a (a*X-a)
  rw [he] at h
  rw [h]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _ ∈ range (a*X-a), 1 / (a:ℝ) := by
      apply sum_le_sum
      intro j _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [(show 0 ≤ (j:ℝ) by positivity)]
    _ = ↑(a*X-a : ℕ) / (a:ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      simpa only [Nat.cast_mul, mul_comm] using
        (Nat.cast_le.mpr (Nat.sub_le (a*X) a) : (↑(a*X-a:ℕ):ℝ) ≤ ↑(a*X:ℕ))

lemma harmonic_power (X k : ℕ) (hx : 0 < X) :
    ∑ j ∈ range (X^k), 1 / ((j:ℝ)+1) ≤ ((k:ℝ)+1)*X := by
  induction k with
  | zero =>
    simpa using (show 1 ≤ (X:ℝ) by exact_mod_cast hx)
  | succ k ih =>
    rw [pow_succ]
    apply (harmonic_block (X^k) X (by positivity) hx).trans
    push_cast
    linarith

lemma vdc_scale {n R : ℕ} {P U : ℝ} (hn : (n:ℝ) ≤ P)
    (hr : 0 < R) (hR : (R:ℝ)^3 ≤ P^2) (f : ℕ → ℝ) (A : ℕ → ℝ)
    (ha : ∀ h > 0, 0 ≤ A h)
    (has : ∑ l ∈ range R, A (l+1) ≤ U*P)
    (hav : ∀ j h : ℕ, 0 < h → j+h < R →
      ‖waveSum n (fun i => shift f h (j+i))‖ ≤ A h) :
    (R:ℝ) * ‖waveSum n f‖^2 ≤ (10 + 4*U) * P^2 := by
  refine (vanDerCorput n R hr f A ha hav).trans ?_
  have hp : 0 ≤ P := (Nat.cast_nonneg n).trans hn
  have h0 : 0 ≤ ∑ l ∈ range R, A (l+1) :=
    sum_nonneg fun i _ => ha _ (Nat.succ_pos i)
  calc
    _ ≤ 2*P*(P+2*(U*P)) + 8*P^2 := by
      have := h0.trans has
      gcongr
    _ = _ := by ring

def firstBound (P : ℝ) (X : ℕ) (h : ℕ) : ℝ :=
  10^10 * P * (1 + X/(h:ℝ)) / (X:ℝ)^2

lemma secondDifference {n X : ℕ} {P : ℝ} (hn : (n:ℝ) ≤ P)
    (hx : 0 < X) (hp : (X:ℝ)^7 ≤ P) (f : ℕ → ℝ) (h : ℕ) (hh : 0 < h)
    (hav : ∀ j r : ℕ, 0 < r → j+r < X^4 →
      ‖waveSum n (fun i => shift f r (j+i))‖ ≤ 10^12*P/(h:ℝ)/r) :
    ‖waveSum n f‖ ≤ firstBound P X h := by
  have hp0 : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have h4 : (↑(X^4:ℕ):ℝ)^3 ≤ P^2 := by
    rw [Nat.cast_pow, ← pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hp 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx1 (by decide)
  let A := fun r : ℕ => (10:ℝ)^12*P/h/r
  have has : (∑ l ∈ range (X^4), A (l+1)) ≤ (5*10^12*((X:ℝ)/h))*P := by
    calc
      _ = ((10:ℝ)^12*P/h) * ∑ l ∈ range (X^4), 1 / ((l:ℝ)+1) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold A
        push_cast
        ring
      _ ≤ ((10:ℝ)^12*P/h) * ((4+1)*X) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using harmonic_power X 4 hx
      _ = _ := by ring
  have b := vdc_scale hn (by positivity : 0 < X^4) h4 f A
    (fun r _ => by unfold A; positivity) has hav
  rw [Nat.cast_pow] at b
  unfold firstBound
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, mul_comm (‖_‖^2)]
  apply b.trans
  let t := (X:ℝ)/h
  have ht : 0 ≤ t := by unfold t; positivity
  change (10 + 4 * (5*10^12*t))*P^2 ≤ (10^10 * P * (1+t))^2
  have hc : 10 + 4 * (5*10^12*t) ≤ (10^10 * (1+t))^2 := by nlinarith [sq_nonneg t]
  apply le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg P))
  exact le_of_eq (by ring)

lemma twoDifferences {n X : ℕ} {P : ℝ} (hn : (n:ℝ) ≤ P)
    (hx : 0 < X) (hp : (X:ℝ)^7 ≤ P) (f : ℕ → ℝ)
    (hav : ∀ j h k r : ℕ, 0 < h → j+h < X^2 → 0 < r → k+r < X^4 →
      ‖waveSum n (fun i => shift (shift f h) r (j+k+i))‖ ≤ 10^12*P/(h:ℝ)/r) :
    ‖waveSum n f‖ ≤ 10^10 * P / (X:ℝ) := by
  have hp0 : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have h2 : (↑(X^2:ℕ):ℝ)^3 ≤ P^2 := by
    rw [Nat.cast_pow, ← pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hp 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx1 (by decide)
  have has : (∑ l ∈ range (X^2), firstBound P X (l+1)) ≤ (4*10^10)*P := by
    calc
      _ = ((10:ℝ)^10*P) * ((X:ℝ)^2 +
          X * ∑ l ∈ range (X^2), 1 / ((l:ℝ)+1)) / X^2 := by
        unfold firstBound
        rw [← sum_div, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          mul_one, Nat.cast_pow, mul_sum]
        simp only [Nat.cast_add, Nat.cast_one, mul_one_div]
      _ ≤ ((10:ℝ)^10*P) * ((X:ℝ)^2 + X * ((2+1)*X)) / X^2 := by
        have h : ∑ l ∈ range (X^2), 1 / ((l:ℝ)+1) ≤ (2+1)*X := by
          simpa using harmonic_power X 2 hx
        gcongr
      _ = _ := by field_simp; ring
  have key (j h : ℕ) (hh : 0 < h) (hj : j+h < X^2) :
      ‖waveSum n (fun i => shift f h (j+i))‖ ≤ firstBound P X h := by
    apply secondDifference hn hx hp _ h hh
    intro k r hr hk
    have e : (fun i => shift (fun i => shift f h (j+i)) r (k+i)) =
        (fun i => shift (shift f h) r (j+k+i)) := by
      ext i
      simp only [shift, add_left_comm, add_comm]
    rw [e]
    exact hav j h k r hh hj hr hk
  have b := vdc_scale hn (by positivity : 0 < X^2) h2 f (firstBound P X)
    (fun h _ => by unfold firstBound; positivity) has key
  rw [Nat.cast_pow] at b
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_comm (‖_‖^2)]
  nlinarith only [b, sq_nonneg P]

end SunFixed

namespace SunFixed

def Δ (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (x+h) - f x

structure Inc (P s : ℝ) (f : ℝ → ℝ) (L H : ℝ) : Prop where
  nn : 0 ≤ L
  bounds : ∀ x, P ≤ 20*x → (x+s)*4 ≤ P → L ≤ f x ∧ f x ≤ H
  mono : ∀ x y, x ≤ y → P ≤ 20*x → (y+s)*4 ≤ P → f x ≤ f y

namespace Inc
variable {P s u a L H l b : ℝ} {f g : ℝ → ℝ}

lemma bounds' (hf : Inc P s f L H) {x : ℝ} (h1 : P ≤ 20*x) (h2 : (x+s)*4 ≤ P) :
    0 ≤ f x := hf.nn.trans (hf.bounds x h1 h2).1

lemma slide (hf : Inc P s f L H) (ha : 0 ≤ a) (hs : s+a ≤ u) :
    Inc P u (fun x => f (x+a)) L H := by
  refine ⟨hf.nn, fun x hx hy => hf.bounds _ (by linarith) (by linarith), ?_⟩
  exact fun x y hxy hx hy => hf.mono _ _ (by linarith) (by linarith) (by linarith)

lemma extend (hf : Inc P s f L H) (hs : s ≤ u) : Inc P u f L H := by
  simpa using hf.slide (a:=0) (u:=u) le_rfl (by linarith)

lemma add (hf : Inc P s f L H) (hg : Inc P s g l b) :
    Inc P s (fun x => f x + g x) (L+l) (H+b) := by
  refine ⟨add_nonneg hf.nn hg.nn, ?_, ?_⟩
  · intro x hx hy
    exact ⟨add_le_add (hf.bounds x hx hy).1 (hg.bounds x hx hy).1, add_le_add (hf.bounds x hx hy).2 (hg.bounds x hx hy).2⟩
  · intro x y hxy hx hy
    exact add_le_add (hf.mono _ _ hxy hx hy) (hg.mono _ _ hxy hx hy)

lemma mul (hf : Inc P s f L H) (hg : Inc P s g l b) :
    Inc P s (fun x => f x * g x) (L*l) (H*b) := by
  refine ⟨mul_nonneg hf.nn hg.nn, ?_, ?_⟩
  · intro x hx hy
    obtain ⟨hf1, hf2⟩ := hf.bounds x hx hy
    obtain ⟨hg1, hg2⟩ := hg.bounds x hx hy
    exact ⟨mul_le_mul hf1 hg1 hg.nn (hf.nn.trans hf1),
      mul_le_mul hf2 hg2 (hg.nn.trans hg1) ((hf.nn.trans hf1).trans hf2)⟩
  · intro x y hxy hx hy
    exact mul_le_mul (hf.mono _ _ hxy hx hy) (hg.mono _ _ hxy hx hy)
      (hg.bounds' hx (by linarith)) (hf.bounds' (by linarith) hy)

lemma const (P s : ℝ) (ha : 0 ≤ a) : Inc P s (fun _ => a) a a :=
  ⟨ha, fun _ _ _ => ⟨le_rfl,le_rfl⟩, fun _ _ _ _ _ => le_rfl⟩

lemma weaken (hf : Inc P s f L H) (hl : 0 ≤ l) (hl' : l ≤ L) (hb : H ≤ b) :
    Inc P s f l b := by
  refine ⟨hl, ?_, hf.mono⟩
  intro x hx hy
  exact ⟨hl'.trans (hf.bounds x hx hy).1, (hf.bounds x hx hy).2.trans hb⟩

end Inc

def poly (t x : ℝ) := x ^ 4 + (t * (x + 6 * t)) ^ 2

def phase (N t C x : ℝ) := -Real.sqrt (C * (N - poly t x))

structure Data (P N t C : ℝ) : Prop where
  pos : 0 < P
  low : P^4 ≤ N
  high : N ≤ 2*P^4
  tn : 0 ≤ t
  tt : 4*t ≤ P
  cn : 1 ≤ C
  cc : C ≤ 4

namespace Data
variable {P N t C : ℝ} (d : Data P N t C)
include d

lemma polyBounds {x : ℝ} (hx : P ≤ 20*x) (hy : x*4 ≤ P) :
    0 ≤ poly t x ∧ poly t x ≤ P^4/2 := by
  have hx0 : 0 ≤ x := by linarith [d.pos]
  have ht := d.tn
  have hp := d.pos
  have hx1 : x ≤ P/4 := by linarith
  have ht1 : t ≤ P/4 := by linarith [d.tt]
  unfold poly
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (P/4)^4 + (P/4*(P/4+6*(P/4)))^2 := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ P^4 by positivity]

lemma phaseBounds {x : ℝ} (hx : P ≤ 20*x) (hy : x*4 ≤ P) :
    phase N t C x ^ 2 = C * (N - poly t x) ∧
    P^2/2 ≤ -phase N t C x ∧ -phase N t C x ≤ 4*P^2 := by
  obtain ⟨h0,h1⟩ := d.polyBounds hx hy
  have hc : 0 < C := by linarith [d.cn]
  have hr : 0 ≤ N - poly t x := by linarith [d.low, show 0 ≤ P^4 by positivity]
  have hh := Real.sq_sqrt (show 0 ≤ C * (N - poly t x) by positivity)
  unfold phase
  rw [neg_sq, neg_neg]
  refine ⟨hh, le_of_sq_le_sq ?_ (Real.sqrt_nonneg _), le_of_sq_le_sq ?_ (by positivity)⟩
  · nlinarith [d.low, mul_le_mul_of_nonneg_right d.cn hr, show 0 ≤ P^4 by positivity]
  · nlinarith [d.high, mul_le_mul_of_nonneg_right d.cc hr, show 0 ≤ P^4 by positivity]

lemma phaseMono {x y : ℝ} (hxy : x ≤ y) (hx : P ≤ 20*x) (hy : y*4 ≤ P) :
    phase N t C x ≤ phase N t C y := by
  have hx0 : 0 ≤ x := by linarith [d.pos]
  have ht := d.tn
  have hc : 0 ≤ C := by linarith [d.cn]
  unfold phase poly
  gcongr

lemma divPhase {s a h L H : ℝ} {f g : ℝ → ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hs : a+h ≤ s) (hf : Inc P s f L H)
    (eq : ∀ x, P ≤ 20*x → (x+s)*4 ≤ P →
      g x * (-phase N t C (x+a) - phase N t C (x+a+h)) = f x) :
    Inc P s g (L/(8*P^2)) (H/P^2) := by
  let w := fun x => -phase N t C (x+a) - phase N t C (x+a+h)
  have hp := d.pos
  have hw (x) (hx : P ≤ 20*x) (hy : (x+s)*4 ≤ P) :
      P^2 ≤ w x ∧ w x ≤ 8*P^2 := by
    have b := (d.phaseBounds (x:=x+a) (by linarith) (by linarith)).2
    have b' := (d.phaseBounds (x:=x+a+h) (by linarith) (by linarith)).2
    unfold w
    constructor <;> linarith
  have de (x) (hx : P ≤ 20*x) (hy : (x+s)*4 ≤ P) : g x = f x / w x :=
    (eq_div_iff (show 0 < w x from lt_of_lt_of_le (by positivity) (hw x hx hy).1).ne').mpr
      (eq x hx hy)
  have hl := hf.nn
  refine ⟨by positivity, ?_, ?_⟩
  · intro x hx hy
    obtain ⟨b,c⟩ := hw x hx hy
    obtain ⟨l,u⟩ := hf.bounds x hx hy
    rw [de x hx hy]
    exact ⟨div_le_div₀ (hl.trans l) l (lt_of_lt_of_le (by positivity) b) c,
      div_le_div₀ ((hl.trans l).trans u) u (by positivity) b⟩
  · intro x y hxy hx hy
    rw [de x hx (by linarith), de y (by linarith) hy]
    apply div_le_div₀ (hf.bounds' (by linarith) hy) (hf.mono x y hxy hx hy)
      (lt_of_lt_of_le (by positivity) (hw y (by linarith) hy).1)
    unfold w
    linarith [d.phaseMono (x:=x+a) (y:=y+a) (by linarith) (by linarith) (by linarith),
      d.phaseMono (x:=x+a+h) (y:=y+a+h) (by linarith) (by linarith) (by linarith)]

end Data
end SunFixed

namespace SunFixed.Data

variable {P N t C h r q : ℝ} (d : Data P N t C)
include d

lemma poly1 (hh : 0 ≤ h) (hhp : h ≤ P) :
    Inc P h (fun x => C * Δ h (poly t) x) 0 (120*h*P^3) := by
  have e (x) : C * Δ h (poly t) x =
      C*h*(4*x^3+6*x^2*h+4*x*h^2+h^3 + 2*t^2*x+12*t^3+t^2*h) := by
    unfold Δ poly
    ring
  have hc : 0 ≤ C := by linarith [d.cn]
  have hp := d.pos
  have ht := d.tn
  have ht' : t ≤ P := by linarith [d.tt]
  refine ⟨le_rfl, ?_, ?_⟩
  · intro x hx hy
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ P := by linarith
    rw [e]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 4*h*(4*P^3+6*P^2*P+4*P*P^2+P^3 + 2*P^2*P+12*P^3+P^2*P) := by
        have := d.cc
        gcongr
      _ = _ := by ring
  · intro x y hxy hx hy
    have hx0 : 0 ≤ x := by linarith
    rw [e,e]
    gcongr

lemma poly2 (hh : 0 ≤ h) (hhp : h ≤ P) (hr : 0 ≤ r) (hrp : r ≤ P) :
    Inc P (r+h) (fun x => C * Δ r (Δ h (poly t)) x) 0 (208*h*r*P^2) := by
  have e (x) : C * Δ r (Δ h (poly t)) x =
      C*h*r*(12*x^2+12*x*h+12*x*r+4*h^2+6*h*r+4*r^2+2*t^2) := by
    unfold Δ poly
    ring
  have hc : 0 ≤ C := by linarith [d.cn]
  have hp := d.pos
  have ht := d.tn
  have ht' : t ≤ P := by linarith [d.tt]
  refine ⟨le_rfl, ?_, ?_⟩
  · intro x hx hy
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ P := by linarith
    rw [e]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 4*h*r*(12*P^2+12*P*P+12*P*P+4*P^2+6*P*P+4*P^2+2*P^2) := by
        have := d.cc
        gcongr
      _ = _ := by ring
  · intro x y hxy hx hy
    have hx0 : 0 ≤ x := by linarith
    rw [e,e]
    gcongr

lemma poly3 (hh : 0 ≤ h) (hhp : h ≤ P) (hr : 0 ≤ r) (hrp : r ≤ P)
    (hq : 0 ≤ q) (hqp : q ≤ P) :
    Inc P (q+r+h) (fun x => C * Δ q (Δ r (Δ h (poly t))) x) (h*r*q*P)
      (240*h*r*q*P) := by
  have e (x) : C * Δ q (Δ r (Δ h (poly t))) x =
      h*r*q*(C*(12*(2*x+h+r+q))) := by
    unfold Δ poly
    ring
  have hc : 0 ≤ C := by linarith [d.cn]
  have hp := d.pos
  refine ⟨by positivity, ?_, ?_⟩
  · intro x hx hy
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ P := by linarith
    rw [e]
    constructor
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [d.cn]
    · calc
        _ ≤ h*r*q*(4*(12*(2*P+P+P+P))) := by
          have := d.cc
          gcongr
        _ = _ := by ring
  · intro x y hxy hx hy
    rw [e,e]
    gcongr

end SunFixed.Data

namespace SunFixed.Data

variable {P N t C h r q : ℝ} (d : Data P N t C)

def top2 (N t C h r x : ℝ) := C * Δ r (Δ h (poly t)) x +
  Δ h (phase N t C) x * (Δ r (phase N t C) x + Δ r (phase N t C) (x+h))

def top3 (N t C h r q x : ℝ) := C * Δ q (Δ r (Δ h (poly t))) x +
  Δ q (Δ h (phase N t C)) x *
    (Δ r (phase N t C) (x+q) + Δ r (phase N t C) (x+q+h)) +
  Δ h (phase N t C) x *
    (Δ q (Δ r (phase N t C)) x + Δ q (Δ r (phase N t C)) (x+h)) +
  Δ r (Δ h (phase N t C)) x *
    (Δ q (phase N t C) (x+r) + Δ q (phase N t C) (x+r+h))

include d

lemma id1 (hh : 0 ≤ h) (x) (hx : P ≤ 20*x) (hy : (x+h)*4 ≤ P) :
    Δ h (phase N t C) x * (-phase N t C x - phase N t C (x+h)) = C * Δ h (poly t) x := by
  have b := (d.phaseBounds hx (by linarith)).1
  have c := (d.phaseBounds (x:=x+h) (by linarith) hy).1
  unfold Δ
  linear_combination b-c

lemma id2 (hh : 0 ≤ h) (hr : 0 ≤ r) (x) (hx : P ≤ 20*x) (hy : (x+(r+h))*4 ≤ P) :
    Δ r (Δ h (phase N t C)) x *
      (-phase N t C (x+r) - phase N t C (x+r+h)) = top2 N t C h r x := by
  have b := d.id1 hh x hx (by linarith)
  have c := d.id1 hh (x+r) (by linarith) (by linarith)
  unfold top2
  unfold Δ at *
  rw [show x+h+r=x+r+h by ring]
  linear_combination c-b

lemma id3 (hh : 0 ≤ h) (hr : 0 ≤ r) (hq : 0 ≤ q) (x) (hx : P ≤ 20*x)
    (hy : (x+(q+r+h))*4 ≤ P) :
    Δ q (Δ r (Δ h (phase N t C))) x *
      (-phase N t C (x+(q+r)) - phase N t C (x+(q+r)+h)) = top3 N t C h r q x := by
  have b := d.id2 hh hr x hx (by linarith)
  have c := d.id2 hh hr (x+q) (by linarith) (by linarith)
  unfold top3
  unfold top2 at b c
  unfold Δ at *
  rw [show x+h+q=x+q+h by ring, show x+r+q=x+q+r by ring,
    show x+r+h+q=x+q+r+h by ring, show x+(q+r)=x+q+r by ring]
  linear_combination c-b

lemma phase1 (hh : 0 ≤ h) (hhp : h ≤ P) :
    Inc P h (Δ h (phase N t C)) 0 (120*h*P) := by
  have hp := d.pos
  have b := d.divPhase (g:=Δ h (phase N t C)) (a:=0) (h:=h) le_rfl hh (by linarith)
    (d.poly1 hh hhp) (fun x hx hy => by simpa using d.id1 hh x hx hy)
  apply b.weaken le_rfl (by simp)
  exact le_of_eq (by field_simp)

lemma phase2 (hh : 0 ≤ h) (hhp : h ≤ P) (hr : 0 ≤ r) (hrp : r ≤ P) :
    Inc P (r+h) (Δ r (Δ h (phase N t C))) 0 (30000*h*r) := by
  have hp := d.pos
  have a := d.phase1 hh hhp
  have b := d.phase1 hr hrp
  have g := (d.poly2 hh hhp hr hrp).add ((a.extend (u:=r+h) (by linarith)).mul
    ((b.extend (by linarith)).add (b.slide hh le_rfl)))
  have eq := d.divPhase hr hh le_rfl g (d.id2 hh hr)
  apply eq.weaken le_rfl (by simp)
  field_simp
  nlinarith [mul_nonneg hh hr]

set_option maxHeartbeats 800000 in
lemma phase3 (hh : 0 ≤ h) (hhp : h ≤ P) (hr : 0 ≤ r) (hrp : r ≤ P)
    (hq : 0 ≤ q) (hqp : q ≤ P) :
    Inc P (q+r+h) (Δ q (Δ r (Δ h (phase N t C)))) (h*r*q/(8*P)) (10^8*h*r*q/P) := by
  have hp := d.pos
  have a := d.phase1 hh hhp
  have b := d.phase1 hr hrp
  have c := d.phase1 hq hqp
  have ab := d.phase2 hh hhp hr hrp
  have ac := d.phase2 hh hhp hq hqp
  have bc := d.phase2 hr hrp hq hqp
  have g1 := (d.poly3 hh hhp hr hrp hq hqp).add ((ac.extend (u:=q+r+h) (by linarith)).mul
    ((b.slide hq (by linarith)).add (b.slide (a:=q+h) (by linarith) (by linarith))))
  have g2 := g1.add ((a.extend (u:=q+r+h) (by linarith)).mul
    ((bc.extend (by linarith)).add (bc.slide hh le_rfl)))
  have g3 := g2.add ((ab.extend (u:=q+r+h) (by linarith)).mul
    ((c.slide hr (by linarith)).add (c.slide (a:=r+h) (by linarith) (by linarith))))
  have eq := d.divPhase (g:=Δ q (Δ r (Δ h (phase N t C)))) (a:=q+r) (add_nonneg hq hr)
    hh le_rfl g3 (fun x hx hy => by
      simpa only [top3, add_assoc] using d.id3 hh hr hq x hx hy)
  apply eq.weaken (by positivity)
  · simp only [add_zero, mul_zero]
    exact le_of_eq (by field_simp)
  · field_simp
    nlinarith [mul_nonneg (mul_nonneg hh hr) hq]

end SunFixed.Data

namespace SunFixed

def rowPhase (A N t C : ℝ) (i : ℕ) := phase N t C (A+i)

lemma phaseSum {P A N t C : ℝ} (d : Data P N t C) {n X m : ℕ}
    (hA : P ≤ 20*A) (hn : (A+n)*5 ≤ P+5)
    (hx : 0 < X) (hp : 10^9 * (X:ℝ)^7 ≤ P)
    (hm : 0 < m) (hm' : m ≤ X) :
    ‖waveSum n (fun i => (m:ℝ) * rowPhase A N t C i)‖ ≤ 10^10*P/X := by
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have h1 : 1 ≤ (X:ℝ)^7 := one_le_pow₀ hx1
  have hx2 : (X:ℝ)^2 ≤ (X:ℝ)^7 := pow_le_pow_right₀ hx1 (by decide)
  have hx4 : (X:ℝ)^4 ≤ (X:ℝ)^7 := pow_le_pow_right₀ hx1 (by decide)
  have hp0 := d.pos
  apply twoDifferences (by linarith) hx (by linarith)
  intro j h k r hh hj hr hk
  have hj' : (j:ℝ)+h < (X:ℝ)^2 := by exact_mod_cast hj
  have hk' : (k:ℝ)+r < (X:ℝ)^4 := by exact_mod_cast hk
  have hh' : (h:ℝ) ≤ (X:ℝ)^2 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hr' : (r:ℝ) ≤ (X:ℝ)^4 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm2 : (m:ℝ) ≤ X := by exact_mod_cast hm'
  let B := fun i : ℕ => A+(j:ℝ)+k+i
  let G := Δ 1 (Δ (r:ℝ) (Δ (h:ℝ) (phase N t C)))
  let f := fun i => (m:ℝ) * rowPhase A N t C i
  let g := fun i => shift (shift f h) r (j+k+i)
  have e (i) : shift g 1 i = (m:ℝ) * G (B i) := by
    unfold g f G B shift rowPhase Δ
    push_cast
    ring
  have inc : Inc P (1+(r:ℝ)+h) G ((h:ℝ)*r*1/(8*P)) (10^8*h*r*1/P) :=
    d.phase3 (by positivity) (by linarith) (by positivity) (by linarith) (by norm_num)
      (by linarith)
  have low (i) : P ≤ 20*B i := by
    unfold B
    linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) k,
      Nat.cast_nonneg (α:=ℝ) i]
  have hi (i) (hi : i ≤ n) : (B i + (1+(r:ℝ)+h))*4 ≤ P := by
    unfold B
    linarith [show (i:ℝ) ≤ n by exact_mod_cast hi]
  let b := (m:ℝ)*h*r/(8*P)
  have hb : 0 < b := by unfold b; positivity
  have hsmall : 8*10^8*b ≤ 1/2 := by
    have hprod : (m:ℝ)*h*r ≤ (X:ℝ)^7 := by
      calc
        _ ≤ X * (X:ℝ)^2 * (X:ℝ)^4 := by gcongr
        _ = _ := by ring
    unfold b
    field_simp
    linarith
  have bound (i) (hi' : i ≤ n) :
      b ≤ shift g 1 i ∧ shift g 1 i ≤ 8*10^8*b ∧ shift g 1 i ≤ 1/2 := by
    rw [e]
    obtain ⟨l,u⟩ := inc.bounds (B i) (low i) (hi i hi')
    have z : (m:ℝ) * G (B i) ≤ 8*10^8*b := by
      apply (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg m)).trans
      unfold b
      exact le_of_eq (by ring)
    refine ⟨?_, z, z.trans hsmall⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg m))
    unfold b
    exact le_of_eq (by ring)
  have mon (i) (hi' : i < n) : shift g 1 i ≤ shift g 1 (i+1) := by
    rw [e, e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inc.mono _ _ (by unfold B; push_cast; linarith) (low i) (hi (i+1) hi')
  apply (firstDifference n g hb bound mon).trans
  unfold b
  field_simp
  linarith

end SunFixed

namespace SunFixed
open Finset

def kernel (J : ℕ) (x : ℝ) := ‖∑ j ∈ range J, wave ((j:ℝ)*x)‖^2

lemma kernel_lower (J : ℕ) (x H P : ℝ) (hp : 0 < P)
    (hj : ∀ j < J, (j:ℝ)*128*H^2 ≤ P^2)
    (hz : ∃ z : ℤ, |x - z| ≤ 8*H^2/P^2) :
    (J:ℝ)^2/4 ≤ kernel J x := by
  obtain ⟨z,hz⟩ := hz
  have h (j) (hjj : j ∈ range J) : 1/2 ≤ (wave ((j:ℝ)*x)).re := by
    have e := wave_high ((j:ℝ)*x) ((j:ℝ)*z)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
      show (j:ℝ)*z = ↑((j:ℤ)*z) by push_cast; rfl, wave_int] at e
    have q : 8 * ((j:ℝ) * |x-z|) ≤ 1/2 := by
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz
        (Nat.cast_nonneg j)) (by norm_num : (0:ℝ) ≤ 8))
      field_simp
      nlinarith only [hj j (mem_range.mp hjj)]
    have e' : (1-wave ((j:ℝ)*x)).re ≤ 1/2 :=
      (Complex.re_le_norm _).trans ((norm_sub_rev _ _).le.trans (e.trans q))
    rw [Complex.sub_re, Complex.one_re] at e'
    linarith
  have a := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, ← Complex.re_sum] at a
  unfold kernel
  have h1 := a.trans (Complex.re_le_norm _)
  nlinarith only [pow_le_pow_left₀ (by positivity) h1 2]

lemma kernel_upper {n X J : ℕ} (f : ℕ → ℝ) {P : ℝ}
    (hn : (n:ℝ) ≤ P) (hx : 0 < X) (hj : J ≤ X)
    (hs : ∀ m : ℕ, 0 < m → m ≤ X →
      ‖waveSum n (fun i => (m:ℝ) * f i)‖ ≤ 10^10*P/X) :
    ∑ i ∈ range n, kernel J (f i) ≤ (J:ℝ) * (3*10^10 * P) := by
  have hp : 0 ≤ P := (Nat.cast_nonneg n).trans hn
  let t := fun (j i : ℕ) => (j:ℝ) * f i
  have e (j h : ℕ) (hh : 0 < h) (hj' : j+h < J) :
      ‖waveSum n (fun i => t (j+h) i - t j i)‖ ≤ 10^10*P/X := by
    have e' : (fun i => t (j+h) i - t j i) = fun i => (h:ℝ)*f i := by
      ext i
      unfold t
      push_cast
      ring
    rw [e']
    exact hs h hh (by omega)
  apply (gram n J t (fun _ => 10^10*P/X) (fun _ _ => by positivity) e).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  have u : (J:ℝ)*(10^10*P/X) ≤ 10^10*P := by
    have jx : (J:ℝ) ≤ X := by exact_mod_cast hj
    calc
      _ ≤ (X:ℝ)*(10^10*P/X) := by gcongr
      _ = _ := by field_simp
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith

lemma row_bound {n X : ℕ} (f w : ℕ → ℝ) {P H : ℝ}
    (hp : 0 < P) (hH : 0 < H) (hn : (n:ℝ) ≤ P) (hx : 0 < X)
    (hs : ∀ m : ℕ, 0 < m → m ≤ X →
      ‖waveSum n (fun i => (m:ℝ) * f i)‖ ≤ 10^10*P/X)
    (hw : ∀ i < n, w i ≤ 20 ∧ (0 < w i → ∃ z : ℤ, |f i - z| ≤ 8*H^2/P^2)) :
    ∑ i ∈ range n, w i ≤ 10^15*(P/X+H^2/P) := by
  let L := ⌊P^2/(128*H^2)⌋₊
  let J := min X (L+1)
  have hj : J ≤ X := min_le_left _ _
  have hj0 : 0 < J := lt_min hx (Nat.succ_pos _)
  have hj' (j) (hh : j < J) : (j:ℝ)*128*H^2 ≤ P^2 := by
    have b : (j:ℝ) ≤ L := by exact_mod_cast (show j ≤ L from Nat.le_of_lt_succ
      (lt_of_lt_of_le hh (min_le_right _ _)))
    have a := b.trans (Nat.floor_le (show 0 ≤ P^2/(128*H^2) by positivity))
    rw [le_div_iff₀ (by positivity)] at a
    linarith
  have point (i) (hi : i ∈ range n) : (J:ℝ)^2 * w i ≤ 80*kernel J (f i) := by
    obtain ⟨b,c⟩ := hw i (mem_range.mp hi)
    rcases le_or_gt (w i) 0 with hh|hh
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh).trans
        (by unfold kernel; positivity)
    · nlinarith only [kernel_lower J (f i) H P hp hj' (c hh),
        mul_le_mul_of_nonneg_left b (sq_nonneg (J:ℝ))]
  have hsum := sum_le_sum point
  rw [← mul_sum, ← mul_sum] at hsum
  have hspec := hsum.trans (mul_le_mul_of_nonneg_left (kernel_upper f hn hx hj hs)
    (by norm_num))
  have hdiv : (∑ i ∈ range n, w i) ≤ 80 * (3*10^10) * (P/J) := by
    apply le_of_mul_le_mul_left _ (show 0 < (J:ℝ)^2 by positivity)
    apply hspec.trans
    exact le_of_eq (by field_simp)
  have jbound : P/J ≤ P/X + 128*H^2/P := by
    rcases le_total X (L+1) with h|h
    · unfold J
      rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · have a : P^2/(128*H^2) ≤ (J:ℝ) := by
        unfold J L
        rw [min_eq_right h, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
      have b : P/J ≤ 128*H^2/P := by
        rw [div_le_iff₀ (by positivity)] at a
        field_simp
        linarith
      exact b.trans (le_add_of_nonneg_left (by positivity))
  have nn1 : 0 ≤ P/(X:ℝ) := by positivity
  have nn2 : 0 ≤ H^2/P := by positivity
  rw [mul_div_assoc] at jbound
  linarith

end SunFixed

namespace SunFixed
open Finset

def band (u : ℕ) (H : ℝ) := u.divisors.filter fun d : ℕ => |(d:ℝ)-Real.sqrt u| ≤ H

lemma band_est {u : ℕ} {P H : ℝ} (hp : 10 ≤ P)
    (_hH : 0 ≤ H) (hHp : H ≤ P) (hu : P^2/4 ≤ Real.sqrt u) {d : ℕ}
    (hd : d ∈ band u H) :
    0 ≤ (↑(d+u/d:ℕ):ℝ) - 2*Real.sqrt u ∧
    (↑(d+u/d:ℕ):ℝ) - 2*Real.sqrt u ≤ 8*H^2/P^2 := by
  obtain ⟨hm, he⟩ := mem_filter.mp hd
  have hp0 : 0 < P := by linarith
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hm
  have hd1 : P^2/8 ≤ (d:ℝ) := by nlinarith [(abs_le.mp he).1]
  have e : (d:ℝ) * (↑(u/d:ℕ):ℝ) = u := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1
  have eq : (d:ℝ) * ((↑(d+u/d:ℕ):ℝ) - 2*Real.sqrt u) = ((d:ℝ)-Real.sqrt u)^2 := by
    rw [Nat.cast_add]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg u)]
  constructor
  · exact nonneg_of_mul_nonneg_right (eq.symm ▸ sq_nonneg _) hd0
  · apply le_of_mul_le_mul_left _ hd0
    rw [eq]
    have a := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at a
    refine a.trans ?_
    calc
      _ = P^2/8 * (8*H^2/P^2) := by field_simp
      _ ≤ _ := by gcongr

lemma band_injective (u : ℕ) (H : ℝ) :
    Set.InjOn (fun d => (d+u/d, decide (d ≤ u/d))) (band u H : Set ℕ) := by
  intro d hd e he heq
  have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_filter.mp he).1).1
  obtain ⟨b,c⟩ := Prod.mk.inj heq
  have a : ((d:ℤ) - e) * ((d:ℤ) - ↑(u/e:ℕ)) = 0 := by
    have b' : (d:ℤ) + ↑(u/d:ℕ) = (e:ℤ) + ↑(u/e:ℕ) := by exact_mod_cast b
    have p : (d:ℤ)* ↑(u/d:ℕ) = (e:ℤ)* ↑(u/e:ℕ) := by exact_mod_cast h1.trans h2.symm
    linear_combination (d:ℤ)*b' - p
  rcases mul_eq_zero.mp a with h|h
  · omega
  · by_cases l : d ≤ u/d <;> by_cases r : e ≤ u/e <;> simp [l,r] at c <;> omega

lemma band_count {u : ℕ} {P H : ℝ} (hp : 10 ≤ P)
    (hH : 0 ≤ H) (hHp : H ≤ P) (hu : P^2/4 ≤ Real.sqrt u) :
    ((band u H).card : ℝ) ≤ 20 ∧
    (0 < ((band u H).card : ℝ) → ∃ z : ℤ, |-2*Real.sqrt u - z| ≤ 8*H^2/P^2) := by
  constructor
  · let a := ⌊2*Real.sqrt u⌋₊
    have hmap : Set.MapsTo (fun d => (d+u/d, decide (d ≤ u/d))) (band u H : Set ℕ)
        (↑(Icc a (a+9) ×ˢ (univ : Finset Bool) : Finset (ℕ × Bool)) : Set (ℕ × Bool)) := by
      intro d hd
      obtain ⟨l,b⟩ := band_est hp hH hHp hu hd
      have b' : 8*H^2/P^2 ≤ 8 := by
        rw [div_le_iff₀ (by nlinarith)]
        nlinarith
      have al := Nat.floor_le (show 0 ≤ 2*Real.sqrt u by positivity)
      have ah := Nat.lt_floor_add_one (2*Real.sqrt u)
      change (d+u/d, decide (d ≤ u/d)) ∈ (Icc a (a+9) ×ˢ (univ : Finset Bool))
      rw [mem_product, mem_Icc]
      refine ⟨⟨?_,?_⟩, mem_univ _⟩
      · exact_mod_cast (show (a:ℝ) ≤ ↑(d+u/d:ℕ) by unfold a; linarith)
      · exact_mod_cast (show (↑(d+u/d:ℕ):ℝ) ≤ a+9 by unfold a; linarith)
    have h := card_le_card_of_injOn _ hmap (band_injective _ _)
    rw [card_product, Nat.card_Icc, card_univ, Fintype.card_bool] at h
    exact_mod_cast (show (band u H).card ≤ 20 by omega)
  · intro hp'
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (band u H).card by exact_mod_cast hp')
    obtain ⟨l,b⟩ := band_est hp hH hHp hu hd
    refine ⟨-↑(d+u/d:ℕ), ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, abs_le]
    constructor <;> linarith

end SunFixed

namespace SunFixed
open Finset

def F0 (a t : ℕ) := a^4 + (t*(a+6*t))^2

def score (N H v t a : ℕ) : ℝ :=
  if padicValNat 2 (N-F0 a t) = v then ((band ((N-F0 a t)/2^v) H).card:ℝ) else 0

structure Problem (P N H v : ℕ) : Prop where
  hp : 10 ≤ P
  low : P^4 ≤ N
  high : N ≤ 2*P^4
  pos : 1 ≤ H
  hH : H ≤ P
  hv : v ≤ 2

namespace Problem

variable {P N H v t a : ℕ} (d : Problem P N H v)

lemma interval (hp : 10 ≤ P) (ha : a ∈ Icc (P/10) (P/5)) :
    (P:ℝ) ≤ 20*a ∧ (a:ℝ)*4 ≤ P := by
  obtain ⟨l,u⟩ := mem_Icc.mp ha
  constructor <;> exact_mod_cast (by omega)

include d

lemma data (ht : t ∈ Icc (P/10) (P/5)) :
    Data P N t (4/(2:ℝ)^v) := by
  have hc : (2:ℝ)^v ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) d.hv
      _ = _ := by norm_num
  have hc' : 1 ≤ (2:ℝ)^v := one_le_pow₀ (by norm_num)
  have hp : 0 < P := lt_of_lt_of_le (by decide : 0 < 10) d.hp
  refine ⟨by positivity, ?_, ?_, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast d.low
  · exact_mod_cast d.high
  · rw [mul_comm]
    exact (interval d.hp ht).2
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

lemma score_bound (ht : t ∈ Icc (P/10) (P/5)) (ha : a ∈ Icc (P/10) (P/5)) :
    score N H v t a ≤ 20 ∧ (0 < score N H v t a → ∃ z : ℤ,
      |phase N t (4/(2:ℝ)^v) a - z| ≤ 8*(H:ℝ)^2/P^2) := by
  unfold score
  split
  case isFalse => simp
  case isTrue hv =>
    have D := d.data ht
    obtain ⟨hx,hy⟩ := interval d.hp ha
    have e : poly t a = ↑(F0 a t) := by
      unfold F0 poly
      push_cast
      rfl
    have hna : F0 a t ≤ N := by
      have z := (D.polyBounds hx hy).2
      rw [e] at z
      have hp0 : 0 ≤ (P:ℝ)^4 := by positivity
      exact_mod_cast (show (F0 a t:ℝ) ≤ N by linarith [D.low])
    have hdvd : 2^v ∣ N - F0 a t := by
      rw [← hv, Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _
    let u := (N-F0 a t)/2^v
    have he : phase N t (4/(2:ℝ)^v) a = -2*Real.sqrt u := by
      have hu : (u:ℝ) = ((N:ℝ)-poly t a)/2^v := by
        unfold u
        rw [Nat.cast_div_charZero hdvd, Nat.cast_sub hna, e]
        push_cast
        rfl
      unfold phase
      rw [show 4/(2:ℝ)^v * (N-poly t a) = 4*u by rw [hu]; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      ring
    have hl := (D.phaseBounds hx hy).2.1
    rw [he] at hl ⊢
    exact band_count (by exact_mod_cast d.hp) (by positivity) (by exact_mod_cast d.hH)
      (by linarith)

lemma row (ht : t ∈ Icc (P/10) (P/5)) {X : ℕ} (hx : 0 < X)
    (hp : 10^9 * (X:ℝ)^7 ≤ P) :
    ∑ a ∈ Icc (P/10) (P/5), score N H v t a ≤ 10^15*((P:ℝ)/X+(H:ℝ)^2/P) := by
  let A := P/10
  let n := P/5+1-A
  have hP := d.hp
  have hH := d.pos
  have hn : (n:ℝ) ≤ P := by exact_mod_cast (show n ≤ P by unfold n A; omega)
  have hx' : (P:ℝ) ≤ 20*A := by exact_mod_cast (show P ≤ 20*A by unfold A; omega)
  have hy' : ((A:ℝ)+n)*5 ≤ P+5 := by
    exact_mod_cast (show (A+n)*5 ≤ P+5 by unfold n A; omega)
  have e : Icc (P/10) (P/5) = Ico A (P/5+1) := by
    ext i
    rw [mem_Icc, mem_Ico]
    unfold A
    omega
  rw [e, sum_Ico_eq_sum_range]
  apply row_bound (rowPhase A N t (4/(2:ℝ)^v)) _ (by positivity) (by positivity) hn hx
    (fun _ => phaseSum (d.data ht) hx' hy' hx hp)
  intro i hi
  have ha : A+i ∈ Icc (P/10) (P/5) := by
    rw [e, mem_Ico]
    unfold n at hi
    omega
  simpa only [rowPhase, Nat.cast_add] using d.score_bound ht ha

end Problem
end SunFixed

namespace SunFixed
open Finset

lemma Problem.total {P N H v : ℕ} (d : Problem P N H v) :
    ∑ t ∈ Icc (P/10) (P/5), ∑ a ∈ Icc (P/10) (P/5), score N H v t a ≤
      10^18 * ((H:ℝ)^2 + (P:ℝ)^((13:ℝ)/7)) := by
  let Y := (P:ℝ)^((1:ℝ)/7)
  let X := ⌊Y/100⌋₊
  let W := (P:ℝ)^((13:ℝ)/7)
  let S := Icc (P/10) (P/5)
  have hp := d.hp
  have hp0 : 0 < (P:ℝ) := by positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hcard : (S.card:ℝ) ≤ P := by
    unfold S
    rw [Nat.card_Icc]
    exact_mod_cast (show P/5 + 1 - P/10 ≤ P by omega)
  have hY : Y^7 = P := by
    unfold Y
    rw [← Real.rpow_mul_natCast hp0.le]
    norm_num
  have hprod : Y*W = (P:ℝ)^2 := by
    unfold Y W
    rw [← Real.rpow_add hp0]
    norm_num
  have hX : Y/100 < (X:ℝ)+1 := Nat.lt_floor_add_one _
  rcases Nat.eq_zero_or_pos X with hx|hx
  · rw [hx, Nat.cast_zero] at hX
    have b : (P:ℝ)^2 ≤ 100*W := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right (by linarith) hw
    have row (t) (ht : t ∈ S) : (∑ a ∈ S, score N H v t a) ≤ P*(20:ℝ) := by
      apply (sum_le_sum (s:=S) (fun a ha => (d.score_bound ht ha).1)).trans
      rw [sum_const, nsmul_eq_mul]
      gcongr
    apply (sum_le_sum row).trans
    rw [sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (P:ℝ)*20)).trans
    change _ ≤ 10^18 * ((H:ℝ)^2 + W)
    nlinarith only [b,hw,sq_nonneg (H:ℝ)]
  · have hXL : 10^9 * (X:ℝ)^7 ≤ P := by
      have a : (X:ℝ) ≤ Y/100 := Nat.floor_le (by positivity)
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) a 7
      nlinarith only [ha,hY,hp0]
    have b : (P:ℝ)^2/X ≤ 200*W := by
      have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
      rw [div_le_iff₀ (by positivity), ← hprod]
      nlinarith [mul_le_mul_of_nonneg_right (show Y ≤ 200*X by linarith) hw]
    apply (sum_le_sum (s:=S) (fun t ht => d.row ht hx hXL)).trans
    rw [sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcard
      (by positivity : 0 ≤ 10^15*((P:ℝ)/X+(H:ℝ)^2/P))).trans
    calc
      _ = 10^15 * ((P:ℝ)^2/X + (H:ℝ)^2) := by field_simp
      _ ≤ 10^18 * ((H:ℝ)^2 + W) := by linarith [sq_nonneg (H:ℝ)]

theorem fixedSecond :
    ∃ C : ℝ, 0 < C ∧ ∀ (P N H v : ℕ), 10 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
      1 ≤ H → H ≤ P → v ≤ 2 →
      let box := (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
        (fun atp => padicValNat 2 (N - F0 atp.1 atp.2) = v)
      let count : ℕ := ∑ atp ∈ box,
        let u := (N - F0 atp.1 atp.2) / 2 ^ v
        (u.divisors.filter (fun d : ℕ => |(d : ℝ) - Real.sqrt (u : ℝ)| ≤ (H : ℝ))).card
      (count : ℝ) ≤ C * ((H : ℝ) ^ 2 + (P : ℝ) ^ ((13 : ℝ) / 7)) := by
  refine ⟨10^18, by positivity, ?_⟩
  intro P N H v hp hn hn' hh hh' hv
  have d : Problem P N H v := ⟨hp,hn,hn',hh,hh',hv⟩
  dsimp only
  rw [sum_filter, sum_product, sum_comm]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  exact d.total

end SunFixed

namespace SunFixed
open Finset

lemma strip_power {p a b : ℤ} (hp : Prime p) (k d : ℕ)
    (ha : ¬ p^(k+1) ∣ a) (hb : p^(k+d) ∣ a*b) : p^d ∣ b := by
  induction k generalizing a with
  | zero =>
    rw [zero_add] at hb
    rw [zero_add, pow_one] at ha
    exact hp.pow_dvd_of_dvd_mul_left d ha hb
  | succ k ih =>
    by_cases h : p ∣ a
    · obtain ⟨c,rfl⟩ := h
      apply ih (a:=c)
      · intro h'
        apply ha
        rw [pow_succ']
        exact mul_dvd_mul_left _ h'
      · rw [show k+1+d=k+d+1 by omega, pow_succ', mul_assoc] at hb
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hb
    · apply hp.pow_dvd_of_dvd_mul_left d h
      exact (pow_dvd_pow p (show d ≤ k+1+d by omega)).trans hb

def classes (s : Finset ℕ) (m : ℕ) := s.image fun x => x % m

def Few (p k j : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ s : Finset ℕ, (∀ x ∈ s, (p:ℤ)^(k*j+1) ∣ f x) → (classes s (p^(k+1))).card ≤ j

lemma few_const {p : ℕ} (hp : p.Prime) (k : ℕ) : Few p k 0 (fun _ => 1) := by
  intro s hs
  have e : s = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := hs x hx
    rw [mul_zero, zero_add, pow_one] at h
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one h
  simp [e, classes]

lemma few_step {p k j : ℕ} (hp : p.Prime) (f : ℕ → ℤ)
    (h : ∀ a : ℕ, ∃ g : ℕ → ℤ,
      (∀ x : ℕ, f x - f a = ((x:ℤ)-a)*g x) ∧ Few p k j g) :
    Few p k (j+1) f := by
  intro s hs
  rcases s.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he, classes]
  obtain ⟨g,e,hg⟩ := h a
  let m := p^(k+1)
  let t := s.filter fun x => a % m ≠ x % m
  have hsmall : (classes t m).card ≤ j := by
    apply hg
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have h1 : ¬ (p:ℤ)^(k+1) ∣ ((x:ℤ)-a) := by
      intro hd
      apply hx'
      apply Nat.modEq_iff_dvd.mpr
      unfold m
      rw [Nat.cast_pow]
      exact hd
    have h2 := dvd_sub (hs x hx) (hs a ha)
    rw [e, show k*(j+1)+1=k+(k*j+1) by ring] at h2
    exact strip_power (Nat.prime_iff_prime_int.mp hp) k (k*j+1) h1 h2
  have sub : classes s m ⊆ insert (a % m) (classes t m) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [mem_insert]
    by_cases b : a % m = x % m
    · exact Or.inl b.symm
    · exact Or.inr (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,b⟩, rfl⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hsmall))

lemma few_four {p : ℕ} (hp : p.Prime) (k N t : ℕ) :
    Few p k 4 (fun x => (F0 x t:ℤ)-N) := by
  apply few_step hp
  intro a
  refine ⟨fun x : ℕ => (x:ℤ)^3+a*x^2+(a^2+(t:ℤ)^2)*x+(a^3+(t:ℤ)^2*a+12*t^3), ?_, ?_⟩
  · intro x
    unfold F0
    push_cast
    ring
  apply few_step hp
  intro b
  refine ⟨fun x : ℕ => (x:ℤ)^2+(a+(b:ℤ))*x+(b^2+(a:ℤ)*b+a^2+t^2), ?_, ?_⟩
  · intro x
    ring
  apply few_step hp
  intro c
  refine ⟨fun x : ℕ => (x:ℤ)+c+a+b, ?_, ?_⟩
  · intro x
    ring
  apply few_step hp
  intro z
  exact ⟨fun _ => 1, fun x => by ring, few_const hp k⟩

end SunFixed

namespace SunFixed
open Finset

lemma classes_mul (s : Finset ℕ) {m n : ℕ} (h : m.Coprime n) :
    (classes s (m*n)).card ≤ (classes s m).card * (classes s n).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => (x % m,x % n)) ?_ ?_
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,(Nat.mod_mod_of_dvd a (dvd_mul_right m n)).symm⟩,
      mem_image.mpr ⟨a,ha,(Nat.mod_mod_of_dvd a (dvd_mul_left n m)).symm⟩⟩
  · intro x hx y hy e
    have eq : x % (m*n) = y % (m*n) :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp (Prod.mk.inj e)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    simpa using eq

def width (g p : ℕ) := p ^ ((g.factorization p - 1)/4 + 1)

def modulus (g : ℕ) := ∏ p ∈ g.primeFactors, width g p

lemma modulus_ge {g : ℕ} (hg : 0 < g) : g ≤ (modulus g)^4 := by
  unfold modulus
  rw [← prod_pow]
  apply (Nat.prod_primeFactors_pow_factorization hg.ne').le.trans
  apply prod_le_prod
  intro p hp
  unfold width
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos (by omega)

lemma modulus_classes (N t g : ℕ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, (g:ℤ) ∣ ((N:ℤ) - F0 a t)) :
    (classes s (modulus g)).card ≤ 4^g.primeFactors.card := by
  have single (p) (hp : p ∈ g.primeFactors) : (classes s (width g p)).card ≤ 4 := by
    obtain ⟨pp,pg,g0⟩ := Nat.mem_primeFactors.mp hp
    have ep := pp.factorization_pos_of_dvd g0 pg
    apply few_four pp ((g.factorization p - 1)/4) N t s
    intro x hx
    have d : p ^ ((g.factorization p - 1)/4 * 4 + 1) ∣ g :=
      (pow_dvd_pow p (show (g.factorization p - 1)/4 * 4 + 1 ≤ g.factorization p
        by omega)).trans (Nat.ordProj_dvd _ _)
    have d' : (p:ℤ) ^ ((g.factorization p - 1)/4 * 4 + 1) ∣ (g:ℤ) := by exact_mod_cast d
    exact d'.trans (by simpa only [neg_sub] using dvd_neg.mpr (hs x hx))
  suffices key : ∀ u : Finset ℕ, u ⊆ g.primeFactors →
      (classes s (∏ p ∈ u, width g p)).card ≤ 4^u.card from key _ (Subset.refl _)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty, card_empty, pow_zero]
    have sub : classes s 1 ⊆ {0} := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_singleton.mpr (Nat.mod_one y)
    simpa using card_le_card sub
  | @insert p u pu ih =>
    intro hu
    have hp := hu (mem_insert_self p u)
    have hu' : u ⊆ g.primeFactors := fun a ha => hu (mem_insert_of_mem ha)
    have cop : (width g p).Coprime (∏ q ∈ u, width g q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply Nat.Coprime.pow
      apply (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp (hu' hq)).1).mpr
      exact fun h => pu (h ▸ hq)
    rw [prod_insert pu, card_insert_of_notMem pu, pow_succ']
    exact (classes_mul s cop).trans (Nat.mul_le_mul (single p hp) (ih hu'))

lemma classes_count (s : Finset ℕ) (m P : ℕ) (hs : ∀ x ∈ s, x ≤ P) :
    s.card ≤ (classes s m).card * (P/m+1) := by
  rw [← card_range (P/m+1), ← card_product]
  refine card_le_card_of_injOn (fun x => (x % m,x/m)) ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs x hx)))⟩
  · intro x hx y hy e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    calc
      x = x % m + m*(x/m) := (Nat.mod_add_div x m).symm
      _ = y % m + m*(y/m) := by rw [a,b]
      _ = y := Nat.mod_add_div y m

lemma strip_row {g : ℕ} (hg : 0 < g) (N t P : ℕ) :
    (((Icc 1 P).filter (fun a : ℕ => (g:ℤ) ∣ ((N:ℤ) - F0 a t))).card : ℝ) ≤
      (4:ℝ)^g.primeFactors.card * ((P:ℝ) * (g:ℝ)^(-(1:ℝ)/4) + 1) := by
  let s := (Icc 1 P).filter (fun a : ℕ => (g:ℤ) ∣ ((N:ℤ) - F0 a t))
  have c := classes_count s (modulus g) P (fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).2)
  have e := c.trans (Nat.mul_le_mul_right _
    (modulus_classes N t g s (fun x hx => (mem_filter.mp hx).2)))
  have m : (g:ℝ)^((1:ℝ)/4) ≤ (modulus g:ℝ) := by
    have mg : (g:ℝ) ≤ (modulus g:ℝ)^4 := by exact_mod_cast modulus_ge hg
    apply (Real.rpow_le_rpow (by positivity) mg (by norm_num : (0:ℝ) ≤ 1/4)).trans
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    norm_num
  have hdiv : (↑(P / modulus g:ℕ):ℝ) ≤ (P:ℝ) * (g:ℝ)^(-(1:ℝ)/4) := by
    apply Nat.cast_div_le.trans
    rw [neg_div, Real.rpow_neg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) m) (Nat.cast_nonneg _)
  have e' : (s.card:ℝ) ≤ (4:ℝ)^g.primeFactors.card * (↑(P/modulus g:ℕ)+1) := by
    exact_mod_cast e
  exact e'.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) (by positivity))

end SunFixed

namespace SunFixed
open Finset

theorem fixedFirst :
    ∀ (N g P : ℕ), 1 ≤ g → 1 ≤ P →
      (((Finset.Icc 1 P ×ˢ Finset.Icc 1 P).filter
        (fun atp => (g : ℤ) ∣ ((N : ℤ) - (F0 atp.1 atp.2 : ℤ)))).card : ℝ) ≤
        (4 : ℝ) ^ g.primeFactors.card * ((P : ℝ) ^ 2 * (g : ℝ) ^ (-(1 : ℝ) / 4) + (P : ℝ)) := by
  intro N g P hg hp
  classical
  rw [card_filter, sum_product, sum_comm]
  simp_rw [← card_filter]
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun t _ => strip_row hg N t P)).trans
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_of_eq (by ring)

end SunFixed

open Classical in
lemma SunFixed.real_band_size (u H : ℕ) :
    (u.divisors.filter (fun d => |(d : ℝ) - Real.sqrt (u : ℝ)| ≤ (H : ℝ))).card =
    (u.divisors.filter (fun d : ℕ => |(d : ℝ) - Real.sqrt (u : ℝ)| ≤ (H : ℝ))).card := by
  let _ : DecidableEq ℝ := fun _ _ => Classical.propDecidable _
  change ((u.divisors.sup fun d => ({(d:ℝ)} : Finset ℝ)).filter
    (fun d : ℝ => |d - Real.sqrt (u : ℝ)| ≤ (H : ℝ))).card = _
  rw [Finset.sup_singleton_apply, Finset.filter_image, Finset.card_image_of_injective _ Nat.cast_injective]

theorem sunFixed : (by
  classical
  exact
    let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
    (∀ (N g P : ℕ), 1 ≤ g → 1 ≤ P →
      (((Finset.Icc 1 P ×ˢ Finset.Icc 1 P).filter
        (fun atp => (g : ℤ) ∣ ((N : ℤ) - (F0 atp.1 atp.2 : ℤ)))).card : ℝ) ≤
        (4 : ℝ) ^ g.primeFactors.card * ((P : ℝ) ^ 2 * (g : ℝ) ^ (-(1 : ℝ) / 4) + (P : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (P N H v : ℕ), 10 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
      1 ≤ H → H ≤ P → v ≤ 2 →
      let box := (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
        (fun atp => padicValNat 2 (N - F0 atp.1 atp.2) = v)
      let count : ℕ := ∑ atp ∈ box,
        let u := (N - F0 atp.1 atp.2) / 2 ^ v
        (u.divisors.filter (fun d => |(d : ℝ) - Real.sqrt (u : ℝ)| ≤ (H : ℝ))).card
      (count : ℝ) ≤ C * ((H : ℝ) ^ 2 + (P : ℝ) ^ ((13 : ℝ) / 7)))) := by
  simp only [SunFixed.real_band_size]
  exact ⟨SunFixed.fixedFirst, SunFixed.fixedSecond⟩


end

theorem Conjectures.Oeis.Sun24FixedNBadStrippingAndFermat : (
by
  classical
  exact
    let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
    (∀ (N g P : ℕ), 1 ≤ g → 1 ≤ P →
      (((Finset.Icc 1 P ×ˢ Finset.Icc 1 P).filter
        (fun atp => (g : ℤ) ∣ ((N : ℤ) - (F0 atp.1 atp.2 : ℤ)))).card : ℝ) ≤
        (4 : ℝ) ^ g.primeFactors.card * ((P : ℝ) ^ 2 * (g : ℝ) ^ (-(1 : ℝ) / 4) + (P : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (P N H v : ℕ), 10 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
      1 ≤ H → H ≤ P → v ≤ 2 →
      let box := (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
        (fun atp => padicValNat 2 (N - F0 atp.1 atp.2) = v)
      let count : ℕ := ∑ atp ∈ box,
        let u := (N - F0 atp.1 atp.2) / 2 ^ v
        (u.divisors.filter (fun d => |(d : ℝ) - Real.sqrt (u : ℝ)| ≤ (H : ℝ))).card
      (count : ℝ) ≤ C * ((H : ℝ) ^ 2 + (P : ℝ) ^ ((13 : ℝ) / 7)))
) :=
  sunFixed
