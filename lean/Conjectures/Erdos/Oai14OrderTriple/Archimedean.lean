import Conjectures.Erdos.Oai14OrderTriple.Integrals

/-
SPDX-License-Identifier: Apache-2.0
Combination of the two cover estimates, following Sections 7.2 to 7.4 of
OpenAI, Beal's conjecture and primes of order three (14 December 2026).
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal

def saving (t : ℕ) : ℝ := if 2 ∣ t then 0.0945 else 0

def xBound (t u v : ℕ) : Prop :=
  0.10729 * log t < logHt t u v / 12 +
    (mass u + mass v) / 24 + 0.00720 * mass t +
    (if u + v = t then 0.6785 else 0.6757) - saving t

def dBound (a b c : ℕ) : Prop :=
  0.17311 * (log b + log c) - 0.03120 * (mass b + mass c) <
    log c / 3 + 2 * (0.277 + (if 2 ∣ a then (-0.096 : ℝ) else -0.072))

def XEstimate : Prop := ∀ {t u v : ℕ},
  PrimitiveSum t u v → Full 3 t → Full 3 u → Full 3 v → xBound t u v

def DEstimate : Prop := ∀ {a b c : ℕ},
  PrimitiveSum a b c → Full 3 a → Full 3 b → Full 3 c →
  a+b=c → 6*a ≤ c → dBound a b c

lemma saving_nonneg (t : ℕ) : 0 ≤ saving t := by
  unfold saving
  split <;> norm_num

lemma saving_total {a b c : ℕ} (e : a+b=c) :
    0.0945 ≤ saving a + saving b + saving c := by
  unfold saving
  split_ifs <;> norm_num
  omega

lemma log_ratio_small {a b c : ℕ} (h : PrimitiveSum a b c)
    (e : a+b=c) (ha : 6*a ≤ c) :
    log c - 0.18233 < log b := by
  have hc : 0 < (c:ℝ) := by exact_mod_cast h.c_pos
  have le : (5:ℝ) * c ≤ 2 * 3 * b := by exact_mod_cast (show 5*c ≤ 2*3*b by omega)
  have hl := log_le_log (by positivity) le
  rw [log_mul (by norm_num) hc.ne', log_mul (by norm_num) (by exact_mod_cast h.b_pos.ne'),
    log_mul (by norm_num) (by norm_num)] at hl
  linarith only [hl,log_two_lt_d9,log_three_lt_d9,log_five_gt_d9]

lemma log_ratio_large {a b c : ℕ} (h : PrimitiveSum a b c)
    (e : a+b=c) (hab : a ≤ b) (ha : c ≤ 6*a) :
    2 * log c - 1.9741 < log a + log b := by
  have hc : 0 < (c:ℝ) := by exact_mod_cast h.c_pos
  have ea : (a:ℝ) + b = c := by exact_mod_cast e
  have lb : (c:ℝ) ≤ 6*a := by exact_mod_cast ha
  have ub : (a:ℝ) ≤ b := by exact_mod_cast hab
  have le : (5:ℝ) * c^2 ≤ (2 * 3)^2 * (a*b) := by
    rw [← ea] at lb ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr lb) (show 0 ≤ 5*(b:ℝ)-a by
      linarith only [ub,Nat.cast_nonneg (α := ℝ) a])]
  have hl := log_le_log (by positivity) le
  rw [log_mul (by norm_num) (by positivity), log_mul (by norm_num)
      (mul_ne_zero (by exact_mod_cast h.a_pos.ne') (by exact_mod_cast h.b_pos.ne')),
    log_pow, log_pow, log_mul (by norm_num) (by norm_num),
    log_mul (by exact_mod_cast h.a_pos.ne') (by exact_mod_cast h.b_pos.ne')] at hl
  push_cast at hl
  linarith only [hl,log_two_lt_d9,log_three_lt_d9,log_five_gt_d9]

private lemma small_arithmetic {H L x y z u v : ℝ}
    (lb : H - 0.18233 < L)
    (xb : 0.10729 * L < H / 12 + (x + z) / 24 + 0.00720 * y + 0.6757 - u)
    (xc : 0.10729 * H < H / 12 + (x + y) / 24 + 0.00720 * z + 0.6785 - v)
    (d : ∃ C : ℝ, 0.17311 * (L + H) - 0.03120 * (y + z) <
      H / 3 + 2 * (0.277 + C) ∧
      ((C ≤ -0.096 ∧ 0 ≤ u + v) ∨ (C ≤ -0.072 ∧ 0.0945 ≤ u + v))) :
    4362877 * (H - 42 * log 2) < 5850000 * (x + y + z) := by
  obtain ⟨C,hd,⟨hC,hs⟩ | ⟨hC,hs⟩⟩ := d <;>
    linarith only [lb,xb,xc,hd,hC,hs,log_two_gt_d9]

private lemma large_arithmetic {H K L x y z u v w : ℝ}
    (lb : 2 * H - 1.9741 < K + L)
    (xa : 0.10729 * K < H / 12 + (y + z) / 24 + 0.00720 * x + 0.6757 - u)
    (xb : 0.10729 * L < H / 12 + (x + z) / 24 + 0.00720 * y + 0.6757 - v)
    (xc : 0.10729 * H < H / 12 + (x + y) / 24 + 0.00720 * z + 0.6785 - w)
    (hs : 0.0945 ≤ u + v + w)
    (hw : w = 0 ∨ w = 0.0945)
    (gx : x = 0 ∨ 4.828 < x) (gy : y = 0 ∨ 4.828 < y) (gz : z = 0 ∨ 4.828 < z) :
    4362877 * (H - 42 * log 2) < 5850000 * (x + y + z) := by
  by_contra! h
  have hsum : x + y + z < 9.42 := by
    linarith only [xa,xb,xc,lb,hs,h,log_two_gt_d9]
  have hz : (1/24 - 0.00720) * z + w < 0.0711 := by
    linarith only [h,xc,hsum,log_two_gt_d9]
  have hzw : z = 0 ∧ w = 0 := by
    rcases gz with rfl | gz <;> rcases hw with rfl | rfl <;>
      first | exact ⟨rfl,rfl⟩ | linarith
  obtain ⟨rfl,rfl⟩ := hzw
  have hsmall : x + y < 4.81 := by
    linarith only [xa,xb,h,lb,hs,log_two_gt_d9]
  rcases gx with gx|gx <;> rcases gy with gy|gy <;>
    linarith only [gx,gy,hsmall,h,xc,log_two_gt_d9]

theorem ordered {a b c : ℕ} (h : PrimitiveSum a b c)
    (e : a+b=c) (hab : a ≤ b)
    (xa : xBound a b c) (xb : xBound b a c) (xc : xBound c a b)
    (hd : 6*a ≤ c → dBound a b c) :
    4362877 * (log c - 42 * log 2) < 5850000 * (mass a + mass b + mass c) := by
  have pa := h.a_pos
  have pb := h.b_pos
  have ac : a ≤ c := by omega
  have bc : b ≤ c := by omega
  have bca : b+c ≠ a := by omega
  have acb : a+c ≠ b := by omega
  simp only [xBound, logHt, max_eq_right bc, max_eq_right ac, max_eq_right hab,
    max_eq_left bc, ite_eq_right bca, ite_eq_right acb, ite_eq_left e] at xa xb xc
  rcases le_total (6*a) c with ha | ha
  · apply small_arithmetic (log_ratio_small h e ha) xb xc
    refine ⟨_,hd ha,?_⟩
    split
    · exact Or.inl ⟨le_rfl, add_nonneg (saving_nonneg b) (saving_nonneg c)⟩
    · rename_i hn
      have hz : saving a = 0 := ite_eq_right hn
      exact Or.inr ⟨le_rfl, by linarith only [saving_total e,hz]⟩
  · exact large_arithmetic (log_ratio_large h e hab ha) xa xb xc (saving_total e)
      (by unfold saving; split <;> simp) (mass_gap a) (mass_gap b) (mass_gap c)

theorem of_estimates (hx : XEstimate) (hd : DEstimate) {a b c : ℕ}
    (h : PrimitiveSum a b c) (e : a+b=c)
    (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    c^4362877 < (2^42 : ℕ)^4362877 * (base (a*b*c))^17550000 := by
  apply clear_triple h.c_pos
  rw [mass_triple h]
  rcases le_total a b with le | le
  · exact ordered h e le (hx h fa fb fc) (hx h.bac fb fa fc) (hx h.cab fc fa fb)
      (hd h fa fb fc e)
  · rw [add_comm (mass a)]
    have e' : b+a=c := by omega
    exact ordered h.bac e' le (hx h.bac fb fa fc) (hx h fa fb fc) (hx h.cba fc fb fa)
      (hd h.bac fb fa fc e')

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Nonrationality of the marks for rational primitive sums, Section 3.1.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal.Cyclic

def Nonrational {K : Type*} [Field K] [CharZero K] (w u : K) : Prop :=
  1-u ≠ 0 ∧ ∀ t : ℚ, w-w^2*u ≠ t*(1-u)

def Avoid {K : Type*} [Field K] [CharZero K] (v : K) : Prop :=
  ∀ ρ : K, ρ^2 = -3 → ∀ r : ℚ, v^2-1 ≠ ρ*r*v

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma sixth (a b : K) :
    a^6-b^6 = (a-b)*(a+b)*((a+b)^2-a*b)*((a+b)^2-3*(a*b)) := by ring

private lemma eliminate {u a b ρ : K} (t : ℚ) (hab : a = u*b)
    (hm : a*b = ((t^2+t+1:ℚ):K))
    (hs : a+b = ((-1-2*t:ℚ):K)) (hd : a-b = ρ) :
    ∃ r : ℚ, (u^3)^2-1 = ρ*r*u^3 := by
  let z := t^2+t+1
  let f := -1-2*t
  have hz : z ≠ 0 := by
    dsimp [z]
    nlinarith [sq_nonneg (2*t+1)]
  let p := f*(f^2-z)*(f^2-3*z)
  have he : a^6-b^6 = ρ*(p:K) := by
    rw [sixth,hs,hm,hd]
    dsimp [p,z,f]
    push_cast
    ring
  refine ⟨p/z^3,?_⟩
  rw [Rat.cast_div,Rat.cast_pow]
  apply mul_right_cancel₀ (show (z:K)^3 ≠ 0 by exact pow_ne_zero _ (Rat.cast_ne_zero.mpr hz))
  rw [show ρ*((p:K)/(z:K)^3)*u^3*(z:K)^3 = ρ*(p:K)*u^3 by
    have hh : (z:K) ≠ 0 := Rat.cast_ne_zero.mpr hz
    field_simp]
  change ((u^3)^2-1)*((t^2+t+1:ℚ):K)^3 = _
  rw [← he,← hm,hab]
  ring

theorem avoid_mark {w u : K} (hw : Shape.hex.Root w) (h : Avoid (u^3)) :
    Nonrational w u := by
  change w^2+((1:ℕ):K)*w+1=0 at hw
  rw [Nat.cast_one,one_mul] at hw
  have hr : (w-w^2)^2 = -3 := by linear_combination (w^2-3*w+3)*hw
  constructor
  · intro hu
    rw [← sub_eq_zero.mp hu] at h
    exact h _ hr 0 (by simp)
  intro t ht
  obtain ⟨r,he⟩ := eliminate (u := u) (a := w-t) (b := w^2-t) (ρ := w-w^2) t
    (by linear_combination ht)
    (by push_cast; linear_combination (w-1-(t:K))*hw)
    (by push_cast; linear_combination hw)
    (by ring)
  exact h _ hr r he

private theorem three_nonsquare {a b : ℚ} (ha : a ≠ 0) (he : a^2 = 3*b^2) : False := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp [ha] at he
  have hs : IsSquare ((3:ℕ):ℚ) := by
    refine ⟨a/b,?_⟩
    rw [← sq,div_pow,eq_div_iff (by positivity)]
    exact_mod_cast he.symm
  exact (irrational_sqrt_natCast_iff.mp Nat.prime_three.irrational_sqrt)
    (Rat.isSquare_natCast_iff.mp hs)

lemma avoid_D {X Y : ℤ} (hXY : 0 < X*Y) {x y v : K}
    (hx : x^2 = X) (hy : y^2 = Y) (hv : v*(x-y) = x+y) :
    Avoid v := by
  intro ρ hρ r he
  have hv' : (v^2-1)*(x-y)^2 = 4*x*y := by
    rw [sub_mul,← mul_pow,hv]
    ring
  have ht : 4*x*y = ρ*(r:K)*((X:K)-Y) := by
    rw [← hv',he,← hx,← hy,sq_sub_sq, show (x-y)^2 = (x-y)*(x-y) by ring]
    linear_combination ρ*(r:K)*(x-y)*hv
  have hh := congrArg (fun z : K => z^2) ht
  simp only [mul_pow,hx,hy,hρ] at hh
  have hh' : 4^2 * (X:ℚ) * Y = -3 * r^2 * ((X:ℚ)-Y)^2 := by
    apply Rat.cast_injective (α := K)
    push_cast
    exact hh
  have hp : 0 < (X:ℚ)*Y := by exact_mod_cast hXY
  nlinarith only [hp,hh',sq_nonneg (r*((X:ℚ)-Y))]

omit [CharZero K] in
private lemma fourth_difference {i : K} (hi : i^2 = -1) (v : K) :
    (v-i)^4 = (v^2-1)^2-4*v^2-4*i*v*(v^2-1) := by
  linear_combination (i^2-4*i*v+6*v^2-1)*hi

lemma avoid_X {X Y : ℤ} (hXY : X ≠ Y) {x y v i : K}
    (hx : x^4 = X) (hy : y^4 = Y) (hi : i^2 = -1) (hv : v*(x-y) = i*(x+y))
    (hv0 : v ≠ 0) : Avoid v := by
  intro ρ hρ r he
  have ht : (v-i)*x = (v+i)*y := by linear_combination hv
  have h := congrArg (fun z : K => z^4) ht
  have hi' : (-i)^2 = -1 := by rw [neg_sq,hi]
  have hp := fourth_difference hi' v
  rw [sub_neg_eq_add] at hp
  simp only [mul_pow,hx,hy] at h
  rw [fourth_difference hi v,hp,he,mul_pow,mul_pow,hρ] at h
  have he' : ((X:K)-Y)*(-3*(r:K)^2-4) = i*ρ*(4*(r:K)*((X:K)+Y)) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hv0)
    linear_combination h
  have he'' := congrArg (fun z : K => z^2) he'
  simp only [mul_pow,hi,hρ] at he''
  refine three_nonsquare (a := ((X:ℚ)-Y)*(-3*r^2-4)) (b := 4*r*((X:ℚ)+Y))
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hXY)) (by nlinarith [sq_nonneg r])) ?_
  apply Rat.cast_injective (α := K)
  push_cast
  linear_combination he''

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Cubic inequalities for the two heights, Section 7.2.
-/

noncomputable section
namespace OrderTriple
open Real

lemma cube_mono : StrictMono (fun x : ℝ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

lemma small_cubic {a y z : ℝ} (ha : 0 ≤ a) (ha' : 6*a ≤ 1)
    (hy : y^3 = a^2) (hz : z^3 = 3*y*z + 4 - 2*a) :
    z < 1.74 := by
  have hy' : y ≤ 0.101*(12*a+1) := by
    apply cube_mono.le_iff_le.mp
    change y^3 ≤ _
    rw [hy]
    have hh := mul_nonneg (sq_nonneg (6*a-1)) (show 0 ≤ 48*a+1 by positivity)
    linarith only [hh,sq_nonneg a]
  by_contra! h
  have h₁ := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ z^2+1.74*z+1.74^2-3*0.303 by nlinarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 0.303-y by linarith)
  linarith only [h₁,h₂,ha',hy',hz]

lemma large_cubic {q z : ℝ} (hq : q^2 ≤ 8) (hz : z^3 = 3*z + q) :
    z < 2.087 := by
  have hq' : q ≤ 2.829 := by nlinarith
  by_contra! h
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ z^2 + 2.087*z + 2.087^2 - 3 by nlinarith)
  linarith

lemma cubic_twice {z y t : ℝ} (hz : 0 < z) (ht : 0 < t)
    (hy : y^3 = t^2) (h : z^3 = 3*y*z + 2*t) :
    z^3 = 8*t := by
  let r := t ^ (1/3 : ℝ)
  have hr : 0 < r := rpow_pos_of_pos ht _
  have hr' : r^3 = t := by
    rw [show r = t ^ (((3:ℕ):ℝ)⁻¹) by simp [r]]
    exact rpow_inv_natCast_pow ht.le (by decide)
  have h₁ : y = r^2 := cube_mono.injective (show y^3 = (r^2)^3 by
    rw [hy, ← hr']; ring)
  rw [h₁, ← hr'] at h
  have h₂ : (z - 2*r)*(z+r)^2 = 0 := by linear_combination h
  have h₃ := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (by positivity))
  rw [h₃,mul_pow,hr']
  norm_num

lemma uniform_sos {u : ℝ} (hu : 0 ≤ u) :
    4 * (1-3*u^2) < 5 * (1-3*u^2+2*u^3)^2 := by
  have h₁ := sq_nonneg (1-3*u^2+2*u^3-2/3)
  have h₂ := mul_nonneg (show 0 ≤ 30*u+6 by positivity) (sq_nonneg (u-2/5))
  linarith only [h₁,h₂]

/-- In homogeneous coordinates the two cubics have the same constant term.
The second has a coefficient given by the difference of the two radii. -/
lemma paired_cubic {z y t r : ℝ} (hz : 0 < z) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (he : y^3 = r^2) (hc : z^3 = 3*y*z+2*t) :
    8*t*z^3 < 5*(2*t+2*r)^2 := by
  let u := √y/z
  have hu : 0 ≤ u := by unfold u; positivity
  have hr' : √y^3 = r := by
    apply (sq_eq_sq₀ (by positivity) hr).mp
    rw [← pow_mul, mul_comm (3:ℕ), pow_mul, sq_sqrt hy, he]
  have h₁ : (1-3*u^2)*z^3 = 2*t := by
    dsimp [u]
    rw [div_pow, sq_sqrt hy]
    field_simp
    linear_combination hc
  have h₂ : (1-3*u^2+2*u^3)*z^3 = 2*t+2*r := by
    rw [add_mul,h₁]
    dsimp [u]
    rw [div_pow,hr']
    field_simp
  have h₃ := mul_lt_mul_of_pos_right (uniform_sos hu) (show 0 < (z^3)^2 by positivity)
  rw [← h₂]
  linear_combination h₃ - 4*z^3*h₁

lemma log_D : log 1.74 / 2 < 0.277 := by
  have h := (enclose 174 100 553885112 553885115 (by decide) (by decide +kernel)).2
  norm_num at h ⊢
  linarith

lemma log_X : log 2.087 / 2 < 0.368 := by
  have h := (enclose 2087 1000 735727000 735999999 (by decide) (by decide +kernel)).2
  norm_num at h ⊢
  linarith

lemma log_80 : log 80 / 12 < 0.3652 := by
  rw [show (80:ℝ) = 2^4*5 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
  linarith only [log_two_lt_d9,log_five_lt_d9]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The cubic root comparisons in homogeneous coordinates.
-/

noncomputable section
namespace OrderTriple
open Real

lemma archD_root {z y M a : ℝ} (hz : 0 < z) (hM : 0 < M) (ha : 0 ≤ a)
    (ha' : 6*a ≤ M) (hy : y^3 = a^2) (hc : z^3 = 3*y*z + 2*(2*M-a)) :
    log z / 2 < log M / 6 + 0.277 := by
  let r := M^(1/3:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have he : r^3 = M := by
    rw [show r = M ^ (((3:ℕ):ℝ)⁻¹) by simp [r]]
    exact rpow_inv_natCast_pow hM.le (by decide)
  have hsmall : z/r < 1.74 := by
    apply small_cubic (a := a/r^3) (y := y/r^2)
    · positivity
    · rw [he, ← mul_div_assoc, div_le_iff₀ hM,one_mul]
      exact ha'
    · rw [div_pow, div_pow, hy]
      ring
    · rw [← he] at hc
      field_simp
      linear_combination hc
  have hh := log_lt_log (div_pos hz hr) hsmall
  rw [log_div hz.ne' hr.ne'] at hh
  have hlog : log M = 3*log r := by rw [← he, log_pow, Nat.cast_ofNat]
  linarith only [hh,hlog,log_D]

lemma archX_root_large {z y M s : ℝ} (hz : 0 < z) (hM : 0 < M)
    (hs : s^2 ≤ 2*M) (hy : y^3 = M) (hc : z^3 = 3*y*z + 2*s) :
    log z / 2 < log M / 12 + 0.368 := by
  have hy' : 0 < y := cube_mono.lt_iff_lt.mp (show (0:ℝ)^3 < y^3 by rw [hy]; simpa)
  let r := √y
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r^2 = y := sq_sqrt hy'.le
  have he : (r^3)^2 = M := by rw [← pow_mul, mul_comm (3:ℕ), pow_mul, hr',hy]
  have hlarge : z/r < 2.087 := by
    apply large_cubic (q := 2*s/r^3)
    · rw [div_pow,he,div_le_iff₀ hM]
      nlinarith
    · rw [← hr'] at hc
      field_simp
      linear_combination hc
  have hh := log_lt_log (div_pos hz hr) hlarge
  rw [log_div hz.ne' hr.ne'] at hh
  have hlog : log M = 6*log r := by rw [← he,log_pow,log_pow]; push_cast; ring
  linarith only [hh,hlog,log_X]

lemma archX_root_small {x z w y s t : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hs : 0 < s) (ht : 0 ≤ t) (hst : t ≤ s)
    (hw : w^3 = (s+t)^2) (hy : 0 ≤ y) (he : y^3 = (s-t)^2)
    (h₁ : x^3 = 3*w*x+2*(s+t)) (h₂ : z^3 = 3*y*z+2*(s+t)) :
    (log x + log z)/4 < log (s^2)/12 + 0.3652 := by
  have h := cubic_twice hx (show 0 < s+t by positivity) hw h₁
  have hp := paired_cubic hz hy (sub_nonneg.mpr hst) he h₂
  have hprod : (x*z)^3 < 80*s^2 := by
    rw [mul_pow,h]
    linarith only [hp]
  have hh := log_lt_log (by positivity) hprod
  rw [log_pow, Nat.cast_ofNat, log_mul hx.ne' hz.ne', log_mul (by norm_num) (by positivity)] at hh
  linarith only [hh,log_80]

lemma split_pivots {s t p q : ℝ} (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p^2 + q^2 = 2*(s^2+t^2)) (he' : p*q = s^2-t^2) :
    p = s+t ∧ q = s-t ∨ p = s-t ∧ q = s+t := by
  have hsum : p+q = 2*s := (sq_eq_sq₀ (by positivity) (by positivity)).mp
    (by linarith only [he,he'])
  have hd : (p-q)^2 = (2*t)^2 := by linarith only [he,he']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Archimedean evaluation of the two covers, Sections 3.3 and 7.2.
-/

noncomputable section
namespace OrderTriple
open Real

/-- Squared norm before the hexagonal change of coordinates. -/
def Y (x y : ℂ) := ‖x+y‖^(2/3:ℝ) + ‖x-y‖^(2/3:ℝ)
def branch (x y : ℂ) := log (Y x y) / 2

lemma Y_neg (x y : ℂ) : Y x (-y) = Y x y := by
  simp [Y,sub_eq_add_neg, add_comm]

lemma Y_swap (x y : ℂ) : Y x y = Y y x := by
  rw [Y,Y,add_comm x y,norm_sub_rev]

lemma Y_pos {x y : ℂ} (h : 0 < ‖x‖^2 + ‖y‖^2) : 0 < Y x y := by
  have hs := parallelogram_law_with_norm ℂ x y
  have h₁ : 0 < ‖x+y‖ ∨ 0 < ‖x-y‖ := by
    by_contra! he
    rcases he with ⟨h₂,h₃⟩
    rw [le_antisymm h₂ (norm_nonneg _),le_antisymm h₃ (norm_nonneg _)] at hs
    linarith
  rcases h₁ with h₁|h₁ <;> unfold Y <;> positivity

lemma cube_two_thirds {x : ℝ} (hx : 0 ≤ x) : (x^(2/3:ℝ))^3 = x^2 := by
  rw [← rpow_mul_natCast hx]
  norm_num

lemma Y_cube (x y : ℂ) :
    (Y x y)^3 = 3 * ‖x^2-y^2‖^(2/3:ℝ) * Y x y + 2*(‖x‖^2+‖y‖^2) := by
  have h := parallelogram_law_with_norm ℂ x y
  rw [← h, sq_sub_sq, norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _), Y]
  linear_combination cube_two_thirds (norm_nonneg (x+y)) +
    cube_two_thirds (norm_nonneg (x-y))

lemma arch_D {x y : ℂ} {M a : ℝ} (hM : 0 < M)
    (h₁ : ‖x^2-y^2‖ = a) (h₂ : ‖x‖^2+‖y‖^2 = 2*M-a) (ha : 6*a ≤ M) :
    branch x y < log M / 6 + 0.277 := by
  have h := Y_cube x y
  rw [h₁,h₂] at h
  have ha' : 0 ≤ a := h₁ ▸ norm_nonneg _
  exact archD_root (Y_pos (by linarith)) hM ha' ha (cube_two_thirds ha') h

lemma Y_rot_cube {i : ℂ} (hi : i^2 = -1) (x y : ℂ) :
    (Y x (i*y))^3 =
      3*‖x^2+y^2‖^(2/3:ℝ)*Y x (i*y) + 2*(‖x‖^2+‖y‖^2) := by
  rw [Y_cube,mul_pow,hi,neg_one_mul,sub_neg_eq_add,
    ← norm_pow (i*y), mul_pow, hi, norm_mul, norm_neg, norm_one, one_mul, norm_pow]

lemma pivot_sq (x y : ℂ) :
    ‖x^2-y^2‖^2 + ‖x^2+y^2‖^2 = 2*((‖x‖^2)^2+(‖y‖^2)^2) := by
  rw [add_comm, parallelogram_law_with_norm ℂ _ _, norm_pow,norm_pow y]

lemma pivot_prod (x y : ℂ) : ‖x^2-y^2‖*‖x^2+y^2‖ = ‖x^4-y^4‖ := by
  rw [← norm_mul]
  congr 1
  ring

lemma Y_rot_pos {x y i : ℂ} (hi : i^2 = -1) (h : 0 < ‖x‖^2+‖y‖^2) :
    0 < Y x (i*y) := by
  apply Y_pos
  rw [← norm_pow (i*y),mul_pow,hi,norm_mul,norm_neg,norm_one,one_mul,norm_pow]
  exact h

lemma arch_X_largest {x y i : ℂ} {M : ℝ} (hi : i^2 = -1)
    (hM : 0 < M) (h₁ : ‖x^4-y^4‖ = M) (h₂ : ‖x‖^4+‖y‖^4 = M) :
    (branch x y + branch x (i*y))/2 < log M / 12 + 0.368 := by
  have h₃ := (pivot_prod x y).trans h₁
  have h₄ : ‖x^2-y^2‖^2+‖x^2+y^2‖^2 = 2*M := by rw [pivot_sq,← h₂]; ring
  have heq : ‖x^2-y^2‖ = ‖x^2+y^2‖ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h₃,h₄]))
  have hp : 0 < ‖x‖^2+‖y‖^2 := by
    by_contra! h
    have ha := sq_nonneg (‖x‖)
    have hb := sq_nonneg (‖y‖)
    have h₅ : ‖x‖^2 = 0 := by linarith
    have h₆ : ‖y‖^2 = 0 := by linarith
    rw [show 4 = 2*2 by decide,pow_mul,pow_mul,h₅,h₆] at h₂
    linarith
  have hs : (‖x‖^2+‖y‖^2)^2 ≤ 2*M := by
    linarith only [sq_nonneg (‖x‖^2-‖y‖^2),h₂]
  have h₅ := cube_two_thirds (norm_nonneg (x^2-y^2))
  rw [heq] at h₃ h₅
  rw [sq ‖x^2+y^2‖,h₃] at h₅
  have h₆ := Y_cube x y
  rw [heq] at h₆
  have h₇ := archX_root_large (Y_pos hp) hM hs h₅ h₆
  have h₈ := archX_root_large (Y_rot_pos hi hp) hM hs h₅ (Y_rot_cube hi x y)
  unfold branch
  linarith only [h₇,h₈]

lemma arch_X_other {x y i : ℂ} {M : ℝ} (hi : i^2 = -1)
    (hM : 0 < M) (h₁ : ‖x^4-y^4‖ + ‖y‖^4 = M) (h₂ : ‖x‖^4 = M) :
    (branch x y + branch x (i*y))/2 < log M / 12 + 0.3652 := by
  have hs : 0 < ‖x‖^2 := by
    have h : (‖x‖^2)^2 = M := by rw [← h₂]; ring
    exact lt_of_le_of_ne (sq_nonneg _) (by intro he; rw [← he] at h; linarith)
  have hp := add_pos_of_pos_of_nonneg hs (sq_nonneg ‖y‖)
  have ht : ‖y‖^2 ≤ ‖x‖^2 := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) hs.le (by decide : 2 ≠ 0)).mp
    linarith only [h₁,h₂,norm_nonneg (x^4-y^4)]
  have hh := split_pivots hs.le (norm_nonneg _) (norm_nonneg _) (pivot_sq x y)
    (by rw [pivot_prod]; linarith only [h₁,h₂])
  have hx := Y_cube x y
  have hy := Y_rot_cube hi x y
  have hm : (‖x‖^2)^2 = M := by rw [← h₂]; ring
  unfold branch
  rcases hh with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · rw [h₃] at hx
    rw [h₄] at hy
    have h := archX_root_small (Y_pos hp) (Y_rot_pos hi hp) hs (sq_nonneg _) ht
      (cube_two_thirds hp.le) (by positivity) (cube_two_thirds (sub_nonneg.mpr ht)) hx hy
    rw [hm] at h
    linarith only [h]
  · rw [h₃] at hx
    rw [h₄] at hy
    have h := archX_root_small (Y_rot_pos hi hp) (Y_pos hp) hs (sq_nonneg _) ht
      (cube_two_thirds hp.le) (by positivity) (cube_two_thirds (sub_nonneg.mpr ht)) hy hx
    rw [hm] at h
    linarith only [h]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The two spectral constants, Section 4.2. Euler estimate adapted from
OpenAI/math, Cyclic/BridgeStability, under the Apache-2.0 license.
-/

noncomputable section
namespace OrderTriple
open Filter Topology Real

private lemma step {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma euler_lb : 0.5772148 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n:ℝ)⁻¹/2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 320] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    dsimp only [f]
    rw [Nat.cast_ofNat, show (320:ℝ) = 2^6*5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
    linarith only [log_two_lt_d9, log_five_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]
    rw [harmonic_succ]
    push_cast
    linear_combination step (x := n) (by positivity)

def Γ := eulerMascheroniConstant + log (2*π)

lemma gamma_lower : 2.4150917 ≤ Γ := by
  have h := (enclose 62831852 10000000 1837877048 1837877052 (by decide) (by decide +kernel)).1
  norm_num at h
  have hp := log_le_log (by norm_num : (0:ℝ) < 15707963/2500000)
    (show (15707963:ℝ)/2500000 ≤ 2*π by linarith only [pi_gt_d20])
  unfold Γ
  linarith only [h,hp,euler_lb]

def phiD := (132*log 2 - 137*log 3 + 90*log 5 + 21*log 7 - 69*Γ)/156
def phiX := (69*log 2 - 7*log 3 - 15*log 5 - 9*Γ)/18

lemma phiD_lt : phiD < -0.256040 := by
  have h := (enclose 7 1 1945910148 1945910150 (by decide) (by decide +kernel)).2
  norm_num at h
  unfold phiD
  linarith only [gamma_lower,h,log_two_lt_d9,log_three_gt_d9,log_five_lt_d9]

lemma phiX_lt : phiX < -0.31891 := by
  unfold phiX
  linarith only [gamma_lower,log_two_lt_d9,log_three_gt_d9,log_five_gt_d9]

end OrderTriple
end
