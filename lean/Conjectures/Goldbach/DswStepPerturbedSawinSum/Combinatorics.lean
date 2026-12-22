import Conjectures.Goldbach.DswStepPerturbedSawinSum.Bounds

/- PolyMargin -/
section
open Filter Finset
open scoped Topology
noncomputable section
namespace Fruit

def weight (r m d : ℕ) : ℕ :=
  1 + m.choose d * (r+m-2).choose (2*m-2) +
    (m-1).choose d * (r+m-2).choose (2*m-3)

variable {n r d m : ℕ} {q : ℝ}

lemma poly_absorb (hq : 625 ≤ q) (C : ℝ) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*((n:ℝ)+1)^P*q^(1-(1/20000:ℝ)*↑(times q * n)) ≤
      Real.exp (-(n:ℝ) * exponent q) := by
  have hq0 : 0 < q := by linarith
  let s := Real.log q * (times q:ℝ) / 20000 - exponent q
  have hs : 0 < s := by
    unfold s times exponent
    split <;> push_cast <;> linarith [logSix hq]
  let z := Real.exp (-s)
  have hz : |z| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hne : z ≠ 0 := (Real.exp_pos _).ne'
  have ht : Tendsto (fun n : ℕ => C*q*(((n:ℝ)+1)^P*z^n)) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one P hz).comp
      (tendsto_add_atTop_nat 1)
    convert (h.const_mul (C*q/z)) using 1
    · ext n
      simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
    · rw [mul_zero]
  filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one)] with n hn
  change C*q*(((n:ℝ)+1)^P*z^n) ≤ 1 at hn
  have he : q^(1-(1/20000:ℝ)*↑(times q * n)) =
      q*z^n*Real.exp (-(n:ℝ)*exponent q) := by
    rw [Real.rpow_def_of_pos hq0,show z^n = Real.exp ((n:ℝ)* -s) from
      (Real.exp_nat_mul _ _).symm,mul_assoc,← Real.exp_add, Nat.cast_mul]
    conv_rhs => lhs; rw [← Real.exp_log hq0]
    rw [← Real.exp_add]
    congr 1
    unfold s
    ring
  rw [he]
  convert mul_le_mul_of_nonneg_right hn (Real.exp_pos (-(n:ℝ)*exponent q)).le using 1 <;> ring

open OddMargin44

lemma weight_le (hq : 625 ≤ q) (hw : window q n r d m) :
    (weight r m d : ℝ) ≤ 3*q^cutoff r m (times q * n) := by
  have hdr : d ≤ r := hw.2.2.1.le.trans hw.2.1
  have hg := hw.bound
  have h₂ := second hdr hg
  have h₁ := hg d 2 le_rfl le_rfl (by decide)
  rw [Nat.sub_add_cancel hdr] at h₁
  have hpos : 0 ≤ cutoff r m (times q * n) := by
    obtain ⟨hm,hr,hd,u,v,⟨hu,hv,_,_,_⟩,hn,_,he⟩ := hw
    have hh := mul_le_mul_of_nonneg_right (hu.trans hv) (Nat.cast_nonneg (α:=ℝ) n)
    rw [cutoff,Nat.cast_sub hr,Nat.cast_mul, times]
    rw [abs_le] at hn he
    split <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h₃ := Real.one_le_rpow (by linarith : 1 ≤ q) hpos
  rw [weight,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  linarith only [h₃,h₁,h₂]

lemma poly_margin (hq : 625 ≤ q) (C : ℝ) (hC : 0 ≤ C) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r d m, window q n r d m →
      C * ((n:ℝ)+1)^P * weight r m d * (Real.sqrt q)^(r-m+1) ≤
        q^(r-m)*Real.exp (-(n:ℝ)*exponent q) := by
  have hq0 : 0 < q := by linarith
  filter_upwards [poly_absorb hq (3*C*Real.sqrt q) P] with n hn
  intro r d m hw
  have h := weight_le hq hw
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*((n:ℝ)+1)^P)) (by positivity))
  have he : q^cutoff r m (times q*n) * (Real.sqrt q)^(r-m) =
      q^(r-m) * q^(1 - (1/20000:ℝ)*↑(times q*n)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hq0.le,← Real.rpow_add hq0,
      ← Real.rpow_natCast,← Real.rpow_add hq0]
    congr 1
    unfold cutoff
    ring
  rw [pow_succ]
  calc
    _ = 3*C*Real.sqrt q*((n:ℝ)+1)^P *
        (q^cutoff r m (times q*n) * (Real.sqrt q)^(r-m)) := by ring
    _ = q^(r-m) * (3*C*Real.sqrt q*((n:ℝ)+1)^P *
          q^(1-(1/20000:ℝ)*↑(times q*n))) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ q^(r-m))

end Fruit
end
end

/- RankRows -/
section
open Finset PowerSeries
noncomputable section
namespace Fruit.Rank

/- The row dimension comes from binary forms and monomials in m minus one
multipliers. The last summand on the right is signed when t is zero. -/
theorem row_dimension {m t : ℕ} (hm : 2 ≤ m) (ht : t ≤ m) (h : ℕ) :
    ((h + m - t : ℕ) : ℤ) * (Nat.multichoose (m - 1) h : ℤ) =
      ((m - t : ℕ) : ℤ) * Nat.multichoose m h +
        ((t : ℤ) - 1) * (h + m - 2).choose (m - 1) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hm
  have he : m = a + 2 := by omega
  have hx := Nat.choose_succ_right_eq (a + h) a
  rw [show a + h - a = h by omega] at hx
  have hy : ((a + h).choose (a + 1) : ℤ) * ((a : ℤ) + 1) =
      ((a + h).choose a : ℤ) * h := by exact_mod_cast hx
  rw [Nat.multichoose_eq, Nat.multichoose_eq,
    show m - 1 + h - 1 = a + h by omega, show m + h - 1 = a + h + 1 by omega,
    show h + m - 2 = a + h by omega, show m - 1 = a + 1 by omega,
    Nat.choose_symm_of_eq_add (show a + h = h + a by omega),
    Nat.choose_symm_of_eq_add (show a + h + 1 = h + (a + 1) by omega),
    Nat.choose_succ_succ', Nat.cast_sub ht, Nat.cast_sub (by omega : t ≤ h + m)]
  rw [he]
  push_cast
  linear_combination -hy

variable {A : Type*} [CommRing A]

def geom (a : A) : PowerSeries A := rescale a (mk 1)

def linear (a : A) : PowerSeries A := 1 + C a * X

lemma geom_cancel (a : A) : geom a * (1 - C a * X) = 1 := by
  have h := congrArg (rescale a) (mk_one_mul_one_sub_eq_one A)
  simpa only [map_mul, map_sub, map_one, rescale_X, geom] using h

lemma geom_linear (a : A) : geom a * linear (-a) = 1 := by
  simpa only [linear, map_neg, neg_mul, ← sub_eq_add_neg] using geom_cancel a

lemma linear_geom (a : A) : linear a * geom (-a) = 1 := by
  rw [mul_comm]
  simpa only [neg_neg] using geom_linear (-a)

lemma coeff_geom_pow (a : A) (m h : ℕ) :
    coeff h (geom a ^ m) = a ^ h * (Nat.multichoose m h : A) := by
  cases m with
  | zero =>
    cases h <;> simp
  | succ m =>
    rw [geom, ← map_pow, coeff_rescale, mk_one_pow_eq_mk_choose_add, coeff_mk,
      Nat.multichoose_eq, show m.succ + h - 1 = m + h by omega,
      Nat.choose_symm_add]

lemma coeff_binom (u v : A) (m d : ℕ) :
    coeff d ((C u * X + C v) ^ m) = u ^ d * v ^ (m - d) * (m.choose d : A) := by
  rw [add_pow, map_sum]
  simp only [mul_pow, ← map_pow, coeff_mul_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  by_cases hd : d ≤ m
  · rw [sum_eq_single_of_mem d (mem_range.mpr (by omega))]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < d), Nat.cast_zero, mul_zero]
    apply sum_eq_zero
    intro i hi
    have : d ≠ i := by have := mem_range.mp hi; omega
    simp [this]

lemma coeff_linear_pow (a : A) (m d : ℕ) :
    coeff d (linear a ^ m) = a ^ d * (m.choose d : A) := by
  simpa only [linear, map_one, add_comm (C a * X), one_pow, mul_one] using
    coeff_binom a 1 m d

/- Occupancies in degree zero and degree one are the first and second
coordinates of a point on the antidiagonal. -/
def wedgeCount (m t d : ℕ) (z : A) : A :=
  ∑ u ∈ antidiagonal d,
    ((m - t).choose u.1 : A) *
      (if t = 0 then (-z) ^ u.2 else z ^ u.2 * ((t - 1).choose u.2 : A))

def symCount (m t k : ℕ) (z : A) : A :=
  ∑ u ∈ antidiagonal k,
    (Nat.multichoose (m - t) u.1 : A) *
      (if t = 0 then (-z) ^ u.2 * (Nat.choose 1 u.2 : A)
       else z ^ u.2 * (Nat.multichoose (t - 1) u.2 : A))

def wedgeSeries (m t : ℕ) (z : A) : PowerSeries A :=
  linear 1 ^ (m - t) * (if t = 0 then geom (-z) else linear z ^ (t - 1))

def symSeries (m t : ℕ) (z : A) : PowerSeries A :=
  geom 1 ^ (m - t) * (if t = 0 then linear (-z) else geom z ^ (t - 1))

lemma wedge_coeff (m t d : ℕ) (z : A) :
    coeff d (wedgeSeries m t z) = wedgeCount m t d z := by
  rw [wedgeSeries, wedgeCount, coeff_mul]
  apply sum_congr rfl
  intro u _
  split <;> simp only [coeff_linear_pow, one_pow, one_mul]
  have hh := coeff_geom_pow (-z) 1 u.2
  simpa using congrArg (fun a => ((m - t).choose u.1 : A) * a) hh

lemma sym_coeff (m t k : ℕ) (z : A) :
    coeff k (symSeries m t z) = symCount m t k z := by
  rw [symSeries, symCount, coeff_mul]
  apply sum_congr rfl
  intro u _
  split <;> simp only [coeff_geom_pow, one_pow, one_mul]
  rw [← coeff_linear_pow, pow_one]

def pairSeries (f g : PowerSeries A) : PowerSeries (PowerSeries A) :=
  PowerSeries.map C f * C g

lemma pair_coeff (f g : PowerSeries A) (d k : ℕ) :
    coeff k (coeff d (pairSeries f g)) = coeff d f * coeff k g := by
  rw [pairSeries, coeff_mul_C, coeff_map, coeff_C_mul]

lemma pair_mul (f g f₁ g₁ : PowerSeries A) :
    pairSeries f g * pairSeries f₁ g₁ = pairSeries (f * f₁) (g * g₁) := by
  simp only [pairSeries, map_mul]
  ring

lemma pair_pow (f g : PowerSeries A) (n : ℕ) :
    pairSeries f g ^ n = pairSeries (f ^ n) (g ^ n) := by
  simp only [pairSeries, mul_pow, map_pow]

def slot (z : A) : PowerSeries (PowerSeries A) :=
  pairSeries (linear z) (geom z)

lemma slot_mul_layer (m t : ℕ) (z : A) :
    slot z * pairSeries (wedgeSeries m t z) (symSeries m t z) =
      slot z ^ t * slot (1 : A) ^ (m - t) := by
  rw [slot, slot, pair_pow, pair_pow, pair_mul, pair_mul, wedgeSeries, symSeries]
  cases t with
  | zero =>
    simp only [ite_true, pow_zero, one_mul]
    rw [mul_left_comm, linear_geom, mul_one, mul_left_comm (geom z), geom_linear,
      mul_one]
  | succ t =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, pow_succ]
    congr 1 <;> ring

/- The exponent in the homological variable is t when t is positive,
and is the number of odd factors when t is zero. -/
def homDegree (t a e : ℕ) : ℕ := if t = 0 then a + e else t

def wedgeMultiplicity (m t i a : ℕ) : ℕ :=
  (m - t).choose i * (if t = 0 then 1 else (t - 1).choose a)

def symMultiplicity (m t j e : ℕ) : ℕ :=
  Nat.multichoose (m - t) j *
    (if t = 0 then Nat.choose 1 e else Nat.multichoose (t - 1) e)

def generatorCount (m d k : ℕ) (w z : A) : A :=
  ∑ t ∈ range (m + 1), ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal k,
    ((m.choose t * wedgeMultiplicity m t u.1 u.2 *
        symMultiplicity m t v.1 v.2 : ℕ) : A) *
      w ^ homDegree t u.2 v.2 * z ^ (u.2 + v.2)

lemma generator_signed (m d k : ℕ) (z : A) :
    generatorCount m d k (-1) z =
      ∑ t ∈ range (m + 1), (-1 : A) ^ t * m.choose t *
        (wedgeCount m t d z * symCount m t k z) := by
  unfold generatorCount wedgeCount symCount
  apply sum_congr rfl
  intro t _
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  unfold wedgeMultiplicity symMultiplicity homDegree
  by_cases ht : t = 0
  · subst t
    have hn (i : ℕ) : (-z) ^ i = (-1 : A) ^ i * z ^ i := by
      rw [← mul_pow, neg_one_mul]
    simp only [ite_true, Nat.cast_mul, Nat.cast_one, pow_add, hn, pow_zero]
    ring
  · simp only [ht, ite_false, Nat.cast_mul, pow_add]
    ring

end Fruit.Rank
end
end

/- RankSeries -/
section
open PowerSeries Finset
noncomputable section
namespace Fruit.Rank

variable {A : Type*} [CommRing A]

def alternating (m : ℕ) (z : A) : PowerSeries (PowerSeries A) :=
  ∑ t ∈ range (m + 1), (-1 : PowerSeries (PowerSeries A)) ^ t * m.choose t *
    pairSeries (wedgeSeries m t z) (symSeries m t z)

lemma alternating_coeff (m d k : ℕ) (z : A) :
    coeff k (coeff d (alternating m z)) = generatorCount m d k (-1) z := by
  rw [alternating, generator_signed, map_sum, map_sum]
  apply sum_congr rfl
  intro t _
  rw [← wedge_coeff, ← sym_coeff, ← pair_coeff]
  have hc : (-1 : PowerSeries (PowerSeries A)) ^ t * m.choose t =
      C (C ((-1 : A) ^ t * (m.choose t : A))) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hc, coeff_C_mul, coeff_C_mul]

lemma alternating_mul (m : ℕ) (z : A) :
    slot z * alternating m z = (slot (1 : A) - slot z) ^ m := by
  rw [alternating, mul_sum, sub_eq_add_neg, add_comm (slot (1 : A)), add_pow]
  apply sum_congr rfl
  intro t _
  rw [mul_left_comm, slot_mul_layer, show -slot z = (-1) * slot z by ring, mul_pow]
  ring

lemma slot_eq (z : A) :
    slot z = linear (C z) * C (geom z) := by
  simp only [slot, pairSeries, linear, map_add, map_mul, map_one, map_C, map_X]

private lemma fraction_sub (x y z u v : A)
    (hu : u * (1 - y) = 1) (hv : v * (1 - z * y) = 1) :
    (1 + x) * u - (1 + z * x) * v = (x + y) * ((1 - z) * u * v) := by
  linear_combination (1 + z * x) * v * hu - (1 + x) * u * hv

lemma slot_sub (z : A) :
    slot (1 : A) - slot z =
      (X + C X) * C (C (1 - z) * geom 1 * geom z) := by
  rw [slot_eq, slot_eq, linear, linear]
  simp only [map_one, one_mul, map_sub, map_mul]
  apply fraction_sub
  · have h := congrArg (C (R := PowerSeries A)) (geom_cancel (1 : A))
    simpa only [map_mul, map_sub, map_one, one_mul] using h
  · have h := congrArg (C (R := PowerSeries A)) (geom_cancel z)
    simpa only [map_mul, map_sub, map_one] using h

def series (m : ℕ) (z w : A) : PowerSeries (PowerSeries A) :=
  alternating m z * C (C (w ^ m))

lemma series_coeff (m d k : ℕ) (z w : A) :
    coeff k (coeff d (series m z w)) = generatorCount m d k (-1) z * w ^ m := by
  rw [series, coeff_mul_C, coeff_mul_C, alternating_coeff]

lemma slot_series (m : ℕ) (z w : A) (hw : w * (1 - z) = 1) :
    slot z * series m z w = ((X + C X) * C (geom 1 * geom z)) ^ m := by
  rw [series, ← mul_assoc, alternating_mul, slot_sub, map_pow, map_pow, ← mul_pow]
  congr 1
  rw [mul_assoc, ← map_mul, show C (1-z) * geom 1 * geom z * C w =
      C (w * (1-z)) * (geom 1 * geom z) by rw [map_mul]; ring, hw, map_one, one_mul]

lemma series_cancel {m : ℕ} (hm : 1 ≤ m) (z w : A) (hw : w * (1 - z) = 1) :
    linear (C z) * series m z w =
      (X + C X) ^ m * C (geom 1 ^ m * geom z ^ (m - 1)) := by
  have h := slot_series m z w hw
  rw [slot_eq, mul_right_comm, mul_pow, ← map_pow, mul_pow] at h
  have hi := congrArg (C (R := PowerSeries A)) (geom_cancel z)
  rw [map_mul, map_one] at hi
  calc
    _ = linear (C z) * series m z w * C (geom z) * C (1 - C z * X) := by
      rw [mul_assoc, hi, mul_one]
    _ = _ := by
      rw [h, mul_assoc, ← map_mul, mul_assoc (geom 1 ^ m),
        show geom z ^ m * (1 - C z * X) = geom z ^ (m - 1) by
          conv_lhs => lhs; rw [← Nat.sub_add_cancel hm, pow_succ]
          rw [mul_assoc, geom_cancel, mul_one]]

lemma lead_coeff (m d k : ℕ) (f : PowerSeries A) :
    coeff k (coeff d ((X + C X) ^ m * C f)) =
      (m.choose d : A) * (if m - d ≤ k then coeff (k - (m - d)) f else 0) := by
  have hc := coeff_binom (1 : PowerSeries A) X m d
  rw [map_one, one_mul, one_pow, one_mul] at hc
  rw [coeff_mul_C, hc, mul_comm (X ^ (m - d)), mul_assoc, coeff_natCast_mul,
    coeff_X_pow_mul']

def hilbert (m d k : ℕ) : PowerSeries ℤ :=
  generatorCount m d k (-1) X * geom 1 ^ m

def diagonal (m s : ℕ) : PowerSeries ℤ :=
  coeff s (geom (1 : PowerSeries ℤ) ^ m * geom X ^ (m - 1))

lemma coeff_hilbert (m d k : ℕ) :
    coeff k (coeff d (series m (X : PowerSeries ℤ) (geom 1))) = hilbert m d k := by
  rw [series_coeff, hilbert]

def slice (m d k : ℕ) : PowerSeries ℤ :=
  if m - d ≤ k then diagonal m (k - (m - d)) else 0

lemma hilbert_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    hilbert m 0 k = slice m 0 k := by
  have h := series_cancel hm (X : PowerSeries ℤ) (geom 1)
    (by simpa only [map_one, one_mul] using geom_cancel (1 : ℤ))
  apply_fun (fun f => coeff k (coeff 0 f)) at h
  rw [lead_coeff, linear, add_mul, one_mul, mul_assoc,
    map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero, coeff_hilbert,
    Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  exact h

lemma hilbert_step {m : ℕ} (hm : 1 ≤ m) (d k : ℕ) :
    hilbert m (d+1) k + X * hilbert m d k =
      (m.choose (d+1) : PowerSeries ℤ) * slice m (d+1) k := by
  have h := series_cancel hm (X : PowerSeries ℤ) (geom 1)
    (by simpa only [map_one, one_mul] using geom_cancel (1 : ℤ))
  apply_fun (fun f => coeff k (coeff (d+1) f)) at h
  rw [lead_coeff, linear, add_mul, one_mul, mul_assoc, map_add,
    coeff_C_mul, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_hilbert,
    coeff_hilbert] at h
  exact h

lemma diagonal_sum (m s : ℕ) :
    diagonal m s =
      ∑ i ∈ range (s + 1), (Nat.multichoose m (s-i) : PowerSeries ℤ) *
        (Nat.multichoose (m-1) i : PowerSeries ℤ) * X ^ i := by
  rw [diagonal, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  rw [coeff_geom_pow, coeff_geom_pow, one_pow]
  ring

lemma diagonal_coeff (m s h : ℕ) :
    coeff h (diagonal m s) =
      if h ≤ s then (Nat.multichoose m (s-h) : ℤ) * Nat.multichoose (m-1) h else 0 := by
  rw [diagonal_sum, map_sum]
  simp only [mul_assoc, coeff_natCast_mul, coeff_X_pow]
  by_cases hh : h ≤ s
  · rw [sum_eq_single_of_mem h (mem_range.mpr (by omega))]
    · simp [hh]
    · intro i _ hi
      simp [Ne.symm hi]
  · rw [ite_eq_right hh]
    apply sum_eq_zero
    intro i hi
    have : h ≠ i := by have := mem_range.mp hi; omega
    simp [this]

def shell (b d h : ℕ) : ℕ :=
  ∑ j ∈ range (d+1), (b-j).choose (d-j) * Nat.multichoose (b-j) h

lemma shell_zero (b h : ℕ) : shell b 0 h = Nat.multichoose b h := by
  simp [shell]

lemma shell_step (b d h : ℕ) :
    shell (b+1) (d+1) h =
      (b+1).choose (d+1) * Nat.multichoose (b+1) h + shell b d h := by
  unfold shell
  rw [sum_range_succ', add_comm]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

lemma shell_bottom {b d : ℕ} (hd : d ≤ b) :
    shell b d 0 = (b+1).choose d := by
  induction d generalizing b with
  | zero => simp [shell_zero]
  | succ d ih =>
    obtain _ | b := b
    · omega
    rw [shell_step, ih (by omega : d ≤ b), Nat.multichoose_zero_right, mul_one,
      Nat.choose_succ_succ' (b+1), add_comm]

lemma shell_pascal {b d : ℕ} (hd : d+1 ≤ b) (h : ℕ) :
    shell b (d+1) (h+1) + shell b d h =
      (b+1).choose (d+1) * Nat.multichoose b (h+1) := by
  induction d generalizing b with
  | zero =>
    obtain _ | b := b
    · omega
    rw [shell_step, shell_zero, shell_zero, Nat.choose_succ_succ' (b+1),
      Nat.choose_zero_right, add_mul, one_mul, add_assoc,
      ← Nat.multichoose_succ_succ, add_comm]
  | succ d ih =>
    obtain _ | b := b
    · omega
    rw [shell_step, shell_step b d h, Nat.choose_succ_succ' (b+1), add_mul]
    have hi := ih (by omega : d+1 ≤ b)
    have he : shell b (d+1) (h+1) + shell b d h +
        (b+1).choose (d+1) * Nat.multichoose (b+1) h =
        (b+1).choose (d+1) * Nat.multichoose (b+1) (h+1) := by
      rw [hi, ← mul_add, Nat.multichoose_succ_succ b h]
    omega

lemma slice_coeff {m d : ℕ} (hd : d ≤ m) (k h : ℕ) :
    coeff h (slice m d k) =
      if m+h ≤ d+k then
        (Nat.multichoose m (d+k-m-h) : ℤ) * Nat.multichoose (m-1) h else 0 := by
  unfold slice
  split
  · rw [diagonal_coeff, show k - (m - d) = d+k-m by omega]
    split_ifs <;> first | rfl | omega
  · rw [map_zero, ite_eq_right (by omega : ¬ m+h ≤ d+k)]

def multiplicity (m d k h : ℕ) : ℕ :=
  if m+h ≤ d+k then Nat.multichoose m (d+k-m-h) * shell (m-1) d h else 0

theorem hilbert_coeff {m d : ℕ} (hm : 2 ≤ m) (hd : d < m-1) (k h : ℕ) :
    coeff h (hilbert m d k) = (multiplicity m d k h : ℤ) := by
  induction d generalizing h with
  | zero =>
    rw [hilbert_zero (by omega), slice_coeff (by omega), multiplicity, shell_zero]
    split <;> simp only [Nat.cast_mul, Nat.cast_zero]
  | succ d ih =>
    have he := congrArg (coeff h) (hilbert_step (by omega : 1 ≤ m) d k)
    rw [map_add, coeff_natCast_mul, slice_coeff (by omega)] at he
    cases h with
    | zero =>
      rw [coeff_zero_X_mul, add_zero] at he
      rw [he, multiplicity, shell_bottom (by omega),
        show m-1+1=m by omega, Nat.multichoose_zero_right]
      split <;> simp only [Nat.cast_mul, Nat.cast_one, Nat.cast_zero] <;> ring
    | succ h =>
      rw [coeff_succ_X_mul, ih (by omega), multiplicity] at he
      rw [← eq_sub_iff_add_eq] at he
      rw [he, multiplicity, sub_eq_iff_eq_add]
      have hs := shell_pascal (by omega : d+1 ≤ m-1) h
      rw [show m-1+1=m by omega] at hs
      rw [show d.succ+k-m-h.succ = d+k-m-h by omega]
      by_cases hx : m+h ≤ d+k
      · have hy : m+h.succ ≤ d.succ+k := by omega
        simp only [ite_eq_left hx, ite_eq_left hy]
        rw [← Nat.cast_add, ← mul_add, hs]
        push_cast
        ring
      · have hy : ¬m+h.succ ≤ d.succ+k := by omega
        simp [hx, hy]

def euler (r m d h : ℕ) : ℤ := coeff h (hilbert m d (r-d))

theorem euler_exact {m r d : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (h : ℕ) :
    euler r m d h =
      if h ≤ r-m then
        (((r-h-1).choose (m-1) * shell (m-1) d h : ℕ) : ℤ) else 0 := by
  rw [euler, hilbert_coeff hm hd, multiplicity, Nat.add_sub_of_le (by omega : d ≤ r)]
  by_cases hh : h ≤ r-m
  · rw [ite_eq_left hh, ite_eq_left (by omega : m+h ≤ r), Nat.multichoose_eq,
      show m+(r-m-h)-1 = r-h-1 by omega,
      Nat.choose_symm_of_eq_add (show r-h-1 = r-m-h + (m-1) by omega)]
  · rw [ite_eq_right hh, ite_eq_right (by omega : ¬m+h ≤ r), Nat.cast_zero]

theorem euler_nonneg {m d : ℕ} (hm : 2 ≤ m) (hd : d < m-1) (r h : ℕ) :
    0 ≤ euler r m d h := by
  rw [euler, hilbert_coeff hm hd]
  exact Int.natCast_nonneg _

theorem euler_pos_iff {m r d : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1)
    (h : ℕ) : 0 < euler r m d h ↔ h ≤ r-m := by
  rw [euler_exact hm hr hd]
  split
  next hh =>
    refine iff_of_true ?_ hh
    rw [Nat.cast_pos]
    refine Nat.mul_pos (Nat.choose_pos (by omega)) ?_
    unfold shell
    apply sum_pos'
    · exact fun i _ => Nat.zero_le _
    · refine ⟨0, mem_range.mpr (by omega), Nat.mul_pos (Nat.choose_pos (by omega)) ?_⟩
      rw [Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
  next hh => simp [hh]

/- Unpack coefficients with one common polynomial ring. -/
def cell (m h t : ℕ) (u v : ℕ × ℕ) : ℕ :=
  if u.2 + v.2 ≤ h then
    m.choose t * wedgeMultiplicity m t u.1 u.2 * symMultiplicity m t v.1 v.2 *
      Nat.multichoose m (h - (u.2 + v.2))
  else 0

def chainRank (r m d h i : ℕ) : ℕ :=
  ∑ t ∈ range (m+1), ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal (r-d),
    if homDegree t u.2 v.2 = i then cell m h t u v else 0

lemma euler_cells (r m d h : ℕ) :
    euler r m d h =
      ∑ t ∈ range (m+1), ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal (r-d),
        (-1 : ℤ) ^ homDegree t u.2 v.2 * cell m h t u v := by
  rw [euler, hilbert, generatorCount, sum_mul, map_sum]
  apply sum_congr rfl
  intro t _
  rw [sum_mul, map_sum]
  apply sum_congr rfl
  intro u _
  rw [sum_mul, map_sum]
  apply sum_congr rfl
  intro v _
  let n := homDegree t u.2 v.2
  have hs : (-1 : PowerSeries ℤ) ^ n = C ((-1 : ℤ) ^ n) := by
    rw [map_pow, map_neg, map_one]
  rw [hs, mul_assoc, mul_assoc, coeff_natCast_mul, coeff_C_mul, coeff_X_pow_mul',
    coeff_geom_pow, one_pow, cell]
  split <;> simp only [Nat.cast_mul, Nat.cast_zero, one_mul, mul_zero, n]
  ring

lemma hom_le {m d t : ℕ} (hd : d < m-1)
    (ht : t ∈ range (m+1)) (u v : ℕ × ℕ) (h : ℕ) (hc : cell m h t u v ≠ 0)
    (hu : u ∈ antidiagonal d) : homDegree t u.2 v.2 ≤ m := by
  unfold homDegree
  split
  next ht0 =>
    subst t
    have hv : v.2 ≤ 1 := by
      by_contra! hv
      simp [cell, symMultiplicity, Nat.choose_eq_zero_of_lt hv] at hc
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
    omega
  next =>
    rw [mem_range] at ht
    omega

theorem euler_chain {m r d : ℕ} (hd : d < m-1) (h : ℕ) :
    euler r m d h = ∑ i ∈ range (m+1), (-1 : ℤ)^i * chainRank r m d h i := by
  rw [euler_cells]
  simp only [chainRank, Nat.cast_sum, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hc : cell m h t u v = 0
  · simp [hc]
  have hi := hom_le hd ht u v h hc hu
  rw [sum_eq_single_of_mem (homDegree t u.2 v.2) (mem_range.mpr (by omega))]
  · simp
  · intro i _ hne
    simp [Ne.symm hne]

end Fruit.Rank
end
end

/- RankTotals -/
section
open Finset PowerSeries
noncomputable section
namespace Fruit.Rank

/- Truncate above the support before summing. There is no evaluation of
an unrestricted formal power series at one. -/
def mass (m d k L : ℕ) : ℤ := ∑ h ∈ range (L+1), coeff h (hilbert m d k)

lemma diagonal_mass {m s L : ℕ} (hs : s ≤ L) :
    (∑ h ∈ range (L+1), coeff h (diagonal m s)) =
      (Nat.multichoose (m-1+m) s : ℤ) := by
  have hsub : range (s+1) ⊆ range (L+1) := range_mono (by omega)
  rw [← sum_subset hsub (f := fun h => coeff h (diagonal m s)) (by
    intro i _ hi
    rw [mem_range] at hi
    rw [diagonal_coeff, ite_eq_right (by omega : ¬ i ≤ s)])]
  have e := coeff_geom_pow (1 : ℤ) (m-1+m) s
  rw [one_pow, one_mul, pow_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  rw [← e]
  apply sum_congr rfl
  intro h hh
  rw [mem_range] at hh
  rw [diagonal_coeff, ite_eq_left (by omega), coeff_geom_pow, coeff_geom_pow,
    one_pow, one_pow, one_mul, one_mul, mul_comm]

lemma slice_mass {m d k L : ℕ} (hm : 2 ≤ m) (hd : d ≤ m) (hl : d+k ≤ m+L) :
    (∑ h ∈ range (L+1), coeff h (slice m d k)) =
      ((k+d+m-2).choose (2*m-2) : ℤ) := by
  unfold slice
  split
  next h =>
    rw [diagonal_mass (by omega), Nat.multichoose_eq,
      show m-1+m+(k-(m-d))-1 = k+d+m-2 by omega,
      Nat.choose_symm_of_eq_add (show k+d+m-2 = k-(m-d)+(2*m-2) by omega)]
  next h =>
    rw [Nat.choose_eq_zero_of_lt (by omega : k+d+m-2 < 2*m-2)]
    simp

lemma mass_zero {m k L : ℕ} (hm : 2 ≤ m) (hl : k ≤ m+L) :
    mass m 0 k L = ((k+m-2).choose (2*m-2) : ℤ) := by
  unfold mass
  rw [hilbert_zero (by omega), slice_mass hm (by omega) (by omega), Nat.add_zero]

lemma mass_step {m d k L : ℕ} (hm : 2 ≤ m) (hd : d+1 < m-1)
    (hl : d+1+k ≤ m+L) :
    mass m (d+1) k L + mass m d k L =
      (m.choose (d+1) : ℤ) * (k+(d+1)+m-2).choose (2*m-2) := by
  have top : coeff L (hilbert m d k) = 0 := by
    rw [hilbert_coeff hm (by omega), multiplicity, ite_eq_right (by omega : ¬m+L ≤ d+k),
      Nat.cast_zero]
  have hs : (∑ h ∈ range (L+1), coeff h (X * hilbert m d k)) = mass m d k L := by
    unfold mass
    conv_lhs => rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp only [coeff_succ_X_mul, coeff_zero_X_mul, top]
  rw [← hs, mass, ← sum_add_distrib, ← slice_mass hm (by omega : d+1 ≤ m) hl, mul_sum]
  apply sum_congr rfl
  intro h _
  rw [← map_add, hilbert_step (by omega), coeff_natCast_mul]

lemma mass_exact {m d k L : ℕ} (hm : 2 ≤ m) (hd : d < m-1)
    (hl : d+k ≤ m+L) :
    mass m d k L =
      ∑ j ∈ range (d+1), (-1 : ℤ)^(d-j) * m.choose j *
        (k+j+m-2).choose (2*m-2) := by
  induction d with
  | zero =>
    rw [mass_zero hm (by omega)]
    simp
  | succ d ih =>
    have e := mass_step hm hd hl
    rw [← eq_sub_iff_add_eq] at e
    rw [e, ih (by omega) (by omega), sum_range_succ (n := d+1)]
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show d+1-j = d-j+1 by omega, pow_succ]
    ring

theorem euler_total {r m d L : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1)
    (hl : r-m ≤ L) :
    (∑ h ∈ range (L+1), euler r m d h) =
      ∑ j ∈ range (d+1), (-1 : ℤ)^(d-j) * m.choose j *
        (r-d+j+m-2).choose (2*m-2) := by
  exact mass_exact hm hd (by omega : d+(r-d) ≤ m+L)

theorem total_firstConstant {r m d : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) :
    ((∑ h ∈ range (r-m+1), euler r m d h : ℤ) : ℝ) = Fruit.firstConstant r m d := by
  rw [euler_total hm hr hd le_rfl, Fruit.firstConstant, ite_eq_right hd.ne, sub_zero]

lemma mass_nonneg {m d : ℕ} (hm : 2 ≤ m) (hd : d < m-1) (k L : ℕ) :
    0 ≤ mass m d k L := by
  unfold mass
  apply sum_nonneg
  intro h _
  rw [hilbert_coeff hm hd]
  exact Int.natCast_nonneg _

lemma mass_binomial {m d k L : ℕ} (hm : 2 ≤ m) (hd : d < m-1) (hl : d+k ≤ m+L) :
    mass m d k L ≤ (m.choose d : ℤ) * (k+d+m-2).choose (2*m-2) := by
  cases d with
  | zero =>
    rw [mass_zero hm (by omega), Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero]
  | succ d =>
    rw [← mass_step hm hd hl]
    exact le_add_of_nonneg_right (mass_nonneg hm (by omega) _ _)

theorem euler_abs_sum_le {r m d : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1)
    (N : ℕ) :
    (∑ h ∈ range N, (euler r m d h).natAbs) ≤
      m.choose d * (r+m-2).choose (2*m-2) := by
  have hh : (∑ h ∈ range (r+N+1), (euler r m d h).natAbs) ≤
      m.choose d * (r+m-2).choose (2*m-2) := by
    have he := mass_binomial hm hd (by omega : d+(r-d) ≤ m+(r+N))
    rw [Nat.sub_add_cancel (by omega : d ≤ r)] at he
    have hc : ((∑ h ∈ range (r+N+1), (euler r m d h).natAbs : ℕ) : ℤ) =
        mass m d (r-d) (r+N) := by
      rw [Nat.cast_sum, mass]
      apply sum_congr rfl
      intro h _
      rw [Int.natCast_natAbs, abs_of_nonneg (euler_nonneg hm hd _ _), euler]
    rw [← hc] at he
    exact_mod_cast he
  exact le_trans (sum_le_sum_of_subset (range_mono (by omega : N ≤ r+N+1))) hh

theorem euler_weight {r m d : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (N : ℕ) :
    (∑ h ∈ range N, (euler r m d h).natAbs) ≤ Fruit.weight r m d := by
  apply (euler_abs_sum_le hm hr hd N).trans
  unfold Fruit.weight
  omega

end Fruit.Rank
end
end

/- RankOrdered -/
section
open PowerSeries Finset
noncomputable section
namespace Fruit.Rank

variable {A : Type*} [CommRing A]

/- The two offsets use the same b columns. Offset zero keeps the layer
at t and offset one uses the row at t+1, with the column sign removed. -/
def layer (m t : ℕ) (z : A) : PowerSeries (PowerSeries A) :=
  pairSeries (wedgeSeries m t z) (symSeries m t z)

def deletedNumerator (b a : ℕ) (z : A) : PowerSeries (PowerSeries A) :=
  ∑ t ∈ range (b+1), (-1 : PowerSeries (PowerSeries A)) ^ t * b.choose t *
    layer (b+1) (t+a) z

def deletedSeries (b a : ℕ) (z w : A) : PowerSeries (PowerSeries A) :=
  deletedNumerator b a z * C (C (w ^ (b+1)))

lemma deleted_diff (b : ℕ) (z w : A) :
    deletedSeries b 0 z w - deletedSeries b 1 z w = series (b+1) z w := by
  let f := fun t (_ : ℕ) => (-1 : PowerSeries (PowerSeries A)) ^ t * layer (b+1) t z
  have he := Finset.sum_choose_succ_mul f b
  have hu : alternating (b+1) z =
      ∑ t ∈ range (b+2), ((b+1).choose t : PowerSeries (PowerSeries A)) * f t (b+1-t) := by
    apply sum_congr rfl
    intro t _
    simp only [f, layer]
    ring
  rw [deletedSeries, deletedSeries, series, ← sub_mul, hu, he, sub_eq_add_neg]
  congr 1
  apply congrArg₂ (· + ·)
  · unfold deletedNumerator
    apply sum_congr rfl
    intro t _
    simp only [Nat.add_zero, f]
    ring
  · unfold deletedNumerator
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    simp only [f, pow_succ]
    ring

lemma layer_succ (b t : ℕ) (z : A) :
    layer (b+1) (t+1) z = slot z ^ t * slot (1 : A) ^ (b-t) := by
  rw [layer, wedgeSeries, symSeries, slot, slot, pair_pow, pair_pow, pair_mul]
  simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  rw [mul_comm (linear 1 ^ _), mul_comm (geom 1 ^ _)]

lemma deleted_right_num (b : ℕ) (z : A) :
    deletedNumerator b 1 z = (slot (1 : A) - slot z) ^ b := by
  rw [deletedNumerator, sub_eq_add_neg, add_comm (slot (1 : A)), add_pow]
  apply sum_congr rfl
  intro t _
  rw [layer_succ, show -slot z = (-1) * slot z by ring, mul_pow]
  ring

lemma deleted_right_series (b : ℕ) (z w : A) (hw : w * (1 - z) = 1) :
    deletedSeries b 1 z w =
      (X + C X) ^ b * C ((geom 1 ^ b * geom z ^ b) * C w) := by
  have e := slot_series b z w hw
  rw [series, ← mul_assoc, alternating_mul, mul_pow, ← map_pow, mul_pow] at e
  rw [deletedSeries, deleted_right_num, pow_succ, map_mul, map_mul, ← mul_assoc, e,
    mul_assoc, ← map_mul]

def cutHilbert (b a d k : ℕ) : PowerSeries ℤ :=
  coeff k (coeff d (deletedSeries b a (X : PowerSeries ℤ) (geom 1)))

lemma cutHilbert_expand (b a d k : ℕ) :
    cutHilbert b a d k =
      (∑ t ∈ range (b+1), (-1 : PowerSeries ℤ)^t * (b.choose t : PowerSeries ℤ) *
        (wedgeCount (b+1) (t+a) d (X : PowerSeries ℤ) *
          symCount (b+1) (t+a) k (X : PowerSeries ℤ))) *
        geom 1 ^ (b+1) := by
  rw [cutHilbert, deletedSeries, coeff_mul_C, coeff_mul_C, deletedNumerator,
    map_sum, map_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [layer, ← wedge_coeff, ← sym_coeff, ← pair_coeff]
  have hc : (-1 : PowerSeries (PowerSeries (PowerSeries ℤ))) ^ t * b.choose t =
      C (C ((-1 : PowerSeries ℤ) ^ t * (b.choose t : PowerSeries ℤ))) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hc, coeff_C_mul, coeff_C_mul]

lemma cutHilbert_sub (b d k : ℕ) :
    cutHilbert b 0 d k - cutHilbert b 1 d k = hilbert (b+1) d k := by
  rw [cutHilbert, cutHilbert, ← map_sub, ← map_sub, deleted_diff, coeff_hilbert]

def convolution (b H i : ℕ) : ℕ :=
  Nat.multichoose b (H-i) * Nat.multichoose b i

def columnBound (r b d : ℕ) : ℕ :=
  b.choose d * Nat.multichoose (b+b) (r-b)

def orderedEuler (r b d a h : ℕ) : ℤ :=
  coeff h (cutHilbert b a d (r-d))

lemma orderedEuler_sub (r b d h : ℕ) :
    orderedEuler r b d 0 h - orderedEuler r b d 1 h = euler r (b+1) d h := by
  rw [orderedEuler, orderedEuler, ← map_sub, cutHilbert_sub, euler]

lemma sum_convolution (b H : ℕ) :
    (∑ i ∈ range (H+1), convolution b H i) = Nat.multichoose (b+b) H := by
  have e := coeff_geom_pow (1 : ℤ) (b+b) H
  rw [one_pow, one_mul, pow_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum, ← e]
  apply sum_congr rfl
  intro i _
  rw [convolution, Nat.cast_mul, coeff_geom_pow, coeff_geom_pow, one_pow, one_pow,
    one_mul, one_mul, mul_comm]

lemma cutHilbert_right {r b d : ℕ} (hr : b ≤ r) (hd : d ≤ b) :
    cutHilbert b 1 d (r-d) =
      (b.choose d : PowerSeries ℤ) *
        ((∑ i ∈ range (r-b+1), (convolution b (r-b) i : PowerSeries ℤ) * X ^ i) *
          geom 1) := by
  rw [cutHilbert, deleted_right_series _ _ _
    (by simpa only [map_one, one_mul] using geom_cancel (1 : ℤ)),
    lead_coeff, ite_eq_left (by omega), coeff_mul_C, show r-d-(b-d) = r-b by omega]
  congr 2
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  rw [coeff_geom_pow, coeff_geom_pow, convolution, Nat.cast_mul, one_pow]
  ring

lemma coeff_cumulative (a : ℕ → ℕ) (H h : ℕ) :
    coeff h ((∑ i ∈ range (H+1), (a i : PowerSeries ℤ) * X ^ i) * geom 1) =
      ((∑ i ∈ range (min H h + 1), a i : ℕ) : ℤ) := by
  rw [sum_mul, map_sum, Nat.cast_sum]
  have hsub : range (min H h + 1) ⊆ range (H+1) := range_mono (by omega)
  rw [← sum_subset hsub (f := fun i => coeff h ((a i : PowerSeries ℤ) * X^i * geom 1))
    (by
      intro i hi hn
      rw [mem_range] at hi hn
      rw [mul_assoc, coeff_natCast_mul, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero])]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [mul_assoc, coeff_natCast_mul, coeff_X_pow_mul', ite_eq_left (by omega)]
  have hg := coeff_geom_pow (1 : ℤ) 1 (h-i)
  rw [pow_one, one_pow, Nat.multichoose_one, Nat.cast_one, mul_one] at hg
  rw [hg, mul_one]

theorem right_exact {r b d : ℕ} (hr : b ≤ r) (hd : d ≤ b) (h : ℕ) :
    orderedEuler r b d 1 h =
      ((b.choose d * ∑ i ∈ range (min (r-b) h + 1), convolution b (r-b) i : ℕ) : ℤ) := by
  rw [orderedEuler, cutHilbert_right hr hd, coeff_natCast_mul, coeff_cumulative,
    Nat.cast_mul]

lemma shell_le {b d : ℕ} (hd : d < b) (h : ℕ) :
    shell b d h ≤ b.choose d * Nat.multichoose b (h+1) := by
  induction d generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [shell_zero, Nat.choose_zero_right, one_mul, Nat.multichoose_succ_succ]
      omega
  | succ d ih =>
    obtain _ | b := b
    · omega
    rw [shell_step, Nat.multichoose_succ_succ b h, mul_add]
    have hbd : b.choose d ≤ (b+1).choose (d+1) := by
      rw [Nat.choose_succ_succ']
      omega
    have hle := (ih (by omega : d < b)).trans (Nat.mul_le_mul_right
      (Nat.multichoose b (h+1)) hbd)
    omega

lemma multi_mono {b : ℕ} (hb : 0 < b) : Monotone (Nat.multichoose b) := by
  obtain _ | b := b
  · omega
  apply monotone_nat_of_le_succ
  intro i
  rw [Nat.multichoose_succ_succ]
  omega

lemma convolution_tail {b H h : ℕ} (hb : 0 < b) (hh : h < H) :
    (H-h-1+b).choose b * Nat.multichoose b (h+1) ≤
      ∑ i ∈ range (H-h), convolution b H (h+1+i) := by
  rw [← Nat.sum_range_multichoose, show H-h-1+1 = H-h by omega,
    ← sum_range_reflect (Nat.multichoose b), sum_mul]
  apply sum_le_sum
  intro i _
  rw [convolution, show H-(h+1+i) = H-h-1-i by omega]
  exact Nat.mul_le_mul_left _ (multi_mono hb (by omega))

theorem right_bounds {r b d : ℕ} (hr : b ≤ r) (hd : d ≤ b) (h : ℕ) :
    0 ≤ orderedEuler r b d 1 h ∧
    orderedEuler r b d 1 h ≤ (columnBound r b d : ℤ) := by
  rw [right_exact hr hd]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  apply Int.ofNat_le.mpr
  rw [columnBound, ← sum_convolution]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono (by omega)))

theorem left_bounds {r b d : ℕ} (hr : b < r) (hd : d < b) (h : ℕ) :
    0 ≤ orderedEuler r b d 0 h ∧
    orderedEuler r b d 0 h ≤ (columnBound r b d : ℤ) := by
  have h₀ := orderedEuler_sub r b d h
  have h₁ := right_bounds hr.le hd.le h
  have hm : 2 ≤ b+1 := by omega
  have he := euler_exact hm (by omega : b+1 ≤ r) (by omega : d < b+1-1) h
  have hp := euler_nonneg hm (by omega : d < b+1-1) r h
  refine ⟨by omega, ?_⟩
  by_cases hh : h < r-b
  · rw [ite_eq_left (by omega : h ≤ r-(b+1)), Nat.succ_sub_one] at he
    rw [sub_eq_iff_eq_add.mp h₀, he, right_exact hr.le hd.le, min_eq_right hh.le,
      ← Nat.cast_add]
    apply Int.ofNat_le.mpr
    rw [columnBound, ← sum_convolution, show r-b+1 = h+1+(r-b-h) by omega,
      sum_range_add _ (h+1) (r-b-h), mul_add, add_comm]
    apply Nat.add_le_add_left
    calc
      _ ≤ (r-h-1).choose b * (b.choose d * Nat.multichoose b (h+1)) :=
        Nat.mul_le_mul_left _ (shell_le hd h)
      _ = b.choose d * ((r-b-h-1+b).choose b * Nat.multichoose b (h+1)) := by
        rw [show r-b-h-1+b = r-h-1 by omega]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (convolution_tail (b := b) (by omega) hh)
  · rw [ite_eq_right (by omega : ¬h ≤ r-(b+1))] at he
    omega

theorem right_stable {r b d h : ℕ} (hr : b ≤ r) (hd : d ≤ b) (hh : r-b ≤ h) :
    orderedEuler r b d 1 h = (columnBound r b d : ℤ) := by
  rw [right_exact hr hd, min_eq_left hh, sum_convolution, columnBound]

theorem left_stable {r b d h : ℕ} (hr : b < r) (hd : d < b) (hh : r-b ≤ h) :
    orderedEuler r b d 0 h = (columnBound r b d : ℤ) := by
  have he := orderedEuler_sub r b d h
  rw [right_stable hr.le hd.le hh, euler_exact (by omega) (by omega) (by omega),
    ite_eq_right (by omega : ¬ h ≤ r-(b+1))] at he
  omega

theorem columnBound_eq {r b : ℕ} (hb : 1 ≤ b) (hr : b ≤ r) (d : ℕ) :
    columnBound r b d = b.choose d * (r+(b+1)-2).choose (2*(b+1)-3) := by
  rw [columnBound, Nat.multichoose_eq, show b+b+(r-b)-1 = r+(b+1)-2 by omega,
    Nat.choose_symm_of_eq_add (show r+(b+1)-2 = r-b + (2*(b+1)-3) by omega)]

theorem columnBound_C2 {r m : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (d : ℕ) :
    (columnBound r (m-1) d : ℝ) = Fruit.secondConstant r m d := by
  rw [columnBound_eq (by omega) (by omega), show m-1+1=m by omega, Fruit.secondConstant]

theorem columnBound_le_weight {r m : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (d : ℕ) :
    columnBound r (m-1) d ≤ Fruit.weight r m d := by
  rw [columnBound_eq (by omega) (by omega), show m-1+1=m by omega, Fruit.weight]
  omega

end Fruit.Rank
end
end
