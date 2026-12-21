import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis

namespace OddtwinLowNonemptyRowsProof
open Finset Polynomial OddCarrier OddGoldbach OddGoldbach.Pattern
open OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly DswLeastPrime AxisProof
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def rawBB (n y : ℕ) (c : ℝ) (a : 𝓚) (h : Poly) : ℝ :=
  ∑ F ∈ monics n, if DswRoughEmpty.dswRough y (F * dswG a h F)
    then B n c (EmptyPair.typ F) * B n c (EmptyPair.typ (dswG a h F)) else 0

def biBad (n y : ℕ) (a : 𝓚) (h : Poly) : ℝ :=
  ((2:ℝ)^(n/(y+1)))^2 * (((monics n).filter fun F =>
    OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧
      ¬ Squarefree (F * dswG a h F)).card : ℝ)

def biCell (n y : ℕ) (c : ℝ) (a : 𝓚) (h : Poly) (v u : ℕ) : ℝ :=
  ∑ E ∈ rawSet y v, ∑ A ∈ rawSet y (n-v),
    ∑ D ∈ rawSet y u, ∑ T ∈ rawSet y (n-u),
      if dswG a h (E*A) = D*T then AxisProof.kernel n c h E A * AxisProof.kernel n c h D T else 0

def farCap (n y : ℕ) (κ : ℝ) (h : Poly) : ℝ :=
  (2:ℝ)^5 * κ^5 * (𝓺:ℝ)^n * OddGoldbach.avoid y h / (y:ℝ)^2 +
    (𝓺:ℝ)^n * Real.rpow (𝓺:ℝ) (-((1/20:ℝ)*Real.rpow (n:ℝ) (1/10:ℝ)))

def pairs (n y : ℕ) (a : 𝓚) (h : Poly) (v u : ℕ) : Finset (Poly × Poly) :=
  (validSet y v h ×ˢ validSet y u h).filter fun r =>
    (originA a h r.1 r.2 (n-v) (n-u)).Nonempty

def strandBB (n y : ℕ) (a : 𝓚) (v u : ℕ) (A₀ C₀ : Poly × Poly → Poly)
    (r : Poly × Poly) : ℝ :=
  ∑ x ∈ vectors (n-u-v),
    let A := A₀ r + r.2 * x
    let T := C₀ r + C a * r.1 * x
    if OddGoldbach.rough y A ∧ OddGoldbach.rough y T
    then OddGoldbach.μ A * OddGoldbach.μ T else 0

theorem pair_coprime {n y v u : ℕ} {a : 𝓚} {h : Poly} {r : Poly × Poly}
    (hr : r ∈ pairs n y a h v u) : IsCoprime r.1 r.2 := by
  obtain ⟨hp, t, ht⟩ := mem_filter.mp hr
  obtain ⟨p,q,hpq⟩ := (mem_valid.mp (mem_product.mp hp).1).2.2.2
  have heq : r.2 * t.2 = C a * r.1 * t.1 + h := (mem_filter.mp ht).2
  exact ⟨p-q*C a*t.1, q*t.2, by linear_combination hpq + q * heq⟩

theorem pair_data {n y v u : ℕ} {a : 𝓚} {h : Poly} {r : Poly × Poly}
    (hr : r ∈ pairs n y a h v u) :
    r.1 ∈ monics v ∧ r.2 ∈ monics u ∧ Squarefree r.1 ∧ Squarefree r.2 ∧
    OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
    IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2 := by
  obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hr).1
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := mem_valid.mp hx
  obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := mem_valid.mp hy
  exact ⟨mem_monics.mpr hx₁, mem_monics.mpr hy₁, hx₃, hy₃, hx₂, hy₂, hx₄, hy₄, pair_coprime hr⟩

theorem choose_pair (n y : ℕ) (a : 𝓚) (h : Poly) (v u : ℕ) :
    ∃ A₀ C₀ : Poly × Poly → Poly, ∀ r ∈ pairs n y a h v u,
      (A₀ r,C₀ r) ∈ originA a h r.1 r.2 (n-v) (n-u) := by
  have hs : ∀ r ∈ pairs n y a h v u, ∃ t, t ∈ originA a h r.1 r.2 (n-v) (n-u) :=
    fun _ hr => (mem_filter.mp hr).2
  choose! t ht using hs
  exact ⟨fun r => (t r).1, fun r => (t r).2, ht⟩

theorem pairs_size (h : Poly) (a : 𝓚) (n : ℕ) {y v u : ℕ}
    (hy : 1 ≤ y) (hv : 0 < v) (hu : 0 < u) :
    ((pairs n y a h v u).card : ℝ) ≤ (𝓺:ℝ)^(v+u) / (y:ℝ)^2 := by
  have hl : ((validSet y v h).card : ℝ) ≤ (𝓺:ℝ)^v / (y:ℝ) :=
    Critical.Slice.marks_size h hy hv
  have hr : ((validSet y u h).card : ℝ) ≤ (𝓺:ℝ)^u / (y:ℝ) :=
    Critical.Slice.marks_size h hy hu
  unfold pairs
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [card_product, Nat.cast_mul, pow_add, sq, ← div_mul_div_comm]
  exact mul_le_mul hl hr (by positivity) (by positivity)

theorem kernel_valid {y v : ℕ} {h E : Poly} (n : ℕ) (c : ℝ) (he : E ∈ validSet y v h)
    (A : Poly) : AxisProof.kernel n c h E A = φ c ((v:ℝ)/n) * OddGoldbach.μ A := by
  have hm : E ∈ modelSet y v := (mem_filter.mp he).1
  rw [AxisProof.kernel, twist_sep, sep_valid he, Assembly.coeff, scalar, mass_sample _ hm,
    ← mul_assoc (Pattern.sign _) (Pattern.sign _) _, sign_sq, one_mul]

private theorem kernel_support {n y v : ℕ} {c : ℝ} {h E A : Poly}
    (he : E ∈ rawSet y v) (hne : AxisProof.kernel n c h E A ≠ 0) :
    0 < v ∧ (v:ℝ)/n < 6/25 := by
  by_cases hval : E ∈ validSet y v h
  · rw [kernel_valid n c hval, φ] at hne
    by_cases ht : (v:ℝ)/n ∈ Set.Ioo 0 (6/25 : ℝ)
    · refine ⟨Nat.pos_of_ne_zero ?_, ht.2⟩
      intro hz
      simp [hz] at ht
    · exact False.elim (hne (by rw [ite_eq_right ht, zero_mul]))
  · exact False.elim (hne (by rw [AxisProof.kernel, twist_sep, sep_zero he hval]))

theorem cell_support {n y v u : ℕ} {c : ℝ} {a : 𝓚} {h : Poly}
    (hne : biCell n y c a h v u ≠ 0) :
    0 < v ∧ 0 < u ∧ (v:ℝ)/n < 6/25 ∧ (u:ℝ)/n < 6/25 := by
  unfold biCell at hne
  obtain ⟨E,hE,h₁⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨A,_,h₂⟩ := exists_ne_zero_of_sum_ne_zero h₁
  obtain ⟨D,hD,h₃⟩ := exists_ne_zero_of_sum_ne_zero h₂
  obtain ⟨T,_,h₄⟩ := exists_ne_zero_of_sum_ne_zero h₃
  split at h₄
  · obtain ⟨hv,hv'⟩ := kernel_support hE (left_ne_zero_of_mul h₄)
    obtain ⟨hu,hu'⟩ := kernel_support hD (right_ne_zero_of_mul h₄)
    exact ⟨hv,hu,hv',hu'⟩
  · exact False.elim (h₄ rfl)

end
end OddtwinLowNonemptyRowsProof

namespace OddtwinLowNonemptyRowsProof

open OddCarrier Polynomial Finset OddGoldbach
open OddGoldbach.Pattern OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly
open DswLeastPrime AxisProof
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma origin_sum {y v u : ℕ} {h E D : Poly} (he : E ∈ validSet y v h)
    (hd : D ∈ validSet y u h) (n : ℕ) (c : ℝ) (a : 𝓚) :
    (∑ A ∈ rawSet y (n-v), ∑ T ∈ rawSet y (n-u),
      if dswG a h (E*A) = D*T then
        AxisProof.kernel n c h E A * AxisProof.kernel n c h D T else 0) =
      φ c ((v : ℝ)/n) * φ c ((u : ℝ)/n) *
        ∑ p ∈ originA a h E D (n-v) (n-u),
          if OddGoldbach.rough y p.1 ∧ OddGoldbach.rough y p.2
          then OddGoldbach.μ p.1 * OddGoldbach.μ p.2 else 0 := by
  conv_rhs => rw [originA, sum_filter, sum_product]
  simp only [rawSet, sum_filter, ite_sum_zero, mul_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun T _ => ?_
  have eq : dswG a h (E*A) = D*T ↔ D*T = C a * E * A + h := by
    rw [dswG, mul_assoc, eq_comm]
  rw [kernel_valid n c he, kernel_valid n c hd]
  simp only [eq]
  by_cases hA : OddGoldbach.rough y A <;> by_cases hT : OddGoldbach.rough y T <;>
    by_cases hE : D*T = C a * E * A + h <;> simp [hA, hT, hE] <;> ring

set_option maxHeartbeats 500000 in
theorem cell_coords {n y v u : ℕ} (c : ℝ) {a : 𝓚} (ha : a ≠ 0) (h : Poly)
    (huv : u+v ≤ n) (A₀ C₀ : Poly × Poly → Poly)
    (hAC : ∀ r ∈ pairs n y a h v u, (A₀ r,C₀ r) ∈ originA a h r.1 r.2 (n-v) (n-u)) :
    biCell n y c a h v u = φ c ((v:ℝ)/n) * φ c ((u:ℝ)/n) *
      ∑ r ∈ pairs n y a h v u, strandBB n y a v u A₀ C₀ r := by
  unfold biCell
  rw [← sum_subset (valid_sub y v h) (fun E he hn => by
    simp [AxisProof.kernel, twist_sep, sep_zero he hn])]
  conv_rhs => rw [pairs, sum_filter, sum_product, mul_sum]
  refine sum_congr rfl fun E he => ?_
  rw [sum_comm, ← sum_subset (valid_sub y u h) (fun D hd hn => by
    simp [AxisProof.kernel, twist_sep, sep_zero hd hn]), mul_sum]
  refine sum_congr rfl fun D hd => ?_
  rw [origin_sum he hd]
  by_cases hne : (originA a h E D (n-v) (n-u)).Nonempty
  · have hr : (E,D) ∈ pairs n y a h v u :=
      mem_filter.mpr ⟨mem_product.mpr ⟨he, hd⟩, hne⟩
    rw [ite_eq_left hne]
    apply congrArg ((φ c ((v:ℝ)/n) * φ c ((u:ℝ)/n)) * ·)
    have hcop := pair_coprime (r := (E,D)) hr
    change IsCoprime E D at hcop
    have hzero := hAC (E,D) hr
    have hbij := originA_bij (E := E) (D := D) (h := h) (A₀ := A₀ (E,D)) (C₀ := C₀ (E,D))
      ha huv (mem_valid.mp he).1 (mem_valid.mp hd).1 hcop hzero
      (fun A T => if OddGoldbach.rough y A ∧ OddGoldbach.rough y T
        then OddGoldbach.μ A * OddGoldbach.μ T else 0)
    exact hbij
  · rw [ite_eq_right hne, not_nonempty_iff_eq_empty.mp hne, sum_empty]

theorem cell_flip {n y : ℕ} (c : ℝ) {a : 𝓚} (ha : a ≠ 0) (h : Poly) (v u : ℕ) :
    biCell n y c a h v u = biCell n y c a⁻¹ (-C a⁻¹ * h) u v := by
  have hu : IsUnit (-C a⁻¹ : Poly) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha))).neg
  have keep (E A : Poly) :
      AxisProof.kernel n c (-C a⁻¹ * h) E A = AxisProof.kernel n c h E A := by
    simp only [AxisProof.kernel, twist_sep, sep, isCoprime_mul_unit_left_right hu]
  have rev (F G : Poly) :
      dswG a h F = G ↔ dswG a⁻¹ (-C a⁻¹ * h) G = F := by
    constructor
    · rintro rfl
      rw [dswG, dswG, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
        map_one, one_mul, neg_mul, add_neg_cancel_right]
    · rintro rfl
      rw [dswG, dswG, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
  unfold biCell
  simp_rw [← Finset.sum_product' (rawSet y v) (rawSet y (n-v)),
    ← Finset.sum_product' (rawSet y u) (rawSet y (n-u)), keep]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [rev, mul_comm (AxisProof.kernel n c h q.1 q.2)]

end
end OddtwinLowNonemptyRowsProof

namespace OddtwinLowNonemptyRowsProof

open OddCarrier Polynomial Finset Filter OddGoldbach DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma row_scale {κ : ℝ} {n y : ℕ} (hk : 0 < κ)
    (hn : 1 ≤ (n : ℝ)) (hy : 0 < (y : ℝ)) (hny : (κ / 2) * (n : ℝ) ≤ (y : ℝ)) :
    ((n : ℝ) + 1)^2 * ((2 : ℝ)^5 * κ^5) / (y : ℝ)^2 ≤ 512 * κ^3 := by
  have h : ((n : ℝ) + 1) * κ ≤ 4 * (y : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hn hk.le]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = 32 * κ^3 * (((n : ℝ) + 1) * κ)^2 := by ring
    _ ≤ 32 * κ^3 * (4 * (y : ℝ))^2 := by gcongr
    _ = _ := by ring

private lemma bad_coef {κ : ℝ} {n y Q R : ℕ} (hk : 0 < κ)
    (hn : 1 ≤ (n : ℝ)) (hy : 1 ≤ y) (hyn : y ≤ n)
    (hR : 24 * (2 : ℝ)^Q ≤ (R : ℝ) * (κ^3 * (euler 1)^2))
    (hexp : (R : ℝ) * (n : ℝ)^3 ≤ (𝓺 : ℝ)^y) (h : Poly) :
    (2 : ℝ)^Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
      κ^3 * OddGoldbach.avoid y h := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
  rw [Pattern.Degree.tail, mul_one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avoid_lower_n hy hyn h) (by positivity))
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2 : ℝ)^Q * (6 * (n : ℝ)) * (4 * (n : ℝ)^2) := by gcongr
    _ = (24 * (2 : ℝ)^Q) * (n : ℝ)^3 := by ring
    _ ≤ ((R : ℝ) * (κ^3 * (euler 1)^2)) * (n : ℝ)^3 :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = κ^3 * (euler 1)^2 * ((R : ℝ) * (n : ℝ)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

set_option maxHeartbeats 1000000 in
theorem errors (κ : ℝ) (hk : 0 < κ) (hl : κ ≤ 1/32) :
    ∀ᶠ n : ℕ in atTop,
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
      h - C (1-a) * X^n ∈ vectors n →
      biBad n y a h + ((n : ℝ)+1)^2 * farCap n y κ h ≤
        600 * κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h := by
  let Q := ⌊1 / κ⌋₊ * 2
  let A := ⌈2 / κ⌉₊
  have he := euler_pos 1
  have hc : 0 < κ^3 * (euler 1)^2 := by positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (24 * (2 : ℝ)^Q / (κ^3 * (euler 1)^2))
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (exp_uniform A R 3)
  filter_upwards [eventually_ge_atTop (max 1 (max A ⌈(Y : ℝ) / κ⌉₊)),
    rpow_tenth_eventually _ hc] with n hn htail
  intro y a ha h hh0 hh
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn1' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := by linarith
  have hA : 2 / κ ≤ (A : ℝ) := Nat.le_ceil _
  have hnA : 2 / κ ≤ (n : ℝ) :=
    hA.trans (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hny : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := half_kappa_n_le_y hk hnA
  have hy0 : 0 < (y : ℝ) := lt_of_lt_of_le (by positivity) hny
  have hy : 1 ≤ y := Nat.cast_pos.mp hy0
  have hyn : y ≤ n := Nat.floor_le_of_le (by nlinarith : κ * (n : ℝ) ≤ (n : ℝ))
  have hYy : Y ≤ y := by
    have hYn : (Y : ℝ) / κ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    rw [div_le_iff₀ hk, mul_comm] at hYn
    exact Nat.le_floor hYn
  have hnAy : n ≤ A * y := by
    have h1 : (n : ℝ) ≤ (2 / κ) * (y : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith
    exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right hA hy0.le)
  have hexp : (R : ℝ) * (n : ℝ)^3 ≤ (𝓺 : ℝ)^y := by exact_mod_cast hY y hYy n hnAy
  have hcoef := bad_coef hk hn1' hy hyn ((div_lt_iff₀ hc).mp hR).le hexp h
  have hbad : biBad n y a h ≤ κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h := by
    have hpow : ((2 : ℝ)^(n / (y+1)))^2 ≤ (2 : ℝ)^Q := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right 2 (floor_div_le_Q hk hn1))
    unfold biBad
    refine (mul_le_mul hpow (bad_pairs_count (y := y) ha hh0 hh) (by positivity)
      (by positivity)).trans ?_
    calc
      _ = (𝓺 : ℝ)^n * ((2 : ℝ)^Q * (3 * ((n : ℝ)+1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ)^n * (κ^3 * OddGoldbach.avoid y h) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by ring
  let w := Real.rpow (𝓺 : ℝ) (-((1/20 : ℝ) * Real.rpow (n : ℝ) (1/10 : ℝ)))
  have hw : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htail' : ((n : ℝ)+1)^2 * w ≤ 2 * (κ^3 * OddGoldbach.avoid y h) := by
    have ht : ((n : ℝ) + (n : ℝ)^2) * w ≤ κ^3 * ((euler 1)^2 / (4 * (n : ℝ)^2)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      unfold w
      linarith only [htail]
    have ht' := ht.trans (mul_le_mul_of_nonneg_left (avoid_lower_n hy hyn h) (by positivity))
    calc
      _ ≤ (2 * ((n : ℝ) + (n : ℝ)^2)) * w :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hn1']) hw
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht' (by norm_num)
  have hpos := avoid_positive y h
  have hmain := row_scale hk hn1' hy0 hny
  have hrow : ((n : ℝ)+1)^2 * farCap n y κ h ≤
      514 * κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h := by
    unfold farCap
    calc
      _ = (((n : ℝ)+1)^2 * ((2 : ℝ)^5 * κ^5) / (y : ℝ)^2) *
          ((𝓺 : ℝ)^n * OddGoldbach.avoid y h) + (𝓺 : ℝ)^n * (((n : ℝ)+1)^2 * w) := by
        unfold w
        ring
      _ ≤ 512 * κ^3 * ((𝓺 : ℝ)^n * OddGoldbach.avoid y h) +
          (𝓺 : ℝ)^n * (2 * (κ^3 * OddGoldbach.avoid y h)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right hmain (by positivity)
        · exact mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = _ := by ring
  linarith only [hbad, hrow, show 0 ≤ κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h by positivity]

end OddtwinLowNonemptyRowsProof

namespace OddtwinLowNonemptyRowsProof

open Finset Polynomial OddCarrier OddGoldbach OddGoldbach.Pattern
open OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly DswLeastPrime AxisProof
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma lift_size {n y : ℕ} {c : ℝ} (hc : 0 < c) (h F : Poly)
    (hF : F ∈ rawSet y n) :
    |Assembly.lift y n (AxisProof.kernel n c h) F| ≤ (2 : ℝ)^(n/(y+1)) := by
  have hs : ∀ S, |scalar (normDeg n) (φ c) S| ≤ 1 := by
    intro S
    simpa only [scalar, Pattern.sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      using φ_bound c hc (mass (normDeg n) S)
  have hk : Assembly.Bounded y n (AxisProof.kernel n c h) 1 := twist_bounded hs y n h
  simpa only [mul_one] using lift_le hk (by norm_num) (le_refl (n/(y+1))) hF

private lemma lift_exact {n y : ℕ} (c : ℝ) {h F : Poly}
    (hm : F ∈ monics n) (hr : OddGoldbach.rough y F)
    (hs : Squarefree F) (hp : IsCoprime h F) :
    Assembly.lift y n (AxisProof.kernel n c h) F = B n c (EmptyPair.typ F) := by
  obtain ⟨hmon, hdeg⟩ := mem_monics.mp hm
  have hmodel : F ∈ modelSet y n :=
    mem_modelSet.mpr ⟨hmon, hdeg, hr,
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mp hs⟩
  rw [B_typ n c F hs hmon.ne_zero]
  exact twist_lift y n h (scalar (normDeg n) (φ c)) F hmodel hp

private lemma coprime_both {a : 𝓚} (ha : a ≠ 0) {h F : Poly}
    (hp : IsCoprime F (dswG a h F)) :
    IsCoprime h F ∧ IsCoprime h (dswG a h F) := by
  have hleft : IsCoprime (C a * F + h) F := hp.symm
  refine ⟨hleft.of_mul_add_right_left, ?_⟩
  obtain ⟨u, v, huv⟩ := (DswRoughEmpty.isCoprime_C_mul_right ha).mpr hleft
  rw [dswG]
  exact ⟨-v, u + v, by linear_combination huv⟩

-- Group the two marked divisors independently, keeping the affine equation in every cell.
private lemma double_grade (n y : ℕ) (c : ℝ) (a : 𝓚) (h : Poly) :
    (∑ F ∈ rawSet y n, Assembly.lift y n (AxisProof.kernel n c h) F *
      ∑ G ∈ rawSet y n, Assembly.lift y n (AxisProof.kernel n c h) G *
        (if dswG a h F = G then (1 : ℝ) else 0)) =
      ∑ v ∈ range (n+1), ∑ u ∈ range (n+1), biCell n y c a h v u := by
  rw [grade_lift]
  simp_rw [grade_lift, mul_sum, mul_ite, mul_zero, mul_one]
  unfold biCell
  refine sum_congr rfl fun v _ => ?_
  simp_rw [sum_comm (s := rawSet y (n-v)) (t := range (n+1))]
  rw [sum_comm (s := rawSet y v) (t := range (n+1))]

private lemma cells_affine {n : ℕ} (y : ℕ) (c : ℝ) {a : 𝓚} {h : Poly}
    (ht : h - C (1-a) * X^n ∈ vectors n) :
    (∑ v ∈ range (n+1), ∑ u ∈ range (n+1), biCell n y c a h v u) =
    ∑ F ∈ monics n, if OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) then
      Assembly.lift y n (AxisProof.kernel n c h) F *
        Assembly.lift y n (AxisProof.kernel n c h) (dswG a h F) else 0 := by
  rw [← double_grade, rawSet, sum_filter]
  refine sum_congr rfl fun F hF => ?_
  have hG := G_mem_monics ht hF
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_filter, hG, true_and]
  by_cases hr : OddGoldbach.rough y F <;> simp [hr, mul_ite]

theorem expand_bound {n y : ℕ} {c : ℝ} (hc : 0 < c) {a : 𝓚} (ha : a ≠ 0)
    {h : Poly} (ht : h - C (1-a) * X^n ∈ vectors n) :
    |rawBB n y c a h - ∑ v ∈ range (n+1), ∑ u ∈ range (n+1), biCell n y c a h v u| ≤
      biBad n y a h := by
  have hcap : biBad n y a h =
      ∑ F ∈ monics n, if OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧
        ¬ Squarefree (F * dswG a h F) then ((2 : ℝ)^(n/(y+1)))^2 else 0 := by
    rw [biBad, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [rawBB, cells_affine y c ht, ← sum_sub_distrib, hcap]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun F hF => ?_)
  rw [DswRoughEmpty.dswRough_iff, rough_mult]
  have hG := G_mem_monics ht hF
  by_cases hr : OddGoldbach.rough y F
  · by_cases hg : OddGoldbach.rough y (dswG a h F)
    · by_cases hs : Squarefree (F * dswG a h F)
      · obtain ⟨hp, hsF, hsG⟩ := squarefree_mul_iff.mp hs
        obtain ⟨hpF, hpG⟩ := coprime_both ha hp.isCoprime
        simp [hr, hg, hs, lift_exact c hF hr hsF hpF, lift_exact c hG hg hsG hpG]
      · simp only [hs, hr, hg, false_and, not_false_eq_true, and_self, ite_false, ite_true,
          zero_sub, abs_neg, abs_mul]
        rw [pow_two]
        exact mul_le_mul
          (lift_size (n := n) (y := y) hc h F (mem_filter.mpr ⟨hF, hr⟩))
          (lift_size (n := n) (y := y) hc h _ (mem_filter.mpr ⟨hG, hg⟩))
          (abs_nonneg _) (by positivity)
    · simp [hg]
  · simp [hr]

end OddtwinLowNonemptyRowsProof

namespace OddtwinLowNonemptyRowsProof

open OddCarrier Polynomial Finset Filter OddGoldbach
open OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly
open DswLeastPrime AxisProof
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

-- The two marks contribute a factor of 1/y each, independently of their degrees.
private lemma far_main_bound {n y v u : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hy : 1 ≤ y) (hu : 0 < u) (huv : u ≤ v) (hn : u + v ≤ n) (a : 𝓚) (h : Poly) :
    (2 : ℝ)^5 * κ^5 * ((pairs n y a h v u).card : ℝ) * (𝓺 : ℝ)^(n-u-v) *
      OddGoldbach.avoid y h ≤ (2 : ℝ)^5 * κ^5 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h / (y : ℝ)^2 := by
  have hcard := pairs_size h a n hy (hu.trans_le huv) hu
  have hp : (𝓺 : ℝ)^(v+u) * (𝓺 : ℝ)^(n-u-v) = (𝓺 : ℝ)^n := by
    rw [← pow_add, show v + u + (n-u-v) = n by omega]
  calc
    _ ≤ (2 : ℝ)^5 * κ^5 * ((𝓺 : ℝ)^(v+u) / (y : ℝ)^2) * (𝓺 : ℝ)^(n-u-v) *
          OddGoldbach.avoid y h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)) (avoid_positive y h).le
    _ = (2 : ℝ)^5 * κ^5 * ((𝓺 : ℝ)^(v+u) * (𝓺 : ℝ)^(n-u-v)) *
          OddGoldbach.avoid y h / (y : ℝ)^2 := by ring
    _ = _ := by rw [hp]

set_option maxHeartbeats 700000 in
theorem far_bound (c : ℝ) (hc : 0 < c) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
        h - C (1-a) * X^n ∈ vectors n →
        ∀ v u : ℕ, 0 < u → u ≤ v → (v : ℝ) / n < 6/25 → n ≤ (v-u)^2 →
          |biCell n y c a h v u| ≤ farCap n y κ h := by
  obtain ⟨k, hk, hrow⟩ := dsw_realRow_all_odd (1/25) (by norm_num) 5
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N, hN⟩ := hrow κ hκ hκk
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (⌈1 / κ⌉₊),
    eventually_ge_atTop (1 : ℕ)] with n hn hnκ hn₁
  intro y a ha h hh htop v u hu huv hv hfar
  have hy : 1 ≤ y := by
    have hn' : (1 : ℝ) / κ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnκ)
    rw [div_le_iff₀ hκ, mul_comm] at hn'
    exact Nat.le_floor (by push_cast; exact hn')
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₁
  have hsmall := (div_lt_iff₀ hnpos).mp hv
  have htwice : 2 * v ≤ n := by
    exact_mod_cast (show (2 : ℝ) * v ≤ n by linarith only [hsmall, hnpos])
  have hsum : u + v ≤ n := by omega
  have hmargin : 4 * (v : ℝ) + 1/25 * (n : ℝ) ≤ (n : ℝ) + (u : ℝ) := by
    linarith only [hsmall, Nat.cast_nonneg (α := ℝ) u]
  obtain ⟨A₀, C₀, hAC⟩ := choose_pair n y a h v u
  have hcoord : ∀ r ∈ pairs n y a h v u, A₀ r ∈ monics (n-v) ∧ C₀ r ∈ monics (n-u) ∧
      r.2 * C₀ r = C a * r.1 * A₀ r + h := by
    intro r hr
    obtain ⟨hm, he⟩ := mem_filter.mp (hAC r hr)
    obtain ⟨hA, hC⟩ := mem_product.mp hm
    exact ⟨hA, hC, he⟩
  have hraw := hN n hn a ha h hh htop u v huv htwice hfar hmargin
    (pairs n y a h v u) (fun _ hr => pair_data hr) A₀ C₀ hcoord
    OddGoldbach.μ OddGoldbach.Pattern.Degree.μ_le
  have hwt : |φ c ((v : ℝ) / n) * φ c ((u : ℝ) / n)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (φ_bound c hc _) (φ_bound c hc _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [cell_coords c ha h hsum A₀ C₀ hAC, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hwt).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (hraw.trans ?_)
  exact add_le_add (far_main_bound hκ hy hu huv hsum a h) le_rfl

end
end OddtwinLowNonemptyRowsProof

namespace OddtwinLowNonemptyRowsProof

open OddCarrier Polynomial Finset Filter OddGoldbach
open OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly
open DswLeastPrime AxisProof
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma near_scale {κ A : ℝ} {n y : ℕ} (hk : 0 < κ) (hA : 0 ≤ A)
    (hn : 1 ≤ (n : ℝ)) (hy : 0 < (y : ℝ)) (hny : κ / 2 * (n : ℝ) ≤ y)
    (hs : 1 ≤ (Nat.sqrt n : ℝ)) (hc : 24*A / κ^5 ≤ (Nat.sqrt n : ℝ)) :
    ((n : ℝ) + 1) * (2*(Nat.sqrt n : ℝ) + 1) * A / (y : ℝ)^2 ≤ κ^3 := by
  have hsq : (Nat.sqrt n : ℝ) * Nat.sqrt n ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hb : (Nat.sqrt n : ℝ) * (24*A) ≤ n * κ^5 := by
    rw [div_le_iff₀ (by positivity)] at hc
    refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2 * (n : ℝ)) * (3 * (Nat.sqrt n : ℝ)) * A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hn])
        (by linarith only [hs]) (by positivity) (by positivity)) hA
    _ = ((Nat.sqrt n : ℝ) * (24*A)) * n / 4 := by ring
    _ ≤ ((n : ℝ) * κ^5) * n / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) (by norm_num)
    _ = κ^3 * (κ / 2 * (n : ℝ))^2 := by ring
    _ ≤ κ^3 * (y : ℝ)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hny 2) (by positivity)

private lemma near_cell {n y : ℕ} (hn : 16 ≤ n) (hy : 1 ≤ y) (hyn : 32*y ≤ n)
    (c : ℝ) (hc : 0 < c) {a : 𝓚} (ha : a ≠ 0) (h : Poly) (v u : ℕ) :
    |biCell n y c a h v u| ≤
      (1 + sieveRate 0) * (𝓺 : ℝ)^n * OddGoldbach.avoid y h / (y : ℝ)^2 := by
  have hav := (avoid_positive y h).le
  have hrate := add_nonneg zero_le_one (rate_nonneg 0)
  by_cases hne : biCell n y c a h v u = 0
  · rw [hne, abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hrate (by positivity)) hav) (by positivity)
  obtain ⟨hv, hu, hvsmall, husmall⟩ := cell_support hne
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv' : 4 * v ≤ n := by
    exact_mod_cast (show (4:ℝ) * v ≤ n by
      linarith only [(div_lt_iff₀ hnpos).mp hvsmall, hnpos])
  have hu' : 4 * u ≤ n := by
    exact_mod_cast (show (4:ℝ) * u ≤ n by
      linarith only [(div_lt_iff₀ hnpos).mp husmall, hnpos])
  have hm : 3 + 8*y ≤ n-u-v := by omega
  obtain ⟨A₀, C₀, hAC⟩ := choose_pair n y a h v u
  have huv : u + v ≤ n := by omega
  rw [cell_coords c ha h huv A₀ C₀ hAC, abs_mul]
  have hφ : |φ c ((v : ℝ) / n) * φ c ((u : ℝ) / n)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (φ_bound c hc _) (φ_bound c hc _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  refine (mul_le_of_le_one_left (abs_nonneg _) hφ).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have term : ∀ r ∈ pairs n y a h v u, |strandBB n y a v u A₀ C₀ r| ≤
      (𝓺 : ℝ)^(n-u-v) * OddGoldbach.avoid y h * (1 + sieveRate 0) := by
    intro r hr
    obtain ⟨_, _, _, _, he, hj, _, _, _⟩ := pair_data hr
    exact near_inner_bound ha hy hm he hj (mem_filter.mp (hAC r hr)).2 OddGoldbach.Pattern.Degree.μ_le
  refine (sum_le_sum term).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard := pairs_size h a n hy hv hu
  have hp : (𝓺 : ℝ)^(v+u) * (𝓺 : ℝ)^(n-u-v) = (𝓺 : ℝ)^n := by
    rw [← pow_add, show v + u + (n-u-v) = n by omega]
  refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (by positivity) hav) hrate)).trans_eq ?_
  rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_assoc, hp]
  ring

theorem near_bound (c : ℝ) (hc : 0 < c) (κ : ℝ) (hk : 0 < κ) (hl : κ ≤ 1/32) :
    ∀ᶠ n : ℕ in atTop,
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 → h - C (1-a)*X^n ∈ vectors n →
        (∑ v ∈ range (n+1), ∑ u ∈ (range (n+1)).filter (Assembly.near n v),
          |biCell n y c a h v u|) ≤ κ^3 * (𝓺:ℝ)^n * OddGoldbach.avoid y h := by
  let A := 1 + sieveRate 0
  have hA : 0 ≤ A := add_nonneg zero_le_one (rate_nonneg 0)
  filter_upwards [eventually_ge_atTop (16 : ℕ), eventually_ge_atTop ⌈2 / κ⌉₊,
    root_ge 1, root_ge (24*A / κ^5)] with n hn hnκ hs hroot
  intro y a ha h _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hκn : (2 : ℝ) ≤ κ * n := by
    have e : 2 / κ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnκ)
    rwa [div_le_iff₀ hk, mul_comm] at e
  have hy : 1 ≤ y := Nat.le_floor (by push_cast; linarith only [hκn])
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hny : κ / 2 * (n : ℝ) ≤ y := by
    unfold y
    linarith only [hκn, Nat.sub_one_lt_floor (κ*(n:ℝ))]
  have hyn : 32*y ≤ n := by
    have ht : (y : ℝ) ≤ κ * n := Nat.floor_le (by positivity)
    exact_mod_cast (show (32:ℝ)*y ≤ n by
      linarith only [ht, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)])
  let M := A * (𝓺 : ℝ)^n * OddGoldbach.avoid y h / (y : ℝ)^2
  have hav := (avoid_positive y h).le
  have hm : 0 ≤ M := div_nonneg (mul_nonneg (mul_nonneg hA (by positivity)) hav) (by positivity)
  have row_le (v : ℕ) :
      (∑ u ∈ (range (n+1)).filter (Assembly.near n v), |biCell n y c a h v u|) ≤
        (2 * (Nat.sqrt n : ℝ) + 1) * M := by
    refine (sum_le_sum (fun u _ => near_cell hn hy hyn c hc ha h v u)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_size n v n) hm
  refine (sum_le_sum (fun v _ => row_le v)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ = (((n:ℝ)+1) * (2*(Nat.sqrt n:ℝ)+1) * A / (y:ℝ)^2) * (𝓺:ℝ)^n *
        OddGoldbach.avoid y h := by unfold M; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (near_scale hk hA hn1 hy' hny hs hroot) (by positivity)) hav

end
end OddtwinLowNonemptyRowsProof

namespace OddtwinLowNonemptyRowsProof
open Finset Polynomial Filter OddCarrier OddGoldbach DswRoughEmpty AxisProof
open OddGoldbach.Pattern.Degree
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma opposite {n : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (ht : h - C (1-a)*X^n ∈ vectors n) :
    -C a⁻¹ * h - C (1-a⁻¹)*X^n ∈ vectors n := by
  have hm := DswRoughEmpty.scale_mem_vectors (-a⁻¹) ht
  have he : -a⁻¹ * (1-a) = 1-a⁻¹ := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ ha, neg_sub]
  rw [mul_sub, ← mul_assoc, ← map_mul, he, map_neg] at hm
  exact hm

private lemma both_orders {n y : ℕ} {c κ : ℝ} (hk : 0 < κ)
    (hf : ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 → h - C (1-a)*X^n ∈ vectors n →
        ∀ v u : ℕ, 0 < u → u ≤ v → (v:ℝ)/n < 6/25 → n ≤ (v-u)^2 →
          |biCell n y c a h v u| ≤ farCap n y κ h)
    {a : 𝓚} (ha : a ≠ 0) {h : Poly} (hh : h ≠ 0)
    (ht : h - C (1-a)*X^n ∈ vectors n) (v u : ℕ) :
    |biCell n y c a h v u| ≤ farCap n y κ h +
      if Assembly.near n v u then |biCell n y c a h v u| else 0 := by
  have hp : 0 ≤ farCap n y κ h := by
    have hav := avoid_positive y h
    unfold farCap
    exact add_nonneg (div_nonneg (mul_nonneg (by positivity) hav.le) (by positivity))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
  by_cases hnear : Assembly.near n v u
  · rw [ite_eq_left hnear]
    exact le_add_of_nonneg_left hp
  rw [ite_eq_right hnear, add_zero]
  by_cases hz : biCell n y c a h v u = 0
  · rw [hz, abs_zero]
    exact hp
  obtain ⟨hv,hu,hv',hu'⟩ := cell_support hz
  unfold Assembly.near at hnear
  rcases le_total u v with huv | hvu
  · exact hf a ha h hh ht v u hu huv hv' (Nat.sqrt_lt'.mp (by omega)).le
  · have hn : -C a⁻¹ * h ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero ha))) hh
    have hb := hf a⁻¹ (inv_ne_zero ha) _ hn (opposite ha ht)
      u v hv hvu hu' (Nat.sqrt_lt'.mp (by omega)).le
    have he : farCap n y κ (-C a⁻¹ * h) = farCap n y κ h := by
      rw [farCap, farCap, neg_mul, avoid_neg, avoid_C_mul (inv_ne_zero ha)]
    rw [he] at hb
    rw [cell_flip c ha h v u]
    exact hb

private lemma total_bound {n y : ℕ} {c κ : ℝ} {a : 𝓚} {h : Poly}
    (hb : ∀ v u : ℕ, |biCell n y c a h v u| ≤ farCap n y κ h +
      if Assembly.near n v u then |biCell n y c a h v u| else 0) :
    |∑ v ∈ range (n+1), ∑ u ∈ range (n+1), biCell n y c a h v u| ≤
      ((n:ℝ)+1)^2 * farCap n y κ h +
      ∑ v ∈ range (n+1), ∑ u ∈ (range (n+1)).filter (Assembly.near n v),
        |biCell n y c a h v u| := by
  have htotal := (abs_sum_le_sum_abs (s := range (n+1))
    (f := fun v => ∑ u ∈ range (n+1), biCell n y c a h v u)).trans
      (sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => hb v u))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc, ← sq] at htotal
  simp only [sum_filter]
  exact htotal

set_option maxHeartbeats 800000 in
theorem raw_limit (c : ℝ) (hc : 0 < c) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ*(n:ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
          h - C (1-a)*X^n ∈ vectors n →
          |rawBB n y c a h| ≤ 601 * κ^3 * (𝓺:ℝ)^n * OddGoldbach.avoid y h := by
  obtain ⟨k,hk,hfar⟩ := far_bound (baseChar := baseChar) c hc
  refine ⟨min (k/2) (1/32), by positivity, ?_⟩
  intro κ hκ hle
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hle
  filter_upwards [hfar κ hκ (by linarith), near_bound (baseChar := baseChar) c hc κ hκ hk₂,
    errors (baseChar := baseChar) κ hκ hk₂] with n hf hn he
  intro y a ha h hh ht
  have hex := expand_bound (n := n) (y := y) hc ha ht
  have hb := total_bound (both_orders hκ hf ha hh ht)
  have hu := abs_sub_le (rawBB n y c a h)
    (∑ v ∈ range (n+1), ∑ u ∈ range (n+1), biCell n y c a h v u) 0
  rw [sub_zero, sub_zero] at hu
  exact hu.trans ((add_le_add hex hb).trans (by
    linarith only [hn a ha h hh ht, he a ha h hh ht]))

set_option maxHeartbeats 1000000 in
theorem combine (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        let y := min ⌊κ*(n:ℝ)⌋₊ (n-1)
        |empirical n y (s:𝓚) h (B n c) (B n c) -
          model n y (B n c) * model n y (B n c)| ≤ ε := by
  obtain ⟨k₁, hk₁, hraw⟩ := raw_limit (baseChar := baseChar) c hc
  obtain ⟨k₂, hk₂, hmodel⟩ := modelB_limit c (min 1 (ε/2)) hc (by positivity)
  refine ⟨min (min k₁ k₂) (min (1/2) (ε/2404)), by positivity, ?_⟩
  intro κ hκ hle
  obtain ⟨⟨h₁, h₂⟩, hhalf, hscale⟩ := (show
      (κ ≤ k₁ ∧ κ ≤ k₂) ∧ κ ≤ 1/2 ∧ κ ≤ ε/2404
      from by simpa only [le_min_iff] using hle)
  obtain ⟨A, hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [hraw κ hκ h₁, hmodel κ hκ h₂, eventually_ge_atTop A,
    eventually_ge_atTop 2] with n hr hm hn hn₂
  intro s h hgood
  obtain ⟨hh, ht⟩ := hgood
  have hd : h - C (1-(s:𝓚))*X^n ∈ vectors n := mem_vectors.mpr (mem_degreeLT.mp ht)
  let y := ⌊κ*(n:ℝ)⌋₊
  have hy : 1 ≤ y := by
    apply Nat.le_floor
    have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ hκ] at u
    rw [Nat.cast_one, mul_comm]
    exact u.le
  have hsmall : 2*y ≤ n := by
    have hv : (y:ℝ) ≤ κ*n := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show (2:ℝ)*y ≤ n by linarith)
  have hz : min ⌊κ*(n:ℝ)⌋₊ (n-1) = y := min_eq_left (show y ≤ n-1 by omega)
  have hs := hr (s:𝓚) s.ne_zero h hh hd
  rw [avoid_eq] at hs
  have htail : 5/8 * singular y h ≤ EmptyPair.series h := by
    rw [EmptyPair.series_eq h hh (singular_tendsto hh)]
    exact above_cutoff hh hy
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hqn : 0 < (𝓺:ℝ)^n := pow_pos order_pos_real _
  have hraw' := EmptyPair.normalized (c:=1) hn' hκ hqn (by norm_num : (0:ℝ) < 601)
    (singular_pos y h) (euler_pos y) (Nat.lt_floor_add_one _).le (euler_upper y) htail hs
  simp only [one_pow, one_mul, mul_one] at hraw'
  have he₁ : |empirical n y (s:𝓚) h (B n c) (B n c)| ≤ ε/2 := by
    rw [empirical_eq n y _ _ _ _ hd]
    exact hraw'.trans (by linarith only [hscale])
  rw [hz] at hm
  obtain ⟨hm₁,hm₂⟩ := le_min_iff.mp hm
  have he₂ : |model n y (B n c) * model n y (B n c)| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hm₁).trans hm₂
  dsimp only
  rw [hz]
  exact (abs_sub _ _).trans (by linarith only [he₁, he₂])

end
end OddtwinLowNonemptyRowsProof

namespace OddtwinLowNonemptyRowsProof

open AxisProof OddCarrier OddGoldbach Polynomial Finset Filter
open scoped Classical

noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma empirical_difference (n y : ℕ) (a : 𝓚) (h : Poly) (c : ℝ) (hc : 0 < c) :
    empirical n y a h (L n c) (L n c) -
      empirical n y a h (EmptyPair.E n c) (L n c) -
      empirical n y a h (L n c) (EmptyPair.E n c) +
      empirical n y a h (EmptyPair.E n c) (EmptyPair.E n c) =
    (c+1)^2 * empirical n y a h (B n c) (B n c) := by
  unfold empirical
  rw [← mul_sub, ← mul_sub, ← mul_add, mul_left_comm ((c+1)^2)]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  split
  · rw [L_eq n c hc, L_eq n c hc]
    ring
  · ring

private lemma model_difference (n y : ℕ) (c : ℝ) (hc : 0 < c) :
    model n y (L n c) = model n y (EmptyPair.E n c) + (c+1) * model n y (B n c) := by
  unfold model
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L_eq n c hc]
  ring

private def bias (n y : ℕ) (a : 𝓚) (h : Poly) (f g : Multiset ℕ → ℝ) :=
  empirical n y a h f g - model n y f * model n y g

private def symBias (n y : ℕ) (a : 𝓚) (h : Poly) (f g : Multiset ℕ → ℝ) :=
  (bias n y a h f g + bias n y a h g f) / 2

private lemma bias_difference (n y : ℕ) (a : 𝓚) (h : Poly) (c : ℝ) (hc : 0 < c) :
    symBias n y a h (L n c) (L n c) -
      2 * symBias n y a h (EmptyPair.E n c) (L n c) +
      symBias n y a h (EmptyPair.E n c) (EmptyPair.E n c) =
    (c+1)^2 * bias n y a h (B n c) (B n c) := by
  unfold symBias bias
  calc
    _ = (empirical n y a h (L n c) (L n c) -
        empirical n y a h (EmptyPair.E n c) (L n c) -
        empirical n y a h (L n c) (EmptyPair.E n c) +
        empirical n y a h (EmptyPair.E n c) (EmptyPair.E n c)) -
        (model n y (L n c) - model n y (EmptyPair.E n c))^2 := by ring
    _ = _ := by
      rw [empirical_difference n y a h c hc, model_difference n y c hc]
      ring

private lemma positive_odd (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        let y := min ⌊κ*(n:ℝ)⌋₊ (n-1)
        let d := symBias n y (s : 𝓚) h
        let e := EmptyPair.E n c
        let l := L n c
        |d l l - 2 * d e l + d e e| ≤ ε := by
  have hp : 0 < (c+1)^2 := by positivity
  obtain ⟨k, hk, hbound⟩ := combine (baseChar := baseChar) c (ε / (c+1)^2) hc (div_pos he hp)
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  intro s h hh
  dsimp only
  rw [bias_difference _ _ _ _ c hc, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (hn s h hh) hp.le).trans_eq (mul_div_cancel₀ ε hp.ne')

end

lemma combine_rows (x y z ε : ℝ) (hp : |x - 2*y + z| ≤ ε/2)
    (ha : |y-z| ≤ ε/4) : |x-z| ≤ ε := by
  have hp' := abs_le.mp hp
  have ha' := abs_le.mp ha
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1600000 in
lemma positive (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (c : ℝ) (hc : 0 < c) : (by
  classical
  exact
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
    vanish (fun κ n s h => D κ n s h (L n) (L n) - 2 * D κ n s h (E0 n) (L n) + D κ n s h (E0 n) (E0 n))) := by
  classical
  intro q sing enc good labels wt Z Zc y typ emp vanish model dir D L E0 ε he
  have hp : 3 ≤ ringChar F := by
    have h := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  let _ : OddCarrier.Data (ringChar F) := DswRoughEmpty.mkOddData3 F _ hp
  have hl : L = fun n => AxisProof.L n c := by
    funext n m
    dsimp only [L, Zc, Z, labels, wt, AxisProof.L, TPLowSq.marks]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : (∑ x ∈ A, (x.1.1 : ℝ) / n) ∈ Set.Ico 0 (6/25 : ℝ) <;>
      simp only [h, ↓reduceIte]
    rfl
  rw [hl]
  exact positive_odd (baseChar := ringChar F) c ε hc he

end OddtwinLowNonemptyRowsProof

set_option maxHeartbeats 1600000 in
theorem Conjectures.TwinPrimes.OddtwinLowNonemptyRows : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
    vanish (fun κ n s h => D κ n s h (L n) (L n) - D κ n s h (E0 n) (E0 n))) := by
  classical
  intro F _ _ h2 c hc q sing enc good labels wt Z Zc y typ emp vanish model dir D L E0 ε he
  have hp : vanish (fun κ n s h => D κ n s h (L n) (L n) -
      2 * D κ n s h (E0 n) (L n) + D κ n s h (E0 n) (E0 n)) :=
    OddtwinLowNonemptyRowsProof.positive F h2 c hc
  have ha : vanish (fun κ n s h => D κ n s h (E0 n) (L n) - D κ n s h (E0 n) (E0 n)) :=
    Conjectures.TwinPrimes.OddtwinLowOneZeroAxis F h2 c hc
  obtain ⟨k₁, hk₁, pos⟩ := hp (ε / 2) (by positivity)
  obtain ⟨k₂, hk₂, axis⟩ := ha (ε / 4) (by positivity)
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun κ hκ hk => ?_⟩
  filter_upwards [pos κ hκ (le_min_iff.mp hk).1, axis κ hκ (le_min_iff.mp hk).2] with n hn hm
  intro s h hh
  exact OddtwinLowNonemptyRowsProof.combine_rows _ (D κ n s h (E0 n) (L n)) _ ε (hn s h hh) (hm s h hh)
