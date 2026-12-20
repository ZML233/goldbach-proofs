import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.QuarticField
import Mathlib.Order.WithBot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Prime Valuation Parity for Mumford Divisors

This helper module proves `vPi_even_mumford_aeval`: for every Mumford divisor `m` of `FCurve`
with `aeval alpha m.U ≠ 0` and every prime `p` of `𝓞 K` not associated to `pi2O` or `pi43O`,
the valuation `vPi p (aeval alpha m.U)` is even.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial NumberField

open scoped Classical in
/-- Extended prime valuation `K → WithTop ℤ` sending `0 ↦ ⊤`. -/
private noncomputable def vExt (p : 𝓞 K) (x : K) : WithTop ℤ :=
  if x = 0 then ⊤ else (vPi p x : WithTop ℤ)

private lemma vExt_zero (p : 𝓞 K) : vExt p 0 = ⊤ := by simp [vExt]

private lemma vExt_of_ne_zero (p : 𝓞 K) {x : K} (hx : x ≠ 0) :
    vExt p x = (vPi p x : WithTop ℤ) := by simp [vExt, hx]

private lemma vExt_ne_zero_of_lt_top {p : 𝓞 K} {x : K} (h : vExt p x < ⊤) : x ≠ 0 := by
  intro h0; rw [h0, vExt_zero] at h; exact lt_irrefl _ h

private lemma vExt_neg {p : 𝓞 K} (hp : Prime p) (x : K) : vExt p (-x) = vExt p x := by
  by_cases hx : x = 0
  · simp [hx, vExt]
  · rw [vExt_of_ne_zero p (neg_ne_zero.mpr hx), vExt_of_ne_zero p hx, vPi_neg hp]

private lemma vExt_mul {p : 𝓞 K} (hp : Prime p) (x y : K) :
    vExt p (x * y) = vExt p x + vExt p y := by
  by_cases hx : x = 0
  · simp [hx, vExt]
  · by_cases hy : y = 0
    · simp [hy, vExt]
    · rw [vExt_of_ne_zero p (mul_ne_zero hx hy), vExt_of_ne_zero p hx, vExt_of_ne_zero p hy,
        vPi_mul hp hx hy, WithTop.coe_add]

private lemma vExt_pow_of_eq {p : 𝓞 K} (hp : Prime p) {x : K} {d : ℤ}
    (hx : vExt p x = (d : WithTop ℤ)) (n : ℕ) :
    vExt p (x ^ n) = (((n : ℤ) * d : ℤ) : WithTop ℤ) := by
  have hx0 : x ≠ 0 := vExt_ne_zero_of_lt_top (by rw [hx]; exact WithTop.coe_lt_top d)
  have hvx : vPi p x = d := by
    rw [vExt_of_ne_zero p hx0, WithTop.coe_eq_coe] at hx; exact hx
  rw [vExt_of_ne_zero p (pow_ne_zero n hx0), vPi_pow hp hx0 n, hvx]

private lemma vExt_add_ge {p : 𝓞 K} (hp : Prime p) (x y : K) :
    min (vExt p x) (vExt p y) ≤ vExt p (x + y) := by
  by_cases hx : x = 0
  · simp [hx, vExt]
  · by_cases hy : y = 0
    · simp [hy, vExt]
    · by_cases hxy : x + y = 0
      · rw [hxy, vExt_zero]; exact le_top
      · rw [vExt_of_ne_zero p hx, vExt_of_ne_zero p hy, vExt_of_ne_zero p hxy,
          ← WithTop.coe_min, WithTop.coe_le_coe]
        exact vPi_add_ge hp hx hy hxy

private lemma vExt_sub_ge {p : 𝓞 K} (hp : Prime p) (x y : K) :
    min (vExt p x) (vExt p y) ≤ vExt p (x - y) := by
  rw [sub_eq_add_neg, ← vExt_neg hp y]
  exact vExt_add_ge hp x (-y)

private lemma vExt_add_eq_left {p : 𝓞 K} (hp : Prime p) {x y : K}
    (hlt : vExt p x < vExt p y) : vExt p (x + y) = vExt p x := by
  have hx : x ≠ 0 := vExt_ne_zero_of_lt_top (lt_of_lt_of_le hlt le_top)
  by_cases hy : y = 0
  · simp [hy]
  · rw [vExt_of_ne_zero p hx, vExt_of_ne_zero p hy, WithTop.coe_lt_coe] at hlt
    have h := vPi_add_eq_left hp hx hy hlt
    rw [vExt_of_ne_zero p h.1, vExt_of_ne_zero p hx, h.2]

private lemma vExt_sub_eq_left {p : 𝓞 K} (hp : Prime p) {x y : K}
    (hlt : vExt p x < vExt p y) : vExt p (x - y) = vExt p x := by
  rw [sub_eq_add_neg]
  exact vExt_add_eq_left hp (by rwa [vExt_neg hp])

private lemma vExt_coe {p : 𝓞 K} (hp : Prime p) (a : 𝓞 K) :
    ((0 : ℤ) : WithTop ℤ) ≤ vExt p (a : K) := by
  by_cases ha : a = 0
  · simp [ha, vExt]
  · have haK : (a : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha
    rw [vExt_of_ne_zero p haK, vPi_coe hp ha]
    exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg _)

private lemma vExt_mul_ge {p : 𝓞 K} (hp : Prime p) {x y : K} {a b : ℤ}
    (hx : (a : WithTop ℤ) ≤ vExt p x) (hy : (b : WithTop ℤ) ≤ vExt p y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ vExt p (x * y) := by
  rw [vExt_mul hp, WithTop.coe_add]
  exact add_le_add hx hy

private lemma vExt_sq_ne_odd {p : 𝓞 K} (hp : Prime p) (x : K) {n : ℤ} (hodd : Odd n) :
    vExt p (x ^ 2) ≠ (n : WithTop ℤ) := by
  intro heq
  by_cases hx : x = 0
  · simp [hx, vExt] at heq
  · rw [vExt_of_ne_zero p (pow_ne_zero 2 hx), vPi_pow hp hx 2, WithTop.coe_eq_coe] at heq
    obtain ⟨k, hk⟩ := hodd
    simp only [Nat.cast_ofNat] at heq
    omega

private lemma vExt_add_sq_eq_min_of_odd {p : 𝓞 K} (hp : Prime p) {a : K} {m : ℤ}
    (ha : vExt p a = (m : WithTop ℤ)) (hm : Odd m) (b : K) :
    vExt p (a + b ^ 2) = min (m : WithTop ℤ) (vExt p (b ^ 2)) := by
  rcases lt_trichotomy (m : WithTop ℤ) (vExt p (b ^ 2)) with hlt | heq | hgt
  · rw [vExt_add_eq_left hp (by rwa [ha]), ha, min_eq_left (le_of_lt hlt)]
  · exact (vExt_sq_ne_odd hp b hm heq.symm).elim
  · rw [add_comm, vExt_add_eq_left hp (by rwa [ha]), min_eq_right (le_of_lt hgt)]

private lemma vExt_sq_ge_succ_of_ge_odd {p : 𝓞 K} (hp : Prime p) {x : K} {n : ℤ}
    (h : (n : WithTop ℤ) ≤ vExt p (x ^ 2)) (hn : Odd n) :
    ((n + 1 : ℤ) : WithTop ℤ) ≤ vExt p (x ^ 2) := by
  by_cases hx : x = 0
  · simp [hx, vExt]
  · rw [vExt_of_ne_zero p (pow_ne_zero 2 hx), vPi_pow hp hx 2, WithTop.coe_le_coe] at h ⊢
    obtain ⟨k, hk⟩ := hn
    simp only [Nat.cast_ofNat] at h ⊢
    omega

private lemma vExt_ge_zero_of_sq_ge_zero {p : 𝓞 K} (hp : Prime p) {x : K}
    (h : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (x ^ 2)) : ((0 : ℤ) : WithTop ℤ) ≤ vExt p x := by
  by_cases hx : x = 0
  · simp [hx, vExt]
  · rw [vExt_of_ne_zero p (pow_ne_zero 2 hx), vPi_pow hp hx 2, WithTop.coe_le_coe] at h
    rw [vExt_of_ne_zero p hx, WithTop.coe_le_coe]
    simp only [Nat.cast_ofNat] at h
    omega

private lemma vExt_mul_gt_of_twice_gt {p : 𝓞 K} (hp : Prime p) {x y : K} {k a b : ℤ}
    (hx : (a : WithTop ℤ) ≤ vExt p (x ^ 2)) (hy : (b : WithTop ℤ) ≤ vExt p (y ^ 2))
    (hgt : 2 * k < a + b) : (k : WithTop ℤ) < vExt p (x * y) := by
  by_cases hx0 : x = 0
  · simp [hx0, vExt, WithTop.coe_lt_top]
  · by_cases hy0 : y = 0
    · simp [hy0, vExt, WithTop.coe_lt_top]
    · rw [vExt_of_ne_zero p (pow_ne_zero 2 hx0), vPi_pow hp hx0 2, WithTop.coe_le_coe] at hx
      rw [vExt_of_ne_zero p (pow_ne_zero 2 hy0), vPi_pow hp hy0 2, WithTop.coe_le_coe] at hy
      rw [vExt_of_ne_zero p (mul_ne_zero hx0 hy0), vPi_mul hp hx0 hy0, WithTop.coe_lt_coe]
      simp only [Nat.cast_ofNat] at hx hy
      omega

private noncomputable def c1O : 𝓞 K :=
  5 * alphaO ^ 4 + 64 * alphaO ^ 3 - 144 * alphaO ^ 2 + 96 * alphaO - 16

private noncomputable def c2O : 𝓞 K :=
  10 * alphaO ^ 3 + 96 * alphaO ^ 2 - 144 * alphaO + 48

private noncomputable def c3O : 𝓞 K :=
  10 * alphaO ^ 2 + 64 * alphaO - 48

private noncomputable def c4O : 𝓞 K :=
  5 * alphaO + 16

private lemma coe_c1O :
    (c1O : K) = 5 * alpha ^ 4 + 64 * alpha ^ 3 - 144 * alpha ^ 2 + 96 * alpha - 16 := by
  simp only [c1O, map_sub, map_add, map_mul, map_pow, map_ofNat, coe_alphaO]

private lemma coe_c2O :
    (c2O : K) = 10 * alpha ^ 3 + 96 * alpha ^ 2 - 144 * alpha + 48 := by
  simp only [c2O, map_sub, map_add, map_mul, map_pow, map_ofNat, coe_alphaO]

private lemma coe_c3O :
    (c3O : K) = 10 * alpha ^ 2 + 64 * alpha - 48 := by
  simp only [c3O, map_sub, map_add, map_mul, map_pow, map_ofNat, coe_alphaO]

private lemma coe_c4O :
    (c4O : K) = 5 * alpha + 16 := by
  simp only [c4O, map_add, map_mul, map_ofNat, coe_alphaO]

private lemma c1O_mul_cof :
    c1O * (12 * thetaO ^ 3 + 32 * thetaO ^ 2 + 17 * thetaO + 6) = 32 * pi43O := by
  rw [c1O, alphaO, pi43O_eq]
  have h : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by linear_combination thetaO_pow_four
  linear_combination
    (960 * thetaO ^ 11 + 640 * thetaO ^ 10 + 80 * thetaO ^ 9 + 6464 * thetaO ^ 8
      + 4416 * thetaO ^ 7 + 512 * thetaO ^ 6 - 4784 * thetaO ^ 5 - 2400 * thetaO ^ 4
      - 576 * thetaO ^ 3 + 512 * thetaO ^ 2 + 336 * thetaO + 192) * h

private lemma not_dvd_two_of_unramified {p : 𝓞 K} (hp : Prime p) (h2 : ¬ Associated p pi2O) :
    ¬ p ∣ (2 : 𝓞 K) := by
  intro hdvd
  have hpow : p ∣ pi2O ^ 4 := by
    rw [← two_mul_v2O]
    exact dvd_mul_of_dvd_left hdvd v2O
  have hpi2 : p ∣ pi2O := hp.dvd_of_dvd_pow hpow
  rcases hpi2 with ⟨c, hc⟩
  rcases prime_pi2O.irreducible.isUnit_or_isUnit hc with hu | hu
  · exact hp.not_isUnit hu
  · exact h2 ⟨hu.unit, hc.symm⟩

private lemma not_dvd_pi43O_of_unramified {p : 𝓞 K} (hp : Prime p) (h43 : ¬ Associated p pi43O) :
    ¬ p ∣ pi43O := by
  rintro ⟨c, hc⟩
  rcases prime_pi43O.irreducible.isUnit_or_isUnit hc with hu | hu
  · exact hp.not_isUnit hu
  · exact h43 ⟨hu.unit, hc.symm⟩

private lemma vExt_two_eq_zero {p : 𝓞 K} (hp : Prime p) (h2 : ¬ Associated p pi2O) :
    vExt p (2 : K) = ((0 : ℤ) : WithTop ℤ) := by
  have hnd := not_dvd_two_of_unramified hp h2
  have hne : (2 : 𝓞 K) ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero p)
  have hneK : (2 : K) ≠ 0 := by norm_num
  have hcoe : ((2 : 𝓞 K) : K) = (2 : K) := map_ofNat (algebraMap (𝓞 K) K) 2
  rw [vExt_of_ne_zero p hneK, ← hcoe, vPi_coe hp hne, (vPiO_eq_zero_iff hp hne).mpr hnd]
  rfl

private lemma vExt_c1O_eq_zero {p : 𝓞 K} (hp : Prime p)
    (h2 : ¬ Associated p pi2O) (h43 : ¬ Associated p pi43O) :
    vExt p (c1O : K) = ((0 : ℤ) : WithTop ℤ) := by
  have hnd2 := not_dvd_two_of_unramified hp h2
  have hnd32 : ¬ p ∣ (32 : 𝓞 K) := by
    intro hd
    have hpow : p ∣ (2 : 𝓞 K) ^ 5 := by simpa [show (2 : 𝓞 K) ^ 5 = 32 by norm_num] using hd
    exact hnd2 (hp.dvd_of_dvd_pow hpow)
  have hnd43 := not_dvd_pi43O_of_unramified hp h43
  have hndc1 : ¬ p ∣ c1O := by
    intro hd
    have hprod : p ∣ 32 * pi43O := by
      rw [← c1O_mul_cof]
      exact dvd_mul_of_dvd_left hd _
    exact (hp.dvd_mul.mp hprod).elim hnd32 hnd43
  have hc1_ne : c1O ≠ 0 := fun h0 => hndc1 (h0 ▸ dvd_zero p)
  have hc1K : (c1O : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc1_ne
  rw [vExt_of_ne_zero p hc1K, vPi_coe hp hc1_ne, (vPiO_eq_zero_iff hp hc1_ne).mpr hndc1]
  rfl

private lemma vExt_shifted_F {p : 𝓞 K} (hp : Prime p)
    (h2 : ¬ Associated p pi2O) (h43 : ¬ Associated p pi43O)
    {y : K} {d : ℤ} (hvy : vExt p y = (d : WithTop ℤ)) (hd : d ≠ 0) :
    vExt p (y * ((c1O : K) + (c2O : K) * y + (c3O : K) * y ^ 2 + (c4O : K) * y ^ 3 + y ^ 4)) =
      ((if 0 < d then d else 5 * d : ℤ) : WithTop ℤ) := by
  have hv_c1 : vExt p (c1O : K) = ((0 : ℤ) : WithTop ℤ) := vExt_c1O_eq_zero hp h2 h43
  have hv_c2 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (c2O : K) := vExt_coe hp c2O
  have hv_c3 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (c3O : K) := vExt_coe hp c3O
  have hv_c4 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (c4O : K) := vExt_coe hp c4O
  have hv_y2 : vExt p (y ^ 2) = ((2 * d : ℤ) : WithTop ℤ) := by
    simpa using vExt_pow_of_eq hp hvy 2
  have hv_y3 : vExt p (y ^ 3) = ((3 * d : ℤ) : WithTop ℤ) := by
    simpa using vExt_pow_of_eq hp hvy 3
  have hv_y4 : vExt p (y ^ 4) = ((4 * d : ℤ) : WithTop ℤ) := by
    simpa using vExt_pow_of_eq hp hvy 4
  split_ifs with hpos
  · have ht2 : ((1 : ℤ) : WithTop ℤ) ≤ vExt p ((c2O : K) * y) :=
      le_trans (WithTop.coe_le_coe.mpr (by omega))
        (vExt_mul_ge hp (a := 0) (b := d) hv_c2 (le_of_eq hvy.symm))
    have ht3 : ((1 : ℤ) : WithTop ℤ) ≤ vExt p ((c3O : K) * y ^ 2) :=
      le_trans (WithTop.coe_le_coe.mpr (by omega))
        (vExt_mul_ge hp (a := 0) (b := 2 * d) hv_c3 (le_of_eq hv_y2.symm))
    have ht4 : ((1 : ℤ) : WithTop ℤ) ≤ vExt p ((c4O : K) * y ^ 3) :=
      le_trans (WithTop.coe_le_coe.mpr (by omega))
        (vExt_mul_ge hp (a := 0) (b := 3 * d) hv_c4 (le_of_eq hv_y3.symm))
    have ht5 : ((1 : ℤ) : WithTop ℤ) ≤ vExt p (y ^ 4) := by
      rw [hv_y4, WithTop.coe_le_coe]; omega
    have htail : ((0 : ℤ) : WithTop ℤ) < vExt p ((c2O : K) * y + (c3O : K) * y ^ 2
        + (c4O : K) * y ^ 3 + y ^ 4) :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1))
        (le_trans (le_min (le_trans (le_min (le_trans (le_min ht2 ht3)
          (vExt_add_ge hp _ _)) ht4) (vExt_add_ge hp _ _)) ht5) (vExt_add_ge hp _ _))
    have hv_br : vExt p ((c1O : K) + (c2O : K) * y + (c3O : K) * y ^ 2
        + (c4O : K) * y ^ 3 + y ^ 4) = ((0 : ℤ) : WithTop ℤ) := by
      rw [show (c1O : K) + (c2O : K) * y + (c3O : K) * y ^ 2 + (c4O : K) * y ^ 3 + y ^ 4 =
          (c1O : K) + ((c2O : K) * y + (c3O : K) * y ^ 2 + (c4O : K) * y ^ 3 + y ^ 4) by ring,
        vExt_add_eq_left hp (by rwa [hv_c1]), hv_c1]
    rw [vExt_mul hp, hvy, hv_br, ← WithTop.coe_add, add_zero]
  · have hneg : d ≤ -1 := by omega
    have ht1 : ((3 * d : ℤ) : WithTop ℤ) ≤ vExt p (c1O : K) := by
      rw [hv_c1, WithTop.coe_le_coe]; omega
    have ht2 : ((3 * d : ℤ) : WithTop ℤ) ≤ vExt p ((c2O : K) * y) :=
      le_trans (WithTop.coe_le_coe.mpr (by omega))
        (vExt_mul_ge hp (a := 0) (b := d) hv_c2 (le_of_eq hvy.symm))
    have ht3 : ((3 * d : ℤ) : WithTop ℤ) ≤ vExt p ((c3O : K) * y ^ 2) :=
      le_trans (WithTop.coe_le_coe.mpr (by omega))
        (vExt_mul_ge hp (a := 0) (b := 2 * d) hv_c3 (le_of_eq hv_y2.symm))
    have ht4 : ((3 * d : ℤ) : WithTop ℤ) ≤ vExt p ((c4O : K) * y ^ 3) :=
      le_trans (WithTop.coe_le_coe.mpr (by omega))
        (vExt_mul_ge hp (a := 0) (b := 3 * d) hv_c4 (le_of_eq hv_y3.symm))
    have htail : ((4 * d : ℤ) : WithTop ℤ) <
        vExt p ((c1O : K) + (c2O : K) * y + (c3O : K) * y ^ 2 + (c4O : K) * y ^ 3) :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega))
        (le_trans (le_min (le_trans (le_min (le_trans (le_min ht1 ht2)
          (vExt_add_ge hp _ _)) ht3) (vExt_add_ge hp _ _)) ht4) (vExt_add_ge hp _ _))
    have hv_br : vExt p ((c1O : K) + (c2O : K) * y + (c3O : K) * y ^ 2
        + (c4O : K) * y ^ 3 + y ^ 4) = ((4 * d : ℤ) : WithTop ℤ) := by
      rw [add_comm, vExt_add_eq_left hp (by rwa [hv_y4]), hv_y4]
    rw [vExt_mul hp, hvy, hv_br, ← WithTop.coe_add, WithTop.coe_eq_coe]
    ring

private lemma vPi_even_mumford_deg2 {p : 𝓞 K} (hp : Prime p)
    (h2 : ¬ Associated p pi2O) (h43 : ¬ Associated p pi43O)
    {u0 u1 v0 v1 w0 w1 w2 : K} (hu0 : u0 ≠ 0)
    (hE0 : u0 * w0 + v0 ^ 2 = 0)
    (hE1 : u0 * w1 + u1 * w0 + 2 * v0 * v1 = (c1O : K))
    (hE2 : u0 * w2 + u1 * w1 + w0 + v1 ^ 2 = (c2O : K))
    (hE3 : u0 + u1 * w2 + w1 = (c3O : K))
    (hE4 : u1 + w2 = (c4O : K)) :
    Even (vPi p u0) := by
  by_contra hnot_ev
  set U0 : ℤ := vPi p u0
  have hU0_odd : Odd U0 := Int.not_even_iff_odd.mp hnot_ev
  have hv_u0 : vExt p u0 = (U0 : WithTop ℤ) := vExt_of_ne_zero p hu0
  have hv_2 : vExt p (2 : K) = ((0 : ℤ) : WithTop ℤ) := vExt_two_eq_zero hp h2
  have hv_c1 : vExt p (c1O : K) = ((0 : ℤ) : WithTop ℤ) := vExt_c1O_eq_zero hp h2 h43
  have hv_c2 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (c2O : K) := vExt_coe hp c2O
  have hv_c3 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (c3O : K) := vExt_coe hp c3O
  have hv_c4 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (c4O : K) := vExt_coe hp c4O
  have hw0_ne : w0 ≠ 0 := by
    intro hw0
    have hv0 : v0 = 0 := by
      rw [hw0, mul_zero, zero_add] at hE0
      exact eq_zero_of_pow_eq_zero hE0
    have hu0w1 : u0 * w1 = (c1O : K) := by
      rw [hw0, hv0] at hE1; simpa using hE1
    have hvw1 : vExt p w1 = ((-U0 : ℤ) : WithTop ℤ) := by
      have hm := congrArg (vExt p) hu0w1
      rw [vExt_mul hp, hv_u0, hv_c1] at hm
      have hw1_ne : w1 ≠ 0 := by
        intro hw10; rw [hw10, mul_zero] at hu0w1
        rw [← hu0w1, vExt_zero] at hv_c1; exact WithTop.top_ne_coe hv_c1
      rw [vExt_of_ne_zero p hw1_ne, ← WithTop.coe_add, WithTop.coe_eq_coe] at hm
      rw [vExt_of_ne_zero p hw1_ne, WithTop.coe_eq_coe]
      omega
    rcases le_or_gt ((0 : ℤ) : WithTop ℤ) (vExt p u1) with hu1_ge | hu1_lt
    · have hvw2 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p w2 := by
        rw [show w2 = (c4O : K) - u1 by linear_combination hE4]
        exact le_trans (le_min hv_c4 hu1_ge) (vExt_sub_ge hp _ _)
      have hv_rest : ((0 : ℤ) : WithTop ℤ) ≤ vExt p ((c3O : K) - u1 * w2) :=
        le_trans (le_min hv_c3 (vExt_mul_ge hp hu1_ge hvw2)) (vExt_sub_ge hp _ _)
      have hw1_eq : w1 = (-u0) + ((c3O : K) - u1 * w2) := by linear_combination hE3
      rcases le_or_gt (0 : ℤ) U0 with hpos | hneg
      · have hU0_ge1 : 1 ≤ U0 := by obtain ⟨k, hk⟩ := hU0_odd; omega
        have hge0 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p w1 := by
          rw [hw1_eq]
          exact le_trans (le_min (by rw [vExt_neg hp, hv_u0]; exact WithTop.coe_le_coe.mpr (by omega))
            hv_rest) (vExt_add_ge hp _ _)
        rw [hvw1, WithTop.coe_le_coe] at hge0
        omega
      · have hlt : vExt p (-u0) < vExt p ((c3O : K) - u1 * w2) :=
          lt_of_lt_of_le (by rw [vExt_neg hp, hv_u0]; exact WithTop.coe_lt_coe.mpr hneg) hv_rest
        have heq := vExt_add_eq_left hp hlt
        rw [← hw1_eq, hvw1, vExt_neg hp, hv_u0, WithTop.coe_eq_coe] at heq
        omega
    · have hu1_ne : u1 ≠ 0 := vExt_ne_zero_of_lt_top (lt_of_lt_of_le hu1_lt le_top)
      set U1 : ℤ := vPi p u1
      have hv_u1 : vExt p u1 = (U1 : WithTop ℤ) := vExt_of_ne_zero p hu1_ne
      have hU1_neg : U1 ≤ -1 := by
        rw [hv_u1, WithTop.coe_lt_coe] at hu1_lt; omega
      have hvw2 : vExt p w2 = (U1 : WithTop ℤ) := by
        rw [show w2 = (-u1) + (c4O : K) by linear_combination hE4,
          vExt_add_eq_left hp (lt_of_lt_of_le
            (by rw [vExt_neg hp, hv_u1]; exact WithTop.coe_lt_coe.mpr (by omega)) hv_c4),
          vExt_neg hp, hv_u1]
      have hv_u1w2 : vExt p (u1 * w2) = ((2 * U1 : ℤ) : WithTop ℤ) := by
        rw [vExt_mul hp, hv_u1, hvw2, ← WithTop.coe_add, WithTop.coe_eq_coe]; ring
      have hw1_eq : w1 = (-(u0 + u1 * w2)) + (c3O : K) := by linear_combination hE3
      have hne : U0 ≠ 2 * U1 := by obtain ⟨k, hk⟩ := hU0_odd; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsum : vExt p (u0 + u1 * w2) = (U0 : WithTop ℤ) := by
          rw [vExt_add_eq_left hp (by rw [hv_u0, hv_u1w2, WithTop.coe_lt_coe]; exact hlt), hv_u0]
        have heq : vExt p w1 = (U0 : WithTop ℤ) := by
          rw [hw1_eq, vExt_add_eq_left hp (lt_of_lt_of_le
            (by rw [vExt_neg hp, hsum]; exact WithTop.coe_lt_coe.mpr (by omega)) hv_c3),
            vExt_neg hp, hsum]
        rw [hvw1, WithTop.coe_eq_coe] at heq
        obtain ⟨k, hk⟩ := hU0_odd; omega
      · have hsum : vExt p (u0 + u1 * w2) = ((2 * U1 : ℤ) : WithTop ℤ) := by
          rw [add_comm, vExt_add_eq_left hp (by rw [hv_u0, hv_u1w2, WithTop.coe_lt_coe]; exact hgt),
            hv_u1w2]
        have heq : vExt p w1 = ((2 * U1 : ℤ) : WithTop ℤ) := by
          rw [hw1_eq, vExt_add_eq_left hp (lt_of_lt_of_le
            (by rw [vExt_neg hp, hsum]; exact WithTop.coe_lt_coe.mpr (by omega)) hv_c3),
            vExt_neg hp, hsum]
        rw [hvw1, WithTop.coe_eq_coe] at heq
        obtain ⟨k, hk⟩ := hU0_odd; omega
  have hv0_ne : v0 ≠ 0 := by
    intro hv0
    rw [hv0, zero_pow two_ne_zero, add_zero] at hE0
    exact mul_ne_zero hu0 hw0_ne hE0
  set W0 : ℤ := vPi p w0
  set V0 : ℤ := vPi p v0
  have hv_w0 : vExt p w0 = (W0 : WithTop ℤ) := vExt_of_ne_zero p hw0_ne
  have hv_v0 : vExt p v0 = (V0 : WithTop ℤ) := vExt_of_ne_zero p hv0_ne
  have hUWV : U0 + W0 = 2 * V0 := by
    have h := congrArg (vPi p) (show u0 * w0 = -(v0 ^ 2) by linear_combination hE0)
    rw [vPi_mul hp hu0 hw0_ne, vPi_neg hp, vPi_pow hp hv0_ne 2] at h
    simp only [Nat.cast_ofNat] at h
    exact h
  have hW0_odd : Odd W0 := by
    obtain ⟨k, hk⟩ := hU0_odd
    exact ⟨V0 - k - 1, by omega⟩
  have hE1_contra : ∀ {m : ℤ}, m < 0 →
      (vExt p (u0 * w1) = (m : WithTop ℤ) ∧
        (m : WithTop ℤ) < vExt p (u1 * w0) ∧
        (m : WithTop ℤ) < vExt p (2 * v0 * v1)) ∨
      (vExt p (u1 * w0) = (m : WithTop ℤ) ∧
        (m : WithTop ℤ) < vExt p (u0 * w1) ∧
        (m : WithTop ℤ) < vExt p (2 * v0 * v1)) → False := by
    intro m hm hdom
    have heq_m : vExt p (u0 * w1 + u1 * w0 + 2 * v0 * v1) = (m : WithTop ℤ) := by
      rcases hdom with ⟨h1, h2', h3'⟩ | ⟨h1, h2', h3'⟩
      · have htail : (m : WithTop ℤ) < vExt p (u1 * w0 + 2 * v0 * v1) :=
          lt_of_lt_of_le (lt_min h2' h3') (vExt_add_ge hp _ _)
        rw [show u0 * w1 + u1 * w0 + 2 * v0 * v1 = u0 * w1 + (u1 * w0 + 2 * v0 * v1) by ring,
          vExt_add_eq_left hp (by rwa [h1]), h1]
      · have htail : (m : WithTop ℤ) < vExt p (u0 * w1 + 2 * v0 * v1) :=
          lt_of_lt_of_le (lt_min h2' h3') (vExt_add_ge hp _ _)
        rw [show u0 * w1 + u1 * w0 + 2 * v0 * v1 = u1 * w0 + (u0 * w1 + 2 * v0 * v1) by ring,
          vExt_add_eq_left hp (by rwa [h1]), h1]
    rw [hE1, hv_c1, WithTop.coe_eq_coe] at heq_m
    omega
  rcases le_or_gt ((0 : ℤ) : WithTop ℤ) (vExt p u1) with hu1_ge | hu1_lt
  · -- Cases 1 and 2: `0 ≤ vExt p u1`
    have hvw2 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p w2 := by
      rw [show w2 = (c4O : K) - u1 by linear_combination hE4]
      exact le_trans (le_min hv_c4 hu1_ge) (vExt_sub_ge hp _ _)
    have hv_c3_sub : ((0 : ℤ) : WithTop ℤ) ≤ vExt p ((c3O : K) - u1 * w2) :=
      le_trans (le_min hv_c3 (vExt_mul_ge hp hu1_ge hvw2)) (vExt_sub_ge hp _ _)
    rcases le_or_gt (0 : ℤ) U0 with hU0_nonneg | hU0_neg
    · -- Case 1: `0 ≤ vExt p u1` and `1 ≤ U0`
      have hU0_ge1 : 1 ≤ U0 := by obtain ⟨k, hk⟩ := hU0_odd; omega
      have hvw1 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p w1 := by
        rw [show w1 = ((c3O : K) - u1 * w2) - u0 by linear_combination hE3]
        exact le_trans (le_min hv_c3_sub (by rw [hv_u0]; exact WithTop.coe_le_coe.mpr (by omega)))
          (vExt_sub_ge hp _ _)
      have hE2_rhs : ((0 : ℤ) : WithTop ℤ) ≤ vExt p ((c2O : K) - u0 * w2 - u1 * w1) := by
        have ht1 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (u0 * w2) :=
          vExt_mul_ge hp (a := 0) (b := 0)
            (by rw [hv_u0]; exact WithTop.coe_le_coe.mpr (by omega)) hvw2
        have ht2 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (u1 * w1) :=
          vExt_mul_ge hp (a := 0) (b := 0) hu1_ge hvw1
        exact le_trans (le_min (le_trans (le_min hv_c2 ht1) (vExt_sub_ge hp _ _)) ht2)
          (vExt_sub_ge hp _ _)
      have hE2_lhs : ((0 : ℤ) : WithTop ℤ) ≤ vExt p (w0 + v1 ^ 2) := by
        rwa [show w0 + v1 ^ 2 = (c2O : K) - u0 * w2 - u1 * w1 by linear_combination hE2]
      rw [vExt_add_sq_eq_min_of_odd hp hv_w0 hW0_odd v1, le_min_iff] at hE2_lhs
      have hW0_ge1 : 1 ≤ W0 := by
        have h0 : 0 ≤ W0 := WithTop.coe_le_coe.mp hE2_lhs.1
        obtain ⟨k, hk⟩ := hW0_odd; omega
      have hV0_ge1 : 1 ≤ V0 := by omega
      have hv1_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ vExt p v1 := vExt_ge_zero_of_sq_ge_zero hp hE2_lhs.2
      have h1 : ((1 : ℤ) : WithTop ℤ) ≤ vExt p (u0 * w1) :=
        vExt_mul_ge hp (a := 1) (b := 0)
          (by rw [hv_u0]; exact WithTop.coe_le_coe.mpr hU0_ge1) hvw1
      have h2' : ((1 : ℤ) : WithTop ℤ) ≤ vExt p (u1 * w0) :=
        vExt_mul_ge hp (a := 0) (b := 1) hu1_ge
          (by rw [hv_w0]; exact WithTop.coe_le_coe.mpr hW0_ge1)
      have h3' : ((1 : ℤ) : WithTop ℤ) ≤ vExt p (2 * v0 * v1) := by
        rw [mul_assoc, vExt_mul hp, hv_2, WithTop.coe_zero, zero_add]
        exact vExt_mul_ge hp (a := 1) (b := 0)
          (by rw [hv_v0]; exact WithTop.coe_le_coe.mpr hV0_ge1) hv1_ge0
      have hc1_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ vExt p (c1O : K) := by
        rw [← hE1]
        exact le_trans (le_min (le_trans (le_min h1 h2') (vExt_add_ge hp _ _)) h3')
          (vExt_add_ge hp _ _)
      rw [hv_c1, WithTop.coe_le_coe] at hc1_ge1
      omega
    · -- Case 2: `0 ≤ vExt p u1` and `U0 ≤ -1`
      have hvw1 : vExt p w1 = (U0 : WithTop ℤ) := by
        rw [show w1 = (-u0) + ((c3O : K) - u1 * w2) by linear_combination hE3,
          vExt_add_eq_left hp (lt_of_lt_of_le
            (by rw [vExt_neg hp, hv_u0]; exact WithTop.coe_lt_coe.mpr hU0_neg) hv_c3_sub),
          vExt_neg hp, hv_u0]
      have hE2_lhs : (U0 : WithTop ℤ) ≤ vExt p (w0 + v1 ^ 2) := by
        rw [show w0 + v1 ^ 2 = (c2O : K) - u0 * w2 - u1 * w1 by linear_combination hE2]
        have ht0 : (U0 : WithTop ℤ) ≤ vExt p (c2O : K) :=
          le_trans (WithTop.coe_le_coe.mpr (by omega)) hv_c2
        have ht1 : (U0 : WithTop ℤ) ≤ vExt p (u0 * w2) :=
          le_trans (WithTop.coe_le_coe.mpr (by omega))
            (vExt_mul_ge hp (a := U0) (b := 0) (le_of_eq hv_u0.symm) hvw2)
        have ht2 : (U0 : WithTop ℤ) ≤ vExt p (u1 * w1) :=
          le_trans (WithTop.coe_le_coe.mpr (by omega))
            (vExt_mul_ge hp (a := 0) (b := U0) hu1_ge (le_of_eq hvw1.symm))
        exact le_trans (le_min (le_trans (le_min ht0 ht1) (vExt_sub_ge hp _ _)) ht2)
          (vExt_sub_ge hp _ _)
      rw [vExt_add_sq_eq_min_of_odd hp hv_w0 hW0_odd v1, le_min_iff] at hE2_lhs
      have hW0_ge : U0 ≤ W0 := WithTop.coe_le_coe.mp hE2_lhs.1
      have hv1sq_ge : ((U0 + 1 : ℤ) : WithTop ℤ) ≤ vExt p (v1 ^ 2) :=
        vExt_sq_ge_succ_of_ge_odd hp hE2_lhs.2 hU0_odd
      have hv0sq_ge : ((2 * U0 : ℤ) : WithTop ℤ) ≤ vExt p (v0 ^ 2) := by
        rw [vExt_of_ne_zero p (pow_ne_zero 2 hv0_ne), vPi_pow hp hv0_ne 2, WithTop.coe_le_coe]
        simp only [Nat.cast_ofNat]; omega
      refine hE1_contra (m := 2 * U0) (by omega) (Or.inl ⟨?_, ?_, ?_⟩)
      · rw [vExt_mul hp, hv_u0, hvw1, ← WithTop.coe_add, WithTop.coe_eq_coe]; ring
      · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega))
          (vExt_mul_ge hp (a := 0) (b := U0) hu1_ge
            (by rw [hv_w0]; exact WithTop.coe_le_coe.mpr hW0_ge))
      · rw [mul_assoc, vExt_mul hp, hv_2, WithTop.coe_zero, zero_add]
        exact vExt_mul_gt_of_twice_gt hp hv0sq_ge hv1sq_ge (by omega)
  · -- Cases 3, 4, 5: `vExt p u1 < 0`
    have hu1_ne : u1 ≠ 0 := vExt_ne_zero_of_lt_top (lt_of_lt_of_le hu1_lt le_top)
    set U1 : ℤ := vPi p u1
    have hv_u1 : vExt p u1 = (U1 : WithTop ℤ) := vExt_of_ne_zero p hu1_ne
    have hU1_neg : U1 ≤ -1 := by
      rw [hv_u1, WithTop.coe_lt_coe] at hu1_lt; omega
    have hvw2 : vExt p w2 = (U1 : WithTop ℤ) := by
      rw [show w2 = (-u1) + (c4O : K) by linear_combination hE4,
        vExt_add_eq_left hp (lt_of_lt_of_le
          (by rw [vExt_neg hp, hv_u1]; exact WithTop.coe_lt_coe.mpr (by omega)) hv_c4),
        vExt_neg hp, hv_u1]
    have hv_u1w2 : vExt p (u1 * w2) = ((2 * U1 : ℤ) : WithTop ℤ) := by
      rw [vExt_mul hp, hv_u1, hvw2, ← WithTop.coe_add, WithTop.coe_eq_coe]; ring
    have hU0_ne_2U1 : U0 ≠ 2 * U1 := by obtain ⟨k, hk⟩ := hU0_odd; omega
    rcases lt_or_gt_of_ne hU0_ne_2U1 with hU0_lt | hU0_gt
    · -- Case 3: `U1 ≤ -1` and `U0 < 2 * U1`
      have hvw1 : vExt p w1 = (U0 : WithTop ℤ) := by
        have htail : (U0 : WithTop ℤ) < vExt p ((c3O : K) - u1 * w2) := by
          refine lt_of_lt_of_le (lt_min ?_ ?_) (vExt_sub_ge hp _ _)
          · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hv_c3
          · rw [hv_u1w2, WithTop.coe_lt_coe]; exact hU0_lt
        rw [show w1 = (-u0) + ((c3O : K) - u1 * w2) by linear_combination hE3,
          vExt_add_eq_left hp (by rwa [vExt_neg hp, hv_u0]), vExt_neg hp, hv_u0]
      have hE2_lhs : ((U0 + U1 : ℤ) : WithTop ℤ) ≤ vExt p (w0 + v1 ^ 2) := by
        rw [show w0 + v1 ^ 2 = (c2O : K) - u0 * w2 - u1 * w1 by linear_combination hE2]
        have ht0 : ((U0 + U1 : ℤ) : WithTop ℤ) ≤ vExt p (c2O : K) :=
          le_trans (WithTop.coe_le_coe.mpr (by omega)) hv_c2
        have ht1 : ((U0 + U1 : ℤ) : WithTop ℤ) ≤ vExt p (u0 * w2) := by
          rw [vExt_mul hp, hv_u0, hvw2, ← WithTop.coe_add]
        have ht2 : ((U0 + U1 : ℤ) : WithTop ℤ) ≤ vExt p (u1 * w1) := by
          rw [vExt_mul hp, hv_u1, hvw1, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
        exact le_trans (le_min (le_trans (le_min ht0 ht1) (vExt_sub_ge hp _ _)) ht2)
          (vExt_sub_ge hp _ _)
      rw [vExt_add_sq_eq_min_of_odd hp hv_w0 hW0_odd v1, le_min_iff] at hE2_lhs
      have hW0_ge : U0 + U1 ≤ W0 := WithTop.coe_le_coe.mp hE2_lhs.1
      have hv0sq_ge : ((2 * U0 + U1 : ℤ) : WithTop ℤ) ≤ vExt p (v0 ^ 2) := by
        rw [vExt_of_ne_zero p (pow_ne_zero 2 hv0_ne), vPi_pow hp hv0_ne 2, WithTop.coe_le_coe]
        simp only [Nat.cast_ofNat]; omega
      refine hE1_contra (m := 2 * U0) (by omega) (Or.inl ⟨?_, ?_, ?_⟩)
      · rw [vExt_mul hp, hv_u0, hvw1, ← WithTop.coe_add, WithTop.coe_eq_coe]; ring
      · rw [vExt_mul hp, hv_u1, hv_w0, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
      · rw [mul_assoc, vExt_mul hp, hv_2, WithTop.coe_zero, zero_add]
        exact vExt_mul_gt_of_twice_gt hp hv0sq_ge hE2_lhs.2 (by omega)
    · -- Cases 4 and 5: `U1 ≤ -1` and `2 * U1 < U0`
      have hvw1 : vExt p w1 = ((2 * U1 : ℤ) : WithTop ℤ) := by
        have htail : ((2 * U1 : ℤ) : WithTop ℤ) < vExt p ((c3O : K) - u0) := by
          refine lt_of_lt_of_le (lt_min ?_ ?_) (vExt_sub_ge hp _ _)
          · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hv_c3
          · rw [hv_u0, WithTop.coe_lt_coe]; exact hU0_gt
        rw [show w1 = (-(u1 * w2)) + ((c3O : K) - u0) by linear_combination hE3,
          vExt_add_eq_left hp (by rwa [vExt_neg hp, hv_u1w2]), vExt_neg hp, hv_u1w2]
      have hv_u1w1 : vExt p (u1 * w1) = ((3 * U1 : ℤ) : WithTop ℤ) := by
        rw [vExt_mul hp, hv_u1, hvw1, ← WithTop.coe_add, WithTop.coe_eq_coe]; ring
      have hv_E2 : vExt p (w0 + v1 ^ 2) = ((3 * U1 : ℤ) : WithTop ℤ) := by
        have htail : ((3 * U1 : ℤ) : WithTop ℤ) < vExt p ((c2O : K) - u0 * w2) := by
          refine lt_of_lt_of_le (lt_min ?_ ?_) (vExt_sub_ge hp _ _)
          · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hv_c2
          · rw [vExt_mul hp, hv_u0, hvw2, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        rw [show w0 + v1 ^ 2 = (-(u1 * w1)) + ((c2O : K) - u0 * w2) by linear_combination hE2,
          vExt_add_eq_left hp (by rwa [vExt_neg hp, hv_u1w1]), vExt_neg hp, hv_u1w1]
      rw [vExt_add_sq_eq_min_of_odd hp hv_w0 hW0_odd v1] at hv_E2
      by_cases hU1_even : Even U1
      · -- Case 5: `U1 ≤ -2` even, `2 * U1 < U0`, 2-step Newton iteration
        have hU1_le2 : U1 ≤ -2 := by obtain ⟨k, hk⟩ := hU1_even; omega
        have hW0_ge_3U1 : 3 * U1 ≤ W0 := by
          have h := min_le_left (W0 : WithTop ℤ) (vExt p (v1 ^ 2))
          rw [hv_E2, WithTop.coe_le_coe] at h
          exact h
        have hW0_ge : 3 * U1 + 1 ≤ W0 := by
          obtain ⟨k1, hk1⟩ := hU1_even
          obtain ⟨k2, hk2⟩ := hW0_odd
          omega
        set d : ℤ := U0 - U1
        have hd_odd : Odd d := by
          obtain ⟨k1, hk1⟩ := hU0_odd
          obtain ⟨k2, hk2⟩ := hU1_even
          exact ⟨k1 - k2, by omega⟩
        have hd_ne : d ≠ 0 := by obtain ⟨k, hk⟩ := hd_odd; omega
        let Ush : K → K := fun y => u0 + u1 * y + y ^ 2
        let Wsh : K → K := fun y => w0 + w1 * y + w2 * y ^ 2 + y ^ 3
        have hstep : ∀ (y : K) (k : ℤ), vExt p y = (d : WithTop ℤ) →
            (k : WithTop ℤ) ≤ vExt p (Ush y) → d + U1 < k →
            ∃ y' : K, vExt p y' = (d : WithTop ℤ) ∧
              ((2 * k - 2 * U1 : ℤ) : WithTop ℤ) ≤ vExt p (Ush y') := by
          intro y k hvy hvk hkl
          by_cases hUy : Ush y = 0
          · exact ⟨y, hvy, by rw [hUy, vExt_zero]; exact le_top⟩
          · set den : K := u1 + 2 * y
            have hv_den : vExt p den = (U1 : WithTop ℤ) := by
              have hlt_den : vExt p u1 < vExt p (2 * y) := by
                rw [hv_u1, vExt_mul hp, hv_2, WithTop.coe_zero, zero_add, hvy, WithTop.coe_lt_coe]
                omega
              exact (vExt_add_eq_left hp hlt_den).trans hv_u1
            have hden_ne : den ≠ 0 :=
              vExt_ne_zero_of_lt_top (by rw [hv_den]; exact WithTop.coe_lt_top U1)
            set q : K := Ush y / den
            have hq_ne : q ≠ 0 := div_ne_zero hUy hden_ne
            have hv_q : vPi p q = vPi p (Ush y) - U1 := by
              dsimp only [q]
              rw [vPi_div_field hp hUy hden_ne]
              have hden_v : vPi p den = U1 := by
                rw [vExt_of_ne_zero p hden_ne, WithTop.coe_eq_coe] at hv_den
                exact hv_den
              rw [hden_v]
            have hUy_ge : k ≤ vPi p (Ush y) := by
              rw [vExt_of_ne_zero p hUy, WithTop.coe_le_coe] at hvk; exact hvk
            have hvy' : vExt p (y - q) = (d : WithTop ℤ) := by
              have hlt_q : vExt p y < vExt p q := by
                rw [hvy, vExt_of_ne_zero p hq_ne, hv_q, WithTop.coe_lt_coe]; omega
              exact (vExt_sub_eq_left hp hlt_q).trans hvy
            have hUy' : Ush (y - q) = q ^ 2 := by
              dsimp only [Ush, q]
              have h1 : u0 + u1 * (y - Ush y / den) + (y - Ush y / den) ^ 2 =
                  Ush y - den * (Ush y / den) + (Ush y / den) ^ 2 := by
                dsimp only [Ush, den]; ring
              rw [h1, mul_div_cancel₀ _ hden_ne]
              ring
            refine ⟨y - q, hvy', ?_⟩
            rw [hUy', vExt_of_ne_zero p (pow_ne_zero 2 hq_ne), vPi_pow hp hq_ne 2, hv_q,
              WithTop.coe_le_coe]
            simp only [Nat.cast_ofNat]
            omega
        set y0 : K := -u0 / u1
        have hy0_ne : y0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu0) hu1_ne
        have hv_y0 : vExt p y0 = (d : WithTop ℤ) := by
          rw [vExt_of_ne_zero p hy0_ne]
          dsimp only [y0]
          rw [vPi_div_field hp (neg_ne_zero.mpr hu0) hu1_ne, vPi_neg hp]
        have hUy0 : Ush y0 = y0 ^ 2 := by
          dsimp only [Ush, y0]
          field_simp [hu1_ne]
          ring
        have hv_Uy0 : ((2 * U0 - 2 * U1 : ℤ) : WithTop ℤ) ≤ vExt p (Ush y0) := by
          rw [hUy0, vExt_pow_of_eq hp hv_y0 2, WithTop.coe_le_coe]
          simp only [Nat.cast_ofNat]
          omega
        obtain ⟨y1, hvy1, hvUy1⟩ := hstep y0 (2 * U0 - 2 * U1) hv_y0 hv_Uy0 (by omega)
        obtain ⟨y2, hvy2, hvUy2⟩ := hstep y1 (2 * (2 * U0 - 2 * U1) - 2 * U1) hvy1 hvUy1 (by omega)
        have hv_Uy2 : ((8 * U0 - 14 * U1 : ℤ) : WithTop ℤ) ≤ vExt p (Ush y2) := by
          simpa [show 2 * (2 * (2 * U0 - 2 * U1) - 2 * U1) - 2 * U1 = 8 * U0 - 14 * U1 by ring]
            using hvUy2
        have hv_Wy2 : ((3 * U1 + 1 : ℤ) : WithTop ℤ) ≤ vExt p (Wsh y2) := by
          dsimp only [Wsh]
          have ht0 : ((3 * U1 + 1 : ℤ) : WithTop ℤ) ≤ vExt p w0 := by
            rw [hv_w0, WithTop.coe_le_coe]; exact hW0_ge
          have ht1 : ((3 * U1 + 1 : ℤ) : WithTop ℤ) ≤ vExt p (w1 * y2) := by
            rw [vExt_mul hp, hvw1, hvy2, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
          have ht2 : ((3 * U1 + 1 : ℤ) : WithTop ℤ) ≤ vExt p (w2 * y2 ^ 2) := by
            rw [vExt_mul hp, hvw2, vExt_pow_of_eq hp hvy2 2, ← WithTop.coe_add, WithTop.coe_le_coe]
            simp only [Nat.cast_ofNat]; omega
          have ht3 : ((3 * U1 + 1 : ℤ) : WithTop ℤ) ≤ vExt p (y2 ^ 3) := by
            rw [vExt_pow_of_eq hp hvy2 3, WithTop.coe_le_coe]
            simp only [Nat.cast_ofNat]; omega
          exact le_trans (le_min (le_trans (le_min (le_trans (le_min ht0 ht1)
            (vExt_add_ge hp _ _)) ht2) (vExt_add_ge hp _ _)) ht3) (vExt_add_ge hp _ _)
        have hv_UW : ((8 * U0 - 11 * U1 + 1 : ℤ) : WithTop ℤ) ≤ vExt p (Ush y2 * Wsh y2) :=
          le_trans (WithTop.coe_le_coe.mpr (by omega)) (vExt_mul_ge hp hv_Uy2 hv_Wy2)
        have hEval : (v0 + v1 * y2) ^ 2 =
            y2 * ((c1O : K) + (c2O : K) * y2 + (c3O : K) * y2 ^ 2 + (c4O : K) * y2 ^ 3 + y2 ^ 4)
              - Ush y2 * Wsh y2 := by
          dsimp only [Ush, Wsh]
          linear_combination hE0 + y2 * hE1 + y2 ^ 2 * hE2 + y2 ^ 3 * hE3 + y2 ^ 4 * hE4
        have hv_lhs := vExt_shifted_F hp h2 h43 hvy2 hd_ne
        split_ifs at hv_lhs with hpos
        · have hv_sq : vExt p ((v0 + v1 * y2) ^ 2) = (d : WithTop ℤ) := by
            rw [hEval, vExt_sub_eq_left hp (lt_of_lt_of_le
              (by rw [hv_lhs, WithTop.coe_lt_coe]; omega) hv_UW), hv_lhs]
          exact vExt_sq_ne_odd hp (v0 + v1 * y2) hd_odd hv_sq
        · have hv_sq : vExt p ((v0 + v1 * y2) ^ 2) = ((5 * d : ℤ) : WithTop ℤ) := by
            rw [hEval, vExt_sub_eq_left hp (lt_of_lt_of_le
              (by rw [hv_lhs, WithTop.coe_lt_coe]; omega) hv_UW), hv_lhs]
          have h5d_odd : Odd (5 * d) := by obtain ⟨k, hk⟩ := hd_odd; exact ⟨5 * k + 2, by omega⟩
          exact vExt_sq_ne_odd hp (v0 + v1 * y2) h5d_odd hv_sq
      · -- Case 4: `U1 ≤ -1` odd, `2 * U1 < U0`
        have hU1_odd : Odd U1 := Int.not_even_iff_odd.mp hU1_even
        have h3U1_odd : Odd (3 * U1) := by obtain ⟨k, hk⟩ := hU1_odd; exact ⟨3 * k + 1, by omega⟩
        have h3U1_le_W0 : 3 * U1 ≤ W0 := by
          have h := min_le_left (W0 : WithTop ℤ) (vExt p (v1 ^ 2))
          rw [hv_E2, WithTop.coe_le_coe] at h; exact h
        have h3U1_le_v1sq : ((3 * U1 : ℤ) : WithTop ℤ) ≤ vExt p (v1 ^ 2) := by
          have h := min_le_right (W0 : WithTop ℤ) (vExt p (v1 ^ 2))
          rwa [hv_E2] at h
        have hv1sq_ge : ((3 * U1 + 1 : ℤ) : WithTop ℤ) ≤ vExt p (v1 ^ 2) :=
          vExt_sq_ge_succ_of_ge_odd hp h3U1_le_v1sq h3U1_odd
        have hW0_eq : W0 = 3 * U1 := by
          have hlt : ((3 * U1 : ℤ) : WithTop ℤ) < vExt p (v1 ^ 2) :=
            lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hv1sq_ge
          by_contra hne
          have hgt : ((3 * U1 : ℤ) : WithTop ℤ) < (W0 : WithTop ℤ) :=
            WithTop.coe_lt_coe.mpr (by omega)
          have hmin := lt_min hgt hlt
          rw [hv_E2] at hmin
          exact lt_irrefl _ hmin
        have hv0sq_ge : ((U0 + 3 * U1 : ℤ) : WithTop ℤ) ≤ vExt p (v0 ^ 2) := by
          rw [vExt_of_ne_zero p (pow_ne_zero 2 hv0_ne), vPi_pow hp hv0_ne 2, WithTop.coe_le_coe]
          simp only [Nat.cast_ofNat]; omega
        refine hE1_contra (m := 4 * U1) (by omega) (Or.inr ⟨?_, ?_, ?_⟩)
        · rw [vExt_mul hp, hv_u1, hv_w0, hW0_eq, ← WithTop.coe_add, WithTop.coe_eq_coe]; ring
        · rw [vExt_mul hp, hv_u0, hvw1, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        · rw [mul_assoc, vExt_mul hp, hv_2, WithTop.coe_zero, zero_add]
          exact vExt_mul_gt_of_twice_gt hp hv0sq_ge hv1sq_ge (by omega)

/-- For every Mumford divisor `m` of `FCurve` with `aeval alpha m.U ≠ 0` and every prime `p`
    of `𝓞 K` not associated to `pi2O` or `pi43O`, `vPi p (aeval alpha m.U)` is even. -/
theorem vPi_even_mumford_aeval (m : Mumford FCurve) (hU : Polynomial.aeval alpha m.U ≠ 0)
    (p : 𝓞 K) (hp : Prime p) (h2 : ¬ Associated p pi2O) (h43 : ¬ Associated p pi43O) :
    Even (vPi p (Polynomial.aeval alpha m.U)) := by
  have hdeg := m.degU
  interval_cases hd : m.U.natDegree
  · rw [mumford_deg0_eq_one m hd, map_one, vPi_one hp]
    exact ⟨0, rfl⟩
  · obtain ⟨c, d, hUeq, _, hFeq⟩ := mumford_deg1_spec m hd
    set u0 : K := algebraMap ℚ K c - alpha
    have hu0_eq : Polynomial.aeval alpha m.U = -u0 := by
      rw [hUeq, map_sub, aeval_X, aeval_C]; dsimp only [u0]; ring
    have hu0_ne : u0 ≠ 0 := by intro h0; rw [hu0_eq, h0, neg_zero] at hU; exact hU rfl
    rw [hu0_eq, vPi_neg hp]
    have hq_alpha : alpha ^ 4 + 16 * alpha ^ 3 - 48 * alpha ^ 2 + 48 * alpha - 16 = 0 := by
      have h := qU_eval_alpha
      simp only [qU, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_neg,
        Rat.cast_ofNat] at h
      linear_combination h
    have hd_sq : (algebraMap ℚ K d) ^ 2 =
        u0 * ((c1O : K) + (c2O : K) * u0 + (c3O : K) * u0 ^ 2 + (c4O : K) * u0 ^ 3 + u0 ^ 4) := by
      have hFc : algebraMap ℚ K (FEval c) = (algebraMap ℚ K d) ^ 2 := by
        rw [← map_pow, hFeq]
      rw [← hFc, FEval]
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
      rw [coe_c1O, coe_c2O, coe_c3O, coe_c4O]
      have hc_eq : algebraMap ℚ K c = alpha + u0 := by dsimp only [u0]; ring
      rw [hc_eq]
      linear_combination alpha * hq_alpha
    by_contra hnot_ev
    set U0 : ℤ := vPi p u0
    have hU0_odd : Odd U0 := Int.not_even_iff_odd.mp hnot_ev
    have hU0_ne : U0 ≠ 0 := by obtain ⟨k, hk⟩ := hU0_odd; omega
    have hv_u0 : vExt p u0 = (U0 : WithTop ℤ) := vExt_of_ne_zero p hu0_ne
    have hv_rhs := vExt_shifted_F hp h2 h43 hv_u0 hU0_ne
    rw [← hd_sq] at hv_rhs
    split_ifs at hv_rhs with hpos
    · exact vExt_sq_ne_odd hp (algebraMap ℚ K d) hU0_odd hv_rhs
    · have h5_odd : Odd (5 * U0) := by obtain ⟨k, hk⟩ := hU0_odd; exact ⟨5 * k + 2, by omega⟩
      exact vExt_sq_ne_odd hp (algebraMap ℚ K d) h5_odd hv_rhs
  · obtain ⟨s1, s2, v1, v0, hUeq, _, _, hA, hB⟩ := mumford_deg2_spec m hd
    set s1K : K := algebraMap ℚ K s1
    set s2K : K := algebraMap ℚ K s2
    set v1K : K := algebraMap ℚ K v1
    set v0K : K := algebraMap ℚ K v0
    set w2p : K := s1K + 16
    set w1p : K := s1K ^ 2 + 16 * s1K - s2K - 48
    set w0p : K := s1K ^ 3 + 16 * s1K ^ 2 - 2 * s1K * s2K - 48 * s1K - 16 * s2K + 48 - v1K ^ 2
    set u0 : K := alpha ^ 2 - s1K * alpha + s2K
    set u1 : K := 2 * alpha - s1K
    set v0p : K := v1K * alpha + v0K
    set v1p : K := v1K
    set w0 : K := alpha ^ 3 + w2p * alpha ^ 2 + w1p * alpha + w0p
    set w1 : K := 3 * alpha ^ 2 + 2 * w2p * alpha + w1p
    set w2 : K := 3 * alpha + w2p
    have hu0_eq : Polynomial.aeval alpha m.U = u0 := by
      rw [hUeq, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C]
    rw [hu0_eq] at hU ⊢
    have heqA : v0K ^ 2 - s2K * v1K ^ 2 -
        (-s1K ^ 3 * s2K - 16 * s1K ^ 2 * s2K + 2 * s1K * s2K ^ 2
          + 48 * s1K * s2K + 16 * s2K ^ 2 - 48 * s2K) = 0 := by
      have h := congrArg (algebraMap ℚ K) hA
      simp only [mumfordRemA, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat] at h
      linear_combination h
    have heqB : 2 * v0K * v1K + s1K * v1K ^ 2 -
        (s1K ^ 4 + 16 * s1K ^ 3 - 3 * s1K ^ 2 * s2K - 48 * s1K ^ 2 - 32 * s1K * s2K
          + 48 * s1K + s2K ^ 2 + 48 * s2K - 16) = 0 := by
      have h := congrArg (algebraMap ℚ K) hB
      simp only [mumfordRemB, map_sub, map_add, map_mul, map_pow, map_ofNat] at h
      linear_combination h
    have hq_alpha : alpha ^ 4 + 16 * alpha ^ 3 - 48 * alpha ^ 2 + 48 * alpha - 16 = 0 := by
      have h := qU_eval_alpha
      simp only [qU, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_neg,
        Rat.cast_ofNat] at h
      linear_combination h
    have hE0 : u0 * w0 + v0p ^ 2 = 0 := by
      dsimp only [u0, w0, w2p, w1p, w0p, v0p]
      linear_combination heqA + alpha * heqB + alpha * hq_alpha
    have hE1 : u0 * w1 + u1 * w0 + 2 * v0p * v1p = (c1O : K) := by
      rw [coe_c1O]
      dsimp only [u0, u1, w0, w1, w2p, w1p, w0p, v0p, v1p]
      linear_combination heqB
    have hE2 : u0 * w2 + u1 * w1 + w0 + v1p ^ 2 = (c2O : K) := by
      rw [coe_c2O]
      dsimp only [u0, u1, w0, w1, w2, w2p, w1p, w0p, v1p]
      ring
    have hE3 : u0 + u1 * w2 + w1 = (c3O : K) := by
      rw [coe_c3O]
      dsimp only [u0, u1, w1, w2, w2p, w1p]
      ring
    have hE4 : u1 + w2 = (c4O : K) := by
      rw [coe_c4O]
      dsimp only [u1, w2, w2p]
      ring
    exact vPi_even_mumford_deg2 hp h2 h43 hU hE0 hE1 hE2 hE3 hE4

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
