import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Statistics

open Finset ProductiveT70 KcShiftP71.TypeI
noncomputable section
namespace OppositeT75

private lemma cmp75 {L g S p q A B u v : ℝ}
    (hL : 1 ≤ L) (hg : L ≤ g) (hs : 0 ≤ S) (hs' : S ≤ L)
    (hp : 0 < p) (hA : 0 ≤ A) (hAp : A ≤ p) (hB : 0 ≤ B) (hBq : B ≤ q)
    (hb : |q-p| * L ≤ p/50)
    (hu : |u-g*A| ≤ 0.25*A) (hv : |v-g*B| ≤ 0.25*B) :
    |S*A/p - S*B/q| ≤ L ∧ |S*A/p - S*B/q| ≤ 0.75 + |u-v| / p := by
  have hdist : |q-p| ≤ p/50 :=
    (le_mul_of_one_le_right (abs_nonneg _) hL).trans hb
  have hq : 0 < q := by linarith [(abs_le.mp hdist).1]
  have hq' : q ≤ 1.02*p := by linarith [(abs_le.mp hdist).2]
  have h1 : S*A/p ≤ S := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hAp hs)
  have h2 : S*B/q ≤ S := (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hBq hs)
  have h3 : 0 ≤ S*A/p := by positivity
  have h4 : 0 ≤ S*B/q := by positivity
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,?_⟩
  have hw : |g*A-g*B| ≤ 0.25*A + 0.25*B + |u-v| := by
    rw [abs_le]
    have hu' := abs_le.mp hu
    have hv' := abs_le.mp hv
    constructor <;> linarith [le_abs_self (u-v), neg_le_abs (u-v)]
  have hvw : |S*A-S*B| ≤ 0.25*A + 0.25*B + |u-v| := by
    refine le_trans ?_ hw
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (hs.trans (hs'.trans hg))]
    exact mul_le_mul_of_nonneg_right (hs'.trans hg) (abs_nonneg _)
  have he : |S*B/q*(q-p)| ≤ p/50 := by
    rw [abs_mul,abs_of_nonneg h4,mul_comm]
    exact (mul_le_mul_of_nonneg_left (h2.trans hs') (abs_nonneg _)).trans hb
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [show (0.75 + |u-v| / p) * p = 0.75*p + |u-v| by field_simp]
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp,
    show (S*A/p - S*B/q)*p = S*A - S*B + S*B/q*(q-p) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  linarith

private lemma log75 {z y : ℝ} (hz : 100 ≤ z)
    (h1 : z-2 ≤ y) (h2 : y ≤ 1.21*z+2) :
    |Real.log y - Real.log z| ≤ 0.25 := by
  have hp : 0 < z := by linarith
  have hq : 0 < y := by linarith
  have up : Real.log y - Real.log z ≤ 0.25 := by
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith
  have lo : Real.log z - Real.log y ≤ 0.25 := by
    rw [← Real.log_div hp.ne' hq.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hq]
    linarith
  exact abs_le.mpr ⟨by linarith,up⟩

private lemma range75 {W p : ℕ} {r : Bool} {z : ℝ} (hz : 0 ≤ z)
    (hp : p ∈ band W r z (1.1*z)) : z ≤ p ∧ (p:ℝ) ≤ 1.1*z := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  exact ⟨((Nat.floor_lt hz).mp h1).le,
    (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))⟩

private lemma term75 {W X a : ℕ} {r s : Bool} (hX : 100 ≤ X) (ha : 1 ≤ a)
    {p q : ℕ} (hz : (p,q) ∈ pairs W X r s) :
    |Real.log (nq (signed r s) a (p*q)) - Real.log ((a:ℝ)*X)| ≤ 0.25 := by
  have hx : (100:ℝ) ≤ X := by exact_mod_cast hX
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hx' : (0:ℝ) < X := by linarith
  have ll : 100 ≤ (a:ℝ)*X := hx.trans (le_mul_of_one_le_left (by positivity) ha')
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  have hu : 0 ≤ firstBase X := by unfold firstBase; positivity
  have hv : 0 ≤ lastBase X := by unfold lastBase; positivity
  obtain ⟨hp1,hp2⟩ := range75 hu hp
  obtain ⟨hq1,hq2⟩ := range75 hv hq
  have he : firstBase X * lastBase X = (X:ℝ) := by
    unfold firstBase lastBase
    rw [← Real.rpow_add hx']
    norm_num
  have hl : (a:ℝ)*X ≤ a * ((p:ℝ)*q) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← he]
    exact mul_le_mul hp1 hq1 hv (by positivity)
  have hh : (a:ℝ) * ((p:ℝ)*q) ≤ 1.21*(a* (X:ℝ)) := by
    calc
      _ ≤ (a:ℝ) * ((1.1*firstBase X)*(1.1*lastBase X)) := by gcongr
      _ = 1.21*((a:ℝ) * (firstBase X*lastBase X)) := by ring
      _ = _ := by rw [he]
  have hn : (-2:ℝ) ≤ (signed r s:ℝ) ∧ (signed r s:ℝ) ≤ 2 := by
    unfold signed
    split <;> norm_num
  have hn0 : 0 ≤ (a:ℝ)*(p*q:ℕ) + (signed r s:ℝ) := by
    push_cast
    linarith [hn.1]
  have hn1 : (0:ℤ) ≤ (a:ℤ)*(p*q:ℕ) + signed r s := by exact_mod_cast hn0
  have hn2 : (nq (signed r s) a (p*q) : ℤ) = (a:ℤ)*(p*q:ℕ) + signed r s :=
    Int.toNat_of_nonneg hn1
  have hn3 : (nq (signed r s) a (p*q) : ℝ) = (a:ℝ)*(p*q:ℕ) + (signed r s:ℝ) := by
    exact_mod_cast hn2
  push_cast at hn3
  apply log75 ll <;> linarith [hn.1,hn.2]

private lemma weighted75 {W X a : ℕ} (r s : Bool) (hX : 100 ≤ X) (ha : 1 ≤ a) :
    |weighted W X r s a - Real.log ((a:ℝ)*X) * (hits W X r s a).card| ≤
      0.25*(hits W X r s a).card := by
  have he (z : ℕ × ℕ) :
      nq (signed r s) a (z.1*z.2) = if r = s then a*z.1*z.2-2 else a*z.1*z.2+2 := by
    unfold nq signed
    split <;> rw [← Nat.cast_mul, ← mul_assoc] <;> omega
  have hw : weighted W X r s a =
      ∑ z ∈ hits W X r s a, Real.log (nq (signed r s) a (z.1*z.2)) := by
    unfold weighted hits
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by rw [he z]
  have hsum (t : ℝ) : t*((hits W X r s a).card:ℝ) = ∑ _z ∈ hits W X r s a, t := by
    simp [mul_comm]
  rw [hw, hsum, ← sum_sub_distrib, hsum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  rintro ⟨p,q⟩ hpq
  exact term75 hX ha (mem_filter.mp hpq).1

theorem normalize75 : Normalize75 := by
  intro W X a r hW hX ha hf hl hd
  have hw : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hx : (100:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have hL : 1 ≤ Real.log X := by
    apply (Real.le_log_iff_exp_le hx0).mpr
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ Real.log X := by linarith
  have hg : Real.log X ≤ Real.log ((a:ℝ)*X) :=
    Real.log_le_log hx0 (le_mul_of_one_le_left hx0.le (by exact_mod_cast ha))
  have hs : Real.log X * W.totient / W ≤ Real.log X := by
    apply (div_le_iff₀ hw).mpr
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le W)) hL0
  have hp : 0 < ((pairs W X r r).card:ℝ) := by
    rw [pairs, card_product, Nat.cast_mul]
    exact mul_pos hf hl
  have hcard (s : Bool) : ((hits W X r s a).card:ℝ) ≤ (pairs W X r s).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hb : |((pairs W X r (!r)).card:ℝ) - (pairs W X r r).card| * Real.log X ≤
      (pairs W X r r).card / (50:ℝ) := by
    simp only [pairs, card_product, Nat.cast_mul]
    rw [← mul_sub, abs_mul, abs_of_pos hf, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd hf.le
  exact cmp75 hL hg (by positivity : 0 ≤ Real.log X * W.totient / W) hs hp
    (by positivity) (hcard r) (by positivity) (hcard (!r)) hb
    (weighted75 r r hX ha) (weighted75 r (!r) hX ha)

end OppositeT75
end
