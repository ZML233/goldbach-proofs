import Conjectures.Goldbach.RoughAverageGcdOfCrossProductDifferences.Moments
open Finset
namespace BoxGcd

noncomputable def tau (d : ℕ) : ℝ := d.divisors.card
noncomputable def avg (Z d : ℕ) : ℝ := ∑ q ∈ Ico Z (2*Z), (Nat.gcd d q : ℝ) / (q : ℝ)
lemma bounded (d Z a : ℕ) (hZ : 1 ≤ Z) (ha : 0 < a) :
    ∑ q ∈ (Ico Z (2*Z)).filter (fun q => Nat.gcd d q = a), Nat.gcd d q ≤ 2*Z := by
  let U := (Ico Z (2*Z)).filter (fun q => Nat.gcd d q = a)
  have H (q : ℕ) (h : q ∈ U) : a ∣ q ∧ Z ≤ q ∧ q < 2*Z := by
    obtain ⟨hq,g⟩ := mem_filter.mp h
    exact ⟨g ▸ Nat.gcd_dvd_right d q,mem_Ico.mp hq⟩
  have C : U.card ≤ (Icc 1 (2*Z/a)).card := by
    apply card_le_card_of_injOn (fun q => q/a)
    · intro q hq
      obtain ⟨dv,lo,hi⟩ := H q hq
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ha).mpr (by
        rw [one_mul];exact Nat.le_of_dvd (by omega) dv),Nat.div_le_div_right hi.le⟩
    · intro q hq p hp eq
      change q/a = p/a at eq
      exact (Nat.mul_div_cancel' (H q hq).1).symm.trans ((congrArg (a * ·) eq).trans
        (Nat.mul_div_cancel' (H p hp).1))
  have E : (∑ q ∈ U, Nat.gcd d q) = ∑ _ ∈ U, a :=
    sum_congr rfl fun q hq => (mem_filter.mp hq).2
  change (∑ q ∈ U, Nat.gcd d q) ≤ _
  rw [E,sum_const,smul_eq_mul]
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at C
  exact (Nat.le_div_iff_mul_le ha).mp C

lemma positiveAvg (d Z : ℕ) (hd : d ≠ 0) (hz : 1 ≤ Z) : avg Z d ≤ 2*tau d := by
  have H (q : ℕ) (_ : q ∈ Ico Z (2*Z)) : Nat.gcd d q ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd⟩
  have S : (∑ q ∈ Ico Z (2*Z), Nat.gcd d q) ≤ d.divisors.card * (2*Z) := by
    rw [← sum_fiberwise_of_maps_to H]
    calc
      _ ≤ ∑ _ ∈ d.divisors, 2*Z := sum_le_sum fun a ha =>
        bounded d Z a hz (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 (Nat.pos_of_ne_zero hd))
      _ = _ := by simp
  have z : (0:ℝ)<Z := by exact_mod_cast (show 0 < Z by omega)
  calc
    avg Z d ≤ ∑ q ∈ Ico Z (2*Z), (Nat.gcd d q : ℝ) / (Z:ℝ) := by
      apply sum_le_sum
      intro q hq
      exact div_le_div_of_nonneg_left (by positivity) z (by exact_mod_cast (mem_Ico.mp hq).1)
    _ ≤ _ := by
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv,div_le_iff₀ z,← Nat.cast_sum]
      unfold tau
      calc
        _ ≤ (d.divisors.card:ℝ)*(2*(Z:ℝ)) := by exact_mod_cast S
        _ = _ := by ring

lemma dd (x y : ℕ) : Nat.dist x y = x-y+(y-x) := rfl
lemma pointAvg (x y Z : ℕ) (hz : 1 ≤ Z) :
    avg Z (Nat.dist x y) ≤ (if x=y then (Z:ℝ) else 0) + 2*tau (Nat.dist x y) := by
  by_cases h : x=y
  · subst y
    rw [Nat.dist_eq_zero rfl,ite_eq_left rfl]
    have E : avg Z 0 = ∑ _ ∈ Ico Z (2*Z), (1:ℝ) := by
      apply sum_congr rfl
      intro q hq
      have H := (mem_Ico.mp hq).1
      have : 0 < q := by omega
      rw [Nat.gcd_zero_left,div_self (by positivity)]
    rw [E,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,show 2*Z-Z=Z by omega]
    unfold tau; exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right h, zero_add]
    apply positiveAvg _ _ _ hz
    rw [dd];omega

end BoxGcd
