import Conjectures.Erdos.P451.Defs

/-!
Integer frequency labels and the support bound for Erdős 451.
Reference: Adam Henriksson, Short intervals for the prime avoidance problem
of Erdős (13 December 2026), §3, first paragraph of the proof of Lemma 4,
and §4, the support estimate preceding (7).
https://zenodo.org/records/25166155/files/Erdos-451-short-intervals.pdf
-/

noncomputable section
namespace Erdos451
open Filter Finset Real

variable {P : Finset ℕ}

private def freqDen (S : Finset ↥P) : ℕ := ∏ p ∈ S, p.val

private def freqLabel (S : Finset ↥P) (R : ℕ) (h : Freq P) : ℤ :=
  (∑ p ∈ S, (freqDen (S.erase p) : ℤ) * R * (h p).valMinAbs) -
    (freqDen S : ℤ) * round (theta R h)

private theorem freqDen_factor {S : Finset ↥P} {p : ↥P} (hm : p ∈ S) :
    freqDen S = freqDen (S.erase p) * p.val :=
  (S.prod_erase_mul (fun q : ↥P => q.val) hm).symm

private theorem freqDen_mod {S : Finset ↥P} {p : ↥P} (hm : p ∈ S) :
    (freqDen S : ZMod p.val) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, freqDen_factor hm]
  exact dvd_mul_left _ _

private theorem freqLabel_mod (S : Finset ↥P) (R : ℕ) (h : Freq P)
    (p : ↥P) (hm : p ∈ S) :
    (freqLabel S R h : ZMod p.val) =
      (freqDen (S.erase p) : ZMod p.val) * R * h p := by
  unfold freqLabel
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    freqDen_mod hm, zero_mul, sub_zero]
  rw [sum_eq_single_of_mem p hm]
  · rw [ZMod.coe_valMinAbs]
  · intro q _ hq
    rw [freqDen_mod (mem_erase.mpr ⟨Ne.symm hq, hm⟩), zero_mul, zero_mul]

private theorem freqLabel_unit (S : Finset ↥P) (R : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hc : ∀ p ∈ P, Nat.Coprime p R) (p : ↥P) :
    IsUnit ((freqDen (S.erase p) : ZMod p.val) * R) := by
  apply IsUnit.mul
  · apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hp _ q.property) (hp _ p.property)).mpr
    exact fun h => (mem_erase.mp hq).1 (Subtype.ext h)
  · exact (ZMod.isUnit_iff_coprime _ _).mpr (hc _ p.property).symm

/- The same label works with any set containing all nonzero coordinates. -/
private theorem freqLabel_cast (S : Finset ↥P) (R : ℕ) (h : Freq P)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p : ↥P, p ∉ S → h p = 0) :
    (freqLabel S R h : ℝ) =
      (freqDen S : ℝ) * (theta R h - (round (theta R h) : ℝ)) := by
  have ht : theta R h =
      (R : ℝ) * ∑ p ∈ S, ((h p).valMinAbs : ℝ) / (p.val : ℝ) := by
    unfold theta
    congr 1
    symm
    refine sum_subset (subset_univ _) ?_
    intro p _ hps
    simp [hs p hps, ZMod.valMinAbs_zero]
  unfold freqLabel
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [mul_sub]
  congr 1
  rw [ht, ← mul_assoc, mul_sum]
  refine sum_congr rfl ?_
  intro p hm
  have hn : (p.val : ℝ) ≠ 0 := by exact_mod_cast (hp _ p.property).ne_zero
  rw [freqDen_factor hm, Nat.cast_mul]
  field_simp

private theorem freqLabel_norm (S : Finset ↥P) (R : ℕ) (h : Freq P)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p : ↥P, p ∉ S → h p = 0) :
    ‖freqLabel S R h‖ = (freqDen S : ℝ) * gap (theta R h) := by
  rw [Int.norm_eq_abs, freqLabel_cast S R h hp hs, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  rfl

theorem frequency_labels (P : Finset ℕ) (R : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hc : ∀ p ∈ P, Nat.Coprime p R) :
    ∃ z : Freq P → ℤ, Function.Injective z ∧
      (∀ h, ‖z h‖ = (pp P : ℝ) * gap (theta R h)) ∧
      (∀ p : ↥P, ∃ c : ℤ, ∀ h, (p.val : ℤ) ∣ z h - c * (h p).valMinAbs) := by
  refine ⟨freqLabel univ R, ?_, ?_, ?_⟩
  · intro h g hzg
    funext p
    apply (freqLabel_unit univ R hp hc p).mul_left_cancel
    rw [← freqLabel_mod univ R h p (mem_univ _), ← freqLabel_mod univ R g p (mem_univ _),
      hzg]
  · intro h
    have hd : freqDen (P := P) univ = pp P := P.prod_attach (fun p => p)
    rw [freqLabel_norm univ R h hp (by simp), hd]
  · intro p
    refine ⟨(freqDen (univ.erase p) : ℤ) * R, fun h => ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      freqLabel_mod univ R h p (mem_univ _)]
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs, sub_self]

theorem support_many (k : ℕ) (hk : 2 ≤ k) (P : Finset ℕ) (R : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, p < 2 * k)
    (hc : ∀ p ∈ P, Nat.Coprime p R) (η : ℝ) (h : Freq P)
    (hne : h ≠ 0) (hn : gap (theta R h) ≤ exp (-η * k)) :
    η * scale k ≤ (supportSize h : ℝ) := by
  let S := univ.filter fun p : ↥P => h p ≠ 0
  have hs : ∀ p : ↥P, p ∉ S → h p = 0 := by simp [S]
  have hnz : freqLabel S R h ≠ 0 := by
    intro he
    apply hne
    funext p
    by_cases hm : p ∈ S
    · change h p = 0
      apply (freqLabel_unit S R hp hc p).mul_left_cancel
      rw [← freqLabel_mod S R h p hm, he, Int.cast_zero, mul_zero]
    · exact hs p hm
  have hone : (1 : ℝ) ≤ ‖freqLabel S R h‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hnz
  rw [freqLabel_norm S R h hp hs] at hone
  have hd : exp (η * k) ≤ (freqDen S : ℝ) := by
    have hh := hone.trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    rwa [neg_mul, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)] at hh
  have hlog : 0 < log (2 * (k : ℝ)) := by
    apply Real.log_pos
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [scale, ← mul_div_assoc, div_le_iff₀ hlog]
  calc
    η * k ≤ log (freqDen S : ℝ) :=
      (Real.le_log_iff_exp_le ((exp_pos _).trans_le hd)).mpr hd
    _ = ∑ p ∈ S, log (p.val : ℝ) := by
      rw [freqDen, Nat.cast_prod]
      exact Real.log_prod fun p _ => by exact_mod_cast (hp _ p.property).ne_zero
    _ ≤ ∑ _p ∈ S, log (2 * (k : ℝ)) := by
      refine sum_le_sum fun p _ => Real.log_le_log ?_ ?_
      · exact_mod_cast (hp _ p.property).pos
      · exact_mod_cast (hu _ p.property).le
    _ = (supportSize h : ℝ) * log (2 * (k : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      rfl

end Erdos451
