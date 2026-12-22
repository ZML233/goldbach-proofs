import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.B02Dyadic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A030Affine

/-
SPDX-License-Identifier: Apache-2.0
A square-root-smooth integer has large-prime part equal to one.
The forms n, n-1 and n-2 give the required centers with no endpoint loss.
-/

open Filter Finset Topology ShiftAffine
open scoped Classical
noncomputable section
namespace TripleDensity

theorem rough_iff {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : 0 < n) :
    rough (Real.sqrt X) n = 1 ↔ smooth X n := by
  constructor
  · intro he p hp hd
    have hu : (p:ℝ) ≤ Real.sqrt X := by
      by_contra! hg
      have hm : p ∈ n.primeFactors.filter (fun q : ℕ => Real.sqrt X < (q:ℝ)) := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩, hg⟩
      have hpow : p ∣ p ^ n.factorization p :=
        dvd_pow_self _ (hp.factorization_pos_of_dvd hn.ne' hd).ne'
      have hdiv : p ∣ rough (Real.sqrt X) n :=
        hpow.trans (dvd_prod_of_mem (fun q => q ^ n.factorization q) hm)
      rw [he] at hdiv
      exact hp.ne_one (Nat.eq_one_of_dvd_one hdiv)
    simpa using (Real.le_sqrt (Nat.cast_nonneg p) hX).mp hu
  · intro h
    have he : n.primeFactors.filter (fun p : ℕ => Real.sqrt X < (p:ℝ)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hd,hl⟩ := mem_filter.mp hp
      obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hd
      exact hl.not_ge ((Real.le_sqrt (Nat.cast_nonneg p) hX).mpr
        (by simpa using h p hp' hd'))
    rw [rough, he, prod_empty]

def slopes (_ : Fin 3) : ℕ := 1
def shifts (i : Fin 3) : ℤ := -(i.val : ℤ)

theorem affine_forms : Forms slopes shifts := by
  refine ⟨by decide, fun _ => Nat.zero_lt_one, ?_⟩
  intro i j h
  apply Fin.ext
  simpa [beta, slopes, shifts] using h

theorem affine_value (i : Fin 3) (n : ℕ) :
    lin (slopes i) (shifts i) n = n - i.val := by
  simp only [lin, slopes, shifts, Nat.cast_one, one_mul]
  omega

theorem constant_weight : Weight 1 (fun _ => 1) :=
  ⟨fun _ => rfl, fun _ => by simp⟩

theorem band_interval {X : ℝ} (hx : 0 < X) :
    IntervalPoints (X/2) X (band X) := by
  have hu : 0 ≤ X / 2 := by positivity
  constructor
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    exact ⟨((Nat.floor_lt hu).mp hl).le, (Nat.le_floor_iff hx.le).mp hr⟩
  · intro n hl hr
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hu).mpr hl, Nat.le_floor hr.le⟩

/-- The square root is allowed at all three sites on this scale. -/
theorem admissible : ∀ᶠ X : ℝ in atTop,
    Real.exp ((Real.log (X/2)) ^ (1/2:ℝ)) ≤ Real.sqrt X ∧ Real.sqrt X ≤ X/2 := by
  have ht : Tendsto (fun X : ℝ => X/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 4] with X hx hl
  change 4 ≤ Real.log (X/2) at hl
  have hx' : 0 < X/2 := by linarith
  constructor
  · have hu : Real.sqrt (Real.log (X/2)) ≤ Real.log (X/2)/2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    rw [sq, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr (show _ ≤ Real.log (X/2) by linarith)) ?_
    rw [Real.exp_log hx']
    linarith
  · rw [Real.sqrt_le_iff]
    constructor <;> nlinarith

end TripleDensity
end
