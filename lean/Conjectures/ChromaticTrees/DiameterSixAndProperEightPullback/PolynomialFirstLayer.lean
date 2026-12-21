module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.PolynomialOperator
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

section

public section

noncomputable section

namespace DiameterSix
open Polynomial
open scoped BigOperators Polynomial

section InitialLayer

variable {R : Type*} [CommRing R]

private theorem splitVanishingFactors (s : Multiset (PowerSeries R))
    (hz : ∀ f ∈ s, PowerSeries.constantCoeff (R := R) f = 0) :
    ∃ g : PowerSeries R, s.prod = g * PowerSeries.X ^ s.card ∧
      PowerSeries.constantCoeff (R := R) g = (s.map (fun f => PowerSeries.coeff (R := R) 1 f)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons f s ih =>
    have hf := hz f (Multiset.mem_cons_self f s)
    obtain ⟨g, hg, hcoeff⟩ := ih (fun u hu => hz u (Multiset.mem_cons_of_mem hu))
    let g₁ := PowerSeries.mk fun j => PowerSeries.coeff (R := R) (j+1) f
    have hf' : f = g₁ * PowerSeries.X := by simpa only [hf, map_zero, add_zero]
      using PowerSeries.eq_shift_mul_X_add_const f
    refine ⟨g₁ * g, ?_, ?_⟩
    · rw [Multiset.prod_cons, Multiset.card_cons, pow_succ, hg, hf']
      ac_rfl
    · rw [map_mul, hcoeff, Multiset.map_cons, Multiset.prod_cons]
      congr 1


theorem firstProductLayer (background : PowerSeries R) (s : Multiset (PowerSeries R))
    (hz : ∀ f ∈ s, PowerSeries.constantCoeff (R := R) f = 0) :
    PowerSeries.coeff (R := R) s.card (background * s.prod) =
      PowerSeries.constantCoeff (R := R) background * (s.map (fun f => PowerSeries.coeff (R := R) 1 f)).prod := by
  obtain ⟨g, hg, hc⟩ := splitVanishingFactors s hz
  rw [hg, ← mul_assoc]
  simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hc]
    using PowerSeries.coeff_mul_X_pow (background * g) s.card 0


theorem clusterRatioFirst (eta W : PowerSeries R) (b : R)
    (hratio : W * (1 + PowerSeries.X * PowerSeries.C (R := R) b) =
      1 + PowerSeries.X * eta * PowerSeries.C (R := R) b) :
    PowerSeries.constantCoeff (R := R) W = 1 ∧
      PowerSeries.coeff (R := R) 1 W = (PowerSeries.constantCoeff (R := R) eta - 1) * b := by
  have h0 : PowerSeries.constantCoeff (R := R) W = 1 := by
    simpa using congrArg (PowerSeries.constantCoeff (R := R)) hratio
  refine ⟨h0, ?_⟩
  have h1 := congrArg (PowerSeries.coeff (R := R) 1) hratio
  simp [PowerSeries.coeff_one_mul, PowerSeries.coeff_C, h0] at h1
  rw [sub_mul, one_mul, eq_sub_iff_add_eq]
  simpa [mul_comm] using h1

private theorem unitProductFirst (s : Multiset (PowerSeries R))
    (h : ∀ f ∈ s, PowerSeries.constantCoeff (R := R) f = 1) :
    PowerSeries.constantCoeff (R := R) s.prod = 1 ∧
    PowerSeries.coeff (R := R) 1 s.prod = (s.map (fun f => PowerSeries.coeff (R := R) 1 f)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    have hf := h f (Multiset.mem_cons_self f s)
    obtain ⟨hs0, hs1⟩ := ih (fun g hg => h g (Multiset.mem_cons_of_mem hg))
    simp [PowerSeries.coeff_one_mul, hf, hs0, hs1]


theorem wingRatioFirst (s : Multiset R) (eta : PowerSeries R) (w : R → PowerSeries R)
    (hw : ∀ b ∈ s, w b * (1 + PowerSeries.X * PowerSeries.C (R := R) b) =
      1 + PowerSeries.X * eta * PowerSeries.C (R := R) b) :
    PowerSeries.constantCoeff (R := R) (s.map w).prod = 1 ∧
      PowerSeries.coeff (R := R) 1 (s.map w).prod =
        (PowerSeries.constantCoeff (R := R) eta - 1) * s.sum := by
  have h0 (f) (hf : f ∈ s.map w) : PowerSeries.constantCoeff (R := R) f = 1 := by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hf
    exact (clusterRatioFirst eta _ b (hw b hb)).1
  obtain ⟨hp, h1⟩ := unitProductFirst _ h0
  refine ⟨hp, ?_⟩
  rw [h1, Multiset.map_map]
  trans (s.map (fun b => (PowerSeries.constantCoeff (R := R) eta - 1) * b)).sum
  · congr 1
    apply Multiset.map_congr rfl
    intro b hb
    exact (clusterRatioFirst eta _ b (hw b hb)).2
  · rw [Multiset.sum_map_mul_left, Multiset.map_id']

private theorem unitPowerFirst (g : PowerSeries R) (hg : PowerSeries.constantCoeff (R := R) g = 1)
    (k : ℕ) : PowerSeries.coeff (R := R) 1 (g ^ k) = (k : R) * PowerSeries.coeff (R := R) 1 g := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, PowerSeries.coeff_one_mul, hg, ih, Nat.cast_succ, add_mul]


theorem resonantWingFirst (A W : PowerSeries R) (c : R) (k : ℕ)
    (hW : PowerSeries.constantCoeff (R := R) W = 1) :
    let f := 1 - (1 - PowerSeries.X * A) * (1 + PowerSeries.X * PowerSeries.C (R := R) c)^k * W
    PowerSeries.constantCoeff (R := R) f = 0 ∧
    PowerSeries.coeff (R := R) 1 f = PowerSeries.constantCoeff (R := R) A - (k : R) * c -
      PowerSeries.coeff (R := R) 1 W := by
  have hg : PowerSeries.constantCoeff (R := R) (1 + PowerSeries.X * PowerSeries.C (R := R) c) = 1 := by simp
  dsimp only
  constructor
  · simp [hW]
  · simp [PowerSeries.coeff_one_mul, unitPowerFirst _ hg, PowerSeries.coeff_C, hW]
    abel

end InitialLayer

section Measurement

variable {K α : Type*} [Field K]

private theorem factoredProductLayer (s : Multiset α) (bg : PowerSeries K[X])
    (f : α → PowerSeries K[X]) (scale root : α → K)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (R := K[X]) (f i) = 0 ∧
      PowerSeries.coeff (R := K[X]) 1 (f i) = C (scale i) * (X - C (root i))) :
    PowerSeries.coeff (R := K[X]) s.card (bg * (s.map f).prod) =
      PowerSeries.constantCoeff (R := K[X]) bg * C ((s.map scale).prod) *
      wingPolynomial (s.map root) := by
  have hz (g) (hg : g ∈ s.map f) : PowerSeries.constantCoeff (R := K[X]) g = 0 := by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hg
    exact (hf i hi).1
  have h := firstProductLayer bg (s.map f) hz
  rw [Multiset.card_map, Multiset.map_map] at h
  rw [h, mul_assoc]
  congr 1
  trans (s.map (fun i => C (scale i) * (X - C (root i)))).prod
  · congr 1
    apply Multiset.map_congr rfl
    exact fun i hi => (hf i hi).2
  · simp only [Multiset.prod_map_mul, map_multiset_prod, wingPolynomial, Multiset.map_map,
      Function.comp_def]


theorem twoColourTaylorLayer (s : Multiset α) (bgLeft bgRight : PowerSeries K[X])
    (left right : α → PowerSeries K[X]) (scale rootLeft rootRight : α → K)
    (knownLeft knownRight unknown : Multiset K) (lam delta : K)
    (hLeft : ∀ i ∈ s, PowerSeries.constantCoeff (R := K[X]) (left i) = 0 ∧
      PowerSeries.coeff (R := K[X]) 1 (left i) = C (scale i) * (X - C (rootLeft i)))
    (hRight : ∀ i ∈ s, PowerSeries.constantCoeff (R := K[X]) (right i) = 0 ∧
      PowerSeries.coeff (R := K[X]) 1 (right i) = C (scale i) * (X - C (rootRight i)))
    (hL : s.map rootLeft = knownLeft + unknown)
    (hR : s.map rootRight = knownRight + unknown.map (fun a => a + delta))
    (hbg : PowerSeries.constantCoeff (R := K[X]) bgRight = C lam * PowerSeries.constantCoeff (R := K[X]) bgLeft) :
    PowerSeries.coeff (R := K[X]) s.card (bgLeft * (s.map left).prod - bgRight * (s.map right).prod) =
      PowerSeries.constantCoeff (R := K[X]) bgLeft * C ((s.map scale).prod) *
        twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight) lam delta
          (wingPolynomial unknown) := by
  rw [map_sub, factoredProductLayer s bgLeft left scale rootLeft hLeft,
    factoredProductLayer s bgRight right scale rootRight hRight, hL, hR,
    wingPolynomial_add, wingPolynomial_add, ← wingPolynomial_shift, hbg, twoColourOperator]
  ring

end Measurement

end DiameterSix
end
end
end
