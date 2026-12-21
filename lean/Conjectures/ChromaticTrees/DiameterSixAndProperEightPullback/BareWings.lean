module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.BarePools
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

section

public section

namespace DiameterSix.BareWings
open Finset DiameterSix.Series
open scoped BigOperators
noncomputable section


theorem recover_bare_pools {s : ℕ} (hs : 0 < s) (F G : Fin s → Multiset ℕ)
    (hLow : ∀ (ρ : ℕ → PS) (j : ℕ), 0 < j → j < s →
      elementary (fun i => ((F i).map ρ).sum) j = elementary (fun i => ((G i).map ρ).sum) j)
    (hSteiner : (∏ i : Fin s, (1 - (poolPoly (F i) : PS)⁻¹)) =
                (∏ i : Fin s, (1 - (poolPoly (G i) : PS)⁻¹))) :
    Finset.univ.val.map F = Finset.univ.val.map G := by
  have ht := bare_wing_series_multiset hs (fun i => poolLog (F i)) (fun i => poolLog (G i))
    (fun i => poolLog_constant _) (fun i => poolLog_constant _)
    (hLow clusterLog) (by simpa only [pool_negativeExp] using hSteiner)
  apply Multiset.map_injective poolLog_injective
  simpa only [Multiset.map_map, Function.comp_def] using ht


abbrev starMoment {s : ℕ} (F : Fin s → Multiset ℕ) (j : ℕ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.bind₁ (fun i => ((F i).map MvPolynomial.X).sum)
    (MvPolynomial.esymm (Fin s) ℚ j)

private theorem starMoment_eval {s : ℕ} (F : Fin s → Multiset ℕ) (ρ : ℕ → PS) (j : ℕ) :
    MvPolynomial.aeval ρ (starMoment F j) = elementary (fun i => ((F i).map ρ).sum) j := by
  simp [starMoment, elementary, MvPolynomial.aeval_bind₁, map_multiset_sum, Multiset.map_map,
    Function.comp_def]

abbrev totalWingProduct {s : ℕ} (F : Fin s → Multiset ℕ) : Polynomial ℚ :=
  ∏ i, poolPoly (F i)

abbrev steinerWingProduct {s : ℕ} (F : Fin s → Multiset ℕ) : Polynomial ℚ :=
  ∏ i, (poolPoly (F i) - 1)

private def normalizedProduct {s : ℕ} (F : Fin s → Multiset ℕ) : PS :=
  ∏ i, (1 - (poolPoly (F i) : PS)⁻¹)

private theorem pool_nonzero (H : Multiset ℕ) : poolPoly H ≠ 0 := by
  intro he
  have h1 := pool_constant H
  simp [he] at h1

private theorem total_nonzero {s : ℕ} (F : Fin s → Multiset ℕ) : totalWingProduct F ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pool_nonzero (F i))

private theorem clear_normalized {s : ℕ} (F : Fin s → Multiset ℕ) :
    normalizedProduct F * (totalWingProduct F : PS) = (steinerWingProduct F : PS) := by
  let emb : Polynomial ℚ →+* PS := Polynomial.coeToPowerSeries.ringHom
  change (∏ i, (1 - (poolPoly (F i) : PS)⁻¹)) * emb (∏ i, poolPoly (F i)) =
    emb (∏ i, (poolPoly (F i) - 1))
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (1 - (poolPoly (F i) : PS)⁻¹) * (poolPoly (F i) : PS) = _
  rw [sub_mul, one_mul, MvPowerSeries.inv_mul_cancel _ (by change cc _ ≠ 0; rw [pool_constant]; norm_num)]
  simp [emb]


theorem recover_bare_and_center {s : ℕ} (hs : 0 < s) (F G : Fin s → Multiset ℕ)
    (C D : Multiset ℕ)
    (hLow : ∀ j, 0 < j → j < s → starMoment F j = starMoment G j)
    (hTotal : poolPoly C * totalWingProduct F = poolPoly D * totalWingProduct G)
    (hSteiner : poolPoly C * steinerWingProduct F = poolPoly D * steinerWingProduct G) :
    Finset.univ.val.map F = Finset.univ.val.map G ∧ C = D := by
  classical
  have hcross : steinerWingProduct F * totalWingProduct G =
      steinerWingProduct G * totalWingProduct F := by
    apply mul_left_cancel₀ (pool_nonzero C)
    linear_combination totalWingProduct G * hSteiner - steinerWingProduct G * hTotal
  have hnorm : normalizedProduct F = normalizedProduct G := by
    have hne (Y : Fin s → Multiset ℕ) : (totalWingProduct Y : PS) ≠ 0 :=
      fun h => total_nonzero Y (Polynomial.coe_eq_zero_iff.mp h)
    apply mul_right_cancel₀ (mul_ne_zero (hne F) (hne G))
    have hc := congrArg (fun p : Polynomial ℚ => (p : PS)) hcross
    simp only [Polynomial.coe_mul] at hc
    calc
      _ = (normalizedProduct F * (totalWingProduct F : PS)) * (totalWingProduct G : PS) := by ring
      _ = (normalizedProduct G * (totalWingProduct G : PS)) * (totalWingProduct F : PS) := by
        rw [clear_normalized, clear_normalized, hc]
      _ = _ := by ring
  have hfamily := recover_bare_pools hs F G (fun ρ j hj hj' => by
    simpa only [starMoment_eval] using congrArg (MvPolynomial.aeval ρ) (hLow j hj hj')) hnorm
  have hden : totalWingProduct F = totalWingProduct G := by
    simpa [totalWingProduct, Finset.prod, Multiset.map_map, Function.comp_def] using
      congrArg (fun t : Multiset (Multiset ℕ) => (t.map poolPoly).prod) hfamily
  rw [← hden] at hTotal
  exact ⟨hfamily, poolPoly_injective (mul_right_cancel₀ (total_nonzero F) hTotal)⟩

end
end DiameterSix.BareWings
end
end
