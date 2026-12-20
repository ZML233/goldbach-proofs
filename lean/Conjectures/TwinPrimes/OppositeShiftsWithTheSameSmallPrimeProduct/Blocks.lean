import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.ErrorBound
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Statistics
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.LocalEstimate

open ProductiveT70
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def boxW (W m : ℕ) (L : ℝ) := Fintype.piFinset fun i : Fin m =>
  band W true (Y m L i) (width m * Y m L i)

variable {W m X : ℕ} {L : ℝ} {a : Fin m → ℕ}

lemma as_mod {b : ℕ} (hw : 2 ≤ W) (h : b % W = 1) : b ≡ 1 [MOD W] := by
  rw [Nat.ModEq,h,Nat.mod_eq_of_lt (show 1 < W by omega)]

lemma boxW_sub (hw : 2 ≤ W) (h3 : 3 ∣ W) : boxW W m L ⊆ box m L := by
  intro a ha
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨hi,hmod⟩ := mem_filter.mp (Fintype.mem_piFinset.mp ha i)
  have ht := (as_mod hw hmod).of_dvd h3
  exact mem_filter.mpr ⟨hi,ht⟩

lemma mult_res (hw : 2 ≤ W) (ha : a ∈ boxW W m L) : mult a % W = 1 := by
  have h (i : Fin m) : a i % W = 1 := (mem_filter.mp (Fintype.mem_piFinset.mp ha i)).2
  rw [mult,prod_nat_mod]
  simp only [h,prod_const_one,Nat.mod_eq_of_lt (show 1 < W by omega)]

lemma mult_odd (hw : 2 ≤ W) (h2 : 2 ∣ W) (ha : a ∈ boxW W m L) :
    (mult a).Coprime 2 := by
  have h := (as_mod hw (mult_res hw ha)).of_dvd h2
  rw [Nat.Coprime,h.gcd_eq]
  simp

lemma mult_aset (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) :
    mult a ∈ Aset71 m (lam m L) := by
  classical
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mult_mem hm hL ha)
  exact mem_filter.mpr ⟨h₁,h₂⟩

lemma boxW_prod {c : ℝ} (hm : 1 ≤ m) (hc : 0 < c) (hL : 2 ≤ L)
    (hs : ∀ i : Fin m, c * Y m L i ≤
      ((band W true (Y m L i) (width m * Y m L i)).card:ℝ) *
      ((exponent m i.val:ℝ) * Real.log L)) :
    c^m * L ^ total m ≤ ((boxW W m L).card:ℝ) *
      ((∏ i : Fin m, (exponent m i.val:ℝ)) * Real.log L ^ m) := by
  have h : (∏ i, c * Y m L i) ≤ ∏ i,
      ((band W true (Y m L i) (width m * Y m L i)).card:ℝ) *
      ((exponent m i.val:ℝ) * Real.log L) :=
    prod_le_prod₀ (fun i _ => mul_nonneg hc.le ((by norm_num : (0:ℝ) ≤ 2).trans
      (le_Y hm hL i))) (fun i _ => hs i)
  rw [prod_mul_distrib,prod_Y,prod_const,card_univ,Fintype.card_fin,
    prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  rw [boxW,Fintype.card_piFinset,Nat.cast_prod]
  exact h

lemma boxW_density (apH : Ap75) (hw : 2 ≤ W) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      L ^ total m ≤ B * (boxW W m L).card * Real.log L ^ m := by
  obtain ⟨c,hc,h⟩ := apH W hw true (width m) (width_bounds hm).1 (width_bounds hm).2
  let P := ∏ i : Fin m, (exponent m i.val : ℝ)
  have hp : 0 < P := prod_pos fun i _ => by unfold exponent; positivity
  refine ⟨P/c^m,by positivity,?_⟩
  have hs : ∀ᶠ L : ℝ in atTop, ∀ i : Fin m, c * Y m L i ≤
      ((band W true (Y m L i) (width m * Y m L i)).card:ℝ) *
      ((exponent m i.val:ℝ) * Real.log L) := by
    apply eventually_all.mpr
    intro i
    have hy : Tendsto (fun L => Y m L i) atTop atTop :=
      tendsto_pow_atTop (n := exponent m i.val) (by unfold exponent; positivity)
    filter_upwards [hy.eventually h] with L hh
    rw [← Real.log_pow]
    exact hh.1
  filter_upwards [hs,eventually_ge_atTop 2] with L hs' hL
  exact move_factor (pow_pos hc m) (boxW_prod hm hc hL hs')

end OppositeT75
