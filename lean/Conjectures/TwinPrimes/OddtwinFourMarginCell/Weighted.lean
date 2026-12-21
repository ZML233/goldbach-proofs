import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Model

namespace OddtwinFourMarginCellProof

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge Conjectures.Goldbach.DswProp26Bridge02

noncomputable section

/-! ## Section 2: Finite Euler-Product Comparison (`dswDensity` vs `singularSeries`) -/

private lemma card_dswM {K : Type} [Field K] [Fintype K] (d : ℕ) :
    (dswM K d).card = (Fintype.card K) ^ d := by
  have hbij : (dswM K d).card = (Finset.univ : Finset (Fin d → K)).card := by
    refine Finset.card_bij
      (fun f _ => fun i : Fin d => f.coeff i.val)
      (fun _ _ => mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ heq => ?_)
      (fun a _ => ?_)
    · obtain ⟨h1m, h1d⟩ := mem_dswM_iff.mp hf₁
      obtain ⟨h2m, h2d⟩ := mem_dswM_iff.mp hf₂
      ext m
      by_cases hm : m < d
      · exact congrFun heq ⟨m, hm⟩
      · by_cases hmd : m = d
        · subst hmd
          rw [show f₁.coeff m = 1 by rw [← h1d, coeff_natDegree, h1m.leadingCoeff],
              show f₂.coeff m = 1 by rw [← h2d, coeff_natDegree, h2m.leadingCoeff]]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    · let f : K[X] := X ^ d + ∑ i : Fin d, C (a i) * X ^ i.val
      refine ⟨f, mem_image.mpr ⟨_, mem_image.mpr ⟨a, mem_univ _, rfl⟩, rfl⟩, ?_⟩
      funext j
      change (X ^ d + ∑ i : Fin d, C (a i) * X ^ i.val).coeff j.val = a j
      rw [coeff_add, coeff_X_pow, if_neg j.isLt.ne, zero_add]
      change (Polynomial.lcoeff K j.val) (∑ i : Fin d, C (a i) * X ^ i.val) = a j
      rw [map_sum]
      rw [Finset.sum_eq_single j]
      · change (C (a j) * X ^ j.val).coeff j.val = a j
        rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
      · intro i _ hij
        change (C (a i) * X ^ i.val).coeff j.val = 0
        rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hij (Fin.ext h.symm)), mul_zero]
      · intro h; exact absurd (mem_univ _) h
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma prod_one_sub_inv_pow_le {K : Type} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) (y : ℕ) :
    ((y : ℝ) + 1) *
      ∏ P ∈ smallPrimes (F := K) y, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹) ≤ 1 := by
  let q : ℝ := Fintype.card K
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq_pos : 0 < q := by linarith
  have hfac_pos : ∀ P ∈ smallPrimes (F := K) y, 0 < 1 - (q ^ P.natDegree)⁻¹ := fun P hP => by
    have hd : 1 ≤ P.natDegree := (mem_smallPrimes.mp hP).2.1.natDegree_pos
    have hqd : 3 ≤ q ^ P.natDegree := hq3.trans (le_self_pow₀ (by linarith) (by omega))
    have hinv : (q ^ P.natDegree)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hprod_pos : 0 < ∏ P ∈ smallPrimes (F := K) y, (1 - (q ^ P.natDegree)⁻¹) :=
    Finset.prod_pos hfac_pos
  change ((y : ℝ) + 1) * ∏ P ∈ smallPrimes (F := K) y, (1 - (q ^ P.natDegree)⁻¹) ≤ 1
  rw [mul_comm, ← le_inv_mul_iff₀ hprod_pos, mul_one, ← Finset.prod_inv_distrib]
  -- Lower bound each factor `(1 - r)⁻¹` by `∑ k : Fin (y + 1), r ^ k.val`.
  have hgeom : ∀ P ∈ smallPrimes (F := K) y,
      (∑ k : Fin (y + 1), ((q ^ P.natDegree)⁻¹) ^ k.val) ≤ (1 - (q ^ P.natDegree)⁻¹)⁻¹ := by
    intro P hP
    have h1 := hfac_pos P hP
    apply le_of_mul_le_mul_right _ h1
    rw [inv_mul_cancel₀ h1.ne', Fin.sum_univ_eq_sum_range, geom_sum_mul_neg]
    linarith [pow_nonneg (inv_nonneg.mpr (pow_nonneg hq_pos.le P.natDegree)) (y + 1)]
  have hstep1 :
      (∏ P : ↥(smallPrimes (F := K) y), ∑ k : Fin (y + 1), ((q ^ P.val.natDegree)⁻¹) ^ k.val) ≤
        ∏ P ∈ smallPrimes (F := K) y, (1 - (q ^ P.natDegree)⁻¹)⁻¹ := by
    rw [← Finset.prod_coe_sort (smallPrimes (F := K) y)]
    exact prod_le_prod_nn (fun P _ => Finset.sum_nonneg fun k _ => by positivity)
      (fun P _ => hgeom P.val P.2)
  refine le_trans ?_ hstep1
  rw [Fintype.prod_sum]
  -- Embed `dswUpto K y` into exponent tuples `↥(smallPrimes y) → Fin (y + 1)`.
  have hcount_lt : ∀ f ∈ dswUpto K y, ∀ P : ↥(smallPrimes (F := K) y),
      (normalizedFactors f).count P.val < y + 1 := by
    intro f hf P
    obtain ⟨hfm, hfd⟩ := mem_dswUpto_iff.mp hf
    have hPi := (mem_smallPrimes.mp P.2).2.1
    have hPm := (mem_smallPrimes.mp P.2).1
    have hdvd : P.val ^ (normalizedFactors f).count P.val ∣ f := by
      have hrep : Multiset.replicate ((normalizedFactors f).count P.val) P.val ≤ normalizedFactors f :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      have hprod := Multiset.prod_dvd_prod_of_le hrep
      rw [Multiset.prod_replicate] at hprod
      exact hprod.trans (prod_normalizedFactors hfm.ne_zero).dvd
    have hdeg_le : (P.val ^ (normalizedFactors f).count P.val).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hfm.ne_zero
    rw [Polynomial.natDegree_pow] at hdeg_le
    have hPpos : 1 ≤ P.val.natDegree := hPi.natDegree_pos
    have hc_le : (normalizedFactors f).count P.val ≤ f.natDegree :=
      (Nat.le_mul_of_pos_right _ hPpos).trans hdeg_le
    omega
  have hprod_eq : ∀ f ∈ dswUpto K y,
      (∏ P : ↥(smallPrimes (F := K) y), P.val ^ (normalizedFactors f).count P.val) = f := by
    intro f hf
    obtain ⟨hfm, hfd⟩ := mem_dswUpto_iff.mp hf
    rw [Finset.prod_coe_sort (smallPrimes (F := K) y) (fun P => P ^ (normalizedFactors f).count P)]
    have hsub : (normalizedFactors f).toFinset ⊆ smallPrimes (F := K) y := by
      intro P hP
      have hmem := (Polynomial.mem_normalizedFactors_iff hfm.ne_zero).mp (Multiset.mem_toFinset.mp hP)
      exact mem_smallPrimes.mpr ⟨hmem.2.1, hmem.1,
        (Polynomial.natDegree_le_of_dvd hmem.2.2 hfm.ne_zero).trans hfd⟩
    rw [← Finset.prod_subset hsub]
    · rw [← Finset.prod_multiset_count (normalizedFactors f)]
      have hassoc := prod_normalizedFactors hfm.ne_zero
      have hmon_prod : (normalizedFactors f).prod.Monic := by
        simpa only [Multiset.map_id] using Polynomial.monic_multiset_prod_of_monic (normalizedFactors f) id fun P hP =>
          ((Polynomial.mem_normalizedFactors_iff hfm.ne_zero).mp hP).2.1
      exact Polynomial.eq_of_monic_of_associated hmon_prod hfm hassoc
    · intro P _ hPn
      have h0 : (normalizedFactors f).count P = 0 :=
        Multiset.count_eq_zero.mpr (fun h => hPn (Multiset.mem_toFinset.mpr h))
      rw [h0, pow_zero]
  let Φ : ↥(dswUpto K y) → (↥(smallPrimes (F := K) y) → Fin (y + 1)) :=
    fun f P => ⟨(normalizedFactors f.val).count P.val, hcount_lt f.val f.2 P⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ heq
    apply Subtype.ext
    rw [← hprod_eq f₁.val f₁.2, ← hprod_eq f₂.val f₂.2]
    refine Finset.prod_congr rfl fun P _ => ?_
    have hP := congrArg Fin.val (congrFun heq P)
    dsimp only [Φ] at hP
    rw [hP]
  have hterm_eq : ∀ f : ↥(dswUpto K y),
      (∏ P : ↥(smallPrimes (F := K) y), ((q ^ P.val.natDegree)⁻¹) ^ (Φ f P).val) =
        (q ^ f.val.natDegree)⁻¹ := by
    intro f
    have hdeg_f : f.val.natDegree = ∑ P : ↥(smallPrimes (F := K) y),
        (Φ f P).val * P.val.natDegree := by
      conv_lhs => rw [← hprod_eq f.val f.2]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P _ => (mem_smallPrimes.mp P.2).1.pow _)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Polynomial.natDegree_pow]
    rw [hdeg_f]
    simp_rw [← inv_pow]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← pow_mul, mul_comm]
  let g : (↥(smallPrimes (F := K) y) → Fin (y + 1)) → ℝ :=
    fun e => ∏ P : ↥(smallPrimes (F := K) y), ((q ^ P.val.natDegree)⁻¹) ^ (e P).val
  have hsum_le :
      (∑ f ∈ dswUpto K y, (q ^ f.natDegree)⁻¹) ≤ ∑ e, g e := by
    calc
      (∑ f ∈ dswUpto K y, (q ^ f.natDegree)⁻¹)
        = ∑ f ∈ (dswUpto K y).attach, (q ^ f.val.natDegree)⁻¹ := (Finset.sum_attach _ _).symm
      _ = ∑ f ∈ (dswUpto K y).attach, g (Φ f) :=
          Finset.sum_congr rfl fun f _ => (hterm_eq f).symm
      _ = ∑ e ∈ (dswUpto K y).attach.map ⟨Φ, hΦ_inj⟩, g e := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ e, g e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun e _ _ => Finset.prod_nonneg fun P _ => by positivity)
  refine le_trans ?_ hsum_le
  -- Evaluate `∑ f ∈ dswUpto K y, (q ^ f.natDegree)⁻¹ = y + 1`.
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (y + 1)) : Set ℕ) (dswM K) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact hne ((mem_dswM_iff.mp h1).2.symm.trans (mem_dswM_iff.mp h2).2)
  rw [dswUpto, Finset.sum_biUnion hdisj]
  have hlayer : ∀ d ∈ Finset.range (y + 1),
      (∑ f ∈ dswM K d, (q ^ f.natDegree)⁻¹) = 1 := by
    intro d _
    have hcongr : (∑ f ∈ dswM K d, (q ^ f.natDegree)⁻¹) = ∑ _f ∈ dswM K d, (q ^ d)⁻¹ :=
      Finset.sum_congr rfl fun f hf => by rw [(mem_dswM_iff.mp hf).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_dswM, Nat.cast_pow]
    change (q ^ d) * (q ^ d)⁻¹ = 1
    exact mul_inv_cancel₀ (pow_pos hq_pos d).ne'
  rw [Finset.sum_congr rfl hlayer, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact le_rfl

lemma density_mul_y_succ_sq_le {K : Type} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) (y : ℕ) {h : K[X]} (hh : h ≠ 0) :
    ((y : ℝ) + 1) ^ 2 * dswDensity K y h ≤
      (singularSeries K 1)⁻¹ * singularSeries K h := by
  let q : ℝ := Fintype.card K
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq2 : 2 < Fintype.card K := by omega
  have hq_pos : 0 < q := by linarith
  have hs1_pos : 0 < singularSeries K 1 := singularSeries_pos K hq2 one_ne_zero
  -- Define the finite set `Ty : Finset (MonicPrime K)` corresponding to `smallPrimes y`.
  let Ty : Finset (MonicPrime K) :=
    (smallPrimes (F := K) y).attach.image
      (fun P => ⟨P.val, (mem_smallPrimes.mp P.2).1, (mem_smallPrimes.mp P.2).2.1⟩)
  -- Compare `singularSeries K h` with `(∏ π ∈ Ty, singularLocalFactor K h π) * singularSeries K 1`.
  have hlog_summ : ∀ {g : K[X]}, g ≠ 0 →
      Summable (fun π : MonicPrime K => Real.log (singularLocalFactor K g π)) := fun {g} hg => by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singular_local_sub_one K hg)
  have hfac_le : ∀ π : MonicPrime K,
      singularLocalFactor K 1 π ≤ singularLocalFactor K h π := by
    intro π
    have hnot : ¬ π.val ∣ (1 : K[X]) :=
      fun hd => π.property.2.not_isUnit (isUnit_of_dvd_one hd)
    have hqd : (2 : ℝ) < (polyNorm K π.val : ℝ) := by
      rw [polyNorm, if_neg π.property.1.ne_zero, Nat.cast_pow]
      exact (show (2 : ℝ) < q by linarith).trans_le
        (le_self_pow₀ (by linarith) π.property.2.natDegree_pos.ne')
    simp only [singularLocalFactor, hnot, ite_false]
    split_ifs with hd
    · have hb := inv_lt_one_of_one_lt₀ (show (1 : ℝ) < (polyNorm K π.val : ℝ) by linarith)
      have hc : 0 ≤ ((polyNorm K π.val : ℝ))⁻¹ := inv_nonneg.mpr (by linarith)
      exact (sub_le_self _ (sq_nonneg _)).trans ((one_le_inv₀ (by linarith)).mpr (sub_le_self _ hc))
    · exact le_rfl
  have hfac1_le1 : ∀ π : MonicPrime K, singularLocalFactor K 1 π ≤ 1 := by
    intro π
    have hnot : ¬ π.val ∣ (1 : K[X]) :=
      fun hd => π.property.2.not_isUnit (isUnit_of_dvd_one hd)
    simp only [singularLocalFactor, hnot, ite_false]
    linarith [sq_nonneg ((polyNorm K π.val : ℝ) - 1)⁻¹]
  have hsplit_ser : ∀ {g : K[X]}, g ≠ 0 →
      singularSeries K g =
        (∏ π ∈ Ty, singularLocalFactor K g π) *
          Real.exp (∑' π : ↥((↑Ty : Set (MonicPrime K))ᶜ), Real.log (singularLocalFactor K g π.val)) := by
    intro g hg
    rw [singularSeries, ← Real.rexp_tsum_eq_tprod (singularLocalFactor_pos K hq2 g) (hlog_summ hg)]
    rw [← (hlog_summ hg).sum_add_tsum_compl (s := Ty), Real.exp_add]
    congr 1
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun π _ => Real.exp_log (singularLocalFactor_pos K hq2 g π)
  have htail_ge : singularSeries K 1 ≤
      Real.exp (∑' π : ↥((↑Ty : Set (MonicPrime K))ᶜ), Real.log (singularLocalFactor K h π.val)) := by
    have h1 : singularSeries K 1 ≤
        Real.exp (∑' π : ↥((↑Ty : Set (MonicPrime K))ᶜ), Real.log (singularLocalFactor K 1 π.val)) := by
      rw [hsplit_ser one_ne_zero]
      have hprod_le1 : (∏ π ∈ Ty, singularLocalFactor K 1 π) ≤ 1 := by
        simpa using prod_le_prod_nn
          (fun π _ => (singularLocalFactor_pos K hq2 1 π).le) (fun π _ => hfac1_le1 π)
      exact mul_le_of_le_one_left (Real.exp_pos _).le hprod_le1
    refine h1.trans (Real.exp_monotone ?_)
    have hs1c : Summable (fun π : ↥((↑Ty : Set (MonicPrime K))ᶜ) => Real.log (singularLocalFactor K 1 π.val)) :=
      (hlog_summ one_ne_zero).subtype _
    have hshc : Summable (fun π : ↥((↑Ty : Set (MonicPrime K))ᶜ) => Real.log (singularLocalFactor K h π.val)) :=
      (hlog_summ hh).subtype _
    exact hs1c.tsum_le_tsum (fun π => Real.log_le_log (singularLocalFactor_pos K hq2 1 π.val) (hfac_le π.val)) hshc
  have hprod_ser :
      (∏ π ∈ Ty, singularLocalFactor K h π) * singularSeries K 1 ≤ singularSeries K h := by
    rw [hsplit_ser hh]
    exact mul_le_mul_of_nonneg_left htail_ge
      (Finset.prod_nonneg fun π _ => (singularLocalFactor_pos K hq2 h π).le)
  -- Express `dswDensity K y h` as `(∏ P ∈ smallPrimes y, (1 - q^{-deg P}))^2 * ∏ π ∈ Ty, singularLocalFactor K h π`.
  have hdens_eq :
      dswDensity K y h =
        (∏ P ∈ smallPrimes (F := K) y, (1 - (q ^ P.natDegree)⁻¹)) ^ 2 *
          (∏ π ∈ Ty, singularLocalFactor K h π) := by
    rw [dswDensity_eq_smallPrimes, ← Finset.prod_pow]
    have hTy_prod :
        (∏ π ∈ Ty, singularLocalFactor K h π) =
          ∏ P ∈ (smallPrimes (F := K) y).attach,
            singularLocalFactor K h ⟨P.val, (mem_smallPrimes.mp P.2).1, (mem_smallPrimes.mp P.2).2.1⟩ := by
      dsimp only [Ty]
      rw [Finset.prod_image]
      intro a _ b _ heq
      exact Subtype.ext (congrArg (fun π : MonicPrime K => π.val) heq)
    rw [hTy_prod]
    conv_lhs => rw [← Finset.prod_attach (smallPrimes (F := K) y)]
    rw [← Finset.prod_attach (smallPrimes (F := K) y) (fun P => (1 - (q ^ P.natDegree)⁻¹) ^ 2)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    have hPm := (mem_smallPrimes.mp P.2).1
    have hPi := (mem_smallPrimes.mp P.2).2.1
    have hqd : 3 ≤ q ^ P.val.natDegree :=
      hq3.trans (le_self_pow₀ (by linarith) hPi.natDegree_pos.ne')
    have hpn : (polyNorm K P.val : ℝ) = q ^ P.val.natDegree := by
      rw [polyNorm, if_neg hPm.ne_zero, Nat.cast_pow]
    dsimp only [singularLocalFactor]
    rw [hpn]
    have hqne : q ^ P.val.natDegree ≠ 0 := by linarith
    have hq1ne : q ^ P.val.natDegree - 1 ≠ 0 := by linarith
    have hqsubne : 1 - (q ^ P.val.natDegree)⁻¹ ≠ 0 := by
      have : (q ^ P.val.natDegree)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    by_cases hdiv : P.val ∣ h
    · rw [if_pos hdiv, if_pos hdiv]
      field_simp [hqne, hqsubne]
      ring
    · rw [if_neg hdiv, if_neg hdiv]
      field_simp [hqne, hq1ne]
      ring
  have hprod_bound := prod_one_sub_inv_pow_le hq y
  have hprod_nn : 0 ≤ ((y : ℝ) + 1) * ∏ P ∈ smallPrimes (F := K) y, (1 - (q ^ P.natDegree)⁻¹) := by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun P hP => ?_)
    have hqd : 3 ≤ q ^ P.natDegree :=
      hq3.trans (le_self_pow₀ (by linarith) (mem_smallPrimes.mp hP).2.1.natDegree_pos.ne')
    have : (q ^ P.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hsq_le : (((y : ℝ) + 1) * ∏ P ∈ smallPrimes (F := K) y, (1 - (q ^ P.natDegree)⁻¹)) ^ 2 ≤ 1 := by
    nlinarith
  rw [le_inv_mul_iff₀ hs1_pos]
  calc
    singularSeries K 1 * (((y : ℝ) + 1) ^ 2 * dswDensity K y h)
      = (((y : ℝ) + 1) * ∏ P ∈ smallPrimes (F := K) y, (1 - (q ^ P.natDegree)⁻¹)) ^ 2 *
          ((∏ π ∈ Ty, singularLocalFactor K h π) * singularSeries K 1) := by
        rw [hdens_eq]; ring
    _ ≤ 1 * singularSeries K h :=
        mul_le_mul hsq_le hprod_ser
          (mul_nonneg (Finset.prod_nonneg fun π _ => (singularLocalFactor_pos K hq2 h π).le) hs1_pos.le)
          (by norm_num)
    _ = singularSeries K h := one_mul _

/-! ## Section 4: Empirical Squarefree Divisor-Slice Reduction & Bridge02 Assembly -/

private lemma squarefree_normalizedFactors_nodup {K : Type} [Field K] {f : K[X]}
    (hf : Squarefree f) : (normalizedFactors f).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro P
  by_contra hgt
  push_neg at hgt
  have h2 : Multiset.replicate 2 P ≤ normalizedFactors f :=
    Multiset.le_count_iff_replicate_le.mp hgt
  have hne : f ≠ 0 := hf.ne_zero
  have hPi : Irreducible P :=
    ((Polynomial.mem_normalizedFactors_iff hne).mp (Multiset.count_pos.mp (by omega))).1
  have hdvd : P * P ∣ f := by
    have hp := Multiset.prod_dvd_prod_of_le h2
    rw [Multiset.prod_replicate, pow_two] at hp
    exact hp.trans (prod_normalizedFactors hne).dvd
  exact hPi.not_isUnit (hf P hdvd)

private lemma Zc_typ_eq_deg_slices {K : Type} [Field K] [Fintype K]
    {n : ℕ} {a b c : ℝ} (hb : b < 1 / 2)
    {X : K[X]} (hXm : X ∈ OddTwin.M K n) (hXsq : Squarefree X) :
    ((ZcBox n a b c ((normalizedFactors X).map Polynomial.natDegree) : ℝ) : ℂ) =
      ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a b),
        (((d : ℝ) / n - c : ℝ) : ℂ) *
          ∑ D : OddTwin.M K d, if D.val ∣ X then (OddTwin.moebius K (X / D.val) : ℂ) else 0 := by
  let V : Finset K[X] := (normalizedFactors X).toFinset
  have hVval : V.val = normalizedFactors X :=
    Multiset.toFinset_val (normalizedFactors X) ▸
      (squarefree_normalizedFactors_nodup hXsq).dedup
  have hXne : X ≠ 0 := hXm.1.ne_zero
  have hVprod : (∏ P ∈ V, P) = X := by
    rw [show (∏ P ∈ V, P) = V.val.prod from (Finset.prod_val V).symm, hVval]
    have hmon : (normalizedFactors X).prod.Monic := by
      simpa only [Multiset.map_id] using Polynomial.monic_multiset_prod_of_monic (normalizedFactors X) id fun P hP =>
        ((Polynomial.mem_normalizedFactors_iff hXne).mp hP).2.1
    exact Polynomial.eq_of_monic_of_associated hmon hXm.1 (prod_normalizedFactors hXne)
  have hZc_pow :
      ZcBox n a b c ((normalizedFactors X).map Polynomial.natDegree) =
      ∑ S ∈ V.powerset,
        let t := ((∏ P ∈ S, P).natDegree : ℝ) / n
        if t ∈ Set.Ico a b then (t - c) * (-1 : ℝ) ^ (V \ S).card else 0 := by
    rw [Zc_eq_mMark n c a b hb]
    have hm : (normalizedFactors X).map Polynomial.natDegree = V.val.map Polynomial.natDegree := by
      rw [hVval]
    rw [hm, ← as_fin Polynomial.natDegree V]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSsub : S ⊆ V := mem_powerset.mp hS
    have hdeg : (S.val.map Polynomial.natDegree).sum = (∏ P ∈ S, P).natDegree := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP =>
        ((Polynomial.mem_normalizedFactors_iff hXne).mp (Multiset.mem_toFinset.mp (hSsub hP))).2.1)]
      rfl
    have hcard : ((V \ S).val.map Polynomial.natDegree).card = (V \ S).card := by
      rw [Multiset.card_map]; rfl
    rw [hdeg, hcard]
  rw [hZc_pow, Complex.ofReal_sum]
  -- Group `S ∈ V.powerset` by the monic divisor `D = ∏ P ∈ S, P` and its degree `d`.
  let Dbox := (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a b)
  let Sgood := V.powerset.filter (fun S => (((∏ P ∈ S, P).natDegree : ℝ) / n) ∈ Set.Ico a b)
  have hfilt_eq :
      (∑ S ∈ V.powerset,
        ((if (((∏ P ∈ S, P).natDegree : ℝ) / n) ∈ Set.Ico a b then
          (((∏ P ∈ S, P).natDegree : ℝ) / n - c) * (-1 : ℝ) ^ (V \ S).card else 0 : ℝ) : ℂ)) =
      ∑ S ∈ Sgood, ((((∏ P ∈ S, P).natDegree : ℝ) / n - c : ℝ) : ℂ) * ((-1 : ℂ) ^ (V \ S).card) := by
    dsimp only [Sgood]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [hfilt_eq]
  have hmaps : ∀ S ∈ Sgood, (∏ P ∈ S, P).natDegree ∈ Dbox := by
    intro S hS
    obtain ⟨hSp, hmem⟩ := mem_filter.mp hS
    have hSsub : S ⊆ V := mem_powerset.mp hSp
    have hdvd : (∏ P ∈ S, P) ∣ X := by
      rw [← hVprod]; exact Finset.prod_dvd_prod_of_subset S V id hSsub
    have hdeg_le : (∏ P ∈ S, P).natDegree ≤ n := by
      rw [← hXm.2]; exact Polynomial.natDegree_le_of_dvd hdvd hXne
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hdeg_le), hmem⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  -- Biject `S ∈ Sgood` with `(∏ P ∈ S, P).natDegree = d` to `D : OddTwin.M K d` with `D.val ∣ X`.
  have hprod_mul : ∀ S ⊆ V, (∏ P ∈ S, P) * (∏ P ∈ V \ S, P) = X := fun S hS => by
    rw [mul_comm, Finset.prod_sdiff hS, hVprod]
  refine Finset.sum_bij
    (fun S hS =>
      have hSsub : S ⊆ V := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
      ⟨∏ P ∈ S, P,
        Polynomial.monic_prod_of_monic _ _ (fun P hP =>
          ((Polynomial.mem_normalizedFactors_iff hXne).mp (Multiset.mem_toFinset.mp (hSsub hP))).2.1),
        (mem_filter.mp hS).2⟩)
    ?_ ?_ ?_ ?_
  · intro S hS
    have hSsub : S ⊆ V := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact ⟨∏ P ∈ V \ S, P, (hprod_mul S hSsub).symm⟩
  · intro S₁ h₁ S₂ h₂ heq
    have hS₁ : S₁ ⊆ V := mem_powerset.mp (mem_filter.mp (mem_filter.mp h₁).1).1
    have hS₂ : S₂ ⊆ V := mem_powerset.mp (mem_filter.mp (mem_filter.mp h₂).1).1
    have hp_eq : (∏ P ∈ S₁, P) = ∏ P ∈ S₂, P := congrArg Subtype.val heq
    have hchar : ∀ S ⊆ V, ∀ P, P ∈ S ↔ (P ∈ V ∧ P ∣ ∏ Q ∈ S, Q) := by
      intro S hS P
      constructor
      · intro hPS; exact ⟨hS hPS, Finset.dvd_prod_of_mem _ hPS⟩
      · rintro ⟨hPV, hdvd⟩
        have hPinfo := (Polynomial.mem_normalizedFactors_iff hXne).mp (Multiset.mem_toFinset.mp hPV)
        have hPp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPinfo.1
        have hmem_dvd : ∀ {T : Finset K[X]}, P ∣ ∏ Q ∈ T, Q → ∃ Q ∈ T, P ∣ Q := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro h; exact absurd (isUnit_of_dvd_one h) hPp.not_unit
          | insert Q T hQT ih =>
            rw [Finset.prod_insert hQT]
            intro h
            rcases hPp.dvd_or_dvd h with hPQ | hPT
            · exact ⟨Q, mem_insert_self _ _, hPQ⟩
            · obtain ⟨Q', hQ'T, hPQ'⟩ := ih hPT
              exact ⟨Q', mem_insert_of_mem hQ'T, hPQ'⟩
        obtain ⟨Q, hQS, hPQ⟩ := hmem_dvd hdvd
        have hQinfo := (Polynomial.mem_normalizedFactors_iff hXne).mp (Multiset.mem_toFinset.mp (hS hQS))
        have hEq : P = Q := Polynomial.eq_of_monic_of_associated hPinfo.2.1 hQinfo.2.1
          (hPinfo.1.associated_of_dvd hQinfo.1 hPQ)
        exact hEq ▸ hQS
    ext P
    rw [hchar S₁ hS₁ P, hchar S₂ hS₂ P, hp_eq]
  · intro D hD
    have hDX : D.val ∣ X := (mem_filter.mp hD).2
    let S := V.filter (fun P => P ∣ D.val)
    have hSsub : S ⊆ V := Finset.filter_subset _ _
    have hDsq : Squarefree D.val := hXsq.squarefree_of_dvd hDX
    have hSprod : (∏ P ∈ S, P) = D.val := by
      have hS_eq : S = (normalizedFactors D.val).toFinset := by
        ext P
        simp only [S, mem_filter, V, Multiset.mem_toFinset,
          Polynomial.mem_normalizedFactors_iff hXne, Polynomial.mem_normalizedFactors_iff D.2.1.ne_zero]
        constructor
        · rintro ⟨⟨hPi, hPm, _⟩, hPD⟩; exact ⟨hPi, hPm, hPD⟩
        · rintro ⟨hPi, hPm, hPD⟩; exact ⟨⟨hPi, hPm, hPD.trans hDX⟩, hPD⟩
      rw [hS_eq]
      have hval : (normalizedFactors D.val).toFinset.val = normalizedFactors D.val :=
        Multiset.toFinset_val (normalizedFactors D.val) ▸
          (squarefree_normalizedFactors_nodup hDsq).dedup
      rw [show (∏ P ∈ (normalizedFactors D.val).toFinset, P) = (normalizedFactors D.val).toFinset.val.prod
        from (Finset.prod_val _).symm, hval]
      have hmon : (normalizedFactors D.val).prod.Monic := by
        simpa only [Multiset.map_id] using Polynomial.monic_multiset_prod_of_monic (normalizedFactors D.val) id fun P hP =>
          ((Polynomial.mem_normalizedFactors_iff D.2.1.ne_zero).mp hP).2.1
      exact Polynomial.eq_of_monic_of_associated hmon D.2.1 (prod_normalizedFactors D.2.1.ne_zero)
    have hSdeg : (∏ P ∈ S, P).natDegree = d := by rw [hSprod]; exact D.2.2
    refine ⟨S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hSsub, by
      rw [hSdeg]; exact (mem_filter.mp hd).2⟩, hSdeg⟩, Subtype.ext hSprod⟩
  · intro S hS
    have hSsub : S ⊆ V := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
    have hSdeg : (∏ P ∈ S, P).natDegree = d := (mem_filter.mp hS).2
    conv_lhs => rw [hSdeg]
    congr 1
    have hSm : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic _ _ fun P hP =>
      ((Polynomial.mem_normalizedFactors_iff hXne).mp (Multiset.mem_toFinset.mp (hSsub hP))).2.1
    have hQeq : X / (∏ P ∈ S, P) = ∏ P ∈ V \ S, P := by
      have h1 := hprod_mul S hSsub
      apply mul_left_cancel₀ hSm.ne_zero
      rw [EuclideanDomain.mul_div_cancel' hSm.ne_zero ⟨∏ P ∈ V \ S, P, h1.symm⟩, h1]
    rw [hQeq]
    have hQsq : Squarefree (∏ P ∈ V \ S, P) := hXsq.squarefree_of_dvd ⟨∏ P ∈ S, P, by
      rw [mul_comm]; exact (hprod_mul S hSsub).symm⟩
    have hQcard : (normalizedFactors (∏ P ∈ V \ S, P)).card = (V \ S).card := by
      have hnf_eq : normalizedFactors (∏ P ∈ V \ S, P) = (V \ S).val := by
        have hQne : (∏ P ∈ V \ S, P) ≠ 0 := hQsq.ne_zero
        have h1 := normalizedFactors_prod_eq (s := (V \ S).val)
          (fun P hP => ((Polynomial.mem_normalizedFactors_iff hXne).mp
            (Multiset.mem_toFinset.mp (Finset.sdiff_subset hP))).1)
        have h2 : (V \ S).val.map normalize = (V \ S).val := by
          conv_rhs => rw [← Multiset.map_id (V \ S).val]
          exact Multiset.map_congr rfl fun P hP =>
            ((Polynomial.mem_normalizedFactors_iff hXne).mp
              (Multiset.mem_toFinset.mp (Finset.sdiff_subset hP))).2.1.normalize_eq_self
        rw [show (∏ P ∈ V \ S, P) = (V \ S).val.prod from (Finset.prod_val _).symm, h1, h2]
      rw [hnf_eq]; rfl
    rw [← dswMu_eq_moebius_of_squarefree hQsq, dswMu, hQcard]

lemma weighted_sum_eq_deg_slices {K : Type} [Field K] [Fintype K]
    {n y : ℕ} {a b c a' b' c' : ℝ} (hb : b < 1 / 2) (hb' : b' < 1 / 2)
    {s : K} (hs : s ≠ 0) {h : K[X]} (hh : h - C (1 - s) * X ^ n ∈ dswV K n) :
    (∑ F ∈ dswM K n,
      let G := C s * F + h
      if dswRough K y (F * G) then
        ((ZcBox n a b c ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
        ((ZcBox n a' b' c' ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
      else 0) =
    ∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a b),
      ∑ d₂ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a' b'),
        ((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - c' : ℝ) : ℂ)) *
          ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
            else 0 := by
  let Dbox := (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a b)
  let Dbox' := (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a' b')
  have hM_bij :
      (∑ F ∈ dswM K n,
        let G := C s * F + h
        if dswRough K y (F * G) then
          ((ZcBox n a b c ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
          ((ZcBox n a' b' c' ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
        else 0) =
      ∑ d₁ ∈ Dbox, ∑ d₂ ∈ Dbox',
        ((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - c' : ℝ) : ℂ)) *
          ∑ F : OddTwin.M K n,
            if dswRough K y (F.val * (C s * F.val + h)) then
              (∑ D : OddTwin.M K d₁, if D.val ∣ F.val then (OddTwin.moebius K (F.val / D.val) : ℂ) else 0) *
              (∑ J : OddTwin.M K d₂, if J.val ∣ C s * F.val + h then
                (OddTwin.moebius K ((C s * F.val + h) / J.val) : ℂ) else 0)
            else 0 := by
    have hstep1 :
        (∑ F ∈ dswM K n,
          let G := C s * F + h
          if dswRough K y (F * G) then
            ((ZcBox n a b c ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
            ((ZcBox n a' b' c' ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
          else 0) =
        ∑ F : OddTwin.M K n,
          if dswRough K y (F.val * (C s * F.val + h)) then
            ((ZcBox n a b c ((normalizedFactors F.val).map Polynomial.natDegree) : ℝ) : ℂ) *
            ((ZcBox n a' b' c' ((normalizedFactors (C s * F.val + h)).map Polynomial.natDegree) : ℝ) : ℂ)
          else 0 := by
      refine Finset.sum_bij (fun F hF => ⟨F, mem_dswM_iff.mp hF⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun F _ => ⟨F.val, mem_dswM_iff.mpr F.2, Subtype.ext rfl⟩) fun _ _ => rfl
    rw [hstep1]
    have hF_exp : ∀ F : OddTwin.M K n,
        (if dswRough K y (F.val * (C s * F.val + h)) then
          ((ZcBox n a b c ((normalizedFactors F.val).map Polynomial.natDegree) : ℝ) : ℂ) *
          ((ZcBox n a' b' c' ((normalizedFactors (C s * F.val + h)).map Polynomial.natDegree) : ℝ) : ℂ)
        else 0) =
        ∑ d₁ ∈ Dbox, ∑ d₂ ∈ Dbox',
          ((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - c' : ℝ) : ℂ)) *
            if dswRough K y (F.val * (C s * F.val + h)) then
              (∑ D : OddTwin.M K d₁, if D.val ∣ F.val then (OddTwin.moebius K (F.val / D.val) : ℂ) else 0) *
              (∑ J : OddTwin.M K d₂, if J.val ∣ C s * F.val + h then
                (OddTwin.moebius K ((C s * F.val + h) / J.val) : ℂ) else 0)
            else 0 := fun F => by
      by_cases hr : dswRough K y (F.val * (C s * F.val + h))
      · rw [if_pos hr]
        have hFsq : Squarefree F.val := hr.1.squarefree_of_dvd (dvd_mul_right _ _)
        have hGsq : Squarefree (C s * F.val + h) := hr.1.squarefree_of_dvd (dvd_mul_left _ _)
        have hGm : C s * F.val + h ∈ OddTwin.M K n := affine_mem_M hh F.2
        rw [Zc_typ_eq_deg_slices hb F.2 hFsq, Zc_typ_eq_deg_slices hb' hGm hGsq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => by rw [if_pos hr]; ring
      · rw [if_neg hr]
        exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [if_neg hr, mul_zero]).symm
    rw [Finset.sum_congr rfl fun F _ => hF_exp F, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => (Finset.mul_sum ..).symm
  rw [hM_bij]
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
  congr 1
  have hd₁n : d₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hd₁).1)
  have hd₂n : d₂ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hd₂).1)
  let S_L := ((Finset.univ : Finset (OddTwin.M K n × OddTwin.M K d₁ × OddTwin.M K d₂))).filter
    fun t => t.2.1.val ∣ t.1.val ∧ t.2.2.val ∣ C s * t.1.val + h ∧ dswRough K y (t.1.val * (C s * t.1.val + h))
  let S_R := ((Finset.univ : Finset (OddTwin.M K (n - d₁) × OddTwin.M K d₂ × OddTwin.M K (n - d₂)))).filter
    fun t => t.1.val ∣ t.2.1.val * t.2.2.val - h ∧
      dswRough K y ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val))
  have hL_eq :
      (∑ F : OddTwin.M K n,
          if dswRough K y (F.val * (C s * F.val + h)) then
            (∑ D : OddTwin.M K d₁, if D.val ∣ F.val then (OddTwin.moebius K (F.val / D.val) : ℂ) else 0) *
            (∑ J : OddTwin.M K d₂, if J.val ∣ C s * F.val + h then
              (OddTwin.moebius K ((C s * F.val + h) / J.val) : ℂ) else 0)
          else 0) =
        ∑ t ∈ S_L, (OddTwin.moebius K (t.1.val / t.2.1.val) : ℂ) *
          (OddTwin.moebius K ((C s * t.1.val + h) / t.2.2.val) : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hr : dswRough K y (F.val * (C s * F.val + h))
    · rw [if_pos hr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by
        by_cases h1 : D.val ∣ F.val <;> by_cases h2 : J.val ∣ C s * F.val + h <;> simp [hr, h1, h2]
    · rw [if_neg hr]
      exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hr]).symm
  have hR_eq :
      (∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
          if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
            (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
          else 0) =
        ∑ t ∈ S_R, (OddTwin.moebius K t.1.val : ℂ) * (OddTwin.moebius K t.2.2.val : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  rw [hL_eq, hR_eq]
  refine Finset.sum_bij
    (fun t ht =>
      have hDF : t.2.1.val ∣ t.1.val := (mem_filter.mp ht).2.1
      have hJG : t.2.2.val ∣ C s * t.1.val + h := (mem_filter.mp ht).2.2.1
      have hGm : C s * t.1.val + h ∈ OddTwin.M K n := affine_mem_M hh t.1.2
      (⟨t.1.val / t.2.1.val,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.1.2.1.ne_zero hDF
          have hlc : (t.2.1.val * (t.1.val / t.2.1.val)).leadingCoeff = 1 := by
            rw [hmul]; exact t.1.2.1.leadingCoeff
          rw [Polynomial.leadingCoeff_mul, t.2.1.2.1.leadingCoeff, one_mul] at hlc; exact hlc,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.1.2.1.ne_zero hDF
          have hne : t.1.val / t.2.1.val ≠ 0 := fun hz => t.1.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
          have hd := congrArg natDegree hmul
          rw [natDegree_mul t.2.1.2.1.ne_zero hne, t.1.2.2, t.2.1.2.2] at hd; omega⟩,
       t.2.2,
       ⟨(C s * t.1.val + h) / t.2.2.val,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.2.2.1.ne_zero hJG
          have hlc : (t.2.2.val * ((C s * t.1.val + h) / t.2.2.val)).leadingCoeff = 1 := by
            rw [hmul]; exact hGm.1.leadingCoeff
          rw [Polynomial.leadingCoeff_mul, t.2.2.2.1.leadingCoeff, one_mul] at hlc; exact hlc,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.2.2.1.ne_zero hJG
          have hne : (C s * t.1.val + h) / t.2.2.val ≠ 0 := fun hz => hGm.1.ne_zero (by rw [← hmul, hz, mul_zero])
          have hd := congrArg natDegree hmul
          rw [natDegree_mul t.2.2.2.1.ne_zero hne, hGm.2, t.2.2.2.2] at hd; omega⟩))
    ?_ ?_ ?_ ?_
  · intro ⟨F, D, J⟩ ht
    obtain ⟨_, hDF, hJG, hrough⟩ := mem_filter.mp ht
    have hJC : J.val * ((C s * F.val + h) / J.val) = C s * F.val + h :=
      EuclideanDomain.mul_div_cancel' J.2.1.ne_zero hJG
    have hFmul : D.val * (F.val / D.val) = F.val := EuclideanDomain.mul_div_cancel' D.2.1.ne_zero hDF
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · change F.val / D.val ∣ J.val * ((C s * F.val + h) / J.val) - h
      rw [hJC, add_sub_cancel_right]
      exact ⟨C s * D.val, by calc C s * F.val = C s * (D.val * (F.val / D.val)) := by rw [hFmul]
        _ = (F.val / D.val) * (C s * D.val) := by ring⟩
    · change dswRough K y ((J.val * ((C s * F.val + h) / J.val) - h) * (J.val * ((C s * F.val + h) / J.val)))
      rw [hJC, add_sub_cancel_right, show C s * F.val * (C s * F.val + h) = C s * (F.val * (C s * F.val + h)) by ring]
      exact (dswRough_C_mul_iff hs _).mpr hrough
  · intro ⟨F₁, D₁, J₁⟩ h₁ ⟨F₂, D₂, J₂⟩ h₂ heq
    have hJ : J₁ = J₂ := congrArg (fun p => p.2.1) heq
    subst hJ
    have hC : (C s * F₁.val + h) / J₁.val = (C s * F₂.val + h) / J₁.val := congrArg (fun p => p.2.2.val) heq
    have hA : F₁.val / D₁.val = F₂.val / D₂.val := congrArg (fun p => p.1.val) heq
    have hG1 := EuclideanDomain.mul_div_cancel' J₁.2.1.ne_zero (mem_filter.mp h₁).2.2.1
    have hG2 := EuclideanDomain.mul_div_cancel' J₁.2.1.ne_zero (mem_filter.mp h₂).2.2.1
    have hGeq : C s * F₁.val + h = C s * F₂.val + h := by rw [← hG1, ← hG2, hC]
    have hFeq : F₁.val = F₂.val := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hs) (by linear_combination hGeq)
    have hF1 := EuclideanDomain.mul_div_cancel' D₁.2.1.ne_zero (mem_filter.mp h₁).2.1
    have hF2 := EuclideanDomain.mul_div_cancel' D₂.2.1.ne_zero (mem_filter.mp h₂).2.1
    have hA_ne : F₁.val / D₁.val ≠ 0 := fun hz => F₁.2.1.ne_zero (by rw [← hF1, hz, mul_zero])
    have hDeq : D₁.val = D₂.val := mul_right_cancel₀ hA_ne (by rw [hF1, hA, hF2, hFeq])
    exact Prod.ext (Subtype.ext hFeq) (Prod.ext (Subtype.ext hDeq) rfl)
  · intro ⟨A₀, J, C₀⟩ ht
    obtain ⟨_, hA_dvd, hrough⟩ := mem_filter.mp ht
    have hJCm : J.val * C₀.val ∈ OddTwin.M K n :=
      ⟨J.2.1.mul C₀.2.1, by rw [J.2.1.natDegree_mul C₀.2.1, J.2.2, C₀.2.2]; omega⟩
    let F : OddTwin.M K n := ⟨C s⁻¹ * (J.val * C₀.val - h), inv_affine_mem_M hs hh hJCm⟩
    have hAF : A₀.val ∣ F.val := dvd_mul_of_dvd_right hA_dvd _
    have hF_mul := EuclideanDomain.mul_div_cancel' A₀.2.1.ne_zero hAF
    let D : OddTwin.M K d₁ := ⟨F.val / A₀.val,
      by
        have hlc : (A₀.val * (F.val / A₀.val)).leadingCoeff = 1 := by rw [hF_mul]; exact F.2.1.leadingCoeff
        rw [Polynomial.leadingCoeff_mul, A₀.2.1.leadingCoeff, one_mul] at hlc; exact hlc,
      by
        have hne : F.val / A₀.val ≠ 0 := fun hz => F.2.1.ne_zero (by rw [← hF_mul, hz, mul_zero])
        have hd := congrArg natDegree hF_mul
        rw [natDegree_mul A₀.2.1.ne_zero hne, F.2.2, A₀.2.2] at hd; omega⟩
    have hG_eq : C s * F.val + h = J.val * C₀.val := by
      dsimp only [F]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul, sub_add_cancel]
    have hDF : D.val ∣ F.val := ⟨A₀.val, by rw [mul_comm]; exact hF_mul.symm⟩
    have hJG : J.val ∣ C s * F.val + h := by rw [hG_eq]; exact dvd_mul_right J.val C₀.val
    have hFr : dswRough K y (F.val * (C s * F.val + h)) := by
      rw [hG_eq]
      dsimp only [F]
      rw [mul_assoc]
      exact (dswRough_C_mul_iff (inv_ne_zero hs) _).mpr hrough
    refine ⟨(F, D, J), mem_filter.mpr ⟨mem_univ _, hDF, hJG, hFr⟩, ?_⟩
    have hA_eq : F.val / D.val = A₀.val := mul_left_cancel₀ D.2.1.ne_zero (by
      rw [EuclideanDomain.mul_div_cancel' D.2.1.ne_zero hDF, mul_comm]; exact hF_mul.symm)
    have hC_eq : (C s * F.val + h) / J.val = C₀.val := mul_left_cancel₀ J.2.1.ne_zero (by
      rw [EuclideanDomain.mul_div_cancel' J.2.1.ne_zero hJG, hG_eq])
    exact Prod.ext (Subtype.ext hA_eq) (Prod.ext rfl (Subtype.ext hC_eq))
  · intro _ _; rfl

lemma enc_inj {K : Type} [Field K] (n : ℕ) {x₁ x₂ : Fin n → K}
    (h : Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x₁ i) * Polynomial.X ^ (i : ℕ) =
         Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x₂ i) * Polynomial.X ^ (i : ℕ)) :
    x₁ = x₂ := by
  funext j
  have hsub : (∑ i : Fin n, C (x₁ i) * X ^ (i : ℕ)) = ∑ i : Fin n, C (x₂ i) * X ^ (i : ℕ) := by
    linear_combination h
  have hc := congrArg (Polynomial.lcoeff K j.val) hsub
  simp only [map_sum] at hc
  have eval_at : ∀ x : Fin n → K,
      (∑ i : Fin n, (Polynomial.lcoeff K j.val) (C (x i) * X ^ (i : ℕ))) = x j := fun x => by
    rw [Finset.sum_eq_single j]
    · change (C (x j) * X ^ j.val).coeff j.val = x j
      rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · intro i _ hij
      change (C (x i) * X ^ i.val).coeff j.val = 0
      rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hij (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [eval_at x₁, eval_at x₂] at hc
  exact hc

lemma rough_iff_typ {K : Type} [Field K] [Fintype K] {y : ℕ} {X Y : K[X]}
    (hXm : X.Monic) (hYm : Y.Monic) :
    (Squarefree (X * Y) ∧
      (∀ j ∈ (normalizedFactors X).map Polynomial.natDegree, y < j) ∧
      (∀ j ∈ (normalizedFactors Y).map Polynomial.natDegree, y < j)) ↔
    dswRough K y (X * Y) := by
  rw [dswRough_iff]
  constructor
  · rintro ⟨hsq, hx, hy⟩
    refine ⟨hsq, fun P hP hdvd => ?_⟩
    obtain ⟨hPm, hPi, hPd⟩ := mem_smallPrimes.mp hP
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
    rcases hPp.dvd_or_dvd hdvd with hPX | hPY
    · have hmem : P ∈ normalizedFactors X :=
        (Polynomial.mem_normalizedFactors_iff hXm.ne_zero).mpr ⟨hPi, hPm, hPX⟩
      have hgt := hx P.natDegree (Multiset.mem_map_of_mem _ hmem)
      omega
    · have hmem : P ∈ normalizedFactors Y :=
        (Polynomial.mem_normalizedFactors_iff hYm.ne_zero).mpr ⟨hPi, hPm, hPY⟩
      have hgt := hy P.natDegree (Multiset.mem_map_of_mem _ hmem)
      omega
  · rintro ⟨hsq, hno⟩
    refine ⟨hsq, ?_, ?_⟩
    · intro j hj
      obtain ⟨P, hPm, rfl⟩ := Multiset.mem_map.mp hj
      have hinfo := (Polynomial.mem_normalizedFactors_iff hXm.ne_zero).mp hPm
      by_contra hle
      push_neg at hle
      exact hno P (mem_smallPrimes.mpr ⟨hinfo.2.1, hinfo.1, hle⟩) (hinfo.2.2.trans (dvd_mul_right X Y))
    · intro j hj
      obtain ⟨P, hPm, rfl⟩ := Multiset.mem_map.mp hj
      have hinfo := (Polynomial.mem_normalizedFactors_iff hYm.ne_zero).mp hPm
      by_contra hle
      push_neg at hle
      exact hno P (mem_smallPrimes.mpr ⟨hinfo.2.1, hinfo.1, hle⟩) (hinfo.2.2.trans (dvd_mul_left Y X))


end
end OddtwinFourMarginCellProof
