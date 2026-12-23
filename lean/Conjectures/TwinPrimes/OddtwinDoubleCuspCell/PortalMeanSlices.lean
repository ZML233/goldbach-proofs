import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Average
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Weighted

section
/-
SPDX-License-Identifier: Apache-2.0
Generalized the first affine center in xiao-qiu-qiu's MeanSlices.lean,
OddtwinSignedSieveProducts, commit 17e32bd8b4538ac3c0867bbf017eb38c4cfea56f.
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Adapted from Conjectures.TwinPrimes.OddtwinFourMarginCell.Weighted,
Section 4 of the Goldbach proof library. The two marks use a common
divisor expansion with a weight on the complementary factors.
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.Char3ReflectionEngine OddtwinFourMarginCellProof
open Conjectures.Goldbach.DswProp26Bridge

noncomputable section
namespace PortalMean


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8500 in
def evenMark (r : ℝ) (n : ℕ) (l e c : ℝ) (m : Multiset ℕ) : ℝ :=
  mMark m fun d rest =>
    let t := (d.sum:ℝ)/n
    if t ∈ Set.Ico l e then (t-c)*FruitG1.Average.parityCut r n rest else 0

variable {K : Type} [Field K] [Fintype K]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8500 in
private lemma mark_eq_deg_slices {n : ℕ} (a b c : ℝ)
    (w : Multiset ℕ → ℝ) (W : K[X] → ℂ)
    (hw : ∀ Q : K[X], Squarefree Q →
      (w ((normalizedFactors Q).map Polynomial.natDegree) : ℂ) = W Q)
    {F : K[X]} (hF : F ∈ OddTwin.M K n) (hsq : Squarefree F) :
    (mMark ((normalizedFactors F).map Polynomial.natDegree) (fun u v =>
      if (u.sum : ℝ) / n ∈ Set.Ico a b then ((u.sum : ℝ) / n - c) * w v else 0) : ℂ) =
      ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => (d : ℝ) / n ∈ Set.Ico a b),
        (((d : ℝ) / n - c : ℝ) : ℂ) *
          ∑ D : OddTwin.M K d, if D.val ∣ F then W (F / D.val) else 0 := by
  let V := (normalizedFactors F).toFinset
  have hval : V.val = normalizedFactors F :=
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hF.1.ne_zero).mp hsq)
  have hvalprod (S : Finset K[X]) : (∏ P ∈ S, P) = S.val.prod := (Finset.prod_val S).symm
  have hprod : (∏ P ∈ V, P) = F := by
    rw [hvalprod, hval, prod_normalizedFactors_eq hF.1.ne_zero, hF.1.normalize_eq_self]
  have hprime (P : K[X]) (hP : P ∈ V) :=
    (Polynomial.mem_normalizedFactors_iff hF.1.ne_zero).mp (Multiset.mem_toFinset.mp hP)
  have hmon {S : Finset K[X]} (hS : S ⊆ V) : (∏ P ∈ S, P).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP => (hprime P (hS hP)).2.1
  have hnorm {S : Finset K[X]} (hS : S ⊆ V) :
      normalizedFactors (∏ P ∈ S, P) = S.val := by
    rw [hvalprod, normalizedFactors_prod_eq _ (fun P hP => (hprime P (hS hP)).1)]
    conv_rhs => rw [← Multiset.map_id S.val]
    exact Multiset.map_congr rfl fun P hP => (hprime P (hS hP)).2.1.normalize_eq_self
  have hdvd {S : Finset K[X]} (hS : S ⊆ V) : (∏ P ∈ S, P) ∣ F :=
    ⟨∏ P ∈ V \ S, P, by rw [mul_comm, Finset.prod_sdiff hS, hprod]⟩
  let good := V.powerset.filter fun S => ((∏ P ∈ S, P).natDegree : ℝ) / n ∈ Set.Ico a b
  let degrees := (Finset.range (n + 1)).filter fun d : ℕ => (d : ℝ) / n ∈ Set.Ico a b
  have hmaps : ∀ S ∈ good, (∏ P ∈ S, P).natDegree ∈ degrees := by
    intro S hS
    obtain ⟨hsub, hbox⟩ := mem_filter.mp hS
    have hle := natDegree_le_of_dvd (hdvd (mem_powerset.mp hsub)) hF.1.ne_zero
    rw [hF.2] at hle
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hbox⟩
  rw [← hval, ← as_fin Polynomial.natDegree V, Complex.ofReal_sum]
  trans ∑ S ∈ good,
    ((((∏ P ∈ S, P).natDegree : ℝ) / n - c : ℝ) : ℂ) * W (F / (∏ P ∈ S, P))
  · dsimp only [good]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hsub := mem_powerset.mp hS
    have hdeg : (S.val.map Polynomial.natDegree).sum = (∏ P ∈ S, P).natDegree := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (hprime P (hsub hP)).2.1)]
      rfl
    have hdiv : F / (∏ P ∈ S, P) = ∏ P ∈ V \ S, P := by
      apply mul_left_cancel₀ (hmon hsub).ne_zero
      rw [EuclideanDomain.mul_div_cancel' (hmon hsub).ne_zero (hdvd hsub),
        mul_comm, Finset.prod_sdiff hsub, hprod]
    have hrest : V \ S ⊆ V := Finset.sdiff_subset
    rw [hdeg, hdiv, ← hw _ (hsq.squarefree_of_dvd (hdvd hrest)), hnorm hrest]
    split_ifs <;> simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  have subsetV {S : Finset K[X]} (hS : S ∈ good) : S ⊆ V :=
    mem_powerset.mp (mem_filter.mp hS).1
  refine Finset.sum_bij
    (fun S hS => ⟨∏ P ∈ S, P, hmon (subsetV (mem_filter.mp hS).1), (mem_filter.mp hS).2⟩)
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, hdvd (subsetV (mem_filter.mp hS).1)⟩) ?_ ?_ ?_
  · intro S hS T hT heq
    have he : (∏ P ∈ S, P) = ∏ P ∈ T, P := congrArg Subtype.val heq
    apply Finset.val_injective
    rw [← hnorm (subsetV (mem_filter.mp hS).1), ← hnorm (subsetV (mem_filter.mp hT).1), he]
  · intro D hD
    have hDF : D.val ∣ F := (mem_filter.mp hD).2
    let S := (normalizedFactors D.val).toFinset
    have hsub : S ⊆ V := by
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors D.2.1.ne_zero hF.1.ne_zero).mp hDF
      exact fun _ hp => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    have hSD : (∏ P ∈ S, P) = D.val := by
      have hnd := (squarefree_iff_nodup_normalizedFactors D.2.1.ne_zero).mp (hsq.squarefree_of_dvd hDF)
      dsimp only [S]
      rw [hvalprod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
        prod_normalizedFactors_eq D.2.1.ne_zero, D.2.1.normalize_eq_self]
    have hdeg : (∏ P ∈ S, P).natDegree = d := by rw [hSD, D.2.2]
    refine ⟨S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsub, ?_⟩, hdeg⟩, Subtype.ext hSD⟩
    rw [hdeg]
    exact (mem_filter.mp hd).2
  · intro S hS
    have hdeg : (∏ P ∈ S, P).natDegree = d := (mem_filter.mp hS).2
    exact congrArg (fun k : ℕ => (((k : ℝ) / n - c : ℝ) : ℂ) * W (F / (∏ P ∈ S, P))) hdeg

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8500 in
private lemma Zc_typ_eq_deg_slices {n : ℕ} {a b c : ℝ} (hb : b < 1 / 2)
    {F : K[X]} (hF : F ∈ OddTwin.M K n) (hsq : Squarefree F) :
    (ZcBox n a b c ((normalizedFactors F).map Polynomial.natDegree) : ℂ) =
      ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => (d : ℝ) / n ∈ Set.Ico a b),
        (((d : ℝ) / n - c : ℝ) : ℂ) *
          ∑ D : OddTwin.M K d, if D.val ∣ F then (OddTwin.moebius K (F / D.val) : ℂ) else 0 := by
  rw [Zc_eq_mMark n c a b hb]
  refine mark_eq_deg_slices a b c (fun v => (-1 : ℝ) ^ v.card)
    (fun Q => (OddTwin.moebius K Q : ℂ)) ?_ hF hsq
  intro Q hQ
  rw [← dswMu_eq_moebius_of_squarefree hQ, dswMu, Multiset.card_map]
  push_cast
  rfl

-- Complementation exchanges monic divisors of degrees d and n - d.
omit [Fintype K] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8500 in
private lemma cofactor {n d : ℕ} {F : K[X]} (hF : F ∈ OddTwin.M K n)
    (D : OddTwin.M K d) (hD : D.val ∣ F) :
    F / D.val ∈ OddTwin.M K (n - d) ∧ F / D.val ∣ F ∧ F / (F / D.val) = D.val := by
  have hm := (mem_monicDivisors_iff hF.1.ne_zero).mpr ⟨D.2.1, hD⟩
  obtain ⟨hQ, hmul, hdiv⟩ := div_monic_of_mem_monicDivisors hF.1 hm
  refine ⟨⟨hQ, ?_⟩, ((mem_monicDivisors_iff hF.1.ne_zero).mp hdiv).2,
    div_div_monic_self hF.1 hm⟩
  have hdeg := congrArg natDegree hmul
  rw [D.2.1.natDegree_mul hQ, D.2.2, hF.2] at hdeg
  omega

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8500 in
private lemma sum_cofactor {n d : ℕ} (hd : d ≤ n) {F : K[X]} (hF : F ∈ OddTwin.M K n)
    (W : K[X] → ℂ) :
    (∑ D : OddTwin.M K d, if D.val ∣ F then W (F / D.val) else 0) =
      ∑ A : OddTwin.M K (n - d), if A.val ∣ F then W A.val else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun D hD => ⟨F / D.val, (cofactor hF D (mem_filter.mp hD).2).1⟩)
    (fun A hA => ⟨F / A.val, by
      have hm := (cofactor hF A (mem_filter.mp hA).2).1
      rwa [Nat.sub_sub_self hd] at hm⟩)
    (fun D hD => mem_filter.mpr ⟨mem_univ _, (cofactor hF D (mem_filter.mp hD).2).2.1⟩)
    (fun A hA => mem_filter.mpr ⟨mem_univ _, (cofactor hF A (mem_filter.mp hA).2).2.1⟩)
    (fun D hD => Subtype.ext (cofactor hF D (mem_filter.mp hD).2).2.2)
    (fun A hA => Subtype.ext (cofactor hF A (mem_filter.mp hA).2).2.2)
    (fun _ _ => rfl)

-- For fixed J the change of variables is J * B = C s * F + h.
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8500 in
private lemma affine_sum {n d y : ℕ} (hd : d ≤ n)
    {s : K} (hs : s ≠ 0) {h : K[X]} (hh : h - C (1 - s) * X ^ n ∈ dswV K n)
    (A : K[X]) (J : OddTwin.M K d) (W : K[X] → ℂ) :
    (∑ F ∈ dswM K n, if J.val ∣ C s * F + h then
      if A ∣ F ∧ dswRough K y (F * (C s * F + h)) then W ((C s * F + h) / J.val) else 0
      else 0) =
    ∑ B : OddTwin.M K (n - d),
      if A ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val))
      then W B.val else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun F hF => ⟨(C s * F + h) / J.val,
      (cofactor (affine_mem_M hh (mem_dswM_iff.mp (mem_filter.mp hF).1))
        J (mem_filter.mp hF).2).1⟩)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro F hF G hG heq
    have hmul := congrArg (fun B : OddTwin.M K (n - d) => J.val * B.val) heq
    dsimp only at hmul
    rw [EuclideanDomain.mul_div_cancel' J.2.1.ne_zero (mem_filter.mp hF).2,
      EuclideanDomain.mul_div_cancel' J.2.1.ne_zero (mem_filter.mp hG).2] at hmul
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hs) (add_right_cancel hmul)
  · intro B _
    have hJB : J.val * B.val ∈ OddTwin.M K n :=
      ⟨J.2.1.mul B.2.1, by rw [J.2.1.natDegree_mul B.2.1, J.2.2, B.2.2, Nat.add_sub_of_le hd]⟩
    let F := C s⁻¹ * (J.val * B.val - h)
    have hG : C s * F + h = J.val * B.val := by
      dsimp only [F]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul, sub_add_cancel]
    have hJ : J.val ∣ C s * F + h := ⟨B.val, hG⟩
    refine ⟨F, mem_filter.mpr ⟨mem_dswM_iff.mpr (inv_affine_mem_M hs hh hJB), hJ⟩,
      Subtype.ext ?_⟩
    apply mul_left_cancel₀ J.2.1.ne_zero
    exact (EuclideanDomain.mul_div_cancel' J.2.1.ne_zero hJ).trans hG
  · intro F hF
    have hu : IsUnit (C s : K[X]) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs)
    have hassoc : Associated F (C s * F) := ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
    dsimp only
    rw [EuclideanDomain.mul_div_cancel' J.2.1.ne_zero (mem_filter.mp hF).2, add_sub_cancel_right,
      mul_assoc, dswRough_C_mul_iff hs, hassoc.dvd_iff_dvd_right]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8500 in
theorem affine_slices {K : Type} [Field K] [Fintype K] (r : ℝ)
    {n y : ℕ} {a b a' b' c c' : ℝ} (hb' : b' < 1 / 2)
    {s : K} (hs : s ≠ 0) {h : K[X]} (hh : h - C (1 - s) * X ^ n ∈ dswV K n) :
    (∑ F ∈ dswM K n,
      let G := C s * F + h
      if dswRough K y (F * G) then
        ((evenMark r n a b c ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
        ((ZcBox n a' b' c' ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
      else 0) =
    ∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a b),
      ∑ d₂ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico a' b'),
        ((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - c' : ℝ) : ℂ)) *
          ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              FruitG1.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ)
            else 0 := by
  -- The first mark is already given by mMark, so only the second uses a half-degree bound.

  let Dbox := (Finset.range (n + 1)).filter fun d : ℕ => (d : ℝ) / n ∈ Set.Ico a b
  let Dbox' := (Finset.range (n + 1)).filter fun d : ℕ => (d : ℝ) / n ∈ Set.Ico a' b'
  let term (A J F : K[X]) :=
    if J ∣ C s * F + h then
      if A ∣ F ∧ dswRough K y (F * (C s * F + h)) then
        FruitG1.Average.evenWeight r n A * (OddTwin.moebius K ((C s * F + h) / J) : ℂ)
      else 0
    else 0
  have expand : ∀ F ∈ dswM K n,
      (if dswRough K y (F * (C s * F + h)) then
        (evenMark r n a b c ((normalizedFactors F).map Polynomial.natDegree) : ℂ) *
        (ZcBox n a' b' c' ((normalizedFactors (C s * F + h)).map Polynomial.natDegree) : ℂ)
      else 0) =
      ∑ d₁ ∈ Dbox, ∑ d₂ ∈ Dbox',
        ((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - c' : ℝ) : ℂ)) *
          ∑ A : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, term A.val J.val F := by
    intro F hF
    have hFm := mem_dswM_iff.mp hF
    by_cases hr : dswRough K y (F * (C s * F + h))
    · have hFsq : Squarefree F := hr.1.squarefree_of_dvd (dvd_mul_right _ _)
      have hGsq : Squarefree (C s * F + h) := hr.1.squarefree_of_dvd (dvd_mul_left _ _)
      have hleft := mark_eq_deg_slices a b c (FruitG1.Average.parityCut r n)
        (FruitG1.Average.evenWeight r n) (fun _ _ => rfl) hFm hFsq
      rw [ite_eq_left hr, evenMark, hleft,
        Zc_typ_eq_deg_slices hb' (affine_mem_M hh hFm) hGsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      have hd₁n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hd₁).1)
      rw [sum_cofactor hd₁n hFm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [mul_mul_mul_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases hA : A.val ∣ F <;> by_cases hJ : J.val ∣ C s * F + h <;> simp [term, hr, hA, hJ]
    · simp [term, hr]
  rw [Finset.sum_congr rfl expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
  have hd₂n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hd₂).1)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  exact affine_sum (y := y) hd₂n hs hh A.val J
    (fun B => FruitG1.Average.evenWeight r n A.val * (OddTwin.moebius K B : ℂ))

end PortalMean
end
end
