import Mathlib
import Conjectures.Erdos.P436.A18LocalTests

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- AffineElliott.BandCycle
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M N W Q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {S : Finset ℕ} {w : ℕ → ℂ} {F Z : Fin k → ℕ → ℂ}

def withDigits (F Z : Fin k → ℕ → ℂ) (S : Finset ℕ) (j : Fin k) (n : ℕ) :=
  F j n * ∏ p ∈ S, digit p (Z j p) n

theorem withDigits_weight (hF : ∀ j, Weight Q (F j))
    (hZ : ∀ p ∈ S, ∀ j, ‖Z j p‖ ≤ 1) (j : Fin k) :
    Weight (modulus Q S) (withDigits F Z S j) := by
  have h0 := (hF j).enlarge (show Q ∣ modulus Q S from dvd_mul_right _ _)
  have hp (p) (he : p ∈ S) := (digit_disk (hZ p he j) p).enlarge
    (show p ∣ modulus Q S from dvd_mul_of_dvd_right (dvd_prod_of_mem id he) _)
  constructor
  · intro n
    exact congrArg₂ (· * ·) (h0.1 n) (prod_congr rfl fun p he => (hp p he).1 n)
  · intro n
    rw [withDigits,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h0.2 n)).trans
      (prod_unit_bound fun p he => (hp p he).2 _)

theorem exact_cycle_sample (ha : Forms a b) (hQ : 0 < Q) (hw : Weight Q w)
    (hF : ∀ j, Weight Q (F j)) (hN : formSize a b ≤ N) (hd : Q ∣ N) :
    cycle Q (periodicProduct Q a b w F) = joint a b F w (Ico N (N+N)) / N := by
  have hp := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have hn := (formSize_pos a b).trans_le hN
  rw [← periodicProduct_joint hQ (fun j => (hF j).1) w
      (fun n hn j => (mem_Ioc.mp (hp n hn j)).1),
    cycle_Ico (product_disk hw hF a b).1 hQ N hd,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

theorem digit_product_sample (ha : Forms a b) (hQ : 0 < Q) (hw : Weight Q w)
    (hF : ∀ j, Weight Q (F j)) (hN : formSize a b ≤ N)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ Q) (hZ : ∀ p ∈ S, ∀ j, ‖Z j p‖ ≤ 1)
    (hd : modulus Q S ∣ N) :
    joint a b (withDigits F Z S) w (Ico N (N+N)) / N =
      cycle Q (periodicProduct Q a b w F) * ∏ p ∈ S, digitMean a b p Z := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [modulus,prod_empty,mul_one] at hd
    simpa [show withDigits F Z ∅ = F by funext j n; simp [withDigits]] using (exact_cycle_sample ha hQ hw hF hN hd).symm
  | @insert p S hn ih =>
    obtain ⟨hp,hp'⟩ := hs p (mem_insert_self _ _)
    have hs' (l) (hl : l ∈ S) := hs l (mem_insert_of_mem hl)
    have hz (l) (hl : l ∈ S) := hZ l (mem_insert_of_mem hl)
    have hc : (modulus Q S).Coprime p := by
      apply Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr hp').symm
      exact Nat.Coprime.prod_left fun l hl =>
        (Nat.coprime_primes (hs' l hl).1 hp).mpr fun e => hn (e ▸ hl)
    have hm := modulus_pos hQ (fun _ h => (hs' _ h).1)
    have hw' := hw.enlarge (show Q ∣ modulus Q S from dvd_mul_right _ _)
    have hF' := withDigits_weight hF hz
    have he : modulus Q (insert p S) = modulus Q S * p := by
      rw [modulus,modulus,prod_insert hn]
      ring
    rw [he] at hd
    have hd' := (dvd_mul_right _ _).trans hd
    have hprod := independent_sample ha hm hp.pos hc hw' hF'
      (fun j => digit_disk (hZ p (mem_insert_self _ _) j) p) hN hd
    rw [exact_cycle_sample ha hm hw' hF' hN hd', ih hs' hz hd'] at hprod
    have hsteps : withDigits F Z (insert p S) =
        fun j n => withDigits F Z S j n * digit p (Z j p) n := by
      funext j n
      rw [withDigits,withDigits,prod_insert hn]
      ring
    rw [hsteps,← hprod, prod_insert hn, digitMean]
    ring

def LowLevel (M W : ℕ) := 0 < W ∧ ∀ p, Nat.Prime p → p ∣ M → p ≤ W

theorem LowLevel.of_le (hM : 0 < M) (hm : M ≤ W) : LowLevel M W :=
  ⟨hM.trans_le hm, fun _ _ hd => (Nat.le_of_dvd hM hd).trans hm⟩

theorem LowLevel.cap (hm : LowLevel M W) (J : ℕ) :
    LowLevel (capPeriod M W.factorial J) W := by
  refine ⟨hm.1,fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h|h
  · exact hm.2 _ hp h
  exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h)

theorem primeBand_good {z : ℝ} (hz : (W:ℝ) ≤ z) (hw : LowLevel M W)
    (J : ℕ) (p : ℕ) (hp : p ∈ primeBand W z) :
    p.Prime ∧ ¬p ∣ capPeriod M W.factorial J := by
  obtain ⟨pr,hl,_⟩ := (mem_primeBand hz).mp hp
  exact ⟨pr,fun h => (not_le.mpr hl) ((hw.cap J).2 _ pr h)⟩

def cappedSite (s : GeneralSite) (c : Candidate) (W J : ℕ) :=
  capWeight W.factorial J (s.finitePart c W)

def capRow (a : Fin k → ℕ) (b : Fin k → ℤ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  periodicProduct (capPeriod M W.factorial J) a b w (fun j => cappedSite (s j) (c j) W J)

theorem capRow_weight (a : Fin k → ℕ) (b : Fin k → ℤ) (J : ℕ)
    {s : Fin k → GeneralSite} {c : Fin k → Candidate}
    (hw : Weight M w) (hq : ∀ j, (c j).q ≤ W) :
    Weight (capPeriod M W.factorial J) (capRow a b M W J s c w) :=
  product_disk (hw.enlarge (dvd_mul_right _ _))
    (fun j => ((s j).factorial_stable (hq j)).weight W.factorial_pos J M) a b

end
end AffineElliott
end

-- AffineElliott.DigitSeparation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
theorem prod_linear_error {ι : Type*} (u : ι → ℂ) (h : ∀ i, ‖u i‖ ≤ 1)
    (S : Finset ι) :
    ‖(∏ i ∈ S, u i) - (1 + ∑ i ∈ S, (u i - 1))‖ ≤ (∑ i ∈ S, ‖u i - 1‖)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h0 : ‖(∏ j ∈ S, u j) - 1‖ ≤ ∑ j ∈ S, ‖u j - 1‖ := by
      simpa only [prod_const_one] using prod_change (g:=fun _ => (1:ℂ)) (f:=u) S
        (fun j _ => h j) (fun _ _ => norm_one.le)
    rw [prod_insert hi,sum_insert hi,sum_insert hi,
      show u i * (∏ j ∈ S, u j) - (1 + (u i - 1 + ∑ j ∈ S, (u j - 1))) =
        ((∏ j ∈ S, u j) - (1 + ∑ j ∈ S, (u j - 1))) +
           (u i - 1) * ((∏ j ∈ S, u j) - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))).trans ?_
    nlinarith [mul_nonneg (norm_nonneg (u i - 1)) (sum_nonneg (s:=S)
      (f:=fun j => ‖u j - 1‖) (fun _ _ => norm_nonneg _))]

def expectedDigit (p : ℕ) (v : ℂ) := 1 + (v - 1) / p

variable {k p W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {Z : Fin k → ℕ → ℂ} {v : ℂ} {z : ℝ}

theorem expectedDigit_bound (hp : 0 < p) (hv : ‖v‖ ≤ 1) : ‖expectedDigit p v‖ ≤ 1 := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have he : expectedDigit p v = ((↑((p:ℝ)-1) : ℂ) + v)/p := by
    rw [expectedDigit]
    push_cast
    have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp
    ring
  rw [he,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hp')]
  linarith

theorem digitMean_bound (a : Fin k → ℕ) (b : Fin k → ℤ) (hp : p.Prime)
    (hZ : ∀ j, ‖Z j p‖ ≤ 1) : ‖digitMean a b p Z‖ ≤ 1 :=
  cycle_norm hp.pos (product_disk (Weight.unit p) (fun j => digit_disk (hZ j) p) a b).2

theorem digit_independence (hp : p.Prime) (hr : SimpleRoots a b p)
    (hZ : ∀ j, ‖Z j p‖ ≤ 1) :
    ‖digitMean a b p Z - ∏ j, expectedDigit p (Z j p)‖ ≤
      (2*(k:ℝ))^2 * (1/(p:ℝ)^2) := by
  let u := fun j => expectedDigit p (Z j p)
  have he : digitMean a b p Z = 1 + ∑ j, (u j - 1) := by
    rw [digit_formula hp hr,sum_div]
    simp [u,expectedDigit]
  rw [he,norm_sub_rev]
  apply (prod_linear_error u (fun j => expectedDigit_bound hp.pos (hZ j)) univ).trans
  have hs : (∑ j, ‖u j - 1‖) ≤ k*(2/(p:ℝ)) := by
    refine (sum_le_card_nsmul _ _ (2/(p:ℝ)) fun j _ => ?_).trans_eq (by simp)
    simp only [u,expectedDigit,add_sub_cancel_left,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hZ j])
  exact (pow_le_pow_left₀ (by positivity) hs 2).trans_eq (by ring)

def bandScalar (W : ℕ) (z : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∏ p ∈ primeBand W z, expectedDigit p (f p)

theorem bandScalar_bound {f : ℕ → ℂ} (hf : MultiplicativeDisk f) (W : ℕ) (z : ℝ) :
    ‖bandScalar W z f‖ ≤ 1 := by
  refine prod_unit_bound fun p hp => ?_
  have h : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
  exact expectedDigit_bound h.pos (hf.2.1 _ h.pos)

theorem band_independence (hW : 0 < W) (hz : (W:ℝ) ≤ z)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p)
    (hZ : ∀ j, MultiplicativeDisk (Z j)) :
    ‖(∏ p ∈ primeBand W z, digitMean a b p Z) -
       ∏ j, bandScalar W z (Z j)‖ ≤ (2*(k:ℝ))^2 * (1/(W:ℝ)) := by
  have hp (p) (h : p ∈ primeBand W z) := (mem_primeBand hz).mp h
  unfold bandScalar
  rw [prod_comm (s:=univ)]
  apply (prod_change _ (fun p h => digitMean_bound _ _ (hp p h).1
    (fun j => (hZ j).2.1 _ (hp p h).1.pos)) (fun p h => prod_unit_bound fun j _ =>
      expectedDigit_bound (hp p h).1.pos ((hZ j).2.1 _ (hp p h).1.pos))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (square_reciprocal_tail hW (fun p h => (hp p h).2.1)) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun p h => digit_independence (hp p h).1
    (hr p (hp p h).2.1 (hp p h).1) (fun j => (hZ j).2.1 _ (hp p h).1.pos)

end
end AffineElliott
end

-- AffineElliott.ArithmeticBand
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M W J N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {s : Fin k → GeneralSite} {c : Fin k → Candidate} {z : ℝ}

def capMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  cycle (capPeriod M W.factorial J) (capRow a b M W J s c w)

def siteRatio (s : Fin k → GeneralSite) (c : Fin k → Candidate) (j : Fin k) :=
  ratio (s j).f (c j).H

def capBandCost (a : Fin k → ℕ) (b : Fin k → ℤ) (W J : ℕ) :=
  capCost a b J + (2*k*(formSize a b:ℝ) + (2*(k:ℝ))^2) * (1/(W:ℝ))

theorem capBandCost_zero (a : Fin k → ℕ) (b : Fin k → ℤ) {W J : ℕ → ℕ}
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop) :
    Tendsto (fun i => capBandCost a b (W i) (J i)) atTop (𝓝 0) := by
  have h := (capCost_zero a b).comp hJ
  have h' : Tendsto (fun i => 1/(W i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hW)
  simpa only [mul_zero, add_zero, capBandCost, Function.comp_def] using
    h.add (h'.const_mul (2*k*(formSize a b:ℝ) + (2*(k:ℝ))^2))

theorem band_sample (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : LowLevel M W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hN : formSize a b ≤ N)
    (hd : modulus (capPeriod M W.factorial J) (primeBand W z) ∣ N) :
    ‖dyadicAverage a b N w (fun j => (s j).finitePart (c j) z) -
      capMean a b M W J s c w * ∏ p ∈ primeBand W z, digitMean a b p (siteRatio s c)‖ ≤
        capCost a b J + 2*k*(formSize a b:ℝ) * (1/(W:ℝ)) := by
  let F := fun j => cappedSite (s j) (c j) W J
  let Z := siteRatio s c
  let S := primeBand W z
  let G := withDigits F Z S
  have hN' := (formSize_pos a b).trans_le hN
  have h0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN'
  have hF (j) : Weight (capPeriod M W.factorial J) (F j) :=
    ((s j).factorial_stable (hq j)).weight W.factorial_pos J M
  have hZ (j) : MultiplicativeDisk (Z j) := (s j).mult.ratio (c j).phase
  have hZ' (p) (h : p ∈ S) (j) := (hZ j).2.1 p ((mem_primeBand hz).mp h).1.pos
  have he := digit_product_sample ha (capPeriod_pos hM W.factorial_pos J)
    (hw.enlarge (dvd_mul_right _ _)) hF hN (primeBand_good hz hm J) hZ' hd
  change ‖dyadicAverage _ _ _ _ _ - cycle _ (periodicProduct _ a b w F) * _‖ ≤ _
  rw [← he,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ h0]
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  rw [← Nat.cast_mul,Nat.floor_natCast] at h
  apply (joint_change ha hw h (G:=G)
    (fun j n hn => by
      rw [positivePart,ite_eq_right hn.ne']
      exact ((s j).finite_disk (c j) z).2.1 _ hn)
    (fun j n _ => (withDigits_weight hF hZ' j).2 n)).trans
  refine (sum_le_sum (fun j _ => (s j).band_total hm.1 hz (hq j) (formSize a b*N) J)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,capCost]
  ring

theorem band_sample_independent (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : LowLevel M W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (hN : formSize a b ≤ N)
    (hd : modulus (capPeriod M W.factorial J) (primeBand W z) ∣ N) :
    ‖dyadicAverage a b N w (fun j => (s j).finitePart (c j) z) -
      capMean a b M W J s c w * ∏ j, bandScalar W z (siteRatio s c j)‖ ≤
        capBandCost a b W J := by
  have hh : ‖capMean a b M W J s c w‖ ≤ 1 :=
    cycle_norm (capPeriod_pos hM W.factorial_pos J) (capRow_weight a b J hw hq).2
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine (add_le_add (d:=(2*(k:ℝ))^2*(1/(W:ℝ))) (band_sample (s:=s) ha hM hw hm hz hq hN hd) ?_).trans_eq ?_
  · rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans
      (band_independence hm.1 hz hr (fun j => (s j).mult.ratio (c j).phase))
  · unfold capBandCost
    ring

theorem arithmetic_band_low (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : LowLevel M W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (s : Fin k → GeneralSite) (J : ℕ) :
    ‖generalArithmetic a b M s c w z -
      capMean a b M W J s c w * ∏ j, bandScalar W z (siteRatio s c j)‖ ≤
        capBandCost a b W J := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨P,hP,h⟩ := general_arithmetic_residue ha hM hw s
    (c:=c) (z:=z) (fun j => (Nat.cast_le.mpr (hq j)).trans hz) ε he
  let Q := modulus (capPeriod M W.factorial J) (primeBand W z)
  let N := Q*P*formSize a b
  have hQ : 0 < Q := modulus_pos (capPeriod_pos hM W.factorial_pos J)
    (fun _ h => ((mem_primeBand hz).mp h).1)
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (Nat.mul_pos hQ hP)
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h N hN (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
      (band_sample_independent ha hM hw hm hz hq hr hN
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))

theorem arithmetic_band (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : M ≤ W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (s : Fin k → GeneralSite) (J : ℕ) :
    ‖generalArithmetic a b M s c w z -
      capMean a b M W J s c w * ∏ j, bandScalar W z (siteRatio s c j)‖ ≤
        capBandCost a b W J :=
  arithmetic_band_low ha hM hw (LowLevel.of_le hM hm) hz hq hr s J

end
end AffineElliott
end

-- AffineElliott.CenteredRows
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k t M : ℕ} {ι : Type} [Fintype ι] {X : ℕ → ℝ}
    {a : Fin k → ℕ} {b : Fin k → ℤ} {w : ℕ → ℕ → ℂ}

def maskSign (r : ι → Bool) : ℂ := ∏ l, if r l then (1:ℂ) else -1

theorem maskSign_sum (ι : Type) [Fintype ι] [Nonempty ι] :
    (∑ r : ι → Bool, maskSign r) = 0 := by
  have h := Fintype.prod_sum (fun (_ : ι) (e : Bool) => if e then (1:ℂ) else -1)
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_neg_cancel, prod_const,
    card_univ, zero_pow (Fintype.card_ne_zero (α:=ι)), maskSign] using h.symm

def switched (j : Fin t → Fin k) (e r : Fin t → Bool)
    (F G : Fin k → ℕ → ℂ) (l : Fin t) (n : ℕ) :=
  conjChoice (e l) ((if r l then F else G) (j l) n)

def chosen (j : Fin t → Fin k) (e : Fin t → Bool)
    (G : Fin k → ℕ → ℂ) (l : Fin t) (n : ℕ) :=
  conjChoice (e l) (G (j l) n)

def rowDifference (a : Fin k → ℕ) (b : Fin k → ℤ) (F G : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) := siteRow a b F w n - siteRow a b G w n

theorem spread_difference (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (v : ι → ℕ) (e : ι → Bool) (F G : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :
    (∑ x ∈ I, shiftWord v e (rowDifference a b F G w) x) =
    ∑ r : ι → Bool, maskSign r * joint (spreadSlope g a) (spreadOffset g a b v)
      (switched (fun l => (g l).2) (fun l => e (g l).1) (fun l => r (g l).1) F G)
      (shiftWord v e w) I := by
  unfold joint
  simp only [mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun x _ => ?_
  let P := fun l (u : Bool) => (if u then (1:ℂ) else -1) *
    conjChoice (e l) (siteRow a b (if u then F else G) w (x+v l))
  have h : shiftWord v e (rowDifference a b F G w) x = ∏ l, ∑ u, P l u := by
    apply prod_congr rfl
    intro l _
    simp [rowDifference, P, sub_eq_add_neg]
  rw [h,Fintype.prod_sum]
  refine sum_congr rfl fun r _ => ?_
  dsimp [P]
  rw [prod_mul_distrib, spread_row g a b v e (fun l => if r l then F else G)]
  rfl

def SwitchRule (X : ℕ → ℝ) (M : ℕ) (F G : ℕ → Fin k → ℕ → ℂ) :=
  ∀ (t : ℕ) (A : Fin t → ℕ) (B : Fin t → ℤ), Forms A B →
    ∀ (j : Fin t → Fin k) (e r : Fin t → Bool) (z : ℕ → ℕ → ℂ), (∀ i, Weight M (z i)) →
    negligible X fun i =>
      joint A B (switched j e r (F i) (G i)) (z i) (closedDyad (X i)) -
      joint A B (chosen j e (G i)) (z i) (closedDyad (X i))

theorem SwitchRule.separated {F G : ℕ → Fin k → ℕ → ℂ} {D : ℕ}
    (h : SwitchRule X M F G) (ha : Forms a b) (hgap : FormGap a b D)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i)) :
    SeparatedMoments D X (fun i => rowDifference a b (F i) (G i) (w i)) := by
  intro ι _ _ v hv e
  let g := (Fintype.equivFin (ι × Fin k)).symm
  let A := spreadSlope g a
  let B := spreadOffset g a b v
  let j := fun l => (g l).2
  let p := fun l => e (g l).1
  let z := fun i => shiftWord v e (w i)
  let J := fun i f => joint A B f (z i) (closedDyad (X i))
  let U := fun (r : ι → Bool) i => J i (switched j p (fun l => r (g l).1) (F i) (G i))
  let R := fun i => J i (chosen j p (G i))
  have hh (r : ι → Bool) : negligible X (fun i => U r i - R i) :=
    h _ _ _ (spread_forms ha hgap hv g) j p (fun l => r (g l).1) z
      (fun i => shiftWord_weight (hw i) v e)
  have he := negligible_sum hX univ (fun r i => maskSign r * (U r i - R i))
    (fun r _ => (hh r).scale _)
  apply he.congr
  refine Eventually.of_forall fun i => ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, maskSign_sum, zero_mul, sub_zero]
  exact (spread_difference g a b v e (F i) (G i) (w i) _).symm

theorem joint_scalar (A : Fin t → ℕ) (B : Fin t → ℤ) (c : Fin t → ℂ)
    (F : Fin t → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint A B (fun j n => c j * F j n) w I = (∏ j, c j) * joint A B F w I := by
  simp only [joint,prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem joint_pointwise {A : Fin t → ℕ} {B : Fin t → ℤ}
    (ha : Forms A B) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    {F G : ℕ → Fin t → ℕ → ℂ} (hh : ∀ᶠ i in atTop, ∀ j n, 0 < n →
       ‖F i j n‖ ≤ 1 ∧ ‖G i j n‖ ≤ 1 ∧ ‖F i j n-G i j n‖ ≤ 1/X i) :
    negligible X (fun i => joint A B (F i) (w i) (closedDyad (X i)) -
      joint A B (G i) (w i) (closedDyad (X i))) := by
  apply negligible_of_bound hX (K:=2*t)
  filter_upwards [hh,hX.eventually_ge_atTop 1,hX.eventually_ge_atTop (formSize A B)]
    with i hi hx hform
  have hp := lin_in_scale ha hform (closedDyad_inScale (zero_le_one.trans hx))
  have hX' := zero_lt_one.trans_le hx
  rw [joint,joint,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((t:ℝ) * (1/X i)) ?_).trans ?_)
  · intro n hn
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ((hw i).2 n)).trans ?_
    have hj (j : Fin t) := hi j _ (mem_Ioc.mp (hp n hn j)).1
    refine (prod_change _ (fun j _ => (hj j).1) (fun j _ => (hj j).2.1)).trans ?_
    exact (sum_le_card_nsmul _ _ _ fun j _ => (hj j).2.2).trans_eq (by simp)
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (closedDyad_card hx) (by positivity)).trans_eq ?_
    field_simp

def floorRatio (Y : ℝ) : ℂ := (⌊Y⌋₊ : ℂ) / Y

theorem floorRatio_bound {Y : ℝ} (hy : 0 < Y) : ‖floorRatio Y‖ ≤ 1 := by
  rw [floorRatio,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hy.le,
    div_le_iff₀ hy,one_mul]
  exact Nat.floor_le hy.le

theorem floorRatio_error {Y : ℝ} (hy : 0 < Y) : ‖floorRatio Y-1‖ ≤ 1/Y := by
  rw [floorRatio,div_sub_one (Complex.ofReal_ne_zero.mpr hy.ne'),
    norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
      (Nat.floor_le hy.le))]
  exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one Y]) hy.le

theorem joint_scaled_switch {A : Fin t → ℕ} {B : Fin t → ℤ}
    (ha : Forms A B) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    {F G U T : ℕ → Fin t → ℕ → ℂ} {c : ℕ → Fin t → ℂ} {r : Fin t → Bool}
    (hmain : negligible X (fun i => joint A B (U i) (w i) (closedDyad (X i)) -
      joint A B (T i) (w i) (closedDyad (X i))))
    (hh : ∀ᶠ i in atTop, ∀ j, ‖c i j‖ ≤ 1 ∧ ∀ n, 0 < n →
        F i j n = c i j * U i j n ∧ ‖G i j n‖ ≤ 1 ∧
        c i j * T i j n = (if r j then 1 else floorRatio (X i)) * G i j n) :
    negligible X (fun i => joint A B (F i) (w i) (closedDyad (X i)) -
      joint A B (G i) (w i) (closedDyad (X i))) := by
  let V := fun i j n => c i j * T i j n
  have h₁ : negligible X (fun i => joint A B (F i) (w i) (closedDyad (X i)) -
      joint A B (V i) (w i) (closedDyad (X i))) := by
    have hb : ∀ᶠ i in atTop, ‖∏ j, c i j‖ ≤ 1 :=
      hh.mono fun _ h => prod_unit_bound fun j _ => (h j).1
    apply (hmain.mul_bound hb).congr
    filter_upwards [hh,hX.eventually_ge_atTop (formSize A B),hX.eventually_ge_atTop 0]
      with i hi hx hx'
    have hp := lin_in_scale ha hx (closedDyad_inScale hx')
    dsimp only [V]
    rw [mul_sub, joint_scalar A B (c i) (T i), ← joint_scalar A B (c i) (U i)]
    exact congrArg (· - _) (sum_congr rfl fun n hn => congrArg (w i n * ·)
      (prod_congr rfl fun j _ => ((hi j).2 _ (mem_Ioc.mp (hp n hn j)).1).1.symm))
  have h₂ : negligible X (fun i => joint A B (V i) (w i) (closedDyad (X i)) -
      joint A B (G i) (w i) (closedDyad (X i))) := by
    apply joint_pointwise ha hX hw
    filter_upwards [hh,hX.eventually_gt_atTop 0] with i hi hx j n hn
    obtain ⟨_,hG,hT⟩ := (hi j).2 n hn
    dsimp only [V]
    rw [hT]
    split
    · simpa using And.intro hG (show (0:ℝ) ≤ 1/X i by positivity)
    · refine ⟨?_,hG,?_⟩
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (floorRatio_bound hx)).trans hG
      · rw [← sub_one_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hG).trans (floorRatio_error hx)
  exact (negligible_add h₁ h₂).congr (Eventually.of_forall fun i => by ring)

end
end AffineElliott
end

-- AffineElliott.PairedJet
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X x y L U V : ℝ} {I : Finset ℕ} {d u v R P : ℕ} {φ f : ℝ → ℝ}

def twoStep (u v : ℕ) (φ : ℝ → ℝ) (x : ℝ) := φ (x+u) - φ (x+v)

theorem wave_twoStep (u v : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    wave (twoStep u v φ) x = wave φ (x+u) * conj (wave φ (x+v)) := by
  simp only [wave,twoStep,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem Cells.add_of_overlap (hi : InScale X I) (hx : Cells (overlap I R) x) (hu : u ≤ R) :
    Cells I (x+u) := by
  obtain ⟨h₁,h₂⟩ := overlap_cells hx
  exact hi.cells_between h₁ h₂ (by simp) (by gcongr)

theorem Differentiates.pair (hf : Differentiates I φ f) (hi : InScale X I) (hu : u ≤ R) (hv : v ≤ R) :
    Differentiates (overlap I R) (twoStep u v φ) (twoStep u v f) := by
  intro x hx
  exact ((hf _ (hx.add_of_overlap hi hu)).comp_add_const x (u:ℝ)).sub
    ((hf _ (hx.add_of_overlap hi hv)).comp_add_const x (v:ℝ))

theorem Differentiates.pair_value (hf : Differentiates I φ f) (hi : InScale X I)
    (hx : Cells (overlap I R) x) (hu : u ≤ R) (hv : v ≤ R) :
    ∃ t, Cells I t ∧ |twoStep u v φ x| = |f t| * |(u:ℝ)-v| := by
  have hh := hx.add_of_overlap hi hu
  have hh' := hx.add_of_overlap hi hv
  rcases le_total u v with h|h
  · obtain ⟨t,ht,he⟩ := hf.between hi hh hh' (by gcongr)
    refine ⟨t,ht,?_⟩
    rw [twoStep,abs_sub_comm,he,abs_mul,add_sub_add_left_eq_sub,abs_sub_comm (v:ℝ)]
  obtain ⟨t,ht,he⟩ := hf.between hi hh' hh (by gcongr)
  refine ⟨t,ht,?_⟩
  rw [twoStep,he,abs_mul,add_sub_add_left_eq_sub]

theorem Jet.pair (hi : InScale X I) (hφ : Jet I φ (d+1) L U V) (hu : u ≤ R) (hv : v ≤ R) :
    Jet (overlap I R) (twoStep u v φ) d
      (L*|(u:ℝ)-v|) (U*|(u:ℝ)-v|) (V*|(u:ℝ)-v|) := by
  induction d generalizing φ with
  | zero =>
    rw [Jet] at hφ
    obtain ⟨f,hf,hs⟩ := hφ
    rw [Jet] at hs ⊢
    obtain ⟨g,w,hg,hw,he⟩ := hs
    refine ⟨_,_,hf.pair hi hu hv,hg.pair hi hu hv,?_⟩
    intro x hx
    obtain ⟨t,ht,et⟩ := hg.pair_value hi hx hu hv
    obtain ⟨r,hr,er⟩ := hw.pair_value hi hx hu hv
    refine ⟨(hw.pair hi hu hv x hx).continuousAt,?_⟩
    rw [et,er]
    exact ⟨mul_le_mul_of_nonneg_right (he _ ht).2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ ht).2.2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ hr).2.2.2 (by positivity)⟩
  | succ d ih =>
    rw [Jet] at hφ ⊢
    obtain ⟨f,hf,hs⟩ := hφ
    exact ⟨_,hf.pair hi hu hv,ih hs⟩

theorem pairShift_weight {B : Type*} (a : B → ℕ) {w : ℕ → ℂ} (hw : Weight P w) (i j : B) :
    Weight P (pairShift a w i j) := by
  constructor
  · intro n
    rw [pairShift,pairShift,add_right_comm n P,add_right_comm n P,
      hw.1,hw.1]
  exact fun x => (pairShift_bound a hw.2 i j x).trans_eq (one_mul _)

theorem pairShift_wave {B : Type*} (a : B → ℕ) (w : ℕ → ℂ) (φ : ℝ → ℝ) (i j : B) :
    pairShift a (fun n => w n * wave φ n) i j =
      fun n => pairShift a w i j n * wave (twoStep (a i) (a j) φ) n := by
  funext n
  simp only [pairShift, Nat.cast_add, wave_twoStep, ← starRingEnd_apply, map_mul]
  ring

theorem trim_sum (hi : InScale X I) (R : ℕ) (p : ℕ → ℝ) (hp : ∀ x, p x ≤ 1) :
    ∑ n ∈ I, p n ≤ (∑ n ∈ overlap I R, p n) + R := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h,overlap]
  obtain ⟨a,b,_,rfl⟩ := hi.endpoints h
  have hh : Ico a b \ overlap (Ico a b) R ⊆ Ico (b-R) b := by
    intro n hn
    simp only [Finset.mem_sdiff,overlap,mem_filter,mem_Ico] at hn
    rw [mem_Ico]
    omega
  have hc := card_le_card hh
  rw [Nat.card_Ico] at hc
  have hr : (Ico a b \ overlap (Ico a b) R).card ≤ R := by omega
  conv_lhs => rw [← sum_sdiff (show overlap (Ico a b) R ⊆ Ico a b from filter_subset _ _),add_comm]
  apply add_le_add le_rfl
  exact (sum_le_card_nsmul _ _ 1 (fun x _ => hp x)).trans (by simpa using Nat.cast_le (α:=ℝ) |>.mpr hr)

variable {k : ℕ} {T B C : ℝ} {w : ℕ → ℂ}

def scaledJet (I : Finset ℕ) (φ : ℝ → ℝ) (k d : ℕ) (X T B C : ℝ) :=
  Jet I φ d (slopeFloor X T B k d) (C*B/X^(d+1)) (C*B/X^(d+2))

theorem scaledJet.pair (hi : InScale X I) (hφ : scaledJet I φ k (d+1) X T B C)
    (hu : u ≤ R) (hv : v ≤ R) :
    scaledJet (overlap I R) (twoStep u v φ) k d X T (B * (|(u:ℝ)-v| / X)) C := by
  have hs := Jet.pair hi hφ hu hv
  unfold scaledJet slopeFloor
  unfold slopeFloor at hs
  convert hs using 1 <;> rw [pow_succ _ (d+1)] <;> ring

theorem scaledJet.sum (hi : InScale X I) (h₀ : 1 ≤ X) (ht : 2 ≤ T)
    (hd : 0 < d) (hc₀ : 0 ≤ C) (hc : C ≤ T)
    (hx : T^(requiredPower k d) ≤ X) (hb : T^(switchPower k d) ≤ B)
    (hu : B ≤ X^d) (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w)
    (hj : scaledJet I φ k d X T B C) :
    ‖∑ n ∈ I, w n * wave φ n‖ ≤ 9*X/T := by
  have hx₀ := zero_lt_one.trans_le h₀
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ := (by positivity : 0 < T^(switchPower k d)).trans_le hb
  obtain ⟨H,W,hW,hPW,hH,hHW,he⟩ := grid_choice hd hx₀ ht hP hp hb hu
  exact grid_cancellation hi h₀ hw hP hPW hW hHW ht₁ hH hj
    (by unfold slopeFloor; positivity) (by positivity) (by positivity) (tuned_grid ht hp hc hx he)

end
end AffineElliott
end

-- AffineElliott.SpacedBoxes
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open OAI.Erdos3
open scoped BigOperators

def spaced (h l : ℕ) (i : Fin h) := i.val * l

theorem spaced_max {h : ℕ} (l : ℕ) (i : Fin h) : spaced h l i ≤ h*l :=
  Nat.mul_le_mul_right l i.isLt.le

theorem spaced_range {h : ℕ} (l : ℕ) {i j : Fin h} (hij : i ≠ j) :
    (l:ℝ) ≤ |(spaced h l i:ℝ)-spaced h l j| ∧
    |(spaced h l i:ℝ)-spaced h l j| ≤ (↑(h*l):ℝ) := by
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (spaced_max l i)
  have hj := Nat.cast_le (α:=ℝ) |>.mpr (spaced_max l j)
  constructor
  · have h (a b : Fin h) (hab : a < b) : (spaced h l a:ℝ) + l ≤ spaced h l b := by
      have h₁ := Nat.mul_le_mul_right l (show a.val+1 ≤ b.val from hab)
      rw [Nat.add_mul,one_mul] at h₁
      exact_mod_cast h₁
    rcases lt_or_gt_of_ne hij with he|he
    · linarith only [h i j he,neg_le_abs ((spaced _ l i:ℝ)-spaced _ l j)]
    · linarith only [h j i he,le_abs_self ((spaced _ l i:ℝ)-spaced _ l j)]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans hi,
    (sub_le_self _ (by positivity)).trans hj⟩

theorem spaced_width (h l s : ℕ) :
    boxWidth (fun _ => spaced h l) s ≤ s*(h*l) := by
  rw [boxWidth]
  refine (sum_le_sum (g:=fun _ => h*l) fun _ _ => Finset.sup_le fun i _ => spaced_max _ i).trans_eq ?_
  simp

theorem pairedBox_disk {H : Type*} [Fintype H] [Nonempty H] (v : ℕ → H → ℕ)
    (s : ℕ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (x : ℕ) :
    (pairedBox v s f x).re ≤ 1 :=
  (Complex.re_le_norm _).trans ((pairedBox_bound v s hf x).trans_eq (one_pow _))

variable {X T B C : ℝ} {I : Finset ℕ} {k P d h l s : ℕ} {φ : ℝ → ℝ} {w : ℕ → ℂ}

def meshCost (X T : ℝ) (h l s : ℕ) := 9*X/T + s*((↑(h*l):ℝ) + 2*X/h)

theorem scaledJet.boxes [NeZero h] (hi : InScale X I) (h₀ : 1 ≤ X) (ht : 2 ≤ T)
    (hd : 0 < d) (hc₀ : 0 ≤ C) (hc : C ≤ T) (hx : T^(requiredPower k d) ≤ X)
    (hb₀ : 0 ≤ B) (hb : T^(switchPower k d) ≤ B * ((l:ℝ)/X)^s) (hu : B ≤ X^d)
    (hl : (↑(h*l):ℝ) ≤ X) (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w)
    (hj : scaledJet I φ k (d+s) X T B C) :
    (∑ n ∈ I, (pairedBox (fun _ => spaced h l) s (fun x => w x * wave φ x) n).re) ≤
      meshCost X T h l s := by
  have ht₀ : 0 < T := by linarith
  have hx₀ := zero_lt_one.trans_le h₀
  induction s generalizing I w φ B with
  | zero =>
    rw [pow_zero,mul_one] at hb
    simp only [pairedBox,← Complex.re_sum,meshCost,Nat.cast_zero,zero_mul,add_zero]
    exact (Complex.re_le_norm _).trans (scaledJet.sum hi h₀ ht hd hc₀ hc hx hb hu hP hp hw hj)
  | succ s ih =>
    let u := spaced h l
    let v := fun _ : ℕ => u
    let F (i j : Fin h) x := (pairedBox v s (pairShift u (fun n => w n * wave φ n) i j) x).re
    have hF (i j : Fin h) (x : ℕ) : F i j x ≤ 1 := by
      unfold F
      rw [pairShift_wave]
      apply pairedBox_disk
      intro n
      rw [norm_mul,wave_norm,mul_one]
      exact (pairShift_weight u hw i j).2 n
    have hdiag (i : Fin h) : (∑ x ∈ I, F i i x) ≤ 2*X :=
      (sum_le_card_nsmul _ _ 1 fun x _ => hF i i x).trans (by simpa using hi.card_le h₀)
    have hoff (i j : Fin h) (hij : i ≠ j) :
        (∑ x ∈ I, F i j x) ≤ meshCost X T h l s + ↑(h*l) := by
      apply (trim_sum hi (h*l) _ (hF i j)).trans (add_le_add_left _ _)
      let r := |(u i:ℝ)-u j| / X
      obtain ⟨hr,hr'⟩ := spaced_range l hij
      have hr₀ : 0 ≤ r := by unfold r; positivity
      have h₁ : T^(switchPower k d) ≤ B*r*((l:ℝ)/X)^s := by
        rw [pow_succ', ← mul_assoc] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hx₀.le) hb₀) (by positivity))
      have h₂ : B*r ≤ X^d :=
        (mul_le_of_le_one_right hb₀ ((div_le_one hx₀).mpr (hr'.trans hl))).trans hu
      have hj' := scaledJet.pair hi hj (spaced_max l i) (spaced_max l j)
      simp only [F, pairShift_wave]
      exact ih (hi.overlap _) (mul_nonneg hb₀ hr₀) h₁ h₂ (pairShift_weight u hw i j) hj'
    change (∑ n ∈ I, (pairedBox v (s+1) _ n).re) ≤ _
    simp only [pairedBox,expect_re,real_sum_expect]
    have hp' : 0 ≤ meshCost X T h l s + ↑(h*l) := by unfold meshCost; positivity
    refine (pair_expect_diagonal hp' hdiag hoff).trans_eq ?_
    unfold meshCost
    push_cast
    ring

variable {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}

def phaseRow (w : ℕ → ℂ) (φ : ℝ → ℝ) (n : ℕ) := w n * wave φ n

theorem phaseRow_bound (hw : Weight P w) (φ : ℝ → ℝ) (n : ℕ) :
    ‖phaseRow w φ n‖ ≤ 1 := by rw [phaseRow,norm_mul,wave_norm,mul_one]; exact hw.2 n

def boxFactor (k s : ℕ) := (k:ℝ)*(12+3*s)

theorem log_high_boxes [NeZero h] (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ (h:ℝ)) (hd : 0 < d)
    (hc : slopeMajorant (beta a b) (d+(s+1)) ≤ h)
    (hs : packingCost (beta a b) (d+(s+1)) < h)
    (hx : (h:ℝ)^(requiredPower k d) ≤ X)
    (hb : (h:ℝ)^(switchPower k d) ≤ momentSize (beta a b) t X * ((l:ℝ)/X)^(s+1))
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hl : (↑(h*l):ℝ) ≤ X/h) (hP : 0 < P) (hp : (P:ℝ) ≤ h) (hw : Weight P w) :
    ∑ n ∈ I, (pairedBox (fun _ => spaced h l) (s+1) (phaseRow w (logPhase a b t)) n).re ≤
      boxFactor k (s+1) * (X/h) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  have ht₁ : 1 ≤ (h:ℝ) := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ : 0 < momentSize (beta a b) t X := by
    by_contra! hn
    exact (not_lt.mpr (hb.trans (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)))) (by positivity)
  have hc₀ := zero_le_one.trans (slopeMajorant_ge (beta a b) (d+(s+1)))
  obtain ⟨u,r,m,v⟩ := scale_hierarchy k d
  have hL := (pow_le_pow_right₀ ht₁ (((u.trans r).trans m).trans v)).trans hx
  have hh := (le_self_pow₀ ht₁ (lossPower_pos k).ne').trans hL
  have hbad := slope_packing ha.2.2 hX hi hb₀ ht₁ hL (d+(s+1)) hs
  let p := fun n => (pairedBox (fun _ => spaced h l) (s+1) (phaseRow w (logPhase a b t)) n).re
  have hn (n) : 0 ≤ p n := pairedBox_nonneg _ _ _ _
  have he (J : Finset ℕ) : ‖∑ n ∈ J, (p n:ℂ)‖ = ∑ n ∈ J, p n := by
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => hn _)]
  rw [← he]
  refine le_trans (sparse_sum hi (by positivity) (by unfold meshCost; positivity :
      0 ≤ meshCost X h h l (s+1)) hbad ?_ ?_) ?_
  rotate_right
  · unfold meshCost boxFactor
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h' := (one_le_div ht₀).mpr hh
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [h',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (s+1))]
  · intro n
    rw [Complex.norm_real,Real.norm_of_nonneg (hn _)]
    exact pairedBox_disk _ _ (phaseRow_bound hw _) _
  intro J _ hJ hg
  rw [he]
  exact scaledJet.boxes hJ h₀ ht hd hc₀ hc hx hb₀.le hb hu
    (hl.trans (div_le_self hx₀.le ht₁)) hP hp hw (regular_log ha hX hJ t h _ hg)

end
end AffineElliott
end

-- AffineElliott.LocalOscillation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k P h s d H : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}
    {X B C δ : ℝ} {w : ℕ → ℂ}

def localFrequency (v t : Fin k → ℝ) (X : ℝ) (H s : ℕ) :=
  momentSize v t X * ((H:ℝ)/X)^s

def frequencyThreshold (k d h s : ℕ) := (h:ℝ)^(switchPower k d) * (4*(h:ℝ)^2)^s

theorem line_mesh (ht : 0 < (h:ℝ)) (hx : 0 < X) (hH : 4*(h:ℝ)^2 ≤ H)
    (hh : (H:ℝ) ≤ 2*X) (hb₀ : 0 ≤ B) (hb : frequencyThreshold k d h s ≤ B*((H:ℝ)/X)^s) :
    ∃ l : ℕ, (↑(h*l):ℝ) ≤ X/h ∧ 2*(↑(h*l):ℝ) ≤ H/h ∧
      (h:ℝ)^(switchPower k d) ≤ B*((l:ℝ)/X)^s := by
  let l := ⌊(H:ℝ)/(2*(h:ℝ)^2)⌋₊
  have hu : (l:ℝ) * (2*(h:ℝ)^2) ≤ H :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hl : (H:ℝ) ≤ 4*(h:ℝ)^2*l := by
    have h₁ : (H:ℝ) < ((l:ℝ)+1)*(2*(h:ℝ)^2) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    linarith
  refine ⟨l,?_,?_,?_⟩
  · rw [Nat.cast_mul, le_div_iff₀ ht]; linarith
  · rw [Nat.cast_mul, le_div_iff₀ ht]; linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (4*(h:ℝ)^2)^s)
  refine hb.trans ?_
  rw [mul_assoc,← mul_pow,div_mul_eq_mul_div,mul_comm (l:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hl hx.le) _) hb₀

def signalCost (d : ℕ) (δ : ℝ) := blockDensity d * δ^(2^(d+1)) / 2

theorem signalCost_pos (d : ℕ) (hδ : 0 < δ) : 0 < signalCost d δ :=
  half_pos (mul_pos (blockDensity_pos _) (by positivity))

theorem spaced_maximal [NeZero h] {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hx : 1 ≤ X) (hδ : 0 < δ) (ht : (s+1:ℕ)/ (h:ℝ) ≤ signalCost s δ)
    {l : ℕ} (hl : 2*(↑(h*l):ℝ) ≤ H/h) :
    maxTotal X H C (blockGowers (s+1) f) ≤
      2*X*δ + bandFactor C / signalCost s δ *
        ∑ n ∈ closedDyad X, (pairedBox (fun _ => spaced h l) (s+1) f n).re := by
  let v := fun _ : ℕ => spaced h l
  let p := fun n => (pairedBox v (s+1) f n).re
  have hμ := signalCost_pos s hδ
  refine le_trans (localSup_sum_bound hδ.le zero_le_one hμ p (pairedBox_nonneg _ _ _)
    (fun _ _ a m _ => blockGowers_le_one s a m (fun x _ => hf x)) ?_) ?_
  · intro x _ a m ha hf'
    have hb := blockGowers_pairedBox v s hf a m ha.1
    rw [one_pow,mul_one] at hb
    have h₁ : 2 * (boxWidth v (s+1):ℝ) ≤ signalCost s δ * m := by
      have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (s+1))
      have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H)
      have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr ha.2.1) hμ.le
      have h₅ : (boxWidth v (s+1):ℝ) ≤ (↑(s+1):ℝ)*↑(h*l) := by
        rw [← Nat.cast_mul]
        exact_mod_cast spaced_width h l (s+1)
      rw [div_mul_eq_mul_div,mul_div_assoc] at h₃
      linarith only [h₂,h₃,h₄,h₅]
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hf'.le (2^(s+1))) (blockDensity_pos s).le)
        (Nat.cast_nonneg (α:=ℝ) m)
    unfold signalCost at h₁ ⊢
    dsimp [p]
    linarith only [hb,h₁,h₂]
  · rw [one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (closedDyad_card hx) hδ.le) le_rfl

theorem log_high_maximal [NeZero h] (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (ht : 2 ≤ (h:ℝ)) (hd : 0 < d) (hδ : 0 < δ) (hC : (s+1:ℕ)/(h:ℝ) ≤ signalCost s δ)
    (hc : slopeMajorant (beta a b) (d+(s+1)) ≤ h)
    (hs : packingCost (beta a b) (d+(s+1)) < h)
    (hx : (h:ℝ)^(requiredPower k d) ≤ X) (hH : 4*(h:ℝ)^2 ≤ H) (hh : (H:ℝ) ≤ 2*X)
    (hb : frequencyThreshold k d h (s+1) ≤ localFrequency (beta a b) t X H (s+1))
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hP : 0 < P) (hp : (P:ℝ) ≤ h) (hw : Weight P w) (C : ℝ) :
    maxTotal X H C (blockGowers (s+1) (phaseRow w (logPhase a b t))) ≤
      (2*δ + bandFactor C / signalCost s δ * boxFactor k (s+1)/h) * X := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  obtain ⟨l,hl,hl',hbl⟩ := line_mesh (show 0 < (h:ℝ) by positivity) hx₀ hH hh
    (momentSize_nonneg _ _ hx₀.le) hb
  have hh' := log_high_boxes ha hX (closedDyad_inScale hx₀.le) ht hd hc hs hx hbl hu hl hP hp hw
  have hd' := div_nonneg (bandFactor_pos C).le (signalCost_pos s hδ).le
  refine (spaced_maximal (C:=C) (phaseRow_bound hw _) h₀ hδ hC hl').trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh' hd')).trans_eq (by ring)

theorem log_local_decay (ha : Forms a b)
    {X : ℕ → ℝ} {H : ℕ → ℕ} {t : ℕ → Fin k → ℝ} {w : ℕ → ℕ → ℂ} {A : ℝ}
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, (H i:ℝ) ≤ 2*X i)
    (hP : 0 < P) (hw : ∀ᶠ i in atTop, Weight P (w i))
    (ht : ∀ᶠ i in atTop, ∀ j, |t i j| ≤ X i ^ A)
    (hb : Tendsto (fun i => localFrequency (beta a b) (t i) (X i) (H i) (s+1)) atTop atTop)
    (C : ℝ) :
    UniformSmall X H C s (fun i => phaseRow (w i) (logPhase a b (t i))) := by
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  let d := ⌈A+1⌉₊+1
  have hd : 0 < d := Nat.succ_pos _
  have ha' : A+1 ≤ (d:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hn : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have e₁ : Tendsto (fun h : ℕ => (↑(s+1):ℝ)/h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have e₂ : Tendsto (fun h : ℕ => bandFactor C / signalCost s δ * boxFactor k (s+1)/h)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  let v := beta a b
  obtain ⟨h,h₂,hp,hc,hs,he,he'⟩ := ((hn.eventually_ge_atTop 2).and
    ((hn.eventually_ge_atTop P).and ((hn.eventually_ge_atTop (slopeMajorant v (d+(s+1)))).and
    ((hn.eventually_gt_atTop (packingCost v (d+(s+1)))).and
    ((e₁.eventually_le_const (signalCost_pos s hδ)).and (e₂.eventually_le_const (half_pos hε))))))).exists
  have : NeZero h := ⟨(Nat.cast_pos.mp (show (0:ℝ) < h by linarith)).ne'⟩
  filter_upwards [hX.eventually_ge_atTop (2*shiftRadius v),hX.eventually_ge_atTop 1,
    hX.eventually_ge_atTop ((h:ℝ)^(requiredPower k d)),(hn.comp hH).eventually_ge_atTop (4*(h:ℝ)^2),
    hh,hw,ht,hX.eventually (momentSize_eventually v A),hb.eventually_ge_atTop
      (frequencyThreshold k d h (s+1))] with i hx hx₁ hx' hhi hhi' hwi hti hmi hbi
  have hu : momentSize v (t i) (X i) ≤ (X i)^d :=
    (hmi (t i) hti).trans ((rpow_le_rpow_of_exponent_le hx₁ ha').trans_eq (rpow_natCast _ _))
  rw [Real.norm_of_nonneg (maxTotal_nonneg zero_le_one (fun a' m _ _ =>
    blockGowers_le_one s a' m fun n _ => phaseRow_bound hwi _ n))]
  refine (log_high_maximal ha hx h₂ hd hδ he hc hs hx' hhi hhi' hbi hu hP hp hwi C).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold δ at *; linarith only [he']) (zero_le_one.trans hx₁)

end
end AffineElliott
end
