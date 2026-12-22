import Mathlib
import Conjectures.Erdos.P436.A19BandCycle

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

-- AffineElliott.FormulaCells
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ X : ℝ}
  {I : Finset ℕ}

def generalFactor (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (X α : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  (∏ j, (s j).amplitude X (splitScale X α) (c j).H) *
    generalArithmetic a b M s c w (splitScale X α)

theorem generalFactor_bound (ha : Forms a b) (hM : 0 < M) (hα : 0 < α)
    (hD : 1 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ i, (s i).admissible X α) → (∀ i, (c i).inBox X D) →
      ∀ w : ℕ → ℂ, Weight M w → ‖generalFactor a b M X α s c w‖ ≤ 1 := by
  filter_upwards [short_modulus hD hα,tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with X h hl hx s c hs hc w hw
  rw [generalFactor,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound fun j _ =>
    (s j).amplitude_bound hx (GeneralSite.split_le (hs j) hα hl) (c j).phase)).trans
  exact general_arithmetic_bound ha hM hw s (fun j => (h _ (c j).pos (hc j).1).1)

theorem general_wave (ha : Forms a b) (s : Fin k → GeneralSite) (c : Fin k → Candidate)
    (z : ℝ) (w : ℕ → ℂ) (hX : (formSize a b:ℝ) ≤ X) (hi : InScale X I) :
    joint a b (fun j => (s j).approx X z (c j).H) w I =
      (∏ j, (s j).amplitude X z (c j).H) *
      joint a b (fun j => positivePart ((s j).finitePart (c j) z))
        (fun n => w n * wave (logPhase a b (fun j => (c j).t)) n) I := by
  rw [joint,joint,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hp (i) := (mem_Ioc.mp (lin_in_scale ha hX hi n hn i)).1
  simp only [GeneralSite.approx,logWave_integer _ hp,positivePart,fun i => (hp i).ne',
    ite_false,GeneralSite.assemble,prod_mul_distrib]
  ring

theorem general_model_asymptotic (ha : Forms a b) (hM : 0 < M) (hα : 0 < α)
    (hu : α ≤ 1) (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ i, (s i).admissible X α) → (∀ i, (c i).inBox X D) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).approx X (splitScale X α) (c j).H) w I -
        generalFactor a b M X α s c w * cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤
          δ * X := by
  obtain ⟨η,hη,h⟩ := log_short ha D hD
  filter_upwards [h,short_transfer ha hM hu D hη hδ,short_modulus hD hα,
    eventually_ge_atTop (formSize a b:ℝ),eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with X hv he hl hx hx' hL
  intro s c hs hc w hw I hi
  let t := fun i => (c i).t
  have hq (j) := (hl _ (c j).pos (hc j).1).1
  rw [general_wave ha s c _ w hx hi,generalFactor,mul_assoc,← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound fun i _ =>
    (s i).amplitude_bound (zero_lt_one.trans_le hx') (GeneralSite.split_le (hs i) hα hL) (c i).phase)).trans
  exact he w _ hw (fun _ => (wave_norm _ _).le) I hi _
    ((cellIntegral_bound _ I).trans (hi.card_le hx')) (hv t (fun i => (hc i).2) I hi)
    _ (fun i => (c i).pos) (fun i => (hc i).1) _ _
    (fun i => (s i).finite_match (c i) (hq i))
    _ (general_arithmetic_residue ha hM hw s hq)

theorem cell_formula (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I -
        generalFactor a b M X α s c w * cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤
          δ * X := by
  filter_upwards [general_replacement hGRH ha hM hα hu hD he (half_pos hδ),
    general_model_asymptotic ha hM hα hu hD (half_pos hδ)] with X hr hm s c hs hc w hw I hi
  have h₁ := hr s c hs hc w hw I hi
  have h₂ := hm s c hs (fun j => (hc j).1) w hw I hi
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

end
end AffineElliott
end

-- AffineElliott.FreezeSite
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s : GeneralSite} {c : Candidate} {Y D ε z : ℝ} {n : ℕ}

theorem GeneralSite.model_disk (s : GeneralSite) (z : ℝ) (c : Candidate) :
    MultiplicativeDisk (s.model z c.H) := by
  refine ⟨?_,?_,?_⟩
  · rw [s.model_exact _ c.phase one_pos,smooth_one,rough_one,s.mult.1,c.phase.1.1,one_mul]
  · intro n hn
    rw [s.model_exact _ c.phase hn,norm_mul,c.phase.2 _ (parts_pos z hn).2,mul_one]
    exact s.mult.2.1 _ (parts_pos z hn).1
  · intro n m hn hm hnm
    have hc := (hnm.of_dvd_left (smooth_dvd hn z)).of_dvd_right (smooth_dvd hm z)
    rw [s.model_exact _ c.phase (Nat.mul_pos hn hm),s.model_exact _ c.phase hn,
      s.model_exact _ c.phase hm,smooth_mul z hn hm,rough_mul z hn hm,
      s.mult.2.2 _ _ (parts_pos z hn).1 (parts_pos z hm).1 hc,
      c.phase.1.2.2 _ _ (parts_pos z hn).2 (parts_pos z hm).2]
    ring

def GeneralSite.freeze (s : GeneralSite) (z : ℝ) (c : Candidate) : GeneralSite :=
  ⟨s.cutoff, s.model z c.H, c.H, s.model_disk z c, c.phase.1.2.1⟩

theorem GeneralSite.model_high (s : GeneralSite) (c : Candidate) (hn : 0 < n)
    (hs : smooth z n = 1) : s.model z c.H n = c.H n := by
  rw [s.model_exact _ c.phase hn, hs, s.mult.1, one_mul, rough_of_large hn hs]

theorem GeneralSite.freeze_value (c : Candidate) (hz : z ≤ s.cutoff) (hn : 0 < n) :
    (s.freeze z c).value n = s.model z c.H n := by
  have h1 : smooth z (rough s.cutoff n) = 1 := by
    rw [← min_eq_left hz, ← smooth_smooth z s.cutoff (parts_pos s.cutoff hn).2,
      smooth_rough _ hn, smooth_one]
  rw [value, marked, positivePart, ite_eq_right hn.ne']
  change s.model z c.H (smooth s.cutoff n) * c.H (rough s.cutoff n) = _
  rw [← s.model_high c (parts_pos _ hn).2 h1, split_input (s.model_disk z c) _ hn]

theorem GeneralSite.freeze_distance (s : GeneralSite) (z : ℝ) (c : Candidate) :
    distSq (s.freeze z c).f (twist c.χ c.t) s.cutoff ≤
      distSq s.f (twist c.χ c.t) s.cutoff := by
  unfold distSq
  apply sum_le_sum
  intro p hp
  have hp' : p.Prime := (mem_filter.mp hp).2
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sub_le_sub_left
  change _ ≤ (s.model z c.H p * _).re
  by_cases hz : (p:ℝ) ≤ z
  · rw [s.model_exact z c.phase hp'.pos, smooth_of_le hp'.pos hz, rough_prime z hp',
      ite_eq_right (not_lt.mpr hz), c.phase.1.1, mul_one]
  rw [s.model_high c hp'.pos (by rw [smooth_prime z hp',ite_eq_right hz])]
  by_cases hc : p.Coprime c.q
  · have he : twist c.χ c.t p = c.H p := (fullTwist_unit c.χ c.t hp'.pos hc).symm
    rw [he,c.phase.cancel hp'.pos,Complex.one_re]
    exact (abs_le.mp (disk_inner (s.mult.2.1 _ hp'.pos) (c.phase.1.2.1 _ hp'.pos))).2
  · have h0 := c.χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p c.q).mp hc)
    simp [twist,h0]

theorem Candidate.matchesSite.freeze (h : c.matchesSite s Y D ε) (z : ℝ) :
    c.matchesSite (s.freeze z c) Y D ε :=
  ⟨h.1,(s.freeze_distance z c).trans h.2⟩

theorem GeneralSite.freeze_splice (c : Candidate) (hz : z ≤ s.cutoff) (hn : 0 < n)
    {d : ℕ} (hd : 0 < d) :
    (s.freeze z c).spliced z c.H n d = s.model z c.H n := by
  have hs := splice_pos z hn hd
  rw [spliced, freeze_value c hz hs, s.model_exact z c.phase hs, spliceTwist,
    (splice_parts z hn hd).1, (splice_parts z hn hd).2, s.model_exact z c.phase hn]
  calc
    _ = s.f (smooth z n) * c.H (rough z n) * (c.H (rough z d) * conj (c.H (rough z d))) := by ring
    _ = _ := by rw [c.phase.cancel (parts_pos z hd).2,mul_one]

theorem GeneralSite.freeze_approx (c : Candidate) (Y : ℝ) (hz : z ≤ s.cutoff) (hn : 0 < n) :
    (s.freeze z c).approx Y z c.H n = floorRatio Y * s.model z c.H n := by
  rw [(s.freeze z c).approx_splice Y hz c.phase hn,
    sum_congr rfl (g:=fun _ => s.model z c.H n) (fun _ hd =>
      freeze_splice c hz hn (mem_Ioc.mp hd).1),sum_const,Nat.card_Ioc,Nat.sub_zero,
    nsmul_eq_mul,floorRatio,div_mul_eq_mul_div]

theorem conjChoice_floorRatio (e : Bool) (Y : ℝ) :
    conjChoice e (floorRatio Y) = floorRatio Y := by
  rw [floorRatio,map_div₀,map_natCast,conjChoice_map_real]

def GeneralSite.variant (s : GeneralSite) (z : ℝ) (c : Candidate) (e r : Bool) :=
  (if r then s else s.freeze z c).choose e

def GeneralSite.prefactor (s : GeneralSite) (Y z : ℝ) (c : Candidate) (e r : Bool) :=
  if r then (1:ℂ) else conjChoice e (s.amplitude Y z c.H)

theorem GeneralSite.variant_eq (s : GeneralSite) (c : Candidate) (e r : Bool) (z : ℝ) :
    (s.variant z c e r).cutoff = s.cutoff := by cases r <;> rfl

theorem Candidate.matchesSite.variant (h : c.matchesSite s Y D ε) (z : ℝ) (e r : Bool) :
    (c.choose e).matchesSite (s.variant z c e r) Y D ε := by
  cases r
  · exact (h.freeze z).choose e
  · exact h.choose e

theorem GeneralSite.prefactor_bound (c : Candidate) (e r : Bool) (hY : 0 < Y)
    (hz : z ≤ s.cutoff) : ‖s.prefactor Y z c e r‖ ≤ 1 := by
  unfold prefactor
  split
  · exact norm_one.le
  rw [conjChoice_norm]
  exact s.amplitude_bound hY hz c.phase

theorem GeneralSite.variant_scale (c : Candidate) (e r : Bool) (Y : ℝ)
    (hz : z ≤ s.cutoff) (hn : 0 < n) :
    conjChoice e (if r then s.value n else s.approx Y z c.H n) =
      s.prefactor Y z c e r * (s.variant z c e r).value n ∧
    s.prefactor Y z c e r * (s.variant z c e r).approx Y z (c.choose e).H n =
      (if r then 1 else floorRatio Y) * conjChoice e (s.approx Y z c.H n) := by
  cases r with
  | true =>
    simp [variant,prefactor,choose_value,choose_approx c e Y hz hn]
  | false =>
    simp only [variant,prefactor,Bool.false_eq_true,↓reduceIte,choose_value,freeze_value c hz hn,
      choose_approx (s:=s.freeze z c) c e Y hz hn,freeze_approx c Y hz hn, map_mul,
      conjChoice_floorRatio]
    rw [approx,positivePart,ite_eq_right hn.ne', map_mul]
    constructor
    · rfl
    · ring

end
end AffineElliott
end

-- AffineElliott.LocalReplacement
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {α A ε : ℝ} {s : ℕ → Fin k → GeneralSite}
    {c : ℕ → Fin k → Candidate}

def modelSite (Y α : ℝ) (s : GeneralSite) (c : Candidate) :=
  s.approx Y (splitScale Y α) c.H

def markedRow (a : Fin k → ℕ) (b : Fin k → ℤ)
    (s : Fin k → GeneralSite) (w : ℕ → ℂ) :=
  siteRow a b (fun j => (s j).value) w

def modelRow (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  siteRow a b (fun j => modelSite Y α (s j) (c j)) w

theorem markedRow_bound {s : Fin k → GeneralSite} {w : ℕ → ℂ} (hw : Weight M w)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (n : ℕ) : ‖markedRow a b s w n‖ ≤ 1 :=
  siteRow_bound a b (fun j => (s j).bound) hw n

theorem modelRow_bound {s : Fin k → GeneralSite} {w : ℕ → ℂ} {Y : ℝ}
    (hw : Weight M w) (hY : 0 < Y) (hα : 0 < α) (hl : 1 ≤ log Y)
    (hs : ∀ j, (s j).admissible Y α) (c : Fin k → Candidate)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (n : ℕ) : ‖modelRow a b Y α s c w n‖ ≤ 1 :=
  siteRow_bound a b (fun j => GeneralSite.approx_disk (c j) hY
    (GeneralSite.split_le (hs j) hα hl)) hw n

theorem replacement_switch_rule (hGRH : DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop)
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε) :
    SwitchRule X M (fun i j => (s i j).value)
      (fun i j => modelSite (X i) α (s i j) (c i j)) := by
  intro t a b ha j e r w hw
  let z := fun i => splitScale (X i) α
  let U := fun i l => (s i (j l)).variant (z i) (c i (j l)) (e l) (r l)
  let T := fun i l => (c i (j l)).choose (e l)
  let P := fun i l => (s i (j l)).prefactor (X i) (z i) (c i (j l)) (e l) (r l)
  have hh : negligible X fun i =>
      joint a b (fun l => (U i l).value) (w i) (closedDyad (X i)) -
      joint a b (fun l => modelSite (X i) α (U i l) (T i l)) (w i) (closedDyad (X i)) := by
    intro δ hδ
    filter_upwards [hX.eventually (general_replacement hGRH ha hM hα hu hA he hδ),
      hs, hc, hX.eventually_ge_atTop 0] with i hr hi hc' hx
    apply hr (U i) (T i) _ (fun l => (hc' (j l)).variant (z i) (e l) (r l))
      (w i) (hw i) _ (closedDyad_inScale hx)
    intro l
    simpa only [U, GeneralSite.admissible, GeneralSite.variant_eq] using hi (j l)
  apply joint_scaled_switch ha hX hw (c:=P) (r:=r) hh
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl l
  have hz := GeneralSite.split_le (hi (j l)) hα hl
  refine ⟨GeneralSite.prefactor_bound _ _ _ hx hz, fun n hn => ?_⟩
  have h := GeneralSite.variant_scale (c i (j l)) (e l) (r l) (X i) hz hn
  refine ⟨?_,?_,h.2⟩
  · simp only [switched,ite_apply]
    exact h.1
  · rw [chosen, conjChoice_norm]
    exact GeneralSite.approx_disk _ hx hz n

theorem replacement_separated (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hgap : FormGap a b D) :
    SeparatedMoments D X (fun i n => markedRow a b (s i) (w i) n -
      modelRow a b (X i) α (s i) (c i) (w i) n) :=
  (replacement_switch_rule hGRH hM hα hu hA he hX hs hc).separated ha hgap hX hw

theorem local_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C
      (localTest W (d+1) (fun n => markedRow a b (s i) (w i) n -
        modelRow a b (X i) α (s i) (c i) (w i) n)) / X i) atTop (𝓝 0) := by
  apply local_of_separated hX hH C W d (Nat.succ_pos _) _
    (replacement_separated hGRH ha hM hα hu hA he hX hw hs hc (formGap_spec a b))
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl n
  exact (norm_sub_le _ _).trans ((add_le_add (markedRow_bound (hw i) a b n)
    (modelRow_bound (hw i) hx hα hl hi (c i) a b n)).trans_eq (by norm_num))

end
end AffineElliott
end

-- AffineElliott.LocalCapture
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X K : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {α δ : ℝ} {s : ℕ → Fin k → GeneralSite}

def CoarseFit (s : GeneralSite) (c : Candidate) (Y B : ℝ) :=
  (c.q:ℝ) ≤ B ∧ |c.t| ≤ Y^B ∧ distSq s.f (twist c.χ c.t) s.cutoff ≤ B

theorem CoarseFit.unchoose {s : GeneralSite} {c : Candidate} {Y B : ℝ} (e : Bool)
    (h : CoarseFit (s.choose e) c Y B) : CoarseFit s (c.choose e) Y B := by
  cases e with
  | false => exact h
  | true =>
    refine ⟨h.1,?_,?_⟩
    · change |-c.t| ≤ Y^B
      rw [abs_neg]
      exact h.2.1
    · have he := distance_inverse c.χ c.t s.cutoff (fun n => conj (s.f n))
      simp only [starRingEnd_self_apply] at he
      exact he.trans_le h.2.2

theorem CoarseFit.matches {s : GeneralSite} {c : Candidate} {Y B ε : ℝ}
    (h : CoarseFit s c Y B) (hB : 1 ≤ B) (hl : B ≤ log Y) (he : B ≤ ε * log (log Y)) :
    c.matchesSite s Y B ε :=
  ⟨⟨h.1.trans (hl.trans ((rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le (hB.trans hl) hB))), h.2.1⟩, h.2.2.trans he⟩

theorem markedRow_eq (a : Fin k → ℕ) (b : Fin k → ℤ) (s : Fin k → GeneralSite)
    (w : ℕ → ℂ) (I : Finset ℕ) :
    (∑ n ∈ I, markedRow a b s w n) = markedSum a b (fun j => (s j).f)
      (fun j => (s j).B) (fun j => (s j).cutoff) w I := rfl

theorem coarse_dyad (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hK : Tendsto K atTop atTop) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible (X i) α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*X i ≤ ‖∑ n ∈ closedDyad (X i), markedRow a b s w n‖ →
        ∀ j, ∃ c, CoarseFit (s j) c (X i) (K i) := by
  obtain ⟨B,hB,h⟩ := inverse_at hGRH ha hM hα hu δ hδ
  filter_upwards [hX.eventually h,hX.eventually_ge_atTop 1,
    hX.eventually_ge_atTop (amplification (beta a b)*B),
    hK.eventually_ge_atTop B,hK.eventually_ge_atTop k] with i hi hx hx' hk hk' s hs w hw hl j
  obtain ⟨t,ht,hc⟩ := hi _ (closedDyad_inScale (zero_le_one.trans hx))
    (fun j => (s j).f) (fun j => (s j).B) (fun j => (s j).mult) (fun j => (s j).bounded)
    w hw (fun j => (s j).cutoff) hs hl
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := hc j
  refine ⟨⟨q,hq,χ,hχ,t j⟩, hq'.trans hk, ?_,hd.trans hk⟩
  refine (height_bound ha.2.2 hx (zero_le_one.trans hB) ht j).trans ?_
  apply (mul_le_mul_of_nonneg_right hx' (pow_nonneg (zero_le_one.trans hx) (k-1))).trans
  rw [← pow_succ', Nat.sub_add_cancel ha.1, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hx hk'

theorem no_coarse_separated (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hK : Tendsto K atTop atTop)
    (hs : ∀ i j, (s i j).admissible (X i) α) (hw : ∀ i, Weight M (w i))
    (hmiss : ∀ i, ¬ ∀ j, ∃ c, CoarseFit (s i j) c (X i) (K i)) :
    SeparatedMoments (formGap a b) X (fun i => markedRow a b (s i) (w i)) := by
  intro ι _ hi v hv e η hη
  let g := (Fintype.equivFin (ι × Fin k)).symm
  let A := spreadSlope g a
  let B := spreadOffset g a b v
  let U := fun i l => (s i (g l).2).choose (e (g l).1)
  let r := Classical.choice hi
  have hh := coarse_dyad hGRH (spread_forms ha (formGap_spec a b) hv g)
    hM hα hu hX hK hη
  filter_upwards [hh] with i hi
  have he : (∑ n ∈ closedDyad (X i), shiftWord v e (markedRow a b (s i) (w i)) n) =
      ∑ n ∈ closedDyad (X i), markedRow A B (U i) (shiftWord v e (w i)) n := by
    unfold markedRow
    rw [shiftWord_joint g]
    simp only [A,B,U,GeneralSite.choose_value,siteRow,joint]
  rw [he]
  by_contra! hlarge
  have hc := hi (U i) (fun l => hs i (g l).2) _
    (shiftWord_weight (hw i) v e) hlarge.le
  apply hmiss i
  intro j
  obtain ⟨c,hc'⟩ := hc (g.symm (r,j))
  refine ⟨c.choose (e r), CoarseFit.unchoose (e r) ?_⟩
  simpa only [U,Equiv.apply_symm_apply] using hc'

theorem local_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (Y : ℝ) (H : ℕ), B ≤ Y → B ≤ H →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∀ j, ∃ c, CoarseFit (s j) c Y B := by
  by_contra hf
  let B := fun i : ℕ => (i:ℝ)+1
  have hB : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have bad (i : ℕ) : ∃ (Y : ℝ) (H : ℕ), B i ≤ Y ∧ B i ≤ H ∧
      ∃ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) ∧
        ¬ ∀ j, ∃ c, CoarseFit (s j) c Y (B i) := by
    by_contra! hn
    apply hf
    exact ⟨B i,by dsimp [B]; simp,hn⟩
  choose X H hX hH s hs w hw hlarge hmiss using bad
  have hx := tendsto_atTop_mono hX hB
  have hh : Tendsto H atTop atTop := tendsto_atTop_mono (fun i => by
    have hi : (i:ℝ) ≤ H i := le_trans (by dsimp [B]; simp) (hH i)
    exact_mod_cast hi) tendsto_id
  have hv := no_coarse_separated hGRH ha hM hα hu hx hB hs hw hmiss
  have hsmall := separated_local_gowers hx hh C d
    (Eventually.of_forall fun i x => (markedRow_bound (s:=s i) (hw i) a b x).trans (by norm_num)) hv
  obtain ⟨i,hi,hpos⟩ := ((hsmall (δ/2) (by positivity)).and (hx.eventually_gt_atTop 0)).exists
  have he := (hlarge i).trans ((le_abs_self _).trans hi)
  exact (not_le.mpr (mul_lt_mul_of_pos_right (half_lt_self hδ) hpos)) he

end
end AffineElliott
end

-- AffineElliott.ModelBand
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {W : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {α A : ℝ}
    {c : ℕ → Fin k → Candidate}

def siteKernel (s : GeneralSite) (c : Candidate) (z : ℝ) :=
  positivePart (s.model z c.H)

def siteScalar (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) :=
  bandScalar W z (ratio s.f c.H)

theorem siteScalar_bound (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) :
    ‖siteScalar s c W z‖ ≤ 1 := bandScalar_bound (s.mult.ratio c.phase) W z

theorem siteKernel_bound (s : GeneralSite) (c : Candidate) (z : ℝ) (n : ℕ) :
    ‖siteKernel s c z n‖ ≤ 1 := positivePart_bound (s.model_disk z c).2.1 n

def modelIntegral (a : Fin k → ℕ) (b : Fin k → ℤ) (c : Fin k → Candidate) (Y : ℝ) :=
  cellIntegral (logPhase a b (fun j => (c j).t)) (closedDyad Y)

theorem kernel_asymptotic (ha : Forms a b) (hM : 0 < M) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (s : ℕ → Fin k → GeneralSite) {z : ℕ → ℝ}
    (hz : ∀ᶠ i in atTop, z i ≤ splitScale (X i) α ∧ ∀ j, ((c i j).q:ℝ) ≤ z i) :
    negligible X fun i =>
      joint a b (fun j => siteKernel (s i j) (c i j) (z i)) (w i) (closedDyad (X i)) -
      generalArithmetic a b M (s i) (c i) (w i) (z i) * modelIntegral a b (c i) (X i) := by
  intro δ hδ
  obtain ⟨η,hη,h⟩ := log_short ha A hA
  filter_upwards [hX.eventually h,hX.eventually (short_transfer ha hM hu A hη hδ),
    hX.eventually_ge_atTop (formSize a b),hX.eventually_ge_atTop 1,hc,hz]
    with i hv he hx hx' hi hi'
  have hI := closedDyad_inScale (zero_le_one.trans hx')
  let t := fun j => (c i j).t
  have hp := lin_in_scale ha hx hI
  have hh : joint a b (fun j => siteKernel (s i j) (c i j) (z i)) (w i) (closedDyad (X i)) =
      joint a b (fun j => positivePart ((s i j).finitePart (c i j) (z i)))
        (fun n => w i n * wave (logPhase a b t) n) (closedDyad (X i)) := by
    refine sum_congr rfl fun n hn => ?_
    have hpos (j) := (mem_Ioc.mp (hp n hn j)).1
    simp only [siteKernel, positivePart, logWave_integer t hpos, fun j => (hpos j).ne',
      ite_false,GeneralSite.assemble,prod_mul_distrib,t]
    ring
  have hm (j) : MatchesAbove (c i j).χ ((s i j).finitePart (c i j) (z i))
      (splitScale (X i) α) := by
    have h := (s i j).finite_match (c i j) (hi'.2 j)
    exact ⟨h.1,fun p hp h' => h.2 p hp (hi'.1.trans_lt h')⟩
  rw [hh]
  exact he (w i) _ (hw i) (fun _ => (wave_norm _ _).le) _ hI _
    ((cellIntegral_bound _ _).trans (closedDyad_card hx')) (hv t (fun j => (hi j).2) _ hI)
    _ (fun j => (c i j).pos) (fun j => (hi j).1) _ _ hm _
    (general_arithmetic_residue ha hM (hw i) (s i) hi'.2)

theorem arithmetic_band_compare (ha : Forms a b) (hM : 0 < M)
    {w : ℕ → ℂ} (hw : Weight M w) {W : ℕ} {z : ℝ} {c : Fin k → Candidate}
    (hm : M ≤ W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (s : Fin k → GeneralSite) :
    ‖generalArithmetic a b M s c w z -
      (∏ j, siteScalar (s j) (c j) W z) * generalArithmetic a b M s c w W‖ ≤
        2 * capBandCost a b W W := by
  have h1 := arithmetic_band ha hM hw hm hz hq hr s W
  have h2 := arithmetic_band ha hM hw hm le_rfl hq hr s W
  simp [bandScalar,primeBand] at h2
  rw [mul_comm (∏ j, siteScalar (s j) (c j) W z)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  rw [two_mul]
  refine add_le_add h1 ?_
  change ‖_ * (∏ j, siteScalar (s j) (c j) W z) - _‖ ≤ _
  rw [← sub_mul,norm_mul,norm_sub_rev]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (prod_unit_bound fun _ _ => siteScalar_bound _ _ _ _)).trans h2

theorem joint_model_band (ha : Forms a b) (hM : 0 < M) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (s : ℕ → Fin k → GeneralSite) :
    negligible X fun i =>
      joint a b (fun j => siteKernel (s i j) (c i j) (splitScale (X i) α)) (w i) (closedDyad (X i)) -
      joint a b (fun j n => siteScalar (s i j) (c i j) (W i) (splitScale (X i) α) *
        siteKernel (s i j) (c i j) (W i) n) (w i) (closedDyad (X i)) := by
  let z := fun i => splitScale (X i) α
  let P := fun i => ∏ j, siteScalar (s i j) (c i j) (W i) (z i)
  let G := fun i r => generalArithmetic a b M (s i) (c i) (w i) r
  let L := fun i => modelIntegral a b (c i) (X i)
  have h₁ := kernel_asymptotic ha hM hu hA hX hw hc s (z:=z)
    (hz.mono fun _ hi => ⟨le_rfl, fun j => (Nat.cast_le.mpr (hi.2 j)).trans hi.1⟩)
  have h₂ := kernel_asymptotic ha hM hu hA hX hw hc s (z:=fun i => W i)
    (hz.mono fun _ hi => ⟨hi.1, fun j => Nat.cast_le.mpr (hi.2 j)⟩)
  have hP (i) : ‖P i‖ ≤ 1 := prod_unit_bound fun _ _ => siteScalar_bound _ _ _ _
  have h₃ : negligible X fun i => (G i (z i) - P i * G i (W i)) * L i := by
    intro δ hδ
    obtain ⟨R,hR⟩ := eventually_atTop.mp (roots_eventually ha)
    filter_upwards [hz,hW.eventually_ge_atTop M,hW.eventually_ge_atTop R,hX.eventually_ge_atTop 1,
      (capBandCost_zero a b hW hW).eventually_le_const (by positivity : 0 < δ/4)]
      with i hi hm hr hx he
    have hh := arithmetic_band_compare ha hM (hw i) hm hi.1 hi.2
      (fun _ h => hR _ (hr.trans h.le)) (s i)
    have hl : ‖L i‖ ≤ 2*X i := (cellIntegral_bound _ _).trans (closedDyad_card hx)
    rw [norm_mul]
    exact (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left he (by norm_num))) hl
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  apply (negligible_add (h₁.sub (h₂.mul_bound (Eventually.of_forall hP))) h₃).congr
  refine Eventually.of_forall fun i => ?_
  rw [joint_scalar a b (fun j => siteScalar (s i j) (c i j) (W i) (splitScale (X i) α))]
  dsimp only [P,G,L,z]
  ring

end
end AffineElliott
end
