import Mathlib
import Conjectures.Erdos.P436.A21BandSwitch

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

-- AffineElliott.CandidateSeparation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

theorem primeExtension {f : ℕ → ℂ} (hf : MultiplicativeDisk f) :
    CompleteDisk (fromPrimes f) := by
  refine ⟨by simp [fromPrimes],fun n _ => ?_,fun _ _ => fromPrimes_mul _⟩
  rw [fromPrimes,Finsupp.prod,Nat.support_factorization,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf.2.1 _ (Nat.mem_primeFactors.mp hp).1.pos)

theorem dist_primeExtension (f g : ℕ → ℂ) (Y : ℝ) :
    distSq (fromPrimes f) g Y = distSq f g Y := by
  refine sum_congr rfl fun p hp => ?_
  rw [fromPrimes_prime _ (mem_filter.mp hp).2]

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ} {A B Y : ℝ}

theorem Candidate.inBox.mono {c : Candidate} (hc : c.inBox Y A)
    (hY : 1 ≤ Y) (hl : 1 ≤ log Y) (he : A ≤ B) : c.inBox Y B :=
  ⟨hc.1.trans (rpow_le_rpow_of_exponent_le hl he),
   hc.2.trans (rpow_le_rpow_of_exponent_le hY he)⟩

theorem matches_unique (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : GeneralSite, s.admissible X α →
    ∀ c e : Candidate, c.matchesSite s X A (fitCost α/4) →
      e.matchesSite s X B (fitCost α/4) → c.q = e.q ∧ HEq c.χ e.χ ∧ |c.t-e.t| < 400 := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    separate_twists hGRH (hA.trans (le_max_left A B)) hα] with X hx hl hs s ha c e hc he
  have hc' := hc.1.mono hx hl (le_max_left A B)
  have he' := he.1.mono hx hl (le_max_right A B)
  have hm := primeExtension s.mult
  obtain ⟨h,ht⟩ := hs _ ha.1 ha.2 _ _ hm hm (fun _ _ => rfl) _ _ hc'.1 he'.1
    c.χ e.χ c.t e.t hc'.2 he'.2 (by
      rw [dist_primeExtension,dist_primeExtension]
      refine (add_le_add hc.2 he.2).trans ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg hl)
      unfold fitCost
      nlinarith [mul_le_mul_of_nonneg_left hu hα.le])
  exact ⟨(h.unique c.primitive e.primitive).1,(h.unique c.primitive e.primitive).2,ht⟩

theorem supplied_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ Y : ℝ in atTop, ∀ H : ℕ, B ≤ H →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∀ c : Fin k → Candidate, (∀ j, (c j).matchesSite (s j) Y A (fitCost α/4)) →
          ∀ j, ((c j).q:ℝ) ≤ B := by
  obtain ⟨B,hB,hc⟩ := local_capture hGRH ha hM hα hu C d hδ
  refine ⟨B,hB,?_⟩
  have hf : 0 < fitCost α/4 := by have := fitCost_pos hα; positivity
  filter_upwards [matches_unique hGRH hα hu hA B,eventually_ge_atTop B,
    tendsto_log_atTop.eventually_ge_atTop B,loglog_grows.eventually_ge_atTop (B/(fitCost α/4))]
    with Y hsep hy hl hll H hh s hs w hw hm c he j
  obtain ⟨e,he'⟩ := hc Y H hy hh s hs w hw hm j
  have hmatch := he'.matches hB hl (by rw [mul_comm]; exact (div_le_iff₀ hf).mp hll)
  rw [(hsep _ (hs j) _ _ (he j) hmatch).1]
  exact he'.1

def Candidate.localStandard (c : Candidate) (s : GeneralSite) (k d : ℕ) (Y α : ℝ) :=
  c.standard s (k+d) Y α

theorem localStandard_matches {c : Candidate} {s : GeneralSite} {d : ℕ}
    (he : c.localStandard s k d Y α) (hl : 1 ≤ log Y) :
    c.matchesSite s Y ((k:ℝ)+d+1) (fitCost α/4) := by
  simpa only [Nat.cast_add] using Candidate.standard.matches he hl

theorem local_standard_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ Y : ℝ in atTop, ∀ H : ℕ, B ≤ H → H ≤ (closedDyad Y).card →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∃ c : Fin k → Candidate, ∀ j, (c j).localStandard (s j) k d Y α := by
  obtain ⟨B,hB,hc⟩ := local_inverse hGRH ha hM hα hu C d hδ
  refine ⟨B,hB,?_⟩
  have hf : 0 < fitCost α/4 := by have := fitCost_pos hα; positivity
  filter_upwards [eventually_ge_atTop B,tendsto_log_atTop.eventually_ge_atTop B,
    loglog_grows.eventually_ge_atTop (B/(fitCost α/4))]
    with Y hy hl hll H hh hH s hs w hw hm
  obtain ⟨c,he⟩ := hc Y H hy hh hH s hs w hw hm
  have hx := zero_lt_one.trans_le (hB.trans hy)
  refine ⟨c,fun j => ⟨(he.1 j).1.trans hl,(he.2.2 j).trans ?_,
    (he.1 j).2.trans (by rw [mul_comm]; exact (div_le_iff₀ hf).mp hll)⟩⟩
  have hr : Y/H ≤ Y := div_le_self hx.le (hB.trans hh)
  have hk := ha.1
  calc
    _ ≤ Y * Y^(k-1) * Y^(d+1) := by gcongr
    _ = Y^(k+d+1) := by rw [← pow_succ',← pow_add]; congr 1; omega

def conductorsEscape (c : ℕ → Fin k → Candidate) :=
  ∀ B : ℝ, ∀ᶠ i in atTop, ∃ j, B < (c i j).q

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {w : ℕ → ℕ → ℂ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

theorem local_escape (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4))
    (hesc : conductorsEscape c) (C : ℝ) (d : ℕ) :
    UniformSmall X H C d (fun i => markedRow a b (s i) (w i)) := by
  intro ε hε
  obtain ⟨B,_,hb⟩ := supplied_capture hGRH ha hM hα hu hA C d hε
  filter_upwards [hX.eventually hb,(tendsto_natCast_atTop_atTop.comp hH).eventually_ge_atTop B,
    hesc B,hs,hc] with i hi hh he hs' hc'
  rw [Real.norm_of_nonneg (maxTotal_nonneg zero_le_one
    (fun u m _ _ => blockGowers_le_one d u m fun n _ => markedRow_bound (hw i) a b n))]
  apply le_of_not_gt
  intro h
  obtain ⟨j,hj⟩ := he
  exact hj.not_ge (hi _ hh _ hs' _ (hw i) h.le _ hc' j)

theorem local_missing (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hxs : ∀ᶠ i in atTop, H i ≤ (closedDyad (X i)).card)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (C : ℝ) (d : ℕ)
    (hmiss : ∀ᶠ i in atTop, ¬ ∃ c : Fin k → Candidate,
      ∀ j, (c j).localStandard (s i j) k d (X i) α) :
    UniformSmall X H C d (fun i => markedRow a b (s i) (w i)) := by
  intro ε hε
  obtain ⟨B,_,hb⟩ := local_standard_capture hGRH ha hM hα hu C d hε
  filter_upwards [hX.eventually hb,(tendsto_natCast_atTop_atTop.comp hH).eventually_ge_atTop B,
    hmiss,hs,hxs] with i hi hh he hs' hx'
  rw [Real.norm_of_nonneg (maxTotal_nonneg zero_le_one
    (fun u m _ _ => blockGowers_le_one d u m fun n _ => markedRow_bound (hw i) a b n))]
  exact le_of_not_gt fun h => he (hi _ hh hx' _ hs' _ (hw i) h.le)

end
end AffineElliott
end

-- AffineElliott.Divergence
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

theorem gap_fraction (hGRH : DirichletLNonvanishingRightOfHalf)
    {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^D →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℝ), |s| ≤ X^D →
        ρ ≤ |s| → c * log (log X) < distSq (arch 0) (twist χ s) X := by
  obtain ⟨m,hm⟩ := exists_nat_gt (400/ρ)
  have hm' := (div_lt_iff₀ hρ).mp hm
  have hmp : 0 < m := by exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 400) hρ).trans hm
  refine ⟨1/16/((m:ℝ)^2),by positivity,?_⟩
  filter_upwards [polynomial_separation hGRH (A:=↑(D+1:ℕ)) (by simp) zero_lt_one,
    eventually_ge_atTop 1,eventually_ge_atTop (m:ℝ)] with X hx hx₁ hxm
  rw [rpow_natCast] at hx
  have hX : 0 < X := by linarith
  have step : X^D ≤ X^(D+1) := pow_le_pow_right₀ hx₁ (by omega)
  intro q _ hq χ s hs hgap
  have hms : |m*s| ≤ X^(D+1) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_succ']
    gcongr
  by_contra! hsmall
  have hf := (arch_phase (m*0)).1
  have h := (hx X (by rw [rpow_one,exp_log hX]) le_rfl _ _ hf hf (fun _ _ => rfl) 1 q
    (by rw [Nat.cast_one]; exact one_le_pow₀ hx₁) (hq.trans step) 1 (χ^m)
    (m*0) (m*s) (by rw [mul_zero,abs_zero]; positivity) hms (by
      rw [self_distance,zero_add]
      refine (amplify_distance χ 0 s X hmp).trans
        ((mul_le_mul_of_nonneg_left hsmall (sq_nonneg (m:ℝ))).trans ?_)
      rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)])).2
  rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact (hm'.trans_le (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg m))).not_ge h.le

variable {q b : ℕ} {f : ℕ → ℂ}

theorem twist_distance [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ b) (s t X : ℝ) :
    distSq (arch 0) (twist (quotientChar χ ψ) (s-t)) X =
      distSq (twist χ s) (twist ψ t) X := by
  refine sum_congr rfl fun p hp => ?_
  rw [twist_quotient_all χ ψ s t (mem_filter.mp hp).2.pos]
  simp [arch]

def ThinDistance (f g : ℕ → ℂ) :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℝ in atTop, distSq f g X ≤ c * log (log X)

theorem thin_of_bounded {g : ℕ → ℂ} {B : ℝ}
    (h : ∀ X, distSq f g X ≤ B) : ThinDistance f g := by
  intro c hc
  filter_upwards [loglog_grows.eventually_ge_atTop (B/c)] with X hX
  exact (h X).trans (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hX)

theorem continuous_twist_distance (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    Continuous (fun t : ℝ => distSq f (twist χ t) Y) := by
  unfold distSq
  refine continuous_finsetSum _ fun p hp => ?_
  simp only [twist,← arch_eq (mem_filter.mp hp).2.pos,arch]
  fun_prop

theorem rigid_fits (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s))
    {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) (D : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X^D → Close f X K t →
      (q:ℝ) ≤ K ∧ distSq f (twist χ t) X ≤ K ∧ |t-s| < ρ := by
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨c,hc,hgap⟩ := gap_fraction hGRH hρ (D+2)
  let u := min (c/4) (1/32)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [hgap,polynomial_separation hGRH (A:=↑(D+1:ℕ)) (by simp) zero_lt_one,
    hthin u hu,loglog_grows.eventually_ge_atTop (K/u),loglog_grows.eventually_ge_atTop 0,
    eventually_ge_atTop 2,eventually_ge_atTop |s|,eventually_ge_atTop K,
    eventually_ge_atTop (q:ℝ)] with X hg hp hd hK hL hx hs hk hq'
  intro t ht h
  obtain ⟨b,hb,hb',ψ,hψ,hψ'⟩ := h
  let _ : NeZero b := ⟨hb.ne'⟩
  have hlt : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hl : X ≤ X^(D+1) := le_self_pow₀ hlt (by omega)
  have hr : X^D ≤ X^(D+1) := pow_le_pow_right₀ hlt (by omega)
  have hd' := hψ'.trans (show K ≤ u * log (log X) by
    rw [mul_comm]; exact (div_le_iff₀ hu).mp hK)
  rw [rpow_natCast] at hp
  have hf' := primeExtension hf
  have ha := (hp X (by rw [rpow_one,exp_log hx₀]) le_rfl _ _ hf' hf' (fun _ _ => rfl)
    q b (hq'.trans hl) (hb'.trans (hk.trans hl)) χ ψ s t (hs.trans hl) (ht.trans hr) (by
      rw [dist_primeExtension,dist_primeExtension]
      linarith [mul_le_mul_of_nonneg_right (show u ≤ 1/32 from min_le_right ..) hL])).1
  obtain ⟨e,he⟩ := ha.unique hχ hψ
  subst b
  obtain rfl := eq_of_heq he
  refine ⟨hb',hψ',?_⟩
  by_contra! hlarge
  have hprod : ((q*q:ℕ):ℝ) ≤ X^(D+2) := by
    rw [Nat.cast_mul,pow_succ]
    exact mul_le_mul (hq'.trans hl) hq' (by positivity) (by positivity)
  have hdiff : |t-s| ≤ X^(D+2) := by
    rw [pow_succ]
    nlinarith [abs_sub t s,ht.trans hr,hs.trans hl, show 0 ≤ X^(D+1) by positivity]
  have hv := hg _ hprod (quotientChar χ χ) (t-s) hdiff hlarge
  rw [twist_distance] at hv
  have hh := disk_triangle (twist_disk χ t).disk hf' (twist_disk χ s) X
  rw [dist_primeExtension,dist_primeExtension] at hh
  linarith [mul_le_mul_of_nonneg_right (show u ≤ c/4 from min_le_left ..) hL]

def ConvergesToTwist (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (s : ℝ) :=
  ∀ ρ : ℝ, 0 < ρ → ∀ K : ℝ, ∀ D : ℕ,
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X^D → Close f X K t →
      (q:ℝ) ≤ K ∧ distSq f (twist χ t) X ≤ K ∧ |t-s| < ρ

theorem ConvergesToTwist.bound {χ : DirichletCharacter ℂ q} {s : ℝ}
    (ha : ConvergesToTwist f χ s) (hf : MultiplicativeDisk f)
    {K : ℝ} {D : ℕ}
    (h : ∃ᶠ X : ℝ in atTop, ∃ t : ℝ, |t| ≤ X^D ∧ Close f X K t) :
    (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq f (twist χ s) Y ≤ K := by
  have hnear (Y ρ : ℝ) (hr : 0 < ρ) :
      (q:ℝ) ≤ K ∧ ∃ t, dist t s < ρ ∧ distSq f (twist χ t) Y ≤ K := by
    obtain ⟨X,⟨t,ht,hc⟩,hu,hl⟩ := (h.and_eventually
      ((ha ρ hr K D).and (eventually_ge_atTop Y))).exists
    obtain ⟨hq',hd,hg⟩ := hu t ht hc
    exact ⟨hq',t,by rwa [Real.dist_eq],(distance_mono hf χ t hl).trans hd⟩
  refine ⟨(hnear 0 1 one_pos).1,fun Y => ?_⟩
  by_contra! hlarge
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_twist_distance f χ Y).continuousAt (x:=s)).eventually
      (lt_mem_nhds hlarge))
  obtain ⟨t,ht,hd⟩ := (hnear Y ρ hρ).2
  exact hd.not_gt (h ht)

theorem ConvergesToTwist.strong_iff {χ : DirichletCharacter ℂ q} {s : ℝ}
    (ha : ConvergesToTwist f χ s) (hf : MultiplicativeDisk f) (hq : 0 < q) :
    Strong f ↔ ∀ B : ℝ, ∃ Y : ℝ, B < distSq f (twist χ s) Y := by
  constructor
  · intro hs B
    obtain ⟨Y,hy,ht⟩ := ((hs q hq χ B).and (eventually_ge_atTop |s|)).exists
    exact ⟨Y,hy s ht⟩
  intro hu b hb ψ B
  let _ : NeZero b := ⟨hb.ne'⟩
  let K := max (b:ℝ) (B + 2 * ∑ p ∈ primes b, 1/(p:ℝ))
  by_contra h
  have hp : ∃ᶠ X : ℝ in atTop, ∃ t : ℝ, |t| ≤ X^1 ∧ Close f X K t := by
    refine (not_eventually.mp h).mono fun X hX => ?_
    push Not at hX
    obtain ⟨t,ht,hd⟩ := hX
    have hc := ψ.conductor_dvd_level
    refine ⟨t,by simpa using ht,ψ.conductor,Nat.pos_of_dvd_of_pos hc hb,
      (Nat.cast_le.mpr (Nat.le_of_dvd hb hc)).trans (le_max_left ..),
      ψ.primitiveCharacter,ψ.primitiveCharacter_isPrimitive,?_⟩
    have hv := replace_primitive (primeExtension hf) ψ (Y:=(b:ℝ)) le_rfl t X
    rw [dist_primeExtension,dist_primeExtension] at hv
    exact (hv.trans (add_le_add_left hd _)).trans (le_max_right ..)
  obtain ⟨Y,hY⟩ := hu K
  exact hY.not_ge ((ha.bound hf hp).2 Y)

theorem thin_convergence (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s)) :
    ConvergesToTwist f χ s :=
  fun _ hr => rigid_fits hGRH hf hq hχ hthin hr

theorem rigid_distance (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s))
    {K : ℝ} {D : ℕ}
    (h : ∃ᶠ X : ℝ in atTop, ∃ t : ℝ, |t| ≤ X^D ∧ Close f X K t) :
    (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq f (twist χ s) Y ≤ K :=
  (thin_convergence hGRH hf hq hχ hthin).bound hf h

theorem strong_iff_unbounded (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s)) :
    Strong f ↔ ∀ B : ℝ, ∃ Y : ℝ, B < distSq f (twist χ s) Y :=
  (thin_convergence hGRH hf hq hχ hthin).strong_iff hf hq

end
end AffineElliott
end
