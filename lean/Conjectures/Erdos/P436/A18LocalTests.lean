import Mathlib
import Conjectures.Erdos.P436.A17Separate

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

-- AffineElliott.LocalTests
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {D m : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ} {δ : ℝ}
    {S : Finset (ℕ → ℂ)} {W : WordFamily}

theorem wordScore_sum (hX : Tendsto X atTop atTop)
    (hV : SeparatedMoments D X V) (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hs : ∀ w ∈ S, ∀ j, ‖w j‖ ≤ 1) (m : ℕ) (δ : ℝ) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i), wordScore S D m δ (V i) x) ≤
      S.card * (D:ℝ) * 4 * (3 * exp (m * (δ^2/2)) * X i) := by
  have he : ∀ᶠ i in atTop, ∀ q : WordQuery S D,
      (∑ x ∈ closedDyad (X i), exp ((∑ j : Fin m,
        (queryWeight m q j * V i (x+classPositions D m q.2.1 j)).re) * δ)) ≤
      3 * exp (m * (δ^2/2)) * X i := by
    refine Filter.eventually_all.mpr fun q => ?_
    simpa only [Fintype.card_fin] using
      hV.exponential hX (classPositions_gap D m q.2.1) (queryWeight m q) δ
        (hb.mono fun i hi x j => queryWeight_bound hs hi m q j _)
  filter_upwards [he] with i hi
  unfold wordScore
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun q _ => hi q).trans_eq ?_
  simp only [nsmul_eq_mul, card_univ, WordQuery, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_bool]
  push_cast
  ring

theorem short_word_sum (hX : Tendsto X atTop atTop)
    (hV : SeparatedMoments D X V) (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hD : 0 < D) (hm : 0 < m) (hδ : 0 < δ) (hs : WordNet S (W.words (D*m)) (D*m) δ)
    (hc : (S.card:ℝ) ≤ exp (m * (δ^2/4))) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i), blockWord W (V i) x (D*m)) ≤
      (12*δ + 24*D*exp (-(m * (δ^2/4)))) * X i := by
  filter_upwards [wordScore_sum hX hV hb hs.1 m δ, hX.eventually_ge_atTop 1, hb] with i hi hx hbi
  have hh := sum_le_sum (s := closedDyad (X i)) fun x _ =>
    blockWord_score hbi hD hm hδ hs x
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hh
  have hx' : 0 ≤ X i := by linarith
  have h1 := mul_le_mul_of_nonneg_right (closedDyad_card hx) (show 0 ≤ 6*δ by positivity)
  have h2 := hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg D))
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
  refine hh.trans ((add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_)
  rw [show -(m*(δ^2/4)) = (m*(δ^2/4)+m*(δ^2/2))-m*δ^2 by ring, exp_sub, exp_add]
  ring

theorem short_word_small (hX : Tendsto X atTop atTop)
    (hV : SeparatedMoments D X V) (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hD : 0 < D) (W : WordFamily) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ᶠ i in atTop,
      (∑ x ∈ closedDyad (X i), blockWord W (V i) x h) ≤ ε * X i := by
  let δ := ε/24
  have hδ : 0 < δ := by unfold δ; positivity
  have h1 : Tendsto (fun m : ℕ => D*m) atTop atTop :=
    tendsto_id.const_mul_atTop' hD
  have h2 : Tendsto (fun m : ℕ => 24*(D:ℝ)*exp (-(m*(δ^2/4)))) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => (m:ℝ)*(δ^2/4)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)).const_mul (24*(D:ℝ))
  obtain ⟨m, ⟨hm,hm'⟩,S,hs,hc⟩ := (((eventually_gt_atTop (0:ℕ)).and
    (h2.eventually_le_const (half_pos hε))).and
      (h1.eventually (W.entropy δ hδ ((δ^2/4)/D) (by positivity)))).exists
  change (S.card:ℝ) ≤ exp (δ^2/4/D * ↑(D*m)) at hc
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0),
    mul_comm] at hc
  refine ⟨D*m, Nat.mul_pos hD hm, ?_⟩
  filter_upwards [short_word_sum hX hV hb hD hm hδ hs hc, hX.eventually_ge_atTop 0] with i hi hx
  exact hi.trans (mul_le_mul_of_nonneg_right (by dsimp [δ] at *; linarith) hx)

theorem separated_local_words (hX : Tendsto X atTop atTop) {H : ℕ → ℕ}
    (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (hD : 0 < D)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2) (hv : SeparatedMoments D X V) :
    LocalSmall X H C (fun i => blockWord W (V i)) := by
  apply localSmall_of_majorants hX hH (by norm_num : (0:ℝ) < 2)
    (hb.mono fun _ hi a m _ _ => blockWord_bound hi W a m)
  intro δ hδ
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨h,hh,hs⟩ := short_word_small hX hv hb hD W ε hε
  refine ⟨6*h, ?_⟩
  filter_upwards [hb, hs] with i hbi hi
  refine ⟨fun x => blockWord W (V i) x h, fun x => blockWord_nonneg hbi W _ _, hi, ?_⟩
  intro a m hm _ hlarge
  exact (mul_le_mul_of_nonneg_right hlarge.le (Nat.cast_nonneg _)).trans
    (blockWord_windows hbi W a m h hm hh)

def localTest (W : WordFamily) (s : ℕ) (f : ℕ → ℂ) (a m : ℕ) :=
  blockWord W f a m + blockGowers s f a m

theorem local_of_separated (hX : Tendsto X atTop atTop) {H : ℕ → ℕ}
    (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (d : ℕ) (hD : 0 < D)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2) (hv : SeparatedMoments D X V) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1) (V i)) / X i)
      atTop (𝓝 0) :=
  LocalSmall.limit hX ((separated_local_words hX hH C W hD hb hv).add
    (separated_local_gowers hX hH C d hb hv) (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) ≤ 2)
      (hb.mono fun _ hi a m _ _ => ⟨blockWord_bound hi W a m,
        blockGowers_le_two _ _ _ fun x _ => hi x⟩))

end
end AffineElliott
end

-- AffineElliott.Corrections
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem restore_twist (s : PhaseSite) (c : Candidate) (τ y : ℝ) :
    distSq s.f (twist c.χ (c.t+τ)) y ≤ distSq (c.errorPhase s) (arch τ) y + 2*c.q := by
  let T := otherPrimes y c.q
  have ht : T ⊆ primes y := filter_subset _ _
  have hr : ∑ p ∈ T, charge s.f (twist c.χ (c.t+τ)) p ≤ distSq (c.errorPhase s) (arch τ) y := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun p hp _ =>
      charge_nonneg (c.error_phase s).1 (arch_phase τ).1 (mem_filter.mp hp).2))
    refine sum_le_sum fun p hp => ?_
    have h := other_prime hp
    have hc := h.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
    have e : twist c.χ (c.t+τ) p = c.H p * arch τ p := by
      rw [Candidate.H,fullTwist_unit _ _ h.pos hc,twist,twist,
        ← arch_eq h.pos,← arch_eq h.pos,arch_add,mul_assoc]
    simp only [charge,Candidate.errorPhase,ratio,e,map_mul,mul_assoc,le_refl]
  have h : ∑ p ∈ primes y \ T, charge s.f (twist c.χ (c.t+τ)) p ≤ 2*c.q := by
    refine omitted_cost c.pos ?_ ?_
    · intro p hp
      obtain ⟨l,r⟩ := mem_sdiff.mp hp
      exact by_contra fun he => r (mem_filter.mpr ⟨l,he⟩)
    · intro p hp
      have pr := (mem_filter.mp (mem_sdiff.mp hp).1).2
      rw [charge,div_le_iff₀ (Nat.cast_pos.mpr pr.pos)]
      linarith [(summand_budget s.phase.1.disk c.χ (c.t+τ) pr).2,
        show (1:ℝ) ≤ p by exact_mod_cast pr.one_le]
  rw [sum_sdiff_eq_sub ht] at h
  change ∑ p ∈ primes y, charge s.f (twist c.χ (c.t+τ)) p ≤ _
  linarith

theorem model_corrections (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ), Weight M w →
    (∀ i, (s i).admissible X α) →
    δ ≤ ‖arithmeticMean a b M s c w (splitScale X α)‖ →
    (∀ i, δ ≤ ‖(s i).amplitude X (splitScale X α) (c i).H‖) →
    ∀ i, ((c i).q:ℝ) ≤ C ∧ ∃ τ : ℝ, |τ| < 400 ∧
      distSq (s i).f (twist (c i).χ ((c i).t+τ)) (s i).cutoff ≤ C := by
  obtain ⟨D,hD,h⟩ := finite_inverse hGRH ha hM hδ
  obtain ⟨E,hE,he⟩ := amplitude_inverse hGRH hα hδ
  refine ⟨4*D+2*E,by linarith,?_⟩
  filter_upwards [he,tendsto_log_atTop.eventually_ge_atTop 1] with X hm hl
  intro s c w hw had hf ham i
  have hz : 0 ≤ splitScale X α := (exp_pos _).le
  have hy : splitScale X α ≤ (s i).cutoff :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans (had i).1
  obtain ⟨hq,hd⟩ := h s c w hw _ hz hf i
  obtain ⟨τ,hτ,ht⟩ := hm (s i) (c i) (had i) (ham i)
  refine ⟨by linarith,τ,hτ,?_⟩
  apply (restore_twist (s i) (c i) τ _).trans
  have hg := recover_distance ((c i).error_phase (s i)) hz hy τ
  linarith only [hg,ht,hd,hq]

def perturbationCost (v : Fin k → ℝ) : ℝ :=
  400 * ∑ l : Fin k, ∑ j, |(v j)^l.val|

theorem resonance_add {t v τ : Fin k → ℝ} {X C : ℝ} (hx : 1 ≤ X)
    (ht : Resonance v t X C) (hτ : ∀ i, |τ i| < 400) :
    Resonance v (fun j => t j+τ j) X (C+perturbationCost v) := by
  intro l
  have hh : |moment v τ l| ≤ perturbationCost v := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, 400 * |v j ^ l.val| := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hτ j).le (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum,perturbationCost]
        exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun r : Fin k => ∑ j, |v j ^ r.val|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ l)) (by norm_num)
  have e : moment v (fun j => t j + τ j) l = moment v t l + moment v τ l := by
    simp only [moment,mul_add,sum_add_distrib]
  rw [e,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht l) (hh.trans
    (le_mul_of_one_le_right ((abs_nonneg _).trans hh) (one_le_pow₀ hx))))

end
end AffineElliott
end

-- AffineElliott.LargeModel
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : Fin k → PhaseSite} {c : Fin k → Candidate} {w : ℕ → ℂ} {I : Finset ℕ}
    {X z α δ : ℝ}

theorem positivePart_bound {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positivePart f n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [positivePart,h]
  rw [positivePart,ite_eq_right h]
  exact hf _ (Nat.pos_of_ne_zero h)

theorem joint_card (a : Fin k → ℕ) (b : Fin k → ℤ) (hw : Weight M w)
    {F : Fin k → ℕ → ℂ} (hf : ∀ i n, ‖F i n‖ ≤ 1) (I : Finset ℕ) :
    ‖joint a b F w I‖ ≤ I.card := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp)
  intro n _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
    (prod_unit_bound (fun j _ => hf j _))

def rawModel (a : Fin k → ℕ) (b : Fin k → ℤ) (s : Fin k → PhaseSite)
    (c : Fin k → Candidate) (z : ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :=
  joint a b (fun j => positivePart ((s j).model z (c j).H)) w I

def Candidate.inBox (c : Candidate) (X D : ℝ) :=
  (c.q:ℝ) ≤ (log X)^D ∧ |c.t| ≤ X^D

theorem model_factors (hx : 1 ≤ X) (hw : Weight M w) (hI : InScale X I)
    (hl : δ*X ≤ ‖modelJoint a b X α s c w I‖) :
    δ*X ≤ ‖rawModel a b s c (splitScale X α) w I‖ ∧
    ∀ i, δ/2 ≤ ‖(s i).amplitude X (splitScale X α) (c i).H‖ := by
  let m := fun j => (s j).amplitude X (splitScale X α) (c j).H
  have he (j) : ‖m j‖ ≤ 1 := (s j).amplitude_disk _ _ (c j).phase
  have hx' := zero_lt_one.trans_le hx
  have hb : ‖rawModel a b s c (splitScale X α) w I‖ ≤ 2*X :=
    (joint_card a b hw (fun i =>
      positivePart_bound ((s i).model_phase _ (c i).phase).1.2.1) I).trans (hI.card_le hx)
  rw [modelJoint,norm_mul] at hl
  refine ⟨hl.trans (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound (fun j _ => he j))),?_⟩
  intro i
  have ht : ‖∏ j, m j‖ ≤ ‖m i‖ := by
    rw [← prod_erase_mul _ _ (mem_univ i),norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound (fun j _ => he j))
  have h := hl.trans (mul_le_mul ht hb (norm_nonneg _) (norm_nonneg _))
  change δ/2 ≤ ‖m i‖
  apply le_of_mul_le_mul_right _ hx'
  linarith only [h]

theorem large_model (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ X : ℝ in atTop, ∀ r : PhaseInstance a b M α δ X,
      ∃ c : Fin k → Candidate, (∀ i, (c i).fits (r.site i) X D (fitCost α)) ∧
      δ/2*X ≤ ‖rawModel a b r.site c (splitScale X α) r.w r.I‖ ∧
      ∀ i, δ/4 ≤ ‖(r.site i).amplitude X (splitScale X α) (c i).H‖ := by
  obtain ⟨D,hD,he⟩ := weak_phase_inverse hGRH ha hM hα hδ
    (show 0 < fitCost α by unfold fitCost; positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [he,phase_replacement_uniform hGRH ha hM hα hu hD (half_pos hδ),
    eventually_ge_atTop 1] with X hf hr hx r
  choose c hc using (fun i => hasFit_iff.mp (hf r i))
  have hv := hr r.site c r.admissible hc r.w r.periodic r.I r.interval
  have hl := r.large.trans ((norm_le_norm_sub_add _ _).trans (add_le_add_left hv _))
  obtain ⟨h₁,h₂⟩ := model_factors hx r.periodic r.interval
    (show δ/2*X ≤ ‖modelJoint a b X α r.site c r.w r.I‖ by linarith only [hl])
  exact ⟨c,hc,h₁,fun i => (by linarith : δ/4 ≤ δ/2/2).trans (h₂ i)⟩

end
end AffineElliott
end

-- AffineElliott.PhaseReduction
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α : ℝ}

def ModelSeparation (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ D : ℝ, 1 ≤ D → ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 1 ≤ R ∧
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ i, (c i).inBox X D) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      δ * X ≤ ‖rawModel a b s c (splitScale X α) w I‖ →
      Resonance (beta a b) (fun i => (c i).t) X R ∧
      δ/4 ≤ ‖arithmeticMean a b M s c w (splitScale X α)‖

def PhaseInverseAt (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ᶠ X : ℝ in atTop, ∀ r : PhaseInstance a b M α δ X,
      Simultaneous (beta a b) (fun i => (r.site i).f) (fun i => (r.site i).cutoff) X K

theorem Resonance.enlarge {v t : Fin k → ℝ} {X K C : ℝ}
    (h : Resonance v t X K) (hx : 0 ≤ X) (he : K ≤ C) : Resonance v t X C :=
  fun l => (h l).trans (mul_le_mul_of_nonneg_right he (pow_nonneg hx _))

theorem Close.enlarge {f : ℕ → ℂ} {y t K C : ℝ} (h : Close f y K t) (he : K ≤ C) :
    Close f y C t := by
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := h
  exact ⟨q,hq,hq'.trans he,χ,hχ,hd.trans he⟩

theorem phase_reduction (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hsep : ModelSeparation a b M α) : PhaseInverseAt a b M α := by
  intro δ hδ
  obtain ⟨D,hD,h⟩ := large_model hGRH ha hM hα hu hδ
  obtain ⟨R,hR,hr⟩ := hsep D hD _ (half_pos hδ)
  obtain ⟨C,hC,hc⟩ := model_corrections hGRH ha hM hα
    (show 0 < δ/2/4 by positivity)
  let K := max C (R + perturbationCost (beta a b))
  refine ⟨K,hC.trans (le_max_left _ _),?_⟩
  filter_upwards [h,hr,hc,eventually_ge_atTop 1] with X he hs hf hx r
  obtain ⟨c,hfit,hl,hm⟩ := he r
  obtain ⟨ht,ha'⟩ := hs r.site c (fun i => ⟨(hfit i).1,(hfit i).2.1⟩)
    r.w r.periodic r.I r.interval hl
  have e := hf r.site c r.w r.periodic r.admissible ha'
    (fun i => (by linarith : δ/2/4 ≤ δ/4).trans (hm i))
  choose τ hτ hd using fun i => (e i).2
  refine ⟨fun j => (c j).t+τ j,(resonance_add hx ht hτ).enlarge
    (zero_le_one.trans hx) (le_max_right _ _),fun i => ?_⟩
  have hK : C ≤ K := le_max_left _ _
  exact ⟨(c i).q,(c i).pos,(e i).1.trans hK,(c i).χ,(c i).primitive,(hd i).trans hK⟩

end
end AffineElliott
end

-- AffineElliott.RealReduction
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α X A ε z : ℝ} {I : Finset ℕ}

theorem logWave_integer (t : Fin k → ℝ) {n : ℕ} (hn : ∀ i, 0 < lin (a i) (b i) n) :
    wave (logPhase a b t) n = ∏ i, arch (t i) (lin (a i) (b i) n) := by
  rw [wave,logPhase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [arch,show (lin (a i) (b i) n:ℝ) = a i*(n:ℝ)+b i by exact_mod_cast lin_pos_eq (hn i)]

theorem Candidate.finite_match (c : Candidate) (s : PhaseSite) (hz : (c.q:ℝ) ≤ z) :
    MatchesAbove c.χ (c.finitePart s z) z := by
  have h := c.finite_phase s z
  refine ⟨h.1.disk,fun p hp he l => ?_⟩
  have hq : ¬p ∣ c.q := fun e => not_le.mpr he ((Nat.cast_le.mpr (Nat.le_of_dvd c.pos e)).trans hz)
  rw [h.1.pow hp.pos,Nat.cast_pow,map_pow]
  simp [Candidate.finitePart,extendedChar_prime _ hp,low_prime (c.error_phase s) z hp,
    hq,not_le.mpr he]

theorem model_wave (ha : Forms a b) (s : Fin k → PhaseSite) (c : Fin k → Candidate)
    (z : ℝ) (w : ℕ → ℂ) (hX : (formSize a b:ℝ) ≤ X) (hi : InScale X I) :
    rawModel a b s c z w I =
      joint a b (fun j => positivePart ((c j).finitePart (s j) z))
        (fun n => w n * wave (logPhase a b (fun j => (c j).t)) n) I := by
  refine sum_congr rfl fun n hn => ?_
  have hp (i) := (mem_Ioc.mp (lin_in_scale ha hX hi n hn i)).1
  simp only [logWave_integer _ hp,positivePart,fun i => (hp i).ne',ite_false,Candidate.assemble,prod_mul_distrib]
  ring

theorem model_asymptotic (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hs : LogShort a b) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ i, (c i).inBox X A) → ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖rawModel a b s c (splitScale X α) w I - arithmeticMean a b M s c w (splitScale X α) *
        cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤ ε * X := by
  obtain ⟨η,hη,h⟩ := hs A hA
  filter_upwards [h,short_transfer ha hM hu A hη hε,short_modulus hA hα,
    eventually_ge_atTop (formSize a b:ℝ),eventually_ge_atTop 1] with X hv he hl hx hx'
  intro s c hc w hw I hi
  let z := splitScale X α
  let t := fun i => (c i).t
  rw [model_wave ha s c _ w hx hi]
  exact he w _ hw (fun _ => (wave_norm _ _).le) I hi _
    ((cellIntegral_bound _ I).trans (hi.card_le hx')) (hv t (fun i => (hc i).2) I hi)
    _ (fun i => (c i).pos) (fun i => (hc i).1) _ _
    (fun i => (c i).finite_match (s i) (hl _ (c i).pos (hc i).1).1)
    _ (finiteMean_residue ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw
      (fun j => (c j).finite_based (s j) z (candidate_dvd _ c j)))

theorem model_separation_of_real (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hs : LogShort a b) (hd : LogDecay a b) : ModelSeparation a b M α := by
  intro A hA δ hδ
  obtain ⟨R,hR,he⟩ := hd _ (half_pos hδ)
  refine ⟨R,hR,?_⟩
  filter_upwards [he,model_asymptotic ha hM hα hu hs hA (half_pos hδ),
    eventually_ge_atTop 1] with X hr hm hx
  intro s c hc w hw I hi hl
  let J := cellIntegral (logPhase a b (fun j => (c j).t)) I
  let H := arithmeticMean a b M s c w (splitScale X α)
  have h := hl.trans ((norm_le_norm_sub_add _ _).trans (add_le_add_left (hm s c hc w hw I hi) _))
  change δ * X ≤ δ/2 * X + ‖H * J‖ at h
  rw [norm_mul] at h
  have h₁ : δ/2 * X ≤ ‖H‖ * ‖J‖ := by linarith
  refine ⟨hr _ _ hi (h₁.trans (mul_le_of_le_one_left (norm_nonneg _)
    (arithmetic_bound ha hM hw s c _))),?_⟩
  have h₂ : ‖J‖ ≤ 2*X := (cellIntegral_bound _ I).trans (hi.card_le hx)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
  change δ/4 * X ≤ ‖H‖ * X
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (norm_nonneg H)]

end
end AffineElliott
end

-- AffineElliott.PhaseInverse
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D δ : ℝ}

def phaseMain (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (X α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :=
  (∏ j, (s j).amplitude X (splitScale X α) (c j).H) *
    (arithmeticMean a b M s c w (splitScale X α) * cellIntegral (logPhase a b (fun j => (c j).t)) I)

theorem phase_formula (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).fits (s j) X D (fitCost α)) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I - phaseMain a b M X α s c w I‖ ≤ δ * X := by
  filter_upwards [phase_replacement_uniform hGRH ha hM hα hu hD (half_pos hδ),
    model_asymptotic ha hM hα hu (log_short ha) hD (half_pos hδ)] with X hr hm
  intro s c hs hc w hw I hi
  have h₁ := hr s c hs hc w hw I hi
  have h₂ := hm s c (fun i => ⟨(hc i).1,(hc i).2.1⟩) w hw I hi
  apply (norm_sub_le_norm_sub_add_norm_sub _ (modelJoint a b X α s c w I) _).trans
  rw [show δ*X = δ/2*X + δ/2*X by ring]
  apply add_le_add h₁
  rw [modelJoint,phaseMain,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound (fun j _ =>
    (s j).amplitude_disk _ _ (c j).phase))).trans h₂

theorem model_separation (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) :
    ModelSeparation a b M α :=
  model_separation_of_real ha hM hα hu (log_short ha) (log_decay ha)

theorem phase_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) :
    PhaseInverseAt a b M α := by
  exact phase_reduction hGRH ha hM hα hu (model_separation ha hM hα hu)

end
end AffineElliott
end

-- AffineElliott.Inverse
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α : ℝ}

theorem inverse_at (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) : InverseAt a b M α := by
  intro δ hδ
  obtain ⟨W,_,C,hC,h⟩ := large_realization ha hM hα hδ
  obtain ⟨K,hK,hp⟩ := phase_inverse hGRH ha (mul_pos hM (smallPeriod_pos W)) hα hu _ (half_pos hδ)
  have he : K ≤ 2*C + 2*K := by linarith
  refine ⟨2*C+2*K,hK.trans he,?_⟩
  filter_upwards [h,hp,eventually_ge_atTop 0] with X hr hi hx I hI f B hf hB w hw y hy hl
  let s : Fin k → GeneralSite := fun j => ⟨y j,f j,B j,hf j,hB j⟩
  obtain ⟨r,hc⟩ := hr s hy w hw I hI hl
  obtain ⟨t,ht,hd⟩ := hi r
  refine ⟨t,ht.enlarge hx he,fun j => ?_⟩
  obtain ⟨q,hq,hlq,χ,hχ,hd'⟩ := hd j
  change distSq (r.site j).f (twist χ (t j)) (r.site j).cutoff ≤ K at hd'
  rw [(hc j).1] at hd'
  refine ⟨q,hq,hlq.trans he,χ,hχ,?_⟩
  exact (disk_triangle (hf j) (r.site j).phase.1 (twist_disk χ (t j)) (y j)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hc j).2 (by norm_num))
      (mul_le_mul_of_nonneg_left hd' (by norm_num)))

theorem simultaneous_inverse (hGRH : DirichletLNonvanishingRightOfHalf) :
    SimultaneousInverse := by
  exact fun _ _ _ ha _ hM _ hα hu => inverse_at hGRH ha hM hα hu

theorem varying_functions (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
        (∀ j, MultiplicativeDisk (f j)) → Weight M w →
        (∃ j, Far (f j) A (A*X^(k-1))) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  exact varying_real ha (inverse_at hGRH ha hM one_pos le_rfl) hη

theorem elliott_ordinary (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ)
    (hf : ∀ X, ∀ i, MultiplicativeDisk (f X i)) (hw : ∀ X, Weight M (w X))
    (he : ∀ X, f X j = g) :
    Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0) := by
  exact corrected_ordinary ha (inverse_at hGRH ha hM one_pos le_rfl) hs f w hf hw he

theorem elliott_log (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop)
    (f : ι → Fin k → ℕ → ℂ) (w : ι → ℕ → ℂ)
    (hf : ∀ i j, MultiplicativeDisk (f i j)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) :
    Tendsto (fun i => logMean (entry a b (f i) (w i)) (U i) (V i)) l (𝓝 0) := by
  exact corrected_log ha (inverse_at hGRH ha hM one_pos le_rfl) hs huv hm f w hf hw hj

end
end AffineElliott
end

-- AffineElliott.LocalElliott
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

variable {k M q D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {g : ℕ → ℂ} {j : Fin k}

theorem disk_choice (hg : MultiplicativeDisk g) (e : Bool) :
    MultiplicativeDisk (fun n => conjChoice e (g n)) :=
  ⟨by simp [hg.1], fun n hn => by rw [conjChoice_norm]; exact hg.2.1 _ hn,
   fun n m hn hm hc => by dsimp; rw [hg.2.2 n m hn hm hc, map_mul]⟩

theorem char_inverse [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ⁻¹ n = conj (χ n) := by
  rw [← MulChar.star_eq_inv]
  rfl

theorem twist_inverse [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    twist χ⁻¹ (-t) n = conj (twist χ t n) := by
  rw [twist, twist, char_inverse, ← arch_eq hn, ← arch_eq hn, arch_neg, map_mul]

theorem distance_inverse [NeZero q] (χ : DirichletCharacter ℂ q) (t Y : ℝ) (g : ℕ → ℂ) :
    distSq (fun n => conj (g n)) (twist χ⁻¹ (-t)) Y = distSq g (twist χ t) Y := by
  refine sum_congr rfl fun p hp => ?_
  have hp' : p.Prime := (mem_filter.mp hp).2
  rw [twist_inverse χ t hp'.pos, ← map_mul, Complex.conj_re]

theorem Strong.choice (hg : Strong g) (e : Bool) : Strong (fun n => conjChoice e (g n)) := by
  cases e with
  | false => exact hg
  | true =>
    intro q hq χ C
    have : NeZero q := ⟨hq.ne'⟩
    filter_upwards [hg q hq χ⁻¹ C] with T hT t ht
    have hh := hT (-t) (by simpa)
    rw [← distance_inverse, inv_inv, neg_neg] at hh
    exact hh

theorem closedDyad_prefix {Y : ℝ} (hY : 1 ≤ Y) (f : ℕ → ℂ) :
    (∑ x ∈ closedDyad Y, f x) = partialSum f ⌊2*Y⌋₊ - partialSum f (⌈Y⌉₊-1) := by
  have hc := Nat.ceil_pos.mpr (by linarith : 0 < Y)
  have hh := Nat.ceil_le_floor_add_one Y
  have hh' := Nat.floor_mono (show Y ≤ 2*Y by linarith)
  have he := sum_Ico_consecutive f (show 1 ≤ ⌈Y⌉₊ from hc)
    (show ⌈Y⌉₊ ≤ ⌊2*Y⌋₊+1 by omega)
  rw [Ico_add_one_right_eq_Icc, Ico_add_one_right_eq_Icc] at he
  rw [closedDyad,partialSum,partialSum,← he,← Ico_add_one_right_eq_Icc 1 (⌈Y⌉₊-1),
    show ⌈Y⌉₊-1+1=⌈Y⌉₊ by omega,add_sub_cancel_left]

theorem strong_dyad (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b) (hM : 0 < M)
    (hs : Strong g) {δ : ℝ} (hδ : 0 < δ) (j : Fin k) :
    ∀ᶠ Y : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ l, MultiplicativeDisk (f l)) →
      Weight M w → f j = g → ‖∑ x ∈ closedDyad Y, entry a b f w x‖ ≤ δ*Y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (strong_bound ha (inverse_at hGRH ha hM one_pos le_rfl)
      (by positivity : 0 < δ/4) j hs)
  filter_upwards [eventually_ge_atTop ((N:ℝ)+1)] with Y hx f w hf hw he
  have h0 : 1 ≤ Y := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hl : N+1 ≤ ⌈Y⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil _)
  have hr : N ≤ ⌊2*Y⌋₊ := Nat.le_floor (by linarith)
  have hlo : (↑(⌈Y⌉₊-1):ℝ) ≤ 2*Y :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      ((Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)).le.trans (by linarith))
  have hu := Nat.floor_le (by linarith : 0 ≤ 2*Y)
  rw [closedDyad_prefix h0]
  apply (norm_sub_le _ _).trans
  refine (add_le_add (hN _ hr f w hf hw he)
    (hN _ (by omega : N ≤ ⌈Y⌉₊-1) f w hf hw he)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hu hδ.le, mul_le_mul_of_nonneg_left hlo hδ.le]

variable {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {f : ℕ → Fin k → ℕ → ℂ}

theorem elliott_separated (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hs : Strong g)
    (hf : ∀ i l, MultiplicativeDisk (f i l)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) (hgap : FormGap a b D) :
    SeparatedMoments D X (fun i => entry a b (f i) (w i)) := by
  intro ι _ hi v hv e δ hδ
  let t := (Fintype.equivFin (ι × Fin k)).symm
  let r := Classical.choice hi
  let u := t.symm (r,j)
  have h := strong_dyad hGRH (spread_forms ha hgap hv t) hM (hs.choice (e r)) hδ u
  filter_upwards [hX.eventually h] with i hi
  let F := fun l n => conjChoice (e (t l).1) (f i (t l).2 n)
  have he : F u = fun n => conjChoice (e r) (g n) := by
    simp [F,u,hj]
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) (hi F (shiftWord v e (w i))
    (fun _ => disk_choice (hf i _) _) (shiftWord_weight (hw i) v e) he)
  have hp (l n) : conjChoice (e (t l).1) (positivePart (f i (t l).2) n) =
      positivePart (F l) n := by
    by_cases h : n = 0 <;> simp [positivePart, F, h]
  change (∑ x ∈ closedDyad (X i),
    shiftWord v e (siteRow a b (fun l => positivePart (f i l)) (w i)) x) = _
  rw [shiftWord_joint t]
  simp only [hp,joint,entry]

theorem local_elliott (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hs : Strong g)
    (hf : ∀ i l, MultiplicativeDisk (f i l)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1) (entry a b (f i) (w i))) / X i)
      atTop (𝓝 0) := by
  exact local_of_separated hX hH C W d (Nat.succ_pos _)
    (Eventually.of_forall fun i x => (bounded_entry a b (hf i) (hw i) x).trans (by norm_num))
    (elliott_separated hGRH ha hM hX hs hf hw hj (formGap_spec a b))

end
end AffineElliott
end

-- AffineElliott.GeneralFits
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X α D δ ε : ℝ}
  {s : GeneralSite} {c : Candidate}

def Candidate.matchesSite (c : Candidate) (s : GeneralSite) (X D ε : ℝ) :=
  c.inBox X D ∧ distSq s.f (twist c.χ c.t) s.cutoff ≤ ε * log (log X)

def Candidate.standard (c : Candidate) (s : GeneralSite) (k : ℕ) (X α : ℝ) :=
  (c.q:ℝ) ≤ log X ∧ |c.t| ≤ X^(k+1) ∧
    distSq s.f (twist c.χ c.t) s.cutoff ≤ fitCost α/4 * log (log X)

theorem Candidate.standard.matches {k : ℕ} (h : c.standard s k X α) (hl : 1 ≤ log X) :
    c.matchesSite s X (k+1) (fitCost α/4) := by
  refine ⟨⟨h.1.trans ?_,?_⟩,h.2.2⟩
  · exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le hl (by simp))
  · simpa only [← Nat.cast_one (R:=ℝ),← Nat.cast_add,rpow_natCast] using h.2.1

theorem GeneralSite.split_le (had : s.admissible X α) (hα : 0 < α) (hl : 1 ≤ log X) :
    splitScale X α ≤ s.cutoff :=
  (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans had.1

theorem transfer_fits (W : ℕ) (he : 2*ε < fitCost α) :
    ∀ᶠ X : ℝ in atTop, ∀ s : GeneralSite, s.cutoff ≤ X → ∀ c : Candidate,
      c.matchesSite s X D ε → ∀ σ : PrimeSigns X, c.fits (s.realize W σ) X D (fitCost α) := by
  have h := sub_pos.mpr he
  filter_upwards [loglog_grows.eventually_ge_atTop (lowLoss W/(fitCost α-2*ε))]
    with X hx s hs c hc σ
  refine ⟨hc.1.1,hc.1.2,?_⟩
  apply (signed_fit s.mult (twist_disk c.χ c.t).2.1 hs W σ).trans
  linarith [(div_le_iff₀ h).mp hx,hc.2]

theorem fitCost_pos (hα : 0 < α) : 0 < fitCost α := by unfold fitCost; positivity

theorem standard_choice (ha : Forms a b) (hα : 0 < α) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) X K →
      ∀ j, ∃ c : Candidate, c.standard (s j) k X α := by
  have h₁ := fitCost_pos hα
  have h₂ : 0 < fitCost α/4 := by positivity
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop K,
    loglog_grows.eventually_ge_atTop (K/(fitCost α/4)),
    eventually_ge_atTop 1,eventually_ge_atTop (amplification (beta a b)*K)]
    with X hl he hx hp s hs j
  obtain ⟨t,ht,hc⟩ := hs
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := hc j
  refine ⟨⟨q,hq,χ,hχ,t j⟩,hq'.trans hl,?_,hd.trans ?_⟩
  · apply (height_bound ha.2.2 hx (zero_le_one.trans hK) ht j).trans
    apply (mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hx) (k-1))).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx (by omega)
  · rw [mul_comm]
    exact (div_le_iff₀ h₂).mp he

theorem missing_candidate (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible X α) →
      (∃ j, ¬ ∃ c : Candidate, c.standard (s j) k X α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I‖ < δ * X := by
  obtain ⟨K,hK,h⟩ := inverse_at hGRH ha hM hα hu δ hδ
  filter_upwards [h,standard_choice ha hα hK] with X hi hc s hs hn w hw I hI
  obtain ⟨j,hj⟩ := hn
  exact lt_of_not_ge fun hl => hj (hc s (hi I hI _ _ (fun j => (s j).mult)
    (fun j => (s j).bounded) w hw (fun j => (s j).cutoff) hs hl) j)

end
end AffineElliott
end

-- AffineElliott.GeneralReplacement
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ : ℝ}

theorem avg_transfer {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℂ} {x y : ℂ} {L : ℝ}
    (h₁ : ‖x - finiteAvg f‖ ≤ L) (h₂ : ∀ i, ‖f i - g i‖ ≤ L)
    (h₃ : ‖y - finiteAvg g‖ ≤ L) : ‖x-y‖ ≤ 3*L := by
  have he : ‖finiteAvg f - finiteAvg g‖ ≤ L := by
    rw [← finiteAvg_sub]
    exact finiteAvg_bound h₂
  rw [norm_sub_rev] at h₃
  apply (norm_sub_le_norm_sub_add_norm_sub x (finiteAvg f) y).trans
  linarith [norm_sub_le_norm_sub_add_norm_sub (finiteAvg f) (finiteAvg g) y]

theorem general_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I -
        joint a b (fun j => (s j).approx X (splitScale X α) (c j).H) w I‖ ≤ δ * X := by
  have hd : 0 < δ/3 := by positivity
  obtain ⟨W,hW,_,hb⟩ := choose_cap k _ (formSize_pos a b) (by norm_num : (0:ℝ) < 6) hd
  have hr := phase_replacement_uniform hGRH ha (mul_pos hM (smallPeriod_pos W)) hα hu hD hd
  filter_upwards [hr,transfer_fits (D:=D) W he,(split_grows hα).eventually_ge_atTop W,
    eventually_ge_atTop (formSize a b:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with X hp hf hz hx hl s c hs hc w hw I hI
  let N := ⌊formSize a b * X⌋₊
  let z := splitScale X α
  let v := enlargedWeight a b M W w s
  let U (j : Fin k) (σ : PrimeSigns X) := ((s j).realize W σ).value
  let V (j : Fin k) (σ : PrimeSigns X) := ((s j).realize W σ).approx X z (c j).H
  have hx' : 0 < X := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hx
  have hn := lin_in_scale ha hx hI
  have ht (j) := GeneralSite.split_le (hs j) hα hl
  have hR := hb X hx'.le N (form_scale_floor ha hx).2
  have h₁ := joint_to_avg (G:=fun j => (s j).value) (F:=U) (W:=W)
    ha hw hM hn s (fun j n _ => (s j).bound n) (fun j σ n _ => ((s j).realize W σ).bound n)
    (fun j => (s j).total_error hW (hz.trans (ht j)) (hs j).2 N)
  have h₂ := joint_to_avg (G:=fun j => (s j).approx X z (c j).H) (F:=V) (W:=W)
    ha hw hM hn s (fun j n h => (s j).approx_bound hx' (ht j) (c j).phase h)
    (fun j σ n _ => ((s j).realize W σ).approx_bound X z (c j).phase n)
    (fun j => (s j).approx_total hW hx' hz (ht j) (hs j).2 (c j).phase N)
  have h₁' := h₁.trans ((show (k:ℝ) * (4 * N / (W:ℝ)) ≤ k * (6 * N / (W:ℝ))
    by gcongr; norm_num).trans hR)
  refine (avg_transfer h₁' ?_ (h₂.trans hR)).trans_eq (by ring)
  intro σ
  have he' := hp (fun j => (s j).realize W (σ j)) c hs
    (fun j => hf _ (hs j).2 _ (hc j) (σ j)) v (enlarged_disk hw a b W s) I hI
  rw [← approx_joint] at he'
  exact he'

end
end AffineElliott
end

-- AffineElliott.ModelChoice
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {Y D ε z : ℝ} {s : GeneralSite} {c : Candidate}

def Candidate.bar (c : Candidate) : Candidate :=
  ⟨c.q,c.pos,c.χ⁻¹,c.primitive.inv,-c.t⟩

def Candidate.choose (c : Candidate) (e : Bool) := if e then c.bar else c

theorem Candidate.bar_H (c : Candidate) (n : ℕ) : c.bar.H n = conj (c.H n) := by
  change fullTwist c.χ⁻¹ (-c.t) n = conj (fullTwist c.χ c.t n)
  simp only [fullTwist, extendedChar, fromPrimes, Finsupp.prod, arch_neg, map_mul, map_prod,
    map_pow, char_inverse, apply_ite (⇑(starRingEnd ℂ)), map_one]

theorem Candidate.choose_H (c : Candidate) (e : Bool) (n : ℕ) :
    (c.choose e).H n = conjChoice e (c.H n) := by
  cases e
  · rfl
  · exact bar_H _ _

def GeneralSite.choose (s : GeneralSite) (e : Bool) : GeneralSite :=
  ⟨s.cutoff, fun n => conjChoice e (s.f n), fun n => conjChoice e (s.B n),
    disk_choice s.mult e, fun n hn => (conjChoice_norm e _).trans_le (s.bounded n hn)⟩

theorem Candidate.matchesSite.choose (h : c.matchesSite s Y D ε) (e : Bool) :
    (c.choose e).matchesSite (s.choose e) Y D ε := by
  cases e with
  | false => exact h
  | true =>
    refine ⟨⟨h.1.1,?_⟩,?_⟩
    · change |-c.t| ≤ Y^D
      rw [abs_neg]
      exact h.1.2
    · exact (distance_inverse c.χ c.t s.cutoff s.f).trans_le h.2

theorem GeneralSite.choose_value (s : GeneralSite) (e : Bool) (n : ℕ) :
    (s.choose e).value n = conjChoice e (s.value n) := by
  by_cases hn : n = 0 <;> simp [choose,value,marked,positivePart,hn]

theorem conjChoice_map_real (e : Bool) (x : ℝ) : conjChoice e (x:ℂ) = x := by
  cases e <;> simp

theorem conjChoice_conj (e : Bool) (z : ℂ) : conjChoice e (conj z) = conj (conjChoice e z) := by
  cases e <;> rfl

theorem GeneralSite.choose_approx (c : Candidate) (e : Bool) (Y : ℝ)
    (hz : z ≤ s.cutoff) {n : ℕ} (hn : 0 < n) :
    (s.choose e).approx Y z (c.choose e).H n = conjChoice e (s.approx Y z c.H n) := by
  rw [(s.choose e).approx_splice Y hz (c.choose e).phase hn, s.approx_splice Y hz c.phase hn,
    map_div₀, conjChoice_map_real, map_sum]
  simp only [spliced, spliceTwist, choose_value, Candidate.choose_H, map_mul, conjChoice_conj]

theorem GeneralSite.approx_disk (c : Candidate) (hY : 0 < Y) (hz : z ≤ s.cutoff)
    (n : ℕ) : ‖s.approx Y z c.H n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with h | h
  · simp [approx,positivePart,h]
  · exact s.approx_bound hY hz c.phase h

end
end AffineElliott
end

-- AffineElliott.LocalMass
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
theorem pairedBox_zero_steps (d : ℕ) (f : ℕ → ℂ) (x : ℕ) :
    ‖pairedBox (fun _ (_ : Unit) => 0) d f x‖ = ‖f x‖^(2^d) := by
  induction d generalizing f with
  | zero => simp [pairedBox]
  | succ d ih =>
    rw [pairedBox, pow_succ', pow_mul, sq]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.card_unique,
      Nat.cast_one, div_one, ih, pairShift, add_zero, norm_mul, norm_star]

theorem blockGowers_mass (d : ℕ) {f : ℕ → ℂ} {L : ℝ} (hf : ∀ x, ‖f x‖ ≤ L)
    (a m : ℕ) (hm : 0 < m) :
    blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) * (m:ℝ) ≤
      ∑ x ∈ Ico a (a+m), ‖f x‖^(2^(d+1)) := by
  have h := blockGowers_pairedBox (fun _ (_ : Unit) => 0) d hf a m hm
  have hz : boxWidth (fun _ (_ : Unit) => 0) (d+1) = 0 := by simp [boxWidth]
  rw [hz,Nat.cast_zero,mul_zero,zero_mul,add_zero] at h
  exact h.trans (sum_le_sum fun x _ => (Complex.re_le_norm _).trans_eq (pairedBox_zero_steps _ _ _))

def UniformSmall (X : ℕ → ℝ) (H : ℕ → ℕ) (C : ℝ) (d : ℕ) (V : ℕ → ℕ → ℂ) :=
  LocalSmall X H C (fun i => blockGowers (d+1) (V i))

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {C : ℝ} {d : ℕ} {V U : ℕ → ℕ → ℂ}

theorem uniformSmall_of_mass (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hs : negligible X (fun i => ∑ x ∈ closedDyad (X i), ‖V i x‖)) :
    UniformSmall X H C d V := by
  apply localSmall_of_majorants hX hH (by norm_num : (0:ℝ) < 2)
    (hb.mono fun i hi a m _ _ => blockGowers_le_two d a m fun x _ => hi x)
  intro δ hδ
  let p := 2^(d+1) - 1
  have he : 2^(d+1) = p+1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).symm
  refine ⟨blockDensity d * δ^(2^(d+1)),mul_pos (blockDensity_pos _) (by positivity),?_⟩
  intro η hη
  refine ⟨0,?_⟩
  filter_upwards [hb,hs (η/2^p) (by positivity)] with i hi hi'
  refine ⟨fun x => 2^p * ‖V i x‖,fun x => by positivity,?_,?_⟩
  · rw [← mul_sum]
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi') (by positivity : 0 ≤ (2:ℝ)^p)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^p ≠ 0)] at hh
    exact hh
  intro a m hm _ hl
  rw [add_zero]
  apply le_trans _ ((blockGowers_mass d hi a m hm).trans _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hl.le _) (blockDensity_pos d).le)
      (Nat.cast_nonneg _)
  refine sum_le_sum fun x _ => ?_
  rw [he,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hi x) _) (norm_nonneg _)

theorem maxTotal_mono {Y : ℝ} {h : ℕ} {F G : ℕ → ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad Y → F a m ≤ G a m ∧ G a m ≤ L) :
    maxTotal Y h C F ≤ maxTotal Y h C G := by
  apply sum_le_sum
  intro x _
  have hh : ∀ a m, AdmissibleBlock (closedDyad Y) h C x a m → G a m ≤ L :=
    fun a m ha => (hb a m ha.1 ha.2.2.1).2
  exact localSup_le (localSup_nonneg hL hh)
    fun a m ha => (hb a m ha.1 ha.2.2.1).1.trans (localSup_ge hL hh ha)

theorem LocalSmall.mono {F G : ℕ → ℕ → ℕ → ℝ} {L : ℝ}
    (h : LocalSmall X H C G) (hL : 0 ≤ L)
    (hb : ∀ᶠ i in atTop, ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad (X i) →
      F i a m ≤ G i a m ∧ G i a m ≤ L) : LocalSmall X H C F := by
  intro ε hε
  filter_upwards [h ε hε,hb] with i hi hh
  rw [Real.norm_of_nonneg (maxTotal_nonneg hL (fun a m hm ha =>
    (hh a m hm ha).1.trans (hh a m hm ha).2))]
  exact (maxTotal_mono hL hh).trans ((le_abs_self _).trans hi)

theorem UniformSmall.add (hu : UniformSmall X H C d U) (hv : UniformSmall X H C d V)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖U i x‖ ≤ 2 ∧ ‖V i x‖ ≤ 2) :
    UniformSmall X H C d (fun i x => U i x + V i x) := by
  have h₀ := (by norm_num : (0:ℝ) ≤ 2)
  have h' := LocalSmall.add hu hv h₀ h₀ (hb.mono fun i hi a m _ _ =>
    ⟨blockGowers_le_two d a m fun x _ => (hi x).1, blockGowers_le_two d a m fun x _ => (hi x).2⟩)
  refine h'.mono (add_nonneg h₀ h₀) ?_
  filter_upwards [hb] with i hi a m _ _
  exact ⟨blockGowers_add _ _ _ _ _, add_le_add (blockGowers_le_two d a m fun x _ => (hi x).1)
    (blockGowers_le_two d a m fun x _ => (hi x).2)⟩

theorem UniformSmall.trans {F G J : ℕ → ℕ → ℂ}
    (h₁ : UniformSmall X H C d (fun i x => F i x - G i x))
    (h₂ : UniformSmall X H C d (fun i x => G i x - J i x))
    (hb : ∀ᶠ i in atTop, ∀ x, ‖F i x‖ ≤ 1 ∧ ‖G i x‖ ≤ 1 ∧ ‖J i x‖ ≤ 1) :
    UniformSmall X H C d (fun i x => F i x - J i x) := by
  have hh : ∀ᶠ i in atTop, ∀ x, ‖F i x - G i x‖ ≤ 2 ∧ ‖G i x - J i x‖ ≤ 2 := by
    filter_upwards [hb] with i hi x
    obtain ⟨hf,hg,hj⟩ := hi x
    exact ⟨(norm_sub_le _ _).trans (by linarith),(norm_sub_le _ _).trans (by linarith)⟩
  simpa only [sub_add_sub_cancel] using h₁.add h₂ hh

end
end AffineElliott
end
