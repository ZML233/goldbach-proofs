import Mathlib
import Conjectures.Erdos.P436.A16MeanProduct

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

-- AffineElliott.Separate
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem observation_sequence (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {I : ℕ → Finset ℕ} (hI : ∀ i, InScale (X i) (I i))
    {w : ℕ → ℕ → ℂ} (hw : ∀ i, Weight M (w i)) (hα : 0 < α) (hu : α ≤ 1)
    {j : Fin k} {y : ℕ → Fin k → ℝ} (hy : Tendsto (fun i => y i j) atTop atTop)
    (hs : ∀ i l, l ≠ j → exp ((log (X i))^α) ≤ y i l)
    (hy' : ∀ i l, y i l ≤ X i) (A : ℕ → Fin k → Observation) :
    negligible X (fun i => joint a b (fun l => (A i l).value (y i l)) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (A i l).mean (X i) (y i l))) := by
  let s (e : Fin k → Bool) (i : ℕ) (l : Fin k) := (A i l).site (y i l) (e l)
  have h (e : Fin k → Bool) := one_slow hGRH (s:=s e) (e:=e) (j:=j)
    ha hM hX hI hw hα hu
    (fun l hl => Eventually.of_forall fun i => ⟨hs i l hl,hy' i l⟩) hy
    (Eventually.of_forall fun i => hy' i j) (fun _ _ => rfl)
  apply (negligible_sum hX univ (fun e i =>
    joint a b (fun l => (s e i l).value) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (s e i l).parityMean (e l) (X i))) (fun e _ => h e)).congr
  refine Eventually.of_forall fun i => ?_
  rw [sum_sub_distrib,← mul_sum,expand_observations,expand_means]

theorem observation_uniform (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun l => (A l).value (y l)) w I -
        (∑ n ∈ I, w n) * (∏ l, (A l).mean X (y l))‖ ≤ δ*X := by
  apply eventually_all.mpr
  intro j
  by_contra h
  have bad (i : ℕ) : ∃ X : ℝ, i ≤ X ∧ ∃ y : Fin k → ℝ, i ≤ y j ∧
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) ∧ (∀ l, y l ≤ X) ∧
      ∃ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w ∧
      ∃ I : Finset ℕ, InScale X I ∧ δ*X <
      ‖joint a b (fun l => (A l).value (y l)) w I - (∑ n ∈ I, w n) * (∏ l, (A l).mean X (y l))‖ := by
    by_contra! he
    apply h
    filter_upwards [eventually_ge_atTop (i:ℝ)] with Y hi X hx y hy
    exact he X (hi.trans hx) y (hi.trans hy)
  choose X hX y hy hs hy' A w hw I hI he using bad
  have ht := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun i => y i j) atTop atTop :=
    tendsto_atTop_mono hy tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩ := (observation_sequence hGRH ha hM ht hI hw hα hu ht' hs hy' A δ hδ).exists
  exact (he i).not_ge hi

theorem separate_observations (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w →
      ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun l => (A l).value (y l)) w I / (X:ℂ) -
        ((v-u:ℝ):ℂ) / X * cycle M w * (∏ l, (A l).mean X (y l))‖ ≤ δ := by
  filter_upwards [observation_uniform hGRH ha hM hα hu (half_pos hδ),
    eventually_gt_atTop 0,eventually_ge_atTop ((4*M+2)/(δ/2))]
    with Y h hp hY j X hx y hy hs hy' A w hw u v hl huv hr I hi
  have hx' := hp.trans_le hx
  have h₁ := h j X hx y hy hs hy' A w hw I (hi.inScale hl hr)
  have h₂ := periodic_window hM hw hx'.le hl hr huv hi
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg hx'.le,div_le_iff₀ hx']
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ ?_).trans
    (show δ/2*X + (4*M+2) ≤ δ*X by linarith [(div_le_iff₀ (half_pos hδ)).mp (hY.trans hx)]))
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Observation.mean_bound _ _ _)).trans h₂

end
end AffineElliott
end

-- AffineElliott.ListMarginal
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X : ℝ} {A : Probe SignedProfile}

def profileObservation (A : Probe SignedProfile) (X : ℝ) : Observation where
  test d b := A.test (primeProfile X d, signReal b)
  bound _ _ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact A.abs _

def signedList (n : ℕ) : SignedProfile := (primeList n,signReal (signBit n))

theorem signedList_liou {n : ℕ} (hn : 0 < n) : ((signedList n).2:ℂ) = liou n := by
  rcases liou_sign hn with h|h <;> norm_num [signedList, signReal, signBit, h]

theorem observation_test (A : Probe SignedProfile) (X : ℝ) {n : ℕ} (hn : 0 < n) :
    (profileObservation A X).value (listCut X) n =
      A.test (reducedProfile X n,signReal (signBit n)) := by
  simp [Observation.value, positivePart, hn.ne', profileObservation, reducedProfile]

theorem observation_error (A : Probe SignedProfile) (X : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(A.test (signedList n) : ℂ) - (profileObservation A X).value (listCut X) n‖ ≤
      A.K * dist (primeList n) (reducedProfile X n) := by
  rw [observation_test _ _ hn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [signedList, Prod.dist_eq, max_eq_left dist_nonneg] using
    A.lip (signedList n) (reducedProfile X n, signReal (signBit n))

theorem reduced_probe_mean (hX : 1 ≤ X) (A : Probe SignedProfile) :
    (profileObservation A X).mean X (listCut X) =
    ((↑((⌊X⌋₊:ℝ)/X * prefixR X (fun n => fairTest A (reducedProfile X n))) : ℂ)) := by
  have hh := prefixR_clear hX (fun n => fairTest A (reducedProfile X n))
  rw [div_mul_eq_mul_div, hh]
  simp only [Observation.mean, profileObservation, fairTest, reducedProfile, ← sum_div,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_ofNat]
  ring

theorem reduced_probe_error (hX : 1 < X) (A : Probe SignedProfile) :
    dist (listMean X (fairTest A)) (prefixR X (fun n => fairTest A (reducedProfile X n))) ≤
      4*A.K / √(log X) := by
  have hx := log_pos hX
  have hp : (0:ℝ) < ⌊X⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hX.le)
  rw [Real.dist_eq, listMean, prefixR, prefixR, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, A.K * dist (primeProfile X n) (reducedProfile X n) :=
      sum_le_sum fun n _ => fairTest_lip A _ _
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (drop_total hX _) A.nonneg).trans_eq (by ring)

theorem observation_limit (A : Probe SignedProfile) :
    Tendsto (fun X => (profileObservation A X).mean X (listCut X)) atTop
      (𝓝 (pdMean (fairTest A) : ℂ)) := by
  have hm : Tendsto (fun X => prefixR X (fun n => fairTest A (reducedProfile X n))) atTop
      (𝓝 (pdMean (fairTest A))) := by
    apply (billingsley A.nonneg (fairTest_lip A)).congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_nhds.div_atTop (a:=4*A.K) (tendsto_sqrt_atTop.comp tendsto_log_atTop))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    exact reduced_probe_error hX A
  have h : Tendsto (fun X : ℝ => (⌊X⌋₊:ℝ) / X) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have ht := h.mul hm
  rw [one_mul] at ht
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hX => (reduced_probe_mean hX A).symm)

end
end AffineElliott
end

-- AffineElliott.ListJoint
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

def FullIntervals (I : ℝ → Finset ℕ) := ∀ᶠ X : ℝ in atTop, IntervalPoints X (2*X) (I X)

def closedDyad (X : ℝ) := Icc ⌈X⌉₊ ⌊2*X⌋₊

theorem closedDyad_full : FullIntervals closedDyad := by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  refine ⟨fun n hn => ?_, fun n hl hu => mem_Icc.mpr ⟨Nat.ceil_le.mpr hl.le, Nat.le_floor hu.le⟩⟩
  obtain ⟨h,h'⟩ := mem_Icc.mp hn
  exact ⟨Nat.ceil_le.mp h, (Nat.le_floor_iff (by positivity : 0 ≤ 2*X)).mp h'⟩

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {w : ℕ → ℂ} {I : ℝ → Finset ℕ}

def roughProbe (A : Fin k → Probe SignedProfile) (X : ℝ) (j : Fin k) :=
  (profileObservation (A j) X).value (listCut X)

def fullProbe (A : Fin k → Probe SignedProfile) (j : Fin k) (n : ℕ) : ℂ :=
  (A j).test (signedList n)

theorem rough_probe_limit (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hw : Weight M w) (hi : FullIntervals I) (A : Fin k → Probe SignedProfile) :
    Tendsto (fun X : ℝ => joint a b (roughProbe A X) w (I X) / (X:ℂ)) atTop
      (𝓝 (cycle M w * (∏ j, (pdMean (fairTest (A j)):ℂ)))) := by
  have ht := tendsto_finsetProd (f := fun j X => (profileObservation (A j) X).mean X (listCut X))
    (a := fun j => (pdMean (fairTest (A j)):ℂ)) univ (fun j _ => observation_limit (A j))
  apply (ht.const_mul (cycle M w)).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y,hY⟩ := (separate_observations hGRH ha hM (α := 1/2) (by norm_num)
    (by norm_num) (half_pos hε)).exists
  filter_upwards [hi, eventually_ge_atTop Y, listCut_tendsto.eventually (eventually_ge_atTop Y),
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hI hX hcut hx hl
  have hp := zero_lt_one.trans hx
  have h := hY ⟨0,ha.1⟩ X hX (fun _ => listCut X) hcut
    (fun _ _ => by simp [listCut,sqrt_eq_rpow]) (fun _ => listCut_upper hx hl)
    (fun j => profileObservation (A j) X) w hw X (2*X) le_rfl (by linarith) le_rfl _ hI
  rw [show 2*X-X=X by ring,div_self (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)

theorem list_joint_error (ha : Forms a b) (hw : Weight M w)
    (A : Fin k → Probe SignedProfile) {J : Finset ℕ} {X : ℝ}
    (hi : InScale X J) (hx : (formSize a b:ℝ) ≤ X) (hX : 1 < X) (hl : 1 ≤ log X) :
    dist (joint a b (roughProbe A X) w J / (X:ℂ)) (joint a b (fullProbe A) w J / (X:ℂ)) ≤
    ((∑ j, (A j).K) * formSize a b * (6+log (formSize a b))) / √(log X) := by
  have hp := zero_lt_one.trans hX
  have hc : (1:ℝ) ≤ formSize a b := by exact_mod_cast formSize_pos a b
  rw [dist_comm, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  apply (joint_change (F:=fullProbe A) (G:=roughProbe A X) ha hw (lin_in_scale ha hx hi)
    (fun j n _ => by simpa [fullProbe] using (A j).abs (signedList n))
    (fun j n hn => by
      rw [roughProbe, observation_test _ _ hn, Complex.norm_real, Real.norm_eq_abs]
      exact (A j).abs _)).trans
  calc
    _ ≤ ∑ j, (A j).K * ((formSize a b:ℝ)*X*(6+log (formSize a b)) / √(log X)) := by
      refine sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_left
        (list_truncation hX hc hl) (A j).nonneg)
      rw [mul_sum]
      exact sum_le_sum fun n hn => observation_error (A j) X (mem_Ioc.mp hn).1
    _ = _ := by rw [← sum_mul]; ring

theorem full_probe_limit (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hw : Weight M w) (hi : FullIntervals I) (A : Fin k → Probe SignedProfile) :
    Tendsto (fun X : ℝ => joint a b (fullProbe A) w (I X) / (X:ℂ)) atTop
      (𝓝 (cycle M w * (∏ j, (pdMean (fairTest (A j)):ℂ)))) := by
  apply (rough_probe_limit hGRH ha hM hw hi A).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop (a:=(∑ j, (A j).K) * formSize a b * (6+log (formSize a b)))
      (tendsto_sqrt_atTop.comp tendsto_log_atTop))
  filter_upwards [hi, eventually_ge_atTop (formSize a b:ℝ), eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hI hx hX hl
  exact list_joint_error ha hw A (hI.inScale le_rfl le_rfl) hx hX hl

end
end AffineElliott
end

-- AffineElliott.LocalLimit
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
theorem closedDyad_inScale {Y : ℝ} (hY : 0 ≤ Y) : InScale Y (closedDyad Y) := by
  constructor
  · rw [closedDyad, coe_Icc]
    exact Set.ordConnected_Icc
  · intro n hn
    obtain ⟨h,h'⟩ := mem_Icc.mp hn
    exact ⟨Nat.ceil_le.mp h, (Nat.le_floor_iff (by positivity : 0 ≤ 2*Y)).mp h'⟩

theorem closedDyad_card {Y : ℝ} (hY : 1 ≤ Y) : ((closedDyad Y).card:ℝ) ≤ 2*Y :=
  InScale.card_le hY (closedDyad_inScale (by linarith))

def maxTotal (Y : ℝ) (h : ℕ) (C : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ x ∈ closedDyad Y, localSup (closedDyad Y) h C f x

def LocalSmall (X : ℕ → ℝ) (H : ℕ → ℕ) (C : ℝ) (F : ℕ → ℕ → ℕ → ℝ) :=
  negligible X (fun i => maxTotal (X i) (H i) C (F i))

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {C : ℝ} {F G : ℕ → ℕ → ℕ → ℝ} {L : ℝ}

theorem maxTotal_nonneg {Y : ℝ} {h : ℕ} {f : ℕ → ℕ → ℝ} (hL : 0 ≤ L)
    (hb : ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad Y → f a m ≤ L) :
    0 ≤ maxTotal Y h C f :=
  sum_nonneg fun _ _ => localSup_nonneg hL fun a m ha => hb a m ha.1 ha.2.2.1

theorem LocalSmall.limit (hX : Tendsto X atTop atTop) (hF : LocalSmall X H C F) :
    Tendsto (fun i => maxTotal (X i) (H i) C (F i) / X i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hX.eventually_gt_atTop 0, hF (ε/2) (by positivity)] with i hx hi
  rw [dist_zero_right, norm_div, Real.norm_of_nonneg hx.le, div_lt_iff₀ hx]
  nlinarith

theorem LocalSmall.add {K : ℝ} (hF : LocalSmall X H C F) (hG : LocalSmall X H C G)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hb : ∀ᶠ i in atTop, ∀ a m, 0 < m →
       Ico a (a+m) ⊆ closedDyad (X i) → F i a m ≤ L ∧ G i a m ≤ K) :
    LocalSmall X H C (fun i a m => F i a m + G i a m) := by
  intro ε hε
  filter_upwards [negligible_add hF hG ε hε, hb] with i hi hh
  refine le_trans ?_ hi
  rw [Real.norm_of_nonneg (maxTotal_nonneg (add_nonneg hL hK)
    (fun a m hm ha => add_le_add (hh a m hm ha).1 (hh a m hm ha).2))]
  apply le_trans _ (le_abs_self _)
  unfold maxTotal
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h₁ : ∀ a m, AdmissibleBlock (closedDyad (X i)) (H i) C x a m → F i a m ≤ L :=
    fun a m ha => (hh a m ha.1 ha.2.2.1).1
  have h₂ : ∀ a m, AdmissibleBlock (closedDyad (X i)) (H i) C x a m → G i a m ≤ K :=
    fun a m ha => (hh a m ha.1 ha.2.2.1).2
  exact localSup_le (add_nonneg (localSup_nonneg hL h₁) (localSup_nonneg hK h₂))
    fun a m ha => add_le_add (localSup_ge hL h₁ ha) (localSup_ge hK h₂ ha)

theorem localSmall_of_majorants (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hL : 0 < L) (hb : ∀ᶠ i in atTop, ∀ a m, 0 < m →
       Ico a (a+m) ⊆ closedDyad (X i) → F i a m ≤ L)
    (h : ∀ δ : ℝ, 0 < δ → ∃ μ : ℝ, 0 < μ ∧ ∀ η : ℝ, 0 < η → ∃ E : ℝ,
       ∀ᶠ i in atTop, ∃ p : ℕ → ℝ, (∀ t, 0 ≤ p t) ∧
         (∑ t ∈ closedDyad (X i), p t) ≤ η * X i ∧
         ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad (X i) → δ < F i a m →
           μ*m ≤ (∑ t ∈ Ico a (a+m), p t) + E) :
    LocalSmall X H C F := by
  intro ε hε
  obtain ⟨μ,hμ,hmain⟩ := h (ε/4) (by positivity)
  let A := L * bandFactor C / (μ/2)
  have hA : 0 < A := div_pos (mul_pos hL (bandFactor_pos C)) (half_pos hμ)
  obtain ⟨E,hE⟩ := hmain (ε/2/A) (by positivity)
  have hh : Tendsto (fun i => (H i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hH
  filter_upwards [hE, hX.eventually_ge_atTop 1, hh.eventually_ge_atTop (E/(μ/2)), hb]
    with i hi hx hlen hbound
  obtain ⟨p,hp,hp',hp''⟩ := hi
  rw [Real.norm_of_nonneg (maxTotal_nonneg hL.le hbound)]
  have hlarge : ∀ x ∈ closedDyad (X i), ∀ a m, AdmissibleBlock (closedDyad (X i)) (H i) C x a m →
      ε/4 < F i a m → μ/2*m ≤ ∑ t ∈ Ico a (a+m), p t := by
    intro x _ a m hm hf
    have hl := (div_le_iff₀ (half_pos hμ)).mp (hlen.trans (Nat.cast_le.mpr hm.2.1))
    linarith [hp'' a m hm.1 hm.2.2.1 hf]
  refine (localSup_sum_bound (by positivity) hL.le (half_pos hμ) p hp
    (fun _ _ a m ha => hbound a m ha.1 ha.2.2.1) hlarge).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (closedDyad_card hx) (by positivity : 0 ≤ ε/4)
  have h₂ := mul_le_mul_of_nonneg_left hp' hA.le
  rw [← mul_assoc, mul_div_cancel₀ _ hA.ne'] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.SeparatedMoments
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def conjChoice (e : Bool) : ℂ →+* ℂ :=
  if e then starRingEnd ℂ else RingHom.id ℂ

@[simp] theorem conjChoice_false (z : ℂ) : conjChoice false z = z := rfl
@[simp] theorem conjChoice_true (z : ℂ) : conjChoice true z = conj z := rfl

@[simp] theorem conjChoice_norm (e : Bool) (z : ℂ) : ‖conjChoice e z‖ = ‖z‖ := by
  cases e <;> simp

theorem conjChoice_star (e : Bool) (z : ℂ) : conjChoice e (star z) = conjChoice (!e) z := by
  cases e <;> simp [← starRingEnd_apply]

def ShiftGap {ι : Type*} (D : ℕ) (v : ι → ℕ) :=
  ∀ i j, i ≠ j → v i + D ≤ v j ∨ v j + D ≤ v i

def shiftWord {ι : Type*} [Fintype ι] (v : ι → ℕ) (e : ι → Bool) (f : ℕ → ℂ) (x : ℕ) :=
  ∏ i, conjChoice (e i) (f (x+v i))

def SeparatedMoments (D : ℕ) (X : ℕ → ℝ) (V : ℕ → ℕ → ℂ) :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → ℕ), ShiftGap D v →
    ∀ e : ι → Bool, negligible X fun i =>
      ∑ x ∈ closedDyad (X i), shiftWord v e (V i) x

variable {D T : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ}

theorem SeparatedMoments.single (h : SeparatedMoments D X V) :
    negligible X (fun i => ∑ x ∈ closedDyad (X i), V i x) := by
  simpa [shiftWord] using h Unit (fun _ => 0) (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim)
    (fun _ => false)

theorem ShiftGap.paired {ι : Type*} {v : ι → ℕ} (hv : ShiftGap T v)
    {a b : ℕ} (hab : a + D ≤ b ∨ b + D ≤ a) (ha : a+D ≤ T) (hb : b+D ≤ T) :
    ShiftGap D (fun w : ι × Bool => v w.1 + if w.2 then a else b) := by
  rintro ⟨i,u⟩ ⟨j,w⟩ he
  by_cases h : i = j
  · subst j
    cases u <;> cases w <;> simp at he ⊢ <;> omega
  · have := hv i j h
    cases u <;> cases w <;> simp <;> omega

theorem SeparatedMoments.paired (h : SeparatedMoments D X V)
    {B : Type*} (u : B → ℕ) (a b : B)
    (hab : u a + D ≤ u b ∨ u b + D ≤ u a) (ha : u a+D ≤ T) (hb : u b+D ≤ T) :
    SeparatedMoments T X (fun i => pairShift u (V i) a b) := by
  intro ι _ _ v hv e
  have hm := h (ι × Bool) _ (hv.paired hab ha hb)
    (fun w => if w.2 then e w.1 else !(e w.1))
  apply hm.congr
  refine Eventually.of_forall fun i => sum_congr rfl fun x _ => ?_
  simp only [shiftWord, Fintype.prod_prod_type, Fintype.prod_bool, Bool.false_eq_true,
    ↓reduceIte, pairShift, map_mul, conjChoice_star, add_assoc]

def digitStep (D h d : ℕ) (i : Fin h) := i.val * (D*h^d)

theorem digitStep_gap (D h d : ℕ) : ShiftGap (D*h^d) (digitStep D h d) := by
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij | hij
  · left
    simpa only [digitStep, add_mul, one_mul] using
      Nat.mul_le_mul_right (D*h^d) (show i.val+1 ≤ j.val from hij)
  · right
    simpa only [digitStep, add_mul, one_mul] using
      Nat.mul_le_mul_right (D*h^d) (show j.val+1 ≤ i.val from hij)

theorem digitStep_lt (D h d : ℕ) (i : Fin h) :
    digitStep D h d i + D*h^d ≤ D*h^(d+1) := by
  rw [digitStep, ← Nat.succ_mul, pow_succ, ← mul_assoc D, mul_comm (D*h^d)]
  exact Nat.mul_le_mul_right _ i.isLt

theorem SeparatedMoments.digit {h d : ℕ} (hV : SeparatedMoments (D*h^d) X V)
    (a b : Fin h) (hab : a ≠ b) :
    SeparatedMoments (D*h^(d+1)) X (fun i => pairShift (digitStep D h d) (V i) a b) :=
  hV.paired _ a b (digitStep_gap D h d a b hab) (digitStep_lt D h d a) (digitStep_lt D h d b)

end
end AffineElliott
end

-- AffineElliott.SpreadForms
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M D t : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {ι : Type} [Fintype ι] {v : ι → ℕ}

def FormGap (a : Fin k → ℕ) (b : Fin k → ℤ) (D : ℕ) :=
  ∀ i j, |beta a b i - beta a b j| < (D:ℝ)

def formGap (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ⌈2 * shiftRadius (beta a b)⌉₊+1

theorem formGap_spec (a : Fin k → ℕ) (b : Fin k → ℤ) : FormGap a b (formGap a b) := by
  intro i j
  apply (abs_sub _ _).trans_lt
  rw [formGap, Nat.cast_add, Nat.cast_one]
  linarith [shiftRadius_bound (beta a b) i, shiftRadius_bound (beta a b) j,
    Nat.le_ceil (2 * shiftRadius (beta a b))]

def spreadSlope (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (j : Fin t) :=
  a (g j).2

def spreadOffset (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ)
    (b : Fin k → ℤ) (v : ι → ℕ) (j : Fin t) :=
  (a (g j).2:ℤ) * v (g j).1 + b (g j).2

omit [Fintype ι] in
theorem spread_lin (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ)
    (b : Fin k → ℤ) (v : ι → ℕ) (j : Fin t) (x : ℕ) :
    lin (spreadSlope g a j) (spreadOffset g a b v j) x =
    lin (a (g j).2) (b (g j).2) (x+v (g j).1) := by
  simp only [lin, spreadSlope, spreadOffset, Nat.cast_add, mul_add, add_assoc]

omit [Fintype ι] in
theorem spread_beta (ha : Forms a b) (g : Fin t ≃ ι × Fin k) (v : ι → ℕ) (j : Fin t) :
    beta (spreadSlope g a) (spreadOffset g a b v) j =
    v (g j).1 + beta a b (g j).2 := by
  unfold beta spreadSlope spreadOffset
  push_cast
  rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (ha.2.1 _).ne')]

omit [Fintype ι] in
theorem spread_forms [Nonempty ι] (ha : Forms a b) (hg : FormGap a b D)
    (hv : ShiftGap D v) (g : Fin t ≃ ι × Fin k) :
    Forms (spreadSlope g a) (spreadOffset g a b v) := by
  have : NeZero k := ⟨ha.1.ne'⟩
  have ht : Nonempty (Fin t) := Nonempty.map g.symm inferInstance
  refine ⟨Fin.pos_iff_nonempty.mpr ht,fun j => ha.2.1 _,?_⟩
  intro i j he
  rw [spread_beta ha, spread_beta ha] at he
  have h : (g i).1 = (g j).1 := by
    by_contra h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hg (g i).2 (g j).2)
    rcases hv _ _ h with hv'|hv'
    · have hh : (v (g i).1:ℝ) + D ≤ v (g j).1 := by exact_mod_cast hv'
      linarith
    · have hh : (v (g j).1:ℝ) + D ≤ v (g i).1 := by exact_mod_cast hv'
      linarith
  rw [h] at he
  exact g.injective (Prod.ext h (ha.2.2 (add_left_cancel he)))

def siteRow (a : Fin k → ℕ) (b : Fin k → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) := w n * ∏ j, F j (lin (a j) (b j) n)

theorem siteRow_bound {F : Fin k → ℕ → ℂ} {w : ℕ → ℂ}
    (a : Fin k → ℕ) (b : Fin k → ℤ) (hF : ∀ j n, ‖F j n‖ ≤ 1)
    (hw : Weight M w) (n : ℕ) : ‖siteRow a b F w n‖ ≤ 1 := by
  rw [siteRow,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
    (prod_unit_bound fun j _ => hF j _)

theorem shiftWord_weight {w : ℕ → ℂ} (hw : Weight M w) (v : ι → ℕ) (e : ι → Bool) :
    Weight M (shiftWord v e w) := by
  constructor
  · intro x
    refine prod_congr rfl fun j _ => ?_
    rw [add_right_comm, hw.1]
  · intro x
    exact prod_unit_bound fun j _ => (conjChoice_norm (e j) _).trans_le (hw.2 _)

theorem spread_product (g : Fin t ≃ ι × Fin k) (f : ι → Fin k → ℂ) :
    (∏ j, f (g j).1 (g j).2) = ∏ l, ∏ j, f l j :=
  (Equiv.prod_comp g (fun z => f z.1 z.2)).trans (Fintype.prod_prod_type' f)

theorem spread_row (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (v : ι → ℕ) (e : ι → Bool) (F : ι → Fin k → ℕ → ℂ) (w : ℕ → ℂ) (x : ℕ) :
    (∏ l, conjChoice (e l) (siteRow a b (F l) w (x+v l))) =
    siteRow (spreadSlope g a) (spreadOffset g a b v)
      (fun j n => conjChoice (e (g j).1) (F (g j).1 (g j).2 n)) (shiftWord v e w) x := by
  simp only [siteRow, shiftWord, map_mul, map_prod, prod_mul_distrib, spread_lin]
  rw [spread_product g (fun l j => conjChoice (e l) (F l j (lin (a j) (b j) (x+v l))))]

theorem shiftWord_joint (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (v : ι → ℕ) (e : ι → Bool) (F : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :
    (∑ x ∈ I, shiftWord v e (siteRow a b F w) x) =
    joint (spreadSlope g a) (spreadOffset g a b v)
      (fun j n => conjChoice (e (g j).1) (F (g j).2 n)) (shiftWord v e w) I :=
  sum_congr rfl fun x _ => spread_row g a b v e (fun _ => F) w x

end
end AffineElliott
end

-- AffineElliott.SeparatedExponential
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {D : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ}
    {ι : Type} [Fintype ι] {v : ι → ℕ}

theorem expandRealPart (c z : ℂ) :
    ((c*z).re:ℂ) = ∑ b : Bool, (conjChoice b c / 2) * conjChoice b z := by
  rw [Fintype.sum_bool, Complex.re_eq_add_conj, map_mul]
  simp only [conjChoice_false, conjChoice_true]
  ring

theorem negligible_of_cast {u : ℕ → ℝ} (h : negligible X (fun i => (u i:ℂ))) :
    negligible X u := by
  intro ε hε
  simpa only [Complex.norm_real] using h ε hε

theorem SeparatedMoments.real [Nonempty ι] (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ) :
    negligible X fun i => ∑ x ∈ closedDyad (X i), ∏ j, (c j * V i (x+v j)).re := by
  let A := fun (e : ι → Bool) => ∏ j, conjChoice (e j) (c j) / 2
  have he := negligible_sum hX univ (fun (e : ι → Bool) i =>
    A e * ∑ x ∈ closedDyad (X i), shiftWord v e (V i) x)
    (fun e _ => (h ι v hv e).scale (A e))
  apply negligible_of_cast
  apply he.congr
  refine Eventually.of_forall fun i => ?_
  simp only [Complex.ofReal_sum, Complex.ofReal_prod, expandRealPart, Fintype.prod_sum]
  rw [sum_comm (s := closedDyad (X i))]
  refine sum_congr rfl fun e _ => ?_
  simp only [A, shiftWord, prod_mul_distrib, mul_sum]

omit [Fintype ι] in
theorem SeparatedMoments.subproduct (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ)
    (S : Finset ι) (hS : S.Nonempty) :
    negligible X fun i => ∑ x ∈ closedDyad (X i), ∏ j ∈ S, (c j * V i (x+v j)).re := by
  have : Nonempty S := hS.to_subtype
  have hh : ShiftGap D (fun j : S => v j.val) :=
    fun i j hij => hv i.val j.val fun e => hij (Subtype.ext e)
  intro ε hε
  filter_upwards [h.real hX hh (fun j : S => c j.val) ε hε] with i hi
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) hi
  exact sum_congr rfl fun x _ =>
    (prod_finset_coe (fun j => (c j * V i (x+v j)).re) S).symm

def expMajor (t : ℝ) (z : ℂ) := cosh t + z.re * sinh t

theorem expMajor_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℝ) :
    exp (z.re*t) ≤ expMajor t z :=
  Real.exp_mul_le_cosh_add_mul_sinh ((Complex.abs_re_le_norm z).trans hz) t

theorem expMajor_prod_expand (t : ℝ) (z : ι → ℂ) :
    (∏ j, expMajor t (z j)) - cosh t ^ (Fintype.card ι) =
      ∑ S ∈ univ.powerset.erase (∅ : Finset ι),
         (sinh t ^ S.card * cosh t ^ (univ \ S).card) * ∏ j ∈ S, (z j).re := by
  have h0 : (∅ : Finset ι) ∈ univ.powerset := mem_powerset.mpr (empty_subset _)
  simp only [expMajor, add_comm (cosh t), Finset.prod_add, prod_mul_distrib, prod_const]
  rw [← add_sum_erase _ _ h0]
  simp only [prod_empty, card_empty, pow_zero, mul_one, one_mul, sdiff_empty, card_univ, add_sub_cancel_left]
  exact sum_congr rfl fun _ _ => by ring

theorem SeparatedMoments.major (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ) (t : ℝ) :
    negligible X fun i => (∑ x ∈ closedDyad (X i),
      ∏ j, expMajor t (c j * V i (x+v j))) -
        (closedDyad (X i)).card * cosh t ^ Fintype.card ι := by
  let a := fun S : Finset ι => sinh t ^ S.card * cosh t ^ (univ \ S).card
  let R := fun (S : Finset ι) i => ∑ x ∈ closedDyad (X i),
    ∏ j ∈ S, (c j * V i (x+v j)).re
  have he := negligible_sum hX (univ.powerset.erase (∅ : Finset ι)) (fun S i => a S * R S i)
    (fun S hS => negligible_mul (a S)
      (h.subproduct hX hv c S (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)) hX)
  intro ε hε
  filter_upwards [he ε hε] with i hi
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) hi
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  simp_rw [expMajor_prod_expand t (fun j => c j * V i (_+v j))]
  rw [sum_comm]
  simp only [a, R, mul_sum]

theorem SeparatedMoments.exponential (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ) (t : ℝ)
    (hb : ∀ᶠ i in atTop, ∀ x j, ‖c j * V i (x+v j)‖ ≤ 1) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i), exp ((∑ j, (c j * V i (x+v j)).re) * t)) ≤
      3 * exp (Fintype.card ι * (t^2/2)) * X i := by
  let A := exp (Fintype.card ι * (t^2/2))
  have ha : 0 < A := exp_pos _
  have he : cosh t ^ Fintype.card ι ≤ A := by
    unfold A
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
  filter_upwards [h.major hX hv c t A ha, hb, hX.eventually_ge_atTop 1] with i hi hbi hx
  refine le_trans (b := ∑ x ∈ closedDyad (X i), ∏ j, expMajor t (c j * V i (x+v j))) ?_ ?_
  · apply sum_le_sum
    intro x _
    rw [sum_mul, exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => expMajor_bound (hbi x j) t
  · have hm := mul_le_mul (closedDyad_card hx) he
      (pow_nonneg (cosh_pos _).le _) (by linarith : 0 ≤ 2*X i)
    rw [Real.norm_eq_abs] at hi
    change _ ≤ 3*A*X i
    linarith [le_abs_self _ |>.trans hi]

end
end AffineElliott
end

-- AffineElliott.LocalUniformity
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open OAI.Erdos3
open scoped BigOperators

theorem real_sum_expect {B ι : Type*} [Fintype B] (I : Finset ι) (F : ι → B → ℝ) :
    (∑ x ∈ I, 𝔼 i, F x i) = 𝔼 i, ∑ x ∈ I, F x i := by
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [sum_comm]

theorem pair_expect_diagonal {h : ℕ} [NeZero h] {f : Fin h → Fin h → ℝ} {c z : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, f i i ≤ z) (hoff : ∀ i j, i ≠ j → f i j ≤ c) :
    (𝔼 i, 𝔼 j, f i j) ≤ c + z / h := by
  apply Finset.expect_le univ_nonempty
  intro i _
  have hbound (j : Fin h) : f i j ≤ c + if i = j then z else 0 := by
    split
    · subst j
      exact (hd _).trans (le_add_of_nonneg_left hc)
    · rw [add_zero]
      exact hoff _ _ (by assumption)
  refine (Finset.expect_le_expect (s := univ) fun j _ => hbound j).trans_eq ?_
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp

def digitBox (D h total d : ℕ) := digitStep D h (total - 1 - d)

variable {D : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ} {L δ : ℝ}

theorem digitBox_sum (hX : Tendsto X atTop atTop) (hL : 0 ≤ L)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ L) (h : ℕ) [NeZero h] (s r : ℕ)
    (hv : SeparatedMoments (D*h^r) X V) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i),
      (pairedBox (digitBox D h (r+s)) s (V i) x).re) ≤
      (δ + 2*s*L^(2^s)/h)*X i := by
  induction s generalizing V r L with
  | zero =>
    filter_upwards [hv.single δ hδ] with i hi
    simp only [pairedBox, ← Complex.re_sum, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    exact (Complex.re_le_norm _).trans hi
  | succ s ih =>
    let u := digitStep D h r
    let v := digitBox D h (r+(s+1))
    let F (a b : Fin h) (i : ℕ) (x : ℕ) := (pairedBox v s (pairShift u (V i) a b) x).re
    let c := δ + 2*s*L^(2^(s+1))/h
    have hoff : ∀ᶠ i in atTop, ∀ a b : Fin h, a ≠ b →
        (∑ x ∈ closedDyad (X i), F a b i x) ≤ c * X i := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ hn => (hn hab).elim
      have hh : ∀ᶠ i in atTop, ∀ x, ‖pairShift u (V i) a b x‖ ≤ L*L :=
        hb.mono fun i hi => pairShift_bound u hi a b
      have hu := ih (mul_nonneg hL hL) hh (r+1) (hv.digit a b hab)
      rw [show r+1+s = r+(s+1) by omega, ← sq, ← pow_mul, ← pow_succ'] at hu
      exact hu.mono fun _ h' _ => h'
    filter_upwards [hoff, hb, hX.eventually_ge_atTop 1] with i hi hbi hx
    have hd (a : Fin h) :
        (∑ x ∈ closedDyad (X i), F a a i x) ≤ 2*X i * L^(2^(s+1)) := by
      refine (sum_le_card_nsmul _ _ (L^(2^(s+1))) fun x _ => ?_).trans ?_
      · rw [pow_succ', pow_mul, sq]
        exact (Complex.re_le_norm _).trans
          (pairedBox_bound v _ (pairShift_bound u hbi a a) x)
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (closedDyad_card hx) (by positivity)
    have hvu : digitBox D h (r+(s+1)) s = u := by
      unfold digitBox u
      rw [show r+(s+1)-1-s = r by omega]
    simp only [pairedBox, hvu, expect_re, real_sum_expect]
    have hxi : 0 ≤ X i := by linarith
    refine (pair_expect_diagonal (by dsimp [c]; positivity : 0 ≤ c * X i) hd hi).trans_eq ?_
    dsimp [c]
    push_cast
    ring

theorem pairedBox_small (hX : Tendsto X atTop atTop) (hL : 0 ≤ L)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ L) (s : ℕ)
    (hv : SeparatedMoments D X V) (hδ : 0 < δ) :
    ∃ h : ℕ, 0 < h ∧ ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i),
      (pairedBox (digitBox D h s) s (V i) x).re) ≤ δ*X i := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2*s*L^(2^s)/(δ/2))
  have hp : 0 < h := Nat.cast_pos.mp ((by positivity : 0 ≤ 2*s*L^(2^s)/(δ/2)).trans_lt hh)
  have : NeZero h := ⟨hp.ne'⟩
  refine ⟨h,hp,?_⟩
  have h' := digitBox_sum (D:=D) hX hL hb h s 0 (by simpa using hv) (half_pos hδ)
  rw [zero_add] at h'
  filter_upwards [h', hX.eventually_ge_atTop 0] with i hi hx
  apply hi.trans
  apply mul_le_mul_of_nonneg_right _ hx
  have he : 2*s*L^(2^s) / h < δ/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (half_pos hδ)).mp hh]
  linarith

theorem separated_local_gowers (hX : Tendsto X atTop atTop) {H : ℕ → ℕ}
    (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2) (hv : SeparatedMoments D X V) :
    LocalSmall X H C (fun i => blockGowers (d+1) (V i)) := by
  apply localSmall_of_majorants hX hH (by norm_num : (0:ℝ) < 2)
    (hb.mono fun i hi a m _ _ => blockGowers_le_two d a m fun x _ => hi x)
  intro δ hδ
  refine ⟨blockDensity d * δ^(2^(d+1)), mul_pos (blockDensity_pos _) (by positivity), ?_⟩
  intro η hη
  obtain ⟨h, hp, hsum⟩ := pairedBox_small hX (by norm_num) hb (d+1) hv hη
  have : NeZero h := ⟨hp.ne'⟩
  let v := digitBox D h (d+1)
  refine ⟨2 * boxWidth v (d+1) * 2^(2^(d+1)), ?_⟩
  filter_upwards [hsum, hb] with i hi hbi
  refine ⟨fun x => (pairedBox v (d+1) (V i) x).re, pairedBox_nonneg _ _ _, hi, ?_⟩
  intro a m hm _ hlarge
  refine le_trans ?_ (blockGowers_pairedBox v d hbi a m hm)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hlarge.le _) (blockDensity_pos d).le)
      (Nat.cast_nonneg _)

end
end AffineElliott
end

-- AffineElliott.WordNetBound
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def classPositions (D m : ℕ) (r : Fin D) (j : Fin m) := D*j.val + r.val

theorem classPositions_gap (D m : ℕ) (r : Fin D) : ShiftGap D (classPositions D m r) := by
  have step (i j : Fin m) (h : i.val < j.val) :
      classPositions D m r i + D ≤ classPositions D m r j := by
    have hh := Nat.mul_le_mul_left D (show i.val+1 ≤ j.val from h)
    rw [mul_add, mul_one] at hh
    unfold classPositions
    omega
  intro i j hij
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).imp (step i j) (step j i)

theorem classPositions_sum (f : ℕ → ℂ) (D m : ℕ) :
    (∑ j ∈ range (D*m), f j) = ∑ r : Fin D, ∑ j : Fin m, f (classPositions D m r j) := by
  unfold classPositions
  rw [sum_comm]
  have hr (n : ℕ) := Fin.sum_univ_eq_sum_range (fun l => f (n+l)) D
  simp_rw [hr]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ l ∈ range D, f (D*j+l))]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

def quarterTurn (e : Bool × Bool) : ℂ :=
  (if e.1 then -1 else 1) * (if e.2 then Complex.I else 1)

theorem quarterTurn_norm (e : Bool × Bool) : ‖quarterTurn e‖ = 1 := by
  rcases e with ⟨u,v⟩
  cases u <;> cases v <;> simp [quarterTurn]

theorem quarterTurn_bound {z : ℂ} {L : ℝ}
    (h : ∀ e, (quarterTurn e * z / 2).re ≤ L) : ‖z‖ ≤ 4*L := by
  have h₁ := h (false,false)
  have h₂ := h (true,false)
  have h₃ := h (false,true)
  have h₄ := h (true,true)
  simp [quarterTurn] at h₁ h₂ h₃ h₄
  have hR : |z.re| ≤ 2*L := abs_le.mpr ⟨by linarith,by linarith⟩
  have hI : |z.im| ≤ 2*L := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

abbrev WordQuery (S : Finset (ℕ → ℂ)) (D : ℕ) := S × Fin D × Bool × Bool

def queryWeight {S : Finset (ℕ → ℂ)} {D : ℕ} (m : ℕ) (q : WordQuery S D) (j : Fin m) :=
  quarterTurn q.2.2 * q.1.val (classPositions D m q.2.1 j) / 2

def wordScore (S : Finset (ℕ → ℂ)) (D m : ℕ) (δ : ℝ) (f : ℕ → ℂ) (x : ℕ) :=
  ∑ q : WordQuery S D, exp ((∑ j : Fin m,
    (queryWeight m q j * f (x + classPositions D m q.2.1 j)).re) * δ)

variable {S : Finset (ℕ → ℂ)} {W : WordFamily} {D m : ℕ} {δ : ℝ} {f : ℕ → ℂ} {x : ℕ}

theorem wordScore_nonneg : 0 ≤ wordScore S D m δ f x :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem queryWeight_bound (hs : ∀ w ∈ S, ∀ j, ‖w j‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 2)
    (m : ℕ) (q : WordQuery S D) (j : Fin m) (n : ℕ) :
    ‖queryWeight m q j * f n‖ ≤ 1 := by
  simp only [queryWeight, norm_mul, norm_div, quarterTurn_norm, one_mul, Complex.norm_ofNat]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hs _ q.1.property _) (by norm_num : (0:ℝ) ≤ 2))
    (hf n) (norm_nonneg _) (by norm_num)).trans_eq ?_
  norm_num

theorem wordScore_control (hδ : 0 < δ) (hl : wordScore S D m δ f x ≤ exp (m*δ^2))
    (w : ℕ → ℂ) (hw : w ∈ S) : ‖wordSum f x (D*m) w‖ ≤ 4*δ*↑(D*m) := by
  rw [wordSum, classPositions_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (4*(m*δ)) fun r _ => ?_).trans_eq ?_)
  · apply quarterTurn_bound
    intro e
    let q : WordQuery S D := (⟨w,hw⟩,r,e)
    have he : exp ((∑ j : Fin m,
        (queryWeight m q j * f (x + classPositions D m q.2.1 j)).re) * δ)
        ≤ wordScore S D m δ f x :=
      single_le_sum (f := fun p : WordQuery S D => exp ((∑ j : Fin m,
        (queryWeight m p j * f (x + classPositions D m p.2.1 j)).re) * δ))
          (fun _ _ => (exp_pos _).le) (mem_univ q)
    have he' := exp_le_exp.mp (he.trans hl)
    rw [mul_sum, sum_div, Complex.re_sum]
    have heq : (∑ j : Fin m,
        (quarterTurn e * (w (classPositions D m r j) * f (x+classPositions D m r j))/2).re) =
        ∑ j : Fin m, (queryWeight m q j * f (x + classPositions D m q.2.1 j)).re := by
      refine sum_congr rfl fun j _ => congrArg Complex.re ?_
      dsimp [queryWeight, q]
      ring
    rw [heq]
    exact le_of_mul_le_mul_right (he'.trans_eq (by ring)) hδ
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem wordSum_net_error (hf : ∀ x, ‖f x‖ ≤ 2) {w u : ℕ → ℂ} {h : ℕ}
    (hne : ∀ j < h, ‖w j-u j‖ ≤ δ) (x : ℕ) :
    ‖wordSum f x h w - wordSum f x h u‖ ≤ 2*δ*h := by
  rw [wordSum, wordSum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (δ*2) fun j hj => ?_).trans_eq ?_)
  · rw [← sub_mul, norm_mul]
    have he := hne j (mem_range.mp hj)
    exact mul_le_mul he (hf _) (norm_nonneg _) ((norm_nonneg _).trans he)
  · rw [card_range, nsmul_eq_mul]; ring

theorem blockWord_score (hf : ∀ x, ‖f x‖ ≤ 2) (hD : 0 < D) (hm : 0 < m)
    (hδ : 0 < δ) (hs : WordNet S (W.words (D*m)) (D*m) δ) (x : ℕ) :
    blockWord W f x (D*m) ≤
       6*δ + 2 / exp (m*δ^2) * wordScore S D m δ f x := by
  by_cases hl : wordScore S D m δ f x ≤ exp (m*δ^2)
  · refine le_trans (b := 6*δ) ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity)
      wordScore_nonneg))
    apply blockWord_le (by positivity)
    intro w hw
    obtain ⟨u,hu,hwu⟩ := hs.2 w hw
    rw [div_le_iff₀ (by positivity)]
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (wordSum_net_error hf hwu x) (wordScore_control hδ hl u hu)).trans_eq (by ring))
  · refine (blockWord_bound hf _ _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hl) (by norm_num)

end
end AffineElliott
end

-- AffineElliott.SmallGap
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

theorem arch_nat_mul (u : ℝ) (p m : ℕ) : arch (m*u) p = arch u p ^ m := by
  induction m with
  | zero => simp [arch]
  | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,arch_add,ih,pow_succ]

theorem twist_nat_mul {q m : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ)
    {p : ℕ} (hp : 0 < p) (hm : 0 < m) :
    twist (χ^m) (m*s) p = twist χ s p ^ m := by
  have e : (χ^m) p = χ p ^ m := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => rw [pow_succ,MulChar.mul_apply,ih,pow_succ]
  rw [twist,twist,e,← arch_eq hp,← arch_eq hp,arch_nat_mul,mul_pow]

theorem unit_power_cost {z : ℂ} (hz : ‖z‖ = 1 ∨ z = 0) {m : ℕ} (hm : 0 < m) :
    1 - (z^m).re ≤ (m:ℝ)^2 * (1-z.re) := by
  rcases hz with h|rfl
  · have e := pow_le_pow_left₀ (norm_nonneg _) (pow_loss h.le m) 2
    rw [mul_pow,unit_diff h,unit_diff (show ‖z^m‖ = 1 by rw [norm_pow,h,one_pow])] at e
    linarith
  simp only [zero_pow hm.ne',Complex.zero_re,sub_zero,mul_one]
  exact one_le_pow₀ (by exact_mod_cast hm)

theorem amplify_distance {q m : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u s X : ℝ) (hm : 0 < m) :
    distSq (arch (m*u)) (twist (χ^m) (m*s)) X ≤
      (m:ℝ)^2 * distSq (arch u) (twist χ s) X := by
  rw [distSq,distSq,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).2.pos
  rw [arch_nat_mul,twist_nat_mul χ s hp' hm,map_pow,← mul_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (unit_power_cost ?_ hm) (Nat.cast_nonneg _)
  rw [twist,← arch_eq hp']
  by_cases h : p.Coprime q
  · left
    rw [norm_mul,RCLike.norm_conj,norm_mul,char_unit χ h,(arch_phase u).2 _ hp',
      (arch_phase s).2 _ hp',mul_one,mul_one]
  right
  rw [char_nonunit _ h,zero_mul,map_zero,mul_zero]

theorem self_distance (u X : ℝ) :
    distSq (arch u) (twist (1 : DirichletCharacter ℂ 1) u) X = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have hp' := (mem_filter.mp hp).2.pos
  rw [twist,← arch_eq hp',MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr (by simp)),
    one_mul,(arch_phase u).cancel hp',Complex.one_re,sub_self,zero_div]

theorem fixed_gap (hGRH : DirichletLNonvanishingRightOfHalf)
    {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^D →
      ∀ (χ : DirichletCharacter ℂ q) (u s : ℝ), |u| ≤ X^D → |s| ≤ X^D →
        ρ ≤ |u-s| → B < distSq (arch u) (twist χ s) X := by
  obtain ⟨m,hm⟩ := exists_nat_gt (400/ρ)
  have hm' := (div_lt_iff₀ hρ).mp hm
  have hmp : 0 < m := by exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 400) hρ).trans hm
  filter_upwards [polynomial_separation hGRH (A:=↑(D+1:ℕ)) (by simp) zero_lt_one,
    eventually_ge_atTop 1,eventually_ge_atTop (m:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (16*m^2*B)]
    with X hx hx₁ hxm hb
  rw [rpow_natCast] at hx
  have hX : 0 < X := by linarith
  have step : X^D ≤ X^(D+1) := pow_le_pow_right₀ hx₁ (by omega)
  have mulbound (t : ℝ) (h : |t| ≤ X^D) : |m*t| ≤ X^(D+1) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_succ']
    gcongr
  intro q _ hq χ u s hu hs hgap
  by_contra! hsmall
  have hf := (arch_phase (m*u)).1
  have h := (hx X (by rw [rpow_one,exp_log hX]) le_rfl _ _ hf hf (fun _ _ => rfl) 1 q
    (by rw [Nat.cast_one]; exact one_le_pow₀ hx₁) (hq.trans step) 1 (χ^m)
    _ _ (mulbound u hu) (mulbound s hs) (by
      rw [self_distance,zero_add]
      refine (amplify_distance χ u s X hmp).trans
        ((mul_le_mul_of_nonneg_left hsmall (sq_nonneg (m:ℝ))).trans ?_)
      change 16*(m:ℝ)^2*B ≤ log (log X) at hb
      linarith)).2
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact (hm'.trans_le (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg m))).not_ge h.le

end
end AffineElliott
end
