import Mathlib
import Conjectures.Erdos.P436.A20FormulaCells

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

-- AffineElliott.BandSwitch
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {W : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {α A : ℝ}
    {c : ℕ → Fin k → Candidate}

theorem kernel_freeze (s : GeneralSite) (c : Candidate) {z u : ℝ} (hu : u ≤ z)
    {n : ℕ} (hn : 0 < n) :
    siteKernel (s.freeze u c) c z n = siteKernel s c u n := by
  have h1 : smooth u (rough z n) = 1 := by
    rw [← min_eq_left hu, ← smooth_smooth u z (parts_pos z hn).2,
      smooth_rough _ hn, smooth_one]
  rw [siteKernel,siteKernel,positivePart,positivePart,ite_eq_right hn.ne',ite_eq_right hn.ne',
    (s.freeze u c).model_exact _ c.phase hn]
  change s.model u c.H (smooth z n) * c.H (rough z n) = _
  rw [← s.model_high c (parts_pos _ hn).2 h1,split_input (s.model_disk u c) _ hn]

theorem scalar_freeze (s : GeneralSite) (c : Candidate) {W : ℕ} {z : ℝ} (h : (W:ℝ) ≤ z) :
    siteScalar (s.freeze W c) c W z = 1 := by
  unfold siteScalar bandScalar
  apply prod_eq_one
  intro p hp
  obtain ⟨hp,hw,_⟩ := (mem_primeBand h).mp hp
  have hh : smooth W p = 1 := by
    rw [smooth_prime _ hp,ite_eq_right (by exact_mod_cast not_le.mpr hw)]
  change expectedDigit p (s.model W c.H p * conj (c.H p)) = 1
  rw [s.model_high c hp.pos hh,c.phase.cancel hp.pos]
  simp [expectedDigit]

theorem kernel_choose (s : GeneralSite) (c : Candidate) (e : Bool) (z : ℝ)
    {n : ℕ} (hn : 0 < n) :
    siteKernel (s.choose e) (c.choose e) z n = conjChoice e (siteKernel s c z n) := by
  rw [siteKernel,siteKernel,positivePart,positivePart,ite_eq_right hn.ne',ite_eq_right hn.ne',
    (s.choose e).model_exact _ (c.choose e).phase hn, s.model_exact _ c.phase hn,
    Candidate.choose_H, map_mul]
  rfl

theorem scalar_choose (s : GeneralSite) (c : Candidate) (e : Bool) (W : ℕ) (z : ℝ) :
    siteScalar (s.choose e) (c.choose e) W z = conjChoice e (siteScalar s c W z) := by
  unfold siteScalar bandScalar
  rw [map_prod]
  refine prod_congr rfl fun p _ => ?_
  rw [expectedDigit,expectedDigit,ratio,ratio,Candidate.choose_H,map_add,map_div₀,map_sub,
    map_one,map_mul,map_natCast,conjChoice_conj]
  rfl

theorem Candidate.choose_box {c : Candidate} {Y : ℝ} (h : c.inBox Y A) (e : Bool) :
    (c.choose e).inBox Y A := by
  cases e
  · exact h
  · exact ⟨h.1,(abs_neg c.t).trans_le h.2⟩

theorem Candidate.choose_q (c : Candidate) (e : Bool) : (c.choose e).q = c.q := by
  cases e <;> rfl

def reducedKernel (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (n : ℕ) :=
  siteScalar s c W z * siteKernel s c W n

theorem reducedKernel_bound (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (n : ℕ) :
    ‖reducedKernel s c W z n‖ ≤ 1 := by
  rw [reducedKernel,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (siteScalar_bound _ _ _ _)).trans
    (siteKernel_bound _ _ _ _)

def bandPrefactor (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (e r : Bool) :=
  if r then (1:ℂ) else conjChoice e (siteScalar s c W z)

theorem bandPrefactor_bound (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (e r : Bool) :
    ‖bandPrefactor s c W z e r‖ ≤ 1 := by
  unfold bandPrefactor
  split
  · exact norm_one.le
  rw [conjChoice_norm]
  exact siteScalar_bound _ _ _ _

theorem bandPrefactor_switch (s : GeneralSite) (c : Candidate) {W : ℕ} {z : ℝ}
    (hz : (W:ℝ) ≤ z) (e r : Bool) {n : ℕ} (hn : 0 < n) :
    conjChoice e (if r then siteKernel s c z n else reducedKernel s c W z n) =
      bandPrefactor s c W z e r * siteKernel (s.variant W c e r) (c.choose e) z n ∧
    bandPrefactor s c W z e r * reducedKernel (s.variant W c e r) (c.choose e) W z n =
      conjChoice e (reducedKernel s c W z n) := by
  cases r with
  | true =>
    simp only [bandPrefactor, GeneralSite.variant, reducedKernel, ↓reduceIte, one_mul,
      kernel_choose _ _ _ _ hn, scalar_choose,map_mul,and_self]
  | false =>
    simp only [bandPrefactor, GeneralSite.variant, reducedKernel, Bool.false_eq_true,
      ↓reduceIte, kernel_choose _ _ _ _ hn, scalar_choose, kernel_freeze _ _ hz hn,
      kernel_freeze _ _ le_rfl hn, scalar_freeze _ _ hz,map_one,one_mul,map_mul,and_self]

theorem model_switch_rule (hM : 0 < M) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (s : ℕ → Fin k → GeneralSite) :
    SwitchRule X M (fun i j => siteKernel (s i j) (c i j) (splitScale (X i) α))
      (fun i j => reducedKernel (s i j) (c i j) (W i) (splitScale (X i) α)) := by
  intro t a b ha j e r w hw
  let z := fun i => splitScale (X i) α
  let U := fun i l => (s i (j l)).variant (W i) (c i (j l)) (e l) (r l)
  let T := fun i l => (c i (j l)).choose (e l)
  let P := fun i l => bandPrefactor (s i (j l)) (c i (j l)) (W i) (z i) (e l) (r l)
  have hb : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ l, (T i l).q ≤ W i := by
    filter_upwards [hz] with i hi
    exact ⟨hi.1, fun l => ((c i (j l)).choose_q _).trans_le (hi.2 (j l))⟩
  have hh := joint_model_band ha hM hu hA hX hW hw
    (c:=T) (hc.mono fun _ hi l => Candidate.choose_box (hi (j l)) (e l)) hb U
  apply joint_scaled_switch ha hX hw (c:=P) (r:=fun _ => true) hh
  filter_upwards [hz] with i hi l
  refine ⟨bandPrefactor_bound _ _ _ _ _ _, fun n hn => ?_⟩
  have he := bandPrefactor_switch (s i (j l)) (c i (j l)) hi.1 (e l) (r l) hn
  refine ⟨?_,?_,?_⟩
  · simp only [switched,ite_apply]
    exact he.1
  · rw [chosen,conjChoice_norm]
    exact reducedKernel_bound _ _ _ _ _
  · rw [ite_eq_left rfl,one_mul]
    exact he.2

theorem SeparatedMoments.scale {V : ℕ → ℕ → ℂ} {D : ℕ} (h : SeparatedMoments D X V)
    {u : ℕ → ℂ} (hu : ∀ᶠ i in atTop, ‖u i‖ ≤ 1) :
    SeparatedMoments D X (fun i n => u i * V i n) := by
  intro ι _ _ v hv e
  have h' : ∀ᶠ i in atTop, ‖∏ l, conjChoice (e l) (u i)‖ ≤ 1 := by
    filter_upwards [hu] with i hi
    exact prod_unit_bound fun l _ => (conjChoice_norm _ _).trans_le hi
  apply ((h ι v hv e).mul_bound (G:=fun i => ∏ l, conjChoice (e l) (u i)) h').congr
  exact Eventually.of_forall fun i => by simp only [shiftWord, map_mul, prod_mul_distrib, mul_sum]

def ampProduct (Y α : ℝ) (s : Fin k → GeneralSite) (c : Fin k → Candidate) :=
  ∏ j, (s j).amplitude Y (splitScale Y α) (c j).H

def reducedRow (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ) (W : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (n : ℕ) :=
  ampProduct Y α s c * siteRow a b (fun j => reducedKernel (s j) (c j) W (splitScale Y α)) w n

theorem ampProduct_bound {Y : ℝ} {s : Fin k → GeneralSite} (hY : 0 < Y) (hα : 0 < α)
    (hl : 1 ≤ log Y) (hs : ∀ j, (s j).admissible Y α) (c : Fin k → Candidate) :
    ‖ampProduct Y α s c‖ ≤ 1 :=
  prod_unit_bound fun j _ => (s j).amplitude_bound hY
    (GeneralSite.split_le (hs j) hα hl) (c j).phase

theorem reducedRow_bound {Y : ℝ} {s : Fin k → GeneralSite} {w : ℕ → ℂ}
    (hw : Weight M w) (hY : 0 < Y) (hα : 0 < α) (hl : 1 ≤ log Y)
    (hs : ∀ j, (s j).admissible Y α) (c : Fin k → Candidate)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (W n : ℕ) :
    ‖reducedRow a b Y α W s c w n‖ ≤ 1 := by
  rw [reducedRow,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ampProduct_bound hY hα hl hs c)).trans
    (siteRow_bound a b (fun _ => reducedKernel_bound _ _ _ _) hw n)

variable {s : ℕ → Fin k → GeneralSite}

theorem reduced_separated (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i) :
    SeparatedMoments (formGap a b) X (fun i n => modelRow a b (X i) α (s i) (c i) (w i) n -
      reducedRow a b (X i) α (W i) (s i) (c i) (w i) n) := by
  have hu' : ∀ᶠ i in atTop, ‖ampProduct (X i) α (s i) (c i)‖ ≤ 1 := by
    filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hi hx hl
    exact ampProduct_bound hx hα hl hi _
  have hh := ((model_switch_rule hM hu hA hX hW hc hz s).separated ha (formGap_spec a b) hX hw).scale
    (u:=fun i => ampProduct (X i) α (s i) (c i)) hu'
  simp only [rowDifference, mul_sub] at hh
  have he : ∀ i n, modelRow a b (X i) α (s i) (c i) (w i) n =
      ampProduct (X i) α (s i) (c i) *
        siteRow a b (fun j => siteKernel (s i j) (c i j) (splitScale (X i) α)) (w i) n := by
    intro i n
    simp only [modelRow, modelSite, GeneralSite.approx, siteKernel, siteRow, prod_mul_distrib,
      ampProduct]
    ring
  simp only [he,reducedRow]
  exact hh

theorem local_reduced (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ) :
    LocalSmall X H C (fun i => blockGowers (d+1) (fun n =>
      modelRow a b (X i) α (s i) (c i) (w i) n -
      reducedRow a b (X i) α (W i) (s i) (c i) (w i) n)) := by
  apply separated_local_gowers hX hH C d _
    (reduced_separated ha hM hα hu hA hX hW hw hs hc hz)
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl n
  exact (norm_sub_le _ _).trans ((add_le_add (modelRow_bound (hw i) hx hα hl hi _ a b n)
    (reducedRow_bound (hw i) hx hα hl hi _ a b _ n)).trans_eq (by norm_num))

end
end AffineElliott
end

-- AffineElliott.CappedRow
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M W J : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {s : Fin k → GeneralSite} {c : Fin k → Candidate} {Y α : ℝ}

def capAmplitude (Y α : ℝ) (W : ℕ) (s : Fin k → GeneralSite) (c : Fin k → Candidate) :=
  ampProduct Y α s c * ∏ j, siteScalar (s j) (c j) W (splitScale Y α)

def capProfile (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (n : ℕ) :=
  capAmplitude Y α W s c * capRow a b M W J s c w n *
    wave (logPhase a b (fun j => (c j).t)) n

theorem capAmplitude_bound (hu : ‖ampProduct Y α s c‖ ≤ 1) (W : ℕ) :
    ‖capAmplitude Y α W s c‖ ≤ 1 := by
  rw [capAmplitude,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    (prod_unit_bound fun _ _ => siteScalar_bound _ _ _ _)

theorem capProfile_bound (hu : ‖ampProduct Y α s c‖ ≤ 1) (hw : Weight M w)
    (hq : ∀ j, (c j).q ≤ W) (a : Fin k → ℕ) (b : Fin k → ℤ) (J n : ℕ) :
    ‖capProfile a b Y α M W J s c w n‖ ≤ 1 := by
  rw [capProfile,norm_mul,wave_norm,mul_one,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (capAmplitude_bound hu W)).trans
    ((capRow_weight a b J (s:=s) hw hq).2 _)

theorem reducedRow_exact (Y α : ℝ) (W : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ)
    {n : ℕ} (hn : ∀ j, 0 < lin (a j) (b j) n) :
    reducedRow a b Y α W s c w n =
      capAmplitude Y α W s c * (w n * ∏ j, positivePart ((s j).finitePart (c j) W)
        (lin (a j) (b j) n)) * wave (logPhase a b (fun j => (c j).t)) n := by
  rw [reducedRow,capAmplitude,siteRow,logWave_integer _ hn]
  have he : ∀ j, siteKernel (s j) (c j) W (lin (a j) (b j) n) =
      positivePart ((s j).finitePart (c j) W) (lin (a j) (b j) n) *
        arch (c j).t (lin (a j) (b j) n) := by
    intro j
    rw [siteKernel,positivePart,positivePart,ite_eq_right (hn j).ne',ite_eq_right (hn j).ne',
      GeneralSite.assemble]
  simp only [reducedKernel, he, prod_mul_distrib]
  ring

theorem capProfile_error (ha : Forms a b) (hx : (formSize a b : ℝ) ≤ Y) (hM : 0 < M)
    (hu : ‖ampProduct Y α s c‖ ≤ 1) (hw : Weight M w) (hq : ∀ j, (c j).q ≤ W) (J : ℕ)
    {I : Finset ℕ} (hI : InScale Y I) :
    ∑ n ∈ I, ‖reducedRow a b Y α W s c w n - capProfile a b Y α M W J s c w n‖ ≤
      capCost a b J * Y := by
  let F := fun j => cappedSite (s j) (c j) W J
  let G := fun j => positivePart ((s j).finitePart (c j) W)
  have hf (j) : Weight (capPeriod M W.factorial J) (F j) :=
    ((s j).factorial_stable (hq j)).weight W.factorial_pos J M
  have hp := lin_in_scale ha hx hI
  let N := ⌊(formSize a b:ℝ)*Y⌋₊
  calc
    _ ≤ ∑ n ∈ I, ∑ j, ‖F j (lin (a j) (b j) n) - G j (lin (a j) (b j) n)‖ := by
      refine sum_le_sum fun n hn => ?_
      have hh := fun j => (mem_Ioc.mp (hp n hn j)).1
      rw [norm_sub_rev, reducedRow_exact _ _ _ _ _ _ hh,capProfile,capRow,
        periodicProduct_eq (capPeriod_pos hM W.factorial_pos J)
          (F:=F) (fun j => (hf j).1) _ hh, ← sub_mul, norm_mul, wave_norm, mul_one,
        ← mul_sub, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (capAmplitude_bound hu W)).trans
      rw [← mul_sub,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
      exact prod_change _ (fun j _ => (hf j).2 _)
        (fun j _ => positivePart_bound ((s j).finite_disk _ _).2.1 _)
    _ ≤ ∑ _j : Fin k, 2*(N:ℝ)/(2:ℝ)^J := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (lin_sum_le (u:=fun n => ‖F j n - G j n‖)
        (ha.2.1 j) (fun n hn => hp n hn j) (fun _ _ => norm_nonneg _)).trans
        (((s j).factorial_stable (hq j)).loss W.factorial_pos J N)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost]
      have hy := (Nat.cast_nonneg _).trans hx
      have hn : (N:ℝ) ≤ (formSize a b:ℝ)*Y := Nat.floor_le (by positivity)
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (2:ℝ)^J))
          (Nat.cast_nonneg k)).trans_eq
      ring

end
end AffineElliott
end

-- AffineElliott.LocalProfile
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {W J H : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {α A ε : ℝ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

theorem local_periodic_model (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hJ : Tendsto J atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ) :
    UniformSmall X H C d (fun i n => modelRow a b (X i) α (s i) (c i) (w i) n -
      capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n) := by
  have h₁ := local_reduced ha hM hα hu hA hX hW hw hs hc hz hH C d
  have hb : ∀ᶠ i in atTop, ∀ n, ‖modelRow a b (X i) α (s i) (c i) (w i) n‖ ≤ 1 ∧
      ‖reducedRow a b (X i) α (W i) (s i) (c i) (w i) n‖ ≤ 1 ∧
      ‖capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n‖ ≤ 1 := by
    filter_upwards [hs, hz, hX.eventually_gt_atTop 0, (tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hi hi' hx hl n
    exact ⟨modelRow_bound (hw i) hx hα hl hi _ _ _ _,
      reducedRow_bound (hw i) hx hα hl hi _ _ _ _ _,
      capProfile_bound (ampProduct_bound hx hα hl hi _) (hw i) hi'.2 _ _ _ _⟩
  apply UniformSmall.trans h₁ _ hb
  apply uniformSmall_of_mass hX hH
  · filter_upwards [hb] with i hi n
    exact (norm_sub_le _ _).trans ((add_le_add (hi n).2.1 (hi n).2.2).trans_eq (by norm_num))
  intro η hη
  filter_upwards [hs,hz,hX.eventually_ge_atTop (formSize a b),hX.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hX).eventually_ge_atTop 1,hJ.eventually (capCost_small a b hη)]
    with i hi hi' hx' hx hl hc'
  rw [Real.norm_of_nonneg (sum_nonneg fun n _ => norm_nonneg _)]
  exact (capProfile_error ha hx' hM (ampProduct_bound hx hα hl hi _) (hw i)
    hi'.2 (J i) (closedDyad_inScale hx.le)).trans (mul_le_mul_of_nonneg_right hc' hx.le)

theorem local_periodic_reduction (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop)
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ) :
    UniformSmall X H C d (fun i n => markedRow a b (s i) (w i) n -
      capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n) := by
  have h₂ := local_periodic_model ha hM hα hu hA hX hW hJ hw hs
    (hc.mono fun _ hi j => (hi j).1) hz hH C d
  have hb : ∀ᶠ i in atTop, ∀ n, ‖markedRow a b (s i) (w i) n‖ ≤ 1 ∧
      ‖modelRow a b (X i) α (s i) (c i) (w i) n‖ ≤ 1 ∧
      ‖capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n‖ ≤ 1 := by
    filter_upwards [hs, hz, hX.eventually_gt_atTop 0, (tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hi hi' hx hl n
    exact ⟨markedRow_bound (hw i) a b n,modelRow_bound (hw i) hx hα hl hi _ _ _ _,
      capProfile_bound (ampProduct_bound hx hα hl hi _) (hw i) hi'.2 _ _ _ _⟩
  apply UniformSmall.trans _ h₂ hb
  apply separated_local_gowers hX hH C d _
    (replacement_separated hGRH ha hM hα hu hA he hX hw hs hc (formGap_spec a b))
  filter_upwards [hb] with i hi n
  exact (norm_sub_le _ _).trans ((add_le_add (hi n).1 (hi n).2.1).trans_eq (by norm_num))

theorem coarse_matches (hA : 1 ≤ A) (hε : 0 < ε) (hX : Tendsto X atTop atTop)
    (hc : ∀ᶠ i in atTop, ∀ j, CoarseFit (s i j) (c i j) (X i) A) :
    ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε := by
  filter_upwards [hc,(tendsto_log_atTop.comp hX).eventually_ge_atTop A,
    (loglog_grows.comp hX).eventually_ge_atTop (A/ε)] with i hi hl hll j
  exact (hi j).matches hA hl (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hll)

end
end AffineElliott
end

-- AffineElliott.ProfileSelection
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
theorem slow_selection {P : ℕ → ℕ → Prop}
    (hp : ∀ᶠ m in atTop, ∀ᶠ i in atTop, P m i) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧ ∀ᶠ i in atTop, P (W i) i := by
  refine ⟨fun i => Nat.findGreatest (fun m => P m i) i,?_,?_⟩
  · apply tendsto_atTop.2
    intro n
    obtain ⟨m,hm,hm'⟩ := (hp.and (eventually_ge_atTop n)).exists
    filter_upwards [hm,eventually_ge_atTop m] with i hi hmi
    exact hm'.trans (Nat.le_findGreatest (P:=fun m => P m i) hmi hi)
  obtain ⟨m,hm⟩ := hp.exists
  filter_upwards [hm,eventually_ge_atTop m] with i hi hmi
  exact Nat.findGreatest_spec (P:=fun m => P m i) hmi hi

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {C : ℝ} {d : ℕ}

theorem negligible_choice {E : Type*} [NormedAddCommGroup E] {F : ℕ → ℕ → E}
    {P : ℕ → ℕ → Prop} (hX : Tendsto X atTop atTop)
    (h : ∀ᶠ m in atTop, negligible X (F m) ∧ ∀ᶠ i in atTop, P m i) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧ (∀ᶠ i in atTop, P (W i) i) ∧
      negligible X (fun i => F (W i) i) := by
  have hp : ∀ᶠ m in atTop, ∀ᶠ i in atTop, P m i ∧ ‖F m i‖ ≤ 1/((m:ℝ)+1)*X i :=
    h.mono fun m hm => hm.2.and (hm.1 _ (by positivity))
  obtain ⟨W,hw,hh⟩ := slow_selection hp
  refine ⟨W,hw,hh.mono fun _ hi => hi.1,?_⟩
  intro ε hε
  have ht : Tendsto (fun i => 1/((W i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hw
  filter_upwards [ht.eventually_le_const hε, hh,hX.eventually_ge_atTop 0] with i hi hi' hx
  exact hi'.2.trans (mul_le_mul_of_nonneg_right hi hx)

theorem UniformSmall.of_fixed_cuts {V : ℕ → ℕ → ℂ} {F : ℕ → ℕ → ℕ → ℂ} {P : ℕ → ℕ → Prop}
    (hX : Tendsto X atTop atTop) (hv : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 1)
    (h : ∀ᶠ m in atTop, UniformSmall X H C d (F m) ∧
      ∀ᶠ i in atTop, P m i ∧ ∀ n, ‖F m i n‖ ≤ 1)
    (ha : ∀ W : ℕ → ℕ, Tendsto W atTop atTop → (∀ᶠ i in atTop, P (W i) i) →
      UniformSmall X H C d (fun i n => V i n - F (W i) i n)) :
    UniformSmall X H C d V := by
  obtain ⟨W,hW,hp,hf⟩ := negligible_choice
    (F:=fun m i => maxTotal (X i) (H i) C (blockGowers (d+1) (F m i))) hX h
  have hh : UniformSmall X H C d (fun i => F (W i) i) := hf
  have hh' := ha W hW (hp.mono fun _ hi => hi.1)
  have hb : ∀ᶠ i in atTop, ∀ n, ‖V i n - F (W i) i n‖ ≤ 2 ∧ ‖F (W i) i n‖ ≤ 2 := by
    filter_upwards [hp,hv] with i hi hi' n
    exact ⟨(norm_sub_le _ _).trans ((add_le_add (hi' n) (hi.2 n)).trans_eq (by norm_num)),
      (hi.2 n).trans (by norm_num)⟩
  simpa only [sub_add_cancel] using hh'.add hh hb

theorem Weight.scale {P : ℕ} {w : ℕ → ℂ} (hw : Weight P w) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Weight P (fun n => z * w n) := by
  refine ⟨fun n => congrArg (z * ·) (hw.1 n), ?_⟩
  intro n
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hw.2 n)

open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A B ε : ℝ}

theorem local_high (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, (H i:ℝ) ≤ 2*X i)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ B)
    (hb : Tendsto (fun i => localFrequency (beta a b) (fun j => (c i j).t)
      (X i) (H i) (d+1)) atTop atTop) (C : ℝ) :
    UniformSmall X H C d (fun i => markedRow a b (s i) (w i)) := by
  let F := fun m i => capProfile a b (X i) α M m m (s i) (c i) (w i)
  let P := fun (m : ℕ) i => (m:ℝ) ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ m
  refine UniformSmall.of_fixed_cuts (F:=F) (P:=P) hX
    (Eventually.of_forall fun i n => markedRow_bound (hw i) _ _ n) ?_
    (fun W hW hz => local_periodic_reduction hGRH ha hM hα hu hA he hX hW hW hw hs hc hz hH C d)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with m hm
  let V := fun i n => capAmplitude (X i) α m (s i) (c i) * capRow a b M m m (s i) (c i) (w i) n
  have hp : ∀ᶠ i in atTop, P m i ∧ Weight (capPeriod M m.factorial m) (V i) := by
    filter_upwards [hq,hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1,
      ((split_grows hα).comp hX).eventually_ge_atTop m] with i hi hi' hx hl hz
    have hqm (j) : (c i j).q ≤ m := Nat.cast_le (α:=ℝ) |>.mp ((hi j).trans hm)
    exact ⟨⟨hz,hqm⟩, (capRow_weight a b m (s:=s i) (hw i) hqm).scale
      (capAmplitude_bound (ampProduct_bound hx hα hl hi' _) m)⟩
  constructor
  · exact log_local_decay ha hX hH hh (capPeriod_pos hM m.factorial_pos m)
      (hp.mono fun _ hi => hi.2) (A:=A) (hc.mono fun _ hi j => (hi j).1.2) hb C
  exact hp.mono fun i hi => ⟨hi.1,phaseRow_bound hi.2 (logPhase a b (fun j => (c i j).t))⟩

end
end AffineElliott
end

-- AffineElliott.LocalHeights
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ B : ℝ}

theorem local_frequency_bound (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : ℝ) (H : ℕ), K ≤ Y → K ≤ H → (H:ℝ) ≤ 2*Y →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∀ c : Fin k → Candidate, (∀ j, CoarseFit (s j) (c j) Y B) →
          localFrequency (beta a b) (fun j => (c j).t) Y H (d+1) ≤ K := by
  by_contra hf
  let K := fun i : ℕ => (i:ℝ)+1
  have hK : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have bad (i : ℕ) : ∃ (Y : ℝ) (H : ℕ), K i ≤ Y ∧ K i ≤ H ∧ (H:ℝ) ≤ 2*Y ∧
      ∃ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) ∧
        ∃ c : Fin k → Candidate, (∀ j, CoarseFit (s j) (c j) Y B) ∧
          K i < localFrequency (beta a b) (fun j => (c j).t) Y H (d+1) := by
    by_contra! hn
    exact hf ⟨K i,by simp [K],hn⟩
  choose X H hX hH hh s hs w hw hlarge c hc ht using bad
  have hx := tendsto_atTop_mono hX hK
  have hh' : Tendsto H atTop atTop := tendsto_atTop_mono (fun i => by
    have hi : (i:ℝ) ≤ H i := le_trans (by simp [K]) (hH i)
    exact_mod_cast hi) tendsto_id
  have hfit := coarse_matches hB (show 0 < fitCost α/4 from div_pos (fitCost_pos hα) (by norm_num))
    hx (Eventually.of_forall hc)
  have hsmall := local_high hGRH ha hM hα hu hB (by linarith [fitCost_pos hα])
    hx hh' (Eventually.of_forall hh) hw (Eventually.of_forall hs) hfit
    (B:=B) (Eventually.of_forall fun i j => (hc i j).1)
    (d:=d) (tendsto_atTop_mono (fun i => (ht i).le) hK) C
  obtain ⟨i,hi,hpos⟩ := ((hsmall (δ/2) (by positivity)).and (hx.eventually_gt_atTop 0)).exists
  have he := (hlarge i).trans ((le_abs_self _).trans hi)
  exact (not_le.mpr (mul_lt_mul_of_pos_right (half_lt_self hδ) hpos)) he

def LocalFit (v : Fin k → ℝ) (s : Fin k → GeneralSite) (c : Fin k → Candidate)
    (Y : ℝ) (H r : ℕ) (K : ℝ) :=
  (∀ j, ((c j).q:ℝ) ≤ K ∧ distSq (s j).f (twist (c j).χ (c j).t) (s j).cutoff ≤ K) ∧
  Resonance v (fun j => (c j).t) Y (K*(Y/H)^r) ∧
  ∀ j, |(c j).t| ≤ K * Y^(k-1) * (Y/H)^r

theorem local_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : ℝ) (H : ℕ), K ≤ Y → K ≤ H → H ≤ (closedDyad Y).card →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∃ c : Fin k → Candidate, LocalFit (beta a b) s c Y H (d+1) K := by
  obtain ⟨B,hB,hc⟩ := local_capture hGRH ha hM hα hu C d hδ
  obtain ⟨D,hD,ht⟩ := local_frequency_bound hGRH ha hM hα hu C d hδ hB
  let v := beta a b
  let K := max B (amplification v * D)
  have h₁ : B ≤ K := le_max_left _ _
  have h₂ : amplification v * D ≤ K := le_max_right _ _
  have h₃ : D ≤ K := (le_mul_of_one_le_left (zero_le_one.trans hD) (amplification_ge v)).trans h₂
  have hK := hB.trans h₁
  refine ⟨K,hK,?_⟩
  intro Y H hx hh hH s hs w hw he
  have hY := hK.trans hx
  have hY₀ := zero_lt_one.trans_le hY
  have hH₀ := zero_lt_one.trans_le (hK.trans hh)
  have hv := (Nat.cast_le (α:=ℝ) |>.mpr hH).trans (closedDyad_card hY)
  choose c hfit using hc Y H (h₁.trans hx) (h₁.trans hh) s hs w hw he
  have hf := ht Y H (h₃.trans hx) (h₃.trans hh) hv s hs w hw he c hfit
  let t := fun j => (c j).t
  have hsz : momentSize v t Y ≤ D * (Y/H)^(d+1) := by
    have hr : ((H:ℝ)/Y)^(d+1) * (Y/H)^(d+1) = 1 := by
      rw [← mul_pow,div_mul_div_cancel₀ hY₀.ne',div_self hH₀.ne',one_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (Y/H)^(d+1)))
    rw [localFrequency,mul_assoc,hr,mul_one]
  refine ⟨c, fun j => ⟨(hfit j).1.trans h₁,(hfit j).2.2.trans h₁⟩,
    resonance_size hY₀ (hsz.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))),?_⟩
  intro j
  have hp := zero_le_one.trans (amplification_ge v)
  apply (sized_heights ha.2.2 hY t j).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsz hp)
    (by positivity : 0 ≤ Y^(k-1))).trans ?_
  rw [← mul_assoc,mul_right_comm]
  gcongr

end
end AffineElliott
end
