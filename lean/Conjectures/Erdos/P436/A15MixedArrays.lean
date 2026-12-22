import Mathlib
import Conjectures.Erdos.P436.A13SlowMean
import Conjectures.Erdos.P436.A14Carrier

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

-- AffineElliott.MixedArrays
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal)
variable {ι : Type*} {J : Finset ι} {b : ι → ℤ} {f : ι → ℕ → Signal}
    {M H : ℕ} {X : ℕ → ℝ} {L R : ℕ → ℕ} {v : ℝ} {w : ℕ → ℕ → ℂ}

theorem negligible_restore {g : ℕ → ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hg : ∀ i n, ‖g i n‖ ≤ 1)
    (h : negligible X (fun i => ∑ n ∈ Ioc (max H (L i)) (R i), g i n)) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i), g i n) := by
  intro ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [h _ he',(hX.const_mul_atTop he').eventually_ge_atTop (H:ℝ)] with i hi hx
  let T := Ioc (L i) (R i) \ Ioc (max H (L i)) (R i)
  have ht : T ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hn
    rw [Finset.mem_Ioc] at hu hv
    exact mem_Ioc.mpr (by omega)
  have hT : ‖∑ n ∈ T, g i n‖ ≤ H := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun n _ => hg i n)).trans
    exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => zero_le_one)).trans_eq (by simp)
  have hsub : Ioc (max H (L i)) (R i) ⊆ Ioc (L i) (R i) :=
    Ioc_subset_Ioc (le_max_right ..) le_rfl
  rw [← sum_sdiff hsub]
  change (H:ℝ) ≤ ε/2 * X i at hx
  exact (norm_add_le ..).trans ((add_le_add (hT.trans hx) hi).trans_eq (by ring))

theorem mixed_late (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (hs : ∀ j ∈ J, ArrayLimit X (f j))
    (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hH : ∀ j ∈ J, (b j).natAbs ≤ H) (hl : ∀ i, H ≤ L i)
    (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * ∏ j ∈ J, (f j i).value (translateN (b j) n)) := by
  classical
  obtain ⟨j₀,h₀⟩ := hJ
  let E := J.erase j₀
  let e := E.equivFin.symm
  let B := fun k => b (e k).val
  let F := fun i k => (f (e k).val i).value
  have he (k) := mem_erase.mp (show (e k).val ∈ J.erase j₀ from (e k).property)
  have hF (i k n) : ‖F i k n‖ ≤ 1 := @Signal.bound (f (e k).val i) n
  have hsep (k) : B k ≠ b j₀ := fun h => (he k).1 (hb (he k).2 h₀ h)
  choose ψ hψ using fun k => (hs _ (he k).2).fixed
  have hm := (hs _ h₀).translated hGRH hM hw hF
    (ψ := fun i k => ψ k i) hψ hsep (hH j₀ h₀) (fun k => hH _ (he k).2) hl hv hr
  intro ε hε
  filter_upwards [hm ε hε] with i hi
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hi
  intro n _
  let A := fun j => (f j i).value (translateN (b j) n)
  have hA : (∏ j ∈ E, A j) = ∏ k, F i k (translateN (B k) n) := by
    rw [← prod_attach E A]
    exact (e.prod_comp (fun j : E => A j)).symm
  change w i n * (∏ j ∈ J, A j) = w i n * A j₀ * _
  rw [← mul_prod_erase J A h₀,mul_assoc,← hA]

theorem mixed_arrays (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (hs : ∀ j ∈ J, ArrayLimit X (f j))
    (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (L : ℕ → ℕ) (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * ∏ j ∈ J, (f j i).value (translateN (b j) n)) := by
  let H := J.sup fun j => (b j).natAbs
  obtain ⟨j₀,h₀⟩ := hJ
  refine negligible_restore (H := H) (hs j₀ h₀).large ?_
    (mixed_late hGRH ⟨j₀,h₀⟩ hb hs hM hw (fun _ hj => le_sup (f := fun j => (b j).natAbs) hj)
      (fun _ => le_max_left ..) hv hr)
  intro i n
  rw [norm_mul,norm_prod]
  exact (mul_le_of_le_one_left (by positivity) ((hw i).2 n)).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => @Signal.bound (f j i) _))

end
end AffineElliott
end

-- AffineElliott.OneArray
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal)
variable {ι : Type*} [DecidableEq ι] {J : Finset ι} {b : ι → ℤ} {X : ℕ → ℝ} {s : ℕ → Signal}
    {M : ℕ} {u v : ℝ}

abbrev selectedRow (s : ℕ → Signal) (C : Finset ι) (j : ι) (i : ℕ) : Signal :=
  if j ∈ C then Chowla.mirror (s i) else s i

theorem selected_limit (hs : ArrayLimit X s) (C : Finset ι) (j : ι) :
    ArrayLimit X (selectedRow s C j) := by
  unfold selectedRow
  by_cases hj : j ∈ C
  · simpa only [ite_eq_left hj] using hs.mirror
  simpa only [ite_eq_right hj] using hs

theorem selected_value (s : ℕ → Signal) (C : Finset ι) (j : ι) (i n : ℕ) :
    (selectedRow s C j i).value n =
      if j ∈ C then conj ((s i).value n) else (s i).value n := by
  by_cases hj : j ∈ C <;> unfold selectedRow
  · rw [ite_eq_left hj,ite_eq_left hj]
  · rw [ite_eq_right hj,ite_eq_right hj]

theorem residue_weight (M a : ℕ) :
    Weight M (fun n => if n % M = a then 1 else 0) := by
  constructor
  · intro n
    simp [Nat.add_mod_right]
  intro n
  dsimp only
  split <;> simp

theorem ArrayLimit.mixed (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (C : Finset ι)
    (hM : 0 < M) (a : ℕ) (L : ℕ → ℕ) (hv : 0 < v) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) ⌊v*X i⌋₊ with n % M = a,
      ∏ j ∈ J, if j ∈ C then conj ((s i).value (translateN (b j) n))
        else (s i).value (translateN (b j) n)) := by
  have hm := mixed_arrays (f := selectedRow s C) hGRH hJ hb (fun j _ => selected_limit hs C j)
    hM (fun _ => residue_weight M a) L hv (R := fun i => ⌊v*X i⌋₊) (fun _ => le_rfl)
  intro ε he
  filter_upwards [hm ε he] with i hi
  rw [sum_filter]
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hi
  intro n _
  simp only [selected_value]
  split <;> simp

theorem one_array (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) {m : ℕ} (hm : 0 < m) {h : Fin m → ℤ}
    (hh : Function.Injective h) (C : Finset (Fin m))
    (hM : 0 < M) (a : ℕ) (hu : 0 ≤ u) (hv : u < v) :
    Tendsto (fun i => (∑ n ∈ Ioc ⌊u*X i⌋₊ ⌊v*X i⌋₊ with n % M = a,
      ∏ j : Fin m, if j ∈ C then conj ((s i).value (translateN (h j) n))
        else (s i).value (translateN (h j) n)) / (X i:ℂ)) atTop (𝓝 0) := by
  have ht : ArrayLimit X s := tendsto_arrays hs
  exact negligible_limit ht.large (ht.mixed (ι := Fin m) (J := univ) (b := h) hGRH ⟨⟨0,hm⟩,mem_univ _⟩ hh.injOn
    C hM a (fun i => ⌊u*X i⌋₊) (hu.trans_lt hv))

theorem ArrayLimit.initialSum (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) :
    PrefixMoments X (fun i => (s i).value) := by
  intro J hJ C P hp a _ t ht
  have hm := hs.mixed (ι := ℕ) (J := J) hGRH hJ (b := fun j => (j:ℤ))
    (by intro x _ y _ he; exact Int.ofNat_inj.mp he) C hp a (fun _ => 0) ht
  simpa only [translateN,← Int.natCast_add,Int.toNat_natCast,mixedTerm] using hm

end
end AffineElliott
end

-- AffineElliott.WeakInverse
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α ε δ : ℝ}

structure PhaseInstance (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α δ X : ℝ) where
  site : Fin k → PhaseSite
  admissible : ∀ j, (site j).admissible X α
  I : Finset ℕ
  interval : InScale X I
  w : ℕ → ℂ
  periodic : Weight M w
  large : δ*X ≤ ‖joint a b (fun j => (site j).value) w I‖

theorem PhaseInstance.fits (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε)
    (j : Fin k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop, ∀ s : PhaseInstance a b M α δ X,
      HasFit (s.site j).f X (s.site j).cutoff A ε := by
  by_contra h
  have bad (i : ℕ) : ∃ X : ℝ, i ≤ X ∧ ∃ s : PhaseInstance a b M α δ X,
      ¬ HasFit (s.site j).f X (s.site j).cutoff (i+1) ε := by
    by_contra! hn
    exact h ⟨i+1,by simp,eventually_atTop.mpr ⟨i,hn⟩⟩
  choose X hX s hn using bad
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have he : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop,
      ¬ HasFit ((s i).site j).f (X i) ((s i).site j).cutoff A ε := by
    intro A _
    filter_upwards [(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
      ht.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop A]
      with i hl hx hi hh
    exact hn i (hh.enlarge hl hx (by linarith) le_rfl)
  have hr (j : Fin k) : ∀ᶠ i in atTop, ((s i).site j).admissible (X i) α :=
    Eventually.of_forall (fun i => (s i).admissible j)
  have hm := ArrayLimit.initialSum (s:=fun i => ((s i).site j).signal) (X:=X)
    (tendsto_arrays (no_fit_array ht hα hε (hr j) he)) hGRH
  have hv := joint_vanish ha hM ht (fun i => (s i).interval) (fun i => (s i).periodic)
    (fun i l => ((s i).site l).bound) (fun l => PhaseSite.fixed ht hα (hr l)) j hm
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_gt_atTop 0).and
    (hv.norm.eventually_lt_const (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_lt_iff₀ hi] at hi'
  exact hi'.not_ge (s i).large

theorem weak_phase_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop, ∀ s : PhaseInstance a b M α δ X,
      ∀ j, HasFit (s.site j).f X (s.site j).cutoff A ε := by
  choose D hD ht using fun j => PhaseInstance.fits hGRH ha hM hα hδ hε j
  have hn (j) : 0 ≤ D j := zero_le_one.trans (hD j)
  refine ⟨1+∑ j, D j,le_add_of_nonneg_right (sum_nonneg fun j _ => hn j),?_⟩
  filter_upwards [eventually_all.mpr ht,tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X h hl hx s j
  apply (h j s).enlarge hl hx _ le_rfl
  linarith [single_le_sum (f:=D) (fun l _ => hn l) (mem_univ j)]

end
end AffineElliott
end

-- AffineElliott.LocalDetection
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ A : ℝ}

theorem log_box_small (A : ℝ) (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, ((log X)^A)^d < X := by
  let r := A*(d:ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ) < 1)).def
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [h,eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0] with X he hx hl
  change ‖log X ^ r‖ ≤ 1/2*‖X^(1:ℝ)‖ at he
  rw [rpow_one,norm_of_nonneg hx.le] at he
  rw [← rpow_mul_natCast hl.le]
  exact ((Real.le_norm_self _).trans he).trans_lt (by linarith)

theorem character_forces_small (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ X → ∀ f : ℕ → ℂ, Phase f →
    HasFit f X X A (1/32) → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → CharacterAway Q χ f →
    (q:ℝ) ≤ (log X)^A := by
  filter_upwards [polynomial_separation hGRH hA (show (0:ℝ) < 1 by norm_num),
    exceptional_cost (show (0:ℝ) < 1/64 by norm_num),eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with X hs he hx hl
  rintro Q hQ hQ' f hf ⟨b,hb,hb',ψ,_,t,ht,hd⟩ q hq hq' χ hχ h
  let _ : NeZero b := ⟨hb.ne'⟩
  have hx₀ := zero_lt_one.trans_le hx
  have hb'' : (b:ℝ) ≤ X^A := hb'.trans
    (rpow_le_rpow (zero_le_one.trans hl) (log_le_self hx₀.le) (by linarith))
  have h₁ : distSq f (twist χ 0) X ≤ 1/32*log (log X) := by
    linarith only [exceptional_distance hQ hf h X,he Q hQ hQ']
  have ha := hs X (by rw [rpow_one,exp_log hx₀]) le_rfl f f hf.1 hf.1 (fun _ _ => rfl)
    q b (hq'.trans (self_le_rpow_of_one_le hx hA)) hb'' χ ψ 0 t (by rw [abs_zero]; positivity)
    ht (by linarith)
  obtain ⟨e,_⟩ := ha.1.descend hχ
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hb e)).trans hb'

theorem local_detection (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (I : Finset ℕ), InScale X I →
    ∀ f : Fin k → ℕ → ℂ, (∀ j, Phase (f j)) → ∀ w : ℕ → ℂ, Weight M w →
    ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ X → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X → X ≤ (q:ℝ)^d →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (f j) →
    ‖joint a b (fun j => positivePart (f j)) w I‖ < δ*X := by
  obtain ⟨A,hA,hw⟩ := weak_phase_inverse hGRH ha hM (by norm_num : (0:ℝ) < 1) hδ
    (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [hw,log_box_small A d,character_forces_small hGRH hA,
    eventually_gt_atTop 0] with X hv hs hc hx
  intro I hI f hf w hper Q hQ hQ' q hq hq' hpow χ hχ j he
  by_contra! hl
  let s (l : Fin k) : PhaseSite := ⟨X,f l,f l,hf l,(hf l).1.2.1⟩
  have e : (fun l => (s l).value) = (fun l => positivePart (f l)) :=
    funext fun l => unmarked (hf l).1.disk _
  have hu : ∀ l, (s l).admissible X 1 := by
    intro l
    exact ⟨by rw [rpow_one,exp_log hx],le_rfl⟩
  have hi : HasFit (f j) X X A (1/32) :=
    hv ⟨s,hu,I,hI,w,hper,by rwa [e]⟩ j
  have hn := hc Q hQ hQ' (f j) (hf j) hi q hq' χ hχ he
  exact hs.not_ge (hpow.trans (pow_le_pow_left₀ (Nat.cast_nonneg q) hn _))

end
end AffineElliott
end

-- AffineElliott.Telescope
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ}

def hybrid (S : Finset (Fin k)) (F G : Fin k → ℕ → ℂ) (j : Fin k) :=
  if j ∈ S then G j else F j

def stepEntry (S : Finset (Fin k)) (j : Fin k) (F G : Fin k → ℕ → ℂ)
    (l : Fin k) (n : ℕ) :=
  if l = j then (F l n - G l n)/2 else hybrid S F G l n

theorem joint_step (a : Fin k → ℕ) (b : Fin k → ℤ) (w : ℕ → ℂ) (I : Finset ℕ)
    (S : Finset (Fin k)) (j : Fin k) (hj : j ∉ S) (F G : Fin k → ℕ → ℂ) :
    joint a b (hybrid S F G) w I - joint a b (hybrid (insert j S) F G) w I =
      2*joint a b (stepEntry S j F G) w I := by
  unfold joint
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  let x (l : Fin k) := lin (a l) (b l) n
  have he : ∏ l ∈ univ.erase j, hybrid (insert j S) F G l (x l) =
      ∏ l ∈ univ.erase j, hybrid S F G l (x l) := by
    exact prod_congr rfl fun l hl => by simp [hybrid,(mem_erase.mp hl).1]
  have he' : ∏ l ∈ univ.erase j, stepEntry S j F G l (x l) =
      ∏ l ∈ univ.erase j, hybrid S F G l (x l) := by
    exact prod_congr rfl fun l hl => by simp [stepEntry,(mem_erase.mp hl).1]
  rw [← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul _ (fun l => hybrid (insert j S) F G l (x l))
    (mem_univ j),← prod_erase_mul _ (fun l => stepEntry S j F G l (x l)) (mem_univ j),he,he']
  simp only [stepEntry,hybrid,hj,mem_insert,true_or,ite_true,ite_false,x]
  ring

theorem replace_sites (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    {F G ω : ℕ → Fin k → ℕ → ℂ}
    (hF : ∀ i j n, ‖F i j n‖ ≤ 1) (hG : ∀ i j n, ‖G i j n‖ ≤ 1)
    (hf : ∀ j, FixedDilations (fun i => F i j) (fun i => ω i j))
    (hg : ∀ j, FixedDilations (fun i => G i j) (fun i => ω i j))
    (hm : ∀ j, PrefixMoments X (fun i n => (F i j n - G i j n)/2)) :
    Tendsto (fun i => (joint a b (F i) (w i) (I i) - joint a b (G i) (w i) (I i)) /
      (X i:ℂ)) atTop (𝓝 0) := by
  have aux (S : Finset (Fin k)) : Tendsto (fun i => (joint a b (F i) (w i) (I i) -
      joint a b (hybrid S (F i) (G i)) (w i) (I i)) / (X i:ℂ)) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (i : ℕ) : hybrid ∅ (F i) (G i) = F i := by ext; simp [hybrid]
      simp [he]
    | @insert j S hj ih =>
      let B (i : ℕ) := stepEntry S j (F i) (G i)
      have hb (i l n) : ‖B i l n‖ ≤ 1 := by
        by_cases h : l = j
        · simp only [B,stepEntry,h,ite_true]
          exact tested_bound (v:=F i j n) (a:=1) (w:=G i j n)
            (by rw [one_mul]) norm_one.le (hF _ _ _) (hG _ _ _)
        by_cases e : l ∈ S
        · simpa only [B,stepEntry,hybrid,ite_eq_right h,ite_eq_left e] using hG i l n
        simpa only [B,stepEntry,hybrid,ite_eq_right h,ite_eq_right e] using hF i l n
      have he (l) : FixedDilations (fun i => B i l) (fun i => ω i l) := by
        intro d hd
        filter_upwards [hf l d hd,hg l d hd] with i h₁ h₂
        refine ⟨h₁.1,fun n hn => ?_⟩
        simp only [B,stepEntry,hybrid]
        split
        · rw [h₁.2 _ hn,h₂.2 _ hn]; ring
        split
        · exact h₂.2 _ hn
        exact h₁.2 _ hn
      have ht : PrefixMoments X (fun i => B i j) := by
        have h : (fun i => B i j) = (fun i n => (F i j n - G i j n)/2) := by
          funext i n
          simp [B,stepEntry]
        rw [h]
        exact hm j
      have hv := joint_vanish ha hM hX hI hw hb he j ht
      have hh := ih.add (hv.const_mul 2)
      rw [mul_zero,add_zero] at hh
      refine hh.congr' (Eventually.of_forall fun i => ?_)
      dsimp only [B]
      rw [← mul_div_assoc,← joint_step a b (w i) (I i) S j hj]
      ring
  have he (i : ℕ) : hybrid univ (F i) (G i) = G i := by ext; simp [hybrid]
  simpa only [he] using aux univ

end
end AffineElliott
end

-- AffineElliott.BlockInverse
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M Q q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}
    {w : ℕ → ℂ} {F : Fin k → ℕ → ℂ}

theorem stable_block_compare (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, StableAt Q (F j)) (J L : ℕ) :
    ‖blockAverage a b M Q J w F - blockAverage a b M Q L w F‖ ≤
      capCost a b J + capCost a b L := by
  let N := capPeriod M Q (max J L) * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (capPeriod_pos hM hQ _)
  have h₁ := stable_block_sample ha hM hQ hw hF J hN
    ((capPeriod_dvd (le_max_left _ L) M Q).trans (dvd_mul_right _ _))
  have h₂ := stable_block_sample ha hM hQ hw hF L hN
    ((capPeriod_dvd (le_max_right J _) M Q).trans (dvd_mul_right _ _))
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

theorem block_compare (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, BasedOn Q (F j)) (J L : ℕ) :
    ‖blockAverage a b M Q J w F - blockAverage a b M Q L w F‖ ≤
      capCost a b J + capCost a b L :=
  stable_block_compare ha hM hQ hw (fun i => (hF i).stableAt) J L

theorem block_at_cap (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d J : ℕ) :
    ∀ᶠ q : ℕ in atTop, 0 < q ∧ ∀ Q : ℕ, q ≤ Q → Q ≤ q^d →
    ∀ w : ℕ → ℂ, Weight M w → ∀ F : Fin k → ℕ → ℂ, (∀ i, BasedOn Q (F i)) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (F j) →
    ‖blockAverage a b M Q J w F‖ ≤ capCost a b J + δ := by
  let e := d*(J+4)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp (local_detection hGRH ha hM hδ e)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M,eventually_ge_atTop (formSize a b),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀] with q hq hm hs hx
  refine ⟨hq,?_⟩
  intro Q he hQ' w hw F hF χ hχ j hj
  let _ : NeZero q := ⟨hq.ne'⟩
  have hQ := hq.trans_le he
  let N := capPeriod M Q J
  have hN : Q ≤ N := capPeriod_large hM hQ _
  have hq' := he.trans hN
  have hN' := hq.trans_le hq'
  have hu : N ≤ q^e := by
    calc
      _ ≤ Q * Q^(J+3) := Nat.mul_le_mul_right _ (hm.trans he)
      _ = Q^(J+4) := (pow_succ' Q (J+3)).symm
      _ ≤ (q^d)^(J+4) := Nat.pow_le_pow_left hQ' _
      _ = _ := (pow_mul _ _ _).symm
  have hi := h₀ (N:ℝ) (hx.trans (Nat.cast_le.mpr hq')) _ (natural_scale N) F
    (fun i => (hF i).1) w hw Q hQ (Nat.cast_le.mpr hN) q (Nat.cast_le.mpr hq')
    (by exact_mod_cast hu) χ hχ j hj
  have hd : ‖dyadicAverage a b N w F‖ ≤ δ := by
    rw [dyadicAverage,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hN')]
    exact hi.le
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (block_sample ha hM hQ hw hF J (hs.trans hq') (dvd_refl N)) hd)

theorem block_vanish (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d : ℕ) :
    ∃ L T : ℕ, ∀ J : ℕ, L ≤ J → ∀ q : ℕ, T ≤ q → ∀ Q : ℕ, q ≤ Q → Q ≤ q^d →
    ∀ w : ℕ → ℂ, Weight M w → ∀ F : Fin k → ℕ → ℂ, (∀ i, BasedOn Q (F i)) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (F j) →
    ‖blockAverage a b M Q J w F‖ ≤ δ := by
  have h := show 0 < δ/4 by positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp (capCost_small a b h)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (block_at_cap hGRH ha hM h d L)
  refine ⟨L,T,?_⟩
  intro J hJ q hq Q he hQ w hw F hF χ hχ j hj
  obtain ⟨hq',ht⟩ := hT q hq
  have h₁ := ht Q he hQ w hw F hF χ hχ j hj
  have h₂ := block_compare ha hM (hq'.trans_le he) hw hF J L
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans ?_)
  linarith [hL J hJ,hL L le_rfl]

end
end AffineElliott
end

-- AffineElliott.Replacement
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α D δ : ℝ}

def modelJoint (a : Fin k → ℕ) (b : Fin k → ℤ) (X α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :=
  (∏ j, (s j).amplitude X (splitScale X α) (c j).H) *
    joint a b (fun j => positivePart ((s j).model (splitScale X α) (c j).H)) w I

theorem approx_joint (a : Fin k → ℕ) (b : Fin k → ℤ) (x α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (s j).approx x (splitScale x α) (c j).H) w I =
    modelJoint a b x α s c w I := by
  rw [modelJoint,joint,joint,mul_sum]
  exact sum_congr rfl fun n _ => by simp only [PhaseSite.approx,prod_mul_distrib]; ring

theorem split_grows (hα : 0 < α) : Tendsto (fun x => splitScale x α) atTop atTop :=
  tendsto_exp_atTop.comp (log_power_grows (show 0 < α/3 by positivity))

theorem PhaseSite.fixed_model {s : ℕ → PhaseSite} (c : ℕ → Candidate)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) :
    FixedDilations (fun i => (s i).approx (X i) (splitScale (X i) α) (c i).H)
      (fun i => (s i).f) := by
  intro d hd
  filter_upwards [((split_grows hα).comp hX).eventually_ge_atTop d] with i hi
  exact ⟨(s i).phase.2 d hd,fun n hn => (s i).approx_acts _ (c i).phase hd hi hn⟩

theorem phase_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    {s : ℕ → Fin k → PhaseSite} {c : ℕ → Fin k → Candidate}
    (hs : ∀ j, ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (hc : ∀ j, ∀ᶠ i in atTop, (c i j).fits (s i j) (X i) D (fitCost α)) :
    Tendsto (fun i => (joint a b (fun j => (s i j).value) (w i) (I i) -
      modelJoint a b (X i) α (s i) (c i) (w i) (I i)) / (X i:ℂ)) atTop (𝓝 0) := by
  simp_rw [← approx_joint]
  refine replace_sites ha hM hX hI hw (fun i j => (s i j).bound)
    (fun i j => (s i j).approx_bound _ _ (c i j).phase)
    (fun j => PhaseSite.fixed hX hα (hs j))
    (fun j => PhaseSite.fixed_model (fun i => c i j) hX hα) ?_
  intro j
  have e := subtraction_control hGRH (s:=fun i => s i j) (c:=fun i => c i j)
    hX hα hu hD (hs j) (hc j)
  have ht : ArrayControl X (fun i => (s i j).remainder (c i j) (X i) α) :=
    ⟨hX,⟨α/3,by positivity,e.1⟩,⟨subtractRate α,(subtraction_parameters hα hu).1,e.2⟩⟩
  exact ArrayLimit.initialSum (s:=fun i => (s i j).remainder (c i j) (X i) α) (X:=X)
    (tendsto_arrays ht) hGRH

theorem phase_replacement_uniform (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
    (∀ j, (s j).admissible x α) → (∀ j, (c j).fits (s j) x D (fitCost α)) →
    ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale x I →
    ‖joint a b (fun j => (s j).value) w I - modelJoint a b x α s c w I‖ ≤ δ*x := by
  by_contra h
  have bad (i : ℕ) : ∃ x : ℝ, i ≤ x ∧ ∃ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible x α) ∧ (∀ j, (c j).fits (s j) x D (fitCost α)) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧ ∃ I : Finset ℕ, InScale x I ∧
        δ*x < ‖joint a b (fun j => (s j).value) w I - modelJoint a b x α s c w I‖ := by
    by_contra! he
    exact h (eventually_atTop.mpr ⟨i,he⟩)
  choose X hX s c hs hc w hw I hI he using bad
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hv := phase_replacement hGRH ha hM ht hI hw hα hu hD (s:=s) (c:=c)
    (fun j => Eventually.of_forall fun i => hs i j)
    (fun j => Eventually.of_forall fun i => hc i j)
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_gt_atTop 0).and
    (hv.norm.eventually_lt_const (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_lt_iff₀ hi] at hi'
  exact hi'.not_ge (he i).le

end
end AffineElliott
end

-- AffineElliott.FiniteMean
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M Q q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}
    {w : ℕ → ℂ} {F : Fin k → ℕ → ℂ}

def finiteMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M Q : ℕ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) :=
  limUnder atTop fun J => blockAverage a b M Q J w F

theorem stable_finiteMean_limit (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) :
    Tendsto (fun J => blockAverage a b M Q J w F) atTop (𝓝 (finiteMean a b M Q w F)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨L,hL⟩ := eventually_atTop.mp (capCost_small a b (show 0 < ε/3 by positivity))
  refine ⟨L,fun J hJ J' hJ' => ?_⟩
  rw [dist_eq_norm]
  exact (stable_block_compare ha hM hQ hw hF J J').trans_lt (by linarith [hL J hJ,hL J' hJ'])

theorem finiteMean_limit (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) :
    Tendsto (fun J => blockAverage a b M Q J w F) atTop (𝓝 (finiteMean a b M Q w F)) :=
  stable_finiteMean_limit ha hM hQ hw (fun i => (hF i).stableAt)

theorem capCost_zero (a : Fin k → ℕ) (b : Fin k → ℤ) :
    Tendsto (capCost a b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem stable_finiteMean_error (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) (J : ℕ) :
    ‖blockAverage a b M Q J w F - finiteMean a b M Q w F‖ ≤ capCost a b J := by
  have h := stable_finiteMean_limit ha hM hQ hw hF
  have ht := (tendsto_const_nhds (x:=capCost a b J)).add (capCost_zero a b)
  rw [add_zero] at ht
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h).norm) ht
    (Eventually.of_forall fun L => stable_block_compare ha hM hQ hw hF J L)

theorem finiteMean_error (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) (J : ℕ) :
    ‖blockAverage a b M Q J w F - finiteMean a b M Q w F‖ ≤ capCost a b J :=
  stable_finiteMean_error ha hM hQ hw (fun i => (hF i).stableAt) J

theorem stable_finiteMean_bound (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) : ‖finiteMean a b M Q w F‖ ≤ 1 := by
  apply le_of_tendsto (stable_finiteMean_limit ha hM hQ hw hF).norm
  refine Eventually.of_forall fun J => ?_
  have h : Weight (capPeriod M Q J) w := hw.enlarge (dvd_mul_right _ _)
  exact cycle_norm (capPeriod_pos hM hQ _) (product_disk h
    (fun i => (hF i).weight hQ _ _) a b).2

theorem finiteMean_bound (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) : ‖finiteMean a b M Q w F‖ ≤ 1 :=
  stable_finiteMean_bound ha hM hQ hw (fun i => (hF i).stableAt)

theorem conductor_bound (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d : ℕ) :
    ∃ T : ℕ, ∀ (q Q : ℕ), 0 < q → q ≤ Q → Q ≤ q^d →
    ∀ w : ℕ → ℂ, Weight M w → ∀ F : Fin k → ℕ → ℂ, (∀ i, BasedOn Q (F i)) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (F j) →
    δ ≤ ‖finiteMean a b M Q w F‖ → q ≤ T := by
  obtain ⟨L,T,h⟩ := block_vanish hGRH ha hM (half_pos hδ) d
  refine ⟨T,?_⟩
  intro q Q hq he hu w hw F hF χ hχ j hj hd
  by_contra! hT
  have hh := le_of_tendsto (finiteMean_limit ha hM (hq.trans_le he) hw hF).norm
    (show ∀ᶠ J : ℕ in atTop, ‖blockAverage a b M Q J w F‖ ≤ δ/2 from
      (eventually_ge_atTop L).mono fun J hJ => h J hJ q hT.le Q he hu w hw F hF χ hχ j hj)
  linarith

end
end AffineElliott
end

-- AffineElliott.IndependentCycles
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M R S N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {F G : Fin k → ℕ → ℂ}

theorem independent_sample (ha : Forms a b)
    (hR : 0 < R) (hS : 0 < S) (hc : R.Coprime S)
    (hw : Weight R w) (hF : ∀ j, Weight R (F j)) (hG : ∀ j, Weight S (G j))
    (hN : formSize a b ≤ N) (hd : R*S ∣ N) :
    cycle R (periodicProduct R a b w F) * cycle S (periodicProduct S a b (fun _ => 1) G) =
    joint a b (fun j n => F j n * G j n) w (Ico N (N+N)) / N := by
  let f := periodicProduct R a b w F
  let g := periodicProduct S a b (fun _ => 1) G
  have hf : Function.Periodic f R := (product_disk hw hF a b).1
  have hg : Function.Periodic g S := (product_disk (Weight.unit S) hG a b).1
  have hey : Function.Periodic (fun n => f n * g n) (R*S) := by
    intro n
    simp only [periodic_enlarge hf (dvd_mul_right R S) n,periodic_enlarge hg (dvd_mul_left S R) n]
  have h₀ := lt_of_lt_of_le (formSize_pos a b) hN
  have he : joint a b (fun j n => F j n * G j n) w (Ico N (N+N)) =
      ∑ n ∈ Ico N (N+N), f n * g n := by
    refine sum_congr rfl fun n hn => ?_
    have hp (j) := (mem_Ioc.mp (lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N) n hn j)).1
    unfold f g
    rw [periodicProduct_eq hR (fun j => (hF j).1) _ hp,
      periodicProduct_eq hS (fun j => (hG j).1) _ hp,prod_mul_distrib,one_mul,mul_assoc]
  rw [he,cycle_Ico hey (Nat.mul_pos hR hS) _ hd,cycle_crt hR hS hc hf hg,
    mul_div_cancel_left₀ _ (by exact_mod_cast h₀.ne')]

theorem capWeight_bound {Q : ℕ} (hQ : 0 < Q) {f : ℕ → ℂ} (hf : Phase f) (J n : ℕ) :
    ‖capWeight Q J f n‖ ≤ 1 := (capWeight_disk hQ hf J 1).2 n

theorem two_factor_change {x y x' y' : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y'‖ ≤ 1) :
    ‖x*y-x'*y'‖ ≤ ‖x-x'‖ + ‖y-y'‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (x*y') _).trans
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hy)
    (mul_le_of_le_one_left (norm_nonneg _) hx)

theorem two_caps_loss {Q P : ℕ} (hQ : 0 < Q) (hP : 0 < P)
    {f g : ℕ → ℂ} (hf : BasedOn Q f) (hg : BasedOn P g) (J N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖capWeight Q J f n * capWeight P J g n - positivePart (fun n => f n*g n) n‖ ≤
      2*(2*(N:ℝ)/2^J) := by
  have hh := add_le_add (hf.loss hQ J N) (hg.loss hP J N)
  rw [← sum_add_distrib] at hh
  rw [two_mul]
  apply le_trans _ hh
  refine sum_le_sum fun n hn => ?_
  have hp := (mem_Ioc.mp hn).1
  simp only [positivePart,ite_eq_right hp.ne']
  exact two_factor_change (capWeight_bound hQ hf.1 J n) (hg.1.1.2.1 n hp)

theorem independent_cost (ha : Forms a b) (hM : 0 < M)
    (hR : 0 < R) (hS : 0 < S) (hc : (M*R).Coprime S)
    (hw : Weight M w) (hF : ∀ j, BasedOn R (F j)) (hG : ∀ j, BasedOn S (G j))
    (J : ℕ) (hN : formSize a b ≤ N) (hd : capPeriod M R J * capPeriod 1 S J ∣ N) :
    ‖blockAverage a b M R J w F * blockAverage a b 1 S J (fun _ => 1) G -
      dyadicAverage a b N w (fun j n => F j n * G j n)‖ ≤ 2*capCost a b J := by
  have ha₀ := (formSize_pos a b).trans_le hN
  have h₀ : (0:ℝ) < N := by positivity
  have he : (capPeriod M R J).Coprime (capPeriod 1 S J) := by
    obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_left.mp hc
    simp only [capPeriod,one_mul]
    exact (hx.mul_left (hy.pow_left _)).pow_right _
  let f := fun j n => capWeight R J (F j) n * capWeight S J (G j) n
  have hfn (j n) (_ : 0 < n) : ‖f j n‖ ≤ 1 := by
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (capWeight_bound hR (hF j).1 J _)).trans
      (capWeight_bound hS (hG j).1 J _)
  rw [blockAverage,blockAverage,independent_sample ha (capPeriod_pos hM hR J)
    (capPeriod_pos one_pos hS J) he (hw.enlarge (dvd_mul_right _ _))
    (fun j => capWeight_disk hR (hF j).1 _ _) (fun j => capWeight_disk hS (hG j).1 _ _)
    hN hd,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ h₀]
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  rw [← Nat.cast_mul,Nat.floor_natCast] at h
  apply (joint_change ha hw h hfn (fun j n hn => by
    rw [positivePart,ite_eq_right hn.ne']
    exact ((hF j).1.mul (hG j).1).1.2.1 _ hn)).trans
  refine (sum_le_sum (fun j _ => two_caps_loss hR hS (hF j) (hG j) J (formSize a b*N))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost,Nat.cast_mul]
  ring

end
end AffineElliott
end

-- AffineElliott.LargeRealization
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ}
  {w : ℕ → ℂ} {s : Fin k → GeneralSite} {X α δ : ℝ}

theorem choose_cap (k C : ℕ) (hC : 0 < C) {L : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ W : ℕ, 0 < W ∧ 1/(W:ℝ) ≤ δ/C/2 ∧ ∀ (X : ℝ), 0 ≤ X → ∀ N : ℕ, (N:ℝ) ≤ C * X →
      k * (L * N / (W:ℝ)) ≤ δ * X := by
  have hc : (0:ℝ) < C := by positivity
  have h₁ : 0 < δ / C / 2 := by positivity
  obtain ⟨W,hw⟩ := exists_nat_gt (max (1/(δ/C/2)) (k*L*C/δ))
  have hw' := (le_max_left _ _).trans_lt hw
  have hp : 0 < (W:ℝ) := lt_trans (by positivity) hw'
  refine ⟨W,Nat.cast_pos.mp hp,?_,fun X hx N hn => ?_⟩
  · rw [div_le_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ h₁).mp hw' |>.le
  have h₂ := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hw)
  rw [← mul_div_assoc,div_le_iff₀ hp]
  calc
    _ ≤ k * (L * (C * X)) := by gcongr
    _ = k * L * C * X := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₂.le hx).trans_eq (by ring)

theorem joint_deficit (ha : Forms a b) (hα : 0 < α) (hW : 0 < W)
    (hδ : 0 < δ) (he : 1/(W:ℝ) ≤ δ/formSize a b/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    (∀ j, (s j).admissible X α) → ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖joint a b (fun j => (s j).value) w I‖ → ∀ j, deficit (s j).f (s j).cutoff ≤ C := by
  have hc : 0 < (formSize a b:ℝ) := Nat.cast_pos.mpr (formSize_pos _ _)
  obtain ⟨C,hC,h⟩ := deficit_prefix (by positivity) hW he
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (formSize a b:ℝ),
    (tendsto_exp_atTop.comp (log_power_grows hα)).eventually_ge_atTop W]
    with X hd hx hu s hs w hw I hi hl j
  obtain ⟨hn,hn'⟩ := form_scale_floor ha hx
  apply hd _ hn _ (le_trans hu (hs j).1) (hs j).2 _ _ (s j).mult (s j).bounded
  apply le_trans _ (hl.trans (joint_single_bound ha hw (lin_in_scale ha hx hi) s j))
  exact (mul_le_mul_of_nonneg_left hn' (div_pos hδ hc).le).trans_eq (by field_simp)

theorem large_realization (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ W : ℕ, 0 < W ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    (∀ j, (s j).admissible X α) → ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖joint a b (fun j => (s j).value) w I‖ →
    ∃ r : PhaseInstance a b (M * smallPeriod W) α (δ/2) X, ∀ j,
      (r.site j).cutoff = (s j).cutoff ∧ distSq (r.site j).f (s j).f (s j).cutoff ≤ C := by
  obtain ⟨W,hW,he,hb⟩ := choose_cap k _ (formSize_pos a b) (by norm_num : (0:ℝ) < 4) (half_pos hδ)
  have h₁ := he.trans (by gcongr; linarith : δ/2/formSize a b/2 ≤ δ/formSize a b/2)
  obtain ⟨C,hC,h⟩ := joint_deficit (M:=M) ha hα hW hδ h₁
  refine ⟨W,hW,2*C+lowLoss W,add_nonneg (by positivity) (lowLoss_nonneg W),?_⟩
  filter_upwards [h,eventually_ge_atTop (formSize a b:ℝ),
    (tendsto_exp_atTop.comp (log_power_grows hα)).eventually_ge_atTop W]
    with X hd hx hu s hs w hw I hi hl
  let F (j : Fin k) (σ : PrimeSigns X) := ((s j).realize W σ).value
  let v := enlargedWeight a b M W w s
  let N := ⌊formSize a b * X⌋₊
  let A (σ : Fin k → PrimeSigns X) := joint a b (fun j => F j (σ j)) v I
  have hg := joint_to_avg (G:=fun j => (s j).value) (F:=F) (W:=W)
    ha hw hM (lin_in_scale ha hx hi) s (fun j n _ => (s j).bound n)
      (fun j σ n _ => ((s j).realize W σ).bound n)
      (fun j => (s j).total_error hW (hu.trans (hs j).1) (hs j).2 N)
  have hh := hg.trans (hb X ((Nat.cast_nonneg _).trans hx) N (form_scale_floor ha hx).2)
  obtain ⟨σ,hσ⟩ := finiteAvg_large A
  have h₂ : δ/2*X ≤ ‖A σ‖ := by
    apply le_trans _ hσ
    linarith only [hl,hh,norm_sub_norm_le (joint a b (fun j => (s j).value) w I) (finiteAvg A)]
  refine ⟨⟨fun j => (s j).realize W (σ j),hs,I,hi,v,enlarged_disk hw a b W s,h₂⟩,
    fun j => ⟨rfl,?_⟩⟩
  exact (signed_close (s j).mult (hs j).2 W (σ j)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hd s hs w hw I hi hl j) (by norm_num)) le_rfl)

end
end AffineElliott
end

-- AffineElliott.FastParity
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {α : ℝ}

def trivialFit : Candidate := ⟨1,one_pos,1,DirichletCharacter.isPrimitive_one_level_one,0⟩

theorem trivial_height : trivialFit.H = fun _ => 1 := by
  funext n
  change fullTwist (1:DirichletCharacter ℂ 1) 0 n = 1
  have he : ∀ d : ZMod 1, (1 : DirichletCharacter ℂ 1) d = 1 := fun d => by
    rw [Subsingleton.elim (d:ZMod 1) 1,map_one]
  simp [fullTwist,arch,extendedChar,fromPrimes,Finsupp.prod,he]

theorem trivial_fits {s : PhaseSite} (hf : s.f = parityPhase false)
    {x : ℝ} (hl : 1 ≤ log x) (hx : 0 < x) (α : ℝ) : trivialFit.fits s x 1 (fitCost α) := by
  rw [Candidate.fits]
  refine ⟨by simpa [trivialFit],by simpa [trivialFit] using hx.le,?_⟩
  rw [hf]
  change distSq _ (twist (1:DirichletCharacter ℂ 1) 0) _ ≤ _
  rw [level_one_distance]
  have hd : distSq (parityPhase false) (arch 0) s.cutoff = 0 := by
    simp [parityPhase,distSq,arch]
  rw [hd]
  exact mul_nonneg (sq_nonneg _) (log_nonneg hl)

theorem trivial_predict {s : PhaseSite} (hf : s.f = parityPhase false) (X z : ℝ) :
    s.approx X z trivialFit.H = s.predict false X := by
  rw [trivial_height]
  have hm : s.middle z (fun _ => 1) = observe s.cutoff s.B := by
    funext n
    simp [PhaseSite.middle,middlePart,ratio,observe,hf,parityPhase]
  funext n
  rw [PhaseSite.approx,PhaseSite.amplitude,hm]
  by_cases hn : n = 0 <;> simp [PhaseSite.model,ratio,lowPart,hf,parityPhase,
    PhaseSite.predict,PhaseSite.parityMean,positivePart,hn]

theorem fast_unsigned (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase false) :
    PrefixMoments X (fun i => (s i).noise false (X i)) := by
  have he := subtraction_control hGRH (c:=fun _ => trivialFit) hX hα hu le_rfl hs (by
    filter_upwards [hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hx hl
    exact trivial_fits (hf i) hl hx α)
  have ht : ArrayControl X (fun i => (s i).remainder trivialFit (X i) α) :=
    ⟨hX,⟨α/3,by positivity,he.1⟩,⟨subtractRate α,(subtraction_parameters hα hu).1,he.2⟩⟩
  have hh := ArrayLimit.initialSum (s:=fun i => (s i).remainder trivialFit (X i) α) (X:=X)
    (tendsto_arrays ht) hGRH
  change PrefixMoments X (fun i => (s i).residual (X i) (splitScale (X i) α) trivialFit.H) at hh
  have he' (i : ℕ) : (s i).residual (X i) (splitScale (X i) α) trivialFit.H =
      (s i).noise false (X i) := by
    funext n
    rw [PhaseSite.residual,trivial_predict (hf i),PhaseSite.noise]
  simpa only [he'] using hh

theorem PrefixMoments.half {f : ℕ → ℕ → ℂ} (h : PrefixMoments X f) :
    PrefixMoments X (fun i n => f i n / 2) := by
  intro J hJ C P hP a ha t ht
  apply ((h J hJ C P hP a ha t ht).scale (2⁻¹ ^ J.card)).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : ∀ j : ℕ, (if j ∈ C then conj (f i (n+j) / 2) else f i (n+j) / 2) =
      (2:ℂ)⁻¹ * (if j ∈ C then conj (f i (n+j)) else f i (n+j)) := by
    intro j
    split <;> simp [div_eq_inv_mul,map_ofNat]
  simp only [mixedTerm,he,prod_mul_distrib,prod_const]

theorem prefix_zero (hX : Tendsto X atTop atTop) :
    PrefixMoments X (fun _ _ => 0) := by
  intro J hJ C P hP a ha t ht
  simpa [mixedTerm,hJ.card_pos.ne'] using (negligible_zero (E:=ℂ) hX)

theorem fast_signed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase true) :
    PrefixMoments X (fun i => (s i).noise true (X i)) := by
  have hm : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop,
      ¬ HasFit (s i).f (X i) (s i).cutoff A (α/4) := by
    intro A hA
    have hA' := zero_le_one.trans hA
    filter_upwards [hs,hX.eventually (liouville_distance hGRH hA' hα (half_pos hα)),
      (tendsto_log_atTop.comp hX).eventually_gt_atTop 1,hX.eventually_gt_atTop 1] with i hi hh hl hx
    rintro ⟨q,hq,hb,χ,_,t,ht,hd⟩
    let _ : NeZero q := ⟨hq.ne'⟩
    have hb' := hb.trans (rpow_le_rpow (log_nonneg hx.le)
      ((log_le_sub_one_of_pos (zero_lt_one.trans hx)).trans (sub_le_self _ zero_le_one)) hA')
    have hu := hh _ hi.1 hi.2 q hb' χ t ht
    rw [hf] at hd
    change distSq liou (twist χ t) _ ≤ _ at hd
    linarith [mul_pos hα (log_pos (show 1 < log (X i) from hl))]
  have ha := ArrayLimit.initialSum (s:=fun i => (s i).signal) (X:=X)
    (tendsto_arrays (no_fit_array hX hα (by positivity : 0 < α/4) hs hm)) hGRH
  have he (i : ℕ) : (s i).noise true (X i) = fun n => (s i).value n / 2 := by
    funext n
    simp [PhaseSite.noise,PhaseSite.predict,PhaseSite.parityMean,positivePart]
  simp_rw [he]
  exact ha.half

theorem fast_noise (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase e) :
    PrefixMoments X (fun i => (s i).noise e (X i)) := by
  cases e
  · exact fast_unsigned hGRH hX hα hu hs hf
  exact fast_signed hGRH hX hα hs hf

end
end AffineElliott
end

-- AffineElliott.ResidueApprox
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k D M Q N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {q : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {F : Fin k → ℕ → ℂ} {w : ℕ → ℂ}
  {z r ε : ℝ} {c : ℂ}

def ResidueMean (a : Fin k → ℕ) (b : Fin k → ℤ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) (c : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, 0 < P ∧ ∀ N : ℕ, formSize a b ≤ N → P ∣ N →
    ‖c - dyadicAverage a b N w F‖ ≤ ε

theorem stable_finiteMean_residue (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) : ResidueMean a b w F (finiteMean a b M Q w F) := by
  intro ε he
  obtain ⟨J,hJ⟩ := (capCost_small a b (half_pos he)).exists
  refine ⟨_,capPeriod_pos hM hQ J,fun N hN hd => ?_⟩
  have h := stable_finiteMean_error ha hM hQ hw hF J
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h (stable_block_sample ha hM hQ hw hF J hN hd)).trans (by linarith))

theorem finiteMean_residue (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) : ResidueMean a b w F (finiteMean a b M Q w F) :=
  stable_finiteMean_residue ha hM hQ hw (fun i => (hF i).stableAt)

theorem cutMean_sample (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ i, 0 < q i) (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ)
    (D : ℕ) (hn : formSize a b ≤ N) (hd : ∀ d ∈ cutBox k D, cutPeriod M q d ∣ N) :
    joint a b (fun i => charCut (χ i) D (F i)) w (Ico N (N+N)) =
      cutMean a b M w χ F D * (N:ℂ) := by
  have hl := lin_in_scale ha (Nat.cast_le.mpr hn) (natural_scale N)
  have h := cut_expand hM hq w (fun _ => 1) χ F D
    (fun n h i => (mem_Ioc.mp (hl n h i)).1)
  simp only [mul_one] at h
  rw [h,cutMean,sum_mul]
  refine sum_congr rfl fun d h => ?_
  rw [cycle_Ico (cutTest_weight a b hw χ h).1 (cutPeriod_pos hM hq h) N (hd d h)]
  ring

theorem residue_cut (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ i, 0 < q i) (hf : ∀ i, MatchesAbove (χ i) (F i) z)
    (hr : 0 ≤ r) (ht : r*k * log z ≤ 1/4) (hz : 0 ≤ z) (hD : 0 < D)
    (hc : ResidueMean a b w F c) :
    ‖c - cutMean a b M w χ F D‖ ≤ cutCost a b z r D := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨P,hP,h⟩ := hc ε he
  let H := ∏ d ∈ cutBox k D, cutPeriod M q d
  let N := P*H*formSize a b
  have hp : 0 < H := prod_pos fun d hd => cutPeriod_pos hM hq hd
  have hn : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (Nat.mul_pos hP hp)
  have hn₀ := (formSize_pos a b).trans_le hn
  have hd (d) (e : d ∈ cutBox k D) : cutPeriod M q d ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_prod_of_mem _ e) _) _
  have hu := cut_joint ha (Nat.cast_le.mpr hn) (natural_scale N) hw.2 hf hr ht hz hD
  rw [cutMean_sample ha hM hw hq χ F D hn hd] at hu
  apply (norm_sub_le_norm_sub_add_norm_sub _ (dyadicAverage a b N w F) _).trans
  rw [add_comm]
  apply add_le_add _ (h N hn (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  rw [dyadicAverage,div_sub' (Nat.cast_ne_zero.mpr hn₀.ne'),mul_comm (N:ℂ),norm_div,Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr hn₀)]
  exact hu

end
end AffineElliott
end

-- AffineElliott.ShortTransfer
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {q : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {F : Fin k → ℕ → ℂ} {w v : ℕ → ℂ}
  {X A α η z r ε : ℝ} {c J : ℂ} {I : Finset ℕ}

theorem short_cut (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hx : (formSize a b:ℝ) ≤ X) (hi : InScale X I)
    (hq : ∀ i, 0 < q i) (χ : (i : Fin k) → DirichletCharacter ℂ (q i))
    (hf : ∀ i, MultiplicativeDisk (F i))
    (hm : (D:ℝ)^(2*k) ≤ X^η) (hp : ∀ d ∈ cutBox k D, (cutPeriod M q d:ℝ) ≤ X^η)
    (ht : ShortTest X η v I J) :
    ‖joint a b (fun i => charCut (χ i) D (F i)) (fun n => w n * v n) I -
      cutMean a b M w χ F D * J‖ ≤ X / X^η := by
  have hx₀ := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hx
  have hl := lin_in_scale ha hx hi
  rw [cut_expand hM hq w v χ F D (fun n h i => (mem_Ioc.mp (hl n h i)).1),
    cutMean,sum_mul,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ cutBox k D, ‖cutCoefficient χ F d‖ * (X / (X^η)^2) := by
      refine sum_le_sum fun d hd => ?_
      rw [mul_assoc,← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (ht _ (cutPeriod_pos hM hq hd) (hp d hd) _ (cutTest_weight a b hw χ hd)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right ((cut_mass χ hf D).trans hm) (by positivity)).trans_eq
        (by field_simp)

theorem short_transfer (ha : Forms a b) (hM : 0 < M) (hu : α ≤ 1)
    (A : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (w v : ℕ → ℂ), Weight M w → (∀ n, ‖v n‖ ≤ 1) →
      ∀ (I : Finset ℕ), InScale X I → ∀ J : ℂ, ‖J‖ ≤ 2*X → ShortTest X η v I J →
      ∀ q : Fin k → ℕ, (∀ i, 0 < q i) → (∀ i, (q i:ℝ) ≤ (log X)^A) →
      ∀ (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ),
        (∀ i, MatchesAbove (χ i) (F i) (splitScale X α)) →
        ∀ c : ℂ, ResidueMean a b w F c →
        ‖joint a b (fun i => positivePart (F i)) (fun n => w n * v n) I - c * J‖ ≤ ε * X := by
  have he : 0 < ε/4 := by positivity
  filter_upwards [cut_scales a b ha.1 hu he,period_budget k M A hη,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (ε/4)⁻¹,eventually_ge_atTop (formSize a b:ℝ)]
      with X hh hP hX hx
  intro w v hw hv I hi J hJ ht q hq hq' χ F hF c hc
  have hx₀ := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hx
  obtain ⟨hD,hr,hθ,he'⟩ := hh
  have hz : 0 ≤ splitScale X α := (exp_pos _).le
  have h₁ := cut_joint ha hx hi
    (v:=fun n => w n * v n) (fun n => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans (hv n)) hF hr hθ hz hD
  have h₂ := short_cut ha hM hw hx hi hq χ (fun i => (hF i).1) hP.1 (hP.2 q hq') ht
  have h₃ := (residue_cut ha hM hw hq hF hr hθ hz hD hc).trans he'
  have h₄ : ‖cutMean a b M w χ F (divCutoff X) * J - c * J‖ ≤ ε/4 * (2*X) := by
    rw [← sub_mul,norm_mul,norm_sub_rev]
    exact mul_le_mul h₃ hJ (norm_nonneg _) he.le
  have h₅ : X / X^η ≤ X * (ε/4) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_le_comm₀ (by positivity) he |>.mpr hX) hx₀.le
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h₁.trans (mul_le_mul_of_nonneg_right he' hx₀.le))
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₂.trans h₅) h₄)))
  exact h.trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.OneSlow
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α : ℝ}
    {s : ℕ → Fin k → PhaseSite} {e : Fin k → Bool} {j : Fin k}

def keepOne (j : Fin k) (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ) (l : Fin k) :=
  if l = j then (s l).value else (s l).predict (e l) x

theorem replace_fast (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ l, l ≠ j → ∀ᶠ i in atTop, (s i l).admissible (X i) α)
    (hy : Tendsto (fun i => (s i j).cutoff) atTop atTop)
    (hf : ∀ l i, (s i l).f = parityPhase (e l)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i) -
      joint a b (keepOne j (s i) e (X i)) (w i) (I i)) := by
  have hd (l : Fin k) : FixedDilations (fun i => (s i l).value) (fun i => (s i l).f) := by
    by_cases h : l = j
    · subst l
      exact value_fixed (s:=fun i => s i j) hy
    exact PhaseSite.fixed (s:=fun i => s i l) hX hα (hs l h)
  apply negligible_of_tendsto hX
  refine replace_sites ha hM hX hI hw (F:=fun i l => (s i l).value)
    (G:=fun i => keepOne j (s i) e (X i)) (ω:=fun i l => (s i l).f)
    (fun i l => (s i l).bound) ?_ hd ?_ ?_
  · intro i l n
    unfold keepOne
    split
    · exact (s i l).bound _
    exact (s i l).predict_bound _ _ _
  · intro l
    by_cases h : l = j
    · simpa only [keepOne,ite_eq_left h] using hd l
    simp only [keepOne,ite_eq_right h]
    exact predict_fixed (s:=fun i => s i l) (hf l)
  intro l
  by_cases h : l = j
  · simpa only [keepOne,ite_eq_left h,sub_self,zero_div] using prefix_zero hX
  simp only [keepOne,ite_eq_right h]
  exact fast_noise hGRH (s:=fun i => s i l) hX hα hu (hs l h) (hf l)

theorem keep_sum (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ) (j : Fin k)
    (w : ℕ → ℂ) {I : Finset ℕ} (hp : ∀ l, ∀ n ∈ I, 0 < lin (a l) (b l) n) :
    joint a b (keepOne j s e x) w I - (∑ n ∈ I, w n) * (∏ l, (s l).parityMean (e l) x) =
      2 * (∏ l ∈ univ.erase j, (s l).parityMean (e l) x) *
        ∑ n ∈ I, w n * (s j).noise (e j) x (lin (a j) (b j) n) := by
  rw [joint,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have h : ∏ l ∈ univ.erase j, keepOne j s e x l (lin (a l) (b l) n) =
      ∏ l ∈ univ.erase j, (s l).parityMean (e l) x := by
    exact prod_congr rfl fun l hl => by rw [keepOne,ite_eq_right (mem_erase.mp hl).1,
      PhaseSite.predict,positivePart,ite_eq_right (hp l n hn).ne']
  rw [← prod_erase_mul _ _ (mem_univ j),h,
    ← prod_erase_mul univ (fun l => (s l).parityMean (e l) x) (mem_univ j),
    keepOne,ite_eq_left rfl,PhaseSite.noise,PhaseSite.predict,positivePart,
    ite_eq_right (hp j n hn).ne']
  ring

theorem parity_mean_product (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ)
    (J : Finset (Fin k)) : ‖∏ l ∈ J, (s l).parityMean (e l) x‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => PhaseSite.parity_bound _ _ _

theorem one_slow (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ l, l ≠ j → ∀ᶠ i in atTop, (s i l).admissible (X i) α)
    (hy : Tendsto (fun i => (s i j).cutoff) atTop atTop)
    (hy' : ∀ᶠ i in atTop, (s i j).cutoff ≤ X i)
    (hf : ∀ l i, (s i l).f = parityPhase (e l)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (s i l).parityMean (e l) (X i))) := by
  have h₁ := replace_fast hGRH ha hM hX hI hw hα hu hs hy hf
  have h₂ := slow_classes hGRH (s:=fun i => s i j) hX hy hy' (hf j)
  have h₃ := h₂.affine hX (fun i => (s i j).noise_bound _ _) (ha.2.1 j) (b j) hM hw hI
  have h₄ := h₃.mul_bound (G:=fun i => 2 * ∏ l ∈ univ.erase j, (s i l).parityMean (e l) (X i))
    (K:=2) (Eventually.of_forall fun i => by
      rw [norm_mul,Complex.norm_ofNat]
      exact mul_le_of_le_one_right (by norm_num) (parity_mean_product _ _ _ _))
  have hp : ∀ᶠ i in atTop, ∀ l, ∀ n ∈ I i, 0 < lin (a l) (b l) n :=
    eventually_all.mpr fun l => scale_positive hX hI (ha.2.1 l) (b l)
  apply (negligible_add h₁ h₄).congr
  filter_upwards [hp] with i hi
  rw [← keep_sum _ _ _ _ _ hi,sub_add_sub_cancel]

end
end AffineElliott
end
