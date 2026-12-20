import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterEuler
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionScaleDichotomy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Mathlib.Analysis.Fourier.ZMod
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseIntervalBudget.lean
Apache License 2.0.
-/

namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace JointDickman
open Problem337


theorem logarithmic_interval_budget_eventually (r : ℕ) (α C : ℝ)
    (hα : 0 < α) (hαsmall : α < (1 : ℝ) / 5) (hC : 0 ≤ C) :
    ∀ᶠ (U : ℝ) in atTop, ∀ (L R : ℤ), U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ∀ f : ℝ → ℝ,
      (∀ hs : List ℤ, hs.length = r →
        (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ α) : ℤ)) →
        ‖∑ n ∈ Finset.Icc L (R - hs.sum),
          differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ))) f n)‖ ≤
          C * U ^ ((4 : ℝ) / 5)) →
      ‖∑ n ∈ Finset.Icc L R, differencingPhase (f n)‖ ≤
        36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    logarithmic_differencing_budget_eventually r α C hα hαsmall hC] with U hU hbudget
  intro L R hUL hRU f hterminal
  let N : ℕ := Nat.ceil (2 * U)
  have hUN : U ≤ (N : ℝ) := by
    have hceil : 2 * U ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  have hNU : (N : ℝ) ≤ 3 * U := by
    have hceil : (N : ℝ) < 2 * U + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast hU.trans hUL
  have hR : R ≤ (N : ℤ) := by
    have hceil : 2 * U ≤ (N : ℝ) := Nat.le_ceil _
    exact_mod_cast hRU.trans hceil
  have hsupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → intervalPhase f L R n = 0 := by
    intro n hn
    have hout : ¬ (L ≤ n ∧ n ≤ R) := by
      simp only [Finset.mem_Icc] at hn
      omega
    simp [intervalPhase, hout]
  have hnrm : ∀ n : ℤ, ‖intervalPhase f L R n‖ ≤ 1 := by
    intro n
    unfold intervalPhase
    split_ifs <;> simp
  have hb := hbudget N hUN hNU (intervalPhase f L R) hsupp hnrm (by
    intro hs hlen hsteps
    have hnonneg : ∀ h ∈ hs, 0 ≤ h := fun h hh => (hsteps h hh).1.le
    rw [iteratedCorrelation_intervalPhase hs f L R hnonneg]
    have hsum : 0 ≤ hs.sum := List.sum_nonneg hnonneg
    rw [intervalPhase_sum _ L (R - hs.sum) 1 N hL (by omega)]
    exact hterminal hs hlen hsteps)
  rwa [intervalPhase_sum f L R 1 N hL hR] at hb

end JointDickman

end

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseTerminal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Problem337

lemma logarithmic_terminal_scale_eq (hs : List ℝ) {k : ℕ}
    (hlen : hs.length+1=k) {U : ℝ} (hU : 0 < U) (Z : ℝ) :
    hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2) =
      ((k.factorial:ℝ)/(4:ℝ)^(k+1))*(|Z| *U^(-((k:ℝ)+1))*hs.prod) := by
  have hpow : U^(-((k:ℝ)+1)) = (U^(k+1))⁻¹ := by
    rw [Real.rpow_neg hU.le]
    congr 1
    norm_cast
  rw [hlen,show hs.length+2=k+1 by omega,mul_pow,hpow]
  ring


theorem logarithmic_terminal_range_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a U Z x : ℝ) (N : ℕ) (hs : List ℝ),
      2 ≤ U → hs.length+1=k →
      (∀ h ∈ hs, 1 ≤ h ∧ h ≤ U^(1/(10*(k:ℝ)))) →
      U^(-(3:ℝ)/2) ≤ |Z| *U^(-((k:ℝ)+1)) →
      |Z| *U^(-((k:ℝ)+1)) ≤ U^(-(1:ℝ)/2) →
      U ≤ x → x+(N:ℝ)+hs.sum ≤ 4*U → (N:ℝ) ≤ 3*U →
      ‖∑ j ∈ Finset.range N, ExponentialSum.phase
        (forwardDifference hs (fun y => a*y+Z*Real.log y) ((j:ℝ)+x))‖ ≤
        C*U^((4:ℝ)/5) := by
  let c : ℝ := (k.factorial:ℝ)/(4:ℝ)^(k+1)
  let A : ℝ := (4:ℝ)^(k+1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨(6*A+15)*(3*(c^((1:ℝ)/2)+c^(-(1:ℝ)/2)+1)),by positivity,?_⟩
  intro a U Z x N hs hU hlen hhs hlo hhi hx hend hN
  have hU0 : 0 < U := by linarith
  have hpos : ∀ h ∈ hs, 0 < h := fun h hh => by linarith [(hhs h hh).1]
  have hZ : Z ≠ 0 := by
    intro h
    rw [h,abs_zero,zero_mul] at hlo
    exact (not_le_of_gt (Real.rpow_pos_of_pos hU0 _)) hlo
  have hraw := logarithmic_difference_sum_bound hs hpos a Z U x N hZ hU0 hx hend
  dsimp only at hraw
  rw [logarithmic_terminal_scale_eq hs hlen hU0 Z,
    show hs.length+2=k+1 by omega] at hraw
  obtain ⟨hlow,hhigh⟩ := logarithmic_phase_shift_scale (by linarith : 1<U) hk
    hlo hhi hs (by omega) hhs
  have hb := logarithmic_terminal_sqrt_budget (by linarith : 1≤U) hc hN
    (mul_le_mul_of_nonneg_left hlow hc.le)
    (mul_le_mul_of_nonneg_left hhigh hc.le)
  apply hraw.trans
  change (6*A+15)*_ ≤ _
  calc
    _ ≤ (6*A+15)*(3*(c^((1:ℝ)/2)+c^(-(1:ℝ)/2)+1)*U^((4:ℝ)/5)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem logarithmic_terminal_interval_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a U Z : ℝ) (L R : ℤ) (hs : List ℤ),
      2 ≤ U → hs.length = k - 1 →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℤ)) →
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
      U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => a*y+Z*Real.log y) n)‖ ≤ C * U ^ ((4 : ℝ) / 5) := by
  obtain ⟨C, hC, hbound⟩ := logarithmic_terminal_range_bound k hk
  refine ⟨C, hC, ?_⟩
  intro a U Z L R hs hU hlen hhs hlo hhi hL hR
  have hU0 : 0 < U := by linarith
  have hsum : 0 ≤ hs.sum := List.sum_nonneg (fun h hh => (hhs h hh).1.le)
  by_cases hempty : R - hs.sum < L
  · rw [Finset.Icc_eq_empty (not_le_of_gt hempty), Finset.sum_empty, norm_zero]
    positivity
  have hne : L ≤ R - hs.sum := by omega
  let N := (R - hs.sum + 1 - L).toNat
  have hNi : (N : ℤ) = R - hs.sum + 1 - L := Int.toNat_of_nonneg (by omega)
  have hNr := congrArg (fun n : ℤ => (n : ℝ)) hNi
  push_cast at hNr
  have hsumR : ((hs.map (fun h : ℤ => (h : ℝ))).sum) = (hs.sum : ℝ) := by
    simp
  have hspos : (0 : ℝ) ≤ (hs.sum : ℝ) := by exact_mod_cast hsum
  have hh := hbound a U Z L N (hs.map (fun h : ℤ => (h : ℝ))) hU
    (by simp only [List.length_map, hlen]; omega)
    (by
      intro h hh
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
      constructor
      · exact_mod_cast (show (1 : ℤ) ≤ j by have := (hhs j hj).1; omega)
      · have hh : (j : ℝ) < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℝ) := by
          exact_mod_cast (hhs j hj).2
        exact hh.le.trans (Nat.floor_le (Real.rpow_nonneg hU0.le _)))
    hlo hhi hL
    (by rw [hsumR]; linarith)
    (by linarith)
  have heq : (∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => a*y+Z*Real.log y) n)) =
      ∑ j ∈ Finset.range N,
        ExponentialSum.phase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => a*y+Z*Real.log y) ((j : ℝ) + L)) := by
    rw [Int.Icc_eq_finset_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
      addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast]
    rw [add_comm]
    rfl
  rwa [heq]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseUniform.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Problem337
open scoped Topology


theorem logarithmic_phase_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (a Z : ℝ) (L R : ℤ),
        U^(1/2:ℝ) ≤ |Z| → |Z| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R, differencingPhase (a*n+Z*Real.log n)‖ ≤
          A*U^(1-δ) := by
  let F : ℕ → ℝ → (ℝ × ℝ × ℤ × ℤ) → ℝ := fun _ _ z =>
    ‖∑ n ∈ Finset.Icc z.2.2.1 z.2.2.2,
      differencingPhase (z.1*n+z.2.1*Real.log n)‖
  let P : ℕ → ℝ → (ℝ × ℝ × ℤ × ℤ) → Prop := fun k U z =>
    U^(-(3:ℝ)/2) ≤ |z.2.1| *U^(-((k:ℝ)+1)) ∧
    |z.2.1| *U^(-((k:ℝ)+1)) ≤ U^(-(1:ℝ)/2) ∧
    U ≤ (z.2.2.1:ℝ) ∧ (z.2.2.2:ℝ) ≤ 2*U
  have horders : ∀ k ∈ Finset.Icc 1 (Nat.ceil B+1),
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ T : ℝ,
        ∀ U : ℝ, T ≤ U → ∀ z : ℝ × ℝ × ℤ × ℤ,
          P k U z → F k U z ≤ A*U^(1-δ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
    have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
    let α : ℝ := 1/(10*(k:ℝ))
    have hα : 0 < α := by dsimp [α]; positivity
    have hαsmall : α < (1:ℝ)/5 := by
      dsimp [α]
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<10*k)).mpr
      nlinarith
    obtain ⟨C,hC,hterminal⟩ := logarithmic_terminal_interval_bound k hk1
    have hb := logarithmic_interval_budget_eventually (k-1) α C hα hαsmall hC
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℝ)).and hb)
    refine ⟨36,α/(2:ℝ)^(k-1),by norm_num,by positivity,T,?_⟩
    intro U hU z hz
    obtain ⟨hU2,hbudget⟩ := hT U hU
    apply hbudget z.2.2.1 z.2.2.2 hz.2.2.1 hz.2.2.2
      (fun y => z.1*y+z.2.1*Real.log y)
    intro hs hlen hsteps
    exact hterminal z.1 U z.2.1 z.2.2.1 z.2.2.2 hs hU2 hlen hsteps
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  obtain ⟨A,δ,hA,hδ,T,_,hbound⟩ :=
    finite_uniform_rpow_saving (Finset.Icc 1 (Nat.ceil B+1)) F P 1 horders
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (1:ℝ)] with U hU hU1
  intro a Z L R hlo hhi hL hR
  obtain ⟨k,hk,hkB,hkl,hku⟩ := logarithmic_phase_order hU1 hB hlo hhi
  exact hbound k (Finset.mem_Icc.mpr ⟨hk,hkB⟩) U hU (a,Z,L,R) ⟨hkl,hku,hL,hR⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterFourierExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Complex Problem337

noncomputable def characterFourierCoefficient {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (k : ZMod q) : ℂ :=
  (q:ℂ)⁻¹ * ZMod.dft (fun n => χ n) k

lemma characterFourierCoefficient_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (k : ZMod q) :
    ‖characterFourierCoefficient χ k‖ ≤ 1 := by
  have hsum : ‖ZMod.dft (fun n => χ n) k‖ ≤ (q:ℝ) := by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ n : ZMod q, ‖ZMod.stdAddChar (-(n*k)) • χ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n : ZMod q, (1:ℝ) := by
        apply sum_le_sum
        intro n _
        simpa [smul_eq_mul,norm_mul,ZMod.stdAddChar_apply] using χ.norm_le_one n
      _ = q := by simp
  rw [characterFourierCoefficient,norm_mul,norm_inv,Complex.norm_natCast]
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)).trans_eq
    (inv_mul_cancel₀ hq.ne')

lemma character_fourier_expansion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    χ n = ∑ k : ZMod q, characterFourierCoefficient χ k * ZMod.stdAddChar (k*n) := by
  have h := congrFun ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (fun n => χ n)) n
  rw [ZMod.invDFT_apply] at h
  rw [←h,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [characterFourierCoefficient,smul_eq_mul]
  ring

lemma stdAddChar_mul_int_as_phase {q : ℕ} [NeZero q] (k : ZMod q) (n : ℤ) :
    ZMod.stdAddChar (k*(n:ZMod q)) =
      differencingPhase ((k.val:ℝ)/q*(n:ℝ)) := by
  conv_lhs => rw [←ZMod.natCast_zmod_val k]
  have he : (k.val:ZMod q)*(n:ZMod q) = ((k.val:ℤ)*n:ℤ) := by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold differencingPhase
  congr 1
  push_cast
  ring

lemma differencingPhase_add (x y : ℝ) :
    differencingPhase (x+y) = differencingPhase x*differencingPhase y :=
  additivePhase_add x y

lemma character_log_sum_fourier {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset ℤ) (Z : ℝ) :
    (∑ n ∈ S, χ (n:ZMod q)*differencingPhase (Z*Real.log (n:ℝ))) =
      ∑ k : ZMod q, characterFourierCoefficient χ k *
        ∑ n ∈ S, differencingPhase ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ)) := by
  conv_lhs => arg 2; ext n; rw [character_fourier_expansion χ (n:ZMod q),sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [stdAddChar_mul_int_as_phase,differencingPhase_add,mul_assoc]

lemma character_log_sum_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset ℤ) (Z K : ℝ) (_hK : 0 ≤ K)
    (hbound : ∀ a : ℝ, ‖∑ n ∈ S,
      differencingPhase (a*(n:ℝ)+Z*Real.log (n:ℝ))‖ ≤ K) :
    ‖∑ n ∈ S, χ (n:ZMod q)*differencingPhase (Z*Real.log (n:ℝ))‖ ≤ (q:ℝ)*K := by
  rw [character_log_sum_fourier]
  calc
    _ ≤ ∑ k : ZMod q, ‖characterFourierCoefficient χ k *
        ∑ n ∈ S, differencingPhase ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ZMod q, K := by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact (mul_le_mul (characterFourierCoefficient_norm_le χ k)
        (hbound _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = (q:ℝ)*K := by simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterLogPhase.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Problem337
open scoped Topology

lemma imaginary_power_as_log_phase (t : ℝ) {n : ℤ} (hn : 0 < n) :
    (n:ℂ)^(-((t:ℂ)*I)) =
      differencingPhase ((-t/(2*Real.pi))*Real.log (n:ℝ)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←Complex.ofReal_log hn0.le]
  unfold differencingPhase
  congr 1
  push_cast
  field_simp


theorem character_log_phase_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (t : ℝ) (L R : ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hbound⟩ := logarithmic_phase_uniform B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro q _ χ t L R hlo hhi hL hR
  have he : (∑ n ∈ Finset.Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Finset.Icc L R, χ (n:ZMod q)*
        differencingPhase ((-t/(2*Real.pi))*Real.log (n:ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hLn : (L:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < n := hU.trans_le (hL.trans hLn)
    rw [imaginary_power_as_log_phase t (by exact_mod_cast hn0)]
  rw [he]
  have hh := character_log_sum_bound χ (Finset.Icc L R) (-t/(2*Real.pi))
    (A*U^(1-δ)) (by positivity) (fun a => hbound a (-t/(2*Real.pi)) L R
      (by simpa only [neg_div,abs_neg] using hlo)
      (by simpa only [neg_div,abs_neg] using hhi) hL hR)
  simpa only [mul_assoc] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterDyadicSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Finset
open scoped Topology

lemma character_cpow_split {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) {n : ℤ} (hn : 0 < n) :
    χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) =
      (((n:ℝ)^(-σ):ℝ):ℂ)*(χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -((σ:ℂ)+(t:ℂ)*I) = ((-σ:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring]
  rw [cpow_add _ _ (by exact_mod_cast (ne_of_gt hn))]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp, ←ofReal_cpow hnR.le]
  ring

lemma rpow_weight_dyadic_bound {U L σ δ D : ℝ}
    (hU : 1 ≤ U) (hUL : U ≤ L) (hσ : 1 ≤ σ) (hD : 0 ≤ D) :
    D*U^(1-δ)*L^(-σ) ≤ D*U^(-δ) := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (hU.trans hUL)
  have hw : L^(-σ) ≤ U^(-1:ℝ) := by
    exact (Real.rpow_le_rpow_of_exponent_le (hU.trans hUL) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hU) hUL (by norm_num))
  calc
    _ ≤ D*U^(1-δ)*U^(-1:ℝ) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = D*U^(-δ) := by rw [mul_assoc, ←Real.rpow_add (by linarith)]; congr 2; ring


theorem character_dyadic_sum_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (σ t : ℝ) (L R : ℤ), 1 ≤ σ →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(-δ) := by
  obtain ⟨A,δ,hA,hδ,hh⟩ := character_log_phase_uniform B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with U hh hU
  intro q _ χ σ t L R hσ hlo hhi hL hR
  have hL0 : 0 < L := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hU.trans hL))
  have he : (∑ n ∈ Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) =
      ∑ n ∈ Icc L R, (((n:ℝ)^(-σ):ℝ):ℂ)*
        (χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) := by
    apply sum_congr rfl
    intro n hn
    exact character_cpow_split χ σ t (hL0.trans_le (mem_Icc.mp hn).1)
  rw [he]
  have hb := rpow_weighted_sum_Icc_bound
    (fun n => χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) L R hL0
    (D := (q:ℝ)*A*U^(1-δ)) (by positivity) (by linarith : 0 ≤ σ)
    (fun V _ hV => hh q χ t L V hlo hhi hL ((by exact_mod_cast hV : (V:ℝ) ≤ R).trans hR))
  exact hb.trans (rpow_weight_dyadic_bound hU hL hσ (by positivity))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/DyadicDirichletSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_int_Ioc_consecutive (f : ℤ → ℂ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Ioc a b, f n)+(∑ n ∈ Ioc b c, f n) = ∑ n ∈ Ioc a c, f n := by
  rw [←Ioc_union_Ioc_eq_Ioc hab hbc, sum_union]
  apply disjoint_left.mpr
  intro n hn hn'
  have := mem_Ioc.mp hn
  have := mem_Ioc.mp hn'
  omega

lemma norm_dyadic_sum_bound (f : ℤ → ℂ) {N : ℤ} (hN : 0 < N)
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) (K : ℕ)
    (hblock : ∀ j < K,
      ‖∑ n ∈ Ioc ((2:ℤ)^j*N) ((2:ℤ)^(j+1)*N), f n‖ ≤
        D*(((2:ℝ)^j*(N:ℝ))^(-δ))) :
    ‖∑ n ∈ Ioc N ((2:ℤ)^K*N), f n‖ ≤ D*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let r : ℝ := (2:ℝ)^(-δ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he (j : ℕ) : ((2:ℝ)^j*(N:ℝ))^(-δ) = (N:ℝ)^(-δ)*r^j := by
    rw [Real.mul_rpow (by positivity) hN'.le, Real.rpow_pow_comm (by norm_num)]
    exact mul_comm _ _
  have hb (J : ℕ) (hJK : J ≤ K) :
      ‖∑ n ∈ Ioc N ((2:ℤ)^J*N), f n‖ ≤ D*(N:ℝ)^(-δ)*(∑ j ∈ range J, r^j) := by
    induction J with
    | zero => simp
    | succ J ih =>
      have hpow : N ≤ (2:ℤ)^J*N := by nlinarith [one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n := J)]
      have hnext : (2:ℤ)^J*N ≤ (2:ℤ)^(J+1)*N := by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) J]
      rw [←sum_int_Ioc_consecutive f hpow hnext]
      calc
        _ ≤ ‖∑ n ∈ Ioc N ((2:ℤ)^J*N), f n‖ + ‖∑ n ∈ Ioc ((2:ℤ)^J*N) ((2:ℤ)^(J+1)*N), f n‖ := norm_add_le _ _
        _ ≤ D*(N:ℝ)^(-δ)*(∑ j ∈ range J, r^j) + D*(((2:ℝ)^J*(N:ℝ))^(-δ)) :=
          (add_le_add) (ih (by omega)) (hblock J (by omega))
        _ = _ := by rw [he, sum_range_succ]; ring
  have hgeom : (∑ j ∈ range K, r^j) ≤ 1/(1-r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
    have hh := geom_sum_mul r K
    nlinarith [pow_nonneg hr0 K]
  calc
    _ ≤ D*(N:ℝ)^(-δ)*(∑ j ∈ range K, r^j) := hb K le_rfl
    _ ≤ D*(N:ℝ)^(-δ)*(1/(1-r)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by dsimp [r]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterMiddleSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Finset
open scoped Topology

lemma int_Ioc_eq_Icc_succ (a b : ℤ) : Ioc a b = Icc (a+1) b := by
  ext n
  simp only [mem_Ioc, mem_Icc]
  omega

theorem character_middle_sum_bound (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ U₀ : ℝ, 0 < A ∧ 0 < δ ∧ 1 ≤ U₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (σ t : ℝ) (N : ℤ) (K : ℕ),
        U₀ ≤ (N:ℝ) → 1 ≤ σ →
        ((2:ℝ)^K*(N:ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (N:ℝ)^B →
        ‖∑ n ∈ Ioc N ((2:ℤ)^K*N), χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          ((q:ℝ)*A)*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)) := by
  obtain ⟨A,δ,hA,hδ,hh⟩ := character_dyadic_sum_uniform B hB
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.mp hh
  refine ⟨A,δ,max 1 U₀,hA,hδ,le_max_left _ _,?_⟩
  intro q _ χ σ t N K hN hσ hlo hhi
  have hN1 : (1:ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  apply norm_dyadic_sum_bound _ hN0 (by positivity) hδ
  intro j hj
  have hNj : (N:ℝ) ≤ (2:ℝ)^j*(N:ℝ) := by
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
  have hUj : U₀ ≤ (2:ℝ)^j*(N:ℝ) := ((le_max_right _ _).trans hN).trans hNj
  have hpow : (2:ℝ)^j*(N:ℝ) ≤ (2:ℝ)^K*(N:ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj.le) (by linarith)
  rw [int_Ioc_eq_Icc_succ]
  have hc := hU₀ _ hUj q χ σ t (((2:ℤ)^j*N)+1) ((2:ℤ)^(j+1)*N) hσ
    ((Real.rpow_le_rpow (by positivity) hpow (by norm_num)).trans hlo)
    (hhi.trans (Real.rpow_le_rpow (by linarith) hNj (by linarith)))
    (by push_cast; linarith)
    (by push_cast; rw [pow_succ]; ring_nf; exact le_rfl)
  simpa only [mul_assoc] using hc

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinWindowError.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma logarithmicWindowProfile_bad_card {η δ x : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    (((Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊).filter fun n : ℕ =>
      logarithmicWindowProfile η hη hηhalf
        ((Real.log x + δ - Real.log (n : ℝ)) / δ) ≠ 1).card : ℝ) ≤
          8 * η * δ * x + 2 := by
  let W := Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊
  let B := W.filter fun n : ℕ => logarithmicWindowProfile η hη hηhalf
    ((Real.log x + δ - Real.log (n : ℝ)) / δ) ≠ 1
  let L := Ioc ⌊x⌋₊ ⌊x * Real.exp (η * δ)⌋₊
  let U := Ioc ⌊x * Real.exp ((1 - η) * δ)⌋₊ ⌊x * Real.exp δ⌋₊
  have hsub : B ⊆ L ∪ U := by
    intro n hn
    obtain ⟨hnW, hnB⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnW
    have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hnlo
    have hn0 : 0 < (n : ℝ) := hx.trans hxn
    by_cases hlo : (n : ℝ) ≤ x * Real.exp (η * δ)
    · exact mem_union_left U (mem_Ioc.mpr ⟨hnlo, Nat.le_floor hlo⟩)
    · by_cases hhi : x * Real.exp ((1 - η) * δ) < (n : ℝ)
      · exact mem_union_right L (mem_Ioc.mpr
          ⟨(Nat.floor_lt (mul_nonneg hx.le (Real.exp_pos _).le)).mpr hhi, hnhi⟩)
      · exact False.elim (hnB (logarithmicWindowProfile_one_of_inside
          hη hηhalf hδ hx hn0 (le_of_not_ge hlo) (le_of_not_gt hhi)))
  have hcard : (B.card : ℝ) ≤ (L.card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le L U)
  exact hcard.trans (logarithmic_boundary_card hx.le hη.le (by linarith) hδ.le hδ1)


theorem logarithmicWindowAverage_mellinPacket_error (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {K N : ℕ} {η δ x : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x)
    (hK : K ≤ ⌊x⌋₊) (hN : ⌊x * Real.exp δ⌋₊ ≤ N) :
    ‖logarithmicWindowAverage f δ (Real.log x) -
      mellinPacket (Ioc K N) f
        (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
        (Real.log x + δ)‖ ≤ 16 * η + 4 / (δ * x) := by
  let W := Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊
  let w := fun n : ℕ => logarithmicWindowProfile η hη hηhalf
    ((Real.log x + δ - Real.log (n : ℝ)) / δ)
  let B := W.filter fun n : ℕ => w n ≠ 1
  have hsum : (∑ n ∈ W, (f n / (n : ℂ) - (f n / (n : ℂ)) * w n)) =
      ∑ n ∈ B, (f n / (n : ℂ) - (f n / (n : ℂ)) * w n) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnB
    have hw : w n = 1 := by
      by_contra h
      exact hnB (mem_filter.mpr ⟨hn, h⟩)
    rw [hw, mul_one, sub_self]
  have hterm (n : ℕ) (hn : n ∈ B) :
      ‖f n / (n : ℂ) - (f n / (n : ℂ)) * w n‖ ≤ 2 / x := by
    have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hn0 : 0 < (n : ℝ) := hx.trans hxn
    have hrecip : ‖f n / (n : ℂ)‖ ≤ 1 / x := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (hf n) hn0.le).trans
        (one_div_le_one_div_of_le hx hxn.le)
    have hw : ‖w n‖ ≤ 1 := logarithmicWindowProfile_norm_le _ _ _ _
    calc
      _ ≤ ‖f n / (n : ℂ)‖ + ‖(f n / (n : ℂ)) * w n‖ := norm_sub_le _ _
      _ ≤ 1 / x + (1 / x) * 1 := by
        rw [norm_mul]
        exact add_le_add hrecip (mul_le_mul hrecip hw (norm_nonneg _) (by positivity))
      _ = 2 / x := by ring
  have hnorm : ‖∑ n ∈ W, (f n / (n : ℂ) - (f n / (n : ℂ)) * w n)‖ ≤
      (B.card : ℝ) * (2 / x) := by
    rw [hsum]
    exact (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq (by simp))
  have hcard : (B.card : ℝ) ≤ 8 * η * δ * x + 2 :=
    logarithmicWindowProfile_bad_card hη hηhalf hδ hδ1 hx
  rw [mellinPacket_logarithmicWindow_support f hη hηhalf hδ hx hK hN]
  unfold logarithmicWindowAverage
  rw [Real.exp_add, Real.exp_log hx, ← sub_div, ← sum_sub_distrib,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ ((B.card : ℝ) * (2 / x)) / δ := div_le_div_of_nonneg_right hnorm hδ.le
    _ ≤ ((8 * η * δ * x + 2) * (2 / x)) / δ := by gcongr
    _ = 16 * η + 4 / (δ * x) := by field_simp; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ShortMellinComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs


theorem shortAverage_le_mellinPacket_of_support (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {K N : ℕ} {X H ε η x : ℝ}
    (hX : 0 < X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (hη : 0 < η) (hηhalf : η < 1/2)
    (hx : x ∈ Set.Icc X ((1 + ε) * X))
    (hK : K ≤ ⌊X⌋₊) (hN : ⌊(1 + ε) * (X + H)⌋₊ ≤ N) :
    let δ := Real.log ((X + H) / X)
    let hδ := (logarithmic_window_width hX (by linarith : 0 < H)).1
    ‖complexShortAverage f H x‖ ≤
      ‖mellinPacket (Ioc K N) f
        (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
        (Real.log x + δ)‖ +
      (3 * ε + 11 / H + H / X + 1 / X + 16 * η) := by
  dsimp only
  let δ := Real.log ((X + H) / X)
  have hH0 : 0 < H := by linarith
  obtain ⟨hδ, hδlo, hδhi⟩ := logarithmic_window_width hX hH0
  have hδ1 : δ ≤ 1 := hδhi.trans ((div_le_one hX).mpr hHX)
  have hx0 : 0 < x := hX.trans_le hx.1
  have htop : x * Real.exp δ ≤ (1 + ε) * (X + H) := by
    dsimp [δ]
    rw [Real.exp_log (div_pos (by linarith) hX)]
    calc
      _ ≤ ((1 + ε) * X) * ((X + H) / X) :=
        mul_le_mul_of_nonneg_right hx.2 (by positivity)
      _ = _ := by field_simp
  have happrox := logarithmicWindowAverage_mellinPacket_error f hf hη hηhalf hδ hδ1 hx0
    (hK.trans (Nat.floor_mono hx.1)) ((Nat.floor_mono htop).trans hN)
  have hwindow := shortAverage_le_fixed_logarithmic_window f hf hX hH hx
  have hlower : H ≤ 2 * δ * x := by
    have hbase := (div_le_iff₀ (show 0 < X + H by linarith)).mp hδlo
    have hdouble : δ * (X + H) ≤ 2 * δ * X := by nlinarith
    have hxmul := mul_le_mul_of_nonneg_left hx.1 hδ.le
    nlinarith
  have hendpoint : 4 / (δ * x) ≤ 8 / H := by
    apply (div_le_div_iff₀ (mul_pos hδ hx0) hH0).mpr
    nlinarith
  have htriangle := norm_add_le
    (logarithmicWindowAverage f δ (Real.log x) -
      mellinPacket (Ioc K N) f
        (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
        (Real.log x + δ))
    (mellinPacket (Ioc K N) f
      (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
      (Real.log x + δ))
  rw [sub_add_cancel] at htriangle
  change ‖complexShortAverage f H x‖ ≤ _
  change ‖complexShortAverage f H x‖ ≤
    ‖logarithmicWindowAverage f δ (Real.log x)‖ + _ at hwindow
  dsimp only [δ] at hendpoint htriangle hwindow
  simp only [div_eq_mul_inv] at hwindow hendpoint happrox htriangle ⊢
  linarith only [hwindow, hendpoint, happrox, htriangle]

theorem shortAverage_le_mellinPacket (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {X H ε η x : ℝ}
    (hX : 0 < X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (hη : 0 < η) (hηhalf : η < 1/2)
    (hx : x ∈ Set.Icc X ((1 + ε) * X)) :
    let δ := Real.log ((X + H) / X)
    let hδ := (logarithmic_window_width hX (by linarith : 0 < H)).1
    ‖complexShortAverage f H x‖ ≤
      ‖mellinPacket (Ioc ⌊X⌋₊ ⌊(1 + ε) * (X + H)⌋₊) f
        (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
        (Real.log x + δ)‖ +
      (3 * ε + 11 / H + H / X + 1 / X + 16 * η) := by
  exact shortAverage_le_mellinPacket_of_support f hf hX hH hHX hη hηhalf hx le_rfl le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ShortMellinEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory PublishedInputs


theorem shortAverage_block_energy_of_support (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ArithmeticFunction ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ (K N : ℕ) (X H ε : ℝ), 0 < X → 1 ≤ H → H ≤ X → 0 ≤ ε → ε ≤ 1 →
      K ≤ ⌊X⌋₊ → ⌊(1 + ε) * (X + H)⌋₊ ≤ N →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial
          (Ioc K N) f t‖ ^ 2) ≤ A + B * T) →
      (1 / X) * (∫ x in X..(1 + ε) * X, ‖complexShortAverage f H x‖ ^ 2) ≤
        C * (A + B * X / H) +
          2 * ε * (3 * ε + 11 / H + H / X + 1 / X + 16 * η) ^ 2 := by
  obtain ⟨C, hC, hCbound⟩ :=
    mellinPacket_energy_of_spectral_bound (logarithmicWindowProfile η hη hηhalf)
  refine ⟨8 * C, by positivity, ?_⟩
  intro f hf K N X H ε hX hH hHX hε hε1 hK hN A B hA hB hspectral
  have hH0 : 0 < H := by linarith
  let δ := Real.log ((X + H) / X)
  have hwidth := logarithmic_window_width hX hH0
  have hδ : 0 < δ := hwidth.1
  have hδ1 : δ ≤ 1 := hwidth.2.2.trans ((div_le_one hX).mpr hHX)
  let Y := (1 + ε) * X
  have hXY : X ≤ Y := by dsimp [Y]; nlinarith
  have hY2 : Y ≤ 2 * X := by dsimp [Y]; nlinarith
  let P := mellinPacket (Ioc K N) f
    (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
  let E := 3 * ε + 11 / H + H / X + 1 / X + 16 * η
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hP : (∫ v : ℝ, ‖P v‖ ^ 2) ≤ C * (A + B / δ) :=
    hCbound _ _ δ hδ hδ1 A B hA hB hspectral
  have hPnonneg : 0 ≤ ∫ v : ℝ, ‖P v‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hlog : ContinuousOn (fun x => ‖P (Real.log x + δ)‖ ^ 2) (Set.uIcc X Y) := by
    rw [Set.uIcc_of_le hXY]
    intro x hx
    exact ((P.continuous.continuousAt.comp ((Real.continuousAt_log
      (hX.trans_le hx.1).ne').add_const δ)).norm.pow 2).continuousWithinAt
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc X Y) :
      ‖complexShortAverage f H x‖ ^ 2 ≤ 2 * ‖P (Real.log x + δ)‖ ^ 2 + 2 * E ^ 2 := by
    have hh := shortAverage_le_mellinPacket_of_support f hf hX hH hHX hη hηhalf hx hK hN
    change ‖complexShortAverage f H x‖ ≤ ‖P (Real.log x + δ)‖ + E at hh
    have hn := norm_nonneg (complexShortAverage f H x)
    have hp := norm_nonneg (P (Real.log x + δ))
    nlinarith [sq_nonneg (‖P (Real.log x + δ)‖ - E)]
  have hshort : (∫ x in X..Y, ‖complexShortAverage f H x‖ ^ 2) ≤
      2 * Y * (C * (A + B / δ)) + 2 * (Y - X) * E ^ 2 := by
    calc
      _ ≤ ∫ x in X..Y, 2 * ‖P (Real.log x + δ)‖ ^ 2 + 2 * E ^ 2 :=
        intervalIntegral.integral_mono_on hXY (complexShortAverage_sq_integrable f hf hH0 X Y)
          ((hlog.const_mul 2).add continuousOn_const).intervalIntegrable hpoint
      _ = 2 * (∫ x in X..Y, ‖P (Real.log x + δ)‖ ^ 2) + 2 * (Y - X) * E ^ 2 := by
        rw [intervalIntegral.integral_add (hlog.const_mul 2).intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      _ ≤ 2 * (Y * ∫ v : ℝ, ‖P v‖ ^ 2) + 2 * (Y - X) * E ^ 2 := by
        gcongr
        exact schwartz_logarithmic_energy_le P hX hXY δ
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2 * Y by positivity)
        nlinarith only [hh]
  have hlow : H ≤ 2 * δ * X := by
    have hh := (div_le_iff₀ (show 0 < X + H by linarith)).mp hwidth.2.1
    have hmul := mul_le_mul_of_nonneg_left hHX hδ.le
    nlinarith
  have hBδ : B / δ ≤ 2 * (B * X / H) := by
    calc
      B / δ ≤ (2 * B * X) / H := by
        apply (div_le_div_iff₀ hδ hH0).mpr
        nlinarith [mul_le_mul_of_nonneg_left hlow hB]
      _ = _ := by ring
  have hbudget : 2 * Y * (C * (A + B / δ)) ≤ 8 * C * X * (A + B * X / H) := by
    have hsmall : 0 ≤ B * X / H := by positivity
    have hfirst : 2 * Y * (C * (A + B / δ)) ≤
        2 * (2 * X) * (C * (A + 2 * (B * X / H))) := by gcongr
    nlinarith [mul_nonneg (by positivity : 0 ≤ C * X) hA]
  have hscaled := mul_le_mul_of_nonneg_left (hshort.trans (add_le_add hbudget (le_refl (2 * (Y - X) * E ^ 2))))
    (show 0 ≤ 1 / X by positivity)
  have hright : (1 / X) * (8 * C * X * (A + B * X / H) + 2 * (Y - X) * E ^ 2) =
      8 * C * (A + B * X / H) + 2 * ε * E ^ 2 := by
    dsimp [Y]
    field_simp
    ring
  rw [hright] at hscaled
  exact hscaled

theorem shortAverage_block_energy (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ArithmeticFunction ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ X H ε : ℝ, 0 < X → 1 ≤ H → H ≤ X → 0 ≤ ε → ε ≤ 1 →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial
          (Ioc ⌊X⌋₊ ⌊(1 + ε) * (X + H)⌋₊) f t‖ ^ 2) ≤ A + B * T) →
      (1 / X) * (∫ x in X..(1 + ε) * X, ‖complexShortAverage f H x‖ ^ 2) ≤
        C * (A + B * X / H) +
          2 * ε * (3 * ε + 11 / H + H / X + 1 / X + 16 * η) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := shortAverage_block_energy_of_support η hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro f hf X H ε hX hH hHX hε hε1 A B hA hB hspectral
  exact hbound f hf _ _ X H ε hX hH hHX hε hε1 le_rfl le_rfl A B hA hB hspectral

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ShortMellinDyadicEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory PublishedInputs


theorem shortAverage_dyadic_energy (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2)
    (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ArithmeticFunction ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ X H : ℝ, 0 < X → 1 ≤ H → H ≤ X → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) f t‖ ^ 2) ≤ A + B * T) →
      (1 / X) * (∫ x in X..2 * X, ‖complexShortAverage f H x‖ ^ 2) ≤
        C * (A + B * X / H) +
          2 * (3 / (m : ℝ) + 11 / H + H / X + 1 / X + 16 * η) ^ 2 := by
  obtain ⟨C, hC, hblock⟩ := shortAverage_block_energy_of_support η hη hηhalf
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨4 * (m : ℝ) * C, by positivity, ?_⟩
  intro f hf X H hX hH hHX A B hA hB hspectral
  have hH0 : 0 < H := by linarith
  let a : ℕ → ℝ := fun j => X + (j : ℝ) * (X / m)
  let e : ℕ → ℝ := fun j => (X / m) / a j
  let E : ℝ := 3 / (m : ℝ) + 11 / H + H / X + 1 / X + 16 * η
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have ha0 : a 0 = X := by simp [a]
  have ham : a m = 2 * X := by dsimp [a]; field_simp; ring
  have ha (j : ℕ) (hj : j ≤ m) : a j ∈ Set.Icc X (2 * X) := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    dsimp [a]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hh := mul_le_mul_of_nonneg_right hj' (show 0 ≤ X / m by positivity)
      rw [mul_div_cancel₀ X hm0.ne'] at hh
      linarith
  have hap (j : ℕ) (hj : j ≤ m) : 0 < a j := hX.trans_le (ha j hj).1
  have he (j : ℕ) (hj : j ≤ m) : e j ∈ Set.Icc (0 : ℝ) (1 / (m : ℝ)) := by
    constructor
    · dsimp [e]; positivity
    · dsimp [e]
      apply (div_le_iff₀ (hap j hj)).mpr
      have hh := div_le_div_of_nonneg_right (ha j hj).1 hm0.le
      simpa only [one_div_mul_eq_div] using hh
  have hstep (j : ℕ) (hj : j ≤ m) : (1 + e j) * a j = a (j + 1) := by
    dsimp [e]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hap j hj).ne']
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have hcell (j : ℕ) (hj : j < m) :
      (∫ x in a j..a (j + 1), ‖complexShortAverage f H x‖ ^ 2) ≤
        2 * X * C * (A + 2 * (B * X / H)) + 2 * (X / m) * E ^ 2 := by
    have hjle := hj.le
    have hU := ha j hjle
    have hU0 := hap j hjle
    have he' := he j hjle
    have he1 : e j ≤ 1 := he'.2.trans ((one_div_le_one_div_of_le (by norm_num) hm1).trans_eq (one_div_one))
    have hHU : H ≤ a j := hHX.trans hU.1
    let Ej := 3 * e j + 11 / H + H / a j + 1 / a j + 16 * η
    have hEj0 : 0 ≤ Ej := by dsimp [Ej]; positivity
    have hEj : Ej ≤ E := by
      have h3 := mul_le_mul_of_nonneg_left he'.2 (by norm_num : (0 : ℝ) ≤ 3)
      have hratio := div_le_div_of_nonneg_left hH0.le hX hU.1
      have hinv := one_div_le_one_div_of_le hX hU.1
      dsimp [Ej, E]
      simp only [div_eq_mul_inv] at h3 hratio hinv ⊢
      linarith only [h3, hratio, hinv]
    have hupper : (1 + e j) * (a j + H) ≤ 4 * X := by
      have hh := (ha (j + 1) (by omega)).2
      have heH := mul_le_mul_of_nonneg_right he1 hH0.le
      have hstep' := hstep j hjle
      nlinarith
    have hb := hblock f hf ⌊X⌋₊ ⌊4 * X⌋₊ (a j) H (e j) hU0 hH hHU he'.1 he1
      (Nat.floor_mono hU.1) (Nat.floor_mono hupper) A B hA hB hspectral
    rw [hstep j hjle] at hb
    have hraw : (∫ x in a j..a (j + 1), ‖complexShortAverage f H x‖ ^ 2) ≤
        a j * (C * (A + B * a j / H) + 2 * e j * Ej ^ 2) := by
      have hh : (∫ x in a j..a (j + 1), ‖complexShortAverage f H x‖ ^ 2) / a j ≤
          C * (A + B * a j / H) + 2 * e j * Ej ^ 2 := by
        simpa only [one_div_mul_eq_div, Ej] using hb
      simpa only [mul_comm] using (div_le_iff₀ hU0).mp hh
    have hmain : a j * (C * (A + B * a j / H)) ≤
        2 * X * C * (A + 2 * (B * X / H)) := by
      have hr : B * a j / H ≤ 2 * (B * X / H) := by
        calc
          _ ≤ B * (2 * X) / H := by gcongr; exact hU.2
          _ = _ := by ring
      calc
        _ ≤ (2 * X) * (C * (A + 2 * (B * X / H))) := by gcongr; exact hU.2
        _ = _ := by ring
    have herr : a j * (2 * e j * Ej ^ 2) ≤ 2 * (X / m) * E ^ 2 := by
      have heq : a j * (2 * e j * Ej ^ 2) = 2 * (X / m) * Ej ^ 2 := by
        dsimp [e]
        field_simp
      rw [heq]
      gcongr
    calc
      _ ≤ a j * (C * (A + B * a j / H)) + a j * (2 * e j * Ej ^ 2) := by
        simpa only [mul_add] using hraw
      _ ≤ _ := add_le_add hmain herr
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := m) (fun j _ => complexShortAverage_sq_integrable f hf hH0 (a j) (a (j + 1)))
  rw [ha0, ham] at hsplit
  have hsum := sum_le_sum (fun j hj => hcell j (mem_range.mp hj))
  rw [hsplit, sum_const, nsmul_eq_mul, card_range] at hsum
  have hscale := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / X by positivity)
  have hright : (1 / X) * ((m : ℝ) *
      (2 * X * C * (A + 2 * (B * X / H)) + 2 * (X / m) * E ^ 2)) =
      2 * (m : ℝ) * C * (A + 2 * (B * X / H)) + 2 * E ^ 2 := by field_simp
  rw [hright] at hscale
  have hlast : 2 * (m : ℝ) * C * (A + 2 * (B * X / H)) ≤
      4 * (m : ℝ) * C * (A + B * X / H) := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) * C by positivity) hA]
  exact hscale.trans (add_le_add hlast le_rfl)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinShortLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Topology

lemma exists_mellin_smoothing_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ m : ℕ, 0 < m ∧
      2 * (3 / (m : ℝ) + 16 * η) ^ 2 < ε := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hi := tendsto_inv_atTop_zero.comp hden
  have ht : Tendsto (fun n : ℕ => 2 * (19 / ((n : ℝ) + 3)) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      ((hi.const_mul 19).pow 2).const_mul 2
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨1 / ((n : ℝ) + 3), by positivity, ?_, n + 3, by omega, ?_⟩
  · apply (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3) (by norm_num : (0 : ℝ) < 2)).mpr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  · convert hn using 1
    push_cast
    ring


theorem shortAverage_tendsto_zero_of_mellin_bound {ι : Type*} (l : Filter ι)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i n, ‖f i n‖ ≤ 1)
    (H X A B : ι → ℝ) (hH : Tendsto H l atTop) (hX : Tendsto X l atTop)
    (hHX : Tendsto (fun i => H i / X i) l (𝓝 0))
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hbudget : Tendsto (fun i => A i + B i * X i / H i) l (𝓝 0))
    (hspectral : ∀ᶠ i in l, ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X i⌋₊ ⌊4 * X i⌋₊) (f i) t‖ ^ 2) ≤
        A i + B i * T) :
    Tendsto (fun i => (1 / X i) * (∫ x in X i..2 * X i,
      ‖complexShortAverage (f i) (H i) x‖ ^ 2)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hηhalf, m, hm, hsmall⟩ :=
    exists_mellin_smoothing_parameters (show 0 < ε / 2 by positivity)
  obtain ⟨C, hC, hbound⟩ := shortAverage_dyadic_energy η hη hηhalf m hm
  have hinvH := tendsto_inv_atTop_zero.comp hH
  have hinvX := tendsto_inv_atTop_zero.comp hX
  have he : Tendsto (fun i => 2 *
      (3 / (m : ℝ) + 11 / H i + H i / X i + 1 / X i + 16 * η) ^ 2)
      l (𝓝 (2 * (3 / (m : ℝ) + 16 * η) ^ 2)) := by
    have ht := (((((tendsto_const_nhds (x := 3 / (m : ℝ))).add
      (hinvH.const_mul 11)).add hHX).add hinvX).add
        (tendsto_const_nhds (x := 16 * η))).pow 2
    simpa only [Function.comp_apply, div_eq_mul_inv, one_mul, mul_zero, add_zero] using ht.const_mul 2
  have hevent := he.eventually (gt_mem_nhds hsmall)
  have hbevent := (hbudget.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < ε / 2 by simpa using (show 0 < ε / 2 by positivity)))
  have hratio := hHX.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hspectral, hevent, hbevent, hratio,
    hH.eventually_ge_atTop 1, hX.eventually_gt_atTop 0] with i hspec herr hbud hrat hHi hXi
  have hHXi : H i ≤ X i := (div_le_one hXi).mp hrat.le
  have hb := hbound (f i) (hf i) (X i) (H i) hXi hHi hHXi (A i) (B i) (hA i) (hB i) hspec
  have hnonneg : 0 ≤ (1 / X i) * (∫ x in X i..2 * X i,
      ‖complexShortAverage (f i) (H i) x‖ ^ 2) := by
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PrimeZetaLogAnalytic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem primeZetaLog_summand_bound {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re)
    (p : Nat.Primes) : ‖-Complex.log (1-(p.val:ℂ)^(-s))‖ ≤
      (3/2:ℝ)*(p.val:ℝ)^(-σ) := by
  have hhalf : ‖(p.val:ℂ)^(-s)‖ ≤ 1/2 := Complex.norm_prime_cpow_le_one_half p (hσ.trans_le hs)
  have hh := Complex.norm_log_one_add_half_le_self (z := -((p.val:ℂ)^(-s)))
    (by simpa only [norm_neg] using hhalf)
  rw [norm_neg]
  calc
    _ ≤ (3/2:ℝ)*‖(p.val:ℂ)^(-s)‖ := by simpa only [sub_eq_add_neg,norm_neg] using hh
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)

theorem primeZetaLog_differentiableOn {σ : ℝ} (hσ : 1 < σ) :
    DifferentiableOn ℂ primeZetaLog {s : ℂ | σ < s.re} := by
  have hsum : Summable (fun p : Nat.Primes => (3/2:ℝ)*(p.val:ℝ)^(-σ)) := by
    exact ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime).mul_left _
  apply Complex.differentiableOn_tsum_of_summable_norm hsum
  · intro p s hs
    have hw : ‖-((p.val:ℂ)^(-s))‖ < 1 := by
      rw [norm_neg]
      exact (Complex.norm_prime_cpow_le_one_half p (by dsimp at hs; linarith)).trans_lt (by norm_num)
    have hc : DifferentiableAt ℂ (fun t : ℂ => (p.val:ℂ)^(-t)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast p.property.ne_zero))
    exact (((differentiableAt_const (1:ℂ)).sub hc).clog
      (by simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one hw)).neg.differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact primeZetaLog_summand_bound hσ hs.le p

theorem primeZetaLog_analyticOnNhd : AnalyticOnNhd ℂ primeZetaLog {s : ℂ | 1 < s.re} := by
  intro s hs
  have hσ : 1 < (1+s.re)/2 := by dsimp at hs; linarith
  have hm : s ∈ {t : ℂ | (1+s.re)/2 < t.re} := by dsimp at hs ⊢; linarith
  exact (primeZetaLog_differentiableOn hσ).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re) s hm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PrimeZetaLogReal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

 theorem negative_real_log_im_zero {r : ℝ} (hr : r ≤ 1) :
    (-Complex.log (1-(r:ℂ))).im = 0 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_log (sub_nonneg.mpr hr)]
  simp

 theorem primeZetaLog_im_eq_zero {σ : ℝ} (hσ : 1 < σ) : (primeZetaLog (σ:ℂ)).im = 0 := by
  rw [primeZetaLog,Complex.im_tsum (primeZetaLog_summable (by simpa using hσ))]
  calc
    _ = ∑' _p : Nat.Primes, (0:ℝ) := by
      apply tsum_congr
      intro p
      have hp0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
      have hpow : (p.val:ℝ)^(-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
      have heq : (p.val:ℂ)^(-(σ:ℂ)) = ((p.val:ℝ)^(-σ) : ℝ) := by
        simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using (Complex.ofReal_cpow hp0.le (-σ)).symm
      rw [heq]
      exact negative_real_log_im_zero hpow.le
    _ = 0 := by simp

 theorem primeZetaLog_eq_log {σ : ℝ} (hσ : 1 < σ) :
    primeZetaLog (σ:ℂ) = Complex.log (riemannZeta (σ:ℂ)) := by
  rw [← primeZetaLog_exp (by simpa using hσ)]
  symm
  apply Complex.log_exp
  · rw [primeZetaLog_im_eq_zero hσ]
    linarith [Real.pi_pos]
  · rw [primeZetaLog_im_eq_zero hσ]
    exact Real.pi_pos.le

 theorem squarefreeDirichletSeries_real_factorization {z σ : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 1 < σ) :
    LSeries (fun n => (squarefreeWeight z n : ℂ)) (σ:ℂ) =
      squarefreeAnalyticFactor z (σ:ℂ) * Complex.exp ((z:ℂ)*Complex.log (riemannZeta (σ:ℂ))) := by
  rw [squarefreeDirichletSeries_factorization hz hz1 (by simpa using hσ),primeZetaLog_eq_log hσ]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PrimeZetaPoleLog.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def primeZetaPoleLog (s : ℂ) : ℂ := primeZetaLog s+Complex.log (s-1)

theorem primeZetaPoleLog_exp {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (primeZetaPoleLog s) = zetaPoleFactor s := by
  have hs1 : s ≠ 1 := by intro h; subst s; norm_num at hs
  rw [primeZetaPoleLog,Complex.exp_add,primeZetaLog_exp hs,
    Complex.exp_log (sub_ne_zero.mpr hs1),zetaPoleFactor_eq hs1,mul_comm]

theorem primeZetaPoleLog_analyticAt {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ primeZetaPoleLog s := by
  have hl : s-1 ∈ Complex.slitPlane := by
    left
    simpa only [Complex.sub_re,Complex.one_re,sub_pos] using hs
  exact (primeZetaLog_analyticOnNhd s hs).add ((analyticAt_id.sub analyticAt_const).clog hl)

theorem primeZetaPoleLog_real {σ : ℝ} (hσ : 1 < σ) :
    primeZetaPoleLog (σ:ℂ) = Complex.log (zetaPoleFactor (σ:ℂ)) := by
  have him : (primeZetaPoleLog (σ:ℂ)).im = 0 := by
    rw [primeZetaPoleLog,Complex.add_im,primeZetaLog_im_eq_zero hσ]
    have hh : (σ:ℂ)-1 = ((σ-1:ℝ):ℂ) := by push_cast; rfl
    rw [hh,←Complex.ofReal_log (by linarith : 0 ≤ σ-1),Complex.ofReal_im,add_zero]
  rw [←primeZetaPoleLog_exp (by simpa only [Complex.ofReal_re] using hσ)]
  symm
  apply Complex.log_exp <;> rw [him] <;> linarith [Real.pi_pos]

end JointDickman

end OAI

end
