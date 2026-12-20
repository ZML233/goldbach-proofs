import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RampedKernelVariation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CutNormParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientProductSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeGaps.ZeroFreeBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseCountingConvolution
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingOriginParameter

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphSquareRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def finiteGraphCandidateError (B L T H M N u : ℕ) (τ C : ℝ) : ℝ :=
  kernelCutNorm (fun i k => finiteGraphKernel B L T H M N u τ C i k-
    actualCandidateKernel B L T H M τ C (finiteCandidateCutoff B T N u) u i k)

noncomputable def finiteGraphLatentError (B L T H M N u : ℕ) (τ C : ℝ) : ℝ :=
  kernelCutNorm (fun i k => finiteGraphKernel B L T H M N u τ C i k-
    latentCandidateKernel B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
      (finiteCandidateCutoff B T N u) i k)

theorem finiteGraphCandidateError_zero {B L T H M N u : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hTP : T ≤ auxiliaryCutoff B)
    (hsq : ¬ BlockSquareHit B M u) :
    finiteGraphCandidateError B L T H M N u τ C = 0 := by
  unfold finiteGraphCandidateError
  rw [finiteGraphKernel_eq_candidate hB hT hTP hsq]
  simp only [sub_self]
  exact kernelCutNorm_zero

theorem finiteGraphCandidateError_cap {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M N u : ℕ), 0 < T → 0 < M → M ≤ B^2 →
      finiteGraphCandidateError B L T H M N u τ C ≤ (B : ℝ)^10 := by
  filter_upwards [finiteGraphKernel_entry_cap hL hτ hτsmall,
    candidate_kernels_polynomial_mass hL hτ hτsmall,eventually_ge_atTop 2] with B hfg hmass hB
  intro C T H M N u hT hM0 hM
  let G := finiteGraphKernel B L T H M N u τ C
  let A := actualCandidateKernel B L T H M τ C (finiteCandidateCutoff B T N u) u
  have hg : (∑ i, ∑ k, |G i k|) ≤ (M : ℝ)^2*(B : ℝ)^2 := by
    calc
      _ ≤ ∑ _i : Fin M, ∑ _k : Fin M, (B : ℝ)^2 :=
        sum_le_sum (fun i _ => sum_le_sum (fun k _ => hfg C T H M N u hT i k))
      _ = _ := by simp [pow_two,mul_assoc]
  have ha : (∑ i, ∑ k, |A i k|) ≤ 2*(M : ℝ)^2*(B : ℝ)^2 :=
    (hmass C T H M (fun i => coefficientPrimeSet B (u+(i.val+1)))
      (finiteCandidateCutoff B T N u) (finiteCandidateCutoff_bounds B T N u)).2
      (primeSiteTranspose _ (auxiliaryPrimes B)
        (arithmeticCandidatePrimeFamily B _ (candidateArithmeticQuotient u)))
  have hd : (∑ i, ∑ k, |G i k-A i k|) ≤ 3*(M : ℝ)^2*(B : ℝ)^2 :=
    (kernel_difference_absolute_mass G A).trans (by linarith)
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hm2 : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM
  have hb2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb1 : (1 : ℝ) ≤ B := by linarith
  have hb4 : (3 : ℝ) ≤ (B : ℝ)^4 := by
    have hs : (4 : ℝ) ≤ (B : ℝ)^2 := by nlinarith
    exact (by linarith : (3 : ℝ) ≤ (B : ℝ)^2).trans
      (pow_le_pow_right₀ hb1 (by norm_num : 2 ≤ 4))
  change kernelCutNorm (fun i k => G i k-A i k) ≤ _
  calc
    _ ≤ kernelAbsoluteMass (fun i k => G i k-A i k) := kernelCutNorm_le_absolute_mass _
    _ ≤ (3*(M : ℝ)^2*(B : ℝ)^2)/(M : ℝ) := by
      simpa only [kernelAbsoluteMass,Fintype.card_fin] using
        div_le_div_of_nonneg_right hd (Nat.cast_nonneg M)
    _ ≤ 3*(M : ℝ)^2*(B : ℝ)^2 := div_le_self (by positivity) hm1
    _ ≤ 3*((B : ℝ)^2)^2*(B : ℝ)^2 := by gcongr
    _ = 3*(B : ℝ)^6 := by ring
    _ ≤ (B : ℝ)^4*(B : ℝ)^6 := mul_le_mul_of_nonneg_right hb4 (by positivity)
    _ = _ := by ring

theorem finiteGraphLatentError_pointwise {B L T H M N u : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hTP : T ≤ auxiliaryCutoff B)
    (hcap : finiteGraphCandidateError B L T H M N u τ C ≤ (B : ℝ)^10) :
    finiteGraphLatentError B L T H M N u τ C ≤
      actualCandidateCutError B L T H M τ C (finiteCandidateCutoff B T N u) u+
        (B : ℝ)^10*(if BlockSquareHit B M u then 1 else 0) := by
  have ht := kernelCutNorm_sub_triangle (finiteGraphKernel B L T H M N u τ C)
    (actualCandidateKernel B L T H M τ C (finiteCandidateCutoff B T N u) u)
    (latentCandidateKernel B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
      (finiteCandidateCutoff B T N u))
  change finiteGraphLatentError B L T H M N u τ C ≤
    finiteGraphCandidateError B L T H M N u τ C+
      actualCandidateCutError B L T H M τ C (finiteCandidateCutoff B T N u) u at ht
  by_cases hs : BlockSquareHit B M u
  · simp only [hs,ite_true,mul_one]
    linarith
  · rw [finiteGraphCandidateError_zero hB hT hTP hs] at ht
    simpa only [hs,ite_false,mul_zero,add_zero,zero_add] using ht

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteGraphFluctuation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem finite_graph_arithmetic_fluctuation
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → T ≤ auxiliaryCutoff B →
        0 < M → M ≤ B^2 → (M : ℝ) ≤ Real.exp B →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ N : ℕ,
          (∑ u ∈ range K, finiteGraphLatentError B L T H M N u τ C)/(K : ℝ) < E B+ε := by
  obtain ⟨E,hE,hcut⟩ := finite_cutoff_arithmetic_decay hFord hMertens hL hτ hτsmall
  refine ⟨fun B => E B+1/(B : ℝ),?_,?_⟩
  · simpa only [add_zero] using hE.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1)
  filter_upwards [hcut,finiteGraphCandidateError_cap hL hτ hτsmall,eventually_gt_atTop 1]
    with B hcut hcap hB
  intro C T H M hT hTs hTP hM0 hM hMexp ε hε
  have heps : 0 < ε/2 := by linarith
  filter_upwards [hcut C T H M hT hTs hTP hM0 hM hMexp (ε/2) heps,
    blockSquareWeight_long_mean hB hM heps] with K hcut hsquare
  intro N
  have hsum : (∑ u ∈ range K, finiteGraphLatentError B L T H M N u τ C)/(K : ℝ) ≤
      (∑ u ∈ range K, actualCandidateCutError B L T H M τ C (finiteCandidateCutoff B T N u) u)/(K : ℝ)+
        (∑ u ∈ range K, blockSquareWeight B M u)/(K : ℝ) := by
    rw [← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg K)
    apply sum_le_sum
    intro u _
    exact finiteGraphLatentError_pointwise (by omega) hT hTP (hcap C T H M N u hT hM0 hM)
  have hcutN := hcut N
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ZeroFreeBounds.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ScaledIntervalCover.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem scaled_interval_cover {X : ℝ} (hX : 1 ≤ X) (K U : ℕ)
    (hU : (U : ℝ) ≤ ((K : ℝ)+1)*X) :
    range U ⊆ range ⌈2*X⌉₊ ∪ (Icc 2 K).biUnion (fun k : ℕ => Ico ⌈(k : ℝ)*X⌉₊ ⌊2*((k : ℝ)*X)⌋₊) := by
  have hXp : 0 < X := by linarith
  intro u hu
  by_cases hsmall : u < ⌈2*X⌉₊
  · exact mem_union_left _ (mem_range.mpr hsmall)
  apply mem_union_right
  let k := ⌊(u : ℝ)/X⌋₊
  have h2u : 2*X ≤ (u : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_of_not_gt hsmall)
  have hk2 : 2 ≤ k := by
    apply Nat.le_floor
    change (2 : ℝ) ≤ (u : ℝ)/X
    exact (le_div_iff₀ hXp).mpr h2u
  have hu' : (u : ℝ) < ((K : ℝ)+1)*X := (by exact_mod_cast mem_range.mp hu : (u : ℝ) < U).trans_le hU
  have hkK : k ≤ K := by
    have hh : k < K+1 := (Nat.floor_lt (by positivity : 0 ≤ (u : ℝ)/X)).mpr (by
      rw [Nat.cast_add,Nat.cast_one]
      exact (div_lt_iff₀ hXp).mpr hu')
    omega
  have hku : (k : ℝ)*X ≤ u := (le_div_iff₀ hXp).mp (Nat.floor_le (by positivity))
  have huk : (u : ℝ) < ((k : ℝ)+1)*X := (div_lt_iff₀ hXp).mp (Nat.lt_floor_add_one ((u : ℝ)/X))
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hupper : (u : ℝ)+1 ≤ 2*((k : ℝ)*X) := by nlinarith
  have huupper : u+1 ≤ ⌊2*((k : ℝ)*X)⌋₊ := Nat.le_floor (by simpa only [Nat.cast_add,Nat.cast_one] using hupper)
  exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk2,hkK⟩,
    mem_Ico.mpr ⟨Nat.ceil_le.mpr hku,by omega⟩⟩

theorem scaled_interval_sum_bound {X D : ℝ} (hX : 1 ≤ X) (hD : 0 ≤ D)
    (K U : ℕ) (hU : (U : ℝ) ≤ ((K : ℝ)+1)*X)
    (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) (hcap : ∀ u, f u ≤ D) :
    (∑ u ∈ range U, f u) ≤ (2*X+1)*D+
      ∑ k ∈ Icc 2 K, ∑ u ∈ Ico ⌈(k : ℝ)*X⌉₊ ⌊2*((k : ℝ)*X)⌋₊, f u := by
  calc
    _ ≤ ∑ u ∈ range ⌈2*X⌉₊ ∪ (Icc 2 K).biUnion
        (fun k : ℕ => Ico ⌈(k : ℝ)*X⌉₊ ⌊2*((k : ℝ)*X)⌋₊), f u :=
      sum_le_sum_of_subset_of_nonneg (scaled_interval_cover hX K U hU) (fun u _ _ => hf u)
    _ ≤ (∑ u ∈ range ⌈2*X⌉₊, f u)+
        ∑ u ∈ (Icc 2 K).biUnion (fun k : ℕ => Ico ⌈(k : ℝ)*X⌉₊ ⌊2*((k : ℝ)*X)⌋₊), f u :=
      sum_union_le_nonneg _ _ f hf
    _ ≤ (2*X+1)*D+∑ k ∈ Icc 2 K, ∑ u ∈ Ico ⌈(k : ℝ)*X⌉₊ ⌊2*((k : ℝ)*X)⌋₊, f u := by
      apply add_le_add
      · have hh : (∑ u ∈ range ⌈2*X⌉₊, f u) ≤ (⌈2*X⌉₊ : ℝ)*D :=
          (sum_le_sum (fun u _ => hcap u)).trans_eq (by simp)
        exact hh.trans (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*X)).le hD)
      · exact sum_biUnion_le_nonneg _ _ f hf

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PrefixFromIntervals.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem prefix_mean_from_scaled_intervals
    (T : ℕ → ℕ) (scale : ℕ → ℝ) (hT : ∀ᶠ B in atTop, 0 < T B)
    (hscale : Tendsto scale atTop atTop)
    (f : ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ) {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hpos : ∀ B n σ, (∀ u, |σ u| ≤ 3) → ∀ u, 0 ≤ f B n σ u)
    (hcap : ∀ᶠ B in atTop, ∀ n σ, (∀ u, |σ u| ≤ 3) → ∀ u, f B n σ u ≤ D)
    (hlocal : ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ σ, (∀ u, |σ u| ≤ 3) →
      (1/(a*(T B+1)*scale n))*(∑ u ∈ Ico ⌈a*(T B+1)*scale n⌉₊ ⌊2*(a*(T B+1)*scale n)⌋₊,
        f B n σ u) < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ σ, (∀ u, |σ u| ≤ 3) →
      (∑ u ∈ range ⌊C*T B*scale n⌋₊, f B n σ u)/(T B*scale n) < ε := by
  intro ε hε
  let a := ε/(16*(D+1))
  have ha : 0 < a := by dsimp [a]; positivity
  let K := ⌈C/a⌉₊
  let S := Icc 2 K
  let V : ℝ := ∑ k ∈ S, (k : ℝ)
  have hV : 0 ≤ V := sum_nonneg (fun k _ => Nat.cast_nonneg k)
  let ν := ε/(16*a*(V+1))
  have hν : 0 < ν := by dsimp [ν]; positivity
  have haD : 4*a*D ≤ ε/4 := by
    have hh : D/(D+1) ≤ 1 := (div_le_one (by linarith : 0 < D+1)).mpr (by linarith)
    calc
      4*a*D = (ε/4)*(D/(D+1)) := by dsimp [a]; field_simp; ring
      _ ≤ (ε/4)*1 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ε/4 := mul_one _
  have hνV : 2*a*V*ν < ε/4 := by
    have hh : V/(V+1) < 1 := (div_lt_one (by linarith : 0 < V+1)).mpr (by linarith)
    calc
      2*a*V*ν = (ε/8)*(V/(V+1)) := by dsimp [ν]; field_simp; ring
      _ < (ε/8)*1 := mul_lt_mul_of_pos_left hh (by positivity)
      _ < ε/4 := by linarith
  have hlocals (k : ℕ) (hk : k ∈ S) := hlocal (k*a)
    (mul_pos (by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)) ha) ν hν
  filter_upwards [hT,hcap,(eventually_all_finset S).mpr hlocals] with B hTB hcapB hlocalB
  have hTr : (1 : ℝ) ≤ T B := by exact_mod_cast hTB
  filter_upwards [(eventually_all_finset S).mpr hlocalB,
    hscale.eventually_gt_atTop (max (1/a) (4*D/ε))] with n hn hsc
  have hsc0 : 0 < scale n := (lt_of_lt_of_le (by positivity : 0 < 1/a) (le_max_left _ _)).trans hsc
  let Y := (T B : ℝ)*scale n
  let X := a*((T B : ℝ)+1)*scale n
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hX : 1 ≤ X := by
    have hs : 1/a < scale n := (le_max_left _ _).trans_lt hsc
    have hs' : 1 < a*scale n := (div_lt_iff₀ ha).mp hs |>.trans_eq (mul_comm _ _)
    dsimp [X]
    nlinarith [mul_nonneg ha.le hsc0.le]
  have hXY : X/Y ≤ 2*a := by
    apply (div_le_iff₀ hY).mpr
    dsimp [X,Y]
    nlinarith [mul_nonneg ha.le hsc0.le]
  have hround : D/Y < ε/4 := by
    have hs : 4*D/ε < scale n := (le_max_right _ _).trans_lt hsc
    have hs' : 4*D < scale n*ε := (div_lt_iff₀ hε).mp hs
    apply (div_lt_iff₀ hY).mpr
    dsimp [Y]
    nlinarith [mul_nonneg (show 0 ≤ (T B : ℝ)-1 by linarith) hsc0.le]
  intro σ hσ
  have hU : (⌊C*T B*scale n⌋₊ : ℝ) ≤ ((K : ℝ)+1)*X := by
    have hK : C ≤ (K : ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil (C/a))
    calc
      (⌊C*T B*scale n⌋₊ : ℝ) ≤ C*T B*scale n := Nat.floor_le (by positivity)
      _ ≤ ((K : ℝ)*a)*((T B : ℝ)+1)*scale n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hK (le_add_of_nonneg_right zero_le_one)
            (Nat.cast_nonneg _) (by positivity)) hsc0.le
      _ = (K : ℝ)*X := by dsimp [X]; ring
      _ ≤ ((K : ℝ)+1)*X := mul_le_mul_of_nonneg_right (by linarith) (by linarith [hX])
  have hcover := scaled_interval_sum_bound hX hD K ⌊C*T B*scale n⌋₊ hU
    (f B n σ) (hpos B n σ hσ) (hcapB n σ hσ)
  have hsum : (∑ k ∈ S, ∑ u ∈ Ico ⌈(k : ℝ)*X⌉₊ ⌊2*((k : ℝ)*X)⌋₊, f B n σ u) ≤ V*X*ν := by
    calc
      _ ≤ ∑ k ∈ S, ((k : ℝ)*X)*ν := by
        apply sum_le_sum
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
        have hh := (hn k hk σ hσ).le
        have heq : (k : ℝ)*a*(T B+1)*scale n = (k : ℝ)*X := by dsimp [X]; ring
        rw [heq] at hh
        exact (div_le_iff₀ (mul_pos hk0 (by linarith : 0 < X))).mp (by simpa only [one_div_mul_eq_div] using hh) |>.trans_eq (mul_comm _ _)
      _ = V*X*ν := by dsimp [V]; rw [sum_mul,sum_mul]
  apply (div_le_div_of_nonneg_right (hcover.trans (add_le_add le_rfl hsum)) hY.le).trans_lt
  calc
    ((2*X+1)*D+V*X*ν)/Y = 2*D*(X/Y)+D/Y+(V*ν)*(X/Y) := by ring
    _ ≤ 4*a*D+D/Y+2*a*V*ν := by
      have hh₁ := mul_le_mul_of_nonneg_left hXY (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD)
      have hh₂ := mul_le_mul_of_nonneg_left hXY (mul_nonneg hV hν.le)
      nlinarith
    _ < ε := by linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteRampApproximation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def finiteRampCutError (B L T H M N u : ℕ) (τ C δ : ℝ) : ℝ :=
  kernelCutNorm (fun i k =>
    latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
      (finiteCandidateCutoff B T N u) i k-
    latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
      (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k)

theorem finite_ramp_approximation
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C δ : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → 0 < M → M ≤ B^2 → 0 < δ →
      ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, K ≤ J*N →
        (∑ u ∈ range K, finiteRampCutError B L T H M N u τ C δ)/(N : ℝ) <
          A*(T : ℝ)*δ+ε := by
  obtain ⟨A,hA,hmean⟩ := baseCandidateMassMean_bound hFord hMertens hL hτ hτsmall
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [hmean,candidate_kernels_polynomial_mass hL hτ hτsmall] with B hb hm
  intro T H M C δ hT hTs hM hM2 hδ J ε hε
  have hχ : ∀ e : BlockCandidateIndex M,
      0 ≤ smoothCandidateCutoff B T e ∧ smoothCandidateCutoff B T e ≤ 1 := by
    intro e
    refine ⟨smoothCandidateCutoff_nonneg B T e,?_⟩
    change amplificationBump _*amplificationBump _*amplificationBump _ ≤ 1
    exact (mul_le_mul
      (mul_le_mul (amplificationBump_bounds _).2 (amplificationBump_bounds _).2
        (amplificationBump_bounds _).1 (by norm_num))
      (amplificationBump_bounds _).2 (amplificationBump_bounds _).1 (by norm_num)).trans_eq
      (by norm_num)
  have hhalf : 0 < ε/2 := by linarith
  filter_upwards [finite_endpoint_cutNorm_mean (B := B) (L := L) (H := H)
      (τ := τ) (C := C) hT hM hδ hhalf,
    origin_ramp_average_zero hT hδ hM
      (by positivity : (0 : ℝ) ≤ 2*(M : ℝ)^2*(B : ℝ)^2)
      (fun S => (hm C T H M S (smoothCandidateCutoff B T) hχ).1) J hhalf] with N hn ho
  intro K hK
  have ht : (∑ u ∈ range K, finiteRampCutError B L T H M N u τ C δ)/(N : ℝ) ≤
      (∑ u ∈ range K, kernelCutNorm (fun i k =>
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (finiteCandidateCutoff B T N u) i k-
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (endpointRampedCutoff B T N u δ) i k))/(N : ℝ)+
      (∑ u ∈ range K, kernelCutNorm (fun i k =>
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (endpointRampedCutoff B T N u δ) i k-
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k))/(N : ℝ) := by
    rw [← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum (fun _ _ => kernelCutNorm_sub_triangle _ _ _)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hbase : (2*(T : ℝ)*δ/(M : ℝ))*baseCandidateMassMean B L T H M τ C ≤
      2*A*(T : ℝ)*δ := by
    apply (mul_le_mul_of_nonneg_left (hb T H M C hT hTs hM hM2) (by positivity)).trans_eq
    field_simp
  have hnK := hn K
  have hoK := ho K hK
  linarith

end JointDickman

end OAI

end
