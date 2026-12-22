import Mathlib
import Conjectures.Erdos.P436.A08DivisorBudget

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

-- AffineElliott.SampleEstimate
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s C Q M N l r : ℕ} {U V ρ τ : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}

def refSum (A : Finset ℕ) (C Q : ℕ) (U V τ : ℝ) (h : Fin s → ℤ)
    (N l r : ℕ) (w f φ : ℕ → ℂ) :=
  ∑ x ∈ Ioc 0 (sampleWidth C Q * N),
    reference Q τ (queries A U V l r x) (sites h C Q) (coefficient w φ x) (fun i => f (x+i))

theorem retained_bound (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C) (hN : 1 ≤ N)
    (hr : SampleRange h C N l r) (hw : Weight M w) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (he : ExactAt A f ω) (he' : ∀ j, ExactAt A (F j) (ψ j))
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    τ * ρ^s * (Q * (retained h A U V l r (shiftEntry h f F w)).re) ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q * sampleMass A C Q N) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U)) +
      refSum A C Q U V τ h N l r w f (jointPhase ω ψ) := by
  let T := Ioc 0 (sampleWidth C Q * N)
  let φ := jointPhase ω ψ
  have hv (x i d : ℕ) (hd : d ∈ queries A U V l r x i) :=
    (mem_filter.mp hd).1
  have ht := sum_le_sum (s:=T) (fun x _ => prediction (A:=queries A U V l r x)
    (B:=sites h C Q) (a:=coefficient w φ x) (f:=letters A U V F x)
    (H:=Q) (s:=s) (S:=fun i => f (x+i))
    hρ.le hu hτ.le (letters_bound A U V hF x) (fun i _ => hf _)
    (fun i _ d hd => coefficient_bound hw (jointPhase_norm (he d (hv x i d hd)).1
      (fun j => (he' j d (hv x i d hd)).1)) x i)
    (fun i _ d _ => sites_card h C Q i d)
    (fun i hi d hd e he hne => sites_disjoint hn hh (mem_range.mp hi)
      (hA d (hv x i d hd)).2 (hA e (hv x i e he)).2 hne)
    (fun i _ => query_cap hV.le A U l r x i))
  unfold T φ at ht
  rw [← mul_sum,extract_all hQ hA hh hr he he',sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum] at ht
  exact ht.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (query_mass hN A C Q l r U V) (by positivity))
    (mul_le_mul_of_nonneg_left (letters_mass hN hQ hU A C V hF) (by positivity))) le_rfl)

theorem sample_estimate (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C) (hN : 1 ≤ N)
    (hr : SampleRange h C N l r) (hw : Weight M w) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (he : ExactAt A f ω) (he' : ∀ j, ExactAt A (F j) (ψ j))
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    τ * ρ^s * Q * #A * (∑ n ∈ Ioc l r, shiftEntry h f F w n).re ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q * sampleMass A C Q N) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U)) +
      refSum A C Q U V τ h N l r w f (jointPhase ω ψ) +
      τ * ρ^s * Q * (s+1:ℝ) * lossBudget A C Q N U V := by
  have hb := retained_bound hQ hA hn hh hN hr hw hf hF he he' hρ hu hτ hU hV
  have h₁ := discarded hQ hA hr U V (shift_bound h hf hF hw)
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re,← Complex.ofReal_natCast,Complex.re_ofReal_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ τ*ρ^s*Q by positivity)
  linarith only [hb,h₃]

end
end AffineElliott
end

-- AffineElliott.SampleParameters
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def SampleCosts (s : ℕ) (η U V ρ τ : ℝ) :=
  0 < U ∧ 0 < V ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < τ ∧
  2*τ^2 * (1+(ρ^s)^2*V) ≤ 4*η*(τ*ρ^s) ∧ ρ/U ≤ η*(τ*ρ^s)

theorem choose_cost (s : ℕ) {η U V ρ : ℝ} (hη : 0 < η) (hU : 0 < U) (hV : 0 < V)
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hz : 1 ≤ (ρ^s)^2*V) (ha : ρ*V ≤ η^2*U) :
    ∃ τ, SampleCosts s η U V ρ τ := by
  let τ := η / (ρ^s*V)
  have hτ : 0 < τ := by unfold τ; positivity
  have he : τ * ρ^s * V = η := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨τ,hU,hV,hρ,hu,hτ,?_,?_⟩
  · calc
      _ ≤ 2 * τ^2 * (2 * ((ρ^s)^2*V)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4*(τ*ρ^s*V)*(τ*ρ^s) := by ring
      _ = _ := by rw [he]
  · apply le_of_mul_le_mul_right _ hV
    rw [div_mul_eq_mul_div,mul_assoc η,he,div_le_iff₀ hU]
    simpa [sq] using ha

theorem sign_costs_eventually (s : ℕ) {c γ η : ℝ} (hγ : 0 < γ)
    (hc : (8*s+2:ℝ)*γ ≤ c) (hη : 0 < η) :
    ∀ᶠ Q : ℕ in atTop, ∃ ρ τ, SampleCosts s η (exp ((c-γ)*log (log Q)^2))
      (exp ((c+γ)*log (log Q)^2)) ρ τ := by
  have hll : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h₀ : Tendsto (fun Q : ℕ => 2*γ*log (log Q)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp hll).const_mul_atTop (by positivity)
  have he := tendsto_exp_neg_atTop_nhds_zero.comp h₀
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < (1/4:ℝ) by norm_num)),
    he.eventually (gt_mem_nhds (show 0 < η^2 by positivity))] with Q hq ht
  let t := log (log Q)^2
  have ht' : 0 ≤ t := sq_nonneg _
  change exp (-(2*γ*t)) < 1/4 at hq
  change exp (-(2*γ*t)) < η^2 at ht
  let ρ := exp (-(4*γ*t))
  have hρ : 0 < ρ := exp_pos _
  refine ⟨ρ,choose_cost s hη (exp_pos _) (exp_pos _) hρ ?_ ?_ ?_⟩
  · exact (exp_le_exp.mpr (by nlinarith)).trans hq.le
  · unfold ρ
    rw [← exp_nat_mul, sq (exp _),← exp_add,← exp_add, one_le_exp_iff]
    change 0 ≤ ↑s * -(4*γ*t) + ↑s * -(4*γ*t) + (c+γ)*t
    nlinarith [mul_le_mul_of_nonneg_right hc ht']
  · have heq : ρ * exp ((c+γ)*t) = exp (-(2*γ*t)) * exp ((c-γ)*t) := by
      unfold ρ
      rw [← exp_add,← exp_add]
      congr 1
      ring
    exact heq.le.trans (mul_le_mul_of_nonneg_right ht.le (exp_pos _).le)

theorem choose_sample (s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Q : ℕ) (A : Finset ℕ) (U V ρ τ : ℝ), 0 < Q ∧
      DivisorSupply A Q U V η ∧ SampleCosts s η U V ρ τ := by
  obtain ⟨c,hc,h⟩ := divisor_supply
  let γ := c/(8*s+2)
  have hγ : 0 < γ := by unfold γ; positivity
  have he : (8*s+2:ℝ)*γ = c := mul_div_cancel₀ _ (by positivity)
  have hg : γ < c := by nlinarith [(Nat.cast_nonneg (α:=ℝ) s)]
  obtain ⟨Q,⟨A,hA⟩,⟨ρ,τ,hc'⟩,hQ⟩ :=
    ((h γ hγ hg η hη).and ((sign_costs_eventually s hγ he.le hη).and (eventually_gt_atTop 0))).exists
  exact ⟨Q,A,_,_,ρ,τ,hQ,hA,hc'⟩

end
end AffineElliott
end

-- AffineElliott.SampleNormalize
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s C Q N : ℕ} {A : Finset ℕ} {U V ρ τ η X : ℝ}

theorem budgets_eventually (hQ : 0 < Q) (hη : 0 < η)
    (hs : DivisorSupply A Q U V η) (C : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      sampleMass A C Q ⌊X⌋₊ ≤ 2*(4*C+1:ℝ) * #A * X ∧
      lossBudget A C Q ⌊X⌋₊ U V ≤ 2*η*(4*C+1:ℝ) * #A * X := by
  have hp : 0 < sampleCap C Q := by unfold sampleCap; positivity
  filter_upwards [tendsto_nat_floor_atTop.eventually (hs.2.2 _ hp),eventually_ge_atTop 0]
    with X he hX
  have hμ := hs.2.1
  have hk := divMass_count hQ hs.1
  obtain ⟨h₁,h₂⟩ := he
  unfold sampleCap at h₁ h₂
  push_cast at h₁ h₂
  constructor
  · refine h₁.trans ?_
    calc
      _ = 2*(4*C+1:ℝ) * ((Q:ℝ)*divMass A) * ⌊X⌋₊ := by ring
      _ ≤ _ := by gcongr; exact Nat.floor_le hX
  · refine h₂.trans ?_
    calc
      _ = 2*η*(4*C+1:ℝ) * ((Q:ℝ)*divMass A) * ⌊X⌋₊ := by ring
      _ ≤ _ := by gcongr; exact Nat.floor_le hX

def sampleFactor (s C : ℕ) : ℝ :=
  8*(4*C+1:ℝ) + 4*s*(4*C+3)*(4*C+1) + 1 + 2*(s+1)*(4*C+1)

theorem sampleFactor_pos (s C : ℕ) : 0 < sampleFactor s C := by
  unfold sampleFactor
  positivity

theorem sample_normalize {Y W S L R : ℝ} (hQ : 0 < Q) (hW : 0 < W)
    (hη : 0 < η) (hc : SampleCosts s η U V ρ τ) (hS : 0 ≤ S)
    (h₁ : S ≤ 2*(4*C+1:ℝ)*W*X) (h₂ : L ≤ 2*η*(4*C+1:ℝ)*W*X)
    (h₃ : R ≤ η*(τ*ρ^s*Q*W)*X)
    (h : τ * ρ^s * Q * W * Y ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q*S) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (S / U)) +
      R + τ * ρ^s * Q * (s+1:ℝ) * L) :
    Y ≤ sampleFactor s C * η * X := by
  obtain ⟨_,_,hρ,_,hτ,hb,ha⟩ := hc
  apply le_of_mul_le_mul_left _ (show 0 < τ*ρ^s*Q*W by positivity)
  refine h.trans ?_
  have he₁ := mul_le_mul hb (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg Q))
    (by positivity) (by positivity)
  have he₂ := mul_le_mul ha h₁ hS (by positivity)
  have he₃ := mul_le_mul_of_nonneg_left he₂
    (show 0 ≤ 2*(s:ℝ)*(4*C+3)*Q by positivity)
  have he₄ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ τ * ρ^s * Q * (s+1:ℝ) by positivity)
  have he₅ := add_le_add (add_le_add (add_le_add he₁ he₃) h₃) he₄
  unfold sampleFactor
  convert he₅ using 1 <;> ring

end
end AffineElliott
end

-- AffineElliott.ShiftSampling
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def FixedDilations (f ω : ℕ → ℕ → ℂ) :=
  ∀ d : ℕ, 0 < d → ∀ᶠ k in atTop,
    ‖ω k d‖ = 1 ∧ ∀ n, 0 < n → f k (d*n) = ω k d * f k n

variable {s C M Q : ℕ} {U V τ : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {X : ℕ → ℝ} {l r : ℕ → ℕ} {w f ω : ℕ → ℕ → ℂ}
    {F ψ : ℕ → Fin s → ℕ → ℂ}

theorem dilation_list (hf : FixedDilations f ω) (hA : ∀ d ∈ A, 0 < d) :
    ∀ᶠ k in atTop, ExactAt A (f k) (ω k) :=
  (eventually_all_finset A).mpr fun d hd => hf d (hA d hd)

theorem reference_small (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hτ : 0 ≤ τ)
    (h : Fin s → ℤ) (C : ℕ) (l r : ℕ → ℕ) (φ : ℕ → ℕ → ℂ) (U V : ℝ) :
    negligible X (fun k =>
      refSum A C Q U V τ h ⌊X k⌋₊ (l k) (r k) (w k) (f k) (φ k)) := by
  exact public_reference hX hf hm (queryPeriod_pos Q hM) hτ
    (sampleWidth C Q) (Q * #A * 2 + 1) (fun k => queryCuts A Q (l k) (r k))
    (fun k => queryCuts_size _ _ _ _) (fun k => queries A U V (l k) (r k))
    (sites h C Q) (fun k => coefficient (w k) (φ k))
    (fun k _ _ hp _ hi => coefficient_free hQ hA hp (hw k) (φ k) hi)

theorem shifted_real (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (he : FixedDilations f ω) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n).re ≤ ε * X k := by
  let η := ε / sampleFactor s C
  have hη : 0 < η := div_pos hε (sampleFactor_pos _ _)
  obtain ⟨Q,A,U,V,ρ,τ,hQ,hs,hc⟩ := choose_sample s hη
  have hA := hs.1
  have ha : ∀ d ∈ A, 0 < d := fun d hd => hQ.trans_le (hA d hd).1
  have hw₀ : 0 < (#A:ℝ) := (mul_pos (Nat.cast_pos.mpr hQ) hs.2.1).trans_le (divMass_count hQ hA)
  have hρ := hc.2.2.1
  have hτ := hc.2.2.2.2.1
  have h₁ := reference_small hX hf hm hM hw hQ hA hτ.le h C l r
    (fun k => jointPhase (ω k) (ψ k)) U V
  have h₂ : ∀ᶠ k in atTop, ∀ j, ExactAt A (F k j) (ψ k j) :=
    eventually_all.mpr (fun j => dilation_list (he' j) ha)
  filter_upwards [hX.eventually (budgets_eventually hQ hη hs C),hr,dilation_list he ha,h₂,
      h₁ (η*(τ*ρ^s*Q*#A)) (by positivity),
      (tendsto_nat_floor_atTop.comp hX).eventually_ge_atTop 1] with k hb hk hk₁ hk₂ ht hp
  have heq : ε = sampleFactor s C * η := (mul_div_cancel₀ _ (sampleFactor_pos _ _).ne').symm
  rw [heq]
  exact sample_normalize hQ hw₀ hη hc (sampleMass_nonneg _ _ _ _) hb.1 hb.2
    ((le_abs_self _).trans ht) (sample_estimate hQ hA hn hh hp hk (hw k) (hf k) (hF k)
      hk₁ hk₂ hρ hc.2.2.2.1 hτ hc.1 hc.2.1)

def rotateToReal (z : ℂ) := conj z / (‖z‖:ℂ)

theorem rotate_norm (z : ℂ) : ‖rotateToReal z‖ ≤ 1 := by
  rw [rotateToReal,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

theorem rotate_re (z : ℂ) : (rotateToReal z * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [rotateToReal,div_mul_eq_mul_div,mul_comm,Complex.mul_conj',sq,
    mul_div_cancel_right₀ _ hn,Complex.ofReal_re]

theorem rotate_weight (z : ℂ) {g : ℕ → ℂ} (hw : Weight M g) :
    Weight M (fun n => rotateToReal z * g n) := by
  refine ⟨fun n => congrArg (rotateToReal z * ·) (hw.1 n),fun n => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rotate_norm _)).trans (hw.2 _)

theorem shifted_sampling (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (he : FixedDilations f ω) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n) := by
  let z := fun k => ∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n
  let W := fun k n => rotateToReal (z k) * w k n
  have hW (k) : Weight M (W k) := rotate_weight (z k) (hw k)
  intro ε hε
  filter_upwards [shifted_real hX hf hm hM hW he hF he' hn hh hr hε] with k hk
  have heq : (∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (W k) n) =
      rotateToReal (z k) * z k := by
    unfold W z
    rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    unfold shiftEntry
    ring
  rwa [heq,rotate_re] at hk

end
end AffineElliott
end

-- AffineElliott.Progression
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {D a M : ℕ} {B b : ℤ} {w : ℕ → ℂ} {I : Finset ℕ}

def progressionWeight (D : ℕ) (B : ℤ) (M : ℕ) (w : ℕ → ℂ) (x : ℕ) :=
  if (D:ℤ) ∣ (x:ℤ)-B then w ((((x:ℤ)-B)/D % M).toNat) else 0

theorem progression_weight (hD : 0 < D) (B : ℤ) (hw : Weight M w) :
    Weight (D*M) (progressionWeight D B M w) := by
  have hd : (D:ℤ) ≠ 0 := by omega
  constructor
  · intro x
    unfold progressionWeight
    rw [Nat.cast_add,Nat.cast_mul,add_sub_right_comm,Int.add_mul_ediv_left _ _ hd,Int.add_emod_right]
    simp only [Int.dvd_add_left (dvd_mul_right (D:ℤ) (M:ℤ))]
  · intro x
    unfold progressionWeight
    split
    · exact hw.2 _
    · simp

theorem lin_pos_eq {n : ℕ} (hn : 0 < lin D B n) : (lin D B n:ℤ) = D*(n:ℤ)+B := by
  unfold lin at *
  omega

theorem lin_progression {n : ℕ} (hn : 0 < lin D B n) : (D:ℤ) ∣ (lin D B n:ℤ)-B :=
  ⟨n,by rw [lin_pos_eq hn,add_sub_cancel_right]⟩

theorem progression_value (hD : 0 < D) (hw : Weight M w) {n : ℕ} (hn : 0 < lin D B n) :
    progressionWeight D B M w (lin D B n) = w n := by
  rw [progressionWeight,ite_eq_left (lin_progression hn),lin_pos_eq hn,add_sub_cancel_right,
    Int.mul_ediv_cancel_left _ (by omega),← Int.natCast_emod,Int.toNat_natCast,hw.1.map_mod_nat]

theorem lin_mono (D : ℕ) (B : ℤ) : Monotone (lin D B) := by
  intro m n h
  apply Int.toNat_le_toNat
  gcongr

theorem lin_strict_on (hD : 0 < D) {m n : ℕ} (hm : 0 < lin D B m)
    (he : lin D B m = lin D B n) : m = n := by
  have hn := he ▸ hm
  have hi := congrArg (Nat.cast : ℕ → ℤ) he
  rw [lin_pos_eq hm,lin_pos_eq hn] at hi
  exact Int.natCast_inj.mp (mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0) (add_right_cancel hi))

def leftCut (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  if h : I.Nonempty then lin D B (I.min' h) - 1 else 0

def rightCut (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  if h : I.Nonempty then lin D B (I.max' h) else 0

def progressionSpan (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  Ioc (leftCut D B I) (rightCut D B I)

theorem lin_mem (hp : ∀ n ∈ I, 0 < lin D B n) {n : ℕ} (hn : n ∈ I) :
    lin D B n ∈ progressionSpan D B I := by
  have h : I.Nonempty := ⟨n,hn⟩
  rw [progressionSpan,mem_Ioc,leftCut,rightCut,dite_eq_left h,dite_eq_left h]
  have hh := lin_mono D B (I.min'_le _ hn)
  exact ⟨by have := hp n hn; omega,lin_mono D B (I.le_max' _ hn)⟩

theorem span_ends {x : ℕ} (hx : x ∈ progressionSpan D B I) :
    ∃ m ∈ I, ∃ n ∈ I, lin D B m ≤ x ∧ x ≤ lin D B n := by
  by_cases h : I.Nonempty
  · rw [progressionSpan,mem_Ioc,leftCut,rightCut,dite_eq_left h,dite_eq_left h] at hx
    exact ⟨_,I.min'_mem h,_,I.max'_mem h,by omega⟩
  · simp [progressionSpan,leftCut,rightCut,h] at hx

theorem span_preimage (hD : 0 < D) (hp : ∀ n ∈ I, 0 < lin D B n)
    (hI : Set.OrdConnected (I:Set ℕ)) {x : ℕ} (hx : x ∈ progressionSpan D B I)
    (hd : (D:ℤ) ∣ (x:ℤ)-B) : ∃ n ∈ I, lin D B n = x := by
  obtain ⟨a,ha,b,hb,hax,hxb⟩ := span_ends hx
  obtain ⟨z,hz⟩ := hd
  have h₁ := lin_pos_eq (hp a ha)
  have h₂ := lin_pos_eq (hp b hb)
  have hd' : 0 < (D:ℤ) := by omega
  have hl : (a:ℤ) ≤ z := le_of_mul_le_mul_left (by omega) hd'
  have hr : z ≤ (b:ℤ) := le_of_mul_le_mul_left (by omega) hd'
  refine ⟨z.toNat,hI.out ha hb (Set.mem_Icc.mpr ⟨by omega,by omega⟩),?_⟩
  unfold lin
  rw [Int.toNat_of_nonneg (show 0 ≤ z by omega)]
  omega

theorem progression_sum (hD : 0 < D) (hw : Weight M w) (hp : ∀ n ∈ I, 0 < lin D B n)
    (hI : Set.OrdConnected (I:Set ℕ)) (g : ℕ → ℂ) :
    (∑ x ∈ progressionSpan D B I, progressionWeight D B M w x * g x) =
      ∑ n ∈ I, w n * g (lin D B n) := by
  let P := fun x : ℕ => (D:ℤ) ∣ (x:ℤ)-B
  let J := (progressionSpan D B I).filter P
  have hJ : J = I.image (lin D B) := by
    ext x
    rw [mem_image]
    refine ⟨fun h => span_preimage hD hp hI (mem_filter.mp h).1 (mem_filter.mp h).2,?_⟩
    rintro ⟨n,hn,rfl⟩
    exact mem_filter.mpr ⟨lin_mem hp hn,lin_progression (hp n hn)⟩
  have hsub := sum_subset (f:=fun x => progressionWeight D B M w x * g x)
    (show J ⊆ progressionSpan D B I from filter_subset _ _) (fun x hx hn => by
      have he : ¬ P x := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
      rw [progressionWeight,ite_eq_right he,zero_mul])
  rw [← hsub,hJ,sum_image (show Set.InjOn (lin D B) (I:Set ℕ) from
    fun m hm n _ he => lin_strict_on hD (hp m hm) he)]
  exact sum_congr rfl fun n hn => by rw [progression_value hD hw (hp n hn)]

end
end AffineElliott
end

-- AffineElliott.AffineGrid
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s D a₀ m₀ : ℕ} {a m : Fin s → ℕ} {b₀ B : ℤ} {b h : Fin s → ℤ}

theorem common_slopes (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) :
    ∃ (D m₀ : ℕ) (m : Fin s → ℕ),
      0 < D ∧ 0 < m₀ ∧ (∀ j, 0 < m j) ∧ m₀ * a₀ = D ∧ ∀ j, m j * a j = D := by
  let P := ∏ j, a j
  have hp : 0 < P := prod_pos fun j _ => ha j
  have hd : 0 < P*a₀ := Nat.mul_pos hp h₀
  have hv (j) : a j ∣ P*a₀ :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem a (mem_univ j)) _
  exact ⟨P*a₀,P,fun j => P*a₀ / a j,hd,hp,
    fun j => Nat.div_pos (Nat.le_of_dvd hd (hv j)) (ha j),rfl,
    fun j => Nat.div_mul_cancel (hv j)⟩

theorem cleared_nonzero (hD : 0 < D) (h₀ : m₀ * a₀ = D) (ha : ∀ j, m j * a j = D)
    (hsep : ∀ j, (a₀:ℤ) * b j ≠ a j * b₀) (j : Fin s) :
    (m j:ℤ) * b j - m₀ * b₀ ≠ 0 := by
  intro he
  have hu : (m₀:ℤ)*a₀ = D := by exact_mod_cast h₀
  have hv : (m j:ℤ)*a j = D := by exact_mod_cast ha j
  apply hsep j
  apply mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0)
  calc
    _ = a₀ * (a j:ℤ) * (m j * b j) := by rw [← hv]; ring
    _ = _ := by rw [sub_eq_zero.mp he,← hu]; ring

theorem lin_clear {a m n : ℕ} {b : ℤ} (h : m*a = D) (hp : 0 < lin a b n) :
    lin D ((m:ℤ)*b) n = m * lin a b n := by
  unfold lin
  rw [← h,Nat.cast_mul,mul_assoc,← mul_add]
  have hc : 0 ≤ (a:ℤ)*n+b := by unfold lin at hp; omega
  rw [Int.toNat_mul (by omega) hc,Int.toNat_natCast]

theorem translate_clear {a m n : ℕ} {b : ℤ} (h : m*a = D) (hp : 0 < lin a b n)
    (h₀ : 0 < lin D B n) :
    translateN ((m:ℤ)*b-B) (lin D B n) = m * lin a b n := by
  rw [translateN,lin_pos_eq h₀,show (D:ℤ)*n+B+(m*b-B) = (D:ℤ)*n+m*b by ring]
  exact lin_clear h hp

theorem scale_nat {X : ℝ} {I : Finset ℕ} (hX : 2 ≤ X) (hI : InScale X I)
    {n : ℕ} (hn : n ∈ I) : ⌊X⌋₊ ≤ n ∧ n ≤ 3 * ⌊X⌋₊ := by
  obtain ⟨hl,hr⟩ := hI.2 n hn
  have hf := Nat.lt_floor_add_one X
  have h₁ : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have h₂ : (2:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h₁
  constructor
  · exact (Nat.floor_mono hl).trans_eq (Nat.floor_natCast _)
  · exact_mod_cast (show (n:ℝ) ≤ 3 * ⌊X⌋₊ by linarith)

theorem scale_positive {X : ℕ → ℝ} {I : ℕ → Finset ℕ}
    (hX : Tendsto X atTop atTop) (hI : ∀ k, InScale (X k) (I k))
    (hD : 0 < D) (B : ℤ) :
    ∀ᶠ k in atTop, ∀ n ∈ I k, 0 < lin D B n := by
  filter_upwards [(tendsto_nat_floor_atTop.comp hX).eventually_gt_atTop B.natAbs,
    hX.eventually_ge_atTop 2] with k hk hx
  intro n hn
  change B.natAbs < ⌊X k⌋₊ at hk
  have hl := (scale_nat hx (hI k) hn).1
  have he := Nat.le_mul_of_pos_left n hD
  unfold lin
  rw [← Nat.cast_mul]
  omega

theorem grid_range {X : ℕ → ℝ} {I : ℕ → Finset ℕ}
    (hX : Tendsto X atTop atTop) (hI : ∀ k, InScale (X k) (I k))
    (hD : 0 < D) (B : ℤ) (h : Fin s → ℤ) :
    ∃ C : ℕ, (∀ j, (h j).natAbs ≤ C) ∧
      ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (leftCut D B (I k)) (rightCut D B (I k)) := by
  let K := univ.sup (fun j => (h j).natAbs)
  have hk (j) : (h j).natAbs ≤ K := le_sup (f:=fun j => (h j).natAbs) (mem_univ j)
  refine ⟨3*D+(B.natAbs+K),fun j => by have := hk j; omega,?_⟩
  filter_upwards [(tendsto_nat_floor_atTop.comp hX).eventually_gt_atTop (B.natAbs+K),
    hX.eventually_ge_atTop 2] with k hl hx
  change B.natAbs+K < ⌊X k⌋₊ at hl
  intro x hy
  obtain ⟨u,hu,v,hv,hu',hv'⟩ := span_ends (D:=D) (B:=B) (I:=I k) hy
  have hu₁ := (scale_nat hx (hI k) hu).1
  have hv₂ := (scale_nat hx (hI k) hv).2
  have h₁ := Nat.le_mul_of_pos_left u hD
  have h₂ : D*v ≤ 3*D*⌊X k⌋₊ :=
    (Nat.mul_le_mul_left _ hv₂).trans_eq (by ring)
  have h₃ := Nat.le_mul_of_pos_right (B.natAbs+K) (show 0 < ⌊X k⌋₊ by omega)
  unfold lin at hu' hv'
  rw [← Nat.cast_mul] at hu' hv'
  rw [add_mul]
  refine ⟨by omega,fun j => ?_⟩
  have := hk j
  unfold translateN
  omega

end
end AffineElliott
end

-- AffineElliott.Sampling
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s D a₀ m₀ M : ℕ} {a m : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ}

def anchoredSum (a₀ : ℕ) (b₀ : ℤ) (a : Fin s → ℕ) (b : Fin s → ℤ)
    (f : ℕ → ℂ) (F : Fin s → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * f (lin a₀ b₀ n) * ∏ j, F j (lin (a j) (b j) n)

theorem clear_sum {I : Finset ℕ} {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}
    (hD : 0 < D) (hm₀ : 0 < m₀) (hc : m₀*a₀ = D) (hd : ∀ j, m j * a j = D)
    (hw : Weight M w) (hI : Set.OrdConnected (I:Set ℕ))
    (hp : ∀ n ∈ I, 0 < lin a₀ b₀ n) (hp' : ∀ j, ∀ n ∈ I, 0 < lin (a j) (b j) n)
    (he : ∀ n, 0 < n → f (m₀*n) = ω m₀ * f n)
    (he' : ∀ j n, 0 < n → F j (m j*n) = ψ j (m j) * F j n) :
    (∑ x ∈ progressionSpan D (m₀*b₀) I,
      shiftEntry (fun j => (m j:ℤ)*b j-m₀*b₀) f F (progressionWeight D (m₀*b₀) M w) x) =
      (ω m₀ * ∏ j, ψ j (m j)) * anchoredSum a₀ b₀ a b f F w I := by
  have ht (n) (hn : n ∈ I) : 0 < lin D (m₀*b₀) n := by
    rw [lin_clear hc (hp n hn)]
    exact Nat.mul_pos hm₀ (hp n hn)
  let g := fun x => f x * ∏ j, F j (translateN ((m j:ℤ)*b j-m₀*b₀) x)
  unfold anchoredSum shiftEntry
  simp_rw [mul_assoc (progressionWeight _ _ _ _ _)]
  rw [progression_sum hD hw ht hI g, mul_sum]
  apply sum_congr rfl
  intro n hn
  have h₁ (j) := translate_clear (hd j) (hp' j n hn) (ht n hn)
  have h₂ (j) := he' j _ (hp' j n hn)
  unfold g
  simp_rw [h₁,lin_clear hc (hp n hn),he _ (hp n hn),h₂,prod_mul_distrib]
  ring

theorem distinguished_sampling
    (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) (hsep : ∀ j, (a₀:ℤ)*b j ≠ a j*b₀)
    {X : ℕ → ℝ} {I : ℕ → Finset ℕ} (hX : Tendsto X atTop atTop)
    (hI : ∀ k, InScale (X k) (I k))
    {w f ω : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin s → ℕ → ℂ}
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (he : FixedDilations f ω)
    (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j)) :
    Tendsto (fun k => anchoredSum a₀ b₀ a b (f k) (F k) (w k) (I k) / (X k:ℂ))
      atTop (𝓝 0) := by
  obtain ⟨D,m₀,m,hD,hm₀,hm',hc,hd⟩ := common_slopes h₀ ha
  let B := (m₀:ℤ)*b₀
  let h := fun j => (m j:ℤ)*b j-B
  have hn (j) : h j ≠ 0 := cleared_nonzero hD hc hd hsep j
  obtain ⟨C,hC,hr⟩ := grid_range hX hI hD B h
  let W := fun k => progressionWeight D B M (w k)
  have hW (k) : Weight (D*M) (W k) := progression_weight hD B (hw k)
  have hmain := shifted_sampling hX hf hm (Nat.mul_pos hD hM) hW he hF he' hn hC hr
  have h₁ : ∀ᶠ k in atTop, ∀ j, ∀ n ∈ I k, 0 < lin (a j) (b j) n :=
    eventually_all.mpr fun j => scale_positive hX hI (ha j) (b j)
  have h₂ : ∀ᶠ k in atTop, ∀ j, ‖ψ k j (m j)‖ = 1 ∧
      ∀ n, 0 < n → F k j (m j*n) = ψ k j (m j) * F k j n :=
    eventually_all.mpr fun j => he' j (m j) (hm' j)
  apply negligible_limit hX
  intro ε hε
  filter_upwards [hmain ε hε,scale_positive hX hI h₀ b₀,h₁,he m₀ hm₀,h₂]
    with k hk hp hp' hd₀ hd'
  have hv := clear_sum hD hm₀ hc hd (hw k) (hI k).1 hp hp'
    (ω:=ω k) (ψ:=ψ k) (f:=f k) (F:=F k) hd₀.2 (fun j => (hd' j).2)
  change ‖∑ x ∈ progressionSpan D B (I k), shiftEntry h (f k) (F k) (W k) x‖ ≤ _ at hk
  unfold h W B at hk
  rw [hv,norm_mul,norm_mul,hd₀.1,norm_prod] at hk
  simpa only [fun j => (hd' j).1,prod_const_one,one_mul] using hk

end
end AffineElliott
end

-- AffineElliott.ClassDilation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X : ℕ → ℝ} {F G : ℕ → ℂ} {K : ℝ} {f ω : ℕ → ℕ → ℂ}
    {p q a : ℕ} {r x : ℝ}

theorem negligible.congr (h : negligible X F) (he : ∀ᶠ i in atTop, F i = G i) :
    negligible X G := by
  intro ε hε
  filter_upwards [h ε hε,he] with i hi hi'
  rwa [← hi']

theorem negligible.mul_bound (h : negligible X F)
    (hg : ∀ᶠ i in atTop, ‖G i‖ ≤ K) :
    negligible X (fun i => G i * F i) := by
  intro ε hε
  filter_upwards [h (ε/(|K|+1)) (by positivity),hg] with i hi hg'
  rw [norm_mul]
  refine (mul_le_mul (hg'.trans ((le_abs_self _).trans (by linarith))) hi (norm_nonneg _)
    (by positivity : 0 ≤ |K|+1)).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : |K|+1 ≠ 0)]

theorem negligible.scale (h : negligible X F) (c : ℂ) :
    negligible X (fun i => c * F i) :=
  h.mul_bound (K:=‖c‖) (G:=fun _ => c) (Eventually.of_forall fun _ => le_rfl)

theorem negligible.sub (h : negligible X F) (hg : negligible X G) :
    negligible X (fun i => F i - G i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using negligible_add h (hg.scale (-1))

theorem negligible_of_bound (hX : Tendsto X atTop atTop)
    (h : ∀ᶠ i in atTop, ‖F i‖ ≤ K) : negligible X F := by
  intro ε hε
  filter_upwards [hX.eventually_ge_atTop (K/ε),h] with i hi h'
  exact h'.trans (by linarith [(div_le_iff₀ hε).mp hi])

def classSum (g : ℕ → ℂ) (x : ℝ) (q a : ℕ) :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with n % q = a, g n

def ClassPrefixes (X : ℕ → ℝ) (f : ℕ → ℕ → ℂ) :=
  ∀ q : ℕ, 0 < q → ∀ a < q, ∀ r : ℝ, 0 < r →
    negligible X (fun i => classSum (f i) (r*X i) q a)

theorem classSum_mul {g : ℕ → ℂ} {c : ℂ}
    (hp : 0 < p) (hg : ∀ n, 0 < n → g (p*n) = c*g n)
    (hx : 0 < x) (hr : 0 < r) (q a : ℕ) :
    classSum g (r*x) (p*q) (p*a) = c * classSum g (r/p*x) q a := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hm (m : ℕ) : p*m ≤ ⌊r*x⌋₊ ↔ m ≤ ⌊r/p*x⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),Nat.le_floor_iff (by positivity),Nat.cast_mul,
      div_mul_eq_mul_div,le_div_iff₀ hp',mul_comm (p:ℝ)]
  unfold classSum
  rw [mul_sum]
  symm
  refine sum_bij (fun m _ => p*m) ?_ (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e) ?_ ?_
  · intro m hm'
    obtain ⟨h,e⟩ := mem_filter.mp hm'
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos hp hl,(hm m).mpr hu⟩,by rw [Nat.mul_mod_mul_left,e]⟩
  · intro n hn
    obtain ⟨h,e⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    have hd : p ∣ n := (Nat.dvd_mod_iff (dvd_mul_right p q)).mp (e ▸ dvd_mul_right p a)
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_mod_mul_left] at e
    exact ⟨m,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hl,(hm m).mp hu⟩,
      Nat.eq_of_mul_eq_mul_left hp e⟩,rfl⟩
  exact fun m hm' => (hg m (mem_Ioc.mp (mem_filter.mp hm').1).1).symm

theorem nonunit_classes (hX : Tendsto X atTop atTop) (hd : FixedDilations f ω)
    (hq : 0 < q)
    (ih : ∀ b < q, 0 < b → ∀ c < b, ∀ r : ℝ, 0 < r →
      negligible X (fun i => classSum (f i) (r*X i) b c))
    (ha : a < q) (hc : ¬ a.Coprime q) (hr : 0 < r) :
    negligible X (fun i => classSum (f i) (r*X i) q a) := by
  obtain ⟨p,hp,⟨c,rfl⟩,⟨b,rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hb : 0 < b := Nat.pos_of_mul_pos_left hq
  have hl : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
  have h := ih b hl hb c (lt_of_mul_lt_mul_left' ha) (r/p) (by have := hp.pos; positivity)
  have h' := hd p hp.pos
  apply (h.mul_bound (G:=fun i => ω i p) (K:=1) (h'.mono fun _ e => e.1.le)).congr
  filter_upwards [h',hX.eventually_gt_atTop 0] with i he hx
  exact (classSum_mul hp.pos he.2 hx hr b c).symm

end
end AffineElliott
end

-- AffineElliott.ClassCharacters
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X : ℕ → ℝ} {f ω : ℕ → ℕ → ℂ} {q a : ℕ} {r : ℝ}

theorem principal_split (hq : 0 < q) (g : ℕ → ℂ) (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, g n) -
      (∑ a ∈ range q with ¬ a.Coprime q, classSum g x q a) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, g n * (1:DirichletCharacter ℂ q) n := by
  have hm : ∀ n ∈ Ioc 0 ⌊x⌋₊, n % q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n hq)
  rw [sub_eq_iff_eq_add,← sum_fiberwise_of_maps_to hm g,
    ← sum_fiberwise_of_maps_to hm (fun n => g n * (1:DirichletCharacter ℂ q) n),
    sum_filter (s:=range q),← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hc : a.Coprime q
  · rw [ite_eq_right (not_not.mpr hc),add_zero]
    refine sum_congr rfl fun n hn => ?_
    have he : n.Coprime q := by
      simpa only [Nat.Coprime,Nat.gcd_comm n q,Nat.gcd_rec q n,(mem_filter.mp hn).2] using hc
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr he),mul_one]
  rw [ite_eq_left hc]
  have hz : ∑ n ∈ Ioc 0 ⌊x⌋₊ with n % q = a, g n * (1:DirichletCharacter ℂ q) n = 0 := by
    apply sum_eq_zero
    intro n hn
    have he : ¬ n.Coprime q := by
      simpa only [Nat.Coprime,Nat.gcd_comm n q,Nat.gcd_rec q n,(mem_filter.mp hn).2] using hc
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp he),mul_zero]
  rw [hz,zero_add]
  rfl

theorem character_filter [NeZero q] (ha : a < q) (hc : a.Coprime q) (g : ℕ → ℂ) (x : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ *
      ∑ n ∈ Ioc 0 ⌊x⌋₊, g n * χ n) = (q.totient:ℂ) * classSum g x q a := by
  simp_rw [mul_sum]
  rw [sum_comm,classSum,sum_filter,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_left_comm _ (g n),← mul_sum]
  simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime _ _).mpr hc),
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]
  by_cases h : n % q = a
  · rw [ite_eq_left h.symm,ite_eq_left h,mul_comm]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero,mul_zero]

theorem class_prefixes (hX : Tendsto X atTop atTop) (hd : FixedDilations f ω)
    (hu : ∀ r : ℝ, 0 < r → negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n))
    (ht : ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ r : ℝ, 0 < r →
      negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n)) :
    ClassPrefixes X f := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a ha r hr
    let _ : NeZero q := ⟨hq.ne'⟩
    by_cases hc : a.Coprime q
    · have hh (χ : DirichletCharacter ℂ q) :
          negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n) := by
        by_cases he : χ = 1
        · subst χ
          have hz := negligible_sum hX ((range q).filter (fun b => ¬ b.Coprime q))
            (fun b i => classSum (f i) (r*X i) q b) (fun b hb =>
              nonunit_classes hX hd hq ih (mem_range.mp (mem_filter.mp hb).1) (mem_filter.mp hb).2 hr)
          exact ((hu r hr).sub hz).congr (Eventually.of_forall fun i => principal_split hq _ _)
        exact ht q hq χ he r hr
      have hg := negligible_sum hX univ (fun (χ : DirichletCharacter ℂ q) i =>
        χ (a:ZMod q)⁻¹ * ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n) (fun χ _ => (hh χ).scale _)
      apply (hg.scale (q.totient:ℂ)⁻¹).congr
      refine Eventually.of_forall fun i => ?_
      rw [character_filter ha hc,inv_mul_cancel_left₀ (by exact_mod_cast (Nat.totient_pos.mpr hq).ne')]
    exact nonunit_classes hX hd hq ih ha hc hr

end
end AffineElliott
end

-- AffineElliott.ClassAffine
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X : ℕ → ℝ} {f w : ℕ → ℕ → ℂ} {a M : ℕ} {I : ℕ → Finset ℕ}

theorem ClassPrefixes.affine (h : ClassPrefixes X f) (hX : Tendsto X atTop atTop)
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (ha : 0 < a) (b : ℤ) (hM : 0 < M)
    (hw : ∀ i, Weight M (w i)) (hI : ∀ i, InScale (X i) (I i)) :
    negligible X (fun i => ∑ n ∈ I i, w i n * f i (lin a b n)) := by
  obtain ⟨C,_,hg⟩ := grid_range hX hI ha b (fun _ : Fin 0 => 0)
  intro ε hε
  have hP := Nat.mul_pos ha hM
  have hP' : (0:ℝ) < ↑(a*M) := by exact_mod_cast hP
  let δ : ℝ := ε / (↑(a*M)*2)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [scale_positive hX hI ha b,hg,residue_grid hX hf (h _ hP) C hδ] with i hp hr hd
  rw [← progression_sum ha (hw i) hp (hI i).1]
  have hJ : leftCut a b (I i) ≤ rightCut a b (I i) := by
    by_cases he : (I i).Nonempty
    · rw [leftCut,rightCut,dite_eq_left he,dite_eq_left he]
      exact (Nat.sub_le _ _).trans (lin_mono _ _ ((I i).min'_le _ ((I i).max'_mem he)))
    simp [leftCut,rightCut,he]
  have hu : rightCut a b (I i) ≤ C * ⌊X i⌋₊ := by
    by_cases he : (I i).Nonempty
    · have hm := lin_mem hp ((I i).max'_mem he)
      have h₁ := (hr _ hm).1.2
      rw [rightCut,dite_eq_left he]
      exact h₁
    simp [rightCut,he]
  have hw' := progression_weight ha b (hw i)
  have he := residue_weighted hP hd hJ hu hw'.2 (fun _ _ _ _ e => periodic_eq hw'.1 e)
  simp_rw [mul_comm (progressionWeight _ _ _ _ _)]
  refine he.trans_eq ?_
  rw [← mul_assoc (2:ℝ),← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity : (↑(a*M):ℝ)*2 ≠ 0)]

end
end AffineElliott
end
